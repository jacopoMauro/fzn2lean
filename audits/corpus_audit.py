#!/usr/bin/env python3
"""Record challenge claims and check them with the existing oracle logic.

One sequential pass retains each solver output for inspection and performs each
witness check once. See solver_coverage.md for the consumer and limitations.
"""
from __future__ import annotations

import argparse
import collections
import json
import re
import subprocess
import sys
from pathlib import Path

import oracle_check as oracle
import strategy_matrix as matrix


def run(argv: list[str], cap: int) -> tuple[int | None, str, str]:
    try:
        p = subprocess.run(argv, capture_output=True, text=True, errors="replace",
                           timeout=cap)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired as e:
        def text(value: bytes | str | None) -> str:
            return value.decode(errors="replace") if isinstance(value, bytes) else value or ""
        return None, text(e.stdout), text(e.stderr)


def main() -> int:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--challenge-dir", type=Path, required=True)
    p.add_argument("--binary", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--cap", type=int, default=30, help="seconds per solve and check")
    p.add_argument("--instance", action="append", type=Path,
                   help="individual model for spot checks; repeatable")
    args = p.parse_args()
    root = args.challenge_dir.resolve()
    binary = args.binary.resolve()
    if args.cap < 1 or not binary.is_file():
        p.error("positive cap and existing binary required")
    index, missing = oracle.load_challenge_index(root)
    if missing:
        p.error("missing CSVs: " + ", ".join(missing))
    if not all((root / f"{y}fzn").is_dir() for y in oracle.CHALLENGE_YEARS):
        p.error("both challenge year directories are required")
    files = sorted(path.resolve() for path in args.instance) if args.instance else sorted(
        path.resolve() for y in oracle.CHALLENGE_YEARS
        for path in (root / f"{y}fzn").rglob("*.fzn"))
    if not files or len(files) != len(set(files)):
        p.error("no instances or duplicate instances")
    for path in files:
        if not path.is_file() or not path.is_relative_to(root):
            p.error(f"instance missing or outside challenge directory: {path}")
    args.out.mkdir(parents=True, exist_ok=False)
    reasons: collections.Counter[str] = collections.Counter()
    failures = 0
    comparisons: collections.Counter[str] = collections.Counter()
    with (args.out / "instances.jsonl").open("w", encoding="utf-8") as out:
        for i, path in enumerate(files, 1):
            rc, stdout, stderr = run([str(binary), "solve", "--all-vars", str(path)], args.cap)
            (args.out / f"{i:06}.stdout").write_text(stdout, encoding="utf-8")
            (args.out / f"{i:06}.stderr").write_text(stderr, encoding="utf-8")
            blocks = []
            current: list[str] = []
            for line in stdout.splitlines():
                if line.strip() == "----------":
                    blocks.append(current)
                    current = []
                elif line.strip() == "==========":
                    current = []
                else:
                    current.append(line)
            checks = []
            for j, block in enumerate(blocks):
                sol = args.out / f"{i:06}.{j:04}.solution"
                sol.write_text("\n".join(block) + "\n----------\n", encoding="utf-8")
                check_rc, check_out, check_err = run(
                    [str(binary), "check", str(path), str(sol)], args.cap)
                checks.append({"exit_code": check_rc, "stdout": check_out,
                               "stderr": check_err})
            reason = None
            if rc == 3:
                match = re.search(r"(?m)^leanfzn: unsupported model:\s*(.*)$", stderr)
                reason = match.group(1).strip() if match else "<reason unavailable>"
                reasons[reason] += 1
            key = oracle.challenge_key(str(path))
            challenge_rows = index.get(key, [])
            statuses = sorted({r.get("status", "").strip() for r in challenge_rows})
            objvar, kind = matrix.model_info(path)
            obj = matrix.objective_value(blocks[-1], objvar) if blocks else "-"
            best = oracle.parse_int(obj)
            n = len(blocks)
            outcome = matrix.outcome_of(rc if rc is not None else -9, rc is None,
                                        stdout, n)
            stripped = [line.strip() for line in stdout.splitlines()]
            non_empty = [line for line in stripped if line]
            marker_lines = set(stripped)
            unsat = "=====UNSATISFIABLE=====" in marker_lines
            optimum = "==========" in marker_lines and bool(blocks)
            if unsat and non_empty != ["=====UNSATISFIABLE====="]:
                outcome = "error"
            if rc == 3 and n > 0:
                outcome = "error"
            row = {"file": str(path), "config": "default", "outcome": outcome,
                   "n_solutions": str(n), "_index": i}
            rec = {"row": row, "best": best, "unsat": unsat,
                   "stdout_text": stdout, "blocks": blocks, "last_block": []}
            problems: list[dict] = []
            oracle.run_challenge_oracle([row], [rec], {}, problems, (index, []))
            comparison = ("unmatched" if not challenge_rows else
                          "compared" if unsat or blocks or optimum else "no claim")
            if optimum and kind and best is None:
                comparison = "objective unavailable"
            if optimum and not kind and re.search(r"(?ms)^\s*solve\b[^;]*?\b(?:minimize|maximize)\b", path.read_text(errors="replace")):
                comparison = "objective kind unavailable"
            comparisons[comparison] += 1
            bad = (
                bool(problems)
                or any(c["exit_code"] != 0 for c in checks)
                or outcome in ("error", "none")
                or (rc == 0 and n == 0)
            )
            failures += int(bad)
            record = {"file": str(path), "exit_code": rc, "outcome": outcome,
                      "unsupported_reason": reason, "witness_checks": checks,
                      "challenge_key": key, "challenge_statuses": statuses,
                      "challenge_comparison": comparison, "objective": best,
                      "challenge_failures": problems}
            out.write(json.dumps(record, sort_keys=True) + "\n")
            out.flush()
            print(f"{i}/{len(files)} {path}: {outcome}; challenge={comparison}", flush=True)
    (args.out / "unsupported_reasons.json").write_text(
        json.dumps([{"reason": k, "instances": v} for k, v in
                    sorted(reasons.items(), key=lambda item: (-item[1], item[0]))],
                   indent=2) + "\n", encoding="utf-8")
    (args.out / "summary.json").write_text(
        json.dumps({"instances": len(files), "comparisons": comparisons,
                    "failed_instances": failures}, indent=2, sort_keys=True) + "\n",
        encoding="utf-8")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
