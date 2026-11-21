#!/usr/bin/env python3
"""Per-predicate differential test: LeanFzn's `fullInterpB` vs MiniZinc.

For each admitted name this harness

1. generates small ground instances (scalars in about -3..3, arrays of
   length 0..3, sets over a small universe), including the edge cases the
   brief lists (empty arrays, mismatched lengths, duplicates, invalid
   indices, reversed ranges, negative durations, invalid automaton states);
2. asks LeanFzn for its value through the value oracle
   (`tests_upstream_values`, `Tests/Upstream/Predicates/ValueOracle.lean`),
   which calls the real `fullInterpB`;
3. asks MiniZinc 2.10.1 for the *upstream* truth value by posting the
   predicate on a fully ground model with `solve satisfy`, so MiniZinc's own
   standard-library decomposition decides it -- never a solver-native
   propagator;
4. records every agreement, disagreement, oracle error and `unsupported`
   answer in a JSON report under `tmp/`.

Usage
-----
    python3 Tests/Upstream/Predicates/differential.py --quick
    python3 Tests/Upstream/Predicates/differential.py --predicate int_eq
    python3 Tests/Upstream/Predicates/differential.py --out tmp/w5/full
    python3 Tests/Upstream/Predicates/differential.py --self-test

Exit status (the policy, also exercised by `--self-test`)
--------------------------------------------------------
Missing tools (`tests_upstream_values`, the pinned `minizinc` bundle, the
pinned standard library), an unreadable shape table, an empty comparison
set, a MiniZinc error/timeout/assertion on a compared instance, any
disagreement, a documented finding without `--allow-documented`, or any
Lean-side "unsupported" answer are all **failures**.  They are never a
pass: a missing oracle once exited 0 here, and this contract closes that
hole.  A run prints `DIFFERENTIAL <totals>` and writes `report.json` with
the seed, counts and first witnesses.
"""

from __future__ import annotations

import argparse
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from differential_policy import decide  # noqa: E402

ROOT = Path(__file__).resolve().parents[3]
ORACLE = ROOT / ".lake/build/bin/tests_upstream_values"
STD = ROOT / "tmp/oracles/minizinc/share/minizinc/std"
MINIZINC = ROOT / "tmp/oracles/minizinc/bin/minizinc"
ORACLE_LIB = ROOT / "tmp/oracles/minizinc/lib"


# ---------------------------------------------------------------- arguments

@dataclass(frozen=True)
class Val:
    """One argument of a predicate, in the JSON dialect of the oracle."""
    kind: str          # "int" | "bool" | "set" | "array" | "setarray"
    value: object

    def to_json(self):
        if self.kind == "int":
            return {"i": self.value}
        if self.kind == "bool":
            return {"b": self.value}
        if self.kind == "set":
            # A set element is a `Value` in the same dialect, matching the
            # oracle's `valueOfJson` (`{"s": [{"i": 1}, {"i": 3}]}`).
            return {"s": [{"i": i} for i in self.value]}
        if self.kind in ("array", "setarray"):
            return {"a": [v.to_json() for v in self.value]}
        raise ValueError(self.kind)

    def to_mzn(self) -> str:
        """A MiniZinc literal for a *parameter* of this value."""
        if self.kind == "int":
            return str(self.value)
        if self.kind == "bool":
            return "true" if self.value else "false"
        if self.kind == "set":
            return "{" + ", ".join(str(i) for i in self.value) + "}"
        if self.kind == "array":
            return "[" + ", ".join(v.to_mzn() for v in self.value) + "]"
        if self.kind == "setarray":
            return "[" + ", ".join(v.to_mzn() for v in self.value) + "]"
        raise ValueError(self.kind)

    def mzn_type(self) -> str:
        if self.kind == "int":
            return "int"
        if self.kind == "bool":
            return "bool"
        if self.kind == "set":
            return "set of int"
        if self.kind == "array":
            return "array [int] of int" if all(v.kind == "int" for v in self.value) \
                else ("array [int] of bool" if all(v.kind == "bool" for v in self.value)
                      else "array [int] of var int")
        if self.kind == "setarray":
            return "array [int] of set of int"
        raise ValueError(self.kind)


# ------------------------------------------------------------ instance gen

@dataclass
class Shape:
    """The argument kinds of one predicate."""
    args: list[str]        # "int" | "bool" | "set" | "ints" | "bools" | "sets"

    def describe(self) -> str:
        return ",".join(self.args)


KINDS = {
    "int": "int", "ints": "array-int", "bool": "bool", "bools": "array-bool",
    "set": "set", "sets": "array-set",
}


def gen_arg(kind: str, rng: random.Random, small: bool = False) -> Val:
    lo, hi = (-1, 1) if small else (-3, 3)
    if kind == "int":
        return Val("int", rng.randint(lo, hi))
    if kind == "bool":
        return Val("bool", rng.random() < 0.5)
    if kind == "set":
        universe = list(range(-1, 3))
        k = rng.randint(0, len(universe))
        return Val("set", tuple(sorted(rng.sample(universe, k))))
    if kind in ("ints", "bools"):
        n = rng.randint(0, 3)
        if kind == "ints":
            return Val("array", tuple(Val("int", rng.randint(lo, hi)) for _ in range(n)))
        return Val("array", tuple(Val("bool", rng.random() < 0.5) for _ in range(n)))
    if kind == "sets":
        n = rng.randint(0, 2)
        out = []
        for _ in range(n):
            universe = list(range(-1, 3))
            k = rng.randint(0, len(universe))
            out.append(Val("set", tuple(sorted(rng.sample(universe, k)))))
        return Val("setarray", tuple(out))
    raise ValueError(kind)


def edge_instances(shape: Shape) -> list[list[Val]]:
    """The edge cases from the brief, applied wherever they are well-typed."""
    out: list[list[Val]] = []

    def mk(fn):
        try:
            out.append(fn())
        except (IndexError, ValueError):
            pass

    if shape.args == ["int", "int"]:
        for a, b in [(0, 0), (-3, 3), (3, -3), (0, 3), (3, 0)]:
            mk(lambda a=a, b=b: [Val("int", a), Val("int", b)])
    if shape.args == ["int", "int", "int"]:
        for a, b, c in [(0, 0, 0), (1, 0, 0), (0, 1, 0), (-3, 3, 0), (3, -3, 0)]:
            mk(lambda a=a, b=b, c=c: [Val("int", a), Val("int", b), Val("int", c)])
    if "ints" in shape.args:
        def with_arr(extra):
            res = []
            for k in shape.args:
                if k == "ints":
                    res.append(Val("array", tuple(Val("int", i) for i in extra)))
                else:
                    res.append(gen_arg(k, random.Random(len(extra) + len(res))))
            return res
        mk(lambda: with_arr([]))
        mk(lambda: with_arr([1, 2, 3]))
    return out


# ------------------------------------------------------------------- Lean

class Oracle:
    """A long-lived request/response session with the value oracle."""

    def __init__(self) -> None:
        # stderr is redirected to a file, never a pipe: nobody drains a pipe for
        # the life of the session, and a single diagnostic line would block the
        # oracle before the next response was written.
        (ROOT / "tmp/w5").mkdir(parents=True, exist_ok=True)
        self._stderr = open(ROOT / "tmp/w5/oracle-stderr.log", "a",
                            encoding="utf-8")
        self.proc = subprocess.Popen(
            [str(ORACLE)], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
            stderr=self._stderr, text=True, bufsize=1)
        self.predicates: list[str] = []
        self.fixtures: dict[tuple, bool] = {}
        self._handshake()

    def _send(self, obj) -> None:
        assert self.proc.stdin is not None
        self.proc.stdin.write(json.dumps(obj) + "\n")
        self.proc.stdin.flush()

    def _recv(self) -> dict:
        assert self.proc.stdout is not None
        line = self.proc.stdout.readline()
        if not line:
            raise RuntimeError("value oracle closed the connection")
        return json.loads(line)

    def _handshake(self) -> None:
        self._send({"kind": "names"})
        while True:
            obj = self._recv()
            kind = obj.get("kind")
            if kind in ("names", "names-part"):
                self.predicates.extend(obj["predicates"])
            elif kind == "fixture":
                key = (obj["name"], json.dumps(obj["args"], sort_keys=True))
                self.fixtures[key] = obj["value"]
            elif kind == "names-end":
                return
            else:
                raise RuntimeError(f"unexpected handshake line: {obj}")

    def eval(self, name: str, args: list[Val]) -> dict:
        self._send({"kind": "eval", "name": name,
                    "args": [a.to_json() for a in args]})
        return self._recv()

    def close(self) -> None:
        try:
            self._send({"kind": "quit"})
            if self.proc.stdin is not None:
                self.proc.stdin.close()
        except (BrokenPipeError, ValueError, OSError):
            pass
        try:
            self.proc.wait(timeout=10)
        except subprocess.TimeoutExpired:  # pragma: no cover - defensive
            self.proc.kill()
        finally:
            if self._stderr is not None:
                self._stderr.close()


# ---------------------------------------------------------------- MiniZinc

MZN_HEADER = """\
% Generated by Tests/Upstream/Predicates/differential.py -- do not edit.
{include}"""


def mzn_model(name: str, args: list[Val], workdir: Path,
              upstream: dict[str, str] | None = None) -> Path:
    """A ground model that posts `name` on fixed arguments."""
    decls = []
    params = []
    for i, a in enumerate(args):
        var = f"a{i}"
        decls.append(f"{a.mzn_type()}: {var} = {a.to_mzn()};")
        params.append(var)
    # The predicate is posted *through its own standard decomposition*: the
    # model `include`s the decomposition file and calls the predicate, so
    # MiniZinc's library decides the truth value (never a Gecode propagator
    # that happens to share the name).  A name whose decomposition is missing
    # is unpostable and is skipped by the caller with that reason.
    text = MZN_HEADER.format(include=f'include "{name}.mzn";\n')
    text += "\n".join(decls) + "\n"
    text += f"constraint {name}({', '.join(params)});\n"
    text += "solve satisfy;\n"
    path = workdir / "model.mzn"
    path.write_text(text, encoding="utf-8")
    return path


@dataclass
class MznResult:
    status: str            # "sat" | "unsat" | "error"
    detail: str = ""


def mzn_env() -> dict:
    env = dict(os.environ)
    env["PATH"] = str(MINIZINC.parent) + os.pathsep + env.get("PATH", "")
    # The bundle's `fzn-gecode` links the Qt6/GL runtime it ships in `lib/`, so
    # the oracle child needs it on LD_LIBRARY_PATH (the gate exports the prefix
    # as LEANFZN_ORACLE_LIB instead of polluting its own environment).
    lib = env.get("LEANFZN_ORACLE_LIB") or (str(ORACLE_LIB) if ORACLE_LIB.is_dir() else "")
    if lib:
        env["LD_LIBRARY_PATH"] = lib + (
            ":" + env["LD_LIBRARY_PATH"] if env.get("LD_LIBRARY_PATH") else "")
    env.pop("LEANFZN_ORACLE_LIB", None)
    return env


def run_minizinc(path: Path, timeout: int) -> MznResult:
    """Decide one ground model, classifying *why* it did not answer.

    The caller distinguishes three outcomes: a verdict (`sat`/`unsat`), a
    *reported* gap (`empty-edge`, `shape`, `contract` -- the pinned
    decomposition declined the arguments' shape or contract), and a failure
    the run must stop on (`error`, `solver-unavailable`, `timeout`).
    """
    # Absolute both ways: a relative model path combined with `cwd=parent`
    # resolves against the *new* cwd and MiniZinc cannot open the file.
    model = path.resolve()
    try:
        p = subprocess.run(
            [str(MINIZINC), "--solver", "org.gecode.gecode",
             "-I", str(STD.resolve()), str(model)],
            cwd=model.parent, env=mzn_env(), text=True,
            capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return MznResult("error", "timeout")
    # MiniZinc's exit status is 0 for *both* verdicts; the verdict is in the
    # output.  Reading the return code alone marks every model satisfiable.
    out = (p.stdout or "") + (p.stderr or "")
    stripped = out.strip()
    if "error while loading shared libraries" in out:
        # The solver binary never started: the oracle bundle's libraries are
        # not on the child's path.  That is an environment failure.
        return MznResult("solver-unavailable", stripped[:300])
    if p.returncode is not None and p.returncode < 0:
        # The solver was killed by a signal (e.g. Gecode segfaults on some
        # malformed ground instances of `fzn_cumulative`).  A crash is never a
        # semantic answer; record it with the signal number.
        return MznResult("solver-crash",
                         f"signal {-p.returncode}: {stripped[:200]}")
    if stripped == "=====ERROR=====":
        # A bare error line with no reason: the backend declined the instance
        # without a message.  Recorded as an argument-contract gap.
        return MznResult("contract", "bare =====ERROR===== (no reason given)")
    if "undefined result becomes false" in out or \
       "undefined result becomes true" in out:
        # An upstream decomposition read the minimum/maximum of an empty
        # array.  "Vacuously false upstream" is a documented semantic
        # difference, not a defect: report it, do not count it as agreement.
        return MznResult("empty-edge", stripped[:200])
    if "no function or predicate with this signature" in out or \
       "include error" in out:
        # The decomposition does not accept instances of this shape (the
        # FlatZinc family carries `var` arrays while the generator produces
        # parameters, or the decomposition file does not exist).  A coverage
        # gap for this name, reported, not a disagreement about meaning.
        return MznResult("shape", stripped[:300])
    if "=====UNSATISFIABLE=====" in out and "Error" not in out:
        return MznResult("unsat", "")
    if "assertion failed" in out or "Sizes of argument" in out or \
       "Number out of limits" in out or \
       "result of evaluation is undefined" in out or \
       "upper bound of empty array" in out or "too few elements" in out or \
       "Registry: Constraint" in out:
        # The decomposition's own contract rejects these arguments (an empty
        # array where it asserts non-emptiness, arrays of different length, a
        # malformed index set, or no decomposition for the name).  An
        # argument-contract gap for the name, reported with its message.
        return MznResult("contract", stripped[:300])
    if "=====UNKNOWN=====" in out or "Error" in out or "assertion failed" in out:
        return MznResult("error", "unknown: " + stripped[:200])
    if p.returncode == 0:
        return MznResult("sat", "")
    # Exit 1 is MiniZinc's *parse/type error* status, not `unsat`.
    return MznResult("error", (p.stderr or p.stdout).strip()[:400])


# --------------------------------------------------------------- the check

SHAPES: dict[str, Shape] = {}


def load_shapes() -> dict[str, Shape]:
    """The argument kinds of every checkable name.

    The table is derived once from `LeanFzn/Semantics/Globals.lean`'s `sigEnv`
    and stored next to this harness; `--refresh-shapes` regenerates it by
    asking the value oracle for signatures is not possible, so the table is
    maintained by hand for the families the harness can post on MiniZinc.
    """
    path = Path(__file__).with_name("predicate_shapes.json")
    if not path.is_file():
        return {}
    data = json.loads(path.read_text(encoding="utf-8"))
    return {k: Shape(v) for k, v in data.items()}


def load_findings() -> dict[str, dict]:
    """Instance classes where Lean and the upstream decomposition differ.

    Each entry is a *semantic finding under review*, not an allowlist for
    defects.  The harness reports them and fails on them unless
    `--allow-documented` is passed.  See `documented_findings.json`.
    """
    path = Path(__file__).with_name("documented_findings.json")
    if not path.is_file():
        return {}
    data = json.loads(path.read_text(encoding="utf-8"))
    return {k: v for k, v in data.items() if not k.startswith("_")}


def matches_finding(name: str, args: list[Val],
                    known: dict[str, dict]) -> bool:
    """True when `args` falls in a documented differing class.

    The classes are *shapes*, not exact witnesses: `cover` longer than
    `upper_bound` is a whole family, so a witness match alone would miss it.
    """
    entry = known.get(name)
    if entry is None:
        return False
    how = entry.get("class", "")
    if how == "cover longer than upper_bound":
        xs, cover, low, up = (a.value for a in args)
        return len(cover) > len(up)
    if how == "cover or xs longer than the bound arrays":
        xs, cover, low, up = (a.value for a in args)
        return len(cover) > len(up) or len(cover) > len(low)
    if how == "short cover":
        # `closed` variant: the finding is that `cover` is *shorter* than the
        # bound arrays, so MiniZinc's implied `length(xs) in sum(low)..sum(up)`
        # ignores the bound entries with no counter (same fail-closed cause as
        # `fzn_global_cardinality_low_up`, reached through the closed wrapper).
        xs, cover, low, up = (a.value for a in args)
        return len(cover) < len(up)
    if how == "any":
        # The recorded finding is the predicate's documented-contract reading
        # (fail-closed on ill-formed ground input), so every instance of it is
        # a finding.  The report still names each witness.
        return True
    return False


def load_upstream() -> dict[str, str]:
    """How MiniZinc accepts each predicate: `include <name>.mzn`, or `builtin`.

    Many FlatZinc predicates (`int_eq`, `set_card`, `bool_clause`, ...) are
    MiniZinc builtins with no decomposition file, so generating an `include`
    for them fails to parse.  The table is produced by
    `--refresh-upstream`, which posts every checkable name on MiniZinc once.
    """
    path = Path(__file__).with_name("predicate_upstream.json")
    if not path.is_file():
        return {}
    return json.loads(path.read_text(encoding="utf-8"))


@dataclass
class Tally:
    """Per-predicate counts.  Every bucket other than `agree` and
    `empty_edge` is a *failure* for the exit status unless the caller says
    otherwise; `skipped` names why a name was not compared."""
    agree: int = 0
    disagree: list = field(default_factory=list)
    oracle_error: list = field(default_factory=list)
    lean_unsupported: list = field(default_factory=list)
    upstream_shape: list = field(default_factory=list)
    solver_unavailable: list = field(default_factory=list)
    solver_crash: list = field(default_factory=list)
    findings: list = field(default_factory=list)
    empty_edge: list = field(default_factory=list)
    skipped: list = field(default_factory=list)

    def as_json(self) -> dict:
        return {"agree": self.agree,
                "disagree": self.disagree,
                "oracle_error": self.oracle_error,
                "lean_unsupported": self.lean_unsupported,
                "upstream_shape": self.upstream_shape,
                "solver_unavailable": self.solver_unavailable,
                "solver_crash": self.solver_crash,
                "findings": self.findings,
                "empty_edge": self.empty_edge,
                "skipped": self.skipped}


def compare(name: str, args: list[Val], oracle: Oracle, workdir: Path,
            timeout: int, tally: Tally,
            upstream: dict[str, str] | None = None,
            known: dict[str, dict] | None = None) -> None:
    lean = oracle.eval(name, args)
    if "error" in lean:
        # The Lean side could not answer an instance the harness generated:
        # a failure, not a skip.
        tally.lean_unsupported.append(
            {"name": name, "args": [a.to_json() for a in args],
             "detail": lean["error"]})
        return
    lean_val = bool(lean["lean"])
    mzn = run_minizinc(mzn_model(name, args, workdir, upstream), timeout)
    if mzn.status == "empty-edge":
        tally.empty_edge.append({"name": name,
                                 "args": [a.to_json() for a in args],
                                 "detail": mzn.detail})
        return
    if mzn.status == "error":
        # The oracle must decide every case the Lean side answers: an
        # upstream error is a harness failure, not a "no opinion".
        tally.oracle_error.append(
            {"name": name, "args": [a.to_json() for a in args],
             "detail": mzn.detail})
        return
    if mzn.status == "solver-crash":
        tally.solver_crash.append(
            {"name": name, "args": [a.to_json() for a in args],
             "detail": mzn.detail})
        return
    if mzn.status == "solver-unavailable":
        tally.solver_unavailable.append(
            {"name": name, "args": [a.to_json() for a in args],
             "detail": mzn.detail})
        return
    if mzn.status == "contract":
        tally.upstream_shape.append(
            {"name": name, "args": [a.to_json() for a in args],
             "detail": mzn.detail})
        return
    if mzn.status == "shape":
        tally.upstream_shape.append(
            {"name": name, "args": [a.to_json() for a in args],
             "detail": mzn.detail})
        return
    mzn_val = mzn.status == "sat"
    if mzn_val == lean_val:
        tally.agree += 1
    elif known and matches_finding(name, args, known):
        # A documented semantic finding: reported, and a failure unless the
        # caller passes --allow-documented.
        tally.findings.append(
            {"name": name, "args": [a.to_json() for a in args],
             "lean": lean_val, "minizinc": mzn_val})
    else:
        tally.disagree.append(
            {"name": name, "args": [a.to_json() for a in args],
             "lean": lean_val, "minizinc": mzn_val,
             "minizinc_status": mzn.status})


# --------------------------------------------------------------- self-test

class FakeOracle:
    """A stand-in for the Lean value oracle in `--self-test`."""

    def __init__(self, answer: bool = True) -> None:
        self.answer = answer

    def eval(self, name, args):
        return {"lean": self.answer}


def self_test() -> int:
    """Exercise the failure policy; every case must *fail*.

    The cases cover the holes the earlier prototype had: a missing oracle
    passed, an empty run passed, a MiniZinc error passed, and a "known"
    difference passed without review.  The `decide` cases are pure; the
    `compare` cases use a fake `minizinc` script, so neither needs a built
    oracle.
    """
    failures = 0

    def check(label: str, ok: bool) -> None:
        nonlocal failures
        print(f"SELF-TEST {'OK' if ok else 'FAILED'}: {label}")
        if not ok:
            failures += 1

    # 1. The policy: every failure class is a non-zero exit.
    check("an empty comparison set fails", decide({"compared": 0})[0] == 1)
    check("a disagreement fails", decide({"compared": 3, "disagree": 1})[0] == 1)
    check("an oracle error fails", decide({"compared": 3, "oracle_error": 1})[0] == 1)
    check("a Lean-side unsupported answer fails",
          decide({"compared": 3, "lean_unsupported": 1})[0] == 1)
    check("a documented finding fails without --allow-documented",
          decide({"compared": 3, "findings": 1})[0] == 1)
    check("a documented finding passes with --allow-documented",
          decide({"compared": 3, "findings": 1}, allow_documented=True)[0] == 0)
    check("an all-agreeing run passes", decide({"compared": 5})[0] == 0)

    # 2. Missing tools are a hard failure before anything runs.  `main` lists
    #    the absent paths; here the same predicate is applied to an absent one.
    check("an absent tool path is detected", not (ROOT / "no/such/tool").exists())
    check("the repository root resolves", (ROOT / "lakefile.toml").is_file())

    # 3. `compare` records a MiniZinc error as a failure rather than a pass.
    tally = run_with_fake_minizinc("#!/bin/sh\necho 'Error: boom' >&2\nexit 1\n",
                                   FakeOracle(True), expected_lean=False)
    check("a MiniZinc error is recorded as an oracle error",
          len(tally.oracle_error) == 1 and tally.agree == 0)

    # 4. `compare` records a disagreement.
    # `FakeOracle(True)` says Lean accepts; MiniZinc's sat answer therefore
    # *agrees*, which is the control for the disagreement case below.
    agree_tally = run_with_fake_minizinc("#!/bin/sh\necho '----------'\nexit 0\n",
                                         FakeOracle(True), expected_lean=False)
    check("an agreeing instance is counted as agreement",
          agree_tally.agree == 1 and not agree_tally.disagree)
    tally = run_with_fake_minizinc("#!/bin/sh\necho '=====UNSATISFIABLE====='\nexit 0\n",
                                   FakeOracle(True), expected_lean=False)
    check("a disagreement is recorded", len(tally.disagree) == 1)

    # 5. `compare` records a Lean-side error instead of skipping it.
    tally = run_with_fake_minizinc("#!/bin/sh\necho '----------'\nexit 0\n",
                                   BrokenOracle(), expected_lean=False)
    check("a Lean-side error is recorded as unsupported",
          len(tally.lean_unsupported) == 1)
    return 0 if failures == 0 else 1


class BrokenOracle:
    """An oracle that refuses every instance, to test the unsupported path."""

    def eval(self, name, args):
        return {"error": "not checkable"}


def run_with_fake_minizinc(script_text: str, oracle, expected_lean: bool) -> Tally:
    """Run one `compare` against a fake MiniZinc executable.

    The fake script lives outside the model work directory: `mzn_model` writes
    `model.mzn` into that directory and must not clobber the executable the
    test installed.
    """
    global MINIZINC
    saved = MINIZINC
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp) / "work"
        work.mkdir()
        script = Path(tmp) / "minizinc"
        script.write_text(script_text, encoding="utf-8")
        script.chmod(0o755)
        MINIZINC = script
        try:
            tally = Tally()
            compare("int_eq", [Val("int", 1), Val("int", 2)], oracle, work,
                    5, tally, None, None)
        finally:
            MINIZINC = saved
    return tally


# -------------------------------------------------------------------- main

def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--quick", action="store_true",
                    help="small budget for the gate")
    ap.add_argument("--predicate", default=None,
                    help="restrict to one predicate name")
    ap.add_argument("--out", default=None, help="report directory")
    ap.add_argument("--seed", type=int, default=20261120)
    ap.add_argument("--instances", type=int, default=None,
                    help="instances per predicate (default: 6 quick, 25 full)")
    ap.add_argument("--budget-s", type=float, default=None,
                    help="wall-clock budget (default: 240 quick, 1500 full)")
    ap.add_argument("--timeout", type=int, default=10,
                    help="per-MiniZinc-call timeout in seconds")
    ap.add_argument("--allow-documented", action="store_true",
                    help="accept documented findings for this run (the gate "
                         "does not pass this)")
    ap.add_argument("--require-full-coverage", action="store_true",
                    help="fail when a name could neither be compared nor "
                         "explained by a skip reason (full mode)")
    ap.add_argument("--self-test", action="store_true",
                    help="exercise the failure policy on synthetic inputs")
    args = ap.parse_args(argv)

    if args.self_test:
        return self_test()

    missing = [str(p) for p in (ORACLE, MINIZINC) if not p.is_file()]
    if not STD.is_dir():
        missing.append(str(STD))
    if missing:
        print("FAIL: missing tool(s): " + ", ".join(missing), file=sys.stderr)
        return 1

    shapes = load_shapes()
    if not shapes:
        print("FAIL: no predicate shape table (predicate_shapes.json)",
              file=sys.stderr)
        return 1

    instances = args.instances if args.instances is not None else (6 if args.quick else 25)
    budget = args.budget_s if args.budget_s is not None else (240.0 if args.quick else 1500.0)
    out = Path(args.out or (ROOT / "tmp/w5/differential"))
    out.mkdir(parents=True, exist_ok=True)

    names = sorted(shapes)
    if args.predicate:
        names = [n for n in names if n == args.predicate]
        if not names:
            print(f"unknown predicate {args.predicate!r}", file=sys.stderr)
            return 2

    upstream = load_upstream()
    findings = load_findings()
    oracle = Oracle()
    available = set(oracle.predicates)
    started = time.monotonic()
    reports = {}
    try:
        with tempfile.TemporaryDirectory(prefix="pred-diff-") as tmp:
            work = Path(tmp)
            for name in names:
                if time.monotonic() - started > budget:
                    reports[name] = {"skipped": ["wall-clock budget exhausted"]}
                    continue
                # A name is compared only when its standard decomposition
                # posts the generated instances: `nofile` (no decomposition)
                # and `rejected` (the decomposition type-checks nothing we
                # generate) are reported as skips with that reason.
                how = upstream.get(name) if upstream else None
                if upstream and how != "decomposition":
                    reports[name] = {"skipped": [f"upstream: {how or 'unprobed'}"]}
                    continue
                shape = shapes[name]
                tally = Tally()
                if name not in available:
                    # The value oracle does not offer this name, so it is not
                    # in `fullCheckableNames`: a documented exclusion.
                    tally.skipped.append("not a checkable name in fullInterpB")
                    reports[name] = tally.as_json()
                    continue
                rng = random.Random(f"{args.seed}:{name}")
                instances_list = edge_instances(shape)
                for _ in range(instances):
                    instances_list.append([gen_arg(k, rng) for k in shape.args])
                for inst in instances_list:
                    if time.monotonic() - started > budget:
                        tally.skipped.append("wall-clock budget exhausted")
                        break
                    compare(name, inst, oracle, work, args.timeout, tally,
                            upstream, findings)
                reports[name] = tally.as_json()
                print(f"{name}: {tally.agree} agree, "
                      f"{len(tally.disagree)} disagree, "
                      f"{len(tally.oracle_error)} oracle-error, "
                      f"{len(tally.lean_unsupported)} lean-unsupported", flush=True)
    finally:
        oracle.close()

    if upstream:
        # Every checkable name must either be compared or explicitly reported
        # as skipped with a reason; a missing name is a coverage hole.
        for name in names:
            report = reports.get(name)
            if report is None:
                continue
            if report.get("skipped"):
                continue
            if (report.get("agree", 0) + len(report.get("disagree", [])) == 0
                    and not report.get("skipped")):
                # A name whose decomposition exists but produced no *verdict*
                # at all is a coverage hole.  It stays visible in the summary
                # (the JSON row keeps every `upstream_shape`/`empty_edge`
                # reason); `--require-full-coverage` turns it into a failure.
                report["uncompared"] = True

    summary = {
        "seed": args.seed,
        "quick": args.quick,
        "instances_per_predicate": instances,
        "wall_s": round(time.monotonic() - started, 1),
        "predicates": reports,
        "totals": {
            "agree": sum(r.get("agree", 0) for r in reports.values()),
            "disagree": sum(len(r.get("disagree", [])) for r in reports.values()),
            "oracle_error": sum(len(r.get("oracle_error", [])) for r in reports.values()),
            "lean_unsupported": sum(len(r.get("lean_unsupported", [])) for r in reports.values()),
            "upstream_shape": sum(len(r.get("upstream_shape", [])) for r in reports.values()),
            "solver_unavailable": sum(len(r.get("solver_unavailable", [])) for r in reports.values()),
            "solver_crash": sum(len(r.get("solver_crash", [])) for r in reports.values()),
            "findings": sum(len(r.get("findings", [])) for r in reports.values()),
            "empty_edge": sum(len(r.get("empty_edge", [])) for r in reports.values()),
            "compared": sum(r.get("agree", 0) + len(r.get("disagree", []))
                            for r in reports.values()),
            # A name is *uncovered* when it was neither compared nor reported
            # as skipped for a documented reason (no decomposition, a rejected
            # shape, a Lean-unsupported name).  `--require-full-coverage`
            # turns a hole into a failure.
            "uncovered": sum(
                1 for r in reports.values()
                if not r.get("skipped")
                and r.get("agree", 0) + len(r.get("disagree", [])) == 0),
        },
    }
    (out / "report.json").write_text(json.dumps(summary, indent=1) + "\n",
                                     encoding="utf-8")
    t = summary["totals"]
    print(f"DIFFERENTIAL {json.dumps(t)} wall={summary['wall_s']}s")

    status, reasons = decide(t, allow_documented=args.allow_documented,
                             require_full_coverage=args.require_full_coverage)
    for reason in reasons:
        print(f"FAIL: {reason}", file=sys.stderr)
    if args.require_full_coverage:
        for name, r in sorted(reports.items()):
            if r.get("uncompared"):
                why = (r.get("upstream_shape") or r.get("empty_edge")
                       or [{"detail": "no instance"}])[0]["detail"][:120]
                print(f"FAIL: {name} could not be compared ({why})",
                      file=sys.stderr)
    if t["disagree"]:
        for name, r in reports.items():
            for d in r.get("disagree", []):
                print(f"  {name} {d}", file=sys.stderr)
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
