#!/usr/bin/env python3
"""Lean side of the G-series assumption tests (W5 milestone 3).

`Tests/Upstream/assumptions/` holds ground MiniZinc models whose `output`
prints the *evaluated* value of a construct; `expected.txt` records what
MiniZinc 2.10.1 printed.  That is the upstream evidence for the G2/G4/G5/G6
assumptions.  This script closes the other half of the comparison: it runs
each model's arguments through LeanFzn's own interpreter (the value oracle,
`tests_upstream_values`) and checks that Lean agrees with the recorded result.

How the two sides are tied together:

* for every model, `GROUPS` below names the Lean predicate and the ground
  arguments that correspond to the *evaluated* MiniZinc expression;
* `EQUALITY_CASES` states, per model, the arithmetic identity that the model
  prints (e.g. `int_div(-7, 2) = -3`).  The harness evaluates the left-hand
  side with Lean and requires it to equal the recorded right-hand side.
  An identity whose Lean evaluation is `false` is a **failure** — that is
  exactly the case the assumption documents;
* the "fails closed" models (`int_div_zero`, `int_pow_zero_negative`,
  `element_nonshifted_shift`) require Lean to *reject* the instance.

Exit status: 0 when every case agrees, 1 otherwise (including a missing
oracle, which is never a skip).
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
ORACLE = ROOT / ".lake/build/bin/tests_upstream_values"
PREDICATES = Path(__file__).resolve().parents[1] / "Predicates"

sys.path.insert(0, str(PREDICATES))
from differential import Oracle, Val  # noqa: E402


def I(n: int) -> Val:  # noqa: N802 - terse case table
    return Val("int", n)


def S(*xs: int) -> Val:
    return Val("array", tuple(Val("int", x) for x in xs))


def SET(*xs: int) -> Val:
    return Val("set", tuple(sorted(xs)))


# (model, assumption, [(lean predicate, args, expected Lean answer)])
CASES: list[tuple[str, str, list[tuple[str, list[Val], bool]]]] = [
    # G2: truncated int_div / int_mod, both signs, and the 1/2 -> 0 cases the
    # model prints.
    ("int_div.mzn", "G2", [
        ("int_div", [I(-7), I(2), I(-3)], True),
        ("int_div", [I(-7), I(-2), I(3)], True),
        ("int_div", [I(7), I(2), I(3)], True),
        ("int_div", [I(7), I(-2), I(-3)], True),
        ("int_div", [I(13), I(5), I(2)], True),
        ("int_div", [I(-13), I(5), I(-2)], True),
        ("int_div", [I(13), I(-5), I(-2)], True),
        ("int_div", [I(-13), I(-5), I(2)], True),
        ("int_div", [I(1), I(2), I(0)], True),
        ("int_div", [I(-1), I(2), I(0)], True),
    ]),
    ("int_mod.mzn", "G2", [
        ("int_mod", [I(-7), I(-2), I(-1)], True),
        ("int_mod", [I(-13), I(5), I(-3)], True),
        ("int_mod", [I(-13), I(-5), I(-3)], True),
        ("int_mod", [I(7), I(2), I(1)], True),
    ]),
    # G2 zero divisor: MiniZinc rejects the evaluation; Lean answers false.
    ("int_div_zero.mzn", "G2", [
        ("int_div", [I(-7), I(0), I(0)], False),
        ("int_div", [I(-7), I(0), I(1)], False),
    ]),
    # G4: int_pow corner exponents.
    ("int_pow.mzn", "G4", [
        ("int_pow", [I(0), I(0), I(1)], True),
        ("int_pow", [I(-1), I(0), I(1)], True),
        ("int_pow", [I(3), I(2), I(9)], True),
        ("int_pow", [I(-3), I(2), I(9)], True),
        ("int_pow", [I(1), I(-1), I(1)], True),
        ("int_pow", [I(-1), I(-1), I(-1)], True),
        ("int_pow", [I(2), I(-1), I(0)], True),
        ("int_pow", [I(-7), I(-2), I(0)], True),
    ]),
    # G4: 0 ^ negative is excluded.
    ("int_pow_zero_negative.mzn", "G4", [
        ("int_pow", [I(0), I(-1), I(0)], False),
        ("int_pow", [I(0), I(-1), I(1)], False),
    ]),
    # G5: lexicographic set comparison (sorted, deduplicated elements).
    ("set_le_lt.mzn", "G5", [
        ("set_le", [SET(1, 2), SET(1, 3)], True),
        ("set_le", [SET(1, 2), SET(1, 2)], True),
        ("set_lt", [SET(1, 2), SET(1, 2)], False),
        ("set_lt", [SET(1, 2), SET(1, 3)], True),
    ]),
    ("set_le_lt_duplicates.mzn", "G5", [
        ("set_le", [SET(1, 1, 2), SET(1, 2)], True),
        ("set_le", [SET(2, 1), SET(1, 2)], True),
    ]),
    # G6: the nonshifted element variants on 1..n arrays.
    ("element_nonshifted.mzn", "G6", [
        ("array_var_int_element_nonshifted", [I(2), S(10, 20, 30), I(20)], True),
        ("array_var_bool_element_nonshifted", [I(1), Val("array", (
            Val("bool", True), Val("bool", False))), Val("bool", True)], True),
    ]),
    # G6: only 1..n is admitted, so a shifted index fails closed.
    ("element_nonshifted_shift.mzn", "G6", [
        ("array_var_int_element_nonshifted", [I(0), S(10, 20, 30), I(10)],
         False),
        ("array_var_int_element_nonshifted", [I(4), S(10, 20, 30), I(10)],
         False),
    ]),
]


def recorded_models() -> set[str]:
    """The models `expected.txt` actually records (so the table cannot drift)."""
    text = (Path(__file__).resolve().parent / "expected.txt").read_text(
        encoding="utf-8")
    return {line.strip()[4:-4].strip()
            for line in text.splitlines()
            if line.startswith("=== ") and line.rstrip().endswith(" ===")}


def main(argv: list[str]) -> int:
    if not ORACLE.is_file():
        print(f"FAIL: value oracle missing: {ORACLE}", file=sys.stderr)
        return 1
    recorded = recorded_models()
    table = {model for model, _, _ in CASES}
    missing = sorted(recorded - table)
    extra = sorted(table - recorded)
    failures = 0
    if missing:
        print(f"FAIL: recorded models without a Lean case: {missing}",
              file=sys.stderr)
        failures += 1
    for model in extra:
        print(f"FAIL: a Lean case names a model expected.txt does not record: "
              f"{model}", file=sys.stderr)
        failures += 1

    oracle = Oracle()
    try:
        checked = 0
        for model, assumption, cases in CASES:
            if model not in recorded:
                continue
            for name, args, want in cases:
                answer = oracle.eval(name, args)
                if "error" in answer:
                    print(f"FAIL: {model} ({assumption}): {name} "
                          f"{[a.to_json() for a in args]} -> {answer['error']}",
                          file=sys.stderr)
                    failures += 1
                    continue
                got = bool(answer["lean"])
                checked += 1
                if got != want:
                    print(f"FAIL: {model} ({assumption}): {name} "
                          f"{[a.to_json() for a in args]} -> Lean {got}, "
                          f"recorded upstream reading requires {want}",
                          file=sys.stderr)
                    failures += 1
    finally:
        oracle.close()

    print(json.dumps({"models": len(recorded), "cases_checked": checked,
                      "failures": failures}))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
