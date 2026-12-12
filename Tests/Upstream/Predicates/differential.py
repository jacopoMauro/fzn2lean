#!/usr/bin/env python3
"""Per-predicate differential test: LeanFzn's `fullInterpB` vs MiniZinc.

For each admitted name this harness

1. generates small ground instances (scalars in about -3..3, arrays of
   length 0..3, sets over a small universe) plus the documented edge cases
   (empty arrays, mismatched lengths, duplicates, invalid indices);
2. asks LeanFzn for its value through the value oracle
   (`tests_upstream_values`, `Tests/Upstream/Predicates/ValueOracle.lean`),
   which calls the real `fullInterpB`;
3. asks MiniZinc 2.11.0 for the *upstream* truth value by posting the
   predicate on a fully ground model that `include`s its own decomposition
   (`<name>.mzn`) and the std set decomposition (`nosets.mzn`), compiled
   with `-G std`, so the std library decides it (GC1 of
   `specification/flatzinc_specification_assumptions.md`) -- never a
   solver-native propagator or a solver library override that happens to
   share the name.  A name whose decomposition is missing, or rejects the
   ground shape, is reported as a skip with the reason.  A call LeanFzn's
   well-formedness gate rejects (GC2) is not sent to MiniZinc: it is a
   `lean_malformed` skip, and in `--solver-verdict` mode `leanfzn solve` must
   reject it with exit 2;
4. records every agreement, disagreement, oracle error and reported gap in a
   JSON report under `tmp/`.

Usage
-----
    python3 Tests/Upstream/Predicates/differential.py --quick
    python3 Tests/Upstream/Predicates/differential.py --predicate int_eq
    python3 Tests/Upstream/Predicates/differential.py --instances 25 --out tmp/w5/full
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
from functools import lru_cache
import itertools
import json
import os
import random
import re
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from differential_policy import decide  # noqa: E402
import documented_findings as dfindings  # noqa: E402
from documented_findings import ClassError  # noqa: E402

ROOT = Path(__file__).resolve().parents[3]


def _tool_path(env: str, default: Path) -> Path:
    """An explicit tool path for a checkout without its own `.lake`.

    The environment override keeps the default build-tree layout unchanged but
    lets a caller point the harness (and the unit tests) at an already-built
    binary or oracle bundle in another checkout, without sharing a `.lake`
    symlink.
    """
    value = os.environ.get(env)
    return Path(value) if value else default


ORACLE = _tool_path("LEANFZN_DIFF_ORACLE",
                    ROOT / ".lake/build/bin/tests_upstream_values")
LEANFZN = _tool_path("LEANFZN_DIFF_LEANFZN",
                     ROOT / ".lake/build/bin/leanfzn")
STD = _tool_path("LEANFZN_DIFF_STD",
                 ROOT / "tmp/oracles/minizinc/share/minizinc/std")
# The pinned bundle's solver-specific decomposition directory.  MiniZinc
# prefers `<share>/<solver>/<name>.mzn` over `std/<name>.mzn`, so a name whose
# body the solver *differs from* std may answer through a solver rewrite.
SOLVER_DIR = _tool_path("LEANFZN_DIFF_SOLVER_DIR",
                        ROOT / "tmp/oracles/minizinc/share/minizinc/gecode")
MINIZINC = _tool_path("LEANFZN_DIFF_MINIZINC",
                      ROOT / "tmp/oracles/minizinc/bin/minizinc")
ORACLE_LIB = _tool_path("LEANFZN_DIFF_ORACLE_LIB",
                        ROOT / "tmp/oracles/minizinc/lib")
# The decomposition applies `<share>/<solver>/<name>.mzn` for the posted solver.
GECODE = "org.gecode.gecode"
# The reference library: Gecode only executes the primitive FlatZinc builtins
# the std decompositions flatten to.  `-G std` replaces Gecode's own library
# (its `gecode/*.mzn` overrides and native globals), and `nosets.mzn` replaces
# the native set builtins (Gecode's `set_lt`/`set_le` reverse the documented
# order; `specification/bug_minizinc.md`, item 3).
REFERENCE_FLAGS = ("-G", "std")
# A backend whose library has *no* solver rewrite for the finding names, so it
# decides a ground model through the documented `std/<name>.mzn`.  Used only to
# attribute a MiniZinc/Gecode disagreement: if the documented formula agrees
# with Lean, the Gecode verdict was its own rewrite, not the pinned meaning.  If
# it agrees with Gecode instead, the disagreement is real and stays a
# disagreement.
DOCUMENTED_SOLVER = "org.chuffed.chuffed"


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


def value_indexed_instances(name: str, rng: random.Random,
                            count: int) -> list[list[Val]]:
    """`fzn_sum_set` instances whose `selected` is a subset of its `values`.

    The documented `fzn_sum_set(values, weights, selected, total)` reads
    `weights[j]` where `selected` is a set of **values** (`values[j] in
    selected`), so a random set from the small universe is often "the empty or
    malformed index set" and the pinned Gecode rewrite (which sums over the
    *indices* in the set) answers for a different predicate.  These instances
    keep `values` a permutation-free `1..n` (the only shape where the rewrite
    and the documented formula coincide) and pick `selected` from those values,
    with `total` right *and* off by one so both verdicts occur.

    Group 4 (a `selected` that is *not* a subset of the values) is **added**,
    not replaced: those instances are the honest comparison of the documented
    formula with LeanFzn on a plain set of values, and half of them are
    `total`-correct so a pass is not guaranteed by the rewrite.  They are also
    the instances the solver-rewrite confirmation path (`compare`'s
    `confirmed=`) is exercised on, so `--quick` keeps covering it.  Any name
    other than `fzn_sum_set` gets no extra instances here.
    """
    if name != "fzn_sum_set":
        return []
    out = []
    for _ in range(count):
        n = rng.randint(0, 3)
        values = [rng.randint(1, max(n, 1)) for _ in range(n)]
        weights = [rng.randint(-2, 3) for _ in range(n)]
        chosen = [i for i in range(1, n + 1) if rng.random() < 0.5]
        total = (sum(weights[i - 1] for i in chosen if i <= n)
                 + rng.choice([0, 0, 1, -1]))
        out.append([
            Val("array", tuple(Val("int", x) for x in values)),
            Val("array", tuple(Val("int", x) for x in weights)),
            Val("set", tuple(chosen)), Val("int", total)])
    # Group 4: `selected` outside `1..n` -- a plain set of *values*, exactly what
    # the documented formula reads.  Half are `total`-correct so the verdict is
    # not decided by the Gecode rewrite alone.
    for _ in range(count):
        n = rng.randint(1, 3)
        values = [rng.randint(0, 3) for _ in range(n)]
        weights = [rng.randint(-2, 3) for _ in range(n)]
        chosen = sorted({rng.randint(-2, n + 2) for _ in range(rng.randint(0, 3))})
        documented = sum(weights[j] for j in range(n) if values[j] in chosen)
        total = documented if rng.random() < 0.5 else documented + rng.choice([1, -1])
        out.append([
            Val("array", tuple(Val("int", x) for x in values)),
            Val("array", tuple(Val("int", x) for x in weights)),
            Val("set", tuple(chosen)), Val("int", total)])
    return out


# ------------------------------------------------ C2 structured families
#
# The 15 names whose standard decomposition takes `var` arrays or a 2-D
# matrix cannot be covered by independent random scalars: a random `Q`/`S`
# never matches the transition matrix length, and a random flat list is not a
# matrix.  These generators build small *well-typed* machines, tables, lex
# chains and boxes, with both accepting and rejecting instances so a name is
# not covered by an all-true or all-false sample.  Every value is a plain
# Python value; `structured_instances` converts it to the oracle dialect.

_REGULAR_WORDS = ([], [1], [2], [1, 1], [2, 1], [1, 2], [3], [0])


def _regular_cases() -> list[list]:
    """`(xs, Q, S, d, q0, F)` for small DFAs, accepting and rejecting."""
    machines = [
        (1, 1, [1], 1, {1}),
        (2, 2, [1, 2, 2, 1], 1, {2}),
        (2, 2, [1, 2, 2, 1], 1, {1}),
        (3, 2, [2, 0, 3, 1, 1, 2], 1, {2, 3}),
        (2, 3, [1, 2, 3, 2, 1, 2], 2, {1}),
        (0, 0, [], 0, {0}),
    ]
    return [[w, q, s, d, q0, set(f)]
            for q, s, d, q0, f in machines for w in _REGULAR_WORDS]


def _nfa_cases() -> list[list]:
    """`(xs, Q, S, d, q0, F)` for small NFAs, accepting and rejecting."""
    machines = [
        (1, 1, [{1}], 1, {1}),
        (2, 2, [{1}, {1, 2}, {2}, {}], 1, {2}),
        (2, 2, [{2}, {1}, {1, 2}, {}], 2, {1, 2}),
        (3, 2, [{1, 2}, {2}, {3}, {1}, {1, 2, 3}, {}], 1, {3}),
        (0, 0, [], 0, {0}),
    ]
    return [[w, q, s, [set(z) for z in d], q0, set(f)]
            for q, s, d, q0, f in machines for w in _REGULAR_WORDS]


def _cost_regular_cases() -> list[list]:
    """`(xs, Q, S, d, q0, F, cost, total)` with right and wrong totals."""
    specs = [
        # Q, S, d, q0, F, cost; then (word, total).
        (2, 2, [1, 2, 2, 1], 1, {2}, [1, 0, 0, 1],
         [([], 0), ([], 1), ([2], 0), ([2], 1), ([1, 2], 1), ([1, 2], 2),
          ([2, 1], 0), ([2, 1], 3), ([3], 0), ([1, 1], 2)]),
        (1, 1, [1], 1, {1}, [3],
         [([], 0), ([], 3), ([1], 3), ([1], 2), ([1, 1], 6), ([1, 1], 5)]),
        (3, 2, [2, 3, 1, 1, 2, 1], 1, {1}, [1, 2, 3, 4, 5, 6],
         [([], 0), ([1], 3), ([2], 4), ([1, 2], 9), ([2, 1], 9),
          ([1, 1], 7), ([3], 0)]),
        (0, 0, [], 0, {0}, [],
         [([], 0), ([], 1), ([1], 0)]),
    ]
    out = []
    for q, s, d, q0, f, cost, words in specs:
        for w, total in words:
            out.append([w, q, s, d, q0, set(f), cost, total])
    return out


def _table_cases() -> list[list]:
    """`(xs, tuples)` matrices, with the tuple present, absent and duplicated."""
    tables = [
        (2, [[1, 2], [3, 4]], [[1, 2], [3, 4], [1, 3], [2, 1], [0, 0]]),
        (2, [[1, 2], [2, 1], [1, 2]], [[1, 2], [2, 1], [2, 3]]),
        (3, [[1, 2, 3], [3, 2, 1], [1, 3, 2]],
         [[1, 2, 3], [3, 2, 1], [1, 3, 2], [1, 2, 2], [0, 0, 0]]),
        (1, [[1], [2], [1], [3]], [[1], [2], [3], [4]]),
        (2, [], [[1, 2], [0, 0]]),
        (2, [[-1, 0], [0, -1], [5, 5]],
         [[-1, 0], [0, -1], [5, 5], [5, 4], [0, 0]]),
        (2, [[1, 2], [3, 4], [5, 6], [7, 8]],
         [[1, 2], [7, 8], [1, 8], [2, 1]]),
    ]
    out = [[xs, [z for row in tuples for z in row]] for _n, tuples, xss in tables
           for xs in xss]
    out.append([[], []])
    return out


def _gcc_cases() -> list[list]:
    """`(xs, cover, count)`, with exact, short and duplicate-cover counts."""
    specs = [
        ([1, 1, 2], [1, 2], [2, 1]),
        ([1, 1, 2], [1, 2], [1, 1]),
        ([1, 2, 3], [1, 2, 3], [1, 1, 1]),
        ([1, 2, 3], [1, 2], [1, 1]),
        ([1, 2, 3], [1, 2], [1]),
        ([1, 2, 3], [1, 2], [1, 1, 1]),
        ([1, 2], [1, 2], [1, 1, 1]),
        ([1, 1], [1, 1], [2, 2]),
        ([], [], []),
        ([], [1], [0]),
        ([], [1], [1]),
        ([1, 2], [], []),
        ([1, 2], [], [0]),
        ([3, 3, 3], [1, 2], [0, 0]),
        ([3, 3, 3], [1, 2], [0, 1]),
        ([-1, 0, 1], [-1, 0, 1], [1, 1, 1]),
        ([1, 2], [2, 1], [1, 1]),
        ([1, 2], [1, 2], [0, 1]),
        ([1, 1, 1, 1], [1], [4]),
        ([1, 1, 1, 1], [1], [3]),
        ([1, 2, 3], [1, 2], [2, 2]),
        ([2, 2, 2], [2], [3]),
        ([2, 2, 2], [2], [2]),
        ([-2, -2, 0], [-2, 0], [2, 1]),
        ([0, 0], [0], [2]),
        ([0, 0], [0], [1]),
        ([1, 2, 3, 4], [4, 3, 2, 1], [1, 1, 1, 1]),
        ([1, 2, 3, 4], [4, 3, 2, 1], [1, 1, 1, 0]),
        ([1, 1, 2, 2], [1, 2], [3, 1]),
        ([5, 6, 7], [7, 6, 5], [1, 1, 1]),
        ([5, 6, 7], [7, 6, 5], [1, 1, 2]),
        ([], [1, 2], [0, 0]),
        ([1], [1, 1], [1, 0]),
        ([1], [1, 1], [1, 1]),
        ([1, 2], [1, 2, 3], [1, 1, 0]),
        ([1, 2], [1, 2, 3], [1, 1, 1]),
    ]
    return [list(map(list, (xs, cover, counts))) for xs, cover, counts in specs]


def _lex_matrices() -> list[list[list[int]]]:
    """Column-list matrices for the lex family (each inner list a column)."""
    return [
        [[1, 2], [1, 3]],
        [[1, 2], [2, 3]],
        [[2, 1], [1, 1]],
        [[2, 1], [3, 1]],
        [[1], [1]],
        [[1], [2]],
        [[2], [1]],
        [[1, 2, 3], [2, 3, 4], [3, 4, 5]],
        [[1, 2, 3], [1, 2, 4], [1, 3, 4]],
        [[1, 2], [1, 1]],
        [[1, 1], [2, 1]],
        [[], [], []],
        [[1, 1], [1, 1]],
        [[-1, 0], [0, 1]],
        [[0, 1], [-1, 0]],
        [[3, 1, 2], [3, 1, 3]],
        [[1, 2, 3], [1, 2, 3], [1, 2, 3]],
        [[1, 2, 3], [1, 2, 3], [1, 2, 4]],
        [[0], [-1]],
        [[-1], [0]],
        [[2, 2], [2, 3], [3, 3]],
        [[2, 2], [2, 3], [2, 2]],
        [[1, 0], [0, 1], [1, 1]],
        [[1, 0], [0, 0], [0, 1]],
        [[5, 6], [4, 7]],
        [[4, 7], [5, 6]],
    ]


def _orbitope_cases() -> list[list]:
    """`(matrix, kind)` with row sums 0, 1 and 2 for every `_kind` mode."""
    matrices = [
        [[1, 0], [1, 0]],
        [[1, 0], [0, 0]],
        [[1], [0]],
        [[1], [1]],
        [[1, 0], [0, 1]],
        [[0, 0], [0, 0]],
        [[1, 1], [0, 1]],
        [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
        [[1, 1, 0], [0, 1, 1]],
        [[], []],
    ]
    return [[m, kind] for m in matrices for kind in (0, 1, 2, 3)]


def _diffn_cases() -> list[list]:
    """`(box_posn, box_size)` nested row matrices, overlapping and separated."""
    def case(posn, size):
        return [posn, size]
    two = [[2, 2], [2, 2]]
    return [
        case([[0, 0], [3, 3]], two),
        case([[0, 0], [1, 1]], two),
        case([[0, 0], [0, 3]], two),
        case([[0, 0], [2, 0]], two),
        case([[0], [2]], [[2], [2]]),
        case([[0], [1]], [[2], [2]]),
        case([[0], [3]], [[2], [2]]),
        case([[0, 0], [2, 0], [4, 0]], [[2, 2], [2, 2], [2, 2]]),
        case([[0, 0], [1, 0], [2, 0]], [[2, 2], [2, 2], [2, 2]]),
        case([[0], [1], [2]], [[2], [2], [2]]),
        case([[2], [1]], [[0], [5]]),
        case([[0], [1]], [[0], [5]]),
        case([[0, 0]], [[2, 2]]),
        case([[0, 0], [-2, 0]], two),
        case([[0, 0], [0, -2]], two),
        case([[0, 0], [2, 2], [1, 1]], two),
        case([[5], [-1]], [[1], [1]]),
        case([[5], [5]], [[1], [1]]),
        # Zero-size boxes: `diffn_k` still reads the arithmetic, while
        # `diffn_nonstrict_k` frees them; the first two are separated by the
        # weak inequality, the third is not.
        case([[0], [0]], [[0], [2]]),
        case([[1], [1]], [[0], [2]]),
        case([[5], [0]], [[0], [10]]),
        # Negative size and negative origin.
        case([[0], [0]], [[-1], [1]]),
        case([[-3], [-1]], [[2], [2]]),
        # Several boxes and several axes.
        case([[0, 0], [3, 3], [6, 6]], [[2, 2], [2, 2], [2, 2]]),
        case([[0, 0], [1, 0], [0, 1]], two),
        case([[0, 0], [0, 0]], [[1, 1], [1, 1]]),
        case([[0, 0], [1, 2]], two),
        case([[0], [1], [2], [3]], [[2], [2], [2], [2]]),
        case([[0], [1], [2], [3]], [[1], [1], [1], [1]]),
    ]


def _geost_args(k, rect_size, rect_offset, shape, xs, kind,
                lower=None, upper=None) -> list:
    """Flat `(k, rect_size, rect_offset, shape, xs, kind[, lower, upper])`."""
    args = [k,
            [z for row in rect_size for z in row],
            [z for row in rect_offset for z in row],
            shape,
            [z for row in xs for z in row],
            list(kind)]
    if lower is not None:
        args += [list(lower), list(upper)]
    return args


def _geost_cases(bb: bool) -> list[list]:
    """Boxes that are separated, overlapping, in/out of bounds, and vacuous."""
    cases = [
        _geost_args(1, [[2]], [[0]], [{1}], [[0], [2]], [1, 1]),
        _geost_args(1, [[2]], [[0]], [{1}], [[0], [1]], [1, 1]),
        _geost_args(1, [[2]], [[0]], [{1}], [[0], [3]], [1, 1]),
        _geost_args(2, [[2, 2]], [[0, 0]], [{1}], [[0, 0], [2, 0]], [1, 1]),
        _geost_args(2, [[2, 2]], [[0, 0]], [{1}], [[0, 0], [1, 1]], [1, 1]),
        _geost_args(2, [[2, 2]], [[0, 0]], [{1}], [[0, 0], [0, 2]], [1, 1]),
        _geost_args(2, [[2, 1], [1, 2]], [[0, 0], [0, 0]], [{1}, {2}],
                    [[0, 0], [2, 0]], [1, 2]),
        _geost_args(2, [[2, 1], [1, 2]], [[0, 0], [0, 0]], [{1}, {2}],
                    [[0, 0], [1, 0]], [1, 2]),
        _geost_args(1, [[2]], [[-1]], [{1}], [[1], [4]], [1, 1]),
        _geost_args(1, [[2]], [[-1]], [{1}], [[1], [2]], [1, 1]),
        _geost_args(1, [[2], [2]], [[0], [0]], [{1}, {2}],
                    [[0], [2], [-2]], [1, 2, 1]),
        _geost_args(1, [[2]], [[0]], [{1}], [], []),
        _geost_args(0, [], [], [set()], [], []),
        _geost_args(1, [[2, 2]], [[0, 0]], [{1}], [[0, 0], [3, 3]], [1, 1]),
        _geost_args(2, [[2, 1]], [[0, 0]], [{1}], [[0, 0], [2, 0]], [1, 1]),
        # Two objects of the same/different kind: overlap, offset separation,
        # a row of three, negative origins and a second/third axis.
        _geost_args(1, [[2], [2]], [[0], [0]], [{1}, {2}],
                    [[0], [1]], [1, 2]),
        _geost_args(1, [[2], [1]], [[0], [5]], [{1}, {2}],
                    [[0], [0]], [1, 2]),
        _geost_args(1, [[2], [2], [2]], [[0], [0], [0]], [{1}],
                    [[0], [2], [4]], [1, 1, 1]),
        _geost_args(1, [[2], [2], [2]], [[0], [0], [0]], [{1}],
                    [[0], [1], [2]], [1, 1, 1]),
        _geost_args(2, [[2, 2]], [[0, 0]], [{1}], [[-2, -2], [0, 0]],
                    [1, 1]),
        _geost_args(2, [[2, 2]], [[0, 0]], [{1}], [[0, 0], [1, 2]],
                    [1, 1]),
        _geost_args(3, [[2, 2, 2]], [[0, 0, 0]], [{1}],
                    [[0, 0, 0], [1, 1, 2]], [1, 1]),
        # One kind selects several rectangles; a single object is vacuous.
        _geost_args(1, [[2], [1], [1]], [[0], [5], [10]],
                    [{1, 2}, {3}], [[0], [0]], [1, 2]),
        _geost_args(1, [[2], [2]], [[0], [1]], [{1, 2}], [[0]], [1]),
        _geost_args(1, [[1], [1]], [[0], [5]], [{1, 2}, {1, 2}],
                    [[0], [0]], [1, 2]),
    ]
    if not bb:
        # A single object makes upstream's pairwise loop vacuous, so an
        # out-of-range `kind` is never looked up; LeanFzn's gate rejects it
        # (the documented `fzn_geost` finding).
        return cases + [
            _geost_args(1, [[0], [-3]], [[-1]], [], [[1], [-1]], [2]),
        ]
    bound = [
        (0, 4), (1, 3), (0, 3), (0, 4), (0, 2), (0, 2), (0, 4), (0, 3),
        (0, 5), (0, 5), (0, 3), (0, 3), (0, 3), (0, 4), (0, 5),
        (0, 4), (0, 6), (0, 6), (0, 6), (0, 11), (-2, 2), (0, 4), (0, 4),
        (0, 3), (0, 6),
    ]
    out = []
    for case, (lo, up) in zip(cases, bound, strict=True):
        k = case[0]
        lower = [lo] * k
        upper = [up] * k
        out.append(case + [lower, upper])
    # Bounds wider than `k` (unread tails) and boundaries exactly touched.
    out += [
        _geost_args(1, [[2]], [[0]], [{1}], [[0], [2]], [1, 1], [0, 9], [4, 9]),
        _geost_args(1, [[2]], [[0]], [{1}], [[0], [2]], [1, 1], [0], [4]),
        _geost_args(2, [[2, 2]], [[0, 0]], [{1}], [[0, 0], [2, 0]], [1, 1],
                    [0, 0], [4, 2]),
        _geost_args(2, [[2, 2]], [[0, 0]], [{1}], [[0, 0], [2, 0]], [1, 1],
                    [0, 0], [4, 1]),
        _geost_args(3, [[2, 1, 1]], [[0, 0, 0]], [{1}], [[0, 0, 0]],
                    [1], [0, 0, 0], [2, 1, 1]),
        _geost_args(3, [[2, 1, 1]], [[0, 0, 0]], [{1}], [[0, 0, 0]],
                    [1], [0, 0, 1], [2, 1, 1]),
    ]
    return out


def structured_instances(name: str, shape: Shape) -> list[list[Val]]:
    """Small correlated cases; independent random arrays rarely form a model."""
    def v(x):
        if isinstance(x, bool):
            return Val("bool", x)
        if isinstance(x, int):
            return Val("int", x)
        if isinstance(x, set):
            return Val("set", tuple(sorted(x)))
        return Val("array", tuple(v(y) for y in x))

    cases = {
        "fzn_mdd": [[[1], 1, [1], 1, [1], [{1}], [0]],
                    [[2], 1, [1], 1, [1], [{1}], [0]],
                    [[1], 1, [1], 2, [1, 1], [{1}, {1}], [0, 0]],
                    [[1], 1, [1], 1, [1], [{1}], [-1]]],
        "fzn_mdd_nondet": [[[1], 1, [1], 1, [1], [{1}], [0]],
                           [[2], 1, [1], 1, [1], [{1}], [0]],
                           [[1], 1, [1], 2, [1, 1], [{1}, {1}], [0, 0]],
                           [[1], 1, [1], 1, [1], [{1}], [-1]]],
        "fzn_cost_mdd": [[[1], 1, [1], 1, [1], [{1}], [2], [0], 2],
                         [[1], 1, [1], 1, [1], [{1}], [2], [0], 1],
                         [[1], 1, [1], 1, [1], [{1}], [-2], [0], -2],
                         [[1], 1, [1], 1, [1], [{1}], [], [0], 0]],
        "fzn_arg_val_bool": [[[True, False], True, 1], [[True, False], False, 2],
                             [[True], True, 0], [[], True, 1]],
        "fzn_if_then_else_set": [[[True, False], [{1}, {2}], {1}],
                                  [[False, True], [{1}, {2}], {1}],
                                  [[], [], set()]],
        "fzn_bin_packing": [[5, [1, 1], [3, 2]], [5, [1], [-1]],
                            [5, [1], [3, 2]], [0, [], []]],
        "fzn_bin_packing_capa": [[[5, 4], [1, 2], [3, 2]], [[5], [0], [3]],
                                 [[5], [1, 2], [3]], [[], [], []]],
        "fzn_bin_packing_load": [[[3, 2], [1, 2], [3, 2]], [[0], [0], [0]],
                                 [[4], [1, 2], [4]], [[], [], []]],
        "fzn_connected": [[[1], [2], [True, True], [True]],
                          [[1], [2], [True, True], [False]], [[], [], [], []],
                          [[0], [2], [True, True], [True]],
                          [[1, 1], [2, 2], [True, True], [True, True]]],
        "fzn_dconnected": [[[1], [2], [True, True], [True]],
                           [[1], [2], [True, True], [False]], [[], [], [], []],
                           [[-1], [2], [True, True], [True]],
                           [[1, 1], [2, 2], [True, True], [True, True]]],
        "fzn_dag": [[[1], [2], [True, True], [True]],
                    [[1, 2], [2, 1], [True, True], [True, True]], [[], [], [], []],
                    [[1, 1], [2, 2], [True, True], [True, True]],
                    [[1], [], [True], [False]]],
        "fzn_steiner": [[2, 1, [1], [2], [5], [True, True], [True], 5],
                        [1, 0, [], [], [], [True], [], 0]],
        "fzn_dsteiner": [[2, 1, [1], [2], [5], 1, [True, True], [True], 5],
                         [2, 1, [1], [2], [5], 0, [True, True], [True], 5]],
        "fzn_wst": [[2, 1, [1], [2], [5], [True], 5],
                    [2, 1, [1], [2], [-5], [True], -5]],
        "fzn_dwst": [[2, 1, [1], [2], [5], 1, [True], 5],
                     [2, 1, [1], [2], [5], -1, [True], 5]],
        # C2 families (globals whose decomposition needs `var` arrays or a 2-D
        # layout).  The generators live above; these entries make the coverage
        # requirement ("25 compared instances, both answers") independent of
        # the random generator's luck with the shape.
        "fzn_regular": _regular_cases(),
        "fzn_regular_nfa": _nfa_cases(),
        "fzn_cost_regular": _cost_regular_cases(),
        "fzn_table_int": _table_cases(),
        "fzn_global_cardinality": _gcc_cases(),
        "fzn_lex2": [[m] for m in _lex_matrices()],
        "fzn_strict_lex2": [[m] for m in _lex_matrices()],
        "fzn_lex_chain_less_int": [[m] for m in _lex_matrices()],
        "fzn_lex_chain_lesseq_int": [[m] for m in _lex_matrices()],
        "fzn_lex_chain_lesseq_orbitope": _orbitope_cases(),
        "fzn_diffn_k": _diffn_cases(),
        "fzn_diffn_nonstrict_k": _diffn_cases(),
        "fzn_geost": _geost_cases(False),
        "fzn_geost_bb": _geost_cases(True),
        "fzn_geost_smallest_bb": _geost_cases(True),
    }
    out = []
    for case in cases.get(name, []):
        args = []
        for kind, x in zip(shape.args, case, strict=True):
            if kind == "sets":
                args.append(Val("setarray", tuple(v(y) for y in x)))
            else:
                args.append(v(x))
        out.append(args)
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


class LayoutError(ValueError):
    """The generated arguments have no faithful MiniZinc posting.

    A 2-D argument (for example `fzn_table_int`'s tuple matrix or the lex
    family's matrix) can be posted only when the ground value has a
    rectangular shape the signature can express.  A ragged matrix, a flat
    tuple list whose length is not a multiple of the row width, or a
    `fzn_geost` matrix whose length is not a multiple of `k` has no such
    posting; the instance is reported as an `upstream_shape` coverage gap,
    never silently reshaped into a different call.
    """


# The 2-D predicates the harness posts after C2.  `flat` arguments carry the
# row-major matrix data already (Lean's FlatZinc ABI); `cols` arguments are
# nested value arrays whose outer list is the matrix's *columns* (the
# project-internal lex representation); `rows` arguments are nested arrays
# whose outer list is the matrix's rows (the project-internal diffn_k
# representation).
REGULAR_MATRIX_NAMES = {"fzn_regular", "fzn_regular_nfa", "fzn_cost_regular"}
LEX_MATRIX_NAMES = {
    "fzn_lex2", "fzn_strict_lex2", "fzn_lex_chain_less_int",
    "fzn_lex_chain_lesseq_int", "fzn_lex_chain_lesseq_orbitope",
}
DIFFN_K_MATRIX_NAMES = {"fzn_diffn_k", "fzn_diffn_nonstrict_k"}
GEOST_MATRIX_NAMES = {"fzn_geost", "fzn_geost_bb", "fzn_geost_smallest_bb"}

# Argument positions whose standard decomposition declares `var` (so the
# posting must be a variable, not a parameter).  Their arrays are emitted as
# one variable per element, each with a singleton domain around the ground
# value: the FlatZinc call fixes every variable, and `fzn_geost`'s
# `dom(kind[o])` then ranges over exactly the ground kind, not a wider
# declaration domain.  Names outside this table keep the historical `par`
# posting.
MZN_VAR_POSITIONS: dict[str, set[int]] = {
    "fzn_regular": {0},
    "fzn_regular_nfa": {0},
    "fzn_cost_regular": {0, 7},
    "fzn_table_int": {0},
    "fzn_global_cardinality": {0, 2},
    "fzn_lex2": {0},
    "fzn_strict_lex2": {0},
    "fzn_lex_chain_less_int": {0},
    "fzn_lex_chain_lesseq_int": {0},
    "fzn_lex_chain_lesseq_orbitope": {0},
    "fzn_diffn_k": {0, 1},
    "fzn_diffn_nonstrict_k": {0, 1},
    "fzn_geost": {4, 5},
    "fzn_geost_bb": {4, 5, 6, 7},
    "fzn_geost_smallest_bb": {4, 5, 6, 7},
}

# Some decompositions are not self-contained when posted through their own
# file: `fzn_regular.mzn` assigns the feature flag declared in
# `std/regular.mzn`, and the `geost_bb`/`geost_smallest_bb` bodies call
# `fzn_geost`, whose declaration lives in `fzn_geost.mzn` (the std files do
# not include it themselves because a FlatZinc model normally includes the
# whole library).  The value is the include list, without the extension.
MZN_INCLUDES: dict[str, list[str]] = {
    "fzn_regular": ["regular"],
    "fzn_geost_bb": ["fzn_geost", "fzn_geost_bb"],
    "fzn_geost_smallest_bb": ["fzn_geost", "fzn_geost_bb",
                              "fzn_geost_smallest_bb"],
}


def _int_list(a: Val) -> list[int]:
    return [int(e.value) for e in a.value]


def _rectangular(rows: list[list[Val]], what: str) -> tuple[int, int, list[Val]]:
    """Flatten a nested row list; ragged matrices have no posting."""
    if not rows:
        raise LayoutError(f"{what}: empty matrix")
    width = len(rows[0])
    if any(len(r) != width for r in rows):
        raise LayoutError(f"{what}: ragged matrix")
    return len(rows), width, [x for r in rows for x in r]


def matrix_layout(name: str, i: int,
                  args: list[Val]) -> tuple[int, int, list[Val]] | None:
    """`(rows, cols, row-major data)` for 2-D argument `i`, or `None`.

    The dimension rules are the ones the signature or the Lean decoder makes
    explicit:

    * `fzn_regular`/`fzn_regular_nfa`/`fzn_cost_regular`: `d` and `cost` are
      `Q x S` (Lean's decoder requires `length = Q*S`);
    * `fzn_table_int`: the tuple matrix has `length(xs)` columns, so its row
      count is `length(tuples) / length(xs)`;
    * the lex family: the nested value is a list of equal-width columns;
    * `fzn_diffn_k`/`fzn_diffn_nonstrict_k`: the nested value is a list of
      equal-width rows (one per box);
    * `fzn_geost*`: `rect_size`, `rect_offset` and `xs` are flat row-major
      matrices with exactly `k` columns.
    """
    if name in REGULAR_MATRIX_NAMES:
        if i == 3 or (name == "fzn_cost_regular" and i == 6):
            q, s = int(args[1].value), int(args[2].value)
            data = args[i].value
            if q < 0 or s < 0 or len(data) != q * s:
                raise LayoutError(
                    f"arg {i}: Q*S = {q}*{s} but the matrix has {len(data)} entries")
            return q, s, list(data)
        return None
    if name == "fzn_table_int" and i == 1:
        xs, tuples = args[0].value, args[1].value
        n = len(xs)
        if n == 0:
            if tuples:
                raise LayoutError(
                    "arg 1: a zero-column table cannot carry nonempty tuples")
            return 0, 0, []
        if len(tuples) % n:
            raise LayoutError(
                f"arg 1: {len(tuples)} tuple entries are not a multiple of "
                f"length(xs) = {n}")
        return len(tuples) // n, n, list(tuples)
    if name in LEX_MATRIX_NAMES and i == 0:
        cols = args[0].value
        if not cols:
            raise LayoutError("arg 0: empty matrix")
        inner = []
        for col in cols:
            if col.kind != "array" or any(e.kind != "int" for e in col.value):
                raise LayoutError("arg 0: matrix element is not an int array")
            inner.append(list(col.value))
        nrows = len(inner[0])
        if any(len(c) != nrows for c in inner):
            raise LayoutError("arg 0: ragged column matrix")
        # `cols` is a list of columns; `array2d` wants row-major data.
        return nrows, len(inner), [inner[j][r] for r in range(nrows)
                                   for j in range(len(inner))]
    if name in DIFFN_K_MATRIX_NAMES and i in (0, 1):
        outer = args[i].value
        rows = []
        for row in outer:
            if row.kind != "array" or any(e.kind != "int" for e in row.value):
                raise LayoutError(f"arg {i}: matrix element is not an int array")
            rows.append(list(row.value))
        return _rectangular(rows, f"arg {i}")
    if name in GEOST_MATRIX_NAMES:
        k = int(args[0].value)
        if k < 0:
            raise LayoutError(f"arg {i}: negative dimension k = {k}")
        if i in (1, 2, 4):
            data = args[i].value
            if k == 0:
                if data:
                    raise LayoutError(
                        f"arg {i}: k = 0 cannot carry {len(data)} entries")
                return 0, 0, []
            if len(data) % k:
                raise LayoutError(
                    f"arg {i}: {len(data)} entries are not a multiple of k = {k}")
            rows = len(data) // k
            if i == 4 and rows < len(args[5].value):
                raise LayoutError(
                    f"arg 4: {rows} object rows for {len(args[5].value)} kinds")
            if i in (1, 2):
                shape = args[3].value
                need = max((r for s in shape for r in s.value), default=0)
                if rows < need:
                    raise LayoutError(
                        f"arg {i}: rectangle row {need} needs more than {rows} rows")
            return rows, k, list(data)
        return None
    return None


def _singleton_int(vname: str, value: int) -> str:
    return f"var {value}..{value}: {vname} = {value};"


def has_nested_array(a: Val) -> bool:
    """The argument is a project-internal nested matrix, not FlatZinc ABI."""
    return a.kind == "array" and any(e.kind == "array" for e in a.value)


def mzn_model(name: str, args: list[Val], workdir: Path,
              upstream: dict[str, str] | None = None,
              use_builtins: bool = False) -> Path:
    """A ground model that posts `name` on fixed arguments.

    A `var` position (see `MZN_VAR_POSITIONS`) is declared as one variable per
    element with a singleton domain, and a 2-D signature is posted through
    `array2d` with the layout `matrix_layout` derives.  A `LayoutError` means
    the ground value cannot be posted faithfully; `compare` reports it as an
    `upstream_shape` gap.
    """
    decls = []
    params = []
    kind = load_shapes().get(name)
    var_positions = MZN_VAR_POSITIONS.get(name, set())

    def _elements(prefix: str, vals: list[Val], elem_kind: str) -> list[str]:
        names = []
        for j, elem in enumerate(vals, 1):
            vname = f"{prefix}_{j}"
            if elem_kind == "int":
                if elem.kind != "int":
                    raise LayoutError(f"{prefix}: non-int element")
                decls.append(_singleton_int(vname, int(elem.value)))
            elif elem_kind == "bool":
                if elem.kind != "bool":
                    raise LayoutError(f"{prefix}: non-bool element")
                lit = "true" if elem.value else "false"
                decls.append(f"var bool: {vname} = {lit};")
            else:
                raise LayoutError(f"{prefix}: unsupported element kind")
            names.append(vname)
        return names

    for i, a in enumerate(args):
        var = f"a{i}"
        layout = matrix_layout(name, i, args)
        is_var = i in var_positions
        if layout is not None:
            rows, cols, data = layout
            # The NFA transition matrix is set-valued even when it is empty:
            # its decomposition signature (`array [int,int] of set of int`)
            # still needs the declared element type.
            if name == "fzn_regular_nfa" and i == 3:
                elem_kind = "set"
            else:
                elem_kind = "set" if data and data[0].kind == "set" else "int"
            typ = f"array [int, int] of {'var ' if is_var else ''}" + (
                "set of int" if elem_kind == "set" else "int")
            if elem_kind == "set":
                body = "[" + ", ".join(e.to_mzn() for e in data) + "]"
            elif is_var:
                body = "[" + ", ".join(_elements(f"v{i}", data, "int")) + "]"
            else:
                body = "[" + ", ".join(str(int(e.value)) for e in data) + "]"
            decls.append(
                f"{typ}: {var} = array2d(1..{rows}, 1..{cols}, {body});")
            params.append(var)
        elif is_var and a.kind in ("int", "bool", "set"):
            if a.kind == "int":
                decls.append(_singleton_int(var, int(a.value)))
            elif a.kind == "bool":
                lit = "true" if a.value else "false"
                decls.append(f"var bool: {var} = {lit};")
            else:
                lit = a.to_mzn()
                decls.append(f"var set of {lit}: {var} = {lit};")
            params.append(var)
        elif is_var and a.kind == "array":
            if a.value and all(e.kind == "int" for e in a.value):
                names = _elements(f"v{i}", list(a.value), "int")
                decls.append(f"array [int] of var int: {var} = "
                             f"[{', '.join(names)}];")
            elif a.value and all(e.kind == "bool" for e in a.value):
                names = _elements(f"v{i}", list(a.value), "bool")
                decls.append(f"array [int] of var bool: {var} = "
                             f"[{', '.join(names)}];")
            elif not a.value:
                decls.append(f"array [int] of var int: {var} = [];")
            else:
                raise LayoutError(f"arg {i}: unsupported var array")
            params.append(var)
        else:
            empty_bool = (kind is not None and kind.args[i] == "bools"
                          and a.kind == "array" and not a.value)
            typ = "array [int] of bool" if empty_bool else a.mzn_type()
            decls.append(f"{typ}: {var} = {a.to_mzn()};")
            params.append(var)
    # The predicate is posted *through its own standard decomposition*: the
    # model `include`s the decomposition file and calls the predicate, so
    # MiniZinc's library decides the truth value (never a Gecode propagator
    # that happens to share the name).  In `--solver-verdict` mode, standard
    # FlatZinc builtins (`flatzinc_builtins.mzn`) are also postable via
    # `use_builtins=True`.
    includes = (["flatzinc_builtins"] if use_builtins
                else MZN_INCLUDES.get(name, [name]))
    inc = "".join(f'include "{inc_name}.mzn";\n' for inc_name in includes)
    inc += 'include "nosets.mzn";\n'
    text = MZN_HEADER.format(include=inc)
    text += "\n".join(decls) + "\n"
    text += f"constraint {name}({', '.join(params)});\n"
    text += "solve satisfy;\n"
    path = workdir / "model.mzn"
    path.write_text(text, encoding="utf-8")
    return path


def load_flatzinc_builtins(std_dir: Path | None = None) -> set[str]:
    """Predicate names declared in `flatzinc_builtins.mzn` and redefinitions."""
    base = STD if std_dir is None else std_dir
    if not base.is_dir():
        return set()
    names: set[str] = set()
    for p in [base / "flatzinc_builtins.mzn", *sorted(base.glob("redefinitions-*.mzn"))]:
        if p.is_file():
            text = p.read_text(encoding="utf-8", errors="replace")
            names.update(re.findall(r"^\s*predicate\s+([a-zA-Z0-9_]+)\s*\(", text,
                                    re.MULTILINE))
    return names


# Argument indices whose FlatZinc signature requires `par` (or where the compiler
# accepts parameter declarations/literals only).
FZN_PAR_POSITIONS: dict[str, set[int]] = {
    "int_lin_eq": {0, 2},
    "int_lin_le": {0, 2},
    "int_lin_ne": {0, 2},
    "int_lin_eq_reif": {0, 2},
    "int_lin_le_reif": {0, 2},
    "int_lin_ne_reif": {0, 2},
    "bool_lin_eq": {0, 2},
    "bool_lin_le": {0, 2},
    "array_int_element": {1},
    "array_bool_element": {1},
    "array_set_element": {1},
    "set_in": {1},
    "set_in_reif": {1},
    "dom": {1},
    "int_pow_fixed": {1},
}


def fzn_model(name: str, args: list[Val], workdir: Path) -> tuple[Path, str]:
    """Emit a FlatZinc `.fzn` instance and its ground checker solution block."""
    par_decls: list[str] = []
    var_decls: list[str] = []
    call_args: list[str] = []
    sol_lines: list[str] = []
    par_idx = FZN_PAR_POSITIONS.get(name, set())
    all_par = name.startswith("fzn_")
    shape = load_shapes().get(name)

    def _par_elem_type(i: int, a: Val) -> str:
        if a.kind == "setarray" or (shape is not None and i < len(shape.args)
                                    and shape.args[i] == "sets"):
            return "set of int"
        if shape is not None and i < len(shape.args) and shape.args[i] == "bools":
            return "bool"
        if a.value and all(e.kind == "bool" for e in a.value):
            return "bool"
        return "int"

    def _emit_var_scalar(vname: str, a: Val) -> None:
        if a.kind == "int":
            var_decls.append(f"var {a.value}..{a.value}: {vname};")
            sol_lines.append(f"{vname} = {a.value};")
        elif a.kind == "bool":
            lit = "true" if a.value else "false"
            var_decls.append(f"var bool: {vname} = {lit};")
            sol_lines.append(f"{vname} = {lit};")
        elif a.kind == "set":
            lit = a.to_mzn()
            var_decls.append(f"var set of {lit}: {vname} = {lit};")
            sol_lines.append(f"{vname} = {lit};")
        else:
            raise ValueError(f"unsupported scalar kind {a.kind!r}")

    for i, a in enumerate(args):
        if all_par or i in par_idx:
            if a.kind in ("int", "bool", "set"):
                call_args.append(a.to_mzn())
            elif a.kind in ("array", "setarray"):
                if not a.value:
                    call_args.append("[]")
                else:
                    ptyp = _par_elem_type(i, a)
                    pname = f"p{i}"
                    par_decls.append(
                        f"array [1..{len(a.value)}] of {ptyp}: {pname} = {a.to_mzn()};")
                    call_args.append(pname)
            else:
                raise ValueError(f"unsupported par kind {a.kind!r}")
        else:
            if a.kind in ("int", "bool", "set"):
                vname = f"v{i}"
                _emit_var_scalar(vname, a)
                call_args.append(vname)
            elif a.kind in ("array", "setarray"):
                if not a.value:
                    call_args.append("[]")
                else:
                    elems = []
                    for j, elem in enumerate(a.value, 1):
                        vname = f"v{i}_{j}"
                        _emit_var_scalar(vname, elem)
                        elems.append(vname)
                    call_args.append("[" + ", ".join(elems) + "]")
            else:
                raise ValueError(f"unsupported var kind {a.kind!r}")

    if not var_decls:
        var_decls.append("var 0..0: _dummy;")
        sol_lines.append("_dummy = 0;")

    text = "".join(line + "\n" for line in par_decls + var_decls)
    text += f"constraint {name}({', '.join(call_args)});\n"
    text += "solve satisfy;\n"
    fzn_path = workdir / "model.fzn"
    fzn_path.write_text(text, encoding="utf-8")
    ground_sol = "".join(line + "\n" for line in sol_lines) + "----------\n"
    return fzn_path, ground_sol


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


def run_minizinc(path: Path, timeout: int,
                 solver: str = "org.gecode.gecode",
                 reference: bool = True) -> MznResult:
    """Decide one ground model, classifying *why* it did not answer.

    The caller distinguishes three outcomes: a verdict (`sat`/`unsat`), a
    *reported* gap (`empty-edge`, `shape`, `contract` -- the pinned
    decomposition declined the arguments' shape or contract), and a failure
    the run must stop on (`error`, `solver-unavailable`, `timeout`).

    `solver` is the backend that applies the decomposition: by default the
    pinned Gecode build (the gate's oracle), or a backend without a solver
    rewrite (`DOCUMENTED_SOLVER`) to confirm that a would-be disagreement is
    the rewrite, not the documented formula.

    Under `REFERENCE_FLAGS` a primitive builtin that std does not decompose
    and Gecode does not register for the std library (`int_pow`) has no
    reference but Gecode's own; it is retried once with `reference=False`.
    That retry drops the model's `include "nosets.mzn"` line: since MiniZinc
    2.11.0, Gecode's `redefinitions.mzn` and `std/nosets.mzn` together make
    `set_subset_imp` an ambiguous overload (a type error), and the retried
    builtin has no set arguments, so the decomposition is not needed.
    """
    # Absolute both ways: a relative model path combined with `cwd=parent`
    # resolves against the *new* cwd and MiniZinc cannot open the file.
    model = path.resolve()
    try:
        p = subprocess.run(
            [str(MINIZINC), "--solver", solver,
             *(REFERENCE_FLAGS if solver == GECODE and reference else ()),
             "-I", str(STD.resolve()), str(model)],
            cwd=model.parent, env=mzn_env(), text=True,
            capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return MznResult("error", "timeout")
    # MiniZinc's exit status is 0 for *both* verdicts; the verdict is in the
    # output.  Reading the return code alone marks every model satisfiable.
    out = (p.stdout or "") + (p.stderr or "")
    stripped = out.strip()
    if (reference and solver == GECODE and REFERENCE_FLAGS
            and "Registry: Constraint" in out):
        retry = model.with_name(model.stem + "-gecode-lib.mzn")
        retry.write_text(
            model.read_text(encoding="utf-8").replace(
                'include "nosets.mzn";\n', ""),
            encoding="utf-8")
        return run_minizinc(retry, timeout, solver, reference=False)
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
        # The warning names an undefined *subexpression*; the verdict is
        # still the solver's.  A solution found is a plain `sat`.
        if "----------" in out and "=====UNSATISFIABLE=====" not in out:
            return MznResult("sat", "")
        # An upstream decomposition read an element (or the minimum/maximum)
        # of an empty array, and the call became false.  `compare` counts it
        # as agreement when Lean is false too (GC3); against a Lean `true`
        # it is the documented vacuous-case difference (GC4), reported.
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
       "upper bound of empty array" in out or \
       "lower bound of empty array" in out or "too few elements" in out or \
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

@lru_cache(maxsize=1)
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


def load_findings(path: Path | None = None) -> dict[str, dict]:
    """Instance classes where Lean and the upstream decomposition differ.

    Each entry is a *semantic finding under review*, not an allowlist for
    defects.  The harness reports them and fails on them unless
    `--allow-documented` is passed.  See `documented_findings.json`; the
    decidable class predicates live in `documented_findings.py`.  `path`
    defaults to the tracked table; the tests and the self-test pass a scratch
    copy so a run never rewrites a tracked file.
    """
    path = Path(__file__).with_name("documented_findings.json") \
        if path is None else path
    if not path.is_file():
        return {}
    data = json.loads(path.read_text(encoding="utf-8"))
    return {k: v for k, v in data.items() if not k.startswith("_")}


def check_findings(known: dict[str, dict]) -> list[str]:
    """Every recorded finding must name a class the harness can decide.

    `class` is either one class name or a list of them (a name can record
    several classes; the closed GCC variant does).  A class with no predicate
    in `documented_findings.CLASSES` is a harness error (`main` exits non-zero),
    never a match: the earlier `"any"` class filed every disagreement on those
    names as "documented", so the gate could not see a new one.
    """
    problems = []
    for name, entry in sorted(known.items()):
        # `class` lists the classes with a checked witness; `class_only` the
        # classes reported without one.  Both are decidable and both must name
        # a known class; at least one of them must be populated.
        how = entry.get("class")
        listed = [how] if isinstance(how, str) else list(how or [])
        only = entry.get("class_only")
        only_listed = [only] if isinstance(only, str) else list(only or [])
        if not listed and not only_listed:
            problems.append(f"{name}: finding has no class")
            continue
        known_here = dfindings.known_classes(name)
        if not known_here:
            problems.append(f"{name}: no decidable class (predicate unknown)")
            continue
        for one in listed + only_listed:
            if one not in known_here:
                problems.append(
                    f"{name}: unknown finding class {one!r} "
                    f"(known: {sorted(known_here)})")
        if set(listed) & set(only_listed):
            problems.append(f"{name}: a class is both witnessed and "
                            f"class-only: {sorted(set(listed) & set(only_listed))}")
    return problems


def documented_class(name: str, args: list[Val],
                     known: dict[str, dict]) -> list[str]:
    """The recorded classes `args` falls in on `name` (empty when none).

    The classes are *shapes*, not exact witnesses: "negative duration" is a
    whole family, so a witness match alone would miss it.  Membership decides
    the report; the class's rewrite names the inside-contract instance the
    class normalises to and is used by the self-tests and the tests, not to
    reinterpret the verdict.  Class-only names (a class the JSON records in
    `class_only`, or one the class module lists but the entry does not witness)
    are reported too, with the `[class-only]` badge in the report, so a class
    without a checked witness stays visible instead of silently dropping out.
    A predicate with no recorded finding returns `[]` without touching the
    class module.

    A `ClassError` means the generator produced an argument list the class
    module cannot read (arity or kind), not that the instance is outside its
    class: it propagates so `main` stops instead of counting a harness bug as
    a finding or an agreement.
    """
    if name not in known:
        return []
    entry = known[name]
    listed = entry.get("class")
    listed = [listed] if isinstance(listed, str) else list(listed or [])
    only = entry.get("class_only")
    only_listed = [only] if isinstance(only, str) else list(only or [])
    # The entry, not the module, decides which class a hit is reported as: a
    # class in `class` is a witnessed finding, a class in `class_only` carries
    # the badge.  `classify` is the single source of hits: it evaluates every
    # class of the name (witnessed and class-only alike).
    hit = dfindings.classify(name, args)
    hits = list(hit[0]) if hit is not None else []
    return ([cls for cls in hits if cls in listed]
            + [f"{cls} [class-only]" for cls in hits
               if cls in only_listed and cls not in listed])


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


# --------------------------------------------------- solver rewrites (harness)

def _read_text(path: Path) -> str:
    try:
        return path.read_text(encoding="utf-8")
    except OSError:
        return ""


def _predicate_body(text: str, name: str) -> str | None:
    """The whitespace-normalised body of `predicate <name>(...) = <body>;`.

    Returns `None` when the file does not declare that name.  Comments are
    stripped first so a solver file that only differs in prose still compares
    equal; a robust-enough splitter is enough because MiniZinc predicate
    declarations in the pinned `share/minizinc` tree are flat (no nested
    `predicate` keyword inside a body).
    """
    stripped = "\n".join(line.split("%", 1)[0] for line in text.splitlines())
    needle = f"predicate {name}("
    at = stripped.find(needle)
    if at < 0:
        return None
    i = stripped.find("(", at)
    depth = 0
    for j in range(i, len(stripped)):
        if stripped[j] == "(":
            depth += 1
        elif stripped[j] == ")":
            depth -= 1
            if depth == 0:
                rest = stripped[j + 1:]
                break
    else:
        return None
    eq = rest.find("=")
    semi = rest.find(";")
    if eq < 0 or semi < eq:
        return None
    return " ".join(rest[eq + 1:semi].split())


def solver_overrides(name: str, solver_dir: Path | None = None) -> list[str]:
    """Why `name` is decided by a *solver rewrite*, not the documented formula.

    MiniZinc looks a decomposition up in `<share>/<solver>/<name>.mzn` *before*
    `std/<name>.mzn`.  The pinned Gecode build ships solver-specific bodies for
    several names, and at least one of them (`fzn_sum_set`) only reproduces the
    documented meaning when the set argument encodes `1..n` *positions*: its
    `gecode_set_weights(csi, cs, x, y)` propagator sums `cs[j]` over the
    *indices* `j in x`, while the documented `std/fzn_sum_set.mzn` sums over
    `values[j] in selected`, i.e. the *values* set.  A disagreement on such a
    name is therefore confirmed against `std/<name>.mzn` (with
    `DOCUMENTED_SOLVER`) before it is reported: when the documented formula
    agrees with LeanFzn, the Gecode verdict was the rewrite and the instance is
    a documented `upstream_shape` skip (a harness limitation), never a
    disagreement about LeanFzn's meaning.  A name whose solver body is not
    consulted at all (`solver_overrides` empty) is never confirmed.

    The comparison is body-to-body, comments stripped: a solver file that
    merely `include`s and re-declares the std predicate identically is not an
    override.  A name with no std file has no documented formula to compare
    against and is not reported here.
    """
    solver_dir = SOLVER_DIR if solver_dir is None else solver_dir
    solver_file = solver_dir / f"{name}.mzn"
    std_file = STD / f"{name}.mzn"
    if not solver_file.is_file() or not std_file.is_file():
        return []
    solver_body = _predicate_body(_read_text(solver_file), name)
    std_body = _predicate_body(_read_text(std_file), name)
    if solver_body is None or std_body is None or solver_body == std_body:
        return []
    return [f"{solver_dir.name}/{solver_file.name} redefines {name} "
            f"(body differs from std/{std_file.name}); the pinned solver uses "
            f"the rewrite, not the documented decomposition"]


@dataclass
class SolverResult:
    """Outcome of invoking `leanfzn solve` on one FlatZinc instance."""
    status: str            # "sat" | "unsat" | "unsupported" | "unknown" | "error"
    witnesses: list[str] = field(default_factory=list)
    detail: str = ""
    returncode: int = 0


class CriticalCheckerContradiction(Exception):
    """Raised immediately when `leanfzn solve` contradicts the checker."""


def split_solution_blocks(stdout: str) -> tuple[list[str], bool]:
    """Split `leanfzn solve` stdout into complete solution blocks.

    Returns `(blocks, saw_separator)`. Each block retains its trailing
    `----------` line so `leanfzn check` can validate it verbatim.
    """
    blocks: list[str] = []
    cur: list[str] = []
    saw_sep = False
    for line in stdout.splitlines():
        s = line.strip()
        if s == "----------":
            saw_sep = True
            blocks.append("".join(ln + "\n" for ln in cur) + "----------\n")
            cur = []
        elif s == "==========":
            cur = []
        else:
            cur.append(line)
    return blocks, saw_sep


def run_leanfzn_solve(fzn_path: Path, leanfzn: Path, timeout: int) -> SolverResult:
    """Run `leanfzn solve` on a generated satisfaction instance."""
    try:
        p = subprocess.run(
            [str(leanfzn), "solve", "--all-vars", str(fzn_path)],
            cwd=fzn_path.parent, text=True, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return SolverResult("unknown", detail="timeout")
    except OSError as exc:
        return SolverResult("error", detail=str(exc))

    out = p.stdout or ""
    err = p.stderr or ""
    stripped_lines = [ln.strip() for ln in out.splitlines()]
    non_empty_lines = [ln for ln in stripped_lines if ln]
    status_markers = {
        ln for ln in stripped_lines
        if ln.startswith("=====") and ln.endswith("=====") and len(ln) > 10
    }
    has_unsat = ("=====UNSATISFIABLE=====" in status_markers
                 or "=====UNSATISFIABLE=====" in out)
    has_optimum = "==========" in stripped_lines
    blocks, saw_sep = split_solution_blocks(out)

    if p.returncode < 0:
        return SolverResult(
            "error",
            detail=f"signal {-p.returncode}: {(err or out).strip()[:200]}",
            returncode=p.returncode,
        )
    if p.returncode == 0:
        if has_unsat or has_optimum or status_markers:
            return SolverResult(
                "error",
                detail=f"exit 0 with contradictory status marker: {out.strip()[:200]}",
                returncode=0,
            )
        if not saw_sep or not blocks:
            return SolverResult(
                "error",
                detail=f"exit 0 without solution separator: {out.strip()[:200]}",
                returncode=p.returncode,
            )
        if non_empty_lines[-1] != "----------":
            return SolverResult(
                "error",
                detail=f"exit 0 with unterminated solution output: {out.strip()[-200:]}",
                returncode=0,
            )
        return SolverResult("sat", witnesses=blocks, returncode=0)
    if p.returncode == 1:
        if (saw_sep or blocks or has_optimum
                or non_empty_lines != ["=====UNSATISFIABLE====="]):
            return SolverResult(
                "error",
                detail=(
                    "exit 1 protocol violation (expected only =====UNSATISFIABLE=====): "
                    f"{(out + err).strip()[:200]}"
                ),
                returncode=1,
            )
        return SolverResult("unsat", returncode=1)
    if p.returncode == 3:
        if has_unsat or has_optimum or saw_sep or blocks:
            return SolverResult(
                "error",
                detail=f"exit 3 with contradictory stdout marker/witness: {out.strip()[:200]}",
                returncode=3,
            )
        return SolverResult("unsupported", detail=err.strip()[:200], returncode=3)
    if p.returncode == 4:
        if has_unsat or has_optimum:
            return SolverResult(
                "error",
                detail=f"exit 4 with contradictory proof marker: {out.strip()[:200]}",
                returncode=4,
            )
        return SolverResult("unknown", detail=(err or out).strip()[:200], returncode=4)
    return SolverResult(
        "error",
        detail=f"rc={p.returncode}: {(err or out).strip()[:200]}",
        returncode=p.returncode,
    )


def run_leanfzn_check(fzn_path: Path, sol_text: str, leanfzn: Path,
                      workdir: Path, timeout: int) -> tuple[int, str]:
    """Run `leanfzn check` on `fzn_path` and `sol_text`, returning `(rc, msg)`."""
    sol_path = workdir / "witness.sol"
    sol_path.write_text(sol_text, encoding="utf-8")
    try:
        p = subprocess.run(
            [str(leanfzn), "check", str(fzn_path), str(sol_path)],
            cwd=workdir, text=True, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return -1, "checker timeout"
    except OSError as exc:
        return -1, str(exc)
    return p.returncode, ((p.stdout or "") + (p.stderr or "")).strip()[:200]


# --------------------------------------------- variable-argument differential
#
# `--var-args` generates genuinely non-ground FlatZinc: selected arguments are
# declared as variables over small domains instead of singleton parameters.
# For each instance the harness
#
# 1. enumerates the Lean oracle (`fullInterpB`) over exactly the declared
#    domain product, so the oracle answer set is computed independently of the
#    solver;
# 2. asks `leanfzn solve` for one solution, adds an exclusion constraint that
#    forbids the whole assignment, and repeats until UNSAT -- the harness-side
#    all-solutions enumeration from the brief (no solver `-a` mode);
# 3. runs `leanfzn check` on every solution against the *original* FlatZinc
#    (the exclusion temporaries are stripped first); and
# 4. compares the solver assignment set with the oracle assignment set, not
#    just their counts.
#
# A name in `VAR_ARG_NAMES` is one the solver supports in its compiled
# fragment.  P4's globals are deliberately absent: they are not merged, so
# claiming them would be false.  The list is the union of the core extractor
# names (`Extract.lean`), the C3 set-shape table/rename/rewrite names, and the
# project's `bool_xor` and P2 native `fzn_all_different_int`.

VAR_ARG_PREFIX = "_excl_"
VAR_ARG_MAX_SOLUTIONS = 2048


@dataclass(frozen=True)
class VarDomain:
    """One variable declaration's small, explicitly enumerated domain."""
    kind: str                          # "int" | "bool" | "set"
    lo: int = 0
    hi: int = 0
    universe: tuple[int, ...] = ()

    def values(self) -> list["Val"]:
        if self.kind == "int":
            return [Val("int", i) for i in range(self.lo, self.hi + 1)]
        if self.kind == "bool":
            return [Val("bool", False), Val("bool", True)]
        if self.kind == "set":
            return [Val("set", tuple(sub)) for sub in _subsets(self.universe)]
        raise ValueError(self.kind)


def _subsets(universe: tuple[int, ...]) -> list[tuple[int, ...]]:
    """Every subset of a small universe, in a deterministic order."""
    out: list[tuple[int, ...]] = []
    for mask in range(1 << len(universe)):
        out.append(tuple(u for k, u in enumerate(universe) if mask & (1 << k)))
    return out


@dataclass(frozen=True)
class VarArgsInstance:
    """One call whose selected argument positions are variables.

    `args[i]` is either a ground `Val` (a parameter), a scalar `VarDomain`,
    or a tuple of `VarDomain`s for an array whose elements are variables.
    """
    name: str
    args: list


def _arg_has_var(a) -> bool:
    return isinstance(a, VarDomain) or (
        isinstance(a, tuple) and any(isinstance(d, VarDomain) for d in a))


def _arg_has_const(a) -> bool:
    """True if an argument contains a literal, including an array element."""
    return isinstance(a, Val) or (
        isinstance(a, tuple) and any(isinstance(d, Val) for d in a))


def _va_instance(name: str, args: list) -> VarArgsInstance:
    shape = load_shapes().get(name)
    if shape is not None and len(args) != len(shape.args):
        raise ValueError(
            f"{name}: generated {len(args)} args, shape has {len(shape.args)}")
    if not any(_arg_has_var(a) for a in args):
        raise ValueError(f"{name}: variable-argument instance has no variable")
    return VarArgsInstance(name, args)


def _va_int(rng: random.Random,
            choices=((-1, 1), (0, 2), (0, 1), (1, 3))) -> VarDomain:
    lo, hi = rng.choice(choices)
    if hi - lo >= 2 and rng.random() < 0.34:
        hi = lo + 1
    return VarDomain("int", lo=lo, hi=hi)


def _va_bool() -> VarDomain:
    return VarDomain("bool")


def _va_set(universe: tuple[int, ...]) -> VarDomain:
    return VarDomain("set", universe=universe)


def _va_or_par(rng: random.Random, dom: VarDomain,
               p_var: float = 0.6):
    """Either the variable domain or a randomly chosen parameter value."""
    if rng.random() < p_var:
        return dom
    return rng.choice(dom.values())


def _va_all_different(name: str, rng: random.Random, index: int):
    n = rng.choice([2, 3, 4])
    doms = tuple(_va_int(rng) for _ in range(n))
    return _va_instance(name, [doms])


def _va_int_comparison(name: str, rng: random.Random, index: int,
                       reif: bool):
    # Keep at least one operand a variable.  Both `int_op(x, y)` and the
    # literal operand shapes are in the fragment; varying which side is
    # literal also exercises the asymmetric extractor clauses.
    if rng.random() < 0.25:
        args = [rng.choice(_va_int(rng).values()), _va_int(rng)]
    else:
        args = [_va_int(rng), _va_or_par(rng, _va_int(rng))]
    if reif:
        # A reified result is the relation's output; the compiled fragment
        # takes it as a variable, so never fold it to a parameter here.
        args.append(_va_bool())
    return _va_instance(name, args)


def _va_bool_comparison(name: str, rng: random.Random, index: int,
                        reif: bool):
    if name == "bool_eq" and not reif:
        # The core extractor takes both operands as slots; a literal operand
        # has no compiled bool_eq shape.
        args = [_va_bool(), _va_bool()]
    elif rng.random() < 0.25:
        args = [rng.choice([Val("bool", False), Val("bool", True)]),
                _va_bool()]
    else:
        args = [_va_bool(), _va_or_par(rng, _va_bool())]
    if reif:
        args.append(_va_bool())
    return _va_instance(name, args)


def _va_arith(name: str, rng: random.Random, index: int):
    small = ((-1, 1), (0, 2), (0, 1), (1, 3))
    wide = ((-2, 2), (-1, 1), (0, 4), (0, 2))
    if name == "int_plus":
        # The compiled fragment has the all-slot plus and the result-literal
        # shape, but no operand-literal shape: keep both operands variables.
        return _va_instance(name, [
            _va_int(rng, small), _va_int(rng, small),
            _va_or_par(rng, _va_int(rng, wide))])
    if name in ("int_times", "int_min", "int_max"):
        return _va_instance(name, [
            _va_int(rng, small), _va_or_par(rng, _va_int(rng, small)),
            _va_or_par(rng, _va_int(rng, wide))])
    if name == "int_minus":
        return _va_instance(name, [
            _va_int(rng, small), _va_or_par(rng, _va_int(rng, small)),
            _va_or_par(rng, _va_int(rng, ((-3, 3), (-2, 2), (-1, 1))))])
    if name == "int_abs":
        return _va_instance(name, [
            _va_int(rng, ((-2, 2), (-1, 1), (0, 3))),
            rng.choice([VarDomain("int", 0, 2), VarDomain("int", 0, 3)])])
    if name == "int_div":
        return _va_instance(name, [
            _va_int(rng, ((-2, 2), (-1, 1), (0, 3))),
            _va_or_par(rng, rng.choice([VarDomain("int", 1, 2),
                                        VarDomain("int", 1, 3)])),
            _va_or_par(rng, _va_int(rng, ((-2, 2), (-1, 1), (0, 3))))])
    if name == "int_mod":
        return _va_instance(name, [
            _va_int(rng, ((-2, 2), (-1, 1), (0, 3))),
            _va_or_par(rng, rng.choice([VarDomain("int", 1, 2),
                                        VarDomain("int", 1, 3)])),
            _va_or_par(rng, rng.choice([VarDomain("int", 0, 1),
                                        VarDomain("int", 0, 2)]))])
    if name == "int_pow":
        return _va_instance(name, [
            rng.choice([VarDomain("int", 0, 1), VarDomain("int", 0, 2),
                        VarDomain("int", 1, 2)]),
            rng.choice([VarDomain("int", 0, 1), VarDomain("int", 0, 2)]),
            rng.choice([VarDomain("int", 0, 1), VarDomain("int", 0, 2),
                        VarDomain("int", 0, 4)])])
    if name == "int_pow_fixed":
        return _va_instance(name, [
            rng.choice([VarDomain("int", 0, 1), VarDomain("int", 0, 2),
                        VarDomain("int", 1, 2)]),
            Val("int", rng.choice([0, 1, 2])),
            rng.choice([VarDomain("int", 0, 1), VarDomain("int", 0, 2),
                        VarDomain("int", 0, 4)])])
    raise ValueError(name)


def _va_linear(name: str, rng: random.Random, index: int, reif: bool):
    n = rng.choice([1, 2, 2, 3])
    coeffs = [rng.choice([-2, -1, 1, 2]) for _ in range(n)]
    doms = tuple(_va_int(rng, ((0, 2), (0, 1), (-1, 1))) for _ in range(n))
    sample = [rng.choice(d.values()).value for d in doms]
    base = sum(c * v for c, v in zip(coeffs, sample))
    if name.endswith("_le"):
        rhs = base + rng.choice([-1, 0, 1])
    elif name.endswith("_ne"):
        rhs = base + rng.choice([-1, 1])
    else:
        rhs = base
    args = [Val("array", tuple(Val("int", c) for c in coeffs)), doms,
            Val("int", rhs)]
    if reif:
        args.append(_va_bool())
    return _va_instance(name, args)


def _va_bool_scalar(name: str, rng: random.Random, index: int):
    lit = lambda: rng.choice([Val("bool", False), Val("bool", True)])  # noqa: E731
    if name == "bool_not":
        # Both slots, or exactly one literal operand.  The literal form is
        # the compiler's pinned-constant rewrite, not a ground call.
        pattern = rng.randrange(3)
        if pattern == 0:
            return _va_instance(name, [_va_bool(), _va_bool()])
        if pattern == 1:
            return _va_instance(name, [_va_bool(), lit()])
        return _va_instance(name, [lit(), _va_bool()])
    if name in ("bool_and", "bool_or"):
        # Both operands variable (the result may be a literal), or exactly
        # one operand literal with a variable result.  The remaining
        # operand-literal combinations have no compiled shape.
        if rng.random() < 0.55:
            return _va_instance(name, [
                _va_bool(), _va_bool(), _va_or_par(rng, _va_bool())])
        if rng.random() < 0.5:
            return _va_instance(name, [lit(), _va_bool(), _va_bool()])
        return _va_instance(name, [_va_bool(), lit(), _va_bool()])
    if name == "bool_xor":
        return _va_instance(name, [_va_bool(), _va_bool(), _va_bool()])
    if name == "bool2int":
        # Both operands are extractor slots; a literal second operand has no
        # compiled shape.
        return _va_instance(name, [_va_bool(), VarDomain("int", 0, 1)])
    raise ValueError(name)


def _va_bool_clause(name: str, rng: random.Random, index: int, reif: bool):
    npos = rng.choice([0, 1, 2, 3])
    nneg = rng.choice([0, 1, 2, 3])
    if npos + nneg == 0:
        npos = 1
    args = [tuple(_va_bool() for _ in range(npos)),
            tuple(_va_bool() for _ in range(nneg))]
    if reif:
        args.append(_va_bool())
    return _va_instance(name, args)


def _va_bool_array(name: str, rng: random.Random, index: int):
    if name in ("array_bool_and", "array_bool_or"):
        # An empty array is a valid variable-argument call here only
        # because the result slot is still a variable.
        n = rng.choice([0, 1, 2, 3])
        xs = tuple(_va_bool() for _ in range(n))
        return _va_instance(name, [xs, _va_bool()])
    if name == "array_bool_xor":
        n = rng.choice([1, 2, 3])
        return _va_instance(name, [tuple(_va_bool() for _ in range(n))])
    raise ValueError(name)


def _va_element(name: str, rng: random.Random, index: int):
    n = rng.choice([2, 3, 4])
    idx = VarDomain("int", 1, n)
    if name in ("array_int_element", "array_var_int_element",
                "array_var_int_element_nonshifted"):
        vals = [rng.choice([-1, 0, 1, 2]) for _ in range(n)]
        y = rng.choice([VarDomain("int", -1, 1), VarDomain("int", 0, 2),
                        VarDomain("int", -2, 2)])
        if name == "array_int_element":
            table = Val("array", tuple(Val("int", v) for v in vals))
        else:
            table = tuple(VarDomain("int", v, v + 1) for v in vals)
        return _va_instance(name, [idx, table, y])
    if name in ("array_bool_element", "array_var_bool_element",
                "array_var_bool_element_nonshifted"):
        vals = [rng.random() < 0.5 for _ in range(n)]
        y = _va_bool()
        if name == "array_bool_element":
            table = Val("array", tuple(Val("bool", v) for v in vals))
        else:
            table = tuple(_va_bool() for _ in range(n))
        return _va_instance(name, [idx, table, y])
    if name in ("array_set_element", "array_var_set_element",
                "array_var_set_element_nonshifted"):
        # Keep the set-element product small: a two-element universe with
        # four table entries would yield 4**5 assignments per index.
        size = 2 if n == 2 and index % 5 == 0 else 1
        universe = tuple(range(1, size + 1))
        y = _va_set(universe)
        if name == "array_set_element":
            # The table is a *parameter* set array; its length must match
            # the index domain, so draw exactly `n` sets rather than every
            # subset of the universe (which has size 2**size).
            table = Val("setarray", tuple(
                Val("set", tuple(rng.choice(_subsets(universe))))
                for _ in range(n)))
        else:
            table = tuple(_va_set(universe) for _ in range(n))
        return _va_instance(name, [idx, table, y])
    raise ValueError(name)


def _va_array_minmax(name: str, rng: random.Random, index: int):
    # R3c: the native all-variable extreme is exact at every complete
    # assignment, and the generic full-assignment checker now turns a
    # rejected leaf into a conflict instead of a gave-up.  Generate every
    # length 1..6; keep the enumerated product small enough for the
    # solution-set comparison (two-valued elements from length four up).
    length = index % 6 + 1
    result = rng.choice([VarDomain("int", 0, 1), VarDomain("int", 0, 2),
                         VarDomain("int", -1, 1)])
    if length >= 4:
        element_choices = [VarDomain("int", 0, 1),
                           VarDomain("int", -1, 0)]
    else:
        element_choices = [VarDomain("int", 0, 2),
                           VarDomain("int", 0, 1),
                           VarDomain("int", -1, 1)]
    xs = tuple(rng.choice(element_choices) for _ in range(length))
    return _va_instance(name, [result, xs])


def _va_set_universe(index: int) -> tuple[int, ...]:
    """A deterministic universe, with occasional three-element sets."""
    size = 3 if index % 11 == 0 else (2 if index % 3 == 0 else 1)
    return tuple(range(1, size + 1))


def _va_set_relation(name: str, rng: random.Random, index: int, reif: bool):
    universe = _va_set_universe(index)
    a = _va_set(universe)
    b = _va_or_par(rng, _va_set(universe), p_var=0.7)
    args = [a, b]
    if reif:
        args.append(_va_bool())
    elif name in ("set_diff", "set_symdiff", "set_union", "set_intersect"):
        # Three-set operations: all three operands stay variables, so the
        # finite-universe rewrite is what the solver runs.
        args.append(_va_set(universe))
    return _va_instance(name, args)


def _va_set_membership(name: str, rng: random.Random, index: int):
    universe = _va_set_universe(index)
    size = len(universe)
    x = VarDomain("int", rng.choice([0, 1]), size + 1)
    if index % 2:
        s = _va_or_par(rng, _va_set(universe), p_var=0.5)
    else:
        s = Val("set", tuple(rng.choice(_subsets(universe))))
    if name == "set_in" and isinstance(s, Val) and not s.value:
        # The core narrows the operand's domain to the constant set.  An
        # empty parameter set leaves an empty integer domain, which the
        # core reports as `unsupported` ("requires nonempty finite
        # domains") instead of UNSAT.  A variable set is fine: an empty
        # value is an ordinary UNSAT branch (the relation has no member).
        nonempty = [t for t in _subsets(universe) if t]
        if not nonempty:
            raise ValueError("set_in needs a nonempty parameter-set choice")
        s = Val("set", tuple(rng.choice(nonempty)))
    if name == "set_in":
        return _va_instance(name, [x, s])
    if name == "set_in_reif":
        return _va_instance(name, [x, s, _va_bool()])
    raise ValueError(name)


def _va_set_card(name: str, rng: random.Random, index: int):
    universe = _va_set_universe(index)
    size = len(universe)
    k = rng.choice([VarDomain("int", 0, size), VarDomain("int", 0, size + 1),
                    VarDomain("int", 1, size),
                    Val("int", rng.randrange(0, size + 1))])
    return _va_instance(name, [_va_set(universe), k])


def _va_dom(name: str, rng: random.Random, index: int):
    universe = _va_set_universe(index)
    size = len(universe)
    x = rng.choice([VarDomain("int", 0, size + 1),
                    VarDomain("int", 1, size),
                    VarDomain("int", 0, size)])
    return _va_instance(name, [x, _va_set(universe)])


# Families are keyed by the exact names the compiled fragment accepts.  The
# dispatch below is exhaustive: `VAR_ARG_NAMES` is built from it, so a
# supported name that has no generator cannot silently disappear.
VAR_ARG_FAMILIES: dict[str, tuple] = {}


def _register(names, fn) -> None:
    for name in names:
        if name in VAR_ARG_FAMILIES:
            raise ValueError(f"duplicate var-args family for {name}")
        VAR_ARG_FAMILIES[name] = (fn,)


_register(["all_different", "fzn_all_different_int",
           "all_different_except_0"], _va_all_different)
_register(["int_eq", "int_ne", "int_le", "int_lt", "int_ge", "int_gt"],
          lambda n, r, i: _va_int_comparison(n, r, i, False))
_register(["int_eq_reif", "int_ne_reif", "int_le_reif", "int_lt_reif",
           "int_ge_reif", "int_gt_reif"],
          lambda n, r, i: _va_int_comparison(n, r, i, True))
_register(["bool_eq", "bool_le", "bool_lt"],
          lambda n, r, i: _va_bool_comparison(n, r, i, False))
_register(["bool_eq_reif", "bool_le_reif", "bool_lt_reif"],
          lambda n, r, i: _va_bool_comparison(n, r, i, True))
_register(["int_plus", "int_times", "int_minus", "int_min", "int_max",
           "int_abs", "int_div", "int_mod", "int_pow", "int_pow_fixed"],
          _va_arith)
_register(["int_lin_eq", "int_lin_le", "int_lin_ne"],
          lambda n, r, i: _va_linear(n, r, i, False))
_register(["int_lin_eq_reif", "int_lin_le_reif", "int_lin_ne_reif"],
          lambda n, r, i: _va_linear(n, r, i, True))
_register(["bool_not", "bool_and", "bool_or", "bool_xor", "bool2int"],
          _va_bool_scalar)
_register(["bool_clause"], lambda n, r, i: _va_bool_clause(n, r, i, False))
_register(["bool_clause_reif"],
          lambda n, r, i: _va_bool_clause(n, r, i, True))
_register(["array_bool_and", "array_bool_or", "array_bool_xor"],
          _va_bool_array)
_register(["array_int_element", "array_var_int_element",
           "array_var_int_element_nonshifted", "array_bool_element",
           "array_var_bool_element", "array_var_bool_element_nonshifted",
           "array_set_element", "array_var_set_element",
           "array_var_set_element_nonshifted"], _va_element)
_register(["array_int_maximum", "array_int_minimum"], _va_array_minmax)
_register(["set_eq", "set_ne", "set_le", "set_lt", "set_subset",
           "set_superset"],
          lambda n, r, i: _va_set_relation(n, r, i, False))
_register(["set_eq_reif", "set_ne_reif", "set_le_reif", "set_lt_reif",
           "set_subset_reif", "set_superset_reif"],
          lambda n, r, i: _va_set_relation(n, r, i, True))
_register(["set_diff", "set_symdiff", "set_union", "set_intersect"],
          lambda n, r, i: _va_set_relation(n, r, i, False))
_register(["set_in", "set_in_reif"], _va_set_membership)
_register(["set_card"], _va_set_card)
_register(["dom"], _va_dom)

VAR_ARG_NAMES: tuple[str, ...] = tuple(sorted(VAR_ARG_FAMILIES))


def var_args_instance(name: str, seed: int, index: int) -> VarArgsInstance:
    """The `index`-th deterministic variable-argument instance for `name`."""
    rng = random.Random(f"{seed}:var-args:{name}:{index}")
    fn = VAR_ARG_FAMILIES[name][0]
    return fn(name, rng, index)


def _var_decl(name: str, dom: VarDomain) -> str:
    if dom.kind == "int":
        return f"var {dom.lo}..{dom.hi}: {name};"
    if dom.kind == "bool":
        return f"var bool: {name};"
    if dom.kind == "set":
        if not dom.universe:
            raise ValueError("a variable set needs a nonempty universe")
        if list(dom.universe) != list(range(dom.universe[0],
                                          dom.universe[-1] + 1)):
            raise ValueError(f"non-contiguous set universe {dom.universe}")
        return f"var set of {dom.universe[0]}..{dom.universe[-1]}: {name};"
    raise ValueError(dom.kind)


def var_args_slots(inst: VarArgsInstance) -> list[tuple[str, VarDomain]]:
    """The scalar declarations of an instance, in emission order.

    A tuple argument may mix variable elements (`VarDomain`) with constant
    elements (`Val`); the constants are inlined and are not slots.
    """
    slots: list[tuple[str, VarDomain]] = []
    for i, a in enumerate(inst.args):
        if isinstance(a, VarDomain):
            slots.append((f"v{i}", a))
        elif isinstance(a, tuple):
            for j, d in enumerate(a, 1):
                if isinstance(d, VarDomain):
                    slots.append((f"v{i}_{j}", d))
                elif not isinstance(d, Val):
                    raise ValueError(f"bad array element {d!r}")
        elif not isinstance(a, Val):
            raise ValueError(f"bad argument {a!r}")
    return slots


def var_args_base_text(inst: VarArgsInstance) -> str:
    var_decls: list[str] = []
    call_args: list[str] = list()
    for i, a in enumerate(inst.args):
        if isinstance(a, VarDomain):
            name = f"v{i}"
            var_decls.append(_var_decl(name, a))
            call_args.append(name)
        elif isinstance(a, tuple):
            if not a:
                call_args.append("[]")
                continue
            elems = []
            for j, d in enumerate(a, 1):
                if isinstance(d, Val):
                    # A constant element inside a variable array is inlined
                    # exactly like a scalar parameter argument.
                    elems.append(d.to_mzn())
                    continue
                name = f"v{i}_{j}"
                var_decls.append(_var_decl(name, d))
                elems.append(name)
            call_args.append("[" + ", ".join(elems) + "]")
        elif isinstance(a, Val):
            # Parameter arrays are inlined.  A separate `array ... = [...]`
            # declaration would also be printed by `--all-vars`, and the
            # solution parser would then have to filter declarations it does
            # not search over; inline literals keep the output to exactly the
            # search variables (and the exclusion temporaries).
            if a.kind in ("int", "bool", "set", "array", "setarray"):
                call_args.append(a.to_mzn())
            else:
                raise ValueError(a.kind)
        else:
            raise ValueError(a)
    if not var_decls:
        raise ValueError(f"{inst.name}: variable-argument instance has no "
                         f"variable declaration")
    text = "".join(line + "\n" for line in var_decls)
    text += f"constraint {inst.name}({', '.join(call_args)});\n"
    text += "solve satisfy;\n"
    return text


def var_args_oracle_args(inst: VarArgsInstance,
                         values: dict[str, Val]) -> list[Val]:
    out: list[Val] = []
    for i, a in enumerate(inst.args):
        if isinstance(a, Val):
            out.append(a)
        elif isinstance(a, VarDomain):
            out.append(values[f"v{i}"])
        elif isinstance(a, tuple):
            elems: list[Val] = []
            kind: str | None = None
            for j, d in enumerate(a, 1):
                if isinstance(d, Val):
                    elems.append(d)
                    kind = kind or d.kind
                else:
                    value = values[f"v{i}_{j}"]
                    elems.append(value)
                    kind = kind or value.kind
            out.append(Val("setarray" if kind == "set" else "array",
                           tuple(elems)))
        else:
            raise ValueError(a)
    return out


def _val_key(v: Val):
    if v.kind == "int":
        return ("i", v.value)
    if v.kind == "bool":
        return ("b", v.value)
    if v.kind == "set":
        return ("s", tuple(v.value))
    raise ValueError(v.kind)


def var_args_assignment_key(inst: VarArgsInstance,
                            values: dict[str, Val]) -> tuple:
    return tuple((name, _val_key(values[name]))
                 for name, _ in var_args_slots(inst))


_SET_LINE = re.compile(r"^\s*([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(.+?)\s*;\s*$")


def parse_var_args_solution(block: str) -> dict[str, Val]:
    """Parse one `leanfzn solve` text solution block into scalar `Val`s.

    Only the scalar declarations the variable-argument emitter produces are
    accepted; an array/`array1d` line is a harness bug, not a value.
    """
    values: dict[str, Val] = {}
    for line in block.splitlines():
        s = line.strip()
        if not s or s == "----------":
            continue
        m = _SET_LINE.match(line)
        if not m:
            raise ValueError(f"unparseable solution line: {line!r}")
        name, raw = m.group(1), m.group(2).strip()
        if name.startswith(VAR_ARG_PREFIX):
            # The exclusion temporaries are solver input, not source
            # variables; `--all-vars` prints them, but the assignment key
            # and the checker witness must not contain them.
            continue
        if raw in ("true", "false"):
            value = Val("bool", raw == "true")
        elif re.fullmatch(r"-?\d+", raw):
            value = Val("int", int(raw))
        elif raw.startswith("{") and raw.endswith("}"):
            inner = raw[1:-1].strip()
            elems = [] if not inner else [
                int(x.strip()) for x in inner.split(",")]
            value = Val("set", tuple(sorted(set(elems))))
        else:
            raise ValueError(f"unparseable solution value: {line!r}")
        if name in values:
            raise ValueError(f"duplicate solution entry for {name}")
        values[name] = value
    return values


def strip_var_args_temporaries(block: str) -> str:
    """Remove the exclusion declarations from a solver solution block."""
    keep: list[str] = []
    for line in block.splitlines():
        s = line.strip()
        if s == "----------":
            continue
        m = _SET_LINE.match(line)
        if m and m.group(1).startswith(VAR_ARG_PREFIX):
            continue
        keep.append(line)
    return "".join(line + "\n" for line in keep) + "----------\n"


def _set_literal(dom: VarDomain, value: Val) -> str:
    universe = set(dom.universe)
    elems = sorted(set(value.value))
    if not set(elems) <= universe:
        raise ValueError(f"set {elems} is outside universe {dom.universe}")
    return "{" + ", ".join(str(i) for i in elems) + "}"


def var_args_exclusion_text(inst: VarArgsInstance,
                            values: dict[str, Val], step: int) -> str:
    """Declarations and clauses forbidding one complete assignment.

    `bool_clause(pos, neg)` is `OR(pos) or OR(not neg)`.  An integer or set
    variable contributes a reified disequality; a Boolean variable is already
    a literal (`x=false` -> positive, `x=true` -> negative).
    """
    decls: list[str] = []
    pos: list[str] = []
    neg: list[str] = []
    for i, (name, dom) in enumerate(var_args_slots(inst)):
        prev = values[name]
        if dom.kind == "bool":
            if prev.value:
                neg.append(name)
            else:
                pos.append(name)
        elif dom.kind == "int":
            b = f"{VAR_ARG_PREFIX}b{step}_{i}"
            decls.append(f"var bool: {b};")
            decls.append(f"constraint int_ne_reif({name}, {prev.value}, {b});")
            pos.append(b)
        elif dom.kind == "set":
            # A literal set argument is one of the set-shape table's typed
            # arguments.  A variable set declaration with an initializer is
            # *not* in the compiled fragment, so pinning through `= {...}`
            # would make every non-ground set instance unsupported.
            b = f"{VAR_ARG_PREFIX}b{step}_{i}"
            decls.append(f"var bool: {b};")
            decls.append(f"constraint set_ne_reif({name}, "
                         f"{_set_literal(dom, prev)}, {b});")
            pos.append(b)
        else:
            raise ValueError(dom.kind)
    decls.append(f"constraint bool_clause([{', '.join(pos)}], "
                 f"[{', '.join(neg)}]);")
    return "".join(line + "\n" for line in decls)


@dataclass
class VarArgsOutcome:
    status: str                  # "agree" | "disagree" | ...
    oracle_count: int = 0
    solver_count: int = 0
    detail: str = ""
    witness: dict | None = None


def _arg_json(args: list[Val]) -> list:
    return [a.to_json() for a in args]


def enumerate_var_args(inst: VarArgsInstance, oracle_eval,
                       max_assignments: int = 100000):
    """Enumerate the oracle over exactly the instance's declared domains.

    Returns `(oracle_true, malformed, errors)` where `oracle_true` maps the
    assignment key to its argument list, `malformed` lists decodability-gate
    failures (GC2), and `errors` lists oracle protocol/absent answers.
    """
    slots = var_args_slots(inst)
    size = 1
    for _, dom in slots:
        size *= len(dom.values())
    if size > max_assignments:
        raise ValueError(f"{inst.name}: domain product {size} is too large")
    true: dict[tuple, list[Val]] = {}
    malformed: list[dict] = []
    errors: list[dict] = []
    for combo in itertools.product(*(dom.values() for _, dom in slots)):
        values = {name: value for (name, _), value in zip(slots, combo)}
        args = var_args_oracle_args(inst, values)
        resp = oracle_eval(inst.name, args)
        if not isinstance(resp, dict) or "error" in resp:
            errors.append({"args": _arg_json(args),
                           "detail": str(resp)[:200]})
            continue
        if resp.get("decodes") is False:
            malformed.append({"args": _arg_json(args)})
            continue
        if "lean" not in resp:
            errors.append({"args": _arg_json(args),
                           "detail": "oracle answer has no 'lean' field"})
            continue
        if resp["lean"]:
            true[var_args_assignment_key(inst, values)] = args
    return true, malformed, errors


def compare_var_args_instance(
    inst: VarArgsInstance,
    workdir: Path,
    oracle_eval,
    leanfzn,
    timeout: int,
    *,
    solve_fn=run_leanfzn_solve,
    check_fn=run_leanfzn_check,
    max_solutions: int = VAR_ARG_MAX_SOLUTIONS,
) -> VarArgsOutcome:
    """Enumerate one instance's solver solutions and compare them to the oracle.

    `solve_fn`/`check_fn` are injectable so `--self-test` can exercise the
    enumeration, aggregation and checker-contradiction paths without Lean or a
    solver binary.  The real functions run `leanfzn solve`/`leanfzn check`.
    """
    base_path = workdir / "base.fzn"
    base_text = var_args_base_text(inst)
    base_path.write_text(base_text, encoding="utf-8")
    oracle_true, malformed, oracle_errors = enumerate_var_args(
        inst, oracle_eval)
    if oracle_errors:
        return VarArgsOutcome("oracle_error", len(oracle_true), 0,
                              detail=str(oracle_errors[0]),
                              witness=oracle_errors[0])
    if malformed:
        return VarArgsOutcome("oracle_malformed", len(oracle_true), 0,
                              detail=f"{len(malformed)} ground assignment(s) "
                                     f"fail the GC2 decodability gate",
                              witness=malformed[0])

    seen: dict[tuple, list[Val]] = {}
    blocked: list[dict[str, Val]] = []
    call = 0
    while True:
        call += 1
        step_path = workdir / "step.fzn"
        step_text = base_text
        if blocked:
            # FlatZinc requires every declaration before the first
            # constraint, so the temporary declarations (from all blocked
            # assignments) come before all exclusion clauses; the base
            # constraint follows them.
            prefix, rest = step_text.split("constraint ", 1)
            decls: list[str] = []
            clauses: list[str] = []
            for idx, values in enumerate(blocked):
                for line in var_args_exclusion_text(
                        inst, values, idx).splitlines():
                    if line.startswith("var "):
                        decls.append(line)
                    elif line.startswith("constraint "):
                        clauses.append(line)
                    else:
                        raise ValueError(
                            f"unexpected exclusion line: {line!r}")
            ex = "".join(line + "\n" for line in decls + clauses)
            step_text = prefix + ex + "constraint " + rest
        step_path.write_text(step_text, encoding="utf-8")
        sres = solve_fn(step_path, leanfzn, timeout)
        if sres.status == "unsat":
            break
        if sres.status in ("unsupported", "unknown", "error"):
            return VarArgsOutcome(sres.status, len(oracle_true), len(seen),
                                  detail=sres.detail)
        if sres.status != "sat":
            return VarArgsOutcome("solver_error", len(oracle_true), len(seen),
                                  detail=f"unexpected solve status {sres.status}")
        if not sres.witnesses:
            return VarArgsOutcome("parse_error", len(oracle_true), len(seen),
                                  detail="sat without a solution block")
        for block in sres.witnesses:
            try:
                assignment = parse_var_args_solution(block)
            except ValueError as exc:
                return VarArgsOutcome("parse_error", len(oracle_true),
                                      len(seen), detail=str(exc))
            base_names = [name for name, _ in var_args_slots(inst)]
            missing = [n for n in base_names if n not in assignment]
            if missing:
                return VarArgsOutcome(
                    "parse_error", len(oracle_true), len(seen),
                    detail=f"solution misses {missing[:3]}")
            unexpected = [n for n in assignment if n not in base_names]
            if unexpected:
                return VarArgsOutcome(
                    "parse_error", len(oracle_true), len(seen),
                    detail=f"solution has unexpected names {unexpected[:3]}")
            values = {n: assignment[n] for n in base_names}
            key = var_args_assignment_key(inst, values)
            if key in seen:
                return VarArgsOutcome(
                    "solver_error", len(oracle_true), len(seen),
                    detail="solver repeated a blocked assignment; the "
                           "exclusion constraint was not effective")
            args = var_args_oracle_args(inst, values)
            if key not in oracle_true:
                # The solver found an assignment the oracle did not: an extra
                # solution (a semantic disagreement), not a count artefact.
                resp = oracle_eval(inst.name, args)
                source = "oracle_false" if resp.get("lean") is False \
                    else "oracle_no_answer"
                return VarArgsOutcome(
                    "disagree", len(oracle_true), len(seen) + 1,
                    detail=f"extra solver solution ({source})",
                    witness={"args": _arg_json(args), "source": source})
            rc, msg = check_fn(base_path,
                               strip_var_args_temporaries(block),
                               leanfzn, workdir, timeout)
            if rc != 0:
                return VarArgsOutcome(
                    "checker_contradiction", len(oracle_true), len(seen) + 1,
                    detail=f"leanfzn check rejected a solver solution "
                           f"(rc={rc}: {msg!r})",
                    witness={"args": _arg_json(args)})
            seen[key] = args
            blocked.append(values)
            if len(seen) > max_solutions:
                return VarArgsOutcome(
                    "enumeration_limit", len(oracle_true), len(seen),
                    detail=f"more than {max_solutions} solutions")

    if set(seen) != set(oracle_true):
        extra = [oracle_true[k] for k in set(oracle_true) - set(seen)]
        return VarArgsOutcome(
            "disagree", len(oracle_true), len(seen),
            detail=f"oracle has {len(oracle_true)} solution(s), solver "
                   f"enumerated {len(seen)}",
            witness={"missing": _arg_json(extra[0])} if extra else None)
    return VarArgsOutcome("agree", len(oracle_true), len(seen),
                          detail="solution sets agree")


@dataclass
class VarArgsTally:
    """Per-name counts for `--var-args`; every failure bucket is fatal.

    `completed` counts instances whose enumeration finished and whose sets
    agreed; `generated` counts instances attempted.  A name only satisfies the
    coverage criterion when `completed >= instances_requested`.
    """
    instances_requested: int = 0
    instances_generated: int = 0
    instances_completed: int = 0
    oracle_solutions: int = 0
    solver_solutions: int = 0
    sat_agree: int = 0
    unsat_agree: int = 0
    disagree: list = field(default_factory=list)
    checker_contradiction: list = field(default_factory=list)
    oracle_error: list = field(default_factory=list)
    oracle_malformed: list = field(default_factory=list)
    solver_unsupported: list = field(default_factory=list)
    solver_unknown: list = field(default_factory=list)
    solver_error: list = field(default_factory=list)
    parse_error: list = field(default_factory=list)
    enumeration_limit: list = field(default_factory=list)
    skipped: list = field(default_factory=list)

    def record(self, index: int, outcome: VarArgsOutcome) -> None:
        self.instances_generated += 1
        self.oracle_solutions += outcome.oracle_count
        self.solver_solutions += outcome.solver_count
        entry = {"instance": index,
                 "oracle_solutions": outcome.oracle_count,
                 "solver_solutions": outcome.solver_count,
                 "detail": outcome.detail}
        if outcome.witness is not None:
            entry["witness"] = outcome.witness
        if outcome.status == "agree":
            self.instances_completed += 1
            if outcome.oracle_count:
                self.sat_agree += 1
            else:
                self.unsat_agree += 1
            return
        bucket = {
            "disagree": self.disagree,
            "checker_contradiction": self.checker_contradiction,
            "oracle_error": self.oracle_error,
            "oracle_malformed": self.oracle_malformed,
            "unsupported": self.solver_unsupported,
            "unknown": self.solver_unknown,
            "error": self.solver_error,
            "solver_error": self.solver_error,
            "parse_error": self.parse_error,
            "enumeration_limit": self.enumeration_limit,
        }.get(outcome.status)
        if bucket is None:
            self.solver_error.append(entry)
        else:
            bucket.append(entry)

    def as_json(self) -> dict:
        return {
            "instances_requested": self.instances_requested,
            "instances_generated": self.instances_generated,
            "instances_completed": self.instances_completed,
            "oracle_solutions": self.oracle_solutions,
            "solver_solutions": self.solver_solutions,
            "sat_agree": self.sat_agree,
            "unsat_agree": self.unsat_agree,
            "disagree": self.disagree,
            "checker_contradiction": self.checker_contradiction,
            "oracle_error": self.oracle_error,
            "oracle_malformed": self.oracle_malformed,
            "solver_unsupported": self.solver_unsupported,
            "solver_unknown": self.solver_unknown,
            "solver_error": self.solver_error,
            "parse_error": self.parse_error,
            "enumeration_limit": self.enumeration_limit,
            "skipped": self.skipped,
        }


def run_var_args(args) -> int:
    """The `--var-args` driver: only the oracle and `leanfzn` are required."""
    leanfzn_bin = Path(args.leanfzn) if args.leanfzn else LEANFZN
    missing = [str(p) for p in (ORACLE, leanfzn_bin) if not p.is_file()]
    if missing:
        print("FAIL: missing tool(s): " + ", ".join(missing), file=sys.stderr)
        return 1
    shapes = load_shapes()
    if not shapes:
        print("FAIL: no predicate shape table (predicate_shapes.json)",
              file=sys.stderr)
        return 1

    if args.instances is not None:
        instances = args.instances
    else:
        instances = 2 if args.quick else 25
    budget = args.budget_s if args.budget_s is not None else (
        600.0 if args.quick else 3600.0)
    out = Path(args.out or (ROOT / "tmp/w5/var-args"))
    out.mkdir(parents=True, exist_ok=True)

    names = list(VAR_ARG_NAMES)
    if args.predicate:
        names = [n for n in names if n == args.predicate]
        if not names:
            print(f"unknown variable-argument predicate {args.predicate!r}",
                  file=sys.stderr)
            return 2

    oracle = None
    reports: dict[str, dict] = {}
    started = time.monotonic()
    critical_stop: str | None = None
    try:
        oracle = Oracle()
        available = set(oracle.predicates)
        with tempfile.TemporaryDirectory(prefix="pred-var-args-") as tmp:
            root = Path(tmp)
            for name in names:
                tally = VarArgsTally(instances_requested=instances)
                if name not in available:
                    tally.skipped.append("not a checkable name in fullInterpB")
                    reports[name] = tally.as_json()
                    print(f"{name}: SKIP (not in fullInterpB)", flush=True)
                    continue
                work = root / name
                work.mkdir(parents=True, exist_ok=True)
                for index in range(instances):
                    if time.monotonic() - started > budget:
                        tally.skipped.append("wall-clock budget exhausted")
                        break
                    inst = var_args_instance(name, args.seed, index)
                    try:
                        outcome = compare_var_args_instance(
                            inst, work, oracle.eval, leanfzn_bin,
                            args.timeout)
                    except ValueError as exc:
                        tally.parse_error.append({
                            "instance": index, "detail": str(exc)})
                        break
                    tally.record(index, outcome)
                    if outcome.status == "checker_contradiction":
                        critical_stop = f"{name}: {outcome.detail}"
                        break
                    if outcome.status in ("disagree", "oracle_error",
                                          "oracle_malformed", "parse_error",
                                          "enumeration_limit", "error",
                                          "solver_error"):
                        break
                reports[name] = tally.as_json()
                print(
                    f"{name}: {tally.instances_completed}/"
                    f"{tally.instances_requested} agree "
                    f"(solutions {tally.solver_solutions}/"
                    f"{tally.oracle_solutions}), "
                    f"{len(tally.disagree)} disagree, "
                    f"{len(tally.checker_contradiction)} checker-contradiction, "
                    f"{len(tally.solver_unsupported)} unsupported, "
                    f"{len(tally.solver_unknown)} unknown, "
                    f"{len(tally.solver_error) + len(tally.parse_error)} error",
                    flush=True)
                if critical_stop is not None:
                    break
    finally:
        if oracle is not None:
            oracle.close()

    totals = {
        "names": len(reports),
        "instances": sum(r["instances_completed"] for r in reports.values()),
        "instances_requested": sum(r["instances_requested"]
                                   for r in reports.values()),
        "oracle_solutions": sum(r["oracle_solutions"]
                                for r in reports.values()),
        "solver_solutions": sum(r["solver_solutions"]
                                for r in reports.values()),
        "sat_agree": sum(r["sat_agree"] for r in reports.values()),
        "unsat_agree": sum(r["unsat_agree"] for r in reports.values()),
        "disagree": sum(len(r["disagree"]) for r in reports.values()),
        "checker_contradiction": sum(
            len(r["checker_contradiction"]) for r in reports.values()),
        "oracle_error": sum(len(r["oracle_error"]) for r in reports.values()),
        "oracle_malformed": sum(len(r["oracle_malformed"])
                                for r in reports.values()),
        "solver_unsupported": sum(len(r["solver_unsupported"])
                                  for r in reports.values()),
        "solver_unknown": sum(len(r["solver_unknown"])
                              for r in reports.values()),
        "solver_error": sum(
            len(r["solver_error"]) + len(r["parse_error"])
            + len(r["enumeration_limit"]) for r in reports.values()),
        "short_names": sum(
            1 for r in reports.values()
            if r["instances_completed"] < r["instances_requested"]
            or r["skipped"]),
        "zero_names": sum(1 for r in reports.values()
                          if r["instances_completed"] == 0),
    }
    summary = {
        "mode": "var-args",
        "seed": args.seed,
        "quick": args.quick,
        "instances_per_predicate": instances,
        "wall_s": round(time.monotonic() - started, 1),
        "predicates": reports,
        "totals": totals,
    }
    (out / "report.json").write_text(json.dumps(summary, indent=1) + "\n",
                                     encoding="utf-8")
    print(f"VAR-ARGS {json.dumps(totals)} wall={summary['wall_s']}s")

    status, reasons = decide_var_args(totals)
    for reason in reasons:
        print(f"FAIL: {reason}", file=sys.stderr)
    if critical_stop is not None:
        print(f"CRITICAL: {critical_stop}", file=sys.stderr)
    return status


def decide_var_args(totals: dict) -> tuple[int, list[str]]:
    """Exit policy for `--var-args`.

    Every bucket is fatal: a disagreement, a checker contradiction, an oracle
    error, a malformed ground assignment, an unsupported/unknown/error solver
    outcome, a parse failure, or a name with fewer completed instances than
    requested.  The policy is deliberately stricter than the value mode: the
    task's acceptance criterion is exact counts for every supported name, so a
    short name is a coverage failure, not a skip.
    """
    reasons: list[str] = []
    if totals.get("names", 0) == 0:
        reasons.append("no predicate name was selected")
    if totals.get("instances", 0) == 0:
        reasons.append("no variable-argument instance was compared")
    if totals.get("short_names", 0):
        reasons.append(f"{totals['short_names']} name(s) have fewer completed "
                       f"instances than requested")
    if totals.get("disagree", 0):
        reasons.append(f"{totals['disagree']} solution-set disagreement(s)")
    if totals.get("checker_contradiction", 0):
        reasons.append(f"CRITICAL: {totals['checker_contradiction']} "
                       f"solver/checker contradiction(s)")
    if totals.get("oracle_error", 0):
        reasons.append(f"{totals['oracle_error']} oracle error(s)")
    if totals.get("oracle_malformed", 0):
        reasons.append(f"{totals['oracle_malformed']} malformed ground "
                       f"assignment(s) in the oracle enumeration")
    if totals.get("solver_unsupported", 0):
        reasons.append(f"{totals['solver_unsupported']} unsupported "
                       f"variable-argument instance(s)")
    if totals.get("solver_unknown", 0):
        reasons.append(f"{totals['solver_unknown']} unknown/timeout "
                       f"variable-argument instance(s)")
    if totals.get("solver_error", 0):
        reasons.append(f"{totals['solver_error']} solver/parse/enumeration "
                       f"error(s)")
    return (1 if reasons else 0), reasons


# ---------------------------------------------- constant-argument differential
#
# `--const-args` sweeps the *constant-argument* shapes of the compiled
# fragment.  The corpus normally lets MiniZinc fold parameters first, so the
# solver never sees calls such as `bool_eq(r, false)` or `set_in(x, {})`.
# Hand-written FlatZinc does.  For every name `--var-args` claims as supported,
# this mode builds one or more base calls and, for each nonempty proper subset
# of the argument positions (and, inside an array argument, each nonempty
# proper subset of its variable elements), replaces the selected positions by
# constant literals while leaving at least one variable.  The solution set is
# then compared with the oracle exactly as in C5 (`--var-args`).
#
# The C5 enumeration machinery is reused unchanged: a constant-argument
# instance is a `VarArgsInstance` whose tuple arguments may mix `VarDomain`
# slots with `Val` elements.  The comparison therefore checks the assignment
# *sets*, not just counts.
#
# Every shape is expected to agree.  `--report-only` exists for investigating
# a future coverage gap: it tolerates `unsupported` (exit 3) and `gave up`
# (exit 4), but a `disagree` is a wrong answer and always fails the run.

CONST_ARGS_MAX_SOLUTIONS = VAR_ARG_MAX_SOLUTIONS
# A template index whose generated set universes stay small: the set-relation
# families compute `_va_set_universe(index)`, and index 13 gives a singleton
# universe.  C5 owns set-universe breadth; R3a owns constant shapes.
CONST_ARGS_TEMPLATE_INDEX = 13
# How many deterministic family-generator seeds to probe for distinct
# variable/constant layouts.  The structural layouts repeat quickly; the
# deduplication keeps only the distinct ones.
CONST_ARGS_TEMPLATE_PROBES = 24


@dataclass(frozen=True)
class ConstArgsVariant:
    """One constant-argument shape and the call it generates."""
    label: str                 # "known:..." | "pos:0,1" | "elem1:2,3"
    instance: VarArgsInstance


# The seven names/classes that fail on `main` c727267 and the expected bucket.
# `bool_eq` has two calls in the brief; either one is the same class.
# R3b fixed the five non-extreme classes; R3c fixed the two array extremes
# (the all-variable length 3/4 search obtained an answer instead of giving
# up), so all seven now keep the agreeing answer: the same pinned calls must
# keep agreeing (a tightening, not a loosening).
CONST_ARGS_KNOWN: tuple[tuple[str, tuple[str, ...], str], ...] = (
    ("bool_eq", ("known:bool_eq/r-false", "known:bool_eq/true-r"),
     "agree"),
    ("bool_xor", ("known:bool_xor/r-true-true",), "agree"),
    ("bool_and", ("known:bool_and/r-true-true",), "agree"),
    ("bool_or", ("known:bool_or/false-r-true",), "agree"),
    ("array_int_maximum", ("known:array_int_maximum/3var",), "agree"),
    ("array_int_minimum", ("known:array_int_minimum/4var",), "agree"),
    ("set_in", ("known:set_in/x-empty",), "agree"),
)


def _const_known_instances() -> list[tuple[str, VarArgsInstance]]:
    """The seven known repros, pinned as literal calls.

    The array extremes use mismatched result/element domains: on the old
    tree the core search picked a value it later rejected and reported exit 4
    (the documented failure).  Matching domains could hide that by happening
    to pick a consistent value first, so the pinned shape keeps the ranges
    from the R3a repro (result `-1..1`, elements `0..2`); it must now agree.
    """
    def bn() -> VarDomain:
        return VarDomain("bool")

    return [
        ("known:bool_eq/r-false",
         VarArgsInstance("bool_eq", [bn(), Val("bool", False)])),
        ("known:bool_eq/true-r",
         VarArgsInstance("bool_eq", [Val("bool", True), bn()])),
        ("known:bool_xor/r-true-true",
         VarArgsInstance("bool_xor", [bn(), Val("bool", True),
                                      Val("bool", True)])),
        ("known:bool_and/r-true-true",
         VarArgsInstance("bool_and", [bn(), Val("bool", True),
                                      Val("bool", True)])),
        ("known:bool_or/false-r-true",
         VarArgsInstance("bool_or", [Val("bool", False), bn(),
                                     Val("bool", True)])),
        ("known:set_in/x-empty",
         VarArgsInstance("set_in", [VarDomain("int", 0, 2),
                                    Val("set", ())])),
        ("known:array_int_maximum/3var",
         VarArgsInstance("array_int_maximum",
                         [VarDomain("int", -1, 1),
                          tuple(VarDomain("int", 0, 2) for _ in range(3))])),
        ("known:array_int_minimum/4var",
         VarArgsInstance("array_int_minimum",
                         [VarDomain("int", -1, 1),
                          tuple(VarDomain("int", 0, 2) for _ in range(4))])),
    ]


def _const_array(elems: list[Val]) -> Val:
    """Canonicalise an all-constant array element list."""
    if elems and elems[0].kind == "set":
        return Val("setarray", tuple(elems))
    return Val("array", tuple(elems))


def _const_pick(dom: VarDomain, salt: int) -> Val:
    """A deterministic constant from a slot's declared domain."""
    vals = dom.values()
    if dom.kind == "bool":
        # Alternate, so a position sweep tries both Boolean literals.
        return vals[salt % 2]
    return vals[salt % len(vals)]


def _constify_arg(a, salt: int, *, keep: set[int] | None = None):
    """Replace a variable scalar/array by constants.

    `keep` names array-element indices (1-based) that must stay variable; it
    is only meaningful for tuple arguments.
    """
    if isinstance(a, VarDomain):
        return _const_pick(a, salt)
    if isinstance(a, tuple):
        elems: list[Val] = []
        for j, d in enumerate(a, 1):
            if isinstance(d, Val):
                elems.append(d)
            elif keep is not None and j in keep:
                elems.append(d)
            elif isinstance(d, VarDomain):
                elems.append(_const_pick(d, salt + j))
            else:
                raise ValueError(f"bad array element {d!r}")
        return _const_array(elems) if not any(
            isinstance(e, VarDomain) for e in elems) else tuple(elems)
    if isinstance(a, Val):
        return a
    raise ValueError(f"bad argument {a!r}")


def _const_shape_of_arg(a):
    """A value-insensitive-ish signature used to deduplicate variants."""
    if isinstance(a, Val):
        if a.kind in ("array", "setarray"):
            return (a.kind, tuple(_const_shape_of_arg(e) for e in a.value))
        if a.kind == "bool":
            return ("bool", a.value)
        if a.kind == "set":
            return ("set", tuple(a.value))
        return ("int", a.value)
    if isinstance(a, VarDomain):
        return ("var", a.kind, a.lo, a.hi, a.universe)
    if isinstance(a, tuple):
        return ("array", tuple(_const_shape_of_arg(e) for e in a))
    raise ValueError(f"bad argument {a!r}")


def _const_instance_ok(inst: VarArgsInstance) -> bool:
    return bool(var_args_slots(inst))


def _const_template_key(inst: VarArgsInstance) -> tuple:
    """The structural shape of a template, ignoring literal values/domains.

    Two templates with the same constant/variable pattern and array lengths
    generate the same constant-argument shapes, so the sweep keeps one.
    """
    def one(a):
        if isinstance(a, Val):
            if a.kind in ("array", "setarray"):
                return (a.kind, tuple(e.kind for e in a.value))
            return ("const", a.kind)
        if isinstance(a, VarDomain):
            return ("var", a.kind)
        if isinstance(a, tuple):
            return ("array", tuple(
                ("const", e.kind) if isinstance(e, Val) else ("var", e.kind)
                for e in a))
        raise ValueError(f"bad argument {a!r}")
    return tuple(one(a) for a in inst.args)


def _const_templates(name: str, seed: int) -> list[VarArgsInstance]:
    """Distinct variable/constant layouts the family generator produces.

    The sweep probes a range of deterministic seeds and keeps one template per
    structural layout, so `int_eq` gets its all-variable layout (and with it
    both one-literal operand sizes) without keeping ten copies that differ
    only in integer domains.
    """
    if name in ("array_int_maximum", "array_int_minimum"):
        # C5 only generates the two-element rewrite.  Probe the same family
        # for length two, then add the 3/4 element shapes R3c owes.
        out: list[VarArgsInstance] = []
        seen: set[tuple] = set()
        for k in range(CONST_ARGS_TEMPLATE_PROBES):
            inst = var_args_instance(name, seed, CONST_ARGS_TEMPLATE_INDEX + k)
            key = _const_template_key(inst)
            if key not in seen:
                seen.add(key)
                out.append(inst)
        for length in (1, 3, 4):
            out.append(VarArgsInstance(name, [
                VarDomain("int", -1, 1),
                tuple(VarDomain("int", 0, 2) for _ in range(length))]))
        return out
    out = []
    seen = set()
    for k in range(CONST_ARGS_TEMPLATE_PROBES):
        inst = var_args_instance(name, seed, CONST_ARGS_TEMPLATE_INDEX + k)
        key = _const_template_key(inst)
        if key in seen:
            continue
        seen.add(key)
        out.append(inst)
    return out


def const_args_variants(name: str, seed: int,
                        template_probes: int = CONST_ARGS_TEMPLATE_PROBES,
                        ) -> list[ConstArgsVariant]:
    """Every constant-argument shape generated for one predicate name.

    The known repros come first, so `--quick`/`--instances` still exercises
    them.  Generic variants take nonempty proper subsets of the argument
    positions and, within each array position, nonempty proper subsets of its
    variable elements.  At least one variable always remains; an all-constant
    call is ground and belongs to the value differential, not here.
    """
    variants: list[ConstArgsVariant] = []
    seen: set[tuple] = set()

    def add(label: str, inst: VarArgsInstance) -> bool:
        if not _const_instance_ok(inst):
            return False
        key = tuple(_const_shape_of_arg(a) for a in inst.args)
        if key in seen:
            return False
        seen.add(key)
        variants.append(ConstArgsVariant(label, inst))
        return True

    for label, inst in _const_known_instances():
        if inst.name == name:
            add(label, inst)

    if name in ("array_int_maximum", "array_int_minimum"):
        # Variable-only array-length controls: R3c makes the native
        # all-variable extreme complete for every nonempty length, so the
        # 3/4-element shapes are part of the enforced sweep.
        add("base:2", var_args_instance(name, seed,
                                        CONST_ARGS_TEMPLATE_INDEX))
        for length in (3, 4):
            add(f"base:{length}",
                VarArgsInstance(name, [
                    VarDomain("int", 0, 2),
                    tuple(VarDomain("int", 0, 2) for _ in range(length))]))

    templates = _const_templates(name, seed)[:template_probes]
    for ti, template in enumerate(templates):
        tlabel = f"t{ti}"
        var_positions = [i for i, a in enumerate(template.args)
                         if _arg_has_var(a)]
        for r in range(1, len(var_positions)):
            for subset in itertools.combinations(var_positions, r):
                chosen = set(subset)
                args = [_constify_arg(a, 9 + i)
                        if i in chosen else a
                        for i, a in enumerate(template.args)]
                add(tlabel + "/pos:" + ",".join(map(str, subset)),
                    VarArgsInstance(name, args))

        # Element-level constants: an array argument can be partially
        # constant even when no whole argument position is.  This is what
        # reaches the four one-array names (`all_different`, ...), where a
        # whole-array constant would leave no variable at all.
        for i, a in enumerate(template.args):
            if not isinstance(a, tuple):
                continue
            elems = [j for j, d in enumerate(a, 1)
                     if isinstance(d, VarDomain)]
            for r in range(1, len(elems)):
                for subset in itertools.combinations(elems, r):
                    keep = set(elems) - set(subset)
                    args = [_constify_arg(b, 3 + 5 * k, keep=keep)
                            if k == i else b
                            for k, b in enumerate(template.args)]
                    if not _const_instance_ok(VarArgsInstance(name, args)):
                        continue
                    add(tlabel + f"/elem{i}:" + ",".join(map(str, subset)),
                        VarArgsInstance(name, args))
    return variants


def _const_arg_json(a):
    if isinstance(a, Val):
        return a.to_json()
    if isinstance(a, VarDomain):
        return {"var": a.kind,
                "lo": a.lo if a.kind == "int" else None,
                "hi": a.hi if a.kind == "int" else None,
                "universe": list(a.universe) if a.kind == "set" else None}
    if isinstance(a, tuple):
        return {"array": [_const_arg_json(e) for e in a]}
    raise ValueError(f"bad argument {a!r}")


def _const_dom_text(dom: VarDomain) -> str:
    if dom.kind == "int":
        return f":{dom.lo}..{dom.hi}"
    if dom.kind == "bool":
        return ":bool"
    if dom.kind == "set":
        lo, hi = dom.universe[0], dom.universe[-1]
        return f":set of {lo}..{hi}"
    raise ValueError(dom.kind)


def _const_render_instance(inst: VarArgsInstance) -> str:
    """The call in the harness's variable-and-constant dialect."""
    parts: list[str] = []
    for i, a in enumerate(inst.args):
        if isinstance(a, VarDomain):
            parts.append(f"v{i}{_const_dom_text(a)}")
        elif isinstance(a, tuple):
            elems: list[str] = []
            for j, d in enumerate(a, 1):
                if isinstance(d, VarDomain):
                    elems.append(f"v{i}_{j}{_const_dom_text(d)}")
                elif isinstance(d, Val):
                    elems.append(d.to_mzn())
                else:
                    raise ValueError(f"bad array element {d!r}")
            parts.append("[" + ", ".join(elems) + "]")
        elif isinstance(a, Val):
            parts.append(a.to_mzn())
        else:
            raise ValueError(f"bad argument {a!r}")
    return f"{inst.name}({', '.join(parts)})"


@dataclass
class ConstArgsTally:
    """Per-name counts for `--const-args`.

    `agree`, `unsupported`, `gave_up` and `disagree` are the four outcomes the
    brief asks for; the remaining buckets are harness/tool failures and are
    always fatal.
    """
    instances_requested: int = 0
    instances_generated: int = 0
    instances_available: int = 0
    agree: int = 0
    unsupported: list = field(default_factory=list)
    gave_up: list = field(default_factory=list)
    disagree: list = field(default_factory=list)
    checker_contradiction: list = field(default_factory=list)
    oracle_error: list = field(default_factory=list)
    oracle_malformed: list = field(default_factory=list)
    solver_error: list = field(default_factory=list)
    parse_error: list = field(default_factory=list)
    enumeration_limit: list = field(default_factory=list)
    skipped: list = field(default_factory=list)
    known: dict = field(default_factory=dict)

    def record(self, variant: ConstArgsVariant,
               outcome: VarArgsOutcome) -> None:
        self.instances_generated += 1
        inst = variant.instance
        entry = {
            "variant": variant.label,
            "call": _const_render_instance(inst),
            "args": [_const_arg_json(a) for a in inst.args],
            "fzn": var_args_base_text(inst),
            "oracle_solutions": outcome.oracle_count,
            "solver_solutions": outcome.solver_count,
            "detail": outcome.detail,
        }
        if outcome.witness is not None:
            entry["witness"] = outcome.witness
        if variant.label.startswith("known:"):
            self.known[variant.label] = outcome.status
        if outcome.status == "agree":
            self.agree += 1
            return
        bucket = {
            "disagree": self.disagree,
            "checker_contradiction": self.checker_contradiction,
            "oracle_error": self.oracle_error,
            "oracle_malformed": self.oracle_malformed,
            "unsupported": self.unsupported,
            "unknown": self.gave_up,
            "error": self.solver_error,
            "solver_error": self.solver_error,
            "parse_error": self.parse_error,
            "enumeration_limit": self.enumeration_limit,
        }.get(outcome.status)
        if bucket is None:
            self.solver_error.append(entry)
        else:
            bucket.append(entry)

    def as_json(self) -> dict:
        return {
            "instances_requested": self.instances_requested,
            "instances_generated": self.instances_generated,
            "instances_available": self.instances_available,
            "agree": self.agree,
            "unsupported": self.unsupported,
            "gave_up": self.gave_up,
            "disagree": self.disagree,
            "checker_contradiction": self.checker_contradiction,
            "oracle_error": self.oracle_error,
            "oracle_malformed": self.oracle_malformed,
            "solver_error": self.solver_error,
            "parse_error": self.parse_error,
            "enumeration_limit": self.enumeration_limit,
            "skipped": self.skipped,
            "known": self.known,
        }


def _known_class_status(reports: dict[str, dict]) -> dict[str, dict]:
    """Aggregate the seven known classes from the per-name reports."""
    out: dict[str, dict] = {}
    for cls, labels, expected in CONST_ARGS_KNOWN:
        hits = []
        for name, report in reports.items():
            for label in labels:
                if label in report.get("known", {}):
                    status = report["known"][label]
                    hits.append({"name": name, "variant": label,
                                 "status": status})
        out[cls] = {
            "expected": expected,
            "reproduced": any(h["status"] == expected for h in hits),
            "hits": hits,
        }
    return out


def decide_const_args(totals: dict, report_only: bool = False,
                      require_known: bool = False) -> tuple[int, list[str]]:
    """Exit policy for `--const-args`.

    A disagreement or a checker contradiction is always fatal: it is a wrong
    answer, not a coverage gap.  `--report-only` (for investigating a coverage
    gap; the gate does not use it) only exempts the two gap buckets,
    `unsupported` and `gave_up`; every harness/tool failure still fails.
    """
    reasons: list[str] = []
    if totals.get("names", 0) == 0:
        reasons.append("no predicate name was selected")
    if totals.get("instances", 0) == 0:
        reasons.append("no constant-argument instance was compared")
    if totals.get("short_names", 0):
        reasons.append(f"{totals['short_names']} name(s) have fewer generated "
                       f"instances than requested")
    if totals.get("no_variants", 0):
        reasons.append(f"{totals['no_variants']} name(s) generated no "
                       f"constant-argument variant")
    if totals.get("disagree", 0):
        reasons.append(f"{totals['disagree']} solution-set disagreement(s); "
                       f"a disagreement is a wrong answer")
    if totals.get("checker_contradiction", 0):
        reasons.append(f"CRITICAL: {totals['checker_contradiction']} "
                       f"solver/checker contradiction(s)")
    if totals.get("oracle_error", 0):
        reasons.append(f"{totals['oracle_error']} oracle error(s)")
    if totals.get("oracle_malformed", 0):
        reasons.append(f"{totals['oracle_malformed']} malformed ground "
                       f"assignment(s) in the oracle enumeration")
    if totals.get("solver_error", 0):
        reasons.append(f"{totals['solver_error']} solver/parse/enumeration "
                       f"error(s)")
    if not report_only:
        if totals.get("unsupported", 0):
            reasons.append(f"{totals['unsupported']} unsupported "
                           f"constant-argument instance(s)")
        if totals.get("gave_up", 0):
            reasons.append(f"{totals['gave_up']} gave-up constant-argument "
                           f"instance(s)")
    if require_known and not totals.get("known_all_reproduced", False):
        missing = [c for c, r in totals.get("known", {}).items()
                   if not r.get("reproduced")]
        reasons.append("known main failure(s) not reproduced: "
                       + ", ".join(missing))
    return (1 if reasons else 0), reasons


def _worklist_groups(entries: list[dict]) -> dict[tuple, list[dict]]:
    """Group gap entries by name, variant label and argument-kind shape."""
    groups: dict[tuple, list[dict]] = {}
    for entry in entries:
        if entry["variant"].startswith("known:"):
            continue
        groups.setdefault((entry.get("name", "?"), entry["variant"]),
                          []).append(entry)
    return groups


def write_const_args_worklist(path: Path, summary: dict) -> None:
    """Write the R3b/R3c work list from a finished const-args run."""
    totals = summary["totals"]
    reports = summary["predicates"]
    lines: list[str] = []
    lines.append("# R3a constant-argument worklist")
    lines.append("")
    lines.append(f"Generated by `{summary['command']}` on `main` "
                 f"`{summary.get('base_commit', 'c727267')}`.")
    lines.append("")
    lines.append(f"- names: {totals['names']}")
    lines.append(f"- instances compared: {totals['instances']}")
    lines.append(f"- agree: {totals['agree']}")
    lines.append(f"- unsupported: {totals['unsupported']}")
    lines.append(f"- gave up: {totals['gave_up']}")
    lines.append(f"- disagree: {totals['disagree']}")
    lines.append("")
    lines.append("A disagreement is a wrong answer: it must be escalated, not "
                 "tuned away.  This file lists every *other* unsupported or "
                 "gave-up shape; the seven known failures are section 1.")
    lines.append("")

    lines.append("## 1. Known failures on `main`")
    lines.append("")
    lines.append("| class | expected | reproduced | calls |")
    lines.append("|---|---|---|---|")
    for cls, info in summary["known"].items():
        calls = "; ".join(h["variant"] for h in info["hits"])
        expected = "gave_up" if info["expected"] == "unknown" \
            else info["expected"]
        lines.append(f"| `{cls}` | `{expected}` | "
                     f"{'yes' if info['reproduced'] else 'NO'} | {calls} |")
    lines.append("")
    for cls, info in summary["known"].items():
        lines.append(f"### `{cls}`")
        lines.append("")
        if not info["hits"]:
            lines.append("(not generated in this run)")
            lines.append("")
            continue
        for hit in info["hits"]:
            status = "gave_up" if hit["status"] == "unknown" \
                else hit["status"]
            lines.append(f"- `{hit['variant']}` -> `{status}`")
        lines.append("")

    for bucket, title, owner in (
            ("unsupported", "2. Other unsupported shapes", "R3b"),
            ("gave_up", "3. Other gave-up shapes", "R3c for "
             "`array_int_maximum`/`array_int_minimum`; R3b otherwise"),
    ):
        lines.append(f"## {title} (owner: {owner})")
        lines.append("")
        entries = []
        for name, report in reports.items():
            for entry in report.get(bucket, []):
                if entry.get("variant", "").startswith("known:"):
                    # The seven known repros are section 1; "other" means
                    # shapes beyond the brief's named failures.
                    continue
                entry = dict(entry)
                entry["name"] = name
                entries.append(entry)
        groups = _worklist_groups(entries)
        if not groups:
            lines.append("(none)")
            lines.append("")
            continue
        for (name, variant), group in sorted(groups.items()):
            first = group[0]
            lines.append(f"### `{name}` — `{variant}` "
                         f"({len(group)} instance(s))")
            lines.append("")
            lines.append(f"```flatzinc\n{first.get('fzn', '')}```")
            lines.append("")
            lines.append(f"Outcome: `{bucket}`; detail: "
                         f"`{first.get('detail', '')}`")
            lines.append("")
            calls = sorted({g["call"] for g in group})
            lines.append("Calls: " + "; ".join(f"`{c}`" for c in calls[:5]))
            lines.append("")
    (path.parent).mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines), encoding="utf-8")


def run_const_args(args) -> int:
    """The `--const-args` driver: only the oracle and `leanfzn` are needed."""
    leanfzn_bin = Path(args.leanfzn) if args.leanfzn else LEANFZN
    missing = [str(p) for p in (ORACLE, leanfzn_bin) if not p.is_file()]
    if missing:
        print("FAIL: missing tool(s): " + ", ".join(missing), file=sys.stderr)
        return 1
    if not load_shapes():
        print("FAIL: no predicate shape table (predicate_shapes.json)",
              file=sys.stderr)
        return 1

    names = list(VAR_ARG_NAMES)
    if args.predicate:
        names = [n for n in names if n == args.predicate]
        if not names:
            print(f"unknown constant-argument predicate {args.predicate!r}",
                  file=sys.stderr)
            return 2

    if args.instances is not None:
        cap = args.instances
    else:
        cap = 3 if args.quick else 0  # 0 = every generated variant
    budget = args.budget_s if args.budget_s is not None else (
        600.0 if args.quick else 3600.0)
    out = Path(args.out or (ROOT / "tmp/w5/const-args"))
    out.mkdir(parents=True, exist_ok=True)

    oracle = None
    reports: dict[str, dict] = {}
    started = time.monotonic()
    critical_stop: str | None = None
    try:
        oracle = Oracle()
        available = set(oracle.predicates)
        with tempfile.TemporaryDirectory(prefix="pred-const-args-") as tmp:
            root = Path(tmp)
            for name in names:
                variants = const_args_variants(name, args.seed)
                requested = len(variants) if cap <= 0 else min(cap, len(variants))
                tally = ConstArgsTally(instances_requested=requested,
                                       instances_available=len(variants))
                if name not in available:
                    tally.skipped.append("not a checkable name in fullInterpB")
                    reports[name] = tally.as_json()
                    print(f"{name}: SKIP (not in fullInterpB)", flush=True)
                    continue
                if not variants:
                    tally.skipped.append("no nonempty proper constant "
                                         "position with a variable left")
                    reports[name] = tally.as_json()
                    print(f"{name}: SKIP (no constant-argument variant)",
                          flush=True)
                    continue
                work = root / name
                work.mkdir(parents=True, exist_ok=True)
                for variant in variants[:requested]:
                    if time.monotonic() - started > budget:
                        tally.skipped.append("wall-clock budget exhausted")
                        break
                    try:
                        outcome = compare_var_args_instance(
                            variant.instance, work, oracle.eval, leanfzn_bin,
                            args.timeout)
                    except ValueError as exc:
                        tally.parse_error.append({
                            "variant": variant.label,
                            "call": _const_render_instance(variant.instance),
                            "detail": str(exc)})
                        break
                    tally.record(variant, outcome)
                    if outcome.status == "checker_contradiction":
                        critical_stop = f"{name} {variant.label}: " \
                                        f"{outcome.detail}"
                        break
                    if outcome.status == "disagree":
                        critical_stop = f"{name} {variant.label}: " \
                                        f"{outcome.detail}"
                        break
                    if outcome.status in ("oracle_error", "oracle_malformed",
                                          "parse_error", "enumeration_limit",
                                          "error", "solver_error"):
                        break
                reports[name] = tally.as_json()
                print(
                    f"{name}: {tally.agree} agree, "
                    f"{len(tally.unsupported)} unsupported, "
                    f"{len(tally.gave_up)} gave-up, "
                    f"{len(tally.disagree)} disagree "
                    f"({tally.instances_generated}/{requested})",
                    flush=True)
                if critical_stop is not None:
                    break
    finally:
        if oracle is not None:
            oracle.close()

    totals = {
        "names": len(reports),
        "instances": sum(r["instances_generated"] for r in reports.values()),
        "instances_requested": sum(r["instances_requested"]
                                   for r in reports.values()),
        "instances_available": sum(r["instances_available"]
                                   for r in reports.values()),
        "agree": sum(r["agree"] for r in reports.values()),
        "unsupported": sum(len(r["unsupported"]) for r in reports.values()),
        "gave_up": sum(len(r["gave_up"]) for r in reports.values()),
        "disagree": sum(len(r["disagree"]) for r in reports.values()),
        "checker_contradiction": sum(
            len(r["checker_contradiction"]) for r in reports.values()),
        "oracle_error": sum(len(r["oracle_error"]) for r in reports.values()),
        "oracle_malformed": sum(len(r["oracle_malformed"])
                                for r in reports.values()),
        "solver_error": sum(
            len(r["solver_error"]) + len(r["parse_error"])
            + len(r["enumeration_limit"]) for r in reports.values()),
        "short_names": sum(
            1 for r in reports.values()
            if r["instances_generated"] < r["instances_requested"]),
        "no_variants": sum(1 for r in reports.values()
                           if r["instances_available"] == 0),
        "skipped": sum(len(r["skipped"]) for r in reports.values()),
    }
    known = _known_class_status(reports)
    totals["known"] = known
    totals["known_all_reproduced"] = all(
        info["reproduced"] for info in known.values())
    summary = {
        "mode": "const-args",
        "command": "python3 Tests/Upstream/Predicates/differential.py "
                   + " ".join(sys.argv[1:]),
        "base_commit": _current_base_commit(),
        "seed": args.seed,
        "quick": args.quick,
        "report_only": args.report_only,
        "instances_cap": cap,
        "wall_s": round(time.monotonic() - started, 1),
        "predicates": reports,
        "known": known,
        "totals": totals,
    }
    (out / "report.json").write_text(json.dumps(summary, indent=1) + "\n",
                                     encoding="utf-8")
    if args.worklist:
        write_const_args_worklist(Path(args.worklist), summary)
    print(f"CONST-ARGS {json.dumps(totals)} wall={summary['wall_s']}s")

    status, reasons = decide_const_args(
        totals, report_only=args.report_only,
        require_known=args.require_known_failures)
    for reason in reasons:
        print(f"FAIL: {reason}", file=sys.stderr)
    if critical_stop is not None:
        print(f"CRITICAL: {critical_stop}", file=sys.stderr)
    if totals["disagree"]:
        for name, report in reports.items():
            for entry in report.get("disagree", []):
                print(f"  {name} {entry.get('call')}: "
                      f"{entry.get('detail')}", file=sys.stderr)
    if totals["unsupported"] or totals["gave_up"]:
        print(f"GAPS: {totals['unsupported']} unsupported, "
              f"{totals['gave_up']} gave up"
              + (" (report-only)" if args.report_only else ""),
              file=sys.stderr)
    return status


def _current_base_commit() -> str:
    """The base commit for the worklist header, without touching git config."""
    for ref in ("main", "HEAD"):
        try:
            p = subprocess.run(["git", "rev-parse", ref], cwd=ROOT,
                               capture_output=True, text=True, timeout=5)
            if p.returncode == 0 and p.stdout.strip():
                return p.stdout.strip()
        except (OSError, subprocess.TimeoutExpired):
            pass
    return "unknown"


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
    # Calls LeanFzn's decodability gate rejects as malformed (GC2): never
    # compared with MiniZinc, and not a failure.
    lean_malformed: list = field(default_factory=list)
    solver_agree: int = 0
    solver_witnesses_checked: int = 0
    solver_unsupported: list = field(default_factory=list)
    solver_unknown: list = field(default_factory=list)
    solver_mzn_disagree: list = field(default_factory=list)
    solver_error: list = field(default_factory=list)
    checker_contradiction: list = field(default_factory=list)

    def as_json(self, include_solver: bool = False) -> dict:
        data = {"agree": self.agree,
                "disagree": self.disagree,
                "oracle_error": self.oracle_error,
                "lean_unsupported": self.lean_unsupported,
                "upstream_shape": self.upstream_shape,
                "solver_unavailable": self.solver_unavailable,
                "solver_crash": self.solver_crash,
                "findings": self.findings,
                "empty_edge": self.empty_edge,
                "lean_malformed": self.lean_malformed,
                "skipped": self.skipped}
        if include_solver:
            data.update({
                "solver_agree": self.solver_agree,
                "solver_witnesses_checked": self.solver_witnesses_checked,
                "solver_unsupported": self.solver_unsupported,
                "solver_unknown": self.solver_unknown,
                "solver_mzn_disagree": self.solver_mzn_disagree,
                "solver_error": self.solver_error,
                "checker_contradiction": self.checker_contradiction,
            })
        return data


def _check_solver_verdict(
    name: str,
    args: list[Val],
    lean_val: bool,
    mzn: MznResult,
    backend: str,
    classes: list[str],
    workdir: Path,
    timeout: int,
    tally: Tally,
    leanfzn: Path,
    upstream: dict[str, str] | None = None,
    confirmed: set[str] | None = None,
    use_builtins: bool = False,
) -> None:
    """Run `leanfzn solve`, re-check every witness with `leanfzn check`, and
    cross-check the verdict against the checker and MiniZinc.

    Raises `CriticalCheckerContradiction` immediately on any contradiction with
    the checker (`leanfzn check` or `fullInterpB`).
    """
    if any(has_nested_array(a) for a in args):
        # The nested matrix is the project-internal value representation, not
        # FlatZinc ABI: a `.fzn` file cannot carry it, so there is no CLI call
        # to cross-check.  Recorded as unsupported (exit-3 semantics), never
        # as agreement.
        tally.solver_unsupported.append(
            {"name": name, "args": [a.to_json() for a in args],
             "detail": "nested matrix is not FlatZinc ABI"})
        return
    fzn_path, ground_sol = fzn_model(name, args, workdir)
    sres = run_leanfzn_solve(fzn_path, leanfzn, timeout)
    args_json = [a.to_json() for a in args]

    if sres.status == "unsupported":
        tally.solver_unsupported.append(
            {"name": name, "args": args_json, "detail": sres.detail})
        return
    if sres.status == "unknown":
        tally.solver_unknown.append(
            {"name": name, "args": args_json, "detail": sres.detail})
        return
    if sres.status == "error":
        tally.solver_error.append(
            {"name": name, "args": args_json, "detail": sres.detail,
             "returncode": sres.returncode})
        return

    if sres.status == "sat":
        for idx, block in enumerate(sres.witnesses):
            rc, msg = run_leanfzn_check(fzn_path, block, leanfzn, workdir, timeout)
            tally.solver_witnesses_checked += 1
            if rc != 0:
                raise CriticalCheckerContradiction(
                    f"{name}: leanfzn solve returned SAT but leanfzn check "
                    f"rejected witness #{idx + 1} (rc={rc}: {msg!r})")
        if not lean_val:
            raise CriticalCheckerContradiction(
                f"{name}: leanfzn solve returned SAT on instance where checker "
                f"fullInterpB answered False")
        solve_val = True
    elif sres.status == "unsat":
        if lean_val:
            raise CriticalCheckerContradiction(
                f"{name}: leanfzn solve returned UNSAT on instance where checker "
                f"fullInterpB answered True")
        rc, msg = run_leanfzn_check(fzn_path, ground_sol, leanfzn, workdir, timeout)
        tally.solver_witnesses_checked += 1
        if rc == 0:
            raise CriticalCheckerContradiction(
                f"{name}: leanfzn solve returned UNSAT but leanfzn check "
                f"accepted the ground solution ({msg!r})")
        solve_val = False
    else:  # pragma: no cover - defensive
        tally.solver_error.append(
            {"name": name, "args": args_json,
             "detail": f"unexpected solver status {sres.status!r}"})
        return

    if classes or mzn.status not in ("sat", "unsat"):
        return

    mzn_val = mzn.status == "sat"
    if solve_val == mzn_val:
        tally.solver_agree += 1
        return

    if backend == GECODE and name in (confirmed or ()):
        doc = run_minizinc(
            mzn_model(name, args, workdir, upstream, use_builtins=use_builtins),
            timeout,
            solver=DOCUMENTED_SOLVER,
        )
        if doc.status in ("sat", "unsat") and (doc.status == "sat") == solve_val:
            tally.solver_agree += 1
            return

    tally.solver_mzn_disagree.append({
        "name": name,
        "args": args_json,
        "solver": solve_val,
        "minizinc": mzn_val,
        "minizinc_status": mzn.status,
        "backend": backend,
    })


def _record_lean_malformed(name: str, args: list[Val], workdir: Path,
                           timeout: int, tally: Tally,
                           leanfzn: Path | None) -> None:
    """A call LeanFzn's decodability gate rejects (GC2) has no truth value to
    compare.  In `--solver-verdict` mode the public CLI must agree with the
    gate and refuse the model without a verdict: exit 2 (`model is not
    well-formed`), or exit 3 when the call is also outside the admitted
    fragment (the CLI tests admission first).  A verdict or any other answer
    is a solver error."""
    args_json = [a.to_json() for a in args]
    entry = {"name": name, "args": args_json}
    if leanfzn is not None and any(has_nested_array(a) for a in args):
        # A ragged nested matrix is not FlatZinc ABI; the CLI cannot be handed
        # the same call.  Keep the gate rejection visible without inventing a
        # CLI verdict.
        entry["solve"] = "not FlatZinc ABI (nested matrix)"
    elif leanfzn is not None:
        fzn_path, _ = fzn_model(name, args, workdir)
        sres = run_leanfzn_solve(fzn_path, leanfzn, timeout)
        rejected = ((sres.status == "error" and sres.returncode == 2
                     and "not well-formed" in sres.detail)
                    or (sres.status == "unsupported" and sres.returncode == 3))
        if not rejected:
            tally.solver_error.append(
                {**entry, "detail": "gate rejects the call but leanfzn solve "
                                    f"answered {sres.status} "
                                    f"(rc={sres.returncode}: {sres.detail})",
                 "returncode": sres.returncode})
            return
        entry["solve"] = f"refused (exit {sres.returncode})"
    tally.lean_malformed.append(entry)


def compare(name: str, args: list[Val], oracle: Oracle, workdir: Path,
            timeout: int, tally: Tally,
            upstream: dict[str, str] | None = None,
            known: dict[str, dict] | None = None,
            confirmed: set[str] | None = None,
            use_builtins: bool = False,
            leanfzn: Path | None = None) -> None:
    lean = oracle.eval(name, args)
    if "error" in lean:
        # The Lean side could not answer an instance the harness generated:
        # a failure, not a skip.
        tally.lean_unsupported.append(
            {"name": name, "args": [a.to_json() for a in args],
             "detail": lean["error"]})
        return
    lean_val = bool(lean["lean"])
    if lean.get("decodes") is False:
        _record_lean_malformed(name, args, workdir, timeout, tally, leanfzn)
        return
    try:
        path = mzn_model(name, args, workdir, upstream, use_builtins=use_builtins)
    except LayoutError as exc:
        # The ground value cannot be posted through the 2-D signature without
        # reshuffling it into a different call.  This is a coverage gap for
        # this instance shape, reported with the reason, never an agreement.
        tally.upstream_shape.append(
            {"name": name, "args": [a.to_json() for a in args],
             "detail": f"no faithful 2-D posting: {exc}"})
        return
    mzn = run_minizinc(path, timeout)
    backend = GECODE
    # The pinned Gecode packing overrides may reject a ground shape before
    # the standard formula can decide it. Retry these two through the
    # documented backend. The base packing predicate has unresolved
    # cross-backend shape differences documented in Tests/Upstream/README.md.
    if (name in {"fzn_bin_packing_capa", "fzn_bin_packing_load"}
            and name in (confirmed or ())
            and mzn.status in {"shape", "contract", "empty-edge"}):
        documented = run_minizinc(path, timeout, solver=DOCUMENTED_SOLVER)
        if documented.status in {"sat", "unsat"}:
            mzn = documented
            backend = DOCUMENTED_SOLVER
    classes = documented_class(name, args, known or {})
    if mzn.status == "empty-edge" and not lean_val:
        # Undefinedness made the call false upstream, and Lean is false:
        # the GC3 reading, compared as an ordinary `unsat`.
        mzn = MznResult("unsat", mzn.detail)
    if mzn.status == "empty-edge":
        tally.empty_edge.append({"name": name,
                                 "args": [a.to_json() for a in args],
                                 "detail": mzn.detail})
    elif mzn.status == "error":
        # The oracle must decide every case the Lean side answers: an
        # upstream error is a harness failure, not a "no opinion".
        tally.oracle_error.append(
            {"name": name, "args": [a.to_json() for a in args],
             "detail": mzn.detail})
    elif mzn.status == "solver-crash":
        tally.solver_crash.append(
            {"name": name, "args": [a.to_json() for a in args],
             "detail": mzn.detail})
    elif mzn.status == "solver-unavailable":
        tally.solver_unavailable.append(
            {"name": name, "args": [a.to_json() for a in args],
             "detail": mzn.detail})
    elif mzn.status in ("contract", "shape"):
        tally.upstream_shape.append(
            {"name": name, "args": [a.to_json() for a in args],
             "detail": mzn.detail})
    else:
        mzn_val = mzn.status == "sat"
        if classes:
            # A documented semantic finding: reported, and a failure unless the
            # caller passes --allow-documented.  Decided before the verdict: inside
            # a recorded class an agreement is still reported, so a class that
            # wrongly accepts ill-formed input cannot hide it as an agreement.
            tally.findings.append(
                {"name": name, "args": [a.to_json() for a in args],
                 "lean": lean_val, "minizinc": mzn_val,
                 "class": classes})
        elif mzn_val == lean_val:
            tally.agree += 1
        else:
            # Before it is a disagreement, rule out the solver's own rewrite: a
            # name the pinned solver redefines (a body that differs from
            # `std/<name>.mzn`) is decided by that body, and re-deciding the *same*
            # ground model with a backend that has no rewrite tells whether the
            # documented formula agrees with Lean.  A flip is an `upstream_shape`
            # skip naming this; a model that stays wrong is still a disagreement.
            # Both verdicts must be real (`sat`/`unsat`): a backend that answered
            # nothing (an empty output) must not count as `sat` and cancel a
            # disagreement.
            flipped = False
            if (backend == GECODE and name in (confirmed or ())
                    and mzn.status in ("sat", "unsat")):
                doc = run_minizinc(
                    mzn_model(name, args, workdir, upstream,
                              use_builtins=use_builtins),
                    timeout, solver=DOCUMENTED_SOLVER)
                doc_val = doc.status == "sat"
                if doc.status in ("sat", "unsat") and doc_val == lean_val:
                    tally.upstream_shape.append(
                        {"name": name, "args": [a.to_json() for a in args],
                         "detail": f"{GECODE} rewrite disagrees with Lean and with "
                                   f"the documented std/{name}.mzn "
                                   f"({DOCUMENTED_SOLVER} agrees with Lean)"})
                    flipped = True
            if not flipped:
                tally.disagree.append(
                    {"name": name, "args": [a.to_json() for a in args],
                     "lean": lean_val, "minizinc": mzn_val,
                     "minizinc_status": mzn.status, "backend": backend})

    if leanfzn is not None and mzn.status not in ("error", "solver-crash", "solver-unavailable"):
        _check_solver_verdict(
            name, args, lean_val, mzn, backend, classes, workdir, timeout,
            tally, leanfzn, upstream=upstream, confirmed=confirmed,
            use_builtins=use_builtins)


# ---------------------------------------------------- checked witnesses

WITNESS_FIELDS = ("witness", "witness_lean", "witness_upstream")
# The documented decomposition's verdict, recorded in `witness_upstream`.
DOCUMENTED_STATUSES = ("sat", "unsat", "gecode-unsat-std-sat")


def witness_args(name: str, witness) -> list[Val]:
    """The JSON-dialect `witness` object as the harness's `list[Val]`.

    `predicate_shapes.json` names the kinds, `documented_findings.SHAPE` names
    the arguments; the JSON witness is ordered by `args_order` (or by the
    shape order when it is a plain list).  A missing or mistyped field is a
    harness error, never a match: an unreadable witness cannot be "checked".
    """
    expected = dfindings.SHAPE.get(name)
    if expected is None:
        raise ClassError(f"{name}: witness for a name with no recorded shape")
    if isinstance(witness, list):
        order = None
        values = witness
    elif isinstance(witness, dict):
        order = witness.get("args_order")
        values = witness
    else:
        raise ClassError(f"{name}: witness is {type(witness).__name__}")
    if order is None:
        order = _default_arg_order(name, expected)
    if len(order) != len(expected):
        raise ClassError(f"{name}: witness has {len(order)} arguments, "
                         f"shape has {len(expected)}")
    args = []
    for kind, key in zip(expected, order):
        if key not in values:
            raise ClassError(f"{name}: witness has no {key!r}")
        args.append(_val_of_json(kind, values[key]))
    return args


def _default_arg_order(name: str, kinds: list[str]) -> list[str]:
    """The argument names `documented_findings.json` uses, by shape kind."""
    table = {
        "fzn_cumulative": ["start", "duration", "resource", "capacity"],
        "fzn_cumulatives": ["start", "duration", "resource", "machine",
                            "bound", "is_upper_bound", "min_machine"],
        "fzn_sum_set": ["values", "weights", "selected", "total"],
        "fzn_cumulatives_decomp": ["start", "duration", "resource", "machine",
                                   "bound", "is_upper_bound"],
        "fzn_seq_precede_chain_int": ["xs"],
        "set_le_reif": ["s", "t", "b"],
        "fzn_bin_packing": ["capacity", "bin", "weight"],
        "fzn_geost": ["k", "rect_size", "rect_offset", "shape", "xs", "kind"],
        "fzn_geost_bb": ["k", "rect_size", "rect_offset", "shape", "xs",
                         "kind", "lower_bound", "upper_bound"],
        "fzn_link_set_to_booleans": ["s", "bs"],
    }
    if name in table:
        return table[name]
    raise ClassError(f"{name}: no witness argument names; add them to "
                     f"documented_findings.json or _default_arg_order")


def _val_of_json(kind: str, value) -> Val:
    """One plain JSON value -> `Val` of the given shape kind."""
    if kind == "int":
        return Val("int", int(value))
    if kind == "bool":
        return Val("bool", bool(value))
    if kind == "set":
        return Val("set", tuple(sorted(int(i) for i in value)))
    if kind == "ints":
        return Val("array", tuple(Val("int", int(i)) for i in value))
    if kind == "bools":
        return Val("array", tuple(Val("bool", bool(b)) for b in value))
    if kind == "sets":
        return Val("setarray", tuple(
            Val("set", tuple(sorted(int(i) for i in s))) for s in value))
    raise ClassError(f"unsupported witness kind {kind!r}")


def check_witness(name: str, entry: dict, oracle, workdir: Path,
                  timeout: int) -> tuple[list[str], dict]:
    """Re-decide one recorded witness through all three backends.

    `witness_lean` must equal the Lean oracle's answer, and `witness_upstream`
    the documented decomposition's: `sat`/`unsat` when both backends agree, or
    `gecode-unsat-std-sat` when the pinned Gecode rewrite and `std/<name>.mzn`
    differ *and* the documented formula answers sat.  An error on a recorded
    witness is a failure: a witness that upstream cannot decide is prose.

    Returns `(problems, row)`; `row` is the checked table row
    `{name, curve, lean, gecode, std}` the report prints.
    """
    problems: list[str] = []
    if entry.get("witness") is None and not entry.get("class"):
        # A class-only entry: the JSON records why no witness exists
        # (`class_only` + `why`), so there is nothing to re-decide.  An entry
        # with a nonempty `class` *must* carry a witness.
        return [], {}
    missing = [f for f in WITNESS_FIELDS if f not in entry]
    if missing:
        return [f"{name}: witness is not checkable (missing {', '.join(missing)};"
                f" the recorded values must be re-evaluated, not prose)"], {}
    if entry["witness"] is None:
        return [f"{name}: names a witnessed class but has no witness"], {}
    want_lean = entry["witness_lean"]
    want_up = entry["witness_upstream"]
    if not isinstance(want_lean, bool):
        problems.append(f"{name}: witness_lean is {want_lean!r}, not a bool")
    if want_up not in DOCUMENTED_STATUSES:
        problems.append(f"{name}: witness_upstream is {want_up!r}, not one of "
                        f"{list(DOCUMENTED_STATUSES)}")
    try:
        args = witness_args(name, entry["witness"])
    except ClassError as exc:
        return problems + [f"{name}: {exc}"], {}
    # The witness must sit inside a recorded class, else the finding it
    # illustrates is not what the harness reports for that instance.
    try:
        witnessed, _only = dfindings.classify_all(name, args)
    except ClassError as exc:
        return problems + [f"{name}: {exc}"], {}
    listed = [entry["class"]] if isinstance(entry["class"], str) \
        else list(entry["class"] or [])
    # An entry whose classes are all class-only pins its boundary with an
    # *agreeing* witness (the self-test's rule): no instance separates the
    # readings, so the witness sits in a class-only class and the reference
    # must not contradict Lean.
    pin = not listed and bool(_only)
    if not (witnessed or (pin and _only)):
        problems.append(f"{name}: the recorded witness is outside every "
                        f"recorded class")
    elif not pin and not set(witnessed) & set(listed):
        problems.append(f"{name}: witness class {sorted(witnessed)} is not "
                        f"among the classes with a checked witness "
                        f"{sorted(listed)}")
    lean = oracle.eval(name, args)
    if "error" in lean:
        problems.append(f"{name}: the Lean oracle could not decide the "
                        f"witness: {lean['error']}")
        return problems, {}
    got_lean = bool(lean["lean"])
    # A witness decided by the pinned solver's *own rewrite* measures the
    # solver, not the documented decomposition: `solver_overrides` compares the
    # solver body with `std/<name>.mzn`.
    # Under the std reference library (`REFERENCE_FLAGS`) the pinned solver
    # never applies its own rewrite, and its run *is* the documented
    # decomposition; Chuffed applies its own natives (e.g.
    # `chuffed_seq_precede`), so it is reported, not used.
    rewrite = bool(solver_overrides(name)) and not REFERENCE_FLAGS
    model = mzn_model(name, args, workdir, None,
                      use_builtins=name in load_flatzinc_builtins())
    gecode = run_minizinc(model, timeout, solver=GECODE)
    chuffed = run_minizinc(model, timeout, solver=DOCUMENTED_SOLVER)
    documented = gecode if REFERENCE_FLAGS else chuffed
    row = {"name": name, "lean": got_lean, "gecode": gecode.status,
           "std": documented.status, "chuffed": chuffed.status}
    if got_lean != want_lean:
        problems.append(f"{name}: witness_lean is {want_lean}, the Lean oracle "
                        f"answers {got_lean}")
    if pin:
        # `empty-edge` is upstream's "undefined becomes false", i.e. unsat; a
        # declined shape (`contract`/`shape`) is no contradiction either.
        up = {"sat": True, "unsat": False, "empty-edge": False}.get(
            documented.status)
        if got_lean != want_lean:
            pass  # reported above
        elif up is not None and up != got_lean:
            problems.append(f"{name}: a class-only pin must agree with Lean, "
                            f"but the documented decomposition answers "
                            f"{documented.status}")
        return problems, row
    if documented.status not in ("sat", "unsat"):
        problems.append(f"{name}: the documented decomposition could not "
                        f"decide the witness ({documented.status}: "
                        f"{documented.detail[:80]!r})")
        return problems, row
    if gecode.status not in ("sat", "unsat") and not rewrite:
        # The pinned solver is the gate's oracle, so a name it does not rewrite
        # must decide the witness too; an error there is a witness failure.
        # For a rewritten name the pinned verdict is reported (the row), never
        # used: it is the rewrite's answer, not the documented formula's.
        problems.append(f"{name}: the pinned {GECODE} could not decide the "
                        f"witness ({gecode.status}: "
                        f"{gecode.detail[:80]!r})")
    gecode_val = gecode.status == "sat"
    doc_val = documented.status == "sat"
    if want_up == "gecode-unsat-std-sat":
        if name != "fzn_sum_set" or not rewrite:
            problems.append(f"{name}: `gecode-unsat-std-sat` is a solver-rewrite"
                            f" witness and is legal only for a rewritten "
                            f"fzn_sum_set")
        if gecode_val or not doc_val:
            problems.append(f"{name}: `gecode-unsat-std-sat` recorded, but "
                            f"gecode={gecode.status} std={documented.status}")
    else:
        want = want_up == "sat"
        # The *documented* decomposition must give the recorded value.  A
        # rewritten name is checked on the documented backend only: its pinned
        # solver decides through the rewrite, which is not the documented
        # meaning (that is why the class it illustrates is class-only).
        if doc_val != want:
            problems.append(f"{name}: witness_upstream is {want_up}, but the "
                            f"documented decomposition answers "
                            f"{documented.status}")
        if bool(doc_val) == want_lean:
            problems.append(f"{name}: the witness does not show a difference "
                            f"against the documented decomposition (both "
                            f"answer {want_lean})")
    return problems, row


def check_all_witnesses(oracle_factory, workdir: Path,
                        timeout: int = 10) -> tuple[list[str], list[dict],
                                                    list[dict]]:
    """`check_witness` over every shipped finding; `(problems, rows, findings)`.

    The caller supplies `oracle_factory` (a zero-argument callable returning an
    `Oracle`) so the self-test can inject a fake and the tests can skip cleanly
    when the oracle or MiniZinc is absent.
    """
    findings = load_findings()
    problems, rows = [], []
    oracle = oracle_factory()
    try:
        for name, entry in sorted(findings.items()):
            found, row = check_witness(name, entry, oracle, workdir, timeout)
            problems.extend(found)
            if row:
                rows.append(row)
    finally:
        if oracle is not None:
            oracle.close()
    return problems, rows, list(findings)


# --------------------------------------------------------------- self-test

class FakeOracle:
    """A stand-in for the Lean value oracle in `--self-test`."""

    def __init__(self, answer: bool = True) -> None:
        self.answer = answer

    def eval(self, name, args):
        return {"lean": self.answer}


class FakeVarOracle:
    """A truth-function oracle for the variable-argument self-tests."""

    def __init__(self, truth, decodes: bool = True) -> None:
        self.truth = truth
        self.decodes = decodes

    def eval(self, name, args):
        return {"lean": bool(self.truth(name, args)),
                "decodes": self.decodes}


def _fake_solver(sequence):
    """A scripted `leanfzn solve` replacement, one result per call."""
    state = {"calls": 0}

    def solve(step_path, leanfzn, timeout):
        index = state["calls"]
        state["calls"] += 1
        return sequence[min(index, len(sequence) - 1)]

    solve.calls = state  # type: ignore[attr-defined]
    return solve


def _sat_block(**values) -> str:
    lines = []
    for name, value in values.items():
        if isinstance(value, bool):
            raw = "true" if value else "false"
        elif isinstance(value, (set, frozenset, tuple, list)):
            raw = "{" + ", ".join(str(i) for i in sorted(value)) + "}"
        else:
            raw = str(value)
        lines.append(f"{name} = {raw};")
    return "".join(line + "\n" for line in lines) + "----------\n"


def self_test_var_args(check) -> None:
    """Exercise variable-argument generation, enumeration and aggregation.

    No Lean binary, oracle process or solver is touched: the oracle is a small
    Boolean function and `leanfzn solve`/`check` are scripted callables.
    """
    # -- the supported-name list (P4 globals must not be claimed) -----------
    check("var-args covers 78 supported names", len(VAR_ARG_NAMES) == 78)
    check("var-args includes the P2 native all-different",
          "fzn_all_different_int" in VAR_ARG_NAMES)
    check("var-args includes the project all_different extension",
          "all_different" in VAR_ARG_NAMES)
    for future in ("fzn_table_int", "fzn_cumulative", "fzn_regular",
                   "fzn_circuit", "fzn_global_cardinality"):
        check(f"var-args does not claim unmerged P4 global {future}",
              future not in VAR_ARG_NAMES)
    shapes = load_shapes()
    for name in VAR_ARG_NAMES:
        try:
            inst = var_args_instance(name, 20261120, 0)
            text = var_args_base_text(inst)
            ok = (name in shapes and len(inst.args) == len(shapes[name].args)
                  and "var " in text and "constraint " + name + "(" in text)
        except Exception as exc:  # noqa: BLE001 - a generator bug must fail
            ok = False
            text = f"{type(exc).__name__}: {exc}"
        check(f"var-args generates {name}", ok)
        check(f"var-args inlines parameter arrays for {name}",
              "array [" not in text)

    # The parameter set-element table must have exactly the index domain's
    # length; drawing all subsets and indexing only 1..n would produce
    # out-of-range calls.
    for index in range(25):
        inst = var_args_instance("array_set_element", 20261120, index)
        idx_dom, table = inst.args[0], inst.args[1]
        if not (idx_dom.lo == 1 and idx_dom.hi == len(table.value)):
            check(f"var-args array_set_element index in range {index}", False)
            break
    else:
        check("var-args array_set_element index in range", True)

    # R3c: the native extreme is exact for every nonempty all-variable
    # length; the generator covers 1..6 so the acceptance run exercises
    # each one.
    for name in ("array_int_maximum", "array_int_minimum"):
        lengths = {len(var_args_instance(name, 20261120, index).args[1])
                   for index in range(6)}
        check(f"var-args {name} covers lengths 1..6", lengths == set(range(1, 7)))

    # A constant empty set is rejected by the core as an empty integer
    # domain, not returned as UNSAT; variable sets are allowed to be empty.
    set_in_ok = True
    set_in_var = 0
    set_in_par = 0
    for index in range(25):
        inst = var_args_instance("set_in", 20261120, index)
        s = inst.args[1]
        if isinstance(s, VarDomain):
            set_in_var += 1
        elif isinstance(s, Val) and s.value:
            set_in_par += 1
        else:
            set_in_ok = False
    check("var-args set_in uses nonempty constant sets", set_in_ok and set_in_par)
    check("var-args set_in also exercises variable sets", set_in_var > 0)

    # -- a two-variable equality: oracle solutions (0,0) and (1,1) ----------
    eq_inst = VarArgsInstance(
        "int_eq", [VarDomain("int", 0, 1), VarDomain("int", 0, 1)])
    eq_oracle = FakeVarOracle(
        lambda name, args: args[0].value == args[1].value)
    with tempfile.TemporaryDirectory(prefix="pred-var-self-") as tmp:
        work = Path(tmp)
        solve = _fake_solver([
            SolverResult("sat", witnesses=[_sat_block(v0=0, v1=0)]),
            SolverResult("sat", witnesses=[_sat_block(v0=1, v1=1)]),
            SolverResult("unsat"),
        ])
        checked = {"n": 0, "clean": True}

        def fake_check(base_path, sol_text, leanfzn, workdir, timeout):
            checked["n"] += 1
            checked["clean"] &= VAR_ARG_PREFIX not in sol_text
            return 0, ""

        outcome = compare_var_args_instance(
            eq_inst, work, eq_oracle.eval, None, 1,
            solve_fn=solve, check_fn=fake_check)
        check("var-args agrees on an exact two-solution enumeration",
              outcome.status == "agree" and outcome.oracle_count == 2
              and outcome.solver_count == 2)
        check("var-args checks every reported solution with the original FZN",
              checked["n"] == 2 and checked["clean"])
        check("var-args called the solver once per solution plus UNSAT",
              solve.calls["calls"] == 3)
        step = (work / "step.fzn").read_text(encoding="utf-8")
        check("var-args wrote an exclusion constraint per blocked assignment",
              step.count("bool_clause(") == 2 and "int_ne_reif" in step
              and VAR_ARG_PREFIX in step)
        seen_constraint = False
        decls_first = True
        for line in step.splitlines():
            if line.startswith("constraint "):
                seen_constraint = True
            elif line.startswith("var ") and seen_constraint:
                decls_first = False
        check("var-args emits every declaration before the constraints",
              decls_first)

        # A solver that stops after one of the two oracle solutions is a
        # count/set disagreement, never a pass.
        solve = _fake_solver([
            SolverResult("sat", witnesses=[_sat_block(v0=0, v1=0)]),
            SolverResult("unsat"),
        ])
        outcome = compare_var_args_instance(
            eq_inst, work, eq_oracle.eval, None, 1,
            solve_fn=solve, check_fn=lambda *a: (0, ""))
        check("var-args records a missing oracle solution",
              outcome.status == "disagree" and outcome.solver_count == 1
              and outcome.oracle_count == 2)

        # An assignment the oracle rejects is an extra solver solution.
        solve = _fake_solver([
            SolverResult("sat", witnesses=[_sat_block(v0=0, v1=1)]),
        ])
        outcome = compare_var_args_instance(
            eq_inst, work, eq_oracle.eval, None, 1,
            solve_fn=solve, check_fn=lambda *a: (0, ""))
        check("var-args records an extra solver solution",
              outcome.status == "disagree"
              and "extra solver solution" in outcome.detail)

        # A checker rejection is the critical contradiction bucket.
        solve = _fake_solver([
            SolverResult("sat", witnesses=[_sat_block(v0=0, v1=0)]),
        ])
        outcome = compare_var_args_instance(
            eq_inst, work, eq_oracle.eval, None, 1,
            solve_fn=solve, check_fn=lambda *a: (1, "rejected"))
        check("var-args records a checker contradiction",
              outcome.status == "checker_contradiction")
        check("a checker contradiction fails the var-args policy",
              decide_var_args({"names": 1, "instances": 1,
                               "checker_contradiction": 1})[0] == 1)

        # Solver status buckets are preserved.
        for status in ("unsupported", "unknown", "error"):
            solve = _fake_solver([SolverResult(status, detail=status)])
            outcome = compare_var_args_instance(
                eq_inst, work, eq_oracle.eval, None, 1,
                solve_fn=solve, check_fn=lambda *a: (0, ""))
            check(f"var-args records a solver {status} bucket",
                  outcome.status == status)

        # GC2: a ground assignment the oracle cannot decode is not a verdict.
        bad_oracle = FakeVarOracle(lambda n, a: True, decodes=False)
        outcome = compare_var_args_instance(
            eq_inst, work, bad_oracle.eval, None, 1,
            solve_fn=_fake_solver([SolverResult("unsat")]),
            check_fn=lambda *a: (0, ""))
        check("var-args refuses to guess on a malformed ground assignment",
              outcome.status == "oracle_malformed")

        # A parse failure is explicit, never a silent skip.
        solve = _fake_solver([SolverResult(
            "sat", witnesses=["v0 = array1d(1..1, [0]);\n----------\n"])])
        outcome = compare_var_args_instance(
            eq_inst, work, eq_oracle.eval, None, 1,
            solve_fn=solve, check_fn=lambda *a: (0, ""))
        check("var-args records an unparseable solution",
              outcome.status == "parse_error")

    # -- Boolean literals and set variables in the exclusion clause ---------
    # The first slot is an int domain in the real instance; build a separate
    # boolean-only declaration to exercise the literal branch.
    bool_set = VarArgsInstance(
        "set_in", [VarDomain("bool"), VarDomain("set", universe=(1, 2))])
    text = var_args_exclusion_text(
        bool_set, {"v0": Val("bool", True), "v1": Val("set", (2,))}, 0)
    check("var-args puts a true Boolean in the negative clause",
          "bool_clause([" in text and ", [v0])" in text)
    text = var_args_exclusion_text(
        bool_set, {"v0": Val("bool", False), "v1": Val("set", (2,))}, 0)
    check("var-args puts a false Boolean in the positive clause",
          "bool_clause([v0, " in text)
    check("var-args reifies set disequality against a literal set",
          "set_ne_reif(v1, {2}," in text
          and "var set of 1..2: " + VAR_ARG_PREFIX not in text)
    check("var-args parses canonical set solution text",
          parse_var_args_solution("v0 = { 1, 2 };\n----------\n")
          == {"v0": Val("set", (1, 2))})
    check("var-args ignores exclusion temporaries when parsing",
          parse_var_args_solution(
              "_excl_b0_0 = true;\nv0 = 1;\n----------\n")
          == {"v0": Val("int", 1)})
    check("var-args strips only exclusion temporaries",
          strip_var_args_temporaries(
              "_excl_b0_0 = true;\nv0 = 1;\n----------\n")
          == "v0 = 1;\n----------\n")

    # The policy: exact counts and zero contradictions are required.
    good = {"names": 78, "instances": 1950, "instances_requested": 1950,
            "short_names": 0}
    check("an exact var-args run passes", decide_var_args(good)[0] == 0)
    check("an empty var-args run fails",
          decide_var_args({"names": 0, "instances": 0})[0] == 1)
    check("a short name fails even with zero disagreements",
          decide_var_args({**good, "short_names": 1})[0] == 1)
    check("a var-args disagreement fails",
          decide_var_args({**good, "disagree": 1})[0] == 1)
    check("a var-args unsupported name fails",
          decide_var_args({**good, "solver_unsupported": 1})[0] == 1)
    check("a var-args timeout fails",
          decide_var_args({**good, "solver_unknown": 1})[0] == 1)
    check("a var-args oracle error fails",
          decide_var_args({**good, "oracle_error": 1})[0] == 1)
    check("a var-args malformed assignment fails",
          decide_var_args({**good, "oracle_malformed": 1})[0] == 1)


def self_test_const_args(check) -> None:
    """Exercise constant-argument generation, mixed arrays and the policy.

    No Lean binary, oracle process or solver is touched: the oracle is a small
    Boolean function and `leanfzn solve`/`check` are scripted callables.
    """
    # -- mixed constant/variable array elements -----------------------------
    mixed = VarArgsInstance(
        "all_different", [(Val("int", 0), VarDomain("int", 0, 1))])
    text = var_args_base_text(mixed)
    check("const-args inlines a constant array element",
          "constraint all_different([0, v0_2]);" in text)
    check("const-args counts only the variable array element as a slot",
          [name for name, _ in var_args_slots(mixed)] == ["v0_2"])
    oracle_args = var_args_oracle_args(
        mixed, {"v0_2": Val("int", 1)})
    check("const-args reconstructs a mixed array for the oracle",
          len(oracle_args) == 1
          and oracle_args[0].kind == "array"
          and [e.value for e in oracle_args[0].value] == [0, 1])
    set_mixed = VarArgsInstance(
        "array_var_set_element",
        [VarDomain("int", 1, 2),
         (Val("set", (1,)), VarDomain("set", universe=(1, 2))),
         VarDomain("set", universe=(1, 2))])
    check("const-args keeps a mixed set array a setarray",
          var_args_oracle_args(
              set_mixed, {"v0": Val("int", 1),
                          "v1_2": Val("set", (1,)),
                          "v2": Val("set", (2,))})[1].kind == "setarray")

    # -- the known repros are generated, first, for their names ------------
    for cls, labels, _expected in CONST_ARGS_KNOWN:
        variants = const_args_variants(cls, 20261120)
        generated = {v.label for v in variants}
        for label in labels:
            check(f"const-args generates the {label} repro",
                  label in generated)
    check("const-args pins the array maximum 3-variable repro",
          any(v.label == "known:array_int_maximum/3var" for v in
              const_args_variants("array_int_maximum", 20261120)))
    check("const-args pins the array minimum 4-variable repro",
          any(v.label == "known:array_int_minimum/4var" for v in
              const_args_variants("array_int_minimum", 20261120)))

    # -- every supported name has a nonempty, genuinely non-ground sweep ----
    for name in VAR_ARG_NAMES:
        try:
            variants = const_args_variants(name, 20261120)
            ok = bool(variants) and all(
                var_args_slots(v.instance) for v in variants)
        except Exception as exc:  # noqa: BLE001 - a generator bug must fail
            ok = False
            variants = []
        check(f"const-args generates {name}", ok)
        if variants:
            # At least one non-control call mixes a literal with a variable.
            # The known repros count here too: for `bool_eq` they are the
            # one-literal shapes, and deduplication correctly drops the
            # generated copies.  Only max/min's `base:` controls are
            # variable-only.
            generic = [v for v in variants
                       if not v.label.startswith("base:")]
            check(f"const-args {name} mixes a literal with a variable",
                  any(any(_arg_has_const(a) for a in v.instance.args)
                      and bool(var_args_slots(v.instance))
                      for v in generic))

    # `int_eq` gets both operand-literal sides from the all-variable template.
    eq_variants = const_args_variants("int_eq", 20261120)
    check("const-args int_eq covers the first literal operand",
          any(v.label.endswith("/pos:0") for v in eq_variants))
    check("const-args int_eq covers the second literal operand",
          any(v.label.endswith("/pos:1") for v in eq_variants))
    # The four one-array names use element constants, not a whole-array one.
    ad = const_args_variants("all_different", 20261120)
    check("const-args all_different uses element-level constants",
          any("/elem" in v.label for v in ad))
    # An element-level label must name the array position: `bool_clause` has
    # two array arguments and would otherwise collapse distinct worklist
    # shapes under one label.
    bc = const_args_variants("bool_clause", 20261120)
    check("const-args labels an array position in element variants",
          len({v.label for v in bc}) == len(bc)
          and any("/elem0:" in v.label for v in bc)
          and any("/elem1:" in v.label for v in bc))

    # -- a real comparison path with a constant operand ---------------------
    eq_inst = VarArgsInstance(
        "int_eq", [Val("int", 0), VarDomain("int", 0, 1)])
    eq_oracle = FakeVarOracle(
        lambda name, args: args[0].value == args[1].value)
    with tempfile.TemporaryDirectory(prefix="pred-const-self-") as tmp:
        work = Path(tmp)
        solve = _fake_solver([
            SolverResult("sat", witnesses=[_sat_block(v1=0)]),
            SolverResult("unsat"),
        ])
        checked = {"n": 0}

        def fake_check(base_path, sol_text, leanfzn, workdir, timeout):
            checked["n"] += 1
            return 0, ""

        outcome = compare_var_args_instance(
            eq_inst, work, eq_oracle.eval, None, 1,
            solve_fn=solve, check_fn=fake_check)
        check("const-args agrees on a one-constant equality",
              outcome.status == "agree" and outcome.oracle_count == 1
              and outcome.solver_count == 1)
        check("const-args checks the constant-operand solution",
              checked["n"] == 1)

        # The same instance under each solver bucket.  The oracle only has
        # one slot (v1), so enumeration is over exactly the variable domain.
        for status in ("unsupported", "unknown", "error"):
            solve = _fake_solver([SolverResult(status, detail=status)])
            outcome = compare_var_args_instance(
                eq_inst, work, eq_oracle.eval, None, 1,
                solve_fn=solve, check_fn=lambda *a: (0, ""))
            check(f"const-args records a solver {status} bucket",
                  outcome.status == status)

        # An extra solver solution is a disagreement, not a gap.
        solve = _fake_solver([
            SolverResult("sat", witnesses=[_sat_block(v1=1)])])
        outcome = compare_var_args_instance(
            eq_inst, work, eq_oracle.eval, None, 1,
            solve_fn=solve, check_fn=lambda *a: (0, ""))
        check("const-args records an extra solution as a disagreement",
              outcome.status == "disagree"
              and "extra solver solution" in outcome.detail)

    # -- policy -------------------------------------------------------------
    good = {"names": 78, "instances": 950, "instances_requested": 950,
            "short_names": 0, "no_variants": 0}
    check("an all-agreeing const-args run passes",
          decide_const_args(good)[0] == 0)
    check("an empty const-args run fails",
          decide_const_args({"names": 0, "instances": 0})[0] == 1)
    check("a short const-args name fails",
          decide_const_args({**good, "short_names": 1})[0] == 1)
    check("a name with no constant variant fails",
          decide_const_args({**good, "no_variants": 1})[0] == 1)
    check("a const-args unsupported gap fails by default",
          decide_const_args({**good, "unsupported": 1})[0] == 1)
    check("a const-args gave-up gap fails by default",
          decide_const_args({**good, "gave_up": 1})[0] == 1)
    check("a const-args disagreement fails even in report-only mode",
          decide_const_args({**good, "disagree": 1},
                            report_only=True)[0] == 1)
    check("a const-args checker contradiction fails in report-only mode",
          decide_const_args({**good, "checker_contradiction": 1},
                            report_only=True)[0] == 1)
    check("a const-args oracle error fails in report-only mode",
          decide_const_args({**good, "oracle_error": 1},
                            report_only=True)[0] == 1)
    check("report-only tolerates an unsupported gap",
          decide_const_args({**good, "unsupported": 1},
                            report_only=True)[0] == 0)
    check("report-only tolerates a gave-up gap",
          decide_const_args({**good, "gave_up": 1},
                            report_only=True)[0] == 0)
    known_missing = {"known_all_reproduced": False,
                     "known": {"bool_eq": {"reproduced": False}}}
    check("--require-known-failures fails on a missing repro",
          decide_const_args({**good, **known_missing},
                            require_known=True)[0] == 1)
    check("--require-known-failures passes when all are reproduced",
          decide_const_args({**good, "known_all_reproduced": True,
                             "known": {}}, require_known=True)[0] == 0)

    # -- the worklist writer names the known and other buckets --------------
    with tempfile.TemporaryDirectory(prefix="pred-const-worklist-") as tmp:
        path = Path(tmp) / "worklist.md"
        summary = {
            "command": "probe --const-args",
            "base_commit": "c727267",
            "predicates": {
                "bool_eq": {
                    "known": {"known:bool_eq/r-false": "unsupported"},
                    "unsupported": [{
                        "variant": "known:bool_eq/r-false",
                        "call": "bool_eq(v0:bool, false)",
                        "fzn": "constraint bool_eq(r, false);\n",
                        "detail": "unsupported predicate 'bool_eq'"}],
                    "gave_up": [],
                },
                "int_eq": {
                    "known": {},
                    "unsupported": [{
                        "variant": "t1/pos:0",
                        "call": "int_eq(1, v1:-1..1)",
                        "fzn": "constraint int_eq(1, y);\n",
                        "detail": "unsupported predicate"}],
                    "gave_up": [],
                },
            },
            "known": {
                "bool_eq": {"expected": "unsupported", "reproduced": True,
                            "hits": [{"variant": "known:bool_eq/r-false",
                                      "status": "unsupported"}]},
                "bool_xor": {"expected": "unsupported", "reproduced": False,
                             "hits": []},
            },
            "totals": {"names": 2, "instances": 2, "agree": 0,
                       "unsupported": 2, "gave_up": 0, "disagree": 0},
        }
        write_const_args_worklist(path, summary)
        text = path.read_text(encoding="utf-8")
        check("the worklist names the known failures",
              "Known failures" in text and "bool_eq" in text)
        check("the worklist lists only non-known shapes as work",
              "known:bool_eq/r-false" in text.split("## 2.", 1)[0]
              and "t1/pos:0" in text.split("## 2.", 1)[1]
              and "known:bool_eq/r-false"
              not in text.split("## 2.", 1)[1])
        check("the worklist carries a FlatZinc repro",
              "constraint int_eq(1, y);" in text)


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
    check("a solver/checker contradiction fails even with --allow-documented",
          decide({"compared": 3, "agree": 3, "checker_contradiction": 1,
                  "solver_checked": 1}, allow_documented=True,
                 require_solver_checks=True)[0] == 1)
    check("a solver/MiniZinc disagreement fails",
          decide({"compared": 3, "agree": 3, "solver_mzn_disagree": 1,
                  "solver_checked": 1}, allow_documented=True,
                 require_solver_checks=True)[0] == 1)
    check("a solver error fails",
          decide({"compared": 3, "agree": 3, "solver_error": 1,
                  "solver_checked": 1}, require_solver_checks=True)[0] == 1)
    check("solver-verdict mode with zero checked solver calls fails",
          decide({"compared": 3, "agree": 3, "solver_checked": 0},
                 require_solver_checks=True)[0] == 1)

    # 2. Missing tools are a hard failure before anything runs.  `main` lists
    #    the absent paths; here the same predicate is applied to an absent one.
    check("an absent tool path is detected", not (ROOT / "no/such/tool").exists())
    check("the repository root resolves", (ROOT / "lakefile.toml").is_file())

    # 3. `compare` records a MiniZinc error as a failure rather than a pass.
    tally = run_with_fake_minizinc("#!/bin/sh\necho 'Error: boom' >&2\nexit 1\n",
                                   FakeOracle(True))
    check("a MiniZinc error is recorded as an oracle error",
          len(tally.oracle_error) == 1 and tally.agree == 0)

    # 4. `compare` records a disagreement.
    # `FakeOracle(True)` says Lean accepts; MiniZinc's sat answer therefore
    # *agrees*, which is the control for the disagreement case below.
    agree_tally = run_with_fake_minizinc("#!/bin/sh\necho '----------'\nexit 0\n",
                                         FakeOracle(True))
    check("an agreeing instance is counted as agreement",
          agree_tally.agree == 1 and not agree_tally.disagree)
    tally = run_with_fake_minizinc("#!/bin/sh\necho '=====UNSATISFIABLE====='\nexit 0\n",
                                   FakeOracle(True))
    check("a disagreement is recorded", len(tally.disagree) == 1)

    # 5. `compare` records a Lean-side error instead of skipping it.
    tally = run_with_fake_minizinc("#!/bin/sh\necho '----------'\nexit 0\n",
                                   BrokenOracle())
    check("a Lean-side error is recorded as unsupported",
          len(tally.lean_unsupported) == 1)

    # 6. The documented classes are decidable: inside is a finding, outside is
    #    a disagreement that fails even with --allow-documented.  All finding
    #    names are class-only now (their instances are shape exclusions or
    #    solver-rewrite artefacts), so the badge is what marks a finding.
    arr = lambda *xs: Val("array", tuple(Val("int", x) for x in xs))
    # The resource class is *positional*: `resource[i] > bound[i]` for a task
    # `i < start.length` (Lean's `cumulativesShapeB` pairs the two arrays by
    # task index; `min_machine` only renumbers the machine values).  Probed
    # against `sched2InterpB`: `resource = [3], bound = [2, 3]` is rejected
    # (3 > 3 is false, so this one is accepted -- see below), `resource = [4],
    # bound = [9, 3]` is accepted, `resource = [10], bound = [2, 9]` is
    # rejected.
    task = lambda resource, machine, bound, minm: [
        arr(1), arr(1), arr(resource), arr(machine), arr(*bound),
        Val("bool", True), Val("int", minm)]
    inside = task(4, 2, (2, 3), 2)          # 4 > 2 at position 0
    outside = task(4, 2, (9, 3), 2)         # 4 <= 9 at position 0
    second_overrun = task(1, 2, (9, 2), 2)  # resource[0] = 1 <= 9: outside
    machine_past_bound = task(1, 4, (2, 4), 2)
    known = {"fzn_cumulatives": {"class": [],
                                 "class_only": ["resource above the machine bound",
                                                "machine outside the bound range"]}}
    check("an instance inside its class is a finding",
          documented_class("fzn_cumulatives", inside, known)
          == ["resource above the machine bound [class-only]"])
    check("an instance outside its class is not a finding",
          documented_class("fzn_cumulatives", outside, known) == [])
    check("a task whose resource fits is not a finding",
          documented_class("fzn_cumulatives", second_overrun, known) == [])
    check("a machine past the bound range is inside the machine class",
          documented_class("fzn_cumulatives", machine_past_bound, known)
          == ["machine outside the bound range [class-only]"])
    check("an unrestricted predicate is never a finding",
          documented_class("int_eq", outside, known) == [])
    tally = run_with_fake_minizinc(
        "#!/bin/sh\necho '=====UNSATISFIABLE====='\nexit 0\n",
        FakeOracle(True), "fzn_cumulatives", inside, known)
    check("an inside-class disagreement is a finding, not a disagreement",
          len(tally.findings) == 1 and not tally.disagree)
    tally = run_with_fake_minizinc(
        "#!/bin/sh\necho '=====UNSATISFIABLE====='\nexit 0\n",
        FakeOracle(True), "fzn_cumulatives", outside, known)
    check("an outside-class disagreement stays a disagreement",
          len(tally.disagree) == 1 and not tally.findings)
    status, _ = decide({"compared": 1, "disagree": 1}, allow_documented=True)
    check("the outside-class disagreement fails with --allow-documented",
          status == 1)

    # 6b. A rewrite must land inside LeanFzn's admitted contract or be
    #     withheld.  An `fzn_cumulative` instance with unequal lengths *and* a
    #     negative resource at a read position (`i < start.length`) keeps the
    #     negative through the trailing trim, so no inside-contract rewrite
    #     exists; a negative only in the unread tail is trimmed away and the
    #     rewrite stands.  A `machine` shorter than `start` is the array-length
    #     boundary (both sides read `machine[i]` only for `i < start.length`),
    #     never the machine-range class, and an out-of-range machine in a
    #     longer tail is unread on both sides.
    surviving = [arr(0), arr(1, 1), arr(-1, 1), Val("int", 5)]
    hit = dfindings.classify("fzn_cumulative", surviving)
    check("a surviving negative withholds the rewrite",
          hit is not None and hit[1] is None)
    tail_only = [arr(0), arr(1, 1), arr(1, -1), Val("int", 5)]
    hit = dfindings.classify("fzn_cumulative", tail_only)
    check("a negative only in the unread tail stays rewritable",
          hit is not None and hit[1] == "trailing"
          and hit[2] == ([0], [1], [1], 5))
    shorter_machine = [arr(0, 1), arr(1, 1), arr(1, 1), arr(1), arr(5),
                       Val("bool", True), Val("int", 1)]
    witnessed, extra = dfindings.classify_all("fzn_cumulatives",
                                              shorter_machine)
    check("a machine shorter than start is not the machine class",
          "machine outside the bound range" not in witnessed + extra)
    longer_machine = [arr(0), arr(1), arr(1), arr(1, 99), arr(5),
                      Val("bool", True), Val("int", 1)]
    witnessed, extra = dfindings.classify_all("fzn_cumulatives",
                                               longer_machine)
    check("an out-of-range machine in the unread tail is not the machine "
          "class",
          "machine outside the bound range" not in witnessed + extra)

    # 7. An unknown class (or the retired "any") is a harness error, not a
    #    match: `main` must exit non-zero.  The failure is raised before the
    #    oracle and MiniZinc are touched, so this needs neither; the probe
    #    passes a separate bad table to leave the shipped inputs untouched.
    check("a recorded unknown class is rejected",
          check_findings({"fzn_cumulative": {"class": ["no such class"]}})
          != [])
    check("the retired \"any\" class is rejected",
          check_findings({"fzn_cumulative": {"class": "any"}}) != [])
    check("a finding for an unknown predicate is rejected",
          check_findings({"fzn_no_such": {"class": "any"}}) != [])
    check("the shipped findings all name known classes",
          check_findings(load_findings()) == [])
    check("a class-only class the module does not know is rejected",
          check_findings({"fzn_cumulative": {
              "class": [], "class_only": ["no such class"]}}) != [])
    with tempfile.TemporaryDirectory(prefix="pred-diff-self-test-") as tmp:
        table = Path(tmp) / "findings.json"
        table.write_text(json.dumps({"_doc": ["probe"],
                                     "fzn_cumulative": {"class": "any"}}),
                         encoding="utf-8")
        with open(os.devnull, "w", encoding="utf-8") as null:
            saved_err, sys.stderr = sys.stderr, null
            try:
                status = main(["--predicate", "fzn_cumulative", "--out",
                               str(Path(tmp) / "report")], findings_path=table)
            finally:
                sys.stderr = saved_err
    check("an unknown class makes the harness exit non-zero", status != 0)

    # 8. `fzn_sum_set`'s documented meaning is pinned by the *std* decomposition,
    #    not by the pinned solver's rewrite.  The Gecode build replaces
    #    `std/fzn_sum_set.mzn` with `gecode_set_weights`, which sums `weights`
    #    over the *indices* in the set; a ground model with a plain set literal
    #    then disagrees with LeanFzn while the documented formula does not.  Here
    #    a small identity model computes the documented formula directly and
    #    must agree with the Lean value on the cases from the R2 brief; the
    #    solver rewrite is detected and skipped, never counted as disagreement.
    check("the solver-rewritten fzn_sum_set is detected",
          bool(solver_overrides("fzn_sum_set")))
    check("a name without a solver file is not a rewrite",
          solver_overrides("fzn_all_different_int") == [])
    self_test_sum_set(check)
    self_test_confirmation(check)
    self_test_witness_shape(check)
    self_test_var_args(check)
    self_test_const_args(check)

    return 0 if failures == 0 else 1


def self_test_witness_shape(check) -> None:
    """Every recorded finding carries a *checkable* witness (offline part).

    The values themselves are re-decided by `--check-witnesses` (or by the
    test suite) because they need the Lean oracle and both MiniZinc backends.
    Here: the three fields exist with the right types, the witness parses in
    the argument dialect, it sits inside one of the entry's *witnessed*
    classes, every class (witnessed or class-only) is decidable, a rewritten
    name records only a rewrite witness, and a prose-only "witness" is
    rejected.
    """
    findings = load_findings()
    for name, entry in sorted(findings.items()):
        co = entry.get("class_only")
        only_listed = [co] if isinstance(co, str) else list(co or [])
        listed = [entry["class"]] if isinstance(entry["class"], str) \
            else list(entry["class"] or [])
        if not listed and only_listed:
            # Every recorded class is class-only; the loop below reports the
            # reasons for the class set itself.
            pass
        check(f"{name}: recorded classes are all decidable",
              set(listed) | set(only_listed) <= dfindings.known_classes(name))
        check(f"{name}: witnessed and class-only lists do not overlap",
              not set(listed) & set(only_listed))
        if not listed:
            # No witnessed class: the entry is class-only, and every class it
            # records must say why no witness exists.
            check(f"{name}: a class-only entry records its classes",
                  bool(only_listed))
            check(f"{name}: a class-only entry explains why",
                  bool(entry.get("why")))
            continue
        missing = [f for f in WITNESS_FIELDS if f not in entry]
        check(f"{name}: carries witness/witness_lean/witness_upstream",
              not missing)
        if missing:
            continue
        check(f"{name}: witness_lean is a bool",
              isinstance(entry["witness_lean"], bool))
        check(f"{name}: witness_upstream is a known status",
              entry["witness_upstream"] in DOCUMENTED_STATUSES)
        try:
            args = witness_args(name, entry["witness"])
        except ClassError as exc:
            check(f"{name}: witness parses in the argument dialect ({exc})",
                  False)
            continue
        witnessed, only = dfindings.classify_all(name, args)
        # The witness must sit inside a *recorded* class.  When the entry
        # records only class-only classes (no instance separates the two
        # readings), the witness is an agreement pinned at the class's
        # boundary, and `inside` is the class-only hit instead.
        inside = witnessed or only
        check(f"{name}: witness sits inside a recorded class", bool(inside))
        check(f"{name}: the class module's class-only set matches the entry",
              set(only) <= set(only_listed))
        # A class-only class is one *no* instance separates from the documented
        # formula, so a witnessed class must never also be class-only.
        check(f"{name}: a witnessed class is not class-only",
              not set(listed) & set(only))
        check(f"{name}: the witness's classes are all recorded",
              set(witnessed) <= set(listed) | set(only_listed))
        # The witness must *show* a difference, unless it is a rewrite one or
        # the entry records class-only classes only (then it pins the boundary).
        if entry["witness_upstream"] == "gecode-unsat-std-sat":
            check(f"{name}: a rewrite witness is fzn_sum_set or fzn_cumulative",
                  name in ("fzn_sum_set", "fzn_cumulative"))
        elif not witnessed and only:
            check(f"{name}: a class-only witness agrees with Lean",
                  (entry["witness_upstream"] == "sat")
                  == entry["witness_lean"])
        else:
            up = entry["witness_upstream"] == "sat"
            check(f"{name}: the witness differs from Lean",
                  up != entry["witness_lean"])
    # A prose "witness" is a harness error, not a finding.
    problems, _row = check_witness(
        "fzn_cumulative",
        {"class": "unequal array lengths", "witness": "see the report",
         "witness_lean": False, "witness_upstream": "sat"},
        FakeOracle(True), Path(tempfile.gettempdir()), 1)
    check("a prose witness is rejected", bool(problems))


def _documented_sum_set(values, weights, selected) -> int:
    """`total == sum (j in index_set(values)) ((values[j] in selected) * weights[j])`."""
    return sum(weights[j] for j in range(len(values)) if values[j] in selected)


def self_test_sum_set(check) -> None:
    """Pin the documented `fzn_sum_set` value on the R2 brief's cases.

    The pinned Gecode decomposition answers UNSATISFIABLE for `{-1,0,1,2}` /
    `{1,2,3}` / `6` (it reads the set as indices), so the disagreement was a
    harness artefact, not a Lean finding.  `std/fzn_sum_set.mzn` and the Lean
    oracle both give the documented value for each case below, and the plain
    formula in `_documented_sum_set` reproduces those values, so a
    decomposition or generator mistake cannot pass as a Lean disagreement.
    """
    # (values, weights, selected, total) -> documented truth value.
    cases = [
        ([1, 2, 3], [1, 2, 3], {1, 2}, 3, True),      # 1+2 = 3
        ([1, 2, 3], [1, 2, 3], {1, 2}, 2, False),      # 1+2 != 2
        ([1, 2, 3], [1, 2, 3], {1, 2, 3}, 3, False),   # 1+2+3 != 3
        ([1, 2, 3], [1, 2, 3], {1, 2, 3}, 6, True),    # 1+2+3 = 6
        ([], [], set(), 0, True),                       # empty sum = 0
        ([1, 2, 3], [1, 10, 100], {1, 2}, 11, True),   # 1+2 = 11
        ([1, 2, 3], [1, 2, 3], {-1, 0, 1, 2}, 3, True),  # 1+2 = 3 (set of VALUES)
    ]
    for values, weights, selected, total, want in cases:
        got = _documented_sum_set(values, weights, selected) == total
        check(f"fzn_sum_set {values}/{selected} = {total}: documented "
              f"{want}", got == want)


def self_test_confirmation(check) -> None:
    """A solver-rewrite disagreement is confirmed against the documented formula.

    A fake `minizinc` answers UNSATISFIABLE for the pinned solver and SAT for
    the documented backend, so `compare` re-decides the instance with
    `DOCUMENTED_SOLVER` and reports an `upstream_shape` skip (Lean's `true`
    equals the documented formula's answer) instead of a disagreement.  When
    both backends answer UNSATISFIABLE, or the confirmation is not enabled for
    the name, the instance stays a disagreement, so a real disagreement cannot
    hide behind the rewrite.
    """
    def script(pinned: str, documented: str) -> str:
        # The harness calls `<minizinc> --solver <id> -I <std> <model>`; the
        # answer is chosen by the solver id, not by the model.
        return ("#!/bin/sh\n"
                "case \"$2\" in\n"
                f"  {DOCUMENTED_SOLVER}) echo '{documented}' ;;\n"
                f"  *) echo '{pinned}' ;;\n"
                "esac\nexit 0\n")

    sum_set = "fzn_sum_set"
    flip = run_with_fake_minizinc(script("=====UNSATISFIABLE=====", "----------"),
                                  FakeOracle(True), sum_set, sum_set_args(),
                                  {}, {sum_set})
    check("a rewrite disagreement that the documented formula reverses is a "
          "upstream_shape skip, not a disagreement",
          len(flip.upstream_shape) == 1 and not flip.disagree
          and not flip.findings)
    stays = run_with_fake_minizinc(script("=====UNSATISFIABLE=====",
                                          "=====UNSATISFIABLE====="),
                                   FakeOracle(True), sum_set, sum_set_args(),
                                   {}, {sum_set})
    check("a disagreement both backends report stays a disagreement",
          len(stays.disagree) == 1 and not stays.upstream_shape)
    unconfirmed = run_with_fake_minizinc(
        script("=====UNSATISFIABLE=====", "----------"), FakeOracle(True),
        sum_set, sum_set_args(), {}, set())
    check("a disagreement is not confirmed for a name the solver does not "
          "rewrite", len(unconfirmed.disagree) == 1 and not unconfirmed.upstream_shape)


def sum_set_args() -> list["Val"]:
    """The R2 brief's `fzn_sum_set` witness (`{-1,0,1,2}`, total 3)."""
    return [Val("array", (Val("int", 1), Val("int", 2), Val("int", 3))),
            Val("array", (Val("int", 1), Val("int", 2), Val("int", 3))),
            Val("set", (-1, 0, 1, 2)), Val("int", 3)]


class BrokenOracle:
    """An oracle that refuses every instance, to test the unsupported path."""

    def eval(self, name, args):
        return {"error": "not checkable"}


def run_with_fake_minizinc(script_text: str, oracle, name: str = "int_eq",
                           args: list[Val] | None = None,
                           known: dict[str, dict] | None = None,
                           confirmed: set[str] | None = None) -> Tally:
    """Run one `compare` against a fake MiniZinc executable.

    The fake script lives outside the model work directory: `mzn_model` writes
    `model.mzn` into that directory and must not clobber the executable the
    test installed.
    """
    global MINIZINC
    saved = MINIZINC
    if args is None:
        args = [Val("int", 1), Val("int", 2)]
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp) / "work"
        work.mkdir()
        script = Path(tmp) / "minizinc"
        script.write_text(script_text, encoding="utf-8")
        script.chmod(0o755)
        MINIZINC = script
        try:
            tally = Tally()
            compare(name, args, oracle, work, 5, tally, None, known,
                    confirmed if confirmed is not None else set())
        finally:
            MINIZINC = saved
    return tally


# -------------------------------------------------------------------- main

def run_witness_check(args) -> int:
    """`--check-witnesses`: the recorded witnesses must still be true.

    Re-decides each finding's `witness` through the Lean oracle,
    `org.gecode.gecode` and `org.chuffed.chuffed` and requires the recorded
    `witness_lean`/`witness_upstream`, and that the witness still falls in a
    recorded class.  Non-zero exit on any mismatch, missing field or backend
    error, so a prose or stale witness cannot pass.
    """
    missing = [str(p) for p in (ORACLE, MINIZINC) if not p.is_file()]
    if not STD.is_dir():
        missing.append(str(STD))
    if missing:
        print("FAIL: missing tool(s): " + ", ".join(missing), file=sys.stderr)
        return 1
    with tempfile.TemporaryDirectory(prefix="pred-witness-") as tmp:
        problems, rows, findings = check_all_witnesses(
            Oracle, Path(tmp), args.timeout)
    print("WITNESS CHECK predicate | witness | lean | gecode | std")
    for row in rows:
        print(f"  {row['name']:<38} {'recorded':<8} "
              f"{str(row['lean']):<5} {row['gecode']:<8} {row['std']}")
    for problem in problems:
        print(f"FAIL: {problem}", file=sys.stderr)
    if problems:
        return 1
    print(f"WITNESS CHECK OK ({len(rows)} checked, {len(findings)} findings)")
    return 0


def documented_exclusion(name: str, report: dict, upstream: dict[str, str]) -> bool:
    """Only a table-classified exclusion can excuse an untested name."""
    how = upstream.get(name)
    return how in {"nofile", "rejected"} and report.get("skipped") == [f"upstream: {how}"]


def main(argv: list[str], *, findings_path: Path | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--quick", action="store_true",
                    help="small budget for the gate")
    ap.add_argument("--predicate", default=None,
                    help="restrict to one predicate name")
    ap.add_argument("--out", default=None, help="report directory")
    ap.add_argument("--seed", type=int, default=20261120)
    ap.add_argument("--instances", type=int, default=None,
                    help="instances per predicate (default: 6 quick, 25 full; "
                         "--var-args: 2 quick, 25 full)")
    ap.add_argument("--budget-s", type=float, default=None,
                    help="wall-clock budget (default: 240 quick, 1500 full; "
                         "--var-args: 600 quick, 3600 full)")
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
    ap.add_argument("--check-witnesses", action="store_true",
                    help="re-decide every recorded finding's `witness` through "
                         "the Lean oracle and both MiniZinc backends; exit 1 "
                         "on any mismatch")
    ap.add_argument("--solver-verdict", action="store_true",
                    help="run `leanfzn solve` on each admitted instance, "
                         "re-check emitted witnesses with `leanfzn check`, "
                         "and cross-check verdicts with MiniZinc")
    ap.add_argument("--var-args", action="store_true",
                    help="variable-argument mode: declare selected arguments "
                         "as small-domain variables, enumerate the solver with "
                         "exclusion constraints, and compare the full solution "
                         "set with the Lean value oracle")
    ap.add_argument("--const-args", action="store_true",
                    help="constant-argument mode: for every name --var-args "
                         "supports, replace each nonempty proper subset of "
                         "argument positions (and variable array elements) by "
                         "constant literals, enumerate the solver, and compare "
                         "the full solution set with the Lean value oracle")
    ap.add_argument("--report-only", action="store_true",
                    help="with --const-args: do not fail on unsupported/gave-up "
                         "outcomes (disagreements and harness errors still "
                         "fail).  Used by the quick gate until R3b/R3c merge")
    ap.add_argument("--require-known-failures", action="store_true",
                    help="with --const-args: fail unless all seven known "
                         "main c727267 failures are reproduced")
    ap.add_argument("--worklist", default=None,
                    help="with --const-args: write the R3b/R3c markdown work "
                         "list to this path")
    ap.add_argument("--leanfzn", default=None,
                    help="path to leanfzn executable (used with --var-args, "
                         "--const-args or --solver-verdict)")
    args = ap.parse_args(argv)

    if args.self_test:
        return self_test()

    exclusive = [("--var-args", args.var_args),
                 ("--const-args", args.const_args),
                 ("--solver-verdict", args.solver_verdict),
                 ("--check-witnesses", args.check_witnesses)]
    if sum(1 for _, on in exclusive if on) > 1:
        print("FAIL: --var-args, --const-args, --solver-verdict and "
              "--check-witnesses are separate modes", file=sys.stderr)
        return 2
    if args.report_only and not args.const_args:
        print("FAIL: --report-only is only meaningful with --const-args",
              file=sys.stderr)
        return 2
    if args.require_known_failures and not args.const_args:
        print("FAIL: --require-known-failures is only meaningful with "
              "--const-args", file=sys.stderr)
        return 2
    if args.worklist and not args.const_args:
        print("FAIL: --worklist is only meaningful with --const-args",
              file=sys.stderr)
        return 2
    if args.var_args:
        return run_var_args(args)
    if args.const_args:
        return run_const_args(args)

    if args.check_witnesses:
        return run_witness_check(args)

    leanfzn_bin = Path(args.leanfzn) if args.leanfzn else LEANFZN
    req_tools = [ORACLE, MINIZINC]
    if args.solver_verdict:
        req_tools.append(leanfzn_bin)
    missing = [str(p) for p in req_tools if not p.is_file()]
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
    builtins = load_flatzinc_builtins(STD) if args.solver_verdict else set()
    findings = load_findings(findings_path)
    problems = check_findings(findings)
    if problems:
        # An unknown (or `"any"`) class used to file every disagreement on that
        # name as "documented", so the gate could not see a new one.  It is a
        # harness error now, before anything runs.
        for problem in problems:
            print(f"FAIL: documented finding: {problem}", file=sys.stderr)
        return 1
    oracle = Oracle()
    available = set(oracle.predicates)
    started = time.monotonic()
    reports = {}
    critical_stop: str | None = None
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
                # generate) are reported as skips with that reason. In
                # `--solver-verdict` mode, `nofile` builtins declared in
                # `flatzinc_builtins.mzn` are also compared.
                how = upstream.get(name) if upstream else None
                use_builtins = bool(args.solver_verdict and how == "nofile"
                                    and name in builtins)
                if upstream and how != "decomposition" and not use_builtins:
                    reports[name] = {"skipped": [f"upstream: {how or 'unprobed'}"]}
                    continue
                shape = shapes[name]
                tally = Tally()
                if name not in available:
                    # The value oracle does not offer this name, so it is not
                    # in `fullCheckableNames`: a documented exclusion.
                    tally.skipped.append("not a checkable name in fullInterpB")
                    reports[name] = tally.as_json(include_solver=args.solver_verdict)
                    continue
                rng = random.Random(f"{args.seed}:{name}")
                instances_list = structured_instances(name, shape) + edge_instances(shape)
                for _ in range(instances):
                    instances_list.append([gen_arg(k, rng) for k in shape.args])
                instances_list.extend(value_indexed_instances(name, rng, instances))
                # A name whose pinned solver redefines it (a body that differs
                # from `std/<name>.mzn`) can only disagree through the rewrite;
                # a would-be disagreement there is confirmed on the documented
                # formula before it is reported (`compare`).
                # Under the std reference library (`REFERENCE_FLAGS`) the
                # solver's overrides are never consulted, so nothing needs
                # confirming; kept for a run without `-G std`.
                overridden = solver_overrides(name) if not REFERENCE_FLAGS else []
                for inst in instances_list:
                    if time.monotonic() - started > budget:
                        tally.skipped.append("wall-clock budget exhausted")
                        break
                    try:
                        compare(name, inst, oracle, work, args.timeout, tally,
                                upstream, findings,
                                {name} if overridden else set(),
                                use_builtins=use_builtins,
                                leanfzn=leanfzn_bin if args.solver_verdict else None)
                    except ClassError as exc:
                        # The generator produced an instance the class module
                        # cannot read: a harness bug, never a verdict.
                        print(f"FAIL: {name}: {exc}", file=sys.stderr)
                        return 1
                    except CriticalCheckerContradiction as exc:
                        tally.checker_contradiction.append({
                            "name": name,
                            "args": [a.to_json() for a in inst],
                            "detail": str(exc),
                        })
                        critical_stop = str(exc)
                        break
                reports[name] = tally.as_json(include_solver=args.solver_verdict)
                if args.solver_verdict:
                    print(
                        f"{name}: {tally.agree} agree, "
                        f"{len(tally.disagree)} disagree, "
                        f"solver={tally.solver_agree} agree/"
                        f"{len(tally.solver_mzn_disagree)} mzn-disagree/"
                        f"{len(tally.checker_contradiction)} checker-contradiction/"
                        f"{len(tally.solver_unsupported)} unsupported/"
                        f"{len(tally.solver_unknown)} unknown/"
                        f"{len(tally.solver_error)} error "
                        f"(witnesses={tally.solver_witnesses_checked})",
                        flush=True,
                    )
                else:
                    print(f"{name}: {tally.agree} agree, "
                          f"{len(tally.disagree)} disagree, "
                          f"{len(tally.oracle_error)} oracle-error, "
                          f"{len(tally.lean_unsupported)} lean-unsupported", flush=True)
                if critical_stop is not None:
                    break
    finally:
        oracle.close()

    if upstream and critical_stop is None:
        # Every checkable name must either be compared or explicitly reported
        # as skipped with a reason; a missing name is a coverage hole.
        for name in names:
            report = reports.get(name)
            if report is None:
                continue
            if documented_exclusion(name, report, upstream):
                continue
            if (report.get("skipped") or
                    report.get("agree", 0) + len(report.get("disagree", [])) == 0):
                # A name whose decomposition exists but produced no *verdict*
                # at all is a coverage hole.  It stays visible in the summary
                # (the JSON row keeps every `upstream_shape`/`empty_edge`
                # reason); `--require-full-coverage` turns it into a failure.
                report["uncompared"] = True

    totals = {
        "agree": sum(r.get("agree", 0) for r in reports.values()),
        "disagree": sum(len(r.get("disagree", [])) for r in reports.values()),
        "oracle_error": sum(len(r.get("oracle_error", [])) for r in reports.values()),
        "lean_unsupported": sum(len(r.get("lean_unsupported", [])) for r in reports.values()),
        "upstream_shape": sum(len(r.get("upstream_shape", [])) for r in reports.values()),
        "solver_unavailable": sum(len(r.get("solver_unavailable", [])) for r in reports.values()),
        "solver_crash": sum(len(r.get("solver_crash", [])) for r in reports.values()),
        "findings": sum(len(r.get("findings", [])) for r in reports.values()),
        "empty_edge": sum(len(r.get("empty_edge", [])) for r in reports.values()),
        "lean_malformed": sum(len(r.get("lean_malformed", [])) for r in reports.values()),
        "compared": sum(r.get("agree", 0) + len(r.get("disagree", []))
                        for r in reports.values()),
        # A name is *uncovered* when it was neither compared nor reported
        # as skipped for a documented reason (no decomposition, a rejected
        # shape, a Lean-unsupported name).  `--require-full-coverage`
        # turns a hole into a failure.
        "uncovered": sum(
            1 for n, r in reports.items()
            if not documented_exclusion(n, r, upstream)
            and (bool(r.get("skipped")) or
                 r.get("agree", 0) + len(r.get("disagree", [])) == 0)),
    }
    if args.solver_verdict:
        solver_agree = sum(r.get("solver_agree", 0) for r in reports.values())
        solver_mzn_disagree = sum(len(r.get("solver_mzn_disagree", []))
                                  for r in reports.values())
        totals.update({
            "solver_agree": solver_agree,
            "solver_mzn_disagree": solver_mzn_disagree,
            "solver_checked": solver_agree + solver_mzn_disagree,
            "solver_witnesses_checked": sum(
                r.get("solver_witnesses_checked", 0) for r in reports.values()),
            "solver_unsupported": sum(
                len(r.get("solver_unsupported", [])) for r in reports.values()),
            "solver_unknown": sum(
                len(r.get("solver_unknown", [])) for r in reports.values()),
            "solver_error": sum(
                len(r.get("solver_error", [])) for r in reports.values()),
            "checker_contradiction": sum(
                len(r.get("checker_contradiction", [])) for r in reports.values()),
        })

    summary = {
        "seed": args.seed,
        "quick": args.quick,
        "solver_verdict": args.solver_verdict,
        "instances_per_predicate": instances,
        "wall_s": round(time.monotonic() - started, 1),
        "predicates": reports,
        "totals": totals,
    }
    (out / "report.json").write_text(json.dumps(summary, indent=1) + "\n",
                                     encoding="utf-8")
    t = summary["totals"]
    print(f"DIFFERENTIAL {json.dumps(t)} wall={summary['wall_s']}s")

    status, reasons = decide(
        t,
        allow_documented=args.allow_documented,
        require_full_coverage=args.require_full_coverage,
        require_solver_checks=args.solver_verdict,
    )
    for reason in reasons:
        print(f"FAIL: {reason}", file=sys.stderr)
    if critical_stop is not None:
        print(f"CRITICAL: {critical_stop}", file=sys.stderr)
    if args.require_full_coverage and critical_stop is None:
        for name, r in sorted(reports.items()):
            if documented_exclusion(name, r, upstream):
                print(f"EXCLUDED: {name} (upstream: {upstream[name]})")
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
