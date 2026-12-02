#!/usr/bin/env python3
"""Per-predicate differential test: LeanFzn's `fullInterpB` vs MiniZinc.

For each admitted name this harness

1. generates small ground instances (scalars in about -3..3, arrays of
   length 0..3, sets over a small universe) plus the documented edge cases
   (empty arrays, mismatched lengths, duplicates, invalid indices);
2. asks LeanFzn for its value through the value oracle
   (`tests_upstream_values`, `Tests/Upstream/Predicates/ValueOracle.lean`),
   which calls the real `fullInterpB`;
3. asks MiniZinc 2.10.1 for the *upstream* truth value by posting the
   predicate on a fully ground model that `include`s its own decomposition
   (`<name>.mzn`), so MiniZinc's library decides it -- never a solver-native
   propagator that happens to share the name.  A name whose decomposition is
   missing, or rejects the ground shape, is reported as a skip with the
   reason;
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
ORACLE = ROOT / ".lake/build/bin/tests_upstream_values"
LEANFZN = ROOT / ".lake/build/bin/leanfzn"
STD = ROOT / "tmp/oracles/minizinc/share/minizinc/std"
# The pinned bundle's solver-specific decomposition directory.  MiniZinc
# prefers `<share>/<solver>/<name>.mzn` over `std/<name>.mzn`, so a name whose
# body the solver *differs from* std may answer through a solver rewrite.
SOLVER_DIR = ROOT / "tmp/oracles/minizinc/share/minizinc/gecode"
MINIZINC = ROOT / "tmp/oracles/minizinc/bin/minizinc"
ORACLE_LIB = ROOT / "tmp/oracles/minizinc/lib"
# The decomposition applies `<share>/<solver>/<name>.mzn` for the posted solver.
GECODE = "org.gecode.gecode"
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


def mzn_model(name: str, args: list[Val], workdir: Path,
              upstream: dict[str, str] | None = None,
              use_builtins: bool = False) -> Path:
    """A ground model that posts `name` on fixed arguments."""
    decls = []
    params = []
    kind = load_shapes().get(name)
    for i, a in enumerate(args):
        var = f"a{i}"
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
    inc = ('include "flatzinc_builtins.mzn";\n'
           if use_builtins else f'include "{name}.mzn";\n')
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
                 solver: str = "org.gecode.gecode") -> MznResult:
    """Decide one ground model, classifying *why* it did not answer.

    The caller distinguishes three outcomes: a verdict (`sat`/`unsat`), a
    *reported* gap (`empty-edge`, `shape`, `contract` -- the pinned
    decomposition declined the arguments' shape or contract), and a failure
    the run must stop on (`error`, `solver-unavailable`, `timeout`).

    `solver` is the backend that applies the decomposition: by default the
    pinned Gecode build (the gate's oracle), or a backend without a solver
    rewrite (`DOCUMENTED_SOLVER`) to confirm that a would-be disagreement is
    the rewrite, not the documented formula.
    """
    # Absolute both ways: a relative model path combined with `cwd=parent`
    # resolves against the *new* cwd and MiniZinc cannot open the file.
    model = path.resolve()
    try:
        p = subprocess.run(
            [str(MINIZINC), "--solver", solver,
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
    """Run `leanfzn solve` on one `.fzn` model and classify the verdict."""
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
        if has_unsat or status_markers:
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
    path = mzn_model(name, args, workdir, upstream, use_builtins=use_builtins)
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
        "fzn_global_cardinality_low_up": ["xs", "cover", "lower_bound",
                                          "upper_bound"],
        "fzn_global_cardinality_low_up_closed": ["xs", "cover", "lower_bound",
                                                "upper_bound"],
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
    if not witnessed:
        problems.append(f"{name}: the recorded witness is outside every "
                        f"recorded class")
    elif not set(witnessed) & set(listed):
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
    rewrite = bool(solver_overrides(name))
    model = mzn_model(name, args, workdir, None)
    gecode = run_minizinc(model, timeout, solver=GECODE)
    documented = run_minizinc(model, timeout, solver=DOCUMENTED_SOLVER)
    row = {"name": name, "lean": got_lean, "gecode": gecode.status,
           "std": documented.status}
    if got_lean != want_lean:
        problems.append(f"{name}: witness_lean is {want_lean}, the Lean oracle "
                        f"answers {got_lean}")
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
    ap.add_argument("--check-witnesses", action="store_true",
                    help="re-decide every recorded finding's `witness` through "
                         "the Lean oracle and both MiniZinc backends; exit 1 "
                         "on any mismatch")
    ap.add_argument("--solver-verdict", action="store_true",
                    help="run `leanfzn solve` on each admitted instance, "
                         "re-check emitted witnesses with `leanfzn check`, "
                         "and cross-check verdicts with MiniZinc")
    ap.add_argument("--leanfzn", default=None,
                    help="path to leanfzn executable (used with --solver-verdict)")
    args = ap.parse_args(argv)

    if args.self_test:
        return self_test()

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
                overridden = solver_overrides(name)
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
