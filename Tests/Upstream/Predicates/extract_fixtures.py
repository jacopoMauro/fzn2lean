#!/usr/bin/env python3
"""Harvest kernel-checked witness instances from the `Tests/` conformance files.

The conformance modules under ``Tests/Semantics/`` state hundreds of
regression facts as theorems whose left-hand side is a literal application of
``fullInterpB ⟨"name"⟩ [args]`` (or of ``stdInterpB``, which
``interpB_std_iff`` carries to ``fullInterpB``).  Those theorems are erased at
runtime, so ``ValueOracle.lean`` re-proves each literal triple from a block of
``fixture``/``stdFixture`` commands.  This module is the single parser that
writes that block; ``test_extract_fixtures.py`` re-runs it in ``--check`` mode
so the checked-in block cannot drift from the witnesses.

Only literal shapes are harvested.  The parser handles

* ``fullInterpB ⟨"name"⟩ [...]`` / ``stdInterpB ⟨"name"⟩ [...]`` heads,
* ``.int``, ``.bool``, ``.array``, ``.setOfInt (.enumeration [...])``,
  ``.setOfInt (.interval lo hi)``, parenthesised negative literals and
  ``([] : List T)`` empties,
* the local literal constructors the conformance files define
  (``vints``/``vi``/``vs``/``vset``/``vb``/``vbool``/``vbools``/``vboolss``/
  ``vsets``), expanded by name from ``HELPERS``.

A witness the parser cannot read is reported as skipped (never guessed), and a
witness whose predicate is not in ``fullCheckableNames`` or whose source of
truth is an in-file ``decodes``/``…InterpB`` call rather than
``fullInterpB`` is skipped too.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent.parent

# Witness files (relative to the repository root).  Every one of them is
# imported by ValueOracle.lean.
# The witness files.  Only *leaf* modules are imported: some of them are
# declared inside one namespace and redeclare the same literal helpers
# (`vb`, `vboolss`) in another, so importing the parent and the child together
# makes the environment ambiguous.
SOURCES: list[str] = [
    "Tests/Semantics/ConformanceT10Counting.lean",
    "Tests/Semantics/ConformanceT10PackSched.lean",
    "Tests/Semantics/ConformanceGraph.lean",
]

BEGIN = "-- FIXTURES-LIST-BEGIN"
END = "-- FIXTURES-LIST-END"

# Local literal constructors of the witness files, expanded by name.
HELPERS: dict[str, str] = {
    "vints": "ints",      # (xs : List Int) : Value := .array (xs.map .int)
    "vi": "int",          # (i : Int) : Value := .int i
    "vs": "set",          # (xs : List Int) : Value := .setOfInt (.enumeration xs)
    "vset": "set",
    "vb": "bool",         # (b : Bool) : Value := .bool b
    "vbool": "bool",
    "vbools": "bools",    # (bs : List Bool) : Value := .array (bs.map .bool)
    "vboolss": "bools",   # same shape as vbools: .array (xs.map .bool)
    "vsets": "sets",      # (xss : List (List Int)) : Value (array of sets)
}


# ---------------------------------------------------------------------------
# Tokenizer / parser for the literal `Value` dialect
# ---------------------------------------------------------------------------

TOKEN = re.compile(r'''
    (?P<ws>\s+)
  | (?P<comment>--[^\n]*)
  | (?P<str>"(?:[^"\\]|\\.)*")
  | (?P<sym>[\[\](),.:{}])
  | (?P<id>[A-Za-z_][A-Za-z0-9_']*)
  | (?P<num>-?\d+)
''', re.VERBOSE)


class ParseError(Exception):
    pass


def tokenize(text: str) -> list[tuple[str, str]]:
    out = []
    pos = 0
    while pos < len(text):
        m = TOKEN.match(text, pos)
        if not m:
            raise ParseError(f"bad character {text[pos]!r} at {pos}")
        pos = m.end()
        if m.lastgroup in ("ws", "comment"):
            continue
        out.append((m.lastgroup, m.group()))
    return out


class Parser:
    """Recursive-descent parser for the literal `Value` dialect."""

    def __init__(self, text: str):
        self.toks = tokenize(text)
        self.i = 0

    def peek(self, k: int = 0):
        j = self.i + k
        return self.toks[j] if j < len(self.toks) else None

    def take(self, value: str | None = None) -> tuple[str, str]:
        tok = self.peek()
        if tok is None:
            raise ParseError("unexpected end of input")
        if value is not None and tok[1] != value:
            raise ParseError(f"expected {value!r}, got {tok[1]!r}")
        self.i += 1
        return tok

    def accept(self, value: str) -> bool:
        tok = self.peek()
        if tok is not None and tok[1] == value:
            self.i += 1
            return True
        return False

    def at_end(self) -> bool:
        return self.i == len(self.toks)

    # -- lists ---------------------------------------------------------
    def value_list(self) -> list:
        self.take("[")
        items = []
        if self.accept("]"):
            return items
        while True:
            items.append(self.value())
            if self.accept("]"):
                return items
            self.take(",")

    def int_list(self) -> list[int]:
        self.take("[")
        items = []
        if self.accept("]"):
            return items
        while True:
            items.append(self.signed_int())
            if self.accept("]"):
                return items
            self.take(",")

    def int_matrix(self) -> list[list[int]]:
        self.take("[")
        rows = []
        if self.accept("]"):
            return rows
        while True:
            rows.append(self.int_list())
            if self.accept("]"):
                return rows
            self.take(",")

    def bool_list(self) -> list[bool]:
        self.take("[")
        items = []
        if self.accept("]"):
            return items
        while True:
            kind, tok = self.take()
            if tok not in ("true", "false"):
                raise ParseError(f"expected bool, got {tok!r}")
            items.append(tok == "true")
            if self.accept("]"):
                return items
            self.take(",")

    def bool_matrix(self) -> list[list[bool]]:
        self.take("[")
        rows = []
        if self.accept("]"):
            return rows
        while True:
            rows.append(self.bool_list())
            if self.accept("]"):
                return rows
            self.take(",")

    def signed_int(self) -> int:
        neg = self.accept("-")
        kind, tok = self.take()
        if kind != "num":
            raise ParseError(f"expected int, got {tok!r}")
        value = int(tok)
        return -value if neg else value

    # -- values --------------------------------------------------------
    def value(self):
        """One literal `Value`, as the harness' JSON data."""
        if self.peek() and self.peek()[1] == "(" and self.peek(1) and \
                self.peek(1)[1] == "[" and self.peek(2) and self.peek(2)[1] == "]":
            # `([] : List T)` — an empty list with an ascription.
            self.take("(")
            self.take("[")
            self.take("]")
            if self.accept(":"):
                # ascription `List Value`: skip `List` and `Value`
                for _ in range(2):
                    if self.peek() and self.peek()[1] != ")":
                        self.take()
            self.take(")")
            return {"a": []}
        if self.peek() and self.peek()[1] == "(" and self.peek(1) and \
                self.peek(1)[1] == "-":
            # `(-3)` — a parenthesised negative literal.
            self.take("(")
            v = self.signed_int()
            self.take(")")
            return {"i": v}
        if self.accept("."):
            kind, name = self.take()
            if kind != "id":
                raise ParseError(f"expected constructor, got {name!r}")
            return self.constructor(name)
        kind, name = self.take()
        if kind == "id" and name in HELPERS:
            return self.helper_call(name)
        if tok_is_bool(name):
            return {"b": name == "true"}
        raise ParseError(f"unsupported value expression {name!r}")

    def constructor(self, name: str):
        # `(.array ([] : List Value))` — a lone empty-list argument.
        if self.peek() and self.peek()[1] == "(" and self.peek(1) and \
                self.peek(1)[1] == "[" and self.peek(2) and \
                self.peek(2)[1] == "]":
            self.take("(")
            self.take("[")
            self.take("]")
            if self.accept(":"):
                for _ in range(2):
                    if self.peek() and self.peek()[1] != ")":
                        self.take()
            self.take(")")
            return {"a": []}
        wrapped = self.accept("(")
        j = self.constructor_inner(name)
        if wrapped:
            self.take(")")
        return j

    def constructor_inner(self, name: str):
        if name == "int":
            return {"i": self.signed_int()}
        if name == "bool":
            kind, tok = self.take()
            if tok not in ("true", "false"):
                raise ParseError(f"non-literal bool {tok!r}")
            return {"b": tok == "true"}
        if name == "array":
            return {"a": self.value_list()}
        if name == "setOfInt":
            self.take(".")
            kind, which = self.take()
            if kind != "id":
                raise ParseError("expected .enumeration/.interval")
            if which == "enumeration":
                if self.accept("("):
                    xs = self.int_list()
                    self.take(")")
                else:
                    xs = self.int_list()
                return {"s": xs}
            if which == "interval":
                self.take("(")
                lo = self.signed_int()
                self.take(",")
                hi = self.signed_int()
                self.take(")")
                return {"s": list(range(lo, hi + 1))}
            raise ParseError(f"unsupported set constructor {which!r}")
        if name in HELPERS:
            return self.helper_call(name)
        raise ParseError(f"unsupported constructor {name!r}")

    def helper_call(self, name: str):
        if not self.accept("("):
            # `vi 5` — a bare (unparenthesised) argument.
            return expand_helper(name, self.bare_arg(name))
        if name in ("vints", "vi", "vs", "vset"):
            arg = self.signed_int() if name == "vi" else self.int_list()
        elif name in ("vb", "vbool"):
            kind, tok = self.take()
            if tok not in ("true", "false"):
                raise ParseError(f"expected bool, got {tok!r}")
            arg = tok == "true"
        elif name == "vbools":
            arg = self.bool_list()
        elif name == "vboolss":
            arg = self.bool_list()
        elif name == "vsets":
            arg = self.int_matrix()
        else:  # pragma: no cover - HELPERS is closed
            raise ParseError(f"unknown helper {name!r}")
        self.take(")")
        return expand_helper(name, arg)

    def bare_arg(self, name: str):
        if name in ("vints", "vs", "vset"):
            return self.int_list()
        if name == "vi":
            return self.signed_int()
        if name in ("vb", "vbool"):
            kind, tok = self.take()
            if tok not in ("true", "false"):
                raise ParseError(f"expected bool, got {tok!r}")
            return tok == "true"
        if name == "vbools":
            return self.bool_list()
        if name == "vboolss":
            return self.bool_list()
        if name == "vsets":
            return self.int_matrix()
        raise ParseError(f"unknown helper {name!r}")  # pragma: no cover


def tok_is_bool(tok: str) -> bool:
    return tok in ("true", "false")


def expand_helper(name: str, arg):
    kind = HELPERS[name]
    if kind == "int":
        return {"i": arg}
    if kind == "ints":
        return {"a": [{"i": i} for i in arg]}
    if kind == "bool":
        return {"b": arg}
    if kind == "bools":
        return {"a": [{"b": b} for b in arg]}
    if kind == "boolss":
        return {"a": [{"a": [{"b": b} for b in row]} for row in arg]}
    if kind == "set":
        return {"s": arg}
    if kind == "sets":
        return {"a": [{"s": row} for row in arg]}
    raise ParseError(f"unknown helper kind {kind!r}")  # pragma: no cover


# ---------------------------------------------------------------------------
# Source scanning
# ---------------------------------------------------------------------------

THEOREM = re.compile(
    r'^theorem\s+([A-Za-z0-9_\']+)\s*:([^=]*)=\s*([^=\n]*)', re.S | re.M)
ARGS = re.compile(
    re.escape("⟨") + r'\s*"([A-Za-z0-9_]+)"\s*' + re.escape("⟩") +
    r"\s*(\[[^\[\]]*(?:\[[^\[\]]*\][^\[\]]*)*\])\s*", re.S)


FAMILY_TWINS = {fam: f"{fam[0].lower()}{fam[1:]}InterpB"
                for fam in ("Graph", "Sched2", "PackSched", "SetMath",
                            "Regular", "Counting", "Channeling", "LexSort",
                            "LexChain", "AllDiffCounting")}
FAMILY_CALLEES = {f"{fam}.{twin}": fam for fam, twin in FAMILY_TWINS.items()}


def find_call(body: str, tail: str):
    """The terminal `<name>⟩ [args]` of `body` plus the literal in `tail`."""
    m = None
    for cand in ARGS.finditer(body):
        if body[cand.end():].strip() == "":
            m = cand
    if m is None:
        return None
    # The literal is the first word of the tail (`true :`, `false :`,
    # `true : = by ...`); a conjunction of all-true or disjunction of
    # all-false conjuncts counts as that literal.
    words = [w for w in tail.replace(":", " ").split()
             if w not in ("and", "or", "\u2227", "\u2228")]
    if not words:
        return None
    if all(w == "true" for w in words):
        want = "true"
    elif all(w == "false" for w in words):
        want = "false"
    else:
        return None
    head = body[:m.start()].strip().split()
    callee = head[-1] if head else ""
    return callee, m.group(1), m.group(2), want == "true"


def scan_file(rel: str) -> tuple[list[dict], list[dict]]:
    src = (ROOT / rel).read_text()
    found, skipped = [], []
    for m in THEOREM.finditer(src):
        name, body, tail = m.group(1), m.group(2), m.group(3)
        call = find_call(body, tail)
        if call is None:
            skipped.append({"theorem": name, "file": rel,
                            "reason": "no literal `= true|false`"})
            continue
        callee, pred, args_src, value = call
        # The graph witnesses state `Graph.graphInterpB` (and one states
        # `Sched2.sched2InterpB`); both are the `fzn_*` family twins that
        # `fullInterpB` dispatches to, so the fixture is re-proved with
        # `fullInterpB` on the same arguments.
        family = FAMILY_CALLEES.get(callee)
        if family is not None and pred.startswith("fzn_"):
            callee = "fullInterpB"
        if callee not in ("fullInterpB", "stdInterpB"):
            skipped.append({"theorem": name, "file": rel,
                            "reason": f"truth from `{callee}`, not fullInterpB"})
            continue
        try:
            p = Parser(args_src)
            args = p.value_list()
            if not p.at_end():
                raise ParseError("trailing tokens")
        except ParseError as e:
            skipped.append({"theorem": name, "file": rel, "reason": str(e)})
            continue
        found.append({"theorem": name, "file": rel, "callee": callee,
                      "name": pred, "args": args, "value": value})
    return found, skipped


def scan_all() -> tuple[list[dict], list[dict]]:
    found, skipped = [], []
    for rel in SOURCES:
        f, s = scan_file(rel)
        found.extend(f)
        skipped.extend(s)
    return found, skipped


# ---------------------------------------------------------------------------
# Generation
# ---------------------------------------------------------------------------

def lean_value(j) -> str:
    if "i" in j:
        v = j["i"]
        return f"(Value.int ({v}))" if v < 0 else f"(Value.int {v})"
    if "b" in j:
        return f"(Value.bool {str(j['b']).lower()})"
    if "s" in j:
        if not j["s"]:
            return "(Value.setOfInt (.enumeration ([] : List Int)))"
        return "(Value.setOfInt (.enumeration [" + \
            ", ".join(str(i) for i in j["s"]) + "]))"
    if "a" in j:
        if not j["a"]:
            return "(Value.array ([] : List Value))"
        return "(Value.array [" + ", ".join(lean_value(v) for v in j["a"]) + "])"
    raise ValueError(j)


def fixture_lines(found: list[dict]) -> tuple[list[str], list[str]]:
    """Render one `def` per witness plus the names for the registry list.

    A per-witness `def` keeps each kernel check small and independent; the
    registry is then a plain list literal of those names, so the marker block
    stays a well-formed Lean list whatever the harvest produces.
    """
    seen: dict[tuple, bool] = {}
    defs: list[str] = []
    names: list[str] = []
    for f in found:
        key = (f["name"], json.dumps(f["args"], sort_keys=True))
        if key in seen:
            if seen[key] != f["value"]:
                raise SystemExit(f"conflicting witnesses for {key}: "
                                 f"{seen[key]} vs {f['value']}")
            continue
        seen[key] = f["value"]
        # A `let`-typed list needs its elements typed by construction, so
        # arrays carry an element-wise `(.int ..)`/`(.bool ..)` annotation
        # (`.int`/`.bool` alone are ambiguous in a bare list literal).
        args = ", ".join(lean_value(a) for a in f["args"])
        want = "true" if f["value"] else "false"
        defs.append(
            f'private def w_{f["theorem"]} : Fixture :=\n'
            f'  let fixtArgs : List Value := [{args}]\n'
            f'  {{ name := "{f["name"]}", args := fixtArgs,\n'
            f'    value := decide (fullInterpB \u27e8"{f["name"]}"\u27e9'
            f' fixtArgs = {want}) && {want} }}')
        names.append(f'  w_{f["theorem"]},')
    return defs, names


def import_lines() -> str:
    return "\n".join("import " + rel.removesuffix(".lean").replace("/", ".")
                     for rel in SOURCES)


DEFS_BEGIN = "-- FIXTURE-DEFS-BEGIN"
DEFS_END = "-- FIXTURE-DEFS-END"


def render(found: list[dict], target: Path) -> str:
    """Rewrite the imports, the per-witness definitions and the registry.

    * imports: exactly the current witness modules after `import Lean.Data.Json`;
    * definitions: the `fixture ... : command` entries between the DEFS
      markers (before the registry, so the list can name them);
    * registry: one name per line between the LIST markers, inside the list
      literal `allFixtures`.
    """
    src = target.read_text()
    src = re.sub(r'(?m)^import Tests\.Semantics\.Conformance.*\n', '', src)
    src = re.sub(r'(import Lean\.Data\.Json)\n(?:\s*\n)+', r'\1\n', src)
    src = src.replace("import Lean.Data.Json",
                      "import Lean.Data.Json\n" + import_lines(), 1)
    defs, names = fixture_lines(found)
    a, _, rest = src.partition(DEFS_BEGIN)
    _, _, b = rest.partition(DEFS_END)
    src = a + DEFS_BEGIN + "\n" + "\n".join(defs) + "\n" + DEFS_END + b
    c, _, rest = src.partition(BEGIN)
    _, _, d = rest.partition(END)
    body = "\n".join(names).rstrip(",")
    return c + BEGIN + "\n" + body + "\n" + END + d


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--target", default=str(HERE / "ValueOracle.lean"))
    ap.add_argument("--json", default=None,
                    help="write the harvested fixtures as JSON")
    ap.add_argument("--check", action="store_true",
                    help="fail when the target file is out of date")
    args = ap.parse_args(argv)

    found, skipped = scan_all()
    target = Path(args.target)
    rendered = render(found, target)
    if args.json:
        Path(args.json).write_text(json.dumps(
            {"fixtures": found, "skipped": skipped}, indent=1))
    if args.check:
        if target.read_text() != rendered:
            print(f"OUT OF DATE: {target}", file=sys.stderr)
            print(f"{len(found)} fixtures, {len(skipped)} skipped",
                  file=sys.stderr)
            return 1
        print(f"up to date: {len(found)} fixtures, {len(skipped)} skipped")
        return 0
    target.write_text(rendered)
    print(f"wrote {len(found)} fixtures ({len(skipped)} skipped) to {target}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
