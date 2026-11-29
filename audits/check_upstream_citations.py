#!/usr/bin/env python3
"""Verify the `Source:` citations in the upstream reference semantics.

`LeanFzn/Specification/Upstream/Upstream.lean` documents every relation with a
docstring of the form

    /-- `int_lin_le(as, xs, y)`: ... Source: line 43. -/
    /-- `bool_clause(xs, ys)`: ... Source: lines 80-84. -/
    /-- `all_different(xs)`: ... Source: `all_different.mzn` lines 20-25 ... -/

Each citation names a file (default `flatzinc_builtins.mzn`) and either a single
line (`line N`) or an inclusive range (`lines N-M`).  The cited file is resolved
under the pinned MiniZinc bundle, and the cited span must mention the name the
citation is about.  A span that does not mention the name is an error, so a
stale line number (or a wrongly named file) fails the check instead of silently
drifting.

The name a citation is checked against is chosen in this order:

1. the docstring opens with a backticked FlatZinc predicate -- a lower-case
   identifier containing an underscore (`int_eq`, `array_var_int_element`,
   `all_different`, ...);
2. otherwise the docstring is attached to a definition whose name appears in
   `PREDICATE_FOR_DEF`, which maps a Lean definition to the upstream predicate
   it transcribes (`ArrayIntElementAt` -> `array_int_element`, ...);
3. otherwise the citation is a prose / cross-reference pointer (for example
   `mod_t` in `stdlib_internal.mzn`).  It is still resolved and range-checked
   and reported as `prose`; the span is not required to contain a predicate
   name because there is no single predicate to match.

The bundle is mandatory: if it is missing this script exits non-zero rather
than skipping, so a green run always means the citations were actually checked
against the pinned sources.

Usage:
    python3 audits/check_upstream_citations.py [--root REPO] [-v]
    python3 audits/check_upstream_citations.py --self-test

`--root` selects the repository root (default: the directory two levels above
this script, i.e. the repo that contains `audits/`).

`--self-test` runs the checker on synthetic trees in a temporary directory
and requires it to accept a correct citation and to reject a wrong line, a
citation to a file missing from the pinned bundle, and a missing bundle (the
last is a fail-closed error, never a skip).
"""
from __future__ import annotations

import argparse
import io
import re
import sys
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from tempfile import TemporaryDirectory

SCRIPT_DIR = Path(__file__).resolve().parent
DEFAULT_ROOT = SCRIPT_DIR.parent

MODULE_REL = Path("LeanFzn/Specification/Upstream/Upstream.lean")
BUNDLE_REL = Path("tmp/oracles/minizinc/share/minizinc/std")
BUNDLE_FALLBACK_REL = Path("tmp/oracles/minizinc/share/minizinc")
DEFAULT_SOURCE = "flatzinc_builtins.mzn"

# `Source: `flatzinc_builtins.mzn` line 26.` or `Source: line 43.` or
# `Source: `x.mzn` lines 9-16 ...` or `Source: lines 80-84.`.
CITATION_RE = re.compile(
    r"Source:\s*(?:`(?P<file>[^`]+)`\s+)?(?:lines?\s+)(?P<start>\d+)"
    r"(?:\s*-\s*(?P<end>\d+))?"
)
# A leading backticked identifier, e.g. the `int_eq` in "/-- `int_eq(x, y)`: ...".
LEADING_NAME_RE = re.compile(
    r"\A/?-+\s*`(?P<name>[a-z][a-z0-9_]*)(?:\([^`)]*\))?`"
)
# Any backticked identifier, used to find the definition a docstring precedes.
ANY_NAME_RE = re.compile(r"`(?P<name>[a-z][a-z0-9_]*)`")
# `def Foo` / `theorem Foo` / `abbrev Foo` / `inductive Foo` right after a
# docstring, so the docstring can be tied to the definition it documents.
DEF_AFTER_RE = re.compile(
    r"\A\s*(?:@\[[^\]]*\]\s*)?"
    r"(?:private\s+|protected\s+|noncomputable\s+|@\[[^\]]*\]\s*)*"
    r"(?:def|theorem|lemma|abbrev|inductive|structure)\s+(?P<def>[A-Za-z_][\w.']*)"
)

# Lean definition -> upstream predicate(s) whose text the citation should hit.
# Only needed where the docstring's leading backticked token is not itself the
# predicate name (the element relation covers two predicates, or the relation is
# about a helper such as `mod_t`).
PREDICATE_FOR_DEF = {
    "ArrayIntElementAt": ["array_int_element", "array_var_int_element"],
    "ArrayBoolElementAt": ["array_var_bool_element", "element_bool"],
}


def docstrings(source: str):
    """Yield `(line_no, text, following_text)` for every `/-- ... -/` docstring.

    `line_no` is the 1-based line on which the docstring starts.  `following_text`
    is the source after the docstring, used to recover the definition it
    documents.  Nested `/- -/` comments are honoured.
    """
    i = 0
    n = len(source)
    line = 1
    while i < n:
        if source.startswith("/--", i):
            start_line = line
            j = i + 3
            depth = 1
            while j < n and depth:
                if source.startswith("/-", j):
                    depth += 1
                    j += 2
                elif source.startswith("-/", j):
                    depth -= 1
                    j += 2
                else:
                    if source[j] == "\n":
                        line += 1
                    j += 1
            yield start_line, source[i:j], source[j:j + 400]
            i = j
        else:
            if source[i] == "\n":
                line += 1
            i += 1


def find_bundle(root: Path):
    std = root / BUNDLE_REL
    if std.is_dir():
        return std
    fallback = root / BUNDLE_FALLBACK_REL
    if fallback.is_dir():
        return fallback
    return None


def resolve_file(bundle: Path, name: str):
    """Resolve `name` under the bundle, refusing paths that escape it."""
    candidate = (bundle / name).resolve()
    try:
        candidate.relative_to(bundle.resolve())
    except ValueError:
        return None
    return candidate if candidate.is_file() else None


def read_lines(path: Path):
    return path.read_text(encoding="utf-8", errors="replace").splitlines()


def citation_targets(docstring: str, following: str):
    """Return `(names, kind)` for a docstring.

    `names` are the identifiers the cited span should mention (empty for prose
    citations); `kind` is one of `predicate`, `mapped`, `prose`.
    """
    lead = LEADING_NAME_RE.match(docstring)
    if lead and "_" in lead.group("name"):
        return [lead.group("name")], "predicate"
    m = DEF_AFTER_RE.match(following)
    if m:
        names = PREDICATE_FOR_DEF.get(m.group("def"))
        if names:
            return names, "mapped"
        if "_" in m.group("def"):
            return [m.group("def")], "dict"
    # A predicate named anywhere as `int_lin_le(as, xs, y)` (with args).
    for cand in ANY_NAME_RE.finditer(docstring):
        name = cand.group("name")
        if "_" in name and docstring[cand.end():cand.end() + 1] == "(":
            return [name], "predicate"
    return [], "prose"


def check(root: Path, verbose: bool):
    module = root / MODULE_REL
    if not module.is_file():
        print(f"error: missing module {module}", file=sys.stderr)
        return 1

    bundle = find_bundle(root)
    if bundle is None:
        print(
            "error: oracle bundle not found "
            f"(looked for {root / BUNDLE_REL} and {root / BUNDLE_FALLBACK_REL}); "
            "run `bash audits/install_oracles.sh`",
            file=sys.stderr,
        )
        return 1

    source = module.read_text(encoding="utf-8")
    lines_cache: dict[Path, list[str]] = {}
    checked = 0
    prose = 0
    failures: list[str] = []

    for start_line, text, following in docstrings(source):
        citations = list(CITATION_RE.finditer(text))
        if not citations:
            continue
        names, kind = citation_targets(text, following)
        if not names and kind != "prose":
            failures.append(
                f"{MODULE_REL}:{start_line}: citation without a definable noun"
            )
            continue

        for cit in citations:
            file_name = cit.group("file") or DEFAULT_SOURCE
            start = int(cit.group("start"))
            end = int(cit.group("end") or start)
            path = resolve_file(bundle, file_name)
            if path is None:
                failures.append(
                    f"{MODULE_REL}:{start_line}: source file `{file_name}` "
                    "not found in the oracle bundle"
                )
                continue
            if path not in lines_cache:
                lines_cache[path] = read_lines(path)
            src_lines = lines_cache[path]
            if start < 1 or end > len(src_lines) or start > end:
                failures.append(
                    f"{MODULE_REL}:{start_line}: {file_name} lines "
                    f"{start}-{end} out of range (file has {len(src_lines)} "
                    "lines)"
                )
                continue
            span = src_lines[start - 1:end]
            checked += 1
            if not names:
                prose += 1
                if verbose:
                    print(f"ok prose: {file_name}:{start}-{end}")
                continue
            if not any(name in line for name in names for line in span):
                body = ", ".join(str(start + k) for k in range(end - start + 1))
                failures.append(
                    f"{MODULE_REL}:{start_line}: {file_name}:{start}-{end} "
                    f"does not mention any of {names} (checked lines {body})"
                )
            elif verbose:
                print(f"ok {kind} {names}: {file_name}:{start}-{end}")

    if failures:
        for f in failures:
            print(f"FAIL {f}", file=sys.stderr)
        print(
            f"{len(failures)} of {checked + len(failures)} citations failed "
            f"(bundle {bundle})",
            file=sys.stderr,
        )
        return 1

    print(
        f"upstream-citations: {checked} citations verified against {bundle} "
        f"({prose} prose/cross-reference, {checked - prose} predicate)"
    )
    return 0


def self_test() -> int:
    """Require the checker to accept good input and reject bad input.

    Each scenario builds a synthetic repository (module plus, where noted, a
    synthetic pinned bundle) in a temporary directory and runs `check` on it,
    capturing the checker's own output so a passing self-test prints one line
    per scenario:

    * a correct citation passes;
    * a citation whose span does not mention the predicate (a wrong line)
      fails;
    * a citation to a file missing from the bundle fails;
    * a missing bundle fails closed (it is never a skip).
    """
    correct_module = (
        "/-- `int_le(x, y)`: synthetic.  Source: line 2. -/\n"
        "def synthetic_a : Nat := 1\n"
    )
    wrong_line_module = (
        "/-- `int_lt(x, y)`: synthetic.  Source: line 2. -/\n"
        "def synthetic_b : Nat := 2\n"
    )
    missing_file_module = (
        "/-- `foo_bar(x)`: synthetic.  Source: `not_a_file.mzn` line 1. -/\n"
        "def synthetic_c : Nat := 3\n"
    )
    bundle_text = (
        "% synthetic bundle for the self-test\n"
        "predicate int_le(var int: x, var int: y);\n"
        "predicate int_lt(var int: x, var int: y);\n"
    )

    def scenario(name: str, module: str, with_bundle: bool, expected: int) -> bool:
        with TemporaryDirectory() as td:
            root = Path(td)
            module_path = root / MODULE_REL
            module_path.parent.mkdir(parents=True)
            module_path.write_text(module, encoding="utf-8")
            if with_bundle:
                bundle_dir = root / BUNDLE_REL
                bundle_dir.mkdir(parents=True)
                (bundle_dir / DEFAULT_SOURCE).write_text(bundle_text, encoding="utf-8")
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                rc = check(root, False)
        if rc == expected:
            print(f"ok {name}")
            return True
        print(
            f"FAIL {name}: expected exit {expected}, got {rc}; "
            f"stdout {out.getvalue()!r}; stderr {err.getvalue()!r}",
            file=sys.stderr,
        )
        return False

    results = [
        scenario("correct citation passes", correct_module, True, 0),
        scenario("wrong line fails", wrong_line_module, True, 1),
        scenario("missing pinned file fails", missing_file_module, True, 1),
        scenario("missing bundle fails closed", correct_module, False, 1),
    ]
    if all(results):
        print("upstream-citations self-test: PASS (4 scenarios)")
        return 0
    print("upstream-citations self-test: FAIL", file=sys.stderr)
    return 1


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--root",
        type=Path,
        default=DEFAULT_ROOT,
        help="repository root (default: two levels above this script)",
    )
    parser.add_argument("-v", "--verbose", action="store_true")
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="run the checker on synthetic trees and require it to reject a "
        "wrong line, a missing pinned file and a missing bundle",
    )
    args = parser.parse_args(argv)
    if args.self_test:
        return self_test()
    return check(args.root.resolve(), args.verbose)


if __name__ == "__main__":
    sys.exit(main())
