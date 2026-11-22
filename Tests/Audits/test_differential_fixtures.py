#!/usr/bin/env python3
"""Tests for the differential harness's fixture extractor.

`extract_fixtures.py` is the only parser that turns the kernel-checked
conformance witnesses under `Tests/Semantics/` into the `fixture` block
`ValueOracle.lean` re-proves.  If it drifts, the oracle silently answers from a
stale block, so `--check` must fail whenever the block is out of date and the
harness must keep its documented coverage numbers.
"""

import importlib.util
import json
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PREDICATES = ROOT / "Tests/Upstream/Predicates"


def load_classes():
    """The harness's decidable-class module, imported without side effects."""
    spec = importlib.util.spec_from_file_location(
        "documented_findings", PREDICATES / "documented_findings.py")
    module = importlib.util.module_from_spec(spec)
    assert spec.loader is not None
    spec.loader.exec_module(module)
    return module


class _Arg:
    """The subset of the harness's `Val` dialect a JSON witness needs."""

    def __init__(self, kind, value):
        self.kind, self.value = kind, value


def val_of(kind: str, value):
    if kind in ("ints", "bools"):
        inner = "int" if kind == "ints" else "bool"
        return _Arg("array", [_Arg(inner, v) for v in value])
    if kind == "set":
        return _Arg("set", value)
    if kind == "int":
        return _Arg("int", value)
    if kind == "bool":
        return _Arg("bool", value)
    raise ValueError(kind)


class ExtractorTests(unittest.TestCase):
    def test_check_mode_reports_up_to_date(self):
        result = subprocess.run(
            [sys.executable, str(PREDICATES / "extract_fixtures.py"), "--check"],
            capture_output=True, text=True, cwd=str(ROOT))
        self.assertEqual(result.returncode, 0,
                         msg=result.stdout + result.stderr)
        self.assertIn("up to date", result.stdout + result.stderr)

    def test_every_upstream_row_names_a_known_name(self):
        """The postability table must not contain a name outside the shapes."""
        shapes = json.loads((PREDICATES / "predicate_shapes.json").read_text())
        upstream = json.loads((PREDICATES / "predicate_upstream.json").read_text())
        self.assertEqual(sorted(shapes), sorted(upstream))
        allowed = {"decomposition", "nofile", "rejected"}
        for name, how in upstream.items():
            self.assertIn(how, allowed, msg=f"{name}: {how}")

    def test_findings_name_a_class_the_harness_knows(self):
        findings = json.loads((PREDICATES / "documented_findings.json").read_text())
        classes = load_classes()
        for name, entry in findings.items():
            if name.startswith("_"):
                continue
            listed = entry["class"]
            listed = [listed] if isinstance(listed, str) else listed
            only = entry.get("class_only")
            only = [only] if isinstance(only, str) else list(only or [])
            # A finding names at least one decidable class, witnessed or
            # class-only (the latter is a shape exclusion with no separating
            # instance, recorded in `class_only`).
            self.assertTrue(listed or only, msg=name)
            self.assertTrue(classes.known_classes(name), msg=name)
            for one in listed + only:
                # No "any": every class is a decidable predicate, and a name
                # the class module does not know cannot have a finding.
                self.assertNotEqual(one, "any", msg=name)
                self.assertIn(one, classes.known_classes(name), msg=name)
            self.assertTrue(entry.get("why"), msg=name)
            self.assertIn("lean", entry)
            self.assertIn("minizinc", entry)

    def test_class_module_decides_the_recorded_witnesses(self):
        """A recorded witness object falls in one of its name's classes.

        `fzn_global_cardinality_low_up_closed` carries a `witness` (short
        cover); the other classes are exercised by the harness run itself.
        """
        findings = json.loads((PREDICATES / "documented_findings.json").read_text())
        classes = load_classes()
        checked = 0
        for name, entry in findings.items():
            if name.startswith("_") or entry.get("witness") is None:
                continue
            declared = entry["class"]
            declared = [declared] if isinstance(declared, str) else declared
            only = entry.get("class_only")
            declared += [only] if isinstance(only, str) else list(only or [])
            witness = entry["witness"]
            order = entry["args_order"]
            args = [val_of(kind, witness[key]) for kind, key
                    in zip(classes.SHAPE[name], order)]
            hit = classes.classify(name, args)
            if hit is None:
                # A class-only-only entry (no class has a separating witness)
                # records a boundary pin instead: every class is decided by the
                # predicates, and the witness sits inside a *class-only* class.
                only = entry.get("class_only")
                only = [only] if isinstance(only, str) else list(only or [])
                plain = classes.args_of(name, args)
                inside = [cls for cls, pred
                          in classes._class_only_preds(name).items()
                          if pred(plain)]
                self.assertTrue(inside, msg=name)
                self.assertTrue(set(inside) <= set(only), msg=name)
                checked += 1
                continue
            listed, _rewrite, rewritten = hit
            self.assertTrue(set(listed) <= set(declared), msg=name)
            self.assertEqual(len(rewritten), len(args), msg=name)
            checked += 1
        self.assertGreater(checked, 0)


class HarnessImportsTests(unittest.TestCase):
    def test_module_imports_without_side_effects(self):
        result = subprocess.run(
            [sys.executable, "-c",
             "import sys; sys.path.insert(0, %r); import differential_policy; "
             "print(differential_policy.decide({'compared': 1}))"
             % str(PREDICATES)],
            capture_output=True, text=True, cwd=str(ROOT))
        self.assertEqual(result.returncode, 0,
                         msg=result.stdout + result.stderr)
        self.assertIn("(0, [])", result.stdout)


if __name__ == "__main__":
    unittest.main()
