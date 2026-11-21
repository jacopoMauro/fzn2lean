#!/usr/bin/env python3
"""Tests for the differential harness's fixture extractor.

`extract_fixtures.py` is the only parser that turns the kernel-checked
conformance witnesses under `Tests/Semantics/` into the `fixture` block
`ValueOracle.lean` re-proves.  If it drifts, the oracle silently answers from a
stale block, so `--check` must fail whenever the block is out of date and the
harness must keep its documented coverage numbers.
"""

import json
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PREDICATES = ROOT / "Tests/Upstream/Predicates"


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
        known = {"cover longer than upper_bound",
                 "cover or xs longer than the bound arrays",
                 "short cover", "any"}
        for name, entry in findings.items():
            if name.startswith("_"):
                continue
            self.assertIn(entry["class"], known, msg=name)
            self.assertTrue(entry.get("why"), msg=name)
            self.assertIn("lean", entry)
            self.assertIn("minizinc", entry)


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
