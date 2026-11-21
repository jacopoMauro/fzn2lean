#!/usr/bin/env python3
"""Unit tests for the differential-harness exit policy.

The policy decides whether a run counts as a pass; the prototype shipped with
a policy that returned 0 for a missing oracle, an empty run and a MiniZinc
error.  These tests pin the corrected contract so it cannot regress silently,
and they also run the harness's own `--self-test`.
"""

import importlib.util
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HARNESS = ROOT / "Tests/Upstream/Predicates/differential.py"
POLICY = ROOT / "Tests/Upstream/Predicates/differential_policy.py"


def load_policy():
    spec = importlib.util.spec_from_file_location("differential_policy", POLICY)
    module = importlib.util.module_from_spec(spec)
    assert spec.loader is not None
    spec.loader.exec_module(module)
    return module


class DifferentialPolicyTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.decide = staticmethod(load_policy().decide)

    def test_all_agreeing_run_passes(self):
        status, reasons = self.decide({"compared": 7, "agree": 7})
        self.assertEqual(status, 0)
        self.assertEqual(reasons, [])

    def test_empty_run_fails(self):
        status, reasons = self.decide({"compared": 0})
        self.assertEqual(status, 1)
        self.assertIn("no instance was compared", reasons[0])

    def test_disagreement_fails(self):
        status, reasons = self.decide({"compared": 3, "disagree": 1})
        self.assertEqual(status, 1)
        self.assertTrue(any("disagreement" in r for r in reasons))

    def test_oracle_error_fails(self):
        status, reasons = self.decide({"compared": 3, "oracle_error": 2})
        self.assertEqual(status, 1)
        self.assertTrue(any("oracle error" in r for r in reasons))

    def test_lean_unsupported_fails(self):
        status, reasons = self.decide({"compared": 3, "lean_unsupported": 1})
        self.assertEqual(status, 1)
        self.assertTrue(any("no Lean answer" in r for r in reasons))

    def test_finding_fails_without_opt_in(self):
        status, reasons = self.decide({"compared": 3, "findings": 1})
        self.assertEqual(status, 1)
        self.assertTrue(any("documented finding" in r for r in reasons))

    def test_finding_passes_with_opt_in(self):
        status, reasons = self.decide({"compared": 3, "findings": 1},
                                      allow_documented=True)
        self.assertEqual(status, 0)
        self.assertEqual(reasons, [])

    def test_several_reasons_are_all_reported(self):
        status, reasons = self.decide({"compared": 4, "disagree": 1,
                                       "oracle_error": 1})
        self.assertEqual(status, 1)
        self.assertGreaterEqual(len(reasons), 2)


class HarnessSelfTest(unittest.TestCase):
    def test_self_test_passes(self):
        result = subprocess.run([sys.executable, str(HARNESS), "--self-test"],
                                capture_output=True, text=True, cwd=str(ROOT))
        self.assertEqual(result.returncode, 0,
                         msg=result.stdout + result.stderr)
        self.assertIn("SELF-TEST OK", result.stdout)
        self.assertNotIn("SELF-TEST FAILED", result.stdout)

    def test_missing_oracle_is_a_failure_not_a_skip(self):
        """A missing oracle must fail before the run starts.

        The message names the absent tool and the exit status is 1, even
        without `--quick`; the prototype printed `SKIP` and returned 0.
        """
        result = subprocess.run(
            [sys.executable, str(HARNESS), "--predicate", "int_eq",
             "--out", str(ROOT / "tmp/w5/policy-probe")],
            capture_output=True, text=True, cwd=str(ROOT))
        if (ROOT / ".lake/build/bin/tests_upstream_values").is_file():
            self.skipTest("value oracle is built; the failure path is covered "
                          "by the harness self-test on a missing tool")
        self.assertEqual(result.returncode, 1, msg=result.stdout + result.stderr)
        self.assertIn("missing tool", result.stderr)


if __name__ == "__main__":
    unittest.main()
