#!/usr/bin/env python3
"""Unit tests for the differential-harness exit policy.

The policy decides whether a run counts as a pass; the prototype shipped with
a policy that returned 0 for a missing oracle, an empty run and a MiniZinc
error.  These tests pin the corrected contract so it cannot regress silently,
and they also run the harness's own `--self-test`.
"""

import importlib.util
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HARNESS = ROOT / "Tests/Upstream/Predicates/differential.py"
POLICY = ROOT / "Tests/Upstream/Predicates/differential_policy.py"
PREDICATES = ROOT / "Tests/Upstream/Predicates"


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

    def test_readme_self_test_count_matches_the_real_count(self):
        """The README's self-test case count must equal the real one.

        The README said 36 while the self-test already ran more checks; the
        number now has a test that fails whenever the two drift apart, so a
        stale count cannot survive a review round.
        """
        result = subprocess.run([sys.executable, str(HARNESS), "--self-test"],
                                capture_output=True, text=True, cwd=str(ROOT))
        self.assertEqual(result.returncode, 0,
                         msg=result.stdout + result.stderr)
        self.assertIn("SELF-TEST OK", result.stdout)
        real = result.stdout.count("SELF-TEST OK:")
        readme = (ROOT / "Tests/Upstream/README.md").read_text(encoding="utf-8")
        m = re.search(r"`--self-test` exercises those paths \((\d+) cases\)",
                      readme)
        self.assertIsNotNone(
            m, msg="Tests/Upstream/README.md must state the self-test count")
        self.assertEqual(
            int(m.group(1)), real,
            msg="update Tests/Upstream/README.md: the self-test runs "
                f"{real} checks, the README says {m.group(1)}")


class DocumentedClassTests(unittest.TestCase):
    """The narrowed classes: inside is a finding, outside is a disagreement.

    `fzn_cumulative` used to have class `"any"`, so every disagreement on it was
    filed as documented and `--allow-documented` let the gate pass.  These tests
    pin the replacement: an instance *outside* every recorded class is a
    disagreement that fails the run even with `--allow-documented`, one *inside*
    is a finding, and an unknown class is a harness error.
    """

    @classmethod
    def setUpClass(cls):
        spec = importlib.util.spec_from_file_location("differential", HARNESS)
        cls.harness = importlib.util.module_from_spec(spec)
        assert spec.loader is not None
        sys.modules["differential"] = cls.harness
        spec.loader.exec_module(cls.harness)
        cls.decide = staticmethod(load_policy().decide)
        Val = cls.harness.Val
        # start = [1], duration = [1, 1]: LeanFzn rejects the unequal lengths,
        # upstream never reads the trailing `duration` entry.
        cls.inside = [Val("array", (Val("int", 1),)),
                      Val("array", (Val("int", 1), Val("int", 1))),
                      Val("array", (Val("int", 1),)), Val("int", 0)]
        # Equal lengths, nonnegative values, nonempty task set: outside.
        cls.outside = [Val("array", (Val("int", 0),)),
                       Val("array", (Val("int", 1),)),
                       Val("array", (Val("int", 1),)), Val("int", 1)]
        cls.known = {"fzn_cumulative": {"class": ["unequal array lengths"]}}

    def compare(self, args, minizinc_out):
        harness = self.harness
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp) / "work"
            work.mkdir()
            script = Path(tmp) / "minizinc"
            script.write_text(f"#!/bin/sh\necho '{minizinc_out}'\nexit 0\n",
                              encoding="utf-8")
            script.chmod(0o755)
            saved = harness.MINIZINC
            harness.MINIZINC = script
            try:
                tally = harness.Tally()
                harness.compare("fzn_cumulative", args, harness.FakeOracle(True),
                                work, 5, tally, None, self.known)
            finally:
                harness.MINIZINC = saved
        return tally

    def test_inside_class_is_a_finding(self):
        tally = self.compare(self.inside, "=====UNSATISFIABLE=====")
        self.assertEqual(len(tally.findings), 1)
        self.assertEqual(tally.disagree, [])
        self.assertIn("unequal array lengths", tally.findings[0]["class"])

    def test_outside_class_is_a_disagreement(self):
        tally = self.compare(self.outside, "=====UNSATISFIABLE=====")
        self.assertEqual(len(tally.disagree), 1)
        self.assertEqual(tally.findings, [])

    def test_outside_class_fails_with_allow_documented(self):
        status, reasons = self.decide({"compared": 1, "disagree": 1},
                                      allow_documented=True)
        self.assertEqual(status, 1)
        self.assertTrue(any("disagreement" in r for r in reasons))

    def test_agreement_inside_a_class_is_still_reported(self):
        tally = self.compare(self.inside, "----------")
        self.assertEqual(len(tally.findings), 1)
        self.assertEqual(tally.agree, 0)

    def test_unknown_class_is_a_harness_error(self):
        for bad in ("any", "no such class", ["unequal array lengths", "any"]):
            self.assertTrue(
                self.harness.check_findings({"fzn_cumulative": {"class": bad}}),
                msg=bad)

    def test_unknown_class_exits_non_zero(self):
        table = PREDICATES / "documented_findings.json"
        shipped = table.read_text(encoding="utf-8")
        try:
            table.write_text(json.dumps(
                {"_doc": ["probe"], "fzn_cumulative": {"class": "any"}}),
                encoding="utf-8")
            with open(os.devnull, "w", encoding="utf-8") as null:
                saved, sys.stderr = sys.stderr, null
                try:
                    status = self.harness.main(
                        ["--predicate", "fzn_cumulative", "--out",
                         str(ROOT / "tmp/w5/policy-probe")])
                finally:
                    sys.stderr = saved
        finally:
            table.write_text(shipped, encoding="utf-8")
        self.assertNotEqual(status, 0)

    def test_shipped_findings_are_decidable(self):
        table = json.loads((PREDICATES / "documented_findings.json").read_text())
        known = {k: v for k, v in table.items() if not k.startswith("_")}
        self.assertEqual(self.harness.check_findings(known), [])
        for entry in known.values():
            listed = entry["class"]
            listed = [listed] if isinstance(listed, str) else listed
            self.assertNotIn("any", listed)


class SolverRewriteTests(unittest.TestCase):
    """A pinned-solver rewrite is a harness limitation, not a Lean finding.

    MiniZinc prefers `<share>/<solver>/<name>.mzn` over `std/<name>.mzn`.  The
    pinned Gecode build ships `gecode/fzn_sum_set.mzn`, whose
    `gecode_set_weights(csi, cs, x, y)` sums `cs` over the *indices* in `x`,
    while the documented `std/fzn_sum_set.mzn` sums over the *values* set.  A
    ground model with a plain set literal (the R2 witness `{-1,0,1,2}`, total
    3) therefore answers UNSATISFIABLE under Gecode while LeanFzn and the
    documented formula both say true.  The harness must confirm such a
    would-be disagreement against the documented formula before reporting it;
    it is an `upstream_shape` skip with that reason, never a disagreement or a
    finding.
    """

    @classmethod
    def setUpClass(cls):
        spec = importlib.util.spec_from_file_location("differential", HARNESS)
        cls.harness = importlib.util.module_from_spec(spec)
        assert spec.loader is not None
        sys.modules["differential"] = cls.harness
        spec.loader.exec_module(cls.harness)

    def test_gecode_rewrites_fzn_sum_set(self):
        reasons = self.harness.solver_overrides("fzn_sum_set")
        self.assertTrue(reasons)
        self.assertTrue(any("std/fzn_sum_set.mzn" in r for r in reasons))

    def test_a_name_without_a_solver_file_is_not_a_rewrite(self):
        self.assertEqual(self.harness.solver_overrides("fzn_all_different_int"),
                         [])

    def test_a_copy_of_the_std_body_is_not_a_rewrite(self):
        with tempfile.TemporaryDirectory() as tmp:
            solver_dir = Path(tmp)
            std = (PREDICATES.parents[2] / "tmp/oracles/minizinc/share/minizinc"
                   / "std")
            if not (std / "fzn_sum_set.mzn").is_file():
                self.skipTest("pinned std library is absent")
            body = (std / "fzn_sum_set.mzn").read_text(encoding="utf-8")
            (solver_dir / "fzn_sum_set.mzn").write_text(body, encoding="utf-8")
            self.assertEqual(
                self.harness.solver_overrides("fzn_sum_set", solver_dir), [])

    def test_confirmation_skips_a_rewrite_disagreement(self):
        """Fake MiniZinc: UNSAT under the pinned solver, SAT under the doc one."""
        script = ("#!/bin/sh\n"
                  "case \"$2\" in\n"
                  "  org.chuffed.chuffed) echo '----------' ;;\n"
                  "  *) echo '=====UNSATISFIABLE=====' ;;\n"
                  "esac\nexit 0\n")
        tally = self._compare(script, confirmed={"fzn_sum_set"})
        self.assertEqual(len(tally.upstream_shape), 1)
        self.assertEqual(tally.disagree, [])
        self.assertEqual(tally.findings, [])
        detail = tally.upstream_shape[0]["detail"]
        self.assertIn("org.gecode.gecode rewrite", detail)
        self.assertIn("org.chuffed.chuffed agrees with Lean", detail)

    def test_confirmation_keeps_a_real_disagreement(self):
        script = ("#!/bin/sh\necho '=====UNSATISFIABLE====='\nexit 0\n")
        tally = self._compare(script, confirmed={"fzn_sum_set"})
        self.assertEqual(len(tally.disagree), 1)
        self.assertEqual(tally.upstream_shape, [])

    def test_no_confirmation_without_a_rewrite(self):
        script = ("#!/bin/sh\n"
                  "case \"$2\" in\n"
                  "  org.chuffed.chuffed) echo '----------' ;;\n"
                  "  *) echo '=====UNSATISFIABLE=====' ;;\n"
                  "esac\nexit 0\n")
        tally = self._compare(script, confirmed=set())
        self.assertEqual(len(tally.disagree), 1)

    def _compare(self, script_text, confirmed):
        harness = self.harness
        Val = harness.Val
        args = [Val("array", (Val("int", 1), Val("int", 2), Val("int", 3))),
                Val("array", (Val("int", 1), Val("int", 2), Val("int", 3))),
                Val("set", (-1, 0, 1, 2)), Val("int", 3)]
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp) / "work"
            work.mkdir()
            script = Path(tmp) / "minizinc"
            script.write_text(script_text, encoding="utf-8")
            script.chmod(0o755)
            saved = harness.MINIZINC
            harness.MINIZINC = script
            try:
                tally = harness.Tally()
                harness.compare("fzn_sum_set", args, harness.FakeOracle(True),
                                work, 5, tally, {"fzn_sum_set": "decomposition"},
                                {}, confirmed)
            finally:
                harness.MINIZINC = saved
        return tally


if __name__ == "__main__":
    unittest.main()
