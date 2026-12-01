#!/usr/bin/env python3
"""Regression checks for the correlated differential inputs and typed posting."""
import importlib.util
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HARNESS = ROOT / "Tests/Upstream/Predicates/differential.py"

spec = importlib.util.spec_from_file_location("differential_structured", HARNESS)
h = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = h
spec.loader.exec_module(h)
SHAPES = h.load_shapes()


class StructuredTests(unittest.TestCase):
    def test_all_historical_gaps_have_typed_instances(self):
        names = ("fzn_arg_val_bool fzn_bin_packing fzn_bin_packing_capa "
                 "fzn_bin_packing_load fzn_connected fzn_cost_mdd fzn_dag "
                 "fzn_dconnected fzn_dsteiner fzn_dwst fzn_if_then_else_set "
                 "fzn_mdd fzn_mdd_nondet fzn_steiner fzn_wst").split()
        for name in names:
            with self.subTest(name=name):
                instances = h.structured_instances(name, SHAPES[name])
                self.assertTrue(instances)
                for args in instances:
                    self.assertEqual(len(args), len(SHAPES[name].args))
                    for arg, kind in zip(args, SHAPES[name].args):
                        self.assertEqual(arg.kind, {"ints": "array", "bools": "array",
                                                   "sets": "setarray"}.get(kind, kind))

    def test_only_documented_skips_are_exclusions(self):
        upstream = {"a": "nofile", "b": "decomposition"}
        self.assertTrue(h.documented_exclusion("a", {"skipped": ["upstream: nofile"]}, upstream))
        self.assertFalse(h.documented_exclusion("a", {"skipped": ["wall-clock budget exhausted"]}, upstream))
        self.assertFalse(h.documented_exclusion("b", {"skipped": ["upstream: nofile"]}, upstream))

    def test_empty_boolean_array_has_boolean_element_type(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = h.mzn_model("fzn_arg_val_bool", h.structured_instances("fzn_arg_val_bool", SHAPES["fzn_arg_val_bool"])[-1], Path(tmp))
            self.assertIn("array [int] of bool: a0 = [];", path.read_text())


if __name__ == "__main__":
    unittest.main()
