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

# The 15 names whose decompositions take `var` arrays or a 2-D matrix.  They
# were `rejected` before C2 because independent random scalars never form the
# correlated shape; the structured families are now the coverage baseline.
C2_NAMES = (
    "fzn_regular fzn_regular_nfa fzn_cost_regular fzn_table_int "
    "fzn_global_cardinality fzn_lex2 fzn_strict_lex2 "
    "fzn_lex_chain_less_int fzn_lex_chain_lesseq_int "
    "fzn_lex_chain_lesseq_orbitope fzn_diffn_k fzn_diffn_nonstrict_k "
    "fzn_geost fzn_geost_bb fzn_geost_smallest_bb").split()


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

    def test_c2_families_have_at_least_25_typed_instances(self):
        for name in C2_NAMES:
            with self.subTest(name=name):
                instances = h.structured_instances(name, SHAPES[name])
                # The acceptance run needs 25 *compared* instances per name;
                # the structured family alone supplies that many, so the
                # count does not depend on the random generator landing on a
                # valid 2-D shape.
                self.assertGreaterEqual(len(instances), 25)
                for args in instances:
                    self.assertEqual(len(args), len(SHAPES[name].args))
                    for arg, kind in zip(args, SHAPES[name].args):
                        self.assertEqual(
                            arg.kind,
                            {"ints": "array", "bools": "array",
                             "sets": "setarray"}.get(kind, kind))

    def test_regular_matrix_layout_is_row_major_q_by_s(self):
        args = h.structured_instances("fzn_regular", SHAPES["fzn_regular"])[0]
        rows, cols, data = h.matrix_layout("fzn_regular", 3, args)
        self.assertEqual((rows, cols), (1, 1))
        self.assertEqual([d.value for d in data], [1])
        args[1] = h.Val("int", 2)
        with self.assertRaises(h.LayoutError):
            h.matrix_layout("fzn_regular", 3, args)

    def test_table_layout_derives_rows_from_length_xs(self):
        args = [h.Val("array", (h.Val("int", 1), h.Val("int", 2))),
                h.Val("array", (h.Val("int", 1), h.Val("int", 2),
                               h.Val("int", 3), h.Val("int", 4)))]
        rows, cols, data = h.matrix_layout("fzn_table_int", 1, args)
        self.assertEqual((rows, cols), (2, 2))
        self.assertEqual([d.value for d in data], [1, 2, 3, 4])
        args[1] = h.Val("array", tuple(h.Val("int", 1) for _ in range(3)))
        with self.assertRaises(h.LayoutError):
            h.matrix_layout("fzn_table_int", 1, args)

    def test_lex_matrix_layout_transposes_columns(self):
        # Each inner list is a column; array2d wants row-major data.
        cols = [h.Val("array", (h.Val("int", 1), h.Val("int", 2))),
                h.Val("array", (h.Val("int", 1), h.Val("int", 3)))]
        rows, width, data = h.matrix_layout(
            "fzn_lex2", 0, [h.Val("array", tuple(cols))])
        self.assertEqual((rows, width), (2, 2))
        self.assertEqual([d.value for d in data], [1, 1, 2, 3])

    def test_diffn_and_geost_layouts_are_rows_and_k_columns(self):
        rows, width, data = h.matrix_layout(
            "fzn_diffn_k", 0,
            h.structured_instances("fzn_diffn_k", SHAPES["fzn_diffn_k"])[0])
        self.assertEqual((rows, width), (2, 2))
        self.assertEqual([d.value for d in data], [0, 0, 3, 3])
        args = h.structured_instances("fzn_geost", SHAPES["fzn_geost"])[0]
        rows, width, data = h.matrix_layout("fzn_geost", 1, args)
        self.assertEqual((rows, width), (1, 1))
        self.assertEqual([d.value for d in data], [2])
        args[0] = h.Val("int", 2)
        args[4] = h.Val("array", (h.Val("int", 0),
                                  h.Val("int", 1),
                                  h.Val("int", 2)))
        with self.assertRaises(h.LayoutError):
            h.matrix_layout("fzn_geost", 4, args)

    def test_var_positions_are_singleton_variables(self):
        args = h.structured_instances("fzn_regular", SHAPES["fzn_regular"])[2]
        with tempfile.TemporaryDirectory() as tmp:
            text = h.mzn_model("fzn_regular", args, Path(tmp)).read_text()
        self.assertIn('include "regular.mzn";', text)
        self.assertIn("array [int] of var int: a0", text)
        self.assertIn("var 2..2: v0_1 = 2;", text)
        self.assertIn("array [int, int] of int: a3", text)

    def test_geost_bb_includes_its_geost_dependency(self):
        args = h.structured_instances(
            "fzn_geost_bb", SHAPES["fzn_geost_bb"])[0]
        with tempfile.TemporaryDirectory() as tmp:
            text = h.mzn_model("fzn_geost_bb", args, Path(tmp)).read_text()
        self.assertLess(text.index('include "fzn_geost.mzn";'),
                        text.index('include "fzn_geost_bb.mzn";'))
        self.assertIn("array [int] of var int: a5", text)
        self.assertIn("array [int] of var int: a6", text)

    def test_geost_single_object_bad_kind_is_a_documented_finding(self):
        cases = h.structured_instances("fzn_geost", SHAPES["fzn_geost"])
        classes = h.documented_class("fzn_geost", cases[-1],
                                     h.load_findings())
        self.assertEqual(classes, ["single object with out-of-range kind"])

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
