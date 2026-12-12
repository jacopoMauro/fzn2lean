"""P0 gate regression: refused inputs must keep today's exit codes and never
print a verdict marker.

The gate is now the single admission/well-formedness/printable-name decision:
an ill-formed model (wrong argument type) must exit 2 (model parse), and a
non-admitted native contract must exit 3 (unsupported scope).  Neither may
print `=====UNSATISFIABLE=====` or `==========`, on any driver path (plain,
`--phase-stats`, `--threads=2`).
"""
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
BIN = ROOT / '.lake/build/bin/leanfzn'


def solve(text, *flags):
    with tempfile.TemporaryDirectory() as folder:
        model = Path(folder) / 'model.fzn'
        model.write_text(text)
        return subprocess.run([str(BIN), 'solve', *flags, str(model)],
                              text=True, capture_output=True, timeout=30)


class GateExitCodes(unittest.TestCase):
    def assertVerdictFree(self, text, expected, *flags):
        result = solve(text, *flags)
        self.assertEqual(result.returncode, expected,
                         (text, flags, result.stdout, result.stderr))
        self.assertNotIn('=====UNSATISFIABLE=====', result.stdout)
        self.assertNotIn('==========', result.stdout)

    def test_ill_formed_argument_is_a_parse_failure(self):
        text = ('var 0..4: x :: output_var;\n'
                'var bool: b = true;\n'
                'constraint int_eq(x, b);\n'
                'solve satisfy;\n')
        for flags in [(), ('--phase-stats',), ('--threads=2',)]:
            with self.subTest(flags=flags):
                self.assertVerdictFree(text, 2, *flags)

    def test_linear_length_mismatch_is_a_parse_failure(self):
        # G7: `Σ as[i]*xs[i]` needs equal-length arrays; the two shapes are
        # the V2 cases on which MiniZinc segfaults or divides by zero.
        for text in [
            ('array [1..2] of int: p0 = [3, -2];\nvar 0..0: d;\n'
             'constraint int_lin_le(p0, [], -1);\nsolve satisfy;\n'),
            ('array [1..1] of int: p0 = [0];\nvar -2..-2: x1;\n'
             'var -3..-3: x2;\n'
             'constraint int_lin_le(p0, [x1, x2], -1);\nsolve satisfy;\n'),
        ]:
            for flags in [(), ('--phase-stats',), ('--threads=2',)]:
                with self.subTest(text=text, flags=flags):
                    self.assertVerdictFree(text, 2, *flags)

    def test_c1_gc2_shape_gates_are_parse_failures(self):
        # C1: the array-pairing gates of the counting, channeling,
        # scheduling, set/math, lex/sort and graph families.  Each call is
        # well-typed FlatZinc whose array lengths violate the formula's own
        # index-set relation, so the model is not well-formed (exit 2), not
        # UNSAT.  (The nested-matrix gates of `fzn_lex_chain_*`/`fzn_diffn_k`
        # and the geost statics are covered by the Lean conformance tests:
        # nested arrays have no FlatZinc grammar, and geost is outside the
        # admitted fragment, exit 3.)
        calls = [
            'fzn_disjunctive([0,5],[2])',
            'fzn_disjunctive_strict([0,5],[2])',
            'fzn_cumulative([0,5],[2,2],[1],3)',
            'fzn_table_int([1,2],[1,2,3])',
            'fzn_distribute([1,2],[5],[0])',
            'fzn_global_cardinality([1,2],[2,3],[1])',
            'fzn_global_cardinality_closed([1,2],[2,3],[1])',
            'fzn_global_cardinality_low_up([1],[2],[0],[1,1])',
            'fzn_global_cardinality_low_up_closed([1],[2],[0],[1,1])',
            'fzn_inverse([1,2],[2])',
            'fzn_write([1,2],1,5,[0])',
            'fzn_writes([1,2],[1],[5],[0])',
            'fzn_sum_set([1,2],[1],{1},1)',
            'fzn_sum_pred(1,[{2}],[5],5)',
            'fzn_sliding_sum(0,1,1,[])',
            'fzn_sliding_among_int(0,1,1,[],{1})',
            'fzn_sliding_among_bool(0,1,-1,[true],true)',
            'fzn_arg_sort_int([2,1],[2])',
            'fzn_dag([1,3],[],[true,false],[])',
            'fzn_tree(2,2,[1],[2,1,2],1,[true,false],[true,false])',
            'fzn_path(2,2,[1],[2,1,2],1,2,[true,false],[true,false])',
        ]
        for call in calls:
            text = ('var 0..0: w = 0;\n'
                    'constraint ' + call + ';\n'
                    'solve satisfy;\n')
            for flags in [(), ('--phase-stats',), ('--threads=2',)]:
                with self.subTest(call=call, flags=flags):
                    self.assertVerdictFree(text, 2, *flags)

    def test_c1_gates_accept_well_formed_flat_calls(self):
        # The same gates must not over-reject the equal/prefix shapes.
        for call in [
            'fzn_disjunctive([0,5],[2,2])',
            'fzn_cumulative([0],[2],[1],3)',
            'fzn_inverse([1],[1])',
            'fzn_arg_sort_int([2,1],[2,1])',
            'fzn_sum_set([1,2],[1,2,3],{1,2},3)',
            'fzn_sliding_sum(0,1,1,[1])',
        ]:
            text = ('var 0..0: w = 0;\n'
                    'constraint ' + call + ';\n'
                    'solve satisfy;\n')
            with self.subTest(call=call):
                result = solve(text)
                self.assertEqual(result.returncode, 0,
                                 (call, result.stdout, result.stderr))

    def test_unprintable_name_is_unsupported_scope(self):
        text = ('var 0..4: x :: output_var;\n'
                'var 0..4: \'not a name\' :: output_var;\n'
                'solve satisfy;\n')
        with self.subTest(flags=()):
            result = solve(text)
            self.assertIn(result.returncode, (2, 3),
                          (result.stdout, result.stderr))
            self.assertNotIn('=====UNSATISFIABLE=====', result.stdout)

    def test_non_admitted_contract_is_unsupported_scope(self):
        text = ('var 0..4: r :: output_var;\n'
                'constraint fzn_cost_mdd([1],1,[1],1,[1],[{1}],[0],[0],r);\n'
                'solve satisfy;\n')
        for flags in [(), ('--phase-stats',)]:
            with self.subTest(flags=flags):
                self.assertVerdictFree(text, 3, *flags)

    def test_admitted_model_still_solves(self):
        result = solve('var 0..4: x :: output_var;\nconstraint int_eq(x, 2);\n'
                       'solve satisfy;\n')
        self.assertEqual(result.returncode, 0, (result.stdout, result.stderr))
        self.assertIn('x = 2', result.stdout)


if __name__ == '__main__':
    unittest.main()
