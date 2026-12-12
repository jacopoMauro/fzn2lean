"""C6 refusal regressions for the restricted-row audit.

Each row has an inside call where the public fragment has one, and at least one
call outside its stated premise.  Some outside calls violate the GC2 shape gate
(exit 2); the rest lie outside the admitted source fragment (exit 3).  A
refusal must never print a SAT/UNSAT verdict marker.

The two rows C6 lifted (`fzn_cumulative` and
`fzn_global_cardinality_low_up_closed`) also carry their GC2 shape witnesses
here; their value premises are covered by `test_admission.py`.
"""
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
BIN = ROOT / '.lake/build/bin/leanfzn'

# name -> (premise, inside calls, outside calls).  Inside/outside entries are
# (label, call, expected exit code).
ROWS = {
    'fzn_bin_packing': (
        'nonnegative parameter/literal capacity and weights; equal bin/weight '
        'lengths; the declared lb_array(bin)..ub_array(bin) hull is not '
        'observable in a decoded Value',
        [('inside', 'fzn_bin_packing(2,[1,1],[1,1])', 0)],
        [('negative weight', 'fzn_bin_packing(1,[1],[-1])', 3),
         ('unequal lengths', 'fzn_bin_packing(1,[1],[])', 3)],
    ),
    'fzn_cost_mdd': (
        'canonical layered fragment only; no public source call is admitted',
        [],
        [('canonical call is still excluded',
          'fzn_cost_mdd([1],1,[1],1,[1],[{1}],[0],[0],0)', 3)],
    ),
    'fzn_cost_regular': (
        'flat row-major Q*S transition and cost matrices; regularDecodes '
        'enforces Q>=0, S>=0 and set-valued F',
        [('inside', 'fzn_cost_regular([1],1,1,[1],1,{1},[2],2)', 0)],
        [('short cost matrix', 'fzn_cost_regular([1],1,1,[],1,{1},[],2)', 3)],
    ),
    'fzn_cumulative': (
        'equal start/duration/resource lengths and nonnegative parameter/literal '
        'duration and resource; decision-variable values are outside admission',
        [('inside', 'fzn_cumulative([0],[1],[1],1)', 0)],
        [('shape mismatch', 'fzn_cumulative([0],[],[],1)', 2),
         ('negative duration', 'fzn_cumulative([0],[-1],[1],1)', 3)],
    ),
    'fzn_cumulatives': (
        'start.length <= duration/resource/machine lengths; constant machine '
        'entries in 1..bound.length; min_machine = 1',
        [('inside', 'fzn_cumulatives([0],[1],[1],[1],[1],true,1)', 0)],
        [('short machine array', 'fzn_cumulatives([0],[],[],[],[],true,1)', 3),
         ('offset min_machine', 'fzn_cumulatives([],[],[],[],[],true,5)', 3)],
    ),
    'fzn_cumulatives_decomp': (
        'start.length <= duration/resource/machine lengths; constant machine '
        'entries in 1..bound.length; no min_machine argument',
        [('inside', 'fzn_cumulatives_decomp([0],[1],[1],[1],[1],true)', 0)],
        [('short machine array',
          'fzn_cumulatives_decomp([0],[1],[1],[],[1],true)', 3),
         ('machine outside bound',
          'fzn_cumulatives_decomp([0],[1],[1],[2],[1],true)', 3)],
    ),
    'fzn_geost': (
        'no public source call is admitted; rect/shape index metadata is not '
        'established by a decoded flat Value',
        [],
        [('ground call is excluded', 'fzn_geost(1,[1],[0],[{1}],[0],[1])', 3)],
    ),
    'fzn_geost_bb': (
        'no public source call is admitted; rect/shape index and bound '
        'metadata is not established by a decoded flat Value',
        [],
        [('ground call is excluded',
          'fzn_geost_bb(1,[1],[0],[{1}],[0],[1],[0],[1])', 3)],
    ),
    'fzn_geost_smallest_bb': (
        'no public source call is admitted; rect/shape index, bound and '
        'attained-face metadata is not established by a decoded flat Value',
        [],
        [('ground call is excluded',
          'fzn_geost_smallest_bb(1,[1],[0],[{1}],[0],[1],[0],[1])', 3)],
    ),
    'fzn_global_cardinality_low_up_closed': (
        'equal cover/lower_bound/upper_bound lengths; for empty xs every lower '
        'bound <= 0 and upper bound >= 0',
        [('inside', 'fzn_global_cardinality_low_up_closed([1],[1],[1],[1])', 0)],
        [('shape mismatch',
          'fzn_global_cardinality_low_up_closed([1],[1],[1,1],[1,1])', 2),
         ('empty input outside bounds',
          'fzn_global_cardinality_low_up_closed([],[1],[1],[1])', 3)],
    ),
    'fzn_mdd_nondet': (
        'only the existential walk relation is implemented; it is not proved '
        'equivalent to native node/edge activation, and no public source call '
        'is admitted',
        [],
        [('ground call is excluded',
          'fzn_mdd_nondet([1],1,[1],1,[1],[{1}],[0])', 3)],
    ),
    'fzn_regular': (
        'flat row-major Q*S transition matrix; regularDecodes enforces Q>=0, '
        'S>=0 and set-valued F',
        [('inside', 'fzn_regular([1],1,1,[1],1,{1})', 0)],
        [('short transition matrix', 'fzn_regular([1],1,1,[],1,{1})', 3)],
    ),
    'fzn_regular_nfa': (
        'flat row-major Q*S matrix of transition sets; regularDecodes enforces '
        'Q>=0, S>=0 and set-valued F',
        [('inside', 'fzn_regular_nfa([1],1,1,[{1}],1,{1})', 0)],
        [('short transition matrix', 'fzn_regular_nfa([1],1,1,[],1,{1})', 3)],
    ),
}


class RestrictedRows(unittest.TestCase):
    def model_text(self, call):
        return ('var 0..0: c6_witness = 0;\n'
                'constraint ' + call + ';\n'
                'solve satisfy;\n')

    def run_solve(self, call, *flags):
        with tempfile.TemporaryDirectory() as folder:
            model = Path(folder) / 'model.fzn'
            model.write_text(self.model_text(call))
            return subprocess.run([str(BIN), 'solve', *flags, str(model)],
                                  text=True, capture_output=True, timeout=15)

    def run_check(self, call):
        with tempfile.TemporaryDirectory() as folder:
            model = Path(folder) / 'model.fzn'
            witness = Path(folder) / 'solution.txt'
            model.write_text(self.model_text(call))
            witness.write_text('c6_witness = 0;\n----------\n')
            return subprocess.run([str(BIN), 'check', str(model), str(witness)],
                                  text=True, capture_output=True, timeout=15)

    def assertNoVerdict(self, result, context):
        self.assertNotIn('=====UNSATISFIABLE=====', result.stdout, context)
        self.assertNotIn('==========', result.stdout, context)

    def test_every_c6_row_is_covered(self):
        self.assertEqual(set(ROWS), {
            'fzn_bin_packing', 'fzn_cost_mdd', 'fzn_cost_regular',
            'fzn_cumulative', 'fzn_cumulatives', 'fzn_cumulatives_decomp',
            'fzn_geost', 'fzn_geost_bb', 'fzn_geost_smallest_bb',
            'fzn_global_cardinality_low_up_closed', 'fzn_mdd_nondet',
            'fzn_regular', 'fzn_regular_nfa',
        })

    def test_inside_calls_are_answered(self):
        for name, (_premise, inside, _outside) in ROWS.items():
            for label, call, expected in inside:
                with self.subTest(row=name, case=label):
                    result = self.run_solve(call)
                    self.assertEqual(
                        result.returncode, expected,
                        (name, call, result.stdout, result.stderr))

    def test_outside_calls_are_refused_without_a_verdict(self):
        for name, (premise, _inside, outside) in ROWS.items():
            for label, call, expected in outside:
                context = (name, premise, label, call)
                for flags in [(), ('--phase-stats',), ('--threads=2',)]:
                    with self.subTest(row=name, case=label, flags=flags):
                        result = self.run_solve(call, *flags)
                        self.assertEqual(
                            result.returncode, expected,
                            (*context, flags, result.stdout, result.stderr))
                        self.assertNoVerdict(result, (*context, flags))
                with self.subTest(row=name, case=label, path='check'):
                    result = self.run_check(call)
                    self.assertEqual(
                        result.returncode, expected,
                        (*context, 'check', result.stdout, result.stderr))
                    self.assertNoVerdict(result, (*context, 'check'))


if __name__ == '__main__':
    unittest.main()
