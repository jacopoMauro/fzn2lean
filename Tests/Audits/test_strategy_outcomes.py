"""Regress distinct Core outcomes in the strategy matrix runner (R0.4).

`strategy_matrix.outcome_of` must keep timeouts, give-ups (exit 4, with and
without a retained incumbent) and completed runs apart.
"""
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
TOOLS = runpy.run_path(str(ROOT / 'audits/strategy_matrix.py'))
outcome_of = TOOLS['outcome_of']
FUZZ_TOOLS = runpy.run_path(str(ROOT / 'audits/coverage_fuzz.py'))
CORPUS_AUDIT = ROOT / 'audits/corpus_audit.py'


class StrategyOutcomes(unittest.TestCase):
    def test_objective_accepts_canonical_emitter_padding(self):
        self.assertEqual(TOOLS['objective_value'](['x = -7 ; '], 'x'), '-7')
        self.assertEqual(TOOLS['objective_value'](['x = 3;\t'], 'x'), '3')

    def test_objective_rejects_trailing_content(self):
        self.assertEqual(TOOLS['objective_value'](['x = 3; junk'], 'x'), '-')

    def test_fuzzer_counts_empty_ground_solution(self):
        self.assertEqual(FUZZ_TOOLS['split_blocks']('----------\n'), [[]])
        run = {'rc': 0, 'timed_out': False, 'stdout': '----------\n'}
        self.assertEqual(FUZZ_TOOLS['classify_core'](run, None), 'sat')

    def test_fuzzer_requires_solution_terminator(self):
        self.assertEqual(FUZZ_TOOLS['split_blocks']('x = 1;\n'), [])
        run = {'rc': 0, 'timed_out': False, 'stdout': 'x = 1;\n'}
        self.assertEqual(FUZZ_TOOLS['classify_core'](run, None), 'none')

    def test_exit_four_is_not_none(self):
        self.assertEqual(outcome_of(4, False, '', 0), 'unknown')
        self.assertEqual(outcome_of(4, False, '----------\n', 2),
                         'incomplete_with_incumbent')

    def test_timeout_is_separate_from_give_up(self):
        self.assertEqual(outcome_of(137, True, '', 0), 'timeout')
        self.assertEqual(outcome_of(137, True, '----------\n', 1),
                         'timeout_with_incumbent')

    def test_completed_runs(self):
        self.assertEqual(outcome_of(0, False, '', 0), 'error')
        self.assertEqual(outcome_of(0, False, '----------\n', 1), 'sat-incumbent')
        self.assertEqual(outcome_of(0, False, '==========\n', 1), 'proved')
        self.assertEqual(outcome_of(1, False, '=====UNSATISFIABLE=====\n', 0),
                         'proved')

    def test_terminal_markers_win_over_a_timeout(self):
        self.assertEqual(outcome_of(0, True, '==========\n', 1), 'proved')

    def test_unsupported_and_error(self):
        self.assertEqual(outcome_of(3, False, '', 0), 'unsupported')
        self.assertEqual(outcome_of(2, False, '', 0), 'error')


class CorpusAuditTests(unittest.TestCase):
    def _run_corpus_audit(self, solver_body):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            challenge = base / 'minizinc-challenge'
            (challenge / '2025fzn' / 'toy').mkdir(parents=True)
            (challenge / '2026fzn').mkdir(parents=True)
            (challenge / 'challengeResults2025.csv').write_text(
                'problem,instance,status,problem_kind,objective\n'
                'toy,case,S,,\n',
                encoding='utf-8')
            (challenge / 'challengeResults2026.csv').write_text(
                'problem,instance,status,problem_kind,objective\n',
                encoding='utf-8')
            fzn = challenge / '2025fzn' / 'toy' / 'case.fzn'
            fzn.write_text('var 1..2: x; solve satisfy;\n', encoding='utf-8')
            solver = base / 'leanfzn'
            solver.write_text('#!/bin/sh\n' + solver_body, encoding='utf-8')
            solver.chmod(0o755)
            out = base / 'out'
            res = subprocess.run(
                [sys.executable, str(CORPUS_AUDIT),
                 '--challenge-dir', str(challenge),
                 '--binary', str(solver),
                 '--out', str(out),
                 '--cap', '10'],
                capture_output=True, text=True, timeout=20)
            summary = json.loads((out / 'summary.json').read_text(encoding='utf-8'))
            records = [
                json.loads(line)
                for line in (out / 'instances.jsonl').read_text(encoding='utf-8').splitlines()
            ]
            return res, summary, records

    def test_exit_0_empty_stdout_fails_audit(self):
        res, summary, records = self._run_corpus_audit(
            'if [ "$1" = solve ]; then exit 0; fi\nexit 0\n')
        self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
        self.assertEqual(summary['failed_instances'], 1)
        self.assertEqual(records[0]['outcome'], 'error')

    def test_contradictory_witness_and_unsat_fails_audit(self):
        for code in (0, 1):
            with self.subTest(exit_code=code):
                res, summary, records = self._run_corpus_audit(
                    'if [ "$1" = solve ]; then\n'
                    '  echo "x = 1;"\n'
                    '  echo "----------"\n'
                    '  echo "=====UNSATISFIABLE====="\n'
                    f'  exit {code}\n'
                    'fi\n'
                    'exit 0\n')
                self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
                self.assertEqual(summary['failed_instances'], 1)
                self.assertEqual(records[0]['outcome'], 'error')

    def test_valid_witness_passes_audit(self):
        res, summary, records = self._run_corpus_audit(
            'if [ "$1" = solve ]; then\n'
            '  echo "x = 1;"\n'
            '  echo "----------"\n'
            '  exit 0\n'
            'elif [ "$1" = check ]; then\n'
            '  echo "solution accepted"\n'
            '  exit 0\n'
            'fi\n')
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertEqual(summary['failed_instances'], 0)
        self.assertEqual(records[0]['outcome'], 'sat-incumbent')


if __name__ == '__main__':
    unittest.main()
