#!/usr/bin/env python3
"""Compatibility checks for the wrapper's preserved flag and timeout behaviour.

B3 replaced the FlatZinc text scanner (`scan_model`, `ASSIGN_RE`, the old
`PARSE_ERROR_PREFIX` inference and unconditional marker pass-through) with the
frozen jsonl-v1 state machine in `specification/solver_protocol.md`.  The old
text-output expectations therefore no longer describe the wrapper interface;
the full protocol matrix lives in `Tests/Audits/test_wrapper_protocol.py`.
This module keeps the historical module name and re-tests the three preserved
intents (parallel flag forwarding, a timeout after a committed terminal, and a
timeout without a verdict) through a minimal JSONL mock.

"""

import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
WRAPPER = ROOT / 'minizinc-wrapper/fzn-leanfzn'

HANDSHAKE = ('{"event":"handshake","protocol":"leanfzn-report","version":1}')
MODEL = '{"event":"model","mode":"satisfy","outputs":["x"]}'
SOLUTION = ('{"event":"solution","id":1,'
            '"entries":[{"name":"x","text":"x = 1 ; "}]}')
TERMINAL = '{"event":"terminal","kind":"sat","exit":0}'


class MiniZincWrapper(unittest.TestCase):
    def run_solver(self, body, *flags, extra_env=None):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            solver = folder / 'solver'
            solver.write_text('#!/usr/bin/env python3\n' + body)
            solver.chmod(0o755)
            model = folder / 'model.fzn'
            model.write_text('var 0..1: x :: output_var; solve satisfy;\n')
            env = {**os.environ, 'LEANFZN_BIN': str(solver),
                   'FZN_LEANFZN_SAVE_DIR': ''}
            if extra_env:
                env.update(extra_env)
            return subprocess.run(
                [str(WRAPPER), *flags, str(model)],
                env=env,
                text=True, capture_output=True, timeout=15)

    def test_satisfaction_parallel_flag_reaches_core(self):
        folder = tempfile.TemporaryDirectory(prefix='wrapper-argv-')
        self.addCleanup(folder.cleanup)
        argv_log = Path(folder.name) / 'argvs.jsonl'
        result = self.run_solver(
            "import json, sys, time\n"
            f"with open({str(argv_log)!r}, 'a') as f:\n"
            "    f.write(json.dumps(sys.argv) + '\\n')\n"
            f"print({HANDSHAKE!r}, flush=True)\n"
            f"print({MODEL!r}, flush=True)\n"
            "if '--var=minc' in sys.argv:\n"
            f"    print({SOLUTION!r}, flush=True)\n"
            f"    print({TERMINAL!r}, flush=True)\n"
            "else:\n"
            "    time.sleep(5)\n",
            '-p', '4',
            extra_env={
                'FZN_LEANFZN_WARMUP_MS': '50',
                'FZN_LEANFZN_STAGGER_MS': '50',
                'FZN_LEANFZN_POLL_MS': '30',
                'FZN_LEANFZN_MIN_EST_MB': '0',
                'FZN_LEANFZN_MEM_LIMIT_MB': '4096',
            })
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, 'x = 1 ; \n----------\n')
        runs = [json.loads(line) for line in argv_log.read_text().splitlines()]
        self.assertGreaterEqual(len(runs), 2)
        self.assertIn('--report=jsonl-v1', runs[0])
        self.assertTrue(any('--var=minc' in r and '--val=min' in r for r in runs[1:]))

    def test_parallel_memory_admission_holds_when_tight(self):
        folder = tempfile.TemporaryDirectory(prefix='wrapper-admit-')
        self.addCleanup(folder.cleanup)
        count_file = Path(folder.name) / 'count.txt'
        result = self.run_solver(
            "import sys, time\n"
            f"with open({str(count_file)!r}, 'a') as f: f.write('1\\n')\n"
            f"print({HANDSHAKE!r}, flush=True)\n"
            f"print({MODEL!r}, flush=True)\n"
            "time.sleep(0.35)\n"
            f"print({SOLUTION!r}, flush=True)\n"
            f"print({TERMINAL!r}, flush=True)\n",
            '-p', '4',
            extra_env={
                'FZN_LEANFZN_WARMUP_MS': '50',
                'FZN_LEANFZN_POLL_MS': '30',
                'FZN_LEANFZN_MEM_LIMIT_MB': '20',
                'FZN_LEANFZN_MIN_EST_MB': '32',
            })
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, 'x = 1 ; \n----------\n')
        self.assertEqual(len(count_file.read_text().splitlines()), 1)
        self.assertIn('holding portfolio at 1 worker(s)', result.stderr)

    def test_parallel_memory_shedding_kills_heavy_secondary(self):
        folder = tempfile.TemporaryDirectory(prefix='wrapper-shed-')
        self.addCleanup(folder.cleanup)
        spawns = Path(folder.name) / 'spawns.txt'
        result = self.run_solver(
            "import sys, time\n"
            f"with open({str(spawns)!r}, 'a') as f: f.write(' '.join(sys.argv) + '\\n')\n"
            f"print({HANDSHAKE!r}, flush=True)\n"
            f"print({MODEL!r}, flush=True)\n"
            "if '--var=minc' in sys.argv:\n"
            "    buf = bytearray(90 * 1024 * 1024)\n"
            "    for i in range(0, len(buf), 4096): buf[i] = 1\n"
            "    time.sleep(5)\n"
            "else:\n"
            "    time.sleep(0.8)\n"
            f"    print({SOLUTION!r}, flush=True)\n"
            f"    print({TERMINAL!r}, flush=True)\n",
            '-p', '4',
            extra_env={
                'FZN_LEANFZN_WARMUP_MS': '50',
                'FZN_LEANFZN_STAGGER_MS': '300',
                'FZN_LEANFZN_POLL_MS': '30',
                'FZN_LEANFZN_MEM_LIMIT_MB': '100',
                'FZN_LEANFZN_MIN_EST_MB': '0',
                'FZN_LEANFZN_SAFETY_MULT': '1.0',
                'FZN_LEANFZN_ADMIT_FRAC': '0.65',
                'FZN_LEANFZN_SHED_FRAC': '0.80',
            })
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, 'x = 1 ; \n----------\n')
        self.assertIn('memory limit: stopping worker 1', result.stderr)
        # Cap ratcheted down to 1 after shedding: worker 2 must never spawn.
        self.assertEqual(len(spawns.read_text().splitlines()), 2)

    FAST_PORTFOLIO = {
        'FZN_LEANFZN_WARMUP_MS': '30',
        'FZN_LEANFZN_STAGGER_MS': '0',
        'FZN_LEANFZN_POLL_MS': '20',
        'FZN_LEANFZN_MIN_EST_MB': '0',
        'FZN_LEANFZN_MEM_LIMIT_MB': '4096',
    }

    def test_parallel_secondary_protocol_error_is_reported(self):
        result = self.run_solver(
            "import sys, time\n"
            f"print({HANDSHAKE!r}, flush=True)\n"
            f"print({MODEL!r}, flush=True)\n"
            "if '--var=minc' in sys.argv:\n"
            "    print('not json', flush=True)\n"
            "time.sleep(5)\n",
            '-p', '2', extra_env=self.FAST_PORTFOLIO)
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertEqual(result.stdout, '=====ERROR=====\n')
        self.assertIn('invalid JSON protocol line', result.stderr)
        self.assertNotIn('memory pressure', result.stderr)

    def run_with_killed_worker(self, killed_is_primary, partial=''):
        test = 'not secondary' if killed_is_primary else 'secondary'
        return self.run_solver(
            "import os, signal, sys, time\n"
            "secondary = '--var=minc' in sys.argv\n"
            f"print({HANDSHAKE!r}, flush=True)\n"
            f"print({MODEL!r}, flush=True)\n"
            f"if {test}:\n"
            "    time.sleep(0.8)\n"
            f"    sys.stdout.write({partial!r}); sys.stdout.flush()\n"
            "    os.kill(os.getpid(), signal.SIGKILL)\n"
            "time.sleep(1.6)\n"
            f"print({SOLUTION!r}, flush=True)\n"
            f"print({TERMINAL!r}, flush=True)\n",
            '-p', '2', extra_env=self.FAST_PORTFOLIO)

    def test_parallel_survives_external_kill_of_any_worker(self):
        for primary in (True, False):
            for partial in ('', '{"event":"sol'):
                with self.subTest(primary=primary, partial=partial):
                    result = self.run_with_killed_worker(primary, partial)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout, 'x = 1 ; \n----------\n')
                    self.assertIn(
                        f'worker {0 if primary else 1} was killed (SIGKILL)',
                        result.stderr)

    def test_parallel_kill_of_only_worker_is_an_error(self):
        result = self.run_solver(
            "import os, signal\n"
            f"print({HANDSHAKE!r}, flush=True)\n"
            f"print({MODEL!r}, flush=True)\n"
            "os.kill(os.getpid(), signal.SIGKILL)\n",
            '-p', '2',
            extra_env={**self.FAST_PORTFOLIO, 'FZN_LEANFZN_WARMUP_MS': '5000'})
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertEqual(result.stdout, '=====ERROR=====\n')

    def portfolio_argvs(self, requested, expected, *flags):
        folder = tempfile.TemporaryDirectory(prefix='wrapper-count-')
        self.addCleanup(folder.cleanup)
        log = Path(folder.name) / 'argvs.jsonl'
        result = self.run_solver(
            "import json, sys, time\n"
            f"log = {str(log)!r}\n"
            "with open(log, 'a') as f: f.write(json.dumps(sys.argv[1:]) + '\\n')\n"
            f"print({HANDSHAKE!r}, flush=True)\n"
            f"print({MODEL!r}, flush=True)\n"
            "if any(a.startswith('--var=') for a in sys.argv):\n"
            "    time.sleep(12)\n"
            "deadline = time.monotonic() + 8\n"
            f"while time.monotonic() < deadline and len(open(log).readlines()) < {expected}:\n"
            "    time.sleep(0.05)\n"
            "time.sleep(0.5)\n"
            f"print({SOLUTION!r}, flush=True)\n"
            f"print({TERMINAL!r}, flush=True)\n",
            '-p', str(requested), *flags, extra_env=self.FAST_PORTFOLIO)
        self.assertEqual(result.returncode, 0, result.stderr)
        runs = [tuple(json.loads(line)) for line in log.read_text().splitlines()]
        self.assertEqual(len(runs), expected)
        self.assertEqual(len(set(runs)), expected, 'two workers share a setup')
        return result

    def test_parallel_worker_count_is_not_capped(self):
        self.portfolio_argvs(24, 24)

    def test_parallel_pinned_restart_uses_each_strategy_once(self):
        result = self.portfolio_argvs(20, 16, '--restart', 'luby')
        self.assertIn('-p 20: using 16 workers', result.stderr)

    def test_parallel_optimization_merges_incumbents_and_stops_on_proof(self):
        opt_model = '{"event":"model","mode":"minimize","objective":"x","outputs":["x"]}'
        sol10 = '{"event":"solution","id":1,"objective":"10","entries":[{"name":"x","text":"x = 10 ; "}]}'
        sol5 = '{"event":"solution","id":1,"objective":"5","entries":[{"name":"x","text":"x = 5 ; "}]}'
        sol8 = '{"event":"solution","id":2,"objective":"8","entries":[{"name":"x","text":"x = 8 ; "}]}'
        term_opt = '{"event":"terminal","kind":"optimal","exit":0,"solution":1}'
        result = self.run_solver(
            "import sys, time\n"
            f"print({HANDSHAKE!r}, flush=True)\n"
            f"print({opt_model!r}, flush=True)\n"
            "if '--var=minc' in sys.argv:\n"
            "    time.sleep(0.15)\n"
            f"    print({sol5!r}, flush=True)\n"
            "    time.sleep(0.25)\n"
            f"    print({term_opt!r}, flush=True)\n"
            "else:\n"
            f"    print({sol10!r}, flush=True)\n"
            "    time.sleep(0.30)\n"
            f"    print({sol8!r}, flush=True)\n"
            "    time.sleep(5)\n",
            '-p', '2',
            extra_env={
                'FZN_LEANFZN_WARMUP_MS': '30',
                'FZN_LEANFZN_POLL_MS': '20',
                'FZN_LEANFZN_MIN_EST_MB': '0',
                'FZN_LEANFZN_MEM_LIMIT_MB': '4096',
            })
        self.assertEqual(result.returncode, 0, result.stderr)
        # x = 10 then x = 5 then ==========; stale x = 8 is suppressed.
        self.assertEqual(
            result.stdout,
            'x = 10 ; \n----------\nx = 5 ; \n----------\n==========\n')

    def test_timeout_after_terminal_marker_does_not_add_unknown(self):
        result = self.run_solver(
            "import time\n"
            f"print({HANDSHAKE!r}, flush=True)\n"
            f"print({MODEL!r}, flush=True)\n"
            "print('{\"event\":\"terminal\",\"kind\":\"unsat\",\"exit\":1}',"
            " flush=True)\n"
            "time.sleep(5)\n",
            '-t', '500')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, '=====UNSATISFIABLE=====\n')
        self.assertNotIn('=====UNKNOWN=====', result.stdout)

    def test_timeout_after_committed_completion_retains_it(self):
        result = self.run_solver(
            "import time\n"
            f"print({HANDSHAKE!r}, flush=True)\n"
            f"print({MODEL!r}, flush=True)\n"
            f"print({SOLUTION!r}, flush=True)\n"
            f"print({TERMINAL!r}, flush=True)\n"
            "time.sleep(5)\n",
            '-t', '500')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, 'x = 1 ; \n----------\n')

    def test_timeout_without_verdict_reports_unknown(self):
        result = self.run_solver('import time\ntime.sleep(5)\n', '-t', '100')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, '=====UNKNOWN=====\n')


if __name__ == '__main__':
    unittest.main()
