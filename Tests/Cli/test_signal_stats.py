#!/usr/bin/env python3
"""P0: `--stats` still reports when SIGTERM/SIGINT interrupts a search.

The watcher runs on a dedicated task, so it is scheduled while the main thread
is inside the pure search loop.  The interrupted line keeps the standard stats
shape but has `-` action counters: the pure search state is not reachable from
IO.  Exit status is the conventional 128 + signal.
"""
import signal
import subprocess
import tempfile
import time
import unittest
from pathlib import Path
import shutil

ROOT = Path(__file__).resolve().parents[2]
BIN = ROOT / '.lake/build/bin/leanfzn'


def pigeonhole(n: int) -> str:
    """A hard UNSAT model with a tiny front end and a long pure search."""
    holes = n - 1
    lines = []
    for i in range(n):
        for j in range(holes):
            lines.append(f'var bool: x_{i}_{j};')
    for i in range(n):
        lits = ', '.join(f'x_{i}_{j}' for j in range(holes))
        lines.append(f'constraint bool_clause([{lits}], []);')
    for j in range(holes):
        for a in range(n):
            for b in range(a + 1, n):
                lines.append(
                    f'constraint bool_clause([], [x_{a}_{j}, x_{b}_{j}]);')
    lines.append('solve satisfy;')
    return '\n'.join(lines) + '\n'


@unittest.skipUnless(hasattr(signal, 'SIGTERM'), 'POSIX signals required')
class SignalStats(unittest.TestCase):
    def interrupt_during_search(self, sig: int, expected_returncode: int,
                                expected_cause: str) -> None:
        folder = Path(tempfile.mkdtemp(prefix='signal-stats-'))
        self.addCleanup(shutil.rmtree, folder, True)
        model = folder / 'pigeonhole.fzn'
        model.write_text(pigeonhole(24))
        proc = subprocess.Popen(
            [str(BIN), 'solve', '--stats', '--phase-stats',
             '--conflict-limit=1000000', str(model)],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        self.addCleanup(lambda: proc.poll() is None and proc.kill())
        try:
            time.sleep(1.0)
            self.assertIsNone(
                proc.poll(),
                'the pigeonhole model finished before the signal; '
                'increase its size')
            proc.send_signal(sig)
            out, err = proc.communicate(timeout=30)
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.communicate()
        self.assertEqual(proc.returncode, expected_returncode, err)
        self.assertIn('leanfzn: phase interrupted', err)
        stats = [line for line in err.splitlines()
                 if line.startswith('leanfzn: stats:')]
        self.assertEqual(len(stats), 1, err)
        for field in ('conflicts=-', 'propagations=-', 'decisions=-',
                      'rounds=-', 'incumbents=-',
                      'complete=0', 'gaveUp=1'):
            self.assertIn(field, stats[0])
        self.assertIn(f'cause="interrupted by {expected_cause}"', stats[0])
        # A completed proof must never be claimed by the interruption path.
        self.assertNotIn('==========', out)

    def test_sigterm_during_search_prints_stats(self):
        self.interrupt_during_search(signal.SIGTERM, 143, 'SIGTERM')

    def test_sigint_during_search_prints_stats(self):
        self.interrupt_during_search(signal.SIGINT, 130, 'SIGINT')


if __name__ == '__main__':
    unittest.main()
