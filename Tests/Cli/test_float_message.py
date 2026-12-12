#!/usr/bin/env python3
"""R2: floating-point parse failures are unsupported (exit 3), not parse errors.

A float model cannot be parsed by the integer/Boolean fragment, but the CLI
must classify that failure: the source contains a float marker outside comments
and string literals, so `solve` and `check` report `unsupported model` with a
line/column and exit 3.  Every other parse failure keeps exit 2 and the plain
parse error.

Each positive case runs under `solve` (plain, `--phase-stats`, `--threads=2`)
and under `check`; each negative case runs on the same five paths.
"""
from pathlib import Path
import json
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
BIN = ROOT / '.lake/build/bin/leanfzn'

SOLVE_FLAGS = [(), ('--phase-stats',), ('--threads=2',)]

# name -> (source, marker spelling, line, column).  The marker is the first
# float marker outside comments and strings in each source.
POSITIVE = {
    'float_variable_declaration': (
        'var 0.0..10.0: x;\nsolve minimize x;\n', '0.0', 1, 5),
    'float_array_parameter': (
        'array [1..2] of float: a = [1.0, 2.0];\nsolve satisfy;\n',
        'float', 1, 17),
    'float_literal_in_float_lin_le': (
        'var 0..10: x;\n'
        'constraint float_lin_le([1.0, 2.0], [x], 0.0);\n'
        'solve satisfy;\n', 'float_lin_le', 2, 12),
    'float_builtin_call': (
        'var 0..3: x;\nconstraint int2float(x, y);\n'
        'constraint int_lt(y, 1.0);\nsolve satisfy;\n', 'int2float', 2, 12),
    'exponent_literal': (
        'var 0..10: x;\nconstraint int_eq(x, 1e3);\nsolve satisfy;\n',
        '1e3', 2, 22),
}

# name -> source.  These parse failures have no float marker outside comments
# and string literals and must keep exit 2 with no hint.
NEGATIVE = {
    'stray_dot': 'var 0..3: x;\n.\nsolve satisfy;\n',
    'malformed_integer': 'var 0x..3: x;\nsolve satisfy;\n',
    'identifier_floaty': 'var 0..3: floaty\nsolve satisfy;\n',
    'float_word_in_comment': (
        'var 0..3: x; % float 0.0 1e3 int2float\n.\nsolve satisfy;\n'),
    'float_in_string_annotation': (
        'var 0..3: x :: "1.5";\nsolve satisfy;\n'),
}

VERDICT_MARKERS = (
    '==========', '----------', '=====UNSATISFIABLE=====',
    '=====UNSUPPORTED=====', '=====UNKNOWN=====', '=====ERROR=====',
)


class FloatMessage(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.folder = Path(self._tmp.name)
        self.model = self.folder / 'case.fzn'
        self.solution = self.folder / 'case.sol'
        self.solution.write_text('x = 0;\n')

    def write(self, source):
        self.model.write_text(source)
        return self.model

    def solve(self, source, *flags):
        return subprocess.run(
            [str(BIN), 'solve', *flags, str(self.write(source))],
            text=True, capture_output=True, timeout=60)

    def check(self, source):
        return subprocess.run(
            [str(BIN), 'check', str(self.write(source)), str(self.solution)],
            text=True, capture_output=True, timeout=60)

    def assertNoVerdict(self, result):
        for marker in VERDICT_MARKERS:
            self.assertNotIn(marker, result.stdout)
        self.assertEqual(result.stdout, '')

    def test_positive_cases_are_unsupported(self):
        for name, (source, token, line, column) in POSITIVE.items():
            expected = f"found '{token}' at line {line}, column {column}"
            for flags in SOLVE_FLAGS:
                with self.subTest(case=name, command='solve', flags=flags):
                    result = self.solve(source, *flags)
                    self.assertEqual(result.returncode, 3,
                                     result.stdout + result.stderr)
                    self.assertIn('floating-point', result.stderr)
                    self.assertIn(expected, result.stderr)
                    self.assertNoVerdict(result)
            with self.subTest(case=name, command='check'):
                result = self.check(source)
                self.assertEqual(result.returncode, 3,
                                 result.stdout + result.stderr)
                self.assertIn('floating-point', result.stderr)
                self.assertIn(expected, result.stderr)
                self.assertNoVerdict(result)

    def test_negative_cases_keep_parse_error(self):
        for name, source in NEGATIVE.items():
            for flags in SOLVE_FLAGS:
                with self.subTest(case=name, command='solve', flags=flags):
                    result = self.solve(source, *flags)
                    self.assertEqual(result.returncode, 2,
                                     result.stdout + result.stderr)
                    self.assertIn('parse error:', result.stderr)
                    self.assertNotIn('floating-point', result.stderr)
                    self.assertNoVerdict(result)
            with self.subTest(case=name, command='check'):
                result = self.check(source)
                self.assertEqual(result.returncode, 2,
                                 result.stdout + result.stderr)
                self.assertIn('parse error:', result.stderr)
                self.assertNotIn('floating-point', result.stderr)
                self.assertNoVerdict(result)

    def test_jsonl_error_event_is_typed_unsupported(self):
        source = POSITIVE['float_variable_declaration'][0]
        result = subprocess.run(
            [str(BIN), 'solve', '--report=jsonl-v1',
             str(self.write(source))],
            text=True, capture_output=True, timeout=60)
        events = [json.loads(line) for line in result.stdout.splitlines()]
        self.assertEqual(events[0]['event'], 'handshake')
        self.assertEqual(events[-1]['event'], 'error')
        self.assertEqual(events[-1]['kind'], 'unsupported')
        self.assertEqual(events[-1]['exit'], 3)
        self.assertIn('floating-point', events[-1]['message'])
        self.assertIsNone(
            next((e for e in events if e['event'] in ('terminal', 'solution')),
                 None), result.stdout)
        self.assertEqual(result.returncode, 3)

    def test_bare_parse_reports_unsupported_for_floats(self):
        result = subprocess.run(
            [str(BIN), str(self.write(POSITIVE['float_variable_declaration'][0]))],
            text=True, capture_output=True, timeout=60)
        self.assertEqual(result.returncode, 3)
        self.assertIn('floating-point', result.stderr)


if __name__ == '__main__':
    unittest.main()
