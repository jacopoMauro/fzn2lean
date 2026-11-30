#!/usr/bin/env python3
"""Tests for the differential harness's fixture extractor.

`extract_fixtures.py` is the only parser that turns the kernel-checked
conformance witnesses under `Tests/Semantics/` into the `fixture` block
`ValueOracle.lean` re-proves.  If it drifts, the oracle silently answers from a
stale block, so `--check` must fail whenever the block is out of date and the
harness must keep its documented coverage numbers.
"""

import importlib.util
import json
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PREDICATES = ROOT / "Tests/Upstream/Predicates"


def load_classes():
    """The harness's decidable-class module, imported without side effects."""
    spec = importlib.util.spec_from_file_location(
        "documented_findings", PREDICATES / "documented_findings.py")
    module = importlib.util.module_from_spec(spec)
    assert spec.loader is not None
    spec.loader.exec_module(module)
    return module


class _Arg:
    """The subset of the harness's `Val` dialect a JSON witness needs."""

    def __init__(self, kind, value):
        self.kind, self.value = kind, value


def val_of(kind: str, value):
    if kind in ("ints", "bools"):
        inner = "int" if kind == "ints" else "bool"
        return _Arg("array", [_Arg(inner, v) for v in value])
    if kind == "set":
        return _Arg("set", value)
    if kind == "int":
        return _Arg("int", value)
    if kind == "bool":
        return _Arg("bool", value)
    raise ValueError(kind)


class ExtractorTests(unittest.TestCase):
    def test_check_mode_reports_up_to_date(self):
        result = subprocess.run(
            [sys.executable, str(PREDICATES / "extract_fixtures.py"), "--check"],
            capture_output=True, text=True, cwd=str(ROOT))
        self.assertEqual(result.returncode, 0,
                         msg=result.stdout + result.stderr)
        self.assertIn("up to date", result.stdout + result.stderr)

    def test_every_upstream_row_names_a_known_name(self):
        """The postability table must not contain a name outside the shapes."""
        shapes = json.loads((PREDICATES / "predicate_shapes.json").read_text())
        upstream = json.loads((PREDICATES / "predicate_upstream.json").read_text())
        self.assertEqual(sorted(shapes), sorted(upstream))
        allowed = {"decomposition", "nofile", "rejected"}
        for name, how in upstream.items():
            self.assertIn(how, allowed, msg=f"{name}: {how}")

    def test_findings_name_a_class_the_harness_knows(self):
        findings = json.loads((PREDICATES / "documented_findings.json").read_text())
        classes = load_classes()
        for name, entry in findings.items():
            if name.startswith("_"):
                continue
            listed = entry["class"]
            listed = [listed] if isinstance(listed, str) else listed
            only = entry.get("class_only")
            only = [only] if isinstance(only, str) else list(only or [])
            # A finding names at least one decidable class, witnessed or
            # class-only (the latter is a shape exclusion with no separating
            # instance, recorded in `class_only`).
            self.assertTrue(listed or only, msg=name)
            self.assertTrue(classes.known_classes(name), msg=name)
            for one in listed + only:
                # No "any": every class is a decidable predicate, and a name
                # the class module does not know cannot have a finding.
                self.assertNotEqual(one, "any", msg=name)
                self.assertIn(one, classes.known_classes(name), msg=name)
            self.assertTrue(entry.get("why"), msg=name)
            self.assertIn("lean", entry)
            self.assertIn("minizinc", entry)

    def test_class_module_decides_the_recorded_witnesses(self):
        """A recorded witness object falls in one of its name's classes.

        `fzn_global_cardinality_low_up_closed` carries a `witness` (short
        cover); the other classes are exercised by the harness run itself.
        """
        findings = json.loads((PREDICATES / "documented_findings.json").read_text())
        classes = load_classes()
        checked = 0
        for name, entry in findings.items():
            if name.startswith("_") or entry.get("witness") is None:
                continue
            declared = entry["class"]
            declared = [declared] if isinstance(declared, str) else declared
            only = entry.get("class_only")
            declared += [only] if isinstance(only, str) else list(only or [])
            witness = entry["witness"]
            order = entry["args_order"]
            args = [val_of(kind, witness[key]) for kind, key
                    in zip(classes.SHAPE[name], order)]
            hit = classes.classify(name, args)
            if hit is None:
                # A class-only-only entry (no class has a separating witness)
                # records a boundary pin instead: every class is decided by the
                # predicates, and the witness sits inside a *class-only* class.
                only = entry.get("class_only")
                only = [only] if isinstance(only, str) else list(only or [])
                _witnessed, inside = classes.classify_all(name, args)
                self.assertTrue(inside, msg=name)
                self.assertTrue(set(inside) <= set(only), msg=name)
                checked += 1
                continue
            listed, _rewrite, rewritten = hit
            self.assertTrue(set(listed) <= set(declared), msg=name)
            self.assertEqual(len(rewritten), len(args), msg=name)
            checked += 1
        self.assertGreater(checked, 0)

    def test_a_surviving_negative_withholds_the_rewrite(self):
        """A rewrite must land inside LeanFzn's admitted contract.

        An `fzn_cumulative` instance with unequal lengths *and* a negative
        resource at a read position (`i < start.length`) keeps the negative
        through the trailing trim, so no inside-contract rewrite exists for
        it: `classify` must withhold the rewrite instead of claiming one.  A
        negative that sits only in the unread tail is trimmed away and the
        rewrite stands.
        """
        classes = load_classes()

        def instance(start, dur, res, cap):
            return [val_of("ints", start), val_of("ints", dur),
                    val_of("ints", res), val_of("int", cap)]

        surviving = instance([0], [1, 1], [-1, 1], 5)
        hit = classes.classify("fzn_cumulative", surviving)
        self.assertIsNotNone(hit)
        listed, how, rewritten = hit
        self.assertIn("negative duration or resource", listed)
        self.assertIn("unequal array lengths", listed)
        self.assertIsNone(how, msg="no inside-contract rewrite exists")
        self.assertEqual(rewritten, classes.args_of("fzn_cumulative", surviving))

        tail_only = instance([0], [1, 1], [1, -1], 5)
        hit = classes.classify("fzn_cumulative", tail_only)
        self.assertIsNotNone(hit)
        _listed, how, rewritten = hit
        self.assertEqual(how, "trailing")
        self.assertEqual(rewritten, ([0], [1], [1], 5))

    def test_machine_shorter_than_start_is_not_the_machine_class(self):
        """A `machine` array shorter than `start` is the length boundary.

        The decomposition reads `machine[i]` only for `i in index_set(start)`
        and LeanFzn's `cumulativesShapeB` requires
        `start.length <= machine.length`, so a shorter `machine` never
        reaches the machine-range class: the shape gate rejects the lengths
        and upstream's read is out of bounds.  The predicate must answer
        `False`, not raise.  A longer `machine` tail is unread on both sides
        and is not part of the class either.
        """
        classes = load_classes()
        shorter = [val_of("ints", [0, 1]), val_of("ints", [1, 1]),
                   val_of("ints", [1, 1]), val_of("ints", [1]),
                   val_of("ints", [5]), val_of("bool", True),
                   val_of("int", 1)]
        witnessed, extra = classes.classify_all("fzn_cumulatives", shorter)
        self.assertNotIn("machine outside the bound range", witnessed + extra)
        tail = [val_of("ints", [0]), val_of("ints", [1]), val_of("ints", [1]),
                val_of("ints", [1, 99]), val_of("ints", [5]),
                val_of("bool", True), val_of("int", 1)]
        witnessed, extra = classes.classify_all("fzn_cumulatives", tail)
        self.assertNotIn("machine outside the bound range", witnessed + extra)

    def test_the_length_class_is_named_for_the_longer_direction(self):
        """The cumulatives length class covers arrays longer than `start`.

        LeanFzn's gate admits arrays at least as long as `start` and rejects
        shorter ones; upstream decides the longer direction (it never reads
        the tails) and errors on the shorter one, so the shorter direction
        never reaches classification.  The recorded class is therefore the
        longer direction, and the class name, the predicate and the JSON's
        `class_only` list must agree on that.
        """
        classes = load_classes()
        known = classes.known_classes("fzn_cumulatives")
        self.assertIn("an array longer than start", known)
        self.assertNotIn("arrays shorter than start", known)
        longer = [val_of("ints", [0]), val_of("ints", [1, 2]),
                  val_of("ints", [1]), val_of("ints", [1]),
                  val_of("ints", [5]), val_of("bool", True),
                  val_of("int", 1)]
        witnessed, extra = classes.classify_all("fzn_cumulatives", longer)
        self.assertIn("an array longer than start", witnessed + extra)
        findings = json.loads(
            (PREDICATES / "documented_findings.json").read_text())
        self.assertIn("an array longer than start",
                      findings["fzn_cumulatives"]["class_only"])

    def test_the_closed_gcc_class_names_describe_the_condition(self):
        """The closed-variant cover class is longer-than-low *or* up.

        LeanFzn's `gccLowUpProp` requires `cover.length` to fit both bound
        arrays, so the class is the cover longer than `lower_bound` or
        `upper_bound`; the predicate, the class name and the helper's name
        must all say that.
        """
        classes = load_classes()
        known = classes.known_classes("fzn_global_cardinality_low_up_closed")
        self.assertIn("cover longer than lower_bound or upper_bound", known)
        self.assertNotIn("cover longer than a bound array", known)
        # Longer than `lower_bound` only is inside the class.
        low_only = [val_of("ints", [1]), val_of("ints", [1, 2]),
                    val_of("ints", [0]), val_of("ints", [1, 1])]
        witnessed, extra = classes.classify_all(
            "fzn_global_cardinality_low_up_closed", low_only)
        self.assertIn("cover longer than lower_bound or upper_bound",
                      witnessed + extra)

    def test_classify_and_classify_all_agree_on_every_witness(self):
        """`classify` is the single source of hits; `classify_all` splits it.

        For every recorded witness, the witnessed/class-only split must be a
        partition of `classify`'s hits and must agree with the JSON's
        `class`/`class_only` lists, which are the reviewed record.
        """
        findings = json.loads(
            (PREDICATES / "documented_findings.json").read_text())
        classes = load_classes()
        checked = 0
        for name, entry in findings.items():
            if name.startswith("_") or entry.get("witness") is None:
                continue
            order = entry["args_order"]
            witness = entry["witness"]
            args = [val_of(kind, witness[key]) for kind, key
                    in zip(classes.SHAPE[name], order)]
            hit = classes.classify(name, args)
            witnessed, extra = classes.classify_all(name, args)
            hits = list(hit[0]) if hit is not None else []
            self.assertEqual(set(witnessed) | set(extra), set(hits), msg=name)
            self.assertEqual(set(witnessed) & set(extra), set(), msg=name)
            listed = entry["class"]
            listed = [listed] if isinstance(listed, str) else listed
            only = entry.get("class_only")
            only = [only] if isinstance(only, str) else list(only or [])
            self.assertTrue(set(witnessed) <= set(listed), msg=name)
            self.assertTrue(set(extra) <= set(only), msg=name)
            checked += 1
        self.assertGreater(checked, 0)


class HarnessImportsTests(unittest.TestCase):
    def test_module_imports_without_side_effects(self):
        result = subprocess.run(
            [sys.executable, "-c",
             "import sys; sys.path.insert(0, %r); import differential_policy; "
             "print(differential_policy.decide({'compared': 1}))"
             % str(PREDICATES)],
            capture_output=True, text=True, cwd=str(ROOT))
        self.assertEqual(result.returncode, 0,
                         msg=result.stdout + result.stderr)
        self.assertIn("(0, [])", result.stdout)


if __name__ == "__main__":
    unittest.main()
