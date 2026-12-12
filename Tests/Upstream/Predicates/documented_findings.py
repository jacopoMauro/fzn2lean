#!/usr/bin/env python3
"""Decidable instance classes for the documented differential findings.

`documented_findings.json` records the predicates where LeanFzn's `fullInterpB`
and MiniZinc's pinned decomposition disagree, *and the class of instances* where
they disagree.  This module turns each class into a pure, testable predicate
over plain Python values, so the harness and the unit tests run exactly the same
code (no Lean, no MiniZinc).

Contract
--------
* Every class named in `documented_findings.json` has exactly one predicate in
  `CLASSES[name][class]`; an entry whose class is not there is a harness error
  (`ClassError`, non-zero exit), never a match.  There is no `"any"` class.
* `args_of(name, args)` bridges the harness's `Val` dialect to the plain tuple
  each predicate takes.  The harness only generates instances of the shape
  `predicate_shapes.json` declares, so a bridge miss is a generator bug and
  raises `ClassError` rather than counting as "outside the class".
* `classify(name, args)` returns `(class, rewrite_key, rewritten_args)` when the
  instance is inside a recorded class, else `None`.

Why a *rewrite* and not just a shape test
-----------------------------------------
"Inside the class" must be decidable without the oracle, yet anything else is a
*disagreement*.  A pure shape test would be too coarse: for `fzn_sum_set`
upstream reads `weights[j]` only for `j in index_set(values)`, so a longer
`weights` is unread, and LeanFzn's guard `len(values) <= len(weights)` holds
too -- the two sides agree there, and a class that claimed it would turn an
agreement into a "finding".  Each class is therefore stated as an *upstream
rewrite*: the instance must fall inside a recorded shape *and* its upstream
answer must equal the answer on the rewritten instance, which the harness checks
through the same oracle/MiniZinc comparison.  A witness whose rewrite disagrees
is a disagreement, so an ill-formed input is never accepted silently.

A rewrite is only *claimed* when it lands inside LeanFzn's admitted contract
(the per-name `CONTRACTS` predicates below): the rewritten instance must be
one LeanFzn itself decides without falling into a recorded class.  When no
such instance exists -- an `fzn_cumulative` call whose negative resource sits
at a read position survives every trim -- `classify` reports the classes and
withholds the rewrite (`rewrite` is `None`, the rewritten arguments are the
instance itself), because pretending to normalise it would be a false claim.

A class whose length relation has become a GC2 well-formedness gate keeps its
predicate as the value-level record but is no longer compared: the decoder
rejects the instance first and the harness reports it under `lean_malformed`.
The JSON entry's `gc2` field and the predicate docstrings name those classes.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Callable


class ClassError(Exception):
    """A documented finding whose class the harness cannot evaluate."""


# ---------------------------------------------------------------- rewrites
#
# Each rewrite maps an instance inside a recorded class onto one inside
# LeanFzn's admitted contract, using a fact about where upstream reads the
# arrays (`PackSched.lean`, `Sched2.lean`, `SetMath.lean`, MiniZinc 2.11.0's
# `share/minizinc/std`):
#
# * `trailing` -- upstream reads `duration[i]` / `resource[i]` / `machine[i]`
#   only for `i in index_set(start)`, so entries past `start.length` are
#   unreachable and the answer cannot depend on them.
# * `empty_tasks` -- an empty `start` makes upstream's task set empty for every
#   other array, so the answer cannot depend on the other arrays.

def _trailing(args: tuple) -> tuple:
    *arrays, last = args
    n = len(arrays[0])
    return tuple(a[:n] if isinstance(a, list) else a for a in arrays) + (last,)


def _empty_tasks(args: tuple) -> tuple:
    return tuple([] if isinstance(a, list) else a for a in args)


# ---------------------------------------------------- admitted contracts
#
# A rewrite is claimed only when the rewritten instance lands inside LeanFzn's
# admitted contract for the name, so `classify` never pretends to normalise an
# instance no admitted form exists for.  Each predicate below transcribes the
# shape gates of the corresponding Lean definition:
#
# * `fzn_cumulative` -- `cumulativeProp` (`PackSched.lean`): equal lengths,
#   nonnegative durations and resources, and (no selected task ->
#   `start.length = 0` or `0 <= capacity`).
# * `fzn_cumulatives` -- `cumulativesShapeB` (`Sched2.lean`): the other arrays
#   at least as long as `start`, and every task's normalised machine number in
#   `1..len(bound)`.
# * `fzn_sum_set` -- `sumSetProp` (`SetMath.lean`):
#   `values.length <= weights.length`.


def _cumulative_admitted(args: tuple) -> bool:
    start, dur, res, cap = args
    if len(start) != len(dur) or len(start) != len(res):
        return False
    if any(d < 0 for d in dur) or any(r < 0 for r in res):
        return False
    if not any(dur[i] > 0 and res[i] > 0 for i in range(len(start))):
        return not start or cap >= 0
    return True


def _cumulatives_admitted(args: tuple) -> bool:
    start, dur, res, machine, bound, _is_upper, min_machine = args
    if min(len(dur), len(res), len(machine)) < len(start):
        return False
    return all(1 <= machine[i] - min_machine + 1 <= len(bound)
               for i in range(len(start)))


def _sum_set_admitted(args: tuple) -> bool:
    values, weights, _selected, _total = args
    return len(values) <= len(weights)


CONTRACTS: dict[str, Callable[[tuple], bool]] = {
    "fzn_cumulative": _cumulative_admitted,
    "fzn_cumulatives": _cumulatives_admitted,
    "fzn_sum_set": _sum_set_admitted,
}


# ------------------------------------------------------------ class checks
#
# `in_class` is the decidable shape test; `rewrite` names the inside-contract
# instance every member normalises to.  The harness reports a class instance as
# a finding whatever the verdicts are, so an agreement inside the class is a
# reported result too, not a silent pass.

def _cumulative_tail(args: tuple) -> bool:
    """A `duration`/`resource` array whose length differs from `start`.

    This is the value-level record of the disagreement: LeanFzn's
    `cumulativeProp` requires equal lengths and answers false, while the std
    decomposition reads `duration[i]`/`resource[i]` only for
    `i in index_set(start)` and can answer sat on a short array (the V2 run
    of 2026-12-04 found `start = [1], duration = [], resource = [0]` sat
    under `-G std`).  Since C1 the equal-length relation is a GC2 gate
    (`packSchedDecodes`), so these instances are rejected as malformed
    before the harness compares them and are reported under
    `lean_malformed`; the predicate stays as the reviewed record and is
    exercised by the fixture tests.
    """
    return len(args[0]) != len(args[1]) or len(args[0]) != len(args[2])


def _cumulative_sign(args: tuple) -> bool:
    return any(d < 0 for d in args[1]) or any(r < 0 for r in args[2])


def _cumulative_empty_neg(args: tuple) -> bool:
    return not args[0] and args[3] < 0


def _cumulatives_tail(args: tuple) -> bool:
    """A `duration`/`resource`/`machine` array longer than `start`.

    Upstream iterates only over `index_set(start)`, so the tail cannot change
    its answer, and LeanFzn's `cumulativesShapeB` admits arrays at least as
    long as `start` (`start.length <= duration.length` etc.), so it decides
    the same prefix.  The *shorter* direction never reaches classification:
    LeanFzn's gate rejects the lengths and upstream's read is out of bounds
    (the run reports an `upstream_shape` skip), so the recorded class is the
    longer direction -- the boundary the harness reports on.
    """
    return len(args[0]) < max(len(args[1]), len(args[2]), len(args[3]))


def _cumulatives_machine(args: tuple) -> bool:
    """A task's machine number falls outside `1..len(bound)` (class-only).

    LeanFzn normalises `machine[i]` to `machine[i] - min_machine + 1` and gates
    on `1 <= machine[i] <= bound.length` (`cumulativesShapeB`); upstream's
    documented decomposition has no such gate, so a machine past the bound
    array is decided from whatever the decomposition reads.  Both sides read
    `machine[i]` only for `i < start.length` -- the decomposition iterates
    over `Tasks = index_set(start)` (`fzn_cumulatives_decomp.mzn`) and the
    Lean gate scans the same range -- so only those positions are tested: an
    out-of-range number in a longer `machine` tail is unread on both sides
    and is not part of this class.  A `machine` shorter than `start` never
    reaches this class either: LeanFzn's shape gate rejects the lengths and
    upstream's read is out of bounds, so the instance belongs to the
    array-length boundary instead.
    """
    start, machine, bound, min_machine = args[0], args[3], args[4], args[6]
    if len(machine) < len(start):
        return False
    return any(not 1 <= int(machine[i]) - int(min_machine) + 1 <= len(bound)
               for i in range(len(start)))


def _cumulatives_resource_over_bound(args: tuple) -> bool:
    """A task's resource exceeds the *positional* entry of `bound` (class-only).

    LeanFzn requires `resource[i] <= bound[i]` for each task
    `i < start.length` (G26, `cumulativesShapeB` composed with the
    per-event capacity check); the documented decomposition posts only the
    per-machine capacity sum and never relates a task's resource to `bound`.
    The index is the *task* index, the same as `start`, `duration`, `resource`
    and the normalised `machine`; `min_machine` only shifts the machine values
    and never indexes this pair.  (Probed against `sched2InterpB`:
    `resource = [3], bound = [2, 3]` is rejected, `resource = [4], bound =
    [9, 3]` is accepted, and `resource = [10], bound = [2, 9]` is rejected.)
    A `bound` shorter than the task range has no positional entry for the
    tasks past its end, so those tasks are not part of this class (the
    `resource[i]`/`bound[i]` pair does not exist); the instance belongs to
    the machine or length boundary instead.
    """
    start, duration, resource = args[0], args[1], args[2]
    machine, bound = args[3], args[4]
    if not bound:
        return False
    for i in range(min(len(start), len(resource), len(bound))):
        if resource[i] > bound[i]:
            return True
    return False


def _cumulatives_decomp_machine(args: tuple) -> bool:
    """A task's machine number falls outside `1..len(bound)` (class-only).

    The decomposition form has no `min_machine` argument: LeanFzn reads the
    machine numbers 1-based and gates on `1 <= machine[i] <= bound.length`
    (`cumulativesShapeB` via `cumulativesProp`), while the std
    `fzn_cumulatives_decomp.mzn` posts one `cumulative` per machine in
    `index_set(bound)` and leaves a task on any other machine unconstrained.
    Only `i < start.length` is read on both sides, as for `fzn_cumulatives`.
    """
    start, machine, bound = args[0], args[3], args[4]
    if len(machine) < len(start):
        return False
    return any(not 1 <= int(machine[i]) <= len(bound)
               for i in range(len(start)))


def _seq_precede_all_negative(args: tuple) -> bool:
    """A nonempty array whose values are all negative.

    The documented sentence ("i precedes i+1 for all positive i") is vacuous
    here and LeanFzn answers true (GC1, GC4).  The std decomposition declares
    `H` over `lb_array(xs)..ub_array(xs)` but assigns `H[f] = max(xs[f], 0)`,
    and `0` is outside that range when every value is negative, so std
    answers unsat (`specification/bug_minizinc.md`, item 4).
    """
    xs = args[0]
    return bool(xs) and max(xs) < 0


def _set_le_reif_empty_false(args: tuple) -> bool:
    """`set_le_reif({}, t, false)`.

    `{}` is the least set in the documented order (G5), so `{} <= t` holds
    and `b` must be true; LeanFzn answers false for `b = false`.  The std
    `nosets.mzn` body starts `if ub(s) = {} then true`, which drops `b`, so
    std answers sat (`specification/bug_minizinc.md`, item 8).
    """
    s, _t, b = args
    return not s and b is False


def _bin_packing_assumption(args: tuple) -> bool:
    """`fzn_bin_packing(c, bin, w)` with a nonempty `bin` and a negative
    capacity or weight.

    The handbook states the sentence under "Assumptions: forall i,
    w[i] >= 0; c >= 0" and `binPackingProp` keeps both as conjuncts, so
    LeanFzn answers false.  The FlatZinc-level std decomposition does not
    check them (only the `bin_packing` wrapper asserts them).
    """
    capacity, bins, weights = args
    return bool(bins) and (capacity < 0 or any(w < 0 for w in weights))


def _sum_set_tail(args: tuple) -> bool:
    return len(args[0]) < len(args[1])


def _geost_single_object_bad_kind(args: tuple) -> bool:
    """`fzn_geost` with one object whose `kind` has no `shape` entry.

    LeanFzn's `geostGates` requires every `kind[o]` to be in
    `1..shape.length`, because the rectangle set `shape[kind[o]]` must exist.
    Upstream's `fzn_geost.mzn` only reads `shape[kind[o]]` inside the
    object-pair loop; a single object makes that loop vacuous, so the
    out-of-range kind is never looked up and the model is satisfiable.
    """
    _k, _rs, _ro, shape, _xs, kind = args
    return len(kind) == 1 and not (1 <= kind[0] <= len(shape))


def _geost_bb_no_objects_short_bounds(args: tuple) -> bool:
    """`fzn_geost_bb` with no objects and fewer than `k` bound entries.

    LeanFzn's `geostBbGates` (`Sched2.lean`) requires
    `k <= lower_bound.length` and `k <= upper_bound.length` unconditionally.
    Upstream's `fzn_geost_bb.mzn` posts the bounds inside
    `forall (o in OBJECTS)`, where `OBJECTS = index_set(kind)`; when `kind` is
    empty that loop is vacuous, the bounds are never read, and the model is
    satisfiable.  The `fzn_geost` conjunct is also vacuous for the same
    reason, so LeanFzn's false is a fail-closed over-rejection on this shape.
    """
    k, _rs, _ro, _shape, _xs, kind, lower, upper = args
    return not kind and (len(lower) < k or len(upper) < k)


def _link_set_out_of_range(args: tuple) -> bool:
    """`s` has a possible value outside `1..#bs`.

    The handbook's shape condition ("the index set of `bs` must be a
    superset of the possible values of `s`") is a GC1 conjunct in
    `linkSetBoolsProp`: LeanFzn answers false, while the std decomposition
    ignores set elements that no `bs` position names.  The class requires
    the std representation conjunct to hold as well, because when it fails
    both sides answer false and there is no divergence to record.
    """
    s, bs = args
    out_of_range = any(not (1 <= x <= len(bs)) for x in s)
    represented = all(bs[i] == ((i + 1) in s) for i in range(len(bs)))
    return out_of_range and represented


# Classes reported as findings but with no checked witness in
# `documented_findings.json`, because the difference they record cannot be
# separated from the pinned solver's own rewrite (or is an instance *shape*
# exclusion, not a semantic difference).  They stay decidable and reported; the
# JSON names them in `class_only` instead of in `class`, and `why` says why.
# Which classes those are is the JSON's call (the reviewed record):
# `class_only(name)` below reads the JSON's `class_only` lists, so the module
# and the table cannot drift apart.


CLASSES: dict[str, dict[str, tuple[Callable[[tuple], bool], str]]] = {
    "fzn_cumulative": {
        # LeanFzn: an empty task set with a negative capacity is rejected;
        # upstream accepts any array shape once `index_set(start)` is empty.
        # Class-only: the pinned solver accepts it too, so no witness can show
        # the *documented* decomposition differing (see the JSON's
        # `class_only` list and its `why`).
        "empty task set with negative capacity": (_cumulative_empty_neg,
                                                  "empty_tasks"),
        # LeanFzn: `0 <= d` and `0 <= r` for every entry (SC-16).
        "negative duration or resource": (_cumulative_sign, "trailing"),
        # LeanFzn: `start.length = dur.length = res.length`; the equality is
        # a GC2 gate since C1, so the class is reported as `lean_malformed`
        # rather than compared.  The predicate stays as the value-level
        # record (upstream reads `duration[i]` only for
        # `i in index_set(start)` and accepts a longer array; SC-16).
        "unequal array lengths": (_cumulative_tail, "trailing"),
    },
    "fzn_cumulatives": {
        # All three classes are *class-only* (the JSON's `class_only` lists
        # them and its `why` records why there is no separating witness):
        # probed against the pinned backends, the documented decomposition
        # answers the same way as LeanFzn on every instance that decides.  The
        # predicates stay because `classify` evaluates every class of the
        # name and the harness reports the badge from the JSON's lists.
        "an array longer than start": (_cumulatives_tail, "trailing"),
        "machine outside the bound range": (_cumulatives_machine, "trailing"),
        "resource above the machine bound": (_cumulatives_resource_over_bound,
                                             "trailing"),
    },
    "fzn_cumulatives_decomp": {
        "machine outside the bound range": (_cumulatives_decomp_machine,
                                            "immutable"),
    },
    "fzn_seq_precede_chain_int": {
        # Upstream defect (GC1): LeanFzn's reading is the documented one.
        "all values negative": (_seq_precede_all_negative, "immutable"),
    },
    "set_le_reif": {
        # Upstream defect (GC1): LeanFzn's reading is the documented one.
        "empty first set with b false": (_set_le_reif_empty_false,
                                         "immutable"),
    },
    "fzn_bin_packing": {
        # A call outside the documented contract (GC1), not an upstream
        # defect: LeanFzn keeps the stated assumptions.
        "documented assumption violated": (_bin_packing_assumption,
                                           "immutable"),
    },
    "fzn_sum_set": {
        # `sumSetProp`: `values.length <= weights.length`; upstream reads
        # `weights[j]` for `j in index_set(values)` and ignores a longer
        # `weights` (SC-18).
        "weights longer than values": (_sum_set_tail, "trailing"),
    },
    "fzn_geost": {
        # `geostGates` requires a `shape` entry for every object; upstream
        # reads `shape[kind[o]]` only inside the `o1 < o2` pair loop, which
        # is vacuous for a single object.  The witnessed instance separates
        # the two readings (`lean = false`, upstream `sat`).
        "single object with out-of-range kind":
            (_geost_single_object_bad_kind, "immutable"),
    },
    "fzn_geost_bb": {
        # `geostBbGates` requires `k`-long bounds even when there is no
        # object to bound; upstream's `forall (o in OBJECTS)` never reads
        # them.  Class-only would be wrong: the witness below separates the
        # two readings (`lean = false`, upstream `sat`).
        "no objects with short bounds": (_geost_bb_no_objects_short_bounds,
                                         "immutable"),
    },
    "fzn_link_set_to_booleans": {
        # The GC1 conjunct: the handbook requires the index set of `bs` to be
        # a superset of the possible values of `s`; the std decomposition
        # loops over `index_set(bs)` only and ignores an out-of-range set
        # element.  LeanFzn answers false, so the separating instances are
        # exactly the ones where the std representation conjunct also holds.
        "set outside 1..#bs": (_link_set_out_of_range, "immutable"),
    },
}


# The class-only split comes from the reviewed table (`class_only` below reads
# `documented_findings.json`), so there is no second registry to drift: the
# predicates live in `CLASSES`, the witnessed/class-only badge in the JSON.


# ------------------------------------------ bridge from the instance dialect

SHAPE: dict[str, list[str]] = {
    "fzn_cumulative": ["ints", "ints", "ints", "int"],
    "fzn_cumulatives": ["ints", "ints", "ints", "ints", "ints", "bool", "int"],
    "fzn_cumulatives_decomp": ["ints", "ints", "ints", "ints", "ints", "bool"],
    "fzn_seq_precede_chain_int": ["ints"],
    "set_le_reif": ["set", "set", "bool"],
    "fzn_bin_packing": ["int", "ints", "ints"],
    "fzn_sum_set": ["ints", "ints", "set", "int"],
    "fzn_geost": ["int", "ints", "ints", "sets", "ints", "ints"],
    "fzn_geost_bb": ["int", "ints", "ints", "sets", "ints", "ints",
                     "ints", "ints"],
    "fzn_link_set_to_booleans": ["set", "bools"],
}


def _plain(a):
    """One `Val` -> plain Python value (lists for arrays, frozenset for sets)."""
    if a.kind == "int":
        return int(a.value)
    if a.kind == "bool":
        return bool(a.value)
    if a.kind == "set":
        return frozenset(int(x) for x in a.value)
    if a.kind == "array":
        out = []
        for v in a.value:
            if v.kind == "int":
                out.append(int(v.value))
            elif v.kind == "bool":
                out.append(bool(v.value))
            else:
                raise ClassError(
                    f"array element is {v.kind!r}, not int or bool")
        return out
    if a.kind == "setarray":
        out = []
        for v in a.value:
            if v.kind != "set":
                raise ClassError(
                    f"set array element is {v.kind!r}, not a set")
            out.append(frozenset(int(x) for x in v.value))
        return out
    raise ClassError(f"unsupported argument kind {a.kind!r}")


def args_of(name: str, args) -> tuple:
    """Plain values for `args` in the shape `predicate_shapes.json` declares.

    The harness validates arity and kinds against the shape table before it
    calls an oracle, so any mismatch here is a generator bug: raise, do not
    guess (a guess would silently move a witness between classes).
    """
    expected = SHAPE.get(name)
    if expected is None:
        raise ClassError(f"{name} has no recorded finding class")
    if len(args) != len(expected):
        raise ClassError(f"{name}: {len(args)} arguments, shape has "
                         f"{len(expected)}")
    return tuple(_plain(a) for a in args)


def classify(name: str, args) -> tuple[tuple, str | None, tuple] | None:
    """`(class_keys, rewrite, rewritten plain args)` when `args` is in a class.

    `class_keys` is every class of `name` the instance falls in (a negative
    duration *and* a shorter array is both classes, and reports both).
    `rewrite` is `None` when no inside-contract rewrite exists for the
    instance: the rewritten arguments are then the instance itself, because
    claiming a normalisation that does not land inside LeanFzn's admitted
    contract (`CONTRACTS`) would be false.
    """
    table = CLASSES.get(name)
    if table is None:
        return None
    plain = args_of(name, args)
    hits = [(cls, how) for cls, (in_class, how) in table.items()
            if in_class(plain)]
    if not hits:
        return None
    # The table order picks the rewrite: the specific class (empty task set)
    # precedes the general ones, so an instance in both normalises the same way
    # in either direction.  An unknown rewrite is a harness error.
    how = hits[0][1]
    if how == "immutable":
        # No inside-the-contract instance exists to compare against: the class
        # is the whole recorded finding (the old GCC branches).
        rewritten = plain
    elif how == "trailing":
        rewritten = _trailing(plain)
    elif how == "empty_tasks":
        rewritten = _empty_tasks(plain)
    else:  # pragma: no cover - `CLASSES` names the only rewrites
        raise ClassError(f"{name}: unknown rewrite {how!r}")
    contract = CONTRACTS.get(name)
    if contract is not None and how != "immutable" \
            and not contract(rewritten):
        # The rewrite does not land inside LeanFzn's admitted contract (a
        # negative duration or resource survives the trailing trim, or a
        # machine number stays past the bound array): the instance is in its
        # classes but not rewritable, and pretending otherwise would be a
        # false claim.  Report the classes, withhold the rewrite.
        return tuple(cls for cls, _ in hits), None, plain
    return tuple(cls for cls, _ in hits), how, rewritten


def known_classes(name: str) -> set[str]:
    """The classes a finding for `name` may use (the self-check's source).

    A class is *usable* when it has a decidable predicate; the witnessed /
    class-only distinction is about the JSON's `class` vs `class_only` lists,
    not about which predicates exist.
    """
    return set(CLASSES.get(name, {}))


def class_only(name: str) -> set[str]:
    """Classes of `name` that are reported but carry no checked witness.

    The reviewed record is `documented_findings.json` (its `class_only`
    lists); this reads it so the module's split and the table cannot drift
    apart.  A name with no entry, or an unreadable table, has none.
    """
    path = Path(__file__).with_name("documented_findings.json")
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return set()
    entry = data.get(name)
    if not isinstance(entry, dict):
        return set()
    only = entry.get("class_only")
    return {only} if isinstance(only, str) else set(only or [])


def classify_all(name: str, args) -> tuple[list[str], list[str]]:
    """`(witnessed classes, class-only classes)` of `name` for `args`.

    `classify` is the single source of hits: it evaluates every class of the
    name (witnessed or class-only), and this function only splits its hits
    by the class-only registry (`class_only`, the JSON's reviewed lists), so
    the two views cannot disagree about which classes an instance hits.  A
    class in both lists is an error the harness's `check_findings` reports,
    never a silent badge.
    """
    hit = classify(name, args)
    hits = list(hit[0]) if hit is not None else []
    only = class_only(name)
    witnessed = [cls for cls in hits if cls not in only]
    extra = [cls for cls in hits if cls in only]
    return witnessed, extra
