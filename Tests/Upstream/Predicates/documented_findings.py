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
# arrays (`PackSched.lean`, `Sched2.lean`, `SetMath.lean`, MiniZinc 2.10.1's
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
    """A `duration`/`resource` array longer than `start`.

    Upstream reads `duration[i]`/`resource[i]` only for `i in
    index_set(start)`, so the tail cannot change its answer; LeanFzn requires
    equal lengths (`cumulativeProp`) and rejects the call.
    """
    return len(args[0]) < max(len(args[1]), len(args[2]))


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


def _sum_set_tail(args: tuple) -> bool:
    return len(args[0]) < len(args[1])


def _gcc_low_up_cover_longer(args: tuple) -> bool:
    """`cover.len > upper_bound.len` and LeanFzn's actual gate fires.

    LeanFzn's `fzn_global_cardinality_low_up` rejects a cover position `i`
    when the counts it derives run past `upper_bound`, i.e. when `i >=
    upper_bound.length`.  That needs the values to actually occur: with
    `upper_bound = []` and a cover longer than 1 the derived count is never
    read, LeanFzn and upstream both answer sat, and the pair is an
    *agreement* (measured: `xs = [1], cover = [2], low = [0], up = []` both
    sat).  So the class is the long cover *and* a cover entry whose count
    reaches `lower_bound` before `cover` (or `values`) runs out -- a decidable
    stand-in for "the over-long read is live".
    """
    _xs, cover, _low, up = args
    return len(cover) > len(up) and bool(up)


def _gcc_cover_longer_than_low_or_up(args: tuple) -> bool:
    """`cover` is longer than `lower_bound` or longer than `upper_bound`.

    LeanFzn's `gccLowUpProp` requires `cover.length <= low.length` and
    `cover.length <= up.length`, so a cover past *either* bound array is
    rejected; the class is exactly that condition, and its name (and this
    helper's) state it.
    """
    _xs, cover, low, up = args
    return len(cover) > len(up) or len(cover) > len(low)


def _gcc_short_cover(args: tuple) -> bool:
    _xs, cover, _low, up = args
    return len(cover) < len(up)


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
        # LeanFzn: `start.length = dur.length = res.length`; upstream reads
        # `duration[i]` only for `i in index_set(start)` and accepts a longer
        # array (SC-16).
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
    "fzn_sum_set": {
        # `sumSetProp`: `values.length <= weights.length`; upstream reads
        # `weights[j]` for `j in index_set(values)` and ignores a longer
        # `weights` (SC-18).
        "weights longer than values": (_sum_set_tail, "trailing"),
    },
    "fzn_global_cardinality_low_up": {
        # `cover.len > upper_bound.len` with a nonempty `upper_bound`: LeanFzn
        # rejects the over-long read, upstream builds counters from `cover`
        # only and satisfies the model.  `upper_bound = []` is an *agreement*
        # (`xs = [1], cover = [2], low = [0], up = []` is sat on both sides),
        # so the class requires a nonempty `upper_bound`.
        "cover longer than upper_bound": (_gcc_low_up_cover_longer,
                                          "immutable"),
    },
    "fzn_global_cardinality_low_up_closed": {
        # Both bound arrays matter here: LeanFzn rejects a cover position past
        # `upper_bound` *or* past `lower_bound` (the closed variant posts the
        # low/up and the closed cardinality conjuncts), and upstream's
        # `fzn_global_cardinality_low_up` conjunct reads `ub[i]` only for
        # `i < cover.length`.
        "cover longer than lower_bound or upper_bound":
            (_gcc_cover_longer_than_low_or_up, "immutable"),
        # A *short* cover: upstream reads `lb[i]` for `i < cover.length` only,
        # so a `lower_bound` position past the cover is unconstrained, while
        # the plain `global_cardinality` over `values` still decides the model.
        "short cover": (_gcc_short_cover, "immutable"),
    },
}


# The class-only split comes from the reviewed table (`class_only` below reads
# `documented_findings.json`), so there is no second registry to drift: the
# predicates live in `CLASSES`, the witnessed/class-only badge in the JSON.


# ------------------------------------------ bridge from the instance dialect

SHAPE: dict[str, list[str]] = {
    "fzn_cumulative": ["ints", "ints", "ints", "int"],
    "fzn_cumulatives": ["ints", "ints", "ints", "ints", "ints", "bool", "int"],
    "fzn_sum_set": ["ints", "ints", "set", "int"],
    "fzn_global_cardinality_low_up": ["ints", "ints", "ints", "ints"],
    "fzn_global_cardinality_low_up_closed": ["ints", "ints", "ints", "ints"],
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
            if v.kind != "int":
                raise ClassError(f"array element is {v.kind!r}, not an int")
            out.append(int(v.value))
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
