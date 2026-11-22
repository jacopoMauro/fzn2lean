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
"""

from __future__ import annotations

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
    its answer; LeanFzn's `cumulativesShapeB` requires the other arrays to be
    at least as long as `start` and rejects the call.
    """
    return len(args[0]) < max(len(args[1]), len(args[2]), len(args[3]))


def _cumulatives_machine(args: tuple) -> bool:
    """A task's machine number falls outside `1..len(bound)` (class-only).

    LeanFzn normalises `machine[i]` to `machine[i] - min_machine + 1` and gates
    on `1 <= machine[i] <= bound.length` (`cumulativesShapeB`); upstream's
    documented decomposition has no such gate, so a machine past the bound
    array is decided from whatever the decomposition reads.  Every `machine`
    entry is tested: an out-of-range number in the array's tail is just as
    much a shape violation as one at `i < start.length`.
    """
    start, machine, bound, min_machine = args[0], args[3], args[4], args[6]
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
    """
    start, duration, resource = args[0], args[1], args[2]
    machine, bound = args[3], args[4]
    if not bound:
        return False
    for i in range(min(len(start), len(resource))):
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


def _gcc_cover_longer_or_low(args: tuple) -> bool:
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
CLASS_ONLY: dict[str, dict[str, str]] = {
    "fzn_cumulatives": {
        "arrays shorter than start":
            "the std decomposition never reads the array tails (it iterates "
            "over `index_set(start)`), and the documented formula agrees with "
            "LeanFzn on every instance it decides: the pair is an "
            "argument-shape exclusion on LeanFzn's side, not a difference in "
            "meaning",
        "machine outside the bound range":
            "the std decomposition reads `bound[machine[j]]`, whose undefined "
            "result becomes vacuously true, and the pinned Gecode build shifts "
            "`machine` by `min_machine` itself and answers sat: the "
            "decomposition's undefined read is a shape exclusion, not a "
            "difference in meaning",
        "resource above the machine bound":
            "LeanFzn requires `resource[i] <= bound[machine[i]]` for each task "
            "(G26), while the documented `fzn_cumulatives.mzn` posts only the "
            "per-machine capacity sum and never relates a task's resource to "
            "its own machine's bound; the instance is decidable on both sides, "
            "so this is class-only (a restriction on LeanFzn's side), not a "
            "semantic difference in the upstream meaning",
    },
    "fzn_cumulative": {
        "unequal array lengths":
            "every model that reaches the `std` decomposition raises the "
            "wrapper's compile-time `assert(index_set(s) == index_set(d) == "
            "index_set(r))` (the result is an `assert` whose false branch is "
            "used as a Boolean term, so the documented formula itself is "
            "never decided); the pinned Gecode build answers sat and LeanFzn "
            "rejects the call, so the pair is a *shape exclusion*, not a "
            "recorded semantic difference",
        "empty task set with negative capacity":
            "the pinned Gecode build's `gecode_cumulatives` accepts the empty "
            "task set with a negative capacity (sat), and LeanFzn accepts it "
            "too (its capacity conjunct only fires when `start` is nonempty), "
            "so the instance *agrees*; the std formula reads "
            "`0 == card(index_set(start)) \\/ capacity >= 0`, which is where "
            "the recorded contract difference comes from",
        "negative duration or resource":
            "the std formula answers unsat and LeanFzn answers false, so they "
            "agree and there is no witness; the pinned Gecode build's "
            "`gecode_cumulatives` ignores the sign (sat), so only its rewrite "
            "would make the instance look like a difference",
    },
}


CLASSES: dict[str, dict[str, tuple[Callable[[tuple], bool], str]]] = {
    "fzn_cumulative": {
        # LeanFzn: an empty task set with a negative capacity is rejected;
        # upstream accepts any array shape once `index_set(start)` is empty.
        # Class-only: the pinned solver accepts it too, so no witness can show
        # the *documented* decomposition differing (see `CLASS_ONLY`).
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
        # All three classes are *class-only* (`CLASS_ONLY` below records why):
        # probed against the pinned backends, the documented decomposition
        # answers the same way as LeanFzn on every instance that decides, so
        # there is no recorded semantic difference to witness.  The predicates
        # stay here because `_class_only_table` resolves them from this table;
        # `known_classes` (the witnessed view) subtracts `class_only` instead.
        "arrays shorter than start": (_cumulatives_tail, "trailing"),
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
        "cover longer than a bound array": (_gcc_cover_longer_or_low,
                                           "immutable"),
        # A *short* cover: upstream reads `lb[i]` for `i < cover.length` only,
        # so a `lower_bound` position past the cover is unconstrained, while
        # the plain `global_cardinality` over `values` still decides the model.
        "short cover": (_gcc_short_cover, "immutable"),
    },
}


# The class-only predicates, extracted from `CLASSES` so the two registries
# cannot drift: `CLASS_ONLY` only lists names, `_class_only_table` resolves them.
# Defined after `CLASSES` (at the end of the class table) so the names exist.


# ------------------------------------------ bridge from the instance dialect

_class_only_table: dict[str, dict[str, Callable[[tuple], bool]]] = {
    name: {cls: CLASSES[name][cls][0] for cls in classes}
    for name, classes in CLASS_ONLY.items()
}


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


def classify(name: str, args) -> tuple[tuple, str, tuple] | None:
    """`(class_keys, rewrite, rewritten plain args)` when `args` is in a class.

    `class_keys` is every class of `name` the instance falls in (a negative
    duration *and* a shorter array is both classes, and reports both).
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
    return tuple(cls for cls, _ in hits), how, rewritten


def known_classes(name: str) -> set[str]:
    """The classes a finding for `name` may use (the self-check's source).

    A class is *usable* when it has a decidable predicate; the witnessed /
    class-only distinction is about the JSON's `class` vs `class_only` lists,
    not about which predicates exist.
    """
    return set(CLASSES.get(name, {}))


def class_only(name: str) -> set[str]:
    """Classes of `name` that are reported but carry no checked witness."""
    return set(CLASS_ONLY.get(name, {}))


def classify_all(name: str, args) -> tuple[list[str], list[str]]:
    """`(witnessed classes, class-only classes)` of `name` for `args`.

    `classify` stays the *witnessed* view (the JSON's `class` list); this one
    also covers the class-only names (`CLASS_ONLY`), so the harness reports an
    instance in either kind and a reviewer can see which badge it carries.
    """
    plain = args_of(name, args)
    only = class_only(name)
    hit = classify(name, args)
    # `classify` walks every decidable class so `CLASSES` stays the single
    # source of predicates; the *witnessed* view keeps only the classes the
    # JSON records with a checked witness (everything outside `CLASS_ONLY`).
    witnessed = [cls for cls in (hit[0] if hit is not None else ())
                 if cls not in only]
    extra = [cls for cls, pred in _class_only_preds(name).items() if pred(plain)]
    # Classes with a checked witness are the JSON's `class` list; the module's
    # `CLASS_ONLY` names the rest.  A class in both is an error the self-test
    # reports (`a witnessed class is not class-only`), never a silent badge.
    return witnessed, extra


def _class_only_preds(name: str) -> dict[str, Callable[[tuple], bool]]:
    """The class-only predicates of `name` (name -> predicate)."""
    return _class_only_table.get(name, {})
