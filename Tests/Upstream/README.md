# Per-predicate differential testing (W5)

`Tests/Upstream/Predicates/differential.py` asks, for as many admitted
`fullCheckableNames` predicates as the pinned MiniZinc 2.10.1 standard library
can post, whether LeanFzn's `fullInterpB` and the upstream *decomposition* agree
on the same ground arguments.

## How a comparison works

1. The harness generates small ground instances (scalars in about −3..3,
   arrays of length 0..3, sets over a small universe) plus the edge cases the
   plan lists (empty arrays, mismatched lengths, duplicates, invalid indices).
2. LeanFzn's answer comes from the value oracle
   `Tests/Upstream/Predicates/ValueOracle.lean` (built as
   `tests_upstream_values`), which calls the real `fullInterpB` and replays
   kernel-checked witness fixtures.
3. MiniZinc's answer comes from posting the predicate **through its own
   standard decomposition**: the generated model `include`s `<name>.mzn` and
   calls the predicate on fully ground parameters, so MiniZinc's library — not
   a Gecode propagator that happens to share the name — decides it.
4. Each run writes `report.json` with the seed, per-name counts, wall time and
   the first witnesses.

## Exit policy

A run **fails** on any of: a missing tool, an unreadable table, an empty
comparison set, a disagreement, a MiniZinc error/timeout/crash, a Lean-side
answer missing for a generated instance, or a documented finding without
`--allow-documented`.  `--self-test` exercises those paths (13 cases) without
needing Lean or MiniZinc; `Tests/Audits/test_differential_policy.py` pins the
policy and `Tests/Audits/test_differential_fixtures.py` pins the extractor.

## Modes

| Mode | Command | Budget |
| --- | --- | --- |
| quick (gate) | `python3 Tests/Upstream/Predicates/differential.py --quick --instances 4 --budget-s 240 --allow-documented` | ≈ 50 s, ≤ 5 min |
| full (manual) | `python3 Tests/Upstream/Predicates/differential.py --instances 25 --budget-s 1500` | ≈ 15 min, ≤ 30 min |
| one family | `--predicate fzn_cumulative --instances 20` | seconds |

`audits/run_gates.sh` runs the quick mode (`GATE differential-quick`) and the
Lean side of the G-series assumption tests (`GATE gseries-lean`,
`assumptions/lean_side.py`).

## Coverage and what is *not* compared

`predicate_upstream.json` records, per name, how the pinned library accepts it:

* `decomposition` — `<name>.mzn` exists and type-checks the generated
  instances; these are compared (95 names in the quick mode);
* `nofile` — the library has no decomposition for the name (a Gecode-native
  constraint such as `int_eq` at the FlatZinc level, or a name LeanFzn admits
  that upstream only accepts inside a larger model);
* `rejected` — the decomposition exists but the FlatZinc family's signature
  (a `var` array) does not accept ground parameters.

Names with `nofile`/`rejected` are reported as skips with that reason; a name
that yields no verdict at all is reported as `uncompared` and named in the
summary.  `--require-full-coverage` turns any uncovered name into a failure for
a manual review run.  `empty_edge` counts instances where an upstream
decomposition read the extremum of an empty array ("vacuously false upstream"),
and `upstream_shape`/`contract` count instances the decomposition refused on
type or contract grounds; both are reported, neither is counted as agreement.

## Documented findings

`documented_findings.json` records the semantic differences found so far
(`fzn_global_cardinality_low_up*`, `fzn_cumulative`, `fzn_cumulatives`,
`fzn_sum_set`).  Each entry names the differing class, both readings, and why
LeanFzn's fail-closed reading is the intended one for the admitted fragment.
The harness reports them and fails unless `--allow-documented` is passed; the
gate passes it **only** because these findings are reviewed, and a new finding
that is not in the file still fails the gate.

These findings are empirical evidence about the admitted fragment; they are
not upstream equivalence proofs (that is W4's job).
