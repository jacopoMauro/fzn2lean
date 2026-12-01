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
answer missing for a generated instance, a documented finding without
`--allow-documented`, any solver/checker contradiction (`--solver-verdict`,
fails even with `--allow-documented`), or a recorded finding whose class the
harness cannot decide.  `--self-test` exercises those paths (74 cases) without
needing Lean or MiniZinc; `Tests/Audits/test_differential_policy.py` pins the
policy and solver cross-check rules,
`Tests/Audits/test_differential_fixtures.py` pins the extractor, and both pin
the class rules below.

## Modes

| Mode | Command | Budget |
| --- | --- | --- |
| quick (gate) | `python3 Tests/Upstream/Predicates/differential.py --quick --instances 4 --budget-s 240 --allow-documented` | ≈ 45 s, ≤ 5 min |
| full (manual) | `python3 Tests/Upstream/Predicates/differential.py --instances 25 --budget-s 1500` | ≈ 15 min, ≤ 30 min |
| solver verdict cross-check | `python3 Tests/Upstream/Predicates/differential.py --solver-verdict --instances 4 --budget-s 240 --allow-documented` | full run owed in V2 |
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
a manual review run. With that option each documented `nofile` or `rejected`
exclusion is listed by name; a budget skip or other unexpected skip is uncovered.
Correlated examples exercise the formerly uncovered graph, MDD, packing, Boolean
argument and set conditional families alongside random and edge inputs. `empty_edge` counts instances where an upstream
decomposition read the extremum of an empty array ("vacuously false upstream"),
and `upstream_shape`/`contract` count instances the decomposition refused on
type or contract grounds; both are reported, neither is counted as agreement.

## Documented findings

`documented_findings.json` records the semantic differences found so far
(`fzn_global_cardinality_low_up*`, `fzn_cumulative`, `fzn_cumulatives`,
`fzn_sum_set`).  Each entry names the predicate, one or more instance
**classes**, both readings, and how the class relates to the documented
meaning.

The classes are decidable predicates in
`Tests/Upstream/Predicates/documented_findings.py`; every class name in the
JSON has exactly one predicate there, and there is **no `"any"` class**.  An
entry lists two kinds of class: `class` names those with a *checked witness*
(an instance where LeanFzn and the documented decomposition answer
differently), and `class_only` names those that record a *shape exclusion* or a
restriction LeanFzn imposes with no counterpart in the documented formula (no
instance separates the two readings, so there is nothing to witness).  Every
entry also carries `witness` (the instance in the argument dialect),
`witness_lean`, `witness_upstream`, `args_order` and a `witness_note` saying
what the instance pins; `--self-test` re-evaluates it through the Lean oracle
and both pinned backends, validates `witness_upstream` against the
*documented* decomposition, and rejects a prose witness.  The harness:

* reports an instance as a finding only when it falls inside one of its
  predicate's classes (an agreement inside a class is still reported);
* reports anything else that disagrees as a **disagreement**, which fails the
  run even with `--allow-documented`;
* exits non-zero before comparing anything when an entry names a class the
  module does not know.

Today only `fzn_sum_set`'s `weights longer than values` is a *witnessed*
class.  The cumulative and global-cardinality classes are `class_only`: probing
the pinned backends shows the documented formulas and LeanFzn agree wherever
both decide, so the recorded classes describe where LeanFzn's fail-closed
reading rejects an input the documented formula accepts (a restriction, not a
difference of meaning).  `fzn_sum_set`'s plain-set witness is decided by
Gecode's own rewrite and is reported as a solver-rewrite skip (next section).

## Solver rewrites (`upstream_shape` skips, not findings)

The comparison in step 3 of "How a comparison works" assumes MiniZinc decides
the model through `std/<name>.mzn`.  That is not always true: MiniZinc looks a
decomposition up in `<share>/<solver>/<name>.mzn` **before** `std/<name>.mzn`,
and the pinned Gecode build ships solver-specific bodies for several names.
One of them changes the *meaning*:

* `gecode/fzn_sum_set.mzn` redefines `fzn_sum_set(vs, ws, x, s)` as
  `gecode_set_weights(vs, ws, x, s)`, whose propagator sums `ws` over the
  **1-based indices** `j in x`.  The documented `std/fzn_sum_set.mzn` sums
  `weights[j]` over the **values** `values[j] in selected`.  The two coincide
  only when `selected ⊆ 1..len(values)` and the values happen to be `1..n`; a
  ground model whose `selected` is a plain set of values (the R2 witness
  `values = weights = [1, 2, 3], selected = {-1, 0, 1, 2}, total = 3`) is
  UNSATISFIABLE under Gecode although LeanFzn and the documented formula both
  say true.

The harness detects this: `solver_overrides(name)` compares the body of
`<share>/gecode/<name>.mzn` with `std/<name>.mzn` (comments stripped).  For a
name the pinned solver rewrites, a **disagreement** is re-decided on the *same*
ground model with `DOCUMENTED_SOLVER` (`org.chuffed.chuffed`, whose library
has no rewrite for these names and so applies `std/<name>.mzn`); when the
documented formula agrees with LeanFzn the instance is recorded as an
`upstream_shape` skip naming the rewrite.  A model both backends reject/accept
the same way is still a disagreement, and a name the solver does not rewrite is
never confirmed — so a real disagreement cannot hide behind the rewrite.  This
is a *harness* limitation and is never listed in `documented_findings.json`.

The C7 quick run with seed `20261120` and four random instances per
predicate reports 477 agreements, zero disagreements, eight documented
findings, 79 `upstream_shape` skips, 86 `empty-edge` skips, and zero
uncovered names.  `fzn_sum_set`'s own compared instances are the
subset of `1..n` and the plain-set group (`value_indexed_instances`), and they
agree; the plain-set witness is the confirmed skip above.

These findings are empirical evidence about the admitted fragment; they are
not upstream equivalence proofs (that is W4's job).

## Solver verdict cross-check (C8 / W5.5)

With `--solver-verdict`, the harness additionally emits a FlatZinc instance
(`fzn_model`) for each admitted instance — covering both `decomposition`
predicates and `nofile` builtins declared in `flatzinc_builtins.mzn` — runs
`.lake/build/bin/leanfzn solve`, re-checks every emitted witness (and ground
solutions on `unsat`) with `leanfzn check`, and cross-checks the solver's
verdict against both `fullInterpB` and MiniZinc. Any contradiction between
`leanfzn solve` and the checker (`leanfzn check` rejecting a `sat` witness or
accepting ground on `unsat`, or `sat`/`unsat` disagreeing with `fullInterpB`)
raises a critical failure and stops immediately with exit code 1; solver exit
codes 3 (`unsupported`) and 4 (`unknown`) are recorded without claiming
agreement.

Focused local spot-check (seed `20261120`, `--instances 4`, `--allow-documented`)
on eight representative predicates (`int_eq`, `int_lin_eq`, `int_lin_le_reif`,
`bool_clause`, `array_int_element`, `all_different`, `set_in`,
`fzn_cumulative`):

```bash
for pred in int_eq int_lin_eq int_lin_le_reif bool_clause array_int_element all_different set_in fzn_cumulative; do
  python3 Tests/Upstream/Predicates/differential.py \
    --solver-verdict --predicate "$pred" --seed 20261120 --instances 4 \
    --allow-documented --out "tmp/c8/spot-$pred"
done
```

Observed totals across the eight predicates: 34 oracle/MiniZinc agreements, 0
disagreements, 31 solver/MiniZinc agreements, 0 solver/MiniZinc disagreements,
36 checker witness checks, 11 `unsupported` (exit 3), 0 `unknown`, 0 solver
errors, and 0 checker contradictions. Full `--solver-verdict` corpus coverage
remains owed to verification (V2).

Run the focused fixture checks with
`python3 -B Tests/Audits/test_differential_structured.py`.

The packing-capacity and packing-load cases retry a Gecode shape rejection
with Chuffed, which uses the corresponding standard decomposition. If that
posting also declines the shape, the original skip is retained. The retry
for `fzn_bin_packing` is unresolved: on `(5, [1], [-1])` and
`(5, [1], [3, 2])`, LeanFzn answers false and Gecode rejects the shape.
Posting the same predicate through Chuffed answers SAT in both cases. To
reproduce, include `fzn_bin_packing.mzn`, post either call as a `constraint`,
and run the pinned MiniZinc with `--solver org.chuffed.chuffed` and
`--solver org.gecode.gecode`. These witnesses remain visible as shape skips
in the primary run. The two backends' treatment of these out-of-contract
inputs needs review before enabling the retry for `fzn_bin_packing`.
