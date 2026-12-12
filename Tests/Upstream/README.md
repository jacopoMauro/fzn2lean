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
   standard decomposition**: the generated model `include`s `<name>.mzn` (or
   `flatzinc_builtins.mzn` for a builtin) and `nosets.mzn`, and is compiled
   with `-G std` (`REFERENCE_FLAGS`).  The std library therefore decides it —
   not Gecode's own `gecode/*.mzn` overrides, its native globals, or its
   native set builtins, which reverse the documented `set_lt`/`set_le` order
   (`specification/bug_minizinc.md`, item 3).  Gecode only executes the
   primitive integer/Boolean builtins the decomposition flattens to.  This is
   rule GC1 of `specification/flatzinc_specification_assumptions.md`.
4. A call LeanFzn's well-formedness gate rejects (GC2: the value oracle
   answers `"decodes": false`) has no truth value to compare.  It is recorded
   as `lean_malformed`, not sent to MiniZinc, and is not a failure; with
   `--solver-verdict`, `leanfzn solve` must refuse it without a verdict
   (exit 2, or exit 3 when the call is also outside the admitted fragment).
5. Each run writes `report.json` with the seed, per-name counts, wall time and
   the first witnesses.

The tool paths default to `ROOT/.lake` and the tracked oracle bundle.  A
checkout without its own `.lake` can point the harness at an already-built
copy with `LEANFZN_DIFF_ORACLE`, `LEANFZN_DIFF_LEANFZN`, `LEANFZN_DIFF_STD`,
`LEANFZN_DIFF_SOLVER_DIR`, `LEANFZN_DIFF_MINIZINC` and
`LEANFZN_DIFF_ORACLE_LIB` instead of sharing a build-directory symlink.

## Exit policy

A run **fails** on any of: a missing tool, an unreadable table, an empty
comparison set, a disagreement, a MiniZinc error/timeout/crash, a Lean-side
answer missing for a generated instance, a documented finding without
`--allow-documented`, any solver/checker contradiction (`--solver-verdict`,
fails even with `--allow-documented`), or a recorded finding whose class the
harness cannot decide.  `--self-test` exercises those paths (529 cases) without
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
| variable arguments (full) | `python3 Tests/Upstream/Predicates/differential.py --var-args --instances 25 --budget-s 3600` | one oracle + solver enumeration per name; 38 min observed |
| variable arguments (quick) | `python3 Tests/Upstream/Predicates/differential.py --var-args --quick` | 2 instances per name, ≈ 4-5 min (default budget 600 s) |
| constant arguments (full) | `python3 Tests/Upstream/Predicates/differential.py --const-args --require-known-failures` | every generated shape (1,193 variants) |
| constant arguments (quick, gate) | `python3 Tests/Upstream/Predicates/differential.py --const-args --quick` | up to 3 variants per name, ≈ 73 s (default budget 600 s) |
| one family | `--predicate fzn_cumulative --instances 20` | seconds |

`audits/run_gates.sh` runs the quick mode (`GATE differential-quick`), the
constant-argument quick mode (`GATE differential-const-args-quick`, which fails
on any non-agreeing instance)
and the Lean side of the G-series assumption tests (`GATE gseries-lean`,
`assumptions/lean_side.py`).

## Coverage and what is *not* compared

`predicate_upstream.json` records, per name, how the pinned library accepts it:

* `decomposition` — `<name>.mzn` exists and type-checks the generated
  instances; these are compared (95 names in the quick mode);
* `nofile` — the library has no decomposition for the name (a Gecode-native
  constraint such as `int_eq` at the FlatZinc level, or a name LeanFzn admits
  that upstream only accepts inside a larger model);
* `rejected` — the decomposition exists but the FlatZinc family's signature
  (a `var` array) does not accept ground parameters.  No name is classified
  `rejected` after C2: the 15 former entries are posted through the 2-D/`var`
  layout described below and have structured families.

Names with `nofile`/`rejected` are reported as skips with that reason; a name
that yields no verdict at all is reported as `uncompared` and named in the
summary.  `--require-full-coverage` turns any uncovered name into a failure for
a manual review run. With that option each documented `nofile` or `rejected`
exclusion is listed by name; a budget skip or other unexpected skip is uncovered.
Correlated examples exercise the formerly uncovered graph, MDD, packing, Boolean
argument and set conditional families alongside random and edge inputs. An
upstream "undefined result becomes false" warning does not exempt an instance:
a solution found is `sat`, and an UNSAT verdict against a false Lean answer is
compared as an ordinary `unsat` (GC3). `empty_edge` counts only what is left,
an UNSAT-with-warning against a true Lean answer: the vacuous cases of GC4
(`fzn_strictly_increasing_int([])`, `fzn_dag` with no edges), where the
decomposition read an element or extremum of an empty array.
`upstream_shape`/`contract` count instances the decomposition refused on type
or contract grounds. Both are reported, and neither is counted as agreement.
A primitive builtin that std does not decompose and Gecode does not register
under `-G std` (`int_pow`) is decided by Gecode's own library.

The 15 names the pre-C2 run classified `rejected` (`fzn_regular`,
`fzn_regular_nfa`, `fzn_cost_regular`, `fzn_table_int`,
`fzn_global_cardinality`, the `fzn_lex*` family, the `fzn_diffn_*_k` pair and
the three `fzn_geost*` variants) now have structured families in
`structured_instances`: DFAs/NFAs/cost automata, tables with present and
missing tuples, GCC counts, lex column matrices, orbitopes, diffn boxes and
geost objects.  Every family supplies at least 25 ground calls with accepting
and rejecting cases, so the coverage does not depend on a random draw forming
a valid 2-D shape.  A `var` position is declared as one singleton-domain
variable per element, which makes `fzn_geost`'s `dom(kind[o])` exactly the
ground kind, and a 2-D argument is posted through `array2d` with the layout
the decomposition expects: `Q × S` row-major for the regular family, a
row-major tuple matrix for `fzn_table_int`, transposed columns for the lex
family, one row per box for `fzn_diffn_k`, and `k`-column row-major matrices
for `fzn_geost*`.  A ground value that has no faithful rectangular posting
(ragged, a tuple count that is not a multiple of `length(xs)`, a geost flat
matrix that is not a multiple of `k`, or an out-of-range shape) is recorded as
an `upstream_shape` coverage gap and never reshaped into a different call.
`fzn_regular` includes `regular.mzn` (which also declares the feature flag),
and the two `geost` bounding-box variants include `fzn_geost.mzn` so their
calls type-check.

## Variable arguments (`--var-args`, C5)

Value and verdict modes post fully ground calls, so the compiler mostly folds
parameters.  `--var-args` instead declares selected argument positions as
variables over small domains and compares the solver's complete solution set
with the Lean value oracle's enumeration over exactly the same declared
domains.  It needs only the value oracle and `leanfzn`; MiniZinc is not
consulted.

For each generated instance the harness:

1. enumerates the oracle (`fullInterpB`) over the product of the declared
   domains, so the expected relation is computed independently of the solver;
2. calls `leanfzn solve --all-vars` once, appends an exclusion constraint that
   forbids the *whole* assignment, and repeats until UNSAT.  This is the
   harness-side all-solutions enumeration from the C5 brief; the solver still
   has no `-a` mode and none is claimed to be exhaustive beyond this test
   evidence;
3. strips the `_excl_` temporaries and runs `leanfzn check` on every reported
   solution against the original, exclusion-free FlatZinc;
4. compares the assignment *sets*, not just their counts, and records the
   first missing or extra assignment as a witness.

Exclusion clauses use `int_ne_reif` for integer variables (one reified literal
per variable in a final `bool_clause`), a signed Boolean literal for a Boolean
variable, and `set_ne_reif` against a literal set for a set variable.  Parameter
arguments stay parameters and parameter arrays are inlined, so the solver
output contains only the search variables plus the harness temporaries.  All
domains are deliberately tiny (integer ranges of at most five values, Boolean,
or the subsets of a set with at most three elements); an instance whose
assignment product would exceed 100000, or whose solver enumeration exceeds
2048 solutions, is a recorded error rather than a silent skip.

Two generated-shape restrictions follow the compiled fragment rather than
weakening the comparison.  `array_int_maximum`/`array_int_minimum` use exactly
the two-element array rewrite: the generic extractor accepts longer arrays, but
the core search currently returns `unknown` (`Core search incomplete`) on the
generated 3/4-element shapes, so that shape is a recorded solver gap and a
follow-up, not agreement.  A `set_in` *constant* operand is always a nonempty
set: the core narrows the integer operand to that set and rejects an empty
constant set as an unsupported empty domain instead of returning UNSAT.
`set_in` still exercises variable sets, including the empty value as an
ordinary UNSAT branch.  The self-test pins both generator restrictions.

Coverage is the 78 names the compiled fragment accepts: the core extractor
names, the C3 set-shape/rename/rewrite names, `bool_xor`, the project
`all_different`, and P2's native `fzn_all_different_int`.  The full mode
generates 25 instances per name (2 with `--quick`) from a deterministic seed;
`--predicate NAME` restricts the run to one name.  A name whose signature has
only one non-ground call shape (for example `bool_eq`, `bool_xor`, or
`bool2int`) necessarily repeats that shape across its 25 instances: the
requirement is 25 generated instances per name, not 25 structurally distinct
calls, and no padding argument is invented to fake variety.  Every reported
bucket is fatal to the exit status, including `unsupported`,
`unknown`/timeout, oracle errors, malformed ground assignments, parse
failures and enumeration limits,
and a name with fewer completed instances than requested fails the run.  The
`report.json` records each bucket and the first witness.  `--var-args` cannot
be combined with `--solver-verdict`, and it is not part of
`audits/run_gates.sh`, so existing value/verdict gates are unchanged.

P4's globals are **not** covered here because they are not merged: this mode
does not claim `fzn_table_int`, `fzn_cumulative`,
`fzn_cumulatives`/`fzn_cumulatives_decomp`, `fzn_circuit`,
`fzn_regular`/`fzn_regular_nfa`/`fzn_cost_regular`,
`fzn_global_cardinality` and its closed/low-up variants, or the native
element/table work.  They are follow-ups once P4 lands, not an implicit part
of the 78.

```bash
python3 Tests/Upstream/Predicates/differential.py --var-args --quick \
  --predicate fzn_all_different_int --out tmp/w5/var-args-smoke
python3 Tests/Upstream/Predicates/differential.py --var-args --instances 25 \
  --seed 20261120 --budget-s 3600 --out tmp/w5/var-args
```

## Constant arguments (`--const-args`)

MiniZinc folds parameters, so the ground value differential rarely exercises a
literal argument next to a variable.  Hand-written FlatZinc does.  `--const-args`
reuses the C5 machinery but moves the constants *into* the call: for each of the
78 names `--var-args` supports, it takes the distinct structural templates that
the family generator produces and, for every nonempty proper subset of the
variable argument positions, replaces those positions by literals drawn from
their declared domains.  Inside an array argument it also replaces every
nonempty proper subset of the variable *elements*, so a one-array predicate such
as `all_different` still has a variable left.  The remaining positions stay
variables with the same small domains; at least one variable always remains,
because an all-ground call belongs to the value differential.  An argument that
is already a parameter stays a constant.

Seven calls that the solver once refused or gave up on are injected first, before
the generated shapes, so `--quick` and `--instances` always exercise them as
regression cases.  Each must now agree with the oracle:

| call | before the fix (`c727267`) | now |
| --- | --- | --- |
| `bool_eq(r, false)`, `bool_eq(true, r)` | exit 3, unsupported predicate | solves |
| `bool_xor(r, true, true)` | exit 3, unsupported predicate | solves |
| `bool_and(r, true, true)`, `bool_or(false, r, true)` | exit 3, unsupported argument shapes | solves |
| `array_int_maximum(m, [a,b,c])` | exit 4, gave up: final assignment rejected | solves |
| `array_int_minimum(m, [a,b,c,d])` | exit 4, gave up: final assignment rejected | solves |
| `set_in(x, {})` | exit 3, empty domain | UNSAT |

The array maxima/minima use small repro domains (result `-1..1`, elements
`0..2`), and `--quick` also carries variable-only array-length controls for
lengths 2, 3 and 4.  For every generated instance the mode compares the
solver's complete solution set with the value oracle's enumeration over exactly
the same declared domains, using the C5 exclusion-constraint enumeration and
the same assignment-set comparison (not just counts).  Each instance lands in
one of `agree`, `unsupported` (exit 3), `gave up` (exit 4 / `unknown`) or
`disagree`; checker contradictions, oracle errors, malformed solutions, parse
errors and enumeration limits are separate tool buckets.

Every non-agreeing instance fails the run; this is the mode the gate uses.  A
`disagree` is a wrong answer, and any harness/tool error also fails.
`--require-known-failures` (the name dates from when these calls failed)
additionally fails unless each of the seven classes above is present and gives
its expected `agree` result.  Two options remain for investigating a future
gap: `--report-only` tolerates `unsupported` and `gave up` (never `disagree`),
and `--worklist PATH` writes every unsupported/gave-up shape, grouped by name and
variant, with a FlatZinc repro.

The full sweep compares 1,193 instances across all 78 names: 1,193 agree, with 0
unsupported, 0 gave up and 0 disagree.  (When the mode was introduced on
`c727267`, 951 instances gave 623 agree, 322 unsupported, 6 gave up and 0
disagree; the fixes added proved constant-folding rewrites and bounds
propagation for the n-ary array extremes, and the extra 242 instances are
variable-only length-3/4 extreme controls.)

```bash
python3 Tests/Upstream/Predicates/differential.py --const-args --quick \
  --predicate bool_eq --out tmp/w5/const-args-smoke
python3 Tests/Upstream/Predicates/differential.py --const-args \
  --require-known-failures --seed 20261120 --budget-s 3600 \
  --out tmp/w5/const-args
```

Coverage follows `--var-args`: the 78 names of the compiled fragment, not P4's
unmerged globals.  `--const-args` cannot be combined with `--var-args`,
`--solver-verdict` or `--check-witnesses`.  The full sweep generates 1,193
variants across the 78 names; `--quick` caps each name at three variants.  The
known-repro order is deterministic and every generated call is reproducible
from `--seed`.

## Documented findings

`documented_findings.json` records the semantic differences found so far
(`fzn_cumulative`, `fzn_cumulatives`, `fzn_cumulatives_decomp`,
`fzn_sum_set`, `fzn_seq_precede_chain_int`, `set_le_reif`,
`fzn_bin_packing`, `fzn_link_set_to_booleans`).  Each entry names the predicate, one or more instance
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
*documented* decomposition, and rejects a prose witness.  An entry whose
length relation became a GC2 gate carries a `gc2` note: the class stays as the
value-level record of `fullInterpB` against the decomposition, but the decoder
rejects its instances first, so the run reports them under `lean_malformed`
and never as findings.  The harness:

* reports an instance as a finding only when it falls inside one of its
  predicate's classes (an agreement inside a class is still reported);
* reports anything else that disagrees as a **disagreement**, which fails the
  run even with `--allow-documented`;
* exits non-zero before comparing anything when an entry names a class the
  module does not know.

Under the std reference oracle (2026-12-04) the witnessed classes are:

* `fzn_cumulative` `unequal array lengths` and `fzn_cumulatives_decomp`
  `machine outside the bound range`: LeanFzn's fail-closed reading (GC3)
  rejects an input the std decomposition accepts.  The cumulative length
  mismatch is now also a GC2 well-formedness gate (`packSchedDecodes`), so
  those instances are reported under `lean_malformed`, not as findings;
* `fzn_seq_precede_chain_int` `all values negative` and `set_le_reif`
  `empty first set with b false`: upstream std defects, where LeanFzn follows
  the documented sentence (GC1; `specification/bug_minizinc.md`, items 4
  and 8);
* `fzn_bin_packing` `documented assumption violated`: a negative weight or
  capacity, outside the handbook's stated assumptions. LeanFzn keeps the
  assumptions as conjuncts and answers false, while the FlatZinc-level std
  decomposition does not check them;
* `fzn_geost` `single object with out-of-range kind`: LeanFzn's
  `geostGates` requires every `kind[o]` to be in `1..shape.length`, while
  upstream reads `shape[kind[o]]` only inside the object-pair loop, which a
  single object makes vacuous (GC3 fail-closed over-rejection). Witness:
  `k = 1`, `kind = [2]`, empty `shape`, where LeanFzn is false and the std
  decomposition is sat;
* `fzn_geost_bb` `no objects with short bounds`: LeanFzn's `geostBbGates`
  requires `k`-long bound arrays even when `kind` is empty (GC3 fail-closed
  over-rejection), while upstream's `forall (o in OBJECTS)` never reads them.
  Witness: `k = 3` with all arrays empty, where LeanFzn is false and the std
  decomposition is sat;
* `fzn_link_set_to_booleans` `set outside 1..#bs`: the handbook requires the
  index set of `bs` to be a superset of the possible values of `s`, and
  LeanFzn keeps that as a GC1 conjunct.  The std decomposition loops over
  `index_set(bs)` only, so `s = {0}`, `bs = [false,false]` is accepted
  upstream but false in LeanFzn.  Gecode's native propagator agrees with the
  documented condition; the class records only the separating instances
  where the std representation conjunct holds.

The remaining classes are `class_only`: the std formula and LeanFzn agree
wherever both decide, so the classes describe a restriction, not a
difference of meaning.  The former gcc low-up length class-only rows are
gone: `#cover = #lower_bound = #upper_bound` is a GC2 gate, so every
instance of those classes is reported under `lean_malformed` and no
value-level remainder exists.  `fzn_cumulative`'s witnessed `unequal array
lengths` class stays as the value-level record with a `gc2` note.
`fzn_sum_set`'s class became class-only when the reference stopped
consulting Gecode's rewrite (next section).

## Solver rewrites (historical; the std reference makes them moot)

Since `REFERENCE_FLAGS = ("-G", "std")` the reference run never consults
`<share>/gecode/`, so `solver_overrides` no longer feeds the confirmation
below (`main` passes an empty set) and the packing retry further down is
inactive.  The mechanism is kept for a run without `-G std`.  Before that
change MiniZinc looked a decomposition up in `<share>/<solver>/<name>.mzn`
**before** `std/<name>.mzn`, and the pinned Gecode build ships
solver-specific bodies for several names. One of them changes the
*meaning*:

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
