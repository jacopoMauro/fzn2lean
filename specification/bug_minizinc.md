# MiniZinc / bundled-solver bugs found by the LeanFzn differential

Bugs 1–8 were found by the V2 differential run of 2026-12-03/04
(recorded in an untracked authoring-run directory `tmp/test-run.XaT05U`) and
re-reproduced by hand on 2026-12-04 against the pinned oracle bundle. Bugs 9–17 come from the
cross-solver sweep of 2026-12-05: about 2,700 well-formed ground calls of
106 globals, the same instances as the V2 run, each decided by the std
reference and by Gecode, Chuffed and OR-Tools CP-SAT with their own
libraries. All of them were re-reproduced by hand on 2026-12-05.

LeanFzn's own reading of each case is fixed by the specification, not by
what MiniZinc does: see G7 and the GC-series in
[flatzinc_specification_assumptions.md](flatzinc_specification_assumptions.md).
In short, LeanFzn follows the documented sentence where a decomposition or a
native builtin contradicts it (bugs 3, 4, 5), rejects linear calls whose
paired arrays differ in length as malformed (bugs 1, 2; `G7`), and rejects
mismatched global array shapes such as bugs 6 and 7 as malformed (exit 2) via
the GC2 decodability gates landed in C1 (`countingDecodes`, `packSchedDecodes`).

## Environment

The bugs below were found and reproduced with:

- MiniZinc 2.10.1, build 33348285743
- Gecode 6.4.0 (`fzn-gecode`), Chuffed 0.14.0 and OR-Tools CP-SAT 9.15, all
  as shipped in the same bundle
- Linux x86_64

The pinned oracle is now MiniZinc 2.11.0 with Gecode 6.6.0
(`tmp/oracles/minizinc/`, see
[minizinc-2.11.0/README.md](minizinc-2.11.0/README.md)). The standard-library
decompositions these bugs involve are unchanged in 2.11.0, and the recorded
finding witnesses still reproduce (`differential.py --check-witnesses`, 12
December 2026). Bugs 1–17 have not yet been re-reproduced one by one against
2.11.0 and its solver libraries.

The bundle's `lib/` must be on `LD_LIBRARY_PATH` for `minizinc` only (exporting
it globally breaks coreutils on this host):

```sh
B=tmp/oracles/minizinc   # from the repository root
mzn() { env LD_LIBRARY_PATH=$B/lib $B/bin/minizinc "$@"; }
mzn --solver gecode model.mzn
mzn --solver chuffed model.mzn
mzn --solver cp-sat model.mzn
mzn --solver gecode -G std model.mzn   # std reference; add include "nosets.mzn"
```

Each solver reads its own library under `share/minizinc/<solver>/`, so a
model run with `--solver X` answers through X's native builtins where X has
them, and through std otherwise.

Every model below is self-contained and can be reproduced directly with the
`mzn` helper above (the original harness-generated scratch artifacts lived in
the untracked authoring directory `tmp/test-run.XaT05U/`).

## Summary

| # | Component | Input valid? | Symptom |
|---|---|---|---|
| 1 | MiniZinc compiler, `int_lin_le` | no (length mismatch) | segmentation fault |
| 2 | MiniZinc compiler, `int_lin_le` | no (length mismatch) | misleading "integer division by zero" |
| 3 | Gecode builtin `set_lt`/`set_le` (+`_reif`) | **yes** | wrong result: order is reversed relative to the documentation |
| 4 | std `fzn_seq_precede_chain_int` | **yes** | wrong result: UNSAT for all-negative arrays |
| 5 | std `fzn_value_precede_chain_int` | **yes** | evaluation error on an empty array |
| 6 | Gecode builtin `fzn_global_cardinality_low_up` | no (empty bounds) | silently SAT; std and Chuffed say false |
| 7 | Gecode builtin `fzn_cumulative` | no (length mismatch) | silently SAT; Chuffed asserts |
| 8 | std `nosets.mzn` `set_le_reif` | **yes** | wrong result: the reification variable is dropped when the first set is empty |
| 9 | Gecode builtin `fzn_sum_set` | **yes** | wrong result: UNSAT when the set has elements outside `values`, wrong total when `values` is unsorted |
| 10 | Chuffed `fzn_dsteiner` / `fzn_dwst` (native tree propagator) | **yes** | wrong result: UNSAT on a one-edge graph; SAT with an out-of-range root |
| 11 | Gecode, Chuffed, CP-SAT libraries: `fzn_circuit` and four others | **yes** (empty arrays) | false or error where std and the documentation say true |
| 12 | Chuffed and CP-SAT `fzn_cumulative` | **yes** (no tasks, negative bound) | UNSAT where std, Gecode and the documentation say true |
| 13 | CP-SAT `fzn_inverse_in_range` | **yes** | process abort (`Check failed`) |
| 14 | CP-SAT `fzn_seq_precede_chain_int` | **yes** (empty array) | evaluation error |
| 15 | Chuffed `fzn_connected` | **yes** (empty graph) | SAT where std, Gecode and CP-SAT say UNSAT |
| 16 | CP-SAT: `bin_packing_load`, `inverse`, `disjunctive_strict` | no (length mismatch) | process abort (`Check failed`) instead of an error |
| 17 | Chuffed: `disjunctive_strict`, `dag`, `inverse` | no (length mismatch) | silent SAT or UNSAT, no assertion |

Bugs 3–5, 8, 9 and 10 give wrong answers on **valid** input that is not an
edge case, and matter most. Bugs 11–15 concern valid edge cases (empty arrays,
empty graphs, vacuous bounds) or crashes on valid input. Bugs 1, 2, 6, 7, 16
and 17 concern malformed input that should be rejected with a clear error.

---

## 1. Compiler segfault: `int_lin_le` with an empty variable array

```minizinc
include "flatzinc_builtins.mzn";
array [int] of int: a0 = [3, -2];
array [int] of int: a1 = [];
int: a2 = -1;
constraint int_lin_le(a0, a1, a2);
solve satisfy;
```

Both `--solver gecode` and `--solver chuffed`, exit 134:

```
MiniZinc error: Memory violation detected (segmentation fault).
This is a bug. Please file a bug report using the MiniZinc bug tracker.
```

The crash happens in the compiler (it is identical for both backends).
`int_lin_le(as, xs, y)` is documented as `Σ as[i]*xs[i] ≤ y`, which is only
defined when `as` and `xs` share an index set, so this input is malformed. The
expected behaviour is a type or assertion error, not a crash. The run hit four
variants (`as` of length 1–2, `xs = []`, various `y`), all crashing.

## 2. Misleading error: `int_lin_le` with mismatched lengths

```minizinc
include "flatzinc_builtins.mzn";
array [int] of int: a0 = [0];
array [int] of int: a1 = [-2, -3];
int: a2 = -1;
constraint int_lin_le(a0, a1, a2);
solve satisfy;
```

Both backends, exit 1:

```
Error: arithmetic error: integer division by zero
```

The input is malformed for the same reason as bug 1 (length 1 vs 2). Nothing
in the model divides, so the message points away from the real problem: the
compiler apparently normalises by the (zero) coefficient before checking the
lengths. Expected: an error naming the length/index-set mismatch.

## 3. Gecode `set_lt` / `set_le`: the order is the reverse of the documented one

Documentation (`lib-flatzinc-set.html#set-lt`): "Constrains s < t
(lexicographic order of the sorted lists of elements)".

```minizinc
include "flatzinc_builtins.mzn";
constraint set_lt({0}, {2});
solve satisfy;
```

| call | documented (sorted-list lex) | Chuffed | Gecode |
|---|---|---|---|
| `set_lt({0},{2})` | true | SAT | **UNSAT** |
| `set_lt({2},{0})` | false | UNSAT | **SAT** |
| `set_lt({1,3},{1,4})` | true | SAT | **UNSAT** |
| `set_lt({1,4},{1,3})` | false | UNSAT | **SAT** |
| `set_lt({1,9},{5})` | true | SAT | **UNSAT** |
| `set_lt({5},{1,9})` | false | UNSAT | **SAT** |
| `set_lt({1,3,9},{1,9})` | true | SAT | **UNSAT** |
| `set_lt({1,9},{1,3,9})` | false | UNSAT | **SAT** |

On every pair tried, Gecode decides the opposite of the documented order. The
flattened FlatZinc is passed through unchanged (`constraint set_lt(0..0,2..2);`),
so the difference is in `fzn-gecode`'s builtin. Gecode's native set order
appears to be lexicographic on characteristic vectors, which is the reverse of
lex on sorted elements. The run found 48 such cases across `set_lt`,
`set_lt_reif`, `set_le` and `set_le_reif`; Chuffed matched the documentation
on all 48.

The input is valid, so MiniZinc gives different answers for the same model
depending on the solver. Either the documentation or the Gecode mapping (or
`gecode/` redefinitions) needs to change.

## 4. std `fzn_seq_precede_chain_int`: UNSAT on all-negative arrays

Documentation: "Requires that i precedes i+1 in the array xs for all positive i."

```minizinc
include "fzn_seq_precede_chain_int.mzn";
array [int] of int: a0 = [-2];
constraint fzn_seq_precede_chain_int(a0);
solve satisfy;
```

- Gecode (uses `std/`): `Warning: model inconsistency detected`, UNSAT.
- Chuffed (uses its native `chuffed_seq_precede`): SAT.
- Documented meaning: `[-2]` contains no positive value, so the constraint
  holds trivially, i.e. SAT.

Cause, in `std/fzn_seq_precede_chain_int.mzn`:

```minizinc
int: l = lb_array(xs);          % -2
int: u = ub_array(xs);          % -2
array [index_set(xs)] of var l..u: H;   % H :: -2..-2
...
H[f] = max(xs[f], 0)            % forces H[f] = 0, outside -2..-2
```

`H` is declared over `l..u`, but it is assigned `max(·, 0)`, which is never
below 0. When every element is negative, `0 ∉ l..u` and the model becomes
inconsistent. Suggested fix: declare `H` over `0..max(u, 0)` (or
`min(l,0)..max(u,0)`). The run hit 3 cases (`[-2]`, `[-1]`, …).

## 5. std `fzn_value_precede_chain_int`: evaluation error on an empty array

Documentation: `value_precede_chain(order, xs)` requires each `order[i]` to
precede `order[i+1]` in `xs`; precedence means "if any element of xs is equal
to after, then another element of xs with a lower index is equal to before".

```minizinc
include "fzn_value_precede_chain_int.mzn";
array [int] of int: a0 = [-2, 2];
array [int] of int: a1 = [];
constraint fzn_value_precede_chain_int(a0, a1);
solve satisfy;
```

Both backends, exit 1:

```
Error: evaluation error: lower bound of empty array undefined
  in call 'fzn_value_precede_chain_int'
```

The documented meaning is vacuously true: an empty `xs` contains no `after`
value. The decomposition handles `length(order) = 0` but not `length(xs) = 0`.
Because `order` is not `1..n`, it takes the general branch and evaluates
`lb_array(xs)` on the empty array. Suggested fix: add
`elseif length(xs) = 0 then true` before that branch.

## 6. Gecode `fzn_global_cardinality_low_up`: malformed bounds silently accepted

```minizinc
include "fzn_global_cardinality_low_up.mzn";
array [int] of int: a0 = [-2, -2];
array [int] of int: a1 = [1];
array [int] of int: a2 = [0];
array [int] of int: a3 = [];
constraint fzn_global_cardinality_low_up(a0, a1, a2, a3);
solve satisfy;
```

- Gecode (native builtin): SAT.
- Chuffed / std decomposition: `undefined result becomes false in Boolean
  context (array access out of bounds, array 'ubound' is empty)`, UNSAT.

`cover` has one value but `upper_bound` is empty, so the call is malformed.
The two backends disagree, and Gecode accepts it without any warning. The run
hit 5 cases. In one raw `fzn-gecode` probe out of 20 identical runs the answer
was UNSAT instead of SAT (the harness-level repeat was 5/5 stable), which
suggests the builtin reads uninitialised or out-of-bounds data. That was seen
once and is not reproduced here.

**LeanFzn side.** `#cover = #lower_bound = #upper_bound` is a GC2 gate
(`countingDecodes`), so this call is rejected as malformed (exit 2) before
any verdict.

## 7. Gecode `fzn_cumulative`: mismatched arrays silently accepted

```minizinc
include "fzn_cumulative.mzn";
array [int] of int: a0 = [1];
array [int] of int: a1 = [];
array [int] of int: a2 = [0];
int: a3 = 1;
constraint fzn_cumulative(a0, a1, a2, a3);
solve satisfy;
```

- Gecode (native builtin): SAT.
- Chuffed: `Error: assertion failed: cumulative: the 3 array arguments must
  have identical index sets`.

The std assertion is skipped when Gecode's native builtin is used, so malformed
input gets an answer instead of an error.

**LeanFzn side.** `#start = #duration = #resource` is a GC2 gate
(`packSchedDecodes`), so this call is rejected as malformed (exit 2).

## 8. std `nosets.mzn` `set_le_reif`: `b` is dropped for an empty first set

Found by the V2 solver-verdict run with the std reference oracle
(`-G std` plus `nosets.mzn`), 2026-12-04.

```minizinc
include "nosets.mzn";
constraint set_le_reif({}, {1}, false);
solve satisfy;
```

- Gecode with `-G std`, and Chuffed (whose library includes `nosets.mzn`):
  SAT.
- Documented meaning (G5): `{}` is the least set, so `{} <= {1}` holds and
  `b` must be true; with `b = false` the model is unsatisfiable.

Cause, in `std/nosets.mzn`:

```minizinc
predicate set_le_reif(var set of int: s, var set of int: t, var bool: b) =
  if ub(s) = {} then
    true                 % should be: b
  ...
```

The sibling `set_lt_reif` handles the same branch correctly
(`b = (card(t) >= 1)`), and plain `set_le` is right (`true` is correct
there). Suggested fix: return `b` in the first branch. The run hit 6 cases.


## 9. Gecode `fzn_sum_set`: wrong result on valid input

Gecode replaces the std decomposition with its own `gecode_set_weights`
(`share/minizinc/gecode/fzn_sum_set.mzn`).

```minizinc
include "fzn_sum_set.mzn";
var -10..10: s;
constraint fzn_sum_set([1,2,3], [1,2,3], {0,1,2}, s);
solve satisfy;
output ["s = \(s)\n"];
```

- std, Chuffed, CP-SAT: `s = 3` (the elements of `values` in the set are 1
  and 2, with weights 1 and 2).
- Gecode: UNSAT.

With `fzn_sum_set([3,2,1], [-2,2,0], {1,2,3}, s)`, every value is selected,
so `s = -2 + 2 + 0 = 0`. std and Chuffed give `s = 0` and Gecode gives
`s = -6`.

The documentation ("the sum of the weights … where values[i1]..values[iN] are
the elements appearing in set selected") puts no condition on elements of
`selected` that are not in `values`, and none on the order of `values`. The
Gecode propagator seems to require `selected ⊆ values` and sorted `values`.
The sweep hit 12 cases, all with fixed arguments.

## 10. Chuffed `fzn_dsteiner` / `fzn_dwst`: wrong result on a one-edge graph

```minizinc
include "fzn_dsteiner.mzn";
constraint fzn_dsteiner(2, 1, [1], [2], [5], 1, [true,true], [true], 5);
solve satisfy;
```

- std, Gecode, CP-SAT: SAT. Nodes 1 and 2 and the edge 1→2 form a directed
  tree rooted at 1, with weight 5.
- Chuffed: UNSAT.

`fzn_dwst(2, 1, [1], [2], [5], 1, [true], 5)` behaves the same way: SAT
everywhere except Chuffed. With the root changed to `0`, which is not a
node, std, Gecode and CP-SAT warn "array access out of bounds" and answer
UNSAT, while Chuffed answers SAT. Both std predicates reduce to `dtree`, which
Chuffed implements natively (`fzn_dtree_int`), so the defect is probably in
that propagator's handling of node indices (an off-by-one, or 0-based
indexing).

## 11. Solver libraries: empty arrays give false where the documentation gives true

```minizinc
include "fzn_circuit.mzn";
array [int] of int: e = [];
constraint fzn_circuit(e);
solve satisfy;
```

- std: SAT. The circuit over no nodes holds vacuously (GC4).
- Gecode: `Int::circuit: Passed argument array has too few elements`, error.
- Chuffed, CP-SAT: warning `minimum of empty set is undefined`, then UNSAT.

The solver libraries compute `min(index_set(x))` before checking whether the
array is empty. The same pattern, with the same warning, appears in:

| Global | Gecode | Chuffed | CP-SAT |
|---|---|---|---|
| `fzn_circuit([])` | error | UNSAT | UNSAT |
| `fzn_subcircuit([])` | – | UNSAT | UNSAT |
| `fzn_inverse([], [])` | UNSAT | UNSAT | UNSAT |
| `fzn_symmetric_all_different([])` | UNSAT | UNSAT | UNSAT |
| `fzn_bin_packing_load([], [], [])` | UNSAT | – | – |

(– = agrees with std.) LeanFzn answers true in all of these, following the
documented sentence. This is the same kind of case as the std
`fzn_strictly_increasing_int([])` (GC4).

## 12. Chuffed and CP-SAT `fzn_cumulative`: no tasks with a negative bound

```minizinc
include "fzn_cumulative.mzn";
array [int] of int: e = [];
constraint fzn_cumulative(e, e, e, -2);
solve satisfy;
```

- std, Gecode: SAT.
- Chuffed (`% Top level failure!`), CP-SAT: UNSAT.

The documented assumptions are about the durations and resource uses only,
not the bound. With no tasks, the usage is never above the bound, so the call
is true. The natives post `b ≥ 0` (or an equivalent check) unconditionally.

## 13. CP-SAT `fzn_inverse_in_range`: abort on valid input

```minizinc
include "fzn_inverse_in_range.mzn";
constraint fzn_inverse_in_range([-1,-3], [-2]);
solve satisfy;
```

- std, Gecode, Chuffed: SAT (no entry points inside the other array's index
  set, so the call is vacuous).
- CP-SAT: `F… cp_model_fz_solver.cc:2315] Check failed:
  fz_ct.arguments[1].type == fz::Argument::INT_LIST (9 vs. 2)`, stack trace,
  `=====ERROR=====`.

The sweep hit 14 such cases. The CP-SAT FlatZinc reader expects an argument
shape that its own library's rewrite does not always produce.

## 14. CP-SAT `fzn_seq_precede_chain_int`: evaluation error on an empty array

```minizinc
include "fzn_seq_precede_chain_int.mzn";
array [int] of int: e = [];
constraint fzn_seq_precede_chain_int(e);
solve satisfy;
```

- std, Gecode, Chuffed: SAT.
- CP-SAT: `Error: evaluation error: upper bound of empty array undefined`.

This is the same shape as bug 5, in CP-SAT's own library. 8 cases.

## 15. Chuffed `fzn_connected`: SAT on the empty graph

```minizinc
include "fzn_connected.mzn";
constraint fzn_connected([], [], [], []);
solve satisfy;
```

- std, Gecode, CP-SAT: UNSAT (std reports "model inconsistency detected").
- Chuffed: SAT.

The documentation ("constrains the subgraph … to be connected") does not
settle the empty graph. LeanFzn follows std (false), and Chuffed is the odd
one out. Chuffed also answers SAT on
`fzn_connected([1,2,3], [1,2,3], [false,false], [])`, where the node array is
shorter than the node range and the other solvers reject the call. 6 cases.

## 16. CP-SAT: process abort instead of an error on mismatched arrays

| Call | CP-SAT message |
|---|---|
| `fzn_bin_packing_load([-3,0], [0], [1,-2,0])` | `Check failed: weights.size() == positions.size() (3 vs. 1)` |
| `fzn_inverse([1], [1,2])` | `Check failed: direct_variables.size() == inverse_variables.size() (1 vs. 2)` |
| `fzn_disjunctive_strict([-3], [1,3])` | `Check failed: size == Length(ct.arguments[1]) (1 vs. 2)` |

Each call is malformed, so the answer itself is not wrong. But the solver
aborts with a glog `CHECK` failure and a stack trace instead of rejecting the
model. Gecode rejects the same calls cleanly (`Sizes of argument arrays
mismatch`, or the std assertion).

## 17. Chuffed: malformed calls get a verdict

| Call | Chuffed | Others |
|---|---|---|
| `fzn_disjunctive_strict([3,0,2], [])` | UNSAT | Gecode: assertion "identical index sets"; CP-SAT: error; std: SAT |
| `fzn_disjunctive_strict([-3], [1,3])` | SAT | Gecode: assertion; CP-SAT: abort (bug 16) |
| `fzn_dag([1,3], [], [true,false], [])` | UNSAT | std, Gecode, CP-SAT: SAT |
| `fzn_inverse([1], [1,2])` | SAT | std: UNSAT; Gecode: error; CP-SAT: abort |

Chuffed's natives skip the std index-set assertions, so mismatched arrays get
an answer, and different solvers give different answers. Chuffed also stops
with a bare `=====ERROR=====`, with no message, on 25 `fzn_dag` calls where the
edge arrays are empty.

**LeanFzn side.** Task C1 closed this gap: `fzn_disjunctive`/`_strict`
require `#start = #duration` (`packSchedDecodes`), the graph predicates
require `#from = #to = #es` and in-range endpoints (`graphDecodes`), and
`fzn_inverse` requires `#x = #y` (`channelingDecodes`). The calls in the
table are therefore rejected as malformed (exit 2), never given a verdict.

---

## Not bugs (for the record)

The same run also hit malformed calls that MiniZinc rejects properly or
reports as `undefined result becomes false`: `fzn_mdd` (type error),
`fzn_bin_packing_capa`/`_load` (assertion or "Sizes of argument arrays
mismatch"), `fzn_knapsack` and `fzn_writes_seq` (out-of-bounds access becomes
false). Those are reasonable behaviours and are not listed above.

The 2026-12-05 sweep also hit these differences, which are not bugs:

- Gecode `fzn_link_set_to_booleans({0}, [false,false])` is UNSAT while std,
  Chuffed and CP-SAT say SAT. The handbook requires "the index set of bs
  must be a superset of the possible values of s", and the user-level
  `link_set_to_booleans` asserts it; Gecode's propagator enforces it at
  the `fzn_` level. LeanFzn now keeps the condition as a GC1 conjunct and
  answers false, so the std divergence is recorded as the
  `fzn_link_set_to_booleans` `set outside 1..#bs` finding. It cannot be a
  GC2 gate because a variable set has no possible-value data in the shape
  store; see the GC section of
  `flatzinc_specification_assumptions.md`.
- Chuffed `fzn_bin_packing(5, [1], [-1])` is SAT, like std. Negative
  weights violate a documented assumption, which LeanFzn keeps as a
  conjunct (GC1, `documented_findings.json`).
- Gecode `fzn_global_cardinality_low_up(_closed)` and `fzn_cumulatives`:
  already covered by bugs 6 and 7, or by malformed calls that every
  solver answers differently.
