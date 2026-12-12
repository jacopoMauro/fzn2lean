# LeanFzn — verified FlatZinc tools in Lean 4

**This project is heavily LLM-generated.** Large language models (LLMs) have
been used extensively to develop the implementation, Lean proofs, and
documentation.

LeanFzn provides a parser, a solution checker and a certified finite-domain
solver for FlatZinc. Shared formal semantics connect parsed models, checked
solutions and solver results.

- **Parser:** soundness and completeness with respect to the project's
  declarative grammar.
- **Solution checker:** verified checking of integer, Boolean and set models
  using supported standard predicates and global constraints.
- **Core solver:** certified array-based finite-domain search with propagation,
  learned clauses, conflict analysis, backjumping and branch-and-bound.

By default, the public `solve` command prioritizes variables using
conflict-driven activity (`--var=act`). For optimization it tries each variable's
previous incumbent value first (`--val=incumbent`), falling back to the smallest
remaining value before the first incumbent, and enables Luby restarts after the
first incumbent; `--opt=seeded` defaults to the smallest value (`--val=min`)
instead. These options control search order; minimization or maximization is
specified by the model's `solve` item.

If Core gives up, satisfaction reports unknown with the recorded diagnostic
cause when available, and optimization reports incomplete; both use exit
code 4. Already streamed
incumbents remain valid; no UNSAT or optimality marker is emitted for an
incomplete run. Options Core does not implement are usage errors, with no
implicit engine switching.

The language reference is **MiniZinc 2.11.0**, pinned to commit
`aac81d56847356090a4d915576e8719d196a1395`. See the
[vendor reference](specification/minizinc-2.11.0/README.md) and
[formalization assumptions](specification/flatzinc_specification_assumptions.md).
Float syntax and semantics are outside the supported fragment; strings are
supported in annotations.

**Contents:** [Status & maintenance](#repository-status-and-maintenance) · [Using LeanFzn from MiniZinc](#using-leanfzn-from-minizinc) ([Limitations](#limitations)) · [Guarantees & supported scope](#guarantees-and-supported-scope) · [Repository structure](#repository-structure) · [Building & running](#building-and-running) · [Tests & audits](#tests-and-audits)

## Repository status and maintenance

The production CLI uses the certified Core solver. The retired Legacy solver,
its exclusive tests and build targets have been removed. Shared proof foundations
remain under `Solver/`; current tests retain exhaustive-enumeration checks and
independent Gecode comparisons.

The project certifies a solver for a restricted finite-domain fragment.
Language conformance beyond the reviewed contracts and completeness remain
open; exportable certificates are out of scope. The semantic inventory passes `--require-clean`: 218
implemented names, 281 review rows (185 reviewed, 11 restricted, 15 extension,
70 unsupported) and no open recorded findings. Eleven
rows retain explicit restrictions: six have public admission gates and five
native contracts are excluded from public checking and compilation. The
inventory check validates policy evidence but does not prove upstream
equivalence. Solver compilation supports fewer shapes than the solution checker.

Every verdict the public driver returns passes through the gated model
(`LeanFzn/Integration/Public/Gate`): a raw constraint model reaches an answer
only through `gate`, and `audits/check_gate_usage.py` rejects any other route.
The MiniZinc 2.11.0 / Gecode 6.6.0 oracles (`bash audits/install_oracles.sh`)
are mandatory for the gates: a missing oracle fails the run instead of being
skipped. Compiler-level substitutions (`@[csimp]`, `@[implemented_by]`) are
admitted only with a registered equality theorem that
`bash audits/check_native_seams.sh` accepts, backed by the inventory in
`audits/native_seams.json`. Every row states `ref = impl` for all inputs; an
extra premise on an unconditional seam is rejected by kernel type inference,
and `--self-test` exercises a broken target and four premise shapes.

See [audits/STATUS.md](audits/STATUS.md) for the assurance boundaries, the
latest validation evidence with its commit, the open gaps and the next steps.

Keep generated logs, benchmark runs and temporary experiments under ignored
`tmp/`. Python bytecode caches, `.lake/` build outputs and machine-local editor,
container and MCP settings are ignored. Preserve the committed PGO profile,
vendored specification, benchmark inputs and current validation tools: they
support builds, reproducibility or validation. See [Tests/README.md](Tests/README.md)
and [audits/README.md](audits/README.md) for the maintained checks.

## Using LeanFzn from MiniZinc

[minizinc-wrapper/](minizinc-wrapper/README.md) registers LeanFzn as a MiniZinc
solver. The primary route is the Docker image (MiniZinc 2.11.0 with LeanFzn as
the default solver):

```bash
docker build -f minizinc-wrapper/Dockerfile -t leanfzn-minizinc .
docker run --rm -v "$PWD:/work" leanfzn-minizinc model.mzn data.dzn
```

To add it to an existing MiniZinc instead, run `minizinc-wrapper/install.sh`
(it also installs the pinned MiniZinc 2.11.0 if needed) or follow the manual
steps in that README, then `minizinc --solver leanfzn model.mzn`. The
wrapper is not part of the certified code: it translates flags and output and
passes on only the verdicts `leanfzn solve` prints. See
[Limitations](#limitations) for the one-solution restriction on `-a` and `-n`.

### Limitations

`-a` (all solutions) and `-n N` with N > 1 are not supported for satisfaction models: LeanFzn returns at most one solution and prints a note; for optimisation models `-a`/`-i` stream each improving solution.

- Floating-point models are not supported: `float` declarations, float and exponent literals, and FlatZinc float builtins are refused by `solve` and `check` with an `unsupported model` message containing "floating-point" and the marker's line and column, and exit 3.
- Every FlatZinc integer and Boolean builtin is accepted with constant or variable arguments in any position, including `array_int_maximum` and `array_int_minimum` over arrays of any length.
- The solver still refuses some shapes of the scheduling and packing globals (`fzn_cumulatives`, `fzn_cumulatives_decomp`, `fzn_bin_packing`, `fzn_geost`, `fzn_geost_bb`, `fzn_geost_smallest_bb`), the flattened lex and diffn families (`fzn_lex2`, `fzn_strict_lex2`, `fzn_lex_chain_less_int`, `fzn_lex_chain_lesseq_int`, `fzn_lex_chain_lesseq_orbitope`, `fzn_diffn_k`, `fzn_diffn_nonstrict_k`), the MDD globals (`fzn_cost_mdd`, `fzn_mdd_nondet`) and one shape of `fzn_global_cardinality_low_up_closed`. They are outside the admitted solver fragment (the nested lex/diffn matrices have no FlatZinc ABI form at all): `solve` reports them as unsupported and exits 3 instead of guessing, and MiniZinc displays `=====UNKNOWN=====`.
- LeanFzn is currently slower than Gecode: on the 40-model MiniZinc Challenge set, one instance per problem with a 20 s limit, LeanFzn finds a solution for 14 models while Gecode finds one for 25.

## Guarantees and supported scope

The [reviewed FlatZinc semantic inventory](specification/minizinc-2.11.0/predicates_and_globals_report.md)
compares every implemented predicate with pinned upstream contracts. It records
signature, representation and semantic restrictions alongside repaired findings;
the assurance table below is relative to the project's formal semantics and
must not be read as unconditional upstream conformance. Check review freshness
with `python3 -B audits/check_semantic_inventory.py`; the gate also runs it
with `--require-clean`. All 15 recorded findings are
marked repaired, including repairs that explicitly restrict the admitted ABI.
Passing this check establishes review coverage and freshness; upstream semantic
correspondence remains a separate proof obligation.

The table below is the assurance map for the whole release.  A row is a
*claim* plus the theorem or executable gate that establishes it; the last
column states the assumptions and the trust that remains outside the proof.

| Property | Established by | Assumptions and remaining trust |
| --- | --- | --- |
| MiniZinc front-end and standard-library decompositions (trust boundary) | No LeanFzn proof: MiniZinc 2.11.0's compiler and standard library are trusted to produce the FlatZinc that LeanFzn checks | Every theorem and certified verdict is about the FlatZinc file. `minizinc-wrapper/mznlib/` keeps no global native by default, so every global in a MiniZinc model reaches LeanFzn as its standard-library decomposition; those decompositions are trusted but unverified, and some contradict their documentation ([`bug_minizinc.md`](specification/bug_minizinc.md), items 4, 5 and 8). A hand-written `fzn_all_different_int` wrapper is compiled through a proved translation and available opt-in in `minizinc-wrapper/mznlib-optional/`, but it is withheld from the default library because the 30 s corpus A/B shows a systematic outcome regression (see [`minizinc-wrapper/README.md`](minizinc-wrapper/README.md#keeping-globals-intact-mznlib)). A certified UNSAT can therefore be right about the FlatZinc file and wrong about the MiniZinc model. |
| Character-level lexing and exact AST recognition | `Lexical.tokenize_correct`, `Lexical.parseModel_iff_sourceGrammar`, and the existing token-parser soundness/completeness proofs | Independent `Lexes` covers all Lean Strings under the declared non-float/R11 lexical policy. Correspondence of that chosen policy and token grammar to every upstream convention remains a separate obligation. |
| Solution assignment grammar and parsing completeness | `parseSolution_ok_iff_valid`, `parseSolution_eq_ok_iff_grammar`, `Checker/SolutionGrammar` (independent of the parser) | Covers the supported assignment fragment (scalars, one-dimensional arrays, sets, bools, ints). Floats and general MiniZinc expressions are outside the grammar and are rejected. |
| Solution text/value round trip | `emitCertifiedSolution_roundTrip`, `parse_emitCertifiedSolution_of_satisfies`, `parse_emitCertifiedSolution` | Requires `Satisfies` (or the stated store-typing contract) and `PrintableSolutionName` for every emitted declaration; set equality is extensional. No parser-success premise is assumed. The driver checks names with `outputNamesPrintableB` before searching and refuses a failing model as unsupported (exit 3); `solution_entries_bind_of_gate` discharges the name premise from that check. |
| Separator, optimum and status-marker handling | `Checker/Proofs/SolutionSeparators` (`classify_renderSolutionTokens_ident`, `stripSeparators_terminated`), `tests_check`, `Tests/Cli/test_check_separators.py` | Exact frozen marker list after dropping one trailing CR and ASCII space/tab padding. No general MiniZinc status-stream grammar is claimed; malformed prefixes stay content. |
| Gated satisfaction verdicts (public guarantee) | `gatedSolveModel_sat_correct`, `gatedSolveModel_unsat_correct`, `gatedSolveModel_unsat_correct_raw` | Needs only `GatedModel`, which carries the gate's premise. UNSAT quantifies over parameter-honest stores only; an incomplete run is unknown and is never an UNSAT claim. |
| Satisfaction SAT and UNSAT over source semantics | `solveModel_sat_correct`, `solveModel_unsat_correct`, `compileFull_exact`, `compileFull_covers` | Requires `WellFormed fullSig m` and successful compilation of the supported fragment. This is the source-semantics row that the gated row above discharges for public use. |
| Gated optimality (public guarantee) | `gatedOptimizeCore_solution_sound`, `gatedOptimizeCore_improving`, `gatedOptimizeCore_optimal`, `gatedOptimizeCore_unsat`, `gatedOptimizeCore_unsat_raw`, and the seeded/LNS variants `gatedOptimizeCoreSeed_*`, `gatedOptimizeCoreLns_*` | Requires a completed run. An incomplete run keeps its valid incumbents but makes no optimality claim. |
| Optimization optimality and objective value | `optimizeCore_optimal`, `optimizeCore_unsat`, `compileOpt_exact`, `compileOpt_covers`, `compileOpt_optimal` | Requires a completed run (`run.complete = true`), `WellFormed fullSig m`, and successful compilation. This is the source-semantics row that the gated row above discharges for public use. |
| Report terminal class, markers and exit codes | `satisfaction_report_truthful`, `optimization_report_truthful`, `terminalKind_marker_sound`, `terminalKind_no_marker_of_incomplete`, `terminalKind_exit_eq` | Back-translation starts from the actual `solveModel`/`optimizeCore` result. `Truthful` is `True` for unknown, incomplete and unsupported results, so a non-answer cannot become a claim. |
| JSONL encoding and transport | `Report/Proofs` (`terminal_toJson_event`, `terminal_toJson_exit`, `error_toJson_exit`) and `Tests/Cli/test_protocol.py` | `Lean.Data.Json`'s printer/parser and byte output are trusted; object member order is unspecified and consumers must decode, not byte-compare. |
| Python MiniZinc wrapper | `Tests/Audits/test_wrapper_protocol.py`, `Tests/Audits/test_wrapper.py`, `minizinc-wrapper/test.sh` against pinned MiniZinc 2.11.0 | The Python process/pipe/cancellation layer is tested, not formally verified; the tests are a finite matrix over committed scenarios. |
| Gated public verdicts | `Gate`/`GateProof`: the driver answers only through `GatedModel`; `audits/check_gate_usage.py` rejects other routes | The gate is proved for the satisfaction and optimization routes (the `gated*` rows above) and threaded through the portfolios and phased routes; the portfolio merge of gated results goes through `gate`. |
| Native substitutions | `audits/native_seams.json` seam theorems, `audits/check_native_seams.sh` | Every `@[csimp]`/`@[implemented_by]` entry needs a registered equality theorem; an unconditional seam may not carry an extra premise (checked by inference on the elaborated type) and a guarded seam must name a carrier. `audits/checker_performance.md` records the before/after timing. |
| Lean/C code generation and release artifacts | `audits/run_axiom_audit.sh`, `audits/check_module_boundaries.py`, `audits/run_gates.sh`, `audits/run_release_gates.sh` | These gates check axiom hygiene, module boundaries, tests and the isolated PGO/non-PGO cohort; a passing release run is not established by this table. The compiler, LLVM/clang, linker and OS runtime remain trusted; the release cohort is finite evidence, not a proof of compiled-code correctness. The Docker image rebuilds from the same source and is not itself gated. |

### Parser

`LeanFzn.Parser.parseModel_ok_iff_valid` states that parsing succeeds exactly
when the input satisfies `ValidFlatZinc`. Parser soundness and completeness
also identify the AST produced by a grammar derivation. The recursive-descent
parser's fuel bound is proved sufficient.

`LeanFzn.Parser.Lexical.tokenize_correct` independently characterizes successful
lexing on every Lean String, preserving the exact token values. Its `Lexes`
relation imports only shared token data and contains no implementation calls.
`parseModel_iff_sourceGrammar` composes that certificate with `GrModel` and
identifies the exact AST from source characters. The older `ValidFlatZinc`
API is retained for compatibility.

The declared policy covers maximal words, integer/radix boundaries, comments,
whitespace, greedy byte escapes and UTF-8 string values. Raw CR and LF inside
quoted strings are rejected; escaped linebreaks are allowed. This is a proof
against the explicit independent policy, not a mechanical derivation of that
policy from the entire upstream language reference. See the
[formalization assumptions](specification/flatzinc_specification_assumptions.md).

### Admitted source fragment

Public checking and compilation enforce `Semantics.Admission.Admitted` before
constraint evaluation or literal folding. Restricted packing/scheduling calls
must meet checked constant/parameter and array-shape premises; regular calls
use the declared flat row-major matrix ABI. Geost's three native entries,
`fzn_cost_mdd` and `fzn_mdd_nondet` are explicitly unsupported, including ground
calls. See the [admission table](specification/minizinc-2.11.0/predicates_and_globals_report.md#t2-admission-review--17-november-2026-shape-gates-revised-6-december-2026)
for the precise checker fragment. Admission does not imply solver compilation
support. The explicitly named `checkSemanticModelSolution*` functions and raw
interpreters describe internal project semantics and do not establish public
native admission.

### Solution checker

`leanfzn check` checks supplied solutions against the model's domains,
initializers and constraints. It establishes static well-formedness, supported
predicate names and valid solution entries before checking satisfaction.
Solution entries must name declared variables, with no duplicate assignments
or parameter reassignment. Model parameters retain their declared values.

`LeanFzn.Checker.checkModelSolution_correct` characterizes acceptance in terms
of explicit source admission and the formal model semantics. `checkModelSolution_accepted` additionally ties
that satisfying store to the values written in the solution and the model's
parameters. The executable fast entry is proved equivalent to the verified
entry by `checkModelSolutionFast_eq`.

The checker covers standard arithmetic, Boolean and set
predicates and supported global constraints. Unknown or unsupported predicates
produce an explicit unsupported outcome. The predicate definitions and coverage
lists live in `LeanFzn.Semantics` and `LeanFzn.Checker.Globals`.

The checker accepts solver output containing several solutions separated by
exact `----------` lines and checks each solution.  ASCII spaces/tabs and one
trailing carriage return are permitted around a marker; `----------garbage`,
`==========garbage` and other malformed prefixes are ordinary content and are
rejected by the assignment grammar.  `==========` and the `=====…=====` status
markers are not candidate solutions: status/comment/blank-only input is
reported as `no solution in the input` (exit 4).  The checker reports the first
failing solution.

### Certified solver

`leanfzn solve` compiles supported, statically well-formed satisfaction models
with finite nonempty integer/Boolean domains. It propagates constraints and
learns entailed clauses using an array-based trail and clause database.
Conflict analysis tracks root entailment, so literals already false at the root
are discharged from the learned clause instead of being stored again. Learned
clauses carry packed-literal intern hints through that path; every hint is
revalidated against the live literal table before reuse, and a stale index
falls back to ordinary interning.
Unsupported declaration or constraint forms are reported explicitly.
`solve minimize/maximize <int variable>` uses certified branch-and-bound;
the final `==========` marker is backed by UNSAT under the improving bound.
A verified rank-decomposition checker replays Gecode's `circuit` flattening
for the `tsptw` family; its 2-cycle seed clauses are not registered by the
default engine. See
[RankCircuit.lean](LeanFzn/Compiler/RankCircuit.lean) and
[Proofs/RankCircuit.lean](LeanFzn/Engine/Proofs/RankCircuit.lean).

The accepted constraint families are `int_eq`, `int_ne`, `int_le`, `int_lt`,
`int_plus`, `int_times`, `int_min`, `int_max`, `array_int_minimum`, `array_int_maximum`
(including supported literal-operand shapes), `int_abs`, `int_div`, `int_mod`,
`int_lin_eq`, `int_lin_le`, `int_lin_ne`, `bool_not`, `bool_and`, `bool_or`,
`bool_eq`, `bool_xor`, `bool2int`, `bool_clause`, `array_bool_and`, `array_int_element`,
`array_var_int_element`, `array_var_bool_element`, the reified forms
`int_eq_reif`, `int_le_reif`, `int_ne_reif`, `int_lin_eq_reif`,
`int_lin_le_reif`, `int_lin_ne_reif`, `all_different`, and its kept
FlatZinc form `fzn_all_different_int`. Constant-set `set_in` and supported `set_in_reif`
forms are also compiled; the front end can fold membership restrictions into
finite integer domains. Bounded scalar set variables (`var set of lo..hi` or
`var set of {...}`) used by `set_in(k,S)` or `set_in_reif(k,S,b)` with an
integer-literal `k` are expanded into one Boolean per universe value by a
certified pass; an out-of-universe member is false, so an unreified
out-of-universe membership compiles to certified UNSAT. A certified shape
pass first rewrites the finite set shapes `set_in_reif(x,S,b)` with a
variable integer `x`, unreified `set_in(x,S)`, `set_card(S,k)` for a declared
set `S` (variable or literal result), `set_union` over declared or literal
finite sets, `set_intersect` over declared or literal finite sets, and
`array_var_set_element(i,[S…],T)` over an explicit set array
and a declared finite target into scalar membership/equality bits, Boolean
conjunctions, `bool2int` aliases, clause rows, one `bool_and` row per value
for intersection, and one
`array_var_bool_element` row per value of the element/target universe;
unhandled set shapes are never dropped. See
[SetIn.lean](LeanFzn/Compiler/SetIn.lean),
[SetShape.lean](LeanFzn/Compiler/SetShape.lean) and
[SetExpand.lean](LeanFzn/Compiler/SetExpand.lean).

Ground constraints whose arguments are all literals are decided during
normalization by the executable semantics: a true constraint is removed and a
false one becomes an accepted always-false row, so it compiles to certified
UNSAT instead of being dropped. Fixed-variable propagation
([Fixed.lean](LeanFzn/Compiler/Fixed.lean)) exposes ground calls over
singleton integer ranges (`var k..k`) and literal-initialized scalar variables,
and rewrites literal set initializers into defining `array_var_set_element`
rows. Reified integer predicates with a literal Boolean result are rewritten to
the plain predicate (`true`) or its checked negation (`false`); this includes
`int_lt_reif`, `int_ge_reif` and `int_gt_reif`. Variable-result forms of those
predicates, linear literal-`false` results, constant-argument shapes of the
Boolean/arithmetic/linear/element builtins, `int_pow`, `array_bool_or`,
`array_bool_xor`, `all_different_except_0`, and the remaining finite set
relations are handled by the certified finite-domain table/clause pass in
[SetShape.lean](LeanFzn/Compiler/SetShape.lean) when the product of argument
domain sizes stays within the 2048-row table limit (`shapeTableLimit`); larger
shapes stay unsupported (exit 3). `set_card(R,x)` with a
literal or range set `R` is rewritten to `int_eq(x, |R|)` using the distinct
cardinality of `R` (duplicates counted once, reversed ranges empty); parameter
sets and set variables are handled only by the separate supported set passes. See
[LiteralFold.lean](LeanFzn/Compiler/LiteralFold.lean).

`int_gt` and `int_ge` are also accepted for variable–constant comparisons.
Variables must be scalar Booleans or integers with an explicit finite range or
enumerated domain, except that a bare `var int` is accepted when the
constraints force a finite interval. An untrusted recognizer proposes a bound
certificate and a verified checker replays it from the declared bounds:
reified equalities under a two-sided clause split, a forced Boolean branch, or
a linear equality row whose other terms are bounded. The checked interval
replaces the declaration before compilation; every unbounded integer variable
must have one, so a bare `var int` with no derivation stays unsupported and no
default or invented range is ever used. Coefficients other than ±1 are handled
with exact integer inequalities (the recognizer's floor/ceiling division is
never trusted), and a zero coefficient is rejected. See
[Bounds.lean](LeanFzn/Compiler/Bounds.lean).

A scalar variable may carry a literal initializer (integer, Boolean, or finite
set), or an initializer naming a scalar parameter; the front end turns integer
and Boolean initializers into fixed-value constraints (`int_eq` for integers,
`bool_not` for Booleans) and literal set initializers into defining
`array_var_set_element` constraints before compilation. Identifier initializers
to non-parameter variables remain unsupported. Literal scalar and array
parameters and the supported variable-array aliases are normalized before scalar
compilation; scalar
`int`/`bool` parameters are substituted by their declared values in constraint
arguments and initializers. Literal integer/Boolean parameter arrays are still
inlined as before, and set parameters remain limited to the supported
constant-set membership forms. Objectives must name an integer slot.

Support also depends on the argument form. Linear constraints require inline
arrays of literal integer coefficients and scalar variable names, matching array
lengths, and a literal integer right-hand side. `all_different` requires an
inline array of scalar variable names; `fzn_all_different_int` additionally
accepts inline integer-literal entries, which normalization pins into
auxiliary singleton slots before extraction. The compiler accepts a matching
bodiless `predicate` declaration by erasing it before translation, but the
default MiniZinc library ships no such wrapper, so a MiniZinc `all_different`
normally arrives decomposed. The `fzn_all_different_int` wrapper is available
opt-in at `minizinc-wrapper/mznlib-optional/`. Supported parameter arrays and variable-array aliases may also supply these
arguments after normalization. Other predicates accept the variable/literal
forms implemented by the [constraint extractor](LeanFzn/Compiler/Extract.lean)
and [compiler](LeanFzn/Compiler/Compile.lean). Scalar `int`/`bool` parameters
are substituted by their declared literal values before the literal folds and
compilation, so every constraint shape that accepts the corresponding literal
is reachable through a scalar parameter. Arbitrary parameter expressions and
array parameters in scalar positions remain outside the fragment; literal
parameter arrays are inlined as described above. See
[Fragment.lean](LeanFzn/Compiler/Fragment.lean).

| Unsupported feature | Why it is outside the current solver fragment |
| --- | --- |
| General objective expressions | Certified optimization currently requires a plain integer variable objective. |
| Unbounded `var int` without a proved bound derivation | Search enumerates finite domains. A bare `var int` is accepted only when a checked certificate (case split, forced branch, or linear row) bounds it; otherwise compilation reports unsupported. |
| Set variables outside the supported finite shapes | Bounded scalar set variables are supported through literal membership, variable-element `set_in(x,S)` and `set_in_reif(x,S,b)`, `set_card(S,k)` for a declared set `S`, `set_union` and `set_intersect` over declared or literal finite sets, `array_var_set_element(i,[S…],T)` over an explicit array of declared finite sets or set literals with a declared finite target, and finite-domain table encoding (up to 2048 rows) for `set_eq`, `set_ne`, `set_le`, `set_lt`, `set_subset`, `set_superset`, their reified forms, `set_diff`, and `set_symdiff`. Larger set-table domains, general set-array uses outside these shapes, and unbounded `var set of int` are not compiled (exit 3). |
| General array variable declarations/indexing | The front end supports aliases of scalar integer/Boolean slots and the compiled element/array families; arbitrary array storage and general index expressions remain unsupported. |
| Variable initializers | Literal scalar initializers (integer, Boolean, and finite set) and initializers naming a scalar parameter are expanded into defining constraints. Non-parameter identifier initializers are not expanded; array initializers are handled only by the supported variable-array alias inlining above. Express other relationships as constraints. |
| General parameter expressions | Scalar `int`/`bool` parameters are substituted by their declared values. Literal integer/Boolean parameter arrays are inlined and supported constant-set membership remains available; arbitrary parameter expressions and array parameters in scalar positions remain outside compilation. |
| Predicate declaration items | The compiler accepts a bodiless `predicate` declaration only when its parameter list matches an allowed external signature (currently `fzn_all_different_int`) and erases it before translation; all other predicate declarations are rejected (exit 3). |
| Empty variable domains | The MiniZinc 2.10 flattener does not emit an empty scalar domain (its Boolean contradictions are constraints, which the literal fold already decides), so this is not a produced shape. A raw FlatZinc empty range (`var 1..0: x`) is still rejected honestly with exit 3; the solver gate does not invent a certified UNSAT for it. |
| General set constraints and other globals | Only implemented argument patterns and constraint translations have a certified solver route. Constant-set membership, constant-set `set_card`, bounded-set literal membership, variable-element membership and reified membership, declared-set `set_card`, finite `set_union`, finite `set_intersect`, `array_var_set_element` over explicit set arrays, and small-domain table encodings (up to 2048 rows) of `set_diff`/`set_symdiff`/`set_eq`/`set_ne`/`set_le`/`set_lt`/`set_subset`/`set_superset` (+ reified forms) are supported; larger tables and other set-array uses are not. |
| Propagation strength | Core registers dedicated propagators for selected arithmetic, linear, order, Boolean and element shapes, with a generic checking propagator for remaining shapes. A compiled constraint may therefore be checked without strong domain pruning. |
| Other argument forms of the listed predicates | Compilation only covers specific argument patterns; the predicate name alone does not guarantee acceptance. |

For parsed, well-formed models outside this fragment, `solve` reports an
unsupported reason and exits with code 3. Floating-point source is refused
after the parse fails: an `unsupported model` message reports the marker's line
and column and the exit code is 3. Other syntax outside the parser's language
keeps the parse error and exit 2.

`LeanFzn.Core.solveModel_sat_correct` and `solveModel_unsat_correct` connect
Core results to source-model semantics. Core stores entailed clauses with
erased proofs, checks SAT assignments with `fitsB && accepts`, and derives
UNSAT from an entailed empty clause. A failed domain conversion, exhausted
search fuel or internal analysis give-up returns unknown; it never invokes
the old solver.

All UNSAT and optimality statements are relative to the supported fragment and
to *parameter-honest* stores: a store that rebinds a parameter is not a
candidate solution and cannot witness an UNSAT or beat an optimum. The CLI
establishes static well-formedness and checkable predicate names before it
checks a supplied solution, and it rejects assignments to parameters, unknown
names or duplicate names. Completeness of solution parsing is a statement about
the assignment grammar; it is separate from solver termination and from
deciding every syntactically valid FlatZinc model. Models outside the
compilation fragment are reported unsupported (exit 3), and exhausted or
resource-limited search is unknown (exit 4), never UNSAT or optimal.

New optimization solutions are always valid and strictly improving. A completed run additionally proves that its final solution is optimal, or that the model is unsatisfiable if no solution was found. Core may stop incomplete, leaving the best solution found without an optimality guarantee.
Wide enumerated domains are represented directly as sparse domains. For
example, `var {0,1000000}: x; solve satisfy;` is solved by Core (and
`minimize x` completes at 0) without falling back to the old solver. A
conversion failure or an ordinary single-worker engine give-up still returns
unknown (exit 4); an internal report/checker/sink contradiction returns 2.
Certification supplies correctness guarantees for returned claims, not
practical running-time or decision-coverage guarantees.

Single-worker and portfolio guarantees are attached to the source result, not
to the process that produced it.  The ordinary single-worker path prints the
store of a proved SAT result and accepts UNSAT/optimality only from a completed
proof; it does not re-run the checker on its own witness.  With `--threads=N`,
each worker is still an independent certified Core run, and the driver adds a
runtime consistency gate: every candidate incumbent is rendered and rechecked
with `checkModelSolutionFast` (proved equal to the verified front door) before
printing, and a completed optimization proof is reported only when its optimum
equals the best already-printed checked incumbent.  That recheck is defence in
depth against wiring/rendering mistakes; it does not replace the per-worker
theorem.  The rank-circuit 2-cycle seed clauses are proved entailed by the
offline checker, but they are deliberately not registered by the default
engine; `tests_rank_circuit` is offline evidence and no active search guarantee
is claimed for those seeds.  A checker rejection, report-sink failure, internal
worker exception, or UNSAT/optimum contradiction is a typed internal error
(exit 2), never an `incomplete` result; exit 4 is reserved for genuine search
exhaustion such as a conflict cap or give-up.

## Repository structure

| Component | Responsibility |
| --- | --- |
| `Syntax/`, `Parser/` | AST, lexer, grammar, parser, printer and recognition proofs |
| `Semantics/` | Model/store meanings and predicate interpretations |
| `Checker/Runtime/`, `Checker/Proofs/` | Executable checking and correctness/equivalence proofs |
| `Compiler/`, `Compiler/Proofs/` | Normalization, constraint/domain/objective compilation and correspondence |
| `Solver/Core/`, `Solver/Propagation/` | Shared domains, assignments, constraint/literal semantics and proof foundations |
| `Engine/` | Production Core: arrays, compact domains, watches, propagators, trail, queue, analysis and search |
| `Integration/Optimization/{Basic,Partial}.lean` | Generic branch-and-bound and partial certified solver interface; no Legacy imports |
| `Integration/Public/` | Core-only source solving, linear/seeded optimization and CLI driver |
| `Integration/Config/`, `Integration/Emit/` | Shared options, source annotations and output rendering |
| `Integration/Report/` | Typed solver reports, JSONL transport and report correctness proofs |
| `Cli/` | Parser/checker I/O and the Core-only solve command |

Paths above are relative to `LeanFzn/`. The public `LeanFzn.lean` and
`Integration.lean` umbrellas expose Core APIs. Shared reference definitions
needed by current compiler and propagation proofs remain under `Solver/`.

### Solver structure

```text
FlatZinc -> Parser -> Compiler -> Engine.Search / Engine.Incremental
                                      |
                       Integration.Public.Solve / Optimize / Seed
                                      |
                       Integration.Public.Driver -> Cli.Main

```

Proofs are separated in Parser, Checker, Compiler and Engine's queue/domain
layers. Certified propagator constructors keep the entailment lemmas needed to
construct their outputs nearby. Other Engine and shared Semantics modules still
combine definitions and proofs.

[code-structure.md](code-structure.md) gives the DAG
and canonical reading paths.

## Building and running

Requires Lean 4.36.0; `elan` uses the version specified in `lean-toolchain`.
The package build applies the committed LLVM PGO profile in `pgo/`
(see `pgo/README.md` for provenance and regeneration).

```sh
# Build the library and CLI.
lake build LeanFzn leanfzn

# Build individual components.
lake build LeanFzn.Parser LeanFzn.Checker
lake build LeanFzn.Engine

# Parse a model, printing its AST.
lake env leanfzn model.fzn
echo 'solve satisfy;' | lake env leanfzn -

# Check supplied solutions.
lake env leanfzn check model.fzn solution.txt

# Solve a supported satisfaction model.
lake env leanfzn solve model.fzn
```

Solve input can be a file, `-`, or stdin when the file argument is omitted.

#### Search options

With no search flags, a Core run uses `--var=act`. `--val` defaults to
`incumbent` for `--opt=linear` and to `min` for `--opt=seeded`; an explicit `incumbent` is also supported. The options below control variable selection, value selection,
optimization and restarts.

| Option | What it does |
| --- | --- |
| `--engine=core` | Use the array-based Core solver, which is already the default. |
| `--report=text` | Default output: FlatZinc text format (`----------`, `==========`, `=====UNSATISFIABLE=====`) projecting declared variables annotated with `output_var` or `output_array` in declaration order (proved projection `emitSelectedSolution_projection`). |
| `--all-vars` | Emit every declared variable in text mode (full input accepted by `leanfzn check`). |
| `--report=jsonl-v1` | Opt-in frozen JSONL v1 stream on stdout (see [solver_protocol.md](specification/solver_protocol.md)); keeps full `entries` alongside `model.outputs` and selects the same Core solver and search. |
| `--var=minc` | Choose an unfixed variable with the fewest remaining allowed values. |
| `--var=annot` | Prioritize variables using the model's search annotation groups; break equal priorities by smallest remaining domain. |
| `--var=act` | Prioritize variables involved in learned conflicts, using scores that decay over time. Break equal scores by smallest remaining domain. |
| `--var=domwdeg` | Use conflict activity with larger score increases for variables whose current domains are smaller. |
| `--var=wdeg` | Choose the variable with the smallest current domain divided by one plus the number of conflict explanations that mentioned it. Break ties by smallest domain, then lowest index. |
| `--val=min` | Try the selected variable's smallest remaining allowed value first. For Booleans, try `false` first. |
| `--val=max` | Try its largest remaining allowed value first. For Booleans, try `true` first. |
| `--val=median` | Try an allowed integer near the midpoint of the remaining lower and upper bounds; fall back to the minimum if none is found nearby. |
| `--val=act` | With `--var=act`, `domwdeg` or `wdeg`, reuse the last saved value if it is still allowed; otherwise try the minimum. With other variable policies, try the minimum. |
| `--val=annot` | Follow supported integer-value ordering annotations in the model. Split annotations are approximated by choosing the minimum or maximum. |
| `--val=incumbent` | During optimization, try each variable's value from the previous solution first, falling back to the minimum when needed. This is the default for `--opt=linear` and is also available with `--opt=seeded`; the seeded driver seeds each round's phases from the previous incumbent. |
| `--opt=linear` | Find a solution, require a strictly better objective, and repeat until the improving bound is proved infeasible or Core stops incomplete. This is the default optimization mode. |
| `--opt=seeded` | Perform the same improving-bound search while retaining certified learned clauses between optimization rounds. |
| `--primal=lns` | Run a bounded large-neighborhood search around each incumbent before the complete linear loop. The pre-phase only proposes checked incumbents; only the ordinary loop can prove optimality or UNSAT. Off by default. |
| `--primal-time=N` | Set the per-neighborhood step budget for `--primal=lns` (default `1000`). |
| `--restart=none` | Keep searching without scheduled restarts. This is the default for the first optimization round; the linear driver enables Luby restarts after the first incumbent. Pass `--restart=none` explicitly to disable restarts for the whole run. |
| `--restart=luby` | Restart at conflict thresholds determined by the Luby sequence from the first round, returning to root decisions while retaining learned clauses. |
| `--restart=geom` | Restart at geometrically increasing conflict thresholds from the first round, doubling the threshold after each restart while retaining learned clauses. |
| `--restart-base=N` | Set the base conflict threshold for `luby` or `geom` restarts, including the linear driver's automatic after-incumbent Luby schedule. The default is `100`; `N` must be positive. An explicit `--restart=none` rejects a non-default base. |
| `--conflict-limit=N` | Stop the Core search of each optimization round after `N` conflicts, then exit 4 with the counters and cause `conflict limit reached`. This is a diagnostic measurement cap, not a wall-clock limit; it never changes a completed verdict, and `N` must be positive. |
| `--threads=N` | Run an opt-in portfolio of `N` independent certified workers (`1..8`). For linear optimization each worker compiles its own problem and runs one of `act/incumbent`, `minc/incumbent`, `wdeg/incumbent` or `annot/annot`; workers 5–8 repeat those strategies with after-incumbent Luby base 50 instead of 100. Only strictly improving checker-accepted incumbents are printed, and the first completed proof is reported only when its optimum matches the best printed incumbent. For satisfaction models the strategies use `value=act` or `value=annot`, and the first completed SAT or UNSAT verdict wins; a SAT witness is printed only after the checker accepts it. `--threads=1` is the ordinary single-threaded driver. The option is rejected with a preset, `--var`/`--val`, `--opt=seeded` or `--primal`. |
| `--strategy=default` | Select a preset with `--var=minc --val=act`, linear optimization and no scheduled restarts. |
| `--strategy=annot` | Select both `--var=annot` and `--val=annot` to use the model's search annotations. |
| `--strategy=lns` | Select `--var=annot --val=incumbent --opt=linear --primal=lns`. |
| `--prop=auto` | Use Core's automatic event-driven propagation scheduling. This is the default. |
| `--presolve=none` | Skip a separate presolve phase. Normal Core propagation still runs during search. This is the default. |
| `--presolve=dedup` | Remove syntactically duplicate compiled constraints while preserving the search box, objective slot and source reconstruction. Rejected with `--opt=seeded`. |
| `--stats` | Print search counters (including the deepest decision level reached), linear-optimization compile/search timing, and completion/give-up status to stderr. Counters that are unavailable are shown as `-`. |
| `--phase-stats` | Dev diagnostic: print one stderr line per compiler/search phase with this phase's wall time, cumulative wall time, current `VmRSS` and peak `VmHWM`. It never changes stdout, exit codes or counters; specialized seeded/LNS/portfolio paths print a note and run the ordinary driver. It is text-mode only: combining it with `--report=jsonl-v1` is a usage error (exit 2) and emits no phase lines. |

Presets are applied first; explicit flags override their settings. Without a
preset or portfolio, a Core run fills `--var` and `--val` independently:
`--var` defaults to `act`, and `--val` defaults to `incumbent` for
`--opt=linear` or `min` otherwise. Setting only one flag leaves the other at
its default; set both flags to choose the pair explicitly.

| Command | Exit codes |
| --- | --- |
| Parse | 0: success; 1: parse error; 2: usage/IO error; 3: unsupported floating-point model |
| Check | 0: all supplied solutions accepted; 1: unsatisfied condition; 2: malformed model or usage/IO error; 3: unsupported predicate; 4: malformed solution entries |
| Solve | 0: SAT or certified completed optimum; 1: certified UNSAT or infeasible completed optimization; 2: malformed model or usage/IO/parse error, including unsupported options, plus internal report/checker/sink failures; 3: unsupported compilation/domain gate; 4: Core unknown or genuinely incomplete optimization, with any streamed incumbents retained |

SAT output ends with `----------`; UNSAT is printed as
`=====UNSATISFIABLE=====`. Optimization prints improving solutions followed by
`==========` on proven completion. Each improving solution is printed and
flushed immediately; external timeouts can therefore retain partial progress.

## Tests and audits

[Tests/README.md](Tests/README.md) maps test suites to the source components.
Lean tests build with `lake build Tests`; Python suites run separately.

For a focused parser/checker check:

```sh
lake build LeanFzn.Parser LeanFzn.Checker \
  tests_smoke tests_pretty tests_solution tests_check tests_fast
for t in tests_smoke tests_pretty tests_solution tests_check tests_fast; do
  ".lake/build/bin/$t" || exit 1
done
python3 audits/check_module_boundaries.py
```

For the full acceptance gate, use the maintained runner rather than a copied
list of test targets:

```sh
bash audits/run_gates.sh
```

The runner builds the libraries and registered executables, checks that no
tracked support file is unused (`audits/check_repo_minimal.py`), checks the clean
semantic inventory, and runs the applicable tests, axiom, boundary, gate-usage
and native-seam audits, a short performance suite, witness oracles and Gecode
coverage fuzz. It requires the pinned oracles. It writes logs under `tmp/`.
Some executables require arguments and have dedicated gate steps. The target
inventory is [lakefile.toml](lakefile.toml); audit usage and measurement
provenance are in [audits/README.md](audits/README.md).

Release certification additionally requires the isolated PGO / non-PGO gate:

```sh
bash audits/run_release_gates.sh
```

It copies the frozen source, semantic-review evidence and required fixtures into
`tmp/release/<id>/{pgo,nopgo}`, validates the frozen semantic inventory, and
builds each selection in its own `.lake` tree
(the non-PGO selection is the PGO lakefile with exactly the package
`moreLeancArgs` line removed), runs `audits/release_cohort.tsv` with equal flags
and a frozen conflict limit, checks every emitted witness with both binaries'
`leanfzn check` front doors, and fails closed on any missing or malformed
required evidence.  The gate executes the snapshot copies of
`release_compare.py` and `fixed_k.py` under `--require-snapshot-harness`, and
checks each fixed-k `model_sha256` against the frozen fixture.
`manifest.json`, `comparison.json` and `summary.txt` record
the exact source hashes, toolchain, profile checksum, MiniZinc pin and both
binary hashes; `--expected-manifest` can pin those values plus the two harness
hashes for a reproducible rerun. This checkout does not contain a
`.github/workflows/certification.yml` workflow; run both gates explicitly.
CI certification is not established by the presence of these scripts.

The Docker image is not covered by this gate. `minizinc-wrapper/Dockerfile`
builds `leanfzn` again inside the image, from the same source and the same
PGO `lakefile.toml` selection, but with the image's own toolchain download and
system libraries, so its binary is not byte-identical to the gated one. The
gate does not build the image, because a Docker build cannot be assumed in
every environment that runs it. Treat the image as a build of the gated
source, not as the gated binary.

The axiom audit rejects missing profiles, `sorryAx` and axioms outside the
standard allowlist (`propext`, `Classical.choice`, `Quot.sound`). The boundary
audit checks component dependencies and import cycles; it does not replace
Lean compilation or prove behavioral equivalence.
