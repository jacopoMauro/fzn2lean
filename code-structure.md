# LeanFzn code and proof structure

The public API uses the Core engine. Actual imports and
`lakefile.toml` are authoritative. [README.md](README.md) describes commands.

## Public dependency graph

```mermaid
flowchart TD
  Syntax --> Parser
  Syntax --> Semantics
  Semantics --> Admission[Source admission]
  Admission --> Checker
  Admission --> Compiler
  Parser --> Checker
  Semantics --> Shared[Solver shared foundations]
  Shared --> Compiler
  Shared --> Engine[Engine: array Core]
  Compiler --> Engine
  Config[Integration/Config] --> Engine
  Compiler --> Generic[Optimization/Basic and Partial]
  Engine --> Public[Integration/Public]
  Generic --> Public
  Compiler --> Public
  Public --> Cli
  Parser --> Cli
  Checker --> Cli
```

The retired Legacy implementation and its exclusive tests have been removed.
`LeanFzn.lean` and `Integration.lean` expose the Core-only API. The boundary audit verifies these properties transitively.
It masks nested comments and strings, so an import immediately after `-/`
cannot evade the check. It also rejects missing project imports and cycles.

**Core engine** means `Engine/`. **Shared foundations** means `Solver/Core/`
and the retained `Solver/Propagation/` modules. Those foundations contain
problems, finite domains, constraint/literal semantics and proof infrastructure;
they are not a second public engine. Historical executable helper definitions
still appear in some shared reference/proof modules and need further extraction
before those helpers can be removed. The public drivers call the Core engine.

## Independent lexer specification and certification

`Parser/Token` owns the shared `LeanFzn.Parser.Lexer.Token` datatype. Both
`Parser/Lexer` and `Parser/Lexical` import it; `Lexical` imports no implementation
module. It independently specifies character classes, positional numeral values,
maximal token spans, R11 escape bytes, UTF-8 encoding, trivia and whole-input
`Lexes`. The namespace of the extracted token datatype is unchanged.

The proof DAG is:

```text
Token -> Lexical                  Token -> Lexer
              \                    /
             LexerSuffix -> LexerScan -> LexerTrivia
                 |            |              |
             LexerDigits -> LexerNumbers -> LexerNumericStep
                 |            |
             LexerEscapes -> LexerStrings <- LexerUTF8
                                  |
                            LexerStringStep
LexerScan -> LexerWords             |
LexerWords + LexerNumericStep + LexerStringStep -> LexerStep
LexerTrivia + LexerStepTarget + LexicalTarget -> LexerStream
LexerStep + LexerStream -> LexerCorrectness
LexerCorrectness + Assembled -> SourceCorrectness
```

`LexerStepTarget` and `LexicalTarget` are typed interfaces. Actual, unconditional
witnesses are `lexerStepCertification` and `lexerCertification`.
`tokenize_sound`, `tokenize_complete` and `tokenize_correct` cover every Lean
String and exact token values, not just rendered solutions. `SourceCorrectness`
proves `parseModel_iff_sourceGrammar` for the exact AST, plus existential
recognition, against `Lexes` composed with `GrModel`.

The lexer rejects raw CR/LF inside strings; decoded escaped CR/LF remain valid.
`Tests/Parser/LexicalSpec` checks specification examples and 62 runtime boundary
cases. The module-boundary audit enforces lexical-spec independence transitively,
including through shared Token.
The certificate covers the declared lexical policy; its equivalence with every
upstream convention and T3's independent predicate semantics remain separate.
`Parser/FloatScan` is a standalone diagnostic scanner (Lean core only, imported
only by `Cli/Main`) that runs *after* `Parser.parseModel` fails, classifying
floating-point markers as unsupported (exit 3) without affecting parser
acceptance or any proof module.

## Solution syntax and emission proofs

`Checker/SolutionGrammar` independently defines `GrSolution` and the
value-sensitive `SolutionGrammar` relation over the shared lexer. It imports
no solution parser. `Checker/Runtime/Solution` implements that grammar;
`Checker/Proofs/SolutionParser` proves soundness and completeness, including
full token consumption. The main correctness theorems in `Proofs/{Globals,Check}`
use the grammar; their `_correct_parse` variants support implementation proofs.

`Parser/SolutionRender` provides canonical token rendering for output, and
`Parser/Proofs/{LexerRender,LexerToken,LexerLayout}` proves that those strings
tokenize back to the rendered tokens (atomic words/numbers, token steps, then
complete multiline layouts). `Integration/Emit/{Values,TokenRoundTrip,RoundTrip}` connects
source-store values, declaration tokens, independent grammar derivations and
the actual emitted solution text. `Checker/Proofs/SolutionSeparators` supplies
the multiline/status normalization bridge.  The executable classifier
`SolutionLine` in `Checker/Runtime/Solution` is shared by `stripSeparators`,
`splitSolutions` and `hasSolutionContent`: only exact marker lines (after one
trailing CR and ASCII space/tab padding) are structural, status lines are never
candidates, and malformed prefixes remain assignment content. Sets are
compared extensionally; array order and length are preserved. These
proof-only modules stay downstream of the executable parser/emitter to avoid
making proof changes rebuild the solver's computational foundations.

## Reading paths

| Task | Start here |
| --- | --- |
| Parsing | `Syntax/AST` → `Parser/{Lexer,Grammar,Parser,FloatScan}` → `Parser/Proofs/` |
| Solution acceptance | `Semantics/{Model,Evaluation}` → `Checker/Runtime/` → `Checker/Proofs/` |
| Public solve | `Cli/Main` → `Integration/Public/Driver` → `Public/Solve` or `Public/{Optimize,Seed}` |
| Core runtime | `Engine/Types` → `Dom`, `Lit`, `Trail` → `Prop`, `Props/ExtremeBounds`, `Clauses`, `Queue/Run` → `Proofs/ExplainMono`, `Analyze`, `Reduce`, `Search` |
| Source correspondence | `Compiler/{Domain,Extract,Compile,Fixed,Normalize,Fragment,LiteralFold,SetIn,SetShape,SetExpand,Bounds}` → `Compiler/Proofs/{Exact,Fixed,SetCongr,Normalize,Fragment,LiteralFold,SetIn,SetShape,SetShapeExt,SetShapeWF,SetExpand,Bounds,Objective}` |
| TSP rank evidence | `Compiler/RankCircuit` → `Engine/Proofs/RankCircuit` → `Tests/Compiler/RankCircuitTest` |
| Generic optimization | `Integration/Optimization/Basic` → `Optimization/Partial` → `Public/Optimize` |

Paths are relative to `LeanFzn/` and omit `.lean`.

## Compiler pipeline

`compileModelExternal m` gates and erases allowed bodiless external predicate
declarations (currently `fzn_all_different_int`, preserving `sigEnv fullSig`)
and delegates to `compileModelFull`, which runs five certified stages in order.
`normalizeFull` performs array inlining, fixed-variable propagation
(`Compiler/Fixed.lean`, proved in `Compiler/Proofs/{Fixed,SetCongr}`),
parameter/fragment expansion, the literal folds and constant-set
restriction (`Compiler/{Fixed,Fragment,LiteralFold,SetIn,Normalize}`).
`shapeExpandModel` (in `Compiler/SetShape.lean`, extended proofs in
`Compiler/Proofs/SetShapeExt.lean`) rewrites the finite set
shapes `set_in_reif(x,S,b)` and `set_in(x,S)` with a variable integer
element, `set_card(S,k)` for a declared set `S`, `set_union` over
declared/literal finite sets, `set_intersect` over declared/literal finite
sets, `array_var_set_element(i,[S…],T)` over an
explicit set array, and small-domain table/clause encodings (up to 2048 rows)
for constant-argument builtins and the remaining Boolean/arithmetic/set
relations into fresh scalar auxiliaries: membership and equality
bits, Boolean conjunctions, `bool2int` aliases, linked by `bool_clause` rows,
one `bool_or` (union) or `bool_and` (intersection) row per universe value, or
one `array_var_bool_element` row per
value of the element/target universe. The shape pass and the set passes use
precomputed hash-set name tables (`ShapeState.maxLen`, `setNameSet`,
`setInSubjectNames`) and bounded fresh-name allocation so their cost is
linear on the multi-million-constraint warehouse models; the twins are proved
pointwise equal to the scanning specifications. The shape state also caches
auxiliaries by `ShapeKind` (`ShapeState.freshAux`), so repeated `x = v`,
`v ∈ S` and const-false requests share one auxiliary; `CacheOk`/`DefHolds`
prove that a hit names an auxiliary already present with exactly the requested
kind and type, and that its defining constraint still holds. `setExpandModel` (in
`Compiler/SetExpand.lean`) then replaces
every bounded scalar set variable by one fresh Boolean per universe value,
rewrites the supported `set_in`/`set_in_reif` literal-membership shapes, and
rejects any surviving reference to a removed set name; `setStore` rebuilds the
source set values from those Booleans. `boundsModel` (in
`Compiler/Bounds.lean`) then replaces every bare `var int`
with an interval replayed by a verified checker from a case-split, forced-branch
or linear-row certificate; a variable without a derivation returns `none`, and
the front door reports the honest unsupported error. Only checked entries are
used, and the recognizer's arithmetic is never trusted. `compileModel` finally
builds the finite-domain problem. `compileModelOpt` reaches the same path
through `compileModelExternal (satisfyPart m)`, so the objective variable needs no
special bound case. The two-direction equivalence and well-formedness
preservation of the whole pipeline are in
`Compiler/Proofs/{Fixed,SetCongr,Normalize,SetShape,SetShapeExt,SetShapeWF,SetExpand,Bounds,Exact}`.

The TSP rank checker is deliberately outside `compileModelFull`.
`Compiler/RankCircuit.lean` recognizes the Gecode `circuit` decomposition and
checks a certificate for the rank recurrence; `Engine/Proofs/RankCircuit.lean`
proves the generated 2-cycle clauses entailed. The default engine does not
register these clauses, and `Engine.Search` does not import the proof
module. `tests_rank_circuit` keeps the checker, the entailment theorem and the
false-ground UNSAT case as offline evidence.

## Core-only public APIs

```text
Integration/
  Config/         Types, Validate, Parse, Annotations
  Emit/           Basic, Model
  Optimization/   Basic, Partial
  Public/         Gate, GateProof, Solve, Optimize, Seed, Driver, Preprocess, Lns, PhaseStats, Upstream
```

Declarations for the new public solver live in `LeanFzn.Core`. Shared generic
optimization, rendering and configuration declarations remain in
`LeanFzn.Integration`. Shared proof/reference definitions retain their existing
namespaces; the retired solver and its exclusive historical proofs are removed.

| Module | Contract |
| --- | --- |
| `Public/Gate`, `Public/GateProof` | `GatedModel` admission boundary: every public verdict enters through `gate` (`audits/check_gate_usage.py` rejects any unapproved raw-`Model` verdict path). |
| `Public/Solve` | `solveCompiled` maps Core `gaveUp` to `SearchResult.unknown`. `solveModel` compiles and transfers SAT/UNSAT to source stores. The stats twin performs the same single Core run. |
| `Public/Optimize` | Raw Core SAT/UNSAT is sound; give-up becomes an incomplete round. Linear optimization reuses generic branch-and-bound and exact streaming proofs. |
| `Public/Preprocess` | Applies the policy from `Compiler/Preprocess` before Core search and transports results through the proved acceptance equivalence. |
| `Public/Lns` | Uses bounded neighborhood searches to propose improving incumbents; only the unrestricted bound search can certify completion. Depends on `Public/Optimize`. |
| `Public/Seed` | Carries the certified clause database across stronger bounds using Engine.Incremental. Its invariant and streaming correspondence cover incomplete runs; no legacy fallback or unconditional completion theorem is used. |
| `Public/Driver` | Validates Core-only options, prints valid incumbents immediately, uses exit 4 for unknown/incomplete, and emits terminal markers only on certified completion. For `--threads=N` it runs independent certified workers over the four measured strategies, sharing only the parsed model and a mutex-guarded incumbent/proof state; an optimization proof is reported only when its optimum equals the best checked printed incumbent, while a satisfaction run reports the first completed verdict after checking a SAT witness. |
| `Report/Basic`, `Report/Runtime`, `Report/Proofs` | `Basic` constructs the pure single-worker satisfaction plan, solution payload conditions, and optimization terminal decision. `Runtime` and `Public/Driver` consume these decisions. `Proofs` depends on the pure solver results and proves plan truth, the stats-aware loop trace, and the full seeded stream correspondence. |
| `Public/PhaseStats` | Dev-only `--phase-stats` observation layer: adds stderr timestamps and `/proc/self/status` RSS/HWM lines around the same compiler composition and `initState`/`coreSolveFrom` calls without changing verdicts, solutions, or counters; both gated satisfaction and phased optimization carry erased proofs (`phasedOptimization_result_eq`) relating their results to the unphased certified entries. |
| `Public/Upstream` | Connects `gatedSolveModel_*` and `gatedOptimizeCore_*` to the AST-only `UpstreamSatisfies`/`UpstreamIsSolution` semantics for well-formed models in the 38-name `upstreamNames` fragment. |
| `Config/Parse` | `parseCoreSolveFlags` validates Core options and rejects the retired kernel engine. Compatibility parsing helpers remain for a separate shared-code cleanup. |
| `Emit/Model`, `Emit/TokenRoundTrip`, `Emit/RoundTrip` | Source-store rendering (`emitCertifiedSolution` for all declarations, `outputVariables`/`emitSelectedSolution` for `output_var`/`output_array` projection) with proved round-trip and projection theorems (`emitSelectedSolution_projection`, `emitSelectedSolution_filter_projection`) and no backend dependency. |

`Solver/Core` still defines the shared compact `Dom`; Engine defines its own
array-oriented `DomC`. List-based mathematical enumeration and front-end lists
are retained. Core-only execution does not require rewriting those mathematical
interfaces as arrays.

## Source admission (T2)

`Semantics/Admission` depends on `Semantics/Globals`; it specifies the reviewed
source fragment independently of solver shape support. Public checker entries
in `Checker/Runtime/Check` gate `Admitted` before calling the project-semantic
`checkSemanticModelSolution*` implementations. `Checker/Proofs/Check` proves
accepted public results establish admission and retain satisfaction/parameter
honesty; fast checking agrees with the verified entry.

`Compiler/Normalize.compileModelFull` checks admission before any normalization
or literal folding. Its inversion proof retains the array gate, and
`compileModelFull_admitted` exposes source admission. The alternate
`Public/PhaseStats` compilation path applies the same gate. Public solving and
optimization inherit it through compilation. Parser shape conventions,
`WellFormed`, executable admission and actual compiler support are separate
contracts; see the admission table in the semantic inventory report.

## Certification and incompleteness

Every Core clause carries an erased `Entailed` proof through `EClause`.
Propagators and resolution construct certified clauses; a satisfying assignment
is checked by `fitsB && accepts`; UNSAT follows from an entailed empty clause.
`Engine/Search.coreSolve_sat` and `coreSolve_unsat` remain unchanged.

The public `solveCompiled_sat`/`_unsat` and
`solveModel_sat_correct`/`_unsat_correct` transport those claims to source
models. Core's fuel-bounded search always returns computationally, but may
return `gaveUp`. The public API intentionally makes no claim that every accepted
finite input receives SAT/UNSAT. Search limits and internal analysis failures
can produce give-up results.

`Optimization/Basic` preserves the existing `CertSolver`, generic loops,
termination measure, solution/optimality theorems and streaming specifications.
Basic imports compiler correspondence and shared domain lemmas directly. The
retired chronological solver instance has been removed.

`Optimization/Partial` introduces `PartialCertSolver`: SAT/UNSAT soundness
without a promise to decide every run. Its adapter uses the existing generic
interface's false completeness gate explicitly. That gate is a proof-side
optional guarantee, not a runtime admission test: the optimizer runs, retains
incumbents when a round fails, and proves optimality/UNSAT only when complete.
The generic theorems retain their original hypotheses. Unconditional completion
proofs exclusive to the retired solver were removed with that implementation.

## Engine code and proofs

| Modules | Responsibility |
| --- | --- |
| `Bits` | Word-level set-bit scans, their native twins and equality proofs; depends only on Lean core and supports the engine domain/literal representations. |
| `Types`, `Dom`, `Proofs/Dom` | State, literals, `DomC` operations and their domain laws |
| `Lit`, `Trail`, `Clauses` | Denotation, entailment/resolution, assignments, restoration and watched clauses |
| `Prop`, `Props/` | Generic and specialized certified propagators. `Props/BoolExt` carries two support plans for Boolean rows: duplicate-free rows keep the original plan, and rows with a repeated operand slot enumerate only distinct slots, expand the value vector positionally to evaluate the relation and prune each distinct slot once; `boolSupportDupPropWith` and its choice wrappers are proved sound. `Props/ExtremeBounds` derives redundant `LinImplied` linear bounds (`o ≤ r` / `r ≤ o`) for n-ary `maxGen`/`minGen` constraints paired with exact `propCheckV2With` checking. |
| `Queue/{Types,Worklist,Apply,Run}` | Invariant specifications, event registration, pending prunings and fixpoint execution |
| `Proofs/Queue/{History,Invariants,Bookkeeping,Soundness}` | Preservation and propagation soundness |
| `Proofs/ExplainMono`, `Analyze`, `Reduce`, `Search` | Conflict analysis, clause reduction, variable/value policies, restarts and search; `Proofs/ExplainMono` proves monotonicity of `DomC.falsifiesLit` for the guarded binary-search explanation scan in `Analyze`; `Proofs/Queue/Root` supplies the root-entailment certificate used to erase level-zero literals from learned clauses, and learned clauses retain packed-literal intern hints (`CItem.pidx`) that `LitTable.internPacks` revalidates before reuse |
| `Incremental` | Certified database transport and seeded Core search across objective bounds |

Order propagators have `Bounds`, `Compare`, `Bridge`, `ReifiedReasons` and
`Reified` modules. Extended linear propagators have `Bounds`, `Plans`,
`Reified` and `Contracts`. Constructor prerequisites remain near the code that
needs them. Separating every entailment lemma into downstream proof files would
introduce backwards dependencies.

Parser, Checker and Compiler have explicit proof trees. Checker runtime and
correctness modules have separate umbrella imports. Semantics, some Engine
modules and the new seeded optimizer still mix executable definitions and
proofs; absence of a `Proofs/` folder does not imply absence of verification.

## Shared reference foundations

`Solver/Core`, `Solver/Propagation` and `Solver/Reference` retain definitions
and lemmas used by current compiler and propagation proofs. They must not be
deleted merely because some names or comments describe historical algorithms.
The production solver lives in `Engine/`. The isolated `Legacy/` implementation,
its umbrella, exclusive tests, Lake targets and comparison harness are removed.
The boundary audit retains guards against reintroducing Legacy imports.

## Validation and maintenance

`Tests/` mirrors `LeanFzn/`: Parser, Semantics, Checker, Compiler, Engine and
Integration. Engine propagator tests are under `Tests/Engine/Props/`; public
optimizer/driver tests are under `Tests/Integration/Public/`. `Tests/Cli/`
contains subprocess CLI tests, `Tests/Architecture/` checks import boundaries,
and `Tests/Audits/` checks benchmark result classification. Shared FlatZinc
regressions live in `Tests/Fixtures/Solver/`.

The source audit masks nested comments and strings before rejecting active
`sorry`, `admit` or user axiom declarations, avoiding the old CI grep's false
positives on documentation.

The Lake `Tests` library contains the maintained tests. Small exhaustive
oracles remain in compiler tests; the Python coverage fuzzer compares the public
CLI against the pinned independent Gecode oracle (`audits/install_oracles.sh`). The retired Core/Legacy
comparison and Legacy harness battery/fuzz are no longer acceptance gates.
Details and commands are in [Tests/README.md](Tests/README.md).

`tests_core_only` checks Core defaults, option rejection, SAT/UNSAT,
sparse-domain solving and unknown on zero fuel, linear and seeded min/max, clause reuse,
independent checker acceptance and retention of a streamed incumbent when a
later round is incomplete. `Tests/Cli/test_solve.py` checks exit codes,
markers, statistics and witness text. `Tests/Architecture/test_boundaries.py`
regresses nested-comment import scanning, strings, missing modules and cycles.

The full gate builds current libraries and registered executables, runs native
and Python regressions, audits theorem axioms and imports, and runs the public
quick suite, witness oracles and mandatory Gecode coverage fuzz. Historical gate
and benchmark records describe their source snapshots; they do not establish
current decision coverage. Record new measurements with their own source
snapshot and budget.

Benchmark reports distinguish completed mathematical agreement from explicit
incomplete allowances, when a manifest declares one. The nonunit-jump fixture
is expected to complete with UNSAT and has no incomplete allowance. Unknown
and incomplete-with-incumbent (exit 4) are separate outcomes, while false
terminal markers are errors. The quick gate requires every case either to
complete correctly or match its explicit incomplete allowance, with every
witness checked.

Gate logs and generated benchmark reports belong under ignored `tmp/`; input
manifests, regression fixtures and audit programs remain in the repository.

## Upstream reference and link libraries

`LeanFzn/Specification/Upstream/` is the independent reading of the compiled
FlatZinc families from the pinned MiniZinc 2.11.0 library: it imports the
AST only, and `audits/check_module_boundaries.py` rejects any import of the
implementation layers. `UpstreamHolds` (`Upstream.lean`) is its constraint
dispatch, and `Upstream/Model.lean` adds the AST-only model semantics
(`UpstreamParamHonest`, `UpstreamVarsRespect`, `UpstreamSatisfies`,
`UpstreamIsSolution`); the line citations in `Upstream.lean` docstrings are
checked against the pinned bundle by `audits/check_upstream_citations.py`
(gate stage `upstream-citations`, after its self-test).

`LeanFzn/Specification/UpstreamLink/` is the link layer that relates the
two readings. `Pair` is the typed correspondence between the checker's
`Value` and the reference `Val` (`toVal`/`toVals` and `fromVal`/`fromVals`,
`Pair.uniq` the uniqueness, `Pair.isInts`/`Pair.isBools` the decode
bridges), and `Arith` proves the first W4.1 family equivalences over it
(`fullInterp n vs ↔ UpstreamHolds n (toVals vs)` for the comparisons,
arithmetic, extrema and linear families; only the linear ones keep an
all-integer-array premise, a statement choice recorded in the inventory).
`Boolean` adds the W4.2 block over the same bridge: the Boolean scalars, the
clause and `array_bool_and` families and the reified comparisons
unconditionally, and the reified linear families for all-integer arrays.
`Collections` depends on `Arith` for the integer-array bridge and proves
element on typed arrays (both for `1..length` and over all integer indices),
integer `all_different`, and membership for deployed constant sets.
`Model` discharges `ConstraintLinks` and proves model-level satisfaction,
satisfiability, and optimality equivalences (`satisfies_iff_upstreamSatisfies`,
`exists_satisfies_iff_upstream`, `isSolution_iff_upstreamIsSolution`) for the
38-name `upstreamNames` fragment. `LeanFzn/Integration/Public/Upstream.lean`
derives the upstream-stated gated Core solver theorems
(`gatedSolveModel_sat_upstream`, `gatedSolveModel_unsat_upstream`,
`gatedOptimizeCore_*_upstream`).
The boundary rule allows `UpstreamLink` to import the semantics and the
reference library, and nothing else. All three layers' theorems are registered
in `audits/certified_axioms.lean`.

## Semantic conformance review

The source-contract inventory is
`specification/minizinc-2.11.0/semantic_conformance.json`; its readable review is
in `predicates_and_globals_report.md` in the same directory. It distinguishes
upstream predicates, project extensions, unsupported inputs and unresolved
conformance findings. Boolean/Prop agreement does not establish equivalence
to the upstream specification.

`Tests/Semantics/Conformance` aggregates regressions from the independent
`ConformanceGraph`, `ConformanceMatrix` and four `ConformanceT10*` modules.
They exercise scheduling, graph, automaton, matrix, counting, set and
lexicographic contracts, including partiality and invalid shapes. Nothing in
the runtime imports these tests.
`audits/check_semantic_inventory.py` checks coverage and source hashes;
`--require-clean` additionally rejects unresolved findings. Its Python
failure-path tests live in `Tests/Audits/test_semantic_inventory.py`.

See [audits/STATUS.md](audits/STATUS.md) for the current certification status,
the validation evidence with its commit and the remaining upstream/CLI/
completeness obligations.
