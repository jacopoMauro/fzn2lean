# Certification status

Current state of the LeanFzn assurance story on `main`. It states what is
certified, what each certificate's boundary is, what evidence exists and what
remains open. It is rewritten at every landing; history is in git.

Last updated: 12 December 2026. C0–C11 and the 2–8 December follow-up work
are on `main` (`f122223`, `v1.0 follow-up: shape gates, new encodings, CLI
and differential work`), checked locally but not yet validated for that
revision. The reference specification and oracle move from MiniZinc 2.10.1 /
Gecode 6.4.0 to **MiniZinc 2.11.0 / Gecode 6.6.0** in the commit that carries
this update (`Port the pinned specification and oracle to MiniZinc 2.11.0`);
see `specification/minizinc-2.11.0/README.md` for the upgrade audit.
Upstream review checklist rows remain unticked pending human review.

## What is certified

All statements are relative to the project's formal semantics
(`LeanFzn/Semantics`); upstream correspondence is tracked separately in
`specification/minizinc-2.11.0/predicates_and_globals_report.md`.

| Layer | Certificate | Boundary |
| --- | --- | --- |
| Lexing | `Lexical.tokenize_correct` (every Lean String), `parseModel_iff_sourceGrammar` | Declared non-float/R11 lexical policy, not every upstream convention |
| Parsing | `parseModel_ok_iff_valid`, `parseModel_iff_sourceGrammar` | Same policy; fuel bound proved sufficient |
| Solution syntax | `parseSolution_ok_iff_valid`, `parseSolution_eq_ok_iff_grammar`, `Checker/SolutionGrammar` | Supported assignment fragment; floats and general expressions rejected |
| Solution emission | `emitCertifiedSolution_roundTrip`, `parse_emitCertifiedSolution_of_satisfies`, `emitSelectedSolution_projection`, `emitSelectedSolution_filter_projection`, `renderSolutionTextFor_true`, `renderSolutionTextFor_false`, `modelInfo_outputs_mem_iff` | `Satisfies`/store-typing and `PrintableSolutionName` (`_filter_projection` and `_nodup` also assume unique declaration names, supplied by `WellFormed`) |
| Satisfaction | `gatedSolveModel_sat_correct`, `gatedSolveModel_unsat_correct`, `gatedSolveModel_unsat_correct_raw` (public guarantee); `solveModel_sat_correct`, `solveModel_unsat_correct`, `compileFull_exact`, `compileFull_covers` (source semantics) | The public row needs only `GatedModel`, which carries the gate's premise; the source-semantics row requires `WellFormed fullSig m` and successful compilation of the admitted fragment |
| Gated verdicts | `Gate`/`GateProof` (P0): the driver returns a verdict only through `GatedModel` | `audits/check_gate_usage.py` — 3 raw-`Model` verdict functions, all allow-listed helpers or proved wrappers |
| Optimization | `gatedOptimizeCore_solution_sound`, `gatedOptimizeCore_improving`, `gatedOptimizeCore_optimal`, `gatedOptimizeCore_unsat`, `gatedOptimizeCore_unsat_raw`, `gatedOptimizeCoreSeed_*`, `gatedOptimizeCoreLns_*` (public guarantee); `optimizeCore_optimal`, `optimizeCore_unsat`, `compileOpt_exact`, `compileOpt_covers`, `compileOpt_optimal` (source semantics) | Completed run only; incomplete incumbents make no optimality claim |
| Reports and CLI | `satisfaction_report_truthful`, `optimization_report_truthful`, `terminalKind_*` | Back-translation from the actual result; unknown/incomplete/unsupported stay truthful |
| JSONL | `Report/Proofs` (`terminal_toJson_*`, `error_toJson_exit`) | `Lean.Data.Json` printer/parser trusted; member order unspecified |
| Native substitutions | `audits/native_seams.json` seam theorems (`ref = impl` or exact shape) | Every `@[csimp]`/`@[implemented_by]` row is a kernel-checked equality: an unconditional seam must be `∀ …, ref … = impl …` with no extra premise (detected by inference on the elaborated type), a guarded seam must name a carrier theorem; no free-form category exists |

## Trusted base

The Lean kernel and elaborator, the C backend, LLVM/clang, the linker and the
OS runtime. `@[csimp]`/`@[implemented_by]` substitutions are admissible only
with a registered equality theorem that `audits/check_native_seams.sh` accepts.
The Python wrapper, the benchmark harnesses and the MiniZinc/Gecode oracles are
tested, not proved; the oracles are independent evidence, never a pass source.

## Validation evidence

Each table names the revision it ran on. Logs are local, untracked files under
`tmp/` on the authoring machine.

### Full gates: `67fa1a9` (22 November), `GATES: PASS`, logs `tmp/gates-r3/`

| Check | Result |
| --- | --- |
| Build (`lake build LeanFzn Tests leanfzn`) | pass |
| Axiom audit | 2083/2083 theorem profiles, allowlist-only axioms, no `sorryAx` |
| Module boundaries | 290 modules, no cycles, public Core/CLI independent of the retired solver |
| Gate usage | 3 raw-`Model` verdict definitions, all allow-listed, 14 entries |
| Native seams | 63 entries (33 `implemented_by`, 30 `csimp`) pass the strict shape (`∀ a₁ … aₙ, ref a₁ … aₙ = impl a₁ … aₙ`, either orientation or η-reduced); the self-test rejects a broken inventory, four extra-premise shapes, specific-input / permuted / mention-only statements and a guarded entry |
| Upstream citations | 39 citations verified against the pinned bundle (38 predicate declarations, 1 prose cross-reference) |
| Semantic inventory | `--require-clean` pass: 218 implemented names, 281 rows (183 reviewed, 13 restricted, 15 extension, 70 unsupported) |
| Differential quick suite | 411 agree, 0 disagree, 8 reviewed findings, 101 `upstream_shape` skips, 76 empty-edge, 13 uncovered (named) |
| G-series Lean side | 9 recorded models, 36 cases, 0 failures |
| Registered executables | 40 run, 3 skipped (argument-driven, stdin server, and `leanfzn`, which runs through the suite); the `tests_upstream` pass was exit-code-only — its `main` never ran (see the C1 repair below) |
| Python suites | `Tests/Audits` 214 tests (1 skipped), `Tests/Architecture` 19 tests, CLI scripts pass |
| Quick suite | 11/11 complete, contract agreement 11/11, witnesses 8/8 |
| Oracle check | 2 witnesses checked and accepted |
| Coverage fuzz vs Gecode 6.4.0 | 842 models, 776 comparisons, 776 agree, 66 unsupported (rate 0.078) |
| Repository-minimal | pass: 177 support files audited, 1 allow-listed |

### Release gate: `88a5706` (21 November), `RELEASE GATE: PASS`, logs `tmp/release-gates/20261121T214630Z-88a570692693/`

10/10 cohort cases (3 SAT, 2 UNSAT, 3 optimal, 2 honest incomplete), 178
witnesses checked, PGO and non-PGO binaries byte-distinct
(`e0b143ca…`/`229ba62c…`), oracles MiniZinc 2.10.1 and fzn-gecode 6.4.0
recorded by hash. No source of the `leanfzn` binary has changed since: the
later source changes are in the reference library, tests, audit scripts and
the test targets of `lakefile.toml`.

### Local verification of working tree on top of `0b3e246` (8 December 2026)

| Check | Result |
| --- | --- |
| Build (`lake build LeanFzn Tests leanfzn LeanFzn.Specification.UpstreamLink`) | pass (777 jobs) |
| Axiom audit (`audits/run_axiom_audit.sh`) | 2247/2247 theorem profiles, allowlist-only axioms, no `sorryAx` |
| Module boundaries (`audits/check_module_boundaries.py`) | 305 modules, no cycles, public Core/CLI independent of Legacy |
| Gate usage (`audits/check_gate_usage.py`) | 3 raw-`Model` verdict definitions, all allow-listed, 14 entries |
| Native seams (`audits/check_native_seams.sh`) | 65 entries (33 `implemented_by`, 32 `csimp`) pass the strict kernel-checked shape (adds `litEqB_eq_litEqFast`, `dropChangeFrom_eq_fast`) |
| Upstream citations (`audits/check_upstream_citations.py` + `--self-test`) | 39 citations verified against the pinned bundle; self-test 4/4 |
| Semantic inventory (`audits/check_semantic_inventory.py --require-clean`) | pass: 218 implemented names, 281 rows (185 reviewed, 11 restricted [6 gated, 5 excluded], 15 extension, 70 unsupported) |
| Differential self-test & `--const-args --quick` | self-test pass; `--const-args --quick` 78 names, 212/212 agree, 0 unsupported/gave-up/disagree |
| G-series Lean side | 9 recorded models, 36 cases, 0 failures |
| Updated Lean test executables (11 run) | `tests_array_params`, `tests_literal_fold`, `tests_set_shape`, `tests_rank_circuit`, `tests_engine_linear`, `tests_engine_linear_ext`, `tests_engine_reduce`, `tests_engine_analyze`, `tests_engine_search`, `tests_integration_portfolio`, `tests_upstream` all pass |
| Python suites | all 8 `Tests/Cli/test_*.py` suites (75 tests), `Tests/Architecture` (19 tests), `Tests/Audits` (251 tests, 1 skipped) pass |
| MiniZinc wrapper (`minizinc-wrapper/test.sh`, pinned MiniZinc 2.10.1) | 17/17 checks pass (default + opt-in native `fzn_all_different_int`, `-a`/`-n 2` notes, float refusal) |
| Quick suite (`audits/benchmark_performance.py --tier quick`) | 11/11 complete, contract agreement 11/11, witnesses 8/8 |
| Coverage fuzz spot-check (`--seeds 30` vs Gecode 6.4.0) | 124/124 models agree, 0 unsupported, 0 hard failures |

### Local full gates on the same tree (12 December 2026), logs `tmp/gates/pre-commit-20261212/`

Run on the uncommitted working tree on top of `0b3e246`, with an incremental
build. Every stage log reports success; the closing `GATES: PASS` line of the
run was not saved. No Lean source has changed since the run.

| Check | Result |
| --- | --- |
| Build, axiom audit, boundaries, gate usage, native seams, upstream citations, semantic inventory | pass, same counts as the 8 December table |
| Registered executables | 40 run and print a report; 3 skipped by design (`leanfzn`, `challenge_scan`, `tests_upstream_values`) |
| Python suites | CLI suites pass; `Tests/Architecture` 19 tests; `Tests/Audits` 251 tests (1 skipped) |
| Differential quick suite | 988 agree, 0 disagree, 13 findings, 2 `upstream_shape`, 204 `lean_malformed`, 2 empty-edge, 0 uncovered |
| `--const-args` and G-series Lean side | 212/212 agree; 36 cases, 0 failures |
| Quick suite | 11/11 complete, witnesses 8/8 |
| Coverage fuzz vs Gecode 6.4.0 | 842 models, 842 comparisons, 842 agree, 0 unsupported, 0 hard failures |
| Repository-minimal | pass: 180 support files audited, 1 allow-listed |

`audits/run_release_gates.sh` has not been run on this work, and `run_gates.sh`
has not been run from a clean checkout of the committed revision.

### Oracle port to MiniZinc 2.11.0 / Gecode 6.6.0 (12 December 2026), logs `tmp/gates/mzn211-20261212/`

Run on the working tree on top of `f122223` with the 2.11.0 oracle installed
by `audits/install_oracles.sh`. Rows marked (†) were re-run after the
defined-variables-last search change, on a `lake build leanfzn` (536 jobs)
of the final tree.

| Check | Result |
| --- | --- |
| Oracle install and `--check` | MiniZinc 2.11.0 (build 44217507450), Gecode 6.6.0, bundle SHA-256 verified |
| Semantic inventory (`--require-clean --upstream-root` on the 2.11.0 source) | pass: 218 names, 281 rows; all 149 upstream evidence hashes match 2.11.0 |
| Upstream citations + self-test | 39 citations verified against the 2.11.0 `std`; self-test 4/4 |
| Repository-minimal, boundaries, gate usage, native seams | pass (184 support files; 305 modules; 14 entries) |
| G-series assumption replay | 9/9 recorded values identical under 2.11.0 (`expected.txt` regenerated, only the version line changed) |
| Differential self-test, `--check-witnesses` | pass; 10/10 recorded finding witnesses reproduce on Gecode 6.6.0 |
| Differential quick suite | 988 agree, 0 disagree, 13 findings, 2 `upstream_shape`, 204 `lean_malformed`, 2 empty-edge, 0 uncovered (same as on 2.10.1); the checker side does not depend on the search change |
| `--const-args --quick` | 212/212 agree |
| `--solver-verdict --quick --instances 4` (†) | 1331 agree, 0 disagree, 0 oracle errors, 0 uncovered; 1036 solver agreements, 1049 witnesses checked, 304 `unsupported`, 0 contradictions (after the `int_pow` retry fix; before it, 9 `int_pow` oracle errors) |
| Coverage fuzz vs Gecode 6.6.0 (200 seeds) (†) | 842 models, 842 agree, 0 unsupported, 0 hard failures |
| Python suites | `Tests/Audits` 251 (1 skipped), `Tests/Architecture` 19; all 8 CLI suites (76 tests, with the new `test_defined_variables_are_decided_last`) (†) |
| Engine test programs (†) | `tests_engine_dynamic`, `tests_engine_search` pass |
| Quick suite (†) | 11/11 complete |
| MiniZinc wrapper (`minizinc-wrapper/test.sh`) (†) | all checks pass, including `golomb -t 3000`, which failed before the search change |

### Static re-check: `fd83d6c` plus this documentation update (29 November)

Repository-minimal, module boundaries, gate usage, semantic inventory
(`--require-clean`) and upstream citations pass. An incremental
`lake build LeanFzn Tests leanfzn` of `fd83d6c` passed (739 jobs). The axiom
audit, native seams, differential, fuzz and release gates were not re-run.

The independent oracles are the pinned MiniZinc 2.11.0 bundle with Gecode
6.6.0 (`audits/install_oracles.sh`); the tables above that name 2.10.1 or
Gecode 6.4.0 ran on the previous pin. A missing oracle fails the gate; it is
never a silent pass.

## Pending verification

Heavy checks no longer run on the authoring machine. A change that has landed
after only light checks is listed here, with its revision, until the full
checks pass for that exact revision on the verification machine. A listed
change is **not** validated, and the tables above do not cover it.

| Revision | Change | Checks still owed |
| --- | --- | --- |
| `431b908` (`C0 docs: land the 29 November status update`) | maintainer's documentation-only update: `audits/STATUS.md` rewrite (per-revision evidence, pending table, open gaps), `README.md`/`audits/README.md` wording, `specification/certificates.md` shelving note; no source, script or test changed | V1 full gates on the final batch B1 revision; no code-level check is owed beyond the static checks recorded above |
| `cae0b94` (`C1: reference-semantics test gaps`) | `Tests/Specification/UpstreamTest.lean`: kernel-checked `upstreamNames_satisfiable` replaces the executed `evalHolds` transcription, boundary cases added, `main` moved to top level so `tests_upstream` actually runs (it never did, see the C1 repair below); `audits/check_upstream_citations.py` `--self-test` + gate stage `upstream-citations-self-test` in `audits/run_gates.sh` | V1 full gates on the final batch B1 revision (the exe row should re-pass with real output) |
| `de0c937` (`C2: differential review findings`) | `Tests/Upstream/Predicates/documented_findings.py`: rewrite-contract validation (`CONTRACTS`), total `machine`/`bound` class predicates, the length class renamed to `an array longer than start`, `classify`/`classify_all` unified with the JSON as the split source, the closed-GCC class renamed; `documented_findings.json` and SC-17 wording aligned; `Tests/Upstream/README.md` count enforced by a test (70 cases); six new unit tests | V1 full gates on the final batch B1 revision; the quick differential re-run reproduced the recorded counts exactly (411 agree, 0 disagree, 8 findings, 101 `upstream_shape`, 76 empty-edge, 13 uncovered), so no differential full run is owed beyond V2 |
| `acf663b` (`C3.1: the UpstreamLink Pair bridge`) | `LeanFzn/Specification/UpstreamLink/Pair.lean` + the library root `UpstreamLink.lean`: the `Value`/`Val` correspondence and decode bridges (W4.1's first module); boundary rule for the link layer added to `check_module_boundaries.py`; theorems registered in `certified_axioms.lean`; `code-structure.md` section | V1 full gates on the final batch B2 revision; `#print axioms` verified locally (propext only or none) |
| `c29735e` (`C3.2: the Arith family equivalences`) | `LeanFzn/Specification/UpstreamLink/Arith.lean`: sixteen W4.1 equivalences (`fullInterp n vs ↔ UpstreamHolds n (toVals vs)`) for the comparisons, arithmetic, extrema and linear families (the latter two for all-integer arrays, recorded in the inventory `preconditions`); the review checklist names the theorems; `maxValue`/`minValue` mixed-tail docstring mismatch recorded above | V1 full gates on the final batch B2 revision; `#print axioms` verified locally (propext/Classical.choice/Quot.sound only) |
| `bcf9ac6` (`C3r: fail-closed maxValue/minValue`) | maintainer Decision 1: `LeanFzn/Semantics/StdLib.lean`'s `maxValue`/`minValue` return `none` on any non-integer element (docstrings and the upstream decode already said so); `UpstreamLink/Arith.lean` gains `maxValue_some_iff`/`minValue_some_iff` and the two extrema equivalences become unconditional; `Compiler/Proofs/CompileAux2c.lean`'s audit theorem renamed to `array_int_minimum_rewrite_gap_closed` and negated (the badly-typed store satisfies neither reading now); three downstream docstrings updated; semantic-inventory rows re-reviewed (hash + line references + precondition text); maintainer Decision 2: `audits/run_gates.sh`'s executable row now also fails a test program that prints nothing or prints the `lean4export` stub | V1 full gates on the final batch B2 revision; the one-off full `lake build LeanFzn Tests leanfzn` was re-run here (739 jobs, no errors), `#print axioms` verified locally (propext/Quot.sound only), the inventory check is clean |
| `ebae9c9` (`C4: the Boolean/clause/reified equivalences (W4.2)`) | `LeanFzn/Specification/UpstreamLink/Boolean.lean`: sixteen W4.2 equivalences (`fullInterp n vs ↔ UpstreamHolds n (toVals vs)`) — the six Boolean scalars and the four reified comparisons unconditionally, `array_bool_and`/`bool_clause`/`bool_clause_reif` for all-Boolean arrays, `int_lin_*_reif` for all-integer arrays of equal length; three kernel-checked divergence witnesses (`*_outside_shape`) for the excluded shapes; theorems registered in `certified_axioms.lean`; the review checklist names them; the inventory preconditions and `implementation.line` references refreshed | V1 full gates on the final batch B2 revision; `#print axioms` verified locally (propext/Classical.choice/Quot.sound only); the inventory check is clean |
| `fb6f26f` (`C4 follow-up: reject mismatched reified linear calls`) | `Upstream.lean`: `int_lin_{eq,le,ne}_reif` require equal lengths; `UpstreamTest.lean` mismatch cases flipped; `UpstreamLink/Boolean.lean`: the three reified linear equivalences drop the length premise, the `int_lin_eq_reif` divergence witness is removed; `UpstreamLink.lean` imports `Boolean`; `audits/run_gates.sh` builds `LeanFzn.Specification.UpstreamLink`, which the axiom audit imports and nothing else built (at `ebae9c9` the gate on a clean checkout would fail there) | V1 full gates on this revision (batch B2); locally: targeted builds of the changed modules, `tests_upstream`, `#print axioms` on the changed theorems and an existence check of all registered `UpstreamLink` names |
| `b225307` (`C4b: array Boolean families fail closed`) | `StdLib.lean`: `array_bool_and/or/xor` and `bool_clause(_reif)` reject a non-Boolean element in both readings (`valuesAllBoolB`); `Compiler/Proofs`: the clause and `array_bool_and` links derive Boolean element reads from the signature check (`checkArg_bool_array_elem`, `bool_read_of_checkArg_elem_ext`, `valuesAllBoolB_slot_reads`), with no solver change; `UpstreamLink/Boolean.lean`: the three equivalences become unconditional and the two divergence witnesses are removed; twelve checker tests | V1 full gates on this revision (batch B2); locally: `lake build LeanFzn Tests leanfzn LeanFzn.Specification.UpstreamLink` (748 jobs), thirteen related test programs, the quick differential (411 agree, 0 disagree, 8 findings, 101 `upstream_shape`, 76 empty-edge, 13 uncovered), `#print axioms` on the changed theorems, the static audits |
| `d5382dc` (`C5: link collection predicates to upstream semantics`) | six W4.3 equivalences for typed array element with indices in `1..length`, integer `all_different`, and deployed constant-set membership and reification | V1; targeted elaboration and axiom checks passed, with only `propext`, `Classical.choice`, and `Quot.sound` |
| `db0bd3b` (`C7: extend predicate differential coverage`) | added correlated inputs for the 13 historically uncovered predicates and two additional packing variants; coverage enforcement reports only table-classified exclusions | V1 and V2; 15 targeted runs yielded 52 agreements and zero disagreements; a quick run (seed 20261120, four random instances per predicate) yielded 477 agreements, zero disagreements, 8 documented findings, 79 upstream-shape skips, 86 empty-edge skips, and zero uncovered names; see the separate base-packing findings below |
| `d15e33e` (`C9: prepare the challenge corpus audit`) | `audits/corpus_audit.py` and `audits/solver_coverage.md` record solver outcomes, witness re-checks, official CSV comparisons and the first unsupported reason per instance | V1 and V3; three-instance spot-check passed (one SAT, one proved optimum, one timeout, both witnesses accepted) |
| `b0d60f7` (`C10: prove CLI report decisions and optimization loop trace`) | single-worker satisfaction report plan, checked solution payload decisions, pure optimization terminal used by the driver, and the linear stats-loop trace | V1 and release gates; targeted CLI/proof build, 58 CLI tests, and six before/after stdout comparisons passed; phased and portfolio correspondence remain open |
| `ceab4e0` (`C10: connect streamed outcomes and phased satisfaction to certified results`) | proved that the streamed seeded stores occur in the pure run order and the seeded entry returns that run; seeded/LNS terminal soundness and the successful sink transition that associates the last ID with its witness. Phased satisfaction returns the certified result with the existing array-rejection diagnostic. The timed prepared search also carries equality to its pure Core result | V1 and release gates; incremental CLI/T8 build, targeted axiom queries, 58 CLI tests, and six route comparisons passed |
| `a4d690b` (`C10: prove phased optimization correspondence to gatedOptimizeCore`) | `LeanFzn/Integration/Public/PhaseStats.lean` (`compileModelOptPhaseValue`, `compileModelOptPhasedChecked`, `compileModelOptPhaseValue_ok`, `PhaseOptProperty`, `optimizeStreamCoreStatsPhasedChecked`, `phasedOptimization_result_eq`, `optimizeStreamGatedCoreStatsPhasedChecked`, `optLoopPhasedChecked`, `coreSolveRoundPhasedChecked`, `coreSolveRoundPreparedPhasedChecked`) and un-privatized `Optimize.lean` loop-unfolding lemmas: connects timed phased optimization in both prepared and fallback branches to `gatedOptimizeCore`; `audits/certified_axioms.lean` and `semantic_conformance.json` updated | V1 and release gates; locally: incremental `Optimize`/`PhaseStats`/`Driver`/`Main` (341 jobs), `Report.T8`/`Report.Proofs` (353 jobs), and `leanfzn` (515 jobs) builds, `#print axioms` on all 8 declarations (`propext`, `Classical.choice`, `Quot.sound` only), 58 CLI tests, `--phase-stats` vs normal `sat`/`opt` spot-checks, and all 6 static audits passed |
| `e7d8c78` (`C6: prove model-level upstream equivalence and ConstraintLinks (W4.4)`) | `Upstream/Model.lean` (AST-only model semantics); `Pair.lean` (`fromVal`/`fromVals`, `toVal_inj`); `Collections.lean` (total-index typed element lemmas `fullInterp_array_*_element_typed_iff`); `UpstreamLink/Model.lean` (`constraintLinks_of_upstreamFragment`, `satisfies_iff_upstreamSatisfies`, `satisfies_paramHonest_iff_upstream`, `exists_satisfies_iff_upstream`, `isSolution_iff_upstreamIsSolution`); `Integration/Public/Upstream.lean` (`gatedSolveModel_{sat,unsat}_upstream`, `gatedOptimizeCore_{solution,optimal,unsat}_upstream`); `certified_axioms.lean`, `upstream_semantics_review.md`, `semantic_conformance.json`, `code-structure.md`, and `STATUS.md` updated | V1 full gates on this revision (completes batch B2); locally: targeted builds of `Upstream`, `UpstreamLink`, and `Integration.Public.Upstream`, `#print axioms` on all 40 new declarations (`propext`, `Classical.choice`, `Quot.sound` only), and all 6 static audits passed |
| `e6896f7` (`C8: add solver verdict cross-check mode to differential harness (W5.5)`) | `Tests/Upstream/Predicates/differential.py` (`--solver-verdict`, `--leanfzn`, `fzn_model`, `run_leanfzn_solve`, `run_leanfzn_check`, fail-closed `CriticalCheckerContradiction`), `Tests/Upstream/Predicates/differential_policy.py`, `Tests/Audits/test_differential_policy.py` (`SolverVerdictTests`), and `Tests/Upstream/README.md` (74 self-test cases, seed `20261120` spot-check documented) | V1 and V2 (full `--solver-verdict` differential run); locally: `--self-test` (74 cases), `Tests/Audits/test_differential*.py`, 8-predicate `--solver-verdict` spot-check (31 solver agreements, 36 witness checks, 11 `unsupported`, 0 contradictions/errors), and all 6 static audits passed |
| `e364671` (`C11: prove output_var/output_array selection and add --all-vars (W8)`) | `Emit/Model.lean` (`outputVariables`, `emitSelectedSolution` sharing `isOutputDecl` with `Report/Basic.lean`), `Emit/TokenRoundTrip.lean`, `Emit/RoundTrip.lean` (`emitSelectedSolution_projection`, `emitSelectedSolution_filter_projection`), `Report/{Basic,Runtime,Proofs}.lean` (`renderSolutionTextFor`, `selected_entries_bind_of_gate`, `modelInfo_outputs_mem_iff`), `Cli/Main.lean` (`--all-vars` keeps full checker input while default text projects `output_var`/`output_array` and JSONL keeps full `entries`), wrapper `BOOL_OPTIONS` & README, solve-to-check harnesses (`--all-vars`), `audits/certified_axioms.lean`, `README.md`, `code-structure.md`, `STATUS.md` | V1 full gates and release gates (batch B4); locally: incremental `Emit`/`Report`/`leanfzn`/compiler-test builds (562 jobs), 4 updated Lean compiler test executables, `#print axioms` on all 21 new declarations, `Tests/Cli` (63 tests), `Tests/Audits` (234 tests, 1 skipped), `Tests/Architecture` (19 tests), `--solver-verdict` spot-check (`int_lin_le_reif`, `--instances 4`: 3 solver agreements, 3 witness checks, 0 contradictions/errors), and all 6 static audits passed |
| `C8/C9 fix: reject contradictory solver output and exit-0 empty stdout` | `Tests/Upstream/Predicates/differential.py` (`run_leanfzn_solve` rejects mixed witness/`=====UNSATISFIABLE=====` or stray lines on exit 0/1 and proof markers on exit 3/4), `audits/strategy_matrix.py` (`outcome_of` maps zero-witness exit `0` to `'error'` instead of `'none'`), `audits/corpus_audit.py` (fails on contradictory UNSAT/witness output, exit-3 witnesses, or exit `0` with zero witnesses), and regression tests in `Tests/Audits/{test_differential_policy.py,test_strategy_outcomes.py}` | V1, V2, and V3 on the verification machine; locally: `--self-test` (74 cases), `Tests/Audits`, `Tests/Architecture`, `--solver-verdict` spot-check (`int_lin_le_reif`, `--instances 4`), and all 6 static audits |
| `v1.0 follow-up: shape gates, new encodings, CLI and differential work` (2–8 December 2026: `C1`/`C3`/`C6`, `P0`/`P2`/`P3`, `R1`–`R3`) | G7/GC2 decodability gates in `Semantics/Globals*` and `C6` lift of `fzn_cumulative`/`fzn_global_cardinality_low_up_closed` (11 remaining restricted rows, `test_restricted_rows.py`, `bug_minizinc.md`); `Compiler/Fixed.lean` + `Proofs/{Fixed,SetCongr}.lean`; certified finite-domain table encoding (`SetShape.lean`, `Proofs/SetShapeExt.lean`, 2048-row limit); `compileModelExternal` + opt-in `mznlib-optional/fzn_all_different_int.mzn`; n-ary `maxGen`/`minGen` exact checking + `Engine/Props/ExtremeBounds.lean`; `Engine/Proofs/ExplainMono.lean` binary-search explanation + `litEqFast`/`dropChangeFromFast` `@[csimp]` seams + lazy `trimReasonsStats`; `--stats` SIGTERM/SIGINT handler (`test_signal_stats.py`); R1 wrapper `-a`/`-n` note, R2 `Parser/FloatScan.lean` (`test_float_message.py`), R3a `--const-args` gate (`differential.py`, `run_gates.sh`) | V1 (clean-checkout `audits/run_gates.sh` and `audits/run_release_gates.sh`), V2 and V3 on the committed revision; checked locally on 8 and 12 December, see the two tables above |
| `Port the pinned specification and oracle to MiniZinc 2.11.0` | `specification/minizinc-2.10.1/` renamed to `minizinc-2.11.0/` with 2.11.0 handbook pages, grammar provenance, `fzn-spec.md` patches and upgrade audit; `semantic_conformance.json` repointed (commit, `fzn-spec.rst` hash, reviewed-file hashes); `audits/install_oracles.sh`, wrapper `install.sh`/`Dockerfile` pinned to the 2.11.0 bundle and Gecode 6.6.0; version references in comments, docs and tests; `differential.py` `int_pow` retry drops `nosets.mzn`; assumption `expected.txt` regenerated; search policy: `defines_var` targets decided last outside `--var=annot` (`definedTier`, `configPrio`, `selectSlot`; no theorem changed), regression `test_defined_variables_are_decided_last` | V1, V2, V3 (corpus outcomes under the new search policy) and the release gate on the new oracle; locally: see the oracle-port table above |

On the verification machine, from a clean checkout of the revision:

```bash
bash audits/install_oracles.sh
lake build LeanFzn Tests leanfzn LeanFzn.Specification.UpstreamLink
bash audits/run_gates.sh
bash audits/run_release_gates.sh
```

## Release gate repair (L3)

The first release-gate run on `main` exposed two defects in the gate itself;
both were fixed in that landing (`3e4bf33`).

- The frozen snapshot allowlist omitted four files whose reviewed hashes the
  semantic inventory checks (`Tests/Cli/test_admission.py`,
  `Tests/Compiler/AdmissionTest.lean`, `Tests/Checker/Fast.lean`,
  `Tests/Parser/LexicalSpec.lean`), so the frozen check reported them stale
  and the gate stopped before building. They are now in the snapshot.
- The gate exported the MiniZinc bundle's library directory as the
  comparator's `LD_LIBRARY_PATH`; the bundle's stub libraries broke `git`
  inside the comparator (`undefined symbol: pcre2_maketables_free_8`). The
  prefix now travels as `LEANFZN_ORACLE_LIB` and only oracle child processes
  prepend it (`release_compare.oracle_child_env`), the convention already used
  by `audits/coverage_fuzz.py`.

## UpstreamTest executable repair (C1)

Rebuilding `tests_upstream` (29 November) exposed a defect that the
executables gate row had counted as a pass since R1: the module declared
`main` inside `LeanFzn.Specification.Upstream.Tests`, but Lean's C backend
emits the executable entry point only for a top-level `main`, so the linked
binary had no entry of its own and fell back to a stub from `-lLeanExport`
that prints a JSON meta line and exits 0. The exe never ran its report, and
the gate's exit-code-only exe check could not tell. C1 moves `main` to the
top level; `tests_upstream` now prints its report and still exits 0. A gate
check that also asserts the expected output is a follow-up for the
maintainer (the exe loop is generic over all executables).

## Open gaps

### Upstream reference semantics (W4)

`UpstreamHolds` (`LeanFzn/Specification/Upstream/`, importing the AST only,
boundary rule enforced) dispatches all 38 names, reads the element relations
only on `1..n` and has line citations checked against the pinned
decompositions. Do not read it as an upstream-conformance claim.

- **Family equivalences proved so far** (W4.1–W4.3):
  `LeanFzn/Specification/UpstreamLink/` has `Pair` (the `Value`/`Val`
  correspondence), `Arith`, `Boolean`, and `Collections`, which prove
  `fullInterp n vs ↔ UpstreamHolds n (toVals vs)`.
  - Unconditional: the comparisons, the arithmetic families, the two array
    extrema, the Boolean scalars, `array_bool_and`, `bool_clause`,
    `bool_clause_reif` and the reified comparisons.
  - For all-integer arrays: the three linear and the three reified linear
    families (a statement choice, recorded in the inventory `preconditions`).
  - Collections: typed element arrays with indices in `1..length` (plus total-index
    typed element lemmas `fullInterp_array_*_element_typed_iff`), integer
    `all_different`, and membership and reified membership over deployed
    constant sets.
  - Model-level and public gated solver links (W4.4, C6):
    `LeanFzn/Specification/Upstream/Model.lean` defines AST-only
    `UpstreamSatisfies`, `UpstreamParamHonest`, `UpstreamVarsRespect`,
    `UpstreamInitHolds`, `UpstreamObjective`, and `UpstreamIsSolution`;
    `LeanFzn/Specification/UpstreamLink/Model.lean` discharges
    `ConstraintLinks` (`constraintLinks_of_upstreamFragment`) and proves
    `satisfies_iff_upstreamSatisfies`, `satisfies_paramHonest_iff_upstream`,
    `exists_satisfies_iff_upstream`, and `isSolution_iff_upstreamIsSolution`
    for well-formed models in the 38-name `upstreamNames` fragment;
    `LeanFzn/Integration/Public/Upstream.lean` derives
    `gatedSolveModel_{sat,unsat}_upstream` and
    `gatedOptimizeCore_{solution,optimal,unsat}_upstream`.

  Axioms: `propext`/`Classical.choice`/`Quot.sound` only; registered in
  `audits/certified_axioms.lean`. The boundary rule for both `Upstream` and
  `UpstreamLink` is enforced. Still open: upstream reference definitions and
  equivalences for compiled/admitted families outside the 38 `upstreamNames`
  (`int_ge`, `int_gt`, `int_ge_reif`, `int_gt_reif`, `bool_le`, `bool_lt`,
  `bool_eq_reif`, `bool_le_reif`, `bool_lt_reif`, `array_bool_or`,
  `array_bool_xor`, `array_bool_element`, `int_minus`, `int_pow(_fixed)`,
  `bool_lin_*`, set predicates/elements, and the 138 `fzn_*` globals — reason:
  `UpstreamHolds` currently covers the 38 `upstreamNames` only), and human
  review of every checklist row in `specification/upstream_semantics_review.md`
  (all rows stay unticked).
- `Tests/Specification/UpstreamTest.lean` now proves, kernel-checked, that
  every name in `upstreamNames` has a satisfied `UpstreamHolds` call
  (`upstreamNames_satisfiable`; axioms `propext`, `Classical.choice`,
  `Quot.sound`), one satisfied and one violated instance per name, and the
  boundary cases: empty arrays for every array family, a length mismatch for
  every `int_lin_*` family, negative element indices and single-element
  extrema. The executed `evalHolds` transcription is deleted; the two
  `#guard`s now pin only the structural facts (38 names, no duplicates).
- `audits/check_upstream_citations.py` has a `--self-test` (correct citation
  passes; wrong line, missing pinned file and missing bundle fail), and the
  gate runs it (`upstream-citations-self-test`) before the real check.

### Differential testing (W5)

The quick suite has no disagreement, with a fail-closed exit policy. Findings
are decidable classes with no `"any"` escape. A would-be disagreement on a name
the pinned solver rewrites (such as `fzn_sum_set`) is re-decided on the
documented decomposition and reported as a skip.

- C7 compares all 13 names previously uncovered in targeted runs. Some
  malformed boundary cases still receive `upstream_shape` skips. The full
  coverage run is owed in V2.
- `fzn_bin_packing` on `(5, [1], [-1])`: LeanFzn answers false and the pinned
  Gecode rejects the call. The call is outside the documented contract and is
  recorded as a finding under GC1
  (`specification/flatzinc_specification_assumptions.md`,
  `documented_findings.json`). Still open: enabling the Chuffed retry for this
  predicate in the harness, including the second witness `(5, [1], [3, 2])`;
  reproduction details are in `Tests/Upstream/README.md`.
- Solver verdict cross-checking (`--solver-verdict`, C8 / W5.5) is implemented
  in `Tests/Upstream/Predicates/differential.py`: runs `leanfzn solve` and
  `leanfzn check` against `fullInterpB` and MiniZinc (stopping immediately on
  any checker contradiction). Local spot-check on 8 predicates (seed `20261120`,
  `--instances 4`, `--allow-documented`) recorded 31 solver agreements, 36
  witness checks, 11 `unsupported` (exit 3), 0 contradictions, and 0 errors;
  full corpus run is owed in V2.
- `specification/bug_minizinc.md` and the findings file cite a V2 run of
  3–4 December. Its logs are not in the repository and no table here records
  it, so V2 stays owed until it is recorded for an exact revision.
- The C2 review findings in `Tests/Upstream/Predicates/documented_findings.py`
  are closed: a rewrite is claimed only when it lands inside LeanFzn's
  admitted contract (per-name `CONTRACTS` predicates; an `fzn_cumulative`
  call whose negative resource survives the trim is reported in its classes
  with the rewrite withheld), `_cumulatives_machine` and
  `_cumulatives_resource_over_bound` are total (a shorter `machine`/`bound`
  is the length or machine boundary, and a longer `machine` tail is unread
  on both sides), the length class is renamed to what it covers (`an array
  longer than start`, matching the decomposition's reads and
  `cumulativesShapeB`), `classify` is the single source of hits and
  `classify_all` only splits them by the JSON's reviewed `class_only`
  lists (a test pins their agreement on every witness), and the closed-GCC
  class and helper are renamed to `cover longer than lower_bound or
  upper_bound`/`_gcc_cover_longer_than_low_or_up`. The README's self-test
  count is enforced by a test (70 cases).

### Other

- **Challenge corpus**: the [audit procedure](solver_coverage.md) is ready.
  V3 still owes the full run and the ranking of unsupported reasons.
- **W6** is in progress (C10 local proofs landed, pending verification). The
  single-worker satisfaction plan, the linear optimization loop trace, the
  seeded stream correspondence, the LNS/seeded terminal soundness, the pure
  optimization terminal decision, phased satisfaction correspondence (preserving
  its existing array-rejection diagnostic), and phased optimization
  correspondence (`phasedOptimization_result_eq` connecting both prepared and
  fallback timed loops to `gatedOptimizeCore`) are proved. Portfolio merging and
  the actual IO/ref-to-fold correspondence for `ReportSink` remain explicitly
  open/unproved; `Lean.Data.Json` byte serialization also remains outside the
  pure transition proofs.
- **W8** (`output_var`/`output_array` selection in the proved emitter): proved, pending verification. Default text output uses `emitSelectedSolution` (shared `isOutputDecl`/`outputVariables` with `modelInfo.outputs`), backed by `emitSelectedSolution_projection` and `emitSelectedSolution_filter_projection`; `--all-vars` and `--report=jsonl-v1` preserve full checker input (`emitCertifiedSolution`).
- **Fragment coverage**: solver compilation supports fewer shapes than the
  solution checker.
- **Defined variables decided last** (landed with the 2.11.0 port): MiniZinc
  2.11.0 introduces negated copies and negated differences as `defines_var`
  targets; deciding them first from their low end made golomb unsolvable
  within 40 s. `selectSlot` now prefers non-defined slots outside
  `--var=annot` (`definedTier`). Its effect on the challenge corpus and on
  the release cohort has not been measured (P2, on the verification machine).
- **Performance** (deferred to a dedicated machine): the recorded checker
  before/after timing in `audits/checker_performance.md` supports no claim and
  has not been re-measured. The 29 November build also reported that PGO
  profile data is discarded for some functions (at least in
  `Integration/Public/Driver` and `Cli/Main`) because of a hash mismatch.
- The Docker image is rebuilt from source but is not gated.

Exportable certificates are out of scope by maintainer decision (29 November
2026); `specification/certificates.md` is kept as a design record only.

### Repaired: the `maxValue`/`minValue` fail-closed reading (C3r, 30 November 2026)

Found while proving the W4.1 extrema equivalences: `StdLib.lean`'s
`maxValue`/`minValue` answered `some x` when a non-integer value sat in
the tail of an int-headed list (observed:
`maxValue [.int 5, .bool true] = some 5`), although their docstrings
promise `none` "if empty or any element is not an integer", and the
reference decode (`IsInts`) is fail-closed there.  Reported to the
maintainer, who chose the code repair (Decision 1, 30 November 2026):
the helpers now return `none` as soon as any element is not an integer,
matching their docstrings and the upstream reading.

Consequences, all landed together:

- the extrema equivalences are now **unconditional**
  (`fullInterp_array_int_maximum_iff`, `fullInterp_array_int_minimum_iff`
  carry no shape premise); the fail-closed content is factored out as
  `maxValue_some_iff`/`minValue_some_iff` (`maxValue vs = some m` exactly
  when `vs` is an integer encoding with `maxList is = some m`) and
  registered in the axiom audit;
- the linear families keep their all-integer-array premise as a statement
  choice (`dotProduct` already failed closed; the premise makes the decode
  explicit);
- the audit theorem that pinned the old behaviour is renamed and negated
  (`LeanFzn.Compiler.array_int_minimum_rewrite_gap_closed`): the
  badly-typed two-element store now satisfies neither reading, so the
  rewrite is unsound there for both readings, not only for the rewritten
  one;
- the semantic-inventory rows were re-reviewed (hash refreshed, the
  `implementation.line` references followed the shift, the precondition
  text now states the unconditional result);
- downstream docstrings in `Compiler/Proofs/CompileAux2c.lean`,
  `Solver/Propagation/DomainConstraints/Repr.lean` and
  `Solver/Propagation/Proofs/Fam/Arith.lean` no longer describe the
  removed asymmetry.

The full `lake build LeanFzn Tests leanfzn` was re-run once on the
authoring machine after the repair (maintainer-authorised single rebuild):
739 jobs, no errors.

### Found while proving the W4.2 equivalences (C4)

Two differences between the declared and the reference readings, both on
arguments the compiler does not admit. The maintainer decided on 30 November
2026 that both sides should reject them; both are repaired.

1. **Boolean folds ignored a non-Boolean element.** `stdInterp` folded with
   `Value.eqB`, so `array_bool_and [.array [.int 5], .bool false]` and
   `bool_clause [.array [.int 5, .bool true], []]` were true, while the
   reference decode `IsBools` rejects both. The five array Boolean families
   now require every element to be a Boolean, whatever the result flag says.
   The checker makes one extra tag test per element; its cost has not been
   measured.
2. **Reified linear calls with a length mismatch.** The reference used to
   reify the false sum, so `r = false` satisfied a malformed call that the
   declared reading rejects. The reference now requires equal lengths.
   Evidence: the pinned Gecode 6.4.0 FlatZinc backend rejects mismatched
   `int_lin_{eq,le}`, `int_lin_{eq,le,ne}_reif` calls with an error. MiniZinc's
   MIP decomposition (`linear/redefs_lin_reifs.mzn`) sums over
   `index_set(xs)` and reads them differently; it is not the reference here.

## Next steps

1. On the verification machine (`tmp/handoff/` bundle): run **V1** (clean full build, `run_gates.sh`, `run_release_gates.sh`), **V2** (full differential coverage + full `--solver-verdict` cross-check), and **V3** (`audits/corpus_audit.py` on the challenge corpus to produce the unsupported-reason ranking).
2. Unblock and execute **C12** in priority order from V3's unsupported-reason ranking (keep admission sound, preserve theorems without new premises, extend tests/differential/inventory).
3. Run performance measurement and tuning last (**P1** checker timing A/B, **P2** solver corpus baseline, **P3** PGO refresh and profiling).
4. Complete human review of `specification/upstream_semantics_review.md`, the new entries in `documented_findings.json`, and the open `fzn_bin_packing`
   Chuffed retry (`Tests/Upstream/README.md`), and keep `semantic_conformance.json` hashes current whenever a contract/helper/reference changes.
