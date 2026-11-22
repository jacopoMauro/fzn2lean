# Certification status

Current state of the LeanFzn assurance story on `main`. It states what is
certified, what each certificate's boundary is, what evidence exists and what
remains open. It is rewritten at every landing; history is in git.

Last updated: the round-3 cleanup (`2641d2c`: W4 reference library, W5
milestones 1-3, W7b native substitutions). The W7b landing proves the
equality obligation for every native substitution, including the two that
were previously existence-checked only; the audit detects an extra
premise by kernel type inference. The evidence table below is the run
recorded for the `L3` gate-script fixes on 19 November 2026; the W4, W5 and
W7b trees themselves were validated by `lake build`, the axiom audit, the
native-seam audit with its `--self-test`, and the full gate suite (recorded
in the landing logs, not reproduced as a second table here).

## What is certified

All statements are relative to the project's formal semantics
(`LeanFzn/Semantics`); upstream correspondence is tracked separately in
`specification/minizinc-2.10.1/predicates_and_globals_report.md`.

| Layer | Certificate | Boundary |
| --- | --- | --- |
| Lexing | `Lexical.tokenize_correct` (every Lean String), `parseModel_iff_sourceGrammar` | Declared non-float/R11 lexical policy, not every upstream convention |
| Parsing | `parseModel_ok_iff_valid`, `parseModel_iff_sourceGrammar` | Same policy; fuel bound proved sufficient |
| Solution syntax | `parseSolution_ok_iff_valid`, `parseSolution_eq_ok_iff_grammar`, `Checker/SolutionGrammar` | Supported assignment fragment; floats and general expressions rejected |
| Solution emission | `emitCertifiedSolution_roundTrip`, `parse_emitCertifiedSolution_of_satisfies` | `Satisfies`/store-typing and `PrintableSolutionName` |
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

## Validation evidence (one commit: the `L3` gate-script fixes)

| Check | Result |
| --- | --- |
| `lake build LeanFzn Tests leanfzn` | pass (739 jobs) |
| `bash audits/run_gates.sh` | `GATES: PASS` (logs `tmp/gates-l0/`) |
| Axiom audit | 2074/2074 theorem profiles, allowlist-only axioms, no `sorryAx` |
| Module boundaries | 286 modules, no cycles, public Core/CLI independent of the retired solver |
| Gate usage | 3 raw-`Model` verdict definitions, all allow-listed, 14 entries |
| Native seams | pass, including `--self-test` (5 cases: bad target, and equality, conjunction, inequality and disjunction premises) |
| Differential quick suite | `Tests/Upstream/Predicates/differential.py --quick`: 410 agree, 0 disagree, 5 reviewed findings, 97 `upstream_shape` skips, 76 empty-edge, 13 uncovered (named) |
| G-series Lean side | `Tests/Upstream/assumptions/lean_side.py`: 9 recorded models, 36 cases, 0 failures (Lean agrees with the recorded MiniZinc reading; the three fails-closed models require rejection) |
| Upstream reference library | `LeanFzn.Specification.Upstream` builds; `IsInts.uniq`/`IsBools.uniq` registered (axiom audit 2076/2076); the AST-only import rule rejects a `Semantics` import |
| Semantic inventory | `--require-clean` pass: 218 implemented names, 281 rows (183 reviewed, 13 restricted, 15 extension, 70 unsupported), no open findings |
| Registered executables | 39 run, 2 skipped (`challenge_scan` is argument-driven, `leanfzn` runs through the suite) |
| Python suites | `Tests/Architecture`, `Tests/Audits` (including the minimal-repository check) pass |
| Quick suite | 11/11 complete, contract agreement 11/11, witnesses 8/8 |
| Coverage fuzz vs Gecode 6.4.0 | 842 models, 776 comparisons, 776 agree, 66 unsupported (rate 0.078) |
| `audits/check_repo_minimal.py` | pass: 159 support files audited, 1 allow-listed |
| Release gate (`audits/run_release_gates.sh`) | PASS — 10/10 cohort cases (3 SAT, 2 UNSAT, 3 optimal, 2 honest incomplete), PGO and non-PGO binaries byte-distinct (`d651f52…`/`1340ee6…`) with identical deterministic counters, every witness re-checked by both front doors, oracles minizinc 2.10.1 + fzn-gecode 6.4.0 recorded by hash |

The independent oracles are the pinned MiniZinc 2.10.1 bundle with Gecode
6.4.0 (`audits/install_oracles.sh`). A missing oracle fails the gate; it is
never a silent pass.

## Release gate repair (L3)

The first release-gate run on `main` exposed two defects in the gate itself;
both are fixed in the same landing and the rerun above is the evidence.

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

## Open gaps

- **W5** a reliable per-predicate differential harness now exists
  (`Tests/Upstream/Predicates/differential.py`, gate stage
  `differential-quick`): 410 agreements and no disagreements on the quick
  budget, with a fail-closed exit policy, a documented-findings table (SC-16 –
  SC-19 in the semantic inventory) and explicit coverage accounting (97
  `upstream_shape` skips — the harness prints this count directly; it covers
  names without a decomposition, signatures that reject ground parameters and
  instances posted outside the admitted shape — and 13 names that could not be
  compared at all).  The Lean side of the
  G-series assumption tests landed too (`Tests/Upstream/assumptions/lean_side.py`,
  36 cases over the 9 recorded models, gate stage `gseries-lean`).
  Family-by-family coverage of every `fullCheckableNames` entry and the
  solver-verdict cross-check remain.
- **W4** the independent upstream reference semantics (`UpstreamHolds` in
  `LeanFzn/Specification/Upstream/`, importing the AST only, boundary rule
  enforced) is landed, but **no equivalence theorem exists yet**: the scalar
  equivalence drafts stay in the worktree, the model-level `ConstraintLinks`
  assumption is unproved, and every family in
  `specification/upstream_semantics_review.md` is still unchecked.  Do not
  read the reference library as an upstream-conformance claim.
- **W7b** every native substitution is now covered by a kernel-checked
  equality theorem. The before/after checker timing in
  `audits/checker_performance.md` (−14 % median wall time on an 806400-solution
  input) does not yet support a performance claim: the "before" commit already
  precomputed the filtered plan, the two run ranges overlap, and the review
  attributed the difference to noise. A re-measurement with interleaved A/B
  pairs is tracked as R4; until it lands this row records no speed-up.
- **W6** one theorem for what the CLI prints (event core + `IO` shell): not
  started.
- **W8** `output_var`/`output_array` selection in the proved emitter: not
  started.
- **W9 Phase B** certificate prototype: blocked on the maintainer decision
  recorded in `specification/certificates.md`.
- The Docker image is rebuilt from source but is not gated.

## Next steps

1. Land the round-2 packages in the order fixed by the coordination plan
   (`W5` and `W7b`, then `W6` and `W8`), updating this file at each landing.
2. Keep the semantic inventory reviewed: a changed implementation, helper or
   reference invalidates its hash, and the gate fails until the contract is
   re-reviewed.
