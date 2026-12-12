# Pinned FlatZinc specification

This directory pins the formalization to **MiniZinc 2.11.0**:

- release: <https://github.com/MiniZinc/libminizinc/releases/tag/2.11.0>
- immutable commit: `aac81d56847356090a4d915576e8719d196a1395`
- published handbook: <https://docs.minizinc.dev/en/2.11.0/fzn-spec.html>
- specification source: <https://github.com/MiniZinc/libminizinc/blob/aac81d56847356090a4d915576e8719d196a1395/docs/en/fzn-spec.rst>
- grammar source: <https://github.com/MiniZinc/libminizinc/blob/aac81d56847356090a4d915576e8719d196a1395/docs/en/fzn-grammar.mzn>

The vendored `fzn-grammar.mzn` is the normative syntax input. Two provenance
comment lines and a checksum comment were prepended; after removing those
comments and the following blank line, its upstream content has SHA-256:

```text
36981b79eccfffd78c6d863ed191b5d62fa2709435853105fd195d9a3712cb89
```

The upstream `fzn-spec.rst` has SHA-256:

```text
cd16bfe337608b048bce7b8dcca710e408f63f42c86d2f0f36aae68441f1f0de
```

The prose is referenced through its immutable commit URL rather than copied,
because the repository contains `../flatzinc_specification.rst`. That
older local file has a different checksum and is retained only as background;
it is not the pinned normative source.

The Lean development implements the non-float subset of this pinned grammar.
Any later upgrade must use a new versioned directory and explicitly audit the
grammar, semantics, assumptions, parser, and correctness proofs.

The installer and Docker build use the official
`MiniZincIDE-2.11.0-x86_64-linux-gnu.tgz` bundle, with SHA-256
`91d8d806ed632e5ff6d911c2773cdc3fce9549f0147b39477524c11b22e858fe`. It ships
Gecode 6.6.0 (2.10.1 shipped Gecode 6.4.0).

## Upgrade audit: 2.10.1 to 2.11.0 (2026-12-12)

Compared the upstream release trees at commits
`c3448c48e7f05f13805616cfd1b9e94972eef58c` (2.10.1) and
`aac81d56847356090a4d915576e8719d196a1395` (2.11.0).

Syntax and prose:

- `docs/en/fzn-grammar.mzn` is byte-for-byte identical; the checksum above is
  unchanged.
- `docs/en/fzn-spec.rst` changed only in three places: trailing whitespace;
  a reworded sentence on half-reification with the same meaning; and the
  solver-configuration section (`mznlib` may be a list, and a new
  "Library bundles" subsection, 4.3.6.1, for single-file `.lib.mzn`
  libraries). None of these touch the FlatZinc language, its builtins or
  the solution output format. The later section numbers are unchanged.

Library:

- `std/flatzinc_builtins.mzn` and every `std/fzn_*.mzn` decomposition that
  LeanFzn reviewed is unchanged: 148 of the 149 `upstream_evidence` files in
  `semantic_conformance.json` are byte-identical; the 149th is
  `fzn-spec.rst` above.
- `fzn_sliding_sum_reif.mzn` gained parentheses around its `b <-> ...` part.
  In 2.10.1 the decomposition parsed as `(... /\ b) <-> ...`, which was an
  upstream bug. LeanFzn does not implement `fzn_sliding_sum_reif` (it is
  rejected as unsupported), so nothing changes here.
- New `fzn_if_then_else_opt_set.mzn` and `fzn_if_then_else_var_opt_set.mzn`
  decompose optional set variables, a new MiniZinc language feature. FlatZinc
  has no option types, so these never reach a FlatZinc solver.
- The other changed files (`arg_val.mzn`, `solver_redefinitions.mzn` and the
  `stdlib/stdlib_*.mzn` files) are MiniZinc-level functions, coercions and
  option-type handling (`first_duplicate`, hashed `arg_val`, `var opt set`).
  They are rewritten away before FlatZinc output.
- The binary bundle also ships `std.lib.mzn`, a single-file copy of `std/`
  that `-G std` now prefers. All 740 files in it are identical to `std/`.

Handbook pages:

- All 31 vendored HTML pages were downloaded from the 2.11.0 URLs on
  2026-12-12. After stripping markup and version strings, the 14
  `lib-flatzinc*.html` pages are textually identical (the same 129 builtins).
  `lib-globals-math.html` adds `first_duplicate`, a function on fixed
  arrays. `fzn-spec.html` carries the prose changes above.
- `fzn-spec.md` is a derived reading copy, not a verbatim download. It was
  carried forward with versioned links updated and the three changed
  passages (half-reification, `mznlib`, library bundles) patched from the
  2.11.0 RST.

Oracle (Gecode 6.4.0 to 6.6.0):

- The differential reference runs Gecode with `-G std`, so Gecode's own
  library (which changed: new native `count_*`, `if_then_else_*`,
  `array_set_intersect`, `all_equal_int_reif`; changed `cumulative`, `diffn`,
  `alldifferent_except_0`) is not the reference.
- Rechecked directly on Gecode 6.6.0: mismatched `int_lin_eq`, `int_lin_le`
  and `int_lin_{eq,le,ne}_reif` calls are still rejected ("Sizes of argument
  arrays mismatch"), and `fzn_bin_packing(5, [1], [-1])` is still rejected by
  the native `bin_packing_capa` assertion.
- `Tests/Upstream/assumptions/expected.txt` was regenerated with 2.11.0: all
  nine recorded values are identical; only the version line changed.
- One harness change was needed. `int_pow` has no `-G std` reference, so the
  differential retries it on Gecode's own library. In 2.11.0 that library
  plus `std/nosets.mzn` is a type error (`set_subset_imp` is an ambiguous
  overload). The retry now drops the `nosets.mzn` include; `int_pow` has no
  set arguments. 2.11.0 also warns that `-I <std>` "overrides a global
  constraint file" (a deprecation warning only; verdicts are unaffected).

Front-end change that affects solving speed:

- 2.11.0 normalises linear expressions (sign, term order, common divisor)
  and decides late which ones get their own variable. On
  `minizinc-wrapper/examples/golomb.mzn` it introduces defined variables
  such as negated copies `X = -mark[i]` and negated differences
  `D = mark[i] - mark[j]` (domain `-121..0`). The model means the same, but
  LeanFzn's search decided those variables from their low end, which tries
  the largest marks first: no solution within 40 s, where the 2.10.1
  FlatZinc gives one within 30 ms.
- Fixed in the solver's search policy: outside `--var=annot`, a variable
  that a constraint names in `defines_var` is now decided only after every
  other unfixed variable (`definedTier` in
  `LeanFzn/Integration/Config/Annotations.lean`, read by `selectSlot`).
  Propagation normally fixes such variables once their inputs are fixed.
  This is the usual treatment of defined variables in CP solvers. No proof
  inspects the choice, so no theorem changed. `golomb -t 3000` passes again
  (best length after 15 s: 90 on the 2.11.0 FlatZinc, 81 on the 2.10.1
  FlatZinc). The effect on the challenge corpus has not been measured.

Conclusion: the non-float syntax, predicate semantics, assumptions, parser,
checker and proof statements need no definition changes. Apart from comments
that name the version, the only Lean change is the search policy above. The differential, coverage
fuzz and other oracle checks run against the new oracle are recorded in
`audits/STATUS.md`; the full gates are still owed.

Earlier upgrades (2.10.0 to 2.10.1, 2026-11-13) are in git history.
