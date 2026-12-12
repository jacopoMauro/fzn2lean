# Upstream semantics review checklist (W4)

Status: the reference semantics library (`LeanFzn/Specification/Upstream/`)
exists with its boundary rule enforced; the link library
(`LeanFzn/Specification/UpstreamLink/`) is still under construction. **No
upstream equivalence is claimed for any family until its row here is checked
by a human reviewer.**

## What the library claims, and what it does not

- `Upstream/Upstream.lean` defines `UpstreamHolds`, an independent reading of
  the compiled FlatZinc families taken from the pinned MiniZinc 2.11.0
  documentation and the `share/minizinc/std/*.mzn` decompositions. It imports
  `LeanFzn.Syntax.AST` only; `audits/check_module_boundaries.py` enforces
  that (the rule has been verified to reject a `Semantics` import).
- A name outside the compiled fragment, or an argument list that does not
  decode to the family's shape, is `False`: an unmodelled constraint is
  never silently true.
- `UpstreamLink` is where the links to `fullInterp` live. A *conditional*
  statement (anything that takes a `ConstraintLinks`-style hypothesis) is an
  obligation, not a result.

## Checklist (a human reviewer ticks each line; automated workers must not)

For every family in `upstreamNames`:

1. The citation in the definition's docstring resolves to the pinned source
   (`upstream_commit` of `specification/minizinc-2.11.0/semantic_conformance.json`)
   and would be readable by a reviewer who knows only FlatZinc.
2. The decoded-shape hypothesis (`IsInts`/`IsBools`/`IsConstSet`) is exactly
   the typing the FlatZinc signature guarantees — no stronger premise, no
   missing domain condition.
3. Undefined inputs (division by zero, out-of-range index, empty-array
   extremum) are handled the way `specification/flatzinc_specification_assumptions.md`
   records, with the G-series entry cited.
4. The equivalence theorem is proved, registered in
   `audits/certified_axioms.lean`, and passes the axiom audit with only
   `propext`, `Classical.choice` and `Quot.sound`.
5. Any restriction that is still needed appears in the row's `preconditions`
   in the semantic inventory and in the module docstring.

## Current state

| Family | Definition | Citation | Equivalence theorem | Reviewed |
| --- | --- | --- | --- | --- |
| integer relations (`int_eq`, `int_ne`, `int_le`, `int_lt`, `int_plus`, `int_times`, `int_min`, `int_max`, `int_div`, `int_mod`, `int_abs`) | present | pinned `lib-flatzinc-int.html` + decompositions | proved, unconditional: `UpstreamLink.Arith.fullInterp_int_eq_iff`, `..._int_ne_iff`, `..._int_le_iff`, `..._int_lt_iff`, `..._int_plus_iff`, `..._int_times_iff`, `..._int_min_iff`, `..._int_max_iff`, `..._int_div_iff`, `..._int_mod_iff`, `..._int_abs_iff` | ☐ |
| linear (`int_lin_*`) | present | decompositions | proved, all-integer-array premise: `UpstreamLink.Arith.fullInterp_int_lin_eq_iff`, `..._int_lin_le_iff`, `..._int_lin_ne_iff` (`dotProduct` fails closed on mixed arrays, so the premise is for the statement's shape only) | ☐ |
| array extrema/element | present | decompositions | extrema proved, unconditional since the fail-closed repair of 30 November 2026 (`maxValue`/`minValue` answer `none` on any non-integer element, matching their docstrings and the upstream decode; the bridge is `maxValue_some_iff`/`minValue_some_iff`): `UpstreamLink.Arith.fullInterp_array_int_maximum_iff`, `..._array_int_minimum_iff`; element proved for typed arrays and in-range indices `1..length` (`UpstreamLink.fullInterp_array_int_element_iff`, `..._array_var_int_element_iff`, `..._array_var_bool_element_iff`) and for typed arrays at all integer indices including out-of-range (`UpstreamLink.fullInterp_array_*_element_typed_iff`) | ☐ |
| Boolean/clause/reified | present | decompositions | proved: the scalar families (`bool_eq`, `bool_not`, `bool_and`, `bool_or`, `bool_xor`, `bool2int`), the reified comparisons (`int_eq_reif`, `int_ne_reif`, `int_le_reif`, `int_lt_reif`) and `array_bool_and`, `bool_clause`, `bool_clause_reif` unconditionally; `int_lin_eq_reif`/`..._le_reif`/`..._ne_reif` for all-integer arrays (both readings reject a length mismatch) (`UpstreamLink.Boolean.fullInterp_*_iff`) | ☐ |
| `all_different`, `set_in(_reif)` | present | decompositions | proved for integer arrays and deployed constant sets: `UpstreamLink.fullInterp_all_different_iff`, `UpstreamLink.fullInterp_set_in_iff`, `UpstreamLink.fullInterp_set_in_reif_iff` | ☐ |
| model-level (`UpstreamSatisfies`, `UpstreamIsSolution`) | present (`Upstream/Model.lean`) | AST-only model semantics | `UpstreamLink.Model`: `constraintLinks_of_upstreamFragment`, `satisfies_iff_upstreamSatisfies`, `satisfies_paramHonest_iff_upstream`, `exists_satisfies_iff_upstream`, `isSolution_iff_upstreamIsSolution`; `Integration.Public.Upstream`: `gatedSolveModel_sat_upstream`, `gatedSolveModel_unsat_upstream`, `gatedOptimizeCore_solution_upstream`, `gatedOptimizeCore_optimal_upstream`, `gatedOptimizeCore_unsat_upstream` — proved for well-formed models in the 38-name `upstreamNames` fragment (compiled/admitted families outside `upstreamNames` remain open) | ☐ |

The table is a review log, not a claim. A `☐` stays until a human checks it.
