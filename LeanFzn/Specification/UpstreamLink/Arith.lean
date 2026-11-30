/-
# Arith (W4.1): comparison, arithmetic, extremum and linear equivalences

Purpose: the first family equivalences between the project's own semantics
  and the upstream reference library:
  `fullInterp n vs ↔ UpstreamHolds n (toVals vs)` for the four comparisons,
  the seven arithmetic families, the two array extrema and the three linear
  families, each restricted to the shapes the compiled fragment admits
  where the two readings need it.
Imports: `LeanFzn.Semantics.Globals` (for `fullInterp` and the helper
  twins), the reference library, and the `Pair` bridge.  The boundary rule
  allows exactly these.
DAG: Upstream.Upstream -> Pair -> this module -> (W4.2 Boolean.lean and
  the later equivalence modules).

## Shape restrictions

The scalar families (`int_eq`, `int_ne`, `int_le`, `int_lt`, `int_plus`,
`int_times`, `int_min`, `int_max`, `int_div`, `int_mod`, `int_abs`) and the
linear families need no restriction: both dispatches are `False` on every
mis-shapen argument list, so the equivalences hold unconditionally.

The extrema (`array_int_maximum`, `array_int_minimum`) and the linear
families are stated for **all-integer arrays** (`∃ is, xs = intVals is`),
the shape the compiled fragment admits (a FlatZinc array of integers
evaluates to integer values only):

* `maxValue`/`minValue` answer `some x` even when a non-integer sits in the
  tail of an int-headed value list (observed: `maxValue [.int 5, .bool
  true] = some 5`), although their docstrings promise `none` "if empty or
  any element is not an integer" -- a docstring/code mismatch in
  `StdLib.lean` recorded for the maintainer.  The reference decode
  (`IsInts`) is fail-closed there, so the equivalence is restricted to
  all-int arrays, where the two agree.  `dotProduct` (the linear bridge)
  fails closed on mixed and mismatched arrays and needs no restriction.
-/
import LeanFzn.Semantics.Globals
import LeanFzn.Specification.Upstream.Upstream
import LeanFzn.Specification.UpstreamLink.Pair

namespace LeanFzn.Specification.UpstreamLink

open LeanFzn LeanFzn.Semantics
open LeanFzn.Semantics.Globals
open LeanFzn.Specification.Upstream

/-! ## The dispatch

Every family here is a standard-library name, so `fullInterp` is
`stdInterp` on it; each side condition is decided against the literal
`globalsNames` list. -/

/-- `fullInterp` is `stdInterp` on a standard-library name. -/
private theorem fullInterp_std {n : String} (hn : n ∉ globalsNames)
    (vs : List Value) :
    fullInterp (Ident.mk n) vs = stdInterp (Ident.mk n) vs := by
  simp only [fullInterp, hn, ite_false]

private theorem ng_int_eq : ("int_eq" : String) ∉ globalsNames := by decide
private theorem ng_int_ne : ("int_ne" : String) ∉ globalsNames := by decide
private theorem ng_int_le : ("int_le" : String) ∉ globalsNames := by decide
private theorem ng_int_lt : ("int_lt" : String) ∉ globalsNames := by decide
private theorem ng_int_plus : ("int_plus" : String) ∉ globalsNames := by decide
private theorem ng_int_times : ("int_times" : String) ∉ globalsNames := by decide
private theorem ng_int_min : ("int_min" : String) ∉ globalsNames := by decide
private theorem ng_int_max : ("int_max" : String) ∉ globalsNames := by decide
private theorem ng_int_div : ("int_div" : String) ∉ globalsNames := by decide
private theorem ng_int_mod : ("int_mod" : String) ∉ globalsNames := by decide
private theorem ng_int_abs : ("int_abs" : String) ∉ globalsNames := by decide
private theorem ng_arr_max : ("array_int_maximum" : String) ∉ globalsNames := by
  decide
private theorem ng_arr_min : ("array_int_minimum" : String) ∉ globalsNames := by
  decide
private theorem ng_lin_eq : ("int_lin_eq" : String) ∉ globalsNames := by decide
private theorem ng_lin_le : ("int_lin_le" : String) ∉ globalsNames := by decide
private theorem ng_lin_ne : ("int_lin_ne" : String) ∉ globalsNames := by decide

/-! ## Helper bridges

The checker's helpers pattern-match the `Value` constructors directly;
the reference decodes the converted list.  On all-integer arrays the two
readings compute the same answers. -/

private theorem foldl_max_left (i : Int) : ∀ (j : Int) (rest : List Int),
    max i (rest.foldl max j) = rest.foldl max (max i j) := by
  intro j rest
  induction rest generalizing j with
  | nil => rfl
  | cons r rs ih =>
      show max i (rs.foldl max (max j r)) = rs.foldl max (max (max i j) r)
      rw [ih, Int.max_assoc]

private theorem foldl_min_left (i : Int) : ∀ (j : Int) (rest : List Int),
    min i (rest.foldl min j) = rest.foldl min (min i j) := by
  intro j rest
  induction rest generalizing j with
  | nil => rfl
  | cons r rs ih =>
      show min i (rs.foldl min (min j r)) = rs.foldl min (min (min i j) r)
      rw [ih, Int.min_assoc]

/-- The checker's maximum of an all-integer value list is the reference's
    `maxList` of the decoded integers. -/
theorem maxValue_intVals : ∀ (is : List Int), maxValue (intVals is) = maxList is := by
  intro is
  induction is with
  | nil => rfl
  | cons i is ih =>
      cases is with
      | nil => rfl
      | cons j js =>
          show (match maxValue (intVals (j :: js)) with
                | some m => some (max i m)
                | none => some i) = some ((j :: js).foldl max i)
          rw [ih]
          show some (max i (js.foldl max j)) = some ((j :: js).foldl max i)
          rw [foldl_max_left]
          rfl

/-- The checker's minimum of an all-integer value list is the reference's
    `minList` of the decoded integers. -/
theorem minValue_intVals : ∀ (is : List Int), minValue (intVals is) = minList is := by
  intro is
  induction is with
  | nil => rfl
  | cons i is ih =>
      cases is with
      | nil => rfl
      | cons j js =>
          show (match minValue (intVals (j :: js)) with
                | some m => some (min i m)
                | none => some i) = some ((j :: js).foldl min i)
          rw [ih]
          show some (min i (js.foldl min j)) = some ((j :: js).foldl min i)
          rw [foldl_min_left]
          rfl

/-- `intVals` is injective: the decode of an encoded list determines the
    integers. -/
theorem intVals_inj {is js : List Int} (h : intVals is = intVals js) : is = js := by
  induction is generalizing js with
  | nil =>
      cases js with
      | nil => rfl
      | cons => simp [intVals] at h
  | cons i is ih =>
      cases js with
      | nil => simp [intVals] at h
      | cons j js =>
          simp only [intVals, List.cons.injEq, Value.int.injEq] at h
          obtain ⟨hij, hrest⟩ := h
          rw [hij, ih hrest]

/-- The checker's dot product of two all-integer value lists is the
    reference's `dot` of the decoded integers. -/
theorem dotProduct_intVals : ∀ (is js : List Int),
    dotProduct (intVals is) (intVals js) = dot is js := by
  intro is
  induction is with
  | nil =>
      intro js
      cases js with
      | nil => rfl
      | cons => rfl
  | cons i is ih =>
      intro js
      cases js with
      | nil => rfl
      | cons j js =>
          show (match dotProduct (intVals is) (intVals js) with
                | some s => some (i * j + s)
                | none => none) = dot (i :: is) (j :: js)
          rw [ih js]
          rfl

private theorem dotLe_true_iff {is js : List Int} {b : Int} :
    dotLe (intVals is) (intVals js) b = true ↔
      ∃ d, dot is js = some d ∧ d ≤ b := by
  simp only [dotLe, dotProduct_intVals]
  cases h : dot is js with
  | some d => simp [decide_eq_true_eq]
  | none => simp

private theorem dotNe_true_iff {is js : List Int} {b : Int} :
    dotNe (intVals is) (intVals js) b = true ↔
      ∃ d, dot is js = some d ∧ d ≠ b := by
  simp only [dotNe, dotProduct_intVals]
  cases h : dot is js with
  | some d => simp
  | none => simp

/-! ## Comparisons

Both dispatches are `False` on every mis-shapen argument list and the same
proposition on `[.int a, .int b]`, so each equivalence is a case split
over the argument shapes (the values must be cased so `toVal` reduces). -/

/-- `int_eq`: the two dispatches agree on every argument list. -/
theorem fullInterp_int_eq_iff (vs : List Value) :
    fullInterp (Ident.mk "int_eq") vs ↔ UpstreamHolds "int_eq" (toVals vs) := by
  rw [fullInterp_std ng_int_eq]
  cases vs with
  | nil => rfl
  | cons v1 vs1 =>
    cases vs1 with
    | nil => cases v1 <;> rfl
    | cons v2 vs2 =>
      cases vs2 with
      | nil => cases v1 <;> cases v2 <;> rfl
      | cons v3 rest => cases v1 <;> cases v2 <;> rfl

/-- `int_ne`: the two dispatches agree on every argument list. -/
theorem fullInterp_int_ne_iff (vs : List Value) :
    fullInterp (Ident.mk "int_ne") vs ↔ UpstreamHolds "int_ne" (toVals vs) := by
  rw [fullInterp_std ng_int_ne]
  cases vs with
  | nil => rfl
  | cons v1 vs1 =>
    cases vs1 with
    | nil => cases v1 <;> rfl
    | cons v2 vs2 =>
      cases vs2 with
      | nil => cases v1 <;> cases v2 <;> rfl
      | cons v3 rest => cases v1 <;> cases v2 <;> rfl

/-- `int_le`: the two dispatches agree on every argument list. -/
theorem fullInterp_int_le_iff (vs : List Value) :
    fullInterp (Ident.mk "int_le") vs ↔ UpstreamHolds "int_le" (toVals vs) := by
  rw [fullInterp_std ng_int_le]
  cases vs with
  | nil => rfl
  | cons v1 vs1 =>
    cases vs1 with
    | nil => cases v1 <;> rfl
    | cons v2 vs2 =>
      cases vs2 with
      | nil => cases v1 <;> cases v2 <;> rfl
      | cons v3 rest => cases v1 <;> cases v2 <;> rfl

/-- `int_lt`: the two dispatches agree on every argument list. -/
theorem fullInterp_int_lt_iff (vs : List Value) :
    fullInterp (Ident.mk "int_lt") vs ↔ UpstreamHolds "int_lt" (toVals vs) := by
  rw [fullInterp_std ng_int_lt]
  cases vs with
  | nil => rfl
  | cons v1 vs1 =>
    cases vs1 with
    | nil => cases v1 <;> rfl
    | cons v2 vs2 =>
      cases vs2 with
      | nil => cases v1 <;> cases v2 <;> rfl
      | cons v3 rest => cases v1 <;> cases v2 <;> rfl

/-! ## Arithmetic -/

/-- `int_plus`: the two dispatches agree on every argument list. -/
theorem fullInterp_int_plus_iff (vs : List Value) :
    fullInterp (Ident.mk "int_plus") vs ↔ UpstreamHolds "int_plus" (toVals vs) := by
  rw [fullInterp_std ng_int_plus]
  cases vs with
  | nil => rfl
  | cons v1 vs1 =>
    cases vs1 with
    | nil => cases v1 <;> rfl
    | cons v2 vs2 =>
      cases vs2 with
      | nil => cases v1 <;> cases v2 <;> rfl
      | cons v3 vs3 =>
        cases vs3 with
        | nil => cases v1 <;> cases v2 <;> cases v3 <;>
                  first | exact eq_comm | rfl
        | cons v4 rest => cases v1 <;> cases v2 <;> cases v3 <;> rfl

/-- `int_times`: the two dispatches agree on every argument list. -/
theorem fullInterp_int_times_iff (vs : List Value) :
    fullInterp (Ident.mk "int_times") vs ↔ UpstreamHolds "int_times" (toVals vs) := by
  rw [fullInterp_std ng_int_times]
  cases vs with
  | nil => rfl
  | cons v1 vs1 =>
    cases vs1 with
    | nil => cases v1 <;> rfl
    | cons v2 vs2 =>
      cases vs2 with
      | nil => cases v1 <;> cases v2 <;> rfl
      | cons v3 vs3 =>
        cases vs3 with
        | nil => cases v1 <;> cases v2 <;> cases v3 <;>
                  first | exact eq_comm | rfl
        | cons v4 rest => cases v1 <;> cases v2 <;> cases v3 <;> rfl

/-- `int_min`: the two dispatches agree on every argument list. -/
theorem fullInterp_int_min_iff (vs : List Value) :
    fullInterp (Ident.mk "int_min") vs ↔ UpstreamHolds "int_min" (toVals vs) := by
  rw [fullInterp_std ng_int_min]
  cases vs with
  | nil => rfl
  | cons v1 vs1 =>
    cases vs1 with
    | nil => cases v1 <;> rfl
    | cons v2 vs2 =>
      cases vs2 with
      | nil => cases v1 <;> cases v2 <;> rfl
      | cons v3 vs3 =>
        cases vs3 with
        | nil => cases v1 <;> cases v2 <;> cases v3 <;> rfl
        | cons v4 rest => cases v1 <;> cases v2 <;> cases v3 <;> rfl

/-- `int_max`: the two dispatches agree on every argument list. -/
theorem fullInterp_int_max_iff (vs : List Value) :
    fullInterp (Ident.mk "int_max") vs ↔ UpstreamHolds "int_max" (toVals vs) := by
  rw [fullInterp_std ng_int_max]
  cases vs with
  | nil => rfl
  | cons v1 vs1 =>
    cases vs1 with
    | nil => cases v1 <;> rfl
    | cons v2 vs2 =>
      cases vs2 with
      | nil => cases v1 <;> cases v2 <;> rfl
      | cons v3 vs3 =>
        cases vs3 with
        | nil => cases v1 <;> cases v2 <;> cases v3 <;> rfl
        | cons v4 rest => cases v1 <;> cases v2 <;> cases v3 <;> rfl

/-- `int_div`: the two dispatches agree on every argument list. -/
theorem fullInterp_int_div_iff (vs : List Value) :
    fullInterp (Ident.mk "int_div") vs ↔ UpstreamHolds "int_div" (toVals vs) := by
  rw [fullInterp_std ng_int_div]
  cases vs with
  | nil => rfl
  | cons v1 vs1 =>
    cases vs1 with
    | nil => cases v1 <;> rfl
    | cons v2 vs2 =>
      cases vs2 with
      | nil => cases v1 <;> cases v2 <;> rfl
      | cons v3 vs3 =>
        cases vs3 with
        | nil => cases v1 <;> cases v2 <;> cases v3 <;> rfl
        | cons v4 rest => cases v1 <;> cases v2 <;> cases v3 <;> rfl

/-- `int_mod`: the two dispatches agree on every argument list. -/
theorem fullInterp_int_mod_iff (vs : List Value) :
    fullInterp (Ident.mk "int_mod") vs ↔ UpstreamHolds "int_mod" (toVals vs) := by
  rw [fullInterp_std ng_int_mod]
  cases vs with
  | nil => rfl
  | cons v1 vs1 =>
    cases vs1 with
    | nil => cases v1 <;> rfl
    | cons v2 vs2 =>
      cases vs2 with
      | nil => cases v1 <;> cases v2 <;> rfl
      | cons v3 vs3 =>
        cases vs3 with
        | nil => cases v1 <;> cases v2 <;> cases v3 <;> rfl
        | cons v4 rest => cases v1 <;> cases v2 <;> cases v3 <;> rfl

/-- `int_abs`: the two dispatches agree on every argument list. -/
theorem fullInterp_int_abs_iff (vs : List Value) :
    fullInterp (Ident.mk "int_abs") vs ↔ UpstreamHolds "int_abs" (toVals vs) := by
  rw [fullInterp_std ng_int_abs]
  cases vs with
  | nil => rfl
  | cons v1 vs1 =>
    cases vs1 with
    | nil => cases v1 <;> rfl
    | cons v2 vs2 =>
      cases vs2 with
      | nil => cases v1 <;> cases v2 <;> rfl
      | cons v3 rest => cases v1 <;> cases v2 <;> rfl

/-! ## Array extrema

Stated for all-integer arrays (the shape the compiled fragment admits);
see the module docstring for the mixed-array divergence. -/

/-- `array_int_maximum` on an all-integer array: the checker's `maxValue`
    agrees with the reference's `maxList` through the decode. -/
theorem fullInterp_array_int_maximum_iff (vs : List Value)
    (hshape : ∃ m is, vs = [Value.int m, Value.array (intVals is)]) :
    fullInterp (Ident.mk "array_int_maximum") vs ↔
      UpstreamHolds "array_int_maximum" (toVals vs) := by
  obtain ⟨m, is, rfl⟩ := hshape
  rw [fullInterp_std ng_arr_max]
  show maxValue (intVals is) = some m ↔
    (∃ js, IsInts (toVals (intVals is)) js ∧ maxList js = some m)
  rw [maxValue_intVals]
  constructor
  · intro hm
    exact ⟨is, isInts_toVals is, hm⟩
  · rintro ⟨js, his, hm⟩
    have h1 : intVals is = intVals js := isInts_toVals_iff.mp his
    have hjs : js = is := (intVals_inj h1).symm
    rw [hjs] at hm
    exact hm

/-- `array_int_minimum` on an all-integer array: the checker's `minValue`
    agrees with the reference's `minList` through the decode. -/
theorem fullInterp_array_int_minimum_iff (vs : List Value)
    (hshape : ∃ m is, vs = [Value.int m, Value.array (intVals is)]) :
    fullInterp (Ident.mk "array_int_minimum") vs ↔
      UpstreamHolds "array_int_minimum" (toVals vs) := by
  obtain ⟨m, is, rfl⟩ := hshape
  rw [fullInterp_std ng_arr_min]
  show minValue (intVals is) = some m ↔
    (∃ js, IsInts (toVals (intVals is)) js ∧ minList js = some m)
  rw [minValue_intVals]
  constructor
  · intro hm
    exact ⟨is, isInts_toVals is, hm⟩
  · rintro ⟨js, his, hm⟩
    have h1 : intVals is = intVals js := isInts_toVals_iff.mp his
    have hjs : js = is := (intVals_inj h1).symm
    rw [hjs] at hm
    exact hm

/-! ## Linear -/

/-- `int_lin_eq` on all-integer arrays: the checker's `dotProduct` agrees
    with the reference's `dot` through the decode. -/
theorem fullInterp_int_lin_eq_iff (vs : List Value)
    (hshape : ∃ is js b, vs = [Value.array (intVals is),
                                Value.array (intVals js), Value.int b]) :
    fullInterp (Ident.mk "int_lin_eq") vs ↔
      UpstreamHolds "int_lin_eq" (toVals vs) := by
  obtain ⟨is, js, b, rfl⟩ := hshape
  rw [fullInterp_std ng_lin_eq]
  show dotProduct (intVals is) (intVals js) = some b ↔
    (∃ is' js', IsInts (toVals (intVals is)) is' ∧
                IsInts (toVals (intVals js)) js' ∧ dot is' js' = some b)
  rw [dotProduct_intVals]
  constructor
  · intro hm
    exact ⟨is, js, isInts_toVals is, isInts_toVals js, hm⟩
  · rintro ⟨is', js', his, hjs', hm⟩
    have h1 : intVals is = intVals is' := isInts_toVals_iff.mp his
    have h2 : intVals js = intVals js' := isInts_toVals_iff.mp hjs'
    have hi : is' = is := (intVals_inj h1).symm
    have hj : js' = js := (intVals_inj h2).symm
    rw [hi, hj] at hm
    exact hm

/-- `int_lin_le` on all-integer arrays. -/
theorem fullInterp_int_lin_le_iff (vs : List Value)
    (hshape : ∃ is js b, vs = [Value.array (intVals is),
                                Value.array (intVals js), Value.int b]) :
    fullInterp (Ident.mk "int_lin_le") vs ↔
      UpstreamHolds "int_lin_le" (toVals vs) := by
  obtain ⟨is, js, b, rfl⟩ := hshape
  rw [fullInterp_std ng_lin_le]
  show dotLe (intVals is) (intVals js) b = true ↔
    (∃ is' js', IsInts (toVals (intVals is)) is' ∧
                IsInts (toVals (intVals js)) js' ∧
                (∃ d, dot is' js' = some d ∧ d ≤ b))
  rw [dotLe_true_iff]
  constructor
  · rintro ⟨d, hm, hd⟩
    exact ⟨is, js, isInts_toVals is, isInts_toVals js, d, hm, hd⟩
  · rintro ⟨is', js', his, hjs', d, hm, hd⟩
    have h1 : intVals is = intVals is' := isInts_toVals_iff.mp his
    have h2 : intVals js = intVals js' := isInts_toVals_iff.mp hjs'
    have hi : is' = is := (intVals_inj h1).symm
    have hj : js' = js := (intVals_inj h2).symm
    rw [hi, hj] at hm
    exact ⟨d, hm, hd⟩

/-- `int_lin_ne` on all-integer arrays. -/
theorem fullInterp_int_lin_ne_iff (vs : List Value)
    (hshape : ∃ is js b, vs = [Value.array (intVals is),
                                Value.array (intVals js), Value.int b]) :
    fullInterp (Ident.mk "int_lin_ne") vs ↔
      UpstreamHolds "int_lin_ne" (toVals vs) := by
  obtain ⟨is, js, b, rfl⟩ := hshape
  rw [fullInterp_std ng_lin_ne]
  show dotNe (intVals is) (intVals js) b = true ↔
    (∃ is' js', IsInts (toVals (intVals is)) is' ∧
                IsInts (toVals (intVals js)) js' ∧
                (∃ d, dot is' js' = some d ∧ d ≠ b))
  rw [dotNe_true_iff]
  constructor
  · rintro ⟨d, hm, hd⟩
    exact ⟨is, js, isInts_toVals is, isInts_toVals js, d, hm, hd⟩
  · rintro ⟨is', js', his, hjs', d, hm, hd⟩
    have h1 : intVals is = intVals is' := isInts_toVals_iff.mp his
    have h2 : intVals js = intVals js' := isInts_toVals_iff.mp hjs'
    have hi : is' = is := (intVals_inj h1).symm
    have hj : js' = js := (intVals_inj h2).symm
    rw [hi, hj] at hm
    exact ⟨d, hm, hd⟩

end LeanFzn.Specification.UpstreamLink
