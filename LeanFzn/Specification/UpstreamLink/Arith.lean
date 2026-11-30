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
extrema (`array_int_maximum`, `array_int_minimum`) need no restriction:
both dispatches are `False` on every mis-shapen argument list, so the
equivalences hold unconditionally.

The extrema are unconditional because `maxValue`/`minValue` are
fail-closed (the repair of 30 November 2026): they answer `none` when any
element is not an integer, matching their docstrings and the reference
decode (`IsInts`), so `maxValue_some_iff`/`minValue_some_iff` identify
the checker's reading with the reference's on every list.  (Before the
repair they answered through a non-integer tail, and these theorems had
to carry an all-integer-array premise.)

The linear families (`int_lin_eq`, `int_lin_le`, `int_lin_ne`) keep an
all-integer-array premise (`∃ is js, ...`): `dotProduct` already fails
closed on mixed and mismatched arrays, so the premise is a statement
choice (it makes the decode explicit), not a behavioural restriction; an
unconditional statement is expected to hold too but needs a two-list
decode bridge and is not needed by the model-level theorems.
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
                | none => none) = some ((j :: js).foldl max i)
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
                | none => none) = some ((j :: js).foldl min i)
          rw [ih]
          show some (min i (js.foldl min j)) = some ((j :: js).foldl min i)
          rw [foldl_min_left]
          rfl

/-- A successful `maxValue` reading forces every element to be an integer:
    the fail-closed content of the repair. -/
private theorem maxValue_some_intVals : ∀ (vs : List Value) (m : Int),
    maxValue vs = some m → ∃ is, vs = intVals is := by
  intro vs
  induction vs with
  | nil =>
      intro m h
      simp only [maxValue] at h
      simp at h
  | cons v vs ih =>
      intro m h
      cases v with
      | int x =>
          cases vs with
          | nil => exact ⟨[x], rfl⟩
          | cons y ys =>
              cases hrest : maxValue (y :: ys) with
              | some n =>
                  obtain ⟨is, hvs⟩ := ih n hrest
                  rw [hvs]
                  exact ⟨x :: is, rfl⟩
              | none =>
                  simp only [maxValue, hrest] at h
                  simp at h
      | bool b =>
          simp only [maxValue] at h
          simp at h
      | setOfInt s =>
          simp only [maxValue] at h
          simp at h
      | array xs =>
          simp only [maxValue] at h
          simp at h

/-- The fail-closed maximum reading: `maxValue vs = some m` exactly when
    `vs` is an integer encoding whose `maxList` is `some m`.  The forward
    direction is the repair's content; the reverse is the all-integer
    bridge `maxValue_intVals`. -/
theorem maxValue_some_iff {vs : List Value} {m : Int} :
    maxValue vs = some m ↔ ∃ is, vs = intVals is ∧ maxList is = some m := by
  constructor
  · intro h
    obtain ⟨is, hvs⟩ := maxValue_some_intVals vs m h
    subst hvs
    exact ⟨is, rfl, by rwa [maxValue_intVals] at h⟩
  · rintro ⟨is, hvs, hm⟩
    subst hvs
    rwa [maxValue_intVals]

/-- A successful `minValue` reading forces every element to be an integer:
    the fail-closed content of the repair (the `minValue` twin). -/
private theorem minValue_some_intVals : ∀ (vs : List Value) (m : Int),
    minValue vs = some m → ∃ is, vs = intVals is := by
  intro vs
  induction vs with
  | nil =>
      intro m h
      simp only [minValue] at h
      simp at h
  | cons v vs ih =>
      intro m h
      cases v with
      | int x =>
          cases vs with
          | nil => exact ⟨[x], rfl⟩
          | cons y ys =>
              cases hrest : minValue (y :: ys) with
              | some n =>
                  obtain ⟨is, hvs⟩ := ih n hrest
                  rw [hvs]
                  exact ⟨x :: is, rfl⟩
              | none =>
                  simp only [minValue, hrest] at h
                  simp at h
      | bool b =>
          simp only [minValue] at h
          simp at h
      | setOfInt s =>
          simp only [minValue] at h
          simp at h
      | array xs =>
          simp only [minValue] at h
          simp at h

/-- The fail-closed minimum reading, the `minValue` twin of
    `maxValue_some_iff`. -/
theorem minValue_some_iff {vs : List Value} {m : Int} :
    minValue vs = some m ↔ ∃ is, vs = intVals is ∧ minList is = some m := by
  constructor
  · intro h
    obtain ⟨is, hvs⟩ := minValue_some_intVals vs m h
    subst hvs
    exact ⟨is, rfl, by rwa [minValue_intVals] at h⟩
  · rintro ⟨is, hvs, hm⟩
    subst hvs
    rwa [minValue_intVals]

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

Unconditional: since the fail-closed `maxValue`/`minValue` repair the
two readings agree on every list, including mixed ones (both answer
`none` / false there). -/

/-- The checker's maximum reading is the reference's on every value list. -/
private theorem maxValue_holds_iff (m : Int) (xs : List Value) :
    maxValue xs = some m ↔
      ∃ js, IsInts (toVals xs) js ∧ maxList js = some m := by
  rw [maxValue_some_iff]
  constructor
  · rintro ⟨is, rfl, hm⟩
    exact ⟨is, isInts_toVals is, hm⟩
  · rintro ⟨js, his, hm⟩
    exact ⟨js, isInts_toVals_iff.mp his, hm⟩

/-- The checker's minimum reading is the reference's on every value list. -/
private theorem minValue_holds_iff (m : Int) (xs : List Value) :
    minValue xs = some m ↔
      ∃ js, IsInts (toVals xs) js ∧ minList js = some m := by
  rw [minValue_some_iff]
  constructor
  · rintro ⟨is, rfl, hm⟩
    exact ⟨is, isInts_toVals is, hm⟩
  · rintro ⟨js, his, hm⟩
    exact ⟨js, isInts_toVals_iff.mp his, hm⟩

/-- `array_int_maximum` on every argument list: the checker's `maxValue`
    agrees with the reference's `maxList` through the decode. -/
theorem fullInterp_array_int_maximum_iff (vs : List Value) :
    fullInterp (Ident.mk "array_int_maximum") vs ↔
      UpstreamHolds "array_int_maximum" (toVals vs) := by
  rw [fullInterp_std ng_arr_max]
  cases vs with
  | nil => rfl
  | cons v1 vs1 =>
    cases vs1 with
    | nil => cases v1 <;> rfl
    | cons v2 vs2 =>
      cases vs2 with
      | nil =>
        cases v1 with
        | int m =>
          cases v2 with
          | array xs => exact maxValue_holds_iff m xs
          | int _ => rfl
          | bool _ => rfl
          | setOfInt _ => rfl
        | bool _ => rfl
        | setOfInt _ => rfl
        | array _ => rfl
      | cons v3 rest => cases v1 <;> cases v2 <;> rfl

/-- `array_int_minimum` on every argument list: the checker's `minValue`
    agrees with the reference's `minList` through the decode. -/
theorem fullInterp_array_int_minimum_iff (vs : List Value) :
    fullInterp (Ident.mk "array_int_minimum") vs ↔
      UpstreamHolds "array_int_minimum" (toVals vs) := by
  rw [fullInterp_std ng_arr_min]
  cases vs with
  | nil => rfl
  | cons v1 vs1 =>
    cases vs1 with
    | nil => cases v1 <;> rfl
    | cons v2 vs2 =>
      cases vs2 with
      | nil =>
        cases v1 with
        | int m =>
          cases v2 with
          | array xs => exact minValue_holds_iff m xs
          | int _ => rfl
          | bool _ => rfl
          | setOfInt _ => rfl
        | bool _ => rfl
        | setOfInt _ => rfl
        | array _ => rfl
      | cons v3 rest => cases v1 <;> cases v2 <;> rfl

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
