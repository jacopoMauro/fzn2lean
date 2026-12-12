/-
# Boolean (W4.2): Boolean, clause and reified equivalences

Purpose: the second family block of W4: the Boolean scalars (`bool_eq`,
  `bool_not`, `bool_and`, `bool_or`, `bool_xor`, `bool2int`), the clause
  family (`bool_clause`, `bool_clause_reif`), `array_bool_and` and the
  reified comparisons and linear families (`int_eq_reif`, `int_ne_reif`,
  `int_le_reif`, `int_lt_reif`, `int_lin_eq_reif`, `int_lin_le_reif`,
  `int_lin_ne_reif`), each as
  `fullInterp n vs ↔ UpstreamHolds n (toVals vs)`.
Imports: `LeanFzn.Semantics.Globals` (for `fullInterp` and the helper
  twins), the reference library, and the `Pair` bridge.  The boundary rule
  allows exactly these.
DAG: Upstream.Upstream -> Pair -> this module -> (W4.3 Collections.lean and
  the later equivalence modules).

## Shape restrictions

The Boolean scalars, the reified comparisons (`int_eq_reif`, `int_ne_reif`,
`int_le_reif`, `int_lt_reif`) and the Boolean array families
(`array_bool_and`, `bool_clause`, `bool_clause_reif`) hold unconditionally:
both dispatches are `False` on every mis-shapen argument list, and both
reject a non-Boolean element of a Boolean array.

The reified linear families are stated for **all-integer arrays**.  A length
mismatch is rejected by both readings, so no length premise is needed.
-/
import LeanFzn.Semantics.Globals
import LeanFzn.Specification.Upstream.Upstream
import LeanFzn.Specification.UpstreamLink.Pair
import LeanFzn.Specification.UpstreamLink.Arith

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

private theorem ng_bool_eq : ("bool_eq" : String) ∉ globalsNames := by decide
private theorem ng_bool_not : ("bool_not" : String) ∉ globalsNames := by decide
private theorem ng_bool_and : ("bool_and" : String) ∉ globalsNames := by decide
private theorem ng_bool_or : ("bool_or" : String) ∉ globalsNames := by decide
private theorem ng_bool_xor : ("bool_xor" : String) ∉ globalsNames := by decide
private theorem ng_bool2int : ("bool2int" : String) ∉ globalsNames := by decide
private theorem ng_bool_clause : ("bool_clause" : String) ∉ globalsNames := by
  decide
private theorem ng_bool_clause_reif : ("bool_clause_reif" : String) ∉ globalsNames := by
  decide
private theorem ng_arr_bool_and : ("array_bool_and" : String) ∉ globalsNames := by
  decide
private theorem ng_int_eq_reif : ("int_eq_reif" : String) ∉ globalsNames := by
  decide
private theorem ng_int_ne_reif : ("int_ne_reif" : String) ∉ globalsNames := by
  decide
private theorem ng_int_le_reif : ("int_le_reif" : String) ∉ globalsNames := by
  decide
private theorem ng_int_lt_reif : ("int_lt_reif" : String) ∉ globalsNames := by
  decide
private theorem ng_lin_eq_reif : ("int_lin_eq_reif" : String) ∉ globalsNames := by
  decide
private theorem ng_lin_le_reif : ("int_lin_le_reif" : String) ∉ globalsNames := by
  decide
private theorem ng_lin_ne_reif : ("int_lin_ne_reif" : String) ∉ globalsNames := by
  decide

/-! ## Helper bridges

The checker folds the Boolean encodings with `Value.eqB`; the reference
decodes first.  On Boolean encodings the two folds compute the same answers.
`ReifiesB`/`Reifies` are the reference's reification forms; the declared
reading states them as the two implications of a Boolean result. -/

/-- `Value.eqB` on Boolean literals, by kernel evaluation (the mutual
    definition does not reduce definitionally on literals). -/
private theorem eqB_bool_true_true : (Value.bool true).eqB (.bool true) = true := by
  decide
private theorem eqB_bool_false_false : (Value.bool false).eqB (.bool false) = true := by
  decide
private theorem eqB_bool_false_true : (Value.bool false).eqB (.bool true) = false := by
  decide
private theorem eqB_bool_true_false : (Value.bool true).eqB (.bool false) = false := by
  decide

/-- The Boolean encoding's `all`-fold is the Booleans' own conjunction. -/
private theorem boolVals_all (bs : List Bool) :
    (boolVals bs).all (fun v => v.eqB (.bool true)) = bs.all id := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      cases b with
      | false => rw [boolVals, List.all_cons, eqB_bool_false_true, ih]; rfl
      | true => rw [boolVals, List.all_cons, eqB_bool_true_true, ih]; rfl

/-- The Boolean encoding's `any`-fold with `true` is the Booleans' own
    disjunction. -/
private theorem boolVals_any_true (bs : List Bool) :
    (boolVals bs).any (fun v => v.eqB (.bool true)) = bs.any id := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      cases b with
      | false => rw [boolVals, List.any_cons, eqB_bool_false_true, ih]; rfl
      | true => rw [boolVals, List.any_cons, eqB_bool_true_true, ih]; rfl

/-- The Boolean encoding's `any`-fold with `false` finds a `false` element. -/
private theorem boolVals_any_false (bs : List Bool) :
    (boolVals bs).any (fun v => v.eqB (.bool false)) = bs.any (!·) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      cases b with
      | false => rw [boolVals, List.any_cons, eqB_bool_false_false, ih]; rfl
      | true =>
        rw [boolVals, List.any_cons, eqB_bool_true_false, ih, List.any_cons, Bool.not_true]

/-- `any` with Boolean negation finds a `false` element. -/
private theorem any_not_true (ys : List Bool) :
    ys.any (!·) = true ↔ ∃ y, y ∈ ys ∧ y = false := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨y, hy, h⟩
    cases y with
    | true => simp at h
    | false => exact ⟨false, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨false, hy, rfl⟩

/-- A Boolean result and the two implications of a decidable proposition are
    the reference's `Reifies`. -/
private theorem reifies_iff (P : Prop) [Decidable P] (b : Bool) :
    ((b = true ∧ P) ∨ (b = false ∧ ¬ P)) ↔ b = decide P := by
  cases b <;> by_cases h : P <;> simp [h]

/-- The same reification with the negated branch spelled as a different
    proposition (`>` for `¬ ≤`, `≥` for `¬ <`, `=` for `¬ ≠`). -/
private theorem reifies_alt_iff (P Q : Prop) [Decidable P] (b : Bool)
    (hQ : Q ↔ ¬ P) :
    ((b = true ∧ P) ∨ (b = false ∧ Q)) ↔ b = decide P := by
  rw [hQ]
  exact reifies_iff P b

/-- The negated branch of `int_ne_reif`: `a = b` is the negation of
    `a ≠ b`. -/
private theorem eq_iff_not_ne (a b : Int) : (a = b) ↔ ¬ (a ≠ b) := by
  by_cases h : a = b <;> simp [h]

/-! ## Boolean scalars

Both dispatches are `False` on every mis-shapen argument list and the same
proposition on the matching shape, so each equivalence is a case split over
the argument shapes (the values must be cased so `toVal` reduces). -/

/-- `bool_eq`: the two dispatches agree on every argument list. -/
theorem fullInterp_bool_eq_iff (vs : List Value) :
    fullInterp (Ident.mk "bool_eq") vs ↔ UpstreamHolds "bool_eq" (toVals vs) := by
  rw [fullInterp_std ng_bool_eq]
  cases vs with
  | nil => rfl
  | cons v1 vs1 =>
    cases vs1 with
    | nil => cases v1 <;> rfl
    | cons v2 vs2 =>
      cases vs2 with
      | nil => cases v1 <;> cases v2 <;> rfl
      | cons v3 rest => cases v1 <;> cases v2 <;> rfl

/-- `bool_not`: the two dispatches agree on every argument list. -/
theorem fullInterp_bool_not_iff (vs : List Value) :
    fullInterp (Ident.mk "bool_not") vs ↔
      UpstreamHolds "bool_not" (toVals vs) := by
  rw [fullInterp_std ng_bool_not]
  cases vs with
  | nil => rfl
  | cons v1 vs1 =>
    cases vs1 with
    | nil => cases v1 <;> rfl
    | cons v2 vs2 =>
      cases vs2 with
      | nil => cases v1 <;> cases v2 <;> rfl
      | cons v3 rest => cases v1 <;> cases v2 <;> rfl

/-- `bool_and`: the two dispatches agree on every argument list. -/
theorem fullInterp_bool_and_iff (vs : List Value) :
    fullInterp (Ident.mk "bool_and") vs ↔
      UpstreamHolds "bool_and" (toVals vs) := by
  rw [fullInterp_std ng_bool_and]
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

/-- `bool_or`: the two dispatches agree on every argument list. -/
theorem fullInterp_bool_or_iff (vs : List Value) :
    fullInterp (Ident.mk "bool_or") vs ↔
      UpstreamHolds "bool_or" (toVals vs) := by
  rw [fullInterp_std ng_bool_or]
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

/-- `bool_xor`: the two dispatches agree on every argument list. -/
theorem fullInterp_bool_xor_iff (vs : List Value) :
    fullInterp (Ident.mk "bool_xor") vs ↔
      UpstreamHolds "bool_xor" (toVals vs) := by
  rw [fullInterp_std ng_bool_xor]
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

/-- `bool2int`: the two dispatches agree on every argument list. -/
theorem fullInterp_bool2int_iff (vs : List Value) :
    fullInterp (Ident.mk "bool2int") vs ↔
      UpstreamHolds "bool2int" (toVals vs) := by
  rw [fullInterp_std ng_bool2int]
  cases vs with
  | nil => rfl
  | cons v1 vs1 =>
    cases vs1 with
    | nil => cases v1 <;> rfl
    | cons v2 vs2 =>
      cases vs2 with
      | nil => cases v1 <;> cases v2 <;> rfl
      | cons v3 rest => cases v1 <;> cases v2 <;> rfl

/-! ## Reified comparisons

The checker states `r = true ∧ P` or `r = false ∧ ¬P`; the reference
reifies the relation first (`ReifiesB`).  The two forms agree by cases on
the Boolean result. -/

/-- `int_eq_reif`: the two dispatches agree on every argument list. -/
theorem fullInterp_int_eq_reif_iff (vs : List Value) :
    fullInterp (Ident.mk "int_eq_reif") vs ↔
      UpstreamHolds "int_eq_reif" (toVals vs) := by
  rw [fullInterp_std ng_int_eq_reif]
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
        | nil =>
          cases v1 <;> cases v2 <;> cases v3 <;>
            first | exact reifies_iff _ _ | rfl
        | cons v4 rest => cases v1 <;> cases v2 <;> cases v3 <;> rfl

/-- `int_ne_reif`: the two dispatches agree on every argument list. -/
theorem fullInterp_int_ne_reif_iff (vs : List Value) :
    fullInterp (Ident.mk "int_ne_reif") vs ↔
      UpstreamHolds "int_ne_reif" (toVals vs) := by
  rw [fullInterp_std ng_int_ne_reif]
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
        | nil =>
          cases v1 <;> cases v2 <;> cases v3 <;>
            first | exact reifies_alt_iff _ _ _ (eq_iff_not_ne _ _) | rfl
        | cons v4 rest => cases v1 <;> cases v2 <;> cases v3 <;> rfl

/-- `int_le_reif`: the two dispatches agree on every argument list. -/
theorem fullInterp_int_le_reif_iff (vs : List Value) :
    fullInterp (Ident.mk "int_le_reif") vs ↔
      UpstreamHolds "int_le_reif" (toVals vs) := by
  rw [fullInterp_std ng_int_le_reif]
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
        | nil =>
          cases v1 <;> cases v2 <;> cases v3 <;>
            first | exact reifies_alt_iff _ _ _ (Int.not_le.symm) | rfl
        | cons v4 rest => cases v1 <;> cases v2 <;> cases v3 <;> rfl

/-- `int_lt_reif`: the two dispatches agree on every argument list. -/
theorem fullInterp_int_lt_reif_iff (vs : List Value) :
    fullInterp (Ident.mk "int_lt_reif") vs ↔
      UpstreamHolds "int_lt_reif" (toVals vs) := by
  rw [fullInterp_std ng_int_lt_reif]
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
        | nil =>
          cases v1 <;> cases v2 <;> cases v3 <;>
            first | exact reifies_alt_iff _ _ _ (Int.not_lt.symm) | rfl
        | cons v4 rest => cases v1 <;> cases v2 <;> cases v3 <;> rfl

/-! ## The clause family and `array_bool_and`

The checker first requires every element to be a Boolean
(`valuesAllBoolB`) and the reference decodes each array with `IsBools`;
both reject any other element, so the equivalences hold unconditionally. -/

/-- The checker's all-Boolean test holds exactly on a Boolean encoding. -/
private theorem valuesAllBoolB_iff_boolVals (vs : List Value) :
    valuesAllBoolB vs = true ↔ ∃ bs, vs = boolVals bs := by
  rw [valuesAllBoolB_iff_forall]
  induction vs with
  | nil => exact ⟨fun _ => ⟨[], rfl⟩, fun _ _ h => absurd h (by simp)⟩
  | cons v vs ih =>
      rw [List.forall_mem_cons, ih]
      constructor
      · rintro ⟨⟨b, hb⟩, bs, hbs⟩
        exact ⟨b :: bs, by rw [hb, hbs]; rfl⟩
      · rintro ⟨bs, h⟩
        cases bs with
        | nil => simp [boolVals] at h
        | cons c cs =>
            simp only [boolVals, List.cons.injEq] at h
            exact ⟨⟨c, h.1⟩, cs, h.2⟩

/-- The reference decode of a converted list pins it to a Boolean
    encoding. -/
private theorem valuesAllBoolB_of_isBools {vs : List Value} {bs : List Bool}
    (h : IsBools (toVals vs) bs) : valuesAllBoolB vs = true :=
  (valuesAllBoolB_iff_boolVals vs).mpr ⟨bs, isBools_toVals_iff.mp h⟩

/-- `array_bool_and` on its matching shape. -/
private theorem arrayBoolAnd_shape (xs : List Value) (r : Bool) :
    (valuesAllBoolB xs = true ∧ r = xs.all (fun v => v.eqB (.bool true))) ↔
      ∃ bs, IsBools (toVals xs) bs ∧ ArrayBoolAnd bs r := by
  constructor
  · rintro ⟨hall, h⟩
    obtain ⟨bs, rfl⟩ := (valuesAllBoolB_iff_boolVals xs).mp hall
    rw [boolVals_all] at h
    exact ⟨bs, isBools_toVals bs, h⟩
  · rintro ⟨bs, hbs, h⟩
    refine ⟨valuesAllBoolB_of_isBools hbs, ?_⟩
    obtain rfl := isBools_toVals_iff.mp hbs
    rw [boolVals_all]
    exact h

/-- The checker's clause on two Boolean encodings is the reference's
    disjunction of the positive and negated literals. -/
private theorem boolVals_clause_iff (xs ys : List Bool) :
    (((boolVals xs).any (fun v => v.eqB (.bool true))) ||
      ((boolVals ys).any (fun v => v.eqB (.bool false)))) = true ↔
    BoolClause xs ys := by
  rw [boolVals_any_true, boolVals_any_false, Bool.or_eq_true_iff]
  unfold BoolClause
  exact or_congr List.any_eq_true (any_not_true ys)

/-- `bool_clause` on its matching shape. -/
private theorem boolClause_shape (xs ys : List Value) :
    ((valuesAllBoolB xs && valuesAllBoolB ys) = true ∧
      ((xs.any (fun v => v.eqB (.bool true))) ||
        (ys.any (fun v => v.eqB (.bool false)))) = true) ↔
      ∃ as_ bs_, IsBools (toVals xs) as_ ∧ IsBools (toVals ys) bs_ ∧
        BoolClause as_ bs_ := by
  constructor
  · rintro ⟨hall, h⟩
    obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp hall
    obtain ⟨as_, rfl⟩ := (valuesAllBoolB_iff_boolVals xs).mp hx
    obtain ⟨bs_, rfl⟩ := (valuesAllBoolB_iff_boolVals ys).mp hy
    exact ⟨as_, bs_, isBools_toVals as_, isBools_toVals bs_,
      (boolVals_clause_iff as_ bs_).mp h⟩
  · rintro ⟨as_, bs_, has, hbs, h⟩
    refine ⟨Bool.and_eq_true_iff.mpr
      ⟨valuesAllBoolB_of_isBools has, valuesAllBoolB_of_isBools hbs⟩, ?_⟩
    obtain rfl := isBools_toVals_iff.mp has
    obtain rfl := isBools_toVals_iff.mp hbs
    exact (boolVals_clause_iff as_ bs_).mpr h

/-- `bool_clause_reif` on its matching shape. -/
private theorem boolClauseReif_shape (xs ys : List Value) (r : Bool) :
    ((valuesAllBoolB xs && valuesAllBoolB ys) = true ∧
      ((r = true ∧ ((xs.any (fun v => v.eqB (.bool true))) ||
          (ys.any (fun v => v.eqB (.bool false))))) ∨
        (r = false ∧ ¬((xs.any (fun v => v.eqB (.bool true))) ||
          (ys.any (fun v => v.eqB (.bool false))))))) ↔
      ∃ as_ bs_, IsBools (toVals xs) as_ ∧ IsBools (toVals ys) bs_ ∧
        BoolClauseReif as_ bs_ r := by
  constructor
  · rintro ⟨hall, h⟩
    obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp hall
    obtain ⟨as_, rfl⟩ := (valuesAllBoolB_iff_boolVals xs).mp hx
    obtain ⟨bs_, rfl⟩ := (valuesAllBoolB_iff_boolVals ys).mp hy
    refine ⟨as_, bs_, isBools_toVals as_, isBools_toVals bs_, ?_⟩
    rw [boolVals_clause_iff] at h
    exact h
  · rintro ⟨as_, bs_, has, hbs, h⟩
    refine ⟨Bool.and_eq_true_iff.mpr
      ⟨valuesAllBoolB_of_isBools has, valuesAllBoolB_of_isBools hbs⟩, ?_⟩
    obtain rfl := isBools_toVals_iff.mp has
    obtain rfl := isBools_toVals_iff.mp hbs
    rw [boolVals_clause_iff]
    exact h

/-- `array_bool_and`: the two dispatches agree on every argument list. -/
theorem fullInterp_array_bool_and_iff (vs : List Value) :
    fullInterp (Ident.mk "array_bool_and") vs ↔
      UpstreamHolds "array_bool_and" (toVals vs) := by
  rw [fullInterp_std ng_arr_bool_and]
  cases vs with
  | nil => rfl
  | cons v1 vs1 =>
    cases vs1 with
    | nil => cases v1 <;> rfl
    | cons v2 vs2 =>
      cases vs2 with
      | nil =>
        cases v1 <;> cases v2 <;>
          first | exact arrayBoolAnd_shape _ _ | rfl
      | cons v3 rest => cases v1 <;> cases v2 <;> rfl

/-- `bool_clause`: the two dispatches agree on every argument list. -/
theorem fullInterp_bool_clause_iff (vs : List Value) :
    fullInterp (Ident.mk "bool_clause") vs ↔
      UpstreamHolds "bool_clause" (toVals vs) := by
  rw [fullInterp_std ng_bool_clause]
  cases vs with
  | nil => rfl
  | cons v1 vs1 =>
    cases vs1 with
    | nil => cases v1 <;> rfl
    | cons v2 vs2 =>
      cases vs2 with
      | nil =>
        cases v1 <;> cases v2 <;>
          first | exact boolClause_shape _ _ | rfl
      | cons v3 rest => cases v1 <;> cases v2 <;> rfl

/-- `bool_clause_reif`: the two dispatches agree on every argument
    list. -/
theorem fullInterp_bool_clause_reif_iff (vs : List Value) :
    fullInterp (Ident.mk "bool_clause_reif") vs ↔
      UpstreamHolds "bool_clause_reif" (toVals vs) := by
  rw [fullInterp_std ng_bool_clause_reif]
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
        | nil =>
          cases v1 <;> cases v2 <;> cases v3 <;>
            first | exact boolClauseReif_shape _ _ _ | rfl
        | cons v4 rest => cases v1 <;> cases v2 <;> cases v3 <;> rfl

/-! ## Reified linear families

Stated for all-integer arrays of equal length: `dotProduct` is `none` on a
length mismatch and the declared reading is then `False` including the
`r = false` branch, while the reference reifies the false relation (see the
module docstring). -/

/-- The reified linear families share their shape: integer coefficient and
    variable arrays with a common length, an integer bound and a Boolean
    result.  `dotProduct` is `some` on it, which is what the declared
    reading needs. -/
private theorem dotProduct_intVals_some {is js : List Int}
    (h : is.length = js.length) :
    ∃ d, dotProduct (intVals is) (intVals js) = some d :=
  ⟨dotSum is js, by rw [dotProduct_intVals, dot_eq_dotSum h]⟩

/-- On an equal-length pair the reference's `IntLinEq` is the checker's
    decoded comparison. -/
private theorem intLinEq_iff {as_ xs : List Int} {d y : Int}
    (hd : dot as_ xs = some d) : IntLinEq as_ xs y ↔ d = y := by
  rw [IntLinEq, hd, Option.some.injEq]

/-- On an equal-length pair the reference's `IntLinLe` is the checker's
    decoded comparison. -/
private theorem intLinLe_iff {as_ xs : List Int} {d y : Int}
    (hd : dot as_ xs = some d) : IntLinLe as_ xs y ↔ d ≤ y := by
  rw [IntLinLe]
  constructor
  · rintro ⟨d', hd', hle⟩
    rw [hd] at hd'
    injection hd' with h
    rw [← h] at hle
    exact hle
  · intro h; exact ⟨d, hd, h⟩

/-- The reference sum is undefined on a length mismatch. -/
private theorem dot_eq_none_of_length_ne {as_ xs : List Int}
    (h : as_.length ≠ xs.length) : dot as_ xs = none := by
  induction as_ generalizing xs with
  | nil =>
      cases xs with
      | nil => exact absurd rfl h
      | cons _ _ => rfl
  | cons a as_ ih =>
      cases xs with
      | nil => rfl
      | cons x xs =>
          have h' : as_.length ≠ xs.length := fun e => h (by simp [e])
          show (match dot as_ xs with
                | some r => some (a * x + r)
                | none => none) = none
          rw [ih h']

/-- On an equal-length pair the reference's `IntLinNe` is the checker's
    decoded comparison. -/
private theorem intLinNe_iff {as_ xs : List Int} {d y : Int}
    (hd : dot as_ xs = some d) : IntLinNe as_ xs y ↔ d ≠ y := by
  rw [IntLinNe]
  constructor
  · rintro ⟨d', hd', hne⟩
    rw [hd] at hd'
    injection hd' with h
    rw [← h] at hne
    exact hne
  · intro h; exact ⟨d, hd, h⟩

/-- `int_lin_eq_reif` on all-integer arrays: the checker's
    `dotProduct` and the reference's `dot` agree, and both reify the same
    equation. -/
theorem fullInterp_int_lin_eq_reif_iff (vs : List Value)
    (hshape : ∃ is js b r, vs = [Value.array (intVals is),
                                 Value.array (intVals js), Value.int b,
                                 Value.bool r]) :
    fullInterp (Ident.mk "int_lin_eq_reif") vs ↔
      UpstreamHolds "int_lin_eq_reif" (toVals vs) := by
  obtain ⟨is, js, b, r, rfl⟩ := hshape
  rw [fullInterp_std ng_lin_eq_reif]
  by_cases hlen : is.length = js.length
  case neg =>
    -- Both readings reject a length mismatch, whatever `r` is.
    have hnone : dotProduct (intVals is) (intVals js) = none := by
      rw [dotProduct_intVals]; exact dot_eq_none_of_length_ne hlen
    constructor
    · intro h
      change (match dotProduct (intVals is) (intVals js) with
        | some d => _
        | none => False) at h
      rw [hnone] at h
      exact h.elim
    · rintro ⟨as_, xs_, has, hxs, h, -⟩
      rw [IsInts.uniq has (isInts_toVals is),
        IsInts.uniq hxs (isInts_toVals js)] at h
      exact absurd h hlen
  obtain ⟨d, hd⟩ := dotProduct_intVals_some hlen
  rw [dotProduct_intVals] at hd
  show (match dotProduct (intVals is) (intVals js) with
        | some d => (r = true ∧ d = b) ∨ (r = false ∧ d ≠ b)
        | none => False) ↔
    ∃ as_ xs_, IsInts (toVals (intVals is)) as_ ∧
      IsInts (toVals (intVals js)) xs_ ∧ IntLinEqReif as_ xs_ b r
  rw [dotProduct_intVals, hd]
  constructor
  · rintro (⟨hr, h⟩ | ⟨hr, h⟩)
    · refine ⟨is, js, isInts_toVals is, isInts_toVals js, ?_⟩
      rw [IntLinEqReif, Reifies]
      refine ⟨hlen, ?_⟩
      exact Or.inl ⟨hr, (intLinEq_iff hd).mpr h⟩
    · refine ⟨is, js, isInts_toVals is, isInts_toVals js, ?_⟩
      rw [IntLinEqReif, Reifies]
      refine ⟨hlen, ?_⟩
      exact Or.inr ⟨hr, fun h' => h ((intLinEq_iff hd).mp h')⟩
  · rintro ⟨as_, xs_, has, hxs, h⟩
    rw [IsInts.uniq has (isInts_toVals is),
      IsInts.uniq hxs (isInts_toVals js)] at h
    rw [IntLinEqReif, Reifies] at h
    replace h := h.2
    rcases h with ⟨hr, h⟩ | ⟨hr, h⟩
    · exact Or.inl ⟨hr, (intLinEq_iff hd).mp h⟩
    · exact Or.inr ⟨hr, fun hdb => h ((intLinEq_iff hd).mpr hdb)⟩

/-- `int_lin_le_reif` on all-integer arrays: the same
    `dotProduct`/`dot` agreement with the inequality reified. -/
theorem fullInterp_int_lin_le_reif_iff (vs : List Value)
    (hshape : ∃ is js b r, vs = [Value.array (intVals is),
                                 Value.array (intVals js), Value.int b,
                                 Value.bool r]) :
    fullInterp (Ident.mk "int_lin_le_reif") vs ↔
      UpstreamHolds "int_lin_le_reif" (toVals vs) := by
  obtain ⟨is, js, b, r, rfl⟩ := hshape
  rw [fullInterp_std ng_lin_le_reif]
  by_cases hlen : is.length = js.length
  case neg =>
    -- Both readings reject a length mismatch, whatever `r` is.
    have hnone : dotProduct (intVals is) (intVals js) = none := by
      rw [dotProduct_intVals]; exact dot_eq_none_of_length_ne hlen
    constructor
    · intro h
      change (match dotProduct (intVals is) (intVals js) with
        | some d => _
        | none => False) at h
      rw [hnone] at h
      exact h.elim
    · rintro ⟨as_, xs_, has, hxs, h, -⟩
      rw [IsInts.uniq has (isInts_toVals is),
        IsInts.uniq hxs (isInts_toVals js)] at h
      exact absurd h hlen
  obtain ⟨d, hd⟩ := dotProduct_intVals_some hlen
  rw [dotProduct_intVals] at hd
  show (match dotProduct (intVals is) (intVals js) with
        | some d => (r = true ∧ d ≤ b) ∨ (r = false ∧ ¬ d ≤ b)
        | none => False) ↔
    ∃ as_ xs_, IsInts (toVals (intVals is)) as_ ∧
      IsInts (toVals (intVals js)) xs_ ∧ IntLinLeReif as_ xs_ b r
  rw [dotProduct_intVals, hd]
  constructor
  · rintro (⟨hr, h⟩ | ⟨hr, h⟩)
    · refine ⟨is, js, isInts_toVals is, isInts_toVals js, ?_⟩
      rw [IntLinLeReif, Reifies]
      refine ⟨hlen, ?_⟩
      exact Or.inl ⟨hr, (intLinLe_iff hd).mpr h⟩
    · refine ⟨is, js, isInts_toVals is, isInts_toVals js, ?_⟩
      rw [IntLinLeReif, Reifies]
      refine ⟨hlen, ?_⟩
      exact Or.inr ⟨hr, fun h' => h ((intLinLe_iff hd).mp h')⟩
  · rintro ⟨as_, xs_, has, hxs, h⟩
    rw [IsInts.uniq has (isInts_toVals is),
      IsInts.uniq hxs (isInts_toVals js)] at h
    rw [IntLinLeReif, Reifies] at h
    replace h := h.2
    rcases h with ⟨hr, h⟩ | ⟨hr, h⟩
    · exact Or.inl ⟨hr, (intLinLe_iff hd).mp h⟩
    · exact Or.inr ⟨hr, fun hdb => h ((intLinLe_iff hd).mpr hdb)⟩

/-- `int_lin_ne_reif` on all-integer arrays: the same
    `dotProduct`/`dot` agreement with the disequation reified. -/
theorem fullInterp_int_lin_ne_reif_iff (vs : List Value)
    (hshape : ∃ is js b r, vs = [Value.array (intVals is),
                                 Value.array (intVals js), Value.int b,
                                 Value.bool r]) :
    fullInterp (Ident.mk "int_lin_ne_reif") vs ↔
      UpstreamHolds "int_lin_ne_reif" (toVals vs) := by
  obtain ⟨is, js, b, r, rfl⟩ := hshape
  rw [fullInterp_std ng_lin_ne_reif]
  by_cases hlen : is.length = js.length
  case neg =>
    -- Both readings reject a length mismatch, whatever `r` is.
    have hnone : dotProduct (intVals is) (intVals js) = none := by
      rw [dotProduct_intVals]; exact dot_eq_none_of_length_ne hlen
    constructor
    · intro h
      change (match dotProduct (intVals is) (intVals js) with
        | some d => _
        | none => False) at h
      rw [hnone] at h
      exact h.elim
    · rintro ⟨as_, xs_, has, hxs, h, -⟩
      rw [IsInts.uniq has (isInts_toVals is),
        IsInts.uniq hxs (isInts_toVals js)] at h
      exact absurd h hlen
  obtain ⟨d, hd⟩ := dotProduct_intVals_some hlen
  rw [dotProduct_intVals] at hd
  show (match dotProduct (intVals is) (intVals js) with
        | some d => (r = true ∧ d ≠ b) ∨ (r = false ∧ d = b)
        | none => False) ↔
    ∃ as_ xs_, IsInts (toVals (intVals is)) as_ ∧
      IsInts (toVals (intVals js)) xs_ ∧ IntLinNeReif as_ xs_ b r
  rw [dotProduct_intVals, hd]
  constructor
  · rintro (⟨hr, h⟩ | ⟨hr, h⟩)
    · refine ⟨is, js, isInts_toVals is, isInts_toVals js, ?_⟩
      rw [IntLinNeReif, Reifies]
      refine ⟨hlen, ?_⟩
      exact Or.inl ⟨hr, (intLinNe_iff hd).mpr h⟩
    · refine ⟨is, js, isInts_toVals is, isInts_toVals js, ?_⟩
      rw [IntLinNeReif, Reifies]
      refine ⟨hlen, ?_⟩
      refine Or.inr ⟨hr, ?_⟩
      intro hne
      exact ((intLinNe_iff hd).mp hne) h
  · rintro ⟨as_, xs_, has, hxs, h⟩
    rw [IsInts.uniq has (isInts_toVals is),
      IsInts.uniq hxs (isInts_toVals js)] at h
    rw [IntLinNeReif, Reifies] at h
    replace h := h.2
    rcases h with ⟨hr, h⟩ | ⟨hr, h⟩
    · exact Or.inl ⟨hr, (intLinNe_iff hd).mp h⟩
    · refine Or.inr ⟨hr, Classical.byContradiction ?_⟩
      intro hne
      exact h ((intLinNe_iff hd).mpr hne)

private theorem ng_bool_eq_reif : ("bool_eq_reif" : String) ∉ globalsNames := by decide
private theorem ng_bool_le_reif : ("bool_le_reif" : String) ∉ globalsNames := by decide
private theorem ng_bool_lt_reif : ("bool_lt_reif" : String) ∉ globalsNames := by decide
private theorem ng_array_bool_xor : ("array_bool_xor" : String) ∉ globalsNames := by decide

/-- `bool_eq_reif` holds unconditionally on every argument list. -/
theorem fullInterp_bool_eq_reif_iff (vs : List Value) :
    fullInterp (Ident.mk "bool_eq_reif") vs ↔
      UpstreamHolds "bool_eq_reif" (toVals vs) := by
  rw [fullInterp_std ng_bool_eq_reif]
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
        | nil =>
          cases v1 <;> cases v2 <;> cases v3 <;>
            first | exact reifies_iff _ _ | rfl
        | cons v4 rest => cases v1 <;> cases v2 <;> cases v3 <;> rfl

/-- `bool_le_reif` holds unconditionally on every argument list. -/
theorem fullInterp_bool_le_reif_iff (vs : List Value) :
    fullInterp (Ident.mk "bool_le_reif") vs ↔
      UpstreamHolds "bool_le_reif" (toVals vs) := by
  rw [fullInterp_std ng_bool_le_reif]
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
        | nil =>
          cases v1 <;> cases v2 <;> cases v3 <;>
            first | exact reifies_iff _ _ | rfl
        | cons v4 rest => cases v1 <;> cases v2 <;> cases v3 <;> rfl

private theorem bool_lt_reif_shape (a b r : Bool) :
    ((r = true ∧ a = false ∧ b = true) ∨ (r = false ∧ (a = true ∨ b = false))) ↔
      BoolLtReif a b r := by
  unfold BoolLtReif ReifiesB
  cases a <;> cases b <;> cases r <;> decide

/-- `bool_lt_reif` holds unconditionally on every argument list. -/
theorem fullInterp_bool_lt_reif_iff (vs : List Value) :
    fullInterp (Ident.mk "bool_lt_reif") vs ↔
      UpstreamHolds "bool_lt_reif" (toVals vs) := by
  rw [fullInterp_std ng_bool_lt_reif]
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
        | nil =>
          cases v1 <;> cases v2 <;> cases v3 <;>
            first | exact bool_lt_reif_shape _ _ _ | rfl
        | cons v4 rest => cases v1 <;> cases v2 <;> cases v3 <;> rfl

private theorem countP_boolVals_true (bs : List Bool) :
    (boolVals bs).countP (fun x => x.eqB (.bool true)) = bs.count true := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
      cases b
      · simp [boolVals, eqB_bool_false_true, ih]
      · simp [boolVals, eqB_bool_true_true, ih]

private theorem arrayBoolXor_shape (xs : List Value) :
    (valuesAllBoolB xs = true ∧ valuesXorB xs = true) ↔
      ∃ bs, IsBools (toVals xs) bs ∧ ArrayBoolXor bs := by
  constructor
  · rintro ⟨hall, hxor⟩
    obtain ⟨bs, rfl⟩ := (valuesAllBoolB_iff_boolVals xs).mp hall
    refine ⟨bs, isBools_toVals bs, ?_⟩
    unfold ArrayBoolXor
    unfold valuesXorB at hxor
    rw [countP_boolVals_true] at hxor
    exact beq_iff_eq.mp hxor
  · rintro ⟨bs, hbs, hxor⟩
    have hall := valuesAllBoolB_of_isBools hbs
    obtain rfl := isBools_toVals_iff.mp hbs
    refine ⟨hall, ?_⟩
    unfold valuesXorB
    rw [countP_boolVals_true]
    exact beq_iff_eq.mpr hxor

/-- `array_bool_xor` holds unconditionally on every argument list. -/
theorem fullInterp_array_bool_xor_iff (vs : List Value) :
    fullInterp (Ident.mk "array_bool_xor") vs ↔
      UpstreamHolds "array_bool_xor" (toVals vs) := by
  rw [fullInterp_std ng_array_bool_xor]
  cases vs with
  | nil => rfl
  | cons v1 vs1 =>
    cases vs1 with
    | nil =>
        cases v1 <;> first | exact arrayBoolXor_shape _ | rfl
    | cons v2 rest => cases v1 <;> rfl

end LeanFzn.Specification.UpstreamLink
