/-
# Boolean (W4.2): Boolean, clause and reified equivalences

Purpose: the second family block of W4: the Boolean scalars (`bool_eq`,
  `bool_not`, `bool_and`, `bool_or`, `bool_xor`, `bool2int`), the clause
  family (`bool_clause`, `bool_clause_reif`), `array_bool_and` and the
  reified comparisons and linear families (`int_eq_reif`, `int_ne_reif`,
  `int_le_reif`, `int_lt_reif`, `int_lin_eq_reif`, `int_lin_le_reif`,
  `int_lin_ne_reif`), each as
  `fullInterp n vs ↔ UpstreamHolds n (toVals vs)` where the two readings
  need the shapes the compiled fragment admits.
Imports: `LeanFzn.Semantics.Globals` (for `fullInterp` and the helper
  twins), the reference library, and the `Pair` bridge.  The boundary rule
  allows exactly these.
DAG: Upstream.Upstream -> Pair -> this module -> (W4.3 Collections.lean and
  the later equivalence modules).

## Shape restrictions

The Boolean scalars and the reified comparisons (`int_eq_reif`, `int_ne_reif`,
`int_le_reif`, `int_lt_reif`) take only scalar arguments, so both dispatches
are `False` on every mis-shapen argument list and the equivalences hold
unconditionally.

The reified linear families are stated for **all-integer arrays**.  A length
mismatch is rejected by both readings, so no length premise is needed.

Two families are stated for shapes the compiled fragment admits because the two
readings differ **outside** them (recorded in `audits/STATUS.md` as open; the
checker definitions are unchanged here):

* `array_bool_and` and `bool_clause`/`bool_clause_reif` are stated for
  **all-Boolean arrays** (`∃ bs, xs = boolVals bs`).  The checker's reading
  folds with `Value.eqB`, which ignores a non-Boolean element, while the
  reference decode `IsBools` fails on it, so e.g.
  `stdInterp "array_bool_and" [.array [.int 5], .bool false]` is `true`
  (the element is not `.bool true`, so `all` answers `false` and the result
  matches) while the reference reading is `False`.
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

Stated for all-Boolean arrays: the checker's `Value.eqB` folds ignore a
non-Boolean element while the reference decode rejects it (see the module
docstring). -/

/-- The reference decode of a Boolean encoding pins the Booleans. -/
private theorem isBools_boolVals {bs : List Bool} {xs : List Bool}
    (h : IsBools (toVals (boolVals bs)) xs) : xs = bs :=
  IsBools.uniq h (isBools_toVals bs)

/-- `array_bool_and` on an all-Boolean array: the checker's `all`-fold
    agrees with the reference's `xs.all id`. -/
theorem fullInterp_array_bool_and_iff (vs : List Value)
    (hshape : ∃ bs r, vs = [Value.array (boolVals bs), Value.bool r]) :
    fullInterp (Ident.mk "array_bool_and") vs ↔
      UpstreamHolds "array_bool_and" (toVals vs) := by
  obtain ⟨bs, r, rfl⟩ := hshape
  rw [fullInterp_std ng_arr_bool_and]
  show r = (boolVals bs).all (fun v => v.eqB (.bool true)) ↔
    ∃ xs, IsBools (toVals (boolVals bs)) xs ∧ ArrayBoolAnd xs r
  rw [boolVals_all]
  constructor
  · intro h
    exact ⟨bs, isBools_toVals bs, h⟩
  · rintro ⟨xs, hxs, h⟩
    rw [isBools_boolVals hxs] at h
    exact h

/-- `bool_clause` on all-Boolean arrays: the checker's two `any`-folds
    agree with the reference's disjunction of the positive and negated
    literals. -/
theorem fullInterp_bool_clause_iff (vs : List Value)
    (hshape : ∃ xs ys, vs = [Value.array (boolVals xs), Value.array (boolVals ys)]) :
    fullInterp (Ident.mk "bool_clause") vs ↔
      UpstreamHolds "bool_clause" (toVals vs) := by
  obtain ⟨xs, ys, rfl⟩ := hshape
  rw [fullInterp_std ng_bool_clause]
  show (((boolVals xs).any (fun v => v.eqB (.bool true))) ||
      ((boolVals ys).any (fun v => v.eqB (.bool false)))) = true ↔
    ∃ as_ bs_, IsBools (toVals (boolVals xs)) as_ ∧
      IsBools (toVals (boolVals ys)) bs_ ∧ BoolClause as_ bs_
  rw [boolVals_any_true, boolVals_any_false]
  constructor
  · intro h
    refine ⟨xs, ys, isBools_toVals xs, isBools_toVals ys, ?_⟩
    unfold BoolClause
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact Or.inl (List.any_eq_true.mp h)
    · exact Or.inr ((any_not_true ys).mp h)
  · rintro ⟨as_, bs_, has, hbs, h⟩
    rw [isBools_boolVals has, isBools_boolVals hbs] at h
    refine Bool.or_eq_true_iff.mpr ?_
    rcases h with h | h
    · exact Or.inl (List.any_eq_true.mpr h)
    · exact Or.inr ((any_not_true ys).mpr h)

/-- `bool_clause_reif` on all-Boolean arrays: the same two-folds clause,
    reified. -/
theorem fullInterp_bool_clause_reif_iff (vs : List Value)
    (hshape : ∃ xs ys r,
      vs = [Value.array (boolVals xs), Value.array (boolVals ys), Value.bool r]) :
    fullInterp (Ident.mk "bool_clause_reif") vs ↔
      UpstreamHolds "bool_clause_reif" (toVals vs) := by
  obtain ⟨xs, ys, r, rfl⟩ := hshape
  rw [fullInterp_std ng_bool_clause_reif]
  show ((r = true ∧ (((boolVals xs).any (fun v => v.eqB (.bool true))) ||
          ((boolVals ys).any (fun v => v.eqB (.bool false))))) ∨
        (r = false ∧ ¬(((boolVals xs).any (fun v => v.eqB (.bool true))) ||
          ((boolVals ys).any (fun v => v.eqB (.bool false)))))) ↔
    ∃ as_ bs_, IsBools (toVals (boolVals xs)) as_ ∧
      IsBools (toVals (boolVals ys)) bs_ ∧ BoolClauseReif as_ bs_ r
  rw [boolVals_any_true, boolVals_any_false]
  constructor
  · rintro (⟨hr, h⟩ | ⟨hr, h⟩)
    · refine ⟨xs, ys, isBools_toVals xs, isBools_toVals ys, ?_⟩
      rw [BoolClauseReif, Reifies]
      refine Or.inl ⟨hr, ?_⟩
      unfold BoolClause
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact Or.inl (List.any_eq_true.mp h)
      · exact Or.inr ((any_not_true ys).mp h)
    · refine ⟨xs, ys, isBools_toVals xs, isBools_toVals ys, ?_⟩
      rw [BoolClauseReif, Reifies]
      refine Or.inr ⟨hr, ?_⟩
      intro hc
      unfold BoolClause at hc
      apply h
      rcases hc with hc | hc
      · exact Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr hc))
      · exact Bool.or_eq_true_iff.mpr (Or.inr ((any_not_true ys).mpr hc))
  · rintro ⟨as_, bs_, has, hbs, h⟩
    rw [isBools_boolVals has, isBools_boolVals hbs] at h
    rw [BoolClauseReif, Reifies] at h
    rcases h with ⟨hr, h⟩ | ⟨hr, h⟩
    · left
      unfold BoolClause at h
      refine ⟨hr, Bool.or_eq_true_iff.mpr ?_⟩
      rcases h with h | h
      · exact Or.inl (List.any_eq_true.mpr h)
      · exact Or.inr ((any_not_true ys).mpr h)
    · right
      refine ⟨hr, ?_⟩
      intro hc
      apply h
      unfold BoolClause
      rcases Bool.or_eq_true_iff.mp hc with h' | h'
      · exact Or.inl (List.any_eq_true.mp h')
      · exact Or.inr ((any_not_true ys).mp h')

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

/-! ## Why the shape restrictions are needed

The restrictions in the statements above are behavioural, not cosmetic: on the
excluded shapes the declared and the reference readings differ.  The witnesses
are kernel-checked, so a change to either definition shows up here (the same
pattern as `LeanFzn.Compiler.array_int_minimum_rewrite_gap_closed`). -/

/-- Outside the all-Boolean shape, `array_bool_and` diverges: the declared fold
    ignores a non-Boolean element (so `r = false` is accepted), while the
    reference decode rejects the list. -/
theorem array_bool_and_outside_shape :
    stdInterp (Ident.mk "array_bool_and") [.array [.int 5], .bool false] ∧
      ¬ UpstreamHolds "array_bool_and"
        [Val.array [Val.int 5], Val.bool false] := by
  constructor
  · show false = [Value.int 5].all (fun v : Value => v.eqB (.bool true))
    decide
  · show ¬ ∃ bs : List Bool, IsBools [Val.int 5] bs ∧ ArrayBoolAnd bs false
    rintro ⟨bs, h, -⟩
    cases h

/-- Outside the all-Boolean shape, `bool_clause` diverges: a `true` literal in
    a list that also holds a non-Boolean element satisfies the declared fold,
    while the reference decode rejects the list. -/
theorem bool_clause_outside_shape :
    stdInterp (Ident.mk "bool_clause")
        [.array [.int 5, .bool true], .array []] ∧
      ¬ UpstreamHolds "bool_clause"
        [Val.array [Val.int 5, Val.bool true], Val.array []] := by
  constructor
  · show (([Value.int 5, Value.bool true].any
          (fun v : Value => v.eqB (.bool true))) ||
        ([] : List Value).any (fun v : Value => v.eqB (.bool false))) = true
    decide
  · show ¬ ∃ as_ bs_ : List Bool, IsBools [Val.int 5, Val.bool true] as_ ∧
        IsBools [] bs_ ∧ BoolClause as_ bs_
    rintro ⟨as_, bs_, h, -⟩
    cases h

end LeanFzn.Specification.UpstreamLink
