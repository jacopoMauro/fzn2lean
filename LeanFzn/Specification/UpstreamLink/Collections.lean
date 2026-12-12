/-
# Collections: links to the upstream reference

Purpose: relate element, all-different and constant-set membership predicates.
Dependencies: the checker semantics, reference semantics and value correspondence;
these supply the two readings and their typed-array bridge. This module is a
leaf of the correspondence DAG and feeds model-level links.
-/
import LeanFzn.Semantics.Globals
import LeanFzn.Specification.Upstream.Upstream
import LeanFzn.Specification.UpstreamLink.Arith

namespace LeanFzn.Specification.UpstreamLink

open LeanFzn LeanFzn.Semantics LeanFzn.Semantics.Globals
open LeanFzn.Specification.Upstream

private theorem fullInterp_std {n : String} (hn : n ∉ globalsNames)
    (vs : List Value) :
    fullInterp (Ident.mk n) vs = stdInterp (Ident.mk n) vs := by
  simp only [fullInterp, hn, ite_false]

/-- `s.Contains x` coincides with upstream `SetIn x (deploySet s)`. -/
theorem contains_deploy (s : IntSetValue) (x : Int) :
    s.Contains x ↔ SetIn x (deploySet s) := by
  rw [setIn_iff]
  cases s with
  | enumeration xs => rfl
  | interval lo hi =>
    simp only [IntSetValue.Contains, deploySet, setMembers, List.mem_map, List.mem_range, Int.ofNat_eq_natCast]
    constructor
    · intro h
      have hx : (0 : Int) ≤ x - lo := by omega
      have hc := Int.toNat_of_nonneg hx
      refine ⟨(x - lo).toNat, ?_, ?_⟩ <;> omega
    · rintro ⟨k, hk, rfl⟩
      omega

/-- Constant-set membership with the set deployed through `deploySet`. -/
theorem fullInterp_set_in_iff (x : Int) (s : IntSetValue) :
    fullInterp (Ident.mk "set_in") [.int x, .setOfInt s] ↔
      UpstreamHolds "set_in" (toVals [.int x, .setOfInt s]) := by
  rw [fullInterp_std (by decide)]
  exact contains_deploy s x

/-- Reified constant-set membership with the same deployment. -/
theorem fullInterp_set_in_reif_iff (x : Int) (s : IntSetValue) (b : Bool) :
    fullInterp (Ident.mk "set_in_reif") [.int x, .setOfInt s, .bool b] ↔
      UpstreamHolds "set_in_reif" (toVals [.int x, .setOfInt s, .bool b]) := by
  rw [fullInterp_std (by decide)]
  change ((b = true ∧ s.Contains x) ∨ (b = false ∧ ¬ s.Contains x)) ↔
    SetInReif x (deploySet s) b
  simp only [SetInReif, contains_deploy]

private theorem intVals_map (xs : List Int) : intVals xs = xs.map Value.int := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [intVals, ih]

private theorem boolVals_map (xs : List Bool) : boolVals xs = xs.map Value.bool := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [boolVals, ih]

private theorem get1_int (i : Int) (xs : List Int) (y : Int) (h : 1 ≤ i) :
    valuesGet1 (intVals xs) i = some (.int y) ↔
      xs[(i - 1).toNat]? = some y := by
  have hp : 0 < i := by omega
  have he : i.toNat - 1 = (i - 1).toNat := by omega
  simp only [valuesGet1, hp, ↓reduceIte, he, intVals_map, List.getElem?_map]
  cases xs[(i - 1).toNat]? <;> simp

private theorem get1_bool (i : Int) (xs : List Bool) (y : Bool) (h : 1 ≤ i) :
    valuesGet1 (boolVals xs) i = some (.bool y) ↔
      xs[(i - 1).toNat]? = some y := by
  have hp : 0 < i := by omega
  have he : i.toNat - 1 = (i - 1).toNat := by omega
  simp only [valuesGet1, hp, ↓reduceIte, he, boolVals_map, List.getElem?_map]
  cases xs[(i - 1).toNat]? <;> simp

private theorem boolVals_inj {xs ys : List Bool} (h : boolVals xs = boolVals ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [boolVals]
  | cons x xs ih =>
    cases ys with
    | nil => simp [boolVals] at h
    | cons y ys =>
      simp only [boolVals, List.cons.injEq, Value.bool.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rw [ih h]

/-- Integer element on an integer array and an index in `1..length`. -/
theorem fullInterp_array_int_element_iff (i : Int) (xs : List Int) (y : Int)
    (hlo : 1 ≤ i) (hhi : i ≤ xs.length) :
    fullInterp (Ident.mk "array_int_element") [.int i, .array (intVals xs), .int y] ↔
      UpstreamHolds "array_int_element" (toVals [.int i, .array (intVals xs), .int y]) := by
  rw [fullInterp_std (by decide)]
  change valuesGet1 (intVals xs) i = some (.int y) ↔
    ∃ ys, IsInts (toVals (intVals xs)) ys ∧ ArrayIntElementAt i ys y
  rw [get1_int i xs y hlo]
  constructor
  · intro h
    exact ⟨xs, isInts_toVals xs, (ArrayIntElementAt.iff_getElem? i xs y).mpr ⟨hlo, hhi, h⟩⟩
  · rintro ⟨ys, hys, hy⟩
    have he : ys = xs := (intVals_inj (isInts_toVals_iff.mp hys)).symm
    subst ys
    exact ((ArrayIntElementAt.iff_getElem? i xs y).mp hy).2.2

/-- Variable integer element on an integer array and an index in `1..length`. -/
theorem fullInterp_array_var_int_element_iff (i : Int) (xs : List Int) (y : Int)
    (hlo : 1 ≤ i) (hhi : i ≤ xs.length) :
    fullInterp (Ident.mk "array_var_int_element") [.int i, .array (intVals xs), .int y] ↔
      UpstreamHolds "array_var_int_element" (toVals [.int i, .array (intVals xs), .int y]) := by
  exact fullInterp_array_int_element_iff i xs y hlo hhi

/-- Variable Boolean element on a Boolean array and an index in `1..length`. -/
theorem fullInterp_array_var_bool_element_iff (i : Int) (xs : List Bool) (y : Bool)
    (hlo : 1 ≤ i) (hhi : i ≤ xs.length) :
    fullInterp (Ident.mk "array_var_bool_element") [.int i, .array (boolVals xs), .bool y] ↔
      UpstreamHolds "array_var_bool_element" (toVals [.int i, .array (boolVals xs), .bool y]) := by
  rw [fullInterp_std (by decide)]
  change valuesGet1 (boolVals xs) i = some (.bool y) ↔
    ∃ ys, IsBools (toVals (boolVals xs)) ys ∧ ArrayBoolElementAt i ys y
  rw [get1_bool i xs y hlo]
  constructor
  · intro h
    exact ⟨xs, isBools_toVals xs, (ArrayBoolElementAt.iff_getElem? i xs y).mpr ⟨hlo, hhi, h⟩⟩
  · rintro ⟨ys, hys, hy⟩
    have he : ys = xs := (boolVals_inj (isBools_toVals_iff.mp hys)).symm
    subst ys
    exact ((ArrayBoolElementAt.iff_getElem? i xs y).mp hy).2.2

private theorem distinct_intVals (xs : List Int) :
    valuesAllDifferent (intVals xs) = true ↔ xs.Nodup := by
  induction xs with
  | nil => exact ⟨fun _ => List.nodup_nil, fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.nodup_cons]
    show (!((intVals xs).any (fun y => (Value.int x).eqB y)) &&
      valuesAllDifferent (intVals xs)) = true ↔ _
    rw [Bool.and_eq_true, Bool.not_eq_true', ih]
    have hm : (intVals xs).any (fun y => (Value.int x).eqB y) = true ↔ x ∈ xs := by
      rw [List.any_eq_true, intVals_map]
      constructor
      · rintro ⟨v, hv, he⟩
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
        have hxz : x = z := by simpa only [Value.eqB, beq_iff_eq] using he
        exact hxz ▸ hz
      · intro hx
        refine ⟨.int x, List.mem_map.mpr ⟨x, hx, rfl⟩, ?_⟩
        simp only [Value.eqB, beq_self_eq_true]
    cases ha : (intVals xs).any (fun y => (Value.int x).eqB y) <;> simp_all

private theorem allDifferent_iff_nodup (xs : List Int) : AllDifferent xs ↔ xs.Nodup := by
  rw [List.nodup_iff_eq_of_getElem_eq]
  unfold AllDifferent
  constructor
  · intro h i j hi hj he
    by_cases hij : i < j
    · exact False.elim (h i hi j hj hij he)
    · by_cases hji : j < i
      · exact False.elim (h j hj i hi hji he.symm)
      · omega
  · intro h i hi j hj hij he
    have := h i j hi hj he
    omega

/-- Integer element on any integer array and any integer index: out-of-range
    indices fail on both sides. -/
theorem fullInterp_array_int_element_typed_iff (i : Int) (xs : List Int) (y : Int) :
    fullInterp (Ident.mk "array_int_element") [.int i, .array (intVals xs), .int y] ↔
      UpstreamHolds "array_int_element" (toVals [.int i, .array (intVals xs), .int y]) := by
  by_cases hlo : 1 ≤ i
  · by_cases hhi : i ≤ xs.length
    · exact fullInterp_array_int_element_iff i xs y hlo hhi
    · rw [fullInterp_std (by decide)]
      change valuesGet1 (intVals xs) i = some (.int y) ↔
        ∃ ys, IsInts (toVals (intVals xs)) ys ∧ ArrayIntElementAt i ys y
      rw [get1_int i xs y hlo]
      have hge : xs.length ≤ (i - 1).toNat := by omega
      rw [List.getElem?_eq_none hge]
      constructor
      · intro h; cases h
      · rintro ⟨ys, hys, hy⟩
        have he : ys = xs := (intVals_inj (isInts_toVals_iff.mp hys)).symm
        subst ys
        exact False.elim (hhi hy.2.1)
  · rw [fullInterp_std (by decide)]
    change valuesGet1 (intVals xs) i = some (.int y) ↔
      ∃ ys, IsInts (toVals (intVals xs)) ys ∧ ArrayIntElementAt i ys y
    have hnpos : ¬ (0 < i) := by omega
    simp only [valuesGet1, hnpos, ↓reduceIte]
    constructor
    · intro h; cases h
    · rintro ⟨_, _, hy⟩
      exact False.elim (hlo hy.1)

/-- Variable integer element on any integer array and any integer index:
    out-of-range indices fail on both sides. -/
theorem fullInterp_array_var_int_element_typed_iff (i : Int) (xs : List Int) (y : Int) :
    fullInterp (Ident.mk "array_var_int_element") [.int i, .array (intVals xs), .int y] ↔
      UpstreamHolds "array_var_int_element" (toVals [.int i, .array (intVals xs), .int y]) :=
  fullInterp_array_int_element_typed_iff i xs y

/-- Variable Boolean element on any Boolean array and any integer index:
    out-of-range indices fail on both sides. -/
theorem fullInterp_array_var_bool_element_typed_iff (i : Int) (xs : List Bool) (y : Bool) :
    fullInterp (Ident.mk "array_var_bool_element") [.int i, .array (boolVals xs), .bool y] ↔
      UpstreamHolds "array_var_bool_element" (toVals [.int i, .array (boolVals xs), .bool y]) := by
  by_cases hlo : 1 ≤ i
  · by_cases hhi : i ≤ xs.length
    · exact fullInterp_array_var_bool_element_iff i xs y hlo hhi
    · rw [fullInterp_std (by decide)]
      change valuesGet1 (boolVals xs) i = some (.bool y) ↔
        ∃ ys, IsBools (toVals (boolVals xs)) ys ∧ ArrayBoolElementAt i ys y
      rw [get1_bool i xs y hlo]
      have hge : xs.length ≤ (i - 1).toNat := by omega
      rw [List.getElem?_eq_none hge]
      constructor
      · intro h; cases h
      · rintro ⟨ys, hys, hy⟩
        have he : ys = xs := (boolVals_inj (isBools_toVals_iff.mp hys)).symm
        subst ys
        exact False.elim (hhi hy.2.1)
  · rw [fullInterp_std (by decide)]
    change valuesGet1 (boolVals xs) i = some (.bool y) ↔
      ∃ ys, IsBools (toVals (boolVals xs)) ys ∧ ArrayBoolElementAt i ys y
    have hnpos : ¬ (0 < i) := by omega
    simp only [valuesGet1, hnpos, ↓reduceIte]
    constructor
    · intro h; cases h
    · rintro ⟨_, _, hy⟩
      exact False.elim (hlo hy.1)

/-- All-different on an integer array. -/
theorem fullInterp_all_different_iff (xs : List Int) :
    fullInterp (Ident.mk "all_different") [.array (intVals xs)] ↔
      UpstreamHolds "all_different" (toVals [.array (intVals xs)]) := by
  rw [fullInterp_std (by decide)]
  change valuesAllDifferent (intVals xs) = true ↔
    ∃ ys, IsInts (toVals (intVals xs)) ys ∧ AllDifferent ys
  rw [distinct_intVals, ← allDifferent_iff_nodup]
  constructor
  · intro h
    exact ⟨xs, isInts_toVals xs, h⟩
  · rintro ⟨ys, hys, hy⟩
    have he : ys = xs := (intVals_inj (isInts_toVals_iff.mp hys)).symm
    subst ys
    exact hy

private theorem valueInts_intVals (xs : List Int) :
    valueInts (intVals xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [intVals, valueInts, ih]

private theorem oneIntArr_intVals (xs : List Int) :
    AllDiffCounting.oneIntArr [.array (intVals xs)] = some xs := by
  simp [AllDiffCounting.oneIntArr, valueInts_intVals]

/-- `fzn_all_different_int` on an integer array. -/
theorem fullInterp_fzn_all_different_int_iff (xs : List Int) :
    fullInterp (Ident.mk "fzn_all_different_int") [.array (intVals xs)] ↔
      UpstreamHolds "fzn_all_different_int" (toVals [.array (intVals xs)]) := by
  have hg : ("fzn_all_different_int" : String) ∈ globalsNames := by decide
  have ha : ("fzn_all_different_int" : String) ∈ allDiffNames := by decide
  have hall : fullInterp (Ident.mk "fzn_all_different_int") [.array (intVals xs)] =
      AllDiffCounting.allDiffInterp (Ident.mk "fzn_all_different_int") [.array (intVals xs)] := by
    simp [fullInterp, hg, globalsInterp, ha]
  rw [hall]
  simp only [AllDiffCounting.allDiffInterp, oneIntArr_intVals]
  change (∀ v : Int, intCount xs v ≤ 1) ↔
    ∃ ys, IsInts (toVals (intVals xs)) ys ∧ AllDifferent ys
  have hto : ∀ l : List Int, AllDiffCounting.toVals l = intVals l := by
    intro l
    induction l with
    | nil => rfl
    | cons a rest ih =>
        change Value.int a :: AllDiffCounting.toVals rest = Value.int a :: intVals rest
        rw [ih]
  rw [← AllDiffCounting.intPairwiseDistinctB_iff, hto xs,
    distinct_intVals, ← allDifferent_iff_nodup]
  constructor
  · intro h; exact ⟨xs, isInts_toVals xs, h⟩
  · rintro ⟨ys, hys, hy⟩
    have he : ys = xs := (intVals_inj (isInts_toVals_iff.mp hys)).symm
    subst ys
    exact hy

end LeanFzn.Specification.UpstreamLink
