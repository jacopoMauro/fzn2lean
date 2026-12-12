/-
File: LeanFzn/Compiler/Proofs/SetCongr.lean

Purpose:
  Congruence of the standard set predicates under fixed-variable
  substitution: `ValueCorr` relates an original scalar value to its
  substituted literal (equality for integers and Booleans, semantic
  equality for sets), and `ArgCorr` lifts it elementwise to arrays.

  `stdInterp_extensional_congr` proves that every name in
  `setExtensionalNames` interprets `ArgCorr`-related argument lists
  equivalently.  This is the semantic core of the C3 fixed-value pass
  (`Compiler/Fixed.lean`); the pass only substitutes set identifiers in
  those extensional positions.

Dependencies:
  - LeanFzn.Compiler.Fixed (the name list and `setExtensionalB`)
  - LeanFzn.Compiler.Proofs.SetShape (sorted enumeration facts)
-/

import LeanFzn.Compiler.Fixed
import LeanFzn.Compiler.Proofs.SetShape

namespace LeanFzn.Compiler
open LeanFzn LeanFzn.Semantics LeanFzn.Semantics.Globals

/-! ## A congruence relation for fixed-variable substitution -/

/-- Pointwise relation between the values before and after fixed-variable
    substitution: syntactic equality (untouched arguments and arrays) or
    semantic equality (substituted set values). -/
inductive ValueCorr : Value → Value → Prop
  | eq (v : Value) : ValueCorr v v
  | semEq {v w : Value} : Value.SemEq v w → ValueCorr v w

theorem ValueCorr.semEq_or_eq {v w : Value} (h : ValueCorr v w) :
    v = w ∨ Value.SemEq v w := by
  cases h with
  | eq => exact Or.inl rfl
  | semEq hs => exact Or.inr hs

/-- Elementwise `ValueCorr` on two value lists. -/
inductive ListCorr : List Value → List Value → Prop
  | nil : ListCorr [] []
  | cons {a b : Value} {as bs : List Value} :
      ValueCorr a b → ListCorr as bs → ListCorr (a :: as) (b :: bs)

theorem valueCorr_refl (v : Value) : ValueCorr v v := ValueCorr.eq v

theorem semEq_sym' {v w : Value} (h : Value.SemEq v w) : Value.SemEq w v := by
  cases v <;> cases w <;> simp_all [Value.SemEq]

theorem valueCorr_sym {v w : Value} (h : ValueCorr v w) : ValueCorr w v := by
  cases h with
  | eq => exact ValueCorr.eq v
  | semEq hs => exact ValueCorr.semEq (semEq_sym' hs)

theorem listCorr_refl : ∀ xs : List Value, ListCorr xs xs
  | [] => .nil
  | _ :: xs => .cons (valueCorr_refl _) (listCorr_refl xs)

theorem listCorr_sym : ∀ {xs ys : List Value}, ListCorr xs ys → ListCorr ys xs
  | _, _, .nil => .nil
  | _, _, .cons h hrest => .cons (valueCorr_sym h) (listCorr_sym hrest)

/-- Argument relation: array arguments are related elementwise, scalars by
    `ValueCorr`. -/
def ArgCorr : Value → Value → Prop
  | .array xs, .array ys => ListCorr xs ys
  | v, w => ValueCorr v w

theorem argCorr_refl (v : Value) : ArgCorr v v := by
  cases v with
  | array xs => exact listCorr_refl xs
  | bool _ => exact valueCorr_refl _
  | int _ => exact valueCorr_refl _
  | setOfInt _ => exact valueCorr_refl _

theorem listCorr_length : ∀ {xs ys : List Value}, ListCorr xs ys → xs.length = ys.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [listCorr_length h]

theorem listCorr_getElem?_some : ∀ {xs ys : List Value}, ListCorr xs ys →
    ∀ (k : Nat) {v w : Value}, xs[k]? = some v → ys[k]? = some w → ValueCorr v w
  | _, _, .nil, k, v, w, hv, _ => by simp at hv
  | _, _, .cons hab hrest, k, v, w, hv, hw => by
      cases k with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hv hw
          rw [← hv, ← hw]
          exact hab
      | succ k =>
          simp only [List.getElem?_cons_succ] at hv hw
          exact listCorr_getElem?_some hrest k hv hw

theorem listCorr_valuesGet1 {xs ys : List Value} (h : ListCorr xs ys)
    {i : Int} {w : Value} (hg : valuesGet1 ys i = some w) :
    ∃ v, valuesGet1 xs i = some v ∧ ValueCorr v w := by
  unfold valuesGet1 at hg ⊢
  by_cases hpos : 0 < i
  · simp only [hpos, if_true] at hg ⊢
    have hlen := listCorr_length h
    have hlt : i.toNat - 1 < ys.length := (List.getElem?_eq_some_iff.mp hg).1
    have hlt' : i.toNat - 1 < xs.length := by rw [hlen]; exact hlt
    refine ⟨xs[i.toNat - 1], List.getElem?_eq_getElem hlt', ?_⟩
    exact listCorr_getElem?_some h _ (List.getElem?_eq_getElem hlt') hg
  · simp only [hpos, if_false] at hg
    cases hg

theorem ValueCorr.intOnly {i : Int} {w : Value} (h : ValueCorr (.int i) w) :
    w = .int i := by
  cases h with
  | eq => rfl
  | semEq hs =>
    cases w with
    | int j => rw [show j = i by simpa [Value.SemEq] using hs.symm]
    | bool _ => simp [Value.SemEq] at hs
    | setOfInt _ => simp [Value.SemEq] at hs
    | array _ => simp [Value.SemEq] at hs

theorem ValueCorr.boolOnly {b : Bool} {w : Value} (h : ValueCorr (.bool b) w) :
    w = .bool b := by
  cases h with
  | eq => rfl
  | semEq hs =>
    cases w with
    | bool c => rw [show c = b by simpa [Value.SemEq] using hs.symm]
    | int _ => simp [Value.SemEq] at hs
    | setOfInt _ => simp [Value.SemEq] at hs
    | array _ => simp [Value.SemEq] at hs

theorem ValueCorr.setOnly {s : IntSetValue} {w : Value}
    (h : ValueCorr (.setOfInt s) w) :
    ∃ t, w = .setOfInt t ∧ ∀ i, s.Contains i ↔ t.Contains i := by
  cases h with
  | eq => exact ⟨s, rfl, fun i => Iff.rfl⟩
  | semEq hs =>
    cases w with
    | setOfInt t => exact ⟨t, rfl, hs⟩
    | bool _ => simp [Value.SemEq] at hs
    | int _ => simp [Value.SemEq] at hs
    | array _ => simp [Value.SemEq] at hs

theorem ValueCorr.arrayOnly {xs : List Value} {w : Value}
    (h : ValueCorr (.array xs) w) : w = .array xs := by
  cases h with
  | eq => rfl
  | semEq hs => cases w <;> simp [Value.SemEq] at hs

/-! ## Semantic congruence of set operations -/

/-- Extensional equality of integer sets. -/
def SetCorr (s t : IntSetValue) : Prop := ∀ i, s.Contains i ↔ t.Contains i

/-- The sorted element list is sorted for `≤`. -/
theorem sortElems_pairwise_le (s : IntSetValue) :
    s.sortElems.Pairwise (fun a b => a ≤ b) := by
  cases s with
  | enumeration xs =>
      show (xs.eraseDups.mergeSort (fun a b => decide (a ≤ b))).Pairwise (fun a b => a ≤ b)
      exact (List.pairwise_mergeSort
        (le := fun a b : Int => decide (a ≤ b))
        (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
        (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _).imp
        (fun {a b} h => by simpa using h)
  | interval lo hi =>
      show (if hi < lo then [] else
        List.map (fun k : Nat => lo + (k : Int))
          (List.range ((hi - lo + 1).toNat))).Pairwise (fun a b => a ≤ b)
      split
      · exact List.Pairwise.nil
      · exact (List.Pairwise.map (fun k : Nat => lo + (k : Int))
          (fun a b hab => by omega) List.pairwise_lt_range).imp
          (fun {a b} h => Int.le_of_lt h)

/-- Semantically equal sets have the same canonical sorted element list. -/
theorem sortElems_eq_of_contains {s t : IntSetValue}
    (h : ∀ i, s.Contains i ↔ t.Contains i) : s.sortElems = t.sortElems := by
  have hperm : s.sortElems.Perm t.sortElems := by
    rw [List.perm_ext_iff_of_nodup (sortElems_nodup_setValue s)
      (sortElems_nodup_setValue t)]
    intro x
    rw [mem_sortElems_setValue, mem_sortElems_setValue]
    exact h x
  exact List.Perm.eq_of_pairwise
    (le := fun a b => a ≤ b)
    (fun a b _ _ h1 h2 => Int.le_antisymm h1 h2)
    (sortElems_pairwise_le s) (sortElems_pairwise_le t) hperm

/-- Semantically equal sets have the same cardinality. -/
theorem card_eq_of_contains {s t : IntSetValue}
    (h : ∀ i, s.Contains i ↔ t.Contains i) : s.card = t.card := by
  rw [card_eq_sortElems_length_setValue s, card_eq_sortElems_length_setValue t,
    sortElems_eq_of_contains h]

theorem set_eq_contains_congr {s t u v : IntSetValue}
    (hs : SetCorr s t) (hu : SetCorr u v) :
    (∀ i, s.Contains i ↔ u.Contains i) ↔
      (∀ i, t.Contains i ↔ v.Contains i) := by
  constructor
  · intro h i
    exact (hs i).symm.trans ((h i).trans (hu i))
  · intro h i
    exact (hs i).trans ((h i).trans (hu i).symm)

theorem set_subset_contains_congr {s t u v : IntSetValue}
    (hs : SetCorr s t) (hu : SetCorr u v) :
    (∀ i, s.Contains i → u.Contains i) ↔
      (∀ i, t.Contains i → v.Contains i) := by
  constructor
  · intro h i ht
    exact (hu i).mp (h i ((hs i).mpr ht))
  · intro h i hs'
    exact (hu i).mpr (h i ((hs i).mp hs'))

theorem set_superset_contains_congr {s t u v : IntSetValue}
    (hs : SetCorr s t) (hu : SetCorr u v) :
    (∀ i, u.Contains i → s.Contains i) ↔
      (∀ i, v.Contains i → t.Contains i) := by
  constructor
  · intro h i ht
    exact (hs i).mp (h i ((hu i).mpr ht))
  · intro h i hu'
    exact (hs i).mpr (h i ((hu i).mp hu'))

theorem set_le_contains_congr {s t u v : IntSetValue}
    (hs : SetCorr s t) (hu : SetCorr u v) :
    listLexLe s.sortElems u.sortElems ↔
      listLexLe t.sortElems v.sortElems := by
  rw [sortElems_eq_of_contains hs, sortElems_eq_of_contains hu]

theorem set_lt_contains_congr {s t u v : IntSetValue}
    (hs : SetCorr s t) (hu : SetCorr u v) :
    listLexLt s.sortElems u.sortElems ↔
      listLexLt t.sortElems v.sortElems := by
  rw [sortElems_eq_of_contains hs, sortElems_eq_of_contains hu]

theorem set_union_contains_congr {s t u v w z : IntSetValue}
    (hs : SetCorr s t) (hu : SetCorr u v) (hw : SetCorr w z) :
    (∀ i, w.Contains i ↔ s.Contains i ∨ u.Contains i) ↔
      (∀ i, z.Contains i ↔ t.Contains i ∨ v.Contains i) := by
  constructor
  · intro h i
    exact (hw i).symm.trans (((h i).trans
      (or_congr (hs i) (hu i))))
  · intro h i
    exact (hw i).trans (((h i).trans
      (or_congr (hs i).symm (hu i).symm)))

theorem set_intersect_contains_congr {s t u v w z : IntSetValue}
    (hs : SetCorr s t) (hu : SetCorr u v) (hw : SetCorr w z) :
    (∀ i, w.Contains i ↔ s.Contains i ∧ u.Contains i) ↔
      (∀ i, z.Contains i ↔ t.Contains i ∧ v.Contains i) := by
  constructor
  · intro h i
    exact (hw i).symm.trans (((h i).trans
      (and_congr (hs i) (hu i))))
  · intro h i
    exact (hw i).trans (((h i).trans
      (and_congr (hs i).symm (hu i).symm)))

theorem set_diff_contains_congr {s t u v w z : IntSetValue}
    (hs : SetCorr s t) (hu : SetCorr u v) (hw : SetCorr w z) :
    (∀ i, w.Contains i ↔ s.Contains i ∧ ¬ u.Contains i) ↔
      (∀ i, z.Contains i ↔ t.Contains i ∧ ¬ v.Contains i) := by
  constructor
  · intro h i
    exact (hw i).symm.trans (((h i).trans
      (and_congr (hs i) (not_congr (hu i)))))
  · intro h i
    exact (hw i).trans (((h i).trans
      (and_congr (hs i).symm (not_congr (hu i).symm))))

theorem set_eq_point_congr {s t u v : IntSetValue}
    (hs : SetCorr s t) (hu : SetCorr u v) (i : Int) :
    (s.Contains i ↔ u.Contains i) ↔ (t.Contains i ↔ v.Contains i) := by
  constructor
  · intro h
    exact (hs i).symm.trans (h.trans (hu i))
  · intro h
    exact (hs i).trans (h.trans (hu i).symm)

theorem set_symdiff_contains_congr {s t u v w z : IntSetValue}
    (hs : SetCorr s t) (hu : SetCorr u v) (hw : SetCorr w z) :
    (∀ i, w.Contains i ↔ ¬ (s.Contains i ↔ u.Contains i)) ↔
      (∀ i, z.Contains i ↔ ¬ (t.Contains i ↔ v.Contains i)) := by
  constructor
  · intro h i
    exact (hw i).symm.trans ((h i).trans
      (not_congr (set_eq_point_congr hs hu i)))
  · intro h i
    exact (hw i).trans ((h i).trans
      (not_congr (set_eq_point_congr hs hu i).symm))


/-- Congruence of a reified relation in its Boolean result. -/
theorem reif_congr {P Q : Prop} (r : Bool) (h : P ↔ Q) :
    ((r = true ∧ P) ∨ (r = false ∧ ¬ P)) ↔
      ((r = true ∧ Q) ∨ (r = false ∧ ¬ Q)) := by
  rw [h]

theorem setElement_result_congr {v e e' : IntSetValue} (he : SetCorr e e') :
    (∀ j, v.Contains j ↔ e.Contains j) ↔
      (∀ j, v.Contains j ↔ e'.Contains j) := by
  constructor
  · intro h j
    exact (h j).trans (he j)
  · intro h j
    exact (h j).trans (he j).symm

theorem setElement_body_congr {xs ys : List Value} (h : ListCorr xs ys)
    {i : Int} {e e' : IntSetValue} (he : SetCorr e e') :
    (match valuesGet1 xs i with
      | some (.setOfInt v) => ∀ j, v.Contains j ↔ e.Contains j
      | _ => False) ↔
    (match valuesGet1 ys i with
      | some (.setOfInt w) => ∀ j, w.Contains j ↔ e'.Contains j
      | _ => False) := by
  cases hg : valuesGet1 ys i with
  | none =>
      have hnone : valuesGet1 xs i = none := by
        cases hv : valuesGet1 xs i with
        | none => rfl
        | some v =>
            obtain ⟨w, hw, _⟩ := listCorr_valuesGet1 (listCorr_sym h) hv
            rw [hg] at hw
            cases hw
      simp [hnone, hg]
  | some w =>
      obtain ⟨v, hv, hvw⟩ := listCorr_valuesGet1 h hg
      simp only [hv, hg]
      cases v with
      | setOfInt s =>
          obtain ⟨t, rfl, ht⟩ := ValueCorr.setOnly hvw
          constructor
          · intro hh j
            exact (ht j).symm.trans ((hh j).trans (he j))
          · intro hh j
            exact (ht j).trans ((hh j).trans (he j).symm)
      | int a =>
          have hw : w = .int a := ValueCorr.intOnly hvw
          subst hw
          simp
      | bool b =>
          have hw : w = .bool b := ValueCorr.boolOnly hvw
          subst hw
          simp
      | array as =>
          have hw : w = .array as := ValueCorr.arrayOnly hvw
          subst hw
          simp

theorem stdInterp_setElement_congr_gen {i i' e e' : Value}
    {xs ys : List Value} (hi : ValueCorr i i') (he : ValueCorr e e')
    (h : ListCorr xs ys) :
    (match [i, .array xs, e] with
      | [.int ii, .array xss, .setOfInt ee] =>
          (match valuesGet1 xss ii with
            | some (.setOfInt v) => ∀ j, v.Contains j ↔ ee.Contains j
            | _ => False)
      | _ => False) ↔
    (match [i', .array ys, e'] with
      | [.int ii, .array yss, .setOfInt ee] =>
          (match valuesGet1 yss ii with
            | some (.setOfInt w) => ∀ j, w.Contains j ↔ ee.Contains j
            | _ => False)
      | _ => False) := by
  cases i with
  | int ii =>
      have hi' : i' = .int ii := ValueCorr.intOnly hi
      subst hi'
      cases e with
      | setOfInt ee =>
          obtain ⟨ee', rfl, hee⟩ := ValueCorr.setOnly he
          exact setElement_body_congr h hee
      | int z =>
          have he' : e' = .int z := ValueCorr.intOnly he
          subst he'
          simp
      | bool b =>
          have he' : e' = .bool b := ValueCorr.boolOnly he
          subst he'
          simp
      | array es =>
          have he' : e' = .array es := ValueCorr.arrayOnly he
          subst he'
          simp
  | bool b =>
      have hi' : i' = .bool b := ValueCorr.boolOnly hi
      subst hi'
      cases e with
      | setOfInt ee =>
          obtain ⟨ee', rfl, _⟩ := ValueCorr.setOnly he
          simp
      | int z =>
          have he' : e' = .int z := ValueCorr.intOnly he
          subst he'
          simp
      | bool c =>
          have he' : e' = .bool c := ValueCorr.boolOnly he
          subst he'
          simp
      | array es =>
          have he' : e' = .array es := ValueCorr.arrayOnly he
          subst he'
          simp
  | setOfInt s =>
      obtain ⟨t, rfl, _⟩ := ValueCorr.setOnly hi
      simp
  | array xs =>
      have hi' : i' = .array xs := ValueCorr.arrayOnly hi
      subst hi'
      simp

theorem stdInterp_setElement_congr {nm : String}
    (hn : nm = "array_set_element" ∨ nm = "array_var_set_element" ∨
      nm = "array_var_set_element_nonshifted")
    {i i' e e' : Value} {xs ys : List Value}
    (hi : ValueCorr i i') (he : ValueCorr e e') (h : ListCorr xs ys) :
    stdInterp (Ident.mk nm) [i, .array xs, e] ↔
      stdInterp (Ident.mk nm) [i', .array ys, e'] := by
  rcases hn with rfl | rfl | rfl <;>
    simp only [stdInterp] <;>
    exact stdInterp_setElement_congr_gen hi he h

theorem stdInterp_set_subset_congr {a a' b b' : Value}
    (ha : ValueCorr a a') (hb : ValueCorr b b') :
    stdInterp (Ident.mk "set_subset") [a, b] ↔
      stdInterp (Ident.mk "set_subset") [a', b'] := by
  simp only [stdInterp]
  cases a <;> cases b <;> cases a' <;> cases b' <;>
    rcases ha.semEq_or_eq with heq | ha <;> (try cases heq) <;>
    rcases hb.semEq_or_eq with heq | hb <;> (try cases heq) <;>
    simp_all [Value.SemEq]

theorem stdInterp_set_eq_congr {a a' b b' : Value}
    (ha : ValueCorr a a') (hb : ValueCorr b b') :
    stdInterp (Ident.mk "set_eq") [a, b] ↔
      stdInterp (Ident.mk "set_eq") [a', b'] := by
  simp only [stdInterp]
  cases a <;> cases b <;> cases a' <;> cases b' <;>
    rcases ha.semEq_or_eq with heq | ha <;> (try cases heq) <;>
    rcases hb.semEq_or_eq with heq | hb <;> (try cases heq) <;>
    simp_all [Value.SemEq]

theorem stdInterp_set_ne_congr {a a' b b' : Value}
    (ha : ValueCorr a a') (hb : ValueCorr b b') :
    stdInterp (Ident.mk "set_ne") [a, b] ↔
      stdInterp (Ident.mk "set_ne") [a', b'] := by
  simp only [stdInterp]
  cases a <;> cases b <;> cases a' <;> cases b' <;>
    rcases ha.semEq_or_eq with heq | ha <;> (try cases heq) <;>
    rcases hb.semEq_or_eq with heq | hb <;> (try cases heq) <;>
    simp_all [Value.SemEq]

theorem stdInterp_set_le_congr {a a' b b' : Value}
    (ha : ValueCorr a a') (hb : ValueCorr b b') :
    stdInterp (Ident.mk "set_le") [a, b] ↔
      stdInterp (Ident.mk "set_le") [a', b'] := by
  simp only [stdInterp]
  cases a <;> cases b <;> cases a' <;> cases b' <;>
    rcases ha.semEq_or_eq with heq | ha <;> (try cases heq) <;>
    rcases hb.semEq_or_eq with heq | hb <;> (try cases heq) <;>
    simp_all [Value.SemEq]
  all_goals
    first
    | rfl
    | exact set_le_contains_congr ha hb
    | exact set_le_contains_congr ha (fun i => Iff.rfl)
    | exact set_le_contains_congr (fun i => Iff.rfl) hb

theorem stdInterp_set_lt_congr {a a' b b' : Value}
    (ha : ValueCorr a a') (hb : ValueCorr b b') :
    stdInterp (Ident.mk "set_lt") [a, b] ↔
      stdInterp (Ident.mk "set_lt") [a', b'] := by
  simp only [stdInterp]
  cases a <;> cases b <;> cases a' <;> cases b' <;>
    rcases ha.semEq_or_eq with heq | ha <;> (try cases heq) <;>
    rcases hb.semEq_or_eq with heq | hb <;> (try cases heq) <;>
    simp_all [Value.SemEq]
  all_goals
    first
    | rfl
    | exact set_lt_contains_congr ha hb
    | exact set_lt_contains_congr ha (fun i => Iff.rfl)
    | exact set_lt_contains_congr (fun i => Iff.rfl) hb

theorem stdInterp_set_superset_congr {a a' b b' : Value}
    (ha : ValueCorr a a') (hb : ValueCorr b b') :
    stdInterp (Ident.mk "set_superset") [a, b] ↔
      stdInterp (Ident.mk "set_superset") [a', b'] := by
  simp only [stdInterp]
  cases a <;> cases b <;> cases a' <;> cases b' <;>
    rcases ha.semEq_or_eq with heq | ha <;> (try cases heq) <;>
    rcases hb.semEq_or_eq with heq | hb <;> (try cases heq) <;>
    simp_all [Value.SemEq]


theorem ArgCorr.valueOrArray {v w : Value} (h : ArgCorr v w) :
    ValueCorr v w ∨ ∃ xs ys, v = .array xs ∧ w = .array ys := by
  by_cases hv : ∃ xs, v = .array xs
  · obtain ⟨xs, rfl⟩ := hv
    cases w with
    | array ys => exact Or.inr ⟨xs, ys, rfl, rfl⟩
    | bool _ => exact Or.inl h
    | int _ => exact Or.inl h
    | setOfInt _ => exact Or.inl h
  · exact Or.inl (by
      cases v with
      | array _ => exact absurd ⟨_, rfl⟩ hv
      | bool _ => exact h
      | int _ => exact h
      | setOfInt _ => exact h)

theorem stdInterp_set_in_congr {i i' s s' : Value}
    (hi : ValueCorr i i') (hs : ValueCorr s s') :
    stdInterp (Ident.mk "set_in") [i, s] ↔
      stdInterp (Ident.mk "set_in") [i', s'] := by
  simp only [stdInterp]
  cases i with
  | int a =>
      have hi' : i' = .int a := ValueCorr.intOnly hi
      subst hi'
      cases s with
      | setOfInt u =>
          obtain ⟨v, rfl, hu⟩ := ValueCorr.setOnly hs
          exact ⟨fun h => (hu a).mp h, fun h => (hu a).mpr h⟩
      | int z => have hs' : s' = .int z := ValueCorr.intOnly hs; subst hs'; simp
      | bool b => have hs' : s' = .bool b := ValueCorr.boolOnly hs; subst hs'; simp
      | array es => have hs' : s' = .array es := ValueCorr.arrayOnly hs; subst hs'; simp
  | bool b => have hi' : i' = .bool b := ValueCorr.boolOnly hi; subst hi'; simp
  | setOfInt s0 =>
      obtain ⟨t, rfl, _⟩ := ValueCorr.setOnly hi
      simp
  | array es => have hi' : i' = .array es := ValueCorr.arrayOnly hi; subst hi'; simp

theorem stdInterp_dom_congr {i i' s s' : Value}
    (hi : ValueCorr i i') (hs : ValueCorr s s') :
    stdInterp (Ident.mk "dom") [i, s] ↔
      stdInterp (Ident.mk "dom") [i', s'] := by
  simp only [stdInterp]
  cases i with
  | int a =>
      have hi' : i' = .int a := ValueCorr.intOnly hi
      subst hi'
      cases s with
      | setOfInt u =>
          obtain ⟨v, rfl, hu⟩ := ValueCorr.setOnly hs
          exact ⟨fun h => (hu a).mp h, fun h => (hu a).mpr h⟩
      | int z => have hs' : s' = .int z := ValueCorr.intOnly hs; subst hs'; simp
      | bool b => have hs' : s' = .bool b := ValueCorr.boolOnly hs; subst hs'; simp
      | array es => have hs' : s' = .array es := ValueCorr.arrayOnly hs; subst hs'; simp
  | bool b => have hi' : i' = .bool b := ValueCorr.boolOnly hi; subst hi'; simp
  | setOfInt s0 =>
      obtain ⟨t, rfl, _⟩ := ValueCorr.setOnly hi
      simp
  | array es => have hi' : i' = .array es := ValueCorr.arrayOnly hi; subst hi'; simp

theorem stdInterp_set_in_reif_congr {i i' s s' r r' : Value}
    (hi : ValueCorr i i') (hs : ValueCorr s s') (hr : ValueCorr r r') :
    stdInterp (Ident.mk "set_in_reif") [i, s, r] ↔
      stdInterp (Ident.mk "set_in_reif") [i', s', r'] := by
  simp only [stdInterp]
  cases i with
  | int a =>
      have hi' : i' = .int a := ValueCorr.intOnly hi
      subst hi'
      cases s with
      | setOfInt u =>
          obtain ⟨v, rfl, hu⟩ := ValueCorr.setOnly hs
          cases r with
          | bool rb =>
              have hr' : r' = .bool rb := ValueCorr.boolOnly hr
              subst hr'
              exact reif_congr rb ⟨fun h => (hu a).mp h, fun h => (hu a).mpr h⟩
          | int z => have hr' : r' = .int z := ValueCorr.intOnly hr; subst hr'; simp
          | setOfInt z =>
              obtain ⟨t, rfl, _⟩ := ValueCorr.setOnly hr
              simp
          | array es => have hr' : r' = .array es := ValueCorr.arrayOnly hr; subst hr'; simp
      | int z => have hs' : s' = .int z := ValueCorr.intOnly hs; subst hs'; simp
      | bool b => have hs' : s' = .bool b := ValueCorr.boolOnly hs; subst hs'; simp
      | array es => have hs' : s' = .array es := ValueCorr.arrayOnly hs; subst hs'; simp
  | bool b => have hi' : i' = .bool b := ValueCorr.boolOnly hi; subst hi'; simp
  | setOfInt s0 =>
      obtain ⟨t, rfl, _⟩ := ValueCorr.setOnly hi
      simp
  | array es => have hi' : i' = .array es := ValueCorr.arrayOnly hi; subst hi'; simp

theorem stdInterp_set_card_congr {s s' n n' : Value}
    (hs : ValueCorr s s') (hn : ValueCorr n n') :
    stdInterp (Ident.mk "set_card") [s, n] ↔
      stdInterp (Ident.mk "set_card") [s', n'] := by
  simp only [stdInterp]
  cases s with
  | setOfInt u =>
      obtain ⟨v, rfl, hu⟩ := ValueCorr.setOnly hs
      cases n with
      | int m =>
          have hn' : n' = .int m := ValueCorr.intOnly hn
          subst hn'
          change m = u.card ↔ m = v.card
          rw [card_eq_of_contains hu]
      | bool b => have hn' : n' = .bool b := ValueCorr.boolOnly hn; subst hn'; simp
      | setOfInt z =>
          obtain ⟨t, rfl, _⟩ := ValueCorr.setOnly hn
          simp
      | array es => have hn' : n' = .array es := ValueCorr.arrayOnly hn; subst hn'; simp
  | int z => have hs' : s' = .int z := ValueCorr.intOnly hs; subst hs'; simp
  | bool b => have hs' : s' = .bool b := ValueCorr.boolOnly hs; subst hs'; simp
  | array es => have hs' : s' = .array es := ValueCorr.arrayOnly hs; subst hs'; simp

theorem stdInterp_set_eq_reif_congr {a a' b b' r r' : Value}
    (ha : ValueCorr a a') (hb : ValueCorr b b') (hr : ValueCorr r r') :
    stdInterp (Ident.mk "set_eq_reif") [a, b, r] ↔
      stdInterp (Ident.mk "set_eq_reif") [a', b', r'] := by
  simp only [stdInterp]
  cases a with
  | setOfInt s =>
      obtain ⟨t, rfl, hs⟩ := ValueCorr.setOnly ha
      cases b with
      | setOfInt u =>
          obtain ⟨v, rfl, hu⟩ := ValueCorr.setOnly hb
          cases r with
          | bool rb =>
              have hr' : r' = .bool rb := ValueCorr.boolOnly hr
              subst hr'
              exact reif_congr rb (set_eq_contains_congr hs hu)
          | int z => have hr' : r' = .int z := ValueCorr.intOnly hr; subst hr'; simp
          | setOfInt z =>
              obtain ⟨t, rfl, _⟩ := ValueCorr.setOnly hr
              simp
          | array es => have hr' : r' = .array es := ValueCorr.arrayOnly hr; subst hr'; simp
      | int z => have hb' : b' = .int z := ValueCorr.intOnly hb; subst hb'; simp
      | bool c => have hb' : b' = .bool c := ValueCorr.boolOnly hb; subst hb'; simp
      | array es => have hb' : b' = .array es := ValueCorr.arrayOnly hb; subst hb'; simp
  | int z => have ha' : a' = .int z := ValueCorr.intOnly ha; subst ha'; simp
  | bool c => have ha' : a' = .bool c := ValueCorr.boolOnly ha; subst ha'; simp
  | array es => have ha' : a' = .array es := ValueCorr.arrayOnly ha; subst ha'; simp

theorem stdInterp_set_ne_reif_congr {a a' b b' r r' : Value}
    (ha : ValueCorr a a') (hb : ValueCorr b b') (hr : ValueCorr r r') :
    stdInterp (Ident.mk "set_ne_reif") [a, b, r] ↔
      stdInterp (Ident.mk "set_ne_reif") [a', b', r'] := by
  simp only [stdInterp]
  cases a with
  | setOfInt s =>
      obtain ⟨t, rfl, hs⟩ := ValueCorr.setOnly ha
      cases b with
      | setOfInt u =>
          obtain ⟨v, rfl, hu⟩ := ValueCorr.setOnly hb
          cases r with
          | bool rb =>
              have hr' : r' = .bool rb := ValueCorr.boolOnly hr
              subst hr'
              simpa only [Classical.not_not] using reif_congr rb (not_congr (set_eq_contains_congr hs hu))
          | int z => have hr' : r' = .int z := ValueCorr.intOnly hr; subst hr'; simp
          | setOfInt z =>
              obtain ⟨t, rfl, _⟩ := ValueCorr.setOnly hr
              simp
          | array es => have hr' : r' = .array es := ValueCorr.arrayOnly hr; subst hr'; simp
      | int z => have hb' : b' = .int z := ValueCorr.intOnly hb; subst hb'; simp
      | bool c => have hb' : b' = .bool c := ValueCorr.boolOnly hb; subst hb'; simp
      | array es => have hb' : b' = .array es := ValueCorr.arrayOnly hb; subst hb'; simp
  | int z => have ha' : a' = .int z := ValueCorr.intOnly ha; subst ha'; simp
  | bool c => have ha' : a' = .bool c := ValueCorr.boolOnly ha; subst ha'; simp
  | array es => have ha' : a' = .array es := ValueCorr.arrayOnly ha; subst ha'; simp

theorem stdInterp_set_le_reif_congr {a a' b b' r r' : Value}
    (ha : ValueCorr a a') (hb : ValueCorr b b') (hr : ValueCorr r r') :
    stdInterp (Ident.mk "set_le_reif") [a, b, r] ↔
      stdInterp (Ident.mk "set_le_reif") [a', b', r'] := by
  simp only [stdInterp]
  cases a with
  | setOfInt s =>
      obtain ⟨t, rfl, hs⟩ := ValueCorr.setOnly ha
      cases b with
      | setOfInt u =>
          obtain ⟨v, rfl, hu⟩ := ValueCorr.setOnly hb
          cases r with
          | bool rb =>
              have hr' : r' = .bool rb := ValueCorr.boolOnly hr
              subst hr'
              exact reif_congr rb (set_le_contains_congr hs hu)
          | int z => have hr' : r' = .int z := ValueCorr.intOnly hr; subst hr'; simp
          | setOfInt z =>
              obtain ⟨t, rfl, _⟩ := ValueCorr.setOnly hr
              simp
          | array es => have hr' : r' = .array es := ValueCorr.arrayOnly hr; subst hr'; simp
      | int z => have hb' : b' = .int z := ValueCorr.intOnly hb; subst hb'; simp
      | bool c => have hb' : b' = .bool c := ValueCorr.boolOnly hb; subst hb'; simp
      | array es => have hb' : b' = .array es := ValueCorr.arrayOnly hb; subst hb'; simp
  | int z => have ha' : a' = .int z := ValueCorr.intOnly ha; subst ha'; simp
  | bool c => have ha' : a' = .bool c := ValueCorr.boolOnly ha; subst ha'; simp
  | array es => have ha' : a' = .array es := ValueCorr.arrayOnly ha; subst ha'; simp

theorem stdInterp_set_lt_reif_congr {a a' b b' r r' : Value}
    (ha : ValueCorr a a') (hb : ValueCorr b b') (hr : ValueCorr r r') :
    stdInterp (Ident.mk "set_lt_reif") [a, b, r] ↔
      stdInterp (Ident.mk "set_lt_reif") [a', b', r'] := by
  simp only [stdInterp]
  cases a with
  | setOfInt s =>
      obtain ⟨t, rfl, hs⟩ := ValueCorr.setOnly ha
      cases b with
      | setOfInt u =>
          obtain ⟨v, rfl, hu⟩ := ValueCorr.setOnly hb
          cases r with
          | bool rb =>
              have hr' : r' = .bool rb := ValueCorr.boolOnly hr
              subst hr'
              exact reif_congr rb (set_lt_contains_congr hs hu)
          | int z => have hr' : r' = .int z := ValueCorr.intOnly hr; subst hr'; simp
          | setOfInt z =>
              obtain ⟨t, rfl, _⟩ := ValueCorr.setOnly hr
              simp
          | array es => have hr' : r' = .array es := ValueCorr.arrayOnly hr; subst hr'; simp
      | int z => have hb' : b' = .int z := ValueCorr.intOnly hb; subst hb'; simp
      | bool c => have hb' : b' = .bool c := ValueCorr.boolOnly hb; subst hb'; simp
      | array es => have hb' : b' = .array es := ValueCorr.arrayOnly hb; subst hb'; simp
  | int z => have ha' : a' = .int z := ValueCorr.intOnly ha; subst ha'; simp
  | bool c => have ha' : a' = .bool c := ValueCorr.boolOnly ha; subst ha'; simp
  | array es => have ha' : a' = .array es := ValueCorr.arrayOnly ha; subst ha'; simp

theorem stdInterp_set_subset_reif_congr {a a' b b' r r' : Value}
    (ha : ValueCorr a a') (hb : ValueCorr b b') (hr : ValueCorr r r') :
    stdInterp (Ident.mk "set_subset_reif") [a, b, r] ↔
      stdInterp (Ident.mk "set_subset_reif") [a', b', r'] := by
  simp only [stdInterp]
  cases a with
  | setOfInt s =>
      obtain ⟨t, rfl, hs⟩ := ValueCorr.setOnly ha
      cases b with
      | setOfInt u =>
          obtain ⟨v, rfl, hu⟩ := ValueCorr.setOnly hb
          cases r with
          | bool rb =>
              have hr' : r' = .bool rb := ValueCorr.boolOnly hr
              subst hr'
              exact reif_congr rb (set_subset_contains_congr hs hu)
          | int z => have hr' : r' = .int z := ValueCorr.intOnly hr; subst hr'; simp
          | setOfInt z =>
              obtain ⟨t, rfl, _⟩ := ValueCorr.setOnly hr
              simp
          | array es => have hr' : r' = .array es := ValueCorr.arrayOnly hr; subst hr'; simp
      | int z => have hb' : b' = .int z := ValueCorr.intOnly hb; subst hb'; simp
      | bool c => have hb' : b' = .bool c := ValueCorr.boolOnly hb; subst hb'; simp
      | array es => have hb' : b' = .array es := ValueCorr.arrayOnly hb; subst hb'; simp
  | int z => have ha' : a' = .int z := ValueCorr.intOnly ha; subst ha'; simp
  | bool c => have ha' : a' = .bool c := ValueCorr.boolOnly ha; subst ha'; simp
  | array es => have ha' : a' = .array es := ValueCorr.arrayOnly ha; subst ha'; simp

theorem stdInterp_set_superset_reif_congr {a a' b b' r r' : Value}
    (ha : ValueCorr a a') (hb : ValueCorr b b') (hr : ValueCorr r r') :
    stdInterp (Ident.mk "set_superset_reif") [a, b, r] ↔
      stdInterp (Ident.mk "set_superset_reif") [a', b', r'] := by
  simp only [stdInterp]
  cases a with
  | setOfInt s =>
      obtain ⟨t, rfl, hs⟩ := ValueCorr.setOnly ha
      cases b with
      | setOfInt u =>
          obtain ⟨v, rfl, hu⟩ := ValueCorr.setOnly hb
          cases r with
          | bool rb =>
              have hr' : r' = .bool rb := ValueCorr.boolOnly hr
              subst hr'
              exact reif_congr rb (set_superset_contains_congr hs hu)
          | int z => have hr' : r' = .int z := ValueCorr.intOnly hr; subst hr'; simp
          | setOfInt z =>
              obtain ⟨t, rfl, _⟩ := ValueCorr.setOnly hr
              simp
          | array es => have hr' : r' = .array es := ValueCorr.arrayOnly hr; subst hr'; simp
      | int z => have hb' : b' = .int z := ValueCorr.intOnly hb; subst hb'; simp
      | bool c => have hb' : b' = .bool c := ValueCorr.boolOnly hb; subst hb'; simp
      | array es => have hb' : b' = .array es := ValueCorr.arrayOnly hb; subst hb'; simp
  | int z => have ha' : a' = .int z := ValueCorr.intOnly ha; subst ha'; simp
  | bool c => have ha' : a' = .bool c := ValueCorr.boolOnly ha; subst ha'; simp
  | array es => have ha' : a' = .array es := ValueCorr.arrayOnly ha; subst ha'; simp

theorem stdInterp_set_union_congr {a a' b b' c c' : Value}
    (ha : ValueCorr a a') (hb : ValueCorr b b') (hc : ValueCorr c c') :
    stdInterp (Ident.mk "set_union") [a, b, c] ↔
      stdInterp (Ident.mk "set_union") [a', b', c'] := by
  simp only [stdInterp]
  cases a with
  | setOfInt s =>
      obtain ⟨t, rfl, hs⟩ := ValueCorr.setOnly ha
      cases b with
      | setOfInt u =>
          obtain ⟨v, rfl, hu⟩ := ValueCorr.setOnly hb
          cases c with
          | setOfInt w =>
              obtain ⟨z, rfl, hw⟩ := ValueCorr.setOnly hc
              exact set_union_contains_congr hs hu hw
          | int z => have hc' : c' = .int z := ValueCorr.intOnly hc; subst hc'; simp
          | bool rb => have hc' : c' = .bool rb := ValueCorr.boolOnly hc; subst hc'; simp
          | array es => have hc' : c' = .array es := ValueCorr.arrayOnly hc; subst hc'; simp
      | int z => have hb' : b' = .int z := ValueCorr.intOnly hb; subst hb'; simp
      | bool rb => have hb' : b' = .bool rb := ValueCorr.boolOnly hb; subst hb'; simp
      | array es => have hb' : b' = .array es := ValueCorr.arrayOnly hb; subst hb'; simp
  | int z => have ha' : a' = .int z := ValueCorr.intOnly ha; subst ha'; simp
  | bool rb => have ha' : a' = .bool rb := ValueCorr.boolOnly ha; subst ha'; simp
  | array es => have ha' : a' = .array es := ValueCorr.arrayOnly ha; subst ha'; simp

theorem stdInterp_set_intersect_congr {a a' b b' c c' : Value}
    (ha : ValueCorr a a') (hb : ValueCorr b b') (hc : ValueCorr c c') :
    stdInterp (Ident.mk "set_intersect") [a, b, c] ↔
      stdInterp (Ident.mk "set_intersect") [a', b', c'] := by
  simp only [stdInterp]
  cases a with
  | setOfInt s =>
      obtain ⟨t, rfl, hs⟩ := ValueCorr.setOnly ha
      cases b with
      | setOfInt u =>
          obtain ⟨v, rfl, hu⟩ := ValueCorr.setOnly hb
          cases c with
          | setOfInt w =>
              obtain ⟨z, rfl, hw⟩ := ValueCorr.setOnly hc
              exact set_intersect_contains_congr hs hu hw
          | int z => have hc' : c' = .int z := ValueCorr.intOnly hc; subst hc'; simp
          | bool rb => have hc' : c' = .bool rb := ValueCorr.boolOnly hc; subst hc'; simp
          | array es => have hc' : c' = .array es := ValueCorr.arrayOnly hc; subst hc'; simp
      | int z => have hb' : b' = .int z := ValueCorr.intOnly hb; subst hb'; simp
      | bool rb => have hb' : b' = .bool rb := ValueCorr.boolOnly hb; subst hb'; simp
      | array es => have hb' : b' = .array es := ValueCorr.arrayOnly hb; subst hb'; simp
  | int z => have ha' : a' = .int z := ValueCorr.intOnly ha; subst ha'; simp
  | bool rb => have ha' : a' = .bool rb := ValueCorr.boolOnly ha; subst ha'; simp
  | array es => have ha' : a' = .array es := ValueCorr.arrayOnly ha; subst ha'; simp

theorem stdInterp_set_diff_congr {a a' b b' c c' : Value}
    (ha : ValueCorr a a') (hb : ValueCorr b b') (hc : ValueCorr c c') :
    stdInterp (Ident.mk "set_diff") [a, b, c] ↔
      stdInterp (Ident.mk "set_diff") [a', b', c'] := by
  simp only [stdInterp]
  cases a with
  | setOfInt s =>
      obtain ⟨t, rfl, hs⟩ := ValueCorr.setOnly ha
      cases b with
      | setOfInt u =>
          obtain ⟨v, rfl, hu⟩ := ValueCorr.setOnly hb
          cases c with
          | setOfInt w =>
              obtain ⟨z, rfl, hw⟩ := ValueCorr.setOnly hc
              exact set_diff_contains_congr hs hu hw
          | int z => have hc' : c' = .int z := ValueCorr.intOnly hc; subst hc'; simp
          | bool rb => have hc' : c' = .bool rb := ValueCorr.boolOnly hc; subst hc'; simp
          | array es => have hc' : c' = .array es := ValueCorr.arrayOnly hc; subst hc'; simp
      | int z => have hb' : b' = .int z := ValueCorr.intOnly hb; subst hb'; simp
      | bool rb => have hb' : b' = .bool rb := ValueCorr.boolOnly hb; subst hb'; simp
      | array es => have hb' : b' = .array es := ValueCorr.arrayOnly hb; subst hb'; simp
  | int z => have ha' : a' = .int z := ValueCorr.intOnly ha; subst ha'; simp
  | bool rb => have ha' : a' = .bool rb := ValueCorr.boolOnly ha; subst ha'; simp
  | array es => have ha' : a' = .array es := ValueCorr.arrayOnly ha; subst ha'; simp

theorem stdInterp_set_symdiff_congr {a a' b b' c c' : Value}
    (ha : ValueCorr a a') (hb : ValueCorr b b') (hc : ValueCorr c c') :
    stdInterp (Ident.mk "set_symdiff") [a, b, c] ↔
      stdInterp (Ident.mk "set_symdiff") [a', b', c'] := by
  simp only [stdInterp]
  cases a with
  | setOfInt s =>
      obtain ⟨t, rfl, hs⟩ := ValueCorr.setOnly ha
      cases b with
      | setOfInt u =>
          obtain ⟨v, rfl, hu⟩ := ValueCorr.setOnly hb
          cases c with
          | setOfInt w =>
              obtain ⟨z, rfl, hw⟩ := ValueCorr.setOnly hc
              exact set_symdiff_contains_congr hs hu hw
          | int z => have hc' : c' = .int z := ValueCorr.intOnly hc; subst hc'; simp
          | bool rb => have hc' : c' = .bool rb := ValueCorr.boolOnly hc; subst hc'; simp
          | array es => have hc' : c' = .array es := ValueCorr.arrayOnly hc; subst hc'; simp
      | int z => have hb' : b' = .int z := ValueCorr.intOnly hb; subst hb'; simp
      | bool rb => have hb' : b' = .bool rb := ValueCorr.boolOnly hb; subst hb'; simp
      | array es => have hb' : b' = .array es := ValueCorr.arrayOnly hb; subst hb'; simp
  | int z => have ha' : a' = .int z := ValueCorr.intOnly ha; subst ha'; simp
  | bool rb => have ha' : a' = .bool rb := ValueCorr.boolOnly ha; subst ha'; simp
  | array es => have ha' : a' = .array es := ValueCorr.arrayOnly ha; subst ha'; simp


theorem ArgCorr.arrayCorr {xs : List Value} {w : Value}
    (h : ArgCorr (.array xs) w) :
    ∃ ys, w = .array ys ∧ ListCorr xs ys := by
  cases w with
  | array ys => exact ⟨ys, rfl, h⟩
  | bool b => cases h with | semEq hs => cases hs
  | int i => cases h with | semEq hs => cases hs
  | setOfInt s => cases h with | semEq hs => cases hs

theorem ArgCorr.toValueCorr {v w : Value} (h : ArgCorr v w)
    (hv : ∀ xs, v ≠ .array xs) : ValueCorr v w := by
  rcases ArgCorr.valueOrArray h with h' | ⟨xs, ys, heq, _⟩
  · exact h'
  · exact absurd heq (hv xs)

set_option maxHeartbeats 4000000 in
theorem stdInterp_extensional_congr {n : String} (hn : setExtensionalB n = true)
    (args args' : List Value) (h : Forall2 ArgCorr args args') :
    stdInterp (Ident.mk n) args ↔ stdInterp (Ident.mk n) args' := by
  simp [setExtensionalB, setExtensionalNames] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- set_in
    have hfalse1 : ∀ (b : Value) (xs : List Value),
        stdInterp (Ident.mk "set_in") [.array xs, b] = False := by
      intro b xs
      rfl
    have hfalse2 : ∀ (a : Value) (xs : List Value),
        stdInterp (Ident.mk "set_in") [a, .array xs] = False := by
      intro a xs
      cases a <;> rfl
    cases args with
    | nil =>
        cases args' with
        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons x1 t1 =>
            cases t1 with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x2 t2 =>
                cases t2 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x3 t3 =>
                    cases t3 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
    | cons a as =>
        cases as with
        | nil =>
            cases args' with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x1 t1 =>
                cases t1 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x2 t2 =>
                    cases t2 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x3 t3 =>
                        cases t3 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons b bs =>
            cases bs with
            | cons c cs =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x1 t1 =>
                    cases t1 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x2 t2 =>
                        cases t2 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x3 t3 =>
                            cases t3 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | nil =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons a' as' =>
                    cases as' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons b' bs' =>
                        cases bs' with
                        | cons c cs => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | nil =>
                            obtain ⟨ha, hb, -⟩ := h
                            rcases ArgCorr.valueOrArray ha with ha | ⟨xs, ys, rfl, rfl⟩
                            · rcases ArgCorr.valueOrArray hb with hb | ⟨xs, ys, rfl, rfl⟩
                              · exact stdInterp_set_in_congr ha hb
                              · rw [hfalse2 a xs, hfalse2 a' ys]
                            · rw [hfalse1 b xs, hfalse1 b' ys]
  · -- set_in_reif
    have hfalse1 : ∀ (b r : Value) (xs : List Value),
        stdInterp (Ident.mk "set_in_reif") [.array xs, b, r] = False := by
      intro b r xs
      rfl
    have hfalse2 : ∀ (a r : Value) (xs : List Value),
        stdInterp (Ident.mk "set_in_reif") [a, .array xs, r] = False := by
      intro a r xs
      cases a <;> rfl
    have hfalse3 : ∀ (a b : Value) (xs : List Value),
        stdInterp (Ident.mk "set_in_reif") [a, b, .array xs] = False := by
      intro a b xs
      cases a <;> cases b <;> rfl
    cases args with
    | nil =>
        cases args' with
        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons x1 t1 =>
            cases t1 with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x2 t2 =>
                cases t2 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x3 t3 =>
                    cases t3 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
    | cons a as =>
        cases as with
        | nil =>
            cases args' with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x1 t1 =>
                cases t1 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x2 t2 =>
                    cases t2 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x3 t3 =>
                        cases t3 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons b bs =>
            cases bs with
            | nil =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x1 t1 =>
                    cases t1 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x2 t2 =>
                        cases t2 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x3 t3 =>
                            cases t3 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons c cs =>
                cases cs with
                | cons d ds =>
                    cases args' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x1 t1 =>
                        cases t1 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x2 t2 =>
                            cases t2 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x3 t3 =>
                                cases t3 with
                                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                                | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | nil =>
                    cases args' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons a' as' =>
                        cases as' with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons b' bs' =>
                            cases bs' with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons c' cs' =>
                                cases cs' with
                                | cons d' ds' => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                                | nil =>
                                    obtain ⟨ha, hb, hr, -⟩ := h
                                    rcases ArgCorr.valueOrArray ha with ha | ⟨xs, ys, rfl, rfl⟩
                                    · rcases ArgCorr.valueOrArray hb with hb | ⟨xs, ys, rfl, rfl⟩
                                      · rcases ArgCorr.valueOrArray hr with hr | ⟨xs, ys, rfl, rfl⟩
                                        · exact stdInterp_set_in_reif_congr ha hb hr
                                        · rw [hfalse3 a b xs, hfalse3 a' b' ys]
                                      · rw [hfalse2 a c xs, hfalse2 a' c' ys]
                                    · rw [hfalse1 b c xs, hfalse1 b' c' ys]
  · -- dom
    have hfalse1 : ∀ (b : Value) (xs : List Value),
        stdInterp (Ident.mk "dom") [.array xs, b] = False := by
      intro b xs
      rfl
    have hfalse2 : ∀ (a : Value) (xs : List Value),
        stdInterp (Ident.mk "dom") [a, .array xs] = False := by
      intro a xs
      cases a <;> rfl
    cases args with
    | nil =>
        cases args' with
        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons x1 t1 =>
            cases t1 with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x2 t2 =>
                cases t2 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x3 t3 =>
                    cases t3 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
    | cons a as =>
        cases as with
        | nil =>
            cases args' with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x1 t1 =>
                cases t1 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x2 t2 =>
                    cases t2 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x3 t3 =>
                        cases t3 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons b bs =>
            cases bs with
            | cons c cs =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x1 t1 =>
                    cases t1 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x2 t2 =>
                        cases t2 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x3 t3 =>
                            cases t3 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | nil =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons a' as' =>
                    cases as' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons b' bs' =>
                        cases bs' with
                        | cons c cs => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | nil =>
                            obtain ⟨ha, hb, -⟩ := h
                            rcases ArgCorr.valueOrArray ha with ha | ⟨xs, ys, rfl, rfl⟩
                            · rcases ArgCorr.valueOrArray hb with hb | ⟨xs, ys, rfl, rfl⟩
                              · exact stdInterp_dom_congr ha hb
                              · rw [hfalse2 a xs, hfalse2 a' ys]
                            · rw [hfalse1 b xs, hfalse1 b' ys]
  · -- set_card
    have hfalse1 : ∀ (b : Value) (xs : List Value),
        stdInterp (Ident.mk "set_card") [.array xs, b] = False := by
      intro b xs
      rfl
    have hfalse2 : ∀ (a : Value) (xs : List Value),
        stdInterp (Ident.mk "set_card") [a, .array xs] = False := by
      intro a xs
      cases a <;> rfl
    cases args with
    | nil =>
        cases args' with
        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons x1 t1 =>
            cases t1 with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x2 t2 =>
                cases t2 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x3 t3 =>
                    cases t3 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
    | cons a as =>
        cases as with
        | nil =>
            cases args' with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x1 t1 =>
                cases t1 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x2 t2 =>
                    cases t2 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x3 t3 =>
                        cases t3 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons b bs =>
            cases bs with
            | cons c cs =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x1 t1 =>
                    cases t1 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x2 t2 =>
                        cases t2 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x3 t3 =>
                            cases t3 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | nil =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons a' as' =>
                    cases as' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons b' bs' =>
                        cases bs' with
                        | cons c cs => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | nil =>
                            obtain ⟨ha, hb, -⟩ := h
                            rcases ArgCorr.valueOrArray ha with ha | ⟨xs, ys, rfl, rfl⟩
                            · rcases ArgCorr.valueOrArray hb with hb | ⟨xs, ys, rfl, rfl⟩
                              · exact stdInterp_set_card_congr ha hb
                              · rw [hfalse2 a xs, hfalse2 a' ys]
                            · rw [hfalse1 b xs, hfalse1 b' ys]
  · -- set_eq
    have hfalse1 : ∀ (b : Value) (xs : List Value),
        stdInterp (Ident.mk "set_eq") [.array xs, b] = False := by
      intro b xs
      rfl
    have hfalse2 : ∀ (a : Value) (xs : List Value),
        stdInterp (Ident.mk "set_eq") [a, .array xs] = False := by
      intro a xs
      cases a <;> rfl
    cases args with
    | nil =>
        cases args' with
        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons x1 t1 =>
            cases t1 with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x2 t2 =>
                cases t2 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x3 t3 =>
                    cases t3 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
    | cons a as =>
        cases as with
        | nil =>
            cases args' with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x1 t1 =>
                cases t1 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x2 t2 =>
                    cases t2 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x3 t3 =>
                        cases t3 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons b bs =>
            cases bs with
            | cons c cs =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x1 t1 =>
                    cases t1 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x2 t2 =>
                        cases t2 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x3 t3 =>
                            cases t3 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | nil =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons a' as' =>
                    cases as' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons b' bs' =>
                        cases bs' with
                        | cons c cs => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | nil =>
                            obtain ⟨ha, hb, -⟩ := h
                            rcases ArgCorr.valueOrArray ha with ha | ⟨xs, ys, rfl, rfl⟩
                            · rcases ArgCorr.valueOrArray hb with hb | ⟨xs, ys, rfl, rfl⟩
                              · exact stdInterp_set_eq_congr ha hb
                              · rw [hfalse2 a xs, hfalse2 a' ys]
                            · rw [hfalse1 b xs, hfalse1 b' ys]
  · -- set_eq_reif
    have hfalse1 : ∀ (b r : Value) (xs : List Value),
        stdInterp (Ident.mk "set_eq_reif") [.array xs, b, r] = False := by
      intro b r xs
      rfl
    have hfalse2 : ∀ (a r : Value) (xs : List Value),
        stdInterp (Ident.mk "set_eq_reif") [a, .array xs, r] = False := by
      intro a r xs
      cases a <;> rfl
    have hfalse3 : ∀ (a b : Value) (xs : List Value),
        stdInterp (Ident.mk "set_eq_reif") [a, b, .array xs] = False := by
      intro a b xs
      cases a <;> cases b <;> rfl
    cases args with
    | nil =>
        cases args' with
        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons x1 t1 =>
            cases t1 with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x2 t2 =>
                cases t2 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x3 t3 =>
                    cases t3 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
    | cons a as =>
        cases as with
        | nil =>
            cases args' with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x1 t1 =>
                cases t1 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x2 t2 =>
                    cases t2 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x3 t3 =>
                        cases t3 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons b bs =>
            cases bs with
            | nil =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x1 t1 =>
                    cases t1 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x2 t2 =>
                        cases t2 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x3 t3 =>
                            cases t3 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons c cs =>
                cases cs with
                | cons d ds =>
                    cases args' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x1 t1 =>
                        cases t1 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x2 t2 =>
                            cases t2 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x3 t3 =>
                                cases t3 with
                                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                                | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | nil =>
                    cases args' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons a' as' =>
                        cases as' with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons b' bs' =>
                            cases bs' with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons c' cs' =>
                                cases cs' with
                                | cons d' ds' => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                                | nil =>
                                    obtain ⟨ha, hb, hr, -⟩ := h
                                    rcases ArgCorr.valueOrArray ha with ha | ⟨xs, ys, rfl, rfl⟩
                                    · rcases ArgCorr.valueOrArray hb with hb | ⟨xs, ys, rfl, rfl⟩
                                      · rcases ArgCorr.valueOrArray hr with hr | ⟨xs, ys, rfl, rfl⟩
                                        · exact stdInterp_set_eq_reif_congr ha hb hr
                                        · rw [hfalse3 a b xs, hfalse3 a' b' ys]
                                      · rw [hfalse2 a c xs, hfalse2 a' c' ys]
                                    · rw [hfalse1 b c xs, hfalse1 b' c' ys]
  · -- set_ne
    have hfalse1 : ∀ (b : Value) (xs : List Value),
        stdInterp (Ident.mk "set_ne") [.array xs, b] = False := by
      intro b xs
      rfl
    have hfalse2 : ∀ (a : Value) (xs : List Value),
        stdInterp (Ident.mk "set_ne") [a, .array xs] = False := by
      intro a xs
      cases a <;> rfl
    cases args with
    | nil =>
        cases args' with
        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons x1 t1 =>
            cases t1 with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x2 t2 =>
                cases t2 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x3 t3 =>
                    cases t3 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
    | cons a as =>
        cases as with
        | nil =>
            cases args' with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x1 t1 =>
                cases t1 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x2 t2 =>
                    cases t2 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x3 t3 =>
                        cases t3 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons b bs =>
            cases bs with
            | cons c cs =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x1 t1 =>
                    cases t1 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x2 t2 =>
                        cases t2 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x3 t3 =>
                            cases t3 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | nil =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons a' as' =>
                    cases as' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons b' bs' =>
                        cases bs' with
                        | cons c cs => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | nil =>
                            obtain ⟨ha, hb, -⟩ := h
                            rcases ArgCorr.valueOrArray ha with ha | ⟨xs, ys, rfl, rfl⟩
                            · rcases ArgCorr.valueOrArray hb with hb | ⟨xs, ys, rfl, rfl⟩
                              · exact stdInterp_set_ne_congr ha hb
                              · rw [hfalse2 a xs, hfalse2 a' ys]
                            · rw [hfalse1 b xs, hfalse1 b' ys]
  · -- set_ne_reif
    have hfalse1 : ∀ (b r : Value) (xs : List Value),
        stdInterp (Ident.mk "set_ne_reif") [.array xs, b, r] = False := by
      intro b r xs
      rfl
    have hfalse2 : ∀ (a r : Value) (xs : List Value),
        stdInterp (Ident.mk "set_ne_reif") [a, .array xs, r] = False := by
      intro a r xs
      cases a <;> rfl
    have hfalse3 : ∀ (a b : Value) (xs : List Value),
        stdInterp (Ident.mk "set_ne_reif") [a, b, .array xs] = False := by
      intro a b xs
      cases a <;> cases b <;> rfl
    cases args with
    | nil =>
        cases args' with
        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons x1 t1 =>
            cases t1 with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x2 t2 =>
                cases t2 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x3 t3 =>
                    cases t3 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
    | cons a as =>
        cases as with
        | nil =>
            cases args' with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x1 t1 =>
                cases t1 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x2 t2 =>
                    cases t2 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x3 t3 =>
                        cases t3 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons b bs =>
            cases bs with
            | nil =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x1 t1 =>
                    cases t1 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x2 t2 =>
                        cases t2 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x3 t3 =>
                            cases t3 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons c cs =>
                cases cs with
                | cons d ds =>
                    cases args' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x1 t1 =>
                        cases t1 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x2 t2 =>
                            cases t2 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x3 t3 =>
                                cases t3 with
                                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                                | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | nil =>
                    cases args' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons a' as' =>
                        cases as' with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons b' bs' =>
                            cases bs' with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons c' cs' =>
                                cases cs' with
                                | cons d' ds' => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                                | nil =>
                                    obtain ⟨ha, hb, hr, -⟩ := h
                                    rcases ArgCorr.valueOrArray ha with ha | ⟨xs, ys, rfl, rfl⟩
                                    · rcases ArgCorr.valueOrArray hb with hb | ⟨xs, ys, rfl, rfl⟩
                                      · rcases ArgCorr.valueOrArray hr with hr | ⟨xs, ys, rfl, rfl⟩
                                        · exact stdInterp_set_ne_reif_congr ha hb hr
                                        · rw [hfalse3 a b xs, hfalse3 a' b' ys]
                                      · rw [hfalse2 a c xs, hfalse2 a' c' ys]
                                    · rw [hfalse1 b c xs, hfalse1 b' c' ys]
  · -- set_le
    have hfalse1 : ∀ (b : Value) (xs : List Value),
        stdInterp (Ident.mk "set_le") [.array xs, b] = False := by
      intro b xs
      rfl
    have hfalse2 : ∀ (a : Value) (xs : List Value),
        stdInterp (Ident.mk "set_le") [a, .array xs] = False := by
      intro a xs
      cases a <;> rfl
    cases args with
    | nil =>
        cases args' with
        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons x1 t1 =>
            cases t1 with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x2 t2 =>
                cases t2 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x3 t3 =>
                    cases t3 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
    | cons a as =>
        cases as with
        | nil =>
            cases args' with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x1 t1 =>
                cases t1 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x2 t2 =>
                    cases t2 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x3 t3 =>
                        cases t3 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons b bs =>
            cases bs with
            | cons c cs =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x1 t1 =>
                    cases t1 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x2 t2 =>
                        cases t2 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x3 t3 =>
                            cases t3 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | nil =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons a' as' =>
                    cases as' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons b' bs' =>
                        cases bs' with
                        | cons c cs => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | nil =>
                            obtain ⟨ha, hb, -⟩ := h
                            rcases ArgCorr.valueOrArray ha with ha | ⟨xs, ys, rfl, rfl⟩
                            · rcases ArgCorr.valueOrArray hb with hb | ⟨xs, ys, rfl, rfl⟩
                              · exact stdInterp_set_le_congr ha hb
                              · rw [hfalse2 a xs, hfalse2 a' ys]
                            · rw [hfalse1 b xs, hfalse1 b' ys]
  · -- set_le_reif
    have hfalse1 : ∀ (b r : Value) (xs : List Value),
        stdInterp (Ident.mk "set_le_reif") [.array xs, b, r] = False := by
      intro b r xs
      rfl
    have hfalse2 : ∀ (a r : Value) (xs : List Value),
        stdInterp (Ident.mk "set_le_reif") [a, .array xs, r] = False := by
      intro a r xs
      cases a <;> rfl
    have hfalse3 : ∀ (a b : Value) (xs : List Value),
        stdInterp (Ident.mk "set_le_reif") [a, b, .array xs] = False := by
      intro a b xs
      cases a <;> cases b <;> rfl
    cases args with
    | nil =>
        cases args' with
        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons x1 t1 =>
            cases t1 with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x2 t2 =>
                cases t2 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x3 t3 =>
                    cases t3 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
    | cons a as =>
        cases as with
        | nil =>
            cases args' with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x1 t1 =>
                cases t1 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x2 t2 =>
                    cases t2 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x3 t3 =>
                        cases t3 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons b bs =>
            cases bs with
            | nil =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x1 t1 =>
                    cases t1 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x2 t2 =>
                        cases t2 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x3 t3 =>
                            cases t3 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons c cs =>
                cases cs with
                | cons d ds =>
                    cases args' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x1 t1 =>
                        cases t1 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x2 t2 =>
                            cases t2 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x3 t3 =>
                                cases t3 with
                                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                                | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | nil =>
                    cases args' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons a' as' =>
                        cases as' with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons b' bs' =>
                            cases bs' with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons c' cs' =>
                                cases cs' with
                                | cons d' ds' => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                                | nil =>
                                    obtain ⟨ha, hb, hr, -⟩ := h
                                    rcases ArgCorr.valueOrArray ha with ha | ⟨xs, ys, rfl, rfl⟩
                                    · rcases ArgCorr.valueOrArray hb with hb | ⟨xs, ys, rfl, rfl⟩
                                      · rcases ArgCorr.valueOrArray hr with hr | ⟨xs, ys, rfl, rfl⟩
                                        · exact stdInterp_set_le_reif_congr ha hb hr
                                        · rw [hfalse3 a b xs, hfalse3 a' b' ys]
                                      · rw [hfalse2 a c xs, hfalse2 a' c' ys]
                                    · rw [hfalse1 b c xs, hfalse1 b' c' ys]
  · -- set_lt
    have hfalse1 : ∀ (b : Value) (xs : List Value),
        stdInterp (Ident.mk "set_lt") [.array xs, b] = False := by
      intro b xs
      rfl
    have hfalse2 : ∀ (a : Value) (xs : List Value),
        stdInterp (Ident.mk "set_lt") [a, .array xs] = False := by
      intro a xs
      cases a <;> rfl
    cases args with
    | nil =>
        cases args' with
        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons x1 t1 =>
            cases t1 with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x2 t2 =>
                cases t2 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x3 t3 =>
                    cases t3 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
    | cons a as =>
        cases as with
        | nil =>
            cases args' with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x1 t1 =>
                cases t1 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x2 t2 =>
                    cases t2 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x3 t3 =>
                        cases t3 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons b bs =>
            cases bs with
            | cons c cs =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x1 t1 =>
                    cases t1 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x2 t2 =>
                        cases t2 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x3 t3 =>
                            cases t3 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | nil =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons a' as' =>
                    cases as' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons b' bs' =>
                        cases bs' with
                        | cons c cs => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | nil =>
                            obtain ⟨ha, hb, -⟩ := h
                            rcases ArgCorr.valueOrArray ha with ha | ⟨xs, ys, rfl, rfl⟩
                            · rcases ArgCorr.valueOrArray hb with hb | ⟨xs, ys, rfl, rfl⟩
                              · exact stdInterp_set_lt_congr ha hb
                              · rw [hfalse2 a xs, hfalse2 a' ys]
                            · rw [hfalse1 b xs, hfalse1 b' ys]
  · -- set_lt_reif
    have hfalse1 : ∀ (b r : Value) (xs : List Value),
        stdInterp (Ident.mk "set_lt_reif") [.array xs, b, r] = False := by
      intro b r xs
      rfl
    have hfalse2 : ∀ (a r : Value) (xs : List Value),
        stdInterp (Ident.mk "set_lt_reif") [a, .array xs, r] = False := by
      intro a r xs
      cases a <;> rfl
    have hfalse3 : ∀ (a b : Value) (xs : List Value),
        stdInterp (Ident.mk "set_lt_reif") [a, b, .array xs] = False := by
      intro a b xs
      cases a <;> cases b <;> rfl
    cases args with
    | nil =>
        cases args' with
        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons x1 t1 =>
            cases t1 with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x2 t2 =>
                cases t2 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x3 t3 =>
                    cases t3 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
    | cons a as =>
        cases as with
        | nil =>
            cases args' with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x1 t1 =>
                cases t1 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x2 t2 =>
                    cases t2 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x3 t3 =>
                        cases t3 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons b bs =>
            cases bs with
            | nil =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x1 t1 =>
                    cases t1 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x2 t2 =>
                        cases t2 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x3 t3 =>
                            cases t3 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons c cs =>
                cases cs with
                | cons d ds =>
                    cases args' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x1 t1 =>
                        cases t1 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x2 t2 =>
                            cases t2 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x3 t3 =>
                                cases t3 with
                                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                                | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | nil =>
                    cases args' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons a' as' =>
                        cases as' with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons b' bs' =>
                            cases bs' with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons c' cs' =>
                                cases cs' with
                                | cons d' ds' => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                                | nil =>
                                    obtain ⟨ha, hb, hr, -⟩ := h
                                    rcases ArgCorr.valueOrArray ha with ha | ⟨xs, ys, rfl, rfl⟩
                                    · rcases ArgCorr.valueOrArray hb with hb | ⟨xs, ys, rfl, rfl⟩
                                      · rcases ArgCorr.valueOrArray hr with hr | ⟨xs, ys, rfl, rfl⟩
                                        · exact stdInterp_set_lt_reif_congr ha hb hr
                                        · rw [hfalse3 a b xs, hfalse3 a' b' ys]
                                      · rw [hfalse2 a c xs, hfalse2 a' c' ys]
                                    · rw [hfalse1 b c xs, hfalse1 b' c' ys]
  · -- set_subset
    have hfalse1 : ∀ (b : Value) (xs : List Value),
        stdInterp (Ident.mk "set_subset") [.array xs, b] = False := by
      intro b xs
      rfl
    have hfalse2 : ∀ (a : Value) (xs : List Value),
        stdInterp (Ident.mk "set_subset") [a, .array xs] = False := by
      intro a xs
      cases a <;> rfl
    cases args with
    | nil =>
        cases args' with
        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons x1 t1 =>
            cases t1 with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x2 t2 =>
                cases t2 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x3 t3 =>
                    cases t3 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
    | cons a as =>
        cases as with
        | nil =>
            cases args' with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x1 t1 =>
                cases t1 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x2 t2 =>
                    cases t2 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x3 t3 =>
                        cases t3 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons b bs =>
            cases bs with
            | cons c cs =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x1 t1 =>
                    cases t1 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x2 t2 =>
                        cases t2 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x3 t3 =>
                            cases t3 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | nil =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons a' as' =>
                    cases as' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons b' bs' =>
                        cases bs' with
                        | cons c cs => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | nil =>
                            obtain ⟨ha, hb, -⟩ := h
                            rcases ArgCorr.valueOrArray ha with ha | ⟨xs, ys, rfl, rfl⟩
                            · rcases ArgCorr.valueOrArray hb with hb | ⟨xs, ys, rfl, rfl⟩
                              · exact stdInterp_set_subset_congr ha hb
                              · rw [hfalse2 a xs, hfalse2 a' ys]
                            · rw [hfalse1 b xs, hfalse1 b' ys]
  · -- set_subset_reif
    have hfalse1 : ∀ (b r : Value) (xs : List Value),
        stdInterp (Ident.mk "set_subset_reif") [.array xs, b, r] = False := by
      intro b r xs
      rfl
    have hfalse2 : ∀ (a r : Value) (xs : List Value),
        stdInterp (Ident.mk "set_subset_reif") [a, .array xs, r] = False := by
      intro a r xs
      cases a <;> rfl
    have hfalse3 : ∀ (a b : Value) (xs : List Value),
        stdInterp (Ident.mk "set_subset_reif") [a, b, .array xs] = False := by
      intro a b xs
      cases a <;> cases b <;> rfl
    cases args with
    | nil =>
        cases args' with
        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons x1 t1 =>
            cases t1 with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x2 t2 =>
                cases t2 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x3 t3 =>
                    cases t3 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
    | cons a as =>
        cases as with
        | nil =>
            cases args' with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x1 t1 =>
                cases t1 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x2 t2 =>
                    cases t2 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x3 t3 =>
                        cases t3 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons b bs =>
            cases bs with
            | nil =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x1 t1 =>
                    cases t1 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x2 t2 =>
                        cases t2 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x3 t3 =>
                            cases t3 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons c cs =>
                cases cs with
                | cons d ds =>
                    cases args' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x1 t1 =>
                        cases t1 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x2 t2 =>
                            cases t2 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x3 t3 =>
                                cases t3 with
                                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                                | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | nil =>
                    cases args' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons a' as' =>
                        cases as' with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons b' bs' =>
                            cases bs' with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons c' cs' =>
                                cases cs' with
                                | cons d' ds' => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                                | nil =>
                                    obtain ⟨ha, hb, hr, -⟩ := h
                                    rcases ArgCorr.valueOrArray ha with ha | ⟨xs, ys, rfl, rfl⟩
                                    · rcases ArgCorr.valueOrArray hb with hb | ⟨xs, ys, rfl, rfl⟩
                                      · rcases ArgCorr.valueOrArray hr with hr | ⟨xs, ys, rfl, rfl⟩
                                        · exact stdInterp_set_subset_reif_congr ha hb hr
                                        · rw [hfalse3 a b xs, hfalse3 a' b' ys]
                                      · rw [hfalse2 a c xs, hfalse2 a' c' ys]
                                    · rw [hfalse1 b c xs, hfalse1 b' c' ys]
  · -- set_superset
    have hfalse1 : ∀ (b : Value) (xs : List Value),
        stdInterp (Ident.mk "set_superset") [.array xs, b] = False := by
      intro b xs
      rfl
    have hfalse2 : ∀ (a : Value) (xs : List Value),
        stdInterp (Ident.mk "set_superset") [a, .array xs] = False := by
      intro a xs
      cases a <;> rfl
    cases args with
    | nil =>
        cases args' with
        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons x1 t1 =>
            cases t1 with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x2 t2 =>
                cases t2 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x3 t3 =>
                    cases t3 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
    | cons a as =>
        cases as with
        | nil =>
            cases args' with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x1 t1 =>
                cases t1 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x2 t2 =>
                    cases t2 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x3 t3 =>
                        cases t3 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons b bs =>
            cases bs with
            | cons c cs =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x1 t1 =>
                    cases t1 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x2 t2 =>
                        cases t2 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x3 t3 =>
                            cases t3 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | nil =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons a' as' =>
                    cases as' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons b' bs' =>
                        cases bs' with
                        | cons c cs => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | nil =>
                            obtain ⟨ha, hb, -⟩ := h
                            rcases ArgCorr.valueOrArray ha with ha | ⟨xs, ys, rfl, rfl⟩
                            · rcases ArgCorr.valueOrArray hb with hb | ⟨xs, ys, rfl, rfl⟩
                              · exact stdInterp_set_superset_congr ha hb
                              · rw [hfalse2 a xs, hfalse2 a' ys]
                            · rw [hfalse1 b xs, hfalse1 b' ys]
  · -- set_superset_reif
    have hfalse1 : ∀ (b r : Value) (xs : List Value),
        stdInterp (Ident.mk "set_superset_reif") [.array xs, b, r] = False := by
      intro b r xs
      rfl
    have hfalse2 : ∀ (a r : Value) (xs : List Value),
        stdInterp (Ident.mk "set_superset_reif") [a, .array xs, r] = False := by
      intro a r xs
      cases a <;> rfl
    have hfalse3 : ∀ (a b : Value) (xs : List Value),
        stdInterp (Ident.mk "set_superset_reif") [a, b, .array xs] = False := by
      intro a b xs
      cases a <;> cases b <;> rfl
    cases args with
    | nil =>
        cases args' with
        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons x1 t1 =>
            cases t1 with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x2 t2 =>
                cases t2 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x3 t3 =>
                    cases t3 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
    | cons a as =>
        cases as with
        | nil =>
            cases args' with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x1 t1 =>
                cases t1 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x2 t2 =>
                    cases t2 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x3 t3 =>
                        cases t3 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons b bs =>
            cases bs with
            | nil =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x1 t1 =>
                    cases t1 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x2 t2 =>
                        cases t2 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x3 t3 =>
                            cases t3 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons c cs =>
                cases cs with
                | cons d ds =>
                    cases args' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x1 t1 =>
                        cases t1 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x2 t2 =>
                            cases t2 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x3 t3 =>
                                cases t3 with
                                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                                | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | nil =>
                    cases args' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons a' as' =>
                        cases as' with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons b' bs' =>
                            cases bs' with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons c' cs' =>
                                cases cs' with
                                | cons d' ds' => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                                | nil =>
                                    obtain ⟨ha, hb, hr, -⟩ := h
                                    rcases ArgCorr.valueOrArray ha with ha | ⟨xs, ys, rfl, rfl⟩
                                    · rcases ArgCorr.valueOrArray hb with hb | ⟨xs, ys, rfl, rfl⟩
                                      · rcases ArgCorr.valueOrArray hr with hr | ⟨xs, ys, rfl, rfl⟩
                                        · exact stdInterp_set_superset_reif_congr ha hb hr
                                        · rw [hfalse3 a b xs, hfalse3 a' b' ys]
                                      · rw [hfalse2 a c xs, hfalse2 a' c' ys]
                                    · rw [hfalse1 b c xs, hfalse1 b' c' ys]
  · -- set_union
    have hfalse1 : ∀ (b r : Value) (xs : List Value),
        stdInterp (Ident.mk "set_union") [.array xs, b, r] = False := by
      intro b r xs
      rfl
    have hfalse2 : ∀ (a r : Value) (xs : List Value),
        stdInterp (Ident.mk "set_union") [a, .array xs, r] = False := by
      intro a r xs
      cases a <;> rfl
    have hfalse3 : ∀ (a b : Value) (xs : List Value),
        stdInterp (Ident.mk "set_union") [a, b, .array xs] = False := by
      intro a b xs
      cases a <;> cases b <;> rfl
    cases args with
    | nil =>
        cases args' with
        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons x1 t1 =>
            cases t1 with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x2 t2 =>
                cases t2 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x3 t3 =>
                    cases t3 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
    | cons a as =>
        cases as with
        | nil =>
            cases args' with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x1 t1 =>
                cases t1 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x2 t2 =>
                    cases t2 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x3 t3 =>
                        cases t3 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons b bs =>
            cases bs with
            | nil =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x1 t1 =>
                    cases t1 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x2 t2 =>
                        cases t2 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x3 t3 =>
                            cases t3 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons c cs =>
                cases cs with
                | cons d ds =>
                    cases args' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x1 t1 =>
                        cases t1 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x2 t2 =>
                            cases t2 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x3 t3 =>
                                cases t3 with
                                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                                | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | nil =>
                    cases args' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons a' as' =>
                        cases as' with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons b' bs' =>
                            cases bs' with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons c' cs' =>
                                cases cs' with
                                | cons d' ds' => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                                | nil =>
                                    obtain ⟨ha, hb, hr, -⟩ := h
                                    rcases ArgCorr.valueOrArray ha with ha | ⟨xs, ys, rfl, rfl⟩
                                    · rcases ArgCorr.valueOrArray hb with hb | ⟨xs, ys, rfl, rfl⟩
                                      · rcases ArgCorr.valueOrArray hr with hr | ⟨xs, ys, rfl, rfl⟩
                                        · exact stdInterp_set_union_congr ha hb hr
                                        · rw [hfalse3 a b xs, hfalse3 a' b' ys]
                                      · rw [hfalse2 a c xs, hfalse2 a' c' ys]
                                    · rw [hfalse1 b c xs, hfalse1 b' c' ys]
  · -- set_intersect
    have hfalse1 : ∀ (b r : Value) (xs : List Value),
        stdInterp (Ident.mk "set_intersect") [.array xs, b, r] = False := by
      intro b r xs
      rfl
    have hfalse2 : ∀ (a r : Value) (xs : List Value),
        stdInterp (Ident.mk "set_intersect") [a, .array xs, r] = False := by
      intro a r xs
      cases a <;> rfl
    have hfalse3 : ∀ (a b : Value) (xs : List Value),
        stdInterp (Ident.mk "set_intersect") [a, b, .array xs] = False := by
      intro a b xs
      cases a <;> cases b <;> rfl
    cases args with
    | nil =>
        cases args' with
        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons x1 t1 =>
            cases t1 with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x2 t2 =>
                cases t2 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x3 t3 =>
                    cases t3 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
    | cons a as =>
        cases as with
        | nil =>
            cases args' with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x1 t1 =>
                cases t1 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x2 t2 =>
                    cases t2 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x3 t3 =>
                        cases t3 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons b bs =>
            cases bs with
            | nil =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x1 t1 =>
                    cases t1 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x2 t2 =>
                        cases t2 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x3 t3 =>
                            cases t3 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons c cs =>
                cases cs with
                | cons d ds =>
                    cases args' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x1 t1 =>
                        cases t1 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x2 t2 =>
                            cases t2 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x3 t3 =>
                                cases t3 with
                                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                                | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | nil =>
                    cases args' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons a' as' =>
                        cases as' with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons b' bs' =>
                            cases bs' with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons c' cs' =>
                                cases cs' with
                                | cons d' ds' => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                                | nil =>
                                    obtain ⟨ha, hb, hr, -⟩ := h
                                    rcases ArgCorr.valueOrArray ha with ha | ⟨xs, ys, rfl, rfl⟩
                                    · rcases ArgCorr.valueOrArray hb with hb | ⟨xs, ys, rfl, rfl⟩
                                      · rcases ArgCorr.valueOrArray hr with hr | ⟨xs, ys, rfl, rfl⟩
                                        · exact stdInterp_set_intersect_congr ha hb hr
                                        · rw [hfalse3 a b xs, hfalse3 a' b' ys]
                                      · rw [hfalse2 a c xs, hfalse2 a' c' ys]
                                    · rw [hfalse1 b c xs, hfalse1 b' c' ys]
  · -- set_diff
    have hfalse1 : ∀ (b r : Value) (xs : List Value),
        stdInterp (Ident.mk "set_diff") [.array xs, b, r] = False := by
      intro b r xs
      rfl
    have hfalse2 : ∀ (a r : Value) (xs : List Value),
        stdInterp (Ident.mk "set_diff") [a, .array xs, r] = False := by
      intro a r xs
      cases a <;> rfl
    have hfalse3 : ∀ (a b : Value) (xs : List Value),
        stdInterp (Ident.mk "set_diff") [a, b, .array xs] = False := by
      intro a b xs
      cases a <;> cases b <;> rfl
    cases args with
    | nil =>
        cases args' with
        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons x1 t1 =>
            cases t1 with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x2 t2 =>
                cases t2 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x3 t3 =>
                    cases t3 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
    | cons a as =>
        cases as with
        | nil =>
            cases args' with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x1 t1 =>
                cases t1 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x2 t2 =>
                    cases t2 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x3 t3 =>
                        cases t3 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons b bs =>
            cases bs with
            | nil =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x1 t1 =>
                    cases t1 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x2 t2 =>
                        cases t2 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x3 t3 =>
                            cases t3 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons c cs =>
                cases cs with
                | cons d ds =>
                    cases args' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x1 t1 =>
                        cases t1 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x2 t2 =>
                            cases t2 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x3 t3 =>
                                cases t3 with
                                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                                | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | nil =>
                    cases args' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons a' as' =>
                        cases as' with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons b' bs' =>
                            cases bs' with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons c' cs' =>
                                cases cs' with
                                | cons d' ds' => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                                | nil =>
                                    obtain ⟨ha, hb, hr, -⟩ := h
                                    rcases ArgCorr.valueOrArray ha with ha | ⟨xs, ys, rfl, rfl⟩
                                    · rcases ArgCorr.valueOrArray hb with hb | ⟨xs, ys, rfl, rfl⟩
                                      · rcases ArgCorr.valueOrArray hr with hr | ⟨xs, ys, rfl, rfl⟩
                                        · exact stdInterp_set_diff_congr ha hb hr
                                        · rw [hfalse3 a b xs, hfalse3 a' b' ys]
                                      · rw [hfalse2 a c xs, hfalse2 a' c' ys]
                                    · rw [hfalse1 b c xs, hfalse1 b' c' ys]
  · -- set_symdiff
    have hfalse1 : ∀ (b r : Value) (xs : List Value),
        stdInterp (Ident.mk "set_symdiff") [.array xs, b, r] = False := by
      intro b r xs
      rfl
    have hfalse2 : ∀ (a r : Value) (xs : List Value),
        stdInterp (Ident.mk "set_symdiff") [a, .array xs, r] = False := by
      intro a r xs
      cases a <;> rfl
    have hfalse3 : ∀ (a b : Value) (xs : List Value),
        stdInterp (Ident.mk "set_symdiff") [a, b, .array xs] = False := by
      intro a b xs
      cases a <;> cases b <;> rfl
    cases args with
    | nil =>
        cases args' with
        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons x1 t1 =>
            cases t1 with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x2 t2 =>
                cases t2 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x3 t3 =>
                    cases t3 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
    | cons a as =>
        cases as with
        | nil =>
            cases args' with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x1 t1 =>
                cases t1 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x2 t2 =>
                    cases t2 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x3 t3 =>
                        cases t3 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons b bs =>
            cases bs with
            | nil =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x1 t1 =>
                    cases t1 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x2 t2 =>
                        cases t2 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x3 t3 =>
                            cases t3 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons c cs =>
                cases cs with
                | cons d ds =>
                    cases args' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x1 t1 =>
                        cases t1 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x2 t2 =>
                            cases t2 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x3 t3 =>
                                cases t3 with
                                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                                | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | nil =>
                    cases args' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons a' as' =>
                        cases as' with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons b' bs' =>
                            cases bs' with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons c' cs' =>
                                cases cs' with
                                | cons d' ds' => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                                | nil =>
                                    obtain ⟨ha, hb, hr, -⟩ := h
                                    rcases ArgCorr.valueOrArray ha with ha | ⟨xs, ys, rfl, rfl⟩
                                    · rcases ArgCorr.valueOrArray hb with hb | ⟨xs, ys, rfl, rfl⟩
                                      · rcases ArgCorr.valueOrArray hr with hr | ⟨xs, ys, rfl, rfl⟩
                                        · exact stdInterp_set_symdiff_congr ha hb hr
                                        · rw [hfalse3 a b xs, hfalse3 a' b' ys]
                                      · rw [hfalse2 a c xs, hfalse2 a' c' ys]
                                    · rw [hfalse1 b c xs, hfalse1 b' c' ys]
  · -- array_set_element
    have hfalse1 : ∀ (b e : Value) (xs : List Value),
        stdInterp (Ident.mk "array_set_element") [.array xs, b, e] = False := by
      intro b e xs
      cases b <;> cases e <;> rfl
    have hfalse3 : ∀ (a b : Value) (xs : List Value),
        stdInterp (Ident.mk "array_set_element") [a, b, .array xs] = False := by
      intro a b xs
      cases a <;> cases b <;> rfl
    have hfalse2int : ∀ (ii : Int) (a e : Value),
        stdInterp (Ident.mk "array_set_element") [a, .int ii, e] = False := by
      intro ii a e
      cases a <;> cases e <;> rfl
    have hfalse2bool : ∀ (z : Bool) (a e : Value),
        stdInterp (Ident.mk "array_set_element") [a, .bool z, e] = False := by
      intro z a e
      cases a <;> cases e <;> rfl
    have hfalse2set : ∀ (s : IntSetValue) (a e : Value),
        stdInterp (Ident.mk "array_set_element") [a, .setOfInt s, e] = False := by
      intro s a e
      cases a <;> cases e <;> rfl
    cases args with
    | nil =>
        cases args' with
        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons x1 t1 =>
            cases t1 with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x2 t2 =>
                cases t2 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x3 t3 =>
                    cases t3 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
    | cons i as =>
        cases as with
        | nil =>
            cases args' with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x1 t1 =>
                cases t1 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x2 t2 =>
                    cases t2 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x3 t3 =>
                        cases t3 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons b bs =>
            cases bs with
            | nil =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x1 t1 =>
                    cases t1 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x2 t2 =>
                        cases t2 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x3 t3 =>
                            cases t3 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons e es =>
                cases es with
                | cons d ds =>
                    cases args' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x1 t1 =>
                        cases t1 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x2 t2 =>
                            cases t2 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x3 t3 =>
                                cases t3 with
                                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                                | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | nil =>
                    cases args' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons i' as' =>
                        cases as' with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons b' bs' =>
                            cases bs' with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons e' es' =>
                                cases es' with
                                | cons d' ds' => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                                | nil =>
                                    obtain ⟨hi, hb, he, -⟩ := h
                                    by_cases hbarr : ∃ xs, b = .array xs
                                    · obtain ⟨xs, rfl⟩ := hbarr
                                      obtain ⟨ys, rfl, hcorr⟩ := ArgCorr.arrayCorr hb
                                      rcases ArgCorr.valueOrArray hi with hi | ⟨xs', ys', rfl, rfl⟩
                                      · rcases ArgCorr.valueOrArray he with he | ⟨xs', ys', rfl, rfl⟩
                                        · exact stdInterp_setElement_congr (nm := "array_set_element") (by simp) hi he hcorr
                                        · rw [hfalse3 i (.array xs) xs', hfalse3 i' (.array ys) ys']
                                      · rw [hfalse1 (.array xs) e xs', hfalse1 (.array ys) e' ys']
                                    · have hbvc : ValueCorr b b' :=
                                        ArgCorr.toValueCorr hb (fun xs hx => hbarr ⟨xs, hx⟩)
                                      cases b with
                                      | int ii =>
                                          have hb' : b' = .int ii := ValueCorr.intOnly hbvc
                                          subst hb'
                                          rw [hfalse2int ii i e, hfalse2int ii i' e']
                                      | bool z =>
                                          have hb' : b' = .bool z := ValueCorr.boolOnly hbvc
                                          subst hb'
                                          rw [hfalse2bool z i e, hfalse2bool z i' e']
                                      | setOfInt s =>
                                          obtain ⟨t, rfl, _⟩ := ValueCorr.setOnly hbvc
                                          rw [hfalse2set s i e, hfalse2set t i' e']
                                      | array zs => exact absurd ⟨zs, rfl⟩ hbarr
  · -- array_var_set_element
    have hfalse1 : ∀ (b e : Value) (xs : List Value),
        stdInterp (Ident.mk "array_var_set_element") [.array xs, b, e] = False := by
      intro b e xs
      cases b <;> cases e <;> rfl
    have hfalse3 : ∀ (a b : Value) (xs : List Value),
        stdInterp (Ident.mk "array_var_set_element") [a, b, .array xs] = False := by
      intro a b xs
      cases a <;> cases b <;> rfl
    have hfalse2int : ∀ (ii : Int) (a e : Value),
        stdInterp (Ident.mk "array_var_set_element") [a, .int ii, e] = False := by
      intro ii a e
      cases a <;> cases e <;> rfl
    have hfalse2bool : ∀ (z : Bool) (a e : Value),
        stdInterp (Ident.mk "array_var_set_element") [a, .bool z, e] = False := by
      intro z a e
      cases a <;> cases e <;> rfl
    have hfalse2set : ∀ (s : IntSetValue) (a e : Value),
        stdInterp (Ident.mk "array_var_set_element") [a, .setOfInt s, e] = False := by
      intro s a e
      cases a <;> cases e <;> rfl
    cases args with
    | nil =>
        cases args' with
        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons x1 t1 =>
            cases t1 with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x2 t2 =>
                cases t2 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x3 t3 =>
                    cases t3 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
    | cons i as =>
        cases as with
        | nil =>
            cases args' with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x1 t1 =>
                cases t1 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x2 t2 =>
                    cases t2 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x3 t3 =>
                        cases t3 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons b bs =>
            cases bs with
            | nil =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x1 t1 =>
                    cases t1 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x2 t2 =>
                        cases t2 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x3 t3 =>
                            cases t3 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons e es =>
                cases es with
                | cons d ds =>
                    cases args' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x1 t1 =>
                        cases t1 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x2 t2 =>
                            cases t2 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x3 t3 =>
                                cases t3 with
                                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                                | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | nil =>
                    cases args' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons i' as' =>
                        cases as' with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons b' bs' =>
                            cases bs' with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons e' es' =>
                                cases es' with
                                | cons d' ds' => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                                | nil =>
                                    obtain ⟨hi, hb, he, -⟩ := h
                                    by_cases hbarr : ∃ xs, b = .array xs
                                    · obtain ⟨xs, rfl⟩ := hbarr
                                      obtain ⟨ys, rfl, hcorr⟩ := ArgCorr.arrayCorr hb
                                      rcases ArgCorr.valueOrArray hi with hi | ⟨xs', ys', rfl, rfl⟩
                                      · rcases ArgCorr.valueOrArray he with he | ⟨xs', ys', rfl, rfl⟩
                                        · exact stdInterp_setElement_congr (nm := "array_var_set_element") (by simp) hi he hcorr
                                        · rw [hfalse3 i (.array xs) xs', hfalse3 i' (.array ys) ys']
                                      · rw [hfalse1 (.array xs) e xs', hfalse1 (.array ys) e' ys']
                                    · have hbvc : ValueCorr b b' :=
                                        ArgCorr.toValueCorr hb (fun xs hx => hbarr ⟨xs, hx⟩)
                                      cases b with
                                      | int ii =>
                                          have hb' : b' = .int ii := ValueCorr.intOnly hbvc
                                          subst hb'
                                          rw [hfalse2int ii i e, hfalse2int ii i' e']
                                      | bool z =>
                                          have hb' : b' = .bool z := ValueCorr.boolOnly hbvc
                                          subst hb'
                                          rw [hfalse2bool z i e, hfalse2bool z i' e']
                                      | setOfInt s =>
                                          obtain ⟨t, rfl, _⟩ := ValueCorr.setOnly hbvc
                                          rw [hfalse2set s i e, hfalse2set t i' e']
                                      | array zs => exact absurd ⟨zs, rfl⟩ hbarr
  · -- array_var_set_element_nonshifted
    have hfalse1 : ∀ (b e : Value) (xs : List Value),
        stdInterp (Ident.mk "array_var_set_element_nonshifted") [.array xs, b, e] = False := by
      intro b e xs
      cases b <;> cases e <;> rfl
    have hfalse3 : ∀ (a b : Value) (xs : List Value),
        stdInterp (Ident.mk "array_var_set_element_nonshifted") [a, b, .array xs] = False := by
      intro a b xs
      cases a <;> cases b <;> rfl
    have hfalse2int : ∀ (ii : Int) (a e : Value),
        stdInterp (Ident.mk "array_var_set_element_nonshifted") [a, .int ii, e] = False := by
      intro ii a e
      cases a <;> cases e <;> rfl
    have hfalse2bool : ∀ (z : Bool) (a e : Value),
        stdInterp (Ident.mk "array_var_set_element_nonshifted") [a, .bool z, e] = False := by
      intro z a e
      cases a <;> cases e <;> rfl
    have hfalse2set : ∀ (s : IntSetValue) (a e : Value),
        stdInterp (Ident.mk "array_var_set_element_nonshifted") [a, .setOfInt s, e] = False := by
      intro s a e
      cases a <;> cases e <;> rfl
    cases args with
    | nil =>
        cases args' with
        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons x1 t1 =>
            cases t1 with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x2 t2 =>
                cases t2 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x3 t3 =>
                    cases t3 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
    | cons i as =>
        cases as with
        | nil =>
            cases args' with
            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons x1 t1 =>
                cases t1 with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x2 t2 =>
                    cases t2 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x3 t3 =>
                        cases t3 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
        | cons b bs =>
            cases bs with
            | nil =>
                cases args' with
                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | cons x1 t1 =>
                    cases t1 with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x2 t2 =>
                        cases t2 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x3 t3 =>
                            cases t3 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
            | cons e es =>
                cases es with
                | cons d ds =>
                    cases args' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons x1 t1 =>
                        cases t1 with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons x2 t2 =>
                            cases t2 with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons x3 t3 =>
                                cases t3 with
                                | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                                | cons x4 t4 => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                | nil =>
                    cases args' with
                    | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                    | cons i' as' =>
                        cases as' with
                        | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                        | cons b' bs' =>
                            cases bs' with
                            | nil => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                            | cons e' es' =>
                                cases es' with
                                | cons d' ds' => first | (simp only [Forall2, and_false] at h; done) | simp only [stdInterp]
                                | nil =>
                                    obtain ⟨hi, hb, he, -⟩ := h
                                    by_cases hbarr : ∃ xs, b = .array xs
                                    · obtain ⟨xs, rfl⟩ := hbarr
                                      obtain ⟨ys, rfl, hcorr⟩ := ArgCorr.arrayCorr hb
                                      rcases ArgCorr.valueOrArray hi with hi | ⟨xs', ys', rfl, rfl⟩
                                      · rcases ArgCorr.valueOrArray he with he | ⟨xs', ys', rfl, rfl⟩
                                        · exact stdInterp_setElement_congr (nm := "array_var_set_element_nonshifted") (by simp) hi he hcorr
                                        · rw [hfalse3 i (.array xs) xs', hfalse3 i' (.array ys) ys']
                                      · rw [hfalse1 (.array xs) e xs', hfalse1 (.array ys) e' ys']
                                    · have hbvc : ValueCorr b b' :=
                                        ArgCorr.toValueCorr hb (fun xs hx => hbarr ⟨xs, hx⟩)
                                      cases b with
                                      | int ii =>
                                          have hb' : b' = .int ii := ValueCorr.intOnly hbvc
                                          subst hb'
                                          rw [hfalse2int ii i e, hfalse2int ii i' e']
                                      | bool z =>
                                          have hb' : b' = .bool z := ValueCorr.boolOnly hbvc
                                          subst hb'
                                          rw [hfalse2bool z i e, hfalse2bool z i' e']
                                      | setOfInt s =>
                                          obtain ⟨t, rfl, _⟩ := ValueCorr.setOnly hbvc
                                          rw [hfalse2set s i e, hfalse2set t i' e']
                                      | array zs => exact absurd ⟨zs, rfl⟩ hbarr
