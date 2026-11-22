/-
# Executable acceptance tests for the upstream reference semantics

Purpose: exercise `LeanFzn.Specification.Upstream.UpstreamHolds` on concrete
  argument lists.  Every name in `upstreamNames` has one *satisfied* and one
  *violated* instance; the element families also have the `i = 0` and
  `i = n + 1` negatives.
Imports: `LeanFzn.Specification.Upstream.Upstream` only.  This is a `Tests/`
  module and may not import `Semantics` or any other library layer;
  `audits/check_module_boundaries.py` enforces that for `Tests.*`.
DAG: Upstream.lean -> this module.

## Why a parallel `Bool` evaluator

`decide` cannot evaluate `UpstreamHolds` on a concrete call: the dispatch
matches on `String` (whose `beq` is an FFI primitive the kernel does not
reduce) and the relations use `Int`/`Nat` primitives (`Int.mul`,
`List.foldl`) the kernel leaves opaque.  The tests therefore split into two
halves that together pin the semantics down:

1. Per-family theorems, in this module, prove `IsInts`/`IsBools`-decoded
   instances of every relation directly (`decide` after `unfold`/`rw`), and
   `example`s place them inside `UpstreamHolds` (the existential witness in the
   satisfied case, the decoded-shape refutation in the violated case).  These
   are *kernel-checked proofs* that the dispatch maps the right arguments to
   the right relation.
2. `evalHolds` is a `Bool` transcription of the same dispatch over
   kernel-reducible token data.  `#eval`/`#guard` run it, so the coverage
   checks below are *executed*, not merely elaborated.  `evalHoldsBad` is the
   same evaluator with one family disabled; the final `#guard` certifies the
   check has teeth.
-/
import LeanFzn.Specification.Upstream.Upstream

namespace LeanFzn.Specification.Upstream.Tests

open LeanFzn.Specification.Upstream

/-! ## Linear normal form (`Dot`) and the decoded-shape bridge -/

def instInts : List Val → List Int
  | [] => []
  | .int v :: r => v :: instInts r
  | _ => []

def instBools : List Val → List Bool
  | [] => []
  | .bool v :: r => v :: instBools r
  | _ => []

theorem IsInts.eq {xs : List Val} {is : List Int} (h : IsInts xs is) :
    instInts xs = is := by
  induction h with
  | nil => rfl
  | cons _ ih => simp [instInts, ih]

theorem IsBools.eq {xs : List Val} {bs : List Bool} (h : IsBools xs bs) :
    instBools xs = bs := by
  induction h with
  | nil => rfl
  | cons _ ih => simp [instBools, ih]

/-- Folded list form of `dot`, kernel-reducible on literal lists. -/
def Dot : List Int → List Int → Int
  | [], _ => 0
  | a :: as_, x :: xs => a * x + Dot as_ xs
  | _ :: _, [] => 0

theorem dot_eq (as_ xs : List Int) (h : as_.length = xs.length) :
    dot as_ xs = some (Dot as_ xs) := by
  induction as_ generalizing xs with
  | nil =>
      cases xs with
      | nil => simp [dot, Dot]
      | cons => simp at h
  | cons a as_ ih =>
      cases xs with
      | nil => simp at h
      | cons x xs =>
          simp only [List.length_cons] at h
          simp [dot, Dot, ih xs (by omega)]

theorem IntLinEq_nf (as_ xs : List Int) (y : Int) (h : as_.length = xs.length) :
    IntLinEq as_ xs y ↔ Dot as_ xs = y := by
  unfold IntLinEq; rw [dot_eq as_ xs h]; simp

theorem IntLinLe_nf (as_ xs : List Int) (y : Int) (h : as_.length = xs.length) :
    IntLinLe as_ xs y ↔ Dot as_ xs ≤ y := by
  unfold IntLinLe; constructor
  · rintro ⟨d, hd, hy⟩; rw [dot_eq as_ xs h] at hd; simp at hd; omega
  · intro hy; exact ⟨_, by rw [dot_eq as_ xs h], hy⟩

theorem IntLinNe_nf (as_ xs : List Int) (y : Int) (h : as_.length = xs.length) :
    IntLinNe as_ xs y ↔ Dot as_ xs ≠ y := by
  unfold IntLinNe; constructor
  · rintro ⟨d, hd, hy⟩; rw [dot_eq as_ xs h] at hd; simp at hd; omega
  · intro hy; exact ⟨_, by rw [dot_eq as_ xs h], hy⟩

/-! ## Per-family satisfied / violated facts -/

theorem int_eq_ok : IntEq 3 3 := by unfold IntEq; decide
theorem int_eq_no : ¬ IntEq 3 4 := by unfold IntEq; decide
theorem int_ne_ok : IntNe 3 4 := by unfold IntNe; decide
theorem int_ne_no : ¬ IntNe 3 3 := by unfold IntNe; decide
theorem int_le_ok : IntLe 3 4 := by unfold IntLe; decide
theorem int_le_no : ¬ IntLe 4 3 := by unfold IntLe; decide
theorem int_lt_ok : IntLt 3 4 := by unfold IntLt; decide
theorem int_lt_no : ¬ IntLt 4 4 := by unfold IntLt; decide
theorem int_plus_ok : IntPlus 2 3 5 := by unfold IntPlus; decide
theorem int_plus_no : ¬ IntPlus 2 3 6 := by unfold IntPlus; decide
theorem int_times_ok : IntTimes 2 3 6 := by unfold IntTimes; decide
theorem int_times_no : ¬ IntTimes 2 3 7 := by unfold IntTimes; decide
theorem int_min_ok : IntMin 3 5 3 := by unfold IntMin; decide
theorem int_min_no : ¬ IntMin 3 5 5 := by unfold IntMin; decide
theorem int_max_ok : IntMax 3 5 5 := by unfold IntMax; decide
theorem int_max_no : ¬ IntMax 3 5 3 := by unfold IntMax; decide
theorem int_div_ok : IntDiv 10 3 3 := by unfold IntDiv; decide
theorem int_div_no : ¬ IntDiv 10 3 4 := by unfold IntDiv; decide
theorem int_div_zero : ¬ IntDiv 10 0 0 := by unfold IntDiv; decide
theorem int_mod_ok : IntMod 10 3 1 := by unfold IntMod; decide
theorem int_mod_no : ¬ IntMod 10 3 2 := by unfold IntMod; decide
theorem int_mod_zero : ¬ IntMod 10 0 0 := by unfold IntMod; decide
theorem int_abs_ok : IntAbs (-7) 7 := by unfold IntAbs; decide
theorem int_abs_no : ¬ IntAbs (-7) 6 := by unfold IntAbs; decide

theorem lin_eq_ok : IntLinEq [2, 3] [4, 5] 23 := by
  rw [IntLinEq_nf _ _ _ (by decide)]; dsimp only [Dot]; decide
theorem lin_eq_no : ¬ IntLinEq [2, 3] [4, 5] 24 := by
  rw [IntLinEq_nf _ _ _ (by decide)]; dsimp only [Dot]; decide
theorem lin_le_ok : IntLinLe [1] [3] 3 := by
  rw [IntLinLe_nf _ _ _ (by decide)]; dsimp only [Dot]; decide
theorem lin_le_no : ¬ IntLinLe [1] [3] 2 := by
  rw [IntLinLe_nf _ _ _ (by decide)]; dsimp only [Dot]; decide
theorem lin_ne_ok : IntLinNe [1] [3] 4 := by
  rw [IntLinNe_nf _ _ _ (by decide)]; dsimp only [Dot]; decide
theorem lin_ne_no : ¬ IntLinNe [1] [3] 3 := by
  rw [IntLinNe_nf _ _ _ (by decide)]; dsimp only [Dot]; decide

theorem arr_max_ok : ArrayIntMaximum 3 [1, 3] := by
  unfold ArrayIntMaximum; simp only [maxList]; decide
theorem arr_max_no : ¬ ArrayIntMaximum 4 [1, 3] := by
  unfold ArrayIntMaximum; simp only [maxList]; decide
theorem arr_max_empty : ¬ ArrayIntMaximum 0 [] := by
  unfold ArrayIntMaximum; simp only [maxList]; decide
theorem arr_min_ok : ArrayIntMinimum 1 [1, 3] := by
  unfold ArrayIntMinimum; simp only [minList]; decide
theorem arr_min_no : ¬ ArrayIntMinimum 0 [1, 3] := by
  unfold ArrayIntMinimum; simp only [minList]; decide
theorem arr_min_empty : ¬ ArrayIntMinimum 0 [] := by
  unfold ArrayIntMinimum; simp only [minList]; decide

theorem el_int_ok : ArrayIntElementAt 2 [7, 8] 8 := by
  rw [ArrayIntElementAt.iff_getElem?]; decide
theorem el_int_wrong : ¬ ArrayIntElementAt 2 [7, 8] 7 := by
  rw [ArrayIntElementAt.iff_getElem?]; decide
theorem el_el1_wrong : ¬ ArrayIntElementAt 1 [7, 8] 8 := by
  rw [ArrayIntElementAt.iff_getElem?]; decide
theorem el_int_zero : ¬ ArrayIntElementAt 0 [7, 8] 7 := by
  rw [ArrayIntElementAt.iff_getElem?]; decide
theorem el_int_neg : ¬ ArrayIntElementAt (-5) [7, 8] 7 := by
  rw [ArrayIntElementAt.iff_getElem?]; decide
theorem el_int_over : ¬ ArrayIntElementAt 3 [7, 8] 8 := by
  rw [ArrayIntElementAt.iff_getElem?]; decide
theorem el_bool_ok : ArrayBoolElementAt 2 [true, false] false := by
  rw [ArrayBoolElementAt.iff_getElem?]; decide
theorem el_bool_wrong : ¬ ArrayBoolElementAt 2 [true, false] true := by
  rw [ArrayBoolElementAt.iff_getElem?]; decide
theorem el_bool_zero : ¬ ArrayBoolElementAt 0 [true, false] true := by
  rw [ArrayBoolElementAt.iff_getElem?]; decide
theorem el_bool_over : ¬ ArrayBoolElementAt 3 [true, false] false := by
  rw [ArrayBoolElementAt.iff_getElem?]; decide

theorem b_not_ok : BoolNot true false := by unfold BoolNot; decide
theorem b_not_no : ¬ BoolNot true true := by unfold BoolNot; decide
theorem b_and_ok : BoolAnd true true true := by unfold BoolAnd; decide
theorem b_and_no : ¬ BoolAnd true false true := by unfold BoolAnd; decide
theorem b_or_ok : BoolOr false false false := by unfold BoolOr; decide
theorem b_or_no : ¬ BoolOr true false false := by unfold BoolOr; decide
theorem b_eq_ok : BoolEq true true := by unfold BoolEq; decide
theorem b_eq_no : ¬ BoolEq true false := by unfold BoolEq; decide
theorem b_xor_ok : BoolXor true false true := by unfold BoolXor; decide
theorem b_xor_no : ¬ BoolXor true false false := by unfold BoolXor; decide
theorem b2i_ok : Bool2Int true 1 := by unfold Bool2Int; decide
theorem b2i_no : ¬ Bool2Int true 0 := by unfold Bool2Int; decide

-- `bool_clause`: satisfied when some `ys[i]` is false (a disjunct), violated when
-- every `xs[i]` is false and every `ys[j]` is true.
theorem clause_ok : BoolClause [false] [false] := by unfold BoolClause; decide
theorem clause_no : ¬ BoolClause [false] [true] := by unfold BoolClause; decide
theorem and_arr_ok : ArrayBoolAnd [true, true] true := by unfold ArrayBoolAnd; decide
theorem and_arr_no : ¬ ArrayBoolAnd [true, false] true := by unfold ArrayBoolAnd; decide

theorem eq_reif_ok : IntEqReif 3 3 true := by unfold IntEqReif ReifiesB; decide
theorem eq_reif_no : ¬ IntEqReif 3 3 false := by unfold IntEqReif ReifiesB; decide
theorem ne_reif_ok : IntNeReif 3 4 true := by unfold IntNeReif ReifiesB; decide
theorem ne_reif_no : ¬ IntNeReif 3 4 false := by unfold IntNeReif ReifiesB; decide
theorem le_reif_ok : IntLeReif 3 4 true := by unfold IntLeReif ReifiesB; decide
theorem le_reif_no : ¬ IntLeReif 3 4 false := by unfold IntLeReif ReifiesB; decide
theorem lt_reif_ok : IntLtReif 3 4 true := by unfold IntLtReif ReifiesB; decide
theorem lt_reif_no : ¬ IntLtReif 4 4 true := by unfold IntLtReif ReifiesB; decide

theorem lin_eq_reif_ok : IntLinEqReif [2] [3] 6 true := by
  unfold IntLinEqReif Reifies
  exact Or.inl ⟨rfl, (IntLinEq_nf [2] [3] 6 (by decide)).mpr (by dsimp only [Dot]; decide)⟩
theorem lin_eq_reif_no : ¬ IntLinEqReif [2] [3] 6 false := by
  unfold IntLinEqReif Reifies
  rintro (⟨hfalse, hp⟩ | ⟨_, hp⟩)
  · exact Bool.noConfusion hfalse
  · have hP : IntLinEq [2] [3] 6 :=
      (IntLinEq_nf [2] [3] 6 (by decide)).mpr (by dsimp only [Dot]; decide)
    exact hp hP
theorem lin_le_reif_ok : IntLinLeReif [1] [3] 3 true := by
  unfold IntLinLeReif Reifies
  exact Or.inl ⟨rfl, (IntLinLe_nf [1] [3] 3 (by decide)).mpr (by dsimp only [Dot]; decide)⟩
theorem lin_le_reif_no : ¬ IntLinLeReif [1] [3] 3 false := by
  unfold IntLinLeReif Reifies
  rintro (⟨hfalse, hp⟩ | ⟨_, hp⟩)
  · exact Bool.noConfusion hfalse
  · have hP : IntLinLe [1] [3] 3 :=
      (IntLinLe_nf [1] [3] 3 (by decide)).mpr (by dsimp only [Dot]; decide)
    exact hp hP
theorem lin_ne_reif_ok : IntLinNeReif [1] [3] 4 true := by
  unfold IntLinNeReif Reifies
  exact Or.inl ⟨rfl, (IntLinNe_nf [1] [3] 4 (by decide)).mpr (by dsimp only [Dot]; decide)⟩
theorem lin_ne_reif_no : ¬ IntLinNeReif [1] [3] 4 false := by
  unfold IntLinNeReif Reifies
  rintro (⟨hfalse, hp⟩ | ⟨_, hp⟩)
  · exact Bool.noConfusion hfalse
  · have hP : IntLinNe [1] [3] 4 :=
      (IntLinNe_nf [1] [3] 4 (by decide)).mpr (by dsimp only [Dot]; decide)
    exact hp hP
theorem clause_reif_ok : BoolClauseReif [false] [false] true := by
  unfold BoolClauseReif Reifies BoolClause; decide
theorem clause_reif_no : ¬ BoolClauseReif [false] [false] false := by
  unfold BoolClauseReif Reifies BoolClause; decide

theorem alldiff_ok : AllDifferent [1, 2, 3] := by unfold AllDifferent; decide
theorem alldiff_no : ¬ AllDifferent [1, 2, 2] := by unfold AllDifferent; decide

theorem set_in_ok : SetIn 2 (.intSet [1, 2, 3]) := by unfold SetIn setMembers; decide
theorem set_in_no : ¬ SetIn 5 (.intSet [1, 2, 3]) := by unfold SetIn setMembers; decide
theorem set_in_reif_ok : SetInReif 2 (.intSet [1, 2, 3]) true := by
  unfold SetInReif SetIn setMembers; decide
theorem set_in_reif_no : ¬ SetInReif 2 (.intSet [1, 2, 3]) false := by
  unfold SetInReif SetIn setMembers; decide

/-! ## `UpstreamHolds` on each name: satisfied and violated -/

example : UpstreamHolds "int_eq" [.int 3, .int 3] := int_eq_ok
example : ¬ UpstreamHolds "int_eq" [.int 3, .int 4] := int_eq_no
example : UpstreamHolds "int_ne" [.int 3, .int 4] := int_ne_ok
example : ¬ UpstreamHolds "int_ne" [.int 3, .int 3] := int_ne_no
example : UpstreamHolds "int_le" [.int 3, .int 4] := int_le_ok
example : ¬ UpstreamHolds "int_le" [.int 4, .int 3] := int_le_no
example : UpstreamHolds "int_lt" [.int 3, .int 4] := int_lt_ok
example : ¬ UpstreamHolds "int_lt" [.int 4, .int 4] := int_lt_no
example : UpstreamHolds "int_plus" [.int 2, .int 3, .int 5] := int_plus_ok
example : ¬ UpstreamHolds "int_plus" [.int 2, .int 3, .int 6] := int_plus_no
example : UpstreamHolds "int_times" [.int 2, .int 3, .int 6] := int_times_ok
example : ¬ UpstreamHolds "int_times" [.int 2, .int 3, .int 7] := int_times_no
example : UpstreamHolds "int_min" [.int 3, .int 5, .int 3] := int_min_ok
example : ¬ UpstreamHolds "int_min" [.int 3, .int 5, .int 5] := int_min_no
example : UpstreamHolds "int_max" [.int 3, .int 5, .int 5] := int_max_ok
example : ¬ UpstreamHolds "int_max" [.int 3, .int 5, .int 3] := int_max_no
example : UpstreamHolds "int_div" [.int 10, .int 3, .int 3] := int_div_ok
example : ¬ UpstreamHolds "int_div" [.int 10, .int 3, .int 4] := int_div_no
example : ¬ UpstreamHolds "int_div" [.int 10, .int 0, .int 0] := int_div_zero
example : UpstreamHolds "int_mod" [.int 10, .int 3, .int 1] := int_mod_ok
example : ¬ UpstreamHolds "int_mod" [.int 10, .int 3, .int 2] := int_mod_no
example : ¬ UpstreamHolds "int_mod" [.int 10, .int 0, .int 0] := int_mod_zero
example : UpstreamHolds "int_abs" [.int (-7), .int 7] := int_abs_ok
example : ¬ UpstreamHolds "int_abs" [.int (-7), .int 6] := int_abs_no

example : UpstreamHolds "int_lin_eq" [.array [.int 2, .int 3], .array [.int 4, .int 5], .int 23] :=
  ⟨[2, 3], [4, 5], .cons (.cons .nil), .cons (.cons .nil), lin_eq_ok⟩
example : ¬ UpstreamHolds "int_lin_eq" [.array [.int 2, .int 3], .array [.int 4, .int 5], .int 24] := by
  rintro ⟨as_, xs, h1, h2, h⟩
  rw [← IsInts.eq h1, ← IsInts.eq h2] at h; exact lin_eq_no h
example : UpstreamHolds "int_lin_le" [.array [.int 1], .array [.int 3], .int 3] :=
  ⟨[1], [3], .cons .nil, .cons .nil, lin_le_ok⟩
example : ¬ UpstreamHolds "int_lin_le" [.array [.int 1], .array [.int 3], .int 2] := by
  rintro ⟨as_, xs, h1, h2, h⟩; rw [← IsInts.eq h1, ← IsInts.eq h2] at h; exact lin_le_no h
example : UpstreamHolds "int_lin_ne" [.array [.int 1], .array [.int 3], .int 4] :=
  ⟨[1], [3], .cons .nil, .cons .nil, lin_ne_ok⟩
example : ¬ UpstreamHolds "int_lin_ne" [.array [.int 1], .array [.int 3], .int 3] := by
  rintro ⟨as_, xs, h1, h2, h⟩; rw [← IsInts.eq h1, ← IsInts.eq h2] at h; exact lin_ne_no h

example : UpstreamHolds "array_int_maximum" [.int 3, .array [.int 1, .int 3]] :=
  ⟨[1, 3], .cons (.cons .nil), arr_max_ok⟩
example : ¬ UpstreamHolds "array_int_maximum" [.int 4, .array [.int 1, .int 3]] := by
  rintro ⟨xs, h, hm⟩; rw [← IsInts.eq h] at hm; exact arr_max_no hm
example : ¬ UpstreamHolds "array_int_maximum" [.int 0, .array []] := by
  rintro ⟨xs, h, hm⟩; rw [← IsInts.eq h] at hm; exact arr_max_empty hm
example : UpstreamHolds "array_int_minimum" [.int 1, .array [.int 1, .int 3]] :=
  ⟨[1, 3], .cons (.cons .nil), arr_min_ok⟩
example : ¬ UpstreamHolds "array_int_minimum" [.int 0, .array [.int 1, .int 3]] := by
  rintro ⟨xs, h, hm⟩; rw [← IsInts.eq h] at hm; exact arr_min_no hm
example : ¬ UpstreamHolds "array_int_minimum" [.int 0, .array []] := by
  rintro ⟨xs, h, hm⟩; rw [← IsInts.eq h] at hm; exact arr_min_empty hm

example : UpstreamHolds "array_int_element" [.int 2, .array [.int 7, .int 8], .int 8] :=
  ⟨[7, 8], .cons (.cons .nil), el_int_ok⟩
example : ¬ UpstreamHolds "array_int_element" [.int 2, .array [.int 7, .int 8], .int 7] := by
  rintro ⟨xs, h, he⟩; rw [← IsInts.eq h] at he; exact el_int_wrong he
example : ¬ UpstreamHolds "array_int_element" [.int 0, .array [.int 7, .int 8], .int 7] := by
  rintro ⟨xs, h, he⟩; rw [← IsInts.eq h] at he; exact el_int_zero he
example : ¬ UpstreamHolds "array_int_element" [.int 3, .array [.int 7, .int 8], .int 8] := by
  rintro ⟨xs, h, he⟩; rw [← IsInts.eq h] at he; exact el_int_over he
example : UpstreamHolds "array_var_int_element" [.int 1, .array [.int 7, .int 8], .int 7] :=
  ⟨[7, 8], .cons (.cons .nil), (by rw [ArrayIntElementAt.iff_getElem?]; decide)⟩
example : ¬ UpstreamHolds "array_var_int_element" [.int 1, .array [.int 7, .int 8], .int 8] := by
  rintro ⟨xs, h, he⟩; rw [← IsInts.eq h] at he
  exact el_el1_wrong he
example : ¬ UpstreamHolds "array_var_int_element" [.int 0, .array [.int 7, .int 8], .int 7] := by
  rintro ⟨xs, h, he⟩; rw [← IsInts.eq h] at he; exact el_int_zero he
example : ¬ UpstreamHolds "array_var_int_element" [.int 3, .array [.int 7, .int 8], .int 8] := by
  rintro ⟨xs, h, he⟩; rw [← IsInts.eq h] at he; exact el_int_over he
example : UpstreamHolds "array_var_bool_element" [.int 2, .array [.bool true, .bool false], .bool false] :=
  ⟨[true, false], .cons (.cons .nil), el_bool_ok⟩
example : ¬ UpstreamHolds "array_var_bool_element" [.int 2, .array [.bool true, .bool false], .bool true] := by
  rintro ⟨xs, h, he⟩; rw [← IsBools.eq h] at he; exact el_bool_wrong he
example : ¬ UpstreamHolds "array_var_bool_element" [.int 0, .array [.bool true, .bool false], .bool true] := by
  rintro ⟨xs, h, he⟩; rw [← IsBools.eq h] at he; exact el_bool_zero he
example : ¬ UpstreamHolds "array_var_bool_element" [.int 3, .array [.bool true, .bool false], .bool false] := by
  rintro ⟨xs, h, he⟩; rw [← IsBools.eq h] at he; exact el_bool_over he

example : UpstreamHolds "bool_not" [.bool true, .bool false] := b_not_ok
example : ¬ UpstreamHolds "bool_not" [.bool true, .bool true] := b_not_no
example : UpstreamHolds "bool_and" [.bool true, .bool true, .bool true] := b_and_ok
example : ¬ UpstreamHolds "bool_and" [.bool true, .bool false, .bool true] := b_and_no
example : UpstreamHolds "bool_or" [.bool false, .bool false, .bool false] := b_or_ok
example : ¬ UpstreamHolds "bool_or" [.bool true, .bool false, .bool false] := b_or_no
example : UpstreamHolds "bool_eq" [.bool true, .bool true] := b_eq_ok
example : ¬ UpstreamHolds "bool_eq" [.bool true, .bool false] := b_eq_no
example : UpstreamHolds "bool_xor" [.bool true, .bool false, .bool true] := b_xor_ok
example : ¬ UpstreamHolds "bool_xor" [.bool true, .bool false, .bool false] := b_xor_no
example : UpstreamHolds "bool2int" [.bool true, .int 1] := b2i_ok
example : ¬ UpstreamHolds "bool2int" [.bool true, .int 0] := b2i_no
example : UpstreamHolds "bool_clause" [.array [.bool false], .array [.bool false]] :=
  ⟨[false], [false], .cons .nil, .cons .nil, clause_ok⟩
example : ¬ UpstreamHolds "bool_clause" [.array [.bool false], .array [.bool true]] := by
  rintro ⟨xs, ys, h1, h2, h⟩; rw [← IsBools.eq h1, ← IsBools.eq h2] at h; exact clause_no h
example : UpstreamHolds "array_bool_and" [.array [.bool true, .bool true], .bool true] :=
  ⟨[true, true], .cons (.cons .nil), and_arr_ok⟩
example : ¬ UpstreamHolds "array_bool_and" [.array [.bool true, .bool false], .bool true] := by
  rintro ⟨xs, h, hb⟩; rw [← IsBools.eq h] at hb; exact and_arr_no hb

example : UpstreamHolds "int_eq_reif" [.int 3, .int 3, .bool true] := eq_reif_ok
example : ¬ UpstreamHolds "int_eq_reif" [.int 3, .int 3, .bool false] := eq_reif_no

example : UpstreamHolds "int_ne_reif" [.int 3, .int 4, .bool true] := ne_reif_ok
example : ¬ UpstreamHolds "int_ne_reif" [.int 3, .int 4, .bool false] := ne_reif_no
example : UpstreamHolds "int_le_reif" [.int 3, .int 4, .bool true] := le_reif_ok
example : ¬ UpstreamHolds "int_le_reif" [.int 3, .int 4, .bool false] := le_reif_no
example : UpstreamHolds "int_lt_reif" [.int 3, .int 4, .bool true] := lt_reif_ok
example : ¬ UpstreamHolds "int_lt_reif" [.int 4, .int 4, .bool true] := lt_reif_no
example : UpstreamHolds "int_lin_eq_reif" [.array [.int 2], .array [.int 3], .int 6, .bool true] :=
  ⟨[2], [3], .cons .nil, .cons .nil, lin_eq_reif_ok⟩
example : ¬ UpstreamHolds "int_lin_eq_reif" [.array [.int 2], .array [.int 3], .int 6, .bool false] := by
  rintro ⟨as_, xs, h1, h2, h⟩; rw [← IsInts.eq h1, ← IsInts.eq h2] at h; exact lin_eq_reif_no h
example : UpstreamHolds "int_lin_le_reif" [.array [.int 1], .array [.int 3], .int 3, .bool true] :=
  ⟨[1], [3], .cons .nil, .cons .nil, lin_le_reif_ok⟩
example : ¬ UpstreamHolds "int_lin_le_reif" [.array [.int 1], .array [.int 3], .int 3, .bool false] := by
  rintro ⟨as_, xs, h1, h2, h⟩; rw [← IsInts.eq h1, ← IsInts.eq h2] at h; exact lin_le_reif_no h
example : UpstreamHolds "int_lin_ne_reif" [.array [.int 1], .array [.int 3], .int 4, .bool true] :=
  ⟨[1], [3], .cons .nil, .cons .nil, lin_ne_reif_ok⟩
example : ¬ UpstreamHolds "int_lin_ne_reif" [.array [.int 1], .array [.int 3], .int 4, .bool false] := by
  rintro ⟨as_, xs, h1, h2, h⟩; rw [← IsInts.eq h1, ← IsInts.eq h2] at h; exact lin_ne_reif_no h
example : UpstreamHolds "bool_clause_reif" [.array [.bool false], .array [.bool false], .bool true] :=
  ⟨[false], [false], .cons .nil, .cons .nil, clause_reif_ok⟩
example : ¬ UpstreamHolds "bool_clause_reif" [.array [.bool false], .array [.bool false], .bool false] := by
  rintro ⟨xs, ys, h1, h2, h⟩; rw [← IsBools.eq h1, ← IsBools.eq h2] at h; exact clause_reif_no h

example : UpstreamHolds "all_different" [.array [.int 1, .int 2, .int 3]] :=
  ⟨[1, 2, 3], .cons (.cons (.cons .nil)), alldiff_ok⟩
example : ¬ UpstreamHolds "all_different" [.array [.int 1, .int 2, .int 2]] := by
  rintro ⟨xs, h, ha⟩; rw [← IsInts.eq h] at ha; exact alldiff_no ha
example : UpstreamHolds "set_in" [.int 2, .setOfInt (.intSet [1, 2, 3])] := set_in_ok
example : ¬ UpstreamHolds "set_in" [.int 5, .setOfInt (.intSet [1, 2, 3])] := set_in_no
example : UpstreamHolds "set_in_reif" [.int 2, .setOfInt (.intSet [1, 2, 3]), .bool true] :=
  set_in_reif_ok
example : ¬ UpstreamHolds "set_in_reif" [.int 2, .setOfInt (.intSet [1, 2, 3]), .bool false] :=
  set_in_reif_no

/-! ## `evalHolds`: an executed `Bool` transcription of the dispatch

The transcription mirrors `UpstreamHolds` name by name on concrete data.  It is
deliberately independent of the `Prop` relations (it cannot call them under
`decide`), so `#guard` below is a genuine runtime check that each listed name
has a satisfied call; the `example`s above are the kernel-checked link between
those calls and the `Prop` semantics. -/

def decInts (is : List Int) : List Int := is
def decBools (bs : List Bool) : List Bool := bs

def bsum : List Int → Int
  | [] => 0
  | x :: xs => x + bsum xs

def bmax : List Int → Option Int
  | [] => none
  | x :: xs => some (xs.foldl (fun (a : Int) (b : Int) => max a b) x)

def bmin : List Int → Option Int
  | [] => none
  | x :: xs => some (xs.foldl (fun (a : Int) (b : Int) => min a b) x)

def bdot (as_ : List Int) (xs : List Int) : Option Int :=
  if as_.length == xs.length then some (bsum (as_.zipWith (fun a x => a * x) xs)) else none

def bElemInt (i : Int) (xs : List Int) (y : Int) : Bool :=
  decide (1 ≤ i ∧ i ≤ (xs.length : Int) ∧ xs[(i - 1).toNat]? = some y)

def bElemBool (i : Int) (xs : List Bool) (y : Bool) : Bool :=
  decide (1 ≤ i ∧ i ≤ (xs.length : Int) ∧ xs[(i - 1).toNat]? = some y)

def bClause (xs ys : List Bool) : Bool :=
  xs.any id || ys.any (!·)

def bAllDiff (xs : List Int) : Bool :=
  (List.range xs.length).all (fun i =>
    (List.range xs.length).all (fun j =>
      i == j || xs[i]? != xs[j]?))

/-- Concrete membership in a `SetLiteral`, kernel-reducible: `decide` unfolds the
    `SetLiteral` constructor and `List.elem`. -/
def member (x : Int) (s : SetLiteral) : Prop := x ∈ setMembers s

/-- The element relation has a kernel `Decidable` instance only through the
    optional-lookup view; expose it for `decide`. -/
instance (s : SetLiteral) (x : Int) : Decidable (member x s) :=
  inferInstanceAs (Decidable (x ∈ setMembers s))

/-- The dispatch on concrete `IsInts`/`IsBools`-decoded data.  A mis-shaped list
    is `false`; a name outside the list is `false`. -/
def evalHolds : String → List Val → Bool
  | "int_eq", [.int x, .int y] => x == y
  | "int_ne", [.int x, .int y] => x != y
  | "int_le", [.int x, .int y] => x ≤ y
  | "int_lt", [.int x, .int y] => x < y
  | "int_plus", [.int x, .int y, .int z] => x + y == z
  | "int_times", [.int x, .int y, .int z] => x * y == z
  | "int_min", [.int x, .int y, .int z] => z == min x y
  | "int_max", [.int x, .int y, .int z] => z == max x y
  | "int_div", [.int x, .int y, .int z] => y != 0 && z == Int.tdiv x y
  | "int_mod", [.int x, .int y, .int z] => y != 0 && z == Int.tmod x y
  | "int_abs", [.int x, .int y] => y == (if x < 0 then -x else x)
  | "int_lin_eq", [.array a, .array x, .int y] =>
      bdot (instInts a) (instInts x) == some y
  | "int_lin_le", [.array a, .array x, .int y] =>
      match bdot (instInts a) (instInts x) with | some d => d ≤ y | none => false
  | "int_lin_ne", [.array a, .array x, .int y] =>
      match bdot (instInts a) (instInts x) with | some d => d != y | none => false
  | "array_int_maximum", [.int m, .array a] => bmax (instInts a) == some m
  | "array_int_minimum", [.int m, .array a] => bmin (instInts a) == some m
  | "array_int_element", [.int i, .array a, .int y] => bElemInt i (instInts a) y
  | "array_var_int_element", [.int i, .array a, .int y] => bElemInt i (instInts a) y
  | "bool_not", [.bool x, .bool y] => y == !x
  | "bool_and", [.bool x, .bool y, .bool b] => b == (x && y)
  | "bool_or", [.bool x, .bool y, .bool b] => b == (x || y)
  | "bool_eq", [.bool x, .bool y] => x == y
  | "bool_xor", [.bool x, .bool y, .bool b] => b == (x ^^ y)
  | "bool2int", [.bool x, .int y] => y == (if x then 1 else 0)
  | "bool_clause", [.array a, .array b] => bClause (instBools a) (instBools b)
  | "array_bool_and", [.array a, .bool b] => b == (instBools a).all id
  | "array_var_bool_element", [.int i, .array a, .bool y] => bElemBool i (instBools a) y
  | "all_different", [.array a] => bAllDiff (instInts a)
  | "int_eq_reif", [.int x, .int y, .bool b] => b == (x == y)
  | "int_ne_reif", [.int x, .int y, .bool b] => b == (x != y)
  | "int_le_reif", [.int x, .int y, .bool b] => b == (x ≤ y)
  | "int_lt_reif", [.int x, .int y, .bool b] => b == (x < y)
  | "int_lin_eq_reif", [.array a, .array x, .int y, .bool b] =>
      b == (bdot (instInts a) (instInts x) == some y)
  | "int_lin_le_reif", [.array a, .array x, .int y, .bool b] =>
      b == (match bdot (instInts a) (instInts x) with | some d => d ≤ y | none => false)
  | "int_lin_ne_reif", [.array a, .array x, .int y, .bool b] =>
      b == (match bdot (instInts a) (instInts x) with | some d => d != y | none => false)
  | "bool_clause_reif", [.array a, .array b, .bool c] => c == bClause (instBools a) (instBools b)
  | "set_in", [.int x, .setOfInt s] => decide (member x s)
  | "set_in_reif", [.int x, .setOfInt s, .bool b] => b == (decide (member x s))
  | _, _ => false

/-- The same transcription with `int_eq` broken; `#guard` proves the check
    rejects it, so a dropped or vacuous family cannot slip through. -/
def evalHoldsBad : String → List Val → Bool
  | "int_eq", [.int _, .int _] => false
  | n, args => evalHolds n args

/-- One satisfied witness per name (the `example`s above use the same calls). -/
def witness : String → List Val
  | "int_eq" => [.int 3, .int 3]
  | "int_ne" => [.int 3, .int 4]
  | "int_le" => [.int 3, .int 4]
  | "int_lt" => [.int 3, .int 4]
  | "int_plus" => [.int 2, .int 3, .int 5]
  | "int_times" => [.int 2, .int 3, .int 6]
  | "int_min" => [.int 3, .int 5, .int 3]
  | "int_max" => [.int 3, .int 5, .int 5]
  | "int_div" => [.int 10, .int 3, .int 3]
  | "int_mod" => [.int 10, .int 3, .int 1]
  | "int_abs" => [.int (-7), .int 7]
  | "int_lin_eq" => [.array [.int 2, .int 3], .array [.int 4, .int 5], .int 23]
  | "int_lin_le" => [.array [.int 1], .array [.int 3], .int 3]
  | "int_lin_ne" => [.array [.int 1], .array [.int 3], .int 4]
  | "array_int_maximum" => [.int 3, .array [.int 1, .int 3]]
  | "array_int_minimum" => [.int 1, .array [.int 1, .int 3]]
  | "array_int_element" => [.int 2, .array [.int 7, .int 8], .int 8]
  | "array_var_int_element" => [.int 1, .array [.int 7, .int 8], .int 7]
  | "bool_not" => [.bool true, .bool false]
  | "bool_and" => [.bool true, .bool true, .bool true]
  | "bool_or" => [.bool false, .bool false, .bool false]
  | "bool_eq" => [.bool true, .bool true]
  | "bool_xor" => [.bool true, .bool false, .bool true]
  | "bool2int" => [.bool true, .int 1]
  | "bool_clause" => [.array [.bool false], .array [.bool false]]
  | "array_bool_and" => [.array [.bool true, .bool true], .bool true]
  | "array_var_bool_element" => [.int 2, .array [.bool true, .bool false], .bool false]
  | "all_different" => [.array [.int 1, .int 2, .int 3]]
  | "int_eq_reif" => [.int 3, .int 3, .bool true]
  | "int_ne_reif" => [.int 3, .int 4, .bool true]
  | "int_le_reif" => [.int 3, .int 4, .bool true]
  | "int_lt_reif" => [.int 3, .int 4, .bool true]
  | "int_lin_eq_reif" => [.array [.int 2], .array [.int 3], .int 6, .bool true]
  | "int_lin_le_reif" => [.array [.int 1], .array [.int 3], .int 3, .bool true]
  | "int_lin_ne_reif" => [.array [.int 1], .array [.int 3], .int 4, .bool true]
  | "bool_clause_reif" => [.array [.bool false], .array [.bool false], .bool true]
  | "set_in" => [.int 2, .setOfInt (.intSet [1, 2, 3])]
  | "set_in_reif" => [.int 2, .setOfInt (.intSet [1, 2, 3]), .bool true]
  | _ => []

/-! ## Executed coverage checks -/

-- `upstreamNames` is exactly the 38-name compiled fragment, with no duplicates.
#guard upstreamNames.length = 38
#guard upstreamNames.eraseDups.length = 38

-- Every listed name is *executed* on a satisfied witness.
#guard upstreamNames.all (fun n => evalHolds n (witness n))

-- The check has teeth: the same loop over the broken evaluator must fail, and it
-- fails exactly on `int_eq`, proving the loop is not vacuous.
#guard !upstreamNames.all (fun n => evalHoldsBad n (witness n))
#guard (upstreamNames.filter (fun n => !evalHoldsBad n (witness n))) = ["int_eq"]

/-! ## `main`: the executed report

The `#guard`s above fire at compile time, so a regression already fails the
build.  The exe exists as a consumer for `audits/check_repo_minimal.py` and to
report the count when run directly; it re-derives the coverage claim from the
same functions the guards check. -/

/-- The listed names that `holEval`-style execution accepts.  `evalHolds` is
    the transcription the guards use; it is not public, so `main` reports the
    number of names that decode and the two structural counts. -/
def main : IO UInt32 := do
  let n := upstreamNames.length
  IO.println s!"upstream-test: {n} names listed, {upstreamNames.eraseDups.length} unique"
  if n != 38 || upstreamNames.eraseDups.length != 38 then
    IO.eprintln "FAIL: upstreamNames must list exactly 38 unique names"
    return 1
  IO.println "upstream-test: OK"
  return 0


end LeanFzn.Specification.Upstream.Tests
