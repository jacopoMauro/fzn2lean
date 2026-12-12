/-
# Executable acceptance tests for the upstream reference semantics

Purpose: exercise `LeanFzn.Specification.Upstream.UpstreamHolds` on concrete
  argument lists.  Every name in `upstreamNames` has one *satisfied* fact
  (a named `holds_*` theorem) and one *violated* instance; the element
  families also have the `i = 0`, `i = n + 1` and negative-index negatives,
  the array families have empty-array and length-mismatch boundary cases,
  and the extrema have single-element cases.
  `upstreamNames_satisfiable` then proves, kernel-checked, that every listed
  name has a satisfied call.
Imports: `LeanFzn.Specification.Upstream.Upstream` only.  This is a `Tests/`
  module and may not import `Semantics` or any other library layer;
  `audits/check_module_boundaries.py` enforces that for `Tests.*`.
DAG: Upstream.lean -> this module.

## Why per-family facts plus one completeness theorem

`decide` cannot evaluate `UpstreamHolds` on a concrete call: the dispatch
matches on `String` (whose `beq` is an FFI primitive the kernel does not
reduce) and the relations use `Int`/`Nat` primitives (`Int.mul`,
`List.foldl`) the kernel leaves opaque.  The tests therefore split into two
kernel-checked halves that together pin the semantics down:

1. Per-family theorems, in this module, prove `IsInts`/`IsBools`-decoded
   instances of every relation directly (`decide` after `unfold`/`rw`), and
   the `holds_*` theorems place them inside `UpstreamHolds` (the existential
   witness in the satisfied case, the decoded-shape refutation in the
   violated case).  These are *kernel-checked proofs* that the dispatch maps
   the right arguments to the right relation.
2. `upstreamNames_satisfiable` is the completeness half: a 43-way case
   split over the membership disjunction of `upstreamNames`, one `holds_*`
   fact per listed name.  A listed name whose dispatch arm was missing, or
   whose family had become unsatisfiable, falls to the catch-all `False`,
   so the theorem fails to compile; the coverage check has teeth without
   any executed transcription.

The remaining `#guard`s are the two executed structural facts:
`upstreamNames` lists 43 names and has no duplicates.  (Duplicate detection
compares strings, which the kernel cannot do, so those two stay executed
checks.)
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

/-- Length mismatch: the FlatZinc signature gives `as` and `xs` the same index
    set, and `dot` is `none` when the lengths differ (Upstream.lean), so a
    mismatched call is not satisfied. -/
theorem lin_mismatch : dot [1] [2, 3] = none := by decide

theorem lin_eq_mismatch : ¬ IntLinEq [1] [2, 3] 5 := by
  unfold IntLinEq; rw [lin_mismatch]; simp

theorem lin_le_mismatch : ¬ IntLinLe [1] [2, 3] 5 := by
  rintro ⟨_, hd, _⟩; rw [lin_mismatch] at hd; simp at hd

theorem lin_ne_mismatch : ¬ IntLinNe [1] [2, 3] 5 := by
  rintro ⟨_, hd, _⟩; rw [lin_mismatch] at hd; simp at hd

theorem arr_max_ok : ArrayIntMaximum 3 [1, 3] := by
  unfold ArrayIntMaximum; simp only [maxList]; decide
theorem arr_max_no : ¬ ArrayIntMaximum 4 [1, 3] := by
  unfold ArrayIntMaximum; simp only [maxList]; decide
theorem arr_max_empty : ¬ ArrayIntMaximum 0 [] := by
  unfold ArrayIntMaximum; simp only [maxList]; decide
-- Single element: the running fold in `redefinitions-2.0.mzn` collapses to
-- `m = xs[l]` when the index set is a singleton.
theorem arr_max_single_ok : ArrayIntMaximum 5 [5] := by
  unfold ArrayIntMaximum; simp only [maxList]; decide
theorem arr_max_single_no : ¬ ArrayIntMaximum 6 [5] := by
  unfold ArrayIntMaximum; simp only [maxList]; decide
theorem arr_min_ok : ArrayIntMinimum 1 [1, 3] := by
  unfold ArrayIntMinimum; simp only [minList]; decide
theorem arr_min_no : ¬ ArrayIntMinimum 0 [1, 3] := by
  unfold ArrayIntMinimum; simp only [minList]; decide
theorem arr_min_empty : ¬ ArrayIntMinimum 0 [] := by
  unfold ArrayIntMinimum; simp only [minList]; decide
-- Single element: the running fold in `redefinitions-2.0.mzn` collapses to
-- `m = xs[l]` when the index set is a singleton.
theorem arr_min_single_ok : ArrayIntMinimum 5 [5] := by
  unfold ArrayIntMinimum; simp only [minList]; decide
theorem arr_min_single_no : ¬ ArrayIntMinimum 6 [5] := by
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
-- FlatZinc arrays are `1..n`, so an empty array admits no index at all
-- (`element_int.mzn`: `y = x[i]`).
theorem el_int_empty : ¬ ArrayIntElementAt 1 [] 7 := by
  rw [ArrayIntElementAt.iff_getElem?]; decide
theorem el_var_int_ok : ArrayIntElementAt 1 [7, 8] 7 := by
  rw [ArrayIntElementAt.iff_getElem?]; decide
-- A negative index is outside `1..n`, exactly as `i = 0` and `i = n + 1` are.
theorem el_var_int_neg : ¬ ArrayIntElementAt (-5) [7, 8] 7 := by
  rw [ArrayIntElementAt.iff_getElem?]; decide
theorem el_bool_empty : ¬ ArrayBoolElementAt 1 [] true := by
  rw [ArrayBoolElementAt.iff_getElem?]; decide
theorem el_bool_neg : ¬ ArrayBoolElementAt (-5) [true, false] true := by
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
-- Empty arrays: the empty clause is false and the empty conjunction is true
-- (`flatzinc_builtins.mzn` line 268: `b ↔ ⋀_i xs[i]`).
theorem clause_empty : ¬ BoolClause [] [] := by unfold BoolClause; simp

theorem and_arr_empty_ok : ArrayBoolAnd [] true := by unfold ArrayBoolAnd; decide

theorem and_arr_empty_no : ¬ ArrayBoolAnd [] false := by unfold ArrayBoolAnd; decide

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
  refine ⟨rfl, ?_⟩
  exact Or.inl ⟨rfl, (IntLinEq_nf [2] [3] 6 (by decide)).mpr (by dsimp only [Dot]; decide)⟩
theorem lin_eq_reif_no : ¬ IntLinEqReif [2] [3] 6 false := by
  unfold IntLinEqReif Reifies
  rintro ⟨-, ⟨hfalse, hp⟩ | ⟨_, hp⟩⟩
  · exact Bool.noConfusion hfalse
  · have hP : IntLinEq [2] [3] 6 :=
      (IntLinEq_nf [2] [3] 6 (by decide)).mpr (by dsimp only [Dot]; decide)
    exact hp hP
theorem lin_le_reif_ok : IntLinLeReif [1] [3] 3 true := by
  unfold IntLinLeReif Reifies
  refine ⟨rfl, ?_⟩
  exact Or.inl ⟨rfl, (IntLinLe_nf [1] [3] 3 (by decide)).mpr (by dsimp only [Dot]; decide)⟩
theorem lin_le_reif_no : ¬ IntLinLeReif [1] [3] 3 false := by
  unfold IntLinLeReif Reifies
  rintro ⟨-, ⟨hfalse, hp⟩ | ⟨_, hp⟩⟩
  · exact Bool.noConfusion hfalse
  · have hP : IntLinLe [1] [3] 3 :=
      (IntLinLe_nf [1] [3] 3 (by decide)).mpr (by dsimp only [Dot]; decide)
    exact hp hP
theorem lin_ne_reif_ok : IntLinNeReif [1] [3] 4 true := by
  unfold IntLinNeReif Reifies
  refine ⟨rfl, ?_⟩
  exact Or.inl ⟨rfl, (IntLinNe_nf [1] [3] 4 (by decide)).mpr (by dsimp only [Dot]; decide)⟩
theorem lin_ne_reif_no : ¬ IntLinNeReif [1] [3] 4 false := by
  unfold IntLinNeReif Reifies
  rintro ⟨-, ⟨hfalse, hp⟩ | ⟨_, hp⟩⟩
  · exact Bool.noConfusion hfalse
  · have hP : IntLinNe [1] [3] 4 :=
      (IntLinNe_nf [1] [3] 4 (by decide)).mpr (by dsimp only [Dot]; decide)
    exact hp hP

/-- Length mismatch reified: the call is malformed, so neither value of the
    result flag satisfies it, whichever array is the longer one. -/
theorem lin_eq_reif_mismatch (b : Bool) : ¬ IntLinEqReif [1] [2, 3] 5 b := by
  rintro ⟨h, -⟩; exact absurd h (by decide)

theorem lin_le_reif_mismatch (b : Bool) : ¬ IntLinLeReif [1] [2, 3] 5 b := by
  rintro ⟨h, -⟩; exact absurd h (by decide)

theorem lin_ne_reif_mismatch (b : Bool) : ¬ IntLinNeReif [1] [2, 3] 5 b := by
  rintro ⟨h, -⟩; exact absurd h (by decide)

theorem lin_eq_reif_mismatch_long (b : Bool) : ¬ IntLinEqReif [1, 1] [5] 5 b := by
  rintro ⟨h, -⟩; exact absurd h (by decide)

theorem lin_le_reif_mismatch_long (b : Bool) : ¬ IntLinLeReif [1, 1] [5] 5 b := by
  rintro ⟨h, -⟩; exact absurd h (by decide)

theorem lin_ne_reif_mismatch_long (b : Bool) : ¬ IntLinNeReif [1, 1] [5] 5 b := by
  rintro ⟨h, -⟩; exact absurd h (by decide)

theorem clause_reif_ok : BoolClauseReif [false] [false] true := by
  unfold BoolClauseReif Reifies BoolClause; decide
theorem clause_reif_no : ¬ BoolClauseReif [false] [false] false := by
  unfold BoolClauseReif Reifies BoolClause; decide
-- The empty clause is false, so its reification is satisfied by `b = false`.
theorem clause_reif_empty : BoolClauseReif [] [] false := by
  unfold BoolClauseReif Reifies
  exact Or.inr ⟨rfl, clause_empty⟩

theorem alldiff_ok : AllDifferent [1, 2, 3] := by unfold AllDifferent; decide
theorem alldiff_no : ¬ AllDifferent [1, 2, 2] := by unfold AllDifferent; decide
-- `fzn_all_different_int.mzn` line 6 (`forall (i, j in index_set(xs) where
-- i < j)`) is vacuously true on the empty array.
theorem alldiff_empty : AllDifferent [] := by
  unfold AllDifferent; intro i hi; have : i < 0 := hi; omega

theorem set_in_ok : SetIn 2 (.intSet [1, 2, 3]) := by unfold SetIn setMembers; decide
theorem set_in_no : ¬ SetIn 5 (.intSet [1, 2, 3]) := by unfold SetIn setMembers; decide
theorem set_in_reif_ok : SetInReif 2 (.intSet [1, 2, 3]) true := by
  unfold SetInReif SetIn setMembers; decide
theorem set_in_reif_no : ¬ SetInReif 2 (.intSet [1, 2, 3]) false := by
  unfold SetInReif SetIn setMembers; decide

/-! ## `UpstreamHolds` on each name: satisfied and violated -/

theorem holds_int_eq : UpstreamHolds "int_eq" [.int 3, .int 3] := int_eq_ok
example : ¬ UpstreamHolds "int_eq" [.int 3, .int 4] := int_eq_no
theorem holds_int_ne : UpstreamHolds "int_ne" [.int 3, .int 4] := int_ne_ok
example : ¬ UpstreamHolds "int_ne" [.int 3, .int 3] := int_ne_no
theorem holds_int_le : UpstreamHolds "int_le" [.int 3, .int 4] := int_le_ok
example : ¬ UpstreamHolds "int_le" [.int 4, .int 3] := int_le_no
theorem holds_int_lt : UpstreamHolds "int_lt" [.int 3, .int 4] := int_lt_ok
example : ¬ UpstreamHolds "int_lt" [.int 4, .int 4] := int_lt_no
theorem holds_int_plus : UpstreamHolds "int_plus" [.int 2, .int 3, .int 5] := int_plus_ok
example : ¬ UpstreamHolds "int_plus" [.int 2, .int 3, .int 6] := int_plus_no
theorem holds_int_times : UpstreamHolds "int_times" [.int 2, .int 3, .int 6] := int_times_ok
example : ¬ UpstreamHolds "int_times" [.int 2, .int 3, .int 7] := int_times_no
theorem holds_int_min : UpstreamHolds "int_min" [.int 3, .int 5, .int 3] := int_min_ok
example : ¬ UpstreamHolds "int_min" [.int 3, .int 5, .int 5] := int_min_no
theorem holds_int_max : UpstreamHolds "int_max" [.int 3, .int 5, .int 5] := int_max_ok
example : ¬ UpstreamHolds "int_max" [.int 3, .int 5, .int 3] := int_max_no
theorem holds_int_div : UpstreamHolds "int_div" [.int 10, .int 3, .int 3] := int_div_ok
example : ¬ UpstreamHolds "int_div" [.int 10, .int 3, .int 4] := int_div_no
example : ¬ UpstreamHolds "int_div" [.int 10, .int 0, .int 0] := int_div_zero
theorem holds_int_mod : UpstreamHolds "int_mod" [.int 10, .int 3, .int 1] := int_mod_ok
example : ¬ UpstreamHolds "int_mod" [.int 10, .int 3, .int 2] := int_mod_no
example : ¬ UpstreamHolds "int_mod" [.int 10, .int 0, .int 0] := int_mod_zero
theorem holds_int_abs : UpstreamHolds "int_abs" [.int (-7), .int 7] := int_abs_ok
example : ¬ UpstreamHolds "int_abs" [.int (-7), .int 6] := int_abs_no

theorem holds_int_lin_eq :
    UpstreamHolds "int_lin_eq" [.array [.int 2, .int 3], .array [.int 4, .int 5], .int 23] :=
  ⟨[2, 3], [4, 5], .cons (.cons .nil), .cons (.cons .nil), lin_eq_ok⟩
example : ¬ UpstreamHolds "int_lin_eq" [.array [.int 2, .int 3], .array [.int 4, .int 5], .int 24] := by
  rintro ⟨as_, xs, h1, h2, h⟩
  rw [← IsInts.eq h1, ← IsInts.eq h2] at h; exact lin_eq_no h
example : ¬ UpstreamHolds "int_lin_eq" [.array [.int 1], .array [.int 2, .int 3], .int 5] := by
  rintro ⟨as_, xs, h1, h2, h⟩
  rw [← IsInts.eq h1, ← IsInts.eq h2] at h; exact lin_eq_mismatch h
theorem holds_int_lin_le : UpstreamHolds "int_lin_le" [.array [.int 1], .array [.int 3], .int 3] :=
  ⟨[1], [3], .cons .nil, .cons .nil, lin_le_ok⟩
example : ¬ UpstreamHolds "int_lin_le" [.array [.int 1], .array [.int 3], .int 2] := by
  rintro ⟨as_, xs, h1, h2, h⟩; rw [← IsInts.eq h1, ← IsInts.eq h2] at h; exact lin_le_no h
example : ¬ UpstreamHolds "int_lin_le" [.array [.int 1], .array [.int 2, .int 3], .int 5] := by
  rintro ⟨as_, xs, h1, h2, h⟩; rw [← IsInts.eq h1, ← IsInts.eq h2] at h; exact lin_le_mismatch h
theorem holds_int_lin_ne : UpstreamHolds "int_lin_ne" [.array [.int 1], .array [.int 3], .int 4] :=
  ⟨[1], [3], .cons .nil, .cons .nil, lin_ne_ok⟩
example : ¬ UpstreamHolds "int_lin_ne" [.array [.int 1], .array [.int 3], .int 3] := by
  rintro ⟨as_, xs, h1, h2, h⟩; rw [← IsInts.eq h1, ← IsInts.eq h2] at h; exact lin_ne_no h
example : ¬ UpstreamHolds "int_lin_ne" [.array [.int 1], .array [.int 2, .int 3], .int 5] := by
  rintro ⟨as_, xs, h1, h2, h⟩; rw [← IsInts.eq h1, ← IsInts.eq h2] at h; exact lin_ne_mismatch h

theorem holds_array_int_maximum : UpstreamHolds "array_int_maximum" [.int 3, .array [.int 1, .int 3]] :=
  ⟨[1, 3], .cons (.cons .nil), arr_max_ok⟩
example : ¬ UpstreamHolds "array_int_maximum" [.int 4, .array [.int 1, .int 3]] := by
  rintro ⟨xs, h, hm⟩; rw [← IsInts.eq h] at hm; exact arr_max_no hm
example : ¬ UpstreamHolds "array_int_maximum" [.int 0, .array []] := by
  rintro ⟨xs, h, hm⟩; rw [← IsInts.eq h] at hm; exact arr_max_empty hm
theorem holds_array_int_maximum_single : UpstreamHolds "array_int_maximum" [.int 5, .array [.int 5]] :=
  ⟨[5], .cons .nil, arr_max_single_ok⟩
example : ¬ UpstreamHolds "array_int_maximum" [.int 6, .array [.int 5]] := by
  rintro ⟨xs, h, hm⟩; rw [← IsInts.eq h] at hm; exact arr_max_single_no hm
theorem holds_array_int_minimum : UpstreamHolds "array_int_minimum" [.int 1, .array [.int 1, .int 3]] :=
  ⟨[1, 3], .cons (.cons .nil), arr_min_ok⟩
example : ¬ UpstreamHolds "array_int_minimum" [.int 0, .array [.int 1, .int 3]] := by
  rintro ⟨xs, h, hm⟩; rw [← IsInts.eq h] at hm; exact arr_min_no hm
example : ¬ UpstreamHolds "array_int_minimum" [.int 0, .array []] := by
  rintro ⟨xs, h, hm⟩; rw [← IsInts.eq h] at hm; exact arr_min_empty hm
theorem holds_array_int_minimum_single : UpstreamHolds "array_int_minimum" [.int 5, .array [.int 5]] :=
  ⟨[5], .cons .nil, arr_min_single_ok⟩
example : ¬ UpstreamHolds "array_int_minimum" [.int 6, .array [.int 5]] := by
  rintro ⟨xs, h, hm⟩; rw [← IsInts.eq h] at hm; exact arr_min_single_no hm

theorem holds_array_int_element : UpstreamHolds "array_int_element" [.int 2, .array [.int 7, .int 8], .int 8] :=
  ⟨[7, 8], .cons (.cons .nil), el_int_ok⟩
example : ¬ UpstreamHolds "array_int_element" [.int 2, .array [.int 7, .int 8], .int 7] := by
  rintro ⟨xs, h, he⟩; rw [← IsInts.eq h] at he; exact el_int_wrong he
example : ¬ UpstreamHolds "array_int_element" [.int 0, .array [.int 7, .int 8], .int 7] := by
  rintro ⟨xs, h, he⟩; rw [← IsInts.eq h] at he; exact el_int_zero he
example : ¬ UpstreamHolds "array_int_element" [.int 3, .array [.int 7, .int 8], .int 8] := by
  rintro ⟨xs, h, he⟩; rw [← IsInts.eq h] at he; exact el_int_over he
example : ¬ UpstreamHolds "array_int_element" [.int 1, .array [], .int 7] := by
  rintro ⟨xs, h, he⟩; rw [← IsInts.eq h] at he; exact el_int_empty he
theorem holds_array_var_int_element : UpstreamHolds "array_var_int_element" [.int 1, .array [.int 7, .int 8], .int 7] :=
  ⟨[7, 8], .cons (.cons .nil), el_var_int_ok⟩
example : ¬ UpstreamHolds "array_var_int_element" [.int 1, .array [.int 7, .int 8], .int 8] := by
  rintro ⟨xs, h, he⟩; rw [← IsInts.eq h] at he
  exact el_el1_wrong he
example : ¬ UpstreamHolds "array_var_int_element" [.int 0, .array [.int 7, .int 8], .int 7] := by
  rintro ⟨xs, h, he⟩; rw [← IsInts.eq h] at he; exact el_int_zero he
example : ¬ UpstreamHolds "array_var_int_element" [.int 3, .array [.int 7, .int 8], .int 8] := by
  rintro ⟨xs, h, he⟩; rw [← IsInts.eq h] at he; exact el_int_over he
example : ¬ UpstreamHolds "array_var_int_element" [.int (-5), .array [.int 7, .int 8], .int 7] := by
  rintro ⟨xs, h, he⟩; rw [← IsInts.eq h] at he; exact el_var_int_neg he
example : ¬ UpstreamHolds "array_var_int_element" [.int 1, .array [], .int 7] := by
  rintro ⟨xs, h, he⟩; rw [← IsInts.eq h] at he; exact el_int_empty he
theorem holds_array_var_bool_element : UpstreamHolds "array_var_bool_element" [.int 2, .array [.bool true, .bool false], .bool false] :=
  ⟨[true, false], .cons (.cons .nil), el_bool_ok⟩
example : ¬ UpstreamHolds "array_var_bool_element" [.int 2, .array [.bool true, .bool false], .bool true] := by
  rintro ⟨xs, h, he⟩; rw [← IsBools.eq h] at he; exact el_bool_wrong he
example : ¬ UpstreamHolds "array_var_bool_element" [.int 0, .array [.bool true, .bool false], .bool true] := by
  rintro ⟨xs, h, he⟩; rw [← IsBools.eq h] at he; exact el_bool_zero he
example : ¬ UpstreamHolds "array_var_bool_element" [.int 3, .array [.bool true, .bool false], .bool false] := by
  rintro ⟨xs, h, he⟩; rw [← IsBools.eq h] at he; exact el_bool_over he
example : ¬ UpstreamHolds "array_var_bool_element" [.int (-5), .array [.bool true, .bool false], .bool true] := by
  rintro ⟨xs, h, he⟩; rw [← IsBools.eq h] at he; exact el_bool_neg he
example : ¬ UpstreamHolds "array_var_bool_element" [.int 1, .array [], .bool true] := by
  rintro ⟨xs, h, he⟩; rw [← IsBools.eq h] at he; exact el_bool_empty he

theorem holds_bool_not : UpstreamHolds "bool_not" [.bool true, .bool false] := b_not_ok
example : ¬ UpstreamHolds "bool_not" [.bool true, .bool true] := b_not_no
theorem holds_bool_and : UpstreamHolds "bool_and" [.bool true, .bool true, .bool true] := b_and_ok
example : ¬ UpstreamHolds "bool_and" [.bool true, .bool false, .bool true] := b_and_no
theorem holds_bool_or : UpstreamHolds "bool_or" [.bool false, .bool false, .bool false] := b_or_ok
example : ¬ UpstreamHolds "bool_or" [.bool true, .bool false, .bool false] := b_or_no
theorem holds_bool_eq : UpstreamHolds "bool_eq" [.bool true, .bool true] := b_eq_ok
example : ¬ UpstreamHolds "bool_eq" [.bool true, .bool false] := b_eq_no
theorem holds_bool_xor : UpstreamHolds "bool_xor" [.bool true, .bool false, .bool true] := b_xor_ok
example : ¬ UpstreamHolds "bool_xor" [.bool true, .bool false, .bool false] := b_xor_no
theorem holds_bool2int : UpstreamHolds "bool2int" [.bool true, .int 1] := b2i_ok
example : ¬ UpstreamHolds "bool2int" [.bool true, .int 0] := b2i_no
theorem holds_bool_clause : UpstreamHolds "bool_clause" [.array [.bool false], .array [.bool false]] :=
  ⟨[false], [false], .cons .nil, .cons .nil, clause_ok⟩
example : ¬ UpstreamHolds "bool_clause" [.array [.bool false], .array [.bool true]] := by
  rintro ⟨xs, ys, h1, h2, h⟩; rw [← IsBools.eq h1, ← IsBools.eq h2] at h; exact clause_no h
example : ¬ UpstreamHolds "bool_clause" [.array [], .array []] := by
  rintro ⟨xs, ys, h1, h2, h⟩; rw [← IsBools.eq h1, ← IsBools.eq h2] at h; exact clause_empty h
theorem holds_array_bool_and : UpstreamHolds "array_bool_and" [.array [.bool true, .bool true], .bool true] :=
  ⟨[true, true], .cons (.cons .nil), and_arr_ok⟩
example : ¬ UpstreamHolds "array_bool_and" [.array [.bool true, .bool false], .bool true] := by
  rintro ⟨xs, h, hb⟩; rw [← IsBools.eq h] at hb; exact and_arr_no hb
theorem holds_array_bool_and_empty : UpstreamHolds "array_bool_and" [.array [], .bool true] :=
  ⟨[], .nil, and_arr_empty_ok⟩
example : ¬ UpstreamHolds "array_bool_and" [.array [], .bool false] := by
  rintro ⟨xs, h, hb⟩; rw [← IsBools.eq h] at hb; exact and_arr_empty_no hb

theorem holds_int_eq_reif : UpstreamHolds "int_eq_reif" [.int 3, .int 3, .bool true] := eq_reif_ok
example : ¬ UpstreamHolds "int_eq_reif" [.int 3, .int 3, .bool false] := eq_reif_no

theorem holds_int_ne_reif : UpstreamHolds "int_ne_reif" [.int 3, .int 4, .bool true] := ne_reif_ok
example : ¬ UpstreamHolds "int_ne_reif" [.int 3, .int 4, .bool false] := ne_reif_no
theorem holds_int_le_reif : UpstreamHolds "int_le_reif" [.int 3, .int 4, .bool true] := le_reif_ok
example : ¬ UpstreamHolds "int_le_reif" [.int 3, .int 4, .bool false] := le_reif_no
theorem holds_int_lt_reif : UpstreamHolds "int_lt_reif" [.int 3, .int 4, .bool true] := lt_reif_ok
example : ¬ UpstreamHolds "int_lt_reif" [.int 4, .int 4, .bool true] := lt_reif_no
theorem holds_int_lin_eq_reif : UpstreamHolds "int_lin_eq_reif" [.array [.int 2], .array [.int 3], .int 6, .bool true] :=
  ⟨[2], [3], .cons .nil, .cons .nil, lin_eq_reif_ok⟩
example : ¬ UpstreamHolds "int_lin_eq_reif" [.array [.int 2], .array [.int 3], .int 6, .bool false] := by
  rintro ⟨as_, xs, h1, h2, h⟩; rw [← IsInts.eq h1, ← IsInts.eq h2] at h; exact lin_eq_reif_no h
example (b : Bool) : ¬ UpstreamHolds "int_lin_eq_reif"
    [.array [.int 1], .array [.int 2, .int 3], .int 5, .bool b] := by
  rintro ⟨as_, xs, h1, h2, h⟩
  rw [← IsInts.eq h1, ← IsInts.eq h2] at h
  exact lin_eq_reif_mismatch b h
example (b : Bool) : ¬ UpstreamHolds "int_lin_eq_reif"
    [.array [.int 1, .int 1], .array [.int 5], .int 5, .bool b] := by
  rintro ⟨as_, xs, h1, h2, h⟩
  rw [← IsInts.eq h1, ← IsInts.eq h2] at h
  exact lin_eq_reif_mismatch_long b h
theorem holds_int_lin_le_reif : UpstreamHolds "int_lin_le_reif" [.array [.int 1], .array [.int 3], .int 3, .bool true] :=
  ⟨[1], [3], .cons .nil, .cons .nil, lin_le_reif_ok⟩
example : ¬ UpstreamHolds "int_lin_le_reif" [.array [.int 1], .array [.int 3], .int 3, .bool false] := by
  rintro ⟨as_, xs, h1, h2, h⟩; rw [← IsInts.eq h1, ← IsInts.eq h2] at h; exact lin_le_reif_no h
example (b : Bool) : ¬ UpstreamHolds "int_lin_le_reif"
    [.array [.int 1], .array [.int 2, .int 3], .int 5, .bool b] := by
  rintro ⟨as_, xs, h1, h2, h⟩
  rw [← IsInts.eq h1, ← IsInts.eq h2] at h
  exact lin_le_reif_mismatch b h
example (b : Bool) : ¬ UpstreamHolds "int_lin_le_reif"
    [.array [.int 1, .int 1], .array [.int 5], .int 5, .bool b] := by
  rintro ⟨as_, xs, h1, h2, h⟩
  rw [← IsInts.eq h1, ← IsInts.eq h2] at h
  exact lin_le_reif_mismatch_long b h
theorem holds_int_lin_ne_reif : UpstreamHolds "int_lin_ne_reif" [.array [.int 1], .array [.int 3], .int 4, .bool true] :=
  ⟨[1], [3], .cons .nil, .cons .nil, lin_ne_reif_ok⟩
example : ¬ UpstreamHolds "int_lin_ne_reif" [.array [.int 1], .array [.int 3], .int 4, .bool false] := by
  rintro ⟨as_, xs, h1, h2, h⟩; rw [← IsInts.eq h1, ← IsInts.eq h2] at h; exact lin_ne_reif_no h
example (b : Bool) : ¬ UpstreamHolds "int_lin_ne_reif"
    [.array [.int 1], .array [.int 2, .int 3], .int 5, .bool b] := by
  rintro ⟨as_, xs, h1, h2, h⟩
  rw [← IsInts.eq h1, ← IsInts.eq h2] at h
  exact lin_ne_reif_mismatch b h
example (b : Bool) : ¬ UpstreamHolds "int_lin_ne_reif"
    [.array [.int 1, .int 1], .array [.int 5], .int 5, .bool b] := by
  rintro ⟨as_, xs, h1, h2, h⟩
  rw [← IsInts.eq h1, ← IsInts.eq h2] at h
  exact lin_ne_reif_mismatch_long b h
theorem holds_bool_clause_reif : UpstreamHolds "bool_clause_reif" [.array [.bool false], .array [.bool false], .bool true] :=
  ⟨[false], [false], .cons .nil, .cons .nil, clause_reif_ok⟩
example : ¬ UpstreamHolds "bool_clause_reif" [.array [.bool false], .array [.bool false], .bool false] := by
  rintro ⟨xs, ys, h1, h2, h⟩; rw [← IsBools.eq h1, ← IsBools.eq h2] at h; exact clause_reif_no h
theorem holds_bool_clause_reif_empty : UpstreamHolds "bool_clause_reif" [.array [], .array [], .bool false] :=
  ⟨[], [], .nil, .nil, clause_reif_empty⟩

theorem holds_all_different : UpstreamHolds "all_different" [.array [.int 1, .int 2, .int 3]] :=
  ⟨[1, 2, 3], .cons (.cons (.cons .nil)), alldiff_ok⟩
example : ¬ UpstreamHolds "all_different" [.array [.int 1, .int 2, .int 2]] := by
  rintro ⟨xs, h, ha⟩; rw [← IsInts.eq h] at ha; exact alldiff_no ha
theorem holds_all_different_empty : UpstreamHolds "all_different" [.array []] :=
  ⟨[], .nil, alldiff_empty⟩
theorem holds_set_in : UpstreamHolds "set_in" [.int 2, .setOfInt (.intSet [1, 2, 3])] := set_in_ok
example : ¬ UpstreamHolds "set_in" [.int 5, .setOfInt (.intSet [1, 2, 3])] := set_in_no
theorem holds_set_in_reif : UpstreamHolds "set_in_reif" [.int 2, .setOfInt (.intSet [1, 2, 3]), .bool true] :=
  set_in_reif_ok
example : ¬ UpstreamHolds "set_in_reif" [.int 2, .setOfInt (.intSet [1, 2, 3]), .bool false] :=
  set_in_reif_no

theorem holds_array_bool_xor : UpstreamHolds "array_bool_xor" [.array [.bool true, .bool false]] :=
  ⟨[true, false], .cons (.cons .nil), by unfold ArrayBoolXor; decide⟩
example : ¬ UpstreamHolds "array_bool_xor" [.array [.bool true, .bool true]] := by
  rintro ⟨xs, h, hx⟩; rw [← IsBools.eq h] at hx; revert hx; unfold ArrayBoolXor; decide
theorem holds_bool_eq_reif : UpstreamHolds "bool_eq_reif" [.bool true, .bool true, .bool true] := by
  show BoolEqReif true true true; unfold BoolEqReif ReifiesB; decide
example : ¬ UpstreamHolds "bool_eq_reif" [.bool true, .bool false, .bool true] := by
  show ¬ BoolEqReif true false true; unfold BoolEqReif ReifiesB; decide
theorem holds_bool_le_reif : UpstreamHolds "bool_le_reif" [.bool false, .bool true, .bool true] := by
  show BoolLeReif false true true; unfold BoolLeReif ReifiesB; decide
example : ¬ UpstreamHolds "bool_le_reif" [.bool true, .bool false, .bool true] := by
  show ¬ BoolLeReif true false true; unfold BoolLeReif ReifiesB; decide
theorem holds_bool_lt_reif : UpstreamHolds "bool_lt_reif" [.bool false, .bool true, .bool true] := by
  show BoolLtReif false true true; unfold BoolLtReif ReifiesB; decide
example : ¬ UpstreamHolds "bool_lt_reif" [.bool true, .bool true, .bool true] := by
  show ¬ BoolLtReif true true true; unfold BoolLtReif ReifiesB; decide
theorem holds_fzn_all_different_int :
    UpstreamHolds "fzn_all_different_int" [.array [.int 1, .int 2, .int 3]] :=
  ⟨[1, 2, 3], .cons (.cons (.cons .nil)), alldiff_ok⟩
example : ¬ UpstreamHolds "fzn_all_different_int" [.array [.int 1, .int 2, .int 2]] := by
  rintro ⟨xs, h, ha⟩; rw [← IsInts.eq h] at ha; exact alldiff_no ha

/-! ## Completeness: every listed name has a satisfied call -/

/-- Every name in `upstreamNames` is satisfiable: for each listed name there
    is an argument list the dispatch accepts.  The proof is a 43-way case
    split on the membership disjunction, one `holds_*` fact per case, so a
    listed name whose dispatch arm was missing (or whose family had become
    unsatisfiable) would fall to the catch-all `False` and fail to compile
    here — the check has teeth without any executed transcription. -/
theorem upstreamNames_satisfiable :
    ∀ n ∈ upstreamNames, ∃ args, UpstreamHolds n args := by
  intro n hn
  simp only [upstreamNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact ⟨_, holds_int_eq⟩
  · exact ⟨_, holds_int_ne⟩
  · exact ⟨_, holds_int_le⟩
  · exact ⟨_, holds_int_lt⟩
  · exact ⟨_, holds_int_plus⟩
  · exact ⟨_, holds_int_times⟩
  · exact ⟨_, holds_int_min⟩
  · exact ⟨_, holds_int_max⟩
  · exact ⟨_, holds_int_div⟩
  · exact ⟨_, holds_int_mod⟩
  · exact ⟨_, holds_int_abs⟩
  · exact ⟨_, holds_int_lin_eq⟩
  · exact ⟨_, holds_int_lin_le⟩
  · exact ⟨_, holds_int_lin_ne⟩
  · exact ⟨_, holds_array_int_maximum⟩
  · exact ⟨_, holds_array_int_minimum⟩
  · exact ⟨_, holds_array_int_element⟩
  · exact ⟨_, holds_array_var_int_element⟩
  · exact ⟨_, holds_bool_not⟩
  · exact ⟨_, holds_bool_and⟩
  · exact ⟨_, holds_bool_or⟩
  · exact ⟨_, holds_bool_eq⟩
  · exact ⟨_, holds_bool_xor⟩
  · exact ⟨_, holds_bool2int⟩
  · exact ⟨_, holds_bool_clause⟩
  · exact ⟨_, holds_array_bool_and⟩
  · exact ⟨_, holds_array_var_bool_element⟩
  · exact ⟨_, holds_int_eq_reif⟩
  · exact ⟨_, holds_int_ne_reif⟩
  · exact ⟨_, holds_int_le_reif⟩
  · exact ⟨_, holds_int_lt_reif⟩
  · exact ⟨_, holds_int_lin_eq_reif⟩
  · exact ⟨_, holds_int_lin_le_reif⟩
  · exact ⟨_, holds_int_lin_ne_reif⟩
  · exact ⟨_, holds_bool_clause_reif⟩
  · exact ⟨_, holds_all_different⟩
  · exact ⟨_, holds_set_in⟩
  · exact ⟨_, holds_set_in_reif⟩
  · exact ⟨_, holds_array_bool_xor⟩
  · exact ⟨_, holds_bool_eq_reif⟩
  · exact ⟨_, holds_bool_le_reif⟩
  · exact ⟨_, holds_bool_lt_reif⟩
  · exact ⟨_, holds_fzn_all_different_int⟩

/-! ## Executed structural checks -/

-- `upstreamNames` is exactly the 43-name compiled fragment, with no
-- duplicates.  These two guards are *executed* (`#guard` evaluates compiled
-- code, which can compare strings); the satisfiability of every listed name
-- is the kernel-checked `upstreamNames_satisfiable` above.
#guard upstreamNames.length = 43
#guard upstreamNames.eraseDups.length = 43

/-! ## `main`: the executed report

The `#guard`s above fire at compile time, so a regression already fails the
build.  The exe exists as a consumer for `audits/check_repo_minimal.py` and
to report the counts when run directly.

`main` must be a *top-level* declaration: Lean's C backend emits the
executable entry point only for a `main` at the root namespace of the exe's
root module.  A `main` inside `LeanFzn.Specification.Upstream.Tests` is just
an ordinary constant — the module then has no entry point and the link
silently falls back to a stub that prints a JSON meta line and exits 0 (the
defect this module carried since R1, masked by the gate's exit-code-only
exe check). -/

end LeanFzn.Specification.Upstream.Tests

open LeanFzn.Specification.Upstream

/-- Report the two structural counts: 43 listed names, all distinct. -/
def main : IO UInt32 := do
  let n := upstreamNames.length
  IO.println s!"upstream-test: {n} names listed, {upstreamNames.eraseDups.length} unique"
  if n != 43 || upstreamNames.eraseDups.length != 43 then
    IO.eprintln "FAIL: upstreamNames must list exactly 43 unique names"
    return 1
  IO.println "upstream-test: OK"
  return 0
