/-
# Implied bounds for n-ary extremes

`r = max os` implies `o ≤ r` for every operand `o`, and `r = min os`
implies `r ≤ o`.  The exact extreme is checked at complete assignments
(`propCheckV2With`, registered by `propsOf`), which alone cannot prune; the
budgets here are registered next to it as ordinary linear propagators, so
the bounds of `r` and of the operands follow each other during search.

Each budget is a `LinImplied` fact of the problem (every accepted
assignment satisfies it), which is all the linear propagator's reasons
need.  The budgets are redundant: they add pruning and never change the set
of accepted assignments.
-/
import LeanFzn.Engine.Props.Linear

open LeanFzn LeanFzn.Compiler LeanFzn.Semantics LeanFzn.Solver.Core
open LeanFzn.Solver.Propagation
open LeanFzn.Solver.Propagation.DomainFiltering

namespace LeanFzn.Engine

/-- The linear budget `Σ c·x ≤ b` stating `lo ≤ hi`, or `none` when both
sides are literals (nothing to propagate). -/
def leBudget? : DomIntArg → DomIntArg → Option (List Int × List Nat × Int)
  | .slot i, .slot j => some ([1, -1], [i, j], 0)
  | .slot i, .lit k => some ([1], [i], k)
  | .lit k, .slot j => some ([-1], [j], -k)
  | .lit _, .lit _ => none

/-- The implied budgets of one constraint: `o ≤ r` for each operand of
`maxGen os r`, `r ≤ o` for each operand of `minGen os r`, none otherwise. -/
def extremeBudgets : DomConstraint → List (List Int × List Nat × Int)
  | .maxGen os r => os.filterMap fun o => leBudget? o r
  | .minGen os r => os.filterMap fun o => leBudget? r o
  | _ => []

theorem maxValue_mem_le : ∀ {vs : List Value} {m : Int} {v : Value},
    maxValue vs = some m → v ∈ vs → ∃ x, v = .int x ∧ x ≤ m
  | [], _, _, h, _ => by simp [maxValue] at h
  | .int x :: xs, m, v, h, hv => by
      cases hxs : maxValue xs with
      | some m' =>
          simp only [maxValue, hxs, Option.some.injEq] at h
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact ⟨x, rfl, by omega⟩
          · obtain ⟨y, rfl, hy⟩ := maxValue_mem_le hxs hv'
            exact ⟨y, rfl, by omega⟩
      | none =>
          cases xs with
          | nil =>
              simp only [maxValue, Option.some.injEq] at h
              simp only [List.mem_singleton] at hv
              exact ⟨x, hv, by omega⟩
          | cons _ _ => simp [maxValue, hxs] at h
  | .bool _ :: _, _, _, h, _ => by simp [maxValue] at h
  | .setOfInt _ :: _, _, _, h, _ => by simp [maxValue] at h
  | .array _ :: _, _, _, h, _ => by simp [maxValue] at h

theorem minValue_mem_ge : ∀ {vs : List Value} {m : Int} {v : Value},
    minValue vs = some m → v ∈ vs → ∃ x, v = .int x ∧ m ≤ x
  | [], _, _, h, _ => by simp [minValue] at h
  | .int x :: xs, m, v, h, hv => by
      cases hxs : minValue xs with
      | some m' =>
          simp only [minValue, hxs, Option.some.injEq] at h
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact ⟨x, rfl, by omega⟩
          · obtain ⟨y, rfl, hy⟩ := minValue_mem_ge hxs hv'
            exact ⟨y, rfl, by omega⟩
      | none =>
          cases xs with
          | nil =>
              simp only [minValue, Option.some.injEq] at h
              simp only [List.mem_singleton] at hv
              exact ⟨x, hv, by omega⟩
          | cons _ _ => simp [minValue, hxs] at h
  | .bool _ :: _, _, _, h, _ => by simp [minValue] at h
  | .setOfInt _ :: _, _, _, h, _ => by simp [minValue] at h
  | .array _ :: _, _, _, h, _ => by simp [minValue] at h

/-- A budget built by `leBudget? lo hi` holds whenever both sides read as
integers in order. -/
theorem leBudget?_satisfied {lo hi : DomIntArg} {q : List Int × List Nat × Int}
    {a : Assignment} {x y : Int} (hq : leBudget? lo hi = some q)
    (hx : DomIntArg.read a lo = .int x) (hy : DomIntArg.read a hi = .int y)
    (hxy : x ≤ y) :
    (DomConstraint.linLe q.1 q.2.1 q.2.2).satisfiedB a = true := by
  match lo, hi, hq with
  | .slot i, .slot j, hq =>
      simp only [leBudget?, Option.some.injEq] at hq
      subst hq
      simp only [DomIntArg.read] at hx hy
      simp only [DomConstraint.satisfiedB, List.map, intVals, hx, hy, dotLe, dotProduct]
      simp only [decide_eq_true_eq]
      omega
  | .slot i, .lit k, hq =>
      simp only [leBudget?, Option.some.injEq] at hq
      subst hq
      simp only [DomIntArg.read] at hx hy
      cases hy
      simp only [DomConstraint.satisfiedB, List.map, intVals, hx, dotLe, dotProduct]
      simp only [decide_eq_true_eq]
      omega
  | .lit k, .slot j, hq =>
      simp only [leBudget?, Option.some.injEq] at hq
      subst hq
      simp only [DomIntArg.read] at hx hy
      cases hx
      simp only [DomConstraint.satisfiedB, List.map, intVals, hy, dotLe, dotProduct]
      simp only [decide_eq_true_eq]
      omega
  | .lit _, .lit _, hq => simp [leBudget?] at hq

/-- Every implied budget of a problem constraint is `LinImplied`. -/
theorem extremeBudgets_implied {p : CompiledProblem DomConstraint} {dc : DomConstraint}
    (hmem : dc ∈ p.constraints) {q : List Int × List Nat × Int}
    (hq : q ∈ extremeBudgets dc) :
    LinImplied p q.1 q.2.1 q.2.2 := by
  intro a hacc
  have hsat := accepts_satisfiedB hacc hmem
  cases dc with
  | maxGen os r =>
      obtain ⟨o, ho, hqo⟩ := List.mem_filterMap.mp hq
      simp only [DomConstraint.satisfiedB] at hsat
      split at hsat
      · rename_i m hm
        have hmax : maxValue (os.map (DomIntArg.read a)) = some m := by
          simpa using hsat
        obtain ⟨x, hx, hle⟩ :=
          maxValue_mem_le hmax (List.mem_map_of_mem (f := DomIntArg.read a) ho)
        exact leBudget?_satisfied hqo hx hm hle
      · simp at hsat
  | minGen os r =>
      obtain ⟨o, ho, hqo⟩ := List.mem_filterMap.mp hq
      simp only [DomConstraint.satisfiedB] at hsat
      split at hsat
      · rename_i m hm
        have hmin : minValue (os.map (DomIntArg.read a)) = some m := by
          simpa using hsat
        obtain ⟨x, hx, hge⟩ :=
          minValue_mem_ge hmin (List.mem_map_of_mem (f := DomIntArg.read a) ho)
        exact leBudget?_satisfied hqo hm hx hge
      · simp at hsat
  | _ => simp [extremeBudgets] at hq

/-- The linear propagators for every implied extreme budget of `p`. -/
def extremePropsOf (p : CompiledProblem DomConstraint) (T : LitTable) :
    Array (PropV2 p T) :=
  (p.constraints.attach.flatMap fun x =>
    (extremeBudgets x.1).attach.map fun q =>
      linLePropWith p T q.1.1 q.1.2.1 q.1.2.2 (extremeBudgets_implied x.2 q.2)).toArray

end LeanFzn.Engine
