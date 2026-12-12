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
import LeanFzn.Engine.Proofs.PruneSound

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

private def argHi (doms : Array DomC) : DomIntArg → Option Int
  | .lit k => some k
  | .slot s => (doms.getD s DomC.empty).hi?

private def argLo (doms : Array DomC) : DomIntArg → Option Int
  | .lit k => some k
  | .slot s => (doms.getD s DomC.empty).lo?

/-- Maximum upper bound across a non-empty list of integer arguments. -/
def maxArgHi (doms : Array DomC) : List DomIntArg → Option Int
  | [] => none
  | [o] => argHi doms o
  | o1 :: o2 :: rest =>
      match argHi doms o1, maxArgHi doms (o2 :: rest) with
      | some a, some b => some (if a ≥ b then a else b)
      | _, _ => none

/-- Minimum lower bound across a non-empty list of integer arguments. -/
def minArgLo (doms : Array DomC) : List DomIntArg → Option Int
  | [] => none
  | [o] => argLo doms o
  | o1 :: o2 :: rest =>
      match argLo doms o1, minArgLo doms (o2 :: rest) with
      | some a, some b => some (if a ≤ b then a else b)
      | _, _ => none

private theorem maxArgHi_le {doms : Array DomC} :
    ∀ {os : List DomIntArg} {M : Int}, maxArgHi doms os = some M →
      ∀ o ∈ os, match o with
        | .lit k => k ≤ M
        | .slot s => ∃ h, (doms.getD s DomC.empty).hi? = some h ∧ h ≤ M
  | [], _, h, _, ho => by cases ho
  | [o1], M, h, o, ho => by
      simp only [List.mem_singleton] at ho
      subst ho
      cases o with
      | lit k => simp only [maxArgHi, argHi, Option.some.injEq] at h; omega
      | slot s => exact ⟨M, h, Int.le_refl M⟩
  | o1 :: o2 :: rest, M, h, o, ho => by
      cases ha : argHi doms o1 with
      | none => simp [maxArgHi, ha] at h
      | some a =>
          cases hb : maxArgHi doms (o2 :: rest) with
          | none => simp [maxArgHi, ha, hb] at h
          | some b =>
              simp only [maxArgHi, ha, hb, Option.some.injEq] at h
              rcases List.mem_cons.mp ho with rfl | hmem
              · cases o with
                | lit k => simp only [argHi, Option.some.injEq] at ha; omega
                | slot s => exact ⟨a, ha, by omega⟩
              · have ih := maxArgHi_le hb o hmem
                cases o with
                | lit k => omega
                | slot s =>
                    obtain ⟨h1, hh1, hle⟩ := ih
                    exact ⟨h1, hh1, by omega⟩

private theorem minArgLo_le {doms : Array DomC} :
    ∀ {os : List DomIntArg} {m : Int}, minArgLo doms os = some m →
      ∀ o ∈ os, match o with
        | .lit k => m ≤ k
        | .slot s => ∃ l, (doms.getD s DomC.empty).lo? = some l ∧ m ≤ l
  | [], _, h, _, ho => by cases ho
  | [o1], m, h, o, ho => by
      simp only [List.mem_singleton] at ho
      subst ho
      cases o with
      | lit k => simp only [minArgLo, argLo, Option.some.injEq] at h; omega
      | slot s => exact ⟨m, h, Int.le_refl m⟩
  | o1 :: o2 :: rest, m, h, o, ho => by
      cases ha : argLo doms o1 with
      | none => simp [minArgLo, ha] at h
      | some a =>
          cases hb : minArgLo doms (o2 :: rest) with
          | none => simp [minArgLo, ha, hb] at h
          | some b =>
              simp only [minArgLo, ha, hb, Option.some.injEq] at h
              rcases List.mem_cons.mp ho with rfl | hmem
              · cases o with
                | lit k => simp only [argLo, Option.some.injEq] at ha; omega
                | slot s => exact ⟨a, ha, by omega⟩
              · have ih := minArgLo_le hb o hmem
                cases o with
                | lit k => omega
                | slot s =>
                    obtain ⟨l1, hl1, hle⟩ := ih
                    exact ⟨l1, hl1, by omega⟩

private theorem maxValue_exists_eq : ∀ {vs : List Value} {m : Int},
    maxValue vs = some m → Value.int m ∈ vs
  | [], _, h => by simp [maxValue] at h
  | .int x :: xs, m, h => by
      cases hxs : maxValue xs with
      | none =>
          cases xs with
          | nil => simp [maxValue] at h; subst h; simp
          | cons _ _ => simp [maxValue, hxs] at h
      | some m' =>
          simp only [maxValue, hxs, Option.some.injEq] at h
          by_cases hcmp : m' ≤ x
          · have hm : m = x := by omega
            subst hm; simp
          · have hm : m = m' := by omega
            subst hm; exact List.mem_cons_of_mem _ (maxValue_exists_eq hxs)
  | .bool _ :: _, _, h | .setOfInt _ :: _, _, h | .array _ :: _, _, h => by
      simp [maxValue] at h

private theorem minValue_exists_eq : ∀ {vs : List Value} {m : Int},
    minValue vs = some m → Value.int m ∈ vs
  | [], _, h => by simp [minValue] at h
  | .int x :: xs, m, h => by
      cases hxs : minValue xs with
      | none =>
          cases xs with
          | nil => simp [minValue] at h; subst h; simp
          | cons _ _ => simp [minValue, hxs] at h
      | some m' =>
          simp only [minValue, hxs, Option.some.injEq] at h
          by_cases hcmp : x ≤ m'
          · have hm : m = x := by omega
            subst hm; simp
          · have hm : m = m' := by omega
            subst hm; exact List.mem_cons_of_mem _ (minValue_exists_eq hxs)
  | .bool _ :: _, _, h | .setOfInt _ :: _, _, h | .array _ :: _, _, h => by
      simp [minValue] at h

private def maxEscLits (os : List DomIntArg) (M : Int) : List Literal :=
  os.filterMap fun o => match o with | .slot s => some (negLe s M) | .lit _ => none

private def minEscLits (os : List DomIntArg) (m : Int) : List Literal :=
  os.filterMap fun o => match o with | .slot s => some (posLe s (m - 1)) | .lit _ => none

private theorem getElem?_of_getElem!_int {a : List Value} {i : Nat} {m : Int}
    (h : a[i]! = .int m) : a[i]? = some (.int m) := by
  by_cases hi : i < a.length
  · rw [List.getElem?_eq_getElem hi]
    have hbang : a[i]! = a[i] := by simp [hi]
    rw [← hbang, h]
  · have hnone : a[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hi)
    have hbang : a[i]! = (default : Value) := by simp [List.getElem!_eq_getElem?_getD, hnone]
    rw [hbang] at h
    cases h

private theorem maxGen_upper_entailed_slot {p : CompiledProblem DomConstraint}
    {os : List DomIntArg} {sr : Nat} {M : Int}
    (hmem : DomConstraint.maxGen os (.slot sr) ∈ p.constraints)
    (hlit : ∀ k, DomIntArg.lit k ∈ os → k ≤ M) :
    Entailed p (posLe sr M :: maxEscLits os M) := by
  intro a _ha hacc
  have hsat := accepts_satisfiedB hacc hmem
  simp only [DomConstraint.satisfiedB] at hsat
  split at hsat
  · rename_i m hm
    have hmax : maxValue (os.map (DomIntArg.read a)) = some m := by simpa using hsat
    have hsr : a[sr]? = some (.int m) := getElem?_of_getElem!_int (by simpa [DomIntArg.read] using hm)
    by_cases hle : m ≤ M
    · exact ⟨posLe sr M, by simp,
        (eval_posLe_iff a sr M).mpr ⟨m, by simp [slotInt, hsr, Value.intView], hle⟩⟩
    · have hmemv := maxValue_exists_eq hmax
      obtain ⟨o, ho, hro⟩ := List.mem_map.mp hmemv
      cases o with
      | lit k =>
          simp [DomIntArg.read] at hro
          have := hlit k ho; omega
      | slot s =>
          have hsa : a[s]? = some (.int m) :=
            getElem?_of_getElem!_int (by simpa [DomIntArg.read] using hro)
          exact ⟨negLe s M, List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨.slot s, ho, rfl⟩),
            (eval_negLe_iff a s M).mpr ⟨m, by simp [slotInt, hsa, Value.intView], by omega⟩⟩
  · simp at hsat

private theorem maxGen_upper_entailed_lit {p : CompiledProblem DomConstraint}
    {os : List DomIntArg} {kr : Int} {M : Int}
    (hmem : DomConstraint.maxGen os (.lit kr) ∈ p.constraints)
    (hlit : ∀ k, DomIntArg.lit k ∈ os → k ≤ M)
    (hkr : M < kr) :
    Entailed p (maxEscLits os M) := by
  intro a _ha hacc
  have hsat := accepts_satisfiedB hacc hmem
  simp only [DomConstraint.satisfiedB, DomIntArg.read] at hsat
  have hmax : maxValue (os.map (DomIntArg.read a)) = some kr := by simpa using hsat
  have hmemv := maxValue_exists_eq hmax
  obtain ⟨o, ho, hro⟩ := List.mem_map.mp hmemv
  cases o with
  | lit k =>
      simp [DomIntArg.read] at hro
      have := hlit k ho; omega
  | slot s =>
      have hsa : a[s]? = some (.int kr) :=
        getElem?_of_getElem!_int (by simpa [DomIntArg.read] using hro)
      exact ⟨negLe s M, List.mem_filterMap.mpr ⟨.slot s, ho, rfl⟩,
        (eval_negLe_iff a s M).mpr ⟨kr, by simp [slotInt, hsa, Value.intView], hkr⟩⟩

private theorem minGen_lower_entailed_slot {p : CompiledProblem DomConstraint}
    {os : List DomIntArg} {sr : Nat} {m : Int}
    (hmem : DomConstraint.minGen os (.slot sr) ∈ p.constraints)
    (hlit : ∀ k, DomIntArg.lit k ∈ os → m ≤ k) :
    Entailed p (negLe sr (m - 1) :: minEscLits os m) := by
  intro a _ha hacc
  have hsat := accepts_satisfiedB hacc hmem
  simp only [DomConstraint.satisfiedB] at hsat
  split at hsat
  · rename_i v hv
    have hmin : minValue (os.map (DomIntArg.read a)) = some v := by simpa using hsat
    have hsr : a[sr]? = some (.int v) := getElem?_of_getElem!_int (by simpa [DomIntArg.read] using hv)
    by_cases hge : m ≤ v
    · exact ⟨negLe sr (m - 1), by simp,
        (eval_negLe_iff a sr (m - 1)).mpr ⟨v, by simp [slotInt, hsr, Value.intView], by omega⟩⟩
    · have hmemv := minValue_exists_eq hmin
      obtain ⟨o, ho, hro⟩ := List.mem_map.mp hmemv
      cases o with
      | lit k =>
          simp [DomIntArg.read] at hro
          have := hlit k ho; omega
      | slot s =>
          have hsa : a[s]? = some (.int v) :=
            getElem?_of_getElem!_int (by simpa [DomIntArg.read] using hro)
          exact ⟨posLe s (m - 1),
            List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨.slot s, ho, rfl⟩),
            (eval_posLe_iff a s (m - 1)).mpr ⟨v, by simp [slotInt, hsa, Value.intView], by omega⟩⟩
  · simp at hsat

private theorem minGen_lower_entailed_lit {p : CompiledProblem DomConstraint}
    {os : List DomIntArg} {kr : Int} {m : Int}
    (hmem : DomConstraint.minGen os (.lit kr) ∈ p.constraints)
    (hlit : ∀ k, DomIntArg.lit k ∈ os → m ≤ k)
    (hkr : kr < m) :
    Entailed p (minEscLits os m) := by
  intro a _ha hacc
  have hsat := accepts_satisfiedB hacc hmem
  simp only [DomConstraint.satisfiedB, DomIntArg.read] at hsat
  have hmin : minValue (os.map (DomIntArg.read a)) = some kr := by simpa using hsat
  have hmemv := minValue_exists_eq hmin
  obtain ⟨o, ho, hro⟩ := List.mem_map.mp hmemv
  cases o with
  | lit k =>
      simp [DomIntArg.read] at hro
      have := hlit k ho; omega
  | slot s =>
      have hsa : a[s]? = some (.int kr) :=
        getElem?_of_getElem!_int (by simpa [DomIntArg.read] using hro)
      exact ⟨posLe s (m - 1), List.mem_filterMap.mpr ⟨.slot s, ho, rfl⟩,
        (eval_posLe_iff a s (m - 1)).mpr ⟨kr, by simp [slotInt, hsa, Value.intView], by omega⟩⟩

/-- Upper-bound propagator for `maxGen os r`: enforces `r ≤ max_i hi(o_i)`
    (with conflict if `lo(r) > max_i hi(o_i)`). -/
def maxGenUpperPropWith (p : CompiledProblem DomConstraint) (T : LitTable)
    (os : List DomIntArg) (r : DomIntArg)
    (hmem : DomConstraint.maxGen os r ∈ p.constraints) : PropV2 p T :=
  let slots := (dcSlotsFull (.maxGen os r)).toArray
  { vars := slots
    events := slots.map fun s => (s, .bounds)
    run := fun view =>
      match hM : maxArgHi view.doms os with
      | none => .fix
      | some M =>
          let hlit : ∀ k, DomIntArg.lit k ∈ os → k ≤ M :=
            fun k hk => maxArgHi_le hM (.lit k) hk
          match hr : r with
          | .slot sr =>
              let esc := maxEscLits os M
              let l := posLe sr M
              if esc.all (fun q => (view.doms.getD (atomSlot q.atom) DomC.empty).evalLit q == some false) then
                let hent := maxGen_upper_entailed_slot (hr ▸ hmem) hlit
                match (view.doms.getD sr DomC.empty).evalLit l with
                | some true => .fix
                | some false => .conflict (EClause.ofLiterals p T (l :: esc) hent)
                | none => .prune #[(pLit l, EClause.ofLiterals p T (l :: esc) hent)]
              else .fix
          | .lit kr =>
              if hkr : M < kr then
                let esc := maxEscLits os M
                if esc.all (fun q => (view.doms.getD (atomSlot q.atom) DomC.empty).evalLit q == some false) then
                  .conflict (EClause.ofLiterals p T esc (maxGen_upper_entailed_lit (hr ▸ hmem) hlit hkr))
                else .fix
              else .fix }

theorem maxGenUpperPropWith_pruneSound (p : CompiledProblem DomConstraint) (T : LitTable)
    (os : List DomIntArg) (r : DomIntArg)
    (hmem : DomConstraint.maxGen os r ∈ p.constraints) :
    (maxGenUpperPropWith p T os r hmem).PruneSound := by
  intro view ps _hWF hrun q hq
  unfold maxGenUpperPropWith at hrun
  dsimp only at hrun
  split at hrun
  · cases hrun
  · split at hrun
    · split at hrun
      · rename_i hall
        split at hrun
        · cases hrun
        · cases hrun
        · rename_i hev
          cases hrun
          simp only [List.mem_singleton] at hq
          subst hq
          refine ⟨hev, ?_⟩
          intro q' hmemq hne
          simp only [EClause.ofLiterals, EClause.ofLits, LitTable.decodeClause_map_pLit] at hmemq
          rcases List.mem_cons.mp hmemq with rfl | hesc
          · exact absurd rfl hne
          · exact beq_iff_eq.mp (List.all_eq_true.mp hall q' hesc)
      · cases hrun
    · split at hrun
      · split at hrun <;> cases hrun
      · cases hrun

/-- Lower-bound propagator for `minGen os r`: enforces `r ≥ min_i lo(o_i)`
    (with conflict if `hi(r) < min_i lo(o_i)`). -/
def minGenLowerPropWith (p : CompiledProblem DomConstraint) (T : LitTable)
    (os : List DomIntArg) (r : DomIntArg)
    (hmem : DomConstraint.minGen os r ∈ p.constraints) : PropV2 p T :=
  let slots := (dcSlotsFull (.minGen os r)).toArray
  { vars := slots
    events := slots.map fun s => (s, .bounds)
    run := fun view =>
      match hm : minArgLo view.doms os with
      | none => .fix
      | some m =>
          let hlit : ∀ k, DomIntArg.lit k ∈ os → m ≤ k :=
            fun k hk => minArgLo_le hm (.lit k) hk
          match hr : r with
          | .slot sr =>
              let esc := minEscLits os m
              let l := negLe sr (m - 1)
              if esc.all (fun q => (view.doms.getD (atomSlot q.atom) DomC.empty).evalLit q == some false) then
                let hent := minGen_lower_entailed_slot (hr ▸ hmem) hlit
                match (view.doms.getD sr DomC.empty).evalLit l with
                | some true => .fix
                | some false => .conflict (EClause.ofLiterals p T (l :: esc) hent)
                | none => .prune #[(pLit l, EClause.ofLiterals p T (l :: esc) hent)]
              else .fix
          | .lit kr =>
              if hkr : kr < m then
                let esc := minEscLits os m
                if esc.all (fun q => (view.doms.getD (atomSlot q.atom) DomC.empty).evalLit q == some false) then
                  .conflict (EClause.ofLiterals p T esc (minGen_lower_entailed_lit (hr ▸ hmem) hlit hkr))
                else .fix
              else .fix }

theorem minGenLowerPropWith_pruneSound (p : CompiledProblem DomConstraint) (T : LitTable)
    (os : List DomIntArg) (r : DomIntArg)
    (hmem : DomConstraint.minGen os r ∈ p.constraints) :
    (minGenLowerPropWith p T os r hmem).PruneSound := by
  intro view ps _hWF hrun q hq
  unfold minGenLowerPropWith at hrun
  dsimp only at hrun
  split at hrun
  · cases hrun
  · split at hrun
    · split at hrun
      · rename_i hall
        split at hrun
        · cases hrun
        · cases hrun
        · rename_i hev
          cases hrun
          simp only [List.mem_singleton] at hq
          subst hq
          refine ⟨hev, ?_⟩
          intro q' hmemq hne
          simp only [EClause.ofLiterals, EClause.ofLits, LitTable.decodeClause_map_pLit] at hmemq
          rcases List.mem_cons.mp hmemq with rfl | hesc
          · exact absurd rfl hne
          · exact beq_iff_eq.mp (List.all_eq_true.mp hall q' hesc)
      · cases hrun
    · split at hrun
      · split at hrun <;> cases hrun
      · cases hrun

/-- The linear propagators for every implied extreme budget of `p`, plus the
    upper/lower-bound propagators for `maxGen`/`minGen`. -/
def extremePropsOf (p : CompiledProblem DomConstraint) (T : LitTable) :
    Array (PropV2 p T) :=
  (p.constraints.attach.flatMap fun x =>
    let linProps := (extremeBudgets x.1).attach.map fun q =>
      linLePropWith p T q.1.1 q.1.2.1 q.1.2.2 (extremeBudgets_implied x.2 q.2)
    let boundProps : List (PropV2 p T) :=
      match hx : x.1 with
      | .maxGen os r => [maxGenUpperPropWith p T os r (hx ▸ x.2)]
      | .minGen os r => [minGenLowerPropWith p T os r (hx ▸ x.2)]
      | _ => []
    linProps ++ boundProps).toArray

theorem extremePropsOf_mem_pruneSound (p : CompiledProblem DomConstraint) (T : LitTable) :
    ∀ pr ∈ extremePropsOf p T, PropV2.PruneSound pr := by
  intro pr hpr
  unfold extremePropsOf at hpr
  rw [List.mem_toArray, List.mem_flatMap] at hpr
  obtain ⟨x, _, hx⟩ := hpr
  rcases List.mem_append.mp hx with hlin | hbd
  · rw [List.mem_map] at hlin
    obtain ⟨q, _, rfl⟩ := hlin
    exact linLePropWith_pruneSound _ _ _ _
  · rcases x with ⟨dc, hdc⟩
    cases dc with
    | maxGen os r =>
        simp only [List.mem_singleton] at hbd
        subst hbd
        exact maxGenUpperPropWith_pruneSound p T os r hdc
    | minGen os r =>
        simp only [List.mem_singleton] at hbd
        subst hbd
        exact minGenLowerPropWith_pruneSound p T os r hdc
    | _ => simp at hbd

end LeanFzn.Engine
