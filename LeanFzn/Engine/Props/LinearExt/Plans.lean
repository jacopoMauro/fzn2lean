/-
Purpose: LinearExt propagators: plans definitions and their required entailment proofs.
Dependencies: LeanFzn.Engine.Props.LinearExt.Bounds
DAG: LeanFzn.Engine.Props.LinearExt.Bounds -> LeanFzn.Engine.Props.LinearExt.Plans.
-/
import LeanFzn.Engine.Props.LinearExt.Bounds

open LeanFzn LeanFzn.Compiler LeanFzn.Semantics LeanFzn.Solver.Core
open LeanFzn.Solver.Propagation
open LeanFzn.Solver.Propagation.DomainFiltering

namespace LeanFzn.Engine

/-! ## Generic plans and their `PropOut` wrapper -/

/-- A view-independent propagation plan: at most one conflict clause and a
finite list of value prunings with decoded reasons. -/
structure LinPlan where
  conflict? : Option (List Literal)
  prunes : List (Literal × Clause)

/-- Turn a plan into a `PropOut`, attaching the supplied entailment proofs. -/
def linPlanOut (p : CompiledProblem DomConstraint) (T : LitTable) (plan : LinPlan)
    (hconf : ∀ ls, plan.conflict? = some ls → Entailed p ls)
    (hprune : ∀ l r, (l, r) ∈ plan.prunes → Entailed p r) : PropOut p T :=
  match hc : plan.conflict? with
  | some ls => .conflict (EClause.ofLiterals p T ls (hconf ls hc))
  | none =>
      match _hp : plan.prunes with
      | [] => .fix
      | _ :: _ =>
          .prune ((plan.prunes.attach.map fun q =>
            (pLit q.1.1,
              EClause.ofLiterals p T q.1.2
                (hprune q.1.1 q.1.2 q.2))).toArray)

theorem linPlanOut_run_conflict (p : CompiledProblem DomConstraint) (T : LitTable)
    (plan : LinPlan)
    (hconf : ∀ ls, plan.conflict? = some ls → Entailed p ls)
    (hprune : ∀ l r, (l, r) ∈ plan.prunes → Entailed p r)
    {ec : EClause p T}
    (h : linPlanOut p T plan hconf hprune = .conflict ec) :
    ∃ ls, plan.conflict? = some ls ∧ T.decodeClause ec.lits = ls ∧
      Entailed p ls := by
  unfold linPlanOut at h
  split at h
  · rename_i ls hls
    injection h with hec
    subst hec
    exact ⟨ls, hls, LitTable.decodeClause_map_pLit T ls, hconf ls hls⟩
  · split at h <;> cases h

theorem linPlanOut_run_prune (p : CompiledProblem DomConstraint) (T : LitTable)
    (plan : LinPlan)
    (hconf : ∀ ls, plan.conflict? = some ls → Entailed p ls)
    (hprune : ∀ l r, (l, r) ∈ plan.prunes → Entailed p r)
    {ps : Array (PLit × EClause p T)}
    (h : linPlanOut p T plan hconf hprune = .prune ps) :
    plan.conflict? = none ∧ plan.prunes ≠ [] ∧
      (∀ q ∈ ps.toList, ∃ (l : Literal) (r : Clause),
        (l, r) ∈ plan.prunes ∧ q.1.lit = l ∧
          T.decodeClause q.2.lits = r ∧ Entailed p r) := by
  unfold linPlanOut at h
  split at h
  · cases h
  · rename_i hc
    split at h
    · cases h
    · rename_i ps0 hps0
      injection h with hps
      subst hps
      refine ⟨hc, by simp [hps0], ?_⟩
      intro q hq
      rw [Array.mem_toList_iff, List.mem_toArray, List.mem_map] at hq
      obtain ⟨y, hy, rfl⟩ := hq
      refine ⟨y.1.1, y.1.2, y.2, rfl, ?_, ?_⟩
      · change T.decodeClause (Array.map pLit y.1.2.toArray) = y.1.2
        exact LitTable.decodeClause_map_pLit T y.1.2
      · change Entailed p y.1.2
        rw [← LitTable.decodeClause_map_pLit T y.1.2]
        exact (EClause.ofLiterals p T y.1.2
          (hprune y.1.1 y.1.2 y.2)).ent

theorem linPlanOut_run_fix_of_no_prunes (p : CompiledProblem DomConstraint) (T : LitTable)
    (plan : LinPlan)
    (hconf : ∀ ls, plan.conflict? = some ls → Entailed p ls)
    (hprune : ∀ l r, (l, r) ∈ plan.prunes → Entailed p r)
    (hc : plan.conflict? = none) (hp : plan.prunes = []) :
    linPlanOut p T plan hconf hprune = .fix := by
  unfold linPlanOut
  split
  · rename_i ls hls
    rw [hc] at hls
    cases hls
  · split
    · rfl
    · rename_i ps0 hps0
      rw [hp] at hps0
      cases hps0

/-! ## The inequality plans -/

def linPlanEmpty : LinPlan :=
  { conflict? := none, prunes := [] }

def linLePlan (terms : List LinTerm) (b : Int) : LinPlan :=
  if b < linTotalMin terms then
    { conflict? := some (linConflictLits terms), prunes := [] }
  else
    { conflict? := none, prunes := linPrunes terms b }

/-- Single-pass array summary `(totalMin, totalMax, maxSpan)` for `linLePlanFast`,
    `linGePlanFast`, and `linEqPlanFast`. -/
private def linArrSummaryGo (arr : Array LinTerm) (i : Nat) (tmin tmax maxSpan : Int) :
    Int × Int × Int :=
  if h : i < arr.size then
    let t := arr[i]
    let tmin' := tmin + t.min
    let tmax' := tmax + t.max
    let sp := t.max - t.min
    let ms := if sp > maxSpan then sp else maxSpan
    linArrSummaryGo arr (i + 1) tmin' tmax' ms
  else (tmin, tmax, maxSpan)
termination_by arr.size - i

private theorem linArrSummaryGo_spec (arr : Array LinTerm) :
    ∀ (k i : Nat) (tmin tmax maxSpan : Int), arr.size - i = k →
      let r := linArrSummaryGo arr i tmin tmax maxSpan
      r.1 = tmin + linTotalMin (arr.toList.drop i) ∧
      r.2.1 = tmax + linTotalMax (arr.toList.drop i) ∧
      maxSpan ≤ r.2.2 ∧
      (∀ t ∈ arr.toList.drop i, t.max - t.min ≤ r.2.2) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro i tmin tmax maxSpan hk
      rw [linArrSummaryGo.eq_1]
      by_cases hi : i < arr.size
      · simp only [hi, ↓reduceDIte]
        have hdrop : arr.toList.drop i = arr[i] :: arr.toList.drop (i + 1) := by
          rw [List.drop_eq_getElem_cons (by simpa using hi)]
          simp
        have hrec := ih (arr.size - (i + 1)) (by omega) (i + 1)
          (tmin + (arr[i]'hi).min) (tmax + (arr[i]'hi).max)
          (if (arr[i]'hi).max - (arr[i]'hi).min > maxSpan then (arr[i]'hi).max - (arr[i]'hi).min else maxSpan) rfl
        dsimp only at hrec ⊢
        rw [hdrop, linTotalMin, linTotalMax]
        have hms1 : maxSpan ≤ (if (arr[i]'hi).max - (arr[i]'hi).min > maxSpan then (arr[i]'hi).max - (arr[i]'hi).min else maxSpan) := by
          split <;> omega
        have hms2 : (arr[i]'hi).max - (arr[i]'hi).min ≤ (if (arr[i]'hi).max - (arr[i]'hi).min > maxSpan then (arr[i]'hi).max - (arr[i]'hi).min else maxSpan) := by
          split <;> omega
        refine ⟨by omega, by omega, by omega, ?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · omega
        · exact hrec.2.2.2 u hu'
      · simp only [hi, ↓reduceDIte]
        have hdrop : arr.toList.drop i = [] :=
          List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt hi)
        rw [hdrop, linTotalMin, linTotalMax]
        refine ⟨by omega, by omega, Int.le_refl _, by intro _ hm; simp at hm⟩

private theorem linPrunes_eq_nil_of_span_le {terms : List LinTerm} {b : Int}
    (h : ∀ t ∈ terms, t.max - t.min ≤ b - linTotalMin terms) :
    linPrunes terms b = [] := by
  cases hp : linPrunes terms b with
  | nil => rfl
  | cons q qs =>
      have hmem : q ∈ linPrunes terms b := by rw [hp]; simp
      obtain ⟨l, r⟩ := q
      obtain ⟨i, t, hterm, hbr⟩ := linPrunes_mem hmem
      have ht : t ∈ terms := List.mem_of_getElem? hterm
      have hsp := h t ht
      have hsum := linTotalMin_eq_eraseIdx_add hterm
      rcases hbr with ⟨hpos, _, hlt, _⟩ | ⟨_, hneg, _, hlt, _⟩
      · have hmin : t.min = t.c * t.lo := by simp [LinTerm.min, linTermMin, Int.le_of_lt hpos]
        have hmax : t.max = t.c * t.hi := by simp [LinTerm.max, linTermMax, Int.le_of_lt hpos]
        have h1 := (Int.ediv_lt_iff_lt_mul hpos).mp hlt
        rw [Int.mul_comm t.hi t.c] at h1
        unfold linOtherMin at h1
        omega
      · have hnot : ¬ 0 ≤ t.c := by omega
        have hmin : t.min = t.c * t.hi := by simp [LinTerm.min, linTermMin, hnot]
        have hmax : t.max = t.c * t.lo := by simp [LinTerm.max, linTermMax, hnot]
        have hdivlt : (b - linOtherMin terms i) / (-t.c) < -t.lo := by omega
        have h1 := (Int.ediv_lt_iff_lt_mul (show 0 < -t.c by omega)).mp hdivlt
        have h2 : (-t.lo) * (-t.c) = t.c * t.lo := by rw [Int.neg_mul_neg, Int.mul_comm]
        unfold linOtherMin at h1
        omega

private theorem linPrunesGe_eq_nil_of_span_le {terms : List LinTerm} {b : Int}
    (h : ∀ t ∈ terms, t.max - t.min ≤ linTotalMax terms - b) :
    linPrunesGe terms b = [] := by
  cases hp : linPrunesGe terms b with
  | nil => rfl
  | cons q qs =>
      have hmem : q ∈ linPrunesGe terms b := by rw [hp]; simp
      obtain ⟨l, r⟩ := q
      obtain ⟨i, t, hterm, hbr⟩ := linPrunesGe_mem hmem
      have ht : t ∈ terms := List.mem_of_getElem? hterm
      have hsp := h t ht
      have hsum := linTotalMax_eq_eraseIdx_add hterm
      rcases hbr with ⟨hpos, _, hlt, _⟩ | ⟨_, hneg, _, hlt, _⟩
      · have hmin : t.min = t.c * t.lo := by simp [LinTerm.min, linTermMin, Int.le_of_lt hpos]
        have hmax : t.max = t.c * t.hi := by simp [LinTerm.max, linTermMax, Int.le_of_lt hpos]
        have hdivlt : (linOtherMax terms i - b) / t.c < -t.lo := by omega
        have h1 := (Int.ediv_lt_iff_lt_mul hpos).mp hdivlt
        have h2 : (-t.lo) * t.c = -(t.c * t.lo) := by rw [Int.neg_mul, Int.mul_comm]
        unfold linOtherMax at h1
        omega
      · have hnot : ¬ 0 ≤ t.c := by omega
        have hmin : t.min = t.c * t.hi := by simp [LinTerm.min, linTermMin, hnot]
        have hmax : t.max = t.c * t.lo := by simp [LinTerm.max, linTermMax, hnot]
        have hdiv : (b - linOtherMax terms i) / t.c = -((b - linOtherMax terms i) / (-t.c)) := by
          have hd := Int.ediv_neg (b - linOtherMax terms i) (-t.c)
          have hnn : -(-t.c) = t.c := by omega
          rw [hnn] at hd; exact hd
        rw [hdiv] at hlt
        have hle1 : -t.hi + 1 ≤ (b - linOtherMax terms i) / (-t.c) := by omega
        have hm : 0 < -t.c := by omega
        have h1 := (Int.le_ediv_iff_mul_le hm).mp hle1
        rw [Int.add_mul, Int.one_mul, Int.neg_mul_neg, Int.mul_comm t.hi t.c] at h1
        unfold linOtherMax at h1
        omega

/-- Runtime twin of `linLePlan`: single pass over `terms.toArray` computing
`(totalMin, maxSpan)` and skipping the prune scan when `maxSpan ≤ b - totalMin`. -/
def linLePlanFast (terms : List LinTerm) (b : Int) : LinPlan :=
  let arr := terms.toArray
  let s := linArrSummaryGo arr 0 0 0 0
  let total := s.1
  if b < total then
    { conflict? := some (linConflictLits terms), prunes := [] }
  else if s.2.2 ≤ b - total then
    { conflict? := none, prunes := [] }
  else
    { conflict? := none, prunes := linPrunesFastAt terms arr total b }

@[csimp] theorem linLePlan_eq_fast : @linLePlan = @linLePlanFast := by
  funext terms b
  unfold linLePlan linLePlanFast
  dsimp only
  have hs := linArrSummaryGo_spec terms.toArray terms.toArray.size 0 0 0 0 (by omega)
  dsimp only at hs
  have hmin : (linArrSummaryGo terms.toArray 0 0 0 0).1 = linTotalMin terms := by
    simpa using hs.1
  rw [hmin]
  by_cases hb : b < linTotalMin terms
  · rw [if_pos hb, if_pos hb]
  · rw [if_neg hb, if_neg hb]
    by_cases hsp : (linArrSummaryGo terms.toArray 0 0 0 0).2.2 ≤ b - linTotalMin terms
    · rw [if_pos hsp]
      have hnil := linPrunes_eq_nil_of_span_le (terms := terms) (b := b) (fun t ht => by
        have h1 := hs.2.2.2 t (by simpa using ht)
        omega)
      rw [hnil]
    · rw [if_neg hsp]
      rw [show linPrunesFastAt terms terms.toArray (linTotalMin terms) b =
          linPrunesFast terms b from rfl, ← linPrunes_eq_fast]

def linGePlan (terms : List LinTerm) (b : Int) : LinPlan :=
  if linTotalMax terms < b then
    { conflict? := some (linMaxLits terms), prunes := [] }
  else
    { conflict? := none, prunes := linPrunesGe terms b }

/-- Runtime twin of `linGePlan`: single pass over `terms.toArray` computing
`(totalMax, maxSpan)` and skipping the prune scan when `maxSpan ≤ totalMax - b`. -/
def linGePlanFast (terms : List LinTerm) (b : Int) : LinPlan :=
  let arr := terms.toArray
  let s := linArrSummaryGo arr 0 0 0 0
  let total := s.2.1
  if total < b then
    { conflict? := some (linMaxLits terms), prunes := [] }
  else if s.2.2 ≤ total - b then
    { conflict? := none, prunes := [] }
  else
    { conflict? := none, prunes := linPrunesGeFastAt terms arr total b }

@[csimp] theorem linGePlan_eq_fast : @linGePlan = @linGePlanFast := by
  funext terms b
  unfold linGePlan linGePlanFast
  dsimp only
  have hs := linArrSummaryGo_spec terms.toArray terms.toArray.size 0 0 0 0 (by omega)
  dsimp only at hs
  have hmax : (linArrSummaryGo terms.toArray 0 0 0 0).2.1 = linTotalMax terms := by
    simpa using hs.2.1
  rw [hmax]
  by_cases hb : linTotalMax terms < b
  · rw [if_pos hb, if_pos hb]
  · rw [if_neg hb, if_neg hb]
    by_cases hsp : (linArrSummaryGo terms.toArray 0 0 0 0).2.2 ≤ linTotalMax terms - b
    · rw [if_pos hsp]
      have hnil := linPrunesGe_eq_nil_of_span_le (terms := terms) (b := b) (fun t ht => by
        have h1 := hs.2.2.2 t (by simpa using ht)
        omega)
      rw [hnil]
    · rw [if_neg hsp]
      rw [show linPrunesGeFastAt terms terms.toArray (linTotalMax terms) b =
          linPrunesGeFast terms b from rfl, ← linPrunesGe_eq_fast]

/-- A lower-side row that is already satisfied cannot prune or conflict. -/
theorem linLePlan_eq_empty_of_totalMax_le {terms : List LinTerm} {b : Int}
    (hmm : ∀ t ∈ terms, t.min ≤ t.max) (h : linTotalMax terms ≤ b) :
    linLePlan terms b = linPlanEmpty := by
  unfold linLePlan linPlanEmpty
  have hminmax := linTotalMin_le_totalMax hmm
  rw [if_neg (by omega)]
  rw [linPrunes_eq_nil_of_totalMax_le hmm h]

/-- An upper-side row that is already satisfied cannot prune or conflict. -/
theorem linGePlan_eq_empty_of_lt_totalMin {terms : List LinTerm} {b : Int}
    (hmm : ∀ t ∈ terms, t.min ≤ t.max) (h : b < linTotalMin terms) :
    linGePlan terms (b + 1) = linPlanEmpty := by
  unfold linGePlan linPlanEmpty
  have hminmax := linTotalMin_le_totalMax hmm
  rw [if_neg (by omega)]
  rw [linPrunesGe_eq_nil_of_le_totalMin hmm (by omega)]

theorem linLePlan_conf_entailed {terms : List LinTerm} {b : Int} {ls : List Literal}
    (h : (linLePlan terms b).conflict? = some ls) {a : Assignment}
    (hint : ∀ t ∈ terms, ∃ x, slotInt a t.s = some x)
    (hle : linDotSum terms a ≤ b) : Clause.SatisfiedBy ls a := by
  unfold linLePlan at h
  split at h
  · rename_i hconf
    injection h with hls
    subst hls
    exact linLeConflict_satisfied hint hle hconf
  · simp at h

theorem linLePlan_prunes_entailed {terms : List LinTerm} {b : Int}
    {l : Literal} {r : Clause}
    (h : (l, r) ∈ (linLePlan terms b).prunes) {a : Assignment}
    (hint : ∀ t ∈ terms, ∃ x, slotInt a t.s = some x)
    (hle : linDotSum terms a ≤ b) : Clause.SatisfiedBy r a := by
  unfold linLePlan at h
  split at h
  · simp at h
  · exact linPrunes_reason_satisfied hint hle h

theorem linGePlan_conf_entailed {terms : List LinTerm} {b : Int} {ls : List Literal}
    (h : (linGePlan terms b).conflict? = some ls) {a : Assignment}
    (hint : ∀ t ∈ terms, ∃ x, slotInt a t.s = some x)
    (hge : b ≤ linDotSum terms a) : Clause.SatisfiedBy ls a := by
  unfold linGePlan at h
  split at h
  · rename_i hconf
    injection h with hls
    subst hls
    exact linMaxConflict_satisfied_of_ge hint hge hconf
  · simp at h

theorem linGePlan_prunes_entailed {terms : List LinTerm} {b : Int}
    {l : Literal} {r : Clause}
    (h : (l, r) ∈ (linGePlan terms b).prunes) {a : Assignment}
    (hint : ∀ t ∈ terms, ∃ x, slotInt a t.s = some x)
    (hge : b ≤ linDotSum terms a) : Clause.SatisfiedBy r a := by
  unfold linGePlan at h
  split at h
  · simp at h
  · exact linPrunesGe_reason_satisfied hint hge h

/-! ## View-level facts for the maximum-side clauses -/

theorem linMaxConflict_lits_evalLit_false (_p : CompiledProblem DomConstraint)
    (coeffs : List Int) (is : List Nat) (_b : Int) (view : EngineView)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (bds : Array (Int × Int))
    (hbds : linExtractBounds view.doms is.toArray = some bds)
    (hWF : ViewWF view is.toArray) :
    ∀ t ∈ linTerms coeffs.toArray is.toArray bds,
      (view.doms.getD t.s DomC.empty).evalLit
        (linMaxNegLit t.s t.c t.lo t.hi) = some false := by
  intro t ht
  have hbdsize : bds.size = is.toArray.size := (linExtractBounds_spec hbds).1
  have htmem : t.s ∈ is.toArray.toList :=
    linTerms_slot_mem (cs := coeffs.toArray) (slots := is.toArray)
      (bds := bds) hsize hbdsize ht
  have hwf : (view.doms.getD t.s DomC.empty).WF := hWF.dom_wf htmem
  obtain ⟨hlo, hhi⟩ := linTerms_mem_bounds hsize hbds ht
  exact linMaxNegLit_evalLit_false hwf hlo hhi

theorem linPruneGe_lit_evalLit_none (_p : CompiledProblem DomConstraint)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (bds : Array (Int × Int))
    (hbds : linExtractBounds view.doms is.toArray = some bds)
    (hWF : ViewWF view is.toArray)
    (hb : b ≤ linTotalMax (linTerms coeffs.toArray is.toArray bds))
    {l : Literal} {reason : Clause}
    (hprune : (l, reason) ∈ linPrunesGe (linTerms coeffs.toArray is.toArray bds) b) :
    (view.doms.getD (atomSlot l.atom) DomC.empty).evalLit l = none := by
  have hbdsize : bds.size = is.toArray.size := (linExtractBounds_spec hbds).1
  obtain ⟨i, t, hterm, hbranch⟩ := linPrunesGe_mem hprune
  have ht : t ∈ linTerms coeffs.toArray is.toArray bds := by
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hterm
    exact List.mem_iff_getElem.mpr ⟨i, hlt, hget⟩
  have htmem : t.s ∈ is.toArray.toList :=
    linTerms_slot_mem (cs := coeffs.toArray) (slots := is.toArray)
      (bds := bds) hsize hbdsize ht
  have hwf : (view.doms.getD t.s DomC.empty).WF := hWF.dom_wf htmem
  obtain ⟨hlo, hhi⟩ := linTerms_mem_bounds hsize hbds ht
  rcases hbranch with ⟨hpos, hl, hlt, _⟩ | ⟨_, hneg, hl, hlt, _⟩
  · subst hl
    have hnew := linPruneGePos_newLo_le_hi
      (terms := linTerms coeffs.toArray is.toArray bds) (i := i) (t := t)
      (b := b) hterm hpos hb
    have hklo : t.lo ≤
        -((linOtherMax (linTerms coeffs.toArray is.toArray bds) i - b) / t.c) - 1 := by
      omega
    have hkhi : -((linOtherMax (linTerms coeffs.toArray is.toArray bds) i - b) / t.c) - 1 < t.hi := by
      omega
    simpa [atomSlot, negLe] using
      (evalLit_negLe_none (d := view.doms.getD t.s DomC.empty) hlo hhi hklo hkhi)
  · subst hl
    have hnew := linPruneGeNeg_newHi_ge_lo
      (terms := linTerms coeffs.toArray is.toArray bds) (i := i) (t := t)
      (b := b) hterm hneg hb
    have hkhi : (b - linOtherMax (linTerms coeffs.toArray is.toArray bds) i) / t.c < t.hi := hlt
    simpa [atomSlot, posLe] using
      (evalLit_posLe_none (d := view.doms.getD t.s DomC.empty) hlo hhi hnew hkhi)

theorem linPruneGe_other_lits_evalLit_false (_p : CompiledProblem DomConstraint)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (bds : Array (Int × Int))
    (hbds : linExtractBounds view.doms is.toArray = some bds)
    (hWF : ViewWF view is.toArray)
    {l : Literal} {reason : Clause}
    (hprune : (l, reason) ∈ linPrunesGe (linTerms coeffs.toArray is.toArray bds) b) :
    ∀ q ∈ reason, q ≠ l →
      (view.doms.getD (atomSlot q.atom) DomC.empty).evalLit q = some false := by
  let terms := linTerms coeffs.toArray is.toArray bds
  have hbdsize : bds.size = is.toArray.size := (linExtractBounds_spec hbds).1
  obtain ⟨i, t, hterm, hbranch⟩ := linPrunesGe_mem hprune
  have hreason : reason = linOtherMaxLits terms i ++ [l] := by
    rcases hbranch with ⟨_, _, _, hr⟩ | ⟨_, _, _, _, hr⟩ <;> exact hr
  intro q hq hne
  have hqOther : q ∈ linOtherMaxLits terms i := by
    rw [hreason] at hq
    rcases List.mem_append.mp hq with h | h
    · exact h
    · exact absurd (List.mem_singleton.mp h) hne
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (by
    simpa [linOtherMaxLits, linMaxLits] using hqOther)
  have hu' : u ∈ terms := List.mem_of_mem_eraseIdx hu
  have humem : u.s ∈ is.toArray.toList :=
    linTerms_slot_mem (cs := coeffs.toArray) (slots := is.toArray)
      (bds := bds) hsize hbdsize hu'
  have hwf : (view.doms.getD u.s DomC.empty).WF := hWF.dom_wf humem
  obtain ⟨hlo, hhi⟩ := linTerms_mem_bounds hsize hbds hu'
  simpa [atomSlot_linMaxNegLit] using linMaxNegLit_evalLit_false hwf hlo hhi

/-! ## The equality plan -/

def linEqPlan (terms : List LinTerm) (b : Int) : LinPlan :=
  if b < linTotalMin terms then
    { conflict? := some (linConflictLits terms), prunes := [] }
  else if linTotalMax terms < b then
    { conflict? := some (linMaxLits terms), prunes := [] }
  else
    { conflict? := none, prunes := linPrunes terms b ++ linPrunesGe terms b }

/-- Runtime twin of `linEqPlan`: computes `(totalMin, totalMax, maxSpan)` in
one pass over `terms.toArray` and skips each side whose `maxSpan ≤ slack`. -/
def linEqPlanFast (terms : List LinTerm) (b : Int) : LinPlan :=
  let arr := terms.toArray
  let s := linArrSummaryGo arr 0 0 0 0
  let totalMin := s.1
  let totalMax := s.2.1
  let maxSpan := s.2.2
  if b < totalMin then
    { conflict? := some (linConflictLits terms), prunes := [] }
  else if totalMax < b then
    { conflict? := some (linMaxLits terms), prunes := [] }
  else
    let pLe := if maxSpan ≤ b - totalMin then [] else linPrunesFastAt terms arr totalMin b
    let pGe := if maxSpan ≤ totalMax - b then [] else linPrunesGeFastAt terms arr totalMax b
    { conflict? := none, prunes := if pLe.isEmpty then pGe else if pGe.isEmpty then pLe else pLe ++ pGe }

@[csimp] theorem linEqPlan_eq_fast : @linEqPlan = @linEqPlanFast := by
  funext terms b
  unfold linEqPlan linEqPlanFast
  dsimp only
  have hs := linArrSummaryGo_spec terms.toArray terms.toArray.size 0 0 0 0 (by omega)
  dsimp only at hs
  have hmin : (linArrSummaryGo terms.toArray 0 0 0 0).1 = linTotalMin terms := by
    simpa using hs.1
  have hmax : (linArrSummaryGo terms.toArray 0 0 0 0).2.1 = linTotalMax terms := by
    simpa using hs.2.1
  rw [hmin, hmax]
  by_cases hminb : b < linTotalMin terms
  · rw [if_pos hminb, if_pos hminb]
  · by_cases hmaxb : linTotalMax terms < b
    · rw [if_neg hminb, if_neg hminb, if_pos hmaxb, if_pos hmaxb]
    · rw [if_neg hminb, if_neg hminb, if_neg hmaxb, if_neg hmaxb]
      have hpLe : (if (linArrSummaryGo terms.toArray 0 0 0 0).2.2 ≤ b - linTotalMin terms then []
          else linPrunesFastAt terms terms.toArray (linTotalMin terms) b) = linPrunes terms b := by
        by_cases hsp : (linArrSummaryGo terms.toArray 0 0 0 0).2.2 ≤ b - linTotalMin terms
        · rw [if_pos hsp]
          exact (linPrunes_eq_nil_of_span_le (fun t ht => by
            have h1 := hs.2.2.2 t (by simpa using ht); omega)).symm
        · rw [if_neg hsp]
          rw [show linPrunesFastAt terms terms.toArray (linTotalMin terms) b =
              linPrunesFast terms b from rfl, ← linPrunes_eq_fast]
      have hpGe : (if (linArrSummaryGo terms.toArray 0 0 0 0).2.2 ≤ linTotalMax terms - b then []
          else linPrunesGeFastAt terms terms.toArray (linTotalMax terms) b) = linPrunesGe terms b := by
        by_cases hsp : (linArrSummaryGo terms.toArray 0 0 0 0).2.2 ≤ linTotalMax terms - b
        · rw [if_pos hsp]
          exact (linPrunesGe_eq_nil_of_span_le (fun t ht => by
            have h1 := hs.2.2.2 t (by simpa using ht); omega)).symm
        · rw [if_neg hsp]
          rw [show linPrunesGeFastAt terms terms.toArray (linTotalMax terms) b =
              linPrunesGeFast terms b from rfl, ← linPrunesGe_eq_fast]
      rw [hpLe, hpGe]
      congr 1
      cases linPrunes terms b <;> cases linPrunesGe terms b <;> simp

theorem linEqPlan_conflict_cases {terms : List LinTerm} {b : Int} {ls : List Literal}
    (h : (linEqPlan terms b).conflict? = some ls) :
    (b < linTotalMin terms ∧ ls = linConflictLits terms) ∨
      (linTotalMax terms < b ∧ ls = linMaxLits terms) := by
  unfold linEqPlan at h
  split at h
  · rename_i hmin
    left
    exact ⟨hmin, (Option.some.inj h).symm⟩
  · split at h
    · rename_i hmax
      right
      exact ⟨hmax, (Option.some.inj h).symm⟩
    · simp at h

theorem linEqPlan_conflict_none_cases {terms : List LinTerm} {b : Int}
    (h : (linEqPlan terms b).conflict? = none) :
    ¬ b < linTotalMin terms ∧ ¬ linTotalMax terms < b := by
  unfold linEqPlan at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · constructor <;> omega

theorem linEqPlan_prunes_cases {terms : List LinTerm} {b : Int}
    {l : Literal} {r : Clause}
    (h : (l, r) ∈ (linEqPlan terms b).prunes) :
    (l, r) ∈ linPrunes terms b ∨ (l, r) ∈ linPrunesGe terms b := by
  unfold linEqPlan at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · exact List.mem_append.mp h

theorem linEqPlan_conf_entailed {terms : List LinTerm} {b : Int} {ls : List Literal}
    (h : (linEqPlan terms b).conflict? = some ls) {a : Assignment}
    (hint : ∀ t ∈ terms, ∃ x, slotInt a t.s = some x)
    (hdot : linDotSum terms a = b) : Clause.SatisfiedBy ls a := by
  rcases linEqPlan_conflict_cases h with ⟨hconf, rfl⟩ | ⟨hconf, rfl⟩
  · exact linConflict_satisfied hint hdot hconf
  · exact linMaxConflict_satisfied hint hdot hconf

theorem linEqPlan_prunes_entailed {terms : List LinTerm} {b : Int}
    {l : Literal} {r : Clause}
    (h : (l, r) ∈ (linEqPlan terms b).prunes) {a : Assignment}
    (hint : ∀ t ∈ terms, ∃ x, slotInt a t.s = some x)
    (hdot : linDotSum terms a = b) : Clause.SatisfiedBy r a := by
  rcases linEqPlan_prunes_cases h with h | h
  · exact linPrunes_reason_satisfied hint (by omega) h
  · exact linPrunesGe_reason_satisfied hint (by omega) h

def linEqOutWith (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : DomConstraint.linEq coeffs is b ∈ p.constraints)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (bds : Array (Int × Int))
    (hbds : linExtractBounds view.doms is.toArray = some bds) : PropOut p T :=
  linPlanOut p T (linEqPlan (linTerms coeffs.toArray is.toArray bds) b)
    (fun ls hls a ha hacc => by
      obtain ⟨hint, hdot⟩ :=
        linEq_accepts_facts p coeffs is b view hmem hsize bds hbds hacc
      exact linEqPlan_conf_entailed hls hint hdot)
    (fun l r hpr a ha hacc => by
      obtain ⟨hint, hdot⟩ :=
        linEq_accepts_facts p coeffs is b view hmem hsize bds hbds hacc
      exact linEqPlan_prunes_entailed hpr hint hdot)

theorem linEqOutWith_run_conflict (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : DomConstraint.linEq coeffs is b ∈ p.constraints)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (bds : Array (Int × Int))
    (hbds : linExtractBounds view.doms is.toArray = some bds)
    {ec : EClause p T}
    (h : linEqOutWith p T coeffs is b view hmem hsize bds hbds = .conflict ec) :
    ∃ ls, (linEqPlan (linTerms coeffs.toArray is.toArray bds) b).conflict? = some ls ∧
      T.decodeClause ec.lits = ls ∧ Entailed p ls := by
  unfold linEqOutWith at h
  exact linPlanOut_run_conflict p T _ _ _ h

theorem linEqOutWith_run_prune (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : DomConstraint.linEq coeffs is b ∈ p.constraints)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (bds : Array (Int × Int))
    (hbds : linExtractBounds view.doms is.toArray = some bds)
    {ps : Array (PLit × EClause p T)}
    (h : linEqOutWith p T coeffs is b view hmem hsize bds hbds = .prune ps) :
    (linEqPlan (linTerms coeffs.toArray is.toArray bds) b).conflict? = none ∧
      (linEqPlan (linTerms coeffs.toArray is.toArray bds) b).prunes ≠ [] ∧
      (∀ q ∈ ps.toList, ∃ (l : Literal) (r : Clause),
        (l, r) ∈ (linEqPlan (linTerms coeffs.toArray is.toArray bds) b).prunes ∧
          q.1.lit = l ∧ T.decodeClause q.2.lits = r ∧ Entailed p r) := by
  unfold linEqOutWith at h
  exact linPlanOut_run_prune p T _ _ _ h

private def linMaxPLitsArrGo (cs : Array Int) (slots : Array Nat) (bds : Array (Int × Int))
    (i : Nat) (acc : Array PLit) : Array PLit :=
  if hi : i < slots.size then
    let c := cs[i]!
    let s := slots[i]
    let bd := bds[i]!
    linMaxPLitsArrGo cs slots bds (i + 1) (acc.push (pLit (linMaxNegLit s c bd.1 bd.2)))
  else acc
termination_by slots.size - i

def linMaxPLitsArr (cs : Array Int) (slots : Array Nat) (bds : Array (Int × Int)) : Array PLit :=
  linMaxPLitsArrGo cs slots bds 0 (Array.mkEmpty slots.size)

private theorem linMaxPLitsArrGo_toList (cs : Array Int) (slots : Array Nat)
    (bds : Array (Int × Int)) (hcs : cs.size = slots.size) (hbds : bds.size = slots.size) :
    ∀ (k i : Nat) (acc : Array PLit), slots.size - i = k →
      (linMaxPLitsArrGo cs slots bds i acc).toList =
        acc.toList ++ ((linTerms cs slots bds).drop i).map (fun t => pLit (linMaxNegLit t.s t.c t.lo t.hi)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro i acc hk
      rw [linMaxPLitsArrGo.eq_1]
      by_cases hi : i < slots.size
      · simp only [hi, ↓reduceDIte]
        have hlen : (linTerms cs slots bds).length = slots.size := linTerms_length hcs hbds
        have hi' : i < (linTerms cs slots bds).length := by omega
        obtain ⟨c, s, lo, hi2, hc, hs, hb, hte⟩ := linTerms_getElem?_some hcs hbds hi
        have hget : (linTerms cs slots bds)[i]'hi' = ⟨c, s, lo, hi2⟩ := by
          rw [List.getElem?_eq_getElem hi'] at hte; exact Option.some.inj hte
        have hci : cs[i]! = c := by
          have hi_cs : i < cs.size := by omega
          rw [Array.getElem?_eq_getElem hi_cs] at hc
          have hce : cs[i]'hi_cs = c := Option.some.inj hc
          simp [hi_cs, hce]
        have hsi : slots[i]'hi = s := by
          rw [Array.getElem?_eq_getElem hi] at hs; exact Option.some.inj hs
        have hbi : bds[i]! = (lo, hi2) := by
          have hi_b : i < bds.size := by omega
          rw [Array.getElem?_eq_getElem hi_b] at hb
          have hbe : bds[i]'hi_b = (lo, hi2) := Option.some.inj hb
          simp [hi_b, hbe]
        have hdrop : (linTerms cs slots bds).drop i =
            ⟨c, s, lo, hi2⟩ :: (linTerms cs slots bds).drop (i + 1) := by
          rw [List.drop_eq_getElem_cons hi', hget]
        rw [ih (slots.size - (i + 1)) (by omega) (i + 1) _ rfl]
        rw [Array.toList_push, List.append_assoc, List.singleton_append, hdrop, List.map_cons,
          hci, hsi, hbi]
      · simp only [hi, ↓reduceDIte]
        have hlen : (linTerms cs slots bds).length = slots.size := linTerms_length hcs hbds
        rw [List.drop_eq_nil_of_le (by omega)]
        simp

theorem linMaxPLitsArr_toList {cs : Array Int} {slots : Array Nat}
    {bds : Array (Int × Int)} (hcs : cs.size = slots.size) (hbds : bds.size = slots.size) :
    (linMaxPLitsArr cs slots bds).toList =
      (linMaxLits (linTerms cs slots bds)).map pLit := by
  unfold linMaxPLitsArr linMaxLits
  rw [linMaxPLitsArrGo_toList cs slots bds hcs hbds slots.size 0 _ (by omega)]
  simp [List.map_map, Function.comp_def]

private def linEqSummaryGo (cs : Array Int) (bds : Array (Int × Int))
    (i : Nat) (tmin tmax maxSpan : Int) : Int × Int × Int :=
  if h : i < cs.size then
    let c := cs[i]
    let bd := bds[i]!
    let lo := bd.1
    let hi := bd.2
    if lo == hi then
      let v := if c == 1 then lo else if c == -1 then -lo else c * lo
      linEqSummaryGo cs bds (i + 1) (tmin + v) (tmax + v) maxSpan
    else if c == 1 then
      let sp := hi - lo
      linEqSummaryGo cs bds (i + 1) (tmin + lo) (tmax + hi) (if sp > maxSpan then sp else maxSpan)
    else if c == -1 then
      let sp := hi - lo
      linEqSummaryGo cs bds (i + 1) (tmin - hi) (tmax - lo) (if sp > maxSpan then sp else maxSpan)
    else if 0 ≤ c then
      let tlo := c * lo
      let thi := c * hi
      let sp := thi - tlo
      linEqSummaryGo cs bds (i + 1) (tmin + tlo) (tmax + thi) (if sp > maxSpan then sp else maxSpan)
    else
      let tlo := c * hi
      let thi := c * lo
      let sp := thi - tlo
      linEqSummaryGo cs bds (i + 1) (tmin + tlo) (tmax + thi) (if sp > maxSpan then sp else maxSpan)
  else (tmin, tmax, maxSpan)
termination_by cs.size - i

private theorem linEqSummaryGo_spec (cs : Array Int) (slots : Array Nat) (bds : Array (Int × Int))
    (hcs : cs.size = slots.size) (hbds : bds.size = slots.size) :
    ∀ (k i : Nat) (tmin tmax maxSpan : Int), cs.size - i = k → 0 ≤ maxSpan →
      let r := linEqSummaryGo cs bds i tmin tmax maxSpan
      r.1 = tmin + linTotalMin ((linTerms cs slots bds).drop i) ∧
      r.2.1 = tmax + linTotalMax ((linTerms cs slots bds).drop i) ∧
      maxSpan ≤ r.2.2 ∧
      (∀ t ∈ (linTerms cs slots bds).drop i, t.max - t.min ≤ r.2.2) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro i tmin tmax maxSpan hk hms0
      rw [linEqSummaryGo.eq_1]
      by_cases hi : i < cs.size
      · simp only [hi, ↓reduceDIte]
        have hi_s : i < slots.size := by omega
        have hlen : (linTerms cs slots bds).length = slots.size := linTerms_length hcs hbds
        have hi' : i < (linTerms cs slots bds).length := by omega
        obtain ⟨c, s, lo, hi2, hc, hs, hb, hte⟩ := linTerms_getElem?_some hcs hbds hi_s
        have hget : (linTerms cs slots bds)[i]'hi' = ⟨c, s, lo, hi2⟩ := by
          rw [List.getElem?_eq_getElem hi'] at hte; exact Option.some.inj hte
        have hci : cs[i]'hi = c := by
          rw [Array.getElem?_eq_getElem hi] at hc; exact Option.some.inj hc
        have hbi : bds[i]! = (lo, hi2) := by
          have hi_b : i < bds.size := by omega
          rw [Array.getElem?_eq_getElem hi_b] at hb
          have hbe : bds[i]'hi_b = (lo, hi2) := Option.some.inj hb
          simp [hi_b, hbe]
        have hdrop : (linTerms cs slots bds).drop i =
            ⟨c, s, lo, hi2⟩ :: (linTerms cs slots bds).drop (i + 1) := by
          rw [List.drop_eq_getElem_cons hi', hget]
        simp only [hci, hbi]
        rw [hdrop, linTotalMin, linTotalMax]
        have hstep : ∀ (dmin dmax sp : Int),
            LinTerm.min ⟨c, s, lo, hi2⟩ = dmin →
            LinTerm.max ⟨c, s, lo, hi2⟩ = dmax →
            dmax - dmin = sp →
            let ms' := if sp > maxSpan then sp else maxSpan
            let r := linEqSummaryGo cs bds (i + 1) (tmin + dmin) (tmax + dmax) ms'
            r.1 = tmin + (linTotalMin ((linTerms cs slots bds).drop (i + 1)) + LinTerm.min ⟨c, s, lo, hi2⟩) ∧
            r.2.1 = tmax + (linTotalMax ((linTerms cs slots bds).drop (i + 1)) + LinTerm.max ⟨c, s, lo, hi2⟩) ∧
            maxSpan ≤ r.2.2 ∧
            (∀ u ∈ (⟨c, s, lo, hi2⟩ : LinTerm) :: (linTerms cs slots bds).drop (i + 1),
              u.max - u.min ≤ r.2.2) := by
          intro dmin dmax sp hdmin hdmax hsp
          have hms1 : maxSpan ≤ (if sp > maxSpan then sp else maxSpan) := by split <;> omega
          have hms2 : sp ≤ (if sp > maxSpan then sp else maxSpan) := by split <;> omega
          have hrec := ih (cs.size - (i + 1)) (by omega) (i + 1)
            (tmin + dmin) (tmax + dmax) (if sp > maxSpan then sp else maxSpan) rfl (by omega)
          dsimp only at hrec ⊢
          refine ⟨by omega, by omega, by omega, ?_⟩
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · omega
          · exact hrec.2.2.2 u hu'
        by_cases hEq : (lo == hi2) = true
        · simp only [hEq, ↓reduceIte]
          have hloeq : lo = hi2 := beq_iff_eq.mp hEq
          subst hloeq
          have hv : (if (c == 1) = true then lo else if (c == -1) = true then -lo else c * lo) = c * lo := by
            by_cases hc1 : (c == 1) = true
            · simp [hc1, beq_iff_eq.mp hc1]
            · by_cases hcm1 : (c == -1) = true
              · simp [hc1, hcm1, beq_iff_eq.mp hcm1]
              · simp [hc1, hcm1]
          have hrec := ih (cs.size - (i + 1)) (by omega) (i + 1)
            (tmin + (if (c == 1) = true then lo else if (c == -1) = true then -lo else c * lo))
            (tmax + (if (c == 1) = true then lo else if (c == -1) = true then -lo else c * lo))
            maxSpan rfl hms0
          dsimp only at hrec ⊢
          have hmin0 : LinTerm.min ⟨c, s, lo, lo⟩ = c * lo := by
            unfold LinTerm.min linTermMin; split <;> rfl
          have hmax0 : LinTerm.max ⟨c, s, lo, lo⟩ = c * lo := by
            unfold LinTerm.max linTermMax; split <;> rfl
          refine ⟨by rw [hv] at hrec ⊢; omega, by rw [hv] at hrec ⊢; omega, hrec.2.2.1, ?_⟩
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · omega
          · exact hrec.2.2.2 u hu'
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
          by_cases hc1 : (c == 1) = true
          · simp only [hc1, ↓reduceIte]
            have : c = 1 := beq_iff_eq.mp hc1; subst this
            exact hstep lo hi2 (hi2 - lo) (by simp [LinTerm.min, linTermMin])
              (by simp [LinTerm.max, linTermMax]) rfl
          · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
            by_cases hcm1 : (c == -1) = true
            · simp only [hcm1, ↓reduceIte]
              have : c = -1 := beq_iff_eq.mp hcm1; subst this
              have hsub1 : tmin - hi2 = tmin + (-hi2) := by omega
              have hsub2 : tmax - lo = tmax + (-lo) := by omega
              rw [hsub1, hsub2]
              exact hstep (-hi2) (-lo) (hi2 - lo) (by simp [LinTerm.min, linTermMin])
                (by simp [LinTerm.max, linTermMax]) (by omega)
            · simp only [hcm1, Bool.false_eq_true, ↓reduceIte]
              by_cases hpos : 0 ≤ c
              · simp only [hpos, ↓reduceIte]
                exact hstep (c * lo) (c * hi2) (c * hi2 - c * lo)
                  (by simp [LinTerm.min, linTermMin, hpos])
                  (by simp [LinTerm.max, linTermMax, hpos]) rfl
              · simp only [hpos, ↓reduceIte]
                exact hstep (c * hi2) (c * lo) (c * lo - c * hi2)
                  (by simp [LinTerm.min, linTermMin, hpos])
                  (by simp [LinTerm.max, linTermMax, hpos]) rfl
      · simp only [hi, ↓reduceDIte]
        have hlen : (linTerms cs slots bds).length = slots.size := linTerms_length hcs hbds
        rw [List.drop_eq_nil_of_le (by omega), linTotalMin, linTotalMax]
        refine ⟨by omega, by omega, Int.le_refl _, by intro _ hm; simp at hm⟩

/-- Direct-`Array PLit` linear-`≥` prune loop over hoisted `(cs, slots, bds)`. -/
def linGePrunesArrGo (p : CompiledProblem DomConstraint) (T : LitTable)
    (cs : Array Int) (slots : Array Nat) (bds : Array (Int × Int))
    (total b slack : Int) (base : Array PLit)
    (hcs : cs.size = slots.size) (hbds : bds.size = slots.size)
    (htot : total = linTotalMax (linTerms cs slots bds))
    (hsl : slack = total - b)
    (hbase : base.toList = (linMaxLits (linTerms cs slots bds)).map pLit)
    (hent : ∀ l r, (l, r) ∈ linPrunesGe (linTerms cs slots bds) b → Entailed p r)
    (i : Nat) (acc : Array (PLit × EClause p T)) : Array (PLit × EClause p T) :=
  if hi : i < slots.size then
    let c := cs[i]'(by omega)
    let s := slots[i]
    let bd := bds[i]'(by omega)
    let lo := bd.1
    let hi2 := bd.2
    if hpos : 0 < c then
      if hsp : slack < c * (hi2 - lo) then
        let newLo := -((total - c * hi2 - b) / c)
        if hlt : lo < newLo then
          let lit := negLe s (newLo - 1)
          let pl := pLit lit
          let lits := arrayErasePush base i pl
          let ec : EClause p T := ⟨lits, by
            have hdec : T.decodeClause lits =
                linOtherMaxLits (linTerms cs slots bds) i ++ [lit] := by
              change lits.toList.map PLit.lit = _
              rw [arrayErasePush_toList, hbase, List.map_append, List.map_singleton,
                list_map_eraseIdx_pLit, List.map_map]
              have hid : (PLit.lit ∘ pLit) = id := by funext x; rfl
              rw [hid, List.map_id]
              simp only [linOtherMaxLits, linMaxLits, list_map_eraseIdx_gen]
              rfl
            rw [hdec]
            apply hent lit
            unfold linPrunesGe
            rw [List.mem_filterMap]
            have hlen : (linTerms cs slots bds).length = slots.size := linTerms_length hcs hbds
            obtain ⟨c', s', lo', hi', hc, hs, hb, hte⟩ := linTerms_getElem?_some hcs hbds hi
            have hcEq : c' = c := by
              rw [Array.getElem?_eq_getElem (by omega)] at hc; exact (Option.some.inj hc).symm
            have hsEq : s' = s := by
              rw [Array.getElem?_eq_getElem hi] at hs; exact (Option.some.inj hs).symm
            have hbEq : (lo', hi') = (lo, hi2) := by
              rw [Array.getElem?_eq_getElem (by omega)] at hb; exact (Option.some.inj hb).symm
            subst hcEq; subst hsEq
            have hloEq : lo' = lo := congrArg Prod.fst hbEq
            have hhiEq : hi' = hi2 := congrArg Prod.snd hbEq
            subst hloEq; subst hhiEq
            have hsum := linTotalMax_eq_eraseIdx_add hte
            have hmax : LinTerm.max ⟨c, s, lo, hi2⟩ = c * hi2 := by
              simp [LinTerm.max, linTermMax, Int.le_of_lt hpos]
            have hother : linOtherMax (linTerms cs slots bds) i = total - c * hi2 := by
              unfold linOtherMax; omega
            refine ⟨i, List.mem_range.mpr (by omega), ?_⟩
            dsimp only [newLo] at hlt
            simp only [hte, hpos, hother, hlt, ↓reduceIte]
            rfl⟩
          linGePrunesArrGo p T cs slots bds total b slack base hcs hbds htot hsl hbase hent
            (i + 1) (acc.push (pl, ec))
        else
          linGePrunesArrGo p T cs slots bds total b slack base hcs hbds htot hsl hbase hent (i + 1) acc
      else
        linGePrunesArrGo p T cs slots bds total b slack base hcs hbds htot hsl hbase hent (i + 1) acc
    else if hneg : c < 0 then
      if hsp : slack < (-c) * (hi2 - lo) then
        let newHi := (b - (total - c * lo)) / c
        if hlt : newHi < hi2 then
          let lit := posLe s newHi
          let pl := pLit lit
          let lits := arrayErasePush base i pl
          let ec : EClause p T := ⟨lits, by
            have hdec : T.decodeClause lits =
                linOtherMaxLits (linTerms cs slots bds) i ++ [lit] := by
              change lits.toList.map PLit.lit = _
              rw [arrayErasePush_toList, hbase, List.map_append, List.map_singleton,
                list_map_eraseIdx_pLit, List.map_map]
              have hid : (PLit.lit ∘ pLit) = id := by funext x; rfl
              rw [hid, List.map_id]
              simp only [linOtherMaxLits, linMaxLits, list_map_eraseIdx_gen]
              rfl
            rw [hdec]
            apply hent lit
            unfold linPrunesGe
            rw [List.mem_filterMap]
            have hlen : (linTerms cs slots bds).length = slots.size := linTerms_length hcs hbds
            obtain ⟨c', s', lo', hi', hc, hs, hb, hte⟩ := linTerms_getElem?_some hcs hbds hi
            have hcEq : c' = c := by
              rw [Array.getElem?_eq_getElem (by omega)] at hc; exact (Option.some.inj hc).symm
            have hsEq : s' = s := by
              rw [Array.getElem?_eq_getElem hi] at hs; exact (Option.some.inj hs).symm
            have hbEq : (lo', hi') = (lo, hi2) := by
              rw [Array.getElem?_eq_getElem (by omega)] at hb; exact (Option.some.inj hb).symm
            subst hcEq; subst hsEq
            have hloEq : lo' = lo := congrArg Prod.fst hbEq
            have hhiEq : hi' = hi2 := congrArg Prod.snd hbEq
            subst hloEq; subst hhiEq
            have hsum := linTotalMax_eq_eraseIdx_add hte
            have hmax : LinTerm.max ⟨c, s, lo, hi2⟩ = c * lo := by
              have hnot : ¬ 0 ≤ c := by omega
              simp [LinTerm.max, linTermMax, hnot]
            have hother : linOtherMax (linTerms cs slots bds) i = total - c * lo := by
              unfold linOtherMax; omega
            refine ⟨i, List.mem_range.mpr (by omega), ?_⟩
            dsimp only [newHi] at hlt
            simp only [hte, hpos, hneg, hother, hlt, ↓reduceIte]
            rfl⟩
          linGePrunesArrGo p T cs slots bds total b slack base hcs hbds htot hsl hbase hent
            (i + 1) (acc.push (pl, ec))
        else
          linGePrunesArrGo p T cs slots bds total b slack base hcs hbds htot hsl hbase hent (i + 1) acc
      else
        linGePrunesArrGo p T cs slots bds total b slack base hcs hbds htot hsl hbase hent (i + 1) acc
    else
      linGePrunesArrGo p T cs slots bds total b slack base hcs hbds htot hsl hbase hent (i + 1) acc
  else acc
termination_by slots.size - i

theorem linGePrunesArrGo_proj (p : CompiledProblem DomConstraint) (T : LitTable)
    (cs : Array Int) (slots : Array Nat) (bds : Array (Int × Int))
    (total b slack : Int) (base : Array PLit)
    (hcs : cs.size = slots.size) (hbds : bds.size = slots.size)
    (htot : total = linTotalMax (linTerms cs slots bds))
    (hsl : slack = total - b)
    (hbase : base.toList = (linMaxLits (linTerms cs slots bds)).map pLit)
    (hent : ∀ l r, (l, r) ∈ linPrunesGe (linTerms cs slots bds) b → Entailed p r) :
    ∀ (k i : Nat) (acc : Array (PLit × EClause p T)), slots.size - i = k →
      (linGePrunesArrGo p T cs slots bds total b slack base hcs hbds htot hsl hbase hent i acc).toList.map
        (fun q => (q.1, q.2.lits.toList)) =
        acc.toList.map (fun q => (q.1, q.2.lits.toList)) ++
          ((List.range' i (slots.size - i)).filterMap fun j =>
            match (linTerms cs slots bds)[j]? with
            | none => none
            | some t =>
                let otherMax := linOtherMax (linTerms cs slots bds) j
                if 0 < t.c then
                  let newLo := -((otherMax - b) / t.c)
                  if t.lo < newLo then
                    some (negLe t.s (newLo - 1), linOtherMaxLits (linTerms cs slots bds) j ++ [negLe t.s (newLo - 1)])
                  else none
                else if t.c < 0 then
                  let newHi := (b - otherMax) / t.c
                  if newHi < t.hi then
                    some (posLe t.s newHi, linOtherMaxLits (linTerms cs slots bds) j ++ [posLe t.s newHi])
                  else none
                else none).map (fun q => (pLit q.1, q.2.map pLit)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro i acc hk
      rw [linGePrunesArrGo.eq_1]
      by_cases hi : i < slots.size
      · simp only [hi, ↓reduceDIte]
        have hsub : slots.size - i = (slots.size - (i + 1)) + 1 := by omega
        rw [hsub, List.range'_succ, List.filterMap_cons]
        obtain ⟨c, s, lo, hi2, hc, hs, hb, hte⟩ := linTerms_getElem?_some hcs hbds hi
        have hcEq : cs[i]'(by omega) = c := by
          rw [Array.getElem?_eq_getElem (by omega)] at hc; exact Option.some.inj hc
        have hsEq : slots[i]'hi = s := by
          rw [Array.getElem?_eq_getElem hi] at hs; exact Option.some.inj hs
        have hbEq : bds[i]'(by omega) = (lo, hi2) := by
          rw [Array.getElem?_eq_getElem (by omega)] at hb; exact Option.some.inj hb
        simp only [hcEq, hsEq, hbEq, hte]
        have hsum := linTotalMax_eq_eraseIdx_add hte
        by_cases hpos : 0 < c
        · have hmax : LinTerm.max ⟨c, s, lo, hi2⟩ = c * hi2 := by
            simp [LinTerm.max, linTermMax, Int.le_of_lt hpos]
          have hother : linOtherMax (linTerms cs slots bds) i = total - c * hi2 := by
            unfold linOtherMax; omega
          simp only [hpos, hother, ↓reduceIte, ↓reduceDIte]
          by_cases hlt : lo < -((total - c * hi2 - b) / c)
          · have hsp : slack < c * (hi2 - lo) := by
              have hdivlt : (total - c * hi2 - b) / c < -lo := by omega
              have h1 := (Int.ediv_lt_iff_lt_mul hpos).mp hdivlt
              rw [Int.mul_sub]
              have h2 : (-lo) * c = -(c * lo) := by rw [Int.neg_mul, Int.mul_comm]
              omega
            simp only [hsp, hlt, ↓reduceIte, ↓reduceDIte, List.map_cons]
            rw [ih (slots.size - (i + 1)) (by omega) (i + 1) _ rfl]
            rw [Array.toList_push, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
            congr 1; congr 1; congr 1
            rw [arrayErasePush_toList, hbase, list_map_eraseIdx_pLit]
            simp [linOtherMaxLits, linMaxLits, list_map_eraseIdx_gen]
          · simp only [hlt, ↓reduceIte, ↓reduceDIte]
            by_cases hsp : slack < c * (hi2 - lo)
            · simp only [hsp, ↓reduceDIte]
              exact ih (slots.size - (i + 1)) (by omega) (i + 1) acc rfl
            · simp only [hsp, ↓reduceDIte]
              exact ih (slots.size - (i + 1)) (by omega) (i + 1) acc rfl
        · simp only [hpos, ↓reduceIte, ↓reduceDIte]
          by_cases hneg : c < 0
          · have hmax : LinTerm.max ⟨c, s, lo, hi2⟩ = c * lo := by
              have hnot : ¬ 0 ≤ c := by omega
              simp [LinTerm.max, linTermMax, hnot]
            have hother : linOtherMax (linTerms cs slots bds) i = total - c * lo := by
              unfold linOtherMax; omega
            simp only [hneg, hother, ↓reduceIte, ↓reduceDIte]
            by_cases hlt : (b - (total - c * lo)) / c < hi2
            · have hsp : slack < (-c) * (hi2 - lo) := by
                have hdiv : (b - (total - c * lo)) / c = -((b - (total - c * lo)) / (-c)) := by
                  have hd := Int.ediv_neg (b - (total - c * lo)) (-c)
                  have hnn : -(-c) = c := by omega
                  rw [hnn] at hd; exact hd
                rw [hdiv] at hlt
                have hle1 : -hi2 + 1 ≤ (b - (total - c * lo)) / (-c) := by omega
                have hm : 0 < -c := by omega
                have h1 := (Int.le_ediv_iff_mul_le hm).mp hle1
                rw [Int.add_mul, Int.one_mul, Int.neg_mul_neg, Int.mul_comm hi2 c] at h1
                rw [Int.mul_sub, Int.neg_mul, Int.neg_mul]
                omega
              simp only [hsp, hlt, ↓reduceIte, ↓reduceDIte, List.map_cons]
              rw [ih (slots.size - (i + 1)) (by omega) (i + 1) _ rfl]
              rw [Array.toList_push, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
              congr 1; congr 1; congr 1
              rw [arrayErasePush_toList, hbase, list_map_eraseIdx_pLit]
              simp [linOtherMaxLits, linMaxLits, list_map_eraseIdx_gen]
            · simp only [hlt, ↓reduceIte, ↓reduceDIte]
              by_cases hsp : slack < (-c) * (hi2 - lo)
              · simp only [hsp, ↓reduceDIte]
                exact ih (slots.size - (i + 1)) (by omega) (i + 1) acc rfl
              · simp only [hsp, ↓reduceDIte]
                exact ih (slots.size - (i + 1)) (by omega) (i + 1) acc rfl
          · simp only [hneg, ↓reduceIte, ↓reduceDIte]
            exact ih (slots.size - (i + 1)) (by omega) (i + 1) acc rfl
      · simp only [hi, ↓reduceDIte]
        have hz : slots.size - i = 0 := by omega
        simp [hz]

/-- Zero-list-allocation `linEq` output operating directly on hoisted `(cs, slots, bds)`. -/
def linEqOutArr (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (cs : Array Int) (slots : Array Nat)
    (b : Int) (view : EngineView)
    (hmem : DomConstraint.linEq coeffs is b ∈ p.constraints)
    (hcsEq : cs = coeffs.toArray) (hslotsEq : slots = is.toArray)
    (hsize : cs.size = slots.size)
    (bds : Array (Int × Int))
    (hbds : linExtractBounds view.doms slots = some bds) : PropOut p T :=
  have hbdsize : bds.size = slots.size := (linExtractBounds_spec hbds).1
  let sum := linEqSummaryGo cs bds 0 0 0 0
  let totalMin := sum.1
  let totalMax := sum.2.1
  let maxSpan := sum.2.2
  have hspec := linEqSummaryGo_spec cs slots bds hsize hbdsize cs.size 0 0 0 0 (by omega) (Int.le_refl 0)
  have htotMin : totalMin = linTotalMin (linTerms cs slots bds) := by
    have := hspec.1; simpa [totalMin, sum] using this
  have htotMax : totalMax = linTotalMax (linTerms cs slots bds) := by
    have := hspec.2.1; simpa [totalMax, sum] using this
  if hconfMin : b < totalMin then
    let base := linMinPLitsArr cs slots bds
    .conflict ⟨base, by
      have hdec : T.decodeClause base = linConflictLits (linTerms cs slots bds) := by
        change base.toList.map PLit.lit = _
        rw [linMinPLitsArr_toList hsize hbdsize, List.map_map]
        have hid : (PLit.lit ∘ pLit) = id := by funext x; rfl
        rw [hid, List.map_id]
      rw [hdec]
      subst hcsEq; subst hslotsEq
      intro a _ hacc
      obtain ⟨hint, hdot⟩ := linEq_accepts_facts p coeffs is b view hmem hsize bds hbds hacc
      exact linConflict_satisfied hint hdot (by omega)⟩
  else if hconfMax : totalMax < b then
    let base := linMaxPLitsArr cs slots bds
    .conflict ⟨base, by
      have hdec : T.decodeClause base = linMaxLits (linTerms cs slots bds) := by
        change base.toList.map PLit.lit = _
        rw [linMaxPLitsArr_toList hsize hbdsize, List.map_map]
        have hid : (PLit.lit ∘ pLit) = id := by funext x; rfl
        rw [hid, List.map_id]
      rw [hdec]
      subst hcsEq; subst hslotsEq
      intro a _ hacc
      obtain ⟨hint, hdot⟩ := linEq_accepts_facts p coeffs is b view hmem hsize bds hbds hacc
      exact linMaxConflict_satisfied hint hdot (by omega)⟩
  else
    let slackLe := b - totalMin
    let slackGe := totalMax - b
    if maxSpan ≤ slackLe && maxSpan ≤ slackGe then .fix
    else
      let acc0 : Array (PLit × EClause p T) := Array.mkEmpty 4
      let acc1 :=
        if maxSpan ≤ slackLe then acc0
        else
          let baseMin := linMinPLitsArr cs slots bds
          linLePrunesArrGo p T cs slots bds totalMin b slackLe baseMin
            hsize hbdsize htotMin rfl (linMinPLitsArr_toList hsize hbdsize)
            (fun l r hr a _ hacc => by
              subst hcsEq; subst hslotsEq
              obtain ⟨hint, hdot⟩ := linEq_accepts_facts p coeffs is b view hmem hsize bds hbds hacc
              exact linPrunes_reason_satisfied hint (by omega) hr)
            0 acc0
      let acc2 :=
        if maxSpan ≤ slackGe then acc1
        else
          let baseMax := linMaxPLitsArr cs slots bds
          linGePrunesArrGo p T cs slots bds totalMax b slackGe baseMax
            hsize hbdsize htotMax rfl (linMaxPLitsArr_toList hsize hbdsize)
            (fun l r hr a _ hacc => by
              subst hcsEq; subst hslotsEq
              obtain ⟨hint, hdot⟩ := linEq_accepts_facts p coeffs is b view hmem hsize bds hbds hacc
              exact linPrunesGe_reason_satisfied hint (by omega) hr)
            0 acc1
      if acc2.isEmpty then .fix else .prune acc2

private theorem linPlanOut_cases (p : CompiledProblem DomConstraint) (T : LitTable)
    (plan : LinPlan)
    (hconf : ∀ ls, plan.conflict? = some ls → Entailed p ls)
    (hprune : ∀ l r, (l, r) ∈ plan.prunes → Entailed p r) :
    (∀ ls, plan.conflict? = some ls → ∀ (ec : EClause p T),
      ec.lits.toList = ls.map pLit → linPlanOut p T plan hconf hprune = .conflict ec) ∧
    (plan.conflict? = none → plan.prunes = [] → linPlanOut p T plan hconf hprune = .fix) ∧
    (plan.conflict? = none → plan.prunes ≠ [] → ∀ (ps : Array (PLit × EClause p T)),
      ps.toList.map (fun q => (q.1, q.2.lits.toList)) =
        plan.prunes.map (fun q => (pLit q.1, q.2.map pLit)) →
      linPlanOut p T plan hconf hprune = .prune ps) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ls hls ec hlits
    unfold linPlanOut
    split
    · rename_i ls' hls'
      rw [hls] at hls'
      injection hls' with hEq
      subst hEq
      congr 1
      cases ec with
      | mk lits ent =>
          simp only [EClause.ofLiterals, EClause.ofLits]
          have h1 : Array.map pLit ls.toArray = lits := by
            apply Array.toList_inj.mp
            simpa using hlits.symm
          subst h1
          rfl
    · rename_i hnone
      rw [hls] at hnone
      cases hnone
  · intro hc hp
    exact linPlanOut_run_fix_of_no_prunes p T plan hconf hprune hc hp
  · intro hc hne ps hproj
    unfold linPlanOut
    split
    · rename_i ls hls
      rw [hc] at hls
      cases hls
    · split
      · rename_i hnil
        exact absurd hnil hne
      · congr 1
        apply Array.toList_inj.mp
        apply list_prune_eq_of_proj
        rw [List.toList_toArray, hproj]
        exact list_attach_map_ofLiterals_proj p T plan.prunes (fun x hx => hprune x.1 x.2 hx)

theorem linEqOutArr_eq (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (cs : Array Int) (slots : Array Nat)
    (b : Int) (view : EngineView)
    (hmem : DomConstraint.linEq coeffs is b ∈ p.constraints)
    (hcsEq : cs = coeffs.toArray) (hslotsEq : slots = is.toArray)
    (hsize : cs.size = slots.size)
    (bds : Array (Int × Int))
    (hbds : linExtractBounds view.doms slots = some bds) :
    linEqOutArr p T coeffs is cs slots b view hmem hcsEq hslotsEq hsize bds hbds =
      linEqOutWith p T coeffs is b view hmem (by rw [← hcsEq, ← hslotsEq]; exact hsize)
        bds (by rw [← hslotsEq]; exact hbds) := by
  subst hcsEq; subst hslotsEq
  unfold linEqOutArr linEqOutWith
  dsimp only
  have hbdsize : bds.size = is.toArray.size := (linExtractBounds_spec hbds).1
  have hspec := linEqSummaryGo_spec coeffs.toArray is.toArray bds hsize hbdsize
    coeffs.toArray.size 0 0 0 0 (by omega) (Int.le_refl 0)
  dsimp only at hspec
  have htotMin : (linEqSummaryGo coeffs.toArray bds 0 0 0 0).1 =
      linTotalMin (linTerms coeffs.toArray is.toArray bds) := by simpa using hspec.1
  have htotMax : (linEqSummaryGo coeffs.toArray bds 0 0 0 0).2.1 =
      linTotalMax (linTerms coeffs.toArray is.toArray bds) := by simpa using hspec.2.1
  have hcases := linPlanOut_cases p T (linEqPlan (linTerms coeffs.toArray is.toArray bds) b)
    (fun ls hls a _ hacc => by
      obtain ⟨hint, hdot⟩ := linEq_accepts_facts p coeffs is b view hmem hsize bds hbds hacc
      exact linEqPlan_conf_entailed hls hint hdot)
    (fun l r hpr a _ hacc => by
      obtain ⟨hint, hdot⟩ := linEq_accepts_facts p coeffs is b view hmem hsize bds hbds hacc
      exact linEqPlan_prunes_entailed hpr hint hdot)
  by_cases hconfMin : b < linTotalMin (linTerms coeffs.toArray is.toArray bds)
  · have hconfMin' : b < (linEqSummaryGo coeffs.toArray bds 0 0 0 0).1 := by rw [htotMin]; exact hconfMin
    rw [dite_eq_left hconfMin']
    exact (hcases.1 (linConflictLits (linTerms coeffs.toArray is.toArray bds))
      (by unfold linEqPlan; rw [ite_eq_left hconfMin]) _
      (linMinPLitsArr_toList hsize hbdsize)).symm
  · have hconfMin' : ¬ b < (linEqSummaryGo coeffs.toArray bds 0 0 0 0).1 := by rw [htotMin]; exact hconfMin
    rw [dite_eq_right hconfMin']
    by_cases hconfMax : linTotalMax (linTerms coeffs.toArray is.toArray bds) < b
    · have hconfMax' : (linEqSummaryGo coeffs.toArray bds 0 0 0 0).2.1 < b := by rw [htotMax]; exact hconfMax
      rw [dite_eq_left hconfMax']
      exact (hcases.1 (linMaxLits (linTerms coeffs.toArray is.toArray bds))
        (by unfold linEqPlan; rw [ite_eq_right hconfMin, ite_eq_left hconfMax]) _
        (linMaxPLitsArr_toList hsize hbdsize)).symm
    · have hconfMax' : ¬ (linEqSummaryGo coeffs.toArray bds 0 0 0 0).2.1 < b := by rw [htotMax]; exact hconfMax
      rw [dite_eq_right hconfMax']
      have hplanNone : (linEqPlan (linTerms coeffs.toArray is.toArray bds) b).conflict? = none := by
        unfold linEqPlan; rw [ite_eq_right hconfMin, ite_eq_right hconfMax]
      have hplanPrunes : (linEqPlan (linTerms coeffs.toArray is.toArray bds) b).prunes =
          linPrunes (linTerms coeffs.toArray is.toArray bds) b ++
            linPrunesGe (linTerms coeffs.toArray is.toArray bds) b := by
        unfold linEqPlan; rw [ite_eq_right hconfMin, ite_eq_right hconfMax]
      have hnilLe : (linEqSummaryGo coeffs.toArray bds 0 0 0 0).2.2 ≤
          b - (linEqSummaryGo coeffs.toArray bds 0 0 0 0).1 →
          linPrunes (linTerms coeffs.toArray is.toArray bds) b = [] := fun hsp =>
        linPrunes_eq_nil_of_span_le (fun t ht => by
          have hle := hspec.2.2.2 t (by simpa using ht)
          omega)
      have hnilGe : (linEqSummaryGo coeffs.toArray bds 0 0 0 0).2.2 ≤
          (linEqSummaryGo coeffs.toArray bds 0 0 0 0).2.1 - b →
          linPrunesGe (linTerms coeffs.toArray is.toArray bds) b = [] := fun hsp =>
        linPrunesGe_eq_nil_of_span_le (fun t ht => by
          have hle := hspec.2.2.2 t (by simpa using ht)
          omega)
      by_cases hboth :
          (decide ((linEqSummaryGo coeffs.toArray bds 0 0 0 0).2.2 ≤
              b - (linEqSummaryGo coeffs.toArray bds 0 0 0 0).1) &&
            decide ((linEqSummaryGo coeffs.toArray bds 0 0 0 0).2.2 ≤
              (linEqSummaryGo coeffs.toArray bds 0 0 0 0).2.1 - b)) = true
      · rw [ite_eq_left hboth]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hboth
        exact (hcases.2.1 hplanNone (by rw [hplanPrunes, hnilLe hboth.1, hnilGe hboth.2]; rfl)).symm
      · rw [ite_eq_right hboth]
        have hlen : (linTerms coeffs.toArray is.toArray bds).length = is.toArray.size :=
          linTerms_length hsize hbdsize
        have hrange : List.range' 0 (is.toArray.size - 0) =
            List.range (linTerms coeffs.toArray is.toArray bds).length := by
          rw [Nat.sub_zero, hlen, List.range_eq_range']
        let acc0 : Array (PLit × EClause p T) := Array.mkEmpty 4
        let acc1 :=
          if (linEqSummaryGo coeffs.toArray bds 0 0 0 0).2.2 ≤
              b - (linEqSummaryGo coeffs.toArray bds 0 0 0 0).1 then acc0
          else
            linLePrunesArrGo p T coeffs.toArray is.toArray bds
              (linEqSummaryGo coeffs.toArray bds 0 0 0 0).1 b
              (b - (linEqSummaryGo coeffs.toArray bds 0 0 0 0).1)
              (linMinPLitsArr coeffs.toArray is.toArray bds) hsize hbdsize htotMin rfl
              (linMinPLitsArr_toList hsize hbdsize)
              (fun l r hr a _ hacc => by
                obtain ⟨hint, hdot⟩ := linEq_accepts_facts p coeffs is b view hmem hsize bds hbds hacc
                exact linPrunes_reason_satisfied hint (by omega) hr)
              0 acc0
        let acc2 :=
          if (linEqSummaryGo coeffs.toArray bds 0 0 0 0).2.2 ≤
              (linEqSummaryGo coeffs.toArray bds 0 0 0 0).2.1 - b then acc1
          else
            linGePrunesArrGo p T coeffs.toArray is.toArray bds
              (linEqSummaryGo coeffs.toArray bds 0 0 0 0).2.1 b
              ((linEqSummaryGo coeffs.toArray bds 0 0 0 0).2.1 - b)
              (linMaxPLitsArr coeffs.toArray is.toArray bds) hsize hbdsize htotMax rfl
              (linMaxPLitsArr_toList hsize hbdsize)
              (fun l r hr a _ hacc => by
                obtain ⟨hint, hdot⟩ := linEq_accepts_facts p coeffs is b view hmem hsize bds hbds hacc
                exact linPrunesGe_reason_satisfied hint (by omega) hr)
              0 acc1
        have hacc1 : acc1.toList.map (fun q => (q.1, q.2.lits.toList)) =
            (linPrunes (linTerms coeffs.toArray is.toArray bds) b).map (fun q => (pLit q.1, q.2.map pLit)) := by
          dsimp only [acc1]
          by_cases hsp : (linEqSummaryGo coeffs.toArray bds 0 0 0 0).2.2 ≤
              b - (linEqSummaryGo coeffs.toArray bds 0 0 0 0).1
          · rw [ite_eq_left hsp, hnilLe hsp]
            rfl
          · rw [ite_eq_right hsp]
            refine (linLePrunesArrGo_proj p T coeffs.toArray is.toArray bds _ b _ _
              hsize hbdsize htotMin rfl (linMinPLitsArr_toList hsize hbdsize) _
              is.toArray.size 0 acc0 (by omega)).trans ?_
            have hemp : acc0.toList = [] := rfl
            rw [hemp, List.map_nil, List.nil_append]
            unfold linPrunes
            rw [← hrange]
        have hacc2 : acc2.toList.map (fun q => (q.1, q.2.lits.toList)) =
            (linEqPlan (linTerms coeffs.toArray is.toArray bds) b).prunes.map
              (fun q => (pLit q.1, q.2.map pLit)) := by
          rw [hplanPrunes]
          dsimp only [acc2]
          by_cases hsp : (linEqSummaryGo coeffs.toArray bds 0 0 0 0).2.2 ≤
              (linEqSummaryGo coeffs.toArray bds 0 0 0 0).2.1 - b
          · rw [ite_eq_left hsp, hnilGe hsp, List.append_nil]
            exact hacc1
          · rw [ite_eq_right hsp]
            refine (linGePrunesArrGo_proj p T coeffs.toArray is.toArray bds _ b _ _
              hsize hbdsize htotMax rfl (linMaxPLitsArr_toList hsize hbdsize) _
              is.toArray.size 0 acc1 (by omega)).trans ?_
            rw [hacc1, List.map_append]
            congr 1
            unfold linPrunesGe
            rw [← hrange]
            rfl
        change (if acc2.isEmpty then PropOut.fix else PropOut.prune acc2) = _
        by_cases hemp : acc2.isEmpty = true
        · rw [ite_eq_left hemp]
          have hnil : (linEqPlan (linTerms coeffs.toArray is.toArray bds) b).prunes = [] := by
            rw [Array.isEmpty_iff_size_eq_zero, ← Array.length_toList] at hemp
            have h0 : ((linEqPlan (linTerms coeffs.toArray is.toArray bds) b).prunes.map
                (fun q => (pLit q.1, q.2.map pLit))).length = 0 := by
              rw [← hacc2, List.length_map, hemp]
            rw [List.length_map, List.length_eq_zero_iff] at h0
            exact h0
          exact (hcases.2.1 hplanNone hnil).symm
        · rw [ite_eq_right hemp]
          have hne : (linEqPlan (linTerms coeffs.toArray is.toArray bds) b).prunes ≠ [] := by
            intro hnil
            have h0 : acc2.toList.length = 0 := by
              have hm : (acc2.toList.map (fun q => (q.1, q.2.lits.toList))).length = 0 := by
                rw [hacc2, hnil]; rfl
              simpa using hm
            exact hemp (Array.isEmpty_iff_size_eq_zero.mpr (by rw [← Array.length_toList]; exact h0))
          exact (hcases.2.2 hplanNone hne acc2 hacc2).symm

@[noinline] def linEqRun (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int)
    (hmem : DomConstraint.linEq coeffs is b ∈ p.constraints) (ctx : LinPropCtx)
    (hcs : ctx.cs = coeffs.toArray) (hslots : ctx.slots = is.toArray)
    (hb : ctx.b = b) (hsize : ctx.cs.size = ctx.slots.size)
    (view : EngineView) : PropOut p T :=
  if linSkipScan view.doms ctx.cs ctx.slots ctx.b 2 then .fix
  else
    match hbds : linExtractBounds view.doms ctx.slots with
    | none => .fix
    | some bds =>
        linEqOutArr p T coeffs is ctx.cs ctx.slots ctx.b view
          (hb ▸ hmem) hcs hslots hsize bds hbds

/-- Membership-explicit bounded linear equality propagator. -/
def linEqPropWith (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int)
    (hmem : DomConstraint.linEq coeffs is b ∈ p.constraints) : PropV2 p T :=
  let dc := DomConstraint.linEq coeffs is b
  let cs := coeffs.toArray
  let slots := is.toArray
  let vars := (dcSlotsFull dc).toArray
  let events := slots.map fun s => (s, .bounds)
  if hsize : cs.size = slots.size then
    let ctx : LinPropCtx := ⟨cs, slots, b⟩
    { vars := vars
      events := events
      run := fun view => linEqRun p T coeffs is b hmem ctx rfl rfl rfl hsize view }
  else
    { vars := vars
      events := events
      run := fun _ => .fix }

@[simp] theorem linEqPropWith_vars (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int)
    (hmem : DomConstraint.linEq coeffs is b ∈ p.constraints) :
    (linEqPropWith p T coeffs is b hmem).vars = (dcSlotsFull (DomConstraint.linEq coeffs is b)).toArray := by
  unfold linEqPropWith; dsimp only; split <;> rfl

theorem linEqPropWith_run_conflict (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : DomConstraint.linEq coeffs is b ∈ p.constraints)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (hWF : ViewWF view is.toArray)
    {ec : EClause p T}
    (h : (linEqPropWith p T coeffs is b hmem).run view = .conflict ec) :
    ∃ bds terms, linExtractBounds view.doms is.toArray = some bds ∧
      terms = linTerms coeffs.toArray is.toArray bds ∧
      ((b < linTotalMin terms ∧ T.decodeClause ec.lits = linConflictLits terms) ∨
        (linTotalMax terms < b ∧ T.decodeClause ec.lits = linMaxLits terms)) ∧
      Entailed p (T.decodeClause ec.lits) ∧
      (∀ l ∈ T.decodeClause ec.lits,
        (view.doms.getD (atomSlot l.atom) DomC.empty).evalLit l = some false) := by
  unfold linEqPropWith at h
  dsimp only at h
  by_cases hsize' : coeffs.toArray.size = is.toArray.size
  · rw [dif_pos hsize'] at h
    unfold linEqRun at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i bds hbds
        rw [linEqOutArr_eq] at h
        obtain ⟨ls, hls, hdec, hent⟩ :=
          linEqOutWith_run_conflict p T coeffs is b view hmem hsize' bds hbds h
        rcases linEqPlan_conflict_cases hls with ⟨hconf, hlsEq⟩ | ⟨hconf, hlsEq⟩
        · have hdec' : T.decodeClause ec.lits =
              linConflictLits (linTerms coeffs.toArray is.toArray bds) := hdec.trans hlsEq
          have hent' : Entailed p (T.decodeClause ec.lits) := by
            rw [hdec', ← hlsEq]
            exact hent
          have hfalse := linConflict_lits_evalLit_false p coeffs is b view hsize bds hbds hWF
          refine ⟨bds, linTerms coeffs.toArray is.toArray bds, hbds, rfl,
            Or.inl ⟨hconf, hdec'⟩, hent', ?_⟩
          intro l hl
          rw [hdec'] at hl
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
          simpa [atomSlot_linMinNegLit] using hfalse t ht
        · have hdec' : T.decodeClause ec.lits =
              linMaxLits (linTerms coeffs.toArray is.toArray bds) := hdec.trans hlsEq
          have hent' : Entailed p (T.decodeClause ec.lits) := by
            rw [hdec', ← hlsEq]
            exact hent
          have hfalse := linMaxConflict_lits_evalLit_false p coeffs is b view hsize bds hbds hWF
          refine ⟨bds, linTerms coeffs.toArray is.toArray bds, hbds, rfl,
            Or.inr ⟨hconf, hdec'⟩, hent', ?_⟩
          intro l hl
          rw [hdec'] at hl
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
          simpa [atomSlot_linMaxNegLit] using hfalse t ht
  · rw [dif_neg hsize'] at h
    cases h

theorem linEqPropWith_run_prune (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : DomConstraint.linEq coeffs is b ∈ p.constraints)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (hWF : ViewWF view is.toArray)
    {ps : Array (PLit × EClause p T)}
    (h : (linEqPropWith p T coeffs is b hmem).run view = .prune ps) :
    ∃ bds terms, linExtractBounds view.doms is.toArray = some bds ∧
      terms = linTerms coeffs.toArray is.toArray bds ∧
      ¬ b < linTotalMin terms ∧ ¬ linTotalMax terms < b ∧
      (∀ q ∈ ps.toList, ∃ (l : Literal) (reason : Clause),
        ((l, reason) ∈ linPrunes terms b ∨ (l, reason) ∈ linPrunesGe terms b) ∧
          q.1.lit = l ∧ T.decodeClause q.2.lits = reason ∧ Entailed p reason ∧
          (view.doms.getD (atomSlot l.atom) DomC.empty).evalLit l = none ∧
          (∀ q' ∈ reason, q' ≠ l →
            (view.doms.getD (atomSlot q'.atom) DomC.empty).evalLit q' = some false)) := by
  unfold linEqPropWith at h
  dsimp only at h
  by_cases hsize' : coeffs.toArray.size = is.toArray.size
  · rw [dif_pos hsize'] at h
    unfold linEqRun at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i bds hbds
        rw [linEqOutArr_eq] at h
        obtain ⟨hconf, _hne, hqfacts⟩ :=
          linEqOutWith_run_prune p T coeffs is b view hmem hsize' bds hbds h
        have hnone := linEqPlan_conflict_none_cases (terms := linTerms coeffs.toArray is.toArray bds) hconf
        refine ⟨bds, linTerms coeffs.toArray is.toArray bds, hbds, rfl, hnone.1, hnone.2, ?_⟩
        intro q hq
        obtain ⟨l, r, hpr, hlit, hdec, hent⟩ := hqfacts q hq
        have hmem' : (l, r) ∈ linPrunes (linTerms coeffs.toArray is.toArray bds) b ∨
            (l, r) ∈ linPrunesGe (linTerms coeffs.toArray is.toArray bds) b :=
          linEqPlan_prunes_cases hpr
        refine ⟨l, r, hmem', hlit, hdec, hent, ?_, ?_⟩
        · rcases hmem' with h | h
          · exact linPrune_lit_evalLit_none p coeffs is b view hsize bds hbds hWF
              (by omega) h
          · exact linPruneGe_lit_evalLit_none p coeffs is b view hsize bds hbds hWF
              (by omega) h
        · rcases hmem' with h | h
          · exact linPrune_other_lits_evalLit_false p coeffs is b view hsize bds hbds hWF h
          · exact linPruneGe_other_lits_evalLit_false p coeffs is b view hsize bds hbds hWF h
  · rw [dif_neg hsize'] at h
    cases h

theorem linEqPropWith_conflict_entailed (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : DomConstraint.linEq coeffs is b ∈ p.constraints)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (hWF : ViewWF view is.toArray)
    {ec : EClause p T}
    (h : (linEqPropWith p T coeffs is b hmem).run view = .conflict ec) :
    Entailed p (T.decodeClause ec.lits) := by
  obtain ⟨bds, terms, hbds, hterms, hcases, hent, hfalse⟩ :=
    linEqPropWith_run_conflict p T coeffs is b view hmem hsize hWF h
  exact hent

theorem linEqPropWith_conflict_lits_false (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : DomConstraint.linEq coeffs is b ∈ p.constraints)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (hWF : ViewWF view is.toArray)
    {ec : EClause p T}
    (h : (linEqPropWith p T coeffs is b hmem).run view = .conflict ec) :
    ∀ l ∈ T.decodeClause ec.lits,
      (view.doms.getD (atomSlot l.atom) DomC.empty).evalLit l = some false := by
  obtain ⟨bds, terms, hbds, hterms, hcases, hent, hfalse⟩ :=
    linEqPropWith_run_conflict p T coeffs is b view hmem hsize hWF h
  exact hfalse

theorem linEqPropWith_prune_reason_entailed (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : DomConstraint.linEq coeffs is b ∈ p.constraints)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (hWF : ViewWF view is.toArray)
    {ps : Array (PLit × EClause p T)}
    (h : (linEqPropWith p T coeffs is b hmem).run view = .prune ps)
    {q : PLit × EClause p T} (hq : q ∈ ps.toList) :
    Entailed p (T.decodeClause q.2.lits) := by
  obtain ⟨bds, terms, hbds, hterms, hnotmin, hnotmax, hqfacts⟩ :=
    linEqPropWith_run_prune p T coeffs is b view hmem hsize hWF h
  obtain ⟨l, reason, hmem', hlit, hdec, hent, hnone, hother⟩ := hqfacts q hq
  rwa [hdec]

theorem linEqPropWith_prune_lit_none (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : DomConstraint.linEq coeffs is b ∈ p.constraints)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (hWF : ViewWF view is.toArray)
    {ps : Array (PLit × EClause p T)}
    (h : (linEqPropWith p T coeffs is b hmem).run view = .prune ps)
    {q : PLit × EClause p T} (hq : q ∈ ps.toList) :
    (view.doms.getD (atomSlot q.1.lit.atom) DomC.empty).evalLit q.1.lit = none ∧
      ∀ q' ∈ T.decodeClause q.2.lits, q' ≠ q.1.lit →
        (view.doms.getD (atomSlot q'.atom) DomC.empty).evalLit q' = some false := by
  obtain ⟨bds, terms, hbds, hterms, hnotmin, hnotmax, hqfacts⟩ :=
    linEqPropWith_run_prune p T coeffs is b view hmem hsize hWF h
  obtain ⟨l, reason, hmem', hlit, hdec, hent, hnone, hother⟩ := hqfacts q hq
  refine ⟨?_, ?_⟩
  · rwa [hlit]
  · intro q' hq' hne
    rw [hdec] at hq'
    exact hother q' hq' (by rwa [hlit] at hne)

theorem linEqPropWith_run_fix_of_size_ne (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (_hmem : DomConstraint.linEq coeffs is b ∈ p.constraints)
    (hsize : coeffs.length ≠ is.length) :
    (linEqPropWith p T coeffs is b _hmem).run view = .fix := by
  unfold linEqPropWith
  dsimp only
  have hne : coeffs.toArray.size ≠ is.toArray.size := by
    simpa using hsize
  rw [dif_neg hne]

/-! ## Initial-domain filtered linear equality explanations -/

/-- Whether the `linMax` explanation literal for a term with coefficient `c`,
current bounds `bd`, and initial bounds `ibd` has been tightened from its
initial domain (and therefore must be included in the reason clause). -/
@[inline] def linMaxActive (c : Int) (bd ibd : Int × Int) : Bool :=
  if 0 ≤ c then decide (bd.2 < ibd.2) else decide (ibd.1 < bd.1)

/-- Predicate at term index `j` for `linMax` active-literal filtering. -/
def linMaxActiveAt (cs : Array Int) (bds initBds : Array (Int × Int)) (j : Nat) : Bool :=
  linMaxActive (cs.getD j 0) (bds.getD j (0, 0)) (initBds.getD j (0, 0))

theorem linMaxNegLit_not_true_of_inactive {p : CompiledProblem DomConstraint}
    {s : Nat} {c lo hi ilo ihi : Int}
    (hinact : linMaxActive c (lo, hi) (ilo, ihi) = false)
    (hbd : ∀ a ∈ allAssigns p.domains, ∀ v : Int, slotInt a s = some v → ilo ≤ v ∧ v ≤ ihi) :
    ∀ a ∈ allAssigns p.domains, (linMaxNegLit s c lo hi).eval a ≠ some true := by
  intro a ha htrue
  unfold linMaxNegLit at htrue
  unfold linMaxActive at hinact
  by_cases hc : 0 ≤ c
  · simp only [hc, ↓reduceIte, decide_eq_false_iff_not] at hinact
    simp only [hc, ↓reduceIte] at htrue
    obtain ⟨v, hv, hlt⟩ := (eval_negLe_iff a s hi).mp htrue
    have ⟨_, hhi⟩ := hbd a ha v hv
    omega
  · simp only [hc, ↓reduceIte, decide_eq_false_iff_not] at hinact
    simp only [hc, ↓reduceIte] at htrue
    obtain ⟨v, hv, hle⟩ := (eval_posLe_iff a s (lo - 1)).mp htrue
    have ⟨hlo, _⟩ := hbd a ha v hv
    omega

private def linMaxPLitsArrInitGo (cs : Array Int) (slots : Array Nat)
    (bds initBds : Array (Int × Int)) (i : Nat) (acc : Array PLit) : Array PLit :=
  if h : i < slots.size then
    let c := cs[i]!
    let bd := bds[i]!
    let ibd := initBds[i]!
    if linMaxActive c bd ibd then
      let s := slots[i]
      linMaxPLitsArrInitGo cs slots bds initBds (i + 1)
        (acc.push (pLit (linMaxNegLit s c bd.1 bd.2)))
    else
      linMaxPLitsArrInitGo cs slots bds initBds (i + 1) acc
  else acc
termination_by slots.size - i

/-- Direct sparse `Array PLit` of `linMaxNegLit` for only those terms whose
relevant bound has been tightened from its initial domain. -/
def linMaxPLitsArrInit (cs : Array Int) (slots : Array Nat)
    (bds initBds : Array (Int × Int)) : Array PLit :=
  linMaxPLitsArrInitGo cs slots bds initBds 0 (Array.mkEmpty (min slots.size 16))

private theorem linMaxPLitsArrInitGo_toList (cs : Array Int) (slots : Array Nat)
    (bds initBds : Array (Int × Int))
    (hcs : cs.size = slots.size) (hbds : bds.size = slots.size)
    (hibds : initBds.size = slots.size) :
    ∀ (k i : Nat) (acc : Array PLit), slots.size - i = k →
      (linMaxPLitsArrInitGo cs slots bds initBds i acc).toList =
        acc.toList ++
          filterByIdx (linMaxActiveAt cs bds initBds)
            (((linTerms cs slots bds).drop i).map (fun t => pLit (linMaxNegLit t.s t.c t.lo t.hi))) i := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro i acc hk
      rw [linMaxPLitsArrInitGo.eq_1]
      by_cases hi : i < slots.size
      · simp only [hi, ↓reduceDIte]
        have hlen : (linTerms cs slots bds).length = slots.size := linTerms_length hcs hbds
        have hi' : i < (linTerms cs slots bds).length := by omega
        obtain ⟨c, s, lo, hi2, hc, hs, hb, hte⟩ := linTerms_getElem?_some hcs hbds hi
        have hget : (linTerms cs slots bds)[i]'hi' = ⟨c, s, lo, hi2⟩ := by
          rw [List.getElem?_eq_getElem hi'] at hte; exact Option.some.inj hte
        have hi_cs : i < cs.size := by omega
        have hi_b : i < bds.size := by omega
        have hi_ib : i < initBds.size := by omega
        have hci : cs[i]! = c := by
          rw [Array.getElem?_eq_getElem hi_cs] at hc
          have hce : cs[i]'hi_cs = c := Option.some.inj hc
          simp [hi_cs, hce]
        have hcd : cs.getD i 0 = c := by
          rw [Array.getElem?_eq_getElem hi_cs] at hc
          simp [Array.getD, hi_cs, Option.some.inj hc]
        have hsi : slots[i]'hi = s := by
          rw [Array.getElem?_eq_getElem hi] at hs; exact Option.some.inj hs
        have hbi : bds[i]! = (lo, hi2) := by
          rw [Array.getElem?_eq_getElem hi_b] at hb
          have hbe : bds[i]'hi_b = (lo, hi2) := Option.some.inj hb
          simp [hi_b, hbe]
        have hbdD : bds.getD i (0, 0) = (lo, hi2) := by
          rw [Array.getElem?_eq_getElem hi_b] at hb
          simp [Array.getD, hi_b, Option.some.inj hb]
        have hibEq : initBds[i]! = initBds.getD i (0, 0) := by
          simp [Array.getD, hi_ib]
        have hact : linMaxActive cs[i]! bds[i]! initBds[i]! =
            linMaxActiveAt cs bds initBds i := by
          unfold linMaxActiveAt
          rw [hci, hcd, hbi, hbdD, hibEq]
        have hdrop : (linTerms cs slots bds).drop i =
            ⟨c, s, lo, hi2⟩ :: (linTerms cs slots bds).drop (i + 1) := by
          rw [List.drop_eq_getElem_cons hi', hget]
        rw [hdrop, List.map_cons, filterByIdx, hact]
        cases hp : linMaxActiveAt cs bds initBds i with
        | true =>
            simp only [↓reduceIte]
            rw [ih (slots.size - (i + 1)) (by omega) (i + 1) _ rfl]
            rw [Array.toList_push, List.append_assoc, List.singleton_append, hci, hsi, hbi]
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ih (slots.size - (i + 1)) (by omega) (i + 1) acc rfl
      · simp only [hi, ↓reduceDIte]
        have hlen : (linTerms cs slots bds).length = slots.size := linTerms_length hcs hbds
        rw [List.drop_eq_nil_of_le (by omega)]
        simp [filterByIdx]

theorem linMaxPLitsArrInit_toList {cs : Array Int} {slots : Array Nat}
    {bds initBds : Array (Int × Int)}
    (hcs : cs.size = slots.size) (hbds : bds.size = slots.size)
    (hibds : initBds.size = slots.size) :
    (linMaxPLitsArrInit cs slots bds initBds).toList =
      filterByIdx (linMaxActiveAt cs bds initBds)
        ((linMaxLits (linTerms cs slots bds)).map pLit) 0 := by
  unfold linMaxPLitsArrInit linMaxLits
  rw [linMaxPLitsArrInitGo_toList cs slots bds initBds hcs hbds hibds slots.size 0 _ (by omega)]
  simp [List.map_map, Function.comp_def]

/-- Direct-`Array PLit` linear-`≥` prune loop with initial-bound filtering. -/
def linGePrunesArrInitGo (p : CompiledProblem DomConstraint) (T : LitTable)
    (cs : Array Int) (slots : Array Nat) (bds initBds : Array (Int × Int))
    (total b slack : Int) (base : Array PLit)
    (hcs : cs.size = slots.size) (hbds : bds.size = slots.size)
    (hibds : initBds.size = slots.size)
    (htot : total = linTotalMax (linTerms cs slots bds))
    (hsl : slack = total - b)
    (hbase : base.toList =
      filterByIdx (linMaxActiveAt cs bds initBds)
        ((linMaxLits (linTerms cs slots bds)).map pLit) 0)
    (hent : ∀ l r, (l, r) ∈ linPrunesGe (linTerms cs slots bds) b → Entailed p r)
    (hinit : ∀ (j : Nat) (hj : j < slots.size) (a : Assignment),
      a ∈ allAssigns p.domains →
      ∀ v : Int, slotInt a slots[j] = some v →
        (initBds.getD j (0, 0)).1 ≤ v ∧ v ≤ (initBds.getD j (0, 0)).2)
    (i k : Nat) (hk : k = countTrue (linMaxActiveAt cs bds initBds) i)
    (acc : Array (PLit × EClause p T)) : Array (PLit × EClause p T) :=
  if hi : i < slots.size then
    let c := cs[i]'(by omega)
    let s := slots[i]
    let bd := bds[i]'(by omega)
    let ibd := initBds[i]'(by omega)
    let lo := bd.1
    let hi2 := bd.2
    let act := linMaxActive c bd ibd
    let k' := if act then k + 1 else k
    have hactEq : act = linMaxActiveAt cs bds initBds i := by
      simp [act, linMaxActiveAt, Array.getD, show i < cs.size by omega,
        show i < bds.size by omega, show i < initBds.size by omega, c, bd, ibd]
    have hk' : k' = countTrue (linMaxActiveAt cs bds initBds) (i + 1) := by
      simp only [k', hactEq, countTrue, hk]
      cases linMaxActiveAt cs bds initBds i <;> simp
    if hpos : 0 < c then
      if hsp : slack < c * (hi2 - lo) then
        let newLo := -((total - c * hi2 - b) / c)
        if hlt : lo < newLo then
          let lit := negLe s (newLo - 1)
          let pl := pLit lit
          let lits := if act then arrayErasePush base k pl else base.push pl
          let ec : EClause p T := ⟨lits, by
            have hpr : (lit, linOtherMaxLits (linTerms cs slots bds) i ++ [lit]) ∈
                linPrunesGe (linTerms cs slots bds) b := by
              unfold linPrunesGe
              rw [List.mem_filterMap]
              have hlen : (linTerms cs slots bds).length = slots.size := linTerms_length hcs hbds
              obtain ⟨c', s', lo', hi', hc, hs, hb, hte⟩ := linTerms_getElem?_some hcs hbds hi
              have hcEq : c' = c := by
                rw [Array.getElem?_eq_getElem (by omega)] at hc; exact (Option.some.inj hc).symm
              have hsEq : s' = s := by
                rw [Array.getElem?_eq_getElem hi] at hs; exact (Option.some.inj hs).symm
              have hbEq : (lo', hi') = (lo, hi2) := by
                rw [Array.getElem?_eq_getElem (by omega)] at hb; exact (Option.some.inj hb).symm
              subst hcEq; subst hsEq
              have hloEq : lo' = lo := congrArg Prod.fst hbEq
              have hhiEq : hi' = hi2 := congrArg Prod.snd hbEq
              subst hloEq; subst hhiEq
              have hsum := linTotalMax_eq_eraseIdx_add hte
              have hmax : LinTerm.max ⟨c, s, lo, hi2⟩ = c * hi2 := by
                simp [LinTerm.max, linTermMax, Int.le_of_lt hpos]
              have hother : linOtherMax (linTerms cs slots bds) i = total - c * hi2 := by
                unfold linOtherMax; omega
              refine ⟨i, List.mem_range.mpr (by omega), ?_⟩
              dsimp only [newLo] at hlt
              simp only [hte, hpos, hother, hlt, ↓reduceIte]
              rfl
            have hdec : T.decodeClause lits =
                (if linMaxActiveAt cs bds initBds i then
                  (filterByIdx (linMaxActiveAt cs bds initBds)
                    (linMaxLits (linTerms cs slots bds)) 0).eraseIdx
                    (countTrue (linMaxActiveAt cs bds initBds) i)
                 else
                  filterByIdx (linMaxActiveAt cs bds initBds)
                    (linMaxLits (linTerms cs slots bds)) 0) ++ [lit] := by
              change lits.toList.map PLit.lit = _
              have hbaseMap : base.toList.map PLit.lit =
                  filterByIdx (linMaxActiveAt cs bds initBds)
                    (linMaxLits (linTerms cs slots bds)) 0 := by
                rw [hbase, filterByIdx_map, List.map_map]
                have hid : (PLit.lit ∘ pLit) = id := by funext x; rfl
                rw [hid, List.map_id]
              dsimp only [lits]
              rw [hactEq, hk]
              cases hpa : linMaxActiveAt cs bds initBds i with
              | true =>
                  simp only [↓reduceIte, arrayErasePush_toList, List.map_append,
                    List.map_singleton]
                  rw [← list_map_eraseIdx_gen, hbaseMap]
                  rfl
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_push,
                    List.map_append, List.map_singleton, hbaseMap]
                  rfl
            rw [hdec]
            apply entailed_of_drop_false (hent lit _ hpr)
            intro l hl hnot
            rw [List.mem_append] at hl hnot
            rcases hl with hlOther | hlLit
            · have hnotRem : l ∉ (if linMaxActiveAt cs bds initBds i then
                  (filterByIdx (linMaxActiveAt cs bds initBds)
                    (linMaxLits (linTerms cs slots bds)) 0).eraseIdx
                    (countTrue (linMaxActiveAt cs bds initBds) i)
                else
                  filterByIdx (linMaxActiveAt cs bds initBds)
                    (linMaxLits (linTerms cs slots bds)) 0) :=
                fun hm => hnot (Or.inl hm)
              have hclLen : (linMaxLits (linTerms cs slots bds)).length = slots.size := by
                simp [linMaxLits, linTerms_length hcs hbds]
              have hlEra : l ∈ (linMaxLits (linTerms cs slots bds)).eraseIdx i := by
                simpa [linOtherMaxLits, linMaxLits, list_map_eraseIdx_gen] using hlOther
              obtain ⟨j, hj, hpf, hlj⟩ :=
                filterByIdx_erase_or_keep_not_mem (i := i) (by omega) hlEra hnotRem
              have hj' : j < slots.size := by omega
              obtain ⟨c', s', lo', hi2', hc', hs', hb', hte⟩ := linTerms_getElem?_some hcs hbds hj'
              have hljEq : l = linMaxNegLit s' c' lo' hi2' := by
                rw [← hlj]
                simp only [linMaxLits, List.getElem_map]
                have hgt : (linTerms cs slots bds)[j]'(by rw [linTerms_length hcs hbds]; exact hj') =
                    ⟨c', s', lo', hi2'⟩ := by
                  rw [List.getElem?_eq_getElem (by rw [linTerms_length hcs hbds]; exact hj')] at hte
                  exact Option.some.inj hte
                rw [hgt]
              rw [hljEq]
              have hcd : cs.getD j 0 = c' := by
                rw [Array.getElem?_eq_getElem (by omega)] at hc'
                simp [Array.getD, show j < cs.size by omega, Option.some.inj hc']
              have hbdD : bds.getD j (0, 0) = (lo', hi2') := by
                rw [Array.getElem?_eq_getElem (by omega)] at hb'
                simp [Array.getD, show j < bds.size by omega, Option.some.inj hb']
              have hsEq : slots[j]'hj' = s' := by
                rw [Array.getElem?_eq_getElem hj'] at hs'; exact Option.some.inj hs'
              unfold linMaxActiveAt at hpf
              rw [hcd, hbdD] at hpf
              exact linMaxNegLit_not_true_of_inactive hpf
                (fun a ha v hv => hinit j hj' a ha v (by rwa [hsEq]))
            · exfalso; exact hnot (Or.inr hlLit)⟩
          linGePrunesArrInitGo p T cs slots bds initBds total b slack base
            hcs hbds hibds htot hsl hbase hent hinit (i + 1) k' hk' (acc.push (pl, ec))
        else
          linGePrunesArrInitGo p T cs slots bds initBds total b slack base
            hcs hbds hibds htot hsl hbase hent hinit (i + 1) k' hk' acc
      else
        linGePrunesArrInitGo p T cs slots bds initBds total b slack base
          hcs hbds hibds htot hsl hbase hent hinit (i + 1) k' hk' acc
    else if hneg : c < 0 then
      if hsp : slack < (-c) * (hi2 - lo) then
        let newHi := (b - (total - c * lo)) / c
        if hlt : newHi < hi2 then
          let lit := posLe s newHi
          let pl := pLit lit
          let lits := if act then arrayErasePush base k pl else base.push pl
          let ec : EClause p T := ⟨lits, by
            have hpr : (lit, linOtherMaxLits (linTerms cs slots bds) i ++ [lit]) ∈
                linPrunesGe (linTerms cs slots bds) b := by
              unfold linPrunesGe
              rw [List.mem_filterMap]
              have hlen : (linTerms cs slots bds).length = slots.size := linTerms_length hcs hbds
              obtain ⟨c', s', lo', hi', hc, hs, hb, hte⟩ := linTerms_getElem?_some hcs hbds hi
              have hcEq : c' = c := by
                rw [Array.getElem?_eq_getElem (by omega)] at hc; exact (Option.some.inj hc).symm
              have hsEq : s' = s := by
                rw [Array.getElem?_eq_getElem hi] at hs; exact (Option.some.inj hs).symm
              have hbEq : (lo', hi') = (lo, hi2) := by
                rw [Array.getElem?_eq_getElem (by omega)] at hb; exact (Option.some.inj hb).symm
              subst hcEq; subst hsEq
              have hloEq : lo' = lo := congrArg Prod.fst hbEq
              have hhiEq : hi' = hi2 := congrArg Prod.snd hbEq
              subst hloEq; subst hhiEq
              have hsum := linTotalMax_eq_eraseIdx_add hte
              have hmax : LinTerm.max ⟨c, s, lo, hi2⟩ = c * lo := by
                have hnot : ¬ 0 ≤ c := by omega
                simp [LinTerm.max, linTermMax, hnot]
              have hother : linOtherMax (linTerms cs slots bds) i = total - c * lo := by
                unfold linOtherMax; omega
              refine ⟨i, List.mem_range.mpr (by omega), ?_⟩
              dsimp only [newHi] at hlt
              simp only [hte, hpos, hneg, hother, hlt, ↓reduceIte]
              rfl
            have hdec : T.decodeClause lits =
                (if linMaxActiveAt cs bds initBds i then
                  (filterByIdx (linMaxActiveAt cs bds initBds)
                    (linMaxLits (linTerms cs slots bds)) 0).eraseIdx
                    (countTrue (linMaxActiveAt cs bds initBds) i)
                 else
                  filterByIdx (linMaxActiveAt cs bds initBds)
                    (linMaxLits (linTerms cs slots bds)) 0) ++ [lit] := by
              change lits.toList.map PLit.lit = _
              have hbaseMap : base.toList.map PLit.lit =
                  filterByIdx (linMaxActiveAt cs bds initBds)
                    (linMaxLits (linTerms cs slots bds)) 0 := by
                rw [hbase, filterByIdx_map, List.map_map]
                have hid : (PLit.lit ∘ pLit) = id := by funext x; rfl
                rw [hid, List.map_id]
              dsimp only [lits]
              rw [hactEq, hk]
              cases hpa : linMaxActiveAt cs bds initBds i with
              | true =>
                  simp only [↓reduceIte, arrayErasePush_toList, List.map_append,
                    List.map_singleton]
                  rw [← list_map_eraseIdx_gen, hbaseMap]
                  rfl
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_push,
                    List.map_append, List.map_singleton, hbaseMap]
                  rfl
            rw [hdec]
            apply entailed_of_drop_false (hent lit _ hpr)
            intro l hl hnot
            rw [List.mem_append] at hl hnot
            rcases hl with hlOther | hlLit
            · have hnotRem : l ∉ (if linMaxActiveAt cs bds initBds i then
                  (filterByIdx (linMaxActiveAt cs bds initBds)
                    (linMaxLits (linTerms cs slots bds)) 0).eraseIdx
                    (countTrue (linMaxActiveAt cs bds initBds) i)
                else
                  filterByIdx (linMaxActiveAt cs bds initBds)
                    (linMaxLits (linTerms cs slots bds)) 0) :=
                fun hm => hnot (Or.inl hm)
              have hclLen : (linMaxLits (linTerms cs slots bds)).length = slots.size := by
                simp [linMaxLits, linTerms_length hcs hbds]
              have hlEra : l ∈ (linMaxLits (linTerms cs slots bds)).eraseIdx i := by
                simpa [linOtherMaxLits, linMaxLits, list_map_eraseIdx_gen] using hlOther
              obtain ⟨j, hj, hpf, hlj⟩ :=
                filterByIdx_erase_or_keep_not_mem (i := i) (by omega) hlEra hnotRem
              have hj' : j < slots.size := by omega
              obtain ⟨c', s', lo', hi2', hc', hs', hb', hte⟩ := linTerms_getElem?_some hcs hbds hj'
              have hljEq : l = linMaxNegLit s' c' lo' hi2' := by
                rw [← hlj]
                simp only [linMaxLits, List.getElem_map]
                have hgt : (linTerms cs slots bds)[j]'(by rw [linTerms_length hcs hbds]; exact hj') =
                    ⟨c', s', lo', hi2'⟩ := by
                  rw [List.getElem?_eq_getElem (by rw [linTerms_length hcs hbds]; exact hj')] at hte
                  exact Option.some.inj hte
                rw [hgt]
              rw [hljEq]
              have hcd : cs.getD j 0 = c' := by
                rw [Array.getElem?_eq_getElem (by omega)] at hc'
                simp [Array.getD, show j < cs.size by omega, Option.some.inj hc']
              have hbdD : bds.getD j (0, 0) = (lo', hi2') := by
                rw [Array.getElem?_eq_getElem (by omega)] at hb'
                simp [Array.getD, show j < bds.size by omega, Option.some.inj hb']
              have hsEq : slots[j]'hj' = s' := by
                rw [Array.getElem?_eq_getElem hj'] at hs'; exact Option.some.inj hs'
              unfold linMaxActiveAt at hpf
              rw [hcd, hbdD] at hpf
              exact linMaxNegLit_not_true_of_inactive hpf
                (fun a ha v hv => hinit j hj' a ha v (by rwa [hsEq]))
            · exfalso; exact hnot (Or.inr hlLit)⟩
          linGePrunesArrInitGo p T cs slots bds initBds total b slack base
            hcs hbds hibds htot hsl hbase hent hinit (i + 1) k' hk' (acc.push (pl, ec))
        else
          linGePrunesArrInitGo p T cs slots bds initBds total b slack base
            hcs hbds hibds htot hsl hbase hent hinit (i + 1) k' hk' acc
      else
        linGePrunesArrInitGo p T cs slots bds initBds total b slack base
          hcs hbds hibds htot hsl hbase hent hinit (i + 1) k' hk' acc
    else
      linGePrunesArrInitGo p T cs slots bds initBds total b slack base
        hcs hbds hibds htot hsl hbase hent hinit (i + 1) k' hk' acc
  else acc
termination_by slots.size - i

theorem linGePrunesArrInitGo_mem (p : CompiledProblem DomConstraint) (T : LitTable)
    (cs : Array Int) (slots : Array Nat) (bds initBds : Array (Int × Int))
    (total b slack : Int) (base : Array PLit)
    (hcs : cs.size = slots.size) (hbds : bds.size = slots.size)
    (hibds : initBds.size = slots.size)
    (htot : total = linTotalMax (linTerms cs slots bds))
    (hsl : slack = total - b)
    (hbase : base.toList =
      filterByIdx (linMaxActiveAt cs bds initBds)
        ((linMaxLits (linTerms cs slots bds)).map pLit) 0)
    (hent : ∀ l r, (l, r) ∈ linPrunesGe (linTerms cs slots bds) b → Entailed p r)
    (hinit : ∀ (j : Nat) (hj : j < slots.size) (a : Assignment),
      a ∈ allAssigns p.domains →
      ∀ v : Int, slotInt a slots[j] = some v →
        (initBds.getD j (0, 0)).1 ≤ v ∧ v ≤ (initBds.getD j (0, 0)).2) :
    ∀ (rem i k : Nat) (hk : k = countTrue (linMaxActiveAt cs bds initBds) i)
      (acc : Array (PLit × EClause p T)),
      slots.size - i = rem →
      ∀ q ∈ (linGePrunesArrInitGo p T cs slots bds initBds total b slack base
              hcs hbds hibds htot hsl hbase hent hinit i k hk acc).toList,
        q ∈ acc.toList ∨
        ∃ l reason, (l, reason) ∈ linPrunesGe (linTerms cs slots bds) b ∧
          q.1.lit = l ∧ (∀ q' ∈ T.decodeClause q.2.lits, q' ≠ l → q' ∈ reason) := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
      intro i k hk acc hrem q hq
      rw [linGePrunesArrInitGo.eq_1] at hq
      by_cases hi : i < slots.size
      · simp only [hi, ↓reduceDIte] at hq
        have hbaseMap : base.toList.map PLit.lit =
            filterByIdx (linMaxActiveAt cs bds initBds)
              (linMaxLits (linTerms cs slots bds)) 0 := by
          rw [hbase, filterByIdx_map, List.map_map]
          have hid : (PLit.lit ∘ pLit) = id := by funext x; rfl
          rw [hid, List.map_id]
        have hclLen : (linMaxLits (linTerms cs slots bds)).length = slots.size := by
          simp [linMaxLits, linTerms_length hcs hbds]
        have hactEq : linMaxActive (cs[i]'(by omega)) (bds[i]'(by omega)) (initBds[i]'(by omega)) =
            linMaxActiveAt cs bds initBds i := by
          simp [linMaxActiveAt, Array.getD, show i < cs.size by omega,
            show i < bds.size by omega, show i < initBds.size by omega]
        split at hq
        · rename_i hpos
          split at hq
          · rename_i hsp
            split at hq
            · rename_i hlt
              rcases ih (slots.size - (i + 1)) (by omega) (i + 1) _ _ _ rfl q hq with hmem | hfound
              · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hmem
                rcases hmem with hacc | rfl
                · exact Or.inl hacc
                · right
                  refine ⟨negLe slots[i] (-((total - cs[i] * (bds[i]'(by omega)).2 - b) / cs[i]) - 1),
                    linOtherMaxLits (linTerms cs slots bds) i ++
                      [negLe slots[i] (-((total - cs[i] * (bds[i]'(by omega)).2 - b) / cs[i]) - 1)],
                    ?_, rfl, ?_⟩
                  · unfold linPrunesGe
                    rw [List.mem_filterMap]
                    refine ⟨i, List.mem_range.mpr (by rw [linTerms_length hcs hbds]; exact hi), ?_⟩
                    obtain ⟨c', s', lo', hi2', hc', hs', hb', hte⟩ := linTerms_getElem?_some hcs hbds hi
                    have hcEq : c' = cs[i]'(by omega) := by
                      rw [Array.getElem?_eq_getElem (by omega)] at hc'; exact (Option.some.inj hc').symm
                    have hsEq : s' = slots[i] := by
                      rw [Array.getElem?_eq_getElem hi] at hs'; exact (Option.some.inj hs').symm
                    have hbEq : (lo', hi2') = bds[i]'(by omega) := by
                      rw [Array.getElem?_eq_getElem (by omega)] at hb'; exact (Option.some.inj hb').symm
                    subst hcEq; subst hsEq
                    rw [hte]
                    have hsum := linTotalMax_eq_eraseIdx_add hte
                    have hmax : LinTerm.max ⟨cs[i]'(by omega), slots[i], lo', hi2'⟩ =
                        (cs[i]'(by omega)) * hi2' := by
                      simp [LinTerm.max, linTermMax, Int.le_of_lt hpos]
                    have hother : linOtherMax (linTerms cs slots bds) i =
                        total - (cs[i]'(by omega)) * hi2' := by
                      unfold linOtherMax; omega
                    have hloEq : lo' = (bds[i]'(by omega)).1 := by rw [← hbEq]
                    have hhiEq : hi2' = (bds[i]'(by omega)).2 := by rw [← hbEq]
                    rw [hloEq, hhiEq] at hother ⊢
                    simp only [hother, hpos, hlt, ↓reduceIte]
                  · intro q' hq' hne
                    change q' ∈ (if linMaxActive (cs[i]'(by omega)) (bds[i]'(by omega)) (initBds[i]'(by omega)) then
                      arrayErasePush base k (pLit (negLe slots[i] (-((total - cs[i] * (bds[i]'(by omega)).2 - b) / cs[i]) - 1)))
                    else
                      base.push (pLit (negLe slots[i] (-((total - cs[i] * (bds[i]'(by omega)).2 - b) / cs[i]) - 1)))).toList.map PLit.lit at hq'
                    rw [hactEq, hk] at hq'
                    have hq'm : q' ∈ (if linMaxActiveAt cs bds initBds i then
                        (filterByIdx (linMaxActiveAt cs bds initBds)
                          (linMaxLits (linTerms cs slots bds)) 0).eraseIdx
                          (countTrue (linMaxActiveAt cs bds initBds) i)
                      else
                        filterByIdx (linMaxActiveAt cs bds initBds)
                          (linMaxLits (linTerms cs slots bds)) 0) ++
                        [negLe slots[i] (-((total - cs[i] * (bds[i]'(by omega)).2 - b) / cs[i]) - 1)] := by
                      cases hpa : linMaxActiveAt cs bds initBds i with
                      | true =>
                          simp only [hpa, ↓reduceIte, arrayErasePush_toList, List.map_append,
                            List.map_singleton] at hq' ⊢
                          rw [← list_map_eraseIdx_gen, hbaseMap] at hq'
                          exact hq'
                      | false =>
                          simp only [hpa, Bool.false_eq_true, ↓reduceIte, Array.toList_push,
                            List.map_append, List.map_singleton, hbaseMap] at hq' ⊢
                          exact hq'
                    rw [List.mem_append, List.mem_singleton] at hq'm
                    rcases hq'm with hrem' | rfl
                    · rw [List.mem_append]
                      left
                      have hm := filterByIdx_erase_or_keep_mem (i := i) (by omega) hrem'
                      simpa [linOtherMaxLits, linMaxLits, list_map_eraseIdx_gen] using hm
                    · exact absurd rfl hne
              · exact Or.inr hfound
            · exact ih (slots.size - (i + 1)) (by omega) (i + 1) _ _ _ rfl q hq
          · exact ih (slots.size - (i + 1)) (by omega) (i + 1) _ _ _ rfl q hq
        · split at hq
          · rename_i hneg
            split at hq
            · rename_i hsp
              split at hq
              · rename_i hlt
                rcases ih (slots.size - (i + 1)) (by omega) (i + 1) _ _ _ rfl q hq with hmem | hfound
                · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hmem
                  rcases hmem with hacc | rfl
                  · exact Or.inl hacc
                  · right
                    refine ⟨posLe slots[i] ((b - (total - cs[i] * (bds[i]'(by omega)).1)) / cs[i]),
                      linOtherMaxLits (linTerms cs slots bds) i ++
                        [posLe slots[i] ((b - (total - cs[i] * (bds[i]'(by omega)).1)) / cs[i])],
                      ?_, rfl, ?_⟩
                    · unfold linPrunesGe
                      rw [List.mem_filterMap]
                      refine ⟨i, List.mem_range.mpr (by rw [linTerms_length hcs hbds]; exact hi), ?_⟩
                      obtain ⟨c', s', lo', hi2', hc', hs', hb', hte⟩ := linTerms_getElem?_some hcs hbds hi
                      have hcEq : c' = cs[i]'(by omega) := by
                        rw [Array.getElem?_eq_getElem (by omega)] at hc'; exact (Option.some.inj hc').symm
                      have hsEq : s' = slots[i] := by
                        rw [Array.getElem?_eq_getElem hi] at hs'; exact (Option.some.inj hs').symm
                      have hbEq : (lo', hi2') = bds[i]'(by omega) := by
                        rw [Array.getElem?_eq_getElem (by omega)] at hb'; exact (Option.some.inj hb').symm
                      subst hcEq; subst hsEq
                      rw [hte]
                      have hsum := linTotalMax_eq_eraseIdx_add hte
                      have hmax : LinTerm.max ⟨cs[i]'(by omega), slots[i], lo', hi2'⟩ =
                          (cs[i]'(by omega)) * lo' := by
                        have hnot : ¬ (0 ≤ cs[i]'(by omega)) := by omega
                        simp [LinTerm.max, linTermMax, hnot]
                      have hother : linOtherMax (linTerms cs slots bds) i =
                          total - (cs[i]'(by omega)) * lo' := by
                        unfold linOtherMax; omega
                      have hnotpos : ¬ (0 < cs[i]'(by omega)) := by omega
                      have hloEq : lo' = (bds[i]'(by omega)).1 := by rw [← hbEq]
                      have hhiEq : hi2' = (bds[i]'(by omega)).2 := by rw [← hbEq]
                      rw [hloEq, hhiEq] at hother ⊢
                      simp only [hother, hnotpos, hneg, hlt, ↓reduceIte]
                    · intro q' hq' hne
                      change q' ∈ (if linMaxActive (cs[i]'(by omega)) (bds[i]'(by omega)) (initBds[i]'(by omega)) then
                        arrayErasePush base k (pLit (posLe slots[i] ((b - (total - cs[i] * (bds[i]'(by omega)).1)) / cs[i])))
                      else
                        base.push (pLit (posLe slots[i] ((b - (total - cs[i] * (bds[i]'(by omega)).1)) / cs[i])))).toList.map PLit.lit at hq'
                      rw [hactEq, hk] at hq'
                      have hq'm : q' ∈ (if linMaxActiveAt cs bds initBds i then
                          (filterByIdx (linMaxActiveAt cs bds initBds)
                            (linMaxLits (linTerms cs slots bds)) 0).eraseIdx
                            (countTrue (linMaxActiveAt cs bds initBds) i)
                        else
                          filterByIdx (linMaxActiveAt cs bds initBds)
                            (linMaxLits (linTerms cs slots bds)) 0) ++
                          [posLe slots[i] ((b - (total - cs[i] * (bds[i]'(by omega)).1)) / cs[i])] := by
                        cases hpa : linMaxActiveAt cs bds initBds i with
                        | true =>
                            simp only [hpa, ↓reduceIte, arrayErasePush_toList, List.map_append,
                              List.map_singleton] at hq' ⊢
                            rw [← list_map_eraseIdx_gen, hbaseMap] at hq'
                            exact hq'
                        | false =>
                            simp only [hpa, Bool.false_eq_true, ↓reduceIte, Array.toList_push,
                              List.map_append, List.map_singleton, hbaseMap] at hq' ⊢
                            exact hq'
                      rw [List.mem_append, List.mem_singleton] at hq'm
                      rcases hq'm with hrem' | rfl
                      · rw [List.mem_append]
                        left
                        have hm := filterByIdx_erase_or_keep_mem (i := i) (by omega) hrem'
                        simpa [linOtherMaxLits, linMaxLits, list_map_eraseIdx_gen] using hm
                      · exact absurd rfl hne
                · exact Or.inr hfound
              · exact ih (slots.size - (i + 1)) (by omega) (i + 1) _ _ _ rfl q hq
            · exact ih (slots.size - (i + 1)) (by omega) (i + 1) _ _ _ rfl q hq
          · exact ih (slots.size - (i + 1)) (by omega) (i + 1) _ _ _ rfl q hq
      · simp only [hi, ↓reduceDIte] at hq
        exact Or.inl hq

@[inline] private def propOutOfArr {p : CompiledProblem DomConstraint} {T : LitTable}
    (ps : Array (PLit × EClause p T)) : PropOut p T :=
  if ps.isEmpty then .fix else .prune ps

private theorem propOutOfArr_eq_prune {p : CompiledProblem DomConstraint} {T : LitTable}
    {ps ps' : Array (PLit × EClause p T)} (h : propOutOfArr ps = .prune ps') :
    ps = ps' := by
  unfold propOutOfArr at h
  split at h
  · cases h
  · injection h

/-- Zero-list-allocation `linEq` output with initial-bound filtering. -/
def linEqOutArrInit (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (cs : Array Int) (slots : Array Nat)
    (b : Int) (initBds : Array (Int × Int)) (view : EngineView)
    (hmem : DomConstraint.linEq coeffs is b ∈ p.constraints)
    (hcsEq : cs = coeffs.toArray) (hslotsEq : slots = is.toArray)
    (hsize : cs.size = slots.size) (hibds : initBds.size = slots.size)
    (hinit : ∀ (j : Nat) (hj : j < slots.size) (a : Assignment),
      a ∈ allAssigns p.domains →
      ∀ v : Int, slotInt a slots[j] = some v →
        (initBds.getD j (0, 0)).1 ≤ v ∧ v ≤ (initBds.getD j (0, 0)).2)
    (bds : Array (Int × Int))
    (hbds : linExtractBounds view.doms slots = some bds) : PropOut p T :=
  have hbdsize : bds.size = slots.size := (linExtractBounds_spec hbds).1
  let sum := linEqSummaryGo cs bds 0 0 0 0
  let totalMin := sum.1
  let totalMax := sum.2.1
  let maxSpan := sum.2.2
  have hspec := linEqSummaryGo_spec cs slots bds hsize hbdsize cs.size 0 0 0 0 (by omega) (Int.le_refl 0)
  have htotMin : totalMin = linTotalMin (linTerms cs slots bds) := by
    have := hspec.1; simpa [totalMin, sum] using this
  have htotMax : totalMax = linTotalMax (linTerms cs slots bds) := by
    have := hspec.2.1; simpa [totalMax, sum] using this
  if hconfMin : b < totalMin then
    let base := linMinPLitsArrInit cs slots bds initBds
    .conflict ⟨base, by
      have hdec : T.decodeClause base =
          filterByIdx (linMinActiveAt cs bds initBds)
            (linConflictLits (linTerms cs slots bds)) 0 := by
        change base.toList.map PLit.lit = _
        rw [linMinPLitsArrInit_toList hsize hbdsize hibds, filterByIdx_map, List.map_map]
        have hid : (PLit.lit ∘ pLit) = id := by funext x; rfl
        rw [hid, List.map_id]
      rw [hdec]
      have hentFull : Entailed p (linConflictLits (linTerms cs slots bds)) := by
        subst hcsEq; subst hslotsEq
        intro a _ hacc
        obtain ⟨hint, hdot⟩ := linEq_accepts_facts p coeffs is b view hmem hsize bds hbds hacc
        exact linConflict_satisfied hint hdot (by omega)
      apply entailed_of_drop_false hentFull
      intro l hl hnot
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
      have hj' : j < slots.size := by
        simpa [linConflictLits, linTerms_length hsize hbdsize] using hj
      cases hpf : linMinActiveAt cs bds initBds j with
      | true =>
          exfalso
          exact hnot (getElem_mem_filterByIdx (start := 0) hj (by simpa using hpf))
      | false =>
          obtain ⟨c', s', lo', hi2', hc', hs', hb', hte⟩ := linTerms_getElem?_some hsize hbdsize hj'
          have hljEq : (linConflictLits (linTerms cs slots bds))[j]'hj =
              linMinNegLit s' c' lo' hi2' := by
            simp only [linConflictLits, List.getElem_map]
            have hgt : (linTerms cs slots bds)[j]'(by rw [linTerms_length hsize hbdsize]; exact hj') =
                ⟨c', s', lo', hi2'⟩ := by
              rw [List.getElem?_eq_getElem (by rw [linTerms_length hsize hbdsize]; exact hj')] at hte
              exact Option.some.inj hte
            rw [hgt]
          rw [hljEq]
          have hcd : cs.getD j 0 = c' := by
            rw [Array.getElem?_eq_getElem (by omega)] at hc'
            simp [Array.getD, show j < cs.size by omega, Option.some.inj hc']
          have hbdD : bds.getD j (0, 0) = (lo', hi2') := by
            rw [Array.getElem?_eq_getElem (by omega)] at hb'
            simp [Array.getD, show j < bds.size by omega, Option.some.inj hb']
          have hsEq : slots[j]'hj' = s' := by
            rw [Array.getElem?_eq_getElem hj'] at hs'; exact Option.some.inj hs'
          unfold linMinActiveAt at hpf
          rw [hcd, hbdD] at hpf
          exact linMinNegLit_not_true_of_inactive hpf
            (fun a ha v hv => hinit j hj' a ha v (by rwa [hsEq]))⟩
  else if hconfMax : totalMax < b then
    let base := linMaxPLitsArrInit cs slots bds initBds
    .conflict ⟨base, by
      have hdec : T.decodeClause base =
          filterByIdx (linMaxActiveAt cs bds initBds)
            (linMaxLits (linTerms cs slots bds)) 0 := by
        change base.toList.map PLit.lit = _
        rw [linMaxPLitsArrInit_toList hsize hbdsize hibds, filterByIdx_map, List.map_map]
        have hid : (PLit.lit ∘ pLit) = id := by funext x; rfl
        rw [hid, List.map_id]
      rw [hdec]
      have hentFull : Entailed p (linMaxLits (linTerms cs slots bds)) := by
        subst hcsEq; subst hslotsEq
        intro a _ hacc
        obtain ⟨hint, hdot⟩ := linEq_accepts_facts p coeffs is b view hmem hsize bds hbds hacc
        exact linMaxConflict_satisfied hint hdot (by omega)
      apply entailed_of_drop_false hentFull
      intro l hl hnot
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
      have hj' : j < slots.size := by
        simpa [linMaxLits, linTerms_length hsize hbdsize] using hj
      cases hpf : linMaxActiveAt cs bds initBds j with
      | true =>
          exfalso
          exact hnot (getElem_mem_filterByIdx (start := 0) hj (by simpa using hpf))
      | false =>
          obtain ⟨c', s', lo', hi2', hc', hs', hb', hte⟩ := linTerms_getElem?_some hsize hbdsize hj'
          have hljEq : (linMaxLits (linTerms cs slots bds))[j]'hj =
              linMaxNegLit s' c' lo' hi2' := by
            simp only [linMaxLits, List.getElem_map]
            have hgt : (linTerms cs slots bds)[j]'(by rw [linTerms_length hsize hbdsize]; exact hj') =
                ⟨c', s', lo', hi2'⟩ := by
              rw [List.getElem?_eq_getElem (by rw [linTerms_length hsize hbdsize]; exact hj')] at hte
              exact Option.some.inj hte
            rw [hgt]
          rw [hljEq]
          have hcd : cs.getD j 0 = c' := by
            rw [Array.getElem?_eq_getElem (by omega)] at hc'
            simp [Array.getD, show j < cs.size by omega, Option.some.inj hc']
          have hbdD : bds.getD j (0, 0) = (lo', hi2') := by
            rw [Array.getElem?_eq_getElem (by omega)] at hb'
            simp [Array.getD, show j < bds.size by omega, Option.some.inj hb']
          have hsEq : slots[j]'hj' = s' := by
            rw [Array.getElem?_eq_getElem hj'] at hs'; exact Option.some.inj hs'
          unfold linMaxActiveAt at hpf
          rw [hcd, hbdD] at hpf
          exact linMaxNegLit_not_true_of_inactive hpf
            (fun a ha v hv => hinit j hj' a ha v (by rwa [hsEq]))⟩
  else
    let slackLe := b - totalMin
    let slackGe := totalMax - b
    if maxSpan ≤ slackLe && maxSpan ≤ slackGe then .fix
    else
      let acc0 : Array (PLit × EClause p T) := Array.mkEmpty 4
      let acc1 :=
        if maxSpan ≤ slackLe then acc0
        else
          let baseMin := linMinPLitsArrInit cs slots bds initBds
          linLePrunesArrInitGo p T cs slots bds initBds totalMin b slackLe baseMin
            hsize hbdsize hibds htotMin rfl (linMinPLitsArrInit_toList hsize hbdsize hibds)
            (fun l r hr a _ hacc => by
              subst hcsEq; subst hslotsEq
              obtain ⟨hint, hdot⟩ := linEq_accepts_facts p coeffs is b view hmem hsize bds hbds hacc
              exact linPrunes_reason_satisfied hint (by omega) hr)
            hinit 0 0 rfl acc0
      let acc2 :=
        if maxSpan ≤ slackGe then acc1
        else
          let baseMax := linMaxPLitsArrInit cs slots bds initBds
          linGePrunesArrInitGo p T cs slots bds initBds totalMax b slackGe baseMax
            hsize hbdsize hibds htotMax rfl (linMaxPLitsArrInit_toList hsize hbdsize hibds)
            (fun l r hr a _ hacc => by
              subst hcsEq; subst hslotsEq
              obtain ⟨hint, hdot⟩ := linEq_accepts_facts p coeffs is b view hmem hsize bds hbds hacc
              exact linPrunesGe_reason_satisfied hint (by omega) hr)
            hinit 0 0 rfl acc1
      propOutOfArr acc2

@[noinline] def linEqRunInit (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int)
    (hmem : DomConstraint.linEq coeffs is b ∈ p.constraints) (ctx : LinInitPropCtx)
    (hcs : ctx.cs = coeffs.toArray) (hslots : ctx.slots = is.toArray)
    (hb : ctx.b = b) (hsize : ctx.cs.size = ctx.slots.size)
    (hibds : ctx.initBds.size = ctx.slots.size)
    (hinit : ∀ (j : Nat) (hj : j < ctx.slots.size) (a : Assignment),
      a ∈ allAssigns p.domains →
      ∀ v : Int, slotInt a ctx.slots[j] = some v →
        (ctx.initBds.getD j (0, 0)).1 ≤ v ∧ v ≤ (ctx.initBds.getD j (0, 0)).2)
    (view : EngineView) : PropOut p T :=
  if linSkipScan view.doms ctx.cs ctx.slots ctx.b 2 then .fix
  else
    match hbds : linExtractBounds view.doms ctx.slots with
    | none => .fix
    | some bds =>
        linEqOutArrInit p T coeffs is ctx.cs ctx.slots ctx.b ctx.initBds view
          (hb ▸ hmem) hcs hslots hsize hibds hinit bds hbds

/-- Membership-explicit bounded linear equality propagator with initial-bound
filtering: omits literals whose bound is still at its initial domain. -/
def linEqPropWithInit (p : CompiledProblem DomConstraint) (T : LitTable)
    (init : Array DomC) (coeffs : List Int) (is : List Nat) (b : Int)
    (hinit : ∀ s ∈ is, DomC.ofDom? (p.domains.getD s Dom.empty) = some (init.getD s DomC.empty))
    (hmem : DomConstraint.linEq coeffs is b ∈ p.constraints) : PropV2 p T :=
  let dc := DomConstraint.linEq coeffs is b
  let cs := coeffs.toArray
  let slots := is.toArray
  let vars := (dcSlotsFull dc).toArray
  let events := slots.map fun s => (s, .bounds)
  if hsize : cs.size = slots.size then
    match hinitBds : linExtractBounds init slots with
    | some initBds =>
        let ctx : LinInitPropCtx := ⟨cs, slots, b, initBds⟩
        have hibds : ctx.initBds.size = ctx.slots.size := (linExtractBounds_spec hinitBds).1
        have hinitS : ∀ s ∈ slots.toList,
            DomC.ofDom? (p.domains.getD s Dom.empty) = some (init.getD s DomC.empty) := by
          intro s hs; exact hinit s (by simpa [slots] using hs)
        have hinitBd := initBounds_sound hinitS hinitBds
        { vars := vars
          events := events
          run := fun view =>
            linEqRunInit p T coeffs is b hmem ctx rfl rfl rfl hsize hibds hinitBd view }
    | none =>
        let ctx : LinPropCtx := ⟨cs, slots, b⟩
        { vars := vars
          events := events
          run := fun view => linEqRun p T coeffs is b hmem ctx rfl rfl rfl hsize view }
  else
    { vars := vars
      events := events
      run := fun _ => .fix }

@[simp] theorem linEqPropWithInit_vars (p : CompiledProblem DomConstraint) (T : LitTable)
    (init : Array DomC) (coeffs : List Int) (is : List Nat) (b : Int)
    (hinit : ∀ s ∈ is, DomC.ofDom? (p.domains.getD s Dom.empty) = some (init.getD s DomC.empty))
    (hmem : DomConstraint.linEq coeffs is b ∈ p.constraints) :
    (linEqPropWithInit p T init coeffs is b hinit hmem).vars =
      (dcSlotsFull (DomConstraint.linEq coeffs is b)).toArray := by
  unfold linEqPropWithInit; dsimp only; split
  · split <;> rfl
  · rfl

theorem linEqPropWithInit_prune_lit_none (p : CompiledProblem DomConstraint) (T : LitTable)
    (init : Array DomC) (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hinit : ∀ s ∈ is, DomC.ofDom? (p.domains.getD s Dom.empty) = some (init.getD s DomC.empty))
    (hmem : DomConstraint.linEq coeffs is b ∈ p.constraints)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (hWF : ViewWF view is.toArray)
    {ps : Array (PLit × EClause p T)}
    (h : (linEqPropWithInit p T init coeffs is b hinit hmem).run view = .prune ps)
    {q : PLit × EClause p T} (hq : q ∈ ps.toList) :
    (view.doms.getD (atomSlot q.1.lit.atom) DomC.empty).evalLit q.1.lit = none ∧
      ∀ q' ∈ T.decodeClause q.2.lits, q' ≠ q.1.lit →
        (view.doms.getD (atomSlot q'.atom) DomC.empty).evalLit q' = some false := by
  unfold linEqPropWithInit at h
  dsimp only at h
  rw [dif_pos hsize] at h
  split at h
  · rename_i initBds hinitBds
    unfold linEqRunInit at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i bds hbds
        unfold linEqOutArrInit at h
        dsimp only at h
        split at h
        · cases h
        · rename_i hnotmin
          split at h
          · cases h
          · rename_i hnotmax
            split at h
            · cases h
            · have hps := propOutOfArr_eq_prune h
              subst hps
              have hspec := linEqSummaryGo_spec coeffs.toArray is.toArray bds hsize
                (linExtractBounds_spec hbds).1 coeffs.toArray.size 0 0 0 0 (by omega) (Int.le_refl 0)
              have htotMin : (linEqSummaryGo coeffs.toArray bds 0 0 0 0).1 =
                  linTotalMin (linTerms coeffs.toArray is.toArray bds) := by
                simpa using hspec.1
              have htotMax : (linEqSummaryGo coeffs.toArray bds 0 0 0 0).2.1 =
                  linTotalMax (linTerms coeffs.toArray is.toArray bds) := by
                simpa using hspec.2.1
              have hleMin : linTotalMin (linTerms coeffs.toArray is.toArray bds) ≤ b := by omega
              have hleMax : b ≤ linTotalMax (linTerms coeffs.toArray is.toArray bds) := by omega
              have hinitS : ∀ s ∈ is.toArray.toList,
                  DomC.ofDom? (p.domains.getD s Dom.empty) = some (init.getD s DomC.empty) := by
                intro s hs; exact hinit s (by simpa using hs)
              have hinitBd := initBounds_sound hinitS hinitBds
              have hentMin : ∀ l r, (l, r) ∈ linPrunes (linTerms coeffs.toArray is.toArray bds) b → Entailed p r :=
                fun l r hr a _ hacc => by
                  obtain ⟨hint, hdot⟩ := linEq_accepts_facts p coeffs is b view hmem hsize bds hbds hacc
                  exact linPrunes_reason_satisfied hint (by omega) hr
              have hacc1_mem : ∀ q0 ∈ (if (linEqSummaryGo coeffs.toArray bds 0 0 0 0).2.2 ≤
                    b - (linEqSummaryGo coeffs.toArray bds 0 0 0 0).1 then
                  (Array.mkEmpty 4 : Array (PLit × EClause p T))
                else
                  linLePrunesArrInitGo p T coeffs.toArray is.toArray bds initBds
                    (linEqSummaryGo coeffs.toArray bds 0 0 0 0).1 b
                    (b - (linEqSummaryGo coeffs.toArray bds 0 0 0 0).1)
                    (linMinPLitsArrInit coeffs.toArray is.toArray bds initBds)
                    hsize (linExtractBounds_spec hbds).1 (linExtractBounds_spec hinitBds).1
                    htotMin rfl (linMinPLitsArrInit_toList hsize (linExtractBounds_spec hbds).1 (linExtractBounds_spec hinitBds).1)
                    hentMin hinitBd 0 0 rfl (Array.mkEmpty 4)).toList,
                  ∃ l reason, (l, reason) ∈ linPrunes (linTerms coeffs.toArray is.toArray bds) b ∧
                    q0.1.lit = l ∧ (∀ q' ∈ T.decodeClause q0.2.lits, q' ≠ l → q' ∈ reason) := by
                intro q0 hq0
                split at hq0
                · simp at hq0
                · rcases linLePrunesArrInitGo_mem p T coeffs.toArray is.toArray bds initBds
                    _ b _ _ hsize (linExtractBounds_spec hbds).1 (linExtractBounds_spec hinitBds).1
                    htotMin rfl _ hentMin hinitBd is.toArray.size 0 0 rfl (Array.mkEmpty 4) (by omega) q0 hq0 with
                    hemp | hfound
                  · simp at hemp
                  · exact hfound
              split at hq
              · obtain ⟨l, reason, hpr, hlit, hsub⟩ := hacc1_mem q hq
                refine ⟨?_, ?_⟩
                · rw [hlit]
                  exact linPrune_lit_evalLit_none p coeffs is b view hsize bds hbds hWF hleMin hpr
                · intro q' hq' hne
                  have hq'r : q' ∈ reason := hsub q' hq' (by rwa [hlit] at hne)
                  exact linPrune_other_lits_evalLit_false p coeffs is b view hsize bds hbds hWF hpr
                    q' hq'r (by rwa [hlit] at hne)
              · rcases linGePrunesArrInitGo_mem p T coeffs.toArray is.toArray bds initBds
                  _ b _ _ hsize (linExtractBounds_spec hbds).1 (linExtractBounds_spec hinitBds).1
                  htotMax rfl _ _ _ is.toArray.size 0 0 rfl _ (by omega) q hq with
                  hacc1 | ⟨l, reason, hpr, hlit, hsub⟩
                · obtain ⟨l, reason, hpr, hlit, hsub⟩ := hacc1_mem q hacc1
                  refine ⟨?_, ?_⟩
                  · rw [hlit]
                    exact linPrune_lit_evalLit_none p coeffs is b view hsize bds hbds hWF hleMin hpr
                  · intro q' hq' hne
                    have hq'r : q' ∈ reason := hsub q' hq' (by rwa [hlit] at hne)
                    exact linPrune_other_lits_evalLit_false p coeffs is b view hsize bds hbds hWF hpr
                      q' hq'r (by rwa [hlit] at hne)
                · refine ⟨?_, ?_⟩
                  · rw [hlit]
                    exact linPruneGe_lit_evalLit_none p coeffs is b view hsize bds hbds hWF hleMax hpr
                  · intro q' hq' hne
                    have hq'r : q' ∈ reason := hsub q' hq' (by rwa [hlit] at hne)
                    exact linPruneGe_other_lits_evalLit_false p coeffs is b view hsize bds hbds hWF hpr
                      q' hq'r (by rwa [hlit] at hne)
  · have h' : (linEqPropWith p T coeffs is b hmem).run view = .prune ps := by
      unfold linEqPropWith; dsimp only; rw [dif_pos hsize]; exact h
    exact linEqPropWith_prune_lit_none p T coeffs is b view hmem hsize hWF h' hq

theorem linEqPropWithInit_run_fix_of_size_ne (p : CompiledProblem DomConstraint) (T : LitTable)
    (init : Array DomC) (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hinit : ∀ s ∈ is, DomC.ofDom? (p.domains.getD s Dom.empty) = some (init.getD s DomC.empty))
    (_hmem : DomConstraint.linEq coeffs is b ∈ p.constraints)
    (hsize : coeffs.length ≠ is.length) :
    (linEqPropWithInit p T init coeffs is b hinit _hmem).run view = .fix := by
  unfold linEqPropWithInit
  dsimp only
  have hne : coeffs.toArray.size ≠ is.toArray.size := by simpa using hsize
  rw [dif_neg hne]

/-! ## The disequality plan -/

def linDotLo : List LinTerm → Int
  | [] => 0
  | t :: ts => linDotLo ts + t.c * t.lo

theorem linDotSum_eq_linDotLo_of_posNe_false (terms : List LinTerm) (a : Assignment)
    (h : ∀ t ∈ terms, (posNe t.s t.lo).eval a = some false) :
    linDotSum terms a = linDotLo terms := by
  induction terms with
  | nil => simp [linDotSum, linDotLo]
  | cons t ts ih =>
      have hhead := h t (by simp)
      have htail : ∀ u ∈ ts, (posNe u.s u.lo).eval a = some false := by
        intro u hu
        exact h u (by simp [hu])
      obtain ⟨x, hx, hxv⟩ := (eval_posNe_false_iff a t.s t.lo).mp hhead
      have hxlo : slotInt a t.s = some t.lo := by rw [hx, hxv]
      have iht := ih htail
      simp [linDotSum, linDotLo, hxlo, iht]

theorem linNeConflict_satisfied_of_dotLo {terms : List LinTerm} {b : Int} {a : Assignment}
    (hdotlo : linDotLo terms = b)
    (hint : ∀ t ∈ terms, ∃ x, slotInt a t.s = some x)
    (hne : linDotSum terms a ≠ b) :
    Clause.SatisfiedBy (linNeConflictLits terms) a := by
  apply Classical.byContradiction
  intro hno
  have hnotTrue : ∀ l ∈ linNeConflictLits terms, l.eval a ≠ some true := by
    intro l hl htrue
    exact hno ⟨l, hl, htrue⟩
  have hfalse : ∀ t ∈ terms, (posNe t.s t.lo).eval a = some false := by
    intro t ht
    have hl : posNe t.s t.lo ∈ linNeConflictLits terms := List.mem_map.mpr ⟨t, ht, rfl⟩
    obtain ⟨x, hx⟩ := hint t ht
    cases he : (posNe t.s t.lo).eval a with
    | none =>
        rw [eval_posNe, hx] at he
        simp at he
    | some bb =>
        cases bb with
        | false => rfl
        | true => exact absurd he (hnotTrue _ hl)
  have hdot := linDotSum_eq_linDotLo_of_posNe_false terms a hfalse
  exact hne (by rw [hdot, hdotlo])

def linNePruneFor (terms : List LinTerm) (b : Int) (i : Nat)
    (ev : Literal → Option Bool) : Option (Literal × Clause) :=
  match terms[i]? with
  | none => none
  | some t =>
      if t.c = 0 then none
      else
        let v := (b - linOtherMin terms i) / t.c
        if t.c * v = b - linOtherMin terms i then
          if ev (posNe t.s v) = none then
            some (posNe t.s v, linFixedLits (terms.eraseIdx i) ++ [posNe t.s v])
          else none
        else none

theorem linNePruneFor_mem {terms : List LinTerm} {b : Int} {i : Nat}
    {ev : Literal → Option Bool} {q : Literal × Clause}
    (h : linNePruneFor terms b i ev = some q) :
    ∃ t, terms[i]? = some t ∧ t.c ≠ 0 ∧
      q.1 = posNe t.s ((b - linOtherMin terms i) / t.c) ∧
      t.c * ((b - linOtherMin terms i) / t.c) = b - linOtherMin terms i ∧
      ev q.1 = none ∧
      q.2 = linFixedLits (terms.eraseIdx i) ++ [q.1] := by
  unfold linNePruneFor at h
  cases hterm : terms[i]? with
  | none => simp [hterm] at h
  | some t =>
      simp only [hterm] at h
      split at h
      · simp at h
      · rename_i hc
        split at h
        · rename_i heq
          split at h
          · rename_i hev
            have hq : (posNe t.s ((b - linOtherMin terms i) / t.c),
                linFixedLits (terms.eraseIdx i) ++
                  [posNe t.s ((b - linOtherMin terms i) / t.c)]) = q :=
              Option.some.inj h
            subst hq
            exact ⟨t, rfl, hc, rfl, heq, hev, rfl⟩
          · simp at h
        · simp at h

def linNePlan (terms : List LinTerm) (b : Int)
    (ev : Literal → Option Bool) : LinPlan :=
  if linNonFixedIndices terms = [] then
    if linDotLo terms = b then
      { conflict? := some (linNeConflictLits terms), prunes := [] }
    else
      { conflict? := none, prunes := [] }
  else
    match linNonFixedIndices terms with
    | [i] =>
        match linNePruneFor terms b i ev with
        | some q => { conflict? := none, prunes := [q] }
        | none => { conflict? := none, prunes := [] }
    | _ => { conflict? := none, prunes := [] }

private def linFixedLitsTail : List LinTerm → List Literal → List Literal
  | [], tail => tail
  | t :: ts, tail => posNe t.s t.lo :: linFixedLitsTail ts tail

private theorem linFixedLitsTail_eq (ts : List LinTerm) (tail : List Literal) :
    linFixedLitsTail ts tail = linFixedLits ts ++ tail := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [linFixedLitsTail, linFixedLits, ih]

private def linFixedLitsErase : List LinTerm → Nat → List Literal → List Literal
  | [], _, tail => tail
  | _ :: ts, 0, tail => linFixedLitsTail ts tail
  | t :: ts, k + 1, tail => posNe t.s t.lo :: linFixedLitsErase ts k tail

private theorem linFixedLitsErase_eq (ts : List LinTerm) (i : Nat) (tail : List Literal) :
    linFixedLitsErase ts i tail = linFixedLits (ts.eraseIdx i) ++ tail := by
  induction ts generalizing i with
  | nil => simp [linFixedLitsErase, linFixedLits]
  | cons t ts ih =>
      cases i with
      | zero => simp [linFixedLitsErase, linFixedLitsTail_eq]
      | succ k => simp [linFixedLitsErase, linFixedLits, ih k]

private inductive LinNeScanRes
  | allFixed (dotLo : Int)
  | oneUnfixed (idx : Nat) (term : LinTerm) (otherMin : Int)
  | manyUnfixed

private def linNeScanGo : List LinTerm → Nat → Option (Nat × LinTerm) → Int → LinNeScanRes
  | [], _, none, sum => .allFixed sum
  | [], _, some (ui, ut), sum => .oneUnfixed ui ut sum
  | t :: ts, i, unfixed?, sum =>
      if t.lo == t.hi then
        linNeScanGo ts (i + 1) unfixed? (sum + t.c * t.lo)
      else
        match unfixed? with
        | some _ => .manyUnfixed
        | none => linNeScanGo ts (i + 1) (some (i, t)) sum

private theorem linNeScanGo_spec :
    ∀ (ts : List LinTerm) (base : Nat) (unfixed? : Option (Nat × LinTerm)) (sum : Int),
      match linNeScanGo ts base unfixed? sum with
      | .allFixed d =>
          unfixed? = none ∧ linNonFixedIndices ts = [] ∧ d = sum + linDotLo ts
      | .oneUnfixed ui ut o =>
          (match unfixed? with
           | none =>
               ∃ k, ui = base + k ∧ linNonFixedIndices ts = [k] ∧ ts[k]? = some ut ∧
                 o = sum + linOtherMin ts k
           | some (ui0, ut0) =>
               ui = ui0 ∧ ut = ut0 ∧ linNonFixedIndices ts = [] ∧ o = sum + linTotalMin ts)
      | .manyUnfixed =>
          (match unfixed? with
           | none => 2 ≤ (linNonFixedIndices ts).length
           | some _ => 1 ≤ (linNonFixedIndices ts).length) := by
  intro ts
  induction ts with
  | nil =>
      intro base unfixed? sum
      cases unfixed? with
      | none => simp [linNeScanGo, linNonFixedIndices, linDotLo]
      | some p =>
          obtain ⟨ui, ut⟩ := p
          simp [linNeScanGo, linNonFixedIndices, linTotalMin]
  | cons t ts ih =>
      intro base unfixed? sum
      have hnf_cons : linNonFixedIndices (t :: ts) =
          if !(t.lo == t.hi) then 0 :: (linNonFixedIndices ts).map (· + 1)
          else (linNonFixedIndices ts).map (· + 1) := by
        unfold linNonFixedIndices
        simp only [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map,
          List.getElem?_cons_zero, Function.comp_def]
        by_cases h : t.lo = t.hi
        · have hb : (t.lo == t.hi) = true := beq_iff_eq.mpr h
          simp [hb]
        · have hb : (t.lo == t.hi) = false := beq_false_of_ne h
          simp [hb]
      simp only [linNeScanGo]
      by_cases hfix : t.lo = t.hi
      · have hfb : (t.lo == t.hi) = true := beq_iff_eq.mpr hfix
        have hnf_eq : linNonFixedIndices (t :: ts) = (linNonFixedIndices ts).map (· + 1) := by
          simp [hnf_cons, hfb]
        have htmin : t.min = t.c * t.lo := by
          simp only [LinTerm.min, linTermMin]
          split <;> simp [hfix]
        simp only [hfb, ↓reduceIte]
        have hrec := ih (base + 1) unfixed? (sum + t.c * t.lo)
        cases hres : linNeScanGo ts (base + 1) unfixed? (sum + t.c * t.lo) with
        | allFixed d =>
            rw [hres] at hrec
            obtain ⟨hu, hnil, hd⟩ := hrec
            refine ⟨hu, by simp [hnf_eq, hnil], ?_⟩
            simp only [linDotLo]; omega
        | oneUnfixed ui ut o =>
            rw [hres] at hrec
            cases unfixed? with
            | none =>
                obtain ⟨k, hui, hnf, hget, ho⟩ := hrec
                refine ⟨k + 1, by omega, by simp [hnf_eq, hnf], by simpa using hget, ?_⟩
                simp only [linOtherMin, List.eraseIdx_cons_succ, linTotalMin, htmin] at ho ⊢
                omega
            | some p =>
                obtain ⟨ui0, ut0⟩ := p
                obtain ⟨h1, h2, hnil, ho⟩ := hrec
                refine ⟨h1, h2, by simp [hnf_eq, hnil], ?_⟩
                simp only [linTotalMin, htmin]; omega
        | manyUnfixed =>
            rw [hres] at hrec
            cases unfixed? with
            | none => simpa [hnf_eq] using hrec
            | some p => simpa [hnf_eq] using hrec
      · have hfb : (t.lo == t.hi) = false := beq_false_of_ne hfix
        have hnf_eq : linNonFixedIndices (t :: ts) = 0 :: (linNonFixedIndices ts).map (· + 1) := by
          simp [hnf_cons, hfb]
        simp only [hfb, Bool.false_eq_true, ↓reduceIte]
        cases unfixed? with
        | some p =>
            simp [hnf_eq]
        | none =>
            have hrec := ih (base + 1) (some (base, t)) sum
            cases hres : linNeScanGo ts (base + 1) (some (base, t)) sum with
            | allFixed d =>
                rw [hres] at hrec
                cases hrec.1
            | oneUnfixed ui ut o =>
                rw [hres] at hrec
                obtain ⟨h1, h2, hnil, ho⟩ := hrec
                refine ⟨0, by omega, by simp [hnf_eq, hnil], by simp [h2], ?_⟩
                simpa [linOtherMin] using ho
            | manyUnfixed =>
                rw [hres] at hrec
                simp only [hnf_eq, List.length_cons, List.length_map]
                omega

/-- Single-pass O(N) runtime twin of `linNePlan` with early exit on the second
    unfixed term and zero `eraseIdx` / `++` allocations. -/
def linNePlanFast (terms : List LinTerm) (b : Int)
    (ev : Literal → Option Bool) : LinPlan :=
  match linNeScanGo terms 0 none 0 with
  | .allFixed d =>
      if d = b then { conflict? := some (linNeConflictLits terms), prunes := [] }
      else { conflict? := none, prunes := [] }
  | .oneUnfixed i t otherMin =>
      if t.c = 0 then { conflict? := none, prunes := [] }
      else
        let rem := b - otherMin
        let v := rem / t.c
        if t.c * v = rem then
          let lit := posNe t.s v
          match ev lit with
          | none => { conflict? := none, prunes := [(lit, linFixedLitsErase terms i [lit])] }
          | some _ => { conflict? := none, prunes := [] }
        else { conflict? := none, prunes := [] }
  | .manyUnfixed => { conflict? := none, prunes := [] }

@[csimp] theorem linNePlan_eq_fast : @linNePlan = @linNePlanFast := by
  funext terms b ev
  unfold linNePlan linNePlanFast
  have hspec := linNeScanGo_spec terms 0 none 0
  cases hres : linNeScanGo terms 0 none 0 with
  | allFixed d =>
      rw [hres] at hspec
      obtain ⟨_, hnil, hd⟩ := hspec
      have hdeq : d = linDotLo terms := by omega
      simp [hnil, hdeq]
  | oneUnfixed ui ut o =>
      rw [hres] at hspec
      obtain ⟨k, hui, hnf, hget, ho⟩ := hspec
      have hui' : ui = k := by omega
      have ho' : o = linOtherMin terms k := by omega
      rw [hui', ho']
      simp only [hnf, reduceCtorEq, ↓reduceIte, linNePruneFor, hget]
      by_cases hc : ut.c = 0
      · simp [hc]
      · simp only [hc, ↓reduceIte]
        by_cases hdiv : ut.c * ((b - linOtherMin terms k) / ut.c) = b - linOtherMin terms k
        · simp only [hdiv, ↓reduceIte]
          cases hev : ev (posNe ut.s ((b - linOtherMin terms k) / ut.c)) with
          | none => simp [linFixedLitsErase_eq]
          | some _ => simp
        · simp [hdiv]
  | manyUnfixed =>
      rw [hres] at hspec
      cases hnf : linNonFixedIndices terms with
      | nil => rw [hnf] at hspec; simp at hspec
      | cons x xs =>
          cases xs with
          | nil => rw [hnf] at hspec; simp at hspec
          | cons y ys => simp

theorem linNePlan_conflict_cases {terms : List LinTerm} {b : Int}
    {ev : Literal → Option Bool} {ls : List Literal}
    (h : (linNePlan terms b ev).conflict? = some ls) :
    linNonFixedIndices terms = [] ∧ linDotLo terms = b ∧
      ls = linNeConflictLits terms := by
  unfold linNePlan at h
  split at h
  · rename_i hall
    split at h
    · rename_i hlo
      exact ⟨hall, hlo, (Option.some.inj h).symm⟩
    · simp at h
  · rename_i hall
    cases hnf : linNonFixedIndices terms with
    | nil => rw [hnf] at hall; simp at hall
    | cons x xs =>
        cases xs with
        | nil =>
            rw [hnf] at h
            simp only at h
            cases hp : linNePruneFor terms b x ev with
            | none => simp [hp] at h
            | some q => simp [hp] at h
        | cons y ys =>
            rw [hnf] at h
            simp at h

theorem linNePlan_prunes_cases {terms : List LinTerm} {b : Int}
    {ev : Literal → Option Bool} {q : Literal × Clause}
    (h : q ∈ (linNePlan terms b ev).prunes) :
    ∃ i t, linNonFixedIndices terms = [i] ∧ terms[i]? = some t ∧
      t.c ≠ 0 ∧
      q.1 = posNe t.s ((b - linOtherMin terms i) / t.c) ∧
      t.c * ((b - linOtherMin terms i) / t.c) = b - linOtherMin terms i ∧
      ev q.1 = none ∧
      q.2 = linFixedLits (terms.eraseIdx i) ++ [q.1] := by
  unfold linNePlan at h
  split at h
  · split at h <;> simp at h
  · rename_i hall
    cases hnf : linNonFixedIndices terms with
    | nil => rw [hnf] at hall; simp at hall
    | cons x xs =>
        cases xs with
        | nil =>
            rw [hnf] at h
            simp only at h
            cases hp : linNePruneFor terms b x ev with
            | none => simp [hp] at h
            | some q0 =>
                simp [hp] at h
                have hq : q = q0 := by simpa using h
                subst hq
                obtain ⟨t, hterm, hc, hl, heq, hev, hr⟩ := linNePruneFor_mem hp
                exact ⟨x, t, rfl, hterm, hc, hl, heq, hev, hr⟩
        | cons y ys =>
            rw [hnf] at h
            simp at h

theorem linNePlan_conf_entailed {terms : List LinTerm} {b : Int}
    {ev : Literal → Option Bool} {ls : List Literal}
    (h : (linNePlan terms b ev).conflict? = some ls) {a : Assignment}
    (hint : ∀ t ∈ terms, ∃ x, slotInt a t.s = some x)
    (hne : linDotSum terms a ≠ b) : Clause.SatisfiedBy ls a := by
  obtain ⟨_, hdotlo, rfl⟩ := linNePlan_conflict_cases h
  exact linNeConflict_satisfied_of_dotLo hdotlo hint hne

theorem linNePlan_prunes_entailed {terms : List LinTerm} {b : Int}
    {ev : Literal → Option Bool} {l : Literal} {r : Clause}
    (h : (l, r) ∈ (linNePlan terms b ev).prunes) {a : Assignment}
    (hint : ∀ t ∈ terms, ∃ x, slotInt a t.s = some x)
    (hne : linDotSum terms a ≠ b) : Clause.SatisfiedBy r a := by
  obtain ⟨i, t, hnf, hterm, hc, hl, heq, hev, hr⟩ := linNePlan_prunes_cases h
  have hr' : r = linFixedLits (terms.eraseIdx i) ++ [l] := by simpa using hr
  have hl' : l = posNe t.s ((b - linOtherMin terms i) / t.c) := by simpa using hl
  rw [hr', hl']
  exact linNePrune_satisfied hterm hnf heq hint hne

def linNeOutWith (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : DomConstraint.linNe coeffs is b ∈ p.constraints)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (bds : Array (Int × Int))
    (hbds : linExtractBounds view.doms is.toArray = some bds) : PropOut p T :=
  linPlanOut p T
    (linNePlan (linTerms coeffs.toArray is.toArray bds) b
      (fun l => (view.doms.getD (atomSlot l.atom) DomC.empty).evalLit l))
    (fun ls hls a ha hacc => by
      obtain ⟨hint, d, hdot, hdne⟩ :=
        linNe_accepts_facts p coeffs is b view hmem hsize bds hbds hacc
      refine linNePlan_conf_entailed hls hint ?_
      intro hb
      exact hdne (by omega))
    (fun l r hpr a ha hacc => by
      obtain ⟨hint, d, hdot, hdne⟩ :=
        linNe_accepts_facts p coeffs is b view hmem hsize bds hbds hacc
      refine linNePlan_prunes_entailed hpr hint ?_
      intro hb
      exact hdne (by omega))

theorem linNeOutWith_run_conflict (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : DomConstraint.linNe coeffs is b ∈ p.constraints)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (bds : Array (Int × Int))
    (hbds : linExtractBounds view.doms is.toArray = some bds)
    {ec : EClause p T}
    (h : linNeOutWith p T coeffs is b view hmem hsize bds hbds = .conflict ec) :
    ∃ ls,
      (linNePlan (linTerms coeffs.toArray is.toArray bds) b
        (fun l => (view.doms.getD (atomSlot l.atom) DomC.empty).evalLit l)).conflict? =
          some ls ∧
      T.decodeClause ec.lits = ls ∧ Entailed p ls := by
  unfold linNeOutWith at h
  exact linPlanOut_run_conflict p T _ _ _ h

theorem linNeOutWith_run_prune (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : DomConstraint.linNe coeffs is b ∈ p.constraints)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (bds : Array (Int × Int))
    (hbds : linExtractBounds view.doms is.toArray = some bds)
    {ps : Array (PLit × EClause p T)}
    (h : linNeOutWith p T coeffs is b view hmem hsize bds hbds = .prune ps) :
    (linNePlan (linTerms coeffs.toArray is.toArray bds) b
        (fun l => (view.doms.getD (atomSlot l.atom) DomC.empty).evalLit l)).conflict? = none ∧
      (∀ q ∈ ps.toList, ∃ (l : Literal) (r : Clause),
        (l, r) ∈ (linNePlan (linTerms coeffs.toArray is.toArray bds) b
          (fun l => (view.doms.getD (atomSlot l.atom) DomC.empty).evalLit l)).prunes ∧
          q.1.lit = l ∧ T.decodeClause q.2.lits = r ∧ Entailed p r) := by
  unfold linNeOutWith at h
  obtain ⟨hconf, _hne, hq⟩ :=
    linPlanOut_run_prune p T _ _ _ h
  exact ⟨hconf, hq⟩

/-- Fast O(1)-exit check: returns `false` as soon as two distinct positions
    in `slots` are unfixed (`size > 1`), since `linNe` can only conflict or
    prune when at most one variable remains unfixed. -/
def linNeAtMostOneUnfixed (doms : Array DomC) (slots : Array Nat) : Bool :=
  let rec go (i : Nat) (unfixed : Nat) : Bool :=
    if h : i < slots.size then
      let s := slots[i]
      let d := doms.getD s DomC.empty
      let unfixed' := if d.size > 1 then unfixed + 1 else unfixed
      if unfixed' > 1 then false
      else go (i + 1) unfixed'
    else true
  termination_by slots.size - i
  go 0 0

def linNeOutArr (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (cs : Array Int) (slots : Array Nat)
    (b : Int) (view : EngineView)
    (hmem : DomConstraint.linNe coeffs is b ∈ p.constraints)
    (hcs : cs = coeffs.toArray) (hslotsArr : slots = is.toArray)
    (hsize : cs.size = slots.size)
    (bds : Array (Int × Int))
    (hbds : linExtractBounds view.doms slots = some bds) : PropOut p T :=
  linPlanOut p T
    (linNePlan (linTerms cs slots bds) b
      (fun l => (view.doms.getD (atomSlot l.atom) DomC.empty).evalLit l))
    (fun ls hls a ha hacc => by
      subst hcs; subst hslotsArr
      obtain ⟨hint, d, hdot, hdne⟩ :=
        linNe_accepts_facts p coeffs is b view hmem hsize bds hbds hacc
      refine linNePlan_conf_entailed hls hint ?_
      intro hb
      exact hdne (by omega))
    (fun l r hpr a ha hacc => by
      subst hcs; subst hslotsArr
      obtain ⟨hint, d, hdot, hdne⟩ :=
        linNe_accepts_facts p coeffs is b view hmem hsize bds hbds hacc
      refine linNePlan_prunes_entailed hpr hint ?_
      intro hb
      exact hdne (by omega))

theorem linNeOutArr_eq (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : DomConstraint.linNe coeffs is b ∈ p.constraints)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (bds : Array (Int × Int))
    (hbds : linExtractBounds view.doms is.toArray = some bds) :
    linNeOutArr p T coeffs is coeffs.toArray is.toArray b view hmem rfl rfl hsize bds hbds =
      linNeOutWith p T coeffs is b view hmem hsize bds hbds := rfl

@[noinline] def linNeRun (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int)
    (hmem : DomConstraint.linNe coeffs is b ∈ p.constraints) (ctx : LinPropCtx)
    (hcs : ctx.cs = coeffs.toArray) (hslots : ctx.slots = is.toArray)
    (hb : ctx.b = b) (hsize : ctx.cs.size = ctx.slots.size)
    (view : EngineView) : PropOut p T :=
  if !(linNeCanSkip view.doms ctx.cs ctx.slots ctx.b) then
    match hbds : linExtractBounds view.doms ctx.slots with
    | none => .fix
    | some bds =>
        if _hguard : viewIntKindB view ctx.slots = true then
          linNeOutArr p T coeffs is ctx.cs ctx.slots ctx.b view
            (hb ▸ hmem) hcs hslots hsize bds hbds
        else .fix
  else .fix

/-- Membership-explicit bounded linear disequality propagator.  Subscribes
    only to `.fix` events and short-circuits before `linExtractBounds` via
    zero-allocation `linNeCanSkip` whenever no conflict or prune is possible. -/
def linNePropWith (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int)
    (hmem : DomConstraint.linNe coeffs is b ∈ p.constraints) : PropV2 p T :=
  let dc := DomConstraint.linNe coeffs is b
  let cs := coeffs.toArray
  let slots := is.toArray
  let vars := (dcSlotsFull dc).toArray
  let events := slots.map fun s => (s, .fix)
  if hsize : cs.size = slots.size then
    let ctx : LinPropCtx := ⟨cs, slots, b⟩
    { vars := vars
      events := events
      run := fun view => linNeRun p T coeffs is b hmem ctx rfl rfl rfl hsize view }
  else
    { vars := vars
      events := events
      run := fun _ => .fix }

@[simp] theorem linNePropWith_vars (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int)
    (hmem : DomConstraint.linNe coeffs is b ∈ p.constraints) :
    (linNePropWith p T coeffs is b hmem).vars = (dcSlotsFull (DomConstraint.linNe coeffs is b)).toArray := by
  unfold linNePropWith; dsimp only; split <;> rfl

theorem linNePropWith_run_conflict (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : DomConstraint.linNe coeffs is b ∈ p.constraints)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (hWF : ViewWF view is.toArray)
    (hguard : viewIntKindB view is.toArray = true)
    {ec : EClause p T}
    (h : (linNePropWith p T coeffs is b hmem).run view = .conflict ec) :
    ∃ bds terms, linExtractBounds view.doms is.toArray = some bds ∧
      terms = linTerms coeffs.toArray is.toArray bds ∧
      linNonFixedIndices terms = [] ∧ linDotLo terms = b ∧
      T.decodeClause ec.lits = linNeConflictLits terms ∧
      Entailed p (T.decodeClause ec.lits) ∧
      (∀ l ∈ T.decodeClause ec.lits,
        (view.doms.getD (atomSlot l.atom) DomC.empty).evalLit l = some false) := by
  unfold linNePropWith at h
  dsimp only at h
  by_cases hsize' : coeffs.toArray.size = is.toArray.size
  · rw [dif_pos hsize'] at h
    unfold linNeRun at h
    dsimp only at h
    split at h
    · split at h
      · cases h
      · rename_i bds hbds
        rw [linNeOutArr_eq] at h
        obtain ⟨ls, hls, hdec, hent⟩ :=
          linNeOutWith_run_conflict p T coeffs is b view hmem hsize' bds hbds h
        obtain ⟨hall, hdotlo, hlsEq⟩ := linNePlan_conflict_cases hls
        have hdec' : T.decodeClause ec.lits =
            linNeConflictLits (linTerms coeffs.toArray is.toArray bds) := hdec.trans hlsEq
        have hent' : Entailed p (T.decodeClause ec.lits) := by
          rw [hdec', ← hlsEq]
          exact hent
        refine ⟨bds, linTerms coeffs.toArray is.toArray bds, hbds, rfl,
          hall, hdotlo, hdec', hent', ?_⟩
        intro l hl
        rw [hdec'] at hl
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
        have htmem : t.s ∈ is.toArray.toList := by
          have := linTerms_slot_mem_is hsize hbds ht
          simpa using this
        have hkind := viewIntKindB_spec hguard htmem
        have hwf := hWF.dom_wf htmem
        obtain ⟨hlo, hhi⟩ := linTerms_mem_bounds hsize hbds ht
        have hfix := linNonFixedIndices_nil_spec hall t ht
        simpa [posNe, atomSlot] using DomC.evalLit_posNe_intKind hwf hkind hlo hhi hfix
    · cases h
  · rw [dif_neg hsize'] at h
    cases h

theorem linNePropWith_run_prune (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : DomConstraint.linNe coeffs is b ∈ p.constraints)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (hWF : ViewWF view is.toArray)
    (hguard : viewIntKindB view is.toArray = true)
    {ps : Array (PLit × EClause p T)}
    (h : (linNePropWith p T coeffs is b hmem).run view = .prune ps) :
    ∃ bds terms, linExtractBounds view.doms is.toArray = some bds ∧
      terms = linTerms coeffs.toArray is.toArray bds ∧
      (∀ q ∈ ps.toList, ∃ (i : Nat) (t : LinTerm) (v : Int)
          (l : Literal) (r : Clause),
        linNonFixedIndices terms = [i] ∧ terms[i]? = some t ∧ t.c ≠ 0 ∧
          v = (b - linOtherMin (linTerms coeffs.toArray is.toArray bds) i) / t.c ∧
          t.c * v = b - linOtherMin (linTerms coeffs.toArray is.toArray bds) i ∧
          l = posNe t.s v ∧ q.1.lit = l ∧
          T.decodeClause q.2.lits = r ∧
          r = linFixedLits ((linTerms coeffs.toArray is.toArray bds).eraseIdx i) ++ [l] ∧
          Entailed p r ∧
          (view.doms.getD (atomSlot l.atom) DomC.empty).evalLit l = none ∧
          (∀ q' ∈ r, q' ≠ l →
            (view.doms.getD (atomSlot q'.atom) DomC.empty).evalLit q' = some false)) := by
  unfold linNePropWith at h
  dsimp only at h
  by_cases hsize' : coeffs.toArray.size = is.toArray.size
  · rw [dif_pos hsize'] at h
    unfold linNeRun at h
    dsimp only at h
    split at h
    · split at h
      · cases h
      · rename_i bds hbds
        rw [linNeOutArr_eq] at h
        obtain ⟨hconf, hqfacts⟩ :=
          linNeOutWith_run_prune p T coeffs is b view hmem hsize' bds hbds h
        refine ⟨bds, linTerms coeffs.toArray is.toArray bds, hbds, rfl, ?_⟩
        intro q hq
        obtain ⟨l, r, hpr, hlit, hdec, hent⟩ := hqfacts q hq
        obtain ⟨i, t, hnf, hterm, hc, hl, heq, hev, hr⟩ :=
          linNePlan_prunes_cases hpr
        have hlit' : q.1.lit = l := hlit
        have hdec' : T.decodeClause q.2.lits = r := hdec
        have hev' : (view.doms.getD (atomSlot l.atom) DomC.empty).evalLit l = none := by
          simpa using hev
        have hr' : r = linFixedLits ((linTerms coeffs.toArray is.toArray bds).eraseIdx i) ++ [l] := by simpa using hr
        have hl' : l = posNe t.s ((b - linOtherMin (linTerms coeffs.toArray is.toArray bds) i) / t.c) := by simpa using hl
        refine ⟨i, t, (b - linOtherMin (linTerms coeffs.toArray is.toArray bds) i) / t.c, l, r, hnf, hterm, hc,
          rfl, heq, hl', hlit', hdec', hr', hent, hev', ?_⟩
        intro q' hq' hne
        rw [hr'] at hq'
        have hqOther : q' ∈ linFixedLits ((linTerms coeffs.toArray is.toArray bds).eraseIdx i) := by
          rcases List.mem_append.mp hq' with h | h
          · exact h
          · exact absurd (List.mem_singleton.mp h) hne
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hqOther
        have hu' : u ∈ linTerms coeffs.toArray is.toArray bds := List.mem_of_mem_eraseIdx hu
        have humem : u.s ∈ is.toArray.toList := by
          have := linTerms_slot_mem_is hsize hbds hu'
          simpa using this
        have hkind := viewIntKindB_spec hguard humem
        have hwf := hWF.dom_wf humem
        obtain ⟨hlo, hhi⟩ := linTerms_mem_bounds hsize hbds hu'
        have hfix := linNonFixedIndices_singleton_fixed_erase hnf u hu
        simpa [posNe, atomSlot] using DomC.evalLit_posNe_intKind hwf hkind hlo hhi hfix
    · cases h
  · rw [dif_neg hsize'] at h
    cases h

theorem linNePropWith_conflict_entailed (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : DomConstraint.linNe coeffs is b ∈ p.constraints)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (hWF : ViewWF view is.toArray)
    (hguard : viewIntKindB view is.toArray = true)
    {ec : EClause p T}
    (h : (linNePropWith p T coeffs is b hmem).run view = .conflict ec) :
    Entailed p (T.decodeClause ec.lits) := by
  obtain ⟨bds, terms, hbds, hterms, hall, hdotlo, hdec, hent, hfalse⟩ :=
    linNePropWith_run_conflict p T coeffs is b view hmem hsize hWF hguard h
  exact hent

theorem linNePropWith_conflict_lits_false (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : DomConstraint.linNe coeffs is b ∈ p.constraints)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (hWF : ViewWF view is.toArray)
    (hguard : viewIntKindB view is.toArray = true)
    {ec : EClause p T}
    (h : (linNePropWith p T coeffs is b hmem).run view = .conflict ec) :
    ∀ l ∈ T.decodeClause ec.lits,
      (view.doms.getD (atomSlot l.atom) DomC.empty).evalLit l = some false := by
  obtain ⟨bds, terms, hbds, hterms, hall, hdotlo, hdec, hent, hfalse⟩ :=
    linNePropWith_run_conflict p T coeffs is b view hmem hsize hWF hguard h
  exact hfalse

theorem linNePropWith_prune_reason_entailed (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : DomConstraint.linNe coeffs is b ∈ p.constraints)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (hWF : ViewWF view is.toArray)
    (hguard : viewIntKindB view is.toArray = true)
    {ps : Array (PLit × EClause p T)}
    (h : (linNePropWith p T coeffs is b hmem).run view = .prune ps)
    {q : PLit × EClause p T} (hq : q ∈ ps.toList) :
    Entailed p (T.decodeClause q.2.lits) := by
  obtain ⟨bds, terms, hbds, hterms, hqfacts⟩ :=
    linNePropWith_run_prune p T coeffs is b view hmem hsize hWF hguard h
  obtain ⟨i, t, v, l, r, hnf, hterm, hc, hv, heq, hl, hlit, hdec, hr, hent, hnone, hother⟩ :=
    hqfacts q hq
  rwa [hdec]

theorem linNePropWith_prune_lit_none (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : DomConstraint.linNe coeffs is b ∈ p.constraints)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (hWF : ViewWF view is.toArray)
    (hguard : viewIntKindB view is.toArray = true)
    {ps : Array (PLit × EClause p T)}
    (h : (linNePropWith p T coeffs is b hmem).run view = .prune ps)
    {q : PLit × EClause p T} (hq : q ∈ ps.toList) :
    (view.doms.getD (atomSlot q.1.lit.atom) DomC.empty).evalLit q.1.lit = none ∧
      ∀ q' ∈ T.decodeClause q.2.lits, q' ≠ q.1.lit →
        (view.doms.getD (atomSlot q'.atom) DomC.empty).evalLit q' = some false := by
  obtain ⟨bds, terms, hbds, hterms, hqfacts⟩ :=
    linNePropWith_run_prune p T coeffs is b view hmem hsize hWF hguard h
  obtain ⟨i, t, v, l, r, hnf, hterm, hc, hv, heq, hl, hlit, hdec, hr, hent, hnone, hother⟩ :=
    hqfacts q hq
  refine ⟨?_, ?_⟩
  · rwa [hlit]
  · intro q' hq' hne
    rw [hdec] at hq'
    exact hother q' hq' (by rwa [hlit] at hne)

theorem linNePropWith_run_fix_of_size_ne (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (_hmem : DomConstraint.linNe coeffs is b ∈ p.constraints)
    (hsize : coeffs.length ≠ is.length) :
    (linNePropWith p T coeffs is b _hmem).run view = .fix := by
  unfold linNePropWith
  dsimp only
  have hne : coeffs.toArray.size ≠ is.toArray.size := by
    simpa using hsize
  rw [dif_neg hne]


end LeanFzn.Engine
