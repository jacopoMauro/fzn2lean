/-
File: LeanFzn/Engine/Props/Bool.lean

Dedicated `bool_clause` propagator: unit propagation over the positive
and negative literal lists.  The clause is entailed by the constraint's
own leaf semantics (`satisfiedB` of a bool clause is exactly the
disjunction of its Boolean pins), so no initial-domain guard is needed.

`boolClausePropWith` is the real propagator; it takes the membership
proof needed to build the entailed clause and reason; `propsOf` registers
it.  `boolClauseProp` is a sound `.fix` no-op kept for its audited contract
theorems.
-/
import LeanFzn.Engine.Prop
import LeanFzn.Compiler.SeedClauses

open LeanFzn LeanFzn.Compiler LeanFzn.Semantics LeanFzn.Solver.Core
open LeanFzn.Solver.Propagation
open LeanFzn.Solver.Propagation.DomainFiltering

namespace LeanFzn.Engine

def boolClauseLits (ps ns : List Nat) : Array Literal :=
  ps.toArray.map (fun s => posBool s true) ++ ns.toArray.map (fun s => posBool s false)

/-- Unboxed tri-state evaluation of `posBool s b` against `doms`:
    `0` = undetermined (`none`), `1` = falsified (`some false`),
    `2` = entailed (`some true`). -/
@[inline] def evalPosBoolCode (doms : Array DomC) (s : Nat) (b : Bool) : UInt8 :=
  if h : s < doms.size then
    match doms[s] with
    | .bool bits =>
        match bits &&& 3 with
        | 1 => if b then 1 else 2
        | 2 => if b then 2 else 1
        | _ => 0
    | _ => 0
  else 0

/-- Single-pass zero-allocation scan over one polarity half of a `bool_clause`.
    State encoding:
    - `0`: early exit (a true literal was seen, or ≥ 2 unassigned literals were seen)
    - `1`: all visited literals are false (0 unassigned)
    - `k + 2`: exactly one unassigned literal so far, at combined index `k`. -/
@[specialize] def boolClauseScanHalf (doms : Array DomC) (slots : Array Nat) (b : Bool)
    (base : Nat) (i : Nat) (st : Nat) : Nat :=
  if h : i < slots.size then
    let c := evalPosBoolCode doms slots[i] b
    if c == 2 then 0
    else if c == 1 then boolClauseScanHalf doms slots b base (i + 1) st
    else
      if st == 1 then boolClauseScanHalf doms slots b base (i + 1) (base + i + 2)
      else 0
  else st
termination_by slots.size - i

/-- Single-pass zero-allocation scan of a `bool_clause` (`ps` positive, `ns` negative).
    Returns `0` for `.fix`, `1` for `.conflict`, or `k + 2` for unit at index `k`
    in `boolClauseLits ps ns`. -/
@[inline] def boolClauseScanCode (doms : Array DomC) (ps ns : Array Nat) : Nat :=
  let st1 := boolClauseScanHalf doms ps true 0 0 1
  if st1 == 0 then 0 else boolClauseScanHalf doms ns false ps.size 0 st1

/-- Result of scanning the literals of a `bool_clause`. -/
structure BoolClauseScan where
  /-- Some literal is already true. -/
  hit : Bool
  /-- The first unassigned literal (if any). -/
  unit : Option Literal
  /-- Number of unassigned literals. -/
  count : Nat
  deriving Repr, Inhabited

/-- Evaluate one literal on the view. -/
def scanEval (view : EngineView) (l : Literal) : Option Bool :=
  (view.doms.getD l.atom.slot DomC.empty).evalLit l

/-- Scan the clause: detect a true literal, and collect the unassigned
ones.  The first unassigned literal is the unit candidate; when there is
exactly one it is also the last, so pruning agrees with the spike loop. -/
def boolClauseScan (view : EngineView) (lits : Array Literal) : BoolClauseScan :=
  let ls := lits.toList
  let unassigned := ls.filter fun l => scanEval view l == none
  { hit := ls.any fun l => scanEval view l == some true
    unit := unassigned.head?
    count := unassigned.length }

theorem boolClauseLits_entailed (p : CompiledProblem DomConstraint)
    (ps ns : List Nat) (hmem : DomConstraint.boolClauseSlot ps ns ∈ p.constraints) :
    Entailed p (boolClauseLits ps ns).toList := by
  intro a ha hacc
  have hs : (DomConstraint.boolClauseSlot ps ns).satisfiedB a = true :=
    List.all_eq_true.mp hacc _ hmem
  have hseed := boolClauseSeed_entailed (ps := ps) (ns := ns) hs
  simpa [boolClauseLits, boolClauseSeed, Clause.SatisfiedBy] using hseed

theorem boolClauseScan_hit_false {view : EngineView} {lits : Array Literal}
    (h : (boolClauseScan view lits).hit = false) :
    ∀ l ∈ lits.toList, scanEval view l ≠ some true := by
  intro l hl
  have h' : ¬ (scanEval view l == some true) = true :=
    (List.any_eq_false.mp h) l hl
  simpa using h'

theorem mem_unassigned_iff {view : EngineView} {lits : Array Literal} {l : Literal} :
    l ∈ (lits.toList.filter fun q => scanEval view q == none) ↔
      l ∈ lits.toList ∧ scanEval view l = none := by
  rw [List.mem_filter]
  simp

theorem boolClauseScan_count_zero {view : EngineView} {lits : Array Literal}
    (hhit : (boolClauseScan view lits).hit = false)
    (hcount : (boolClauseScan view lits).count = 0) :
    ∀ l ∈ lits.toList, scanEval view l = some false := by
  intro l hl
  have hnil : (lits.toList.filter fun q => scanEval view q == none) = [] :=
    List.length_eq_zero_iff.mp hcount
  have hnotmem : l ∉ (lits.toList.filter fun q => scanEval view q == none) := by
    rw [hnil]
    simp
  have hnot : ¬ (scanEval view l == none) = true := fun hh =>
    hnotmem (mem_unassigned_iff.mpr ⟨hl, by simpa using hh⟩)
  have hnone : scanEval view l ≠ none := by simpa using hnot
  have hno := boolClauseScan_hit_false hhit l hl
  cases hv : scanEval view l with
  | none => exact (hnone hv).elim
  | some b =>
      cases b with
      | false => rfl
      | true => exact (hno hv).elim

theorem boolClauseScan_count_one {view : EngineView} {lits : Array Literal}
    (hhit : (boolClauseScan view lits).hit = false)
    (hcount : (boolClauseScan view lits).count = 1) :
    ∃ u, (boolClauseScan view lits).unit = some u ∧ u ∈ lits.toList ∧
      scanEval view u = none ∧
      ∀ l ∈ lits.toList, l ≠ u → scanEval view l = some false := by
  obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp hcount
  have hunit : (boolClauseScan view lits).unit = some u := by
    dsimp only [boolClauseScan]
    rw [hu]
    rfl
  have humem : u ∈ lits.toList := by
    have : u ∈ (lits.toList.filter fun q => scanEval view q == none) := by
      rw [hu]
      simp
    exact (mem_unassigned_iff.mp this).1
  have hueval : scanEval view u = none := by
    have : u ∈ (lits.toList.filter fun q => scanEval view q == none) := by
      rw [hu]
      simp
    exact (mem_unassigned_iff.mp this).2
  refine ⟨u, hunit, humem, hueval, ?_⟩
  intro l hl hlne
  have hnotmem : l ∉ (lits.toList.filter fun q => scanEval view q == none) := by
    rw [hu]
    simp [hlne]
  have hnot : ¬ (scanEval view l == none) = true := fun hh =>
    hnotmem (mem_unassigned_iff.mpr ⟨hl, by simpa using hh⟩)
  have hnone : scanEval view l ≠ none := by simpa using hnot
  have hno := boolClauseScan_hit_false hhit l hl
  cases hv : scanEval view l with
  | none => exact (hnone hv).elim
  | some b =>
      cases b with
      | false => rfl
      | true => exact (hno hv).elim

private theorem evalPosBoolCode_eq_evalLitCode (doms : Array DomC) (s : Nat) (b : Bool) :
    evalPosBoolCode doms s b = (doms.getD s DomC.empty).evalLitCode (posBool s b) := by
  unfold evalPosBoolCode DomC.evalLitCode posBool
  by_cases hs : s < doms.size
  · have hget : doms.getD s DomC.empty = doms[s] := by
      simp [Array.getD, hs]
    rw [dite_eq_left hs, hget]
    dsimp only
    cases doms[s] with
    | bool bits =>
        dsimp only
        cases bits &&& 3 with
        | ofBitVec bv =>
            cases b <;> rfl
    | bounds lo hi => rfl
    | bitset lo words => rfl
    | boundsHoles lo hi holes => rfl
    | sparse values => rfl
  · have hget : doms.getD s DomC.empty = DomC.empty := by
      simp [Array.getD, hs]
    rw [dite_eq_right hs, hget]
    rfl

private theorem scanEval_posBool_of_code (view : EngineView) (s : Nat) (b : Bool) :
    decodeEvalLit (evalPosBoolCode view.doms s b) = scanEval view (posBool s b) := by
  rw [evalPosBoolCode_eq_evalLitCode]
  exact DomC.decode_evalLitCode (view.doms.getD s DomC.empty) (posBool s b)

private theorem evalPosBoolCode_cases (doms : Array DomC) (s : Nat) (b : Bool) :
    evalPosBoolCode doms s b = 0 ∨ evalPosBoolCode doms s b = 1 ∨
      evalPosBoolCode doms s b = 2 := by
  unfold evalPosBoolCode
  split
  · split
    · split <;> cases b <;> simp
    · simp
  · simp

/-- Exact characterization of `boolClauseScanHalf` in terms of the `any` / `filter`
    spec used by `boolClauseScan`. -/
private theorem boolClauseScanHalf_spec (view : EngineView) (slots : Array Nat) (b : Bool)
    (base : Nat) :
    ∀ k i st, slots.size - i = k →
      let tail := (slots.toList.drop i).map (fun s => posBool s b)
      let hits := tail.any (fun l => scanEval view l == some true)
      let unas := tail.filter (fun l => scanEval view l == none)
      let res := boolClauseScanHalf view.doms slots b base i st
      (st = 0 → res = 0) ∧
      (hits = true → res = 0) ∧
      (hits = false →
        (unas = [] → res = st) ∧
        (∀ u, unas = [u] → st = 1 →
          ∃ j, i ≤ j ∧ ∃ hj : j < slots.size,
            posBool (slots[j]'hj) b = u ∧ res = base + j + 2) ∧
        (∀ u, unas = [u] → st ≥ 2 → res = 0) ∧
        (unas.length ≥ 2 → res = 0)) := by
  intro k
  induction k with
  | zero =>
      intro i st hk
      have hge : slots.size ≤ i := by omega
      have hdrop : slots.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using hge)
      have hres : boolClauseScanHalf view.doms slots b base i st = st := by
        rw [boolClauseScanHalf, dite_eq_right (by omega)]
      simp [hdrop, hres]
  | succ k ih =>
      intro i st hk
      have hi : i < slots.size := by omega
      have hdrop : slots.toList.drop i = slots[i] :: slots.toList.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hi)]
        simp
      let l := posBool slots[i] b
      let rest := (slots.toList.drop (i + 1)).map (fun s => posBool s b)
      have htail : (slots.toList.drop i).map (fun s => posBool s b) = l :: rest := by
        rw [hdrop, List.map_cons]
      have hcode := scanEval_posBool_of_code view slots[i] b
      rcases evalPosBoolCode_cases view.doms slots[i] b with hc0 | hc1 | hc2
      · -- c = 0: scanEval view l = none
        have hev : scanEval view l = none := by
          rw [← hcode, hc0]; rfl
        have hstep : boolClauseScanHalf view.doms slots b base i st =
            if st == 1 then boolClauseScanHalf view.doms slots b base (i + 1) (base + i + 2)
            else 0 := by
          rw [boolClauseScanHalf, dite_eq_left hi]
          simp [hc0]
        dsimp only
        rw [htail, hstep]
        simp only [List.any_cons, List.filter_cons, hev, beq_self_eq_true, reduceCtorEq,
          ↓reduceIte]
        have hih1 := ih (i + 1) (base + i + 2) (by omega)
        dsimp only at hih1
        refine ⟨?_, ?_, ?_⟩
        · intro hst0
          simp [hst0]
        · intro hhit
          by_cases hst1 : st = 1
          · simp only [hst1, beq_self_eq_true, ↓reduceIte]
            exact hih1.2.1 hhit
          · have hst1b : (st == 1) = false := beq_false_of_ne hst1
            simp [hst1b]
        · intro hhit
          refine ⟨(by intro h; cases h), ?_, ?_, ?_⟩
          · intro u hu hst1
            simp only [hst1, beq_self_eq_true, ↓reduceIte]
            have hcons := List.cons.inj hu
            have hrnil : rest.filter (fun q => scanEval view q == none) = [] := hcons.2
            exact ⟨i, Nat.le_refl i, hi, hcons.1, (hih1.2.2 hhit).1 hrnil⟩
          · intro u _ hst2
            have hst1b : (st == 1) = false := beq_false_of_ne (by omega)
            simp [hst1b]
          · intro hlen
            by_cases hst1 : st = 1
            · simp only [hst1, beq_self_eq_true, ↓reduceIte]
              have hrl : (rest.filter (fun q => scanEval view q == none)).length ≥ 1 := by
                simp only [List.length_cons] at hlen; omega
              cases hr : rest.filter (fun q => scanEval view q == none) with
              | nil => rw [hr] at hrl; simp at hrl
              | cons u1 tail1 =>
                  cases tail1 with
                  | nil => exact (hih1.2.2 hhit).2.2.1 u1 hr (by omega)
                  | cons u2 tail2 =>
                      exact (hih1.2.2 hhit).2.2.2 (by rw [hr]; simp)
            · have hst1b : (st == 1) = false := beq_false_of_ne hst1
              simp [hst1b]
      · -- c = 1: scanEval view l = some false
        have hev : scanEval view l = some false := by
          rw [← hcode, hc1]; rfl
        have hstep : boolClauseScanHalf view.doms slots b base i st =
            boolClauseScanHalf view.doms slots b base (i + 1) st := by
          rw [boolClauseScanHalf, dite_eq_left hi]
          simp [hc1]
        dsimp only
        rw [htail, hstep]
        simp only [List.any_cons, List.filter_cons, hev, reduceCtorEq,
          Bool.false_or, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
        have hih := ih (i + 1) st (by omega)
        dsimp only at hih
        refine ⟨hih.1, hih.2.1, fun hhit => ?_⟩
        obtain ⟨hnil, hone1, hone2, hge2⟩ := hih.2.2 hhit
        refine ⟨hnil, ?_, hone2, hge2⟩
        intro u hu hst1
        obtain ⟨j, hji, hjlt, hjval, hjres⟩ := hone1 u hu hst1
        exact ⟨j, by omega, hjlt, hjval, hjres⟩
      · -- c = 2: scanEval view l = some true
        have hev : scanEval view l = some true := by
          rw [← hcode, hc2]; rfl
        have hstep : boolClauseScanHalf view.doms slots b base i st = 0 := by
          rw [boolClauseScanHalf, dite_eq_left hi]
          simp [hc2]
        dsimp only
        rw [htail, hstep]
        simp [hev]

/-- Exact equivalence between `boolClauseScanCode` and `boolClauseScan`:
    - `1` iff conflict (`hit = false ∧ count = 0`)
    - `k + 2` implies unit at index `k` (`hit = false ∧ count = 1 ∧ lits[k] = u`)
    - `0` iff `.fix` (`hit = true ∨ count ≥ 2`). -/
theorem boolClauseScanCode_spec (view : EngineView) (ps ns : List Nat) :
    let lits := boolClauseLits ps ns
    let r := boolClauseScan view lits
    let code := boolClauseScanCode view.doms ps.toArray ns.toArray
    (code = 1 ↔ r.hit = false ∧ r.count = 0) ∧
    (∀ k, code = k + 2 →
      r.hit = false ∧ r.count = 1 ∧
      ∃ hk : k < lits.size, r.unit = some lits[k]) ∧
    (code = 0 ↔ r.hit = true ∨ r.count ≥ 2) := by
  dsimp only
  have hlits_toList : (boolClauseLits ps ns).toList =
      ps.toArray.toList.map (fun s => posBool s true) ++
      ns.toArray.toList.map (fun s => posBool s false) := by
    simp [boolClauseLits]
  have h1 := boolClauseScanHalf_spec view ps.toArray true 0 ps.toArray.size 0 1 (by omega)
  dsimp only at h1
  rw [List.drop_zero] at h1
  have hhit_eq : (boolClauseScan view (boolClauseLits ps ns)).hit =
      ((ps.toArray.toList.map (fun s => posBool s true)).any (fun l => scanEval view l == some true) ||
       (ns.toArray.toList.map (fun s => posBool s false)).any (fun l => scanEval view l == some true)) := by
    dsimp only [boolClauseScan]
    rw [hlits_toList, List.any_append]
  have hfilter_eq : (boolClauseLits ps ns).toList.filter (fun l => scanEval view l == none) =
      (ps.toArray.toList.map (fun s => posBool s true)).filter (fun l => scanEval view l == none) ++
      (ns.toArray.toList.map (fun s => posBool s false)).filter (fun l => scanEval view l == none) := by
    rw [hlits_toList, List.filter_append]
  have hcount_eq : (boolClauseScan view (boolClauseLits ps ns)).count =
      ((ps.toArray.toList.map (fun s => posBool s true)).filter (fun l => scanEval view l == none)).length +
      ((ns.toArray.toList.map (fun s => posBool s false)).filter (fun l => scanEval view l == none)).length := by
    dsimp only [boolClauseScan]
    rw [hfilter_eq, List.length_append]
  have hunit_eq : (boolClauseScan view (boolClauseLits ps ns)).unit =
      ((ps.toArray.toList.map (fun s => posBool s true)).filter (fun l => scanEval view l == none) ++
       (ns.toArray.toList.map (fun s => posBool s false)).filter (fun l => scanEval view l == none)).head? := by
    dsimp only [boolClauseScan]
    rw [hfilter_eq]
  have hcode_eq : boolClauseScanCode view.doms ps.toArray ns.toArray =
      if boolClauseScanHalf view.doms ps.toArray true 0 0 1 == 0 then 0
      else boolClauseScanHalf view.doms ns.toArray false ps.toArray.size 0
        (boolClauseScanHalf view.doms ps.toArray true 0 0 1) := rfl
  cases hpHit : (ps.toArray.toList.map (fun s => posBool s true)).any
      (fun l => scanEval view l == some true) with
  | true =>
      have hst1_zero : boolClauseScanHalf view.doms ps.toArray true 0 0 1 = 0 := h1.2.1 hpHit
      have hcode0 : boolClauseScanCode view.doms ps.toArray ns.toArray = 0 := by
        rw [hcode_eq, hst1_zero]; rfl
      rw [hcode0, hhit_eq, hpHit]
      simp
  | false =>
      obtain ⟨hpNil, hpOne1, _, hpGe2⟩ := h1.2.2 hpHit
      cases hpU : (ps.toArray.toList.map (fun s => posBool s true)).filter
          (fun l => scanEval view l == none) with
      | nil =>
          have hst1_one : boolClauseScanHalf view.doms ps.toArray true 0 0 1 = 1 := hpNil hpU
          have h2 := boolClauseScanHalf_spec view ns.toArray false ps.toArray.size
            ns.toArray.size 0 1 (by omega)
          dsimp only at h2
          rw [List.drop_zero] at h2
          have hcode_ns : boolClauseScanCode view.doms ps.toArray ns.toArray =
              boolClauseScanHalf view.doms ns.toArray false ps.toArray.size 0 1 := by
            rw [hcode_eq, hst1_one]; rfl
          cases hnHit : (ns.toArray.toList.map (fun s => posBool s false)).any
              (fun l => scanEval view l == some true) with
          | true =>
              have hc0 : boolClauseScanCode view.doms ps.toArray ns.toArray = 0 := by
                rw [hcode_ns]; exact h2.2.1 hnHit
              rw [hc0, hhit_eq, hpHit, hnHit]
              simp
          | false =>
              obtain ⟨hnNil, hnOne1, _, hnGe2⟩ := h2.2.2 hnHit
              cases hnU : (ns.toArray.toList.map (fun s => posBool s false)).filter
                  (fun l => scanEval view l == none) with
              | nil =>
                  have hc1 : boolClauseScanCode view.doms ps.toArray ns.toArray = 1 := by
                    rw [hcode_ns]; exact hnNil hnU
                  rw [hc1, hhit_eq, hpHit, hnHit, hcount_eq, hpU, hnU]
                  simp
              | cons u1 tail1 =>
                  cases tail1 with
                  | nil =>
                      obtain ⟨j, _, hjlt, hjval, hjres⟩ := hnOne1 u1 hnU rfl
                      have hck : boolClauseScanCode view.doms ps.toArray ns.toArray =
                          ps.toArray.size + j + 2 := by
                        rw [hcode_ns]; exact hjres
                      have hklt : ps.toArray.size + j < (boolClauseLits ps ns).size := by
                        simp only [boolClauseLits, Array.size_append, Array.size_map]; omega
                      have hlits_get : (boolClauseLits ps ns)[ps.toArray.size + j]'hklt = u1 := by
                        have hget : (boolClauseLits ps ns)[ps.toArray.size + j]'hklt =
                            (ns.toArray.map (fun s => posBool s false))[j]'(by
                              simp only [Array.size_map]; exact hjlt) := by
                          simp only [boolClauseLits]
                          rw [Array.getElem_append_right (by simp only [Array.size_map]; omega)]
                          congr 1
                          simp only [Array.size_map]; omega
                        rw [hget]
                        simpa using hjval
                      refine ⟨?_, ?_, ?_⟩
                      · rw [hck, hcount_eq, hpU, hnU]; simp
                      · intro k hk
                        rw [hck] at hk
                        have hkeq : k = ps.toArray.size + j := by omega
                        subst hkeq
                        refine ⟨by rw [hhit_eq, hpHit, hnHit]; rfl,
                          by rw [hcount_eq, hpU, hnU]; rfl,
                          hklt, ?_⟩
                        rw [hunit_eq, hpU, hnU, hlits_get]; rfl
                      · rw [hck, hhit_eq, hpHit, hnHit, hcount_eq, hpU, hnU]; simp
                  | cons u2 tail2 =>
                      have hc0 : boolClauseScanCode view.doms ps.toArray ns.toArray = 0 := by
                        rw [hcode_ns]; exact hnGe2 (by rw [hnU]; simp)
                      rw [hc0, hhit_eq, hpHit, hnHit, hcount_eq, hpU, hnU]; simp
      | cons u1 tail1 =>
          cases tail1 with
          | nil =>
              obtain ⟨j, _, hjlt, hjval, hjres⟩ := hpOne1 u1 hpU rfl
              have hst1_j : boolClauseScanHalf view.doms ps.toArray true 0 0 1 = j + 2 := by
                simpa using hjres
              have h2 := boolClauseScanHalf_spec view ns.toArray false ps.toArray.size
                ns.toArray.size 0 (j + 2) (by omega)
              dsimp only at h2
              rw [List.drop_zero] at h2
              have hcode_ns : boolClauseScanCode view.doms ps.toArray ns.toArray =
                  boolClauseScanHalf view.doms ns.toArray false ps.toArray.size 0 (j + 2) := by
                rw [hcode_eq, hst1_j]; rfl
              cases hnHit : (ns.toArray.toList.map (fun s => posBool s false)).any
                  (fun l => scanEval view l == some true) with
              | true =>
                  have hc0 : boolClauseScanCode view.doms ps.toArray ns.toArray = 0 := by
                    rw [hcode_ns]; exact h2.2.1 hnHit
                  rw [hc0, hhit_eq, hpHit, hnHit]; simp
              | false =>
                  obtain ⟨hnNil, _, hnOne2, hnGe2⟩ := h2.2.2 hnHit
                  cases hnU : (ns.toArray.toList.map (fun s => posBool s false)).filter
                      (fun l => scanEval view l == none) with
                  | nil =>
                      have hck : boolClauseScanCode view.doms ps.toArray ns.toArray = j + 2 := by
                        rw [hcode_ns]; exact hnNil hnU
                      have hklt : j < (boolClauseLits ps ns).size := by
                        simp only [boolClauseLits, Array.size_append, Array.size_map]; omega
                      have hlits_get : (boolClauseLits ps ns)[j]'hklt = u1 := by
                        have hget : (boolClauseLits ps ns)[j]'hklt =
                            (ps.toArray.map (fun s => posBool s true))[j]'(by
                              simp only [Array.size_map]; exact hjlt) := by
                          simp only [boolClauseLits]
                          rw [Array.getElem_append_left (by simp only [Array.size_map]; exact hjlt)]
                        rw [hget]
                        simpa using hjval
                      refine ⟨?_, ?_, ?_⟩
                      · rw [hck, hcount_eq, hpU, hnU]; simp
                      · intro k hk
                        rw [hck] at hk
                        have hkeq : k = j := by omega
                        subst hkeq
                        refine ⟨by rw [hhit_eq, hpHit, hnHit]; rfl,
                          by rw [hcount_eq, hpU, hnU]; rfl,
                          hklt, ?_⟩
                        rw [hunit_eq, hpU, hnU, hlits_get]; rfl
                      · rw [hck, hhit_eq, hpHit, hnHit, hcount_eq, hpU, hnU]; simp
                  | cons v1 t1 =>
                      cases t1 with
                      | nil =>
                          have hc0 : boolClauseScanCode view.doms ps.toArray ns.toArray = 0 := by
                            rw [hcode_ns]; exact hnOne2 v1 hnU (by omega)
                          rw [hc0, hhit_eq, hpHit, hnHit, hcount_eq, hpU, hnU]; simp
                      | cons v2 t2 =>
                          have hc0 : boolClauseScanCode view.doms ps.toArray ns.toArray = 0 := by
                            rw [hcode_ns]; exact hnGe2 (by rw [hnU]; simp)
                          rw [hc0, hhit_eq, hpHit, hnHit, hcount_eq, hpU, hnU]; simp; omega
          | cons u2 tail2 =>
              have hst1_zero : boolClauseScanHalf view.doms ps.toArray true 0 0 1 = 0 :=
                hpGe2 (by rw [hpU]; simp)
              have hc0 : boolClauseScanCode view.doms ps.toArray ns.toArray = 0 := by
                rw [hcode_eq, hst1_zero]; rfl
              rw [hc0, hhit_eq, hpHit, hcount_eq, hpU]; simp; right; omega

/-- Packed payload for `boolClausePropWith` so its closure captures one single
object (minimising `lean_apply_1` refcount traffic on `.fix` wakes). -/
structure BoolClauseCtx (p : CompiledProblem DomConstraint) (T : LitTable) where
  psArr : Array Nat
  nsArr : Array Nat
  ec : EClause p T

@[noinline] def boolClauseRun {p : CompiledProblem DomConstraint} {T : LitTable}
    (ctx : BoolClauseCtx p T) (view : EngineView) : PropOut p T :=
  match boolClauseScanCode view.doms ctx.psArr ctx.nsArr with
  | 0 => .fix
  | 1 => .conflict ctx.ec
  | k + 2 =>
      if hk : k < ctx.ec.lits.size then
        .prune #[(ctx.ec.lits[k], ctx.ec)]
      else .fix

def boolClausePropWith (p : CompiledProblem DomConstraint) (T : LitTable)
    (ps ns : List Nat)
    (hmem : DomConstraint.boolClauseSlot ps ns ∈ p.constraints) : PropV2 p T :=
  let psArr := ps.toArray
  let nsArr := ns.toArray
  let lits := psArr.map (fun s => posBool s true) ++ nsArr.map (fun s => posBool s false)
  let vars := psArr ++ nsArr
  let ent := boolClauseLits_entailed p ps ns hmem
  let ec := EClause.ofLiterals p T lits.toList ent
  let ctx : BoolClauseCtx p T := ⟨psArr, nsArr, ec⟩
  { vars := vars
    events := vars.map fun s => (s, .fix)
    run := fun view => boolClauseRun ctx view }

/-- Sound `.fix` no-op kept only for the §B contract theorem names
(audited); `propsOf` uses `boolClausePropWith`. -/
def boolClauseProp (p : CompiledProblem DomConstraint) (T : LitTable)
    (ps ns : List Nat) : PropV2 p T :=
  let vars := ps.toArray ++ ns.toArray
  { vars := vars
    events := vars.map fun s => (s, .fix)
    run := fun _ => .fix }

theorem boolClausePropWith_conflict_entailed (p : CompiledProblem DomConstraint)
    (_T : LitTable) (ps ns : List Nat)
    (hmem : DomConstraint.boolClauseSlot ps ns ∈ p.constraints) (_view : EngineView) :
    Entailed p (boolClauseLits ps ns).toList :=
  boolClauseLits_entailed p ps ns hmem

theorem boolClausePropWith_prune_reason_entailed (p : CompiledProblem DomConstraint)
    (_T : LitTable) (ps ns : List Nat)
    (hmem : DomConstraint.boolClauseSlot ps ns ∈ p.constraints) (_view : EngineView) :
    Entailed p (boolClauseLits ps ns).toList :=
  boolClauseLits_entailed p ps ns hmem

theorem boolClausePropWith_conflict_lits_false (p : CompiledProblem DomConstraint)
    (_T : LitTable) (ps ns : List Nat)
    (_hmem : DomConstraint.boolClauseSlot ps ns ∈ p.constraints) (view : EngineView)
    (hhit : (boolClauseScan view (boolClauseLits ps ns)).hit = false)
    (hcount : (boolClauseScan view (boolClauseLits ps ns)).count = 0) :
    ∀ q ∈ (boolClauseLits ps ns).toList,
      (view.doms.getD q.atom.slot DomC.empty).evalLit q = some false :=
  boolClauseScan_count_zero hhit hcount

theorem boolClausePropWith_prune_lit_none (p : CompiledProblem DomConstraint)
    (_T : LitTable) (ps ns : List Nat)
    (_hmem : DomConstraint.boolClauseSlot ps ns ∈ p.constraints) (view : EngineView)
    (hhit : (boolClauseScan view (boolClauseLits ps ns)).hit = false)
    (hcount : (boolClauseScan view (boolClauseLits ps ns)).count = 1) :
    ∃ u, (boolClauseScan view (boolClauseLits ps ns)).unit = some u ∧
      u ∈ (boolClauseLits ps ns).toList ∧
      (view.doms.getD u.atom.slot DomC.empty).evalLit u = none ∧
      ∀ q ∈ (boolClauseLits ps ns).toList, q ≠ u →
        (view.doms.getD q.atom.slot DomC.empty).evalLit q = some false :=
  boolClauseScan_count_one hhit hcount

/-! ## §B contract names

The brief names these obligations after the spike-level `boolClauseProp`;
the real propagator is `boolClausePropWith`, so the same statements are
also exported under the §B names for downstream consumers. -/

theorem boolClauseProp_conflict_entailed (p : CompiledProblem DomConstraint)
    (T : LitTable) (ps ns : List Nat)
    (hmem : DomConstraint.boolClauseSlot ps ns ∈ p.constraints) (view : EngineView) :
    Entailed p (boolClauseLits ps ns).toList :=
  boolClausePropWith_conflict_entailed p T ps ns hmem view

theorem boolClauseProp_prune_reason_entailed (p : CompiledProblem DomConstraint)
    (T : LitTable) (ps ns : List Nat)
    (hmem : DomConstraint.boolClauseSlot ps ns ∈ p.constraints) (view : EngineView) :
    Entailed p (boolClauseLits ps ns).toList :=
  boolClausePropWith_prune_reason_entailed p T ps ns hmem view

theorem boolClauseProp_conflict_lits_false (p : CompiledProblem DomConstraint)
    (T : LitTable) (ps ns : List Nat)
    (hmem : DomConstraint.boolClauseSlot ps ns ∈ p.constraints) (view : EngineView)
    (hhit : (boolClauseScan view (boolClauseLits ps ns)).hit = false)
    (hcount : (boolClauseScan view (boolClauseLits ps ns)).count = 0) :
    ∀ q ∈ (boolClauseLits ps ns).toList,
      (view.doms.getD q.atom.slot DomC.empty).evalLit q = some false :=
  boolClausePropWith_conflict_lits_false p T ps ns hmem view hhit hcount

theorem boolClauseProp_prune_lit_none (p : CompiledProblem DomConstraint)
    (T : LitTable) (ps ns : List Nat)
    (hmem : DomConstraint.boolClauseSlot ps ns ∈ p.constraints) (view : EngineView)
    (hhit : (boolClauseScan view (boolClauseLits ps ns)).hit = false)
    (hcount : (boolClauseScan view (boolClauseLits ps ns)).count = 1) :
    ∃ u, (boolClauseScan view (boolClauseLits ps ns)).unit = some u ∧
      u ∈ (boolClauseLits ps ns).toList ∧
      (view.doms.getD u.atom.slot DomC.empty).evalLit u = none ∧
      ∀ q ∈ (boolClauseLits ps ns).toList, q ≠ u →
        (view.doms.getD q.atom.slot DomC.empty).evalLit q = some false :=
  boolClausePropWith_prune_lit_none p T ps ns hmem view hhit hcount

end LeanFzn.Engine
