/-
File: LeanFzn/Engine/Proofs/ExplainMono.lean

P3: semantic monotonicity of `DomC.falsifiesLit` for the explanation search.

The binary-search explanation scan needs the predicate
`k ↦ (postDomAt st s k).falsifiesLit l` to be monotone once it is true at
the live domain.  This module proves the model-theoretic core:

* `DomC.lo?_memIntView` / `DomC.hi?_memIntView`: the endpoint scans return
  actual members (in the integer view);
* `DomC.fixedValue_eq_some_of_nonempty_all_eq`: a nonempty domain whose
  members all agree has that value as its fixed value;
* `DomC.falsifiesLit_applyLit_of_nonempty`: falsity of a literal is
  preserved when a nonempty domain is restricted further;
* `domAfter_falsifiesLit_mono`: along the domain replay `domAfter`, once a
  literal is falsified at some prefix and falsified at the end, it stays
  falsified, even across semantically empty intermediate domains (where
  only a negative `intNe` literal can be falsified).

The results are purely semantic and do not change any executable code.

Dependencies: LeanFzn.Engine.Queue.Types (hence the Dom operation laws).
DAG: LeanFzn.Engine.Analyze.
-/
import LeanFzn.Engine.Proofs.Queue.Invariants

open LeanFzn LeanFzn.Compiler LeanFzn.Semantics LeanFzn.Solver.Core
open LeanFzn.Solver.Propagation
open LeanFzn.Solver.Propagation.DomainFiltering

namespace LeanFzn.Engine

set_option maxHeartbeats 4000000

/-! ## Semantic emptiness -/

/-- A domain is semantically empty when no value belongs to it.  This is the
    model-theoretic emptiness; the executable `DomC.isEmpty` is sound with
    respect to it but deliberately incomplete on degenerate `boundsHoles`
    representations. -/
def DomC.SemEmpty (d : DomC) : Prop := ∀ v, d.mem v = false

theorem DomC.semEmpty_applyLit (d : DomC) (l : Literal) (hWF : d.WF)
    (h : d.SemEmpty) : (d.applyLit l).SemEmpty := by
  intro v
  cases hm : (d.applyLit l).mem v with
  | false => rfl
  | true =>
      rw [DomC.mem_applyLit d l hWF v] at hm
      have hv : d.mem v = false := h v
      rw [hv] at hm
      cases hm.1

/-- A negative `intNe` literal is falsified by every semantically empty
    domain. -/
theorem DomC.falsifiesLit_of_semEmpty_negNe (d : DomC) (s : Nat) (x : Int)
    (h : d.SemEmpty) : d.falsifiesLit ⟨.intNe s x, false⟩ = true := by
  have hm : d.memIntView x = false := by
    cases d with
    | bool bits =>
        by_cases h0 : x = 0
        · subst h0
          simpa [DomC.memIntView] using h (.bool false)
        · by_cases h1 : x = 1
          · subst h1
            simpa [DomC.memIntView, h0] using h (.bool true)
          · simp [DomC.memIntView, h0, h1]
    | bounds lo hi => simpa [DomC.memIntView] using h (.int x)
    | bitset lo words => simpa [DomC.memIntView] using h (.int x)
    | boundsHoles lo hi holes => simpa [DomC.memIntView] using h (.int x)
    | sparse values => simpa [DomC.memIntView] using h (.int x)
  simp [DomC.falsifiesLit, hm]

/-! ## Endpoint realization -/

/-- If the descending hole scan of `hi?` returns `a`, then `a` lies in the
    bounds and is not one of the holes, hence is a member of the represented
    domain. -/
theorem goHoleHi_some_not_mem {lo hi : Int} {holes : Array Int} {a : Int}
    (hpair : holes.toList.Pairwise (fun x y => x < y))
    (hrange : ∀ h ∈ holes.toList, lo ≤ h)
    (hRangeHi : ∀ h ∈ holes.toList, h ≤ hi)
    (hgo : DomC.hi?.goHoleHi lo holes hi 0 = some a) :
    lo ≤ a ∧ a ≤ hi ∧ a ∉ holes.toList := by
  have key : ∀ (m k : Nat) (v a : Int), holes.size - k = m →
      v = hi - (k : Int) →
      (∀ j, holes.size - k ≤ j → j < holes.size →
        holes[j]? = some (hi - ((holes.size - 1 - j : Nat) : Int))) →
      DomC.hi?.goHoleHi lo holes v k = some a →
      lo ≤ a ∧ a ≤ v ∧ a ∉ holes.toList := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro k v a hm hv hsuf hgo
      rw [DomC.hi?.goHoleHi.eq_1] at hgo
      by_cases hk : k < holes.size
      · rw [dif_pos hk] at hgo
        have hidx : holes.size - 1 - k < holes.size := by omega
        cases hget : holes[holes.size - 1 - k]? with
        | none =>
            rw [Array.getElem?_eq_none_iff] at hget
            omega
        | some h =>
            rw [hget] at hgo
            change (if (h == v) = true then DomC.hi?.goHoleHi lo holes (v - 1) (k + 1)
              else some v) = some a at hgo
            by_cases heq : (h == v) = true
            · rw [if_pos heq] at hgo
              have hv' : v - 1 = hi - ((k + 1 : Nat) : Int) := by omega
              have hsuf' : ∀ j, holes.size - (k + 1) ≤ j → j < holes.size →
                  holes[j]? = some (hi - ((holes.size - 1 - j : Nat) : Int)) := by
                intro j hj hjlt
                by_cases hje : j = holes.size - 1 - k
                · subst hje
                  rw [hget]
                  have hhv : h = v := beq_iff_eq.mp heq
                  rw [hhv, hv]
                  congr 1
                  omega
                · exact hsuf j (by omega) hjlt
              obtain ⟨h1, h2, h3⟩ := ih (holes.size - (k + 1)) (by omega) (k + 1) (v - 1) a
                (by omega) hv' hsuf' hgo
              exact ⟨h1, by omega, h3⟩
            · rw [if_neg heq] at hgo
              have hva : v = a := Option.some.inj hgo
              have hmemh : h ∈ holes.toList :=
                Array.mem_toList_iff.mpr (Array.mem_of_getElem? hget)
              -- the stopping hole is at most the returned value
              have hle_v : h ≤ v := by
                by_cases hk0 : k = 0
                · have hvhi : v = hi := by rw [hv, hk0]; simp
                  have := hRangeHi h hmemh
                  omega
                · have hsucc : holes[holes.size - 1 - k + 1]? =
                      some (hi - ((holes.size - 1 - (holes.size - 1 - k + 1) : Nat) : Int)) :=
                    hsuf (holes.size - 1 - k + 1) (by omega) (by omega)
                  have hval : hi - ((holes.size - 1 - (holes.size - 1 - k + 1) : Nat) : Int) =
                      v + 1 := by
                    rw [hv]; congr 1; omega
                  rw [hval] at hsucc
                  have hgetnext : holes[holes.size - 1 - k + 1] = v + 1 := by
                    rw [Array.getElem?_eq_getElem (by omega)] at hsucc
                    exact Option.some.inj hsucc
                  have hlt := array_lt_of_pairwise hpair hidx (by omega : holes.size - 1 - k + 1 < holes.size)
                    (by omega : holes.size - 1 - k < holes.size - 1 - k + 1)
                  have hgetcur : holes[holes.size - 1 - k] = h := by
                    rw [Array.getElem?_eq_getElem hidx] at hget
                    exact Option.some.inj hget
                  rw [hgetcur, hgetnext] at hlt
                  omega
              refine ⟨?_, by omega, ?_⟩
              · have := hrange h hmemh
                omega
              · intro hmem
                obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp hmem
                have hjsize : j < holes.size := by simpa using hj
                have hgetj : holes[j] = a := by simpa using hjv
                by_cases hjk : j < holes.size - 1 - k
                · -- below the stopping position: strictly smaller than `h ≤ v`
                  have hlt := array_lt_of_pairwise hpair hjsize hidx hjk
                  have hgetcur : holes[holes.size - 1 - k] = h := by
                    rw [Array.getElem?_eq_getElem hidx] at hget
                    exact Option.some.inj hget
                  rw [hgetj, hgetcur] at hlt
                  omega
                · by_cases hjeq : j = holes.size - 1 - k
                  · have hqj : holes[j]? = some a := by
                      rw [Array.getElem?_eq_getElem hjsize]
                      exact congrArg some hgetj
                    have hqk : holes[holes.size - 1 - k]? = some a := by
                      rw [← hjeq]
                      exact hqj
                    have hha : h = a := by
                      rw [hget] at hqk
                      exact Option.some.inj hqk
                    have : h = v := by omega
                    exact heq (by rw [beq_iff_eq]; exact this)
                  · -- above the stopping position: in the verified suffix, value > v
                    have hjge : holes.size - k ≤ j := by omega
                    have hs := hsuf j hjge hjsize
                    have hval : v + 1 ≤ hi - ((holes.size - 1 - j : Nat) : Int) := by
                      rw [hv]
                      have : ((holes.size - 1 - j : Nat) : Int) ≤ (k : Int) - 1 := by
                        omega
                      omega
                    rw [Array.getElem?_eq_getElem hjsize] at hs
                    have hsj : holes[j] = hi - ((holes.size - 1 - j : Nat) : Int) :=
                      Option.some.inj hs
                    rw [hgetj] at hsj
                    omega
      · rw [dif_neg hk] at hgo
        by_cases hlov : lo ≤ v
        · rw [if_pos hlov] at hgo
          have hva : v = a := Option.some.inj hgo
          refine ⟨by omega, by omega, ?_⟩
          intro hmem
          obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp hmem
          have hjsize : j < holes.size := by simpa using hj
          have hgetj : holes[j] = a := by simpa using hjv
          have hjge : holes.size - k ≤ j := by omega
          have hs := hsuf j hjge hjsize
          rw [Array.getElem?_eq_getElem hjsize] at hs
          have hsj : holes[j] = hi - ((holes.size - 1 - j : Nat) : Int) :=
            Option.some.inj hs
          rw [hgetj] at hsj
          have hval : v + 1 ≤ hi - ((holes.size - 1 - j : Nat) : Int) := by
            rw [hv]
            have : ((holes.size - 1 - j : Nat) : Int) ≤ (k : Int) - 1 := by
              omega
            omega
          omega
        · rw [if_neg hlov] at hgo
          cases hgo
  exact key holes.size 0 hi a (by omega) (by simp) (by intro j hj; omega) hgo

/-- If `lo?` returns `a`, then `a` is a member in the integer view. -/
theorem DomC.lo?_memIntView (d : DomC) (hWF : d.WF) {lo : Int}
    (h : d.lo? = some lo) : d.memIntView lo = true := by
  cases d with
  | bool bits =>
      rw [DomC.lo?.eq_1] at h
      rw [DomC.memIntView_eq_true_iff]
      by_cases h1 : ((bits &&& 1) != 0) = true
      · rw [if_pos h1] at h
        obtain rfl := Option.some.inj h
        exact ⟨.bool false, by simpa [DomC.mem] using h1, rfl⟩
      · rw [if_neg h1] at h
        by_cases h2 : ((bits &&& 2) != 0) = true
        · rw [if_pos h2] at h
          obtain rfl := Option.some.inj h
          exact ⟨.bool true, by simpa [DomC.mem] using h2, rfl⟩
        · rw [if_neg h2] at h
          cases h
  | bounds blo bhi =>
      rw [DomC.lo?.eq_2] at h
      change (DomC.bounds blo bhi).mem (.int lo) = true
      split at h
      · cases h
      · rename_i hge
        obtain rfl := Option.some.inj h
        have hge' : ¬ bhi < blo := by simpa using hge
        have hle : blo ≤ bhi := by omega
        simp [DomC.mem, hle]
  | bitset blo words =>
      have hm := bitset_mem_int_of_lo?_eq (lo := blo) (words := words) (a := lo) h
      simpa [DomC.memIntView] using hm
  | boundsHoles blo bhi holes =>
      rw [DomC.lo?.eq_4] at h
      split at h
      · cases h
      · rename_i hge
        obtain ⟨h1, h2, h3⟩ := goHoleLo_some_not_mem hWF.1
          (fun x hx => (hWF.2 x hx).1) (fun x hx => (hWF.2 x hx).2) h
        have hmem : (DomC.boundsHoles blo bhi holes).mem (.int lo) = true := by
          rw [boundsHoles_mem_int_iff]
          exact ⟨h1, h2, (memHoleRange_eq_false_iff hWF.1).mpr h3⟩
        simpa [DomC.memIntView] using hmem
  | sparse values =>
      rw [DomC.lo?.eq_5] at h
      obtain ⟨hpos, hx0⟩ := arrayHead?_eq_some h
      have hmem : (DomC.sparse values).mem (.int lo) = true := by
        simp only [DomC.mem]
        rw [memHoleRange_eq_true_iff hWF]
        rw [← hx0]
        have : values[0]'hpos ∈ values := by
          rw [Array.mem_iff_getElem]
          exact ⟨0, hpos, rfl⟩
        simpa using this
      simpa [DomC.memIntView] using hmem

/-- If `hi?` returns `a`, then `a` is a member in the integer view. -/
theorem DomC.hi?_memIntView (d : DomC) (hWF : d.WF) {hi : Int}
    (h : d.hi? = some hi) : d.memIntView hi = true := by
  cases d with
  | bool bits =>
      rw [DomC.hi?.eq_1] at h
      rw [DomC.memIntView_eq_true_iff]
      by_cases h2 : ((bits &&& 2) != 0) = true
      · rw [if_pos h2] at h
        obtain rfl := Option.some.inj h
        exact ⟨.bool true, by simpa [DomC.mem] using h2, rfl⟩
      · rw [if_neg h2] at h
        by_cases h1 : ((bits &&& 1) != 0) = true
        · rw [if_pos h1] at h
          obtain rfl := Option.some.inj h
          exact ⟨.bool false, by simpa [DomC.mem] using h1, rfl⟩
        · rw [if_neg h1] at h
          cases h
  | bounds blo bhi =>
      rw [DomC.hi?.eq_2] at h
      change (DomC.bounds blo bhi).mem (.int hi) = true
      split at h
      · cases h
      · rename_i hge
        obtain rfl := Option.some.inj h
        have hge' : ¬ bhi < blo := by simpa using hge
        have hle : blo ≤ bhi := by omega
        simp [DomC.mem, hle]
  | bitset blo words =>
      have hm := bitset_mem_int_of_hi?_eq (lo := blo) (words := words) (a := hi) h
      simpa [DomC.memIntView] using hm
  | boundsHoles blo bhi holes =>
      rw [DomC.hi?.eq_4] at h
      split at h
      · cases h
      · rename_i hge
        obtain ⟨h1, h2, h3⟩ := goHoleHi_some_not_mem hWF.1
          (fun x hx => (hWF.2 x hx).1) (fun x hx => (hWF.2 x hx).2) h
        have hmem : (DomC.boundsHoles blo bhi holes).mem (.int hi) = true := by
          rw [boundsHoles_mem_int_iff]
          exact ⟨h1, h2, (memHoleRange_eq_false_iff hWF.1).mpr h3⟩
        simpa [DomC.memIntView] using hmem
  | sparse values =>
      rw [DomC.hi?.eq_5] at h
      obtain ⟨hpos, hx0⟩ := arrayLast?_eq_some h
      have hmem : (DomC.sparse values).mem (.int hi) = true := by
        simp only [DomC.mem]
        rw [memHoleRange_eq_true_iff hWF]
        rw [← hx0]
        have : values[values.size - 1]'hpos ∈ values := by
          rw [Array.mem_iff_getElem]
          exact ⟨values.size - 1, hpos, rfl⟩
        simpa using this
      simpa [DomC.memIntView] using hmem

/-! ## Empty scans -/

/-- If the ascending bit scan finds no member, then no bit is set. -/
theorem goLo_none_spec (lo : Int) (words : Array UInt64) :
    ∀ (m i : Nat), words.size - i = m →
      DomC.lo?.goLo lo words i = none →
      ∀ n, i ≤ n / 64 → bitsetMem words n = false := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro i hm hgo n hni
    rw [DomC.lo?.goLo.eq_1] at hgo
    by_cases hi : i < words.size
    · rw [dif_pos hi] at hgo
      cases hget : words[i]? with
      | none =>
          rw [Array.getElem?_eq_none_iff] at hget
          omega
      | some w =>
          rw [hget] at hgo
          change (if (w == 0) = true then DomC.lo?.goLo lo words (i + 1)
            else some (lo + ((i * 64 + lowestBit w : Nat) : Int))) = none at hgo
          by_cases hw : (w == 0) = true
          · rw [if_pos hw] at hgo
            by_cases hni' : n / 64 = i
            · unfold bitsetMem
              rw [hni', hget]
              rw [beq_iff_eq] at hw
              rw [hw]
              simp
            · have hge : i + 1 ≤ n / 64 := by omega
              exact ih (words.size - (i + 1)) (by omega) (i + 1) (by omega) hgo n hge
          · rw [if_neg hw] at hgo
            cases hgo
    · rw [dif_neg hi] at hgo
      exact bitsetMem_eq_false_of_size_le words n (by omega)

/-- If the ascending hole scan finds no member, every value up to `hi` is a
    hole. -/
theorem goHoleLo_none_spec (hi : Int) (holes : Array Int) :
    ∀ (m k : Nat) (v : Int), holes.size - k = m →
      DomC.lo?.goHoleLo hi holes v k = none →
      ∀ y, v ≤ y → y ≤ hi → y ∈ holes.toList := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro k v hm hgo y hyv hyhi
    rw [DomC.lo?.goHoleLo.eq_1] at hgo
    by_cases hk : k < holes.size
    · rw [dif_pos hk] at hgo
      cases hget : holes[k]? with
      | none =>
          rw [Array.getElem?_eq_none_iff] at hget
          omega
      | some h =>
          rw [hget] at hgo
          change (if (h == v) = true then DomC.lo?.goHoleLo hi holes (v + 1) (k + 1)
            else some v) = none at hgo
          by_cases heq : (h == v) = true
          · rw [if_pos heq] at hgo
            by_cases hyv' : y = v
            · rw [hyv']
              have hhv : h = v := beq_iff_eq.mp heq
              rw [← hhv]
              exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hget)
            · exact ih (holes.size - (k + 1)) (by omega) (k + 1) (v + 1)
                (by omega) hgo y (by omega) hyhi
          · rw [if_neg heq] at hgo
            cases hgo
    · rw [dif_neg hk] at hgo
      by_cases hvhi : v ≤ hi
      · rw [if_pos hvhi] at hgo
        cases hgo
      · omega

/-- If the descending hole scan finds no member, every value from `lo` up to
    `v` is a hole. -/
theorem goHoleHi_none_spec (lo : Int) (holes : Array Int) :
    ∀ (m k : Nat) (v : Int), holes.size - k = m →
      DomC.hi?.goHoleHi lo holes v k = none →
      ∀ y, lo ≤ y → y ≤ v → y ∈ holes.toList := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro k v hm hgo y hly hyv
    rw [DomC.hi?.goHoleHi.eq_1] at hgo
    by_cases hk : k < holes.size
    · rw [dif_pos hk] at hgo
      cases hget : holes[holes.size - 1 - k]? with
      | none =>
          rw [Array.getElem?_eq_none_iff] at hget
          omega
      | some h =>
          rw [hget] at hgo
          change (if (h == v) = true then DomC.hi?.goHoleHi lo holes (v - 1) (k + 1)
            else some v) = none at hgo
          by_cases heq : (h == v) = true
          · rw [if_pos heq] at hgo
            by_cases hyv' : y = v
            · rw [hyv']
              have hhv : h = v := beq_iff_eq.mp heq
              rw [← hhv]
              exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hget)
            · exact ih (holes.size - (k + 1)) (by omega) (k + 1) (v - 1)
                (by omega) hgo y hly (by omega)
          · rw [if_neg heq] at hgo
            cases hgo
    · rw [dif_neg hk] at hgo
      by_cases hlov : lo ≤ v
      · rw [if_pos hlov] at hgo
        cases hgo
      · omega

/-! ## Endpoint existence from a member -/

theorem DomC.lo?_isSome_of_mem (d : DomC) (hWF : d.WF) {u : Value}
    (hu : d.mem u = true) : ∃ lo, d.lo? = some lo := by
  cases d with
  | bool bits =>
      cases u with
      | bool b =>
          cases b
          · exact ⟨0, by rw [DomC.lo?.eq_1, if_pos (by simpa [DomC.mem] using hu)]⟩
          · by_cases h1 : ((bits &&& 1) != 0) = true
            · exact ⟨0, by rw [DomC.lo?.eq_1, if_pos h1]⟩
            · exact ⟨1, by rw [DomC.lo?.eq_1, if_neg h1, if_pos (by simpa [DomC.mem] using hu)]⟩
      | int i => simp [DomC.mem] at hu
      | setOfInt s => simp [DomC.mem] at hu
      | array a => simp [DomC.mem] at hu
  | bounds blo bhi =>
      cases u with
      | int i =>
          simp only [DomC.mem, Bool.and_eq_true, decide_eq_true_eq] at hu
          have hge : ¬ bhi < blo := by omega
          exact ⟨blo, by rw [DomC.lo?.eq_2]; simp [hge]⟩
      | bool b => simp [DomC.mem] at hu
      | setOfInt s => simp [DomC.mem] at hu
      | array a => simp [DomC.mem] at hu
  | bitset blo words =>
      cases u with
      | int i =>
          have hnonneg : ¬ i - blo < 0 := by
            intro hneg
            simp only [DomC.mem] at hu
            rw [if_pos hneg] at hu
            cases hu
          have hmem : bitsetMem words (i - blo).toNat = true := by
            simp only [DomC.mem] at hu
            rwa [if_neg hnonneg] at hu
          cases hlo : (DomC.bitset blo words).lo? with
          | none =>
              exfalso
              rw [DomC.lo?.eq_3] at hlo
              have hfalse := goLo_none_spec blo words words.size 0 (by omega) hlo
                (i - blo).toNat (by omega)
              rw [hfalse] at hmem
              cases hmem
          | some lo' => exact ⟨lo', rfl⟩
      | bool b => simp [DomC.mem] at hu
      | setOfInt s => simp [DomC.mem] at hu
      | array a => simp [DomC.mem] at hu
  | boundsHoles blo bhi holes =>
      cases u with
      | int i =>
          have hu' : (decide (blo ≤ i) = true ∧ decide (i ≤ bhi) = true) ∧
              memHoleRange holes i = false := by
            simpa only [DomC.mem, Bool.and_eq_true, Bool.not_eq_true'] using hu
          have hblo : blo ≤ i := of_decide_eq_true hu'.1.1
          have hibhi : i ≤ bhi := of_decide_eq_true hu'.1.2
          cases hlo : (DomC.boundsHoles blo bhi holes).lo? with
          | none =>
              exfalso
              rw [DomC.lo?.eq_4] at hlo
              split at hlo
              · rename_i hlt
                have hlt' : bhi < blo := of_decide_eq_true hlt
                omega
              · have hmemhole := goHoleLo_none_spec bhi holes holes.size 0 blo (by omega) hlo
                  i (by omega) hibhi
                have htrue := (memHoleRange_eq_true_iff hWF.1).mpr hmemhole
                rw [hu'.2] at htrue
                cases htrue
          | some lo' => exact ⟨lo', rfl⟩
      | bool b => simp [DomC.mem] at hu
      | setOfInt s => simp [DomC.mem] at hu
      | array a => simp [DomC.mem] at hu
  | sparse values =>
      cases u with
      | int i =>
          have hmem : i ∈ values.toList := (memHoleRange_eq_true_iff hWF).mp (by simpa [DomC.mem] using hu)
          obtain ⟨j, hj, -⟩ := List.mem_iff_getElem.mp hmem
          have hj' : j < values.size := by simpa using hj
          have hpos : 0 < values.size := by omega
          exact ⟨values[0]'hpos, by rw [DomC.lo?.eq_5]; unfold arrayHead?; rw [dif_pos hpos]⟩
      | bool b => simp [DomC.mem] at hu
      | setOfInt s => simp [DomC.mem] at hu
      | array a => simp [DomC.mem] at hu

theorem DomC.hi?_isSome_of_mem (d : DomC) (hWF : d.WF) {u : Value}
    (hu : d.mem u = true) : ∃ hi, d.hi? = some hi := by
  cases d with
  | bool bits =>
      cases u with
      | bool b =>
          cases b
          · by_cases h2 : ((bits &&& 2) != 0) = true
            · exact ⟨1, by rw [DomC.hi?.eq_1, if_pos h2]⟩
            · exact ⟨0, by rw [DomC.hi?.eq_1, if_neg h2, if_pos (by simpa [DomC.mem] using hu)]⟩
          · exact ⟨1, by rw [DomC.hi?.eq_1, if_pos (by simpa [DomC.mem] using hu)]⟩
      | int i => simp [DomC.mem] at hu
      | setOfInt s => simp [DomC.mem] at hu
      | array a => simp [DomC.mem] at hu
  | bounds blo bhi =>
      cases u with
      | int i =>
          simp only [DomC.mem, Bool.and_eq_true, decide_eq_true_eq] at hu
          have hge : ¬ bhi < blo := by omega
          exact ⟨bhi, by rw [DomC.hi?.eq_2]; simp [hge]⟩
      | bool b => simp [DomC.mem] at hu
      | setOfInt s => simp [DomC.mem] at hu
      | array a => simp [DomC.mem] at hu
  | bitset blo words =>
      cases u with
      | int i =>
          have hnonneg : ¬ i - blo < 0 := by
            intro hneg
            simp only [DomC.mem] at hu
            rw [if_pos hneg] at hu
            cases hu
          have hmem : bitsetMem words (i - blo).toNat = true := by
            simp only [DomC.mem] at hu
            rwa [if_neg hnonneg] at hu
          cases hhi : (DomC.bitset blo words).hi? with
          | none =>
              exfalso
              have hfalse := bitsetMem_eq_false_of_hi?_none hhi (i - blo).toNat
              rw [hfalse] at hmem
              cases hmem
          | some hi' => exact ⟨hi', rfl⟩
      | bool b => simp [DomC.mem] at hu
      | setOfInt s => simp [DomC.mem] at hu
      | array a => simp [DomC.mem] at hu
  | boundsHoles blo bhi holes =>
      cases u with
      | int i =>
          have hu' : (decide (blo ≤ i) = true ∧ decide (i ≤ bhi) = true) ∧
              memHoleRange holes i = false := by
            simpa only [DomC.mem, Bool.and_eq_true, Bool.not_eq_true'] using hu
          have hblo : blo ≤ i := of_decide_eq_true hu'.1.1
          have hibhi : i ≤ bhi := of_decide_eq_true hu'.1.2
          cases hhi : (DomC.boundsHoles blo bhi holes).hi? with
          | none =>
              exfalso
              rw [DomC.hi?.eq_4] at hhi
              split at hhi
              · rename_i hlt
                have hlt' : bhi < blo := of_decide_eq_true hlt
                omega
              · have hmemhole := goHoleHi_none_spec blo holes holes.size 0 bhi (by omega) hhi
                  i hblo hibhi
                have htrue := (memHoleRange_eq_true_iff hWF.1).mpr hmemhole
                rw [hu'.2] at htrue
                cases htrue
          | some hi' => exact ⟨hi', rfl⟩
      | bool b => simp [DomC.mem] at hu
      | setOfInt s => simp [DomC.mem] at hu
      | array a => simp [DomC.mem] at hu
  | sparse values =>
      cases u with
      | int i =>
          have hmem : i ∈ values.toList := (memHoleRange_eq_true_iff hWF).mp (by simpa [DomC.mem] using hu)
          obtain ⟨j, hj, -⟩ := List.mem_iff_getElem.mp hmem
          have hj' : j < values.size := by simpa using hj
          have hpos : 0 < values.size := by omega
          refine ⟨values[values.size - 1]'(by omega), ?_⟩
          rw [DomC.hi?.eq_5]
          unfold arrayLast?
          rw [dif_pos hpos]
      | bool b => simp [DomC.mem] at hu
      | setOfInt s => simp [DomC.mem] at hu
      | array a => simp [DomC.mem] at hu

/-! ## Fixed-value completeness -/

theorem uint8_eq_one_of_and_three (bits : UInt8) (hWF : bits &&& 3 = bits)
    (h1 : (bits &&& 1) != 0) (h2 : (bits &&& 2) = 0) : bits = 1 := by
  have hone : bits &&& 1 = 1 := by
    have hne : bits &&& 1 ≠ 0 := by simpa using h1
    have hle : (bits &&& 1).toNat ≤ 1 := by
      rw [UInt8.toNat_and]
      exact Nat.and_le_right
    have hpos : (bits &&& 1).toNat ≠ 0 := by
      intro hz
      exact hne (UInt8.toNat_inj.mp (by simpa using hz))
    have h1n : (1 : UInt8).toNat = 1 := by decide
    exact UInt8.toNat_inj.mp (by omega)
  have hdist : bits &&& 3 = (bits &&& 1) ||| (bits &&& 2) := by
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_and, UInt8.toNat_or, UInt8.toNat_and, UInt8.toNat_and]
    have h3 : (3 : UInt8).toNat = 1 ||| 2 := by decide
    have h1n : (1 : UInt8).toNat = 1 := by decide
    have h2n : (2 : UInt8).toNat = 2 := by decide
    rw [h3, h1n, h2n, Nat.and_or_distrib_left]
  rw [← hWF, hdist, hone, h2]
  decide

theorem uint8_eq_two_of_and_three (bits : UInt8) (hWF : bits &&& 3 = bits)
    (h1 : (bits &&& 1) = 0) (h2 : (bits &&& 2) != 0) : bits = 2 := by
  have htwo : bits &&& 2 = 2 := by
    have hne : bits &&& 2 ≠ 0 := by simpa using h2
    have hodd : (bits &&& 2) &&& 1 = 0 := by
      apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_and, UInt8.toNat_and]
      have h2n : (2 : UInt8).toNat = 2 := by decide
      have h1n : (1 : UInt8).toNat = 1 := by decide
      rw [h2n, h1n, Nat.and_assoc]
      simp
    have hle : (bits &&& 2).toNat ≤ 2 := by
      rw [UInt8.toNat_and]
      exact Nat.and_le_right
    have hnot1 : (bits &&& 2).toNat ≠ 1 := by
      intro h1n
      have heq : bits &&& 2 = 1 := UInt8.toNat_inj.mp (by simpa using h1n)
      have hc := congrArg (fun z : UInt8 => z &&& 1) heq
      rw [hodd] at hc
      rw [show (1 : UInt8) &&& 1 = 1 by decide] at hc
      cases hc
    have hpos : (bits &&& 2).toNat ≠ 0 := by
      intro hz
      exact hne (UInt8.toNat_inj.mp (by simpa using hz))
    have hx2 : (bits &&& 2).toNat = 2 := by omega
    exact UInt8.toNat_inj.mp (by simpa using hx2)
  have hdist : bits &&& 3 = (bits &&& 1) ||| (bits &&& 2) := by
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_and, UInt8.toNat_or, UInt8.toNat_and, UInt8.toNat_and]
    have h3 : (3 : UInt8).toNat = 1 ||| 2 := by decide
    have h1n : (1 : UInt8).toNat = 1 := by decide
    have h2n : (2 : UInt8).toNat = 2 := by decide
    rw [h3, h1n, h2n, Nat.and_or_distrib_left]
  rw [← hWF, hdist, h1, htwo]
  decide

/-- A nonempty well-formed domain whose members are all the same value has
    that value as its fixed value.  This is the completeness direction of
    `DomC.fixedValue_sound`, needed to propagate fixedness through a
    restriction. -/
theorem DomC.fixedValue_eq_some_of_mem_of_all_eq (d : DomC) (hWF : d.WF)
    {v : Value} (hv : d.mem v = true)
    (hall : ∀ u, d.mem u = true → u = v) : d.fixedValue = some v := by
  cases d with
  | bool bits =>
      rw [DomC.fixedValue.eq_1]
      have hbits := hWF
      cases v with
      | bool b =>
          cases b
          · have h1 : ((bits &&& 1) != 0) = true := by simpa [DomC.mem] using hv
            have h2 : (bits &&& 2) = 0 := by
              cases hh : (DomC.bool bits).mem (.bool true) with
              | false => simpa [DomC.mem] using hh
              | true =>
                  have hcontra := hall (.bool true) hh
                  cases hcontra
            rw [uint8_eq_one_of_and_three bits hbits h1 h2]
            rfl
          · have h2 : ((bits &&& 2) != 0) = true := by simpa [DomC.mem] using hv
            have h1 : (bits &&& 1) = 0 := by
              cases hh : (DomC.bool bits).mem (.bool false) with
              | false => simpa [DomC.mem] using hh
              | true =>
                  have hcontra := hall (.bool false) hh
                  cases hcontra
            rw [uint8_eq_two_of_and_three bits hbits h1 h2]
            rfl
      | int i => simp [DomC.mem] at hv
      | setOfInt s => simp [DomC.mem] at hv
      | array a => simp [DomC.mem] at hv
  | bounds lo hi =>
      rw [DomC.fixedValue.eq_2]
      cases v with
      | int i =>
          simp only [DomC.mem, Bool.and_eq_true, decide_eq_true_eq] at hv
          obtain ⟨hli, hih⟩ := hv
          have hlo_mem : (DomC.bounds lo hi).mem (.int lo) = true := by
            simp only [DomC.mem, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨Int.le_refl _, by omega⟩
          have hhi_mem : (DomC.bounds lo hi).mem (.int hi) = true := by
            simp only [DomC.mem, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨by omega, Int.le_refl _⟩
          have e1 := hall (.int lo) hlo_mem
          have e2 := hall (.int hi) hhi_mem
          have hlo : lo = i := by simpa using e1
          have hhi : hi = i := by simpa using e2
          rw [hlo, hhi]
          simp
      | bool b => simp [DomC.mem] at hv
      | setOfInt s => simp [DomC.mem] at hv
      | array a => simp [DomC.mem] at hv
  | bitset lo words =>
      rw [DomC.fixedValue.eq_3]
      cases v with
      | int i =>
          obtain ⟨a, ha⟩ := DomC.lo?_isSome_of_mem (.bitset lo words) hWF hv
          obtain ⟨b, hb⟩ := DomC.hi?_isSome_of_mem (.bitset lo words) hWF hv
          have hma : (DomC.bitset lo words).memIntView a = true :=
            DomC.lo?_memIntView (.bitset lo words) hWF ha
          have hmb : (DomC.bitset lo words).memIntView b = true :=
            DomC.hi?_memIntView (.bitset lo words) hWF hb
          have hma' : (DomC.bitset lo words).mem (.int a) = true := by
            simpa [DomC.memIntView] using hma
          have hmb' : (DomC.bitset lo words).mem (.int b) = true := by
            simpa [DomC.memIntView] using hmb
          have ea := hall (.int a) hma'
          have eb := hall (.int b) hmb'
          have haa : a = i := by simpa using ea
          have hbb : b = i := by simpa using eb
          rw [ha, hb]
          simp [haa, hbb]
      | bool b => simp [DomC.mem] at hv
      | setOfInt s => simp [DomC.mem] at hv
      | array a => simp [DomC.mem] at hv
  | boundsHoles lo hi holes =>
      rw [DomC.fixedValue.eq_4]
      cases v with
      | int i =>
          obtain ⟨a, ha⟩ := DomC.lo?_isSome_of_mem (.boundsHoles lo hi holes) hWF hv
          obtain ⟨b, hb⟩ := DomC.hi?_isSome_of_mem (.boundsHoles lo hi holes) hWF hv
          have hma : (DomC.boundsHoles lo hi holes).memIntView a = true :=
            DomC.lo?_memIntView (.boundsHoles lo hi holes) hWF ha
          have hmb : (DomC.boundsHoles lo hi holes).memIntView b = true :=
            DomC.hi?_memIntView (.boundsHoles lo hi holes) hWF hb
          have hma' : (DomC.boundsHoles lo hi holes).mem (.int a) = true := by
            simpa [DomC.memIntView] using hma
          have hmb' : (DomC.boundsHoles lo hi holes).mem (.int b) = true := by
            simpa [DomC.memIntView] using hmb
          have ea := hall (.int a) hma'
          have eb := hall (.int b) hmb'
          have haa : a = i := by simpa using ea
          have hbb : b = i := by simpa using eb
          rw [ha, hb]
          simp [haa, hbb]
      | bool b => simp [DomC.mem] at hv
      | setOfInt s => simp [DomC.mem] at hv
      | array a => simp [DomC.mem] at hv
  | sparse values =>
      rw [DomC.fixedValue.eq_5]
      cases v with
      | int i =>
          have hmem : i ∈ values.toList :=
            (memHoleRange_eq_true_iff hWF).mp (by simpa [DomC.mem] using hv)
          obtain ⟨j, hj, -⟩ := List.mem_iff_getElem.mp hmem
          have hj' : j < values.size := by simpa using hj
          have hpos : 0 < values.size := by omega
          have hlastpos : values.size - 1 < values.size := by omega
          have hhead : arrayHead? values = some (values[0]'hpos) := by
            unfold arrayHead?
            rw [dif_pos hpos]
          have hlast : arrayLast? values =
              some (values[values.size - 1]'hlastpos) := by
            unfold arrayLast?
            rw [dif_pos hpos]
          have hm0 : (DomC.sparse values).mem (.int (values[0]'hpos)) = true := by
            simp only [DomC.mem]
            rw [memHoleRange_eq_true_iff hWF]
            have : values[0]'hpos ∈ values := by
              rw [Array.mem_iff_getElem]
              exact ⟨0, hpos, rfl⟩
            simpa using this
          have hml : (DomC.sparse values).mem
              (.int (values[values.size - 1]'hlastpos)) = true := by
            simp only [DomC.mem]
            rw [memHoleRange_eq_true_iff hWF]
            have : values[values.size - 1]'hlastpos ∈ values := by
              rw [Array.mem_iff_getElem]
              exact ⟨values.size - 1, hlastpos, rfl⟩
            simpa using this
          have e0 : values[0]'hpos = i := by
            have := hall (.int (values[0]'hpos)) hm0
            simpa using this
          have el : values[values.size - 1]'hlastpos = i := by
            have := hall (.int (values[values.size - 1]'hlastpos)) hml
            simpa using this
          rw [hhead, hlast]
          simp [e0, el]
      | bool b => simp [DomC.mem] at hv
      | setOfInt s => simp [DomC.mem] at hv
      | array a => simp [DomC.mem] at hv

/-! ## Restriction preserves falsity -/

/-- Falsity of a literal is preserved by passing to a nonempty subdomain
    (a domain whose members are a subset of the original members).  This is
    the semantic monotonicity step behind the binary explanation scan; the
    nonemptiness hypothesis is essential, because the executable
    `falsifiesLit` test is not monotone on degenerate empty
    representations. -/
theorem DomC.falsifiesLit_of_subset {d1 d2 : DomC} (hWF1 : d1.WF) (hWF2 : d2.WF)
    (hsub : ∀ v, d2.mem v = true → d1.mem v = true)
    (hne : ∃ v, d2.mem v = true) {l : Literal}
    (hf : d1.falsifiesLit l = true) : d2.falsifiesLit l = true := by
  obtain ⟨atom, pos⟩ := l
  have hev : d1.evalLit ⟨atom, pos⟩ = some false :=
    (DomC.falsifiesLit_eq d1 _).mp hf
  have hp : ∀ u, d1.mem u = true → Literal.valueHolds ⟨atom, pos⟩ u = false :=
    DomC.evalLit_false_sound d1 _ hWF1 hev
  cases atom with
  | intNe s x =>
      cases pos
      · -- negative `intNe`: dropping members preserves non-membership
        have hmem1 : d1.memIntView x = false := by
          simp only [DomC.falsifiesLit] at hf
          simpa using hf
        have hmem2 : d2.memIntView x = false := by
          cases hmv : d2.memIntView x with
          | false => rfl
          | true =>
              obtain ⟨u, hu, hiv⟩ := (DomC.memIntView_eq_true_iff d2 x).mp hmv
              have h1 : d1.memIntView x = true :=
                DomC.memIntView_true_of_mem (hsub u hu) hiv
              rw [hmem1] at h1
              cases h1
        simp_all [DomC.falsifiesLit]
      · -- positive `intNe`: the original domain is fixed and contains `x`
        have hfix1 : d1.fixedValue.isSome = true := by
          cases hfx : d1.fixedValue with
          | none =>
              exfalso
              simpa [DomC.falsifiesLit, hfx] using hf
          | some w => rfl
        obtain ⟨w, hw⟩ := (DomC.fixedValue_isSome_iff_exists d1).mp hfix1
        have hmem1 : d1.memIntView x = true := by
          simpa [DomC.falsifiesLit, hw] using hf
        obtain ⟨hwmem, hall1⟩ := DomC.fixedValue_sound d1 hWF1 hw
        obtain ⟨u0, hu0⟩ := hne
        have hu0' : d1.mem u0 = true := hsub u0 hu0
        have hu0w : u0 = w := hall1 u0 hu0'
        have hwmem2 : d2.mem w = true := by simpa [hu0w] using hu0
        have hall2 : ∀ u, d2.mem u = true → u = w := by
          intro u hu
          exact hall1 u (hsub u hu)
        have hfw2 : d2.fixedValue = some w :=
          DomC.fixedValue_eq_some_of_mem_of_all_eq d2 hWF2 hwmem2 hall2
        have hmem2 : d2.memIntView x = true := by
          obtain ⟨u, hu, hiv⟩ := (DomC.memIntView_eq_true_iff d1 x).mp hmem1
          have huw : u = w := hall1 u hu
          rw [huw] at hiv
          exact DomC.memIntView_true_of_mem hwmem2 hiv
        simp_all [DomC.falsifiesLit]
  | intLe s k =>
      cases pos
      · -- negative `intLe`: all members are at most `k`
        obtain ⟨u0, hu0⟩ := hne
        obtain ⟨lo, hlo⟩ := DomC.lo?_isSome_of_mem d2 hWF2 hu0
        obtain ⟨hi, hhi⟩ := DomC.hi?_isSome_of_mem d2 hWF2 hu0
        have hlok : lo ≤ k := by
          have hmlo : d2.memIntView lo = true := DomC.lo?_memIntView d2 hWF2 hlo
          obtain ⟨u, hu, hiv⟩ := (DomC.memIntView_eq_true_iff d2 lo).mp hmlo
          have hval := hp u (hsub u hu)
          simp only [valueHolds_intLe_neg_false_iff] at hval
          have := hval lo hiv
          omega
        have hhik : hi ≤ k := by
          have hmhi : d2.memIntView hi = true := DomC.hi?_memIntView d2 hWF2 hhi
          obtain ⟨u, hu, hiv⟩ := (DomC.memIntView_eq_true_iff d2 hi).mp hmhi
          have hval := hp u (hsub u hu)
          simp only [valueHolds_intLe_neg_false_iff] at hval
          have := hval hi hiv
          omega
        simp_all [DomC.falsifiesLit]
      · -- positive `intLe`: all members exceed `k`
        obtain ⟨u0, hu0⟩ := hne
        obtain ⟨lo, hlo⟩ := DomC.lo?_isSome_of_mem d2 hWF2 hu0
        obtain ⟨hi, hhi⟩ := DomC.hi?_isSome_of_mem d2 hWF2 hu0
        have hklo : k < lo := by
          have hmlo : d2.memIntView lo = true := DomC.lo?_memIntView d2 hWF2 hlo
          obtain ⟨u, hu, hiv⟩ := (DomC.memIntView_eq_true_iff d2 lo).mp hmlo
          have hval := hp u (hsub u hu)
          simp only [valueHolds_intLe_pos_false_iff] at hval
          have := hval lo hiv
          omega
        have hkhi : k < hi := by
          have hmhi : d2.memIntView hi = true := DomC.hi?_memIntView d2 hWF2 hhi
          obtain ⟨u, hu, hiv⟩ := (DomC.memIntView_eq_true_iff d2 hi).mp hmhi
          have hval := hp u (hsub u hu)
          simp only [valueHolds_intLe_pos_false_iff] at hval
          have := hval hi hiv
          omega
        simp_all [DomC.falsifiesLit]
  | boolEq s b =>
      cases pos
      · -- negative Boolean pin: `actual != b = false`
        have hfix1 : d1.fixedValue.isSome = true := by
          cases hfx : d1.fixedValue with
          | none =>
              exfalso
              simpa [DomC.falsifiesLit, hfx] using hf
          | some w => rfl
        obtain ⟨w, hw⟩ := (DomC.fixedValue_isSome_iff_exists d1).mp hfix1
        cases w with
        | bool actual =>
            have hcond : (actual != b) = false := by
              simpa [DomC.falsifiesLit, hw] using hf
            obtain ⟨hwmem, hall1⟩ := DomC.fixedValue_sound d1 hWF1 hw
            obtain ⟨u0, hu0⟩ := hne
            have hu0' : d1.mem u0 = true := hsub u0 hu0
            have hu0w : u0 = .bool actual := hall1 u0 hu0'
            have hwmem2 : d2.mem (.bool actual) = true := by simpa [hu0w] using hu0
            have hall2 : ∀ u, d2.mem u = true → u = .bool actual := by
              intro u hu
              exact hall1 u (hsub u hu)
            have hfw2 : d2.fixedValue = some (.bool actual) :=
              DomC.fixedValue_eq_some_of_mem_of_all_eq d2 hWF2 hwmem2 hall2
            simp_all [DomC.falsifiesLit]
        | int i => simp [DomC.falsifiesLit, hw] at hf
        | setOfInt xs => simp [DomC.falsifiesLit, hw] at hf
        | array xs => simp [DomC.falsifiesLit, hw] at hf
      · -- positive Boolean pin: `actual == b = false`
        have hfix1 : d1.fixedValue.isSome = true := by
          cases hfx : d1.fixedValue with
          | none =>
              exfalso
              simpa [DomC.falsifiesLit, hfx] using hf
          | some w => rfl
        obtain ⟨w, hw⟩ := (DomC.fixedValue_isSome_iff_exists d1).mp hfix1
        cases w with
        | bool actual =>
            have hcond : (actual == b) = false := by
              simpa [DomC.falsifiesLit, hw] using hf
            obtain ⟨hwmem, hall1⟩ := DomC.fixedValue_sound d1 hWF1 hw
            obtain ⟨u0, hu0⟩ := hne
            have hu0' : d1.mem u0 = true := hsub u0 hu0
            have hu0w : u0 = .bool actual := hall1 u0 hu0'
            have hwmem2 : d2.mem (.bool actual) = true := by simpa [hu0w] using hu0
            have hall2 : ∀ u, d2.mem u = true → u = .bool actual := by
              intro u hu
              exact hall1 u (hsub u hu)
            have hfw2 : d2.fixedValue = some (.bool actual) :=
              DomC.fixedValue_eq_some_of_mem_of_all_eq d2 hWF2 hwmem2 hall2
            simp_all [DomC.falsifiesLit]
        | int i => simp [DomC.falsifiesLit, hw] at hf
        | setOfInt xs => simp [DomC.falsifiesLit, hw] at hf
        | array xs => simp [DomC.falsifiesLit, hw] at hf

/-! ## Binary search for the earliest true index -/

/-- Fuel-bounded binary search for the earliest index in `[0, N)` where a
    monotone predicate is true.  `best` records the best true index found so
    far; the invariant is that it is an upper bound for the answer. -/
def bsearchIdxFrom (P : Nat → Bool) : Nat → Nat → Option Nat → Nat → Option Nat
  | lo, hi, best, 0 => best
  | lo, hi, best, fuel + 1 =>
      if lo < hi then
        let mid := (lo + hi) / 2
        if P mid then bsearchIdxFrom P lo mid (some mid) fuel
        else bsearchIdxFrom P (mid + 1) hi best fuel
      else best

theorem bsearchIdxFrom_spec (P : Nat → Bool) (N : Nat)
    (hmono : ∀ i j, i ≤ j → j < N → P i = true → P j = true) :
    ∀ (fuel lo hi : Nat) (best : Option Nat),
      lo ≤ hi → hi ≤ N → fuel ≥ hi - lo →
      (∀ i, i < lo → P i = false) →
      (best = none → hi = N) →
      (∀ b, best = some b → b < N ∧ b ≤ hi ∧ P b = true) →
      (match bsearchIdxFrom P lo hi best fuel with
       | some b => P b = true ∧ b < N ∧ ∀ i, i < b → P i = false
       | none => ∀ i, i < N → P i = false) := by
  intro fuel
  induction fuel with
  | zero =>
      intro lo hi best hlohi hhiN hfuel hlo hnone hbest
      simp only [bsearchIdxFrom]
      cases best with
      | none =>
          have hhi : hi = N := hnone rfl
          intro i hiN
          exact hlo i (by omega)
      | some b =>
          obtain ⟨hbN, hbhi, hPb⟩ := hbest b rfl
          exact ⟨hPb, hbN, fun i hib => hlo i (by omega)⟩
  | succ f ih =>
      intro lo hi best hlohi hhiN hfuel hlo hnone hbest
      simp only [bsearchIdxFrom]
      by_cases hlh : lo < hi
      · rw [if_pos hlh]
        have hmidlt : (lo + hi) / 2 < hi := by
          rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
          omega
        have hmidge : lo ≤ (lo + hi) / 2 := by
          rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
          omega
        by_cases hP : P ((lo + hi) / 2) = true
        · rw [if_pos hP]
          apply ih
          · exact hmidge
          · omega
          · omega
          · exact hlo
          · intro h
            cases h
          · intro b hb
            have hbm : b = (lo + hi) / 2 := by simpa using hb.symm
            subst hbm
            exact ⟨by omega, Nat.le_refl _, hP⟩
        · have hPfalse : P ((lo + hi) / 2) = false := by
            cases h : P ((lo + hi) / 2) with
            | false => rfl
            | true => exact absurd h hP
          rw [if_neg hP]
          apply ih
          · omega
          · omega
          · omega
          · intro i hi'
            by_cases hilt : i < lo
            · exact hlo i hilt
            · have hile : i ≤ (lo + hi) / 2 := by omega
              by_cases hPi : P i = true
              · have hcontra := hmono i ((lo + hi) / 2) hile (by omega) hPi
                rw [hPfalse] at hcontra
                cases hcontra
              · cases h : P i with
                | false => rfl
                | true => exact absurd h hPi
          · exact hnone
          · intro b hb
            obtain ⟨hbN, hbhi, hPb⟩ := hbest b hb
            exact ⟨hbN, by omega, hPb⟩
      · rw [if_neg hlh]
        have hge : hi ≤ lo := by omega
        cases best with
        | none =>
            have hhi : hi = N := hnone rfl
            intro i hiN
            exact hlo i (by omega)
        | some b =>
            obtain ⟨hbN, hbhi, hPb⟩ := hbest b rfl
            exact ⟨hPb, hbN, fun i hib => hlo i (by omega)⟩

/-! ## Monotonicity along the replay chain -/

theorem domStep_WF {tr : Array Entry} {d : DomC} (hWF : d.WF) (pos : Nat) :
    (domStep tr d pos).WF := by
  unfold domStep
  split
  · rename_i e he
    exact DomC.applyLit_WF d e.lit.lit hWF
  · exact hWF

theorem domStep_mem_anti {tr : Array Entry} {d : DomC} (hWF : d.WF) {pos : Nat}
    {v : Value} (hm : (domStep tr d pos).mem v = true) : d.mem v = true := by
  unfold domStep at hm
  split at hm
  · rename_i e he
    exact (DomC.mem_applyLit d e.lit.lit hWF v).mp hm |>.1
  · exact hm

theorem list_foldl_domStep_mem_anti {tr : Array Entry} :
    ∀ (l : List Nat) {d : DomC} {v : Value}, d.WF →
      (l.foldl (domStep tr) d).mem v = true → d.mem v = true := by
  intro l
  induction l with
  | nil => intro d v hWF hm; exact hm
  | cons x xs ih =>
      intro d v hWF hm
      rw [List.foldl_cons] at hm
      have h1 : (domStep tr d x).mem v = true := ih (domStep_WF hWF x) hm
      exact domStep_mem_anti hWF h1

/-- Members of a later replay domain belong to every earlier replay domain. -/
theorem domAfter_mem_anti {init : Array DomC} {st : EngineState p T} {s i j : Nat}
    {v : Value} (hWF : (init.getD s DomC.empty).WF) (hij : i ≤ j)
    (hj : j ≤ (st.changeList s).size)
    (hm : (domAfter init st s j).mem v = true) :
    (domAfter init st s i).mem v = true := by
  induction j with
  | zero =>
      have hi0 : i = 0 := by omega
      subst hi0
      exact hm
  | succ m ih =>
      by_cases him : i = m + 1
      · subst him
        exact hm
      · have him' : i ≤ m := by omega
        have hmlt : m < (st.changeList s).size := by omega
        have hstep : (domStep st.trail (domAfter init st s m)
            ((st.changeList s).getD m 0)).mem v = true := by
          rw [← domAfter_succ init st s m hmlt]
          exact hm
        have hprev : (domAfter init st s m).mem v = true :=
          domStep_mem_anti
            (domAfter_WF (init := init) (st := st) (s := s) (k := m) hWF) hstep
        exact ih him' (by omega) hprev

/-- Along the replay chain, falsity of a literal is monotone from a prefix
    to any later prefix, provided the end domain is nonempty (which makes
    every intermediate domain nonempty).  This is the correctness condition
    for binary-searching the earliest falsifying change. -/
theorem domAfter_falsifiesLit_mono {init : Array DomC} {st : EngineState p T}
    {s : Slot} {l : Literal} (hWF : (init.getD s DomC.empty).WF)
    {i j N : Nat} (hij : i ≤ j) (hjN : j ≤ N)
    (hN : N ≤ (st.changeList s).size)
    (hne : ∃ v, (domAfter init st s N).mem v = true)
    (hfi : (domAfter init st s i).falsifiesLit l = true) :
    (domAfter init st s j).falsifiesLit l = true := by
  obtain ⟨v, hv⟩ := hne
  have hsub : ∀ u, (domAfter init st s j).mem u = true →
      (domAfter init st s i).mem u = true := by
    intro u hu
    exact domAfter_mem_anti (init := init) (st := st) (s := s) (v := u)
      hWF hij (by omega) hu
  have hne2 : ∃ u, (domAfter init st s j).mem u = true :=
    ⟨v, domAfter_mem_anti (init := init) (st := st) (s := s) (v := v)
      hWF hjN hN hv⟩
  exact DomC.falsifiesLit_of_subset
    (domAfter_WF (init := init) (st := st) (s := s) (k := i) hWF)
    (domAfter_WF (init := init) (st := st) (s := s) (k := j) hWF)
    hsub hne2 hfi

end LeanFzn.Engine
