/-
File: LeanFzn/Engine/Props/Linear.lean

Dedicated bounded linear inequality (`int_lin_le`) propagator.  It mirrors
the bounds propagation of `propLinLe`: each term is bounded by the other
terms' minimum contribution.  Explanations are the propagated bound plus
the current bound-negation literals of the other variables, which linear
arithmetic entails.
-/
import LeanFzn.Engine.Prop

open LeanFzn LeanFzn.Compiler LeanFzn.Semantics LeanFzn.Solver.Core
open LeanFzn.Solver.Propagation
open LeanFzn.Solver.Propagation.DomainFiltering

namespace LeanFzn.Engine

def linTermMin (c lo hi : Int) : Int := if 0 ≤ c then c * lo else c * hi

def linMinNegLit (s : Nat) (c lo hi : Int) : Literal :=
  if 0 ≤ c then posLe s (lo - 1) else negLe s hi

structure LinTerm where
  c : Int
  s : Nat
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

def LinTerm.min (t : LinTerm) : Int := linTermMin t.c t.lo t.hi

def linBoundAt (doms : Array DomC) (s : Nat) : Option (Int × Int) :=
  match (doms.getD s DomC.empty).lo?, (doms.getD s DomC.empty).hi? with
  | some lo, some hi => some (lo, hi)
  | _, _ => none

@[inline] def linBoundAtFast (doms : Array DomC) (s : Nat) : Option (Int × Int) :=
  (doms.getD s DomC.empty).boundsFast

@[csimp] theorem linBoundAt_eq_fast : @linBoundAt = @linBoundAtFast := by
  funext doms s
  exact (DomC.boundsFast_eq (doms.getD s DomC.empty)).symm

theorem linBoundAt_spec {doms : Array DomC} {s : Nat} {lo hi : Int}
    (h : linBoundAt doms s = some (lo, hi)) :
    (doms.getD s DomC.empty).lo? = some lo ∧
      (doms.getD s DomC.empty).hi? = some hi := by
  unfold linBoundAt at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by assumption, by assumption⟩
  · simp at h

def linExtractBoundsAux (doms : Array DomC) : List Nat → Option (List (Int × Int))
  | [] => some []
  | s :: ss =>
      (linBoundAt doms s).bind fun p =>
        (linExtractBoundsAux doms ss).map fun rest => p :: rest

def linExtractBounds (doms : Array DomC) (is : Array Nat) : Option (Array (Int × Int)) :=
  (linExtractBoundsAux doms is.toList).map fun bds => bds.toArray

/-- Tail-recursive runtime builder for `linExtractBounds`: one pass over the
slot array, pushing each bound pair onto an accumulator.  `@[csimp]` swaps it
in for the compiled code only; the logical definition stays `linExtractBounds`. -/
def linExtractBoundsGo (doms : Array DomC) (is : Array Nat) (i : Nat)
    (acc : Array (Int × Int)) : Option (Array (Int × Int)) :=
  if h : i < is.size then
    match linBoundAt doms is[i] with
    | some p => linExtractBoundsGo doms is (i + 1) (acc.push p)
    | none => none
  else some acc
termination_by is.size - i
decreasing_by omega

def linExtractBoundsFast (doms : Array DomC) (is : Array Nat) :
    Option (Array (Int × Int)) :=
  linExtractBoundsGo doms is 0 (Array.mkEmpty is.size)

theorem linExtractBoundsGo_spec (doms : Array DomC) (is : Array Nat) :
    ∀ (k i : Nat) (acc : Array (Int × Int)), is.size - i = k →
      linExtractBoundsGo doms is i acc =
        (linExtractBoundsAux doms (is.toList.drop i)).map
          fun bds => acc ++ bds.toArray := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i acc hk
    rw [linExtractBoundsGo.eq_def]
    by_cases hi : i < is.size
    · rw [dif_pos hi]
      have hdrop : is.toList.drop i = is[i] :: is.toList.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hi)]
        simp
      rw [hdrop, linExtractBoundsAux]
      cases hb : linBoundAt doms is[i] with
      | none => simp
      | some p =>
          simp only [Option.bind_some]
          rw [ih (is.size - (i + 1)) (by omega) (i + 1) (acc.push p) rfl]
          rw [Option.map_map]
          congr 1
          funext bds
          simp only [Function.comp_apply]
          apply Array.toList_inj.mp
          rw [Array.toList_append, Array.toList_append, Array.toList_push,
            List.toList_toArray, List.append_assoc, List.singleton_append]
    · rw [dif_neg hi]
      have hdrop : is.toList.drop i = [] :=
        List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt hi)
      rw [hdrop]
      simp [linExtractBoundsAux]

@[csimp] theorem linExtractBounds_eq_fast : @linExtractBounds = @linExtractBoundsFast := by
  funext doms is
  unfold linExtractBounds linExtractBoundsFast
  rw [linExtractBoundsGo_spec doms is (is.size - 0) 0 (Array.mkEmpty is.size) rfl]
  have hemp : (Array.mkEmpty (α := Int × Int) is.size) = #[] := by
    apply Array.ext <;> simp
  rw [hemp]
  simp

theorem linExtractBoundsAux_spec {doms : Array DomC} {slots : List Nat}
    {bds : List (Int × Int)} (h : linExtractBoundsAux doms slots = some bds) :
    bds.length = slots.length ∧
      ∀ i (hi : i < slots.length), ∃ lo hi,
        (doms.getD slots[i] DomC.empty).lo? = some lo ∧
        (doms.getD slots[i] DomC.empty).hi? = some hi ∧
        bds[i]? = some (lo, hi) := by
  induction slots generalizing bds with
  | nil =>
      simp [linExtractBoundsAux] at h
      subst bds
      simp
  | cons s ss ih =>
      simp only [linExtractBoundsAux] at h
      cases hb : linBoundAt doms s with
      | none =>
          rw [hb] at h
          simp at h
      | some p =>
          rw [hb] at h
          simp only [Option.bind_some] at h
          cases hrec : linExtractBoundsAux doms ss with
          | none =>
              rw [hrec] at h
              simp at h
          | some rest =>
              rw [hrec] at h
              simp only [Option.map_some, Option.some.injEq] at h
              subst bds
              obtain ⟨lo, hi⟩ := p
              have hspec := linBoundAt_spec (doms := doms) (s := s) hb
              have ih' := ih hrec
              refine ⟨by simp [ih'.1], ?_⟩
              intro i hiLen
              cases i with
              | zero =>
                  simp only [List.getElem_cons_zero, List.getElem?_cons_zero]
                  exact ⟨lo, hi, hspec.1, hspec.2, rfl⟩
              | succ k =>
                  simp only [List.getElem_cons_succ, List.getElem?_cons_succ]
                  exact ih'.2 k (by simpa using hiLen)

theorem linExtractBounds_spec {doms : Array DomC} {is : Array Nat}
    {bds : Array (Int × Int)} (h : linExtractBounds doms is = some bds) :
    bds.size = is.size ∧
      ∀ i (hi : i < is.size), ∃ lo hi,
        (doms.getD is[i] DomC.empty).lo? = some lo ∧
        (doms.getD is[i] DomC.empty).hi? = some hi ∧
        bds[i]? = some (lo, hi) := by
  unfold linExtractBounds at h
  cases ha : linExtractBoundsAux doms is.toList with
  | none =>
      rw [ha] at h
      simp at h
  | some rest =>
      rw [ha] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst bds
      have hs := linExtractBoundsAux_spec ha
      refine ⟨by simpa using hs.1, ?_⟩
      intro i hi
      have hi' : i < is.toList.length := by simpa using hi
      obtain ⟨lo, hi, hl, hh, hb⟩ := hs.2 i hi'
      refine ⟨lo, hi, hl, hh, ?_⟩
      rw [← Array.getElem?_toList]
      exact hb

def linTermsAux : List Int → List Nat → List (Int × Int) → List LinTerm
  | c :: cs, s :: ss, (lo, hi) :: bds => ⟨c, s, lo, hi⟩ :: linTermsAux cs ss bds
  | _, _, _ => []

def linTerms (cs : Array Int) (slots : Array Nat) (bds : Array (Int × Int)) : List LinTerm :=
  linTermsAux cs.toList slots.toList bds.toList

/-- One term at index `i`, as read by the runtime twin of `linTerms`. -/
def linTermAt (cs : Array Int) (slots : Array Nat) (bds : Array (Int × Int)) (i : Nat) :
    LinTerm :=
  let c := cs.getD i 0
  let s := slots.getD i 0
  let p := bds.getD i (0, 0)
  ⟨c, s, p.1, p.2⟩

/-- Backward direct array-to-list builder for `linTerms`: zero intermediate
    `List.range`, `List.map`, or `Array.toList` allocations. -/
private def linTermsGo (cs : Array Int) (slots : Array Nat) (bds : Array (Int × Int)) :
    Nat → List LinTerm → List LinTerm
  | 0, acc => acc
  | j + 1, acc =>
      if hj : j < cs.size ∧ j < slots.size ∧ j < bds.size then
        let p := bds[j]'hj.2.2
        linTermsGo cs slots bds j (⟨cs[j]'hj.1, slots[j]'hj.2.1, p.1, p.2⟩ :: acc)
      else acc

/-- Runtime twin of `linTerms`: backward direct array loop over the common
    prefix.  `@[csimp]` swaps it in for the compiled code only. -/
def linTermsFast (cs : Array Int) (slots : Array Nat) (bds : Array (Int × Int)) :
    List LinTerm :=
  linTermsGo cs slots bds (min cs.size (min slots.size bds.size)) []

private theorem linTermsGo_eq (cs : Array Int) (slots : Array Nat) (bds : Array (Int × Int)) :
    ∀ (k : Nat) (acc : List LinTerm), k ≤ min cs.size (min slots.size bds.size) →
      linTermsGo cs slots bds k acc =
        (List.range k).map (linTermAt cs slots bds) ++ acc := by
  intro k
  induction k with
  | zero => intro acc _; simp [linTermsGo]
  | succ j ih =>
      intro acc hle
      have hj : j < cs.size ∧ j < slots.size ∧ j < bds.size := by omega
      rw [linTermsGo, dif_pos hj]
      rw [ih _ (by omega), List.range_succ, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc]
      congr 1
      simp [linTermAt, Array.getD, hj.1, hj.2.1, hj.2.2]

theorem linTermsAux_eq_range_map (cs : List Int) (slots : List Nat)
    (bds : List (Int × Int)) :
    linTermsAux cs slots bds =
      (List.range (min cs.length (min slots.length bds.length))).map
        fun i => ⟨cs.getD i 0, slots.getD i 0,
          (bds.getD i (0, 0)).1, (bds.getD i (0, 0)).2⟩ := by
  induction cs generalizing slots bds with
  | nil => simp [linTermsAux]
  | cons c cs ih =>
      cases slots with
      | nil => simp [linTermsAux]
      | cons s ss =>
          cases bds with
          | nil => simp [linTermsAux]
          | cons p bs =>
              obtain ⟨lo, hi⟩ := p
              simp only [linTermsAux, List.length_cons]
              rw [show min (cs.length + 1) (min (ss.length + 1) (bs.length + 1))
                    = min cs.length (min ss.length bs.length) + 1 by omega]
              rw [ih ss bs, List.range_succ_eq_map, List.map_cons, List.map_map]
              simp [List.getD_cons_succ]

@[csimp] theorem linTerms_eq_fast : @linTerms = @linTermsFast := by
  funext cs slots bds
  unfold linTerms linTermsFast
  rw [linTermsGo_eq cs slots bds _ [] (Nat.le_refl _), List.append_nil, linTermsAux_eq_range_map]
  congr 1
  funext i
  simp [linTermAt]

theorem linTermsAux_getElem?_some {cs : List Int} {slots : List Nat}
    {bds : List (Int × Int)} :
    ∀ {i : Nat}, cs.length = slots.length → bds.length = slots.length →
      i < slots.length →
      ∃ c s lo hi, cs[i]? = some c ∧ slots[i]? = some s ∧
        bds[i]? = some (lo, hi) ∧
        (linTermsAux cs slots bds)[i]? = some ⟨c, s, lo, hi⟩
  | 0, h1, h2, hiLen => by
      cases cs with
      | nil => simp at h1; omega
      | cons c cs' =>
          cases slots with
          | nil => simp at hiLen
          | cons s ss =>
              cases bds with
              | nil => simp at h2
              | cons p bs =>
                  obtain ⟨lo, hi⟩ := p
                  exact ⟨c, s, lo, hi, by simp, by simp, by simp, by simp [linTermsAux]⟩
  | i + 1, h1, h2, hiLen => by
      cases cs with
      | nil => simp at h1; omega
      | cons c cs' =>
          cases slots with
          | nil => simp at hiLen
          | cons s ss =>
              cases bds with
              | nil => simp at h2
              | cons p bs =>
                  obtain ⟨lo, hi⟩ := p
                  have h1' : cs'.length = ss.length := by simpa using h1
                  have h2' : bs.length = ss.length := by simpa using h2
                  have hi' : i < ss.length := by simpa using hiLen
                  obtain ⟨c', s', lo', hi', hc, hs, hb, hterm⟩ :=
                    linTermsAux_getElem?_some h1' h2' hi'
                  exact ⟨c', s', lo', hi', by simp [hc], by simp [hs],
                    by simp [hb], by simp [linTermsAux, hterm]⟩

theorem linTermsAux_length {cs : List Int} {slots : List Nat}
    {bds : List (Int × Int)} (h1 : cs.length = slots.length)
    (h2 : bds.length = slots.length) :
    (linTermsAux cs slots bds).length = slots.length := by
  induction cs generalizing slots bds with
  | nil =>
      cases slots with
      | nil =>
          cases bds with
          | nil => rfl
          | cons p ps => simp at h2
      | cons s ss => simp at h1
  | cons c cs ih =>
      cases slots with
      | nil => simp at h1
      | cons s ss =>
          cases bds with
          | nil => simp at h2
          | cons p ps =>
              obtain ⟨lo, hi⟩ := p
              simp only [linTermsAux, List.length_cons]
              rw [ih (by simpa using h1) (by simpa using h2)]

theorem linTerms_length {cs : Array Int} {slots : Array Nat}
    {bds : Array (Int × Int)} (h1 : cs.size = slots.size) (h2 : bds.size = slots.size) :
    (linTerms cs slots bds).length = slots.size := by
  unfold linTerms
  rw [linTermsAux_length (by simpa using h1) (by simpa using h2)]
  simp

theorem linTerms_getElem?_some {cs : Array Int} {slots : Array Nat}
    {bds : Array (Int × Int)} (h1 : cs.size = slots.size) (h2 : bds.size = slots.size)
    {i : Nat} (hi : i < slots.size) :
    ∃ c s lo hi, cs[i]? = some c ∧ slots[i]? = some s ∧
      bds[i]? = some (lo, hi) ∧
      (linTerms cs slots bds)[i]? = some ⟨c, s, lo, hi⟩ := by
  have h1' : cs.toList.length = slots.toList.length := by simpa using h1
  have h2' : bds.toList.length = slots.toList.length := by simpa using h2
  have hi' : i < slots.toList.length := by simpa using hi
  obtain ⟨c, s, lo, hi, hc, hs, hb, ht⟩ :=
    linTermsAux_getElem?_some (cs := cs.toList) (slots := slots.toList)
      (bds := bds.toList) h1' h2' hi'
  refine ⟨c, s, lo, hi, ?_, ?_, ?_, ?_⟩
  · rw [← Array.getElem?_toList]; exact hc
  · rw [← Array.getElem?_toList]; exact hs
  · rw [← Array.getElem?_toList]; exact hb
  · unfold linTerms; exact ht

def linTotalMin : List LinTerm → Int
  | [] => 0
  | t :: ts => linTotalMin ts + t.min

def linDotSum : List LinTerm → Assignment → Int
  | [], _ => 0
  | t :: ts, a => linDotSum ts a + t.c * (slotInt a t.s).getD 0

def linConflictLits (terms : List LinTerm) : List Literal :=
  terms.map fun t => linMinNegLit t.s t.c t.lo t.hi

def linOtherLits (terms : List LinTerm) (i : Nat) : List Literal :=
  linConflictLits (terms.eraseIdx i)

def linOtherMin (terms : List LinTerm) (i : Nat) : Int :=
  linTotalMin (terms.eraseIdx i)

theorem linTotalMin_eq_eraseIdx_add {terms : List LinTerm} {i : Nat} {t : LinTerm}
    (h : terms[i]? = some t) :
    linTotalMin terms = linTotalMin (terms.eraseIdx i) + t.min := by
  induction terms generalizing i with
  | nil => simp at h
  | cons u us ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst t
          simp [linTotalMin]
      | succ k =>
          have hk : us[k]? = some t := by simpa using h
          have ih' := ih hk
          simp only [List.eraseIdx_cons_succ]
          rw [linTotalMin, linTotalMin, ih']
          omega

theorem linDotSum_eq_eraseIdx_add {terms : List LinTerm} {i : Nat} {t : LinTerm}
    {a : Assignment} {x : Int} (h : terms[i]? = some t)
    (hx : slotInt a t.s = some x) :
    linDotSum terms a = linDotSum (terms.eraseIdx i) a + t.c * x := by
  induction terms generalizing i with
  | nil => simp at h
  | cons u us ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst t
          simp [linDotSum, hx]
      | succ k =>
          have hk : us[k]? = some t := by simpa using h
          have ih' := ih hk
          simp only [List.eraseIdx_cons_succ]
          rw [linDotSum, linDotSum, ih']
          ac_rfl

theorem linMinNegLit_false_bound {t : LinTerm} {a : Assignment}
    (h : (linMinNegLit t.s t.c t.lo t.hi).eval a = some false) :
    ∃ x, slotInt a t.s = some x ∧ t.min ≤ t.c * x := by
  by_cases hc : 0 ≤ t.c
  · rw [linMinNegLit, if_pos hc] at h
    rw [eval_posLe_false_iff] at h
    obtain ⟨x, hx, hlt⟩ := h
    refine ⟨x, hx, ?_⟩
    have hle : t.lo ≤ x := by omega
    simp only [LinTerm.min, linTermMin, if_pos hc]
    exact Int.mul_le_mul_of_nonneg_left hle hc
  · have hc' : t.c ≤ 0 := by omega
    rw [linMinNegLit, if_neg hc] at h
    rw [eval_negLe_false_iff] at h
    obtain ⟨x, hx, hle⟩ := h
    refine ⟨x, hx, ?_⟩
    simp only [LinTerm.min, linTermMin, if_neg hc]
    exact Int.mul_le_mul_of_nonpos_left hc' hle

theorem linTotalMin_le_linDotSum (terms : List LinTerm) (a : Assignment)
    (hfalse : ∀ l ∈ linConflictLits terms, l.eval a = some false) :
    linTotalMin terms ≤ linDotSum terms a := by
  induction terms with
  | nil => simp [linTotalMin, linDotSum]
  | cons t ts ih =>
      have hhead : (linMinNegLit t.s t.c t.lo t.hi).eval a = some false :=
        hfalse _ (by simp [linConflictLits])
      have htail : ∀ l ∈ linConflictLits ts, l.eval a = some false := by
        intro l hl
        have hl' : l ∈ linConflictLits (t :: ts) := by
          simp only [linConflictLits, List.map_cons, List.mem_cons]
          exact Or.inr hl
        exact hfalse l hl'
      obtain ⟨x, hx, hbound⟩ := linMinNegLit_false_bound hhead
      have iht := ih htail
      have hsum : linTotalMin ts + t.min ≤ linDotSum ts a + t.c * x :=
        Int.add_le_add iht hbound
      simpa [linTotalMin, linDotSum, hx] using hsum

theorem goHoleHi_some_spec3 {lo hi : Int} {holes : Array Int} {v : Int}
    (hlo : ∀ h ∈ holes.toList, lo ≤ h)
    (hhi : ∀ h ∈ holes.toList, h ≤ hi)
    (hpair : holes.toList.Pairwise (fun a b => a < b))
    (h : DomC.hi?.goHoleHi lo holes hi 0 = some v) :
    lo ≤ v ∧ v ≤ hi ∧ v ∉ holes.toList := by
  have key : ∀ (m k : Nat) (v w : Int), holes.size - k = m → k ≤ holes.size →
      v = hi - (k : Int) →
      (∀ j, j < k → holes[holes.size - 1 - j]? = some (hi - (j : Int))) →
      DomC.hi?.goHoleHi lo holes v k = some w →
      lo ≤ w ∧ w ≤ hi ∧ w ∉ holes.toList := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro k v w hm hkle hv hinv hgo
      rw [DomC.hi?.goHoleHi.eq_1] at hgo
      by_cases hk : k < holes.size
      · rw [dif_pos hk] at hgo
        cases hget : holes[holes.size - 1 - k]? with
        | none =>
            rw [Array.getElem?_eq_none_iff] at hget
            omega
        | some h =>
            rw [hget] at hgo
            change (if (h == v) = true then
              DomC.hi?.goHoleHi lo holes (v - 1) (k + 1) else some v) = some w at hgo
            by_cases heq : (h == v) = true
            · rw [if_pos heq] at hgo
              have hv' : v - 1 = hi - ((k + 1 : Nat) : Int) := by omega
              have hinv' : ∀ j, j < k + 1 →
                  holes[holes.size - 1 - j]? = some (hi - (j : Int)) := by
                intro j hj
                by_cases hjk : j < k
                · exact hinv j hjk
                · have hjeq : j = k := by omega
                  subst hjeq
                  rw [hget]
                  have hhv : h = v := beq_iff_eq.mp heq
                  rw [hhv, hv]
              have hm' : holes.size - (k + 1) < m := by omega
              exact ih (holes.size - (k + 1)) hm' (k + 1) (v - 1) w (by omega)
                (by omega) hv' hinv' hgo
            · rw [if_neg heq] at hgo
              have hwv : w = v := (Option.some.inj hgo).symm
              subst w
              have hmemh : h ∈ holes.toList :=
                Array.mem_toList_iff.mpr (Array.mem_of_getElem? hget)
              have hvhi : v ≤ hi := by omega
              have hleh : h ≤ v := by
                by_cases hk0 : k = 0
                · subst hk0
                  have := hhi h hmemh
                  omega
                · have hidx : holes.size - 1 - (k - 1) = holes.size - k := by omega
                  have hprev := hinv (k - 1) (by omega)
                  rw [hidx] at hprev
                  have hprev' : holes[holes.size - k]? = some (v + 1) := by
                    rw [hprev]
                    congr 1
                    omega
                  have hgetprev : holes[holes.size - k] = v + 1 := by
                    rw [Array.getElem?_eq_getElem (by omega)] at hprev'
                    exact Option.some.inj hprev'
                  have hgetcur : holes[holes.size - 1 - k] = h := by
                    rw [Array.getElem?_eq_getElem (by omega)] at hget
                    exact Option.some.inj hget
                  have hlt := array_lt_of_pairwise (a := holes) hpair
                    (i := holes.size - 1 - k) (j := holes.size - k)
                    (by omega) (by omega) (by omega)
                  rw [hgetcur, hgetprev] at hlt
                  omega
              have hlov : lo ≤ v := by
                have := hlo h hmemh
                omega
              refine ⟨hlov, hvhi, ?_⟩
              intro hvmem
              obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp hvmem
              have hjsize : j < holes.size := by simpa using hj
              have hval : holes[j] = v := by simpa using hjv
              have hgetcur : holes[holes.size - 1 - k] = h := by
                rw [Array.getElem?_eq_getElem (by omega)] at hget
                exact Option.some.inj hget
              by_cases hjk : j < holes.size - 1 - k
              · have hlt := array_lt_of_pairwise (a := holes) hpair hjsize (by omega) hjk
                rw [hval, hgetcur] at hlt
                omega
              · by_cases hjeq : j = holes.size - 1 - k
                · have hveq : v = h := by
                    have hvj : holes[j]? = some v := by
                      rw [Array.getElem?_eq_getElem hjsize]
                      exact congrArg some hval
                    have hsome : some v = some h := by
                      rw [← hvj, hjeq]
                      exact hget
                    exact Option.some.inj hsome
                  exact heq (by rw [beq_iff_eq]; exact hveq.symm)
                · have hjg : holes.size - 1 - k < j := by omega
                  have hidx : holes.size - 1 - j < k := by omega
                  have hproc := hinv (holes.size - 1 - j) hidx
                  have hidx2 : holes.size - 1 - (holes.size - 1 - j) = j := by omega
                  rw [hidx2] at hproc
                  have hvalproc : holes[j] = hi - ((holes.size - 1 - j : Nat) : Int) := by
                    rw [Array.getElem?_eq_getElem hjsize] at hproc
                    exact Option.some.inj hproc
                  rw [hval] at hvalproc
                  omega
      · rw [dif_neg hk] at hgo
        have hkeq : k = holes.size := by omega
        subst hkeq
        by_cases hlv : lo ≤ v
        · rw [if_pos hlv] at hgo
          have hwv : w = v := (Option.some.inj hgo).symm
          subst w
          refine ⟨hlv, by omega, ?_⟩
          intro hvmem
          obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp hvmem
          have hjsize : j < holes.size := by simpa using hj
          have hval : holes[j] = v := by simpa using hjv
          have hidx : holes.size - 1 - j < holes.size := by omega
          have hproc := hinv (holes.size - 1 - j) hidx
          have hidx2 : holes.size - 1 - (holes.size - 1 - j) = j := by omega
          rw [hidx2] at hproc
          have hvalproc : holes[j] = hi - ((holes.size - 1 - j : Nat) : Int) := by
            rw [Array.getElem?_eq_getElem hjsize] at hproc
            exact Option.some.inj hproc
          rw [hval] at hvalproc
          omega
        · rw [if_neg hlv] at hgo
          cases hgo
  exact key holes.size 0 hi v (by omega) (by omega) (by simp) (by intro j hj; omega) h

theorem DomC.lo?_le_hi? (d : DomC) (hWF : d.WF) {lo hi : Int}
    (hlo : d.lo? = some lo) (hhi : d.hi? = some hi) : lo ≤ hi := by
  cases d with
  | bool bits =>
      rw [DomC.lo?.eq_1] at hlo
      rw [DomC.hi?.eq_1] at hhi
      split at hlo <;> split at hhi <;> simp_all <;> omega
  | bounds blo bhi =>
      rw [DomC.lo?.eq_2] at hlo
      rw [DomC.hi?.eq_2] at hhi
      split at hlo <;> split at hhi <;> simp_all <;> omega
  | bitset blo words =>
      rw [DomC.lo?.eq_3] at hlo
      rw [DomC.hi?.eq_3] at hhi
      have hm : (DomC.bitset blo words).mem (.int lo) = true :=
        bitset_mem_int_of_lo?_eq hlo
      have hle := DomC.le_hi? (.bitset blo words) hWF hhi hm
      simpa [iv, Value.intView] using hle
  | boundsHoles blo bhi holes =>
      rw [DomC.lo?.eq_4] at hlo
      rw [DomC.hi?.eq_4] at hhi
      by_cases hlt : decide (bhi < blo) = true
      · rw [if_pos hlt] at hlo
        cases hlo
      · rw [if_neg hlt] at hlo
        rw [if_neg hlt] at hhi
        have hpair := hWF.1
        have hrange_lo : ∀ h ∈ holes.toList, blo ≤ h := fun h hh => (hWF.2 h hh).1
        have hrange_hi : ∀ h ∈ holes.toList, h ≤ bhi := fun h hh => (hWF.2 h hh).2
        have hspec := goHoleHi_some_spec3 (lo := blo) (hi := bhi) hrange_lo hrange_hi hpair hhi
        by_cases hle : lo ≤ hi
        · exact hle
        · exfalso
          have hhiLt : hi < lo := by omega
          have hspecLo := goHoleLo_some_spec bhi holes holes.size 0 blo lo (by omega) hlo
          have hmem : hi ∈ holes.toList := hspecLo.2 hi hspec.1 (by omega)
          exact hspec.2.2 hmem
  | sparse values =>
      rw [DomC.lo?.eq_5] at hlo
      rw [DomC.hi?.eq_5] at hhi
      have hmemlo : lo ∈ values.toList := by
        obtain ⟨hpos, hx0⟩ := arrayHead?_eq_some hlo
        rw [← hx0]
        exact Array.mem_toList_iff.mpr
          (Array.mem_of_getElem? (Array.getElem?_eq_getElem hpos))
      have hm : (DomC.sparse values).mem (.int lo) = true := by
        simp only [DomC.mem]
        exact (memHoleRange_eq_true_iff hWF).mpr hmemlo
      have hle := DomC.le_hi? (.sparse values) hWF hhi hm
      simpa [iv, Value.intView] using hle

theorem slotInt_eq_some_of_getElem!_int {a : Assignment} {s : Nat} {x : Int}
    (h : a[s]! = .int x) : slotInt a s = some x := by
  rw [List.getElem!_eq_getElem?_getD] at h
  cases hs : a[s]? with
  | none =>
      simp only [hs, Option.getD_none] at h
      change (Value.bool false) = Value.int x at h
      cases h
  | some v =>
      simp only [hs, Option.getD_some] at h
      simp [slotInt, hs, h, Value.intView]

theorem dotProduct_reads_int_local {vals : List Value} {is : List Nat} {d : Int}
    {a : Assignment}
    (hd : dotProduct vals (is.map (fun i => a[i]!)) = some d) :
    ∀ s ∈ is, ∃ x, a[s]! = .int x := by
  induction vals generalizing is d with
  | nil =>
      intro s hs
      cases is with
      | nil => simp at hs
      | cons u us =>
          simp [dotProduct] at hd
  | cons v vs ih =>
      intro s hs
      cases is with
      | nil => simp at hs
      | cons u us =>
          cases v with
          | int c =>
              rw [List.map_cons] at hd
              cases hu : a[u]! with
              | int x =>
                  rw [hu] at hd
                  rw [dotProduct.eq_1] at hd
                  cases hrest : dotProduct vs (us.map (fun i => a[i]!)) with
                  | none => rw [hrest] at hd; cases hd
                  | some e =>
                      have hdrest : dotProduct vs (us.map (fun i => a[i]!)) = some e := hrest
                      rcases List.mem_cons.mp hs with rfl | hs'
                      · exact ⟨x, hu⟩
                      · exact ih hdrest s hs'
              | bool b =>
                  rw [hu] at hd
                  rw [show dotProduct (Value.int c :: vs)
                    (Value.bool b :: us.map (fun i => a[i]!)) = none from rfl] at hd
                  cases hd
              | setOfInt t =>
                  rw [hu] at hd
                  rw [show dotProduct (Value.int c :: vs)
                    (Value.setOfInt t :: us.map (fun i => a[i]!)) = none from rfl] at hd
                  cases hd
              | array t =>
                  rw [hu] at hd
                  rw [show dotProduct (Value.int c :: vs)
                    (Value.array t :: us.map (fun i => a[i]!)) = none from rfl] at hd
                  cases hd
          | bool b =>
              rw [List.map_cons] at hd
              rw [show dotProduct (Value.bool b :: vs)
                (a[u]! :: us.map (fun i => a[i]!)) = none from rfl] at hd
              cases hd
          | setOfInt t =>
              rw [List.map_cons] at hd
              rw [show dotProduct (Value.setOfInt t :: vs)
                (a[u]! :: us.map (fun i => a[i]!)) = none from rfl] at hd
              cases hd
          | array t =>
              rw [List.map_cons] at hd
              rw [show dotProduct (Value.array t :: vs)
                (a[u]! :: us.map (fun i => a[i]!)) = none from rfl] at hd
              cases hd

theorem dotProduct_linTermsAux (cs : List Int) (slots : List Nat)
    (bds : List (Int × Int)) (h1 : cs.length = slots.length)
    (h2 : bds.length = slots.length) (a : Assignment)
    (hx : ∀ s ∈ slots, ∃ x, a[s]! = .int x) :
    dotProduct (intVals cs) (slots.map (fun s => a[s]!)) =
      some (linDotSum (linTermsAux cs slots bds) a) := by
  induction cs generalizing slots bds with
  | nil =>
      cases slots with
      | nil =>
          cases bds with
          | nil => rw [List.map_nil, intVals, dotProduct.eq_2]; simp [linTermsAux, linDotSum]
          | cons p ps => simp at h2
      | cons s ss => simp at h1
  | cons c cs ih =>
      cases slots with
      | nil => simp at h1
      | cons s ss =>
          cases bds with
          | nil => simp at h2
          | cons p bs =>
              obtain ⟨lo, hi⟩ := p
              have h1' : cs.length = ss.length := by simpa using h1
              have h2' : bs.length = ss.length := by simpa using h2
              obtain ⟨x, hx0⟩ := hx s (by simp)
              have hget : a[s]! = .int x := hx0
              have hsx : slotInt a s = some x := slotInt_eq_some_of_getElem!_int hget
              have hx' : ∀ t ∈ ss, ∃ y, a[t]! = .int y := by
                intro t ht
                exact hx t (List.mem_cons_of_mem s ht)
              have hrec := ih ss bs h1' h2' hx'
              rw [List.map_cons, hget]
              simp only [intVals]
              rw [dotProduct.eq_1, hrec]
              simp only [Option.some.injEq]
              simp [linTermsAux, linDotSum, hsx]
              omega

theorem dotProduct_eq_linDotSum {cs : Array Int} {slots : Array Nat}
    {bds : Array (Int × Int)} (h1 : cs.size = slots.size) (h2 : bds.size = slots.size)
    (a : Assignment) (hx : ∀ s ∈ slots.toList, ∃ x, a[s]! = .int x) :
    dotProduct (intVals cs.toList) (slots.toList.map (fun s => a[s]!)) =
      some (linDotSum (linTerms cs slots bds) a) := by
  unfold linTerms
  exact dotProduct_linTermsAux cs.toList slots.toList bds.toList
    (by simpa using h1) (by simpa using h2) a hx

theorem linTerms_slot_mem {cs : Array Int} {slots : Array Nat}
    {bds : Array (Int × Int)} {t : LinTerm} (h1 : cs.size = slots.size)
    (h2 : bds.size = slots.size) (ht : t ∈ linTerms cs slots bds) :
    t.s ∈ slots.toList := by
  unfold linTerms at ht
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp ht
  have hlen : (linTermsAux cs.toList slots.toList bds.toList).length =
      slots.toList.length :=
    linTermsAux_length (by simpa using h1) (by simpa using h2)
  have hi' : i < slots.toList.length := by rw [← hlen]; exact hi
  have hterm : (linTermsAux cs.toList slots.toList bds.toList)[i]? = some t := by
    rw [List.getElem?_eq_getElem hi]
    exact congrArg some hget
  obtain ⟨c, s, lo, hi2, hc, hs, hb, hteq⟩ :=
    linTermsAux_getElem?_some (cs := cs.toList) (slots := slots.toList)
      (bds := bds.toList) (by simpa using h1) (by simpa using h2) hi'
  have ht_eq : t = ⟨c, s, lo, hi2⟩ := Option.some.inj (hterm.symm.trans hteq)
  rw [ht_eq]
  obtain ⟨hilt, hgetslot⟩ := List.getElem?_eq_some_iff.mp hs
  rw [← hgetslot]
  exact List.getElem_mem hilt

theorem linTermMin_le_value {d : DomC} (hWF : d.WF) {c lo hi : Int}
    (hlo : d.lo? = some lo) (hhi : d.hi? = some hi)
    {v : Value} (hm : d.mem v = true) {x : Int} (hx : Value.intView v = some x) :
    linTermMin c lo hi ≤ c * x := by
  have hvx : iv v = x := iv_of_intView hx
  by_cases hc : 0 ≤ c
  · have hle : lo ≤ x := by
      have := DomC.lo?_le d hWF hlo hm
      simpa [hvx] using this
    simp [linTermMin, hc]
    exact Int.mul_le_mul_of_nonneg_left hle hc
  · have hc' : c ≤ 0 := by omega
    have hle : x ≤ hi := by
      have := DomC.le_hi? d hWF hhi hm
      simpa [hvx] using this
    simp [linTermMin, hc]
    exact Int.mul_le_mul_of_nonpos_left hc' hle

theorem linPrunePos_lo_le {terms : List LinTerm} {i : Nat} {t : LinTerm} {b : Int}
    (hterm : terms[i]? = some t) (hpos : 0 < t.c)
    (hb : linTotalMin terms ≤ b) :
    t.lo ≤ (b - linOtherMin terms i) / t.c := by
  have hsplit := linTotalMin_eq_eraseIdx_add hterm
  have hmin : t.min = t.c * t.lo := by
    have hc : 0 ≤ t.c := Int.le_of_lt hpos
    simp [LinTerm.min, linTermMin, hc]
  have hle : t.c * t.lo ≤ b - linOtherMin terms i := by
    unfold linOtherMin
    omega
  rw [Int.le_ediv_iff_mul_le hpos, Int.mul_comm]
  exact hle

theorem negMulNegSubOne (q m : Int) : (-m) * (-q - 1) = (q + 1) * m := by
  have h : -q - 1 = -(q + 1) := by omega
  rw [h, Int.neg_mul_neg, Int.mul_comm]

theorem linPruneNeg_newLo_le_hi {terms : List LinTerm} {i : Nat} {t : LinTerm}
    {b : Int} (hterm : terms[i]? = some t) (hneg : t.c < 0)
    (hb : linTotalMin terms ≤ b) :
    -((b - linOtherMin terms i) / (-t.c)) ≤ t.hi := by
  have hm : 0 < -t.c := by omega
  have hsplit := linTotalMin_eq_eraseIdx_add hterm
  have hmin : t.min = t.c * t.hi := by
    have hc : ¬ 0 ≤ t.c := by omega
    simp [LinTerm.min, linTermMin, hc]
  have hle : t.c * t.hi ≤ b - linOtherMin terms i := by
    unfold linOtherMin
    omega
  have hceil : -t.hi ≤ (b - linOtherMin terms i) / (-t.c) := by
    rw [Int.le_ediv_iff_mul_le hm]
    have hmul : -t.hi * (-t.c) = t.c * t.hi := by
      rw [Int.neg_mul_neg, Int.mul_comm t.hi t.c]
    rwa [hmul]
  omega

theorem linPrunePos_newHi_lt_mul {c newHi x b other : Int}
    (hpos : 0 < c) (hnew : newHi = (b - other) / c) (hx : newHi < x) :
    b - other < c * x := by
  have hx1 : newHi + 1 ≤ x := by omega
  have hstep : (newHi + 1) * c ≤ x * c :=
    Int.mul_le_mul_of_nonneg_right hx1 (Int.le_of_lt hpos)
  rw [Int.mul_comm x c] at hstep
  have hlt := Int.lt_ediv_add_one_mul_self (b - other) hpos
  rw [← hnew] at hlt
  exact Int.lt_of_lt_of_le hlt hstep

theorem linPruneNeg_mul_lt {c newLo x b other : Int}
    (hneg : c < 0) (hnew : newLo = -((b - other) / (-c)))
    (hx : x ≤ newLo - 1) :
    b - other < c * x := by
  have hm : 0 < -c := by omega
  have hstep : c * (newLo - 1) ≤ c * x :=
    Int.mul_le_mul_of_nonpos_left (Int.le_of_lt hneg) hx
  have heq : c * (newLo - 1) = (((b - other) / (-c)) + 1) * (-c) := by
    calc
      c * (newLo - 1) = (-(-c)) * (-((b - other) / (-c)) - 1) := by
        rw [hnew]
        congr 1
        omega
      _ = (((b - other) / (-c)) + 1) * (-c) :=
        negMulNegSubOne ((b - other) / (-c)) (-c)
  have hlt := Int.lt_ediv_add_one_mul_self (b - other) hm
  rw [← heq] at hlt
  exact Int.lt_of_lt_of_le hlt hstep

def linPrunes (terms : List LinTerm) (b : Int) : List (Literal × Clause) :=
  (List.range terms.length).filterMap fun i =>
    match terms[i]? with
    | none => none
    | some t =>
        let otherMin := linOtherMin terms i
        if 0 < t.c then
          let newHi := (b - otherMin) / t.c
          if newHi < t.hi then
            some (posLe t.s newHi, linOtherLits terms i ++ [posLe t.s newHi])
          else none
        else if t.c < 0 then
          let newLo := -((b - otherMin) / (-t.c))
          if t.lo < newLo then
            some (negLe t.s (newLo - 1), linOtherLits terms i ++ [negLe t.s (newLo - 1)])
          else none
        else none

/-- Generic backward array-to-list mapper skipping index `skip` and prepending
    directly onto `acc`: zero intermediate `eraseIdx`, `List.map`, or `++`. -/
def arrayMapEraseGo {α β : Type} (arr : Array α) (f : α → β) (skip : Nat) :
    Nat → List β → List β
  | 0, acc => acc
  | j + 1, acc =>
      if hj : j < arr.size then
        if j == skip then arrayMapEraseGo arr f skip j acc
        else arrayMapEraseGo arr f skip j (f (arr[j]'hj) :: acc)
      else acc

private theorem list_eraseIdx_append_singleton {α : Type} (xs : List α) (y : α) (skip : Nat) :
    (xs ++ [y]).eraseIdx skip =
      if xs.length == skip then xs else xs.eraseIdx skip ++ [y] := by
  induction xs generalizing skip with
  | nil =>
      cases skip with
      | zero => rfl
      | succ k => rfl
  | cons x xs ih =>
      cases skip with
      | zero => simp
      | succ k =>
          simp only [List.cons_append, List.eraseIdx_cons_succ, List.length_cons]
          rw [ih k]
          by_cases h : xs.length = k
          · simp [h]
          · have h1 : (xs.length == k) = false := beq_false_of_ne h
            have h2 : (xs.length + 1 == k + 1) = false := beq_false_of_ne (by omega)
            simp [h1, h2]

theorem arrayMapEraseGo_eq {α β : Type} (arr : Array α) (f : α → β) (skip : Nat) :
    ∀ (k : Nat) (acc : List β), k ≤ arr.size →
      arrayMapEraseGo arr f skip k acc =
        ((arr.toList.take k).eraseIdx skip).map f ++ acc := by
  intro k
  induction k with
  | zero => intro acc _; simp [arrayMapEraseGo]
  | succ j ih =>
      intro acc hle
      have hj : j < arr.size := by omega
      have htake : arr.toList.take (j + 1) = arr.toList.take j ++ [arr[j]'hj] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hj)]
        simp
      have hlen : (arr.toList.take j).length = j := by
        simp; omega
      simp only [arrayMapEraseGo, hj, ↓reduceDIte]
      rw [htake, list_eraseIdx_append_singleton, hlen]
      by_cases hskip : j = skip
      · subst hskip
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [ih acc (by omega), List.eraseIdx_of_length_le (by rw [hlen]; exact Nat.le_refl _)]
      · have hb : (j == skip) = false := beq_false_of_ne hskip
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        rw [ih _ (by omega), List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.singleton_append]

theorem arrayMapEraseGo_toArray {α β : Type} (xs : List α) (f : α → β)
    (skip : Nat) (tail : List β) :
    arrayMapEraseGo xs.toArray f skip xs.toArray.size tail =
      (xs.eraseIdx skip).map f ++ tail := by
  rw [arrayMapEraseGo_eq xs.toArray f skip xs.toArray.size tail (Nat.le_refl _)]
  simp

private def linPrunesFastLoop (arr : Array LinTerm) (total b slack : Int) :
    Nat → List (Literal × Clause) → List (Literal × Clause)
  | 0, acc => acc
  | j + 1, acc =>
      if hj : j < arr.size then
        let t := arr[j]
        if 0 < t.c then
          if slack < t.c * (t.hi - t.lo) then
            let newHi := (b - (total - t.c * t.lo)) / t.c
            if newHi < t.hi then
              let lit := posLe t.s newHi
              let reason := arrayMapEraseGo arr (fun u => linMinNegLit u.s u.c u.lo u.hi) j arr.size [lit]
              linPrunesFastLoop arr total b slack j ((lit, reason) :: acc)
            else linPrunesFastLoop arr total b slack j acc
          else linPrunesFastLoop arr total b slack j acc
        else if t.c < 0 then
          if slack < (-t.c) * (t.hi - t.lo) then
            let newLo := -((b - (total - t.c * t.hi)) / (-t.c))
            if t.lo < newLo then
              let lit := negLe t.s (newLo - 1)
              let reason := arrayMapEraseGo arr (fun u => linMinNegLit u.s u.c u.lo u.hi) j arr.size [lit]
              linPrunesFastLoop arr total b slack j ((lit, reason) :: acc)
            else linPrunesFastLoop arr total b slack j acc
          else linPrunesFastLoop arr total b slack j acc
        else linPrunesFastLoop arr total b slack j acc
      else acc

private theorem linPrunesFastLoop_eq (terms : List LinTerm) (total b : Int) :
    ∀ (k : Nat) (acc : List (Literal × Clause)), k ≤ terms.length →
      linPrunesFastLoop terms.toArray total b (b - total) k acc =
        ((List.range k).filterMap fun i =>
          match terms[i]? with
          | none => none
          | some t =>
              let otherMin := total - t.min
              if 0 < t.c then
                let newHi := (b - otherMin) / t.c
                if newHi < t.hi then
                  some (posLe t.s newHi, linOtherLits terms i ++ [posLe t.s newHi])
                else none
              else if t.c < 0 then
                let newLo := -((b - otherMin) / (-t.c))
                if t.lo < newLo then
                  some (negLe t.s (newLo - 1), linOtherLits terms i ++ [negLe t.s (newLo - 1)])
                else none
              else none) ++ acc := by
  intro k
  induction k with
  | zero => intro acc _; simp [linPrunesFastLoop]
  | succ j ih =>
      intro acc hle
      have hj_list : j < terms.length := by omega
      have hj : j < terms.toArray.size := by simpa using hj_list
      have hget : terms.toArray[j]'hj = terms[j]'hj_list := by simp
      simp only [linPrunesFastLoop, hj, ↓reduceDIte, hget]
      rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
        List.getElem?_eq_getElem hj_list]
      generalize terms[j]'hj_list = t
      by_cases hpos : 0 < t.c
      · have hmin : t.min = t.c * t.lo := by simp [LinTerm.min, linTermMin, Int.le_of_lt hpos]
        simp only [hpos, ↓reduceIte, hmin]
        by_cases hlt : (b - (total - t.c * t.lo)) / t.c < t.hi
        · have hsp : b - total < t.c * (t.hi - t.lo) := by
            have h1 := (Int.ediv_lt_iff_lt_mul hpos).mp hlt
            rw [Int.mul_comm t.hi t.c] at h1
            rw [Int.mul_sub]
            omega
          simp only [hsp, hlt, ↓reduceIte]
          rw [ih _ (by omega), arrayMapEraseGo_toArray]
          simp [linOtherLits, linConflictLits, List.append_assoc]
        · by_cases hsp : b - total < t.c * (t.hi - t.lo)
          · simp only [hsp, hlt, ↓reduceIte, List.append_nil]
            exact ih acc (by omega)
          · simp only [hsp, hlt, ↓reduceIte, List.append_nil]
            exact ih acc (by omega)
      · simp only [hpos, ↓reduceIte]
        by_cases hneg : t.c < 0
        · have hmin : t.min = t.c * t.hi := by
            have hnot : ¬ 0 ≤ t.c := by omega
            simp [LinTerm.min, linTermMin, hnot]
          simp only [hneg, ↓reduceIte, hmin]
          by_cases hlt : t.lo < -((b - (total - t.c * t.hi)) / (-t.c))
          · have hsp : b - total < (-t.c) * (t.hi - t.lo) := by
              have hdivlt : (b - (total - t.c * t.hi)) / (-t.c) < -t.lo := by omega
              have h1 := (Int.ediv_lt_iff_lt_mul (show 0 < -t.c by omega)).mp hdivlt
              rw [Int.mul_sub, Int.neg_mul, Int.neg_mul]
              have h2 : (-t.lo) * (-t.c) = t.c * t.lo := by
                rw [Int.neg_mul_neg, Int.mul_comm]
              omega
            simp only [hsp, hlt, ↓reduceIte]
            rw [ih _ (by omega), arrayMapEraseGo_toArray]
            simp [linOtherLits, linConflictLits, List.append_assoc]
          · by_cases hsp : b - total < (-t.c) * (t.hi - t.lo)
            · simp only [hsp, hlt, ↓reduceIte, List.append_nil]
              exact ih acc (by omega)
            · simp only [hsp, hlt, ↓reduceIte, List.append_nil]
              exact ih acc (by omega)
        · simp only [hneg, ↓reduceIte, List.append_nil]
          exact ih acc (by omega)

/-- Runtime twin of `linPrunes` parameterised by a precomputed term array
and total, so callers can share both across several plans.  Backward array loop
with zero `List.range`/`filterMap`/`eraseIdx` allocations and a span guard
before integer division. -/
def linPrunesFastAt (_terms : List LinTerm) (arr : Array LinTerm) (total : Int)
    (b : Int) : List (Literal × Clause) :=
  linPrunesFastLoop arr total b (b - total) arr.size []

/-- Runtime twin of `linPrunes` (see `linPrunesFastAt`).  `@[csimp]` swaps it
in for the compiled code only. -/
def linPrunesFast (terms : List LinTerm) (b : Int) : List (Literal × Clause) :=
  linPrunesFastAt terms terms.toArray (linTotalMin terms) b

@[csimp] theorem linPrunes_eq_fast : @linPrunes = @linPrunesFast := by
  funext terms b
  unfold linPrunes linPrunesFast linPrunesFastAt
  have hsz : terms.toArray.size = terms.length := by simp
  rw [hsz, linPrunesFastLoop_eq terms (linTotalMin terms) b terms.length [] (Nat.le_refl _),
    List.append_nil]
  congr 1
  funext i
  cases h : terms[i]? with
  | none => rfl
  | some t =>
      have hsum := linTotalMin_eq_eraseIdx_add h
      have ho : linOtherMin terms i = linTotalMin terms - t.min := by
        unfold linOtherMin; omega
      simp only [ho]

theorem linPrunes_mem {terms : List LinTerm} {b : Int} {l : Literal} {reason : Clause}
    (h : (l, reason) ∈ linPrunes terms b) :
    ∃ i t, terms[i]? = some t ∧
      ((0 < t.c ∧
          l = posLe t.s ((b - linOtherMin terms i) / t.c) ∧
          ((b - linOtherMin terms i) / t.c) < t.hi ∧
          reason = linOtherLits terms i ++ [l]) ∨
        (¬ 0 < t.c ∧ t.c < 0 ∧
          l = negLe t.s (-((b - linOtherMin terms i) / (-t.c)) - 1) ∧
          t.lo < -((b - linOtherMin terms i) / (-t.c)) ∧
          reason = linOtherLits terms i ++ [l])) := by
  unfold linPrunes at h
  rw [List.mem_filterMap] at h
  obtain ⟨i, hi, hf⟩ := h
  rw [List.mem_range] at hi
  cases hterm : terms[i]? with
  | none => simp [hterm] at hf
  | some t =>
      simp only [hterm] at hf
      split at hf
      · rename_i hpos
        split at hf
        · rename_i hlt
          have hpair : (posLe t.s ((b - linOtherMin terms i) / t.c),
              linOtherLits terms i ++ [posLe t.s ((b - linOtherMin terms i) / t.c)]) =
              (l, reason) := Option.some.inj hf
          have hl : l = posLe t.s ((b - linOtherMin terms i) / t.c) :=
            (congrArg Prod.fst hpair).symm
          have hr : reason = linOtherLits terms i ++
              [posLe t.s ((b - linOtherMin terms i) / t.c)] :=
            (congrArg Prod.snd hpair).symm
          rw [← hl] at hr
          exact ⟨i, t, hterm, Or.inl ⟨hpos, hl, hlt, hr⟩⟩
        · simp at hf
      · rename_i hnotpos
        split at hf
        · rename_i hneg
          split at hf
          · rename_i hlt
            have hpair : (negLe t.s (-((b - linOtherMin terms i) / (-t.c)) - 1),
                linOtherLits terms i ++ [negLe t.s (-((b - linOtherMin terms i) / (-t.c)) - 1)]) =
                (l, reason) := Option.some.inj hf
            have hl : l = negLe t.s (-((b - linOtherMin terms i) / (-t.c)) - 1) :=
              (congrArg Prod.fst hpair).symm
            have hr : reason = linOtherLits terms i ++
                [negLe t.s (-((b - linOtherMin terms i) / (-t.c)) - 1)] :=
              (congrArg Prod.snd hpair).symm
            rw [← hl] at hr
            exact ⟨i, t, hterm, Or.inr ⟨hnotpos, hneg, hl, hlt, hr⟩⟩
          · simp at hf
        · simp at hf

end LeanFzn.Engine

namespace LeanFzn.Engine

theorem accepts_satisfiedB {p : CompiledProblem DomConstraint} {a : Assignment}
    {dc : DomConstraint} (hacc : accepts p a = true) (hmem : dc ∈ p.constraints) :
    dc.satisfiedB a = true :=
  List.all_eq_true.mp hacc dc hmem

/-- A linear budget is implied by a compiled problem when every accepted
assignment satisfies it.  The budget's propagator needs nothing more: its
conflict and pruning reasons are entailed in exactly this sense.  A budget
that is itself a constraint of the problem is the common case
(`linImplied_of_mem`); a redundant budget derived from another constraint,
such as `x ≤ r` for an operand of `r = max os`, is the other. -/
def LinImplied (p : CompiledProblem DomConstraint) (coeffs : List Int) (is : List Nat)
    (b : Int) : Prop :=
  ∀ a : Assignment, accepts p a = true →
    (DomConstraint.linLe coeffs is b).satisfiedB a = true

theorem linImplied_of_mem {p : CompiledProblem DomConstraint} {coeffs : List Int}
    {is : List Nat} {b : Int} (hmem : DomConstraint.linLe coeffs is b ∈ p.constraints) :
    LinImplied p coeffs is b :=
  fun _ hacc => accepts_satisfiedB hacc hmem

theorem eval_posLe_some {a : Assignment} {s : Nat} {k : Int} {x : Int}
    (hx : slotInt a s = some x) :
    ∃ z, (posLe s k).eval a = some z := by
  refine ⟨decide (x ≤ k), ?_⟩
  simp [posLe, Literal.eval, Atom.eval, hx]

theorem eval_negLe_some {a : Assignment} {s : Nat} {k : Int} {x : Int}
    (hx : slotInt a s = some x) :
    ∃ z, (negLe s k).eval a = some z := by
  refine ⟨!decide (x ≤ k), ?_⟩
  simp [negLe, Literal.eval, Atom.eval, hx]

theorem posLe_eval_false_of_not_true {a : Assignment} {s : Nat} {k : Int} {x : Int}
    (hx : slotInt a s = some x) (h : (posLe s k).eval a ≠ some true) :
    (posLe s k).eval a = some false := by
  obtain ⟨z, hz⟩ := eval_posLe_some (k := k) hx
  cases z with
  | false => exact hz
  | true => exact absurd hz h

theorem negLe_eval_false_of_not_true {a : Assignment} {s : Nat} {k : Int} {x : Int}
    (hx : slotInt a s = some x) (h : (negLe s k).eval a ≠ some true) :
    (negLe s k).eval a = some false := by
  obtain ⟨z, hz⟩ := eval_negLe_some (k := k) hx
  cases z with
  | false => exact hz
  | true => exact absurd hz h

theorem linMinNegLit_eval_false_of_not_true {t : LinTerm} {a : Assignment} {x : Int}
    (hx : slotInt a t.s = some x)
    (h : (linMinNegLit t.s t.c t.lo t.hi).eval a ≠ some true) :
    (linMinNegLit t.s t.c t.lo t.hi).eval a = some false := by
  by_cases hc : 0 ≤ t.c
  · rw [linMinNegLit, if_pos hc]
    exact posLe_eval_false_of_not_true hx (by rwa [linMinNegLit, if_pos hc] at h)
  · rw [linMinNegLit, if_neg hc]
    exact negLe_eval_false_of_not_true hx (by rwa [linMinNegLit, if_neg hc] at h)

theorem linMinNegLit_evalLit_false {d : DomC} (hWF : d.WF)
    {s : Nat} {c lo hi : Int} (hlo : d.lo? = some lo) (hhi : d.hi? = some hi) :
    d.evalLit (linMinNegLit s c lo hi) = some false := by
  have hle := DomC.lo?_le_hi? d hWF hlo hhi
  by_cases hc : 0 ≤ c
  · rw [linMinNegLit, if_pos hc]
    simp only [DomC.evalLit, posLe, hlo, hhi, ↓reduceIte]
    rw [if_neg (by omega), if_pos (by omega)]
  · rw [linMinNegLit, if_neg hc]
    simp only [DomC.evalLit, negLe, hlo, hhi, Bool.false_eq_true, ↓reduceIte]
    rw [if_neg (by omega), if_pos (by omega)]

theorem evalLit_posLe_none {d : DomC} {s : Nat} {k lo hi : Int}
    (hlo : d.lo? = some lo) (hhi : d.hi? = some hi)
    (hlok : lo ≤ k) (hhik : k < hi) : d.evalLit (posLe s k) = none := by
  simp only [DomC.evalLit, posLe, hlo, hhi, ↓reduceIte]
  rw [if_neg (by omega), if_neg (by omega)]

theorem evalLit_negLe_none {d : DomC} {s : Nat} {k lo hi : Int}
    (hlo : d.lo? = some lo) (hhi : d.hi? = some hi)
    (hlok : lo ≤ k) (hhik : k < hi) : d.evalLit (negLe s k) = none := by
  simp only [DomC.evalLit, negLe, hlo, hhi, Bool.false_eq_true, ↓reduceIte]
  rw [if_neg (by omega), if_neg (by omega)]

def ViewWF (view : EngineView) (slots : Array Nat) : Prop :=
  ∀ (i : Nat) (h : i < slots.size), (view.doms.getD slots[i] DomC.empty).WF

theorem ViewWF.dom_wf {view : EngineView} {slots : Array Nat} (h : ViewWF view slots)
    {s : Nat} (hs : s ∈ slots.toList) :
    (view.doms.getD s DomC.empty).WF := by
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hs
  have hlt : i < slots.size := by simpa using hi
  have hsi : slots[i] = s := by
    have hq : slots[i]? = some s := by
      rw [Array.getElem?_eq_getElem hlt]
      exact congrArg some hget
    rw [Array.getElem?_eq_getElem hlt] at hq
    exact Option.some.inj hq
  have hwf := h i hlt
  simpa [hsi] using hwf

theorem linTerms_mem_bounds {cs : Array Int} {slots : Array Nat}
    {bds : Array (Int × Int)} {doms : Array DomC}
    (h1 : cs.size = slots.size) (hbds : linExtractBounds doms slots = some bds)
    {t : LinTerm} (ht : t ∈ linTerms cs slots bds) :
    (doms.getD t.s DomC.empty).lo? = some t.lo ∧
      (doms.getD t.s DomC.empty).hi? = some t.hi := by
  have hsize := (linExtractBounds_spec hbds).1
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp ht
  have hlen : (linTerms cs slots bds).length = slots.size := linTerms_length h1 hsize
  have hi' : i < slots.size := by rw [← hlen]; exact hi
  have hterm : (linTerms cs slots bds)[i]? = some t := by
    rw [List.getElem?_eq_getElem hi]
    exact congrArg some hget
  obtain ⟨c, s, lo, hi2, hc, hs, hb, hte⟩ := linTerms_getElem?_some h1 hsize hi'
  have ht_eq : t = ⟨c, s, lo, hi2⟩ := Option.some.inj (hterm.symm.trans hte)
  subst ht_eq
  obtain ⟨lo', hi', hlo, hhi, hbd⟩ := (linExtractBounds_spec hbds).2 i hi'
  have hp : (lo, hi2) = (lo', hi') := Option.some.inj (hb.symm.trans hbd)
  injection hp with h1' h2'
  subst h1'
  subst h2'
  have hsi : slots[i] = s := by
    rw [Array.getElem?_eq_getElem hi'] at hs
    exact Option.some.inj hs
  simpa [hsi] using And.intro hlo hhi

end LeanFzn.Engine

namespace LeanFzn.Engine

/-- Any accepted assignment satisfies the linear budget, expressed on the
extracted term list.  This is the arithmetic bridge used by the conflict
proof (`linConflict_entailed`) and by N9. -/
theorem dot_ge_totalMin (p : CompiledProblem DomConstraint)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : LinImplied p coeffs is b)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (bds : Array (Int × Int))
    (hbds : linExtractBounds view.doms is.toArray = some bds)
    (a : Assignment) (hacc : accepts p a = true) :
    linDotSum (linTerms coeffs.toArray is.toArray bds) a ≤ b := by
  have hbdsize : bds.size = is.toArray.size := (linExtractBounds_spec hbds).1
  have hdc : (DomConstraint.linLe coeffs is b).satisfiedB a = true :=
    hmem a hacc
  have hdotle : dotLe (intVals coeffs) (is.map (fun i => a[i]!)) b = true := by
    simpa [DomConstraint.satisfiedB] using hdc
  obtain ⟨d, hd, hdle⟩ := (dotLe_eq _ _ _).mp hdotle
  have hint : ∀ s ∈ is, ∃ x, a[s]! = .int x := dotProduct_reads_int_local hd
  have hxall : ∀ s ∈ is.toArray.toList, ∃ x, a[s]! = .int x := by
    intro s hs
    exact hint s (by simpa using hs)
  have hbridge := dotProduct_eq_linDotSum (cs := coeffs.toArray) (slots := is.toArray)
    (bds := bds) hsize hbdsize a hxall
  rw [hd] at hbridge
  have hd_eq : d = linDotSum (linTerms coeffs.toArray is.toArray bds) a :=
    Option.some.inj hbridge
  omega

theorem linConflict_entailed (p : CompiledProblem DomConstraint)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : LinImplied p coeffs is b)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (bds : Array (Int × Int))
    (hbds : linExtractBounds view.doms is.toArray = some bds)
    (hconf : b < linTotalMin (linTerms coeffs.toArray is.toArray bds)) :
    Entailed p (linConflictLits (linTerms coeffs.toArray is.toArray bds)) := by
  intro a ha hacc
  have hbdsize : bds.size = is.toArray.size := (linExtractBounds_spec hbds).1
  have hdc : (DomConstraint.linLe coeffs is b).satisfiedB a = true :=
    hmem a hacc
  have hdotle : dotLe (intVals coeffs) (is.map (fun i => a[i]!)) b = true := by
    simpa [DomConstraint.satisfiedB] using hdc
  obtain ⟨d, hd, hdle⟩ := (dotLe_eq _ _ _).mp hdotle
  have hint : ∀ s ∈ is, ∃ x, a[s]! = .int x := dotProduct_reads_int_local hd
  apply Classical.byContradiction
  intro hno
  have hnotTrue : ∀ l ∈ linConflictLits (linTerms coeffs.toArray is.toArray bds),
      l.eval a ≠ some true := by
    intro l hl htrue
    exact hno ⟨l, hl, htrue⟩
  have hfalse : ∀ l ∈ linConflictLits (linTerms coeffs.toArray is.toArray bds),
      l.eval a = some false := by
    intro l hl
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
    have htmem : t.s ∈ is := by
      have := linTerms_slot_mem (cs := coeffs.toArray) (slots := is.toArray)
        (bds := bds) hsize hbdsize ht
      simpa using this
    obtain ⟨x, hxint⟩ := hint t.s htmem
    exact linMinNegLit_eval_false_of_not_true (slotInt_eq_some_of_getElem!_int hxint)
      (hnotTrue _ hl)
  have hle1 := linTotalMin_le_linDotSum (linTerms coeffs.toArray is.toArray bds) a hfalse
  have hxall : ∀ s ∈ is.toArray.toList, ∃ x, a[s]! = .int x := by
    intro s hs
    exact hint s (by simpa using hs)
  have hbridge := dotProduct_eq_linDotSum (cs := coeffs.toArray) (slots := is.toArray)
    (bds := bds) hsize hbdsize a hxall
  rw [hd] at hbridge
  have hd_eq : d = linDotSum (linTerms coeffs.toArray is.toArray bds) a :=
    Option.some.inj hbridge
  have htot : linTotalMin (linTerms coeffs.toArray is.toArray bds) ≤ b := by
    calc
      linTotalMin (linTerms coeffs.toArray is.toArray bds)
          ≤ linDotSum (linTerms coeffs.toArray is.toArray bds) a := hle1
      _ = d := hd_eq.symm
      _ ≤ b := hdle
  omega

end LeanFzn.Engine

namespace LeanFzn.Engine

theorem linPrunes_sound (p : CompiledProblem DomConstraint)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : LinImplied p coeffs is b)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (bds : Array (Int × Int))
    (hbds : linExtractBounds view.doms is.toArray = some bds) :
    ∀ (l : Literal) (reason : Clause),
      (l, reason) ∈ linPrunes (linTerms coeffs.toArray is.toArray bds) b →
      Entailed p reason := by
  intro l reason hprune a ha hacc
  let terms := linTerms coeffs.toArray is.toArray bds
  have hbdsize : bds.size = is.toArray.size := (linExtractBounds_spec hbds).1
  have hdc : (DomConstraint.linLe coeffs is b).satisfiedB a = true :=
    hmem a hacc
  have hdotle : dotLe (intVals coeffs) (is.map (fun i => a[i]!)) b = true := by
    simpa [DomConstraint.satisfiedB] using hdc
  obtain ⟨d, hd, hdle⟩ := (dotLe_eq _ _ _).mp hdotle
  have hint : ∀ s ∈ is, ∃ x, a[s]! = .int x := dotProduct_reads_int_local hd
  have hxall : ∀ s ∈ is.toArray.toList, ∃ x, a[s]! = .int x := by
    intro s hs
    exact hint s (by simpa using hs)
  have hbridge := dotProduct_eq_linDotSum (cs := coeffs.toArray) (slots := is.toArray)
    (bds := bds) hsize hbdsize a hxall
  rw [hd] at hbridge
  have hd_eq : d = linDotSum terms a := Option.some.inj hbridge
  have hslot_mem : ∀ u ∈ terms, u.s ∈ is := by
    intro u hu
    have := linTerms_slot_mem (cs := coeffs.toArray) (slots := is.toArray)
      (bds := bds) hsize hbdsize hu
    simpa using this
  have hall_int : ∀ u ∈ terms, ∃ x, slotInt a u.s = some x := by
    intro u hu
    obtain ⟨x, hx⟩ := hint u.s (hslot_mem u hu)
    exact ⟨x, slotInt_eq_some_of_getElem!_int hx⟩
  obtain ⟨i, t, hterm, hbranch⟩ := linPrunes_mem hprune
  have ht : t ∈ terms := by
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hterm
    exact List.mem_iff_getElem.mpr ⟨i, hlt, hget⟩
  apply Classical.byContradiction
  intro hno
  have hnotTrue : ∀ q ∈ reason, q.eval a ≠ some true := by
    intro q hq htrue
    exact hno ⟨q, hq, htrue⟩
  have hotherFalse : ∀ q ∈ linOtherLits terms i, q.eval a = some false := by
    intro q hq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (by
      simpa [linOtherLits, linConflictLits] using hq)
    have hu' : u ∈ terms := List.mem_of_mem_eraseIdx hu
    obtain ⟨x, hx⟩ := hall_int u hu'
    have hqOther : linMinNegLit u.s u.c u.lo u.hi ∈ linOtherLits terms i :=
      List.mem_map.mpr ⟨u, hu, rfl⟩
    have hqReason : linMinNegLit u.s u.c u.lo u.hi ∈ reason := by
      rcases hbranch with ⟨_, _, _, hreason⟩ | ⟨_, _, _, _, hreason⟩
      · rw [hreason]
        exact List.mem_append_left _ hqOther
      · rw [hreason]
        exact List.mem_append_left _ hqOther
    exact linMinNegLit_eval_false_of_not_true hx (hnotTrue _ hqReason)
  have hother := linTotalMin_le_linDotSum (terms.eraseIdx i) a (by
    intro q hq
    exact hotherFalse q (by simpa [linOtherLits] using hq))
  have hx : ∃ x, slotInt a t.s = some x := hall_int t ht
  obtain ⟨xt, hxt⟩ := hx
  have hsplit := linDotSum_eq_eraseIdx_add (terms := terms) (i := i) (t := t) hterm hxt
  rcases hbranch with ⟨hpos, hl, hlt, hreason⟩ | ⟨hnotpos, hneg, hl, hlt, hreason⟩
  · have hqReason : l ∈ reason := by
      rw [hreason]
      exact List.mem_append_right _ (by simp)
    have hpl : (posLe t.s ((b - linOtherMin terms i) / t.c)).eval a = some false :=
      posLe_eval_false_of_not_true (k := (b - linOtherMin terms i) / t.c) hxt (by
        rw [← hl]
        exact hnotTrue _ hqReason)
    have hqFalse : l.eval a = some false := by rwa [hl]
    obtain ⟨x, hx, hnle⟩ := (eval_posLe_false_iff a t.s
      ((b - linOtherMin terms i) / t.c)).mp hpl
    have hxle : (b - linOtherMin terms i) / t.c < x := by omega
    have hmul := linPrunePos_newHi_lt_mul (c := t.c)
      (newHi := (b - linOtherMin terms i) / t.c) (x := x)
      (b := b) (other := linOtherMin terms i) hpos rfl hxle
    have hxxt : x = xt := by
      rw [hxt] at hx
      exact Option.some.inj hx.symm
    have hbig : b < linDotSum (terms.eraseIdx i) a + t.c * x := by
      unfold linOtherMin at hmul
      omega
    have hsum : linDotSum terms a = linDotSum (terms.eraseIdx i) a + t.c * x := by
      rw [hxxt]
      exact hsplit
    have hfinal : linDotSum terms a ≤ b := by
      rw [hd_eq] at hdle
      exact hdle
    rw [hsum] at hfinal
    omega
  · have hqReason : l ∈ reason := by
      rw [hreason]
      exact List.mem_append_right _ (by simp)
    have hnl : (negLe t.s (-((b - linOtherMin terms i) / (-t.c)) - 1)).eval a = some false :=
      negLe_eval_false_of_not_true
        (k := -((b - linOtherMin terms i) / (-t.c)) - 1) hxt (by
          rw [← hl]
          exact hnotTrue _ hqReason)
    have hqFalse : l.eval a = some false := by rwa [hl]
    obtain ⟨x, hx, hxle⟩ := (eval_negLe_false_iff a t.s
      (-((b - linOtherMin terms i) / (-t.c)) - 1)).mp hnl
    have hmul := linPruneNeg_mul_lt (c := t.c)
      (newLo := -((b - linOtherMin terms i) / (-t.c))) (x := x)
      (b := b) (other := linOtherMin terms i) hneg rfl hxle
    have hxxt : x = xt := by
      rw [hxt] at hx
      exact Option.some.inj hx.symm
    have hbig : b < linDotSum (terms.eraseIdx i) a + t.c * x := by
      unfold linOtherMin at hmul
      omega
    have hsum : linDotSum terms a = linDotSum (terms.eraseIdx i) a + t.c * x := by
      rw [hxxt]
      exact hsplit
    have hfinal : linDotSum terms a ≤ b := by
      rw [hd_eq] at hdle
      exact hdle
    rw [hsum] at hfinal
    omega

end LeanFzn.Engine

namespace LeanFzn.Engine

theorem linConflict_lits_evalLit_false (_p : CompiledProblem DomConstraint)
    (coeffs : List Int) (is : List Nat) (_b : Int) (view : EngineView)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (bds : Array (Int × Int))
    (hbds : linExtractBounds view.doms is.toArray = some bds)
    (hWF : ViewWF view is.toArray) :
    ∀ t ∈ linTerms coeffs.toArray is.toArray bds,
      (view.doms.getD t.s DomC.empty).evalLit
        (linMinNegLit t.s t.c t.lo t.hi) = some false := by
  intro t ht
  have hbdsize : bds.size = is.toArray.size := (linExtractBounds_spec hbds).1
  have htmem : t.s ∈ is.toArray.toList :=
    linTerms_slot_mem (cs := coeffs.toArray) (slots := is.toArray)
      (bds := bds) hsize hbdsize ht
  have hwf : (view.doms.getD t.s DomC.empty).WF := hWF.dom_wf htmem
  obtain ⟨hlo, hhi⟩ := linTerms_mem_bounds hsize hbds ht
  exact linMinNegLit_evalLit_false hwf hlo hhi

theorem linPrune_lit_evalLit_none (_p : CompiledProblem DomConstraint)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (bds : Array (Int × Int))
    (hbds : linExtractBounds view.doms is.toArray = some bds)
    (hWF : ViewWF view is.toArray)
    (hb : linTotalMin (linTerms coeffs.toArray is.toArray bds) ≤ b)
    {l : Literal} {reason : Clause}
    (hprune : (l, reason) ∈ linPrunes (linTerms coeffs.toArray is.toArray bds) b) :
    (view.doms.getD (atomSlot l.atom) DomC.empty).evalLit l = none := by
  let terms := linTerms coeffs.toArray is.toArray bds
  have hbdsize : bds.size = is.toArray.size := (linExtractBounds_spec hbds).1
  obtain ⟨i, t, hterm, hbranch⟩ := linPrunes_mem hprune
  have ht : t ∈ terms := by
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hterm
    exact List.mem_iff_getElem.mpr ⟨i, hlt, hget⟩
  have htmem : t.s ∈ is.toArray.toList :=
    linTerms_slot_mem (cs := coeffs.toArray) (slots := is.toArray)
      (bds := bds) hsize hbdsize ht
  have hwf : (view.doms.getD t.s DomC.empty).WF := hWF.dom_wf htmem
  obtain ⟨hlo, hhi⟩ := linTerms_mem_bounds hsize hbds ht
  rcases hbranch with ⟨hpos, hl, hlt, _⟩ | ⟨_, hneg, hl, hlt, _⟩
  · subst hl
    have hlok := linPrunePos_lo_le (terms := terms) (i := i) (t := t)
      (b := b) hterm hpos hb
    have hnew : (b - linOtherMin terms i) / t.c < t.hi := hlt
    simpa [atomSlot, posLe] using
      (evalLit_posLe_none (d := view.doms.getD t.s DomC.empty) hlo hhi hlok hnew)
  · subst hl
    have hhiNew := linPruneNeg_newLo_le_hi (terms := terms) (i := i) (t := t)
      (b := b) hterm hneg hb
    have hhiNew' : -((b - linOtherMin (linTerms coeffs.toArray is.toArray bds) i) /
        (-t.c)) ≤ t.hi := by
      simpa only [terms] using hhiNew
    have hlt' : t.lo < -((b - linOtherMin (linTerms coeffs.toArray is.toArray bds) i) /
        (-t.c)) := by
      simpa only [terms] using hlt
    have hlok : t.lo ≤ -((b - linOtherMin (linTerms coeffs.toArray is.toArray bds) i) /
        (-t.c)) - 1 := by omega
    have hhik : -((b - linOtherMin (linTerms coeffs.toArray is.toArray bds) i) /
        (-t.c)) - 1 < t.hi := by omega
    simpa [atomSlot, negLe] using
      (evalLit_negLe_none (d := view.doms.getD t.s DomC.empty) hlo hhi hlok hhik)

theorem atomSlot_linMinNegLit (s : Nat) (c lo hi : Int) :
    atomSlot (linMinNegLit s c lo hi).atom = s := by
  unfold linMinNegLit
  split <;> rfl

theorem linPrune_other_lits_evalLit_false (_p : CompiledProblem DomConstraint)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (bds : Array (Int × Int))
    (hbds : linExtractBounds view.doms is.toArray = some bds)
    (hWF : ViewWF view is.toArray)
    {l : Literal} {reason : Clause}
    (hprune : (l, reason) ∈ linPrunes (linTerms coeffs.toArray is.toArray bds) b) :
    ∀ q ∈ reason, q ≠ l →
      (view.doms.getD (atomSlot q.atom) DomC.empty).evalLit q = some false := by
  let terms := linTerms coeffs.toArray is.toArray bds
  have hbdsize : bds.size = is.toArray.size := (linExtractBounds_spec hbds).1
  obtain ⟨i, t, hterm, hbranch⟩ := linPrunes_mem hprune
  have hreason : reason = linOtherLits terms i ++ [l] := by
    rcases hbranch with ⟨_, _, _, hr⟩ | ⟨_, _, _, _, hr⟩ <;> exact hr
  intro q hq hne
  have hqOther : q ∈ linOtherLits terms i := by
    rw [hreason] at hq
    rcases List.mem_append.mp hq with h | h
    · exact h
    · exact absurd (List.mem_singleton.mp h) hne
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (by
    simpa [linOtherLits, linConflictLits] using hqOther)
  have hu' : u ∈ terms := List.mem_of_mem_eraseIdx hu
  have htmem : u.s ∈ is.toArray.toList :=
    linTerms_slot_mem (cs := coeffs.toArray) (slots := is.toArray)
      (bds := bds) hsize hbdsize hu'
  have hwf : (view.doms.getD u.s DomC.empty).WF := hWF.dom_wf htmem
  obtain ⟨hlo, hhi⟩ := linTerms_mem_bounds hsize hbds hu'
  simpa [atomSlot_linMinNegLit] using linMinNegLit_evalLit_false hwf hlo hhi

def linPrunesWith (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : LinImplied p coeffs is b)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (bds : Array (Int × Int))
    (hbds : linExtractBounds view.doms is.toArray = some bds) :
    Array (PLit × EClause p T) :=
  ((linPrunes (linTerms coeffs.toArray is.toArray bds) b).attach.map fun q =>
    (pLit q.1.1, EClause.ofLiterals p T q.1.2
      (linPrunes_sound p coeffs is b view hmem hsize bds hbds q.1.1 q.1.2 q.2))).toArray

theorem linPrunesWith_mem (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : LinImplied p coeffs is b)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (bds : Array (Int × Int))
    (hbds : linExtractBounds view.doms is.toArray = some bds)
    {q : PLit × EClause p T}
    (hq : q ∈ (linPrunesWith p T coeffs is b view hmem hsize bds hbds).toList) :
    ∃ (l : Literal) (reason : Clause),
      (l, reason) ∈ linPrunes (linTerms coeffs.toArray is.toArray bds) b ∧
        q.1.lit = l ∧ T.decodeClause q.2.lits = reason ∧
        Entailed p reason := by
  unfold linPrunesWith at hq
  rw [Array.mem_toList_iff, List.mem_toArray, List.mem_map] at hq
  obtain ⟨x, hx, rfl⟩ := hq
  refine ⟨x.1.1, x.1.2, x.2, rfl, ?_, ?_⟩
  · change T.decodeClause (x.1.2.toArray.map pLit) = x.1.2
    exact LitTable.decodeClause_map_pLit T x.1.2
  · change Entailed p x.1.2
    rw [← LitTable.decodeClause_map_pLit T x.1.2]
    exact (EClause.ofLiterals p T x.1.2
      (linPrunes_sound p coeffs is b view hmem hsize bds hbds x.1.1 x.1.2 x.2)).ent

def linLeOutWith (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : LinImplied p coeffs is b)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (bds : Array (Int × Int))
    (hbds : linExtractBounds view.doms is.toArray = some bds) : PropOut p T :=
  let terms := linTerms coeffs.toArray is.toArray bds
  if hconf : b < linTotalMin terms then
    .conflict (EClause.ofLiterals p T (linConflictLits terms)
      (linConflict_entailed p coeffs is b view hmem hsize bds hbds hconf))
  else
    let ps := linPrunesWith p T coeffs is b view hmem hsize bds hbds
    if ps.isEmpty then .fix else .prune ps

/-! ## Direct-Array PLit linear output (`S11c`)

Builds conflict and prune `Array PLit` clauses directly from hoisted
`(cs, slots, bds)` arrays without allocating `List LinTerm`, `Array LinTerm`,
`List Literal`, or calling `List.toArray` / `Array.map pLit`. -/

private def arrayErasePushGo {α : Type} (base : Array α) (skip i : Nat)
    (acc : Array α) : Array α :=
  if h : i < base.size then
    if i == skip then arrayErasePushGo base skip (i + 1) acc
    else arrayErasePushGo base skip (i + 1) (acc.push base[i])
  else acc
termination_by base.size - i

/-- Copy `base` skipping index `skip` and append `x` in a single pre-sized array pass. -/
def arrayErasePush {α : Type} (base : Array α) (skip : Nat) (x : α) : Array α :=
  (arrayErasePushGo base skip 0 (Array.mkEmpty base.size)).push x

private theorem arrayErasePushGo_toList {α : Type} (base : Array α) (skip : Nat) :
    ∀ (k i : Nat) (acc : Array α), base.size - i = k →
      (arrayErasePushGo base skip i acc).toList =
        acc.toList ++ (if i ≤ skip then (base.toList.drop i).eraseIdx (skip - i)
                       else base.toList.drop i) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro i acc hk
      rw [arrayErasePushGo.eq_1]
      by_cases hi : i < base.size
      · simp only [hi, ↓reduceDIte]
        have hdrop : base.toList.drop i = base[i] :: base.toList.drop (i + 1) := by
          rw [List.drop_eq_getElem_cons (by simpa using hi)]; simp
        by_cases hskip : i = skip
        · subst hskip
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [ih (base.size - (i + 1)) (by omega) (i + 1) acc rfl]
          have hnot : ¬ (i + 1 ≤ i) := by omega
          have hle : i ≤ i := Nat.le_refl _
          simp only [hnot, hle, ↓reduceIte, Nat.sub_self, hdrop, List.eraseIdx_cons_zero]
        · have hb : (i == skip) = false := beq_false_of_ne hskip
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
          rw [ih (base.size - (i + 1)) (by omega) (i + 1) (acc.push base[i]) rfl]
          rw [Array.toList_push, List.append_assoc, List.singleton_append]
          by_cases hle : i ≤ skip
          · have hlt : i + 1 ≤ skip := by omega
            have hsub : skip - i = (skip - (i + 1)) + 1 := by omega
            simp only [hle, hlt, ↓reduceIte, hdrop, hsub, List.eraseIdx_cons_succ]
          · have hnot : ¬ (i + 1 ≤ skip) := by omega
            simp only [hle, hnot, ↓reduceIte, hdrop]
      · simp only [hi, ↓reduceDIte]
        have hdrop : base.toList.drop i = [] :=
          List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt hi)
        rw [hdrop]
        split <;> simp

theorem arrayErasePush_toList {α : Type} (base : Array α) (skip : Nat) (x : α) :
    (arrayErasePush base skip x).toList = base.toList.eraseIdx skip ++ [x] := by
  unfold arrayErasePush
  rw [Array.toList_push, arrayErasePushGo_toList base skip base.size 0 _ (by omega)]
  simp

private def linMinPLitsArrGo (cs : Array Int) (slots : Array Nat)
    (bds : Array (Int × Int)) (i : Nat) (acc : Array PLit) : Array PLit :=
  if h : i < slots.size then
    let c := cs[i]!
    let s := slots[i]
    let bd := bds[i]!
    linMinPLitsArrGo cs slots bds (i + 1) (acc.push (pLit (linMinNegLit s c bd.1 bd.2)))
  else acc
termination_by slots.size - i

/-- Direct pre-sized `Array PLit` of `linMinNegLit` for all terms. -/
def linMinPLitsArr (cs : Array Int) (slots : Array Nat) (bds : Array (Int × Int)) :
    Array PLit :=
  linMinPLitsArrGo cs slots bds 0 (Array.mkEmpty slots.size)

private theorem linMinPLitsArrGo_toList (cs : Array Int) (slots : Array Nat)
    (bds : Array (Int × Int)) (hcs : cs.size = slots.size) (hbds : bds.size = slots.size) :
    ∀ (k i : Nat) (acc : Array PLit), slots.size - i = k →
      (linMinPLitsArrGo cs slots bds i acc).toList =
        acc.toList ++ ((linTerms cs slots bds).drop i).map (fun t => pLit (linMinNegLit t.s t.c t.lo t.hi)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro i acc hk
      rw [linMinPLitsArrGo.eq_1]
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

theorem linMinPLitsArr_toList {cs : Array Int} {slots : Array Nat}
    {bds : Array (Int × Int)} (hcs : cs.size = slots.size) (hbds : bds.size = slots.size) :
    (linMinPLitsArr cs slots bds).toList =
      (linConflictLits (linTerms cs slots bds)).map pLit := by
  unfold linMinPLitsArr linConflictLits
  rw [linMinPLitsArrGo_toList cs slots bds hcs hbds slots.size 0 _ (by omega)]
  simp [List.map_map, Function.comp_def]

private def linMinSummaryGo (cs : Array Int) (bds : Array (Int × Int))
    (i : Nat) (tmin maxSpan : Int) : Int × Int :=
  if h : i < cs.size then
    let c := cs[i]
    let bd := bds[i]!
    let lo := bd.1
    let hi := bd.2
    if lo == hi then
      let v := if c == 1 then lo else if c == -1 then -lo else c * lo
      linMinSummaryGo cs bds (i + 1) (tmin + v) maxSpan
    else if c == 1 then
      let sp := hi - lo
      linMinSummaryGo cs bds (i + 1) (tmin + lo) (if sp > maxSpan then sp else maxSpan)
    else if c == -1 then
      let sp := hi - lo
      linMinSummaryGo cs bds (i + 1) (tmin - hi) (if sp > maxSpan then sp else maxSpan)
    else if 0 ≤ c then
      let tlo := c * lo
      let sp := c * hi - tlo
      linMinSummaryGo cs bds (i + 1) (tmin + tlo) (if sp > maxSpan then sp else maxSpan)
    else
      let tlo := c * hi
      let sp := c * lo - tlo
      linMinSummaryGo cs bds (i + 1) (tmin + tlo) (if sp > maxSpan then sp else maxSpan)
  else (tmin, maxSpan)
termination_by cs.size - i

def linTermSpan (t : LinTerm) : Int :=
  if 0 ≤ t.c then t.c * (t.hi - t.lo) else (-t.c) * (t.hi - t.lo)

private theorem linMinSummaryGo_spec (cs : Array Int) (slots : Array Nat)
    (bds : Array (Int × Int)) (hcs : cs.size = slots.size) (hbds : bds.size = slots.size) :
    ∀ (k i : Nat) (tmin maxSpan : Int), cs.size - i = k → 0 ≤ maxSpan →
      let r := linMinSummaryGo cs bds i tmin maxSpan
      r.1 = tmin + linTotalMin ((linTerms cs slots bds).drop i) ∧
      maxSpan ≤ r.2 ∧
      (∀ t ∈ (linTerms cs slots bds).drop i, linTermSpan t ≤ r.2) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro i tmin maxSpan hk hms0
      rw [linMinSummaryGo.eq_1]
      by_cases hi : i < cs.size
      · simp only [hi, ↓reduceDIte]
        have his : i < slots.size := by omega
        have hlen : (linTerms cs slots bds).length = slots.size := linTerms_length hcs hbds
        have hi' : i < (linTerms cs slots bds).length := by omega
        obtain ⟨c, s, lo, hi2, hc, hs, hb, hte⟩ := linTerms_getElem?_some hcs hbds his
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
        rw [hci, hbi, hdrop, linTotalMin]
        dsimp only
        have hstep : ∀ (tlo sp : Int),
            tlo = LinTerm.min ⟨c, s, lo, hi2⟩ →
            linTermSpan ⟨c, s, lo, hi2⟩ ≤ sp →
            let ms := if sp > maxSpan then sp else maxSpan
            let r := linMinSummaryGo cs bds (i + 1) (tmin + tlo) ms
            r.1 = tmin + (linTotalMin ((linTerms cs slots bds).drop (i + 1)) +
              LinTerm.min ⟨c, s, lo, hi2⟩) ∧
            maxSpan ≤ r.2 ∧
            ∀ u ∈ (⟨c, s, lo, hi2⟩ :: (linTerms cs slots bds).drop (i + 1)), linTermSpan u ≤ r.2 := by
          intro tlo sp htlo hsp
          have hrec := ih (cs.size - (i + 1)) (by omega) (i + 1) (tmin + tlo)
            (if sp > maxSpan then sp else maxSpan) rfl (by split <;> omega)
          dsimp only at hrec ⊢
          have hms1 : maxSpan ≤ (if sp > maxSpan then sp else maxSpan) := by split <;> omega
          have hms2 : sp ≤ (if sp > maxSpan then sp else maxSpan) := by split <;> omega
          refine ⟨by omega, by omega, ?_⟩
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · omega
          · exact hrec.2.2 u hu'
        by_cases hEq : (lo == hi2) = true
        · simp only [hEq, ↓reduceIte]
          have hlo : lo = hi2 := beq_iff_eq.mp hEq
          subst hlo
          have hv : (if (c == 1) = true then lo else if (c == -1) = true then -lo else c * lo) =
              LinTerm.min ⟨c, s, lo, lo⟩ := by
            simp only [LinTerm.min, linTermMin]
            by_cases hc1 : (c == 1) = true
            · have : c = 1 := beq_iff_eq.mp hc1; subst this; simp
            · by_cases hcm1 : (c == -1) = true
              · have : c = -1 := beq_iff_eq.mp hcm1; subst this; simp
              · simp [hc1, hcm1]
          have hrec := ih (cs.size - (i + 1)) (by omega) (i + 1)
            (tmin + (if (c == 1) = true then lo else if (c == -1) = true then -lo else c * lo))
            maxSpan rfl hms0
          dsimp only at hrec ⊢
          have hsp0 : linTermSpan ⟨c, s, lo, lo⟩ = 0 := by
            simp [linTermSpan]
          refine ⟨by rw [hv] at hrec ⊢; omega, hrec.2.1, ?_⟩
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · rw [hsp0]; exact Int.le_trans hms0 hrec.2.1
          · exact hrec.2.2 u hu'
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
          by_cases hc1 : (c == 1) = true
          · simp only [hc1, ↓reduceIte]
            have : c = 1 := beq_iff_eq.mp hc1; subst this
            exact hstep lo (hi2 - lo) (by simp [LinTerm.min, linTermMin])
              (by simp [linTermSpan])
          · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
            by_cases hcm1 : (c == -1) = true
            · simp only [hcm1, ↓reduceIte]
              have : c = -1 := beq_iff_eq.mp hcm1; subst this
              have hsub : tmin - hi2 = tmin + (-hi2) := by omega
              rw [hsub]
              exact hstep (-hi2) (hi2 - lo) (by simp [LinTerm.min, linTermMin])
                (by
                  have hneg1 : ¬ (0 : Int) ≤ -1 := by decide
                  simp [linTermSpan, hneg1])
            · simp only [hcm1, Bool.false_eq_true, ↓reduceIte]
              by_cases hpos : 0 ≤ c
              · simp only [hpos, ↓reduceIte]
                exact hstep (c * lo) (c * hi2 - c * lo)
                  (by simp [LinTerm.min, linTermMin, hpos])
                  (by simp [linTermSpan, hpos, Int.mul_sub])
              · simp only [hpos, ↓reduceIte]
                exact hstep (c * hi2) (c * lo - c * hi2)
                  (by simp [LinTerm.min, linTermMin, hpos])
                  (by simp [linTermSpan, hpos, Int.mul_sub, Int.neg_mul]; omega)
      · simp only [hi, ↓reduceDIte]
        have hlen : (linTerms cs slots bds).length = slots.size := linTerms_length hcs hbds
        rw [List.drop_eq_nil_of_le (by omega), linTotalMin]
        refine ⟨by omega, Int.le_refl _, by intro _ hm; simp at hm⟩

theorem list_map_eraseIdx_gen {α β : Type} (f : α → β) (xs : List α) (i : Nat) :
    (xs.map f).eraseIdx i = (xs.eraseIdx i).map f := by
  induction xs generalizing i with
  | nil => simp
  | cons a as ih => cases i <;> simp [ih]

theorem list_map_eraseIdx_pLit (xs : List Literal) (i : Nat) :
    (xs.map pLit).eraseIdx i = (xs.eraseIdx i).map pLit :=
  list_map_eraseIdx_gen pLit xs i

/-- Direct-`Array PLit` linear-`≤` prune loop over hoisted `(cs, slots, bds)`. -/
def linLePrunesArrGo (p : CompiledProblem DomConstraint) (T : LitTable)
    (cs : Array Int) (slots : Array Nat) (bds : Array (Int × Int))
    (total b slack : Int) (base : Array PLit)
    (hcs : cs.size = slots.size) (hbds : bds.size = slots.size)
    (htot : total = linTotalMin (linTerms cs slots bds))
    (hsl : slack = b - total)
    (hbase : base.toList = (linConflictLits (linTerms cs slots bds)).map pLit)
    (hent : ∀ l r, (l, r) ∈ linPrunes (linTerms cs slots bds) b → Entailed p r)
    (i : Nat) (acc : Array (PLit × EClause p T)) : Array (PLit × EClause p T) :=
  if hi : i < slots.size then
    let c := cs[i]'(by omega)
    let s := slots[i]
    let bd := bds[i]'(by omega)
    let lo := bd.1
    let hi2 := bd.2
    if hpos : 0 < c then
      if hsp : slack < c * (hi2 - lo) then
        let newHi := (b - (total - c * lo)) / c
        if hlt : newHi < hi2 then
          let lit := posLe s newHi
          let pl := pLit lit
          let lits := arrayErasePush base i pl
          let ec : EClause p T := ⟨lits, by
            have hdec : T.decodeClause lits =
                linOtherLits (linTerms cs slots bds) i ++ [lit] := by
              change lits.toList.map PLit.lit = _
              rw [arrayErasePush_toList, hbase, List.map_append, List.map_singleton,
                list_map_eraseIdx_pLit, List.map_map]
              have hid : (PLit.lit ∘ pLit) = id := by funext x; rfl
              rw [hid, List.map_id]
              simp only [linOtherLits, linConflictLits, list_map_eraseIdx_gen]
              rfl
            rw [hdec]
            apply hent lit
            unfold linPrunes
            rw [List.mem_filterMap]
            refine ⟨i, List.mem_range.mpr (by rw [linTerms_length hcs hbds]; exact hi), ?_⟩
            obtain ⟨c', s', lo', hi2', hc', hs', hb', hte⟩ := linTerms_getElem?_some hcs hbds hi
            have hcEq : c' = c := by
              rw [Array.getElem?_eq_getElem (by omega)] at hc'; exact (Option.some.inj hc').symm
            have hsEq : s' = s := by
              rw [Array.getElem?_eq_getElem hi] at hs'; exact (Option.some.inj hs').symm
            have hbEq : (lo', hi2') = (lo, hi2) := by
              rw [Array.getElem?_eq_getElem (by omega)] at hb'; exact (Option.some.inj hb').symm
            injection hbEq with hloEq hhiEq
            subst hcEq; subst hsEq; subst hloEq; subst hhiEq
            rw [hte]
            have hsum := linTotalMin_eq_eraseIdx_add hte
            have hmin : LinTerm.min ⟨c, s, lo, hi2⟩ = c * lo := by
              simp [LinTerm.min, linTermMin, Int.le_of_lt hpos]
            have hother : linOtherMin (linTerms cs slots bds) i = total - c * lo := by
              unfold linOtherMin; omega
            dsimp only [newHi] at hlt
            simp only [hother, hpos, hlt, ↓reduceIte, lit, newHi]⟩
          linLePrunesArrGo p T cs slots bds total b slack base hcs hbds htot hsl hbase hent (i + 1) (acc.push (pl, ec))
        else
          linLePrunesArrGo p T cs slots bds total b slack base hcs hbds htot hsl hbase hent (i + 1) acc
      else
        linLePrunesArrGo p T cs slots bds total b slack base hcs hbds htot hsl hbase hent (i + 1) acc
    else if hneg : c < 0 then
      if hsp : slack < (-c) * (hi2 - lo) then
        let newLo := -((b - (total - c * hi2)) / (-c))
        if hlt : lo < newLo then
          let lit := negLe s (newLo - 1)
          let pl := pLit lit
          let lits := arrayErasePush base i pl
          let ec : EClause p T := ⟨lits, by
            have hdec : T.decodeClause lits =
                linOtherLits (linTerms cs slots bds) i ++ [lit] := by
              change lits.toList.map PLit.lit = _
              rw [arrayErasePush_toList, hbase, List.map_append, List.map_singleton,
                list_map_eraseIdx_pLit, List.map_map]
              have hid : (PLit.lit ∘ pLit) = id := by funext x; rfl
              rw [hid, List.map_id]
              simp only [linOtherLits, linConflictLits, list_map_eraseIdx_gen]
              rfl
            rw [hdec]
            apply hent lit
            unfold linPrunes
            rw [List.mem_filterMap]
            refine ⟨i, List.mem_range.mpr (by rw [linTerms_length hcs hbds]; exact hi), ?_⟩
            obtain ⟨c', s', lo', hi2', hc', hs', hb', hte⟩ := linTerms_getElem?_some hcs hbds hi
            have hcEq : c' = c := by
              rw [Array.getElem?_eq_getElem (by omega)] at hc'; exact (Option.some.inj hc').symm
            have hsEq : s' = s := by
              rw [Array.getElem?_eq_getElem hi] at hs'; exact (Option.some.inj hs').symm
            have hbEq : (lo', hi2') = (lo, hi2) := by
              rw [Array.getElem?_eq_getElem (by omega)] at hb'; exact (Option.some.inj hb').symm
            injection hbEq with hloEq hhiEq
            subst hcEq; subst hsEq; subst hloEq; subst hhiEq
            rw [hte]
            have hsum := linTotalMin_eq_eraseIdx_add hte
            have hmin : LinTerm.min ⟨c, s, lo, hi2⟩ = c * hi2 := by
              have hnot : ¬ 0 ≤ c := by omega
              simp [LinTerm.min, linTermMin, hnot]
            have hother : linOtherMin (linTerms cs slots bds) i = total - c * hi2 := by
              unfold linOtherMin; omega
            dsimp only [newLo] at hlt
            simp only [hother, hpos, hneg, hlt, ↓reduceIte, lit, newLo]⟩
          linLePrunesArrGo p T cs slots bds total b slack base hcs hbds htot hsl hbase hent (i + 1) (acc.push (pl, ec))
        else
          linLePrunesArrGo p T cs slots bds total b slack base hcs hbds htot hsl hbase hent (i + 1) acc
      else
        linLePrunesArrGo p T cs slots bds total b slack base hcs hbds htot hsl hbase hent (i + 1) acc
    else
      linLePrunesArrGo p T cs slots bds total b slack base hcs hbds htot hsl hbase hent (i + 1) acc
  else acc
termination_by slots.size - i

theorem list_prune_eq_of_proj {p : CompiledProblem DomConstraint} {T : LitTable}
    {xs ys : List (PLit × EClause p T)}
    (h : xs.map (fun q => (q.1, q.2.lits.toList)) = ys.map (fun q => (q.1, q.2.lits.toList))) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
      cases ys with
      | nil => simp at h
      | cons y ys =>
          simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
          rcases x with ⟨px, ⟨lx, ex⟩⟩
          rcases y with ⟨py, ⟨ly, ey⟩⟩
          simp only at h
          obtain ⟨⟨rfl, hl⟩, htl⟩ := h
          have hl' : lx = ly := Array.toList_inj.mp hl
          subst hl'
          exact congrArg _ (ih htl)

theorem linLePrunesArrGo_proj (p : CompiledProblem DomConstraint) (T : LitTable)
    (cs : Array Int) (slots : Array Nat) (bds : Array (Int × Int))
    (total b slack : Int) (base : Array PLit)
    (hcs : cs.size = slots.size) (hbds : bds.size = slots.size)
    (htot : total = linTotalMin (linTerms cs slots bds))
    (hsl : slack = b - total)
    (hbase : base.toList = (linConflictLits (linTerms cs slots bds)).map pLit)
    (hent : ∀ l r, (l, r) ∈ linPrunes (linTerms cs slots bds) b → Entailed p r) :
    ∀ (k i : Nat) (acc : Array (PLit × EClause p T)), slots.size - i = k →
      (linLePrunesArrGo p T cs slots bds total b slack base hcs hbds htot hsl hbase hent i acc).toList.map
        (fun q => (q.1, q.2.lits.toList)) =
        acc.toList.map (fun q => (q.1, q.2.lits.toList)) ++
          ((List.range' i (slots.size - i)).filterMap fun j =>
            match (linTerms cs slots bds)[j]? with
            | none => none
            | some t =>
                let otherMin := linOtherMin (linTerms cs slots bds) j
                if 0 < t.c then
                  let newHi := (b - otherMin) / t.c
                  if newHi < t.hi then
                    some (posLe t.s newHi, linOtherLits (linTerms cs slots bds) j ++ [posLe t.s newHi])
                  else none
                else if t.c < 0 then
                  let newLo := -((b - otherMin) / (-t.c))
                  if t.lo < newLo then
                    some (negLe t.s (newLo - 1), linOtherLits (linTerms cs slots bds) j ++ [negLe t.s (newLo - 1)])
                  else none
                else none).map (fun q => (pLit q.1, q.2.map pLit)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro i acc hk
      rw [linLePrunesArrGo.eq_1]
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
        have hsum := linTotalMin_eq_eraseIdx_add hte
        by_cases hpos : 0 < c
        · have hmin : LinTerm.min ⟨c, s, lo, hi2⟩ = c * lo := by
            simp [LinTerm.min, linTermMin, Int.le_of_lt hpos]
          have hother : linOtherMin (linTerms cs slots bds) i = total - c * lo := by
            unfold linOtherMin; omega
          simp only [hpos, hother, ↓reduceIte, ↓reduceDIte]
          by_cases hlt : (b - (total - c * lo)) / c < hi2
          · have hsp : slack < c * (hi2 - lo) := by
              have h1 := (Int.ediv_lt_iff_lt_mul hpos).mp hlt
              rw [Int.mul_comm hi2 c] at h1
              rw [Int.mul_sub]
              omega
            simp only [hsp, hlt, ↓reduceIte, ↓reduceDIte, List.map_cons]
            rw [ih (slots.size - (i + 1)) (by omega) (i + 1) _ rfl]
            rw [Array.toList_push, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
            congr 1; congr 1; congr 1
            rw [arrayErasePush_toList, hbase, list_map_eraseIdx_pLit]
            simp [linOtherLits, linConflictLits, list_map_eraseIdx_gen]
          · simp only [hlt, ↓reduceIte, ↓reduceDIte]
            by_cases hsp : slack < c * (hi2 - lo)
            · simp only [hsp, ↓reduceDIte]
              exact ih (slots.size - (i + 1)) (by omega) (i + 1) acc rfl
            · simp only [hsp, ↓reduceDIte]
              exact ih (slots.size - (i + 1)) (by omega) (i + 1) acc rfl
        · simp only [hpos, ↓reduceIte, ↓reduceDIte]
          by_cases hneg : c < 0
          · have hmin : LinTerm.min ⟨c, s, lo, hi2⟩ = c * hi2 := by
              have hnot : ¬ 0 ≤ c := by omega
              simp [LinTerm.min, linTermMin, hnot]
            have hother : linOtherMin (linTerms cs slots bds) i = total - c * hi2 := by
              unfold linOtherMin; omega
            simp only [hneg, hother, ↓reduceIte, ↓reduceDIte]
            by_cases hlt : lo < -((b - (total - c * hi2)) / (-c))
            · have hsp : slack < (-c) * (hi2 - lo) := by
                have hdivlt : (b - (total - c * hi2)) / (-c) < -lo := by omega
                have h1 := (Int.ediv_lt_iff_lt_mul (show 0 < -c by omega)).mp hdivlt
                rw [Int.mul_sub, Int.neg_mul, Int.neg_mul]
                have h2 : (-lo) * (-c) = c * lo := by rw [Int.neg_mul_neg, Int.mul_comm]
                omega
              simp only [hsp, hlt, ↓reduceIte, ↓reduceDIte, List.map_cons]
              rw [ih (slots.size - (i + 1)) (by omega) (i + 1) _ rfl]
              rw [Array.toList_push, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
              congr 1; congr 1; congr 1
              rw [arrayErasePush_toList, hbase, list_map_eraseIdx_pLit]
              simp [linOtherLits, linConflictLits, list_map_eraseIdx_gen]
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

/-- Zero-list-allocation `linLe` output operating directly on hoisted `(cs, slots, bds)`. -/
def linLeOutArr (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (cs : Array Int) (slots : Array Nat)
    (b : Int) (view : EngineView)
    (hmem : LinImplied p coeffs is b)
    (hcsEq : cs = coeffs.toArray) (hslotsEq : slots = is.toArray)
    (hsize : cs.size = slots.size)
    (bds : Array (Int × Int))
    (hbds : linExtractBounds view.doms slots = some bds) : PropOut p T :=
  have hbdsize : bds.size = slots.size := (linExtractBounds_spec hbds).1
  let sum := linMinSummaryGo cs bds 0 0 0
  let totalMin := sum.1
  let maxSpan := sum.2
  have hspec := linMinSummaryGo_spec cs slots bds hsize hbdsize cs.size 0 0 0 (by omega) (Int.le_refl 0)
  have htot : totalMin = linTotalMin (linTerms cs slots bds) := by
    have := hspec.1; simpa [totalMin, sum] using this
  if hconf : b < totalMin then
    let base := linMinPLitsArr cs slots bds
    .conflict ⟨base, by
      have hdec : T.decodeClause base = linConflictLits (linTerms cs slots bds) := by
        change base.toList.map PLit.lit = _
        rw [linMinPLitsArr_toList hsize hbdsize, List.map_map]
        have hid : (PLit.lit ∘ pLit) = id := by funext x; rfl
        rw [hid, List.map_id]
      rw [hdec]
      subst hcsEq; subst hslotsEq
      exact linConflict_entailed p coeffs is b view hmem hsize bds hbds (by omega)⟩
  else if maxSpan ≤ b - totalMin then .fix
  else
    let base := linMinPLitsArr cs slots bds
    let ps := linLePrunesArrGo p T cs slots bds totalMin b (b - totalMin) base
      hsize hbdsize htot rfl (linMinPLitsArr_toList hsize hbdsize)
      (fun l r hr => by
        subst hcsEq; subst hslotsEq
        exact linPrunes_sound p coeffs is b view hmem hsize bds hbds l r hr)
      0 (Array.mkEmpty 4)
    if ps.isEmpty then .fix else .prune ps

theorem list_attach_map_ofLiterals_proj (p : CompiledProblem DomConstraint) (T : LitTable)
    (xs : List (Literal × Clause)) (hf : ∀ x ∈ xs, Entailed p x.2) :
    (xs.attach.map (fun q => (pLit q.1.1, EClause.ofLiterals p T q.1.2 (hf q.1 q.2)))).map
      (fun q => (q.1, q.2.lits.toList)) =
    xs.map (fun q => (pLit q.1, q.2.map pLit)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.attach_cons, List.map_cons, List.map_cons, List.map_cons]
      congr 1
      · simp [EClause.ofLiterals, EClause.ofLits]
      · have hih := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
        rw [List.map_map] at hih
        rw [List.map_map, List.map_map]
        exact hih

theorem linLeOutArr_eq (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (cs : Array Int) (slots : Array Nat)
    (b : Int) (view : EngineView)
    (hmem : LinImplied p coeffs is b)
    (hcsEq : cs = coeffs.toArray) (hslotsEq : slots = is.toArray)
    (hsize : cs.size = slots.size)
    (bds : Array (Int × Int))
    (hbds : linExtractBounds view.doms slots = some bds) :
    linLeOutArr p T coeffs is cs slots b view hmem hcsEq hslotsEq hsize bds hbds =
      linLeOutWith p T coeffs is b view hmem (by rw [← hcsEq, ← hslotsEq]; exact hsize)
        bds (by rw [← hslotsEq]; exact hbds) := by
  subst hcsEq; subst hslotsEq
  unfold linLeOutArr linLeOutWith
  dsimp only
  have hbdsize : bds.size = is.toArray.size := (linExtractBounds_spec hbds).1
  have hspec := linMinSummaryGo_spec coeffs.toArray is.toArray bds hsize hbdsize
    coeffs.toArray.size 0 0 0 (by omega) (Int.le_refl 0)
  dsimp only at hspec
  have htot : (linMinSummaryGo coeffs.toArray bds 0 0 0).1 =
      linTotalMin (linTerms coeffs.toArray is.toArray bds) := by simpa using hspec.1
  by_cases hconf : b < linTotalMin (linTerms coeffs.toArray is.toArray bds)
  · have hconf' : b < (linMinSummaryGo coeffs.toArray bds 0 0 0).1 := by rw [htot]; exact hconf
    rw [dite_eq_left hconf', dite_eq_left hconf]
    congr 1
    have hlits : linMinPLitsArr coeffs.toArray is.toArray bds =
        (EClause.ofLiterals p T (linConflictLits (linTerms coeffs.toArray is.toArray bds))
          (linConflict_entailed p coeffs is b view hmem hsize bds hbds hconf)).lits := by
      apply Array.toList_inj.mp
      rw [linMinPLitsArr_toList hsize hbdsize]
      simp [EClause.ofLiterals, EClause.ofLits]
    cases hec : EClause.ofLiterals p T (linConflictLits (linTerms coeffs.toArray is.toArray bds))
        (linConflict_entailed p coeffs is b view hmem hsize bds hbds hconf) with
    | mk lits ent =>
        simp only [hec] at hlits
        subst hlits
        rfl
  · have hconf' : ¬ b < (linMinSummaryGo coeffs.toArray bds 0 0 0).1 := by rw [htot]; exact hconf
    rw [dite_eq_right hconf', dite_eq_right hconf]
    by_cases hsp : (linMinSummaryGo coeffs.toArray bds 0 0 0).2 ≤
        b - (linMinSummaryGo coeffs.toArray bds 0 0 0).1
    · rw [ite_eq_left hsp]
      have hnil : linPrunes (linTerms coeffs.toArray is.toArray bds) b = [] := by
        cases hp : linPrunes (linTerms coeffs.toArray is.toArray bds) b with
        | nil => rfl
        | cons q qs =>
            have hmemq : q ∈ linPrunes (linTerms coeffs.toArray is.toArray bds) b := by rw [hp]; simp
            obtain ⟨l, r⟩ := q
            obtain ⟨i, t, hterm, hbr⟩ := linPrunes_mem hmemq
            have ht : t ∈ linTerms coeffs.toArray is.toArray bds := List.mem_of_getElem? hterm
            have hle := hspec.2.2 t (by simpa using ht)
            have hsum := linTotalMin_eq_eraseIdx_add hterm
            rcases hbr with ⟨hpos, _, hlt, _⟩ | ⟨_, hneg, _, hlt, _⟩
            · have hmin : t.min = t.c * t.lo := by simp [LinTerm.min, linTermMin, Int.le_of_lt hpos]
              have hsp_eq : linTermSpan t = t.c * (t.hi - t.lo) := by
                simp [linTermSpan, Int.le_of_lt hpos]
              have h1 := (Int.ediv_lt_iff_lt_mul hpos).mp hlt
              rw [Int.mul_comm t.hi t.c] at h1
              rw [hsp_eq, Int.mul_sub] at hle
              unfold linOtherMin at h1; omega
            · have hnot : ¬ 0 ≤ t.c := by omega
              have hmin : t.min = t.c * t.hi := by simp [LinTerm.min, linTermMin, hnot]
              have hsp_eq : linTermSpan t = (-t.c) * (t.hi - t.lo) := by
                simp [linTermSpan, hnot]
              have hdivlt : (b - linOtherMin (linTerms coeffs.toArray is.toArray bds) i) / (-t.c) < -t.lo := by omega
              have h1 := (Int.ediv_lt_iff_lt_mul (show 0 < -t.c by omega)).mp hdivlt
              have h2 : (-t.lo) * (-t.c) = t.c * t.lo := by rw [Int.neg_mul_neg, Int.mul_comm]
              rw [hsp_eq, Int.mul_sub, Int.neg_mul, Int.neg_mul] at hle
              unfold linOtherMin at h1; omega
      simp [linPrunesWith, hnil]
    · rw [ite_eq_right hsp]
      have hps : linLePrunesArrGo p T coeffs.toArray is.toArray bds
          (linMinSummaryGo coeffs.toArray bds 0 0 0).1 b
          (b - (linMinSummaryGo coeffs.toArray bds 0 0 0).1)
          (linMinPLitsArr coeffs.toArray is.toArray bds) hsize hbdsize htot rfl
          (linMinPLitsArr_toList hsize hbdsize)
          (fun l r hr => linPrunes_sound p coeffs is b view hmem hsize bds hbds l r hr)
          0 (Array.mkEmpty 4) =
          linPrunesWith p T coeffs is b view hmem hsize bds hbds := by
        apply Array.toList_inj.mp
        apply list_prune_eq_of_proj
        rw [linLePrunesArrGo_proj p T coeffs.toArray is.toArray bds _ b _ _
          hsize hbdsize htot rfl (linMinPLitsArr_toList hsize hbdsize) _ is.toArray.size 0 _ (by omega)]
        unfold linPrunesWith linPrunes
        have hlen : (linTerms coeffs.toArray is.toArray bds).length = is.toArray.size :=
          linTerms_length hsize hbdsize
        have hrange : List.range' 0 (is.toArray.size - 0) = List.range (linTerms coeffs.toArray is.toArray bds).length := by
          rw [Nat.sub_zero, hlen, List.range_eq_range']
        rw [hrange]
        have hemp : (Array.mkEmpty (α := PLit × EClause p T) 4).toList = [] := rfl
        rw [hemp, List.map_nil, List.nil_append, List.toList_toArray]
        exact (list_attach_map_ofLiterals_proj p T _ (fun x hx =>
          linPrunes_sound p coeffs is b view hmem hsize bds hbds x.1 x.2 hx)).symm
      rw [hps]

/-- Computable test for the constraint this propagator was built from. -/
def linLeMatches (coeffs : List Int) (is : List Nat) (b : Int)
    (dc : DomConstraint) : Bool :=
  match dc with
  | .linLe cs js b' => cs == coeffs && js == is && b' == b
  | _ => false

theorem linLeMatches_spec {coeffs : List Int} {is : List Nat} {b : Int}
    {dc : DomConstraint} (h : linLeMatches coeffs is b dc = true) :
    dc = .linLe coeffs is b := by
  unfold linLeMatches at h
  split at h
  · rename_i cs js b'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    rfl
  · simp at h

theorem linLeHmemOfFind (p : CompiledProblem DomConstraint)
    (coeffs : List Int) (is : List Nat) (b : Int) {dc : DomConstraint}
    (hfind : p.constraints.find? (linLeMatches coeffs is b) = some dc) :
    DomConstraint.linLe coeffs is b ∈ p.constraints := by
  have hmem := List.mem_of_find?_eq_some hfind
  have heq := linLeMatches_spec (List.find?_some hfind)
  rw [heq] at hmem
  exact hmem

def linLeProp (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) : PropV2 p T :=
  let cs := coeffs.toArray
  let slots := is.toArray
  { vars := slots
    events := slots.map fun s => (s, .bounds)
    run := fun view =>
      if hsize : cs.size = slots.size then
        match hbds : linExtractBounds view.doms slots with
        | none => .fix
        | some bds =>
            match hfind : p.constraints.find? (linLeMatches coeffs is b) with
            | none => .fix
            | some _ =>
                linLeOutWith p T coeffs is b view
                  (linImplied_of_mem (linLeHmemOfFind p coeffs is b hfind)) hsize bds hbds
      else
        -- §A: a compiled `linLe` always has equal coefficient/variable
        -- lengths, so this defensive branch is unreachable in practice.
        -- Returning `.fix` (rather than an unprovable empty conflict)
        -- keeps `linLeProp` sound for an arbitrary `PropV2` input.
        .fix }

/-! Zero-allocation single-pass mode-specialized linear bounds skip checks:
- mode `0`: `linLe` (`∑ c_i x_i ≤ b`, tracks `tmin`, `maxSpan` only)
- mode `1`: `linGe` (`∑ c_i x_i ≥ b`, tracks `tmax`, `maxSpan` only)
- mode `2`: `linEq` (`∑ c_i x_i = b`, tracks `tmin`, `tmax`, `maxSpan`)
- mode `3`: `linLeReif` undecided (`tmin`, `tmax` only)
- mode `4`: `linEqReif` / `linNeReif` undecided (`tmin`, `tmax` only) -/

/-- Single-term update for `linLeSkipGo` (tracks only `tmin` and `maxSpan`). -/
@[inline] private def linLeSkipStep (c lo hi z0 o1 m1 tmin maxSpan : Int)
    (k : Int → Int → Bool) : Bool :=
  if hi < lo then true
  else if lo == hi then
    let v := if c == o1 then lo else if c == m1 then -lo else c * lo
    k (tmin + v) maxSpan
  else if c == o1 then
    let sp := hi - lo
    k (tmin + lo) (if sp > maxSpan then sp else maxSpan)
  else if c == m1 then
    let sp := hi - lo
    k (tmin - hi) (if sp > maxSpan then sp else maxSpan)
  else if z0 ≤ c then
    let tlo := c * lo
    let sp := c * hi - tlo
    k (tmin + tlo) (if sp > maxSpan then sp else maxSpan)
  else
    let tlo := c * hi
    let sp := c * lo - tlo
    k (tmin + tlo) (if sp > maxSpan then sp else maxSpan)

private def linLeSkipGo (doms : Array DomC) (cs : Array Int) (slots : Array Nat)
    (b z0 o1 m1 : Int) (i : Nat) (tmin maxSpan : Int) : Bool :=
  if h : i < slots.size then
    if hc : i < cs.size then
      let c := cs[i]
      let s := slots[i]
      if hs : s < doms.size then
        match doms[s] with
        | .bounds lo hi =>
            linLeSkipStep c lo hi z0 o1 m1 tmin maxSpan (linLeSkipGo doms cs slots b z0 o1 m1 (i + 1))
        | .bool bits =>
            match bits &&& 3 with
            | 1 => linLeSkipGo doms cs slots b z0 o1 m1 (i + 1) tmin maxSpan
            | 2 => linLeSkipGo doms cs slots b z0 o1 m1 (i + 1) (tmin + c) maxSpan
            | 3 =>
                if z0 ≤ c then
                  linLeSkipGo doms cs slots b z0 o1 m1 (i + 1) tmin (if c > maxSpan then c else maxSpan)
                else
                  let sp := -c
                  linLeSkipGo doms cs slots b z0 o1 m1 (i + 1) (tmin + c) (if sp > maxSpan then sp else maxSpan)
            | _ => true
        | .bitset lo words =>
            if h1 : words.size = 1 then
              let w := words[0]'(by omega)
              if w == 0 then true
              else
                let lo' := lo + ((lowestBit w : Nat) : Int)
                if (w &&& (w - 1)) == 0 then
                  let v := if c == o1 then lo' else if c == m1 then -lo' else c * lo'
                  linLeSkipGo doms cs slots b z0 o1 m1 (i + 1) (tmin + v) maxSpan
                else
                  let hi' := lo + ((highestBit w : Nat) : Int)
                  linLeSkipStep c lo' hi' z0 o1 m1 tmin maxSpan (linLeSkipGo doms cs slots b z0 o1 m1 (i + 1))
            else
              let bi := bitsetFirstNZ words 0
              if hbi : bi < words.size then
                let bj := bitsetLastNZ words words.size
                if hbj : bj < words.size then
                  let lo' := lo + ((bi * 64 + lowestBit (words[bi]'hbi) : Nat) : Int)
                  let hi' := lo + ((bj * 64 + highestBit (words[bj]'hbj) : Nat) : Int)
                  linLeSkipStep c lo' hi' z0 o1 m1 tmin maxSpan (linLeSkipGo doms cs slots b z0 o1 m1 (i + 1))
                else true
              else true
        | d =>
            match d.boundsFast with
            | none => true
            | some (lo', hi') =>
                linLeSkipStep c lo' hi' z0 o1 m1 tmin maxSpan (linLeSkipGo doms cs slots b z0 o1 m1 (i + 1))
      else true
    else true
  else
    decide (tmin ≤ b ∧ maxSpan ≤ b - tmin)
termination_by slots.size - i

/-- Single-term update for `linGeSkipGo` (tracks only `tmax` and `maxSpan`). -/
@[inline] private def linGeSkipStep (c lo hi z0 o1 m1 tmax maxSpan : Int)
    (k : Int → Int → Bool) : Bool :=
  if hi < lo then true
  else if lo == hi then
    let v := if c == o1 then lo else if c == m1 then -lo else c * lo
    k (tmax + v) maxSpan
  else if c == o1 then
    let sp := hi - lo
    k (tmax + hi) (if sp > maxSpan then sp else maxSpan)
  else if c == m1 then
    let sp := hi - lo
    k (tmax - lo) (if sp > maxSpan then sp else maxSpan)
  else if z0 ≤ c then
    let thi := c * hi
    let sp := thi - c * lo
    k (tmax + thi) (if sp > maxSpan then sp else maxSpan)
  else
    let thi := c * lo
    let sp := thi - c * hi
    k (tmax + thi) (if sp > maxSpan then sp else maxSpan)

private def linGeSkipGo (doms : Array DomC) (cs : Array Int) (slots : Array Nat)
    (b z0 o1 m1 : Int) (i : Nat) (tmax maxSpan : Int) : Bool :=
  if h : i < slots.size then
    if hc : i < cs.size then
      let c := cs[i]
      let s := slots[i]
      if hs : s < doms.size then
        match doms[s] with
        | .bounds lo hi =>
            linGeSkipStep c lo hi z0 o1 m1 tmax maxSpan (linGeSkipGo doms cs slots b z0 o1 m1 (i + 1))
        | .bool bits =>
            match bits &&& 3 with
            | 1 => linGeSkipGo doms cs slots b z0 o1 m1 (i + 1) tmax maxSpan
            | 2 => linGeSkipGo doms cs slots b z0 o1 m1 (i + 1) (tmax + c) maxSpan
            | 3 =>
                if z0 ≤ c then
                  linGeSkipGo doms cs slots b z0 o1 m1 (i + 1) (tmax + c) (if c > maxSpan then c else maxSpan)
                else
                  let sp := -c
                  linGeSkipGo doms cs slots b z0 o1 m1 (i + 1) tmax (if sp > maxSpan then sp else maxSpan)
            | _ => true
        | .bitset lo words =>
            if h1 : words.size = 1 then
              let w := words[0]'(by omega)
              if w == 0 then true
              else
                let lo' := lo + ((lowestBit w : Nat) : Int)
                if (w &&& (w - 1)) == 0 then
                  let v := if c == o1 then lo' else if c == m1 then -lo' else c * lo'
                  linGeSkipGo doms cs slots b z0 o1 m1 (i + 1) (tmax + v) maxSpan
                else
                  let hi' := lo + ((highestBit w : Nat) : Int)
                  linGeSkipStep c lo' hi' z0 o1 m1 tmax maxSpan (linGeSkipGo doms cs slots b z0 o1 m1 (i + 1))
            else
              let bi := bitsetFirstNZ words 0
              if hbi : bi < words.size then
                let bj := bitsetLastNZ words words.size
                if hbj : bj < words.size then
                  let lo' := lo + ((bi * 64 + lowestBit (words[bi]'hbi) : Nat) : Int)
                  let hi' := lo + ((bj * 64 + highestBit (words[bj]'hbj) : Nat) : Int)
                  linGeSkipStep c lo' hi' z0 o1 m1 tmax maxSpan (linGeSkipGo doms cs slots b z0 o1 m1 (i + 1))
                else true
              else true
        | d =>
            match d.boundsFast with
            | none => true
            | some (lo', hi') =>
                linGeSkipStep c lo' hi' z0 o1 m1 tmax maxSpan (linGeSkipGo doms cs slots b z0 o1 m1 (i + 1))
      else true
    else true
  else
    decide (b ≤ tmax ∧ maxSpan ≤ tmax - b)
termination_by slots.size - i

/-- Single-term update for `linEqSkipGo` (tracks `tmin`, `tmax`, `maxSpan`). -/
@[inline] private def linEqSkipStep (c lo hi z0 o1 m1 tmin tmax maxSpan : Int)
    (k : Int → Int → Int → Bool) : Bool :=
  if hi < lo then true
  else if lo == hi then
    let v := if c == o1 then lo else if c == m1 then -lo else c * lo
    k (tmin + v) (tmax + v) maxSpan
  else if c == o1 then
    let sp := hi - lo
    k (tmin + lo) (tmax + hi) (if sp > maxSpan then sp else maxSpan)
  else if c == m1 then
    let sp := hi - lo
    k (tmin - hi) (tmax - lo) (if sp > maxSpan then sp else maxSpan)
  else if z0 ≤ c then
    let tlo := c * lo
    let thi := c * hi
    let sp := thi - tlo
    k (tmin + tlo) (tmax + thi) (if sp > maxSpan then sp else maxSpan)
  else
    let tlo := c * hi
    let thi := c * lo
    let sp := thi - tlo
    k (tmin + tlo) (tmax + thi) (if sp > maxSpan then sp else maxSpan)

private def linEqSkipGo (doms : Array DomC) (cs : Array Int) (slots : Array Nat)
    (b z0 o1 m1 : Int) (i : Nat) (tmin tmax maxSpan : Int) : Bool :=
  if h : i < slots.size then
    if hc : i < cs.size then
      let c := cs[i]
      let s := slots[i]
      if hs : s < doms.size then
        match doms[s] with
        | .bounds lo hi =>
            linEqSkipStep c lo hi z0 o1 m1 tmin tmax maxSpan (linEqSkipGo doms cs slots b z0 o1 m1 (i + 1))
        | .bool bits =>
            match bits &&& 3 with
            | 1 => linEqSkipGo doms cs slots b z0 o1 m1 (i + 1) tmin tmax maxSpan
            | 2 => linEqSkipGo doms cs slots b z0 o1 m1 (i + 1) (tmin + c) (tmax + c) maxSpan
            | 3 =>
                if z0 ≤ c then
                  linEqSkipGo doms cs slots b z0 o1 m1 (i + 1) tmin (tmax + c) (if c > maxSpan then c else maxSpan)
                else
                  let sp := -c
                  linEqSkipGo doms cs slots b z0 o1 m1 (i + 1) (tmin + c) tmax (if sp > maxSpan then sp else maxSpan)
            | _ => true
        | .bitset lo words =>
            if h1 : words.size = 1 then
              let w := words[0]'(by omega)
              if w == 0 then true
              else
                let lo' := lo + ((lowestBit w : Nat) : Int)
                if (w &&& (w - 1)) == 0 then
                  let v := if c == o1 then lo' else if c == m1 then -lo' else c * lo'
                  linEqSkipGo doms cs slots b z0 o1 m1 (i + 1) (tmin + v) (tmax + v) maxSpan
                else
                  let hi' := lo + ((highestBit w : Nat) : Int)
                  linEqSkipStep c lo' hi' z0 o1 m1 tmin tmax maxSpan (linEqSkipGo doms cs slots b z0 o1 m1 (i + 1))
            else
              let bi := bitsetFirstNZ words 0
              if hbi : bi < words.size then
                let bj := bitsetLastNZ words words.size
                if hbj : bj < words.size then
                  let lo' := lo + ((bi * 64 + lowestBit (words[bi]'hbi) : Nat) : Int)
                  let hi' := lo + ((bj * 64 + highestBit (words[bj]'hbj) : Nat) : Int)
                  linEqSkipStep c lo' hi' z0 o1 m1 tmin tmax maxSpan (linEqSkipGo doms cs slots b z0 o1 m1 (i + 1))
                else true
              else true
        | d =>
            match d.boundsFast with
            | none => true
            | some (lo', hi') =>
                linEqSkipStep c lo' hi' z0 o1 m1 tmin tmax maxSpan (linEqSkipGo doms cs slots b z0 o1 m1 (i + 1))
      else true
    else true
  else
    decide (tmin ≤ b ∧ b ≤ tmax ∧ maxSpan ≤ b - tmin ∧ maxSpan ≤ tmax - b)
termination_by slots.size - i

/-- Single-term update for undecided reified linear constraints (`tmin`, `tmax`
only — skips `maxSpan` completely). -/
@[inline] private def linBoundsSkipStep (c lo hi z0 o1 m1 tmin tmax : Int)
    (k : Int → Int → Bool) : Bool :=
  if hi < lo then true
  else if lo == hi then
    let v := if c == o1 then lo else if c == m1 then -lo else c * lo
    k (tmin + v) (tmax + v)
  else if c == o1 then
    k (tmin + lo) (tmax + hi)
  else if c == m1 then
    k (tmin - hi) (tmax - lo)
  else if z0 ≤ c then
    k (tmin + c * lo) (tmax + c * hi)
  else
    k (tmin + c * hi) (tmax + c * lo)

private def linBoundsSkipGo (doms : Array DomC) (cs : Array Int) (slots : Array Nat)
    (b z0 o1 m1 : Int) (isLe : Bool) (i : Nat) (tmin tmax : Int) : Bool :=
  if h : i < slots.size then
    if hc : i < cs.size then
      let c := cs[i]
      let s := slots[i]
      if hs : s < doms.size then
        match doms[s] with
        | .bounds lo hi =>
            linBoundsSkipStep c lo hi z0 o1 m1 tmin tmax (linBoundsSkipGo doms cs slots b z0 o1 m1 isLe (i + 1))
        | .bool bits =>
            match bits &&& 3 with
            | 1 => linBoundsSkipGo doms cs slots b z0 o1 m1 isLe (i + 1) tmin tmax
            | 2 => linBoundsSkipGo doms cs slots b z0 o1 m1 isLe (i + 1) (tmin + c) (tmax + c)
            | 3 =>
                if z0 ≤ c then
                  linBoundsSkipGo doms cs slots b z0 o1 m1 isLe (i + 1) tmin (tmax + c)
                else
                  linBoundsSkipGo doms cs slots b z0 o1 m1 isLe (i + 1) (tmin + c) tmax
            | _ => true
        | .bitset lo words =>
            if h1 : words.size = 1 then
              let w := words[0]'(by omega)
              if w == 0 then true
              else
                let lo' := lo + ((lowestBit w : Nat) : Int)
                if (w &&& (w - 1)) == 0 then
                  let v := if c == o1 then lo' else if c == m1 then -lo' else c * lo'
                  linBoundsSkipGo doms cs slots b z0 o1 m1 isLe (i + 1) (tmin + v) (tmax + v)
                else
                  let hi' := lo + ((highestBit w : Nat) : Int)
                  linBoundsSkipStep c lo' hi' z0 o1 m1 tmin tmax (linBoundsSkipGo doms cs slots b z0 o1 m1 isLe (i + 1))
            else
              let bi := bitsetFirstNZ words 0
              if hbi : bi < words.size then
                let bj := bitsetLastNZ words words.size
                if hbj : bj < words.size then
                  let lo' := lo + ((bi * 64 + lowestBit (words[bi]'hbi) : Nat) : Int)
                  let hi' := lo + ((bj * 64 + highestBit (words[bj]'hbj) : Nat) : Int)
                  linBoundsSkipStep c lo' hi' z0 o1 m1 tmin tmax (linBoundsSkipGo doms cs slots b z0 o1 m1 isLe (i + 1))
                else true
              else true
        | d =>
            match d.boundsFast with
            | none => true
            | some (lo', hi') =>
                linBoundsSkipStep c lo' hi' z0 o1 m1 tmin tmax (linBoundsSkipGo doms cs slots b z0 o1 m1 isLe (i + 1))
      else true
    else true
  else
    if isLe then decide (tmin ≤ b ∧ b < tmax)
    else decide (tmin ≤ b ∧ b ≤ tmax ∧ tmin < tmax)
termination_by slots.size - i

@[inline] def linSkipScan (doms : Array DomC) (cs : Array Int) (slots : Array Nat)
    (b : Int) (mode : UInt8) : Bool :=
  let z0 : Int := 0
  let o1 : Int := 1
  let m1 : Int := -1
  if mode == 0 then linLeSkipGo doms cs slots b z0 o1 m1 0 z0 z0
  else if mode == 1 then linGeSkipGo doms cs slots b z0 o1 m1 0 z0 z0
  else if mode == 2 then linEqSkipGo doms cs slots b z0 o1 m1 0 z0 z0 z0
  else linBoundsSkipGo doms cs slots b z0 o1 m1 (mode == 3) 0 z0 z0

@[inline] private def linMulAdd (c lo fixedSum : Int) : Int :=
  if c == 1 then fixedSum + lo
  else if c == -1 then fixedSum - lo
  else fixedSum + c * lo

/-- Zero-allocation single-pass exact skip check for `∑ c_i x_i ≠ b`: returns
`true` whenever any domain is empty, ≥ 2 slots are unfixed, all are fixed with
`fixedSum ≠ b`, or 1 is unfixed and the forbidden value does not divide `uCoeff`
or is already absent from `uDom`. -/
private def linNeCanSkipGo (doms : Array DomC) (cs : Array Int) (slots : Array Nat)
    (b : Int) (i : Nat) (unfixed : Nat) (fixedSum : Int)
    (uCoeff : Int) (uDom : DomC) : Bool :=
  if h : i < slots.size then
    if hc : i < cs.size then
      let c := cs[i]
      let s := slots[i]
      if hs : s < doms.size then
        let d := doms[s]
        match d with
        | .bounds lo hi =>
            if hi < lo then true
            else if lo == hi then
              linNeCanSkipGo doms cs slots b (i + 1) unfixed (linMulAdd c lo fixedSum) uCoeff uDom
            else if unfixed != 0 then true
            else linNeCanSkipGo doms cs slots b (i + 1) 1 fixedSum c d
        | .bool bits =>
            match bits &&& 3 with
            | 1 => linNeCanSkipGo doms cs slots b (i + 1) unfixed fixedSum uCoeff uDom
            | 2 => linNeCanSkipGo doms cs slots b (i + 1) unfixed (fixedSum + c) uCoeff uDom
            | 3 =>
                if unfixed != 0 then true
                else linNeCanSkipGo doms cs slots b (i + 1) 1 fixedSum c d
            | _ => true
        | .bitset lo words =>
            if h1 : words.size = 1 then
              let w := words[0]'(by omega)
              if w == 0 then true
              else if (w &&& (w - 1)) == 0 then
                let lo' := lo + ((lowestBit w : Nat) : Int)
                linNeCanSkipGo doms cs slots b (i + 1) unfixed (linMulAdd c lo' fixedSum) uCoeff uDom
              else if unfixed != 0 then true
              else linNeCanSkipGo doms cs slots b (i + 1) 1 fixedSum c d
            else
              let idx := bitsetSingleWordIdx words 0
              if hidx : idx < words.size then
                let lo' := lo + ((idx * 64 + lowestBit (words[idx]'hidx) : Nat) : Int)
                linNeCanSkipGo doms cs slots b (i + 1) unfixed (linMulAdd c lo' fixedSum) uCoeff uDom
              else if idx == words.size then true
              else if unfixed != 0 then true
              else linNeCanSkipGo doms cs slots b (i + 1) 1 fixedSum c d
        | _ =>
            match d.boundsFast with
            | none => true
            | some (lo', hi') =>
                if hi' < lo' then true
                else if lo' == hi' then
                  linNeCanSkipGo doms cs slots b (i + 1) unfixed (linMulAdd c lo' fixedSum) uCoeff uDom
                else if unfixed != 0 then true
                else linNeCanSkipGo doms cs slots b (i + 1) 1 fixedSum c d
      else true
    else true
  else
    if unfixed == 0 then fixedSum != b
    else if uCoeff == 0 then true
    else
      let rem := b - fixedSum
      let v := rem / uCoeff
      if uCoeff * v != rem then true
      else !(uDom.memIntViewFast v)
termination_by slots.size - i

@[inline] def linNeCanSkip (doms : Array DomC) (cs : Array Int) (slots : Array Nat)
    (b : Int) : Bool :=
  linNeCanSkipGo doms cs slots b 0 0 0 0 DomC.empty

/-- Packed payload for `linLePropWith` / `linEqPropWith` / `linNePropWith` so
their closures capture one single object (`lean_apply_1` 1-arg fast path). -/
structure LinPropCtx where
  cs : Array Int
  slots : Array Nat
  b : Int

@[noinline] def linLeRun (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int)
    (hmem : LinImplied p coeffs is b) (ctx : LinPropCtx)
    (hcs : ctx.cs = coeffs.toArray) (hslots : ctx.slots = is.toArray)
    (hb : ctx.b = b) (hsize : ctx.cs.size = ctx.slots.size)
    (view : EngineView) : PropOut p T :=
  if linSkipScan view.doms ctx.cs ctx.slots ctx.b 0 then .fix
  else
    match hbds : linExtractBounds view.doms ctx.slots with
    | none => .fix
    | some bds =>
        linLeOutArr p T coeffs is ctx.cs ctx.slots ctx.b view
          (hb ▸ hmem) hcs hslots hsize bds hbds

/-- Membership-explicit linear inequality propagator for N9.  Unlike
`linLeProp`, this wrapper does not search the constraint list: the caller
supplies the proof that the corresponding `linLe` is present. -/
def linLePropWith (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int)
    (hmem : LinImplied p coeffs is b) : PropV2 p T :=
  let cs := coeffs.toArray
  let slots := is.toArray
  let vars := slots
  let events := slots.map fun s => (s, .bounds)
  if hsize : cs.size = slots.size then
    let ctx : LinPropCtx := ⟨cs, slots, b⟩
    { vars := vars
      events := events
      run := fun view => linLeRun p T coeffs is b hmem ctx rfl rfl rfl hsize view }
  else
    -- Same §A defensive branch as `linLeProp`: malformed arity is a
    -- sound no-op, and compiled `linLe` constraints never hit it.
    { vars := vars
      events := events
      run := fun _ => .fix }

@[simp] theorem linLePropWith_vars (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int)
    (hmem : LinImplied p coeffs is b) :
    (linLePropWith p T coeffs is b hmem).vars = is.toArray := by
  unfold linLePropWith; dsimp only; split <;> rfl

theorem linLeProp_run_conflict (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (_hmem : LinImplied p coeffs is b)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (hWF : ViewWF view is.toArray)
    {ec : EClause p T}
    (h : (linLeProp p T coeffs is b).run view = .conflict ec) :
    ∃ bds terms, linExtractBounds view.doms is.toArray = some bds ∧
      terms = linTerms coeffs.toArray is.toArray bds ∧
      b < linTotalMin terms ∧
      T.decodeClause ec.lits = linConflictLits terms ∧
      Entailed p (linConflictLits terms) ∧
      (∀ t ∈ terms,
        (view.doms.getD t.s DomC.empty).evalLit
          (linMinNegLit t.s t.c t.lo t.hi) = some false) := by
  unfold linLeProp at h
  dsimp only at h
  by_cases hsize' : coeffs.toArray.size = is.toArray.size
  · rw [dif_pos hsize'] at h
    split at h
    · cases h
    · rename_i bds hbds
      split at h
      · cases h
      · rename_i dc hfind
        unfold linLeOutWith at h
        dsimp only at h
        split at h
        · rename_i hconf
          injection h with hec
          subst hec
          refine ⟨bds, linTerms coeffs.toArray is.toArray bds, hbds, rfl, hconf, ?_, ?_, ?_⟩
          · change T.decodeClause
              (linConflictLits (linTerms coeffs.toArray is.toArray bds) |>.toArray.map pLit) =
              linConflictLits (linTerms coeffs.toArray is.toArray bds)
            exact LitTable.decodeClause_map_pLit T _
          · exact linConflict_entailed p coeffs is b view
              (linImplied_of_mem (linLeHmemOfFind p coeffs is b hfind)) hsize bds hbds hconf
          · exact linConflict_lits_evalLit_false p coeffs is b view hsize bds hbds hWF
        · split at h <;> cases h
  · rw [dif_neg hsize'] at h
    cases h

theorem linLeProp_run_prune (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (_hmem : LinImplied p coeffs is b)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (hWF : ViewWF view is.toArray)
    {ps : Array (PLit × EClause p T)}
    (h : (linLeProp p T coeffs is b).run view = .prune ps) :
    ∃ bds terms, linExtractBounds view.doms is.toArray = some bds ∧
      terms = linTerms coeffs.toArray is.toArray bds ∧
      ¬ b < linTotalMin terms ∧
      (∀ q ∈ ps.toList, ∃ (l : Literal) (reason : Clause),
        (l, reason) ∈ linPrunes terms b ∧
          q.1.lit = l ∧ T.decodeClause q.2.lits = reason ∧
          Entailed p reason ∧
          (view.doms.getD (atomSlot l.atom) DomC.empty).evalLit l = none ∧
          (∀ q' ∈ reason, q' ≠ l →
            (view.doms.getD (atomSlot q'.atom) DomC.empty).evalLit q' = some false)) := by
  unfold linLeProp at h
  dsimp only at h
  by_cases hsize' : coeffs.toArray.size = is.toArray.size
  · rw [dif_pos hsize'] at h
    split at h
    · cases h
    · rename_i bds hbds
      split at h
      · cases h
      · rename_i dc hfind
        unfold linLeOutWith at h
        dsimp only at h
        split at h
        · cases h
        · rename_i hconf
          split at h
          · cases h
          · rename_i hne
            injection h with hps
            subst hps
            refine ⟨bds, linTerms coeffs.toArray is.toArray bds, hbds, rfl, hconf, ?_⟩
            intro q hq
            obtain ⟨l, reason, hprune, hlit, hdec, hent⟩ :=
              linPrunesWith_mem p T coeffs is b view
                (linImplied_of_mem (linLeHmemOfFind p coeffs is b hfind)) hsize bds hbds hq
            have hb' : linTotalMin (linTerms coeffs.toArray is.toArray bds) ≤ b := by
              omega
            refine ⟨l, reason, hprune, hlit, hdec, hent, ?_, ?_⟩
            · exact linPrune_lit_evalLit_none p coeffs is b view hsize bds hbds
                hWF hb' hprune
            · exact linPrune_other_lits_evalLit_false p coeffs is b view hsize bds hbds
                hWF hprune
  · rw [dif_neg hsize'] at h
    cases h

/-- Public conflict contract for the exact `PropOut` returned by `run`. -/
theorem linLeProp_conflict_entailed (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : LinImplied p coeffs is b)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (hWF : ViewWF view is.toArray)
    {ec : EClause p T}
    (h : (linLeProp p T coeffs is b).run view = .conflict ec) :
    Entailed p (T.decodeClause ec.lits) := by
  obtain ⟨bds, terms, hbds, hterms, hconf, hdec, hent, hfalse⟩ :=
    linLeProp_run_conflict p T coeffs is b view hmem hsize hWF h
  rwa [hdec]

/-- Every literal of the emitted conflict evaluates to `some false` on the
current view. -/
theorem linLeProp_conflict_lits_false (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : LinImplied p coeffs is b)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (hWF : ViewWF view is.toArray)
    {ec : EClause p T}
    (h : (linLeProp p T coeffs is b).run view = .conflict ec) :
    ∀ l ∈ T.decodeClause ec.lits,
      (view.doms.getD (atomSlot l.atom) DomC.empty).evalLit l = some false := by
  obtain ⟨bds, terms, hbds, hterms, hconf, hdec, hent, hfalse⟩ :=
    linLeProp_run_conflict p T coeffs is b view hmem hsize hWF h
  intro l hl
  rw [hdec] at hl
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
  simpa [atomSlot_linMinNegLit] using hfalse t ht

/-- Public prune-reason contract for the exact `PropOut` returned by `run`. -/
theorem linLeProp_prune_reason_entailed (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : LinImplied p coeffs is b)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (hWF : ViewWF view is.toArray)
    {ps : Array (PLit × EClause p T)}
    (h : (linLeProp p T coeffs is b).run view = .prune ps)
    {q : PLit × EClause p T} (hq : q ∈ ps.toList) :
    Entailed p (T.decodeClause q.2.lits) := by
  obtain ⟨bds, terms, hbds, hterms, hnotconf, hqfacts⟩ :=
    linLeProp_run_prune p T coeffs is b view hmem hsize hWF h
  obtain ⟨l, reason, hprune, hlit, hdec, hent, hnone, hother⟩ := hqfacts q hq
  rwa [hdec]

/-- In a prune branch the propagated literal is unassigned and every other
literal of its decoded reason is false on the current view. -/
theorem linLeProp_prune_lit_none (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : LinImplied p coeffs is b)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (hWF : ViewWF view is.toArray)
    {ps : Array (PLit × EClause p T)}
    (h : (linLeProp p T coeffs is b).run view = .prune ps)
    {q : PLit × EClause p T} (hq : q ∈ ps.toList) :
    (view.doms.getD (atomSlot q.1.lit.atom) DomC.empty).evalLit q.1.lit = none ∧
      ∀ q' ∈ T.decodeClause q.2.lits, q' ≠ q.1.lit →
        (view.doms.getD (atomSlot q'.atom) DomC.empty).evalLit q' = some false := by
  obtain ⟨bds, terms, hbds, hterms, hnotconf, hqfacts⟩ :=
    linLeProp_run_prune p T coeffs is b view hmem hsize hWF h
  obtain ⟨l, reason, hprune, hlit, hdec, hent, hnone, hother⟩ := hqfacts q hq
  refine ⟨?_, ?_⟩
  · rwa [hlit]
  · intro q' hq' hne
    rw [hdec] at hq'
    exact hother q' hq' (by rwa [hlit] at hne)

/-- The §A defensive branch: malformed coefficient/variable arity is a
no-op, never an empty-clause conflict. -/
theorem linLeProp_run_fix_of_size_ne (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hsize : coeffs.length ≠ is.length) :
    (linLeProp p T coeffs is b).run view = .fix := by
  unfold linLeProp
  dsimp only
  have hne : coeffs.toArray.size ≠ is.toArray.size := by
    simpa using hsize
  rw [dif_neg hne]

/-! ## Membership-explicit contracts for `linLePropWith` -/

theorem linLePropWith_run_conflict (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : LinImplied p coeffs is b)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (hWF : ViewWF view is.toArray)
    {ec : EClause p T}
    (h : (linLePropWith p T coeffs is b hmem).run view = .conflict ec) :
    ∃ bds terms, linExtractBounds view.doms is.toArray = some bds ∧
      terms = linTerms coeffs.toArray is.toArray bds ∧
      b < linTotalMin terms ∧
      T.decodeClause ec.lits = linConflictLits terms ∧
      Entailed p (linConflictLits terms) ∧
      (∀ t ∈ terms,
        (view.doms.getD t.s DomC.empty).evalLit
          (linMinNegLit t.s t.c t.lo t.hi) = some false) := by
  unfold linLePropWith at h
  dsimp only at h
  by_cases hsize' : coeffs.toArray.size = is.toArray.size
  · rw [dif_pos hsize'] at h
    unfold linLeRun at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i bds hbds
        rw [linLeOutArr_eq] at h
        unfold linLeOutWith at h
        dsimp only at h
        split at h
        · rename_i hconf
          injection h with hec
          subst hec
          refine ⟨bds, linTerms coeffs.toArray is.toArray bds, hbds, rfl, hconf, ?_, ?_, ?_⟩
          · change T.decodeClause
              (linConflictLits (linTerms coeffs.toArray is.toArray bds) |>.toArray.map pLit) =
              linConflictLits (linTerms coeffs.toArray is.toArray bds)
            exact LitTable.decodeClause_map_pLit T _
          · exact linConflict_entailed p coeffs is b view hmem hsize bds hbds hconf
          · exact linConflict_lits_evalLit_false p coeffs is b view hsize bds hbds hWF
        · split at h <;> cases h
  · rw [dif_neg hsize'] at h
    cases h

theorem linLePropWith_run_prune (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : LinImplied p coeffs is b)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (hWF : ViewWF view is.toArray)
    {ps : Array (PLit × EClause p T)}
    (h : (linLePropWith p T coeffs is b hmem).run view = .prune ps) :
    ∃ bds terms, linExtractBounds view.doms is.toArray = some bds ∧
      terms = linTerms coeffs.toArray is.toArray bds ∧
      ¬ b < linTotalMin terms ∧
      (∀ q ∈ ps.toList, ∃ (l : Literal) (reason : Clause),
        (l, reason) ∈ linPrunes terms b ∧
          q.1.lit = l ∧ T.decodeClause q.2.lits = reason ∧
          Entailed p reason ∧
          (view.doms.getD (atomSlot l.atom) DomC.empty).evalLit l = none ∧
          (∀ q' ∈ reason, q' ≠ l →
            (view.doms.getD (atomSlot q'.atom) DomC.empty).evalLit q' = some false)) := by
  unfold linLePropWith at h
  dsimp only at h
  by_cases hsize' : coeffs.toArray.size = is.toArray.size
  · rw [dif_pos hsize'] at h
    unfold linLeRun at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i bds hbds
        rw [linLeOutArr_eq] at h
        unfold linLeOutWith at h
        dsimp only at h
        split at h
        · cases h
        · rename_i hconf
          split at h
          · cases h
          · rename_i hne
            injection h with hps
            subst hps
            refine ⟨bds, linTerms coeffs.toArray is.toArray bds, hbds, rfl, hconf, ?_⟩
            intro q hq
            obtain ⟨l, reason, hprune, hlit, hdec, hent⟩ :=
              linPrunesWith_mem p T coeffs is b view hmem hsize bds hbds hq
            have hb' : linTotalMin (linTerms coeffs.toArray is.toArray bds) ≤ b := by
              omega
            refine ⟨l, reason, hprune, hlit, hdec, hent, ?_, ?_⟩
            · exact linPrune_lit_evalLit_none p coeffs is b view hsize bds hbds
                hWF hb' hprune
            · exact linPrune_other_lits_evalLit_false p coeffs is b view hsize bds hbds
                hWF hprune
  · rw [dif_neg hsize'] at h
    cases h

/-- Public conflict contract for the exact `PropOut` returned by the
membership-explicit `linLePropWith`. -/
theorem linLePropWith_conflict_entailed (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : LinImplied p coeffs is b)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (hWF : ViewWF view is.toArray)
    {ec : EClause p T}
    (h : (linLePropWith p T coeffs is b hmem).run view = .conflict ec) :
    Entailed p (T.decodeClause ec.lits) := by
  obtain ⟨bds, terms, hbds, hterms, hconf, hdec, hent, hfalse⟩ :=
    linLePropWith_run_conflict p T coeffs is b view hmem hsize hWF h
  rwa [hdec]

/-- Every literal of the `linLePropWith` conflict evaluates to `some false`
on the current view. -/
theorem linLePropWith_conflict_lits_false (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : LinImplied p coeffs is b)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (hWF : ViewWF view is.toArray)
    {ec : EClause p T}
    (h : (linLePropWith p T coeffs is b hmem).run view = .conflict ec) :
    ∀ l ∈ T.decodeClause ec.lits,
      (view.doms.getD (atomSlot l.atom) DomC.empty).evalLit l = some false := by
  obtain ⟨bds, terms, hbds, hterms, hconf, hdec, hent, hfalse⟩ :=
    linLePropWith_run_conflict p T coeffs is b view hmem hsize hWF h
  intro l hl
  rw [hdec] at hl
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
  simpa [atomSlot_linMinNegLit] using hfalse t ht

/-- Public prune-reason contract for the exact `PropOut` returned by
`linLePropWith`. -/
theorem linLePropWith_prune_reason_entailed (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : LinImplied p coeffs is b)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (hWF : ViewWF view is.toArray)
    {ps : Array (PLit × EClause p T)}
    (h : (linLePropWith p T coeffs is b hmem).run view = .prune ps)
    {q : PLit × EClause p T} (hq : q ∈ ps.toList) :
    Entailed p (T.decodeClause q.2.lits) := by
  obtain ⟨bds, terms, hbds, hterms, hnotconf, hqfacts⟩ :=
    linLePropWith_run_prune p T coeffs is b view hmem hsize hWF h
  obtain ⟨l, reason, hprune, hlit, hdec, hent, hnone, hother⟩ := hqfacts q hq
  rwa [hdec]

/-- In a `linLePropWith` prune branch the propagated literal is unassigned
and every other literal of its decoded reason is false on the view. -/
theorem linLePropWith_prune_lit_none (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hmem : LinImplied p coeffs is b)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (hWF : ViewWF view is.toArray)
    {ps : Array (PLit × EClause p T)}
    (h : (linLePropWith p T coeffs is b hmem).run view = .prune ps)
    {q : PLit × EClause p T} (hq : q ∈ ps.toList) :
    (view.doms.getD (atomSlot q.1.lit.atom) DomC.empty).evalLit q.1.lit = none ∧
      ∀ q' ∈ T.decodeClause q.2.lits, q' ≠ q.1.lit →
        (view.doms.getD (atomSlot q'.atom) DomC.empty).evalLit q' = some false := by
  obtain ⟨bds, terms, hbds, hterms, hnotconf, hqfacts⟩ :=
    linLePropWith_run_prune p T coeffs is b view hmem hsize hWF h
  obtain ⟨l, reason, hprune, hlit, hdec, hent, hnone, hother⟩ := hqfacts q hq
  refine ⟨?_, ?_⟩
  · rwa [hlit]
  · intro q' hq' hne
    rw [hdec] at hq'
    exact hother q' hq' (by rwa [hlit] at hne)

/-- The §A defensive branch for `linLePropWith`: malformed arity is a
no-op, never an empty-clause conflict. -/
theorem linLePropWith_run_fix_of_size_ne (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (_hmem : LinImplied p coeffs is b)
    (hsize : coeffs.length ≠ is.length) :
    (linLePropWith p T coeffs is b _hmem).run view = .fix := by
  unfold linLePropWith
  dsimp only
  have hne : coeffs.toArray.size ≠ is.toArray.size := by
    simpa using hsize
  rw [dif_neg hne]

/-! ## Initial-domain filtered linear explanations -/

/-- Dropping literals that never evaluate to `some true` on any assignment in
`allAssigns p.domains` preserves problem entailment. -/
theorem entailed_of_drop_false {p : CompiledProblem DomConstraint} {c c' : Clause}
    (hent : Entailed p c)
    (hdrop : ∀ l ∈ c, l ∉ c' → ∀ a ∈ allAssigns p.domains, l.eval a ≠ some true) :
    Entailed p c' := by
  intro a ha hacc
  obtain ⟨l, hlc, htrue⟩ := hent a ha hacc
  by_cases hmem : l ∈ c'
  · exact ⟨l, hmem, htrue⟩
  · exact absurd htrue (hdrop l hlc hmem a ha)

/-- Filter `xs` keeping elements at indices `i` (offset by `start`) where `pred i = true`. -/
def filterByIdx {α : Type} (pred : Nat → Bool) : List α → Nat → List α
  | [], _ => []
  | x :: xs, i =>
      if pred i then x :: filterByIdx pred xs (i + 1)
      else filterByIdx pred xs (i + 1)

/-- Number of indices `j < n` with `pred j = true`. -/
def countTrue (pred : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countTrue pred n + if pred n then 1 else 0

theorem filterByIdx_map {α β : Type} (pred : Nat → Bool) (f : α → β)
    (xs : List α) (start : Nat) :
    (filterByIdx pred xs start).map f = filterByIdx pred (xs.map f) start := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
      simp only [filterByIdx, List.map_cons]
      split <;> simp [ih]

theorem filterByIdx_append {α : Type} (pred : Nat → Bool) (xs ys : List α) (start : Nat) :
    filterByIdx pred (xs ++ ys) start =
      filterByIdx pred xs start ++ filterByIdx pred ys (start + xs.length) := by
  induction xs generalizing start with
  | nil => simp [filterByIdx]
  | cons x xs ih =>
      simp only [List.cons_append, filterByIdx, List.length_cons]
      have hadd : start + 1 + xs.length = start + (xs.length + 1) := by omega
      split
      · rw [List.cons_append, ih (start + 1), hadd]
      · rw [ih (start + 1), hadd]

theorem mem_filterByIdx {α : Type} {pred : Nat → Bool} {xs : List α} {start : Nat} {x : α}
    (h : x ∈ filterByIdx pred xs start) :
    ∃ (j : Nat) (_hj : j < xs.length), pred (start + j) = true ∧ xs[j] = x := by
  induction xs generalizing start with
  | nil => simp [filterByIdx] at h
  | cons y ys ih =>
      simp only [filterByIdx] at h
      split at h
      · rename_i hp
        rcases List.mem_cons.mp h with rfl | hmem
        · exact ⟨0, by simp, by simpa using hp, rfl⟩
        · obtain ⟨j, hj, hp', heq⟩ := ih hmem
          exact ⟨j + 1, by simp; omega, by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hp', heq⟩
      · obtain ⟨j, hj, hp', heq⟩ := ih h
        exact ⟨j + 1, by simp; omega, by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hp', heq⟩

theorem getElem_mem_filterByIdx {α : Type} {pred : Nat → Bool} {xs : List α} {start j : Nat}
    (hj : j < xs.length) (hp : pred (start + j) = true) :
    xs[j] ∈ filterByIdx pred xs start := by
  induction xs generalizing start j with
  | nil => simp at hj
  | cons y ys ih =>
      cases j with
      | zero =>
          simp only [Nat.add_zero] at hp
          simp [filterByIdx, hp]
      | succ k =>
          have hk : k < ys.length := by simpa using hj
          have hp' : pred (start + 1 + k) = true := by
            simpa [Nat.add_assoc, Nat.add_comm 1 k] using hp
          have hmem := ih hk hp'
          simp only [filterByIdx, List.getElem_cons_succ]
          split
          · exact List.mem_cons_of_mem _ hmem
          · exact hmem

theorem filterByIdx_length_take {α : Type} (pred : Nat → Bool) (xs : List α) :
    ∀ n, n ≤ xs.length → (filterByIdx pred (xs.take n) 0).length = countTrue pred n := by
  intro n
  induction n with
  | zero => intro _; simp [filterByIdx, countTrue]
  | succ k ih =>
      intro hle
      have hk : k < xs.length := by omega
      have htake : xs.take (k + 1) = xs.take k ++ [xs[k]] := List.take_add_one (l := xs) (i := k) |> fun h => by
        rw [List.getElem?_eq_getElem hk] at h
        simpa using h
      rw [htake, filterByIdx_append, List.length_append, ih (by omega),
        List.length_take_of_le (by omega), Nat.zero_add]
      simp only [filterByIdx, countTrue]
      split <;> simp

theorem filterByIdx_erase_or_keep {α : Type} (pred : Nat → Bool) (xs : List α) {i : Nat}
    (hi : i < xs.length) :
    (if pred i then (filterByIdx pred xs 0).eraseIdx (countTrue pred i)
     else filterByIdx pred xs 0) =
      filterByIdx pred (xs.take i) 0 ++ filterByIdx pred (xs.drop (i + 1)) (i + 1) := by
  have hsplit : xs = xs.take i ++ (xs[i] :: xs.drop (i + 1)) := by
    have h1 := (List.take_append_drop i xs).symm
    rw [List.drop_eq_getElem_cons hi] at h1
    exact h1
  have hfb : filterByIdx pred xs 0 =
      filterByIdx pred (xs.take i) 0 ++
        (if pred i then xs[i] :: filterByIdx pred (xs.drop (i + 1)) (i + 1)
         else filterByIdx pred (xs.drop (i + 1)) (i + 1)) := by
    calc filterByIdx pred xs 0
        = filterByIdx pred (xs.take i ++ (xs[i] :: xs.drop (i + 1))) 0 :=
            congrArg (fun l => filterByIdx pred l 0) hsplit
      _ = filterByIdx pred (xs.take i) 0 ++
            filterByIdx pred (xs[i] :: xs.drop (i + 1)) (0 + (xs.take i).length) :=
            filterByIdx_append pred _ _ 0
      _ = _ := by rw [List.length_take_of_le (by omega), Nat.zero_add, filterByIdx]
  have hlen : (filterByIdx pred (xs.take i) 0).length = countTrue pred i :=
    filterByIdx_length_take pred xs i (by omega)
  rw [hfb]
  cases hp : pred i with
  | true =>
      simp only [↓reduceIte, ← hlen, List.eraseIdx_append]
      simp
  | false =>
      simp

theorem filterByIdx_erase_or_keep_mem {α : Type} {pred : Nat → Bool} {xs : List α} {i : Nat}
    (hi : i < xs.length) {x : α}
    (hx : x ∈ (if pred i then (filterByIdx pred xs 0).eraseIdx (countTrue pred i)
               else filterByIdx pred xs 0)) :
    x ∈ xs.eraseIdx i := by
  rw [filterByIdx_erase_or_keep pred xs hi, List.mem_append] at hx
  rw [List.eraseIdx_eq_take_drop_succ, List.mem_append]
  rcases hx with h1 | h2
  · left
    obtain ⟨j, hj, _, rfl⟩ := mem_filterByIdx h1
    exact List.getElem_mem hj
  · right
    obtain ⟨j, hj, _, rfl⟩ := mem_filterByIdx h2
    exact List.getElem_mem hj

theorem filterByIdx_erase_or_keep_not_mem {α : Type} {pred : Nat → Bool} {xs : List α} {i : Nat}
    (hi : i < xs.length) {x : α} (hx : x ∈ xs.eraseIdx i)
    (hnot : x ∉ (if pred i then (filterByIdx pred xs 0).eraseIdx (countTrue pred i)
                 else filterByIdx pred xs 0)) :
    ∃ (j : Nat) (_hj : j < xs.length), pred j = false ∧ xs[j] = x := by
  rw [filterByIdx_erase_or_keep pred xs hi, List.mem_append] at hnot
  rw [List.eraseIdx_eq_take_drop_succ, List.mem_append] at hx
  rcases hx with h1 | h2
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h1
    have hj_lt : j < i := by
      rw [List.length_take_of_le (by omega)] at hj; exact hj
    have hjs : j < xs.length := by omega
    cases hp : pred j with
    | false => exact ⟨j, hjs, hp, by rw [List.getElem_take]⟩
    | true =>
        exfalso
        apply hnot
        left
        exact getElem_mem_filterByIdx (start := 0) hj (by simpa using hp)
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h2
    have hjs : i + 1 + j < xs.length := by
      rw [List.length_drop] at hj; omega
    cases hp : pred (i + 1 + j) with
    | false => exact ⟨i + 1 + j, hjs, hp, by rw [List.getElem_drop]⟩
    | true =>
        exfalso
        apply hnot
        right
        exact getElem_mem_filterByIdx (start := i + 1) hj hp

/-- Every assignment in `allAssigns p.domains` satisfies the extracted initial
domain bounds at every slot of `slots`. -/
theorem initBounds_sound {p : CompiledProblem DomConstraint} {init : Array DomC}
    {slots : Array Nat} {initBds : Array (Int × Int)}
    (hinit : ∀ s ∈ slots.toList,
      DomC.ofDom? (p.domains.getD s Dom.empty) = some (init.getD s DomC.empty))
    (hinitBds : linExtractBounds init slots = some initBds) :
    ∀ (i : Nat) (hi : i < slots.size) (a : Assignment),
      a ∈ allAssigns p.domains →
      ∀ v : Int, slotInt a slots[i] = some v →
        (initBds.getD i (0, 0)).1 ≤ v ∧ v ≤ (initBds.getD i (0, 0)).2 := by
  have hspec := linExtractBounds_spec hinitBds
  intro i hi a ha v hv
  obtain ⟨ilo, ihi, hlo, hhi, hget⟩ := hspec.2 i hi
  have hi_ib : i < initBds.size := by omega
  have hib : initBds.getD i (0, 0) = (ilo, ihi) := by
    rw [Array.getD, dif_pos hi_ib]
    rw [Array.getElem?_eq_getElem hi_ib] at hget
    exact Option.some.inj hget
  rw [hib]
  have hsMem : slots[i] ∈ slots.toList := by
    simpa using Array.getElem_mem hi
  have hdom := hinit slots[i] hsMem
  have hwf : (init.getD slots[i] DomC.empty).WF := DomC.ofDom?_wf _ _ hdom
  have hfit := allAssigns_fits_dom p.domains a ha
  unfold slotInt at hv
  cases hval : a[slots[i]]? with
  | none => rw [hval] at hv; simp at hv
  | some val =>
      rw [hval] at hv
      have hmemDom : val ∈ p.domains.getD slots[i] Dom.empty := hfit.2 slots[i] val hval
      have hmemC : (init.getD slots[i] DomC.empty).mem val = true :=
        (DomC.mem_iff _ _ hdom val).mpr hmemDom
      have hvx : iv val = v := iv_of_intView hv
      exact ⟨by simpa [hvx] using DomC.lo?_le _ hwf hlo hmemC,
             by simpa [hvx] using DomC.le_hi? _ hwf hhi hmemC⟩

/-- Whether the `linMin` explanation literal for a term with coefficient `c`,
current bounds `bd`, and initial bounds `ibd` has been tightened from its
initial domain (and therefore must be included in the reason clause). -/
@[inline] def linMinActive (c : Int) (bd ibd : Int × Int) : Bool :=
  if 0 ≤ c then decide (ibd.1 < bd.1) else decide (bd.2 < ibd.2)

/-- Predicate at term index `j` for `linMin` active-literal filtering. -/
def linMinActiveAt (cs : Array Int) (bds initBds : Array (Int × Int)) (j : Nat) : Bool :=
  linMinActive (cs.getD j 0) (bds.getD j (0, 0)) (initBds.getD j (0, 0))

theorem linMinNegLit_not_true_of_inactive {p : CompiledProblem DomConstraint}
    {s : Nat} {c lo hi ilo ihi : Int}
    (hinact : linMinActive c (lo, hi) (ilo, ihi) = false)
    (hbd : ∀ a ∈ allAssigns p.domains, ∀ v : Int, slotInt a s = some v → ilo ≤ v ∧ v ≤ ihi) :
    ∀ a ∈ allAssigns p.domains, (linMinNegLit s c lo hi).eval a ≠ some true := by
  intro a ha htrue
  unfold linMinNegLit at htrue
  unfold linMinActive at hinact
  by_cases hc : 0 ≤ c
  · simp only [hc, ↓reduceIte, decide_eq_false_iff_not] at hinact
    simp only [hc, ↓reduceIte] at htrue
    obtain ⟨v, hv, hle⟩ := (eval_posLe_iff a s (lo - 1)).mp htrue
    have ⟨hlo, _⟩ := hbd a ha v hv
    omega
  · simp only [hc, ↓reduceIte, decide_eq_false_iff_not] at hinact
    simp only [hc, ↓reduceIte] at htrue
    obtain ⟨v, hv, hlt⟩ := (eval_negLe_iff a s hi).mp htrue
    have ⟨_, hhi⟩ := hbd a ha v hv
    omega

private def linMinPLitsArrInitGo (cs : Array Int) (slots : Array Nat)
    (bds initBds : Array (Int × Int)) (i : Nat) (acc : Array PLit) : Array PLit :=
  if h : i < slots.size then
    let c := cs[i]!
    let bd := bds[i]!
    let ibd := initBds[i]!
    if linMinActive c bd ibd then
      let s := slots[i]
      linMinPLitsArrInitGo cs slots bds initBds (i + 1)
        (acc.push (pLit (linMinNegLit s c bd.1 bd.2)))
    else
      linMinPLitsArrInitGo cs slots bds initBds (i + 1) acc
  else acc
termination_by slots.size - i

/-- Direct sparse `Array PLit` of `linMinNegLit` for only those terms whose
relevant bound has been tightened from its initial domain. -/
def linMinPLitsArrInit (cs : Array Int) (slots : Array Nat)
    (bds initBds : Array (Int × Int)) : Array PLit :=
  linMinPLitsArrInitGo cs slots bds initBds 0 (Array.mkEmpty (min slots.size 16))

private theorem linMinPLitsArrInitGo_toList (cs : Array Int) (slots : Array Nat)
    (bds initBds : Array (Int × Int))
    (hcs : cs.size = slots.size) (hbds : bds.size = slots.size)
    (hibds : initBds.size = slots.size) :
    ∀ (k i : Nat) (acc : Array PLit), slots.size - i = k →
      (linMinPLitsArrInitGo cs slots bds initBds i acc).toList =
        acc.toList ++
          filterByIdx (linMinActiveAt cs bds initBds)
            (((linTerms cs slots bds).drop i).map (fun t => pLit (linMinNegLit t.s t.c t.lo t.hi))) i := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro i acc hk
      rw [linMinPLitsArrInitGo.eq_1]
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
        have hact : linMinActive cs[i]! bds[i]! initBds[i]! =
            linMinActiveAt cs bds initBds i := by
          unfold linMinActiveAt
          rw [hci, hcd, hbi, hbdD, hibEq]
        have hdrop : (linTerms cs slots bds).drop i =
            ⟨c, s, lo, hi2⟩ :: (linTerms cs slots bds).drop (i + 1) := by
          rw [List.drop_eq_getElem_cons hi', hget]
        rw [hdrop, List.map_cons, filterByIdx, hact]
        cases hp : linMinActiveAt cs bds initBds i with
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

theorem linMinPLitsArrInit_toList {cs : Array Int} {slots : Array Nat}
    {bds initBds : Array (Int × Int)}
    (hcs : cs.size = slots.size) (hbds : bds.size = slots.size)
    (hibds : initBds.size = slots.size) :
    (linMinPLitsArrInit cs slots bds initBds).toList =
      filterByIdx (linMinActiveAt cs bds initBds)
        ((linConflictLits (linTerms cs slots bds)).map pLit) 0 := by
  unfold linMinPLitsArrInit linConflictLits
  rw [linMinPLitsArrInitGo_toList cs slots bds initBds hcs hbds hibds slots.size 0 _ (by omega)]
  simp [List.map_map, Function.comp_def]

/-- Direct-`Array PLit` linear-`≤` prune loop with initial-bound filtering. -/
def linLePrunesArrInitGo (p : CompiledProblem DomConstraint) (T : LitTable)
    (cs : Array Int) (slots : Array Nat) (bds initBds : Array (Int × Int))
    (total b slack : Int) (base : Array PLit)
    (hcs : cs.size = slots.size) (hbds : bds.size = slots.size)
    (hibds : initBds.size = slots.size)
    (htot : total = linTotalMin (linTerms cs slots bds))
    (hsl : slack = b - total)
    (hbase : base.toList =
      filterByIdx (linMinActiveAt cs bds initBds)
        ((linConflictLits (linTerms cs slots bds)).map pLit) 0)
    (hent : ∀ l r, (l, r) ∈ linPrunes (linTerms cs slots bds) b → Entailed p r)
    (hinit : ∀ (j : Nat) (hj : j < slots.size) (a : Assignment),
      a ∈ allAssigns p.domains →
      ∀ v : Int, slotInt a slots[j] = some v →
        (initBds.getD j (0, 0)).1 ≤ v ∧ v ≤ (initBds.getD j (0, 0)).2)
    (i k : Nat) (hk : k = countTrue (linMinActiveAt cs bds initBds) i)
    (acc : Array (PLit × EClause p T)) : Array (PLit × EClause p T) :=
  if hi : i < slots.size then
    let c := cs[i]'(by omega)
    let s := slots[i]
    let bd := bds[i]'(by omega)
    let ibd := initBds[i]'(by omega)
    let lo := bd.1
    let hi2 := bd.2
    let act := linMinActive c bd ibd
    let k' := if act then k + 1 else k
    have hactEq : act = linMinActiveAt cs bds initBds i := by
      simp [act, linMinActiveAt, Array.getD, show i < cs.size by omega,
        show i < bds.size by omega, show i < initBds.size by omega, c, bd, ibd]
    have hk' : k' = countTrue (linMinActiveAt cs bds initBds) (i + 1) := by
      simp only [k', hactEq, countTrue, hk]
      cases linMinActiveAt cs bds initBds i <;> simp
    if hpos : 0 < c then
      if hsp : slack < c * (hi2 - lo) then
        let newHi := (b - (total - c * lo)) / c
        if hlt : newHi < hi2 then
          let lit := posLe s newHi
          let pl := pLit lit
          let lits := if act then arrayErasePush base k pl else base.push pl
          let ec : EClause p T := ⟨lits, by
            have hpr : (lit, linOtherLits (linTerms cs slots bds) i ++ [lit]) ∈
                linPrunes (linTerms cs slots bds) b := by
              unfold linPrunes
              rw [List.mem_filterMap]
              refine ⟨i, List.mem_range.mpr (by rw [linTerms_length hcs hbds]; exact hi), ?_⟩
              obtain ⟨c', s', lo', hi2', hc', hs', hb', hte⟩ := linTerms_getElem?_some hcs hbds hi
              have hcEq : c' = c := by
                rw [Array.getElem?_eq_getElem (by omega)] at hc'; exact (Option.some.inj hc').symm
              have hsEq : s' = s := by
                rw [Array.getElem?_eq_getElem hi] at hs'; exact (Option.some.inj hs').symm
              have hbEq : (lo', hi2') = (lo, hi2) := by
                rw [Array.getElem?_eq_getElem (by omega)] at hb'; exact (Option.some.inj hb').symm
              injection hbEq with hloEq hhiEq
              subst hcEq; subst hsEq; subst hloEq; subst hhiEq
              rw [hte]
              have hsum := linTotalMin_eq_eraseIdx_add hte
              have hmin : LinTerm.min ⟨c, s, lo, hi2⟩ = c * lo := by
                simp [LinTerm.min, linTermMin, Int.le_of_lt hpos]
              have hother : linOtherMin (linTerms cs slots bds) i = total - c * lo := by
                unfold linOtherMin; omega
              dsimp only [newHi] at hlt
              simp only [hother, hpos, hlt, ↓reduceIte, lit, newHi]
            have hdec : T.decodeClause lits =
                (if linMinActiveAt cs bds initBds i then
                  (filterByIdx (linMinActiveAt cs bds initBds)
                    (linConflictLits (linTerms cs slots bds)) 0).eraseIdx
                    (countTrue (linMinActiveAt cs bds initBds) i)
                 else
                  filterByIdx (linMinActiveAt cs bds initBds)
                    (linConflictLits (linTerms cs slots bds)) 0) ++ [lit] := by
              change lits.toList.map PLit.lit = _
              have hbaseMap : base.toList.map PLit.lit =
                  filterByIdx (linMinActiveAt cs bds initBds)
                    (linConflictLits (linTerms cs slots bds)) 0 := by
                rw [hbase, filterByIdx_map, List.map_map]
                have hid : (PLit.lit ∘ pLit) = id := by funext x; rfl
                rw [hid, List.map_id]
              dsimp only [lits]
              rw [hactEq, hk]
              cases hpa : linMinActiveAt cs bds initBds i with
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
            · have hnotRem : l ∉ (if linMinActiveAt cs bds initBds i then
                  (filterByIdx (linMinActiveAt cs bds initBds)
                    (linConflictLits (linTerms cs slots bds)) 0).eraseIdx
                    (countTrue (linMinActiveAt cs bds initBds) i)
                else
                  filterByIdx (linMinActiveAt cs bds initBds)
                    (linConflictLits (linTerms cs slots bds)) 0) :=
                fun hm => hnot (Or.inl hm)
              have hclLen : (linConflictLits (linTerms cs slots bds)).length = slots.size := by
                simp [linConflictLits, linTerms_length hcs hbds]
              have hlEra : l ∈ (linConflictLits (linTerms cs slots bds)).eraseIdx i := by
                simpa [linOtherLits, linConflictLits, list_map_eraseIdx_gen] using hlOther
              obtain ⟨j, hj, hpf, hlj⟩ :=
                filterByIdx_erase_or_keep_not_mem (i := i) (by omega) hlEra hnotRem
              have hj' : j < slots.size := by omega
              obtain ⟨c', s', lo', hi2', hc', hs', hb', hte⟩ := linTerms_getElem?_some hcs hbds hj'
              have hljEq : l = linMinNegLit s' c' lo' hi2' := by
                rw [← hlj]
                simp only [linConflictLits, List.getElem_map]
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
              unfold linMinActiveAt at hpf
              rw [hcd, hbdD] at hpf
              exact linMinNegLit_not_true_of_inactive hpf
                (fun a ha v hv => hinit j hj' a ha v (by rwa [hsEq]))
            · exfalso; exact hnot (Or.inr hlLit)⟩
          linLePrunesArrInitGo p T cs slots bds initBds total b slack base
            hcs hbds hibds htot hsl hbase hent hinit (i + 1) k' hk' (acc.push (pl, ec))
        else
          linLePrunesArrInitGo p T cs slots bds initBds total b slack base
            hcs hbds hibds htot hsl hbase hent hinit (i + 1) k' hk' acc
      else
        linLePrunesArrInitGo p T cs slots bds initBds total b slack base
          hcs hbds hibds htot hsl hbase hent hinit (i + 1) k' hk' acc
    else if hneg : c < 0 then
      if hsp : slack < (-c) * (hi2 - lo) then
        let newLo := -((b - (total - c * hi2)) / (-c))
        if hlt : lo < newLo then
          let lit := negLe s (newLo - 1)
          let pl := pLit lit
          let lits := if act then arrayErasePush base k pl else base.push pl
          let ec : EClause p T := ⟨lits, by
            have hpr : (lit, linOtherLits (linTerms cs slots bds) i ++ [lit]) ∈
                linPrunes (linTerms cs slots bds) b := by
              unfold linPrunes
              rw [List.mem_filterMap]
              refine ⟨i, List.mem_range.mpr (by rw [linTerms_length hcs hbds]; exact hi), ?_⟩
              obtain ⟨c', s', lo', hi2', hc', hs', hb', hte⟩ := linTerms_getElem?_some hcs hbds hi
              have hcEq : c' = c := by
                rw [Array.getElem?_eq_getElem (by omega)] at hc'; exact (Option.some.inj hc').symm
              have hsEq : s' = s := by
                rw [Array.getElem?_eq_getElem hi] at hs'; exact (Option.some.inj hs').symm
              have hbEq : (lo', hi2') = (lo, hi2) := by
                rw [Array.getElem?_eq_getElem (by omega)] at hb'; exact (Option.some.inj hb').symm
              injection hbEq with hloEq hhiEq
              subst hcEq; subst hsEq; subst hloEq; subst hhiEq
              rw [hte]
              have hsum := linTotalMin_eq_eraseIdx_add hte
              have hmin : LinTerm.min ⟨c, s, lo, hi2⟩ = c * hi2 := by
                have hnot : ¬ (0 ≤ c) := by omega
                simp [LinTerm.min, linTermMin, hnot]
              have hother : linOtherMin (linTerms cs slots bds) i = total - c * hi2 := by
                unfold linOtherMin; omega
              dsimp only [newLo] at hlt
              simp only [hother, hpos, hneg, hlt, ↓reduceIte, lit, newLo]
            have hdec : T.decodeClause lits =
                (if linMinActiveAt cs bds initBds i then
                  (filterByIdx (linMinActiveAt cs bds initBds)
                    (linConflictLits (linTerms cs slots bds)) 0).eraseIdx
                    (countTrue (linMinActiveAt cs bds initBds) i)
                 else
                  filterByIdx (linMinActiveAt cs bds initBds)
                    (linConflictLits (linTerms cs slots bds)) 0) ++ [lit] := by
              change lits.toList.map PLit.lit = _
              have hbaseMap : base.toList.map PLit.lit =
                  filterByIdx (linMinActiveAt cs bds initBds)
                    (linConflictLits (linTerms cs slots bds)) 0 := by
                rw [hbase, filterByIdx_map, List.map_map]
                have hid : (PLit.lit ∘ pLit) = id := by funext x; rfl
                rw [hid, List.map_id]
              dsimp only [lits]
              rw [hactEq, hk]
              cases hpa : linMinActiveAt cs bds initBds i with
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
            · have hnotRem : l ∉ (if linMinActiveAt cs bds initBds i then
                  (filterByIdx (linMinActiveAt cs bds initBds)
                    (linConflictLits (linTerms cs slots bds)) 0).eraseIdx
                    (countTrue (linMinActiveAt cs bds initBds) i)
                else
                  filterByIdx (linMinActiveAt cs bds initBds)
                    (linConflictLits (linTerms cs slots bds)) 0) :=
                fun hm => hnot (Or.inl hm)
              have hclLen : (linConflictLits (linTerms cs slots bds)).length = slots.size := by
                simp [linConflictLits, linTerms_length hcs hbds]
              have hlEra : l ∈ (linConflictLits (linTerms cs slots bds)).eraseIdx i := by
                simpa [linOtherLits, linConflictLits, list_map_eraseIdx_gen] using hlOther
              obtain ⟨j, hj, hpf, hlj⟩ :=
                filterByIdx_erase_or_keep_not_mem (i := i) (by omega) hlEra hnotRem
              have hj' : j < slots.size := by omega
              obtain ⟨c', s', lo', hi2', hc', hs', hb', hte⟩ := linTerms_getElem?_some hcs hbds hj'
              have hljEq : l = linMinNegLit s' c' lo' hi2' := by
                rw [← hlj]
                simp only [linConflictLits, List.getElem_map]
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
              unfold linMinActiveAt at hpf
              rw [hcd, hbdD] at hpf
              exact linMinNegLit_not_true_of_inactive hpf
                (fun a ha v hv => hinit j hj' a ha v (by rwa [hsEq]))
            · exfalso; exact hnot (Or.inr hlLit)⟩
          linLePrunesArrInitGo p T cs slots bds initBds total b slack base
            hcs hbds hibds htot hsl hbase hent hinit (i + 1) k' hk' (acc.push (pl, ec))
        else
          linLePrunesArrInitGo p T cs slots bds initBds total b slack base
            hcs hbds hibds htot hsl hbase hent hinit (i + 1) k' hk' acc
      else
        linLePrunesArrInitGo p T cs slots bds initBds total b slack base
          hcs hbds hibds htot hsl hbase hent hinit (i + 1) k' hk' acc
    else
      linLePrunesArrInitGo p T cs slots bds initBds total b slack base
        hcs hbds hibds htot hsl hbase hent hinit (i + 1) k' hk' acc
  else acc
termination_by slots.size - i

theorem linLePrunesArrInitGo_mem (p : CompiledProblem DomConstraint) (T : LitTable)
    (cs : Array Int) (slots : Array Nat) (bds initBds : Array (Int × Int))
    (total b slack : Int) (base : Array PLit)
    (hcs : cs.size = slots.size) (hbds : bds.size = slots.size)
    (hibds : initBds.size = slots.size)
    (htot : total = linTotalMin (linTerms cs slots bds))
    (hsl : slack = b - total)
    (hbase : base.toList =
      filterByIdx (linMinActiveAt cs bds initBds)
        ((linConflictLits (linTerms cs slots bds)).map pLit) 0)
    (hent : ∀ l r, (l, r) ∈ linPrunes (linTerms cs slots bds) b → Entailed p r)
    (hinit : ∀ (j : Nat) (hj : j < slots.size) (a : Assignment),
      a ∈ allAssigns p.domains →
      ∀ v : Int, slotInt a slots[j] = some v →
        (initBds.getD j (0, 0)).1 ≤ v ∧ v ≤ (initBds.getD j (0, 0)).2) :
    ∀ (rem i k : Nat) (hk : k = countTrue (linMinActiveAt cs bds initBds) i)
      (acc : Array (PLit × EClause p T)),
      slots.size - i = rem →
      ∀ q ∈ (linLePrunesArrInitGo p T cs slots bds initBds total b slack base
              hcs hbds hibds htot hsl hbase hent hinit i k hk acc).toList,
        q ∈ acc.toList ∨
        ∃ l reason, (l, reason) ∈ linPrunes (linTerms cs slots bds) b ∧
          q.1.lit = l ∧ (∀ q' ∈ T.decodeClause q.2.lits, q' ≠ l → q' ∈ reason) := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
      intro i k hk acc hrem q hq
      rw [linLePrunesArrInitGo.eq_1] at hq
      by_cases hi : i < slots.size
      · simp only [hi, ↓reduceDIte] at hq
        have hbaseMap : base.toList.map PLit.lit =
            filterByIdx (linMinActiveAt cs bds initBds)
              (linConflictLits (linTerms cs slots bds)) 0 := by
          rw [hbase, filterByIdx_map, List.map_map]
          have hid : (PLit.lit ∘ pLit) = id := by funext x; rfl
          rw [hid, List.map_id]
        have hclLen : (linConflictLits (linTerms cs slots bds)).length = slots.size := by
          simp [linConflictLits, linTerms_length hcs hbds]
        have hactEq : linMinActive (cs[i]'(by omega)) (bds[i]'(by omega)) (initBds[i]'(by omega)) =
            linMinActiveAt cs bds initBds i := by
          simp [linMinActiveAt, Array.getD, show i < cs.size by omega,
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
                  refine ⟨posLe slots[i] ((b - (total - cs[i] * (bds[i]'(by omega)).1)) / cs[i]),
                    linOtherLits (linTerms cs slots bds) i ++
                      [posLe slots[i] ((b - (total - cs[i] * (bds[i]'(by omega)).1)) / cs[i])],
                    ?_, rfl, ?_⟩
                  · unfold linPrunes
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
                    have hsum := linTotalMin_eq_eraseIdx_add hte
                    have hmin : LinTerm.min ⟨cs[i]'(by omega), slots[i], lo', hi2'⟩ =
                        (cs[i]'(by omega)) * lo' := by
                      simp [LinTerm.min, linTermMin, Int.le_of_lt hpos]
                    have hother : linOtherMin (linTerms cs slots bds) i =
                        total - (cs[i]'(by omega)) * lo' := by
                      unfold linOtherMin; omega
                    have hloEq : lo' = (bds[i]'(by omega)).1 := by rw [← hbEq]
                    have hhiEq : hi2' = (bds[i]'(by omega)).2 := by rw [← hbEq]
                    rw [hloEq, hhiEq] at hother ⊢
                    simp only [hother, hpos, hlt, ↓reduceIte]
                  · intro q' hq' hne
                    change q' ∈ (if linMinActive (cs[i]'(by omega)) (bds[i]'(by omega)) (initBds[i]'(by omega)) then
                      arrayErasePush base k (pLit (posLe slots[i] ((b - (total - cs[i] * (bds[i]'(by omega)).1)) / cs[i])))
                    else
                      base.push (pLit (posLe slots[i] ((b - (total - cs[i] * (bds[i]'(by omega)).1)) / cs[i])))).toList.map PLit.lit at hq'
                    rw [hactEq, hk] at hq'
                    have hq'm : q' ∈ (if linMinActiveAt cs bds initBds i then
                        (filterByIdx (linMinActiveAt cs bds initBds)
                          (linConflictLits (linTerms cs slots bds)) 0).eraseIdx
                          (countTrue (linMinActiveAt cs bds initBds) i)
                      else
                        filterByIdx (linMinActiveAt cs bds initBds)
                          (linConflictLits (linTerms cs slots bds)) 0) ++
                        [posLe slots[i] ((b - (total - cs[i] * (bds[i]'(by omega)).1)) / cs[i])] := by
                      cases hpa : linMinActiveAt cs bds initBds i with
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
                      simpa [linOtherLits, linConflictLits, list_map_eraseIdx_gen] using hm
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
                    refine ⟨negLe slots[i] (-((b - (total - cs[i] * (bds[i]'(by omega)).2)) / (-cs[i])) - 1),
                      linOtherLits (linTerms cs slots bds) i ++
                        [negLe slots[i] (-((b - (total - cs[i] * (bds[i]'(by omega)).2)) / (-cs[i])) - 1)],
                      ?_, rfl, ?_⟩
                    · unfold linPrunes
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
                      have hsum := linTotalMin_eq_eraseIdx_add hte
                      have hmin : LinTerm.min ⟨cs[i]'(by omega), slots[i], lo', hi2'⟩ =
                          (cs[i]'(by omega)) * hi2' := by
                        have hnot : ¬ (0 ≤ cs[i]'(by omega)) := by omega
                        simp [LinTerm.min, linTermMin, hnot]
                      have hother : linOtherMin (linTerms cs slots bds) i =
                          total - (cs[i]'(by omega)) * hi2' := by
                        unfold linOtherMin; omega
                      have hnotpos : ¬ (0 < cs[i]'(by omega)) := by omega
                      have hloEq : lo' = (bds[i]'(by omega)).1 := by rw [← hbEq]
                      have hhiEq : hi2' = (bds[i]'(by omega)).2 := by rw [← hbEq]
                      rw [hloEq, hhiEq] at hother ⊢
                      simp only [hother, hnotpos, hneg, hlt, ↓reduceIte]
                    · intro q' hq' hne
                      change q' ∈ (if linMinActive (cs[i]'(by omega)) (bds[i]'(by omega)) (initBds[i]'(by omega)) then
                        arrayErasePush base k (pLit (negLe slots[i] (-((b - (total - cs[i] * (bds[i]'(by omega)).2)) / (-cs[i])) - 1)))
                      else
                        base.push (pLit (negLe slots[i] (-((b - (total - cs[i] * (bds[i]'(by omega)).2)) / (-cs[i])) - 1)))).toList.map PLit.lit at hq'
                      rw [hactEq, hk] at hq'
                      have hq'm : q' ∈ (if linMinActiveAt cs bds initBds i then
                          (filterByIdx (linMinActiveAt cs bds initBds)
                            (linConflictLits (linTerms cs slots bds)) 0).eraseIdx
                            (countTrue (linMinActiveAt cs bds initBds) i)
                        else
                          filterByIdx (linMinActiveAt cs bds initBds)
                            (linConflictLits (linTerms cs slots bds)) 0) ++
                          [negLe slots[i] (-((b - (total - cs[i] * (bds[i]'(by omega)).2)) / (-cs[i])) - 1)] := by
                        cases hpa : linMinActiveAt cs bds initBds i with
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
                        simpa [linOtherLits, linConflictLits, list_map_eraseIdx_gen] using hm
                      · exact absurd rfl hne
                · exact Or.inr hfound
              · exact ih (slots.size - (i + 1)) (by omega) (i + 1) _ _ _ rfl q hq
            · exact ih (slots.size - (i + 1)) (by omega) (i + 1) _ _ _ rfl q hq
          · exact ih (slots.size - (i + 1)) (by omega) (i + 1) _ _ _ rfl q hq
      · simp only [hi, ↓reduceDIte] at hq
        exact Or.inl hq

/-- Zero-list-allocation `linLe` output with initial-bound filtering. -/
def linLeOutArrInit (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (cs : Array Int) (slots : Array Nat)
    (b : Int) (initBds : Array (Int × Int)) (view : EngineView)
    (hmem : LinImplied p coeffs is b)
    (hcsEq : cs = coeffs.toArray) (hslotsEq : slots = is.toArray)
    (hsize : cs.size = slots.size) (hibds : initBds.size = slots.size)
    (hinit : ∀ (j : Nat) (hj : j < slots.size) (a : Assignment),
      a ∈ allAssigns p.domains →
      ∀ v : Int, slotInt a slots[j] = some v →
        (initBds.getD j (0, 0)).1 ≤ v ∧ v ≤ (initBds.getD j (0, 0)).2)
    (bds : Array (Int × Int))
    (hbds : linExtractBounds view.doms slots = some bds) : PropOut p T :=
  have hbdsize : bds.size = slots.size := (linExtractBounds_spec hbds).1
  let sum := linMinSummaryGo cs bds 0 0 0
  let totalMin := sum.1
  let maxSpan := sum.2
  have hspec := linMinSummaryGo_spec cs slots bds hsize hbdsize cs.size 0 0 0 (by omega) (Int.le_refl 0)
  have htot : totalMin = linTotalMin (linTerms cs slots bds) := by
    have := hspec.1; simpa [totalMin, sum] using this
  if hconf : b < totalMin then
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
        exact linConflict_entailed p coeffs is b view hmem hsize bds hbds (by omega)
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
  else if maxSpan ≤ b - totalMin then .fix
  else
    let base := linMinPLitsArrInit cs slots bds initBds
    let ps := linLePrunesArrInitGo p T cs slots bds initBds totalMin b (b - totalMin) base
      hsize hbdsize hibds htot rfl (linMinPLitsArrInit_toList hsize hbdsize hibds)
      (fun l r hr => by
        subst hcsEq; subst hslotsEq
        exact linPrunes_sound p coeffs is b view hmem hsize bds hbds l r hr)
      hinit 0 0 rfl (Array.mkEmpty 4)
    if ps.isEmpty then .fix else .prune ps

/-- Packed payload for `linLePropWithInit` / `linEqPropWithInit` including
precomputed initial domain bounds so unchanged terms are omitted from reasons. -/
structure LinInitPropCtx where
  cs : Array Int
  slots : Array Nat
  b : Int
  initBds : Array (Int × Int)

@[noinline] def linLeRunInit (p : CompiledProblem DomConstraint) (T : LitTable)
    (coeffs : List Int) (is : List Nat) (b : Int)
    (hmem : LinImplied p coeffs is b) (ctx : LinInitPropCtx)
    (hcs : ctx.cs = coeffs.toArray) (hslots : ctx.slots = is.toArray)
    (hb : ctx.b = b) (hsize : ctx.cs.size = ctx.slots.size)
    (hibds : ctx.initBds.size = ctx.slots.size)
    (hinit : ∀ (j : Nat) (hj : j < ctx.slots.size) (a : Assignment),
      a ∈ allAssigns p.domains →
      ∀ v : Int, slotInt a ctx.slots[j] = some v →
        (ctx.initBds.getD j (0, 0)).1 ≤ v ∧ v ≤ (ctx.initBds.getD j (0, 0)).2)
    (view : EngineView) : PropOut p T :=
  if linSkipScan view.doms ctx.cs ctx.slots ctx.b 0 then .fix
  else
    match hbds : linExtractBounds view.doms ctx.slots with
    | none => .fix
    | some bds =>
        linLeOutArrInit p T coeffs is ctx.cs ctx.slots ctx.b ctx.initBds view
          (hb ▸ hmem) hcs hslots hsize hibds hinit bds hbds

/-- Membership-explicit linear inequality propagator with initial-bound
filtering: omits literals whose bound is still at its initial domain. -/
def linLePropWithInit (p : CompiledProblem DomConstraint) (T : LitTable)
    (init : Array DomC) (coeffs : List Int) (is : List Nat) (b : Int)
    (hinit : ∀ s ∈ is, DomC.ofDom? (p.domains.getD s Dom.empty) = some (init.getD s DomC.empty))
    (hmem : LinImplied p coeffs is b) : PropV2 p T :=
  let cs := coeffs.toArray
  let slots := is.toArray
  let vars := slots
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
            linLeRunInit p T coeffs is b hmem ctx rfl rfl rfl hsize hibds hinitBd view }
    | none =>
        let ctx : LinPropCtx := ⟨cs, slots, b⟩
        { vars := vars
          events := events
          run := fun view => linLeRun p T coeffs is b hmem ctx rfl rfl rfl hsize view }
  else
    { vars := vars
      events := events
      run := fun _ => .fix }

@[simp] theorem linLePropWithInit_vars (p : CompiledProblem DomConstraint) (T : LitTable)
    (init : Array DomC) (coeffs : List Int) (is : List Nat) (b : Int)
    (hinit : ∀ s ∈ is, DomC.ofDom? (p.domains.getD s Dom.empty) = some (init.getD s DomC.empty))
    (hmem : LinImplied p coeffs is b) :
    (linLePropWithInit p T init coeffs is b hinit hmem).vars = is.toArray := by
  unfold linLePropWithInit; dsimp only; split
  · split <;> rfl
  · rfl

theorem linLePropWithInit_prune_lit_none (p : CompiledProblem DomConstraint) (T : LitTable)
    (init : Array DomC) (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hinit : ∀ s ∈ is, DomC.ofDom? (p.domains.getD s Dom.empty) = some (init.getD s DomC.empty))
    (hmem : LinImplied p coeffs is b)
    (hsize : coeffs.toArray.size = is.toArray.size)
    (hWF : ViewWF view is.toArray)
    {ps : Array (PLit × EClause p T)}
    (h : (linLePropWithInit p T init coeffs is b hinit hmem).run view = .prune ps)
    {q : PLit × EClause p T} (hq : q ∈ ps.toList) :
    (view.doms.getD (atomSlot q.1.lit.atom) DomC.empty).evalLit q.1.lit = none ∧
      ∀ q' ∈ T.decodeClause q.2.lits, q' ≠ q.1.lit →
        (view.doms.getD (atomSlot q'.atom) DomC.empty).evalLit q' = some false := by
  unfold linLePropWithInit at h
  dsimp only at h
  rw [dif_pos hsize] at h
  split at h
  · rename_i initBds hinitBds
    unfold linLeRunInit at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i bds hbds
        unfold linLeOutArrInit at h
        dsimp only at h
        split at h
        · cases h
        · rename_i hconf
          split at h
          · cases h
          · split at h
            · cases h
            · injection h with hps
              subst hps
              have hmemGo := linLePrunesArrInitGo_mem p T coeffs.toArray is.toArray bds initBds
                _ b _ _ hsize (linExtractBounds_spec hbds).1 (linExtractBounds_spec hinitBds).1
                _ rfl _ _ _ is.toArray.size 0 0 rfl (Array.mkEmpty 4) (by omega) q hq
              rcases hmemGo with hemp | ⟨l, reason, hpr, hlit, hsub⟩
              · simp at hemp
              · have hb' : linTotalMin (linTerms coeffs.toArray is.toArray bds) ≤ b := by
                  have hspec := linMinSummaryGo_spec coeffs.toArray is.toArray bds hsize
                    (linExtractBounds_spec hbds).1 coeffs.toArray.size 0 0 0 (by omega) (Int.le_refl 0)
                  have htot : (linMinSummaryGo coeffs.toArray bds 0 0 0).1 =
                      linTotalMin (linTerms coeffs.toArray is.toArray bds) := by
                    simpa using hspec.1
                  omega
                refine ⟨?_, ?_⟩
                · rw [hlit]
                  exact linPrune_lit_evalLit_none p coeffs is b view hsize bds hbds hWF hb' hpr
                · intro q' hq' hne
                  have hq'r : q' ∈ reason := hsub q' hq' (by rwa [hlit] at hne)
                  exact linPrune_other_lits_evalLit_false p coeffs is b view hsize bds hbds hWF hpr
                    q' hq'r (by rwa [hlit] at hne)
  · have h' : (linLePropWith p T coeffs is b hmem).run view = .prune ps := by
      unfold linLePropWith; dsimp only; rw [dif_pos hsize]; exact h
    exact linLePropWith_prune_lit_none p T coeffs is b view hmem hsize hWF h' hq

theorem linLePropWithInit_run_fix_of_size_ne (p : CompiledProblem DomConstraint) (T : LitTable)
    (init : Array DomC) (coeffs : List Int) (is : List Nat) (b : Int) (view : EngineView)
    (hinit : ∀ s ∈ is, DomC.ofDom? (p.domains.getD s Dom.empty) = some (init.getD s DomC.empty))
    (_hmem : LinImplied p coeffs is b)
    (hsize : coeffs.length ≠ is.length) :
    (linLePropWithInit p T init coeffs is b hinit _hmem).run view = .fix := by
  unfold linLePropWithInit
  dsimp only
  have hne : coeffs.toArray.size ≠ is.toArray.size := by simpa using hsize
  rw [dif_neg hne]

end LeanFzn.Engine
