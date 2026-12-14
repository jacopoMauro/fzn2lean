/-
File: LeanFzn/Engine/Props/Element.lean

Dedicated `PropV2` propagators for the three element families:

* `arrayIntElementSlot xs i k` (constant integer table),
* `arrayVarIntElementSlot is i k` (variable integer table),
* `arrayVarBoolElementSlot is i k` (variable Boolean table).

Every emitted clause is an `EClause.ofLiterals` with a proved `Entailed p`
fact.  The propagators follow the output contracts of
`Props/Ne.lean` and `Props/Linear.lean`: conflict literals are false on
the current view, a prune pivot is unassigned, and every other literal
of its reason is false.  Prunes are only emitted when they keep the
pruned domain non-empty; a batch that would remove every value is
replaced by `.fix` (or by a provable conflict).
-/
import LeanFzn.Engine.Prop
import LeanFzn.Engine.Props.Linear
import LeanFzn.Engine.Props.Ne
import LeanFzn.Engine.Props.Order
import LeanFzn.Solver.Propagation.Proofs.Fam.Element
import LeanFzn.Solver.Propagation.Proofs.Fam.VarElement
import LeanFzn.Solver.Propagation.Proofs.Fam.BoolElement

open LeanFzn LeanFzn.Compiler LeanFzn.Semantics LeanFzn.Solver.Core
open LeanFzn.Solver.Propagation
open LeanFzn.Solver.Propagation.DomainFiltering

namespace LeanFzn.Engine

/-! ## Shared helpers -/

/-- The four integer hull endpoints of the index and result slots. -/
def intPairBounds (d₁ d₂ : DomC) : Option (Int × Int × Int × Int) :=
  match d₁.lo?, d₁.hi?, d₂.lo?, d₂.hi? with
  | some a, some b, some c, some d => some (a, b, c, d)
  | _, _, _, _ => none

/-- Integer candidates of a compact domain: the members of its hull, in
ascending order, capped at 4097 values.  A cap hit yields the empty list
(no propagation), never an incomplete list that a proof could mistake
for the whole domain. -/
def intCandidatesAux (d : DomC) (lo : Int) : List Nat → List Int
  | [] => []
  | n :: ns =>
      if d.mem (.int (lo + (n : Int))) then
        (lo + (n : Int)) :: intCandidatesAux d lo ns
      else intCandidatesAux d lo ns

/-- Set-bit scan of one 64-bit word: values `base + i` for the set bits
`i`, accumulated in reverse order (newest first). -/
def intCandidatesWordGo (base : Int) (w : UInt64) : Nat → Nat → List Int → List Int
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
      if (w &&& u64bit i) != 0 then
        intCandidatesWordGo base w fuel (i + 1) ((base + (i : Int)) :: acc)
      else intCandidatesWordGo base w fuel (i + 1) acc

/-- Scan the words of a bit-set domain in ascending order, accumulating
values in reverse order. -/
def intCandidatesBitsetGo (base : Int) (words : Array UInt64) :
    Nat → Nat → List Int → List Int
  | 0, _, acc => acc
  | fuel + 1, wi, acc =>
      match words[wi]? with
      | some w =>
          intCandidatesBitsetGo base words fuel (wi + 1)
            (intCandidatesWordGo (base + ((wi * 64 : Nat) : Int)) w 64 0 acc)
      | none => acc

/-- The integer members of a bit-set domain, in ascending order. -/
def intCandidatesBitset (lo : Int) (words : Array UInt64) : List Int :=
  (intCandidatesBitsetGo lo words words.size 0 []).reverse

private theorem lowestBit_clear_lt {w : UInt64} (hw : w ≠ 0) :
    (w &&& (w - 1)).toNat < w.toNat := by
  have hpos : 0 < w.toNat := Nat.pos_of_ne_zero ((uint64_ne_zero_iff_toNat_ne_zero w).mp hw)
  have hsub : (w - 1).toNat = w.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le]
    · rfl
    · exact UInt64.le_iff_toNat_le.mpr (by change 1 ≤ w.toNat; omega)
  rw [UInt64.toNat_and, hsub]
  have hle : w.toNat &&& (w.toNat - 1) ≤ w.toNat - 1 := Nat.and_le_right
  omega

private theorem lowestBit_clear_testBit {w : UInt64} (hw : w ≠ 0) {j : Nat} (hj : j < 64) :
    (w &&& (w - 1)).toNat.testBit j =
      if j ≤ lowestBit w then false else w.toNat.testBit j := by
  obtain ⟨hlt, hbit, hmin⟩ := lowestBit_spec (w := w) hw
  let n := w.toNat
  let lb := lowestBit w
  have hn0 : 0 < n := Nat.pos_of_ne_zero ((uint64_ne_zero_iff_toNat_ne_zero w).mp hw)
  have hsub : (w - 1).toNat = n - 1 := by
    rw [UInt64.toNat_sub_of_le]
    · rfl
    · exact UInt64.le_iff_toNat_le.mpr (by change 1 ≤ w.toNat; omega)
  have hmask : n &&& (2 ^ (lb + 1) - 1) = 2 ^ lb := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
    by_cases hk : k < lb
    · have hnk : n.testBit k = false := by
        cases h : n.testBit k with
        | false => rfl
        | true => have := hmin k (by omega) h; omega
      simp [hk, hnk, show ¬ lb = k by omega]
    · by_cases hke : k = lb
      · subst hke; simp [n, lb, hbit]
      · simp [show ¬ k < lb + 1 by omega, show ¬ lb = k by omega]
  have hmod : n % 2 ^ (lb + 1) = 2 ^ lb := by
    rw [← Nat.and_two_pow_sub_one_eq_mod]; exact hmask
  let A := 2 ^ (lb + 1) * (n / 2 ^ (lb + 1))
  have hn_eq : n = A + 2 ^ lb := by
    have h := Nat.div_add_mod n (2 ^ (lb + 1))
    rw [hmod] at h; exact h.symm
  have hn1_eq : n - 1 = A + (2 ^ lb - 1) := by
    have ht : 1 ≤ 2 ^ lb := Nat.one_le_two_pow
    omega
  have hbits_n : n.testBit j =
      if j < lb + 1 then (2 ^ lb).testBit j
      else (n / 2 ^ (lb + 1)).testBit (j - (lb + 1)) := by
    have h := Nat.testBit_two_pow_mul_add (n / 2 ^ (lb + 1))
      (b := 2 ^ lb) (i := lb + 1) (by rw [Nat.pow_succ]; omega) j
    calc n.testBit j = (A + 2 ^ lb).testBit j := by rw [hn_eq]
      _ = _ := h
  have hbits_n1 : (n - 1).testBit j =
      if j < lb + 1 then (2 ^ lb - 1).testBit j
      else (n / 2 ^ (lb + 1)).testBit (j - (lb + 1)) := by
    have h := Nat.testBit_two_pow_mul_add (n / 2 ^ (lb + 1))
      (b := 2 ^ lb - 1) (i := lb + 1) (by rw [Nat.pow_succ]; omega) j
    calc (n - 1).testBit j = (A + (2 ^ lb - 1)).testBit j := by rw [hn1_eq]
      _ = _ := h
  rw [UInt64.toNat_and, hsub, Nat.testBit_and]
  change (n.testBit j && (n - 1).testBit j) = if j ≤ lb then false else n.testBit j
  by_cases hjle : j ≤ lb
  · simp only [hjle, ↓reduceIte]
    rw [hbits_n, hbits_n1, if_pos (by omega), if_pos (by omega)]
    rw [Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases hje : j = lb
    · subst hje; simp
    · simp [show ¬ lb = j by omega]
  · simp only [hjle, ↓reduceIte]
    rw [hbits_n, hbits_n1, if_neg (by omega), if_neg (by omega)]
    cases (n / 2 ^ (lb + 1)).testBit (j - (lb + 1)) <;> rfl

/-- Sparse set-bit scan of one 64-bit word using `lowestBit` and `w &&& (w - 1)`
    (zero iterations on zero words, one iteration per set bit). -/
def intCandidatesWordFast (base : Int) (w : UInt64) (acc : List Int) : List Int :=
  if h : w == 0 then acc
  else
    let b := lowestBit w
    intCandidatesWordFast base (w &&& (w - 1)) ((base + (b : Int)) :: acc)
termination_by w.toNat
decreasing_by
  exact lowestBit_clear_lt (by intro heq; simp [heq] at h)

private theorem intCandidatesWordGo_zero (base : Int) :
    ∀ fuel i acc, intCandidatesWordGo base 0 fuel i acc = acc := by
  intro fuel
  induction fuel with
  | zero => intro i acc; rfl
  | succ fuel ih =>
      intro i acc
      rw [intCandidatesWordGo.eq_2]
      have hz : ((0 : UInt64) &&& u64bit i) = 0 := by
        apply UInt64.toNat_inj.mp; simp
      simp [hz, ih]

private theorem intCandidatesWordGo_skip (base : Int) (w : UInt64) :
    ∀ k i lb acc, lb - i = k → i ≤ lb → lb ≤ 64 →
      (∀ j, i ≤ j → j < lb → w.toNat.testBit j = false) →
      intCandidatesWordGo base w (64 - i) i acc =
        intCandidatesWordGo base w (64 - lb) lb acc := by
  intro k
  induction k with
  | zero =>
      intro i lb acc hk hle _ _
      have heq : i = lb := by omega
      subst heq; rfl
  | succ k ih =>
      intro i lb acc hk hle h64 hzero
      have hi : i < 64 := by omega
      have hsub : 64 - i = (64 - (i + 1)) + 1 := by omega
      rw [hsub, intCandidatesWordGo.eq_2]
      have hbit : ((w &&& u64bit i) != 0) = false := by
        cases hb : ((w &&& u64bit i) != 0) with
        | false => rfl
        | true =>
            have ht := (uint64_and_u64bit_ne_zero_iff w hi).mp hb
            have hf := hzero i (Nat.le_refl i) (by omega)
            rw [hf] at ht; cases ht
      rw [if_neg (by simp [hbit])]
      exact ih (i + 1) lb acc (by omega) (by omega) h64 (fun j hj1 hj2 => hzero j (by omega) hj2)

private theorem intCandidatesWordGo_congr (base : Int) (w1 w2 : UInt64) :
    ∀ k i acc, 64 - i = k → i ≤ 64 →
      (∀ j, i ≤ j → j < 64 → w1.toNat.testBit j = w2.toNat.testBit j) →
      intCandidatesWordGo base w1 (64 - i) i acc =
        intCandidatesWordGo base w2 (64 - i) i acc := by
  intro k
  induction k with
  | zero =>
      intro i acc hk _ _
      rw [hk]; rfl
  | succ k ih =>
      intro i acc hk h64 hagree
      have hi : i < 64 := by omega
      have hsub : 64 - i = (64 - (i + 1)) + 1 := by omega
      rw [hsub, intCandidatesWordGo.eq_2, intCandidatesWordGo.eq_2]
      have hbit : ((w1 &&& u64bit i) != 0) = ((w2 &&& u64bit i) != 0) := by
        cases h1 : ((w1 &&& u64bit i) != 0) with
        | true =>
            have ht1 := (uint64_and_u64bit_ne_zero_iff w1 hi).mp h1
            rw [hagree i (Nat.le_refl i) hi] at ht1
            exact ((uint64_and_u64bit_ne_zero_iff w2 hi).mpr ht1).symm
        | false =>
            cases h2 : ((w2 &&& u64bit i) != 0) with
            | false => rfl
            | true =>
                have ht2 := (uint64_and_u64bit_ne_zero_iff w2 hi).mp h2
                rw [← hagree i (Nat.le_refl i) hi] at ht2
                have h1t := (uint64_and_u64bit_ne_zero_iff w1 hi).mpr ht2
                rw [h1t] at h1; cases h1
      rw [hbit]
      split
      · exact ih (i + 1) _ (by omega) (by omega) (fun j hj1 hj2 => hagree j (by omega) hj2)
      · exact ih (i + 1) _ (by omega) (by omega) (fun j hj1 hj2 => hagree j (by omega) hj2)

private theorem intCandidatesWordGo_eq_fast_aux (base : Int) :
    ∀ (m : Nat) (w : UInt64) (i : Nat) (acc : List Int),
      w.toNat = m → i ≤ 64 →
      (∀ j, j < i → w.toNat.testBit j = false) →
      intCandidatesWordGo base w (64 - i) i acc = intCandidatesWordFast base w acc := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
      intro w i acc hm hi hzero
      by_cases hw : w = 0
      · subst hw
        rw [intCandidatesWordFast, dif_pos (by rfl), intCandidatesWordGo_zero]
      · have hne : (w == 0) = false := beq_false_of_ne hw
        obtain ⟨hlb64, hlbBit, hlbMin⟩ := lowestBit_spec (w := w) hw
        have hilb : i ≤ lowestBit w := by
          apply Classical.byContradiction
          intro hlt
          have := hzero (lowestBit w) (by omega)
          rw [this] at hlbBit; cases hlbBit
        rw [intCandidatesWordGo_skip base w (lowestBit w - i) i (lowestBit w) acc rfl hilb (by omega)
          (fun j _ hj2 => by
            cases hb : w.toNat.testBit j with
            | false => rfl
            | true => have := hlbMin j (by omega) hb; omega)]
        have hsub : 64 - lowestBit w = (64 - (lowestBit w + 1)) + 1 := by omega
        rw [hsub, intCandidatesWordGo.eq_2]
        have hbit : ((w &&& u64bit (lowestBit w)) != 0) = true :=
          (uint64_and_u64bit_ne_zero_iff w hlb64).mpr hlbBit
        rw [if_pos hbit]
        rw [intCandidatesWordGo_congr base w (w &&& (w - 1)) (64 - (lowestBit w + 1))
          (lowestBit w + 1) _ rfl (by omega) (fun j hj1 hj2 => by
            rw [lowestBit_clear_testBit hw hj2, if_neg (by omega)])]
        rw [ih (w &&& (w - 1)).toNat (by rw [← hm]; exact lowestBit_clear_lt hw)
          (w &&& (w - 1)) (lowestBit w + 1) _ rfl (by omega) (fun j hj => by
            rw [lowestBit_clear_testBit hw (by omega), if_pos (by omega)])]
        conv => rhs; rw [intCandidatesWordFast, dif_neg (by simp [hne])]

theorem intCandidatesWordGo_eq_fast (base : Int) (w : UInt64) (acc : List Int) :
    intCandidatesWordGo base w 64 0 acc = intCandidatesWordFast base w acc :=
  intCandidatesWordGo_eq_fast_aux base w.toNat w 0 acc rfl (by omega) (fun _ hj => by omega)

/-- Fast bit-set candidate scan: direct indexed array loop, skips zero words,
    and walks set bits via `lowestBit` + `w &&& (w - 1)`. -/
def intCandidatesBitsetFastGo (base : Int) (words : Array UInt64) (wi : Nat)
    (acc : List Int) : List Int :=
  if h : wi < words.size then
    let w := words[wi]
    let acc' := if w == 0 then acc
      else intCandidatesWordFast (base + ((wi * 64 : Nat) : Int)) w acc
    intCandidatesBitsetFastGo base words (wi + 1) acc'
  else acc
termination_by words.size - wi

def intCandidatesBitsetFast (lo : Int) (words : Array UInt64) : List Int :=
  (intCandidatesBitsetFastGo lo words 0 []).reverse

private theorem intCandidatesBitsetGo_eq_fastGo (base : Int) (words : Array UInt64) :
    ∀ k wi acc, words.size - wi = k →
      intCandidatesBitsetGo base words k wi acc =
        intCandidatesBitsetFastGo base words wi acc := by
  intro k
  induction k with
  | zero =>
      intro wi acc hk
      rw [intCandidatesBitsetGo.eq_1, intCandidatesBitsetFastGo, dite_eq_right (by omega)]
  | succ k ih =>
      intro wi acc hk
      have hwi : wi < words.size := by omega
      rw [intCandidatesBitsetGo.eq_2, intCandidatesBitsetFastGo, dite_eq_left hwi]
      simp only [Array.getElem?_eq_getElem hwi]
      rw [intCandidatesWordGo_eq_fast]
      by_cases hw : words[wi] = 0
      · have hwb : (words[wi] == 0) = true := by simp [hw]
        have hz : intCandidatesWordFast (base + ((wi * 64 : Nat) : Int)) words[wi] acc = acc := by
          rw [hw, intCandidatesWordFast, dif_pos (by rfl)]
        simp only [hwb, ↓reduceIte, hz]
        exact ih (wi + 1) acc (by omega)
      · have hwb : (words[wi] == 0) = false := beq_false_of_ne hw
        simp only [hwb, Bool.false_eq_true, ↓reduceIte]
        exact ih (wi + 1) _ (by omega)

@[csimp] theorem intCandidatesBitset_eq_fast :
    @intCandidatesBitset = @intCandidatesBitsetFast := by
  funext lo words
  unfold intCandidatesBitset intCandidatesBitsetFast
  rw [intCandidatesBitsetGo_eq_fastGo lo words words.size 0 [] (by omega)]

/-- Integer members of the hull of `d`, capped at 4097 values.  Bit-set
domains walk their set bits directly; the other representations keep the
hull scan. -/
def intCandidates (d : DomC) : List Int :=
  match d with
  | .bitset lo words =>
      match (DomC.bitset lo words).lo?, (DomC.bitset lo words).hi? with
      | some a, some b =>
          if b - a + 1 > 4097 then [] else intCandidatesBitset lo words
      | _, _ => []
  | _ =>
      match d.lo?, d.hi? with
      | some lo, some hi =>
          if hi - lo + 1 > 4097 then []
          else intCandidatesAux d lo (List.range (hi - lo + 1).toNat)
      | _, _ => []

/-! ### Zero-list direct candidate scans (`S13`)

`domCandidatesAny` and `domCandidatesFilterMap` walk `.bitset` set bits and
`.bounds` intervals directly without materializing an intermediate `List Int`
from `intCandidates`.  Marked `@[specialize]` so call sites compile to tight,
closure-free loops with zero `lean_apply_1` overhead. -/

@[specialize] def domWordAny (f : Int → Bool) (base : Int) (w : UInt64) : Bool :=
  if h : w == 0 then false
  else
    let b := lowestBit w
    if f (base + (b : Int)) then true
    else domWordAny f base (w &&& (w - 1))
termination_by w.toNat
decreasing_by
  exact lowestBit_clear_lt (by intro heq; simp [heq] at h)

private theorem domWordAny_eq (f : Int → Bool) (base : Int) :
    ∀ (m : Nat) (w : UInt64) (acc : List Int), w.toNat = m →
      (intCandidatesWordFast base w acc).any f = (domWordAny f base w || acc.any f) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
      intro w acc hm
      rw [intCandidatesWordFast.eq_1, domWordAny.eq_1]
      by_cases hw : (w == 0) = true
      · simp [hw]
      · simp only [hw, Bool.false_eq_true, ↓reduceDIte]
        have hne : w ≠ 0 := fun h => hw (by simp [h])
        have hlt : (w &&& (w - 1)).toNat < m := by rw [← hm]; exact lowestBit_clear_lt hne
        rw [ih _ hlt (w &&& (w - 1)) _ rfl]
        simp only [List.any_cons]
        cases f (base + (lowestBit w : Int)) <;> cases domWordAny f base (w &&& (w - 1)) <;>
          cases acc.any f <;> rfl

@[specialize] def domBitsetAny (f : Int → Bool) (base : Int) (words : Array UInt64)
    (wi : Nat) : Bool :=
  if h : wi < words.size then
    let w := words[wi]
    if w != 0 && domWordAny f (base + ((wi * 64 : Nat) : Int)) w then true
    else domBitsetAny f base words (wi + 1)
  else false
termination_by words.size - wi

private theorem domBitsetAny_eq (f : Int → Bool) (base : Int) (words : Array UInt64) :
    ∀ (k wi : Nat) (acc : List Int), words.size - wi = k →
      (intCandidatesBitsetFastGo base words wi acc).any f =
        (domBitsetAny f base words wi || acc.any f) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
      intro wi acc hk
      rw [intCandidatesBitsetFastGo.eq_1, domBitsetAny.eq_1]
      by_cases hwi : wi < words.size
      · simp only [hwi, ↓reduceDIte]
        by_cases hw : words[wi] = 0
        · have hwb : (words[wi] == 0) = true := by simp [hw]
          have hne : (words[wi] != 0) = false := by simp [hw]
          simp only [hwb, hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact ih (words.size - (wi + 1)) (by omega) (wi + 1) acc rfl
        · have hwb : (words[wi] == 0) = false := beq_false_of_ne hw
          have hne : (words[wi] != 0) = true := by simp [bne, hwb]
          simp only [hwb, hne, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          rw [ih (words.size - (wi + 1)) (by omega) (wi + 1) _ rfl]
          rw [domWordAny_eq f (base + ((wi * 64 : Nat) : Int)) _ words[wi] acc rfl]
          cases domWordAny f (base + ((wi * 64 : Nat) : Int)) words[wi] <;>
            cases domBitsetAny f base words (wi + 1) <;> cases acc.any f <;> rfl
      · simp [hwi]

@[specialize] def domBoundsAny (f : Int → Bool) (lo : Int) (n i : Nat) : Bool :=
  if _h : i < n then
    if f (lo + (i : Int)) then true
    else domBoundsAny f lo n (i + 1)
  else false
termination_by n - i

private theorem domBoundsAny_eq (f : Int → Bool) (lo hi : Int) (n : Nat)
    (hn : (n : Int) ≤ hi - lo + 1) :
    ∀ (k i : Nat), n - i = k →
      (intCandidatesAux (.bounds lo hi) lo (List.range' i (n - i))).any f =
        domBoundsAny f lo n i := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
      intro i hk
      rw [domBoundsAny.eq_1]
      by_cases hi' : i < n
      · simp only [hi', ↓reduceDIte]
        have hsub : n - i = (n - (i + 1)) + 1 := by omega
        rw [hsub, List.range'_succ, intCandidatesAux]
        have hmem : (DomC.bounds lo hi).mem (.int (lo + (i : Int))) = true := by
          simp only [DomC.mem, Bool.and_eq_true, decide_eq_true_eq]; omega
        simp only [hmem, ↓reduceIte, List.any_cons]
        rw [ih (n - (i + 1)) (by omega) (i + 1) rfl]
        cases f (lo + (i : Int)) <;> rfl
      · simp only [hi', ↓reduceDIte]
        have hz : n - i = 0 := by omega
        rw [hz, List.range'_zero, intCandidatesAux, List.any_nil]

/-- Zero-list `(intCandidates d).any f` with precomputed bounds `(a, b)`. -/
@[specialize] def domCandidatesAnyWith (d : DomC) (a b : Int) (f : Int → Bool) : Bool :=
  if b - a + 1 > 4097 then false
  else
    match d with
    | .bitset lo words => domBitsetAny f lo words 0
    | .bounds lo hi =>
        if hi < lo then false else domBoundsAny f lo (hi - lo + 1).toNat 0
    | _ => (intCandidatesAux d a (List.range (b - a + 1).toNat)).any f

theorem domCandidatesAnyWith_eq {d : DomC} {a b : Int}
    (hlo : d.lo? = some a) (hhi : d.hi? = some b) (f : Int → Bool) :
    domCandidatesAnyWith d a b f = (intCandidates d).any f := by
  unfold domCandidatesAnyWith intCandidates
  cases d with
  | bitset lo words =>
      simp only [hlo, hhi]
      by_cases hcap : b - a + 1 > 4097
      · simp [hcap]
      · simp only [hcap, ↓reduceIte]
        rw [intCandidatesBitset_eq_fast]
        unfold intCandidatesBitsetFast
        rw [List.any_reverse, domBitsetAny_eq f lo words words.size 0 [] (by omega)]
        simp
  | bounds lo hi =>
      simp only [hlo, hhi]
      by_cases hcap : b - a + 1 > 4097
      · simp [hcap]
      · simp only [hcap, ↓reduceIte]
        by_cases hlt : hi < lo
        · simp [DomC.lo?, hlt] at hlo
        · simp [DomC.lo?, DomC.hi?, hlt] at hlo hhi
          subst hlo; subst hhi
          simp only [hlt, ↓reduceIte]
          have hr : List.range (hi - lo + 1).toNat = List.range' 0 ((hi - lo + 1).toNat - 0) := by
            rw [Nat.sub_zero, List.range_eq_range']
          rw [hr]
          exact (domBoundsAny_eq f lo hi (hi - lo + 1).toNat (by omega) (hi - lo + 1).toNat 0 rfl).symm
  | bool bits =>
      simp only [hlo, hhi]
      by_cases hcap : b - a + 1 > 4097 <;> simp [hcap]
  | boundsHoles lo hi holes =>
      simp only [hlo, hhi]
      by_cases hcap : b - a + 1 > 4097 <;> simp [hcap]
  | sparse values =>
      simp only [hlo, hhi]
      by_cases hcap : b - a + 1 > 4097 <;> simp [hcap]

@[specialize] def domWordFilterMap {α : Type} (f : Int → Option α)
    (base : Int) (w : UInt64) (acc : List α) : List α :=
  if h : w == 0 then acc
  else
    let b := lowestBit w
    let acc' := match f (base + (b : Int)) with
      | some x => x :: acc
      | none => acc
    domWordFilterMap f base (w &&& (w - 1)) acc'
termination_by w.toNat
decreasing_by
  exact lowestBit_clear_lt (by intro heq; simp [heq] at h)

private theorem domWordFilterMap_eq {α : Type} (f : Int → Option α) (base : Int) :
    ∀ (m : Nat) (w : UInt64) (xs : List Int), w.toNat = m →
      domWordFilterMap f base w (xs.filterMap f) =
        (intCandidatesWordFast base w xs).filterMap f := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
      intro w xs hm
      rw [domWordFilterMap.eq_1, intCandidatesWordFast.eq_1]
      by_cases hw : (w == 0) = true
      · simp [hw]
      · simp only [hw, Bool.false_eq_true, ↓reduceDIte]
        have hne : w ≠ 0 := fun h => hw (by simp [h])
        have hlt : (w &&& (w - 1)).toNat < m := by rw [← hm]; exact lowestBit_clear_lt hne
        have hstep : (match f (base + (lowestBit w : Int)) with
            | some x => x :: xs.filterMap f
            | none => xs.filterMap f) =
            ((base + (lowestBit w : Int)) :: xs).filterMap f := by
          rw [List.filterMap_cons]
          cases f (base + (lowestBit w : Int)) <;> rfl
        rw [hstep]
        exact ih _ hlt (w &&& (w - 1)) _ rfl

@[specialize] def domBitsetFilterMap {α : Type} (f : Int → Option α)
    (base : Int) (words : Array UInt64) (wi : Nat) (acc : List α) : List α :=
  if h : wi < words.size then
    let w := words[wi]
    let acc' := if w == 0 then acc
      else domWordFilterMap f (base + ((wi * 64 : Nat) : Int)) w acc
    domBitsetFilterMap f base words (wi + 1) acc'
  else acc
termination_by words.size - wi

private theorem domBitsetFilterMap_eq {α : Type} (f : Int → Option α)
    (base : Int) (words : Array UInt64) :
    ∀ (k wi : Nat) (xs : List Int), words.size - wi = k →
      domBitsetFilterMap f base words wi (xs.filterMap f) =
        (intCandidatesBitsetFastGo base words wi xs).filterMap f := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
      intro wi xs hk
      rw [domBitsetFilterMap.eq_1, intCandidatesBitsetFastGo.eq_1]
      by_cases hwi : wi < words.size
      · simp only [hwi, ↓reduceDIte]
        by_cases hw : (words[wi] == 0) = true
        · simp only [hw, ↓reduceIte]
          exact ih (words.size - (wi + 1)) (by omega) (wi + 1) xs rfl
        · simp only [hw, Bool.false_eq_true, ↓reduceIte]
          rw [domWordFilterMap_eq f (base + ((wi * 64 : Nat) : Int)) _ words[wi] xs rfl]
          exact ih (words.size - (wi + 1)) (by omega) (wi + 1) _ rfl
      · simp [hwi]

@[specialize] def domBoundsFilterMap {α : Type} (f : Int → Option α)
    (lo : Int) (n i : Nat) (acc : List α) : List α :=
  if _h : i < n then
    let acc' := match f (lo + (i : Int)) with
      | some x => x :: acc
      | none => acc
    domBoundsFilterMap f lo n (i + 1) acc'
  else acc.reverse
termination_by n - i

private theorem domBoundsFilterMap_eq {α : Type} (f : Int → Option α) (lo hi : Int) (n : Nat)
    (hn : (n : Int) ≤ hi - lo + 1) :
    ∀ (k i : Nat) (acc : List α), n - i = k →
      domBoundsFilterMap f lo n i acc =
        acc.reverse ++ (intCandidatesAux (.bounds lo hi) lo (List.range' i (n - i))).filterMap f := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
      intro i acc hk
      rw [domBoundsFilterMap.eq_1]
      by_cases hi' : i < n
      · simp only [hi', ↓reduceDIte]
        have hsub : n - i = (n - (i + 1)) + 1 := by omega
        rw [hsub, List.range'_succ, intCandidatesAux]
        have hmem : (DomC.bounds lo hi).mem (.int (lo + (i : Int))) = true := by
          simp only [DomC.mem, Bool.and_eq_true, decide_eq_true_eq]; omega
        simp only [hmem, ↓reduceIte, List.filterMap_cons]
        rw [ih (n - (i + 1)) (by omega) (i + 1) _ rfl]
        cases f (lo + (i : Int)) with
        | none => rfl
        | some x => simp [List.reverse_cons, List.append_assoc]
      · simp only [hi', ↓reduceDIte]
        have hz : n - i = 0 := by omega
        rw [hz, List.range'_zero, intCandidatesAux, List.filterMap_nil, List.append_nil]

/-- Zero-list `(intCandidates d).filterMap f` with precomputed bounds `(a, b)`. -/
@[specialize] def domCandidatesFilterMapWith {α : Type} (d : DomC) (a b : Int)
    (f : Int → Option α) : List α :=
  if b - a + 1 > 4097 then []
  else
    match d with
    | .bitset lo words => (domBitsetFilterMap f lo words 0 []).reverse
    | .bounds lo hi =>
        if hi < lo then [] else domBoundsFilterMap f lo (hi - lo + 1).toNat 0 []
    | _ => (intCandidatesAux d a (List.range (b - a + 1).toNat)).filterMap f

theorem domCandidatesFilterMapWith_eq {α : Type} {d : DomC} {a b : Int}
    (hlo : d.lo? = some a) (hhi : d.hi? = some b) (f : Int → Option α) :
    domCandidatesFilterMapWith d a b f = (intCandidates d).filterMap f := by
  unfold domCandidatesFilterMapWith intCandidates
  cases d with
  | bitset lo words =>
      simp only [hlo, hhi]
      by_cases hcap : b - a + 1 > 4097
      · simp [hcap]
      · simp only [hcap, ↓reduceIte]
        rw [intCandidatesBitset_eq_fast]
        unfold intCandidatesBitsetFast
        have hgo := domBitsetFilterMap_eq f lo words words.size 0 [] (by omega)
        simp only [List.filterMap_nil] at hgo
        rw [hgo, List.filterMap_reverse]
  | bounds lo hi =>
      simp only [hlo, hhi]
      by_cases hcap : b - a + 1 > 4097
      · simp [hcap]
      · simp only [hcap, ↓reduceIte]
        by_cases hlt : hi < lo
        · simp [DomC.lo?, hlt] at hlo
        · simp [DomC.lo?, DomC.hi?, hlt] at hlo hhi
          subst hlo; subst hhi
          simp only [hlt, ↓reduceIte]
          have hr : List.range (hi - lo + 1).toNat = List.range' 0 ((hi - lo + 1).toNat - 0) := by
            rw [Nat.sub_zero, List.range_eq_range']
          rw [hr]
          have hgo := domBoundsFilterMap_eq f lo hi (hi - lo + 1).toNat (by omega) (hi - lo + 1).toNat 0 [] rfl
          simpa using hgo
  | bool bits =>
      simp only [hlo, hhi]
      by_cases hcap : b - a + 1 > 4097 <;> simp [hcap]
  | boundsHoles lo hi holes =>
      simp only [hlo, hhi]
      by_cases hcap : b - a + 1 > 4097 <;> simp [hcap]
  | sparse values =>
      simp only [hlo, hhi]
      by_cases hcap : b - a + 1 > 4097 <;> simp [hcap]

theorem mem_intCandidatesAux {d : DomC} {lo : Int} {ns : List Nat} {v : Int}
    (h : v ∈ intCandidatesAux d lo ns) : d.mem (.int v) = true := by
  induction ns with
  | nil => simp [intCandidatesAux] at h
  | cons n ns ih =>
      simp only [intCandidatesAux] at h
      split at h
      · rcases List.mem_cons.mp h with rfl | htail
        · assumption
        · exact ih htail
      · exact ih h

theorem mem_intCandidatesWordGo {w : UInt64} {P : Int → Prop} {wbase : Int} :
    ∀ (fuel i : Nat) (acc : List Int), i + fuel = 64 →
      (∀ j, j < 64 → w.toNat.testBit j = true → P (wbase + (j : Int))) →
      (∀ v ∈ acc, P v) →
      ∀ v ∈ intCandidatesWordGo wbase w fuel i acc, P v := by
  intro fuel
  induction fuel with
  | zero =>
      intro i acc hinv hP hacc v hv
      rw [intCandidatesWordGo.eq_1] at hv
      exact hacc v hv
  | succ fuel ih =>
      intro i acc hinv hP hacc v hv
      have hi : i < 64 := by omega
      rw [intCandidatesWordGo.eq_2] at hv
      by_cases hbit : (w &&& u64bit i) != 0
      · rw [if_pos hbit] at hv
        apply ih (i + 1) ((wbase + (i : Int)) :: acc) (by omega) hP ?_ v hv
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hP i hi ((uint64_and_u64bit_ne_zero_iff w hi).mp hbit)
        · exact hacc u hu
      · rw [if_neg hbit] at hv
        exact ih (i + 1) acc (by omega) hP hacc v hv

/-- A set bit in a stored word is a member of the bit-set array. -/
theorem bitsetMem_eq_true_of_getElem?_testBit {words : Array UInt64} {wi j : Nat}
    {w : UInt64} (h : words[wi]? = some w) (hj : j < 64)
    (hb : w.toNat.testBit j = true) :
    bitsetMem words (wi * 64 + j) = true := by
  rw [bitsetMem_eq_true_iff]
  refine ⟨w, ?_, ?_⟩
  · have hdiv : (wi * 64 + j) / 64 = wi := by
      refine Nat.div_eq_of_lt_le ?_ ?_
      · omega
      · rw [Nat.succ_mul]
        omega
    rw [hdiv]
    exact h
  · have hmod : (wi * 64 + j) % 64 = j := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]
    rw [hmod]
    exact hb

theorem mem_intCandidatesBitsetGo {base : Int} {words : Array UInt64} :
    ∀ (fuel wi : Nat) (acc : List Int), wi + fuel ≤ words.size →
      (∀ v ∈ acc, ∃ n : Nat, v = base + (n : Int) ∧ bitsetMem words n = true) →
      ∀ v ∈ intCandidatesBitsetGo base words fuel wi acc,
        ∃ n : Nat, v = base + (n : Int) ∧ bitsetMem words n = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro wi acc hbound hacc v hv
      rw [intCandidatesBitsetGo.eq_1] at hv
      exact hacc v hv
  | succ fuel ih =>
      intro wi acc hbound hacc v hv
      rw [intCandidatesBitsetGo.eq_2] at hv
      split at hv
      · rename_i w hw
        apply ih (wi + 1) _ (by omega) ?_ v hv
        intro u hu
        refine mem_intCandidatesWordGo (P := fun u =>
            ∃ n : Nat, u = base + (n : Int) ∧ bitsetMem words n = true)
          (wbase := base + ((wi * 64 : Nat) : Int)) 64 0 acc (by omega) ?_ hacc u hu
        intro j hj hbit
        refine ⟨wi * 64 + j, ?_, ?_⟩
        · push_cast
          omega
        · exact bitsetMem_eq_true_of_getElem?_testBit hw hj hbit
      · exact hacc v hv

theorem mem_intCandidatesBitset {lo : Int} {words : Array UInt64} {v : Int}
    (h : v ∈ intCandidatesBitset lo words) :
    (DomC.bitset lo words).mem (.int v) = true := by
  unfold intCandidatesBitset at h
  rw [List.mem_reverse] at h
  obtain ⟨n, hv, hmem⟩ := mem_intCandidatesBitsetGo words.size 0 []
    (by omega) (by intro u hu; simp at hu) v h
  subst hv
  have hsub : lo + (n : Int) - lo = (n : Int) := by omega
  simp [DomC.mem, hsub, hmem]

theorem mem_intCandidates {d : DomC} {v : Int}
    (h : v ∈ intCandidates d) : d.mem (.int v) = true := by
  unfold intCandidates at h
  split at h
  · split at h
    · rename_i a b hlo hhi
      split at h
      · simp at h
      · exact mem_intCandidatesBitset h
    · simp at h
  · split at h
    · rename_i lo hi hlo hhi
      split at h
      · simp at h
      · exact mem_intCandidatesAux h
    · simp at h

/-- Keep a prune batch only when it leaves at least one value in the
domain being pruned. -/
def safePrunes (d : DomC) (ps : List (Literal × Clause)) :
    List (Literal × Clause) :=
  match ps with
  | [] => []
  | _ => if ps.length < d.size then ps else []

/-- Stripping the safety guard from a prune batch. -/
theorem mem_safePrunes {d : DomC} {ps : List (Literal × Clause)}
    {l : Literal} {reason : Clause}
    (h : (l, reason) ∈ safePrunes d ps) : (l, reason) ∈ ps := by
  unfold safePrunes at h
  cases ps with
  | nil => simp at h
  | cons p ps' =>
      dsimp only at h
      split at h
      · exact h
      · simp at h

/-- When an integer value is absent from `memIntView`, the literal
`x ≠ v` evaluates to `false` on the compact domain. -/
theorem DomC.evalLit_negNe_false_of_not_memIntView (d : DomC) (s : Nat) {v : Int}
    (h : d.memIntView v = false) : d.evalLit (negNe s v) = some false := by
  unfold DomC.evalLit negNe
  dsimp only
  by_cases hfix : d.fixedValue.isSome = true
  · simp [hfix, h]
  · simp [hfix, h]

/-- When a domain is fixed to the integer `v`, `x ≠ v` evaluates to
`false`. -/
theorem DomC.evalLit_posNe_false_of_fixed_int {d : DomC} {s : Nat} {v : Int}
    (h : d.fixedValue = some (.int v)) (hm : d.mem (.int v) = true) :
    d.evalLit (posNe s v) = some false :=
  DomC.evalLit_posNe_of_fixed h hm

/-- A pruned literal batch is built from an attached list of pure pairs,
so every emitted clause carries a proof of entailment. -/
def mkElemPruneArray (p : CompiledProblem DomConstraint) (T : LitTable)
    (pairs : List (Literal × Clause))
    (H : ∀ (l : Literal) (reason : Clause), (l, reason) ∈ pairs → Entailed p reason) :
    Array (PLit × EClause p T) :=
  (pairs.attach.map fun x =>
    (pLit x.1.1, EClause.ofLiterals p T x.1.2 (H x.1.1 x.1.2 x.2))).toArray

theorem mkElemPruneArray_mem (p : CompiledProblem DomConstraint) (T : LitTable)
    (pairs : List (Literal × Clause))
    (H : ∀ (l : Literal) (reason : Clause), (l, reason) ∈ pairs → Entailed p reason)
    {q : PLit × EClause p T} (hq : q ∈ (mkElemPruneArray p T pairs H).toList) :
    ∃ (l : Literal) (reason : Clause), (l, reason) ∈ pairs ∧
      q.1.lit = l ∧ T.decodeClause q.2.lits = reason := by
  unfold mkElemPruneArray at hq
  rw [Array.mem_toList_iff, List.mem_toArray, List.mem_map] at hq
  obtain ⟨x, hx, rfl⟩ := hq
  refine ⟨x.1.1, x.1.2, x.2, rfl, ?_⟩
  exact LitTable.decodeClause_map_pLit T x.1.2

/-! ## Stage 1: the constant-table element -/

/-- The pure decision of the constant-table propagator. -/
inductive AieOut where
  | fix
  | conflict (ls : List Literal)
  | prune (pairs : List (Literal × Clause))

/-- The fixed-index result-bounds prunes.  Both pivots preserve the
entry value `v`, and both reasons are entailed by the pin
`i = idx` together with the table read. -/
def aieFixedPrunes (dk : DomC) (i k : Nat) (idx v : Int) :
    List (Literal × Clause) :=
  (if dk.evalLit (posLe k v) = none then
      [(posLe k v, [posLe k v, posNe i idx])]
    else []) ++
  (if dk.evalLit (negLe k (v - 1)) = none then
      [(negLe k (v - 1), [negLe k (v - 1), posNe i idx])]
    else [])

/-- Does the current index domain contain a value whose entry lies in
the result domain? -/
def aieHasGood (di dk : DomC) (xs : List Int) : Bool :=
  (intCandidates di).any fun v =>
    match valuesGet1 (xs.map Value.int) v with
    | some (.int w) => dk.memIntView w
    | _ => false

/-- Unsupported index-value prunes in the general branch: out-of-range
values get the unit clause; an in-range entry outside the result domain
gets the escape literal `k ≠ entry`.  The size guard ensures the batch
leaves at least one value when a good candidate exists. -/
def aieBadIndexPrunes (di dk : DomC) (xs : List Int) (i k : Nat) :
    List (Literal × Clause) :=
  (intCandidates di).filterMap fun v =>
    match valuesGet1 (xs.map Value.int) v with
    | none =>
        if 1 < di.size then some (posNe i v, [posNe i v]) else none
    | some (.int w) =>
        if dk.memIntView w then none
        else if 1 < di.size then some (posNe i v, [posNe i v, negNe k w])
        else none
    | some _ => none

/-- The integer table entries at the hull positions `lo..hi`.  The
caller caps the span; a non-positive span gives the empty list.  The
array projection is hoisted so the scan is linear in the table size. -/
def aieEntries (xs : List Int) (lo hi : Int) : List Int :=
  let xa := (xs.map Value.int).toArray
  (List.range (hi - lo + 1).toNat).filterMap fun n =>
    match valuesGet1A xa (lo + Int.ofNat n) with
    | some (.int v) => some v
    | _ => none

/-- `aieEntries` with the table array already hoisted by the caller. -/
def aieEntriesA (xa : Array Value) (lo hi : Int) : List Int :=
  (List.range (hi - lo + 1).toNat).filterMap fun n =>
    match valuesGet1A xa (lo + Int.ofNat n) with
    | some (.int v) => some v
    | _ => none

theorem aieEntriesA_eq (xs : List Int) (lo hi : Int) :
    aieEntriesA (xs.map Value.int).toArray lo hi = aieEntries xs lo hi := by
  unfold aieEntriesA aieEntries
  rfl

/-- Every in-range table read belongs to the segment entry list. -/
theorem mem_aieEntries {xs : List Int} {lo hi idx v : Int}
    (hlo : lo ≤ idx) (hhi : idx ≤ hi)
    (hent : valuesGet1 (xs.map Value.int) idx = some (.int v)) :
    v ∈ aieEntries xs lo hi := by
  unfold aieEntries
  dsimp only
  rw [List.mem_filterMap]
  refine ⟨(idx - lo).toNat, ?_, ?_⟩
  · rw [List.mem_range]
    have hpos : (0 : Int) ≤ idx - lo := by omega
    rw [Int.toNat_lt hpos]
    have hwidth : (0 : Int) ≤ hi - lo + 1 := by omega
    rw [Int.toNat_of_nonneg hwidth]
    omega
  · have hidx : lo + max (idx - lo) 0 = idx := by omega
    have hget : valuesGet1A (xs.map Value.int).toArray idx = some (.int v) := by
      rw [valuesGet1A_toArray]
      exact hent
    simp [hidx, hget]

/-- The minimum of a nonempty entry list is below each of its members. -/
theorem aieEntries_min_le {es : List Int} {m v : Int}
    (hmin : es.min? = some m) (hv : v ∈ es) : m ≤ v :=
  (List.le_min?_iff hmin).1 (Int.le_refl m) v hv

/-- The maximum of a nonempty entry list is above each of its members. -/
theorem aieEntries_le_max {es : List Int} {M v : Int}
    (hmax : es.max? = some M) (hv : v ∈ es) : v ≤ M :=
  (List.max?_le_iff hmax).1 (Int.le_refl M) v hv

/-- Width of the whole table image. -/
def aieTableSpan (xs : List Int) : Int :=
  match xs.min?, xs.max? with
  | some a, some b => b - a + 1
  | _, _ => 0

/-- Hull-bounds prunes: the table image over the current index hull
bounds the result.  The batch is scoped to small, narrow-image tables
and to a full index interval: the wide tdtsp table shapes and index
domains with holes are left to the other element rules, since their
bounds batches change the search trajectory without a measured win.
Both reasons carry the two falsified index-hull escape literals. -/
def aieHullBoundsPrunes (di : DomC) (xs : List Int) (lo hi m M : Int)
    (dk : DomC) (i k : Nat) : List (Literal × Clause) :=
  if 256 < xs.length || 192 < aieTableSpan xs ||
      di.size < (hi - lo + 1).toNat then []
  else
    (if dk.evalLit (negLe k (m - 1)) = none then
        [(negLe k (m - 1), [negLe k (m - 1), posLe i (lo - 1), negLe i hi])]
      else []) ++
    (if dk.evalLit (posLe k M) = none then
        [(posLe k M, [posLe k M, posLe i (lo - 1), negLe i hi])]
      else [])

/-- `aieHullBoundsPrunes` with the table length and image span passed in,
so the propagator computes them once instead of on every wake. -/
def aieHullBoundsPrunesA (len : Nat) (span : Int) (di : DomC) (lo hi m M : Int)
    (dk : DomC) (i k : Nat) : List (Literal × Clause) :=
  if 256 < len || 192 < span ||
      di.size < (hi - lo + 1).toNat then []
  else
    (if dk.evalLit (negLe k (m - 1)) = none then
        [(negLe k (m - 1), [negLe k (m - 1), posLe i (lo - 1), negLe i hi])]
      else []) ++
    (if dk.evalLit (posLe k M) = none then
        [(posLe k M, [posLe k M, posLe i (lo - 1), negLe i hi])]
      else [])

theorem aieHullBoundsPrunesA_eq (xs : List Int) (di : DomC) (lo hi m M : Int)
    (dk : DomC) (i k : Nat) :
    aieHullBoundsPrunesA xs.length (aieTableSpan xs) di lo hi m M dk i k =
      aieHullBoundsPrunes di xs lo hi m M dk i k := rfl

/-- Result values inside the image hull but absent from the image are
removed; the reason names the two index-hull escape literals. -/
def aieHullValueCandidates (lo hi m M : Int) (es : List Int)
    (dk : DomC) (i k : Nat) : List (Literal × Clause) :=
  (intCandidates dk).filterMap fun w =>
    if w < m || M < w then none
    else if es.contains w then none
    else if dk.evalLit (posNe k w) = none then
      some (posNe k w, [posNe k w, posLe i (lo - 1), negLe i hi])
    else none

/-- The guarded result-value batch.  The size guards keep the
membership scan small; wider tables or results are left unchanged.
The caps bound the batch: an image wider than 192 values (the tdtsp
constant-table shape) is left to bounds, since its value batch changes
the search trajectory without a measured win, and a current result
domain above 192 values is skipped for cost. -/
def aieHullValuePrunes (lo hi m M : Int) (es : List Int)
    (dk : DomC) (i k : Nat) : List (Literal × Clause) :=
  if 64 < es.length || 192 < dk.size || 192 < M - m + 1 then []
  else safePrunes dk (aieHullValueCandidates lo hi m M es dk i k)

/-- The index hull, its table-image bounds, and the image entries.  The
span cap keeps the per-call scan bounded. -/
def aieHullBase (di : DomC) (xs : List Int) :
    Option (Int × Int × Int × Int × List Int) :=
  di.lo?.bind fun lo =>
    di.hi?.bind fun hi =>
      if hi - lo + 1 ≤ 0 || 256 < hi - lo + 1 then none
      else
        let es := aieEntries xs lo hi
        es.min?.bind fun m =>
          es.max?.map fun M => (lo, hi, m, M, es)

/-- Result-side hull prunes for the constant-table element.  A fixed
result cannot be pruned, so its scan is skipped; the combined batch is
size-guarded so it never empties the result domain.  For a small table
whose value batch is active, the bounds batch is logically subsumed by
the value batch and is omitted: the two together change the tower
optimum trajectory, while the value batch alone keeps the measured win. -/
def aieHullPrunes (di dk : DomC) (xs : List Int) (i k : Nat) :
    List (Literal × Clause) :=
  match dk.fixedValue with
  | some _ => []
  | none =>
      match aieHullBase di xs with
      | none => []
      | some (lo, hi, m, M, es) =>
          let vps := aieHullValuePrunes lo hi m M es dk i k
          let bps := aieHullBoundsPrunes di xs lo hi m M dk i k
          safePrunes dk
            (if xs.length ≤ 16 ∧ 0 < vps.length then vps else bps ++ vps)

/-- Single-pass table-image summary `(cnt, minVal, maxVal)` over `xa[lo .. lo + n - 1]`,
avoiding `List.range` and `aieEntriesA` list materialization. -/
private def aieImageSummaryGo (xa : Array Value) (lo : Int) (n i cnt : Nat)
    (m M : Int) : Nat × Int × Int :=
  if _h : i < n then
    match valuesGet1A xa (lo + Int.ofNat i) with
    | some (.int v) =>
        if cnt == 0 then
          aieImageSummaryGo xa lo n (i + 1) 1 v v
        else
          aieImageSummaryGo xa lo n (i + 1) (cnt + 1) (if v < m then v else m) (if M < v then v else M)
    | _ => aieImageSummaryGo xa lo n (i + 1) cnt m M
  else (cnt, m, M)
termination_by n - i

private theorem aieImageSummaryGo_spec (xa : Array Value) (lo : Int) (n : Nat) :
    ∀ (k i cnt : Nat) (m M : Int), n - i = k → (cnt > 0 → m ≤ M) →
      let es := (List.range' i (n - i)).filterMap fun t =>
        match valuesGet1A xa (lo + Int.ofNat t) with
        | some (.int v) => some v
        | _ => none
      let r := aieImageSummaryGo xa lo n i cnt m M
      r.1 = cnt + es.length ∧
      (r.1 = 0 → cnt = 0 ∧ es = []) ∧
      (r.1 > 0 →
        (cnt = 0 → es.min? = some r.2.1 ∧ es.max? = some r.2.2) ∧
        (cnt > 0 →
          (match es.min? with | none => r.2.1 = m | some em => r.2.1 = min m em) ∧
          (match es.max? with | none => r.2.2 = M | some eM => r.2.2 = max M eM))) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
      intro i cnt m M hk hle
      rw [aieImageSummaryGo.eq_1]
      by_cases hi : i < n
      · simp only [hi, ↓reduceDIte]
        have hsub : n - i = (n - (i + 1)) + 1 := by omega
        have hstep_none :
            (match valuesGet1A xa (lo + Int.ofNat i) with
             | some (.int v) => some v
             | _ => none) = none →
            ((List.range' i (n - i)).filterMap fun t =>
              match valuesGet1A xa (lo + Int.ofNat t) with
              | some (.int v) => some v
              | _ => none) =
            ((List.range' (i + 1) (n - (i + 1))).filterMap fun t =>
              match valuesGet1A xa (lo + Int.ofNat t) with
              | some (.int v) => some v
              | _ => none) := by
          intro hf
          rw [hsub, List.range'_succ, List.filterMap_cons, hf]
        cases hv : valuesGet1A xa (lo + Int.ofNat i) with
        | none =>
            have hf : (match valuesGet1A xa (lo + Int.ofNat i) with | some (.int v) => some v | _ => none) = none := by
              rw [hv]
            have hrec := ih (n - (i + 1)) (by omega) (i + 1) cnt m M rfl hle
            dsimp only at hrec ⊢
            change _ ∧ _ ∧ _
            rw [hstep_none hf]
            exact hrec
        | some val =>
            cases val with
            | int v =>
                have hes_eq : ((List.range' i (n - i)).filterMap fun t =>
                    match valuesGet1A xa (lo + Int.ofNat t) with
                    | some (.int v) => some v
                    | _ => none) =
                    v :: ((List.range' (i + 1) (n - (i + 1))).filterMap fun t =>
                      match valuesGet1A xa (lo + Int.ofNat t) with
                      | some (.int v) => some v
                      | _ => none) := by
                  rw [hsub, List.range'_succ, List.filterMap_cons, hv]
                by_cases hc0 : cnt = 0
                · subst hc0
                  simp only [beq_self_eq_true, ↓reduceIte]
                  have hrec := ih (n - (i + 1)) (by omega) (i + 1) 1 v v rfl (fun _ => Int.le_refl v)
                  dsimp only at hrec ⊢
                  change _ ∧ _ ∧ _
                  rw [hes_eq]
                  have hrec1 := hrec.1
                  have hgt : (aieImageSummaryGo xa lo n (i + 1) 1 v v).1 > 0 := by omega
                  refine ⟨by rw [List.length_cons]; omega, by intro h0; omega, ?_⟩
                  intro _
                  refine ⟨fun _ => ?_, fun h => by omega⟩
                  obtain ⟨hmin, hmax⟩ := (hrec.2.2 hgt).2 (by omega)
                  cases htl : ((List.range' (i + 1) (n - (i + 1))).filterMap fun t =>
                      match valuesGet1A xa (lo + Int.ofNat t) with
                      | some (.int v) => some v
                      | _ => none) with
                  | nil =>
                      simp only [htl, List.min?_nil, List.max?_nil] at hmin hmax
                      simp [hmin, hmax]
                  | cons u us =>
                      rw [htl] at hmin hmax
                      cases hm' : (u :: us).min? with
                      | none => simp at hm'
                      | some em =>
                          cases hM' : (u :: us).max? with
                          | none => simp at hM'
                          | some eM =>
                              rw [hm'] at hmin; rw [hM'] at hmax
                              simp only [List.min?_cons, List.max?_cons, hm', hM', Option.elim]
                              exact ⟨congrArg some hmin.symm, congrArg some hmax.symm⟩
                · have hcb : (cnt == 0) = false := beq_false_of_ne hc0
                  simp only [hcb, Bool.false_eq_true, ↓reduceIte]
                  have hle' : (if v < m then v else m) ≤ (if M < v then v else M) := by
                    have := hle (by omega); split <;> split <;> omega
                  have hrec := ih (n - (i + 1)) (by omega) (i + 1) (cnt + 1)
                    (if v < m then v else m) (if M < v then v else M) rfl (fun _ => hle')
                  dsimp only at hrec ⊢
                  change _ ∧ _ ∧ _
                  rw [hes_eq]
                  have hrec1 := hrec.1
                  have hgt : (aieImageSummaryGo xa lo n (i + 1) (cnt + 1) (if v < m then v else m) (if M < v then v else M)).1 > 0 := by omega
                  refine ⟨by rw [List.length_cons]; omega, by intro h0; omega, ?_⟩
                  intro _
                  refine ⟨fun h => absurd h hc0, fun _ => ?_⟩
                  obtain ⟨hmin, hmax⟩ := (hrec.2.2 hgt).2 (by omega)
                  cases htl : ((List.range' (i + 1) (n - (i + 1))).filterMap fun t =>
                      match valuesGet1A xa (lo + Int.ofNat t) with
                      | some (.int v) => some v
                      | _ => none) with
                  | nil =>
                      simp only [htl, List.min?_nil, List.max?_nil] at hmin hmax
                      simp only [List.min?_cons, List.max?_cons, List.min?_nil, List.max?_nil, Option.elim]
                      exact ⟨by rw [hmin]; split <;> omega,
                             by rw [hmax]; split <;> omega⟩
                  | cons u us =>
                      rw [htl] at hmin hmax
                      cases hm' : (u :: us).min? with
                      | none => simp at hm'
                      | some em =>
                          cases hM' : (u :: us).max? with
                          | none => simp at hM'
                          | some eM =>
                              rw [hm'] at hmin; rw [hM'] at hmax
                              simp only [List.min?_cons, List.max?_cons, hm', hM', Option.elim]
                              exact ⟨by rw [hmin]; split <;> omega,
                                     by rw [hmax]; split <;> omega⟩
            | bool _ =>
                have hf : (match valuesGet1A xa (lo + Int.ofNat i) with | some (.int v) => some v | _ => none) = none := by
                  rw [hv]
                have hrec := ih (n - (i + 1)) (by omega) (i + 1) cnt m M rfl hle
                dsimp only at hrec ⊢
                change _ ∧ _ ∧ _
                rw [hstep_none hf]
                exact hrec
            | setOfInt _ =>
                have hf : (match valuesGet1A xa (lo + Int.ofNat i) with | some (.int v) => some v | _ => none) = none := by
                  rw [hv]
                have hrec := ih (n - (i + 1)) (by omega) (i + 1) cnt m M rfl hle
                dsimp only at hrec ⊢
                change _ ∧ _ ∧ _
                rw [hstep_none hf]
                exact hrec
            | array _ =>
                have hf : (match valuesGet1A xa (lo + Int.ofNat i) with | some (.int v) => some v | _ => none) = none := by
                  rw [hv]
                have hrec := ih (n - (i + 1)) (by omega) (i + 1) cnt m M rfl hle
                dsimp only at hrec ⊢
                change _ ∧ _ ∧ _
                rw [hstep_none hf]
                exact hrec
      · simp only [hi, ↓reduceDIte]
        have hz : n - i = 0 := by omega
        rw [hz, List.range'_zero, List.filterMap_nil, List.length_nil, Nat.add_zero,
          List.min?_nil, List.max?_nil]
        dsimp only
        exact ⟨rfl, fun h0 => ⟨h0, rfl⟩, fun hgt => ⟨fun h0 => by omega, fun _ => by simp⟩⟩

/-- Build a 192-bit (3-word) presence mask of `aieEntriesA xa lo hi` shifted by `m`. -/
private def aieImageMaskGo (xa : Array Value) (lo : Int) (n i : Nat) (m : Int)
    (w0 w1 w2 : UInt64) : UInt64 × UInt64 × UInt64 :=
  if _h : i < n then
    match valuesGet1A xa (lo + Int.ofNat i) with
    | some (.int v) =>
        let off := (v - m).toNat
        if off < 64 then
          aieImageMaskGo xa lo n (i + 1) m (w0 ||| u64bit off) w1 w2
        else if off < 128 then
          aieImageMaskGo xa lo n (i + 1) m w0 (w1 ||| u64bit (off - 64)) w2
        else if off < 192 then
          aieImageMaskGo xa lo n (i + 1) m w0 w1 (w2 ||| u64bit (off - 128))
        else
          aieImageMaskGo xa lo n (i + 1) m w0 w1 w2
    | _ => aieImageMaskGo xa lo n (i + 1) m w0 w1 w2
  else (w0, w1, w2)
termination_by n - i

@[inline] private def aieMaskTest (w0 w1 w2 : UInt64) (off : Nat) : Bool :=
  if off < 64 then (w0 &&& u64bit off) != 0
  else if off < 128 then (w1 &&& u64bit (off - 64)) != 0
  else if off < 192 then (w2 &&& u64bit (off - 128)) != 0
  else false

private theorem aieMaskTest_or_u64bit (w : UInt64) {a b : Nat} (ha : a < 64) (hb : b < 64) :
    (((w ||| u64bit a) &&& u64bit b) != 0) =
      (((w &&& u64bit b) != 0) || decide (a = b)) := by
  have hiff := uint64_or_u64bit_and_u64bit_ne_zero_iff w ha hb
  cases hl : (((w ||| u64bit a) &&& u64bit b) != 0) <;>
    cases hr : ((w &&& u64bit b) != 0) <;>
    by_cases hab : a = b <;> simp_all

private theorem aieImageMaskGo_test (xa : Array Value) (lo : Int) (n : Nat) (m : Int) :
    ∀ (k i : Nat) (w0 w1 w2 : UInt64) (val : Int), n - i = k →
      m ≤ val → val - m < 192 →
      (∀ t, i ≤ t → t < n → ∀ v, valuesGet1A xa (lo + Int.ofNat t) = some (.int v) → m ≤ v ∧ v - m < 192) →
      let r := aieImageMaskGo xa lo n i m w0 w1 w2
      aieMaskTest r.1 r.2.1 r.2.2 (val - m).toNat =
        (aieMaskTest w0 w1 w2 (val - m).toNat ||
          ((List.range' i (n - i)).filterMap fun t =>
            match valuesGet1A xa (lo + Int.ofNat t) with
            | some (.int v) => some v
            | _ => none).contains val) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
      intro i w0 w1 w2 val hk hm hlt hbound
      rw [aieImageMaskGo.eq_1]
      by_cases hi : i < n
      · simp only [hi, ↓reduceDIte]
        have hsub : n - i = (n - (i + 1)) + 1 := by omega
        have hbound' : ∀ t, i + 1 ≤ t → t < n → ∀ v,
            valuesGet1A xa (lo + Int.ofNat t) = some (.int v) → m ≤ v ∧ v - m < 192 :=
          fun t ht1 ht2 v hv => hbound t (by omega) ht2 v hv
        rw [hsub, List.range'_succ, List.filterMap_cons]
        cases hv : valuesGet1A xa (lo + Int.ofNat i) with
        | none =>
            exact ih (n - (i + 1)) (by omega) (i + 1) w0 w1 w2 val rfl hm hlt hbound'
        | some v' =>
            cases v' with
            | int v =>
                obtain ⟨hvm, hvlt⟩ := hbound i (Nat.le_refl i) hi v hv
                have hoff_lt : (v - m).toNat < 192 := by omega
                have hval_lt : (val - m).toNat < 192 := by omega
                have htail : (v :: (List.range' (i + 1) (n - (i + 1))).filterMap fun t =>
                    match valuesGet1A xa (lo + Int.ofNat t) with
                    | some (.int v) => some v
                    | _ => none).contains val =
                    ((val == v) || ((List.range' (i + 1) (n - (i + 1))).filterMap fun t =>
                      match valuesGet1A xa (lo + Int.ofNat t) with
                      | some (.int v) => some v
                      | _ => none).contains val) := by
                  simp only [List.contains_cons]
                have hcomm : (val == v) = (v == val) := by
                  by_cases he : v = val
                  · subst he; simp
                  · simp [beq_false_of_ne he, beq_false_of_ne (Ne.symm he)]
                by_cases h1 : (v - m).toNat < 64
                · simp only [h1, ↓reduceIte]
                  rw [ih (n - (i + 1)) (by omega) (i + 1) (w0 ||| u64bit (v - m).toNat) w1 w2 val rfl hm hlt hbound']
                  rw [htail, hcomm, ← Bool.or_assoc]
                  congr 1
                  unfold aieMaskTest
                  by_cases hb1 : (val - m).toNat < 64
                  · simp only [hb1, ↓reduceIte, aieMaskTest_or_u64bit w0 h1 hb1]
                    by_cases he : v = val
                    · subst he; simp
                    · have hne : (v - m).toNat ≠ (val - m).toNat := by omega
                      simp [hne, beq_false_of_ne he]
                  · have hne : v ≠ val := by omega
                    simp [hb1, beq_false_of_ne hne]
                · by_cases h2 : (v - m).toNat < 128
                  · simp only [h1, h2, ↓reduceIte]
                    rw [ih (n - (i + 1)) (by omega) (i + 1) w0 (w1 ||| u64bit ((v - m).toNat - 64)) w2 val rfl hm hlt hbound']
                    rw [htail, hcomm, ← Bool.or_assoc]
                    congr 1
                    unfold aieMaskTest
                    by_cases hb1 : (val - m).toNat < 64
                    · have hne : v ≠ val := by omega
                      simp [hb1, beq_false_of_ne hne]
                    · by_cases hb2 : (val - m).toNat < 128
                      · simp only [hb1, hb2, ↓reduceIte,
                          aieMaskTest_or_u64bit w1 (show (v - m).toNat - 64 < 64 by omega)
                            (show (val - m).toNat - 64 < 64 by omega)]
                        by_cases he : v = val
                        · subst he; simp
                        · have hne : (v - m).toNat - 64 ≠ (val - m).toNat - 64 := by omega
                          simp [hne, beq_false_of_ne he]
                      · have hne : v ≠ val := by omega
                        simp [hb1, hb2, beq_false_of_ne hne]
                  · simp only [h1, h2, hoff_lt, ↓reduceIte]
                    rw [ih (n - (i + 1)) (by omega) (i + 1) w0 w1 (w2 ||| u64bit ((v - m).toNat - 128)) val rfl hm hlt hbound']
                    rw [htail, hcomm, ← Bool.or_assoc]
                    congr 1
                    unfold aieMaskTest
                    by_cases hb1 : (val - m).toNat < 64
                    · have hne : v ≠ val := by omega
                      simp [hb1, beq_false_of_ne hne]
                    · by_cases hb2 : (val - m).toNat < 128
                      · have hne : v ≠ val := by omega
                        simp [hb1, hb2, beq_false_of_ne hne]
                      · simp only [hb1, hb2, hval_lt, ↓reduceIte,
                          aieMaskTest_or_u64bit w2 (show (v - m).toNat - 128 < 64 by omega)
                            (show (val - m).toNat - 128 < 64 by omega)]
                        by_cases he : v = val
                        · subst he; simp
                        · have hne : (v - m).toNat - 128 ≠ (val - m).toNat - 128 := by omega
                          simp [hne, beq_false_of_ne he]
            | bool _ => exact ih (n - (i + 1)) (by omega) (i + 1) w0 w1 w2 val rfl hm hlt hbound'
            | setOfInt _ => exact ih (n - (i + 1)) (by omega) (i + 1) w0 w1 w2 val rfl hm hlt hbound'
            | array _ => exact ih (n - (i + 1)) (by omega) (i + 1) w0 w1 w2 val rfl hm hlt hbound'
      · simp only [hi, ↓reduceDIte]
        have hz : n - i = 0 := by omega
        simp [hz]

/-- `aieHullBase` with the table array hoisted. -/
def aieHullBaseA (xa : Array Value) (di : DomC) :
    Option (Int × Int × Int × Int × List Int) :=
  di.lo?.bind fun lo =>
    di.hi?.bind fun hi =>
      if hi - lo + 1 ≤ 0 || 256 < hi - lo + 1 then none
      else
        let es := aieEntriesA xa lo hi
        es.min?.bind fun m =>
          es.max?.map fun M => (lo, hi, m, M, es)

theorem aieHullBaseA_eq (xs : List Int) (di : DomC) :
    aieHullBaseA (xs.map Value.int).toArray di = aieHullBase di xs := by
  unfold aieHullBaseA aieHullBase
  simp only [aieEntriesA_eq]

/-- `aieHullPrunes` with the table array, its length and its image span
hoisted out of the wake. -/
def aieHullPrunesA (xa : Array Value) (len : Nat) (span : Int) (di dk : DomC)
    (i k : Nat) : List (Literal × Clause) :=
  match dk.fixedValue with
  | some _ => []
  | none =>
      match aieHullBaseA xa di with
      | none => []
      | some (lo, hi, m, M, es) =>
          let vps := aieHullValuePrunes lo hi m M es dk i k
          let bps := aieHullBoundsPrunesA len span di lo hi m M dk i k
          safePrunes dk
            (if len ≤ 16 ∧ 0 < vps.length then vps else bps ++ vps)

theorem aieHullPrunesA_eq (xs : List Int) (di dk : DomC) (i k : Nat) :
    aieHullPrunesA (xs.map Value.int).toArray xs.length (aieTableSpan xs) di dk i k =
      aieHullPrunes di dk xs i k := by
  unfold aieHullPrunesA aieHullPrunes
  simp only [aieHullBaseA_eq, aieHullBoundsPrunesA_eq]

/-- Zero-list `aieHullPrunes` with hoisted `(xa, len, span)` and precomputed
index/result bounds `(dilo, dihi)` / `(dklo, dkhi)`. -/
def aieHullPrunesDirect (xa : Array Value) (len : Nat) (span : Int)
    (di dk : DomC) (dilo dihi dklo dkhi : Int) (i k : Nat) :
    List (Literal × Clause) :=
  match dk.fixedValue with
  | some _ => []
  | none =>
      if dihi - dilo + 1 ≤ 0 || 256 < dihi - dilo + 1 then []
      else
        let n := (dihi - dilo + 1).toNat
        let sum := aieImageSummaryGo xa dilo n 0 0 0 0
        let cnt := sum.1
        if cnt == 0 then []
        else
          let m := sum.2.1
          let M := sum.2.2
          let vps :=
            if 64 < cnt || 192 < dk.size || 192 < M - m + 1 then []
            else
              let mask := aieImageMaskGo xa dilo n 0 m 0 0 0
              let w0 := mask.1; let w1 := mask.2.1; let w2 := mask.2.2
              safePrunes dk (domCandidatesFilterMapWith dk dklo dkhi fun w =>
                if w < m || M < w then none
                else if aieMaskTest w0 w1 w2 (w - m).toNat then none
                else if dk.evalLit (posNe k w) = none then
                  some (posNe k w, [posNe k w, posLe i (dilo - 1), negLe i dihi])
                else none)
          let bps := aieHullBoundsPrunesA len span di dilo dihi m M dk i k
          safePrunes dk
            (if len ≤ 16 ∧ 0 < vps.length then vps else bps ++ vps)

theorem aieHullPrunesDirect_eq (xs : List Int) (di dk : DomC) (dilo dihi dklo dkhi : Int)
    (hdilo : di.lo? = some dilo) (hdihi : di.hi? = some dihi)
    (hdklo : dk.lo? = some dklo) (hdkhi : dk.hi? = some dkhi)
    (i k : Nat) :
    aieHullPrunesDirect (xs.map Value.int).toArray xs.length (aieTableSpan xs)
        di dk dilo dihi dklo dkhi i k =
      aieHullPrunesA (xs.map Value.int).toArray xs.length (aieTableSpan xs) di dk i k := by
  unfold aieHullPrunesDirect aieHullPrunesA aieHullBaseA
  cases hfk : dk.fixedValue with
  | some _ => rfl
  | none =>
      simp only [hdilo, hdihi, Option.bind_some]
      by_cases hwid : (decide (dihi - dilo + 1 ≤ 0) || decide (256 < dihi - dilo + 1)) = true
      · simp [hwid]
      · simp only [hwid, Bool.false_eq_true, ↓reduceIte]
        have hr : List.range (dihi - dilo + 1).toNat =
            List.range' 0 ((dihi - dilo + 1).toNat - 0) := by
          rw [Nat.sub_zero, List.range_eq_range']
        have hspec := aieImageSummaryGo_spec (xs.map Value.int).toArray dilo
          (dihi - dilo + 1).toNat (dihi - dilo + 1).toNat 0 0 0 0 (by omega) (fun h => by omega)
        dsimp only at hspec
        have hes_eq : ((List.range' 0 ((dihi - dilo + 1).toNat - 0)).filterMap fun t =>
            match valuesGet1A (xs.map Value.int).toArray (dilo + Int.ofNat t) with
            | some (.int v) => some v
            | _ => none) = aieEntriesA (xs.map Value.int).toArray dilo dihi := by
          unfold aieEntriesA; rw [← hr]
        rw [hes_eq] at hspec
        by_cases hc0 : ((aieImageSummaryGo (xs.map Value.int).toArray dilo (dihi - dilo + 1).toNat 0 0 0 0).1 == 0) = true
        · simp only [hc0, ↓reduceIte]
          have hnil := (hspec.2.1 (beq_iff_eq.mp hc0)).2
          simp [hnil]
        · simp only [hc0, Bool.false_eq_true, ↓reduceIte]
          have hgt : (aieImageSummaryGo (xs.map Value.int).toArray dilo (dihi - dilo + 1).toNat 0 0 0 0).1 > 0 := by
            have hne := mt beq_iff_eq.mpr hc0; omega
          obtain ⟨hmin, hmax⟩ := (hspec.2.2 hgt).1 rfl
          have hlen : (aieImageSummaryGo (xs.map Value.int).toArray dilo (dihi - dilo + 1).toNat 0 0 0 0).1 =
              (aieEntriesA (xs.map Value.int).toArray dilo dihi).length := by
            have := hspec.1; omega
          simp only [hmin, hmax, Option.bind_some, Option.map_some, hlen]
          congr 1
          have hvps :
              (if 64 < (aieEntriesA (xs.map Value.int).toArray dilo dihi).length || 192 < dk.size ||
                  192 < (aieImageSummaryGo (xs.map Value.int).toArray dilo (dihi - dilo + 1).toNat 0 0 0 0).2.2 -
                    (aieImageSummaryGo (xs.map Value.int).toArray dilo (dihi - dilo + 1).toNat 0 0 0 0).2.1 + 1 then []
                else
                  let mask := aieImageMaskGo (xs.map Value.int).toArray dilo (dihi - dilo + 1).toNat 0
                    (aieImageSummaryGo (xs.map Value.int).toArray dilo (dihi - dilo + 1).toNat 0 0 0 0).2.1 0 0 0
                  safePrunes dk (domCandidatesFilterMapWith dk dklo dkhi fun w =>
                    if w < (aieImageSummaryGo (xs.map Value.int).toArray dilo (dihi - dilo + 1).toNat 0 0 0 0).2.1 ||
                        (aieImageSummaryGo (xs.map Value.int).toArray dilo (dihi - dilo + 1).toNat 0 0 0 0).2.2 < w then none
                    else if aieMaskTest mask.1 mask.2.1 mask.2.2
                        (w - (aieImageSummaryGo (xs.map Value.int).toArray dilo (dihi - dilo + 1).toNat 0 0 0 0).2.1).toNat then none
                    else if dk.evalLit (posNe k w) = none then
                      some (posNe k w, [posNe k w, posLe i (dilo - 1), negLe i dihi])
                    else none)) =
              aieHullValuePrunes dilo dihi
                (aieImageSummaryGo (xs.map Value.int).toArray dilo (dihi - dilo + 1).toNat 0 0 0 0).2.1
                (aieImageSummaryGo (xs.map Value.int).toArray dilo (dihi - dilo + 1).toNat 0 0 0 0).2.2
                (aieEntriesA (xs.map Value.int).toArray dilo dihi) dk i k := by
            unfold aieHullValuePrunes aieHullValueCandidates
            by_cases hguard : (decide (64 < (aieEntriesA (xs.map Value.int).toArray dilo dihi).length) ||
                decide (192 < dk.size) ||
                decide (192 < (aieImageSummaryGo (xs.map Value.int).toArray dilo (dihi - dilo + 1).toNat 0 0 0 0).2.2 -
                  (aieImageSummaryGo (xs.map Value.int).toArray dilo (dihi - dilo + 1).toNat 0 0 0 0).2.1 + 1)) = true
            · simp [hguard]
            · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
              have hspan192 : (aieImageSummaryGo (xs.map Value.int).toArray dilo (dihi - dilo + 1).toNat 0 0 0 0).2.2 -
                  (aieImageSummaryGo (xs.map Value.int).toArray dilo (dihi - dilo + 1).toNat 0 0 0 0).2.1 + 1 ≤ 192 := by
                simp only [Bool.or_eq_true, decide_eq_true_eq] at hguard; omega
              rw [domCandidatesFilterMapWith_eq hdklo hdkhi]
              congr 1; congr 1
              funext w
              by_cases hw : (decide (w < (aieImageSummaryGo (xs.map Value.int).toArray dilo (dihi - dilo + 1).toNat 0 0 0 0).2.1) ||
                  decide ((aieImageSummaryGo (xs.map Value.int).toArray dilo (dihi - dilo + 1).toNat 0 0 0 0).2.2 < w)) = true
              · simp [hw]
              · simp only [hw, Bool.false_eq_true, ↓reduceIte]
                have hwm : (aieImageSummaryGo (xs.map Value.int).toArray dilo (dihi - dilo + 1).toNat 0 0 0 0).2.1 ≤ w ∧
                    w ≤ (aieImageSummaryGo (xs.map Value.int).toArray dilo (dihi - dilo + 1).toNat 0 0 0 0).2.2 := by
                  simp only [Bool.or_eq_true, decide_eq_true_eq] at hw; omega
                have hmask := aieImageMaskGo_test (xs.map Value.int).toArray dilo (dihi - dilo + 1).toNat
                  (aieImageSummaryGo (xs.map Value.int).toArray dilo (dihi - dilo + 1).toNat 0 0 0 0).2.1
                  (dihi - dilo + 1).toNat 0 0 0 0 w (by omega) hwm.1 (by omega) (fun t _ ht v hv => by
                    have hmem : v ∈ aieEntriesA (xs.map Value.int).toArray dilo dihi := by
                      unfold aieEntriesA
                      rw [List.mem_filterMap]
                      exact ⟨t, List.mem_range.mpr ht, by
                        change (match valuesGet1A (xs.map Value.int).toArray (dilo + Int.ofNat t) with
                          | some (.int v) => some v | _ => none) = some v
                        rw [hv]⟩
                    have h1 := aieEntries_min_le hmin hmem
                    have h2 := aieEntries_le_max hmax hmem
                    omega)
                dsimp only at hmask
                rw [hes_eq] at hmask
                have hz0 : aieMaskTest 0 0 0 (w - (aieImageSummaryGo (xs.map Value.int).toArray dilo (dihi - dilo + 1).toNat 0 0 0 0).2.1).toNat = false := by
                  unfold aieMaskTest
                  split
                  · simp
                  · split
                    · simp
                    · split <;> simp
                rw [hz0, Bool.false_or] at hmask
                rw [hmask]
          rw [hvps]

/-- The base computation exposes the hull endpoints, image bounds, and
entry list it used. -/
theorem aieHullBase_spec {di : DomC} {xs : List Int}
    {lo hi m M : Int} {es : List Int}
    (h : aieHullBase di xs = some (lo, hi, m, M, es)) :
    di.lo? = some lo ∧ di.hi? = some hi ∧ es = aieEntries xs lo hi ∧
      es.min? = some m ∧ es.max? = some M := by
  unfold aieHullBase at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨lo', hlo, h⟩ := h
  obtain ⟨hi', hhi, h⟩ := h
  split at h
  · simp at h
  · rename_i hwidth
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨m', hmin, h⟩ := h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨M', hmax, hpair⟩ := h
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hpair
    exact ⟨hlo, hhi, rfl, hmin, hmax⟩

/-- Membership decomposition of the hull batch. -/
theorem aieHullPrunes_mem {di dk : DomC} {xs : List Int} {i k : Nat}
    {l : Literal} {reason : Clause}
    (h : (l, reason) ∈ aieHullPrunes di dk xs i k) :
    ∃ lo hi m M es, aieHullBase di xs = some (lo, hi, m, M, es) ∧
      ((l, reason) ∈ aieHullBoundsPrunes di xs lo hi m M dk i k ∨
       (l, reason) ∈ aieHullValuePrunes lo hi m M es dk i k) := by
  unfold aieHullPrunes at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i lo hi m M es hbase
      have h' := mem_safePrunes (d := dk)
        (ps := (let vps := aieHullValuePrunes lo hi m M es dk i k
                let bps := aieHullBoundsPrunes di xs lo hi m M dk i k
                if xs.length ≤ 16 ∧ 0 < vps.length then vps
                else bps ++ vps)) h
      dsimp only at h'
      split at h'
      · exact ⟨lo, hi, m, M, es, hbase, Or.inr h'⟩
      · rw [List.mem_append] at h'
        exact ⟨lo, hi, m, M, es, hbase, h'⟩

/-- Membership decomposition of the hull bounds batch, including the
unassigned-pivot side conditions. -/
theorem aieHullBoundsPrunes_mem {di : DomC} {xs : List Int} {lo hi m M : Int}
    {dk : DomC} {i k : Nat} {l : Literal} {reason : Clause}
    (h : (l, reason) ∈ aieHullBoundsPrunes di xs lo hi m M dk i k) :
    (l = negLe k (m - 1) ∧ dk.evalLit (negLe k (m - 1)) = none ∧
        reason = [negLe k (m - 1), posLe i (lo - 1), negLe i hi]) ∨
      (l = posLe k M ∧ dk.evalLit (posLe k M) = none ∧
        reason = [posLe k M, posLe i (lo - 1), negLe i hi]) := by
  unfold aieHullBoundsPrunes at h
  split at h
  · simp at h
  · rcases List.mem_append.mp h with h | h
    · split at h
      · rename_i heval
        have hp := List.mem_singleton.mp h
        injection hp with hl hr
        exact Or.inl ⟨hl, heval, hr⟩
      · simp at h
    · split at h
      · rename_i heval
        have hp := List.mem_singleton.mp h
        injection hp with hl hr
        exact Or.inr ⟨hl, heval, hr⟩
      · simp at h

/-- Membership decomposition of one value candidate. -/
theorem aieHullValueCandidates_mem {lo hi m M : Int} {es : List Int}
    {dk : DomC} {i k : Nat} {l : Literal} {reason : Clause}
    (h : (l, reason) ∈ aieHullValueCandidates lo hi m M es dk i k) :
    ∃ w : Int, w ∈ intCandidates dk ∧ ¬ w < m ∧ ¬ M < w ∧
      es.contains w = false ∧ dk.evalLit (posNe k w) = none ∧
      l = posNe k w ∧
      reason = [posNe k w, posLe i (lo - 1), negLe i hi] := by
  unfold aieHullValueCandidates at h
  rw [List.mem_filterMap] at h
  obtain ⟨w, hw, hf⟩ := h
  split at hf
  · simp at hf
  · rename_i hnotout
    split at hf
    · simp at hf
    · rename_i hnotcontains
      split at hf
      · rename_i heval
        have hp := Option.some.inj hf
        injection hp with hl hr
        have hnot : ¬ (w < m ∨ M < w) := by simpa using hnotout
        exact ⟨w, hw, fun hwm => hnot (Or.inl hwm),
          fun hMw => hnot (Or.inr hMw), by simpa using hnotcontains,
          heval, hl.symm, hr.symm⟩
      · simp at hf

/-- Membership decomposition of the guarded value batch. -/
theorem aieHullValuePrunes_mem {lo hi m M : Int} {es : List Int}
    {dk : DomC} {i k : Nat} {l : Literal} {reason : Clause}
    (h : (l, reason) ∈ aieHullValuePrunes lo hi m M es dk i k) :
    ∃ w : Int, w ∈ intCandidates dk ∧ ¬ w < m ∧ ¬ M < w ∧
      es.contains w = false ∧ dk.evalLit (posNe k w) = none ∧
      l = posNe k w ∧
      reason = [posNe k w, posLe i (lo - 1), negLe i hi] := by
  unfold aieHullValuePrunes at h
  split at h
  · simp at h
  · exact aieHullValueCandidates_mem (mem_safePrunes (d := dk)
      (ps := aieHullValueCandidates lo hi m M es dk i k) h)

/-- The pure prune list of the constant-table propagator. -/
def aiePrunePairs (di dk : DomC) (xs : List Int) (i k : Nat) :
    List (Literal × Clause) :=
  match di.fixedValue with
  | some (.int idx) =>
      match valuesGet1 (xs.map Value.int) idx with
      | some (.int v) =>
          if dk.memIntView v then aieFixedPrunes dk i k idx v else []
      | _ => []
  | some _ => []
  | none => aieBadIndexPrunes di dk xs i k ++ aieHullPrunes di dk xs i k

/-! ### Wipeout conflicts for the constant-table element

When every in-range index value still present in the index domain has a
defined table entry outside the result domain, the element row is
unsatisfiable on the current view.  The conflict clause is the
disjunction of `k = T[j]` for the present index values `j` and `i = j`
for the removed in-range values: the element row satisfies it for every
accepted assignment, and every literal is false on the view. -/

/-- The length bound of the wipeout scan.  Longer tables keep the no-op
path: their conflict clauses are expensive to learn and are the ones
observed to trigger late, non-asserting conflicts. -/
def aieWipeoutMaxLen : Nat := 64

/-- The guard of a genuine wipeout: every in-range index value still in
the index domain has a defined table entry outside the result domain.
Values outside `[1, length]` cannot satisfy the element and need no
literal. -/
def aieWipeoutOK (di dk : DomC) (xs : List Int) : Bool :=
  decide (xs.length ≤ aieWipeoutMaxLen) &&
    (List.range xs.length).all fun t =>
      let j : Int := Int.ofNat t + 1
      if di.memIntView j then
        match valuesGet1 (xs.map Value.int) j with
        | some (.int w) => !dk.memIntView w
        | _ => false
      else true

/-- The wipeout conflict clause: for a present index value the result
must equal its table entry; for a removed index value the index itself
is excluded. -/
def aieWipeoutClause (di dk : DomC) (xs : List Int) (i k : Nat) :
    List Literal :=
  (List.range xs.length).map fun t =>
    let j : Int := Int.ofNat t + 1
    if di.memIntView j then
      match valuesGet1 (xs.map Value.int) j with
      | some (.int w) => negNe k w
      | _ => negNe i j
    else negNe i j

/-- A wipeout conflict when the guard holds; an empty clause is never
emitted, so `.fix` is the conservative fallback. -/
def aieWipeout (di dk : DomC) (xs : List Int) (i k : Nat) :
    Option (List Literal) :=
  if aieWipeoutOK di dk xs then
    let ls := aieWipeoutClause di dk xs i k
    if ls.isEmpty then none else some ls
  else none

/-- Bounds of a successful `valuesGet1` read: FlatZinc tables are
1-based, so the index lies in `[1, length]`. -/
theorem valuesGet1_some_bounds {xs : List Value} {i : Int} {v : Value}
    (h : valuesGet1 xs i = some v) :
    1 ≤ i ∧ i ≤ (xs.length : Int) := by
  unfold valuesGet1 at h
  split at h
  · rename_i hpos
    have hsome : xs[i.toNat - 1]? = some v := h
    have hlt : i.toNat - 1 < xs.length :=
      (List.getElem?_eq_some_iff.mp hsome).1
    have hitoNat : (i.toNat : Int) = i := Int.toNat_of_nonneg (by omega)
    omega
  · cases h

/-- Every in-range index value still present in `di` has a defined
entry that is absent from `dk`, when the wipeout guard holds. -/
theorem aieWipeoutOK_spec {di dk : DomC} {xs : List Int}
    (h : aieWipeoutOK di dk xs = true) :
    xs.length ≤ aieWipeoutMaxLen ∧
      ∀ j : Int, 1 ≤ j → j ≤ (xs.length : Int) →
        di.memIntView j = true →
        ∃ w : Int, valuesGet1 (xs.map Value.int) j = some (.int w) ∧
          dk.memIntView w = false := by
  unfold aieWipeoutOK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  refine ⟨of_decide_eq_true hlen, ?_⟩
  intro j hj1 hjn hmem
  have htoNat : (j.toNat : Int) = j := Int.toNat_of_nonneg (by omega)
  have ht : j.toNat - 1 < xs.length := by omega
  have hj_eq : Int.ofNat (j.toNat - 1) + 1 = j := by
    change ((j.toNat - 1 : Nat) : Int) + 1 = j
    have hm : 1 ≤ j.toNat := by omega
    rw [Int.ofNat_sub hm]
    omega
  have htj := List.all_eq_true.mp hall (j.toNat - 1)
    (List.mem_range.mpr ht)
  dsimp only at htj
  rw [hj_eq, if_pos hmem] at htj
  split at htj
  · rename_i w hent
    exact ⟨w, hent, by simpa using htj⟩
  · simp at htj

/-- A wipeout option exposes its guard and its clause. -/
theorem aieWipeout_spec {di dk : DomC} {xs : List Int} {i k : Nat}
    {ls : List Literal} (h : aieWipeout di dk xs i k = some ls) :
    aieWipeoutOK di dk xs = true ∧
      ls = aieWipeoutClause di dk xs i k := by
  unfold aieWipeout at h
  by_cases hOK : aieWipeoutOK di dk xs = true
  · rw [if_pos hOK] at h
    by_cases hemp : (aieWipeoutClause di dk xs i k).isEmpty = true
    · rw [if_pos hemp] at h
      simp at h
    · rw [if_neg hemp] at h
      refine ⟨hOK, ?_⟩
      injection h with hls
      exact hls.symm
  · rw [if_neg hOK] at h
    simp at h

/-- A present index value contributes its result equality to the
wipeout clause. -/
theorem aieWipeoutClause_mem_of_mem {di dk : DomC} {xs : List Int}
    {i k : Nat} {j w : Int} (hj1 : 1 ≤ j) (hjn : j ≤ (xs.length : Int))
    (hmem : di.memIntView j = true)
    (hent : valuesGet1 (xs.map Value.int) j = some (.int w)) :
    negNe k w ∈ aieWipeoutClause di dk xs i k := by
  unfold aieWipeoutClause
  rw [List.mem_map]
  refine ⟨j.toNat - 1, List.mem_range.mpr (by
    have htoNat : (j.toNat : Int) = j := Int.toNat_of_nonneg (by omega)
    omega), ?_⟩
  have hj_eq : Int.ofNat (j.toNat - 1) + 1 = j := by
    change ((j.toNat - 1 : Nat) : Int) + 1 = j
    have hm : 1 ≤ j.toNat := by omega
    rw [Int.ofNat_sub hm]
    have htoNat : (j.toNat : Int) = j := Int.toNat_of_nonneg (by omega)
    omega
  simp only [hj_eq, hmem, hent, if_pos]

/-- A removed index value contributes its own exclusion to the wipeout
clause. -/
theorem aieWipeoutClause_mem_of_not_mem {di dk : DomC} {xs : List Int}
    {i k : Nat} {j : Int} (hj1 : 1 ≤ j) (hjn : j ≤ (xs.length : Int))
    (hmem : di.memIntView j = false) :
    negNe i j ∈ aieWipeoutClause di dk xs i k := by
  unfold aieWipeoutClause
  rw [List.mem_map]
  refine ⟨j.toNat - 1, List.mem_range.mpr (by
    have htoNat : (j.toNat : Int) = j := Int.toNat_of_nonneg (by omega)
    omega), ?_⟩
  have hj_eq : Int.ofNat (j.toNat - 1) + 1 = j := by
    change ((j.toNat - 1 : Nat) : Int) + 1 = j
    have hm : 1 ≤ j.toNat := by omega
    rw [Int.ofNat_sub hm]
    have htoNat : (j.toNat : Int) = j := Int.toNat_of_nonneg (by omega)
    omega
  simp only [hj_eq, hmem]
  simp

/-- The pure decision function. -/
def aieOut (di dk : DomC) (xs : List Int) (i k : Nat) : AieOut :=
  match intPairBounds di dk with
  | none => .fix
  | some _ =>
      match di.fixedValue with
      | some (.int idx) =>
          match valuesGet1 (xs.map Value.int) idx with
          | none => .conflict [posNe i idx]
          | some (.int v) =>
              if dk.memIntView v then
                let ps := aieFixedPrunes dk i k idx v
                if ps.isEmpty then .fix else .prune ps
              else .conflict [posNe i idx, negNe k v]
          | some _ => .fix
      | some _ => .fix
      | none =>
          if aieHasGood di dk xs then
            let ps := aieBadIndexPrunes di dk xs i k ++
              aieHullPrunes di dk xs i k
            if ps.isEmpty then .fix else .prune ps
          else
            match aieWipeout di dk xs i k with
            | some ls => .conflict ls
            | none => .fix

/-! ### Array-indexed runtime twins for the constant-table scan

`valuesGet1` walks the table from the front, so calling it once per
candidate index makes `aieOut` quadratic in the table width.  The twins
below hoist `xs.map Value.int` to an `Array` once per propagator run and
then use O(1) `Array` lookups.  They are installed only in compiled code
by `@[csimp]`; every proof keeps using the list-based definitions. -/

/-- `aieHasGood` with the hoisted table array. -/
def aieHasGoodA (xa : Array Value) (di dk : DomC) : Bool :=
  (intCandidates di).any fun v =>
    match valuesGet1A xa v with
    | some (.int w) => dk.memIntView w
    | _ => false

theorem aieHasGoodA_eq (xs : List Int) (di dk : DomC) :
    aieHasGoodA (xs.map Value.int).toArray di dk = aieHasGood di dk xs := by
  unfold aieHasGoodA aieHasGood
  congr 1
  funext v
  rw [valuesGet1A_toArray]

/-- `aieBadIndexPrunes` with the hoisted table array. -/
def aieBadIndexPrunesA (xa : Array Value) (di dk : DomC) (i k : Nat) :
    List (Literal × Clause) :=
  (intCandidates di).filterMap fun v =>
    match valuesGet1A xa v with
    | none =>
        if 1 < di.size then some (posNe i v, [posNe i v]) else none
    | some (.int w) =>
        if dk.memIntView w then none
        else if 1 < di.size then some (posNe i v, [posNe i v, negNe k w])
        else none
    | some _ => none

theorem aieBadIndexPrunesA_eq (xs : List Int) (di dk : DomC) (i k : Nat) :
    aieBadIndexPrunesA (xs.map Value.int).toArray di dk i k =
      aieBadIndexPrunes di dk xs i k := by
  unfold aieBadIndexPrunesA aieBadIndexPrunes
  congr 1
  funext v
  rw [valuesGet1A_toArray]

/-- `aieWipeoutOK` with the hoisted table array. -/
def aieWipeoutOKA (xa : Array Value) (xs : List Int) (di dk : DomC) : Bool :=
  decide (xs.length ≤ aieWipeoutMaxLen) &&
    (List.range xs.length).all fun t =>
      let j : Int := Int.ofNat t + 1
      if di.memIntView j then
        match valuesGet1A xa j with
        | some (.int w) => !dk.memIntView w
        | _ => false
      else true

theorem aieWipeoutOKA_eq (xs : List Int) (di dk : DomC) :
    aieWipeoutOKA (xs.map Value.int).toArray xs di dk =
      aieWipeoutOK di dk xs := by
  unfold aieWipeoutOKA aieWipeoutOK
  simp only [valuesGet1A_toArray]

/-- `aieWipeoutClause` with the hoisted table array. -/
def aieWipeoutClauseA (xa : Array Value) (xs : List Int) (di dk : DomC)
    (i k : Nat) : List Literal :=
  (List.range xs.length).map fun t =>
    let j : Int := Int.ofNat t + 1
    if di.memIntView j then
      match valuesGet1A xa j with
      | some (.int w) => negNe k w
      | _ => negNe i j
    else negNe i j

theorem aieWipeoutClauseA_eq (xs : List Int) (di dk : DomC) (i k : Nat) :
    aieWipeoutClauseA (xs.map Value.int).toArray xs di dk i k =
      aieWipeoutClause di dk xs i k := by
  unfold aieWipeoutClauseA aieWipeoutClause
  simp only [valuesGet1A_toArray]

/-- `aieWipeout` with the hoisted table array. -/
def aieWipeoutA (xa : Array Value) (xs : List Int) (di dk : DomC)
    (i k : Nat) : Option (List Literal) :=
  if aieWipeoutOKA xa xs di dk then
    let ls := aieWipeoutClauseA xa xs di dk i k
    if ls.isEmpty then none else some ls
  else none

theorem aieWipeoutA_eq (xs : List Int) (di dk : DomC) (i k : Nat) :
    aieWipeoutA (xs.map Value.int).toArray xs di dk i k =
      aieWipeout di dk xs i k := by
  unfold aieWipeoutA aieWipeout
  simp only [aieWipeoutOKA_eq, aieWipeoutClauseA_eq]

/-- `aieOut` with the hoisted table array and zero-list direct scans. -/
def aieOutA (xa : Array Value) (len : Nat) (span : Int) (xs : List Int)
    (di dk : DomC) (i k : Nat) : AieOut :=
  match di.boundsFast, dk.boundsFast with
  | some (dilo, dihi), some (dklo, dkhi) =>
      match di.fixedValue with
      | some (.int idx) =>
          match valuesGet1A xa idx with
          | none => .conflict [posNe i idx]
          | some (.int v) =>
              if dk.memIntViewFast v then
                let ps := aieFixedPrunes dk i k idx v
                if ps.isEmpty then .fix else .prune ps
              else .conflict [posNe i idx, negNe k v]
          | some _ => .fix
      | some _ => .fix
      | none =>
          if domCandidatesAnyWith di dilo dihi (fun v =>
              match valuesGet1A xa v with
              | some (.int w) => dk.memIntViewFast w
              | _ => false) then
            let bad :=
              if 1 < di.size then
                domCandidatesFilterMapWith di dilo dihi fun v =>
                  match valuesGet1A xa v with
                  | none => some (posNe i v, [posNe i v])
                  | some (.int w) =>
                      if dk.memIntViewFast w then none
                      else some (posNe i v, [posNe i v, negNe k w])
                  | some _ => none
              else []
            let hull := aieHullPrunesDirect xa len span di dk dilo dihi dklo dkhi i k
            let ps := if bad.isEmpty then hull else if hull.isEmpty then bad else bad ++ hull
            if ps.isEmpty then .fix else .prune ps
          else
            match aieWipeoutA xa xs di dk i k with
            | some ls => .conflict ls
            | none => .fix
  | _, _ => .fix

theorem aieOutA_eq (xs : List Int) (di dk : DomC) (i k : Nat) :
    aieOutA (xs.map Value.int).toArray xs.length (aieTableSpan xs) xs di dk i k =
      aieOut di dk xs i k := by
  unfold aieOutA aieOut intPairBounds
  rw [DomC.boundsFast_eq di, DomC.boundsFast_eq dk]
  cases hdilo : di.lo? with
  | none => rfl
  | some dilo =>
      cases hdihi : di.hi? with
      | none => rfl
      | some dihi =>
          cases hdklo : dk.lo? with
          | none => rfl
          | some dklo =>
              cases hdkhi : dk.hi? with
              | none => rfl
              | some dkhi =>
                  dsimp only
                  cases hfi : di.fixedValue with
                  | some val =>
                      cases val with
                      | int idx =>
                          simp only [valuesGet1A_toArray]
                          cases valuesGet1 (xs.map Value.int) idx with
                          | none => rfl
                          | some v' =>
                              cases v' with
                              | int v => dsimp only; rw [← DomC.memIntViewFast_eq]
                              | _ => rfl
                      | _ => rfl
                  | none =>
                      have hgood :
                          domCandidatesAnyWith di dilo dihi (fun v =>
                            match valuesGet1A (xs.map Value.int).toArray v with
                            | some (.int w) => dk.memIntViewFast w
                            | _ => false) = aieHasGood di dk xs := by
                        rw [domCandidatesAnyWith_eq hdilo hdihi, ← aieHasGoodA_eq xs di dk]
                        unfold aieHasGoodA
                        congr 1; funext v
                        cases valuesGet1A (xs.map Value.int).toArray v with
                        | none => rfl
                        | some val =>
                            cases val with
                            | int w => exact (DomC.memIntViewFast_eq dk w).symm
                            | _ => rfl
                      rw [hgood]
                      by_cases hg : aieHasGood di dk xs = true
                      · simp only [hg, ↓reduceIte]
                        have hbad :
                            (if 1 < di.size then
                              domCandidatesFilterMapWith di dilo dihi fun v =>
                                match valuesGet1A (xs.map Value.int).toArray v with
                                | none => some (posNe i v, [posNe i v])
                                | some (.int w) =>
                                    if dk.memIntViewFast w then none
                                    else some (posNe i v, [posNe i v, negNe k w])
                                | some _ => none
                            else []) = aieBadIndexPrunes di dk xs i k := by
                          rw [← aieBadIndexPrunesA_eq xs di dk i k]
                          unfold aieBadIndexPrunesA
                          by_cases hsz : 1 < di.size
                          · simp only [hsz, ↓reduceIte]
                            rw [domCandidatesFilterMapWith_eq hdilo hdihi]
                            congr 1; funext v
                            cases valuesGet1A (xs.map Value.int).toArray v with
                            | none => rfl
                            | some val =>
                                cases val with
                                | int w => simp [← DomC.memIntViewFast_eq]
                                | _ => rfl
                          · simp only [hsz, ↓reduceIte]
                            symm
                            exact List.filterMap_eq_nil_iff.mpr fun v _ => by
                              cases valuesGet1A (xs.map Value.int).toArray v with
                              | none => rfl
                              | some val =>
                                  cases val with
                                  | int w => by_cases hm : dk.memIntView w = true <;> simp [hm]
                                  | _ => rfl
                        have hhull :
                            aieHullPrunesDirect (xs.map Value.int).toArray xs.length (aieTableSpan xs)
                              di dk dilo dihi dklo dkhi i k = aieHullPrunes di dk xs i k := by
                          rw [aieHullPrunesDirect_eq xs di dk dilo dihi dklo dkhi hdilo hdihi hdklo hdkhi,
                              aieHullPrunesA_eq]
                        rw [hbad, hhull]
                        have hcat : (if (aieBadIndexPrunes di dk xs i k).isEmpty then aieHullPrunes di dk xs i k
                            else if (aieHullPrunes di dk xs i k).isEmpty then aieBadIndexPrunes di dk xs i k
                            else aieBadIndexPrunes di dk xs i k ++ aieHullPrunes di dk xs i k) =
                            aieBadIndexPrunes di dk xs i k ++ aieHullPrunes di dk xs i k := by
                          cases aieBadIndexPrunes di dk xs i k <;> cases aieHullPrunes di dk xs i k <;> simp
                        rw [hcat]
                      · simp only [hg, Bool.false_eq_true, ↓reduceIte, aieWipeoutA_eq]

/-- Runtime twin of `aieOut` used by compiled code only. -/
def aieOutFast (di dk : DomC) (xs : List Int) (i k : Nat) : AieOut :=
  aieOutA (xs.map Value.int).toArray xs.length (aieTableSpan xs) xs di dk i k

@[csimp] theorem aieOut_eq_fast : @aieOut = @aieOutFast := by
  funext di dk xs i k
  exact (aieOutA_eq xs di dk i k).symm

/-! ### Entailment of the stage-1 clauses -/

/-- A satisfied constant-table constraint reads an integer index, an
integer result, and a defined table entry. -/
theorem aie_satisfied_views {b : Assignment} {xs : List Int} {i k : Nat}
    (h : (DomConstraint.arrayIntElementSlot xs i k).SatisfiedBy b) :
    ∃ idx e : Int, b[i]? = some (.int idx) ∧ b[k]? = some (.int e) ∧
      valuesGet1 (xs.map Value.int) idx = some (.int e) :=
  arrayIntElement_views h

/-- The wipeout clause is entailed by the element row alone.  An
accepted assignment reads an index in `[1, length]`; if that index is
still present in `di` the clause contains its result equality, and if
it was removed the clause contains its index exclusion. -/
theorem aie_entailed_wipeout (p : CompiledProblem DomConstraint)
    (xs : List Int) (i k : Nat)
    (hmem : DomConstraint.arrayIntElementSlot xs i k ∈ p.constraints)
    {di dk : DomC}
    (hOK : aieWipeoutOK di dk xs = true) :
    Entailed p (aieWipeoutClause di dk xs i k) := by
  intro b _ hacc
  have hs : (DomConstraint.arrayIntElementSlot xs i k).SatisfiedBy b :=
    (DomConstraint.satisfiedB_iff _ _).mp (accepts_satisfiedB hacc hmem)
  obtain ⟨idx, e, hi, hk, hent⟩ := aie_satisfied_views hs
  obtain ⟨hidx1, hidxn⟩ := valuesGet1_some_bounds hent
  have hidxn' : idx ≤ (xs.length : Int) := by simpa using hidxn
  by_cases hmemd : di.memIntView idx = true
  · obtain ⟨w, hw, -⟩ :=
      (aieWipeoutOK_spec hOK).2 idx hidx1 hidxn' hmemd
    have hwe : w = e := by
      have hsome : some (Value.int w) = some (Value.int e) := by
        rw [← hw, hent]
      exact Value.int.inj (Option.some.inj hsome)
    refine ⟨negNe k w,
      aieWipeoutClause_mem_of_mem hidx1 hidxn' hmemd hw, ?_⟩
    rw [eval_negNe_iff]
    exact ⟨e, slotInt_of_int_read hk, hwe.symm⟩
  · have hnot : di.memIntView idx = false := by simpa using hmemd
    refine ⟨negNe i idx,
      aieWipeoutClause_mem_of_not_mem hidx1 hidxn' hnot, ?_⟩
    rw [eval_negNe_iff]
    exact ⟨idx, slotInt_of_int_read hi, rfl⟩

/-- The out-of-range unit clause is entailed. -/
theorem aie_entailed_out (p : CompiledProblem DomConstraint)
    (xs : List Int) (i k : Nat)
    (hmem : DomConstraint.arrayIntElementSlot xs i k ∈ p.constraints)
    {idx : Int} (hnone : valuesGet1 (xs.map Value.int) idx = none) :
    Entailed p [posNe i idx] := by
  intro b _ hacc
  have hs : (DomConstraint.arrayIntElementSlot xs i k).SatisfiedBy b :=
    (DomConstraint.satisfiedB_iff _ _).mp (accepts_satisfiedB hacc hmem)
  exact aieResOut_entailed hs hnone

/-- The no-support clause `[i ≠ idx, k ≠ w]` is entailed. -/
theorem aie_entailed_noSupp (p : CompiledProblem DomConstraint)
    (xs : List Int) (i k : Nat)
    (hmem : DomConstraint.arrayIntElementSlot xs i k ∈ p.constraints)
    {idx w : Int}
    (hent : valuesGet1 (xs.map Value.int) idx = some (.int w)) :
    Entailed p [posNe i idx, negNe k w] := by
  intro b _ hacc
  have hs : (DomConstraint.arrayIntElementSlot xs i k).SatisfiedBy b :=
    (DomConstraint.satisfiedB_iff _ _).mp (accepts_satisfiedB hacc hmem)
  exact aieResNoSupp_entailed hs hent

/-- The fixed-index upper-bound clause `[k ≤ v, i ≠ idx]` is entailed. -/
theorem aie_entailed_posLe (p : CompiledProblem DomConstraint)
    (xs : List Int) (i k : Nat)
    (hmem : DomConstraint.arrayIntElementSlot xs i k ∈ p.constraints)
    {idx v : Int}
    (hent : valuesGet1 (xs.map Value.int) idx = some (.int v)) :
    Entailed p [posLe k v, posNe i idx] := by
  intro b _ hacc
  have hs : (DomConstraint.arrayIntElementSlot xs i k).SatisfiedBy b :=
    (DomConstraint.satisfiedB_iff _ _).mp (accepts_satisfiedB hacc hmem)
  obtain ⟨idx', e, hi, hk, hent'⟩ := arrayIntElement_views hs
  by_cases hidx : idx' = idx
  · subst hidx
    rw [hent] at hent'
    have hve : e = v := (Value.int.inj (Option.some.inj hent')).symm
    refine ⟨posLe k v, by simp, ?_⟩
    have hk' : slotInt b k = some v := by
      rw [slotInt_of_int_read hk, hve]
    exact avie_posLe_eval_true hk' (Int.le_refl v)
  · exact ⟨posNe i idx, by simp,
      aie_posNe_eval_true (slotInt_of_int_read hi) hidx⟩

/-- The fixed-index lower-bound clause `[k > v - 1, i ≠ idx]` is
entailed. -/
theorem aie_entailed_negLe (p : CompiledProblem DomConstraint)
    (xs : List Int) (i k : Nat)
    (hmem : DomConstraint.arrayIntElementSlot xs i k ∈ p.constraints)
    {idx v : Int}
    (hent : valuesGet1 (xs.map Value.int) idx = some (.int v)) :
    Entailed p [negLe k (v - 1), posNe i idx] := by
  intro b _ hacc
  have hs : (DomConstraint.arrayIntElementSlot xs i k).SatisfiedBy b :=
    (DomConstraint.satisfiedB_iff _ _).mp (accepts_satisfiedB hacc hmem)
  obtain ⟨idx', e, hi, hk, hent'⟩ := arrayIntElement_views hs
  by_cases hidx : idx' = idx
  · subst hidx
    rw [hent] at hent'
    have hve : e = v := (Value.int.inj (Option.some.inj hent')).symm
    refine ⟨negLe k (v - 1), by simp, ?_⟩
    have hk' : slotInt b k = some v := by
      rw [slotInt_of_int_read hk, hve]
    exact avie_negLe_eval_true hk' (by omega)
  · exact ⟨posNe i idx, by simp,
      aie_posNe_eval_true (slotInt_of_int_read hi) hidx⟩

/-- The hull upper-bound clause `[k ≤ M, i ≤ lo - 1, i > hi]` is
entailed: an index in the hull has a table entry at most `M`, and an
index outside the hull satisfies one of the escape literals. -/
theorem aie_entailed_hull_posLe (p : CompiledProblem DomConstraint)
    (xs : List Int) (i k : Nat)
    (hmem : DomConstraint.arrayIntElementSlot xs i k ∈ p.constraints)
    {lo hi M : Int}
    (hmax : (aieEntries xs lo hi).max? = some M) :
    Entailed p [posLe k M, posLe i (lo - 1), negLe i hi] := by
  intro b _ hacc
  have hs : (DomConstraint.arrayIntElementSlot xs i k).SatisfiedBy b :=
    (DomConstraint.satisfiedB_iff _ _).mp (accepts_satisfiedB hacc hmem)
  obtain ⟨idx, e, hi_read, hk, hent⟩ := aie_satisfied_views hs
  by_cases hlow : idx ≤ lo - 1
  · exact ⟨posLe i (lo - 1), by simp,
      avie_posLe_eval_true (slotInt_of_int_read hi_read) hlow⟩
  · by_cases hhigh : hi < idx
    · exact ⟨negLe i hi, by simp,
        avie_negLe_eval_true (slotInt_of_int_read hi_read) hhigh⟩
    · have hge : lo ≤ idx := by omega
      have hle : idx ≤ hi := by omega
      have hmemE : e ∈ aieEntries xs lo hi := mem_aieEntries hge hle hent
      have hMe : e ≤ M := aieEntries_le_max hmax hmemE
      exact ⟨posLe k M, by simp,
        avie_posLe_eval_true (slotInt_of_int_read hk) hMe⟩

/-- The hull lower-bound clause `[k > m - 1, i ≤ lo - 1, i > hi]` is
entailed. -/
theorem aie_entailed_hull_negLe (p : CompiledProblem DomConstraint)
    (xs : List Int) (i k : Nat)
    (hmem : DomConstraint.arrayIntElementSlot xs i k ∈ p.constraints)
    {lo hi m : Int}
    (hmin : (aieEntries xs lo hi).min? = some m) :
    Entailed p [negLe k (m - 1), posLe i (lo - 1), negLe i hi] := by
  intro b _ hacc
  have hs : (DomConstraint.arrayIntElementSlot xs i k).SatisfiedBy b :=
    (DomConstraint.satisfiedB_iff _ _).mp (accepts_satisfiedB hacc hmem)
  obtain ⟨idx, e, hi_read, hk, hent⟩ := aie_satisfied_views hs
  by_cases hlow : idx ≤ lo - 1
  · exact ⟨posLe i (lo - 1), by simp,
      avie_posLe_eval_true (slotInt_of_int_read hi_read) hlow⟩
  · by_cases hhigh : hi < idx
    · exact ⟨negLe i hi, by simp,
        avie_negLe_eval_true (slotInt_of_int_read hi_read) hhigh⟩
    · have hge : lo ≤ idx := by omega
      have hle : idx ≤ hi := by omega
      have hmemE : e ∈ aieEntries xs lo hi := mem_aieEntries hge hle hent
      have hme : m ≤ e := aieEntries_min_le hmin hmemE
      exact ⟨negLe k (m - 1), by simp,
        avie_negLe_eval_true (slotInt_of_int_read hk) (by omega)⟩

/-- The hull unsupported-value clause `[k ≠ w, i ≤ lo - 1, i > hi]` is
entailed when `w` is absent from the hull image. -/
theorem aie_entailed_hull_ne (p : CompiledProblem DomConstraint)
    (xs : List Int) (i k : Nat)
    (hmem : DomConstraint.arrayIntElementSlot xs i k ∈ p.constraints)
    {lo hi w : Int}
    (hnot : w ∉ aieEntries xs lo hi) :
    Entailed p [posNe k w, posLe i (lo - 1), negLe i hi] := by
  intro b _ hacc
  have hs : (DomConstraint.arrayIntElementSlot xs i k).SatisfiedBy b :=
    (DomConstraint.satisfiedB_iff _ _).mp (accepts_satisfiedB hacc hmem)
  obtain ⟨idx, e, hi_read, hk, hent⟩ := aie_satisfied_views hs
  by_cases hlow : idx ≤ lo - 1
  · exact ⟨posLe i (lo - 1), by simp,
      avie_posLe_eval_true (slotInt_of_int_read hi_read) hlow⟩
  · by_cases hhigh : hi < idx
    · exact ⟨negLe i hi, by simp,
        avie_negLe_eval_true (slotInt_of_int_read hi_read) hhigh⟩
    · have hge : lo ≤ idx := by omega
      have hle : idx ≤ hi := by omega
      have hmemE : e ∈ aieEntries xs lo hi := mem_aieEntries hge hle hent
      have hew : e ≠ w := by
        intro heq
        exact hnot (heq ▸ hmemE)
      exact ⟨posNe k w, by simp,
        aie_posNe_eval_true (slotInt_of_int_read hk) hew⟩

theorem aiePrunePairs_entailed (p : CompiledProblem DomConstraint)
    (xs : List Int) (i k : Nat)
    (hmem : DomConstraint.arrayIntElementSlot xs i k ∈ p.constraints)
    (di dk : DomC)
    {l : Literal} {reason : Clause}
    (h : (l, reason) ∈ aiePrunePairs di dk xs i k) : Entailed p reason := by
  unfold aiePrunePairs at h
  split at h
  · rename_i idx hfix
    split at h
    · rename_i v hent
      split at h
      · rename_i hmemv
        unfold aieFixedPrunes at h
        rcases List.mem_append.mp h with h1 | h2
        · split at h1
          · rename_i heval
            have hpair := List.mem_singleton.mp h1
            injection hpair with hl hr
            subst hl
            subst hr
            exact aie_entailed_posLe p xs i k hmem hent
          · simp at h1
        · split at h2
          · rename_i heval
            have hpair := List.mem_singleton.mp h2
            injection hpair with hl hr
            subst hl
            subst hr
            exact aie_entailed_negLe p xs i k hmem hent
          · simp at h2
      · simp at h
    · simp at h
  · simp at h
  · rename_i hfix
    rw [List.mem_append] at h
    rcases h with h | h
    · unfold aieBadIndexPrunes at h
      rw [List.mem_filterMap] at h
      obtain ⟨v, hv, hf⟩ := h
      have hmemv := mem_intCandidates hv
      split at hf
      · rename_i hnone
        split at hf
        · rename_i hsize
          have hpair := Option.some.inj hf
          injection hpair with hl hr
          subst hl
          subst hr
          exact aie_entailed_out p xs i k hmem hnone
        · simp at hf
      · rename_i w hent
        split at hf
        · rename_i hgood
          simp at hf
        · split at hf
          · rename_i hsize
            have hpair := Option.some.inj hf
            injection hpair with hl hr
            subst hl
            subst hr
            exact aie_entailed_noSupp p xs i k hmem hent
          · simp at hf
      · simp at hf
    · rcases aieHullPrunes_mem h with ⟨lo, hi, m, M, es, hbase, hp⟩
      obtain ⟨hlo, hhi, hes, hmin, hmax⟩ := aieHullBase_spec hbase
      subst es
      rcases hp with hb | hv
      · rcases aieHullBoundsPrunes_mem (di := di) (xs := xs) hb with ⟨hl, heval, hr⟩ |
          ⟨hl, heval, hr⟩
        · subst hl
          subst hr
          exact aie_entailed_hull_negLe p xs i k hmem hmin
        · subst hl
          subst hr
          exact aie_entailed_hull_posLe p xs i k hmem hmax
      · rcases aieHullValuePrunes_mem hv with
          ⟨w, hwmem, hltlo, hlthi, hnot, heval, hl, hr⟩
        subst hl
        subst hr
        exact aie_entailed_hull_ne p xs i k hmem (by
          intro hmemE
          have hcontains : (aieEntries xs lo hi).contains w = true :=
            List.contains_iff_mem.mpr hmemE
          rw [hnot] at hcontains
          cases hcontains)

theorem aiePrunePairs_eval (p : CompiledProblem DomConstraint)
    (xs : List Int) (i k : Nat) (hmem : DomConstraint.arrayIntElementSlot xs i k ∈ p.constraints)
    (view : EngineView) (hWF : ViewWF view #[i, k])
    (di dk : DomC)
    (hdi : view.doms.getD i DomC.empty = di)
    (hdk : view.doms.getD k DomC.empty = dk)
    {l : Literal} {reason : Clause}
    (h : (l, reason) ∈ aiePrunePairs di dk xs i k) :
    (view.doms.getD l.atom.slot DomC.empty).evalLit l = none ∧
      ∀ q ∈ reason, q ≠ l →
        (view.doms.getD q.atom.slot DomC.empty).evalLit q = some false := by
  unfold aiePrunePairs at h
  split at h
  · rename_i idx hfix
    split at h
    · rename_i v hent
      split at h
      · rename_i hmemv
        unfold aieFixedPrunes at h
        have hWFi : di.WF := by
          have := hWF.dom_wf (s := i) (by simp)
          simpa [hdi] using this
        have hmemd : di.mem (.int idx) = true :=
          (DomC.fixedValue_sound di hWFi hfix).1
        have hipos : di.evalLit (posNe i idx) = some false :=
          DomC.evalLit_posNe_of_fixed hfix hmemd
        rcases List.mem_append.mp h with h1 | h2
        · split at h1
          · rename_i heval
            have hpair := List.mem_singleton.mp h1
            injection hpair with hl hr
            subst hl
            subst hr
            refine ⟨?_, ?_⟩
            · simpa [hdk, posLe, Atom.slot] using heval
            · intro q hq hne
              rw [List.mem_cons] at hq
              rcases hq with hq | hq
              · exact absurd hq hne
              · rw [List.mem_singleton] at hq
                subst hq
                simpa [hdi, posNe, Atom.slot] using hipos
          · simp at h1
        · split at h2
          · rename_i heval
            have hpair := List.mem_singleton.mp h2
            injection hpair with hl hr
            subst hl
            subst hr
            refine ⟨?_, ?_⟩
            · simpa [hdk, negLe, Atom.slot] using heval
            · intro q hq hne
              rw [List.mem_cons] at hq
              rcases hq with hq | hq
              · exact absurd hq hne
              · rw [List.mem_singleton] at hq
                subst hq
                simpa [hdi, posNe, Atom.slot] using hipos
          · simp at h2
      · simp at h
    · simp at h
  · simp at h
  · rename_i hfix
    rw [List.mem_append] at h
    rcases h with h | h
    · unfold aieBadIndexPrunes at h
      rw [List.mem_filterMap] at h
      obtain ⟨v, hv, hf⟩ := h
      have hmemv : di.mem (.int v) = true := mem_intCandidates hv
      have hnone : di.evalLit (posNe i v) = none := by
        have := DomC.evalLit_neLit_none_of_not_fixed (d := di) (s := i) (v := .int v)
          hfix hmemv
        simpa [neLit] using this
      split at hf
      · rename_i hentry
        split at hf
        · rename_i hsize
          have hpair := Option.some.inj hf
          injection hpair with hl hr
          subst hl
          subst hr
          refine ⟨?_, ?_⟩
          · simpa [hdi, posNe, Atom.slot] using hnone
          · intro q hq hne
            rw [List.mem_cons] at hq
            rcases hq with hq | hq
            · exact absurd hq hne
            · simp at hq
        · simp at hf
      · rename_i w hentry
        split at hf
        · rename_i hgood
          simp at hf
        · rename_i hbad
          split at hf
          · rename_i hsize
            have hpair := Option.some.inj hf
            injection hpair with hl hr
            subst hl
            subst hr
            have hkfalse : dk.evalLit (negNe k w) = some false :=
              DomC.evalLit_negNe_false_of_not_memIntView dk k (by simpa using hbad)
            refine ⟨?_, ?_⟩
            · simpa [hdi, posNe, Atom.slot] using hnone
            · intro q hq hne
              rw [List.mem_cons] at hq
              rcases hq with hq | hq
              · exact absurd hq hne
              · rw [List.mem_singleton] at hq
                subst hq
                simpa [hdk, negNe, Atom.slot] using hkfalse
          · simp at hf
      · simp at hf
    · have hWFi : di.WF := by
        have := hWF.dom_wf (s := i) (by simp)
        simpa [hdi] using this
      rcases aieHullPrunes_mem h with ⟨lo, hi, m, M, es, hbase, hp⟩
      obtain ⟨hlo, hhi, hes, hmin, hmax⟩ := aieHullBase_spec hbase
      have hle : lo ≤ hi := DomC.lo?_le_hi? di hWFi hlo hhi
      subst es
      rcases hp with hb | hv
      · rcases aieHullBoundsPrunes_mem (di := di) (xs := xs) hb with ⟨hl, heval, hr⟩ |
          ⟨hl, heval, hr⟩
        · subst hl
          subst hr
          refine ⟨?_, ?_⟩
          · simpa [hdk, negLe, Atom.slot] using heval
          · intro q hq hne
            rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl
            · exact absurd rfl hne
            · simpa [hdi, posLe, Atom.slot] using
                evalLit_posLe_false_of_lo_gt hlo hhi (by omega) (by omega)
            · simpa [hdi, negLe, Atom.slot] using
                evalLit_negLe_false_of_hi_le hlo hhi (by omega) (by omega)
        · subst hl
          subst hr
          refine ⟨?_, ?_⟩
          · simpa [hdk, posLe, Atom.slot] using heval
          · intro q hq hne
            rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl
            · exact absurd rfl hne
            · simpa [hdi, posLe, Atom.slot] using
                evalLit_posLe_false_of_lo_gt hlo hhi (by omega) (by omega)
            · simpa [hdi, negLe, Atom.slot] using
                evalLit_negLe_false_of_hi_le hlo hhi (by omega) (by omega)
      · rcases aieHullValuePrunes_mem hv with
          ⟨w, hwmem, hltlo, hlthi, hnot, heval, hl, hr⟩
        subst hl
        subst hr
        refine ⟨?_, ?_⟩
        · simpa [hdk, posNe, Atom.slot] using heval
        · intro q hq hne
          rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl
          · exact absurd rfl hne
          · simpa [hdi, posLe, Atom.slot] using
              evalLit_posLe_false_of_lo_gt hlo hhi (by omega) (by omega)
          · simpa [hdi, negLe, Atom.slot] using
              evalLit_negLe_false_of_hi_le hlo hhi (by omega) (by omega)

/-! ### The stage-1 decision analysis -/

theorem aieOut_conflict_cases {di dk : DomC} {xs : List Int} {i k : Nat}
    {ls : List Literal} (h : aieOut di dk xs i k = .conflict ls) :
    (∃ idx : Int, di.fixedValue = some (.int idx) ∧
        valuesGet1 (xs.map Value.int) idx = none ∧ ls = [posNe i idx]) ∨
    (∃ idx v : Int, di.fixedValue = some (.int idx) ∧
        valuesGet1 (xs.map Value.int) idx = some (.int v) ∧
        dk.memIntView v = false ∧ ls = [posNe i idx, negNe k v]) ∨
    (aieWipeout di dk xs i k = some ls) := by
  unfold aieOut at h
  split at h
  · cases h
  · rename_i bounds
    split at h
    · rename_i idx hfix
      split at h
      · rename_i hnone
        exact Or.inl ⟨idx, hfix, hnone, by injection h with hls; exact hls.symm⟩
      · rename_i v hent
        by_cases hgood : dk.memIntView v = true
        · by_cases hemp : (aieFixedPrunes dk i k idx v).isEmpty = true
          · simp [hfix, hent, hgood, hemp] at h
          · simp [hfix, hent, hgood, hemp] at h
        · have hls : ls = [posNe i idx, negNe k v] := by
            have hh := h
            rw [if_neg hgood] at hh
            injection hh with h
            exact h.symm
          exact Or.inr (Or.inl ⟨idx, v, hfix, hent,
            by simpa using hgood, hls⟩)
      · cases h
    · cases h
    · rename_i hfix
      by_cases hgood : aieHasGood di dk xs = true
      · by_cases hemp : (aieBadIndexPrunes di dk xs i k ++
            aieHullPrunes di dk xs i k).isEmpty = true
        · simp [hfix, hgood, hemp] at h
        · simp [hfix, hgood, hemp] at h
      · cases hw : aieWipeout di dk xs i k with
        | none => simp [hfix, hgood, hw] at h
        | some ls0 =>
            have hls : ls0 = ls := by
              simpa [hfix, hgood, hw] using h
            exact Or.inr (Or.inr (by simpa [hls] using hw))

theorem aieOut_prune_cases {di dk : DomC} {xs : List Int} {i k : Nat}
    {pairs : List (Literal × Clause)}
    (h : aieOut di dk xs i k = .prune pairs) :
    pairs = aiePrunePairs di dk xs i k ∧
      ((∃ idx v : Int, di.fixedValue = some (.int idx) ∧
          valuesGet1 (xs.map Value.int) idx = some (.int v) ∧
          dk.memIntView v = true) ∨
       (di.fixedValue = none ∧ aieHasGood di dk xs = true)) := by
  unfold aieOut at h
  split at h
  · cases h
  · rename_i bounds
    split at h
    · rename_i idx hfix
      split at h
      · cases h
      · rename_i v hent
        by_cases hgood : dk.memIntView v = true
        · by_cases hemp : (aieFixedPrunes dk i k idx v).isEmpty = true
          · simp [hfix, hent, hgood, hemp] at h
          · have hraw : aieFixedPrunes dk i k idx v = pairs := by
              simpa [hfix, hent, hgood, hemp] using h
            have hpairs : pairs = aieFixedPrunes dk i k idx v := hraw.symm
            refine ⟨?_, Or.inl ⟨idx, v, hfix, hent, hgood⟩⟩
            rw [hpairs]
            unfold aiePrunePairs
            rw [hfix]
            dsimp only
            rw [hent]
            dsimp only
            rw [if_pos hgood]
        · simp [hfix, hent, hgood] at h
      · cases h
    · cases h
    · rename_i hfix
      by_cases hgood : aieHasGood di dk xs = true
      · by_cases hemp : (aieBadIndexPrunes di dk xs i k ++
            aieHullPrunes di dk xs i k).isEmpty = true
        · simp [hfix, hgood, hemp] at h
        · have hraw : aieBadIndexPrunes di dk xs i k ++
              aieHullPrunes di dk xs i k = pairs := by
            simpa [hfix, hgood, hemp] using h
          have hpairs : pairs = aieBadIndexPrunes di dk xs i k ++
              aieHullPrunes di dk xs i k := hraw.symm
          refine ⟨?_, Or.inr ⟨hfix, hgood⟩⟩
          rw [hpairs]
          unfold aiePrunePairs
          rw [hfix]
      · cases hw : aieWipeout di dk xs i k with
        | none => simp [hfix, hgood, hw] at h
        | some ls0 => simp [hfix, hgood, hw] at h

/-! ### The stage-1 builder -/

/-- The constant-table element propagator. -/
def arrayIntElementPropWith (p : CompiledProblem DomConstraint) (T : LitTable)
    (xs : List Int) (i k : Nat)
    (hmem : DomConstraint.arrayIntElementSlot xs i k ∈ p.constraints) : PropV2 p T :=
  let xa := (xs.map Value.int).toArray
  let len := xs.length
  let span := aieTableSpan xs
  { vars := (dcSlotsFull (.arrayIntElementSlot xs i k)).toArray
    events := #[(i, .bounds), (k, .bounds)]
    run := fun view =>
      let di := view.doms.getD i DomC.empty
      let dk := view.doms.getD k DomC.empty
      match hout : aieOutA xa len span xs di dk i k with
      | .fix => .fix
      | .conflict ls =>
          .conflict (EClause.ofLiterals p T ls (by
            have hout' : aieOut di dk xs i k = .conflict ls := by
              rw [← aieOutA_eq]
              exact hout
            rcases aieOut_conflict_cases hout' with
              ⟨idx, hfix, hnone, rfl⟩ | ⟨idx, v, hfix, hent, hbad, rfl⟩ | hw
            · exact aie_entailed_out p xs i k hmem hnone
            · exact aie_entailed_noSupp p xs i k hmem hent
            · obtain ⟨hOK, hls⟩ := aieWipeout_spec hw
              rw [hls]
              exact aie_entailed_wipeout p xs i k hmem hOK))
      | .prune pairs =>
          .prune (mkElemPruneArray p T pairs
            (fun l reason hlr =>
              aiePrunePairs_entailed p xs i k hmem di dk (by
                have hout' : aieOut di dk xs i k = .prune pairs := by
                  rw [← aieOutA_eq]
                  exact hout
                have hp := (aieOut_prune_cases hout').1
                rwa [hp] at hlr))) }

theorem arrayIntElementPropWith_run_conflict
    (p : CompiledProblem DomConstraint) (T : LitTable)
    (xs : List Int) (i k : Nat)
    (hmem : DomConstraint.arrayIntElementSlot xs i k ∈ p.constraints)
    (view : EngineView)
    {ec : EClause p T}
    (h : (arrayIntElementPropWith p T xs i k hmem).run view = .conflict ec) :
    (∃ idx : Int,
        (view.doms.getD i DomC.empty).fixedValue = some (.int idx) ∧
        valuesGet1 (xs.map Value.int) idx = none ∧
        T.decodeClause ec.lits = [posNe i idx]) ∨
    (∃ idx v : Int,
        (view.doms.getD i DomC.empty).fixedValue = some (.int idx) ∧
        valuesGet1 (xs.map Value.int) idx = some (.int v) ∧
        (view.doms.getD k DomC.empty).memIntView v = false ∧
        T.decodeClause ec.lits = [posNe i idx, negNe k v]) ∨
    (∃ ls : List Literal,
        aieWipeout (view.doms.getD i DomC.empty)
          (view.doms.getD k DomC.empty) xs i k = some ls ∧
        T.decodeClause ec.lits = ls) := by
  dsimp only [arrayIntElementPropWith] at h
  split at h
  · cases h
  · rename_i ls hout
    injection h with hec
    subst hec
    have hout' : aieOut (view.doms.getD i DomC.empty)
        (view.doms.getD k DomC.empty) xs i k = .conflict ls := by
      rw [← aieOutA_eq]
      exact hout
    rcases aieOut_conflict_cases hout' with
      ⟨idx, hfix, hnone, rfl⟩ | ⟨idx, v, hfix, hent, hbad, rfl⟩ | hw
    · exact Or.inl ⟨idx, hfix, hnone, LitTable.decodeClause_map_pLit T _⟩
    · exact Or.inr (Or.inl ⟨idx, v, hfix, hent, hbad,
        LitTable.decodeClause_map_pLit T _⟩)
    · exact Or.inr (Or.inr ⟨ls, hw, LitTable.decodeClause_map_pLit T _⟩)
  · cases h

theorem arrayIntElementPropWith_run_prune
    (p : CompiledProblem DomConstraint) (T : LitTable)
    (xs : List Int) (i k : Nat)
    (hmem : DomConstraint.arrayIntElementSlot xs i k ∈ p.constraints)
    (view : EngineView)
    {ps : Array (PLit × EClause p T)}
    (h : (arrayIntElementPropWith p T xs i k hmem).run view = .prune ps) :
    ∃ (pairs : List (Literal × Clause)),
      pairs = aiePrunePairs (view.doms.getD i DomC.empty)
        (view.doms.getD k DomC.empty) xs i k ∧
      ((∃ idx v : Int,
          (view.doms.getD i DomC.empty).fixedValue = some (.int idx) ∧
          valuesGet1 (xs.map Value.int) idx = some (.int v) ∧
          (view.doms.getD k DomC.empty).memIntView v = true) ∨
       ((view.doms.getD i DomC.empty).fixedValue = none ∧
          aieHasGood (view.doms.getD i DomC.empty)
            (view.doms.getD k DomC.empty) xs = true)) ∧
      (∀ q ∈ ps.toList, ∃ (l : Literal) (reason : Clause),
        (l, reason) ∈ pairs ∧ q.1.lit = l ∧ T.decodeClause q.2.lits = reason) := by
  dsimp only [arrayIntElementPropWith] at h
  split at h
  · cases h
  · cases h
  · rename_i pairs hout
    injection h with hps
    subst hps
    have hout' : aieOut (view.doms.getD i DomC.empty)
        (view.doms.getD k DomC.empty) xs i k = .prune pairs := by
      rw [← aieOutA_eq]
      exact hout
    obtain ⟨hpairs, hsource⟩ := aieOut_prune_cases hout'
    exact ⟨pairs, hpairs, hsource,
      fun q hq => mkElemPruneArray_mem p T pairs _ hq⟩

theorem arrayIntElementPropWith_conflict_entailed
    (p : CompiledProblem DomConstraint) (T : LitTable)
    (xs : List Int) (i k : Nat)
    (hmem : DomConstraint.arrayIntElementSlot xs i k ∈ p.constraints)
    (view : EngineView)
    {ec : EClause p T}
    (h : (arrayIntElementPropWith p T xs i k hmem).run view = .conflict ec) :
    Entailed p (T.decodeClause ec.lits) := by
  rcases arrayIntElementPropWith_run_conflict p T xs i k hmem view h with
    ⟨idx, hfix, hnone, hdec⟩ | ⟨idx, v, hfix, hent, hbad, hdec⟩ |
      ⟨ls, hw, hdec⟩
  · rw [hdec]
    exact aie_entailed_out p xs i k hmem hnone
  · rw [hdec]
    exact aie_entailed_noSupp p xs i k hmem hent
  · rw [hdec]
    obtain ⟨hOK, hls⟩ := aieWipeout_spec hw
    rw [hls]
    exact aie_entailed_wipeout p xs i k hmem hOK

theorem arrayIntElementPropWith_conflict_lits_false
    (p : CompiledProblem DomConstraint) (T : LitTable)
    (xs : List Int) (i k : Nat)
    (hmem : DomConstraint.arrayIntElementSlot xs i k ∈ p.constraints)
    (view : EngineView)
    (hWF : ViewWF view (dcSlotsFull (.arrayIntElementSlot xs i k)).toArray)
    {ec : EClause p T}
    (h : (arrayIntElementPropWith p T xs i k hmem).run view = .conflict ec) :
    ∀ l ∈ T.decodeClause ec.lits,
      (view.doms.getD l.atom.slot DomC.empty).evalLit l = some false := by
  have hWF' : ViewWF view #[i, k] := by simpa [dcSlotsFull] using hWF
  rcases arrayIntElementPropWith_run_conflict p T xs i k hmem view h with
    ⟨idx, hfix, hnone, hdec⟩ | ⟨idx, v, hfix, hent, hbad, hdec⟩ |
      ⟨ls, hw, hdec⟩
  · intro l hl
    rw [hdec] at hl
    rw [List.mem_singleton] at hl
    subst l
    have hWFi : (view.doms.getD i DomC.empty).WF :=
      hWF'.dom_wf (s := i) (by simp)
    have hmem : (view.doms.getD i DomC.empty).mem (.int idx) = true :=
      (DomC.fixedValue_sound _ hWFi hfix).1
    exact DomC.evalLit_posNe_of_fixed hfix hmem
  · intro l hl
    rw [hdec] at hl
    rw [List.mem_cons, List.mem_singleton] at hl
    rcases hl with rfl | rfl
    · have hWFi : (view.doms.getD i DomC.empty).WF :=
        hWF'.dom_wf (s := i) (by simp)
      have hmem : (view.doms.getD i DomC.empty).mem (.int idx) = true :=
        (DomC.fixedValue_sound _ hWFi hfix).1
      exact DomC.evalLit_posNe_of_fixed hfix hmem
    · exact DomC.evalLit_negNe_false_of_not_memIntView _ k hbad
  · intro l hl
    rw [hdec] at hl
    obtain ⟨hOK, hls⟩ := aieWipeout_spec hw
    rw [hls] at hl
    unfold aieWipeoutClause at hl
    rw [List.mem_map] at hl
    obtain ⟨t, ht, rfl⟩ := hl
    have ht' : t < xs.length := List.mem_range.mp ht
    have hj1 : 1 ≤ (Int.ofNat t + 1 : Int) := by
      change (1 : Int) ≤ (t : Int) + 1
      omega
    have hjn : (Int.ofNat t + 1 : Int) ≤ (xs.length : Int) := by
      change (t : Int) + 1 ≤ (xs.length : Int)
      have htI : (t : Int) < (xs.length : Int) := by exact_mod_cast ht'
      omega
    by_cases hmem : (view.doms.getD i DomC.empty).memIntView
        (Int.ofNat t + 1) = true
    · obtain ⟨w, hent, hbad⟩ :=
        (aieWipeoutOK_spec hOK).2 (Int.ofNat t + 1) hj1 hjn hmem
      simp only [hmem, if_true]
      rw [hent]
      exact DomC.evalLit_negNe_false_of_not_memIntView
        (view.doms.getD k DomC.empty) k hbad
    · have hnot : (view.doms.getD i DomC.empty).memIntView
          (Int.ofNat t + 1) = false := by simpa using hmem
      simp only [hnot, Bool.false_eq_true, if_false]
      exact DomC.evalLit_negNe_false_of_not_memIntView
        (view.doms.getD i DomC.empty) i hnot

theorem arrayIntElementPropWith_prune_reason_entailed
    (p : CompiledProblem DomConstraint) (T : LitTable)
    (xs : List Int) (i k : Nat)
    (hmem : DomConstraint.arrayIntElementSlot xs i k ∈ p.constraints)
    (view : EngineView)
    {ps : Array (PLit × EClause p T)}
    (h : (arrayIntElementPropWith p T xs i k hmem).run view = .prune ps)
    {q : PLit × EClause p T} (hq : q ∈ ps.toList) :
    Entailed p (T.decodeClause q.2.lits) := by
  obtain ⟨pairs, hpairs, hsource, hmemq⟩ :=
    arrayIntElementPropWith_run_prune p T xs i k hmem view h
  obtain ⟨l, reason, hlr, hlit, hdec⟩ := hmemq q hq
  rw [hdec]
  rw [hpairs] at hlr
  exact aiePrunePairs_entailed p xs i k hmem _ _ hlr

theorem arrayIntElementPropWith_prune_lit_none
    (p : CompiledProblem DomConstraint) (T : LitTable)
    (xs : List Int) (i k : Nat)
    (hmem : DomConstraint.arrayIntElementSlot xs i k ∈ p.constraints)
    (view : EngineView)
    (hWF : ViewWF view (dcSlotsFull (.arrayIntElementSlot xs i k)).toArray)
    {ps : Array (PLit × EClause p T)}
    (h : (arrayIntElementPropWith p T xs i k hmem).run view = .prune ps)
    {q : PLit × EClause p T} (hq : q ∈ ps.toList) :
    (view.doms.getD q.1.lit.atom.slot DomC.empty).evalLit q.1.lit = none ∧
      ∀ q' ∈ T.decodeClause q.2.lits, q' ≠ q.1.lit →
        (view.doms.getD q'.atom.slot DomC.empty).evalLit q' = some false := by
  have hWF' : ViewWF view #[i, k] := by simpa [dcSlotsFull] using hWF
  obtain ⟨pairs, hpairs, hsource, hmemq⟩ :=
    arrayIntElementPropWith_run_prune p T xs i k hmem view h
  obtain ⟨l, reason, hlr, hlit, hdec⟩ := hmemq q hq
  rw [hpairs] at hlr
  have hsound := aiePrunePairs_eval p xs i k hmem view hWF'
    (view.doms.getD i DomC.empty) (view.doms.getD k DomC.empty) rfl rfl hlr
  refine ⟨?_, ?_⟩
  · rw [hlit]
    exact hsound.1
  · intro q' hq' hne
    rw [hdec] at hq'
    exact hsound.2 q' hq' (by rwa [hlit] at hne)

/-- Malformed index/result bounds: the stage-1 propagator is a no-op. -/
theorem arrayIntElementPropWith_run_fix_of_bounds (p : CompiledProblem DomConstraint)
    (T : LitTable) (xs : List Int) (i k : Nat)
    (hmem : DomConstraint.arrayIntElementSlot xs i k ∈ p.constraints)
    (view : EngineView)
    (hb : intPairBounds (view.doms.getD i DomC.empty)
      (view.doms.getD k DomC.empty) = none) :
    (arrayIntElementPropWith p T xs i k hmem).run view = .fix := by
  have ha : aieOut (view.doms.getD i DomC.empty)
      (view.doms.getD k DomC.empty) xs i k = .fix := by
    unfold aieOut
    rw [hb]
  dsimp only [arrayIntElementPropWith]
  split
  · rfl
  · rename_i ls hout
    have hout' : aieOut (view.doms.getD i DomC.empty)
        (view.doms.getD k DomC.empty) xs i k = .conflict ls := by
      rw [← aieOutA_eq]
      exact hout
    exact absurd hout' (by rw [ha]; simp)
  · rename_i pairs hout
    have hout' : aieOut (view.doms.getD i DomC.empty)
        (view.doms.getD k DomC.empty) xs i k = .prune pairs := by
      rw [← aieOutA_eq]
      exact hout
    exact absurd hout' (by rw [ha]; simp)

/-! ## Stage 2: the variable-table integer element -/

/-- Integer hull bounds of a compact domain, when nonempty. -/
def intBounds (d : DomC) : Option (Int × Int) :=
  match d.lo?, d.hi? with
  | some lo, some hi => some (lo, hi)
  | _, _ => none

theorem intBounds_some_iff {d : DomC} {lo hi : Int} :
    intBounds d = some (lo, hi) ↔ d.lo? = some lo ∧ d.hi? = some hi := by
  unfold intBounds
  constructor
  · intro h
    split at h
    · rename_i lo' hi' hlo hhi
      have h' : (lo', hi') = (lo, hi) := Option.some.inj h
      rw [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨hlo, hhi⟩
    · cases h
  · rintro ⟨hlo, hhi⟩
    simp [hlo, hhi]

/-- An integer table slot is usable when it is not represented as a
Boolean domain and its hull is nonempty. -/
def intSlotOkB (d : DomC) : Bool :=
  match d with
  | .bool _ => false
  | _ => (intBounds d).isSome

/-- Every table slot is a usable integer slot. -/
def avieTableOkB (doms : Array DomC) (is : List Nat) : Bool :=
  is.all fun j => intSlotOkB (doms.getD j DomC.empty)

inductive AvieOut where
  | fix
  | conflict (ls : List Literal)
  | prune (pairs : List (Literal × Clause))

/-- Table values absent from the result domain. -/
def avieJBad (dj dk : DomC) : List Int :=
  (intCandidates dj).filter fun w => !dk.memIntView w

/-- Result values absent from the selected table slot. -/
def avieKBad (dj dk : DomC) : List Int :=
  (intCandidates dk).filter fun w => !dj.memIntView w

/-- Entry-slot prunes: remove selected-slot values absent from the result. -/
def avieJPrunes (i k j : Nat) (idx : Int) (dj dk : DomC) :
    List (Literal × Clause) :=
  (avieJBad dj dk).map fun w =>
    (posNe j w, [posNe j w, posNe i idx, negNe k w])

/-- Result-slot prunes: remove result values absent from the selected
table slot. -/
def avieKPrunes (i k j : Nat) (idx : Int) (dj dk : DomC) :
    List (Literal × Clause) :=
  (avieKBad dj dk).map fun w =>
    (posNe k w, [posNe k w, posNe i idx, negNe j w])

/-- The fixed-index link prunes in both directions, only from sides that
are not already fixed. -/
def avieFixedPrunes (i k j : Nat) (idx : Int) (dj dk : DomC) :
    List (Literal × Clause) :=
  (match dj.fixedValue with
   | some _ => []
   | none => safePrunes dj (avieJPrunes i k j idx dj dk)) ++
  (match dk.fixedValue with
   | some _ => []
   | none => safePrunes dk (avieKPrunes i k j idx dj dk))

/-- A fixed-index value conflict between the selected slot and the result,
for explicit domains. -/
def avieFixedConflictOf? (i k : Nat) (idx : Int) (j : Nat) (dj dk : DomC) :
    Option (List Literal) :=
  match dj.fixedValue with
  | some (.int w) =>
      if dk.memIntView w then none
      else some [posNe j w, posNe i idx, negNe k w]
  | _ =>
      match dk.fixedValue with
      | some (.int w) =>
          if dj.memIntView w then none
          else some [posNe k w, posNe i idx, negNe j w]
      | _ => none

/-- A fixed-index value conflict between the selected slot and the result. -/
def avieFixedConflict? (doms : Array DomC) (i k : Nat) (idx : Int)
    (j : Nat) : Option (List Literal) :=
  avieFixedConflictOf? i k idx j (doms.getD j DomC.empty)
    (doms.getD k DomC.empty)

/-- The result-pinned unsupported-index pair, for explicit domains. -/
def avieBadIndexPinVal? (i k j : Nat) (dk dj : DomC) (idx : Int) :
    Option (Literal × Clause) :=
  match dk.fixedValue with
  | some (.int w) =>
      if dj.memIntView w then none
      else some (posNe i idx, [posNe i idx, posNe k w, negNe j w])
  | _ => none

/-- The unsupported-index prune/conflict for one index value and an
explicit selected table slot. -/
def avieBadIndexPairOf? (i k j : Nat) (dk dj : DomC) (idx : Int) :
    Option (Literal × Clause) :=
  match intBounds dj, intBounds dk with
  | some (jlo, jhi), some (klo, khi) =>
      if jhi < klo then
        some (posNe i idx, [posNe i idx, negLe j jhi, posLe k (klo - 1)])
      else if khi < jlo then
        some (posNe i idx, [posNe i idx, negLe k khi, posLe j (jlo - 1)])
      else
        match dj.fixedValue with
        | some (.int w) =>
            if dk.memIntView w then none
            else some (posNe i idx, [posNe i idx, posNe j w, negNe k w])
        | _ => avieBadIndexPinVal? i k j dk dj idx
  | _, _ => none

/-- The unsupported-index prune/conflict for one index value in the
general branch. -/
def avieBadIndexPair? (doms : Array DomC) (is : List Nat) (i k : Nat)
    (dk : DomC) (idx : Int) : Option (Literal × Clause) :=
  match avieEntry is idx with
  | none => some (posNe i idx, [posNe i idx])
  | some j => avieBadIndexPairOf? i k j dk (doms.getD j DomC.empty) idx

/-- Unsupported index values in the general branch. -/
def avieIndexPrunes (doms : Array DomC) (is : List Nat) (i k : Nat)
    (di dk : DomC) : List (Literal × Clause) :=
  (intCandidates di).filterMap fun idx =>
    avieBadIndexPair? doms is i k dk idx

/-- Result values absent from every table slot. -/
def avieNoSuppPrunes (doms : Array DomC) (is : List Nat) (k : Nat)
    (dk : DomC) : List (Literal × Clause) :=
  match dk.fixedValue with
  | some _ => []
  | none =>
      (intCandidates dk).filterMap fun w =>
        if is.all (fun j => !(doms.getD j DomC.empty).memIntView w) then
          some (posNe k w, posNe k w :: is.map (fun j => negNe j w))
        else none

/-- The general-branch prunes: unsupported index values and unsupported
result values. -/
def avieGeneralPrunes (doms : Array DomC) (is : List Nat) (i k : Nat)
    (di dk : DomC) : List (Literal × Clause) :=
  safePrunes di (avieIndexPrunes doms is i k di dk) ++
    safePrunes dk (avieNoSuppPrunes doms is k dk)

/-- The prune list selected by the stage-2 decision, for explicit index
and result domains. -/
def aviePrunePairsOf (doms : Array DomC) (is : List Nat) (i k : Nat)
    (di dk : DomC) : List (Literal × Clause) :=
  match intBounds di, intBounds dk with
  | some (ilo, ihi), some (klo, khi) =>
      match di.fixedValue with
      | some (.int idx) =>
            match avieEntry is idx with
            | none => []
            | some j =>
                match intBounds (doms.getD j DomC.empty) with
                | none => []
                | some (jlo, jhi) =>
                    if jhi < klo then []
                    else if khi < jlo then []
                    else avieFixedPrunes i k j idx
                      (doms.getD j DomC.empty) dk
        | some _ => []
        | none => avieGeneralPrunes doms is i k di dk
  | _, _ => []

/-- The prune list selected by the stage-2 decision. -/
def aviePrunePairs (doms : Array DomC) (is : List Nat) (i k : Nat) :
    List (Literal × Clause) :=
  aviePrunePairsOf doms is i k (doms.getD i DomC.empty)
    (doms.getD k DomC.empty)

/-- The pure stage-2 decision for explicit index and result domains. -/
def avieOutOf (doms : Array DomC) (is : List Nat) (i k : Nat)
    (di dk : DomC) : AvieOut :=
  match intBounds di, intBounds dk with
  | some (ilo, ihi), some (klo, khi) =>
      match di.fixedValue with
      | some (.int idx) =>
            match avieEntry is idx with
            | none => .conflict [posNe i idx]
            | some j =>
                match intBounds (doms.getD j DomC.empty) with
                | none => .fix
                | some (jlo, jhi) =>
                    if jhi < klo then
                      .conflict [posNe i idx, negLe j jhi, posLe k (klo - 1)]
                    else if khi < jlo then
                      .conflict [posNe i idx, negLe k khi, posLe j (jlo - 1)]
                    else
                      match avieFixedConflict? doms i k idx j with
                      | some ls => .conflict ls
                      | none =>
                          let ps := aviePrunePairs doms is i k
                          if ps.isEmpty then .fix else .prune ps
        | some _ => .fix
        | none =>
            let ps := aviePrunePairs doms is i k
            if ps.isEmpty then .fix else .prune ps
  | _, _ => .fix

/-- The pure stage-2 decision. -/
def avieOut (doms : Array DomC) (is : List Nat) (i k : Nat) : AvieOut :=
  avieOutOf doms is i k (doms.getD i DomC.empty) (doms.getD k DomC.empty)

/-! ### Array/runtime twins for the variable-table element

`avieOutOf` indexes the slot list with `avieEntry` for every index
candidate, recomputes the result-domain bounds for every candidate, and
re-reads `fixedValue` of the selected slot and the result.  The twins
below hoist the slot list to an `Array`, the result bounds, the result
fixed value, and derive the selected slot's integer fixed value from its
already computed hull bounds.  They are installed only in compiled code
by `@[csimp]`; every proof keeps using the list-based definitions. -/

/-- 1-based table lookup with the slot list hoisted to an array. -/
def avieEntryA (isa : Array Nat) (idx : Int) : Option Nat :=
  if 0 < idx then isa[idx.toNat - 1]? else none

theorem avieEntryA_eq (is : List Nat) (idx : Int) :
    avieEntryA is.toArray idx = avieEntry is idx := by
  unfold avieEntryA avieEntry
  rw [List.getElem?_toArray]

/-- Fixed value of a compact domain derived from already computed hull bounds,
avoiding redundant `lo?`/`hi?` scans in `avieOutOfFA`. -/
@[inline] def fixedValueOf (d : DomC) (b : Option (Int × Int)) : Option Value :=
  match d with
  | .bool bits =>
      match bits &&& 3 with
      | 1 => some (.bool false)
      | 2 => some (.bool true)
      | _ => none
  | _ =>
      match b with
      | some (lo, hi) => if lo == hi then some (.int lo) else none
      | none => none

theorem fixedValueOf_eq (d : DomC) : fixedValueOf d (intBounds d) = d.fixedValue := by
  cases d with
  | bool bits => rfl
  | bounds lo hi =>
      unfold fixedValueOf intBounds DomC.fixedValue DomC.lo? DomC.hi?
      by_cases hlt : hi < lo
      · have hne : (lo == hi) = false := beq_false_of_ne (by omega)
        simp [hlt, hne]
      · simp [hlt]
  | bitset lo words =>
      unfold fixedValueOf intBounds DomC.fixedValue
      dsimp only
      cases DomC.lo? (.bitset lo words) <;> cases DomC.hi? (.bitset lo words) <;> rfl
  | boundsHoles lo hi holes =>
      unfold fixedValueOf intBounds DomC.fixedValue
      dsimp only
      cases DomC.lo? (.boundsHoles lo hi holes) <;> cases DomC.hi? (.boundsHoles lo hi holes) <;> rfl
  | sparse values =>
      unfold fixedValueOf intBounds DomC.fixedValue DomC.lo? DomC.hi?
      dsimp only
      cases arrayHead? values <;> cases arrayLast? values <;> rfl

/-- The integer value of a domain when its integer view is fixed,
derived from already computed hull bounds and the domain kind. -/
def intFixedOf (d : DomC) (b : Option (Int × Int)) : Option Int :=
  match b with
  | some (lo, hi) => if d.intKindB && lo == hi then some lo else none
  | none => none

/-- A Boolean domain is never fixed to an integer value. -/
theorem bool_fixedValue_int_match_none (bits : UInt8) :
    (match (DomC.bool bits).fixedValue with
     | some (.int w) => some w
     | _ => none) = none := by
  simp only [DomC.fixedValue]
  split
  case h_1 heq => split at heq <;> simp at heq
  case h_2 => simp

theorem intFixedOf_intBounds_eq (d : DomC) :
    intFixedOf d (intBounds d) =
      (match d.fixedValue with
       | some (.int w) => some w
       | _ => none) := by
  cases d with
  | bool bits =>
      simp only [intFixedOf, intBounds, DomC.intKindB]
      split <;> simp [bool_fixedValue_int_match_none]
  | bounds lo hi =>
      by_cases h : hi < lo
      · have hne : lo ≠ hi := by omega
        simp [intFixedOf, intBounds, DomC.fixedValue, DomC.intKindB,
          DomC.lo?, DomC.hi?, h, hne, beq_iff_eq]
      · by_cases h2 : lo = hi <;>
          simp [intFixedOf, intBounds, DomC.fixedValue, DomC.intKindB,
            DomC.lo?, DomC.hi?, h, h2, beq_iff_eq]
  | bitset lo words =>
      cases hlo : DomC.lo? (.bitset lo words) with
      | none =>
          simp [intFixedOf, intBounds, DomC.fixedValue, DomC.intKindB, hlo]
      | some a =>
          cases hhi : DomC.hi? (.bitset lo words) with
          | none =>
              simp [intFixedOf, intBounds, DomC.fixedValue, DomC.intKindB, hlo, hhi]
          | some b =>
              by_cases hab : a = b <;>
                simp [intFixedOf, intBounds, DomC.fixedValue, DomC.intKindB,
                  hlo, hhi, hab, beq_iff_eq]
  | boundsHoles lo hi holes =>
      cases hlo : DomC.lo? (.boundsHoles lo hi holes) with
      | none =>
          simp [intFixedOf, intBounds, DomC.fixedValue, DomC.intKindB, hlo]
      | some a =>
          cases hhi : DomC.hi? (.boundsHoles lo hi holes) with
          | none =>
              simp [intFixedOf, intBounds, DomC.fixedValue, DomC.intKindB, hlo, hhi]
          | some b =>
              by_cases hab : a = b <;>
                simp [intFixedOf, intBounds, DomC.fixedValue, DomC.intKindB,
                  hlo, hhi, hab, beq_iff_eq]
  | sparse values =>
      cases hhead : arrayHead? values with
      | none =>
          simp [intFixedOf, intBounds, DomC.fixedValue, DomC.intKindB,
            DomC.lo?, DomC.hi?, hhead]
      | some a =>
          cases hlast : arrayLast? values with
          | none =>
              simp [intFixedOf, intBounds, DomC.fixedValue, DomC.intKindB,
                DomC.lo?, DomC.hi?, hhead, hlast]
          | some b =>
              by_cases hab : a = b <;>
                simp [intFixedOf, intBounds, DomC.fixedValue, DomC.intKindB,
                  DomC.lo?, DomC.hi?, hhead, hlast, hab, beq_iff_eq]

theorem intFixedOf_some (d : DomC) {lo hi : Int}
    (hb : intBounds d = some (lo, hi)) :
    intFixedOf d (some (lo, hi)) =
      (match d.fixedValue with
       | some (.int w) => some w
       | _ => none) := by
  unfold intFixedOf
  rw [← hb]
  exact intFixedOf_intBounds_eq d

/-- The result-pinned unsupported-index pair with the result fixed value
hoisted. -/
def avieBadIndexPinValFA (i k j : Nat) (dk dj : DomC)
    (fk : Option Value) (idx : Int) : Option (Literal × Clause) :=
  match fk with
  | some (.int w) =>
      if dj.memIntView w then none
      else some (posNe i idx, [posNe i idx, posNe k w, negNe j w])
  | _ => none

theorem avieBadIndexPinValFA_eq (i k j : Nat) (dk dj : DomC) (idx : Int) :
    avieBadIndexPinValFA i k j dk dj dk.fixedValue idx =
      avieBadIndexPinVal? i k j dk dj idx := by
  unfold avieBadIndexPinValFA avieBadIndexPinVal?
  rfl

/-- `avieBadIndexPairOf?` with the result bounds and fixed value hoisted
and the selected slot's fixed value derived from its hull bounds. -/
def avieBadIndexPairOfFA (i k j : Nat) (dk dj : DomC)
    (bk : Option (Int × Int)) (fk : Option Value) (idx : Int) :
    Option (Literal × Clause) :=
  match intBounds dj, bk with
  | some (jlo, jhi), some (klo, khi) =>
      if jhi < klo then
        some (posNe i idx, [posNe i idx, negLe j jhi, posLe k (klo - 1)])
      else if khi < jlo then
        some (posNe i idx, [posNe i idx, negLe k khi, posLe j (jlo - 1)])
      else
        match intFixedOf dj (some (jlo, jhi)) with
        | some w =>
            if dk.memIntView w then none
            else some (posNe i idx, [posNe i idx, posNe j w, negNe k w])
        | none => avieBadIndexPinValFA i k j dk dj fk idx
  | _, _ => none

theorem avieBadIndexPairOfFA_eq (i k j : Nat) (dk dj : DomC) (idx : Int) :
    avieBadIndexPairOfFA i k j dk dj (intBounds dk) dk.fixedValue idx =
      avieBadIndexPairOf? i k j dk dj idx := by
  unfold avieBadIndexPairOfFA avieBadIndexPairOf?
  cases hdj : intBounds dj with
  | none => rfl
  | some p =>
      obtain ⟨jlo, jhi⟩ := p
      cases hdk : intBounds dk with
      | none => rfl
      | some q =>
          obtain ⟨klo, khi⟩ := q
          dsimp only
          rw [intFixedOf_some dj hdj]
          cases h : dj.fixedValue with
          | none => rfl
          | some v =>
              cases v with
              | bool b => rfl
              | int w => rfl
              | setOfInt s => rfl
              | array xs => rfl

/-- `avieBadIndexPair?` with the array table and hoisted result data. -/
def avieBadIndexPairFA (doms : Array DomC) (isa : Array Nat) (i k : Nat)
    (dk : DomC) (bk : Option (Int × Int)) (fk : Option Value) (idx : Int) :
    Option (Literal × Clause) :=
  match avieEntryA isa idx with
  | none => some (posNe i idx, [posNe i idx])
  | some j => avieBadIndexPairOfFA i k j dk (doms.getD j DomC.empty) bk fk idx

theorem avieBadIndexPairFA_eq (doms : Array DomC) (is : List Nat)
    (i k : Nat) (dk : DomC) (idx : Int) :
    avieBadIndexPairFA doms is.toArray i k dk (intBounds dk) dk.fixedValue idx =
      avieBadIndexPair? doms is i k dk idx := by
  unfold avieBadIndexPairFA avieBadIndexPair?
  rw [avieEntryA_eq]
  cases h : avieEntry is idx with
  | none => rfl
  | some j =>
      exact avieBadIndexPairOfFA_eq i k j dk (doms.getD j DomC.empty) idx

theorem intBounds_eq_boundsFast (d : DomC) : intBounds d = d.boundsFast :=
  (DomC.boundsFast_eq d).symm

/-- Zero-box unsupported-index check once `dj`'s bounds `(jlo, jhi)` are known. -/
@[inline] def avieBadIndexPairFromBounds (i k j : Nat) (dk dj : DomC)
    (klo khi : Int) (fk : Option Value) (idx jlo jhi : Int) (isInt : Bool) :
    Option (Literal × Clause) :=
  if jhi < klo then
    some (posNe i idx, [posNe i idx, negLe j jhi, posLe k (klo - 1)])
  else if khi < jlo then
    some (posNe i idx, [posNe i idx, negLe k khi, posLe j (jlo - 1)])
  else if isInt && jlo == jhi then
    if dk.memIntViewFast jlo then none
    else some (posNe i idx, [posNe i idx, posNe j jlo, negNe k jlo])
  else
    match fk with
    | some (.int w) =>
        if dj.memIntViewFast w then none
        else some (posNe i idx, [posNe i idx, posNe k w, negNe j w])
    | _ => none

/-- Zero-box `avieBadIndexPairOfFA`: matches `dj` directly without allocating
`Option (Int × Int)` or `Option Int`. -/
def avieBadIndexPairOfDirect (i k j : Nat) (dk dj : DomC)
    (klo khi : Int) (fk : Option Value) (idx : Int) :
    Option (Literal × Clause) :=
  match dj with
  | .bool bits =>
      match bits &&& 3 with
      | 1 => avieBadIndexPairFromBounds i k j dk dj klo khi fk idx 0 0 false
      | 2 => avieBadIndexPairFromBounds i k j dk dj klo khi fk idx 1 1 false
      | 3 => avieBadIndexPairFromBounds i k j dk dj klo khi fk idx 0 1 false
      | _ => none
  | .bounds jlo jhi =>
      if jhi < jlo then none
      else avieBadIndexPairFromBounds i k j dk dj klo khi fk idx jlo jhi true
  | .bitset lo words =>
      if h1 : words.size = 1 then
        let w := words[0]'(by omega)
        if w == 0 then none
        else
          avieBadIndexPairFromBounds i k j dk dj klo khi fk idx
            (lo + ((lowestBit w : Nat) : Int)) (lo + ((highestBit w : Nat) : Int)) true
      else
        let fi := bitsetFirstNZ words 0
        if hfi : fi < words.size then
          let li := bitsetLastNZ words words.size
          if hli : li < words.size then
            avieBadIndexPairFromBounds i k j dk dj klo khi fk idx
              (lo + ((fi * 64 + lowestBit (words[fi]'hfi) : Nat) : Int))
              (lo + ((li * 64 + highestBit (words[li]'hli) : Nat) : Int)) true
          else none
        else none
  | .boundsHoles lo hi holes =>
      match DomC.lo? (.boundsHoles lo hi holes), DomC.hi? (.boundsHoles lo hi holes) with
      | some jlo, some jhi => avieBadIndexPairFromBounds i k j dk dj klo khi fk idx jlo jhi true
      | _, _ => none
  | .sparse values =>
      if h : 0 < values.size then
        avieBadIndexPairFromBounds i k j dk dj klo khi fk idx values[0] values[values.size - 1] true
      else none

private theorem avieBadIndexPairFromBounds_eq (i k j : Nat) (dk dj : DomC)
    (klo khi : Int) (fk : Option Value) (idx jlo jhi : Int) :
    avieBadIndexPairFromBounds i k j dk dj klo khi fk idx jlo jhi dj.intKindB =
      (if jhi < klo then
        some (posNe i idx, [posNe i idx, negLe j jhi, posLe k (klo - 1)])
       else if khi < jlo then
        some (posNe i idx, [posNe i idx, negLe k khi, posLe j (jlo - 1)])
       else
        match intFixedOf dj (some (jlo, jhi)) with
        | some w =>
            if dk.memIntView w then none
            else some (posNe i idx, [posNe i idx, posNe j w, negNe k w])
        | none => avieBadIndexPinValFA i k j dk dj fk idx) := by
  unfold avieBadIndexPairFromBounds intFixedOf avieBadIndexPinValFA
  by_cases h1 : jhi < klo
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : khi < jlo
    · simp [h2]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : (dj.intKindB && (jlo == jhi)) = true
      · simp only [h3, ↓reduceIte, ← DomC.memIntViewFast_eq]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        cases fk with
        | none => rfl
        | some v =>
            cases v with
            | int w => simp [← DomC.memIntViewFast_eq]
            | _ => rfl

theorem avieBadIndexPairOfDirect_eq (i k j : Nat) (dk dj : DomC)
    (klo khi : Int) (fk : Option Value) (idx : Int) :
    avieBadIndexPairOfDirect i k j dk dj klo khi fk idx =
      avieBadIndexPairOfFA i k j dk dj (some (klo, khi)) fk idx := by
  unfold avieBadIndexPairOfDirect avieBadIndexPairOfFA
  rw [intBounds_eq_boundsFast dj]
  cases dj with
  | bool bits =>
      unfold DomC.boundsFast
      dsimp only
      have hk : (DomC.bool bits).intKindB = false := rfl
      have hcases : bits &&& 3 = 0 ∨ bits &&& 3 = 1 ∨ bits &&& 3 = 2 ∨ bits &&& 3 = 3 := by
        revert bits; decide
      rcases hcases with h | h | h | h <;> rw [h]
      · rfl
      · simpa [hk] using avieBadIndexPairFromBounds_eq i k j dk (.bool bits) klo khi fk idx 0 0
      · simpa [hk] using avieBadIndexPairFromBounds_eq i k j dk (.bool bits) klo khi fk idx 1 1
      · simpa [hk] using avieBadIndexPairFromBounds_eq i k j dk (.bool bits) klo khi fk idx 0 1
  | bounds jlo jhi =>
      dsimp only
      unfold DomC.boundsFast
      have hk : (DomC.bounds jlo jhi).intKindB = true := rfl
      by_cases h : jhi < jlo
      · simp [h]
      · simp only [h, ↓reduceIte]
        simpa [hk] using avieBadIndexPairFromBounds_eq i k j dk (.bounds jlo jhi) klo khi fk idx jlo jhi
  | bitset lo words =>
      dsimp only
      unfold DomC.boundsFast
      have hk : (DomC.bitset lo words).intKindB = true := rfl
      by_cases h1 : words.size = 1
      · simp only [h1, ↓reduceDIte]
        by_cases hw : (words[0]'(by omega) == 0) = true
        · simp [hw]
        · simp only [hw, Bool.false_eq_true, ↓reduceIte]
          simpa [hk] using avieBadIndexPairFromBounds_eq i k j dk (.bitset lo words) klo khi fk idx
            (lo + ((lowestBit (words[0]'(by omega)) : Nat) : Int))
            (lo + ((highestBit (words[0]'(by omega)) : Nat) : Int))
      · simp only [h1, ↓reduceDIte]
        by_cases hfi : bitsetFirstNZ words 0 < words.size
        · simp only [hfi, ↓reduceDIte]
          by_cases hli : bitsetLastNZ words words.size < words.size
          · simp only [hli, ↓reduceDIte]
            simpa [hk] using avieBadIndexPairFromBounds_eq i k j dk (.bitset lo words) klo khi fk idx
              (lo + ((bitsetFirstNZ words 0 * 64 + lowestBit (words[bitsetFirstNZ words 0]'hfi) : Nat) : Int))
              (lo + ((bitsetLastNZ words words.size * 64 + highestBit (words[bitsetLastNZ words words.size]'hli) : Nat) : Int))
          · simp [hli]
        · simp [hfi]
  | boundsHoles lo hi holes =>
      unfold DomC.boundsFast
      dsimp only
      have hk : (DomC.boundsHoles lo hi holes).intKindB = true := rfl
      cases DomC.lo? (.boundsHoles lo hi holes) with
      | none => rfl
      | some jlo =>
          cases DomC.hi? (.boundsHoles lo hi holes) with
          | none => rfl
          | some jhi =>
              simpa [hk] using avieBadIndexPairFromBounds_eq i k j dk (.boundsHoles lo hi holes) klo khi fk idx jlo jhi
  | sparse values =>
      dsimp only
      unfold DomC.boundsFast
      have hk : (DomC.sparse values).intKindB = true := rfl
      by_cases h : 0 < values.size
      · simp only [h, ↓reduceDIte]
        simpa [hk] using avieBadIndexPairFromBounds_eq i k j dk (.sparse values) klo khi fk idx
          values[0] values[values.size - 1]
      · simp [h]

/-- `avieIndexPrunes` with the array table and hoisted result data. -/
def avieIndexPrunesFA (doms : Array DomC) (isa : Array Nat) (i k : Nat)
    (di dk : DomC) (bk : Option (Int × Int)) (fk : Option Value) :
    List (Literal × Clause) :=
  (intCandidates di).filterMap fun idx =>
    avieBadIndexPairFA doms isa i k dk bk fk idx

theorem avieIndexPrunesFA_eq (doms : Array DomC) (is : List Nat)
    (i k : Nat) (di dk : DomC) :
    avieIndexPrunesFA doms is.toArray i k di dk (intBounds dk) dk.fixedValue =
      avieIndexPrunes doms is i k di dk := by
  unfold avieIndexPrunesFA avieIndexPrunes
  congr 1
  funext idx
  exact avieBadIndexPairFA_eq doms is i k dk idx

/-- Zero-list, zero-box `avieIndexPrunesFA` using `domCandidatesFilterMapWith`
and unpacked `(dilo, dihi)` / `(klo, khi)`. -/
def avieIndexPrunesDirect (doms : Array DomC) (isa : Array Nat) (i k : Nat)
    (di dk : DomC) (dilo dihi klo khi : Int) (fk : Option Value) :
    List (Literal × Clause) :=
  domCandidatesFilterMapWith di dilo dihi fun idx =>
    match avieEntryA isa idx with
    | none => some (posNe i idx, [posNe i idx])
    | some j => avieBadIndexPairOfDirect i k j dk (doms.getD j DomC.empty) klo khi fk idx

theorem avieIndexPrunesDirect_eq (doms : Array DomC) (is : List Nat)
    (i k : Nat) (di dk : DomC) (dilo dihi klo khi : Int)
    (hbi : intBounds di = some (dilo, dihi)) (hbk : intBounds dk = some (klo, khi)) :
    avieIndexPrunesDirect doms is.toArray i k di dk dilo dihi klo khi dk.fixedValue =
      avieIndexPrunes doms is i k di dk := by
  rw [← avieIndexPrunesFA_eq doms is i k di dk, hbk]
  obtain ⟨hdilo, hdihi⟩ := intBounds_some_iff.mp hbi
  unfold avieIndexPrunesDirect avieIndexPrunesFA avieBadIndexPairFA
  rw [domCandidatesFilterMapWith_eq hdilo hdihi]
  congr 1; funext idx
  cases avieEntryA is.toArray idx with
  | none => rfl
  | some j => exact avieBadIndexPairOfDirect_eq i k j dk (doms.getD j DomC.empty) klo khi dk.fixedValue idx

/-! ### Bitset-window `avieNoSuppPrunesFA`

Instead of scanning every table slot `j ∈ is` for every candidate value
`w ∈ intCandidates dk` (`O(|dom(k)| × |is|)`), maintain the bitmask of
currently-unsupported values of `dk` over `[klo, khi]` (1 `UInt64` register
when `span ≤ 64`, or a small in-place `Array UInt64` of `≤ 65` words when
`span ≤ 4097`).  Each table slot clears its supported values via O(1) bitwise
word operations, exiting immediately as soon as all values are covered. -/

/-- Bitmask with the lowest `min len 64` bits set. -/
@[inline] def lowMask (len : Nat) : UInt64 :=
  if 64 ≤ len then ~~~(0 : UInt64)
  else ((1 : UInt64) <<< UInt64.ofNat len) - 1

/-- Bitmask with bits `a .. b` inclusive set (for `a ≤ b < 64`). -/
@[inline] def rangeMask (a b : Nat) : UInt64 :=
  lowMask (b - a + 1) <<< UInt64.ofNat a

/-- 64-bit window of `(.bounds jlo jhi).memIntView (wbase + r)` for `0 ≤ r < 64`. -/
@[inline] def boundsWindowWord (jlo jhi wbase : Int) : UInt64 :=
  if jhi < jlo || jhi < wbase || wbase + 63 < jlo then 0
  else
    let a := if jlo ≤ wbase then 0 else (jlo - wbase).toNat
    let b := if wbase + 63 ≤ jhi then 63 else (jhi - wbase).toNat
    rangeMask a b

/-- 64-bit window of `(.bitset jlo jwords).memIntView (wbase + r)` for `0 ≤ r < 64`. -/
@[inline] def bitsetWindowWord (jlo : Int) (jwords : Array UInt64) (wbase : Int) : UInt64 :=
  let off := wbase - jlo
  if 0 ≤ off then
    let start := off.toNat
    let q := start / 64
    let r := start % 64
    if r == 0 then jwords.getD q 0
    else (jwords.getD q 0 >>> UInt64.ofNat r) |||
      (jwords.getD (q + 1) 0 <<< UInt64.ofNat (64 - r))
  else if off + 64 ≤ 0 then 0
  else
    let shift := (-off).toNat
    jwords.getD 0 0 <<< UInt64.ofNat shift

/-- 64-bit window of `(.bool bits).memIntView (wbase + r)` for `0 ≤ r < 64`. -/
@[inline] def boolWindowWord (bits : UInt8) (wbase : Int) : UInt64 :=
  let m0 : UInt64 :=
    if wbase ≤ 0 && 0 ≤ wbase + 63 && (bits &&& 1) != 0 then u64bit (-wbase).toNat else 0
  let m1 : UInt64 :=
    if wbase ≤ 1 && 1 ≤ wbase + 63 && (bits &&& 2) != 0 then u64bit (1 - wbase).toNat else 0
  m0 ||| m1

/-- Sparse fallback: clear from `cur` every bit whose value is in `dj.memIntViewFast`. -/
def clearRemByMemGo (dj : DomC) (wbase : Int) (cur acc : UInt64) : UInt64 :=
  if h : cur == 0 then acc
  else
    let b := lowestBit cur
    let acc' := if dj.memIntViewFast (wbase + (b : Int)) then acc else (acc ||| u64bit b)
    clearRemByMemGo dj wbase (cur &&& (cur - 1)) acc'
termination_by cur.toNat
decreasing_by
  exact lowestBit_clear_lt (by intro heq; simp [heq] at h)

/-- Clear from `rem` all values in `[wbase, wbase + 63]` supported by `dj`. -/
@[inline] def clearRemWord (dj : DomC) (wbase : Int) (rem : UInt64) : UInt64 :=
  match dj with
  | .bounds jlo jhi => rem &&& ~~~(boundsWindowWord jlo jhi wbase)
  | .bitset jlo jwords => rem &&& ~~~(bitsetWindowWord jlo jwords wbase)
  | .bool bits => rem &&& ~~~(boolWindowWord bits wbase)
  | _ => clearRemByMemGo dj wbase rem 0

/-- Fallback word initialization for `.boundsHoles`/`.sparse` result domains. -/
def initRemByMemGo (dk : DomC) (wbase : Int) (i len : Nat) (acc : UInt64) : UInt64 :=
  if h : i < len then
    let acc' := if dk.memIntViewFast (wbase + (i : Int)) then acc ||| u64bit i else acc
    initRemByMemGo dk wbase (i + 1) len acc'
  else acc
termination_by len - i

/-- Initialize one 64-bit word of unsupported candidates of non-Boolean `dk`
    over `[wbase, wbase + len - 1]` (with `len ≤ 64`). -/
@[inline] def initRemWord (dk : DomC) (wbase : Int) (len : Nat) : UInt64 :=
  let mask := lowMask len
  match dk with
  | .bounds lo hi => mask &&& boundsWindowWord lo hi wbase
  | .bitset lo words => mask &&& bitsetWindowWord lo words wbase
  | _ => initRemByMemGo dk wbase 0 len 0

/-- Initialize the multi-word remaining mask for `[klo, klo + span - 1]`. -/
def initRemMultiGo (dk : DomC) (klo : Int) (span nwords wi : Nat)
    (acc : Array UInt64) : Array UInt64 :=
  if h : wi < nwords then
    let off := wi * 64
    let len := min 64 (span - off)
    let w := initRemWord dk (klo + (off : Int)) len
    initRemMultiGo dk klo span nwords (wi + 1) (acc.push w)
  else acc
termination_by nwords - wi

def initRemMulti (dk : DomC) (klo : Int) (span : Nat) : Array UInt64 :=
  let nwords := (span + 63) / 64
  initRemMultiGo dk klo span nwords 0 (Array.mkEmpty nwords)

/-- Clear supported values across `isa` for the 1-word (`span ≤ 64`) case,
    exiting as soon as `rem == 0`. -/
def clearRem1WordGo (doms : Array DomC) (isa : Array Nat) (klo : Int)
    (idx : Nat) (rem : UInt64) : UInt64 :=
  if rem == 0 then 0
  else if h : idx < isa.size then
    let rem' := clearRemWord (doms.getD isa[idx] DomC.empty) klo rem
    clearRem1WordGo doms isa klo (idx + 1) rem'
  else rem
termination_by isa.size - idx

/-- Count nonzero words in `rem` starting at `i`. -/
def countNZGo (rem : Array UInt64) (i acc : Nat) : Nat :=
  if h : i < rem.size then
    countNZGo rem (i + 1) (if rem[i] == 0 then acc else acc + 1)
  else acc
termination_by rem.size - i

/-- Clear supported values of `dj` over words `[wi, min stop rem.size)` while
    maintaining the exact count `live` of nonzero words in `rem`. -/
def clearRemRangeGo (dj : DomC) (klo : Int) (wi stop : Nat)
    (rem : Array UInt64) (live : Nat) : Array UInt64 × Nat :=
  if live == 0 then (rem, 0)
  else if h1 : wi < stop then
    if h2 : wi < rem.size then
      let w := rem[wi]
      if w == 0 then
        clearRemRangeGo dj klo (wi + 1) stop rem live
      else
        let w' := clearRemWord dj (klo + ((wi * 64 : Nat) : Int)) w
        if w' == w then
          clearRemRangeGo dj klo (wi + 1) stop rem live
        else
          let live' := if w' == 0 then live - 1 else live
          clearRemRangeGo dj klo (wi + 1) stop (rem.set wi w') live'
    else (rem, live)
  else (rem, live)
termination_by stop - wi

/-- Specialized range pass for `.bounds jlo jhi` avoiding per-word `DomC` dispatch
    and fast-clearing fully-covered words to `0`. -/
def clearRemBoundsRangeGo (jlo jhi klo : Int) (wi stop : Nat)
    (rem : Array UInt64) (live : Nat) : Array UInt64 × Nat :=
  if live == 0 then (rem, 0)
  else if h1 : wi < stop then
    if h2 : wi < rem.size then
      let w := rem[wi]
      if w == 0 then
        clearRemBoundsRangeGo jlo jhi klo (wi + 1) stop rem live
      else
        let wbase := klo + ((wi * 64 : Nat) : Int)
        let w' :=
          if jlo ≤ wbase && wbase + 63 ≤ jhi then 0
          else w &&& ~~~(boundsWindowWord jlo jhi wbase)
        if w' == w then
          clearRemBoundsRangeGo jlo jhi klo (wi + 1) stop rem live
        else
          let live' := if w' == 0 then live - 1 else live
          clearRemBoundsRangeGo jlo jhi klo (wi + 1) stop (rem.set wi w') live'
    else (rem, live)
  else (rem, live)
termination_by stop - wi

/-- Specialized range pass for aligned `.bitset jlo jwords` (`jlo == klo`):
    zero `Int` arithmetic, zero bit-shifts, direct wordwise `w &&& ~~~jwords[wi]`. -/
def clearRemBitsetAlignedGo (jwords : Array UInt64) (wi stop : Nat)
    (rem : Array UInt64) (live : Nat) : Array UInt64 × Nat :=
  if live == 0 then (rem, 0)
  else if h1 : wi < stop then
    if h2 : wi < rem.size then
      if h3 : wi < jwords.size then
        let w := rem[wi]
        if w == 0 then
          clearRemBitsetAlignedGo jwords (wi + 1) stop rem live
        else
          let jw := jwords[wi]
          let w' := w &&& ~~~jw
          if w' == w then
            clearRemBitsetAlignedGo jwords (wi + 1) stop rem live
          else
            let live' := if w' == 0 then live - 1 else live
            clearRemBitsetAlignedGo jwords (wi + 1) stop (rem.set wi w') live'
      else (rem, live)
    else (rem, live)
  else (rem, live)
termination_by stop - wi

/-- Range-clipped single-slot multi-word pass: skips non-overlapping slots in O(1)
    and visits only words overlapping `dj`'s support. -/
@[inline] def clearRemMultiSlot (dj : DomC) (klo : Int)
    (rem : Array UInt64) (live : Nat) : Array UInt64 × Nat :=
  match dj with
  | .bounds jlo jhi =>
      if jhi < jlo || jhi < klo then (rem, live)
      else
        let startWi := if jlo ≤ klo then 0 else ((jlo - klo).toNat) / 64
        if rem.size ≤ startWi then (rem, live)
        else
          let stopWi := min rem.size (((jhi - klo).toNat) / 64 + 1)
          clearRemBoundsRangeGo jlo jhi klo startWi stopWi rem live
  | .bitset jlo jwords =>
      if jwords.isEmpty then (rem, live)
      else if jlo == klo then
        let stopWi := min rem.size jwords.size
        clearRemBitsetAlignedGo jwords 0 stopWi rem live
      else if jlo + ((jwords.size * 64 : Nat) : Int) ≤ klo then (rem, live)
      else
        let startWi := if jlo ≤ klo then 0 else ((jlo - klo).toNat) / 64
        if rem.size ≤ startWi then (rem, live)
        else
          let stopWi := min rem.size
            (((jlo + ((jwords.size * 64 : Nat) : Int) - 1 - klo).toNat) / 64 + 1)
          clearRemRangeGo dj klo startWi stopWi rem live
  | .bool bits =>
      if (bits &&& 3) == 0 || 1 < klo then (rem, live)
      else
        let startWi := if 0 ≤ klo then 0 else ((0 - klo).toNat) / 64
        if rem.size ≤ startWi then (rem, live)
        else
          let stopWi := min rem.size (((1 - klo).toNat) / 64 + 1)
          clearRemRangeGo dj klo startWi stopWi rem live
  | _ => clearRemRangeGo dj klo 0 rem.size rem live

/-- Clear supported values across `isa` for the multi-word (`64 < span ≤ 4097`) case,
    exiting immediately once `live == 0` (every word is `0`). -/
def clearRemMultiGo (doms : Array DomC) (isa : Array Nat) (klo : Int)
    (idx : Nat) (rem : Array UInt64) (live : Nat) : Array UInt64 :=
  if live == 0 then #[]
  else if h : idx < isa.size then
    let dj := doms.getD isa[idx] DomC.empty
    let res := clearRemMultiSlot dj klo rem live
    clearRemMultiGo doms isa klo (idx + 1) res.1 res.2
  else rem
termination_by isa.size - idx

/-- Build `is.map (fun j => negNe j w)` backward directly from `isa`. -/
def avieNegNeReasonGo (isa : Array Nat) (w : Int) :
    (i : Nat) → i ≤ isa.size → List Literal → List Literal
  | 0, _, acc => acc
  | j + 1, h, acc =>
      avieNegNeReasonGo isa w j (by omega) (negNe (isa[j]'(by omega)) w :: acc)

/-- Emit unsupported-value prunes for the set bits of one word (accumulated in reverse). -/
def emitWordPrunesGo (isa : Array Nat) (k : Nat) (wbase : Int) (rem : UInt64)
    (acc : List (Literal × Clause)) : List (Literal × Clause) :=
  if h : rem == 0 then acc
  else
    let b := lowestBit rem
    let w := wbase + (b : Int)
    let pr := (posNe k w, posNe k w :: avieNegNeReasonGo isa w isa.size (Nat.le_refl _) [])
    emitWordPrunesGo isa k wbase (rem &&& (rem - 1)) (pr :: acc)
termination_by rem.toNat
decreasing_by
  exact lowestBit_clear_lt (by intro heq; simp [heq] at h)

/-- Emit unsupported-value prunes across all words of `rem` (accumulated in reverse). -/
def emitMultiPrunesGo (isa : Array Nat) (k : Nat) (klo : Int) (rem : Array UInt64)
    (wi : Nat) (acc : List (Literal × Clause)) : List (Literal × Clause) :=
  if h : wi < rem.size then
    let w := rem[wi]
    let acc' := if w == 0 then acc
      else emitWordPrunesGo isa k (klo + ((wi * 64 : Nat) : Int)) w acc
    emitMultiPrunesGo isa k klo rem (wi + 1) acc'
  else acc
termination_by rem.size - wi

/-- Bitset-window fast twin of `avieNoSuppPrunes`. -/
def avieNoSuppPrunesFA (doms : Array DomC) (isa : Array Nat) (k : Nat)
    (dk : DomC) (bk : Option (Int × Int)) (fk : Option Value) :
    List (Literal × Clause) :=
  match fk with
  | some _ => []
  | none =>
      match dk with
      | .bool _ => []
      | _ =>
          match bk with
          | none => []
          | some (klo, khi) =>
              if khi - klo + 1 > 4097 || khi < klo then []
              else
                let span := (khi - klo + 1).toNat
                if span ≤ 64 then
                  let rem0 := initRemWord dk klo span
                  let rem := clearRem1WordGo doms isa klo 0 rem0
                  if rem == 0 then []
                  else (emitWordPrunesGo isa k klo rem []).reverse
                else
                  let rem0 := initRemMulti dk klo span
                  let live0 := countNZGo rem0 0 0
                  let rem := clearRemMultiGo doms isa klo 0 rem0 live0
                  if rem.isEmpty then []
                  else (emitMultiPrunesGo isa k klo rem 0 []).reverse

/-! #### Bitwise proofs for `avieNoSuppPrunesFA` -/

private theorem uint64_shiftLeft_testBit (x : UInt64) {s r : Nat}
    (hs : s < 64) (hr : r < 64) :
    (x <<< UInt64.ofNat s).toNat.testBit r =
      if r < s then false else x.toNat.testBit (r - s) := by
  rw [UInt64.toNat_shiftLeft]
  have hof : (UInt64.ofNat s).toNat % 64 = s := by
    rw [UInt64.toNat_ofNat']
    have hlt : s < UInt64.size := by change s < 2 ^ 64; omega
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hs]
  rw [hof]
  change ((x.toNat <<< s) % 2 ^ 64).testBit r = _
  rw [Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and, Nat.testBit_shiftLeft]
  by_cases hrs : r < s
  · simp [hrs, show ¬ s ≤ r by omega]
  · simp [hrs, show s ≤ r by omega]

private theorem uint64_shiftRight_testBit (x : UInt64) {s r : Nat}
    (hs : s < 64) (hr : r < 64) :
    (x >>> UInt64.ofNat s).toNat.testBit r =
      if r + s < 64 then x.toNat.testBit (r + s) else false := by
  rw [UInt64.toNat_shiftRight]
  have hof : (UInt64.ofNat s).toNat % 64 = s := by
    rw [UInt64.toNat_ofNat']
    have hlt : s < UInt64.size := by change s < 2 ^ 64; omega
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hs]
  rw [hof, Nat.testBit_shiftRight]
  by_cases hlt : r + s < 64
  · rw [if_pos hlt, Nat.add_comm]
  · simp only [hlt, ↓reduceIte]
    apply Nat.testBit_lt_two_pow
    have hx : x.toNat < 2 ^ 64 := UInt64.toNat_lt_size x
    exact Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

private theorem uint64_complement_testBit (y : UInt64) {r : Nat} (hr : r < 64) :
    (~~~y).toNat.testBit r = !(y.toNat.testBit r) := by
  have hto : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by
    have hbv : (~~~y).toBitVec = ~~~y.toBitVec := rfl
    change (~~~y).toBitVec.toNat = _
    rw [hbv, BitVec.toNat_not]
    rfl
  rw [hto]
  have hsub : 2 ^ 64 - 1 - y.toNat = 2 ^ 64 - (y.toNat + 1) := by omega
  rw [hsub]
  have hy : y.toNat < 2 ^ 64 := UInt64.toNat_lt_size y
  have h := Nat.testBit_two_pow_sub_succ (n := 64) (x := y.toNat) hy r
  rw [h]
  simp [hr]

private theorem uint64_and_not_testBit (x y : UInt64) {r : Nat} (hr : r < 64) :
    (x &&& ~~~y).toNat.testBit r = (x.toNat.testBit r && !(y.toNat.testBit r)) := by
  rw [UInt64.toNat_and, Nat.testBit_and, uint64_complement_testBit y hr]

private theorem lowMask_testBit (len : Nat) {r : Nat} (hr : r < 64) :
    (lowMask len).toNat.testBit r = decide (r < len) := by
  unfold lowMask
  by_cases h64 : 64 ≤ len
  · simp only [h64, ↓reduceIte]
    rw [uint64_complement_testBit 0 hr]
    simp [show r < len by omega]
  · simp only [h64, ↓reduceIte]
    have hlen : len < 64 := by omega
    have hpow : ((1 : UInt64) <<< UInt64.ofNat len).toNat = 2 ^ len := by
      rw [UInt64.toNat_shiftLeft, UInt64.toNat_one]
      have hof : (UInt64.ofNat len).toNat % 64 = len := by
        rw [UInt64.toNat_ofNat']
        have hlt : len < UInt64.size := by change len < 2 ^ 64; omega
        rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlen]
      rw [hof, Nat.one_shiftLeft]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hlen)
    have h1le : 1 ≤ ((1 : UInt64) <<< UInt64.ofNat len).toNat := by
      rw [hpow]; exact Nat.one_le_two_pow
    have hsub : (((1 : UInt64) <<< UInt64.ofNat len) - 1).toNat = 2 ^ len - 1 := by
      rw [UInt64.toNat_sub_of_le]
      · rw [hpow]; rfl
      · exact UInt64.le_iff_toNat_le.mpr (by simpa using h1le)
    rw [hsub, Nat.testBit_two_pow_sub_one]

private theorem rangeMask_testBit {a b r : Nat} (hab : a ≤ b) (hb : b < 64) (hr : r < 64) :
    (rangeMask a b).toNat.testBit r = decide (a ≤ r ∧ r ≤ b) := by
  unfold rangeMask
  rw [uint64_shiftLeft_testBit _ (by omega) hr]
  by_cases hra : r < a
  · simp [hra, show ¬ (a ≤ r ∧ r ≤ b) by omega]
  · simp only [hra, ↓reduceIte]
    rw [lowMask_testBit _ (by omega)]
    by_cases hrb : r ≤ b <;> simp [show a ≤ r by omega, hrb, show (r - a < b - a + 1) ↔ r ≤ b by omega]

private theorem boundsWindowWord_testBit (jlo jhi wbase : Int) {r : Nat} (hr : r < 64) :
    (boundsWindowWord jlo jhi wbase).toNat.testBit r =
      (DomC.bounds jlo jhi).memIntView (wbase + (r : Int)) := by
  unfold boundsWindowWord
  change _ = (decide (jlo ≤ wbase + (r : Int)) && decide (wbase + (r : Int) ≤ jhi))
  by_cases hout : (jhi < jlo || jhi < wbase || wbase + 63 < jlo) = true
  · simp only [hout, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hout
    have hfalse : ¬ (jlo ≤ wbase + (r : Int) ∧ wbase + (r : Int) ≤ jhi) := by omega
    by_cases h1 : jlo ≤ wbase + (r : Int)
    · have h2 : ¬ wbase + (r : Int) ≤ jhi := by omega
      simp [h1, h2]
    · simp [h1]
  · simp only [hout, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hout
    let a := if jlo ≤ wbase then 0 else (jlo - wbase).toNat
    let b := if wbase + 63 ≤ jhi then 63 else (jhi - wbase).toNat
    have ha_le_b : a ≤ b := by dsimp only [a, b]; split <;> split <;> omega
    have hb64 : b < 64 := by dsimp only [b]; split <;> omega
    rw [rangeMask_testBit ha_le_b hb64 hr]
    have hiff : (a ≤ r ∧ r ≤ b) ↔ (jlo ≤ wbase + (r : Int) ∧ wbase + (r : Int) ≤ jhi) := by
      dsimp only [a, b]; split <;> split <;> omega
    by_cases h1 : jlo ≤ wbase + (r : Int) ∧ wbase + (r : Int) ≤ jhi
    · simp [hiff.mpr h1, h1.1, h1.2]
    · have hn : ¬ (a ≤ r ∧ r ≤ b) := fun h => h1 (hiff.mp h)
      by_cases hlo : jlo ≤ wbase + (r : Int)
      · have hhi : ¬ wbase + (r : Int) ≤ jhi := fun hh => h1 ⟨hlo, hh⟩
        simp [hn, hlo, hhi]
      · simp [hn, hlo]

private theorem bitsetMem_getD_eq (jwords : Array UInt64) (q k : Nat) (hk : k < 64) :
    (jwords.getD q 0).toNat.testBit k = bitsetMem jwords (q * 64 + k) := by
  have hdiv : (q * 64 + k) / 64 = q := by omega
  have hmod : (q * 64 + k) % 64 = k := by omega
  by_cases hq : q < jwords.size
  · have hget : jwords.getD q 0 = jwords[q] := by simp [Array.getD, hq]
    rw [hget]
    cases hb : (jwords[q]).toNat.testBit k with
    | true =>
        symm; rw [bitsetMem_eq_true_iff]
        exact ⟨jwords[q], by rw [hdiv, Array.getElem?_eq_getElem hq], by rw [hmod]; exact hb⟩
    | false =>
        symm; rw [bitsetMem_eq_false_iff]
        intro w hw
        rw [hdiv, Array.getElem?_eq_getElem hq] at hw
        obtain rfl := Option.some.inj hw
        rwa [hmod]
  · have hget : jwords.getD q 0 = 0 := by simp [Array.getD, hq]
    rw [hget]
    simp only [UInt64.toNat_zero, Nat.zero_testBit]
    symm; rw [bitsetMem_eq_false_iff]
    intro w hw
    rw [hdiv, Array.getElem?_eq_none (by omega)] at hw
    cases hw

private theorem bitsetWindowWord_testBit (jlo : Int) (jwords : Array UInt64) (wbase : Int)
    {b : Nat} (hb : b < 64) :
    (bitsetWindowWord jlo jwords wbase).toNat.testBit b =
      (DomC.bitset jlo jwords).memIntView (wbase + (b : Int)) := by
  unfold bitsetWindowWord
  change _ = (if wbase + (b : Int) - jlo < 0 then false
    else bitsetMem jwords (wbase + (b : Int) - jlo).toNat)
  by_cases hoff : 0 ≤ wbase - jlo
  · simp only [hoff, ↓reduceIte]
    have hnn : ¬ wbase + (b : Int) - jlo < 0 := by omega
    rw [ite_eq_right hnn]
    let start := (wbase - jlo).toNat
    have hto : (wbase + (b : Int) - jlo).toNat = start + b := by dsimp [start]; omega
    rw [hto]
    let q := start / 64
    let r := start % 64
    have hqr : q * 64 + r = start := by dsimp [q, r]; omega
    by_cases hr0 : r = 0
    · have hrb : ((wbase - jlo).toNat % 64 == 0) = true := by simpa [r, start] using hr0
      simp only [hrb, ↓reduceIte]
      have hs : start + b = q * 64 + b := by omega
      rw [hs, bitsetMem_getD_eq jwords q b hb]
    · have hrb : ((wbase - jlo).toNat % 64 == 0) = false := beq_false_of_ne hr0
      simp only [hrb, Bool.false_eq_true, ↓reduceIte]
      have hr64 : r < 64 := Nat.mod_lt _ (by omega)
      have h64r : 64 - r < 64 := by omega
      rw [UInt64.toNat_or, Nat.testBit_or,
        uint64_shiftRight_testBit _ hr64 hb,
        uint64_shiftLeft_testBit _ h64r hb]
      by_cases hbr : b + r < 64
      · have hblt : b < 64 - r := by omega
        simp only [hbr, hblt, ↓reduceIte, Bool.or_false]
        have hs : start + b = q * 64 + (b + r) := by omega
        rw [hs, bitsetMem_getD_eq jwords q (b + r) hbr]
      · have hblt : ¬ b < 64 - r := by omega
        simp only [hbr, hblt, ↓reduceIte, Bool.false_or]
        have hidx : b - (64 - r) < 64 := by omega
        have hs : start + b = (q + 1) * 64 + (b - (64 - r)) := by omega
        rw [hs, bitsetMem_getD_eq jwords (q + 1) (b - (64 - r)) hidx]
  · simp only [hoff, ↓reduceIte]
    by_cases hfar : wbase - jlo + 64 ≤ 0
    · simp only [hfar, ↓reduceIte]
      have hneg : wbase + (b : Int) - jlo < 0 := by omega
      rw [if_pos hneg]; simp
    · simp only [hfar, ↓reduceIte]
      let shift := (-(wbase - jlo)).toNat
      have hsh64 : shift < 64 := by dsimp [shift]; omega
      rw [uint64_shiftLeft_testBit _ hsh64 hb]
      by_cases hbs : b < shift
      · simp only [hbs, ↓reduceIte]
        have hneg : wbase + (b : Int) - jlo < 0 := by dsimp [shift] at hbs; omega
        rw [if_pos hneg]
      · simp only [hbs, ↓reduceIte]
        have hnn : ¬ wbase + (b : Int) - jlo < 0 := by dsimp [shift] at hbs; omega
        rw [if_neg hnn]
        have hto : (wbase + (b : Int) - jlo).toNat = 0 * 64 + (b - shift) := by
          dsimp [shift] at hbs ⊢; omega
        rw [hto, bitsetMem_getD_eq jwords 0 (b - shift) (by omega)]

private theorem boolWindowWord_testBit (bits : UInt8) (wbase : Int) {r : Nat} (hr : r < 64) :
    (boolWindowWord bits wbase).toNat.testBit r =
      (DomC.bool bits).memIntView (wbase + (r : Int)) := by
  unfold boolWindowWord
  rw [DomC.memIntViewFast_eq]
  unfold DomC.memIntViewFast
  rw [UInt64.toNat_or, Nat.testBit_or]
  have hm0 : (if wbase ≤ 0 && 0 ≤ wbase + 63 && (bits &&& 1) != 0
      then u64bit (-wbase).toNat else 0).toNat.testBit r =
      (decide (wbase + (r : Int) = 0) && ((bits &&& 1) != 0)) := by
    by_cases hc : (wbase ≤ 0 && 0 ≤ wbase + 63 && (bits &&& 1) != 0) = true
    · simp only [hc, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hlt : (-wbase).toNat < 64 := by omega
      rw [u64bit_toNat hlt, Nat.testBit_two_pow]
      by_cases heq : wbase + (r : Int) = 0
      · simp [heq, hc.2, show (-wbase).toNat = r by omega]
      · simp [heq, show (-wbase).toNat ≠ r by omega]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_zero, Nat.zero_testBit]
      by_cases heq : wbase + (r : Int) = 0
      · have hb1 : ((bits &&& 1) != 0) = false := by
          cases h : ((bits &&& 1) != 0) with
          | false => rfl
          | true =>
              exfalso; apply hc
              simp [h, show wbase ≤ 0 by omega, show (0 : Int) ≤ wbase + 63 by omega]
        simp [heq, hb1]
      · simp [heq]
  have hm1 : (if wbase ≤ 1 && 1 ≤ wbase + 63 && (bits &&& 2) != 0
      then u64bit (1 - wbase).toNat else 0).toNat.testBit r =
      (decide (wbase + (r : Int) = 1) && ((bits &&& 2) != 0)) := by
    by_cases hc : (wbase ≤ 1 && 1 ≤ wbase + 63 && (bits &&& 2) != 0) = true
    · simp only [hc, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hlt : (1 - wbase).toNat < 64 := by omega
      rw [u64bit_toNat hlt, Nat.testBit_two_pow]
      by_cases heq : wbase + (r : Int) = 1
      · simp [heq, hc.2, show (1 - wbase).toNat = r by omega]
      · simp [heq, show (1 - wbase).toNat ≠ r by omega]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_zero, Nat.zero_testBit]
      by_cases heq : wbase + (r : Int) = 1
      · have hb2 : ((bits &&& 2) != 0) = false := by
          cases h : ((bits &&& 2) != 0) with
          | false => rfl
          | true =>
              exfalso; apply hc
              simp [h, show wbase ≤ 1 by omega, show (1 : Int) ≤ wbase + 63 by omega]
        simp [heq, hb2]
      · simp [heq]
  rw [hm0, hm1]
  by_cases h0 : wbase + (r : Int) = 0
  · have h1 : wbase + (r : Int) ≠ 1 := by omega
    simp [h0, h1]
  · by_cases h1 : wbase + (r : Int) = 1
    · simp [h0, h1]
    · simp [h0, h1]

private theorem clearRemByMemGo_testBit (dj : DomC) (wbase : Int) :
    ∀ (m : Nat) (cur acc : UInt64), cur.toNat = m →
      ∀ b, b < 64 →
        (clearRemByMemGo dj wbase cur acc).toNat.testBit b =
          (acc.toNat.testBit b || (cur.toNat.testBit b && !(dj.memIntView (wbase + (b : Int))))) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
      intro cur acc hm b hb
      by_cases hcur : cur = 0
      · subst hcur
        rw [clearRemByMemGo, dif_pos (by rfl)]
        simp
      · have hne : (cur == 0) = false := beq_false_of_ne hcur
        rw [clearRemByMemGo, dif_neg (by simp [hne])]
        dsimp only
        rw [ih (cur &&& (cur - 1)).toNat (by rw [← hm]; exact lowestBit_clear_lt hcur)
          (cur &&& (cur - 1)) _ rfl b hb]
        rw [lowestBit_clear_testBit hcur hb]
        obtain ⟨hlb64, hlbBit, hlbMin⟩ := lowestBit_spec (w := cur) hcur
        rw [← DomC.memIntViewFast_eq]
        by_cases hblb : b = lowestBit cur
        · subst hblb
          simp only [Nat.le_refl, ↓reduceIte, Bool.false_and, Bool.or_false, hlbBit, Bool.true_and]
          cases hm' : dj.memIntView (wbase + (lowestBit cur : Int)) with
          | true => simp
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, UInt64.toNat_or, Nat.testBit_or,
                u64bit_toNat hlb64, Nat.testBit_two_pow, decide_true, Bool.or_true, Bool.not_false]
        · have hnotbit : (u64bit (lowestBit cur)).toNat.testBit b = false := by
            rw [u64bit_toNat hlb64, Nat.testBit_two_pow]
            simp [show lowestBit cur ≠ b by omega]
          have hacc' : (if dj.memIntView (wbase + (lowestBit cur : Int)) = true then acc
              else acc ||| u64bit (lowestBit cur)).toNat.testBit b = acc.toNat.testBit b := by
            split
            · rfl
            · rw [UInt64.toNat_or, Nat.testBit_or, hnotbit, Bool.or_false]
          rw [hacc']
          by_cases hle : b ≤ lowestBit cur
          · have hlt : b < lowestBit cur := by omega
            have hcf : cur.toNat.testBit b = false := by
              cases hc : cur.toNat.testBit b with
              | false => rfl
              | true => have := hlbMin b hb hc; omega
            simp [hle, hcf]
          · simp [hle]

private theorem clearRemWord_testBit (dj : DomC) (wbase : Int) (rem : UInt64)
    {b : Nat} (hb : b < 64) :
    (clearRemWord dj wbase rem).toNat.testBit b =
      (rem.toNat.testBit b && !(dj.memIntView (wbase + (b : Int)))) := by
  cases dj with
  | bounds jlo jhi =>
      unfold clearRemWord
      rw [uint64_and_not_testBit _ _ hb, boundsWindowWord_testBit jlo jhi wbase hb]
  | bitset jlo jwords =>
      unfold clearRemWord
      rw [uint64_and_not_testBit _ _ hb, bitsetWindowWord_testBit jlo jwords wbase hb]
  | bool bits =>
      unfold clearRemWord
      rw [uint64_and_not_testBit _ _ hb, boolWindowWord_testBit bits wbase hb]
  | boundsHoles jlo jhi holes =>
      unfold clearRemWord
      rw [clearRemByMemGo_testBit _ wbase rem.toNat rem 0 rfl b hb]
      simp
  | sparse values =>
      unfold clearRemWord
      rw [clearRemByMemGo_testBit _ wbase rem.toNat rem 0 rfl b hb]
      simp

private theorem initRemByMemGo_testBit (dk : DomC) (wbase : Int) (len : Nat) (hlen : len ≤ 64) :
    ∀ k i acc, len - i = k → i ≤ len →
      ∀ b, b < 64 →
        (initRemByMemGo dk wbase i len acc).toNat.testBit b =
          (acc.toNat.testBit b ||
            (decide (i ≤ b ∧ b < len) && dk.memIntView (wbase + (b : Int)))) := by
  intro k
  induction k with
  | zero =>
      intro i acc hk hle b hb
      rw [initRemByMemGo, dite_eq_right (by omega)]
      simp [show ¬ (i ≤ b ∧ b < len) by omega]
  | succ k ih =>
      intro i acc hk hle b hb
      have hi : i < len := by omega
      have hi64 : i < 64 := by omega
      rw [initRemByMemGo, dite_eq_left hi]
      dsimp only
      rw [ih (i + 1) _ (by omega) (by omega) b hb, ← DomC.memIntViewFast_eq]
      by_cases hbi : b = i
      · subst hbi
        simp only [show ¬ (b + 1 ≤ b ∧ b < len) by omega, decide_false, Bool.false_and,
          Bool.or_false, show b ≤ b ∧ b < len by omega, decide_true, Bool.true_and]
        cases hm : dk.memIntView (wbase + (b : Int)) with
        | false => simp
        | true =>
            simp [UInt64.toNat_or, Nat.testBit_or, u64bit_toNat hi64, Nat.testBit_two_pow]
      · have hnot : (u64bit i).toNat.testBit b = false := by
          rw [u64bit_toNat hi64, Nat.testBit_two_pow]
          simp [show i ≠ b by omega]
        have hacc' : (if dk.memIntView (wbase + (i : Int)) = true then acc ||| u64bit i
            else acc).toNat.testBit b = acc.toNat.testBit b := by
          split
          · rw [UInt64.toNat_or, Nat.testBit_or, hnot, Bool.or_false]
          · rfl
        rw [hacc']
        have hiff : (i + 1 ≤ b ∧ b < len) ↔ (i ≤ b ∧ b < len) := by omega
        by_cases hc : i ≤ b ∧ b < len
        · simp [hc, hiff.mpr hc]
        · simp [hc, show ¬ (i + 1 ≤ b ∧ b < len) from fun h => hc (hiff.mp h)]

private theorem initRemWord_testBit {dk : DomC} (hnb : ∀ bits, dk ≠ .bool bits)
    (wbase : Int) {len : Nat} (hlen : len ≤ 64) {b : Nat} (hb : b < 64) :
    (initRemWord dk wbase len).toNat.testBit b =
      (decide (b < len) && dk.mem (.int (wbase + (b : Int)))) := by
  have hmv : dk.memIntView (wbase + (b : Int)) = dk.mem (.int (wbase + (b : Int))) := by
    cases dk with
    | bool bits => exact (hnb bits rfl).elim
    | bounds _ _ => rfl
    | bitset _ _ => rfl
    | boundsHoles _ _ _ => rfl
    | sparse _ => rfl
  rw [← hmv]
  cases dk with
  | bool bits => exact (hnb bits rfl).elim
  | bounds lo hi =>
      unfold initRemWord
      rw [UInt64.toNat_and, Nat.testBit_and, lowMask_testBit len hb,
        boundsWindowWord_testBit lo hi wbase hb]
  | bitset lo words =>
      unfold initRemWord
      rw [UInt64.toNat_and, Nat.testBit_and, lowMask_testBit len hb,
        bitsetWindowWord_testBit lo words wbase hb]
  | boundsHoles lo hi holes =>
      unfold initRemWord
      rw [initRemByMemGo_testBit _ wbase len hlen len 0 0 (by omega) (by omega) b hb]
      simp
  | sparse values =>
      unfold initRemWord
      rw [initRemByMemGo_testBit _ wbase len hlen len 0 0 (by omega) (by omega) b hb]
      simp

private theorem initRemMultiGo_spec {dk : DomC} (hnb : ∀ bits, dk ≠ .bool bits)
    (klo : Int) (span nwords : Nat) (hcov : span ≤ nwords * 64) :
    ∀ k wi (acc : Array UInt64), nwords - wi = k → wi ≤ nwords → (hsz : acc.size = wi) →
      (∀ q (hq : q < wi), ∀ b, b < 64 →
        (acc[q]'(hsz ▸ hq)).toNat.testBit b =
          (decide (q * 64 + b < span) && dk.mem (.int (klo + ((q * 64 + b : Nat) : Int))))) →
      ∃ hres : (initRemMultiGo dk klo span nwords wi acc).size = nwords,
      (∀ q (hq : q < nwords), ∀ b, b < 64 →
        ((initRemMultiGo dk klo span nwords wi acc)[q]'(hres.symm ▸ hq)).toNat.testBit b =
          (decide (q * 64 + b < span) && dk.mem (.int (klo + ((q * 64 + b : Nat) : Int))))) := by
  intro k
  induction k with
  | zero =>
      intro wi acc hk hle hsz hinv
      have hwi : wi = nwords := by omega
      have hdone : initRemMultiGo dk klo span nwords wi acc = acc := by
        rw [initRemMultiGo, dite_eq_right (by omega)]
      refine ⟨by rw [hdone]; omega, fun q hq b hb => ?_⟩
      simp only [hdone]
      exact hinv q (by omega) b hb
  | succ k ih =>
      intro wi acc hk hle hsz hinv
      have hwi : wi < nwords := by omega
      have hstep : initRemMultiGo dk klo span nwords wi acc =
          initRemMultiGo dk klo span nwords (wi + 1)
            (acc.push (initRemWord dk (klo + ((wi * 64 : Nat) : Int)) (min 64 (span - wi * 64)))) := by
        rw [initRemMultiGo, dite_eq_left hwi]
      simp only [hstep]
      have hsz' : (acc.push (initRemWord dk (klo + ((wi * 64 : Nat) : Int))
          (min 64 (span - wi * 64)))).size = wi + 1 := by simp [hsz]
      have hinv' : ∀ q (hq : q < wi + 1), ∀ b, b < 64 →
          ((acc.push (initRemWord dk (klo + ((wi * 64 : Nat) : Int))
            (min 64 (span - wi * 64))))[q]'(hsz'.symm ▸ hq)).toNat.testBit b =
          (decide (q * 64 + b < span) && dk.mem (.int (klo + ((q * 64 + b : Nat) : Int)))) := by
        intro q hq b hb
        by_cases hqwi : q < wi
        · rw [Array.getElem_push_lt (by omega)]
          exact hinv q hqwi b hb
        · have hqe : q = wi := by omega
          subst hqe
          have hget : (acc.push (initRemWord dk (klo + ((q * 64 : Nat) : Int))
              (min 64 (span - q * 64))))[q]'(hsz'.symm ▸ hq) =
              initRemWord dk (klo + ((q * 64 : Nat) : Int)) (min 64 (span - q * 64)) := by
            have hidx : q = acc.size := by omega
            subst hidx
            exact Array.getElem_push_eq
          rw [hget, initRemWord_testBit hnb _ (Nat.min_le_left _ _) hb]
          have hadd : klo + ((q * 64 : Nat) : Int) + (b : Int) =
              klo + ((q * 64 + b : Nat) : Int) := by omega
          rw [hadd]
          have hlt_iff : b < min 64 (span - q * 64) ↔ q * 64 + b < span := by omega
          by_cases hlt : q * 64 + b < span
          · simp [hlt, hlt_iff.mpr hlt]
          · simp [hlt, show ¬ b < min 64 (span - q * 64) from fun h => hlt (hlt_iff.mp h)]
      exact ih (wi + 1) _ (by omega) (by omega) hsz' hinv'

private theorem bitsetMem_initRemMulti {dk : DomC} (hnb : ∀ bits, dk ≠ .bool bits)
    (klo : Int) (span n : Nat) :
    bitsetMem (initRemMulti dk klo span) n =
      (decide (n < span) && dk.mem (.int (klo + (n : Int)))) := by
  unfold initRemMulti
  have hcov : span ≤ (span + 63) / 64 * 64 := by omega
  obtain ⟨hsz, hbits⟩ := initRemMultiGo_spec hnb klo span ((span + 63) / 64) hcov
    ((span + 63) / 64) 0 (Array.mkEmpty ((span + 63) / 64)) (by omega) (by omega) (by simp)
    (fun q hq => by omega)
  let q := n / 64
  let b := n % 64
  have hb : b < 64 := Nat.mod_lt n (by omega)
  have hqb : q * 64 + b = n := by dsimp [q, b]; omega
  by_cases hq : q < (span + 63) / 64
  · have hq' : q < (initRemMultiGo dk klo span ((span + 63) / 64) 0
        (Array.mkEmpty ((span + 63) / 64))).size := by omega
    have hget : (initRemMultiGo dk klo span ((span + 63) / 64) 0
        (Array.mkEmpty ((span + 63) / 64))).getD q 0 =
        (initRemMultiGo dk klo span ((span + 63) / 64) 0
        (Array.mkEmpty ((span + 63) / 64)))[q]'(hsz.symm ▸ hq) := by
      rw [Array.getD, dite_eq_left hq']; rfl
    rw [← hqb, ← bitsetMem_getD_eq _ q b hb, hget]
    exact hbits q hq b hb
  · have hn_ge : ¬ n < span := by dsimp [q] at hq; omega
    simp only [hn_ge, decide_false, Bool.false_and]
    rw [bitsetMem_eq_false_iff]
    intro w hw
    rw [Array.getElem?_eq_none (by dsimp [q] at hq; omega)] at hw
    cases hw

private theorem clearRem1WordGo_testBit (doms : Array DomC) (isa : Array Nat) (klo : Int) :
    ∀ k idx rem, isa.size - idx = k →
      ∀ b, b < 64 →
        (clearRem1WordGo doms isa klo idx rem).toNat.testBit b =
          (rem.toNat.testBit b &&
            (isa.toList.drop idx).all (fun j => !(doms.getD j DomC.empty).memIntView (klo + (b : Int)))) := by
  intro k
  induction k with
  | zero =>
      intro idx rem hk b hb
      have hge : isa.size ≤ idx := by omega
      have hdrop : isa.toList.drop idx = [] := List.drop_eq_nil_of_le (by simpa using hge)
      rw [clearRem1WordGo]
      by_cases hz : rem = 0
      · subst hz; simp
      · have hzb : (rem == 0) = false := beq_false_of_ne hz
        simp [hzb, show ¬ idx < isa.size by omega, hdrop]
  | succ k ih =>
      intro idx rem hk b hb
      have hidx : idx < isa.size := by omega
      have hdrop : isa.toList.drop idx = isa[idx] :: isa.toList.drop (idx + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hidx)]; simp
      rw [clearRem1WordGo]
      by_cases hz : rem = 0
      · subst hz; simp
      · have hzb : (rem == 0) = false := beq_false_of_ne hz
        simp only [hzb, Bool.false_eq_true, ↓reduceIte, hidx, ↓reduceDIte]
        rw [ih (idx + 1) _ (by omega) b hb, clearRemWord_testBit _ klo rem hb, hdrop,
          List.all_cons, Bool.and_assoc]

private def liveCount (rem : Array UInt64) : Nat :=
  (rem.toList.filter (fun w => w != 0)).length

private theorem countNZGo_eq (rem : Array UInt64) :
    ∀ k i acc, rem.size - i = k →
      countNZGo rem i acc = acc + ((rem.toList.drop i).filter (fun w => w != 0)).length := by
  intro k
  induction k with
  | zero =>
      intro i acc hk
      have hge : rem.size ≤ i := by omega
      have hdrop : rem.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using hge)
      rw [countNZGo, dite_eq_right (by omega), hdrop]; simp
  | succ k ih =>
      intro i acc hk
      have hi : i < rem.size := by omega
      have hdrop : rem.toList.drop i = rem[i] :: rem.toList.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hi)]; simp
      rw [countNZGo, dite_eq_left hi, hdrop, ih (i + 1) _ (by omega)]
      by_cases hw : rem[i] = 0
      · have hb1 : (rem[i] == 0) = true := by simp [hw]
        have hb2 : (rem[i] != 0) = false := by simp [hw]
        simp [hb1, hb2]
      · have hb1 : (rem[i] == 0) = false := beq_false_of_ne hw
        have hb2 : (rem[i] != 0) = true := by simp [bne, hb1]
        simp only [hb1, Bool.false_eq_true, ↓reduceIte, List.filter_cons, hb2, List.length_cons]
        omega

private theorem countNZGo_full (rem : Array UInt64) :
    countNZGo rem 0 0 = liveCount rem := by
  simpa [liveCount] using countNZGo_eq rem rem.size 0 0 (by omega)

private theorem liveCount_zero_bitsetMem {rem : Array UInt64}
    (h0 : liveCount rem = 0) (n : Nat) : bitsetMem rem n = false := by
  rw [bitsetMem_eq_false_iff]
  intro w hw
  have hmem : w ∈ rem.toList := by
    rw [← Array.getElem?_toList] at hw
    exact List.mem_of_getElem? hw
  have hw0 : w = 0 := Classical.byContradiction fun hne => by
    have hfilt : w ∈ rem.toList.filter (fun x => x != 0) :=
      List.mem_filter.mpr ⟨hmem, by simp [bne, beq_false_of_ne hne]⟩
    have hpos : 0 < (rem.toList.filter (fun x => x != 0)).length :=
      List.length_pos_of_mem hfilt
    unfold liveCount at h0; omega
  subst hw0; simp

private theorem list_filter_nz_set :
    ∀ (l : List UInt64) (wi : Nat) (hwi : wi < l.length) (hne : l[wi] ≠ 0) (w' : UInt64),
      ((l.set wi w').filter (fun w => w != 0)).length =
        if w' == 0 then (l.filter (fun w => w != 0)).length - 1
        else (l.filter (fun w => w != 0)).length
  | [], wi, hwi, _, _ => by simp at hwi
  | x :: xs, 0, _, hne, w' => by
      have hxne : x ≠ 0 := by simpa using hne
      have hne_b : (x != 0) = true := by simp [bne, beq_false_of_ne hxne]
      by_cases hw' : w' = 0
      · have hb1 : (w' == 0) = true := by simp [hw']
        have hb2 : (w' != 0) = false := by simp [hw']
        simp [List.set, List.filter_cons, hne_b, hb1, hb2]
      · have hb1 : (w' == 0) = false := beq_false_of_ne hw'
        have hb2 : (w' != 0) = true := by simp [bne, hb1]
        simp [List.set, List.filter_cons, hne_b, hb1, hb2]
  | x :: xs, wi + 1, hwi, hne, w' => by
      have hwi' : wi < xs.length := by simpa using hwi
      have hne' : xs[wi] ≠ 0 := by simpa using hne
      have ih := list_filter_nz_set xs wi hwi' hne' w'
      have hpos : 0 < (xs.filter (fun w => w != 0)).length := by
        have hmem : xs[wi] ∈ xs.filter (fun w => w != 0) :=
          List.mem_filter.mpr ⟨List.getElem_mem hwi', by simp [bne, beq_false_of_ne hne']⟩
        exact List.length_pos_of_mem hmem
      simp only [List.set, List.filter_cons]
      by_cases hx : (x != 0) = true
      · simp only [hx, ↓reduceIte, List.length_cons, ih]
        by_cases hw' : (w' == 0) = true <;> simp [hw'] <;> omega
      · simp [hx, ih]

private theorem liveCount_set {rem : Array UInt64} {wi : Nat} (hwi : wi < rem.size)
    (hne : rem[wi] ≠ 0) (w' : UInt64) :
    liveCount (rem.set wi w') = if w' == 0 then liveCount rem - 1 else liveCount rem := by
  unfold liveCount
  rw [Array.toList_set]
  exact list_filter_nz_set rem.toList wi (by simpa using hwi) (by simpa using hne) w'

private theorem clearRemRangeGo_spec (dj : DomC) (klo : Int) (stop : Nat) :
    ∀ (k wi : Nat) (rem : Array UInt64) (live : Nat),
      stop - wi = k → live = liveCount rem →
      let res := clearRemRangeGo dj klo wi stop rem live
      res.1.size = rem.size ∧
      res.2 = liveCount res.1 ∧
      (∀ n, bitsetMem res.1 n =
        if wi ≤ n / 64 ∧ n / 64 < stop then
          bitsetMem rem n && !(dj.memIntView (klo + (n : Int)))
        else bitsetMem rem n) := by
  intro k
  induction k with
  | zero =>
      intro wi rem live hk hlive
      dsimp only
      rw [clearRemRangeGo]
      by_cases hl0 : live = 0
      · subst hl0
        simp only [beq_self_eq_true, ↓reduceIte]
        refine ⟨by simp, hlive, fun n => ?_⟩
        have hf := liveCount_zero_bitsetMem hlive.symm n
        split <;> simp [hf]
      · have hlb : (live == 0) = false := beq_false_of_ne hl0
        simp only [hlb, Bool.false_eq_true, ↓reduceIte, show ¬ wi < stop by omega, ↓reduceDIte]
        refine ⟨by simp, hlive, fun n => ?_⟩
        have hnot : ¬ (wi ≤ n / 64 ∧ n / 64 < stop) := by omega
        simp [hnot]
  | succ k ih =>
      intro wi rem live hk hlive
      dsimp only
      have hwi_stop : wi < stop := by omega
      rw [clearRemRangeGo]
      by_cases hl0 : live = 0
      · subst hl0
        simp only [beq_self_eq_true, ↓reduceIte]
        refine ⟨by simp, hlive, fun n => ?_⟩
        have hf := liveCount_zero_bitsetMem hlive.symm n
        split <;> simp [hf]
      · have hlb : (live == 0) = false := beq_false_of_ne hl0
        simp only [hlb, Bool.false_eq_true, ↓reduceIte, hwi_stop, ↓reduceDIte]
        by_cases hwi : wi < rem.size
        · simp only [hwi, ↓reduceDIte]
          by_cases hw0 : rem[wi] = 0
          · have hwb : (rem[wi] == 0) = true := by simp [hw0]
            simp only [hwb, ↓reduceIte]
            obtain ⟨hsz, hlc, hmem⟩ := ih (wi + 1) rem live (by omega) hlive
            refine ⟨hsz, hlc, fun n => ?_⟩
            rw [hmem n]
            by_cases hqeq : n / 64 = wi
            · have hlt1 : ¬ (wi + 1 ≤ n / 64 ∧ n / 64 < stop) := by omega
              have hlt0 : wi ≤ n / 64 ∧ n / 64 < stop := by omega
              rw [ite_eq_right hlt1, ite_eq_left hlt0]
              have hb : n % 64 < 64 := Nat.mod_lt n (by omega)
              have hqb : wi * 64 + n % 64 = n := by omega
              have hbf : bitsetMem rem n = false := by
                rw [show bitsetMem rem n = bitsetMem rem (wi * 64 + n % 64) by rw [hqb],
                  ← bitsetMem_getD_eq rem wi (n % 64) hb]
                have hget : rem.getD wi 0 = rem[wi] := by simp [Array.getD, hwi]
                rw [hget, hw0]; simp
              rw [hbf, Bool.false_and]
            · have hiff : (wi + 1 ≤ n / 64 ∧ n / 64 < stop) ↔ (wi ≤ n / 64 ∧ n / 64 < stop) := by omega
              by_cases hc : wi ≤ n / 64 ∧ n / 64 < stop
              · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
              · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]
          · have hwb : (rem[wi] == 0) = false := beq_false_of_ne hw0
            simp only [hwb, Bool.false_eq_true, ↓reduceIte]
            let w' := clearRemWord dj (klo + ((wi * 64 : Nat) : Int)) rem[wi]
            have hw'_mem : ∀ m, m / 64 = wi →
                w'.toNat.testBit (m % 64) =
                  (bitsetMem rem m && !(dj.memIntView (klo + (m : Int)))) := by
              intro m hqwi
              have hb : m % 64 < 64 := Nat.mod_lt m (by omega)
              have hqb : wi * 64 + m % 64 = m := by omega
              rw [show bitsetMem rem m = bitsetMem rem (wi * 64 + m % 64) by rw [hqb],
                ← bitsetMem_getD_eq rem wi (m % 64) hb]
              have hget : rem.getD wi 0 = rem[wi] := by simp [Array.getD, hwi]
              rw [hget]
              have hadd : klo + ((wi * 64 : Nat) : Int) + (m % 64 : Int) = klo + (m : Int) := by omega
              rw [← hadd]
              exact clearRemWord_testBit dj _ rem[wi] hb
            by_cases hweq : w' = rem[wi]
            · have hwb' : (w' == rem[wi]) = true := by simp [hweq]
              rw [ite_eq_left hwb']
              obtain ⟨hsz, hlc, hmem⟩ := ih (wi + 1) rem live (by omega) hlive
              refine ⟨hsz, hlc, fun n => ?_⟩
              rw [hmem n]
              by_cases hqeq : n / 64 = wi
              · have hlt1 : ¬ (wi + 1 ≤ n / 64 ∧ n / 64 < stop) := by omega
                have hlt0 : wi ≤ n / 64 ∧ n / 64 < stop := by omega
                rw [ite_eq_right hlt1, ite_eq_left hlt0]
                have hb : n % 64 < 64 := Nat.mod_lt n (by omega)
                have hqb : wi * 64 + n % 64 = n := by omega
                have hbm : bitsetMem rem n = w'.toNat.testBit (n % 64) := by
                  rw [show bitsetMem rem n = bitsetMem rem (wi * 64 + n % 64) by rw [hqb],
                    ← bitsetMem_getD_eq rem wi (n % 64) hb, hweq]
                  have hget : rem.getD wi 0 = rem[wi] := by simp [Array.getD, hwi]
                  rw [hget]
                exact hbm.trans (hw'_mem n hqeq)
              · have hiff : (wi + 1 ≤ n / 64 ∧ n / 64 < stop) ↔ (wi ≤ n / 64 ∧ n / 64 < stop) := by omega
                by_cases hc : wi ≤ n / 64 ∧ n / 64 < stop
                · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
                · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]
            · have hwb' : (w' == rem[wi]) = false := beq_false_of_ne hweq
              have hnot : ¬ (w' == rem[wi]) = true := by simp [hwb']
              rw [ite_eq_right hnot]
              have hlive' : (if (w' == 0) = true then live - 1 else live) = liveCount (rem.set wi w') := by
                rw [liveCount_set hwi hw0 w', hlive]
              obtain ⟨hsz, hlc, hmem⟩ := ih (wi + 1) (rem.set wi w') _ (by omega) hlive'
              rw [Array.size_set] at hsz
              refine ⟨hsz, hlc, fun n => ?_⟩
              rw [hmem n]
              have hset_mem : bitsetMem (rem.set wi w') n =
                  if n / 64 = wi then bitsetMem rem n && !(dj.memIntView (klo + (n : Int)))
                  else bitsetMem rem n := by
                have hb : n % 64 < 64 := Nat.mod_lt n (by omega)
                have hqb : (n / 64) * 64 + n % 64 = n := by omega
                by_cases hqwi : n / 64 = wi
                · simp only [hqwi, ↓reduceIte]
                  have hqb' : wi * 64 + n % 64 = n := by omega
                  rw [show bitsetMem (rem.set wi w') n = bitsetMem (rem.set wi w') (wi * 64 + n % 64) by rw [hqb'],
                    ← bitsetMem_getD_eq (rem.set wi w') wi (n % 64) hb]
                  have hget' : (rem.set wi w').getD wi 0 = w' := by
                    simp [Array.getD, hwi]
                  rw [hget']
                  exact hw'_mem n hqwi
                · simp only [hqwi, ↓reduceIte]
                  rw [show bitsetMem (rem.set wi w') n = bitsetMem (rem.set wi w') ((n / 64) * 64 + n % 64) by rw [hqb],
                    show bitsetMem rem n = bitsetMem rem ((n / 64) * 64 + n % 64) by rw [hqb],
                    ← bitsetMem_getD_eq (rem.set wi w') (n / 64) (n % 64) hb,
                    ← bitsetMem_getD_eq rem (n / 64) (n % 64) hb]
                  by_cases hqlt : n / 64 < rem.size
                  · have hget' : (rem.set wi w').getD (n / 64) 0 = rem[n / 64] := by
                      rw [Array.getD, dite_eq_left (by simp [hqlt])]
                      exact Array.getElem_set_ne hwi hqlt (Ne.symm hqwi)
                    have hget : rem.getD (n / 64) 0 = rem[n / 64] := by simp [Array.getD, hqlt]
                    rw [hget', hget]
                  · simp [Array.getD, hqlt]
              rw [hset_mem]
              by_cases hqeq : n / 64 = wi
              · have hlt1 : ¬ (wi + 1 ≤ n / 64 ∧ n / 64 < stop) := by omega
                have hlt0 : wi ≤ n / 64 ∧ n / 64 < stop := by omega
                rw [ite_eq_right hlt1, ite_eq_left hlt0, ite_eq_left hqeq]
              · have hiff : (wi + 1 ≤ n / 64 ∧ n / 64 < stop) ↔ (wi ≤ n / 64 ∧ n / 64 < stop) := by omega
                rw [ite_eq_right hqeq]
                by_cases hc : wi ≤ n / 64 ∧ n / 64 < stop
                · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
                · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]
        · simp only [hwi, ↓reduceDIte]
          refine ⟨by simp, hlive, fun n => ?_⟩
          by_cases hc : wi ≤ n / 64 ∧ n / 64 < stop
          · rw [ite_eq_left hc]
            have hrem0 : bitsetMem rem n = false := by
              rw [bitsetMem_eq_false_iff]; intro w hw
              rw [Array.getElem?_eq_none (by omega)] at hw; cases hw
            rw [hrem0, Bool.false_and]
          · rw [ite_eq_right hc]

private theorem clearRemBoundsRangeGo_eq_range (jlo jhi klo : Int) (stop : Nat) :
    ∀ (k wi : Nat) (rem : Array UInt64) (live : Nat),
      stop - wi = k →
      clearRemBoundsRangeGo jlo jhi klo wi stop rem live =
        clearRemRangeGo (.bounds jlo jhi) klo wi stop rem live := by
  intro k
  induction k with
  | zero =>
      intro wi rem live hk
      rw [clearRemBoundsRangeGo, clearRemRangeGo]
      by_cases hl0 : live = 0
      · subst hl0; simp
      · have hlb : (live == 0) = false := beq_false_of_ne hl0
        simp [hlb, show ¬ wi < stop by omega]
  | succ k ih =>
      intro wi rem live hk
      have hwi_stop : wi < stop := by omega
      rw [clearRemBoundsRangeGo, clearRemRangeGo]
      by_cases hl0 : live = 0
      · subst hl0; simp
      · have hlb : (live == 0) = false := beq_false_of_ne hl0
        simp only [hlb, Bool.false_eq_true, ↓reduceIte, hwi_stop, ↓reduceDIte]
        by_cases hwi : wi < rem.size
        · simp only [hwi, ↓reduceDIte]
          by_cases hw0 : rem[wi] = 0
          · have hwb : (rem[wi] == 0) = true := by simp [hw0]
            simp only [hwb, ↓reduceIte]
            exact ih (wi + 1) rem live (by omega)
          · have hwb : (rem[wi] == 0) = false := beq_false_of_ne hw0
            simp only [hwb, Bool.false_eq_true, ↓reduceIte]
            have hw'_eq :
                (if jlo ≤ klo + ((wi * 64 : Nat) : Int) && klo + ((wi * 64 : Nat) : Int) + 63 ≤ jhi then 0
                 else rem[wi] &&& ~~~boundsWindowWord jlo jhi (klo + ((wi * 64 : Nat) : Int))) =
                clearRemWord (.bounds jlo jhi) (klo + ((wi * 64 : Nat) : Int)) rem[wi] := by
              unfold clearRemWord; dsimp only
              by_cases hfull : jlo ≤ klo + ((wi * 64 : Nat) : Int) ∧ klo + ((wi * 64 : Nat) : Int) + 63 ≤ jhi
              · have hcond : (decide (jlo ≤ klo + ((wi * 64 : Nat) : Int)) &&
                    decide (klo + ((wi * 64 : Nat) : Int) + 63 ≤ jhi)) = true := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hfull
                rw [ite_eq_left hcond]
                unfold boundsWindowWord
                have hnot : (decide (jhi < jlo) || decide (jhi < klo + ((wi * 64 : Nat) : Int)) ||
                    decide (klo + ((wi * 64 : Nat) : Int) + 63 < jlo)) = false := by
                  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
                rw [hnot]; simp only [Bool.false_eq_true, ↓reduceIte]
                rw [ite_eq_left hfull.1, ite_eq_left hfull.2]
                have hcomp : ~~~(rangeMask 0 63) = 0 := by decide
                rw [hcomp]
                have hz : rem[wi] &&& (0 : UInt64) = 0 := by
                  apply UInt64.eq_of_toBitVec_eq; simp
                exact hz.symm
              · have hcond : (decide (jlo ≤ klo + ((wi * 64 : Nat) : Int)) &&
                    decide (klo + ((wi * 64 : Nat) : Int) + 63 ≤ jhi)) = false := by
                  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
                  by_cases h1 : jlo ≤ klo + ((wi * 64 : Nat) : Int)
                  · right; intro h2; exact hfull ⟨h1, h2⟩
                  · left; exact h1
                rw [hcond]; rfl
            rw [hw'_eq]
            by_cases hweq : (clearRemWord (.bounds jlo jhi) (klo + ((wi * 64 : Nat) : Int)) rem[wi] == rem[wi]) = true
            · rw [ite_eq_left hweq, ite_eq_left hweq]; exact ih (wi + 1) rem live (by omega)
            · rw [ite_eq_right hweq, ite_eq_right hweq]; exact ih (wi + 1) _ _ (by omega)
        · simp [hwi]

private theorem clearRemBitsetAlignedGo_eq_range (klo : Int) (jwords : Array UInt64) (stop : Nat)
    (hstop : stop ≤ jwords.size) :
    ∀ (k wi : Nat) (rem : Array UInt64) (live : Nat),
      stop - wi = k →
      clearRemBitsetAlignedGo jwords wi stop rem live =
        clearRemRangeGo (.bitset klo jwords) klo wi stop rem live := by
  intro k
  induction k with
  | zero =>
      intro wi rem live hk
      rw [clearRemBitsetAlignedGo, clearRemRangeGo]
      by_cases hl0 : live = 0
      · subst hl0; simp
      · have hlb : (live == 0) = false := beq_false_of_ne hl0
        simp [hlb, show ¬ wi < stop by omega]
  | succ k ih =>
      intro wi rem live hk
      have hwi_stop : wi < stop := by omega
      have hwi_j : wi < jwords.size := by omega
      rw [clearRemBitsetAlignedGo, clearRemRangeGo]
      by_cases hl0 : live = 0
      · subst hl0; simp
      · have hlb : (live == 0) = false := beq_false_of_ne hl0
        simp only [hlb, Bool.false_eq_true, ↓reduceIte, hwi_stop, ↓reduceDIte]
        by_cases hwi : wi < rem.size
        · simp only [hwi, hwi_j, ↓reduceDIte]
          by_cases hw0 : rem[wi] = 0
          · have hwb : (rem[wi] == 0) = true := by simp [hw0]
            simp only [hwb, ↓reduceIte]
            exact ih (wi + 1) rem live (by omega)
          · have hwb : (rem[wi] == 0) = false := beq_false_of_ne hw0
            simp only [hwb, Bool.false_eq_true, ↓reduceIte]
            have hbw : bitsetWindowWord klo jwords (klo + ((wi * 64 : Nat) : Int)) = jwords[wi] := by
              unfold bitsetWindowWord
              have hoff : klo + ((wi * 64 : Nat) : Int) - klo = ((wi * 64 : Nat) : Int) := by omega
              dsimp only; rw [hoff]
              have hge : (0 : Int) ≤ ((wi * 64 : Nat) : Int) := by omega
              rw [ite_eq_left hge]
              have htoNat : (((wi * 64 : Nat) : Int)).toNat = wi * 64 := by omega
              have hdiv : wi * 64 / 64 = wi := by omega
              have hmod : wi * 64 % 64 = 0 := by omega
              rw [htoNat, hdiv, hmod]
              simp only [beq_self_eq_true, ↓reduceIte, Array.getD, hwi_j, ↓reduceDIte]
              rfl
            have hw'_eq : (rem[wi] &&& ~~~jwords[wi]) =
                clearRemWord (.bitset klo jwords) (klo + ((wi * 64 : Nat) : Int)) rem[wi] := by
              unfold clearRemWord; dsimp only; rw [hbw]
            rw [hw'_eq]
            by_cases hweq : (clearRemWord (.bitset klo jwords) (klo + ((wi * 64 : Nat) : Int)) rem[wi] == rem[wi]) = true
            · rw [ite_eq_left hweq, ite_eq_left hweq]; exact ih (wi + 1) rem live (by omega)
            · rw [ite_eq_right hweq, ite_eq_right hweq]; exact ih (wi + 1) _ _ (by omega)
        · simp [hwi]

private theorem clearRemMultiSlot_spec (dj : DomC) (klo : Int)
    (rem : Array UInt64) (live : Nat) (hlive : live = liveCount rem) :
    let res := clearRemMultiSlot dj klo rem live
    res.2 = liveCount res.1 ∧
    (∀ n, bitsetMem res.1 n = (bitsetMem rem n && !(dj.memIntView (klo + (n : Int))))) := by
  unfold clearRemMultiSlot
  cases dj with
  | bounds jlo jhi =>
      dsimp only
      by_cases hskip : (decide (jhi < jlo) || decide (jhi < klo)) = true
      · simp only [hskip, ↓reduceIte]
        refine ⟨hlive, fun n => ?_⟩
        have hmem : (DomC.bounds jlo jhi).memIntView (klo + (n : Int)) = false := by
          simp only [DomC.memIntView, DomC.mem, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hskip; omega
        rw [hmem, Bool.not_false, Bool.and_true]
      · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
        have hok : jlo ≤ jhi ∧ klo ≤ jhi := by
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hskip; omega
        let startWi := if jlo ≤ klo then 0 else ((jlo - klo).toNat) / 64
        by_cases hge : rem.size ≤ startWi
        · rw [ite_eq_left hge]
          refine ⟨hlive, fun n => ?_⟩
          by_cases hlt : n / 64 < rem.size
          · have hkn : klo + (n : Int) < jlo := by
              dsimp only [startWi] at hge
              split at hge <;> omega
            have hmem : (DomC.bounds jlo jhi).memIntView (klo + (n : Int)) = false := by
              simp only [DomC.memIntView, DomC.mem, Bool.and_eq_false_iff, decide_eq_false_iff_not]
              left; omega
            rw [hmem, Bool.not_false, Bool.and_true]
          · have hrem0 : bitsetMem rem n = false := by
              rw [bitsetMem_eq_false_iff]; intro w hw
              rw [Array.getElem?_eq_none (by omega)] at hw; cases hw
            rw [hrem0, Bool.false_and]
        · rw [ite_eq_right hge]
          let stopWi := min rem.size (((jhi - klo).toNat) / 64 + 1)
          rw [clearRemBoundsRangeGo_eq_range jlo jhi klo stopWi (stopWi - startWi) startWi rem live rfl]
          obtain ⟨_, hlc, hmem⟩ := clearRemRangeGo_spec (.bounds jlo jhi) klo stopWi
            (stopWi - startWi) startWi rem live rfl hlive
          refine ⟨hlc, fun n => ?_⟩
          rw [hmem n]
          by_cases hin : startWi ≤ n / 64 ∧ n / 64 < stopWi
          · rw [ite_eq_left hin]
          · rw [ite_eq_right hin]
            by_cases h1 : n / 64 < startWi
            · have hkn : klo + (n : Int) < jlo := by
                dsimp only [startWi] at h1
                split at h1 <;> omega
              have hmf : (DomC.bounds jlo jhi).memIntView (klo + (n : Int)) = false := by
                simp only [DomC.memIntView, DomC.mem, Bool.and_eq_false_iff, decide_eq_false_iff_not]
                left; omega
              rw [hmf, Bool.not_false, Bool.and_true]
            · have h2 : stopWi ≤ n / 64 := by omega
              dsimp only [stopWi] at h2
              by_cases hrem : rem.size ≤ n / 64
              · have hrem0 : bitsetMem rem n = false := by
                  rw [bitsetMem_eq_false_iff]; intro w hw
                  rw [Array.getElem?_eq_none hrem] at hw; cases hw
                rw [hrem0, Bool.false_and]
              · have hhi : (jhi - klo).toNat / 64 + 1 ≤ n / 64 := by omega
                have hmf : (DomC.bounds jlo jhi).memIntView (klo + (n : Int)) = false := by
                  simp only [DomC.memIntView, DomC.mem, Bool.and_eq_false_iff, decide_eq_false_iff_not]
                  right; omega
                rw [hmf, Bool.not_false, Bool.and_true]
  | bitset jlo jwords =>
      dsimp only
      by_cases hemp : jwords.isEmpty = true
      · simp only [hemp, ↓reduceIte]
        have hsz0 : jwords.size = 0 := by simpa [Array.isEmpty] using hemp
        refine ⟨hlive, fun n => ?_⟩
        have hmf : (DomC.bitset jlo jwords).memIntView (klo + (n : Int)) = false := by
          simp only [DomC.memIntView, DomC.mem]
          split
          · rfl
          · rw [bitsetMem_eq_false_iff]; intro w hw
            rw [Array.getElem?_eq_none (by omega)] at hw; cases hw
        rw [hmf, Bool.not_false, Bool.and_true]
      · have hpos : 0 < jwords.size := by
          cases h : jwords.isEmpty
          · have : jwords.size ≠ 0 := by simpa [Array.isEmpty] using h
            omega
          · exact absurd h hemp
        simp only [hemp, Bool.false_eq_true, ↓reduceIte]
        by_cases hal : (jlo == klo) = true
        · have hjk : jlo = klo := beq_iff_eq.mp hal
          subst hjk
          simp only [hal, ↓reduceIte]
          let stopWi := min rem.size jwords.size
          rw [clearRemBitsetAlignedGo_eq_range jlo jwords stopWi (Nat.min_le_right _ _)
            stopWi 0 rem live (by omega)]
          obtain ⟨_, hlc, hmem⟩ := clearRemRangeGo_spec (.bitset jlo jwords) jlo stopWi
            stopWi 0 rem live (by omega) hlive
          refine ⟨hlc, fun n => ?_⟩
          rw [hmem n]
          by_cases hin : 0 ≤ n / 64 ∧ n / 64 < stopWi
          · rw [ite_eq_left hin]
          · rw [ite_eq_right hin]
            by_cases hrem : rem.size ≤ n / 64
            · have hrem0 : bitsetMem rem n = false := by
                rw [bitsetMem_eq_false_iff]; intro w hw
                rw [Array.getElem?_eq_none hrem] at hw; cases hw
              rw [hrem0, Bool.false_and]
            · have hgej : jwords.size ≤ n / 64 := by dsimp only [stopWi] at hin; omega
              have hmf : (DomC.bitset jlo jwords).memIntView (jlo + (n : Int)) = false := by
                simp only [DomC.memIntView, DomC.mem]
                split
                · rfl
                · have htoNat : (jlo + (n : Int) - jlo).toNat = n := by omega
                  rw [htoNat, bitsetMem_eq_false_iff]; intro w hw
                  rw [Array.getElem?_eq_none hgej] at hw; cases hw
              rw [hmf, Bool.not_false, Bool.and_true]
        · simp only [hal, Bool.false_eq_true, ↓reduceIte]
          by_cases hbelow : jlo + ((jwords.size * 64 : Nat) : Int) ≤ klo
          · simp only [hbelow, ↓reduceIte]
            refine ⟨hlive, fun n => ?_⟩
            have hmf : (DomC.bitset jlo jwords).memIntView (klo + (n : Int)) = false := by
              simp only [DomC.memIntView, DomC.mem]
              split
              · rfl
              · rw [bitsetMem_eq_false_iff]; intro w hw
                rw [Array.getElem?_eq_none (by omega)] at hw; cases hw
            rw [hmf, Bool.not_false, Bool.and_true]
          · simp only [hbelow, ↓reduceIte]
            let startWi := if jlo ≤ klo then 0 else ((jlo - klo).toNat) / 64
            by_cases hge : rem.size ≤ startWi
            · rw [ite_eq_left hge]
              refine ⟨hlive, fun n => ?_⟩
              by_cases hlt : n / 64 < rem.size
              · have hkn : klo + (n : Int) < jlo := by
                  dsimp only [startWi] at hge
                  split at hge <;> omega
                have hmf : (DomC.bitset jlo jwords).memIntView (klo + (n : Int)) = false := by
                  simp only [DomC.memIntView, DomC.mem]
                  split
                  · rfl
                  · omega
                rw [hmf, Bool.not_false, Bool.and_true]
              · have hrem0 : bitsetMem rem n = false := by
                  rw [bitsetMem_eq_false_iff]; intro w hw
                  rw [Array.getElem?_eq_none (by omega)] at hw; cases hw
                rw [hrem0, Bool.false_and]
            · rw [ite_eq_right hge]
              let stopWi := min rem.size
                (((jlo + ((jwords.size * 64 : Nat) : Int) - 1 - klo).toNat) / 64 + 1)
              obtain ⟨_, hlc, hmem⟩ := clearRemRangeGo_spec (.bitset jlo jwords) klo stopWi
                (stopWi - startWi) startWi rem live rfl hlive
              refine ⟨hlc, fun n => ?_⟩
              rw [hmem n]
              by_cases hin : startWi ≤ n / 64 ∧ n / 64 < stopWi
              · rw [ite_eq_left hin]
              · rw [ite_eq_right hin]
                by_cases h1 : n / 64 < startWi
                · have hkn : klo + (n : Int) < jlo := by
                    dsimp only [startWi] at h1
                    split at h1 <;> omega
                  have hmf : (DomC.bitset jlo jwords).memIntView (klo + (n : Int)) = false := by
                    simp only [DomC.memIntView, DomC.mem]
                    split
                    · rfl
                    · omega
                  rw [hmf, Bool.not_false, Bool.and_true]
                · by_cases hrem : rem.size ≤ n / 64
                  · have hrem0 : bitsetMem rem n = false := by
                      rw [bitsetMem_eq_false_iff]; intro w hw
                      rw [Array.getElem?_eq_none hrem] at hw; cases hw
                    rw [hrem0, Bool.false_and]
                  · have hhi : (jlo + ((jwords.size * 64 : Nat) : Int) - 1 - klo).toNat / 64 + 1 ≤ n / 64 := by
                      dsimp only [stopWi] at hin; omega
                    have hmf : (DomC.bitset jlo jwords).memIntView (klo + (n : Int)) = false := by
                      simp only [DomC.memIntView, DomC.mem]
                      split
                      · rfl
                      · rw [bitsetMem_eq_false_iff]; intro w hw
                        rw [Array.getElem?_eq_none (by omega)] at hw; cases hw
                    rw [hmf, Bool.not_false, Bool.and_true]
  | bool bits =>
      dsimp only
      by_cases hskip : ((bits &&& 3 == 0) || decide (1 < klo)) = true
      · simp only [hskip, ↓reduceIte]
        refine ⟨hlive, fun n => ?_⟩
        have hmf : (DomC.bool bits).memIntView (klo + (n : Int)) = false := by
          simp only [DomC.memIntView, DomC.mem]
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hskip
          rcases hskip with hb0 | h1
          · have h1b : bits &&& 1 = 0 := by revert bits hb0; decide
            have h2b : bits &&& 2 = 0 := by revert bits hb0; decide
            split <;> simp [h1b, h2b]
          · have hne0 : ¬ (klo + (n : Int) = 0) := by omega
            have hne1 : ¬ (klo + (n : Int) = 1) := by omega
            simp [hne0, hne1]
        rw [hmf, Bool.not_false, Bool.and_true]
      · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
        have hk1 : klo ≤ 1 := by
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hskip; omega
        let startWi := if 0 ≤ klo then 0 else ((0 - klo).toNat) / 64
        by_cases hge : rem.size ≤ startWi
        · rw [ite_eq_left hge]
          refine ⟨hlive, fun n => ?_⟩
          by_cases hlt : n / 64 < rem.size
          · have hkn : klo + (n : Int) < 0 := by
              dsimp only [startWi] at hge
              split at hge <;> omega
            have hmf : (DomC.bool bits).memIntView (klo + (n : Int)) = false := by
              simp only [DomC.memIntView, DomC.mem]
              have hne0 : ¬ (klo + (n : Int) = 0) := by omega
              have hne1 : ¬ (klo + (n : Int) = 1) := by omega
              simp [hne0, hne1]
            rw [hmf, Bool.not_false, Bool.and_true]
          · have hrem0 : bitsetMem rem n = false := by
              rw [bitsetMem_eq_false_iff]; intro w hw
              rw [Array.getElem?_eq_none (by omega)] at hw; cases hw
            rw [hrem0, Bool.false_and]
        · rw [ite_eq_right hge]
          let stopWi := min rem.size (((1 - klo).toNat) / 64 + 1)
          obtain ⟨_, hlc, hmem⟩ := clearRemRangeGo_spec (.bool bits) klo stopWi
            (stopWi - startWi) startWi rem live rfl hlive
          refine ⟨hlc, fun n => ?_⟩
          rw [hmem n]
          by_cases hin : startWi ≤ n / 64 ∧ n / 64 < stopWi
          · rw [ite_eq_left hin]
          · rw [ite_eq_right hin]
            by_cases h1 : n / 64 < startWi
            · have hkn : klo + (n : Int) < 0 := by
                dsimp only [startWi] at h1
                split at h1 <;> omega
              have hmf : (DomC.bool bits).memIntView (klo + (n : Int)) = false := by
                simp only [DomC.memIntView, DomC.mem]
                have hne0 : ¬ (klo + (n : Int) = 0) := by omega
                have hne1 : ¬ (klo + (n : Int) = 1) := by omega
                simp [hne0, hne1]
              rw [hmf, Bool.not_false, Bool.and_true]
            · by_cases hrem : rem.size ≤ n / 64
              · have hrem0 : bitsetMem rem n = false := by
                  rw [bitsetMem_eq_false_iff]; intro w hw
                  rw [Array.getElem?_eq_none hrem] at hw; cases hw
                rw [hrem0, Bool.false_and]
              · have hhi : (1 - klo).toNat / 64 + 1 ≤ n / 64 := by
                  dsimp only [stopWi] at hin; omega
                have hmf : (DomC.bool bits).memIntView (klo + (n : Int)) = false := by
                  simp only [DomC.memIntView, DomC.mem]
                  have hne0 : ¬ (klo + (n : Int) = 0) := by omega
                  have hne1 : ¬ (klo + (n : Int) = 1) := by omega
                  simp [hne0, hne1]
                rw [hmf, Bool.not_false, Bool.and_true]
  | boundsHoles lo hi holes =>
      dsimp only
      obtain ⟨_, hlc, hmem⟩ := clearRemRangeGo_spec (.boundsHoles lo hi holes) klo rem.size
        rem.size 0 rem live (by omega) hlive
      refine ⟨hlc, fun n => ?_⟩
      rw [hmem n]
      by_cases hlt : n / 64 < rem.size
      · rw [ite_eq_left ⟨Nat.zero_le _, hlt⟩]
      · rw [ite_eq_right (fun h => hlt h.2)]
        have hrem0 : bitsetMem rem n = false := by
          rw [bitsetMem_eq_false_iff]; intro w hw
          rw [Array.getElem?_eq_none (by omega)] at hw; cases hw
        rw [hrem0, Bool.false_and]
  | sparse values =>
      dsimp only
      obtain ⟨_, hlc, hmem⟩ := clearRemRangeGo_spec (.sparse values) klo rem.size
        rem.size 0 rem live (by omega) hlive
      refine ⟨hlc, fun n => ?_⟩
      rw [hmem n]
      by_cases hlt : n / 64 < rem.size
      · rw [ite_eq_left ⟨Nat.zero_le _, hlt⟩]
      · rw [ite_eq_right (fun h => hlt h.2)]
        have hrem0 : bitsetMem rem n = false := by
          rw [bitsetMem_eq_false_iff]; intro w hw
          rw [Array.getElem?_eq_none (by omega)] at hw; cases hw
        rw [hrem0, Bool.false_and]

private theorem bitsetMem_clearRemMultiGo (doms : Array DomC) (isa : Array Nat) (klo : Int) :
    ∀ k idx rem live, isa.size - idx = k → live = liveCount rem →
      ∀ n, bitsetMem (clearRemMultiGo doms isa klo idx rem live) n =
        (bitsetMem rem n &&
          (isa.toList.drop idx).all (fun j => !(doms.getD j DomC.empty).memIntView (klo + (n : Int)))) := by
  intro k
  induction k with
  | zero =>
      intro idx rem live hk hlive n
      have hge : isa.size ≤ idx := by omega
      have hdrop : isa.toList.drop idx = [] := List.drop_eq_nil_of_le (by simpa using hge)
      rw [clearRemMultiGo]
      by_cases hl0 : live = 0
      · subst hl0
        simp only [beq_self_eq_true, ↓reduceIte, hdrop, List.all_nil, Bool.and_true]
        rw [liveCount_zero_bitsetMem hlive.symm n, bitsetMem_eq_false_iff]
        intro w hw; simp at hw
      · have hlb : (live == 0) = false := beq_false_of_ne hl0
        simp [hlb, show ¬ idx < isa.size by omega, hdrop]
  | succ k ih =>
      intro idx rem live hk hlive n
      have hidx : idx < isa.size := by omega
      have hdrop : isa.toList.drop idx = isa[idx] :: isa.toList.drop (idx + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hidx)]; simp
      rw [clearRemMultiGo]
      by_cases hl0 : live = 0
      · subst hl0
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [liveCount_zero_bitsetMem hlive.symm n, Bool.false_and, bitsetMem_eq_false_iff]
        intro w hw; simp at hw
      · have hlb : (live == 0) = false := beq_false_of_ne hl0
        simp only [hlb, Bool.false_eq_true, ↓reduceIte, hidx, ↓reduceDIte]
        obtain ⟨hlc, hslot⟩ := clearRemMultiSlot_spec (doms.getD isa[idx] DomC.empty) klo rem live hlive
        rw [ih (idx + 1) _ _ (by omega) hlc n, hslot n, hdrop, List.all_cons, Bool.and_assoc]

private theorem avieNegNeReasonGo_eq (isa : Array Nat) (w : Int) :
    ∀ i (hi : i ≤ isa.size) acc,
      avieNegNeReasonGo isa w i hi acc =
        (isa.toList.take i).map (fun j => negNe j w) ++ acc := by
  intro i
  induction i with
  | zero => intro hi acc; simp [avieNegNeReasonGo]
  | succ i ih =>
      intro hi acc
      rw [avieNegNeReasonGo, ih (by omega)]
      have htake : isa.toList.take (i + 1) = isa.toList.take i ++ [isa[i]'(by omega)] := by
        rw [List.take_succ, Array.getElem?_toList, Array.getElem?_eq_getElem (by omega)]
        simp
      rw [htake, List.map_append, List.map_singleton, List.append_assoc]
      rfl

private theorem avieNegNeReasonGo_full (is : List Nat) (w : Int) :
    avieNegNeReasonGo is.toArray w is.toArray.size (Nat.le_refl _) [] =
      is.map (fun j => negNe j w) := by
  rw [avieNegNeReasonGo_eq]
  simp

private theorem emitWordPrunesGo_eq (is : List Nat) (k : Nat) (wbase : Int) :
    ∀ (m : Nat) (rem : UInt64) (acc : List (Literal × Clause)),
      rem.toNat = m →
      emitWordPrunesGo is.toArray k wbase rem acc =
        (intCandidatesWordFast wbase rem []).map
          (fun w => (posNe k w, posNe k w :: is.map (fun j => negNe j w))) ++ acc := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
      intro rem acc hm
      by_cases hrem : rem = 0
      · subst hrem
        rw [emitWordPrunesGo, dif_pos (by rfl), intCandidatesWordFast, dif_pos (by rfl)]
        rfl
      · have hne : (rem == 0) = false := beq_false_of_ne hrem
        rw [emitWordPrunesGo, dif_neg (by simp [hne])]
        dsimp only
        rw [avieNegNeReasonGo_full]
        rw [ih (rem &&& (rem - 1)).toNat (by rw [← hm]; exact lowestBit_clear_lt hrem)
          (rem &&& (rem - 1)) _ rfl]
        conv => rhs; rw [intCandidatesWordFast, dif_neg (by simp [hne])]
        dsimp only
        have happ : ∀ (m' : Nat) (r' : UInt64) (a : List Int), r'.toNat = m' →
            intCandidatesWordFast wbase r' a = intCandidatesWordFast wbase r' [] ++ a := by
          intro m'
          induction m' using Nat.strongRecOn with
          | _ m' ih' =>
              intro r' a hm'
              by_cases hr' : r' = 0
              · subst hr'
                conv => lhs; rw [intCandidatesWordFast, dif_pos (by rfl)]
                conv => rhs; rw [intCandidatesWordFast, dif_pos (by rfl)]
                rfl
              · have hne' : (r' == 0) = false := beq_false_of_ne hr'
                conv => lhs; rw [intCandidatesWordFast, dif_neg (by simp [hne'])]
                conv => rhs; rw [intCandidatesWordFast, dif_neg (by simp [hne'])]
                dsimp only
                rw [ih' (r' &&& (r' - 1)).toNat (by rw [← hm']; exact lowestBit_clear_lt hr')
                  (r' &&& (r' - 1)) _ rfl]
                rw [ih' (r' &&& (r' - 1)).toNat (by rw [← hm']; exact lowestBit_clear_lt hr')
                  (r' &&& (r' - 1)) [wbase + (lowestBit r' : Int)] rfl]
                simp [List.append_assoc]
        conv => rhs; rw [happ (rem &&& (rem - 1)).toNat (rem &&& (rem - 1)) _ rfl]
        simp [List.map_append, List.append_assoc]

private theorem emitMultiPrunesGo_eq (is : List Nat) (k : Nat) (klo : Int) (rem : Array UInt64) :
    ∀ k' wi acc, rem.size - wi = k' →
      emitMultiPrunesGo is.toArray k klo rem wi acc =
        (intCandidatesBitsetFastGo klo rem wi []).map
          (fun w => (posNe k w, posNe k w :: is.map (fun j => negNe j w))) ++ acc := by
  have happW : ∀ (m' : Nat) (r' : UInt64) (wb : Int) (a' : List Int), r'.toNat = m' →
      intCandidatesWordFast wb r' a' = intCandidatesWordFast wb r' [] ++ a' := by
    intro m'
    induction m' using Nat.strongRecOn with
    | _ m' ih' =>
        intro r' wb a' hm'
        by_cases hr' : r' = 0
        · subst hr'
          conv => lhs; rw [intCandidatesWordFast, dif_pos (by rfl)]
          conv => rhs; rw [intCandidatesWordFast, dif_pos (by rfl)]
          rfl
        · have hne' : (r' == 0) = false := beq_false_of_ne hr'
          conv => lhs; rw [intCandidatesWordFast, dif_neg (by simp [hne'])]
          conv => rhs; rw [intCandidatesWordFast, dif_neg (by simp [hne'])]
          dsimp only
          rw [ih' (r' &&& (r' - 1)).toNat (by rw [← hm']; exact lowestBit_clear_lt hr')
            (r' &&& (r' - 1)) wb _ rfl]
          rw [ih' (r' &&& (r' - 1)).toNat (by rw [← hm']; exact lowestBit_clear_lt hr')
            (r' &&& (r' - 1)) wb [wb + (lowestBit r' : Int)] rfl]
          simp [List.append_assoc]
  have happB : ∀ (k' wi : Nat) (a : List Int), rem.size - wi = k' →
      intCandidatesBitsetFastGo klo rem wi a = intCandidatesBitsetFastGo klo rem wi [] ++ a := by
    intro k'
    induction k' with
    | zero =>
        intro wi a hk'
        conv => lhs; rw [intCandidatesBitsetFastGo, dite_eq_right (by omega)]
        conv => rhs; rw [intCandidatesBitsetFastGo, dite_eq_right (by omega)]
        rfl
    | succ k' ihB =>
        intro wi a hk'
        have hwi : wi < rem.size := by omega
        conv => lhs; rw [intCandidatesBitsetFastGo, dite_eq_left hwi]
        conv => rhs; rw [intCandidatesBitsetFastGo, dite_eq_left hwi]
        dsimp only
        by_cases hw : rem[wi] = 0
        · simp only [hw, beq_self_eq_true, ↓reduceIte]
          exact ihB (wi + 1) a (by omega)
        · have hwb : (rem[wi] == 0) = false := beq_false_of_ne hw
          simp only [hwb, Bool.false_eq_true, ↓reduceIte]
          rw [happW (rem[wi]).toNat rem[wi] _ a rfl]
          rw [ihB (wi + 1) _ (by omega)]
          rw [ihB (wi + 1) (intCandidatesWordFast _ rem[wi] []) (by omega)]
          simp [List.append_assoc]
  intro k'
  induction k' with
  | zero =>
      intro wi acc hk'
      rw [emitMultiPrunesGo, dite_eq_right (by omega),
        intCandidatesBitsetFastGo, dite_eq_right (by omega)]
      rfl
  | succ k' ih =>
      intro wi acc hk'
      have hwi : wi < rem.size := by omega
      rw [emitMultiPrunesGo, dite_eq_left hwi]
      conv => rhs; rw [intCandidatesBitsetFastGo, dite_eq_left hwi]
      dsimp only
      by_cases hw : rem[wi] = 0
      · simp only [hw, beq_self_eq_true, ↓reduceIte]
        exact ih (wi + 1) acc (by omega)
      · have hwb : (rem[wi] == 0) = false := beq_false_of_ne hw
        simp only [hwb, Bool.false_eq_true, ↓reduceIte]
        rw [emitWordPrunesGo_eq is k _ (rem[wi]).toNat rem[wi] acc rfl]
        rw [ih (wi + 1) _ (by omega)]
        rw [happB (rem.size - (wi + 1)) (wi + 1) (intCandidatesWordFast _ rem[wi] []) rfl]
        simp [List.map_append, List.append_assoc]

private theorem pairwise_lt_eq_of_mem_iff {l1 l2 : List Int}
    (hp1 : l1.Pairwise (· < ·)) (hp2 : l2.Pairwise (· < ·))
    (hiff : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
      cases l2 with
      | nil => rfl
      | cons y ys =>
          have := (hiff y).mpr (List.mem_cons_self)
          simp at this
  | cons x xs ih =>
      cases l2 with
      | nil =>
          have := (hiff x).mp (List.mem_cons_self)
          simp at this
      | cons y ys =>
          obtain ⟨hx, hpxs⟩ := List.pairwise_cons.mp hp1
          obtain ⟨hy, hpys⟩ := List.pairwise_cons.mp hp2
          have hxy : x = y := by
            rcases List.mem_cons.mp ((hiff x).mp List.mem_cons_self) with rfl | hxin
            · rfl
            · rcases List.mem_cons.mp ((hiff y).mpr List.mem_cons_self) with rfl | hyin
              · rfl
              · have h1 := hy x hxin
                have h2 := hx y hyin
                omega
          subst hxy
          congr 1
          apply ih hpxs hpys
          intro z
          constructor
          · intro hzx
            have hne : z ≠ x := fun h => by have := hx z hzx; omega
            rcases List.mem_cons.mp ((hiff z).mp (List.mem_cons_of_mem x hzx)) with rfl | hzy
            · exact (hne rfl).elim
            · exact hzy
          · intro hzy
            have hne : z ≠ x := fun h => by have := hy z hzy; omega
            rcases List.mem_cons.mp ((hiff z).mpr (List.mem_cons_of_mem x hzy)) with rfl | hzx
            · exact (hne rfl).elim
            · exact hzx

private theorem intCandidatesWordGo_mem_and_gt (wbase : Int) (w : UInt64) :
    ∀ (k i : Nat) (acc : List Int), 64 - i = k → i ≤ 64 →
      acc.Pairwise (· > ·) →
      (∀ x ∈ acc, x < wbase + (i : Int)) →
      (intCandidatesWordGo wbase w k i acc).Pairwise (· > ·) ∧
      (∀ x ∈ intCandidatesWordGo wbase w k i acc, x < wbase + 64) ∧
      (∀ v, v ∈ intCandidatesWordGo wbase w k i acc ↔
        v ∈ acc ∨ ∃ (b : Nat), i ≤ b ∧ b < 64 ∧ w.toNat.testBit b = true ∧ v = wbase + (b : Int)) := by
  intro k
  induction k with
  | zero =>
      intro i acc hk hi hp hlt
      rw [intCandidatesWordGo.eq_1]
      refine ⟨hp, fun x hx => by have := hlt x hx; omega, fun v => ?_⟩
      constructor
      · intro hv; exact Or.inl hv
      · rintro (hv | ⟨b, hb1, hb2, _, _⟩)
        · exact hv
        · omega
  | succ k ih =>
      intro i acc hk hi hp hlt
      have hi64 : i < 64 := by omega
      rw [intCandidatesWordGo.eq_2]
      by_cases hbit : ((w &&& u64bit i) != 0) = true
      · rw [if_pos hbit]
        have htb : w.toNat.testBit i = true := (uint64_and_u64bit_ne_zero_iff w hi64).mp hbit
        have hp' : ((wbase + (i : Int)) :: acc).Pairwise (· > ·) :=
          List.pairwise_cons.mpr ⟨fun x hx => by have := hlt x hx; omega, hp⟩
        have hlt' : ∀ x ∈ (wbase + (i : Int)) :: acc, x < wbase + ((i + 1 : Nat) : Int) := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · have := hlt x hx; omega
        obtain ⟨hp_res, hlt_res, hmem_res⟩ := ih (i + 1) _ (by omega) (by omega) hp' hlt'
        refine ⟨hp_res, hlt_res, fun v => ?_⟩
        rw [hmem_res]
        constructor
        · rintro (hv | ⟨b, hb1, hb2, hb3, hb4⟩)
          · rcases List.mem_cons.mp hv with rfl | hv
            · exact Or.inr ⟨i, Nat.le_refl i, hi64, htb, rfl⟩
            · exact Or.inl hv
          · exact Or.inr ⟨b, by omega, hb2, hb3, hb4⟩
        · rintro (hv | ⟨b, hb1, hb2, hb3, hb4⟩)
          · exact Or.inl (List.mem_cons_of_mem _ hv)
          · by_cases hbi : b = i
            · subst hbi; exact Or.inl (by rw [hb4]; exact List.mem_cons_self)
            · exact Or.inr ⟨b, by omega, hb2, hb3, hb4⟩
      · rw [if_neg hbit]
        have htb : w.toNat.testBit i = false := by
          cases h : w.toNat.testBit i with
          | false => rfl
          | true => exact (hbit ((uint64_and_u64bit_ne_zero_iff w hi64).mpr h)).elim
        have hlt' : ∀ x ∈ acc, x < wbase + ((i + 1 : Nat) : Int) := fun x hx => by
          have := hlt x hx; omega
        obtain ⟨hp_res, hlt_res, hmem_res⟩ := ih (i + 1) acc (by omega) (by omega) hp hlt'
        refine ⟨hp_res, hlt_res, fun v => ?_⟩
        rw [hmem_res]
        constructor
        · rintro (hv | ⟨b, hb1, hb2, hb3, hb4⟩)
          · exact Or.inl hv
          · exact Or.inr ⟨b, by omega, hb2, hb3, hb4⟩
        · rintro (hv | ⟨b, hb1, hb2, hb3, hb4⟩)
          · exact Or.inl hv
          · by_cases hbi : b = i
            · subst hbi; rw [htb] at hb3; cases hb3
            · exact Or.inr ⟨b, by omega, hb2, hb3, hb4⟩

private theorem intCandidatesBitsetGo_mem_and_gt (base : Int) (words : Array UInt64) :
    ∀ k wi acc, words.size - wi = k → wi ≤ words.size →
      acc.Pairwise (· > ·) →
      (∀ x ∈ acc, x < base + ((wi * 64 : Nat) : Int)) →
      (intCandidatesBitsetGo base words k wi acc).Pairwise (· > ·) ∧
      (∀ v, v ∈ intCandidatesBitsetGo base words k wi acc ↔
        v ∈ acc ∨ ∃ t, wi * 64 ≤ t ∧ bitsetMem words t = true ∧ v = base + (t : Int)) := by
  intro k
  induction k with
  | zero =>
      intro wi acc hk hle hp hlt
      rw [intCandidatesBitsetGo.eq_1]
      refine ⟨hp, fun v => ?_⟩
      constructor
      · intro hv; exact Or.inl hv
      · rintro (hv | ⟨t, ht1, ht2, _⟩)
        · exact hv
        · rw [bitsetMem_eq_true_iff] at ht2
          obtain ⟨w, hw, _⟩ := ht2
          have hdiv : t / 64 < words.size := by
            cases hlt' : decide (t / 64 < words.size) with
            | true => exact of_decide_eq_true hlt'
            | false =>
                rw [Array.getElem?_eq_none (by have := of_decide_eq_false hlt'; omega)] at hw
                cases hw
          omega
  | succ k ih =>
      intro wi acc hk hle hp hlt
      have hwi : wi < words.size := by omega
      rw [intCandidatesBitsetGo.eq_2, Array.getElem?_eq_getElem hwi]
      dsimp only
      obtain ⟨hp1, hlt1, hmem1⟩ := intCandidatesWordGo_mem_and_gt
        (base + ((wi * 64 : Nat) : Int)) words[wi] 64 0 acc rfl (by omega) hp
        (fun x hx => by have := hlt x hx; omega)
      have hlt1' : ∀ x ∈ intCandidatesWordGo (base + ((wi * 64 : Nat) : Int)) words[wi] 64 0 acc,
          x < base + (((wi + 1) * 64 : Nat) : Int) := fun x hx => by
        have := hlt1 x hx; omega
      obtain ⟨hp2, hmem2⟩ := ih (wi + 1) _ (by omega) (by omega) hp1 hlt1'
      refine ⟨hp2, fun v => ?_⟩
      rw [hmem2, hmem1]
      constructor
      · rintro ((hv | ⟨b, _, hb64, hbit, hv⟩) | ⟨t, ht1, ht2, hv⟩)
        · exact Or.inl hv
        · right
          refine ⟨wi * 64 + b, by omega, ?_, by omega⟩
          exact bitsetMem_eq_true_of_getElem?_testBit (Array.getElem?_eq_getElem hwi) hb64 hbit
        · exact Or.inr ⟨t, by omega, ht2, hv⟩
      · rintro (hv | ⟨t, ht1, ht2, hv⟩)
        · exact Or.inl (Or.inl hv)
        · by_cases hlt' : t < (wi + 1) * 64
          · left; right
            refine ⟨t - wi * 64, by omega, by omega, ?_, by omega⟩
            have hq : t / 64 = wi := by omega
            have hr : t % 64 = t - wi * 64 := by omega
            rw [bitsetMem_eq_true_iff] at ht2
            obtain ⟨w, hw, hbit⟩ := ht2
            rw [hq, Array.getElem?_eq_getElem hwi] at hw
            obtain rfl := Option.some.inj hw
            rwa [hr] at hbit
          · exact Or.inr ⟨t, by omega, ht2, hv⟩

private theorem intCandidatesBitset_pairwise_and_mem (base : Int) (words : Array UInt64) :
    (intCandidatesBitset base words).Pairwise (· < ·) ∧
    (∀ v, v ∈ intCandidatesBitset base words ↔
      ∃ t : Nat, bitsetMem words t = true ∧ v = base + (t : Int)) := by
  unfold intCandidatesBitset
  obtain ⟨hpgt, hmem⟩ := intCandidatesBitsetGo_mem_and_gt base words words.size 0 []
    rfl (by omega) (List.Pairwise.nil) (fun _ h => by simp at h)
  refine ⟨?_, fun v => ?_⟩
  · have hrev := List.pairwise_reverse.mpr hpgt
    simpa [gt_iff_lt] using hrev
  · rw [List.mem_reverse, hmem]
    simp

private theorem intCandidatesAux_eq_filter_map (d : DomC) (lo : Int) (ns : List Nat) :
    intCandidatesAux d lo ns =
      (ns.filter (fun (n : Nat) => d.mem (.int (lo + (n : Int))))).map (fun (n : Nat) => lo + (n : Int)) := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
      simp only [intCandidatesAux, List.filter_cons]
      split
      · simp [ih]
      · exact ih

private theorem pairwise_lt_range_filter_map (klo : Int) (span : Nat) (p : Nat → Bool) :
    (((List.range span).filter p).map (fun (t : Nat) => klo + (t : Int))).Pairwise (· < ·) := by
  have hpr : (List.range span).Pairwise (· < ·) := List.pairwise_lt_range
  have hpf : ((List.range span).filter p).Pairwise (· < ·) := List.Pairwise.filter p hpr
  rw [List.pairwise_map]
  exact hpf.imp (fun {a b} hab => by omega)

private theorem intCandidates_eq_range_filter {dk : DomC} (hnb : ∀ bits, dk ≠ .bool bits)
    {klo khi : Int} (hbk : intBounds dk = some (klo, khi)) (hcap : ¬ khi - klo + 1 > 4097) :
    intCandidates dk =
      ((List.range (khi - klo + 1).toNat).filter
        (fun (t : Nat) => dk.mem (.int (klo + (t : Int))))).map (fun (t : Nat) => klo + (t : Int)) := by
  obtain ⟨hlo, hhi⟩ := intBounds_some_iff.mp hbk
  cases dk with
  | bool bits => exact (hnb bits rfl).elim
  | bounds lo hi =>
      unfold intCandidates
      simp only [hlo, hhi, hcap, ↓reduceIte]
      exact intCandidatesAux_eq_filter_map _ klo _
  | boundsHoles lo hi holes =>
      unfold intCandidates
      simp only [hlo, hhi, hcap, ↓reduceIte]
      exact intCandidatesAux_eq_filter_map _ klo _
  | sparse values =>
      unfold intCandidates
      simp only [hlo, hhi, hcap, ↓reduceIte]
      exact intCandidatesAux_eq_filter_map _ klo _
  | bitset lo words =>
      unfold intCandidates
      simp only [hlo, hhi, hcap, ↓reduceIte]
      obtain ⟨hp1, hmem1⟩ := intCandidatesBitset_pairwise_and_mem lo words
      apply pairwise_lt_eq_of_mem_iff hp1 (pairwise_lt_range_filter_map klo _ _)
      intro v
      rw [hmem1]
      simp only [List.mem_map, List.mem_filter, List.mem_range]
      constructor
      · rintro ⟨t, hbm, rfl⟩
        have hdk : (DomC.bitset lo words).mem (.int (lo + (t : Int))) = true := by
          simp only [DomC.mem]
          have hnn : ¬ (lo + (t : Int)) - lo < 0 := by omega
          rw [if_neg hnn]
          have hto : ((lo + (t : Int)) - lo).toNat = t := by omega
          rwa [hto]
        have hge : klo ≤ lo + (t : Int) := by
          simpa [iv, Value.intView] using DomC.lo?_le (DomC.bitset lo words) trivial hlo hdk
        have hle : lo + (t : Int) ≤ khi := by
          simpa [iv, Value.intView] using DomC.le_hi? (DomC.bitset lo words) trivial hhi hdk
        refine ⟨(lo + (t : Int) - klo).toNat, ⟨by omega, ?_⟩, by omega⟩
        have heq : klo + ((lo + (t : Int) - klo).toNat : Int) = lo + (t : Int) := by omega
        rwa [heq]
      · rintro ⟨t, ⟨ht, hdk⟩, rfl⟩
        simp only [DomC.mem] at hdk
        split at hdk
        · cases hdk
        · rename_i hnn
          exact ⟨(klo + (t : Int) - lo).toNat, hdk, by omega⟩

private theorem intCandidates_nil_of_intBounds_none {dk : DomC} (hbk : intBounds dk = none) :
    intCandidates dk = [] := by
  have hnone : dk.lo? = none ∨ dk.hi? = none := by
    unfold intBounds at hbk
    cases h1 : dk.lo? <;> cases h2 : dk.hi? <;> simp [h1, h2] at hbk ⊢
  cases dk with
  | bool bits =>
      unfold intCandidates
      rcases hnone with h1 | h2
      · simp [h1]
      · cases (DomC.bool bits).lo? <;> simp [h2]
  | bounds lo hi =>
      unfold intCandidates
      rcases hnone with h1 | h2
      · simp [h1]
      · cases (DomC.bounds lo hi).lo? <;> simp [h2]
  | bitset lo words =>
      unfold intCandidates
      rcases hnone with h1 | h2
      · simp [h1]
      · cases (DomC.bitset lo words).lo? <;> simp [h2]
  | boundsHoles lo hi holes =>
      unfold intCandidates
      rcases hnone with h1 | h2
      · simp [h1]
      · cases (DomC.boundsHoles lo hi holes).lo? <;> simp [h2]
  | sparse values =>
      unfold intCandidates
      rcases hnone with h1 | h2
      · simp [h1]
      · cases (DomC.sparse values).lo? <;> simp [h2]

private theorem avieNoSuppPrunesFA_nonBool (doms : Array DomC) (is : List Nat) (k : Nat)
    {dk : DomC} (hnb : ∀ bits, dk ≠ .bool bits) (hfk : dk.fixedValue = none) :
    avieNoSuppPrunesFA doms is.toArray k dk (intBounds dk) none =
      avieNoSuppPrunes doms is k dk := by
  have hbody : avieNoSuppPrunesFA doms is.toArray k dk (intBounds dk) none =
      match intBounds dk with
      | none => []
      | some (klo, khi) =>
          if khi - klo + 1 > 4097 || khi < klo then []
          else
            let span := (khi - klo + 1).toNat
            if span ≤ 64 then
              let rem0 := initRemWord dk klo span
              let rem := clearRem1WordGo doms is.toArray klo 0 rem0
              if rem == 0 then []
              else (emitWordPrunesGo is.toArray k klo rem []).reverse
            else
              let rem0 := initRemMulti dk klo span
              let live0 := countNZGo rem0 0 0
              let rem := clearRemMultiGo doms is.toArray klo 0 rem0 live0
              if rem.isEmpty then []
              else (emitMultiPrunesGo is.toArray k klo rem 0 []).reverse := by
    unfold avieNoSuppPrunesFA
    cases dk with
    | bool bits => exact (hnb bits rfl).elim
    | bounds _ _ => rfl
    | bitset _ _ => rfl
    | boundsHoles _ _ _ => rfl
    | sparse _ => rfl
  rw [hbody]
  unfold avieNoSuppPrunes
  rw [hfk]
  dsimp only
  cases hbk : intBounds dk with
  | none =>
      rw [intCandidates_nil_of_intBounds_none hbk]; rfl
  | some p =>
      obtain ⟨klo, khi⟩ := p
      dsimp only
      by_cases hcap : khi - klo + 1 > 4097
      · have hcond : (khi - klo + 1 > 4097 || khi < klo) = true := by simp [hcap]
        simp only [hcond, ↓reduceIte]
        obtain ⟨hlo, hhi⟩ := intBounds_some_iff.mp hbk
        have hic : intCandidates dk = [] := by
          cases dk with
          | bool bits => exact (hnb bits rfl).elim
          | bounds _ _ => simp [intCandidates, hlo, hhi, hcap]
          | bitset _ _ => simp [intCandidates, hlo, hhi, hcap]
          | boundsHoles _ _ _ => simp [intCandidates, hlo, hhi, hcap]
          | sparse _ => simp [intCandidates, hlo, hhi, hcap]
        rw [hic]; rfl
      · by_cases hlt : khi < klo
        · have hcond : (khi - klo + 1 > 4097 || khi < klo) = true := by simp [hlt]
          simp only [hcond, ↓reduceIte]
          rw [intCandidates_eq_range_filter hnb hbk hcap]
          have h0 : (khi - klo + 1).toNat = 0 := by omega
          rw [h0]; rfl
        · have hcond : (khi - klo + 1 > 4097 || khi < klo) = false := by simp [hcap, hlt]
          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          rw [intCandidates_eq_range_filter hnb hbk hcap]
          let f : Int → Literal × Clause := fun w =>
            (posNe k w, posNe k w :: is.map (fun j => negNe j w))
          let pred : Int → Bool := fun w =>
            is.all (fun j => !(doms.getD j DomC.empty).memIntView w)
          have hfm : ∀ xs : List Int,
              xs.filterMap (fun w => if pred w then some (f w) else none) =
                (xs.filter pred).map f := by
            intro xs
            induction xs with
            | nil => rfl
            | cons x xs ih =>
                simp only [List.filterMap_cons, List.filter_cons]
                cases pred x <;> simp [ih]
          change _ = ((((List.range (khi - klo + 1).toNat).filter
            (fun (t : Nat) => dk.mem (.int (klo + (t : Int))))).map
            (fun (t : Nat) => klo + (t : Int))).filterMap
            (fun w => if pred w then some (f w) else none))
          rw [hfm, List.filter_map, List.filter_filter]
          by_cases h64 : (khi - klo + 1).toNat ≤ 64
          · simp only [h64, ↓reduceIte]
            let span := (khi - klo + 1).toNat
            let rem0 := initRemWord dk klo span
            let rem := clearRem1WordGo doms is.toArray klo 0 rem0
            have hrem_bit : ∀ b, b < 64 →
                rem.toNat.testBit b =
                  (decide (b < span) && dk.mem (.int (klo + (b : Int))) &&
                    pred (klo + (b : Int))) := by
              intro b hb
              dsimp only [rem, rem0, pred]
              rw [clearRem1WordGo_testBit doms is.toArray klo is.toArray.size 0 _ rfl b hb,
                initRemWord_testBit hnb klo h64 hb]
              simp only [List.drop_zero]
              rfl
            have heq_list : (intCandidatesWordFast klo rem []).reverse =
                ((List.range span).filter (fun (t : Nat) =>
                  pred (klo + (t : Int)) && dk.mem (.int (klo + (t : Int))))).map
                  (fun (t : Nat) => klo + (t : Int)) := by
              have hcand : (intCandidatesWordFast klo rem []).reverse =
                  intCandidatesBitset klo #[rem] := by
                rw [intCandidatesBitset_eq_fast]
                unfold intCandidatesBitsetFast
                rw [intCandidatesBitsetFastGo, dite_eq_left (by simp)]
                dsimp only
                by_cases hz : rem = 0
                · simp [hz, intCandidatesWordFast, intCandidatesBitsetFastGo]
                · have hzb : (rem == 0) = false := beq_false_of_ne hz
                  change (intCandidatesWordFast klo rem []).reverse =
                    (intCandidatesBitsetFastGo klo #[rem] 1
                      (if (rem == 0) = true then [] else intCandidatesWordFast (klo + ((0 * 64 : Nat) : Int)) rem [])).reverse
                  simp only [hzb, Bool.false_eq_true, ↓reduceIte]
                  rw [intCandidatesBitsetFastGo, dite_eq_right (by simp)]
                  simp
              rw [hcand]
              obtain ⟨hp1, hmem1⟩ := intCandidatesBitset_pairwise_and_mem klo #[rem]
              apply pairwise_lt_eq_of_mem_iff hp1 (pairwise_lt_range_filter_map klo span _)
              intro v
              rw [hmem1]
              simp only [List.mem_map, List.mem_filter, List.mem_range]
              constructor
              · rintro ⟨t, hbm, rfl⟩
                rw [bitsetMem_singleton] at hbm
                have ht64 : t < 64 := by
                  apply Classical.byContradiction
                  intro hge
                  rw [ite_eq_right hge] at hbm
                  cases hbm
                rw [ite_eq_left ht64, hrem_bit t ht64] at hbm
                obtain ⟨h1, hp⟩ := (Bool.and_eq_true _ _).mp hbm
                obtain ⟨ht, hd⟩ := (Bool.and_eq_true _ _).mp h1
                exact ⟨t, ⟨of_decide_eq_true ht, (Bool.and_eq_true _ _).mpr ⟨hp, hd⟩⟩, rfl⟩
              · rintro ⟨t, ⟨ht, hboth⟩, rfl⟩
                obtain ⟨hp, hd⟩ := (Bool.and_eq_true _ _).mp hboth
                refine ⟨t, ?_, rfl⟩
                rw [bitsetMem_singleton]
                have ht64 : t < 64 := by omega
                rw [ite_eq_left ht64, hrem_bit t ht64, decide_eq_true ht, hd, hp]
                rfl
            change (if (rem == 0) = true then [] else (emitWordPrunesGo is.toArray k klo rem []).reverse) = _
            by_cases hz : rem = 0
            · have hzb : (rem == 0) = true := by simp [hz]
              simp only [hzb, ↓reduceIte]
              have hnil : (intCandidatesWordFast klo rem []).reverse = [] := by
                rw [hz, intCandidatesWordFast, dif_pos (by rfl)]; rfl
              change [] = (((List.range span).filter (fun (t : Nat) =>
                pred (klo + (t : Int)) && dk.mem (.int (klo + (t : Int))))).map
                (fun (t : Nat) => klo + (t : Int))).map f
              rw [← heq_list, hnil]; rfl
            · have hzb : (rem == 0) = false := beq_false_of_ne hz
              simp only [hzb, Bool.false_eq_true, ↓reduceIte]
              rw [emitWordPrunesGo_eq is k klo rem.toNat rem [] rfl, List.append_nil,
                ← List.map_reverse, heq_list]
              rfl
          · simp only [h64, ↓reduceIte]
            let span := (khi - klo + 1).toNat
            let rem0 := initRemMulti dk klo span
            let live0 := countNZGo rem0 0 0
            let rem := clearRemMultiGo doms is.toArray klo 0 rem0 live0
            have hrem_mem : ∀ n, bitsetMem rem n =
                (decide (n < span) && dk.mem (.int (klo + (n : Int))) &&
                  pred (klo + (n : Int))) := by
              intro n
              dsimp only [rem, live0, rem0, pred]
              rw [bitsetMem_clearRemMultiGo doms is.toArray klo is.toArray.size 0 _ _ rfl
                (countNZGo_full _) n, bitsetMem_initRemMulti hnb klo span n]
              simp only [List.drop_zero]
            have heq_list : intCandidatesBitsetFast klo rem =
                ((List.range span).filter (fun (t : Nat) =>
                  pred (klo + (t : Int)) && dk.mem (.int (klo + (t : Int))))).map
                  (fun (t : Nat) => klo + (t : Int)) := by
              rw [← intCandidatesBitset_eq_fast]
              obtain ⟨hp1, hmem1⟩ := intCandidatesBitset_pairwise_and_mem klo rem
              apply pairwise_lt_eq_of_mem_iff hp1 (pairwise_lt_range_filter_map klo span _)
              intro v
              rw [hmem1]
              simp only [List.mem_map, List.mem_filter, List.mem_range]
              constructor
              · rintro ⟨t, hbm, rfl⟩
                rw [hrem_mem t] at hbm
                obtain ⟨h1, hp⟩ := (Bool.and_eq_true _ _).mp hbm
                obtain ⟨ht, hd⟩ := (Bool.and_eq_true _ _).mp h1
                exact ⟨t, ⟨of_decide_eq_true ht, (Bool.and_eq_true _ _).mpr ⟨hp, hd⟩⟩, rfl⟩
              · rintro ⟨t, ⟨ht, hboth⟩, rfl⟩
                obtain ⟨hp, hd⟩ := (Bool.and_eq_true _ _).mp hboth
                exact ⟨t, by rw [hrem_mem t, decide_eq_true ht, hd, hp]; rfl, rfl⟩
            change (if rem.isEmpty = true then [] else (emitMultiPrunesGo is.toArray k klo rem 0 []).reverse) = _
            by_cases hemp : rem.isEmpty = true
            · simp only [hemp, ↓reduceIte]
              have hsz : rem.size = 0 := by simpa [Array.isEmpty] using hemp
              have hnil : intCandidatesBitsetFast klo rem = [] := by
                unfold intCandidatesBitsetFast
                rw [intCandidatesBitsetFastGo, dite_eq_right (by omega)]; rfl
              change [] = (((List.range span).filter (fun (t : Nat) =>
                pred (klo + (t : Int)) && dk.mem (.int (klo + (t : Int))))).map
                (fun (t : Nat) => klo + (t : Int))).map f
              rw [← heq_list, hnil]; rfl
            · have hempf : rem.isEmpty = false := by cases h : rem.isEmpty <;> simp_all
              simp only [hempf, Bool.false_eq_true, ↓reduceIte]
              rw [emitMultiPrunesGo_eq is k klo rem rem.size 0 [] rfl, List.append_nil,
                ← List.map_reverse]
              change (intCandidatesBitsetFast klo rem).map f = _
              rw [heq_list]
              rfl

theorem avieNoSuppPrunesFA_eq (doms : Array DomC) (is : List Nat) (k : Nat) (dk : DomC) :
    avieNoSuppPrunesFA doms is.toArray k dk (intBounds dk) dk.fixedValue =
      avieNoSuppPrunes doms is k dk := by
  cases hfk : dk.fixedValue with
  | some _ => unfold avieNoSuppPrunesFA avieNoSuppPrunes; rw [hfk]
  | none =>
      cases dk with
      | bool bits =>
          unfold avieNoSuppPrunesFA avieNoSuppPrunes
          rw [hfk]
          dsimp only
          have hic : intCandidates (DomC.bool bits) = [] := by
            have haux : ∀ a ns, intCandidatesAux (DomC.bool bits) a ns = [] := by
              intro a ns; induction ns with | nil => rfl | cons _ _ ih => simp [intCandidatesAux, DomC.mem, ih]
            unfold intCandidates
            cases (DomC.bool bits).lo? with
            | none => rfl
            | some a =>
                cases (DomC.bool bits).hi? with
                | none => rfl
                | some b =>
                    dsimp only
                    split
                    · rfl
                    · exact haux a _
          rw [hic]; rfl
      | bounds lo hi =>
          exact avieNoSuppPrunesFA_nonBool doms is k (fun _ h => by cases h) hfk
      | bitset lo words =>
          exact avieNoSuppPrunesFA_nonBool doms is k (fun _ h => by cases h) hfk
      | boundsHoles lo hi holes =>
          exact avieNoSuppPrunesFA_nonBool doms is k (fun _ h => by cases h) hfk
      | sparse values =>
          exact avieNoSuppPrunesFA_nonBool doms is k (fun _ h => by cases h) hfk

/-- `avieGeneralPrunes` with the array table and hoisted result data. -/
def avieGeneralPrunesFA (doms : Array DomC) (isa : Array Nat) (is : List Nat)
    (i k : Nat) (di dk : DomC) (bk : Option (Int × Int)) (fk : Option Value) :
    List (Literal × Clause) :=
  safePrunes di (avieIndexPrunesFA doms isa i k di dk bk fk) ++
    safePrunes dk (avieNoSuppPrunesFA doms isa k dk bk fk)

theorem avieGeneralPrunesFA_eq (doms : Array DomC) (is : List Nat)
    (i k : Nat) (di dk : DomC) :
    avieGeneralPrunesFA doms is.toArray is i k di dk (intBounds dk) dk.fixedValue =
      avieGeneralPrunes doms is i k di dk := by
  unfold avieGeneralPrunesFA avieGeneralPrunes
  rw [avieIndexPrunesFA_eq, avieNoSuppPrunesFA_eq]

/-- `aviePrunePairsOf` with the array table and hoisted bounds. -/
def aviePrunePairsOfFA (doms : Array DomC) (isa : Array Nat) (is : List Nat)
    (i k : Nat) (di dk : DomC) (fi : Option Value)
    (bi bk : Option (Int × Int)) (fk : Option Value) :
    List (Literal × Clause) :=
  match bi, bk with
  | some (_ilo, _ihi), some (klo, khi) =>
      match fi with
      | some (.int idx) =>
            match avieEntryA isa idx with
            | none => []
            | some j =>
                match intBounds (doms.getD j DomC.empty) with
                | none => []
                | some (jlo, jhi) =>
                    if jhi < klo then []
                    else if khi < jlo then []
                    else avieFixedPrunes i k j idx
                      (doms.getD j DomC.empty) dk
        | some _ => []
        | none => avieGeneralPrunesFA doms isa is i k di dk bk fk
  | _, _ => []

theorem aviePrunePairsOfFA_eq (doms : Array DomC) (is : List Nat)
    (i k : Nat) (di dk : DomC) :
    aviePrunePairsOfFA doms is.toArray is i k di dk di.fixedValue
        (intBounds di) (intBounds dk) dk.fixedValue =
      aviePrunePairsOf doms is i k di dk := by
  unfold aviePrunePairsOfFA aviePrunePairsOf
  simp only [avieEntryA_eq, avieGeneralPrunesFA_eq]

/-- Zero-list, zero-box `avieGeneralPrunes` with unpacked bounds. -/
def avieGeneralPrunesDirect (doms : Array DomC) (isa : Array Nat)
    (i k : Nat) (di dk : DomC) (dilo dihi klo khi : Int)
    (bk : Option (Int × Int)) (fk : Option Value) :
    List (Literal × Clause) :=
  let idxPs := safePrunes di (avieIndexPrunesDirect doms isa i k di dk dilo dihi klo khi fk)
  let nsPs := safePrunes dk (avieNoSuppPrunesFA doms isa k dk bk fk)
  if idxPs.isEmpty then nsPs
  else if nsPs.isEmpty then idxPs
  else idxPs ++ nsPs

theorem avieGeneralPrunesDirect_eq (doms : Array DomC) (is : List Nat)
    (i k : Nat) (di dk : DomC) (dilo dihi klo khi : Int)
    (hbi : intBounds di = some (dilo, dihi)) (hbk : intBounds dk = some (klo, khi)) :
    avieGeneralPrunesDirect doms is.toArray i k di dk dilo dihi klo khi (some (klo, khi)) dk.fixedValue =
      avieGeneralPrunes doms is i k di dk := by
  unfold avieGeneralPrunesDirect avieGeneralPrunes
  rw [avieIndexPrunesDirect_eq doms is i k di dk dilo dihi klo khi hbi hbk,
    ← hbk, avieNoSuppPrunesFA_eq]
  cases safePrunes di (avieIndexPrunes doms is i k di dk) <;>
    cases safePrunes dk (avieNoSuppPrunes doms is k dk) <;> simp

/-- `avieOutOf` with the array table, `DomC.boundsFast`, zero-list index prunes,
    and range-clipped multi-word support clearing. -/
def avieOutOfFA (doms : Array DomC) (isa : Array Nat) (_is : List Nat) (i k : Nat)
    (di dk : DomC) : AvieOut :=
  let bi := di.boundsFast
  let bk := dk.boundsFast
  let fi := fixedValueOf di bi
  let fk := fixedValueOf dk bk
  match bi, bk with
  | some (dilo, dihi), some (klo, khi) =>
      match fi with
      | some (.int idx) =>
            match avieEntryA isa idx with
            | none => .conflict [posNe i idx]
            | some j =>
                let dj := doms.getD j DomC.empty
                match dj.boundsFast with
                | none => .fix
                | some (jlo, jhi) =>
                    if jhi < klo then
                      .conflict [posNe i idx, negLe j jhi, posLe k (klo - 1)]
                    else if khi < jlo then
                      .conflict [posNe i idx, negLe k khi, posLe j (jlo - 1)]
                    else
                      match avieFixedConflictOf? i k idx j dj dk with
                      | some ls => .conflict ls
                      | none =>
                          let ps := avieFixedPrunes i k j idx dj dk
                          if ps.isEmpty then .fix else .prune ps
        | some _ => .fix
        | none =>
            let ps := avieGeneralPrunesDirect doms isa i k di dk dilo dihi klo khi bk fk
            if ps.isEmpty then .fix else .prune ps
  | _, _ => .fix

theorem avieOutOfFA_eq (doms : Array DomC) (is : List Nat) (i k : Nat)
    (di dk : DomC) (hdi : di = doms.getD i DomC.empty)
    (hdk : dk = doms.getD k DomC.empty) :
    avieOutOfFA doms is.toArray is i k di dk = avieOutOf doms is i k di dk := by
  subst hdi
  subst hdk
  unfold avieOutOfFA avieOutOf aviePrunePairs aviePrunePairsOf
  rw [← intBounds_eq_boundsFast (doms.getD i DomC.empty),
      ← intBounds_eq_boundsFast (doms.getD k DomC.empty)]
  simp only [fixedValueOf_eq, avieEntryA_eq]
  cases hbi : intBounds (doms.getD i DomC.empty) with
  | none => rfl
  | some p =>
      obtain ⟨dilo, dihi⟩ := p
      cases hbk : intBounds (doms.getD k DomC.empty) with
      | none => rfl
      | some q =>
          obtain ⟨klo, khi⟩ := q
          dsimp only
          cases hfi : (doms.getD i DomC.empty).fixedValue with
          | none =>
              dsimp only
              rw [avieGeneralPrunesDirect_eq doms is i k _ _ dilo dihi klo khi hbi hbk]
          | some val =>
              cases val with
              | int idx =>
                  dsimp only
                  by_cases hent0 : avieEntry is idx = none
                  · simp only [hent0]
                  · obtain ⟨j, hent⟩ : ∃ j, avieEntry is idx = some j := by
                      cases h : avieEntry is idx with
                      | none => exact absurd h hent0
                      | some j => exact ⟨j, rfl⟩
                    simp only [hent]
                    rw [← intBounds_eq_boundsFast (doms.getD j DomC.empty)]
                    by_cases hbj0 : intBounds (doms.getD j DomC.empty) = none
                    · simp only [hbj0]
                    · obtain ⟨⟨jlo, jhi⟩, hbj⟩ : ∃ r, intBounds (doms.getD j DomC.empty) = some r := by
                        cases h : intBounds (doms.getD j DomC.empty) with
                        | none => exact absurd h hbj0
                        | some r => exact ⟨r, rfl⟩
                      simp only [hbj]
                      by_cases h1 : jhi < klo
                      · simp only [h1, ↓reduceIte]
                      · simp only [h1, ↓reduceIte]
                        by_cases h2 : khi < jlo
                        · simp only [h2, ↓reduceIte]
                        · simp only [h2, ↓reduceIte]
                          unfold avieFixedConflict?
                          cases avieFixedConflictOf? i k idx j (doms.getD j DomC.empty) (doms.getD k DomC.empty) with
                          | some ls => rfl
                          | none => rfl
              | _ => rfl

/-- The `avieOutFA` equation at the domains read by `avieOut`. -/
theorem avieOutOfFA_getD_eq (doms : Array DomC) (is : List Nat) (i k : Nat) :
    avieOutOfFA doms is.toArray is i k
        (doms.getD i DomC.empty) (doms.getD k DomC.empty) =
      avieOut doms is i k := by
  unfold avieOut
  exact avieOutOfFA_eq doms is i k _ _ rfl rfl

/-- Runtime twin of `avieOut` used by compiled code only. -/
def avieOutFast (doms : Array DomC) (is : List Nat) (i k : Nat) : AvieOut :=
  avieOutOfFA doms is.toArray is i k (doms.getD i DomC.empty)
    (doms.getD k DomC.empty)

theorem avieOutFast_eq (doms : Array DomC) (is : List Nat) (i k : Nat) :
    avieOutFast doms is i k = avieOut doms is i k := by
  unfold avieOutFast avieOut
  exact avieOutOfFA_eq doms is i k _ _ rfl rfl

@[csimp] theorem avieOut_eq_fast : @avieOut = @avieOutFast := by
  funext doms is i k
  exact (avieOutFast_eq doms is i k).symm

/-! ### Stage-2 membership lemmas for the pure prune lists -/

theorem avieJPrunes_mem {i k j : Nat} {idx : Int} {dj dk : DomC}
    {l : Literal} {reason : Clause}
    (h : (l, reason) ∈ avieJPrunes i k j idx dj dk) :
    ∃ w : Int, w ∈ intCandidates dj ∧ dk.memIntView w = false ∧
      l = posNe j w ∧ reason = [posNe j w, posNe i idx, negNe k w] := by
  unfold avieJPrunes at h
  rw [List.mem_map] at h
  obtain ⟨w, hw, hpair⟩ := h
  unfold avieJBad at hw
  rw [List.mem_filter] at hw
  obtain ⟨hmem, hbad⟩ := hw
  cases hpair
  exact ⟨w, hmem, by simpa using hbad, rfl, rfl⟩

theorem avieKPrunes_mem {i k j : Nat} {idx : Int} {dj dk : DomC}
    {l : Literal} {reason : Clause}
    (h : (l, reason) ∈ avieKPrunes i k j idx dj dk) :
    ∃ w : Int, w ∈ intCandidates dk ∧ dj.memIntView w = false ∧
      l = posNe k w ∧ reason = [posNe k w, posNe i idx, negNe j w] := by
  unfold avieKPrunes at h
  rw [List.mem_map] at h
  obtain ⟨w, hw, hpair⟩ := h
  unfold avieKBad at hw
  rw [List.mem_filter] at hw
  obtain ⟨hmem, hbad⟩ := hw
  cases hpair
  exact ⟨w, hmem, by simpa using hbad, rfl, rfl⟩

theorem safePrunes_mem {d : DomC} {ps : List (Literal × Clause)}
    {q : Literal × Clause} (h : q ∈ safePrunes d ps) : q ∈ ps := by
  unfold safePrunes at h
  cases ps with
  | nil => simp at h
  | cons p ps' =>
      dsimp only at h
      split at h
      · exact h
      · simp at h

theorem avieFixedPrunes_mem {i k j : Nat} {idx : Int} {dj dk : DomC}
    {l : Literal} {reason : Clause}
    (h : (l, reason) ∈ avieFixedPrunes i k j idx dj dk) :
    (dj.fixedValue = none ∧ ∃ w : Int, w ∈ intCandidates dj ∧
        dk.memIntView w = false ∧
        l = posNe j w ∧ reason = [posNe j w, posNe i idx, negNe k w]) ∨
    (dk.fixedValue = none ∧ ∃ w : Int, w ∈ intCandidates dk ∧
        dj.memIntView w = false ∧
        l = posNe k w ∧ reason = [posNe k w, posNe i idx, negNe j w]) := by
  unfold avieFixedPrunes at h
  rcases List.mem_append.mp h with h1 | h2
  · split at h1
    · simp at h1
    · rename_i hfix
      obtain ⟨w, hw, hbad, hl, hr⟩ := avieJPrunes_mem (safePrunes_mem h1)
      exact Or.inl ⟨hfix, w, hw, hbad, hl, hr⟩
  · split at h2
    · simp at h2
    · rename_i hfix
      obtain ⟨w, hw, hbad, hl, hr⟩ := avieKPrunes_mem (safePrunes_mem h2)
      exact Or.inr ⟨hfix, w, hw, hbad, hl, hr⟩

theorem avieIndexPrunes_mem {doms : Array DomC} {is : List Nat} {i k : Nat}
    {di dk : DomC} {l : Literal} {reason : Clause}
    (h : (l, reason) ∈ avieIndexPrunes doms is i k di dk) :
    ∃ idx : Int, idx ∈ intCandidates di ∧
      avieBadIndexPair? doms is i k dk idx = some (l, reason) := by
  unfold avieIndexPrunes at h
  rw [List.mem_filterMap] at h
  obtain ⟨idx, hidx, hf⟩ := h
  exact ⟨idx, hidx, hf⟩

theorem avieNoSuppPrunes_mem {doms : Array DomC} {is : List Nat} {k : Nat}
    {dk : DomC} {l : Literal} {reason : Clause}
    (h : (l, reason) ∈ avieNoSuppPrunes doms is k dk) :
    ∃ w : Int, w ∈ intCandidates dk ∧ dk.fixedValue = none ∧
      is.all (fun j => !(doms.getD j DomC.empty).memIntView w) = true ∧
      l = posNe k w ∧ reason = posNe k w :: is.map (fun j => negNe j w) := by
  unfold avieNoSuppPrunes at h
  split at h
  · simp at h
  · rename_i hfix
    rw [List.mem_filterMap] at h
    obtain ⟨w, hw, hf⟩ := h
    split at hf
    · rename_i hall
      cases hf
      exact ⟨w, hw, hfix, hall, rfl, rfl⟩
    · simp at hf

theorem avieGeneralPrunes_mem {doms : Array DomC} {is : List Nat} {i k : Nat}
    {di dk : DomC} {l : Literal} {reason : Clause}
    (hfixi : di.fixedValue = none)
    (h : (l, reason) ∈ avieGeneralPrunes doms is i k di dk) :
    (∃ idx : Int, idx ∈ intCandidates di ∧
        avieBadIndexPair? doms is i k dk idx = some (l, reason)) ∨
    (∃ w : Int, w ∈ intCandidates dk ∧ dk.fixedValue = none ∧
        is.all (fun j => !(doms.getD j DomC.empty).memIntView w) = true ∧
        l = posNe k w ∧ reason = posNe k w :: is.map (fun j => negNe j w)) := by
  unfold avieGeneralPrunes at h
  rcases List.mem_append.mp h with h1 | h2
  · exact Or.inl (avieIndexPrunes_mem (safePrunes_mem h1))
  · exact Or.inr (avieNoSuppPrunes_mem (safePrunes_mem h2))

/-! ### Stage-2 entailment of the pure clauses -/

theorem avie_entailed_out (p : CompiledProblem DomConstraint) (is : List Nat)
    (i k : Nat) (hmem : DomConstraint.arrayVarIntElementSlot is i k ∈ p.constraints)
    {idx : Int} (hnone : avieEntry is idx = none) :
    Entailed p [posNe i idx] := by
  intro b _ hacc
  have hs : (DomConstraint.arrayVarIntElementSlot is i k).SatisfiedBy b :=
    (DomConstraint.satisfiedB_iff _ _).mp (accepts_satisfiedB hacc hmem)
  exact avieResOut_entailed hs hnone

theorem avie_entailed_J (p : CompiledProblem DomConstraint) (is : List Nat)
    (i k : Nat) (hmem : DomConstraint.arrayVarIntElementSlot is i k ∈ p.constraints)
    {idx : Int} {j : Nat} {w : Int} (he : avieEntry is idx = some j) :
    Entailed p [posNe j w, posNe i idx, negNe k w] := by
  intro b _ hacc
  have hs : (DomConstraint.arrayVarIntElementSlot is i k).SatisfiedBy b :=
    (DomConstraint.satisfiedB_iff _ _).mp (accepts_satisfiedB hacc hmem)
  exact avieResJ_entailed hs he

theorem avie_entailed_K (p : CompiledProblem DomConstraint) (is : List Nat)
    (i k : Nat) (hmem : DomConstraint.arrayVarIntElementSlot is i k ∈ p.constraints)
    {idx : Int} {j : Nat} {w : Int} (he : avieEntry is idx = some j) :
    Entailed p [posNe k w, posNe i idx, negNe j w] := by
  intro b _ hacc
  have hs : (DomConstraint.arrayVarIntElementSlot is i k).SatisfiedBy b :=
    (DomConstraint.satisfiedB_iff _ _).mp (accepts_satisfiedB hacc hmem)
  exact avieResK_entailed hs he

theorem avie_entailed_pinVal (p : CompiledProblem DomConstraint) (is : List Nat)
    (i k : Nat) (hmem : DomConstraint.arrayVarIntElementSlot is i k ∈ p.constraints)
    {idx : Int} {j : Nat} {v : Int} (he : avieEntry is idx = some j) :
    Entailed p [posNe i idx, posNe k v, negNe j v] := by
  intro b _ hacc
  have hs : (DomConstraint.arrayVarIntElementSlot is i k).SatisfiedBy b :=
    (DomConstraint.satisfiedB_iff _ _).mp (accepts_satisfiedB hacc hmem)
  exact avieResPinVal_entailed hs he

theorem avie_entailed_single (p : CompiledProblem DomConstraint) (is : List Nat)
    (i k : Nat) (hmem : DomConstraint.arrayVarIntElementSlot is i k ∈ p.constraints)
    {idx : Int} {j : Nat} {w : Int} (he : avieEntry is idx = some j) :
    Entailed p [posNe i idx, posNe j w, negNe k w] := by
  intro b _ hacc
  have hs : (DomConstraint.arrayVarIntElementSlot is i k).SatisfiedBy b :=
    (DomConstraint.satisfiedB_iff _ _).mp (accepts_satisfiedB hacc hmem)
  exact avieResSingle_entailed hs he

theorem avie_entailed_below (p : CompiledProblem DomConstraint) (is : List Nat)
    (i k : Nat) (hmem : DomConstraint.arrayVarIntElementSlot is i k ∈ p.constraints)
    {idx : Int} {j : Nat} {mx mn : Int} (he : avieEntry is idx = some j)
    (hlt : mx < mn) :
    Entailed p [posNe i idx, negLe j mx, posLe k (mn - 1)] := by
  intro b _ hacc
  have hs : (DomConstraint.arrayVarIntElementSlot is i k).SatisfiedBy b :=
    (DomConstraint.satisfiedB_iff _ _).mp (accepts_satisfiedB hacc hmem)
  exact avieResBelow_entailed hs he hlt

theorem avie_entailed_above (p : CompiledProblem DomConstraint) (is : List Nat)
    (i k : Nat) (hmem : DomConstraint.arrayVarIntElementSlot is i k ∈ p.constraints)
    {idx : Int} {j : Nat} {mx mn : Int} (he : avieEntry is idx = some j)
    (hlt : mx < mn) :
    Entailed p [posNe i idx, negLe k mx, posLe j (mn - 1)] := by
  intro b _ hacc
  have hs : (DomConstraint.arrayVarIntElementSlot is i k).SatisfiedBy b :=
    (DomConstraint.satisfiedB_iff _ _).mp (accepts_satisfiedB hacc hmem)
  exact avieResAbove_entailed hs he hlt

theorem avie_entailed_noSupp (p : CompiledProblem DomConstraint) (is : List Nat)
    (i k : Nat) (hmem : DomConstraint.arrayVarIntElementSlot is i k ∈ p.constraints)
    {w : Int} :
    Entailed p (posNe k w :: is.map (fun j => negNe j w)) := by
  intro b _ hacc
  have hs : (DomConstraint.arrayVarIntElementSlot is i k).SatisfiedBy b :=
    (DomConstraint.satisfiedB_iff _ _).mp (accepts_satisfiedB hacc hmem)
  exact avieResNoSupp_entailed hs

/-- Inversion of the result-pinned unsupported-index builder. -/
theorem avieBadIndexPinVal?_entailed (p : CompiledProblem DomConstraint)
    (is : List Nat) (i k j : Nat)
    (hmem : DomConstraint.arrayVarIntElementSlot is i k ∈ p.constraints)
    {dk dj : DomC} {idx : Int} {l : Literal} {reason : Clause}
    (he : avieEntry is idx = some j)
    (hf : avieBadIndexPinVal? i k j dk dj idx = some (l, reason)) :
    Entailed p reason := by
  unfold avieBadIndexPinVal? at hf
  cases hfk : dk.fixedValue with
  | none =>
      simp only [hfk] at hf
      simp at hf
  | some v =>
      cases v with
      | int w =>
          simp only [hfk] at hf
          by_cases hm : dj.memIntView w = true
          · rw [if_pos hm] at hf
            simp at hf
          · rw [if_neg hm] at hf
            cases hf
            exact avie_entailed_pinVal p is i k hmem he
      | bool b =>
          simp only [hfk] at hf
          simp at hf
      | setOfInt s =>
          simp only [hfk] at hf
          simp at hf
      | array xs =>
          simp only [hfk] at hf
          simp at hf

/-- Inversion of the explicit-slot unsupported-index builder. -/
theorem avieBadIndexPairOf?_entailed (p : CompiledProblem DomConstraint)
    (is : List Nat) (i k j : Nat)
    (hmem : DomConstraint.arrayVarIntElementSlot is i k ∈ p.constraints)
    {dk dj : DomC} {idx : Int} {l : Literal} {reason : Clause}
    (he : avieEntry is idx = some j)
    (hf : avieBadIndexPairOf? i k j dk dj idx = some (l, reason)) :
    Entailed p reason := by
  unfold avieBadIndexPairOf? at hf
  cases hb : intBounds dj with
  | none =>
      rw [hb] at hf
      simp at hf
  | some p =>
      obtain ⟨jlo, jhi⟩ := p
      cases hbk : intBounds dk with
      | none =>
          rw [hb, hbk] at hf
          simp at hf
      | some q =>
          obtain ⟨klo, khi⟩ := q
          simp only [hb, hbk] at hf
          by_cases hlt : jhi < klo
          · rw [if_pos hlt] at hf
            cases hf
            exact avie_entailed_below p is i k hmem he hlt
          · rw [if_neg hlt] at hf
            by_cases hlt2 : khi < jlo
            · rw [if_pos hlt2] at hf
              cases hf
              exact avie_entailed_above p is i k hmem he hlt2
            · rw [if_neg hlt2] at hf
              cases hfix : dj.fixedValue with
              | none =>
                  simp only [hfix] at hf
                  exact avieBadIndexPinVal?_entailed p is i k j hmem he hf
              | some v =>
                  cases v with
                  | int w =>
                      simp only [hfix] at hf
                      by_cases hmemv : dk.memIntView w = true
                      · rw [if_pos hmemv] at hf
                        simp at hf
                      · rw [if_neg hmemv] at hf
                        cases hf
                        exact avie_entailed_single p is i k hmem he
                  | bool b =>
                      simp only [hfix] at hf
                      exact avieBadIndexPinVal?_entailed p is i k j hmem he hf
                  | setOfInt s =>
                      simp only [hfix] at hf
                      exact avieBadIndexPinVal?_entailed p is i k j hmem he hf
                  | array xs =>
                      simp only [hfix] at hf
                      exact avieBadIndexPinVal?_entailed p is i k j hmem he hf

/-- Inversion of the general-branch unsupported-index pair builder. -/
theorem avieBadIndexPair?_entailed (p : CompiledProblem DomConstraint)
    (is : List Nat) (i k : Nat)
    (hmem : DomConstraint.arrayVarIntElementSlot is i k ∈ p.constraints)
    (doms : Array DomC) (dk : DomC) {idx : Int} {l : Literal}
    {reason : Clause}
    (hf : avieBadIndexPair? doms is i k dk idx = some (l, reason)) :
    Entailed p reason := by
  unfold avieBadIndexPair? at hf
  cases he : avieEntry is idx with
  | none =>
      rw [he] at hf
      cases hf
      exact avie_entailed_out p is i k hmem he
  | some j =>
      rw [he] at hf
      exact avieBadIndexPairOf?_entailed p is i k j hmem he hf

theorem aviePrunePairs_entailed (p : CompiledProblem DomConstraint)
    (is : List Nat) (i k : Nat)
    (hmem : DomConstraint.arrayVarIntElementSlot is i k ∈ p.constraints)
    (doms : Array DomC) {l : Literal} {reason : Clause}
    (h : (l, reason) ∈ aviePrunePairs doms is i k) : Entailed p reason := by
  unfold aviePrunePairs aviePrunePairsOf at h
  split at h
  · rename_i ilo ihi klo khi hbi hbk
    cases hfix : (doms.getD i DomC.empty).fixedValue with
    | none =>
        simp only [hfix] at h
        obtain (⟨idx, hidx, hf⟩ |
          ⟨w, hw, hfixk, hall, rfl, rfl⟩) := avieGeneralPrunes_mem hfix h
        · exact avieBadIndexPair?_entailed p is i k hmem doms
            (doms.getD k DomC.empty) hf
        · exact avie_entailed_noSupp p is i k hmem
    | some v =>
        cases v with
        | int idx =>
            simp only [hfix] at h
            cases he : avieEntry is idx with
            | none =>
                simp only [he] at h
                simp at h
            | some j =>
                simp only [he] at h
                split at h
                · simp at h
                · rename_i jlo jhi hbj
                  split at h
                  · simp at h
                  · split at h
                    · simp at h
                    · obtain (⟨_, w, hw, hbad, rfl, rfl⟩ |
                        ⟨_, w, hw, hbad, rfl, rfl⟩) := avieFixedPrunes_mem h
                      · exact avie_entailed_J p is i k hmem he
                      · exact avie_entailed_K p is i k hmem he
        | bool b => simp only [hfix] at h; simp at h
        | setOfInt s => simp only [hfix] at h; simp at h
        | array xs => simp only [hfix] at h; simp at h
  · simp at h

/-- Inversion of the fixed-index value conflict. -/
theorem avieFixedConflict?_cases {doms : Array DomC} {i k : Nat} {idx : Int}
    {j : Nat} {ls : List Literal}
    (h : avieFixedConflict? doms i k idx j = some ls) :
    (∃ w : Int, (doms.getD j DomC.empty).fixedValue = some (.int w) ∧
        (doms.getD k DomC.empty).memIntView w = false ∧
        ls = [posNe j w, posNe i idx, negNe k w]) ∨
    (∃ w : Int, (doms.getD k DomC.empty).fixedValue = some (.int w) ∧
        (doms.getD j DomC.empty).memIntView w = false ∧
        ls = [posNe k w, posNe i idx, negNe j w]) := by
  unfold avieFixedConflict? avieFixedConflictOf? at h
  split at h
  · rename_i w hfix
    split at h
    · simp at h
    · rename_i hbad
      cases h
      exact Or.inl ⟨w, hfix, by simpa using hbad, rfl⟩
  · split at h
    · rename_i w hfix
      split at h
      · simp at h
      · rename_i hbad
        cases h
        exact Or.inr ⟨w, hfix, by simpa using hbad, rfl⟩
    · simp at h

/-- Evaluation of every stage-2 prune: the pivot is unassigned and all
other reason literals are false. -/
theorem aviePrunePairs_eval (p : CompiledProblem DomConstraint)
    (is : List Nat) (i k : Nat)
    (hmem : DomConstraint.arrayVarIntElementSlot is i k ∈ p.constraints)
    (view : EngineView)
    (hWF : ViewWF view (dcSlotsFull (.arrayVarIntElementSlot is i k)).toArray)
    {l : Literal} {reason : Clause}
    (h : (l, reason) ∈ aviePrunePairs view.doms is i k) :
    (view.doms.getD l.atom.slot DomC.empty).evalLit l = none ∧
      ∀ q ∈ reason, q ≠ l →
        (view.doms.getD q.atom.slot DomC.empty).evalLit q = some false := by
  have hWF' : ViewWF view (is ++ [i, k]).toArray := by
    simpa [dcSlotsFull] using hWF
  have hdi_wf : (view.doms.getD i DomC.empty).WF :=
    hWF'.dom_wf (s := i) (by simp)
  have hdk_wf : (view.doms.getD k DomC.empty).WF :=
    hWF'.dom_wf (s := k) (by simp)
  unfold aviePrunePairs aviePrunePairsOf at h
  split at h
  · rename_i ilo ihi klo khi hbi hbk
    split at h
    · rename_i idx hfix
      split at h
      · simp at h
      · rename_i j hent
        split at h
        · simp at h
        · rename_i jlo jhi hbj
          split at h
          · simp at h
          · split at h
            · simp at h
            · have hdi_mem : (view.doms.getD i DomC.empty).mem (.int idx) = true :=
                (DomC.fixedValue_sound _ hdi_wf hfix).1
              have hipos : (view.doms.getD i DomC.empty).evalLit (posNe i idx) = some false :=
                DomC.evalLit_posNe_of_fixed hfix hdi_mem
              have hdj_wf : (view.doms.getD j DomC.empty).WF :=
                hWF'.dom_wf (s := j) (by simp [avieEntry_mem hent])
              rcases avieFixedPrunes_mem h with
                ⟨hfvj, w, hw, hbadk, rfl, rfl⟩ |
                ⟨hfvk, w, hw, hbadj, rfl, rfl⟩
              · have hdjm : (view.doms.getD j DomC.empty).mem (.int w) = true :=
                  mem_intCandidates hw
                have hjn : (view.doms.getD j DomC.empty).evalLit (posNe j w) = none := by
                  have := DomC.evalLit_neLit_none_of_not_fixed
                    (d := view.doms.getD j DomC.empty) (s := j) (v := .int w) hfvj hdjm
                  simpa [neLit] using this
                refine ⟨hjn, ?_⟩
                intro q hq hne
                rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl
                · exact absurd rfl hne
                · simpa [posNe, Atom.slot] using hipos
                · simpa [negNe, Atom.slot] using
                    DomC.evalLit_negNe_false_of_not_memIntView
                      (view.doms.getD k DomC.empty) k hbadk
              · have hdkm : (view.doms.getD k DomC.empty).mem (.int w) = true :=
                  mem_intCandidates hw
                have hkn : (view.doms.getD k DomC.empty).evalLit (posNe k w) = none := by
                  have := DomC.evalLit_neLit_none_of_not_fixed
                    (d := view.doms.getD k DomC.empty) (s := k) (v := .int w) hfvk hdkm
                  simpa [neLit] using this
                refine ⟨hkn, ?_⟩
                intro q hq hne
                rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl
                · exact absurd rfl hne
                · simpa [posNe, Atom.slot] using hipos
                · simpa [negNe, Atom.slot] using
                    DomC.evalLit_negNe_false_of_not_memIntView
                      (view.doms.getD j DomC.empty) j hbadj
    · simp at h
    · rename_i hfix
      have hgen := avieGeneralPrunes_mem
        (di := view.doms.getD i DomC.empty) hfix h
      rcases hgen with
        ⟨idx, hidx, hf⟩ |
        ⟨w, hw, hfixk, hall, hll, hrr⟩
      · have hdix : (view.doms.getD i DomC.empty).mem (.int idx) = true :=
          mem_intCandidates hidx
        have hipos : (view.doms.getD i DomC.empty).evalLit (posNe i idx) = none := by
          have := DomC.evalLit_neLit_none_of_not_fixed
            (d := view.doms.getD i DomC.empty) (s := i) (v := .int idx) hfix hdix
          simpa [neLit] using this
        unfold avieBadIndexPair? at hf
        split at hf
        · rename_i hnone
          cases hf
          refine ⟨hipos, ?_⟩
          intro q hq hne
          rw [List.mem_singleton] at hq
          subst hq
          exact absurd rfl hne
        · rename_i j hent
          have hdj_wf : (view.doms.getD j DomC.empty).WF :=
            hWF'.dom_wf (s := j) (by simp [avieEntry_mem hent])
          unfold avieBadIndexPairOf? at hf
          split at hf
          · rename_i jlo jhi klo2 khi2 hbj hbk2
            have hbj' := intBounds_some_iff.mp hbj
            have hbk2' := intBounds_some_iff.mp hbk2
            have hdjle : jlo ≤ jhi :=
              DomC.lo?_le_hi? _ hdj_wf hbj'.1 hbj'.2
            have hdkle : klo2 ≤ khi2 :=
              DomC.lo?_le_hi? _ hdk_wf hbk2'.1 hbk2'.2
            split at hf
            · rename_i hlt
              cases hf
              refine ⟨hipos, ?_⟩
              intro q hq hne
              rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hq
              rcases hq with rfl | rfl | rfl
              · exact absurd rfl hne
              · simpa [negLe, Atom.slot] using
                  evalLit_negLe_false_of_hi_le
                    (d := view.doms.getD j DomC.empty)
                    hbj'.1 hbj'.2 (Int.le_refl jhi) (by omega)
              · simpa [posLe, Atom.slot] using
                  evalLit_posLe_false_of_lo_gt
                    (d := view.doms.getD k DomC.empty)
                    hbk2'.1 hbk2'.2 (by omega) (by omega)
            · split at hf
              · rename_i hlt2
                cases hf
                refine ⟨hipos, ?_⟩
                intro q hq hne
                rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl
                · exact absurd rfl hne
                · simpa [negLe, Atom.slot] using
                    evalLit_negLe_false_of_hi_le
                      (d := view.doms.getD k DomC.empty)
                      hbk2'.1 hbk2'.2 (Int.le_refl khi2) (by omega)
                · simpa [posLe, Atom.slot] using
                    evalLit_posLe_false_of_lo_gt
                      (d := view.doms.getD j DomC.empty)
                      hbj'.1 hbj'.2 (by omega) (by omega)
              · split at hf
                · rename_i w hfw
                  split at hf
                  · simp at hf
                  · rename_i hbad
                    cases hf
                    refine ⟨hipos, ?_⟩
                    intro q hq hne
                    rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hq
                    rcases hq with rfl | rfl | rfl
                    · exact absurd rfl hne
                    · have hmemw : (view.doms.getD j DomC.empty).mem (.int w) = true :=
                        (DomC.fixedValue_sound _ hdj_wf hfw).1
                      simpa [posNe, Atom.slot] using
                        DomC.evalLit_posNe_of_fixed hfw hmemw
                    · simpa [negNe, Atom.slot] using
                        DomC.evalLit_negNe_false_of_not_memIntView
                          (view.doms.getD k DomC.empty) k (by simpa using hbad)
                · unfold avieBadIndexPinVal? at hf
                  split at hf
                  · rename_i w hfw
                    split at hf
                    · simp at hf
                    · rename_i hbad
                      cases hf
                      refine ⟨hipos, ?_⟩
                      intro q hq hne
                      rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hq
                      rcases hq with rfl | rfl | rfl
                      · exact absurd rfl hne
                      · have hmemw : (view.doms.getD k DomC.empty).mem (.int w) = true :=
                          (DomC.fixedValue_sound _ hdk_wf hfw).1
                        simpa [posNe, Atom.slot] using
                          DomC.evalLit_posNe_of_fixed hfw hmemw
                      · simpa [negNe, Atom.slot] using
                          DomC.evalLit_negNe_false_of_not_memIntView
                            (view.doms.getD j DomC.empty) j (by simpa using hbad)
                  · simp at hf
          · simp at hf
      · have hdkm : (view.doms.getD k DomC.empty).mem (.int w) = true :=
          mem_intCandidates hw
        have hkn : (view.doms.getD k DomC.empty).evalLit (posNe k w) = none := by
          have := DomC.evalLit_neLit_none_of_not_fixed
            (d := view.doms.getD k DomC.empty) (s := k) (v := .int w) hfixk hdkm
          simpa [neLit] using this
        subst hll
        subst hrr
        refine ⟨hkn, ?_⟩
        intro q hq hne
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact absurd rfl hne
        · rw [List.mem_map] at hq
          obtain ⟨j, hj, rfl⟩ := hq
          have hallj := List.all_eq_true.mp hall j hj
          have hbad : (view.doms.getD j DomC.empty).memIntView w = false := by
            simpa using hallj
          simpa [negNe, Atom.slot] using
            DomC.evalLit_negNe_false_of_not_memIntView
              (view.doms.getD j DomC.empty) j hbad
  · simp at h

/-- Inversion of the stage-2 conflict output. -/
theorem avieOut_conflict_cases {doms : Array DomC} {is : List Nat} {i k : Nat}
    {ls : List Literal} (h : avieOut doms is i k = .conflict ls) :
    (∃ idx : Int, (doms.getD i DomC.empty).fixedValue = some (.int idx) ∧
        avieEntry is idx = none ∧ ls = [posNe i idx]) ∨
    (∃ (idx : Int) (j : Nat) (jlo jhi klo khi : Int),
        (doms.getD i DomC.empty).fixedValue = some (.int idx) ∧
        avieEntry is idx = some j ∧
        intBounds (doms.getD j DomC.empty) = some (jlo, jhi) ∧
        intBounds (doms.getD k DomC.empty) = some (klo, khi) ∧
        jhi < klo ∧ ls = [posNe i idx, negLe j jhi, posLe k (klo - 1)]) ∨
    (∃ (idx : Int) (j : Nat) (jlo jhi klo khi : Int),
        (doms.getD i DomC.empty).fixedValue = some (.int idx) ∧
        avieEntry is idx = some j ∧
        intBounds (doms.getD j DomC.empty) = some (jlo, jhi) ∧
        intBounds (doms.getD k DomC.empty) = some (klo, khi) ∧
        khi < jlo ∧ ls = [posNe i idx, negLe k khi, posLe j (jlo - 1)]) ∨
    (∃ (idx : Int) (j : Nat),
        (doms.getD i DomC.empty).fixedValue = some (.int idx) ∧
        avieEntry is idx = some j ∧
        ((∃ w : Int, (doms.getD j DomC.empty).fixedValue = some (.int w) ∧
            (doms.getD k DomC.empty).memIntView w = false ∧
            ls = [posNe j w, posNe i idx, negNe k w]) ∨
         (∃ w : Int, (doms.getD k DomC.empty).fixedValue = some (.int w) ∧
            (doms.getD j DomC.empty).memIntView w = false ∧
            ls = [posNe k w, posNe i idx, negNe j w]))) := by
  unfold avieOut avieOutOf at h
  split at h
  · rename_i ilo ihi klo khi hbi hbk
    split at h
    · rename_i idx hfix
      split at h
      · rename_i hnone
        cases h
        exact Or.inl ⟨idx, hfix, hnone, rfl⟩
      · rename_i j hent
        split at h
        · cases h
        · rename_i jlo jhi hbj
          split at h
          · rename_i hlt
            cases h
            exact Or.inr (Or.inl
              ⟨idx, j, jlo, jhi, klo, khi, hfix, hent, hbj, hbk, hlt, rfl⟩)
          · split at h
            · rename_i hlt2
              cases h
              exact Or.inr (Or.inr (Or.inl
                ⟨idx, j, jlo, jhi, klo, khi, hfix, hent, hbj, hbk, hlt2, rfl⟩))
            · split at h
              · rename_i lsc hfc
                injection h with hls
                subst hls
                rcases avieFixedConflict?_cases hfc with
                  ⟨w, hfw, hbad, rfl⟩ | ⟨w, hfw, hbad, rfl⟩
                · exact Or.inr (Or.inr (Or.inr
                    ⟨idx, j, hfix, hent, Or.inl ⟨w, hfw, hbad, rfl⟩⟩))
                · exact Or.inr (Or.inr (Or.inr
                    ⟨idx, j, hfix, hent, Or.inr ⟨w, hfw, hbad, rfl⟩⟩))
              · dsimp only at h
                split at h
                · cases h
                · cases h
    · cases h
    · dsimp only at h
      split at h
      · cases h
      · cases h
  · cases h

/-- Inversion of the stage-2 prune output. -/
theorem avieOut_prune_cases {doms : Array DomC} {is : List Nat} {i k : Nat}
    {pairs : List (Literal × Clause)}
    (h : avieOut doms is i k = .prune pairs) :
    pairs = aviePrunePairs doms is i k ∧
      ((∃ idx : Int, (doms.getD i DomC.empty).fixedValue = some (.int idx)) ∨
       (doms.getD i DomC.empty).fixedValue = none) := by
  unfold avieOut avieOutOf at h
  split at h
  · rename_i ilo ihi klo khi hbi hbk
    split at h
    · rename_i idx hfix
      split at h
      · cases h
      · rename_i j hent
        split at h
        · cases h
        · rename_i jlo jhi hbj
          split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · dsimp only at h
                split at h
                · rename_i lsc hfc
                  cases h
                · injection h with hp
                  exact ⟨hp.symm, Or.inl ⟨idx, hfix⟩⟩
    · cases h
    · rename_i hfix
      dsimp only at h
      split at h
      · cases h
      · injection h with hp
        exact ⟨hp.symm, Or.inr hfix⟩
  · cases h

/-! ### The stage-2 builder -/

/-- The variable-table integer element propagator. -/
def arrayVarIntElementPropWith (p : CompiledProblem DomConstraint) (T : LitTable)
    (is : List Nat) (i k : Nat)
    (hmem : DomConstraint.arrayVarIntElementSlot is i k ∈ p.constraints) : PropV2 p T :=
  let isa := is.toArray
  { vars := (dcSlotsFull (.arrayVarIntElementSlot is i k)).toArray
    events := ((is.map fun j => (j, EventKind.bounds)) ++
      [(i, EventKind.bounds), (k, EventKind.bounds),
        (i, EventKind.fix), (k, EventKind.fix)]).toArray
    run := fun view =>
      match hout : avieOutOfFA view.doms isa is i k
          (view.doms.getD i DomC.empty) (view.doms.getD k DomC.empty) with
      | .fix => .fix
      | .conflict ls =>
          .conflict (EClause.ofLiterals p T ls (by
            have hout' : avieOut view.doms is i k = .conflict ls := by
              rw [← avieOutOfFA_getD_eq view.doms is i k]
              exact hout
            rcases avieOut_conflict_cases hout' with
              ⟨idx, hfix, hnone, rfl⟩ |
              ⟨idx, j, jlo, jhi, klo, khi, hfix, hent, hbj, hbk, hlt, rfl⟩ |
              ⟨idx, j, jlo, jhi, klo, khi, hfix, hent, hbj, hbk, hlt, rfl⟩ |
              ⟨idx, j, hfix, hent, hrest⟩
            · exact avie_entailed_out p is i k hmem hnone
            · exact avie_entailed_below p is i k hmem hent hlt
            · exact avie_entailed_above p is i k hmem hent hlt
            · rcases hrest with ⟨w, hfw, hbad, rfl⟩ | ⟨w, hfw, hbad, rfl⟩
              · exact avie_entailed_J p is i k hmem hent
              · exact avie_entailed_K p is i k hmem hent))
      | .prune pairs =>
          .prune (mkElemPruneArray p T pairs
            (fun l reason hlr =>
              aviePrunePairs_entailed p is i k hmem view.doms (by
                have hout' : avieOut view.doms is i k = .prune pairs := by
                  rw [← avieOutOfFA_getD_eq view.doms is i k]
                  exact hout
                have hp := (avieOut_prune_cases hout').1
                rwa [hp] at hlr))) }

theorem arrayVarIntElementPropWith_run_conflict
    (p : CompiledProblem DomConstraint) (T : LitTable)
    (is : List Nat) (i k : Nat)
    (hmem : DomConstraint.arrayVarIntElementSlot is i k ∈ p.constraints)
    (view : EngineView)
    {ec : EClause p T}
    (h : (arrayVarIntElementPropWith p T is i k hmem).run view = .conflict ec) :
    (∃ idx : Int,
        (view.doms.getD i DomC.empty).fixedValue = some (.int idx) ∧
        avieEntry is idx = none ∧
        T.decodeClause ec.lits = [posNe i idx]) ∨
    (∃ (idx : Int) (j : Nat) (jlo jhi klo khi : Int),
        (view.doms.getD i DomC.empty).fixedValue = some (.int idx) ∧
        avieEntry is idx = some j ∧
        intBounds (view.doms.getD j DomC.empty) = some (jlo, jhi) ∧
        intBounds (view.doms.getD k DomC.empty) = some (klo, khi) ∧
        jhi < klo ∧
        T.decodeClause ec.lits =
          [posNe i idx, negLe j jhi, posLe k (klo - 1)]) ∨
    (∃ (idx : Int) (j : Nat) (jlo jhi klo khi : Int),
        (view.doms.getD i DomC.empty).fixedValue = some (.int idx) ∧
        avieEntry is idx = some j ∧
        intBounds (view.doms.getD j DomC.empty) = some (jlo, jhi) ∧
        intBounds (view.doms.getD k DomC.empty) = some (klo, khi) ∧
        khi < jlo ∧
        T.decodeClause ec.lits =
          [posNe i idx, negLe k khi, posLe j (jlo - 1)]) ∨
    (∃ (idx : Int) (j : Nat),
        (view.doms.getD i DomC.empty).fixedValue = some (.int idx) ∧
        avieEntry is idx = some j ∧
        ((∃ w : Int, (view.doms.getD j DomC.empty).fixedValue = some (.int w) ∧
            (view.doms.getD k DomC.empty).memIntView w = false ∧
            T.decodeClause ec.lits = [posNe j w, posNe i idx, negNe k w]) ∨
         (∃ w : Int, (view.doms.getD k DomC.empty).fixedValue = some (.int w) ∧
            (view.doms.getD j DomC.empty).memIntView w = false ∧
            T.decodeClause ec.lits = [posNe k w, posNe i idx, negNe j w]))) := by
  dsimp only [arrayVarIntElementPropWith] at h
  split at h
  · cases h
  · rename_i ls hout
    injection h with hec
    subst hec
    have hout' : avieOut view.doms is i k = .conflict ls := by
      rw [← avieOutOfFA_getD_eq view.doms is i k]
      exact hout
    rcases avieOut_conflict_cases hout' with
      ⟨idx, hfix, hnone, rfl⟩ |
      ⟨idx, j, jlo, jhi, klo, khi, hfix, hent, hbj, hbk, hlt, rfl⟩ |
      ⟨idx, j, jlo, jhi, klo, khi, hfix, hent, hbj, hbk, hlt, rfl⟩ |
      ⟨idx, j, hfix, hent, hrest⟩
    · exact Or.inl ⟨idx, hfix, hnone, LitTable.decodeClause_map_pLit T _⟩
    · exact Or.inr (Or.inl
        ⟨idx, j, jlo, jhi, klo, khi, hfix, hent, hbj, hbk, hlt,
          LitTable.decodeClause_map_pLit T _⟩)
    · exact Or.inr (Or.inr (Or.inl
        ⟨idx, j, jlo, jhi, klo, khi, hfix, hent, hbj, hbk, hlt,
          LitTable.decodeClause_map_pLit T _⟩))
    · rcases hrest with ⟨w, hfw, hbad, rfl⟩ | ⟨w, hfw, hbad, rfl⟩
      · exact Or.inr (Or.inr (Or.inr
          ⟨idx, j, hfix, hent, Or.inl
            ⟨w, hfw, hbad, LitTable.decodeClause_map_pLit T _⟩⟩))
      · exact Or.inr (Or.inr (Or.inr
          ⟨idx, j, hfix, hent, Or.inr
            ⟨w, hfw, hbad, LitTable.decodeClause_map_pLit T _⟩⟩))
  · cases h

theorem arrayVarIntElementPropWith_conflict_entailed
    (p : CompiledProblem DomConstraint) (T : LitTable)
    (is : List Nat) (i k : Nat)
    (hmem : DomConstraint.arrayVarIntElementSlot is i k ∈ p.constraints)
    (view : EngineView)
    {ec : EClause p T}
    (h : (arrayVarIntElementPropWith p T is i k hmem).run view = .conflict ec) :
    Entailed p (T.decodeClause ec.lits) := by
  rcases arrayVarIntElementPropWith_run_conflict p T is i k hmem view h with
    ⟨idx, hfix, hnone, hdec⟩ |
    ⟨idx, j, jlo, jhi, klo, khi, hfix, hent, hbj, hbk, hlt, hdec⟩ |
    ⟨idx, j, jlo, jhi, klo, khi, hfix, hent, hbj, hbk, hlt, hdec⟩ |
    ⟨idx, j, hfix, hent, hrest⟩
  · rw [hdec]
    exact avie_entailed_out p is i k hmem hnone
  · rw [hdec]
    exact avie_entailed_below p is i k hmem hent hlt
  · rw [hdec]
    exact avie_entailed_above p is i k hmem hent hlt
  · rcases hrest with ⟨w, hfw, hbad, hdec⟩ | ⟨w, hfw, hbad, hdec⟩
    · rw [hdec]
      exact avie_entailed_J p is i k hmem hent
    · rw [hdec]
      exact avie_entailed_K p is i k hmem hent

theorem arrayVarIntElementPropWith_conflict_lits_false
    (p : CompiledProblem DomConstraint) (T : LitTable)
    (is : List Nat) (i k : Nat)
    (hmem : DomConstraint.arrayVarIntElementSlot is i k ∈ p.constraints)
    (view : EngineView)
    (hWF : ViewWF view
      (dcSlotsFull (.arrayVarIntElementSlot is i k)).toArray)
    {ec : EClause p T}
    (h : (arrayVarIntElementPropWith p T is i k hmem).run view = .conflict ec) :
    ∀ l ∈ T.decodeClause ec.lits,
      (view.doms.getD l.atom.slot DomC.empty).evalLit l = some false := by
  have hWF' : ViewWF view (is ++ [i, k]).toArray := by
    simpa [dcSlotsFull] using hWF
  have hdi_wf : (view.doms.getD i DomC.empty).WF :=
    hWF'.dom_wf (s := i) (by simp)
  have hdk_wf : (view.doms.getD k DomC.empty).WF :=
    hWF'.dom_wf (s := k) (by simp)
  rcases arrayVarIntElementPropWith_run_conflict p T is i k hmem view h with
    ⟨idx, hfix, hnone, hdec⟩ |
    ⟨idx, j, jlo, jhi, klo, khi, hfix, hent, hbj, hbk, hlt, hdec⟩ |
    ⟨idx, j, jlo, jhi, klo, khi, hfix, hent, hbj, hbk, hlt, hdec⟩ |
    ⟨idx, j, hfix, hent, hrest⟩
  · intro l hl
    rw [hdec] at hl
    rw [List.mem_singleton] at hl
    subst hl
    have hmem : (view.doms.getD i DomC.empty).mem (.int idx) = true :=
      (DomC.fixedValue_sound _ hdi_wf hfix).1
    exact DomC.evalLit_posNe_of_fixed hfix hmem
  · intro l hl
    rw [hdec] at hl
    rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hl
    have hbj' := intBounds_some_iff.mp hbj
    have hbk' := intBounds_some_iff.mp hbk
    have hdj_wf : (view.doms.getD j DomC.empty).WF :=
      hWF'.dom_wf (s := j) (by simp [avieEntry_mem hent])
    have hdjle : jlo ≤ jhi := DomC.lo?_le_hi? _ hdj_wf hbj'.1 hbj'.2
    have hdkle : klo ≤ khi := DomC.lo?_le_hi? _ hdk_wf hbk'.1 hbk'.2
    rcases hl with rfl | rfl | rfl
    · have hmem : (view.doms.getD i DomC.empty).mem (.int idx) = true :=
        (DomC.fixedValue_sound _ hdi_wf hfix).1
      exact DomC.evalLit_posNe_of_fixed hfix hmem
    · simpa [negLe, Atom.slot] using
        evalLit_negLe_false_of_hi_le
          (d := view.doms.getD j DomC.empty)
          hbj'.1 hbj'.2 (Int.le_refl jhi) (by omega)
    · simpa [posLe, Atom.slot] using
        evalLit_posLe_false_of_lo_gt
          (d := view.doms.getD k DomC.empty)
          hbk'.1 hbk'.2 (by omega) (by omega)
  · intro l hl
    rw [hdec] at hl
    rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hl
    have hbj' := intBounds_some_iff.mp hbj
    have hbk' := intBounds_some_iff.mp hbk
    have hdj_wf : (view.doms.getD j DomC.empty).WF :=
      hWF'.dom_wf (s := j) (by simp [avieEntry_mem hent])
    have hdjle : jlo ≤ jhi := DomC.lo?_le_hi? _ hdj_wf hbj'.1 hbj'.2
    have hdkle : klo ≤ khi := DomC.lo?_le_hi? _ hdk_wf hbk'.1 hbk'.2
    rcases hl with rfl | rfl | rfl
    · have hmem : (view.doms.getD i DomC.empty).mem (.int idx) = true :=
        (DomC.fixedValue_sound _ hdi_wf hfix).1
      exact DomC.evalLit_posNe_of_fixed hfix hmem
    · simpa [negLe, Atom.slot] using
        evalLit_negLe_false_of_hi_le
          (d := view.doms.getD k DomC.empty)
          hbk'.1 hbk'.2 (Int.le_refl khi) (by omega)
    · simpa [posLe, Atom.slot] using
        evalLit_posLe_false_of_lo_gt
          (d := view.doms.getD j DomC.empty)
          hbj'.1 hbj'.2 (by omega) (by omega)
  · rcases hrest with ⟨w, hfw, hbad, hdec⟩ | ⟨w, hfw, hbad, hdec⟩
    · intro l hl
      rw [hdec] at hl
      rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hl
      have hdj_wf : (view.doms.getD j DomC.empty).WF :=
        hWF'.dom_wf (s := j) (by simp [avieEntry_mem hent])
      rcases hl with rfl | rfl | rfl
      · have hmem : (view.doms.getD j DomC.empty).mem (.int w) = true :=
          (DomC.fixedValue_sound _ hdj_wf hfw).1
        exact DomC.evalLit_posNe_of_fixed hfw hmem
      · have hmem : (view.doms.getD i DomC.empty).mem (.int idx) = true :=
          (DomC.fixedValue_sound _ hdi_wf hfix).1
        exact DomC.evalLit_posNe_of_fixed hfix hmem
      · exact DomC.evalLit_negNe_false_of_not_memIntView
          (view.doms.getD k DomC.empty) k hbad
    · intro l hl
      rw [hdec] at hl
      rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hl
      have hdj_wf : (view.doms.getD j DomC.empty).WF :=
        hWF'.dom_wf (s := j) (by simp [avieEntry_mem hent])
      rcases hl with rfl | rfl | rfl
      · have hmem : (view.doms.getD k DomC.empty).mem (.int w) = true :=
          (DomC.fixedValue_sound _ hdk_wf hfw).1
        exact DomC.evalLit_posNe_of_fixed hfw hmem
      · have hmem : (view.doms.getD i DomC.empty).mem (.int idx) = true :=
          (DomC.fixedValue_sound _ hdi_wf hfix).1
        exact DomC.evalLit_posNe_of_fixed hfix hmem
      · exact DomC.evalLit_negNe_false_of_not_memIntView
          (view.doms.getD j DomC.empty) j hbad

theorem arrayVarIntElementPropWith_run_prune
    (p : CompiledProblem DomConstraint) (T : LitTable)
    (is : List Nat) (i k : Nat)
    (hmem : DomConstraint.arrayVarIntElementSlot is i k ∈ p.constraints)
    (view : EngineView)
    {ps : Array (PLit × EClause p T)}
    (h : (arrayVarIntElementPropWith p T is i k hmem).run view = .prune ps) :
    ∃ (pairs : List (Literal × Clause)),
      pairs = aviePrunePairs view.doms is i k ∧
      ((∃ idx : Int,
          (view.doms.getD i DomC.empty).fixedValue = some (.int idx)) ∨
       (view.doms.getD i DomC.empty).fixedValue = none) ∧
      (∀ q ∈ ps.toList, ∃ (l : Literal) (reason : Clause),
        (l, reason) ∈ pairs ∧ q.1.lit = l ∧ T.decodeClause q.2.lits = reason) := by
  dsimp only [arrayVarIntElementPropWith] at h
  split at h
  · cases h
  · cases h
  · rename_i pairs hout
    injection h with hps
    subst hps
    have hout' : avieOut view.doms is i k = .prune pairs := by
      rw [← avieOutOfFA_getD_eq view.doms is i k]
      exact hout
    obtain ⟨hpairs, hsource⟩ := avieOut_prune_cases hout'
    exact ⟨pairs, hpairs, hsource,
      fun q hq => mkElemPruneArray_mem p T pairs _ hq⟩

theorem arrayVarIntElementPropWith_prune_reason_entailed
    (p : CompiledProblem DomConstraint) (T : LitTable)
    (is : List Nat) (i k : Nat)
    (hmem : DomConstraint.arrayVarIntElementSlot is i k ∈ p.constraints)
    (view : EngineView)
    {ps : Array (PLit × EClause p T)}
    (h : (arrayVarIntElementPropWith p T is i k hmem).run view = .prune ps)
    {q : PLit × EClause p T} (hq : q ∈ ps.toList) :
    Entailed p (T.decodeClause q.2.lits) := by
  obtain ⟨pairs, hpairs, hsource, hmemq⟩ :=
    arrayVarIntElementPropWith_run_prune p T is i k hmem view h
  obtain ⟨l, reason, hlr, hlit, hdec⟩ := hmemq q hq
  rw [hdec]
  rw [hpairs] at hlr
  exact aviePrunePairs_entailed p is i k hmem view.doms hlr

theorem arrayVarIntElementPropWith_prune_lit_none
    (p : CompiledProblem DomConstraint) (T : LitTable)
    (is : List Nat) (i k : Nat)
    (hmem : DomConstraint.arrayVarIntElementSlot is i k ∈ p.constraints)
    (view : EngineView)
    (hWF : ViewWF view
      (dcSlotsFull (.arrayVarIntElementSlot is i k)).toArray)
    {ps : Array (PLit × EClause p T)}
    (h : (arrayVarIntElementPropWith p T is i k hmem).run view = .prune ps)
    {q : PLit × EClause p T} (hq : q ∈ ps.toList) :
    (view.doms.getD q.1.lit.atom.slot DomC.empty).evalLit q.1.lit = none ∧
      ∀ q' ∈ T.decodeClause q.2.lits, q' ≠ q.1.lit →
        (view.doms.getD q'.atom.slot DomC.empty).evalLit q' = some false := by
  obtain ⟨pairs, hpairs, hsource, hmemq⟩ :=
    arrayVarIntElementPropWith_run_prune p T is i k hmem view h
  obtain ⟨l, reason, hlr, hlit, hdec⟩ := hmemq q hq
  rw [hpairs] at hlr
  have hsound := aviePrunePairs_eval p is i k hmem view hWF hlr
  refine ⟨?_, ?_⟩
  · rw [hlit]
    exact hsound.1
  · intro q' hq' hne
    rw [hdec] at hq'
    exact hsound.2 q' hq' (by rwa [hlit] at hne)

/-! ### Malformed-input no-ops for the stage-2 decision -/

theorem avieOut_eq_fix_of_index_bounds_none {doms : Array DomC}
    {is : List Nat} {i k : Nat}
    (h : intBounds (doms.getD i DomC.empty) = none) :
    avieOut doms is i k = .fix := by
  unfold avieOut avieOutOf
  split
  · rename_i ilo ihi klo khi hbi hbk
    rw [h] at hbi
    simp at hbi
  · rfl

theorem avieOut_eq_fix_of_result_bounds_none {doms : Array DomC}
    {is : List Nat} {i k : Nat}
    (h : intBounds (doms.getD k DomC.empty) = none) :
    avieOut doms is i k = .fix := by
  unfold avieOut avieOutOf
  split
  · rename_i ilo ihi klo khi hbi hbk
    rw [h] at hbk
    simp at hbk
  · rfl

/-! ## Stage 3: the variable-table Boolean element -/

/-- A domain that is syntactically Boolean. -/
def boolOnlyB (d : DomC) : Bool :=
  match d with
  | .bool _ => true
  | _ => false

/-- The Boolean-table guard: the index is a usable integer slot, and the
result and every table slot are Boolean domains. -/
def avbeGuardB (doms : Array DomC) (is : List Nat) (i k : Nat) : Bool :=
  intSlotOkB (doms.getD i DomC.empty) &&
    (boolOnlyB (doms.getD k DomC.empty) &&
      is.all fun j => boolOnlyB (doms.getD j DomC.empty))

/-- Fixed-index Boolean prunes: when the result is fixed to `v`, remove
the opposite entry value; when the entry is fixed to `b`, remove the
opposite result value. -/
def avbeFixedPrunes (doms : Array DomC) (i k : Nat) (idx : Int) (j : Nat) :
    List (Literal × Clause) :=
  match (doms.getD k DomC.empty).fixedValue,
        (doms.getD j DomC.empty).fixedValue with
  | some (.bool v), none =>
      safePrunes (doms.getD j DomC.empty)
        [(posBool j v, [posNe i idx, posBool k (!v), posBool j v])]
  | none, some (.bool b) =>
      safePrunes (doms.getD k DomC.empty)
        [(posBool k b, [posNe i idx, posBool j (!b), posBool k b])]
  | _, _ => []

/-- The unsupported-index pair for a fixed selected Boolean slot: the
selected entry and the result are fixed to opposite Booleans. -/
def avbeBadIndexPair? (doms : Array DomC) (is : List Nat) (i k : Nat)
    (idx : Int) : Option (Literal × Clause) :=
  match avieEntry is idx with
  | none => some (posNe i idx, [posNe i idx])
  | some j =>
      match (doms.getD k DomC.empty).fixedValue,
            (doms.getD j DomC.empty).fixedValue with
      | some (.bool v), some (.bool b) =>
          if b == v then none
          else some (posNe i idx, [posNe i idx, posBool k (!v), posBool j v])
      | _, _ => none

/-- Unsupported index values in the Boolean general branch. -/
def avbeIndexPrunes (doms : Array DomC) (is : List Nat) (i k : Nat)
    (di : DomC) : List (Literal × Clause) :=
  (intCandidates di).filterMap fun idx => avbeBadIndexPair? doms is i k idx

/-- The prune list selected by the Boolean decision. -/
def avbePrunePairs (doms : Array DomC) (is : List Nat) (i k : Nat) :
    List (Literal × Clause) :=
  let di := doms.getD i DomC.empty
  let dk := doms.getD k DomC.empty
  match intBounds di, intBounds dk with
  | some _, some _ =>
      if !avbeGuardB doms is i k then []
      else
        match di.fixedValue with
        | some (.int idx) =>
            match avieEntry is idx with
            | none => []
            | some j => avbeFixedPrunes doms i k idx j
        | some _ => []
        | none => safePrunes di (avbeIndexPrunes doms is i k di)
  | _, _ => []

inductive AvbeOut where
  | fix
  | conflict (ls : List Literal)
  | prune (pairs : List (Literal × Clause))

/-- The pure Boolean decision. -/
def avbeOut (doms : Array DomC) (is : List Nat) (i k : Nat) : AvbeOut :=
  let di := doms.getD i DomC.empty
  let dk := doms.getD k DomC.empty
  match intBounds di, intBounds dk with
  | some _, some _ =>
      if !avbeGuardB doms is i k then .fix
      else
        match di.fixedValue with
        | some (.int idx) =>
            match avieEntry is idx with
            | none => .conflict [posNe i idx]
            | some j =>
                let dj := doms.getD j DomC.empty
                match dk.fixedValue, dj.fixedValue with
                | some (.bool v), some (.bool b) =>
                    if b == v then .fix
                    else .conflict [posNe i idx, posBool k (!v), posBool j v]
                | some (.bool _), _ =>
                    let ps := avbePrunePairs doms is i k
                    if ps.isEmpty then .fix else .prune ps
                | none, some (.bool _) =>
                    let ps := avbePrunePairs doms is i k
                    if ps.isEmpty then .fix else .prune ps
                | _, _ => .fix
        | some _ => .fix
        | none =>
            let ps := avbePrunePairs doms is i k
            if ps.isEmpty then .fix else .prune ps
  | _, _ => .fix

/-! ### Array/runtime twins for the Boolean-table element

`avbeOut` and `avbePrunePairs` rescan the table `is` through `avieEntry`
for every candidate index and recompute the guard on every call.  The twins
hoist the table to an `Array`, the index/result bounds and fixed values, and
the guard.  They are installed in compiled code only by `@[csimp]`; every
proof keeps using the list-based definitions. -/

/-- `avbeBadIndexPair?` with the table hoisted to an array. -/
def avbeBadIndexPairFA (doms : Array DomC) (isa : Array Nat) (i k : Nat)
    (idx : Int) : Option (Literal × Clause) :=
  match avieEntryA isa idx with
  | none => some (posNe i idx, [posNe i idx])
  | some j =>
      match (doms.getD k DomC.empty).fixedValue,
            (doms.getD j DomC.empty).fixedValue with
      | some (.bool v), some (.bool b) =>
          if b == v then none
          else some (posNe i idx, [posNe i idx, posBool k (!v), posBool j v])
      | _, _ => none

theorem avbeBadIndexPairFA_eq (doms : Array DomC) (is : List Nat) (i k : Nat)
    (idx : Int) :
    avbeBadIndexPairFA doms is.toArray i k idx =
      avbeBadIndexPair? doms is i k idx := by
  unfold avbeBadIndexPairFA avbeBadIndexPair?
  rw [avieEntryA_eq]

/-- `avbeIndexPrunes` with the table hoisted to an array. -/
def avbeIndexPrunesFA (doms : Array DomC) (isa : Array Nat) (i k : Nat)
    (di : DomC) : List (Literal × Clause) :=
  (intCandidates di).filterMap fun idx => avbeBadIndexPairFA doms isa i k idx

theorem avbeIndexPrunesFA_eq (doms : Array DomC) (is : List Nat) (i k : Nat)
    (di : DomC) :
    avbeIndexPrunesFA doms is.toArray i k di =
      avbeIndexPrunes doms is i k di := by
  unfold avbeIndexPrunesFA avbeIndexPrunes
  congr 1
  funext idx
  exact avbeBadIndexPairFA_eq doms is i k idx

/-- `avbePrunePairs` with the table, guard and domains hoisted. -/
def avbePrunePairsFA (doms : Array DomC) (isa : Array Nat) (i k : Nat)
    (di dk : DomC) (g : Bool) : List (Literal × Clause) :=
  match intBounds di, intBounds dk with
  | some _, some _ =>
      if !g then []
      else
        match di.fixedValue with
        | some (.int idx) =>
            match avieEntryA isa idx with
            | none => []
            | some j => avbeFixedPrunes doms i k idx j
        | some _ => []
        | none => safePrunes di (avbeIndexPrunesFA doms isa i k di)
  | _, _ => []

theorem avbePrunePairsFA_eq (doms : Array DomC) (is : List Nat) (i k : Nat) :
    avbePrunePairsFA doms is.toArray i k (doms.getD i DomC.empty)
        (doms.getD k DomC.empty) (avbeGuardB doms is i k) =
      avbePrunePairs doms is i k := by
  unfold avbePrunePairsFA avbePrunePairs
  simp only [avieEntryA_eq, avbeIndexPrunesFA_eq]

/-- `avbeOut` with the table, guard, bounds and fixed values hoisted. -/
def avbeOutFA (doms : Array DomC) (isa : Array Nat) (i k : Nat)
    (di dk : DomC) (bi bk : Option (Int × Int))
    (fi fk : Option Value) (g : Bool) : AvbeOut :=
  match bi, bk with
  | some _, some _ =>
      if !g then .fix
      else
        match fi with
        | some (.int idx) =>
            match avieEntryA isa idx with
            | none => .conflict [posNe i idx]
            | some j =>
                let dj := doms.getD j DomC.empty
                match fk, dj.fixedValue with
                | some (.bool v), some (.bool b) =>
                    if b == v then .fix
                    else .conflict [posNe i idx, posBool k (!v), posBool j v]
                | some (.bool _), _ =>
                    let ps := avbePrunePairsFA doms isa i k di dk g
                    if ps.isEmpty then .fix else .prune ps
                | none, some (.bool _) =>
                    let ps := avbePrunePairsFA doms isa i k di dk g
                    if ps.isEmpty then .fix else .prune ps
                | _, _ => .fix
        | some _ => .fix
        | none =>
            let ps := avbePrunePairsFA doms isa i k di dk g
            if ps.isEmpty then .fix else .prune ps
  | _, _ => .fix

theorem avbeOutFA_eq (doms : Array DomC) (is : List Nat) (i k : Nat) :
    avbeOutFA doms is.toArray i k (doms.getD i DomC.empty)
        (doms.getD k DomC.empty) (intBounds (doms.getD i DomC.empty))
        (intBounds (doms.getD k DomC.empty))
        (doms.getD i DomC.empty).fixedValue
        (doms.getD k DomC.empty).fixedValue (avbeGuardB doms is i k) =
      avbeOut doms is i k := by
  unfold avbeOutFA avbeOut
  simp only [avieEntryA_eq, avbePrunePairsFA_eq]

/-- Runtime twin of `avbeOut` used by compiled code only. -/
def avbeOutFast (doms : Array DomC) (is : List Nat) (i k : Nat) : AvbeOut :=
  avbeOutFA doms is.toArray i k (doms.getD i DomC.empty)
    (doms.getD k DomC.empty) (intBounds (doms.getD i DomC.empty))
    (intBounds (doms.getD k DomC.empty))
    (doms.getD i DomC.empty).fixedValue
    (doms.getD k DomC.empty).fixedValue (avbeGuardB doms is i k)

theorem avbeOutFast_eq (doms : Array DomC) (is : List Nat) (i k : Nat) :
    avbeOutFast doms is i k = avbeOut doms is i k := by
  unfold avbeOutFast
  exact avbeOutFA_eq doms is i k

@[csimp] theorem avbeOut_eq_fast : @avbeOut = @avbeOutFast := by
  funext doms is i k
  exact (avbeOutFast_eq doms is i k).symm

/-! ### Stage-3 membership lemmas -/

theorem avbeFixedPrunes_mem {doms : Array DomC} {i k : Nat} {idx : Int}
    {j : Nat} {l : Literal} {reason : Clause}
    (h : (l, reason) ∈ avbeFixedPrunes doms i k idx j) :
    (∃ v : Bool,
        (doms.getD k DomC.empty).fixedValue = some (.bool v) ∧
        (doms.getD j DomC.empty).fixedValue = none ∧
        l = posBool j v ∧
        reason = [posNe i idx, posBool k (!v), posBool j v]) ∨
    (∃ b : Bool,
        (doms.getD k DomC.empty).fixedValue = none ∧
        (doms.getD j DomC.empty).fixedValue = some (.bool b) ∧
        l = posBool k b ∧
        reason = [posNe i idx, posBool j (!b), posBool k b]) := by
  unfold avbeFixedPrunes at h
  split at h
  · rename_i v hfk hfjn
    have hp := safePrunes_mem h
    simp only [List.mem_singleton, Prod.mk.injEq] at hp
    exact Or.inl ⟨v, hfk, hfjn, hp.1, hp.2⟩
  · rename_i b hfkn hfjb
    have hp := safePrunes_mem h
    simp only [List.mem_singleton, Prod.mk.injEq] at hp
    exact Or.inr ⟨b, hfkn, hfjb, hp.1, hp.2⟩
  · simp at h

theorem avbeBadIndexPair?_mem {doms : Array DomC} {is : List Nat} {i k : Nat}
    {di : DomC} {l : Literal} {reason : Clause}
    (h : (l, reason) ∈ avbeIndexPrunes doms is i k di) :
    ∃ idx : Int, idx ∈ intCandidates di ∧
      avbeBadIndexPair? doms is i k idx = some (l, reason) := by
  unfold avbeIndexPrunes at h
  rw [List.mem_filterMap] at h
  obtain ⟨idx, hidx, hf⟩ := h
  exact ⟨idx, hidx, hf⟩

theorem avbeBadIndexPair?_cases {doms : Array DomC} {is : List Nat}
    {i k : Nat} {idx : Int} {l : Literal} {reason : Clause}
    (hf : avbeBadIndexPair? doms is i k idx = some (l, reason)) :
    (avieEntry is idx = none ∧ l = posNe i idx ∧
        reason = [posNe i idx]) ∨
    (∃ j : Nat, ∃ v b : Bool,
        avieEntry is idx = some j ∧
        (doms.getD k DomC.empty).fixedValue = some (.bool v) ∧
        (doms.getD j DomC.empty).fixedValue = some (.bool b) ∧
        b ≠ v ∧ l = posNe i idx ∧
        reason = [posNe i idx, posBool k (!v), posBool j v]) := by
  unfold avbeBadIndexPair? at hf
  split at hf
  · rename_i hnone
    cases hf
    exact Or.inl ⟨hnone, rfl, rfl⟩
  · rename_i j hent
    split at hf
    · rename_i v b hfk hfj
      by_cases hbv : b == v
      · rw [if_pos hbv] at hf
        simp at hf
      · rw [if_neg hbv] at hf
        cases hf
        exact Or.inr ⟨j, v, b, hent, hfk, hfj,
          by simpa using hbv, rfl, rfl⟩
    · simp at hf

/-! ### Stage-3 entailment -/

theorem avbe_entailed_out (p : CompiledProblem DomConstraint) (is : List Nat)
    (i k : Nat) (hmem : DomConstraint.arrayVarBoolElementSlot is i k ∈ p.constraints)
    {idx : Int} (hnone : avieEntry is idx = none) :
    Entailed p [posNe i idx] := by
  intro b _ hacc
  have hs : (DomConstraint.arrayVarBoolElementSlot is i k).SatisfiedBy b :=
    (DomConstraint.satisfiedB_iff _ _).mp (accepts_satisfiedB hacc hmem)
  exact avbeResOut_entailed hs hnone

theorem avbe_entailed_pinVal (p : CompiledProblem DomConstraint) (is : List Nat)
    (i k : Nat) (hmem : DomConstraint.arrayVarBoolElementSlot is i k ∈ p.constraints)
    {idx : Int} {j : Nat} {v : Bool} (he : avieEntry is idx = some j) :
    Entailed p [posNe i idx, posBool k (!v), posBool j v] := by
  intro b _ hacc
  have hs : (DomConstraint.arrayVarBoolElementSlot is i k).SatisfiedBy b :=
    (DomConstraint.satisfiedB_iff _ _).mp (accepts_satisfiedB hacc hmem)
  exact avbeResPinVal_entailed hs he

theorem avbe_entailed_single (p : CompiledProblem DomConstraint) (is : List Nat)
    (i k : Nat) (hmem : DomConstraint.arrayVarBoolElementSlot is i k ∈ p.constraints)
    {idx : Int} {j : Nat} {b : Bool} (he : avieEntry is idx = some j) :
    Entailed p [posNe i idx, posBool j (!b), posBool k b] := by
  intro b' _ hacc
  have hs : (DomConstraint.arrayVarBoolElementSlot is i k).SatisfiedBy b' :=
    (DomConstraint.satisfiedB_iff _ _).mp (accepts_satisfiedB hacc hmem)
  exact avbeResSingle_entailed hs he

theorem avbeBadIndexPair?_entailed (p : CompiledProblem DomConstraint)
    (is : List Nat) (i k : Nat)
    (hmem : DomConstraint.arrayVarBoolElementSlot is i k ∈ p.constraints)
    {idx : Int} {l : Literal} {reason : Clause}
    (hf : avbeBadIndexPair? doms is i k idx = some (l, reason)) :
    Entailed p reason := by
  rcases avbeBadIndexPair?_cases hf with
    ⟨hnone, rfl, rfl⟩ | ⟨j, v, b, hent, hfk, hfj, hne, rfl, rfl⟩
  · exact avbe_entailed_out p is i k hmem hnone
  · exact avbe_entailed_pinVal p is i k hmem hent

theorem avbePrunePairs_entailed (p : CompiledProblem DomConstraint)
    (is : List Nat) (i k : Nat)
    (hmem : DomConstraint.arrayVarBoolElementSlot is i k ∈ p.constraints)
    (doms : Array DomC) {l : Literal} {reason : Clause}
    (h : (l, reason) ∈ avbePrunePairs doms is i k) : Entailed p reason := by
  unfold avbePrunePairs at h
  dsimp only at h
  split at h
  · rename_i hbi hbk
    split at h
    · simp at h
    · rename_i hguard
      split at h
      · rename_i idx hfix
        split at h
        · simp at h
        · rename_i j hent
          rcases avbeFixedPrunes_mem h with
            ⟨v, hfk, hfjn, rfl, rfl⟩ | ⟨b, hfkn, hfjb, rfl, rfl⟩
          · exact avbe_entailed_pinVal p is i k hmem hent
          · exact avbe_entailed_single p is i k hmem hent
      · simp at h
      · rcases avbeBadIndexPair?_mem (safePrunes_mem h) with ⟨idx, hidx, hf⟩
        exact avbeBadIndexPair?_entailed p is i k hmem hf
  · simp at h

/-! ### Stage-3 evaluation of the pure prune lists -/

theorem avbePrunePairs_eval (p : CompiledProblem DomConstraint)
    (is : List Nat) (i k : Nat)
    (hmem : DomConstraint.arrayVarBoolElementSlot is i k ∈ p.constraints)
    (view : EngineView)
    (hWF : ViewWF view (dcSlotsFull (.arrayVarBoolElementSlot is i k)).toArray)
    {l : Literal} {reason : Clause}
    (h : (l, reason) ∈ avbePrunePairs view.doms is i k) :
    (view.doms.getD l.atom.slot DomC.empty).evalLit l = none ∧
      ∀ q ∈ reason, q ≠ l →
        (view.doms.getD q.atom.slot DomC.empty).evalLit q = some false := by
  have hWF' : ViewWF view (is ++ [i, k]).toArray := by
    simpa [dcSlotsFull] using hWF
  have hdi_wf : (view.doms.getD i DomC.empty).WF :=
    hWF'.dom_wf (s := i) (by simp)
  unfold avbePrunePairs at h
  dsimp only at h
  split at h
  · rename_i hbi hbk
    split at h
    · simp at h
    · rename_i hguard
      split at h
      · rename_i idx hfix
        split at h
        · simp at h
        · rename_i j hent
          have hdi_mem : (view.doms.getD i DomC.empty).mem (.int idx) = true :=
            (DomC.fixedValue_sound _ hdi_wf hfix).1
          have hipos : (view.doms.getD i DomC.empty).evalLit (posNe i idx) = some false :=
            DomC.evalLit_posNe_of_fixed hfix hdi_mem
          rcases avbeFixedPrunes_mem h with
            ⟨v, hfk, hfjn, rfl, rfl⟩ |
            ⟨b, hfkn, hfjb, rfl, rfl⟩
          · have hpivot : (view.doms.getD j DomC.empty).evalLit (posBool j v) = none :=
              DomC.evalLit_posBool_none_of_not_fixed hfjn
            refine ⟨hpivot, ?_⟩
            intro q hq hne
            rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl
            · simpa [posNe, Atom.slot] using hipos
            · simpa [posBool, Atom.slot] using
                DomC.evalLit_posBool_false_of_fixed_other hfk (by cases v <;> simp)
            · exact absurd rfl hne
          · have hpivot : (view.doms.getD k DomC.empty).evalLit (posBool k b) = none :=
              DomC.evalLit_posBool_none_of_not_fixed hfkn
            refine ⟨hpivot, ?_⟩
            intro q hq hne
            rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl
            · simpa [posNe, Atom.slot] using hipos
            · simpa [posBool, Atom.slot] using
                DomC.evalLit_posBool_false_of_fixed_other hfjb (by cases b <;> simp)
            · exact absurd rfl hne
      · simp at h
      · rename_i hfixnone
        rcases avbeBadIndexPair?_mem (safePrunes_mem h) with ⟨idx, hidx, hf⟩
        have hdix : (view.doms.getD i DomC.empty).mem (.int idx) = true :=
          mem_intCandidates hidx
        have hipos : (view.doms.getD i DomC.empty).evalLit (posNe i idx) = none := by
          have := DomC.evalLit_neLit_none_of_not_fixed
            (d := view.doms.getD i DomC.empty) (s := i) (v := .int idx) hfixnone hdix
          simpa [neLit] using this
        rcases avbeBadIndexPair?_cases hf with
          ⟨hnone, rfl, rfl⟩ |
          ⟨j, v, b, hent, hfk, hfj, hne, rfl, rfl⟩
        · refine ⟨hipos, ?_⟩
          intro q hq hne
          rw [List.mem_singleton] at hq
          subst hq
          exact absurd rfl hne
        · refine ⟨hipos, ?_⟩
          intro q hq hne
          rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl
          · exact absurd rfl hne
          · simpa [posBool, Atom.slot] using
              DomC.evalLit_posBool_false_of_fixed_other hfk (by cases v <;> simp)
          · simpa [posBool, Atom.slot] using
              DomC.evalLit_posBool_false_of_fixed_other hfj (by
                cases b <;> cases v <;> simp_all)
  · simp at h

/-! ### Stage-3 decision analysis -/

theorem avbeOut_conflict_cases {doms : Array DomC} {is : List Nat} {i k : Nat}
    {ls : List Literal} (h : avbeOut doms is i k = .conflict ls) :
    (∃ idx : Int, (doms.getD i DomC.empty).fixedValue = some (.int idx) ∧
        avieEntry is idx = none ∧ ls = [posNe i idx]) ∨
    (∃ (idx : Int) (j : Nat) (v b : Bool),
        (doms.getD i DomC.empty).fixedValue = some (.int idx) ∧
        avieEntry is idx = some j ∧
        (doms.getD k DomC.empty).fixedValue = some (.bool v) ∧
        (doms.getD j DomC.empty).fixedValue = some (.bool b) ∧
        b ≠ v ∧ ls = [posNe i idx, posBool k (!v), posBool j v]) := by
  unfold avbeOut at h
  dsimp only at h
  split at h
  · rename_i hbi hbk
    split at h
    · cases h
    · split at h
      · rename_i idx hfix
        split at h
        · rename_i hnone
          cases h
          exact Or.inl ⟨idx, hfix, hnone, rfl⟩
        · rename_i j hent
          split at h
          · rename_i v b hfk hfj
            by_cases hbv : b == v
            · rw [if_pos hbv] at h
              cases h
            · rw [if_neg hbv] at h
              cases h
              exact Or.inr ⟨idx, j, v, b, hfix, hent, hfk, hfj,
                by simpa using hbv, rfl⟩
          · split at h
            · cases h
            · cases h
          · split at h
            · cases h
            · cases h
          · cases h
      · cases h
      · split at h
        · cases h
        · cases h
  · cases h

theorem avbeOut_prune_cases {doms : Array DomC} {is : List Nat} {i k : Nat}
    {pairs : List (Literal × Clause)}
    (h : avbeOut doms is i k = .prune pairs) :
    pairs = avbePrunePairs doms is i k ∧
      ((∃ idx : Int, (doms.getD i DomC.empty).fixedValue = some (.int idx)) ∨
       (doms.getD i DomC.empty).fixedValue = none) := by
  unfold avbeOut at h
  dsimp only at h
  split at h
  · rename_i hbi hbk
    split at h
    · cases h
    · split at h
      · rename_i idx hfix
        split at h
        · cases h
        · rename_i j hent
          split at h
          · rename_i v b hfk hfj
            by_cases hbv : b == v
            · rw [if_pos hbv] at h
              cases h
            · rw [if_neg hbv] at h
              cases h
          · split at h
            · cases h
            · injection h with hp
              exact ⟨hp.symm, Or.inl ⟨idx, hfix⟩⟩
          · split at h
            · cases h
            · injection h with hp
              exact ⟨hp.symm, Or.inl ⟨idx, hfix⟩⟩
          · cases h
      · cases h
      · rename_i hfixnone
        split at h
        · cases h
        · injection h with hp
          exact ⟨hp.symm, Or.inr hfixnone⟩
  · cases h

/-! ### The stage-3 builder -/

/-- The variable-table Boolean element propagator. -/
def arrayVarBoolElementPropWith (p : CompiledProblem DomConstraint) (T : LitTable)
    (is : List Nat) (i k : Nat)
    (hmem : DomConstraint.arrayVarBoolElementSlot is i k ∈ p.constraints) : PropV2 p T :=
  let isa := is.toArray
  { vars := (dcSlotsFull (.arrayVarBoolElementSlot is i k)).toArray
    events := ((is.map fun j => (j, EventKind.fix)) ++
      [(i, EventKind.bounds), (i, EventKind.fix), (k, EventKind.fix)]).toArray
    run := fun view =>
      let di := view.doms.getD i DomC.empty
      let dk := view.doms.getD k DomC.empty
      match hout : avbeOutFA view.doms isa i k di dk
          (intBounds di) (intBounds dk) di.fixedValue dk.fixedValue
          (avbeGuardB view.doms is i k) with
      | .fix => .fix
      | .conflict ls =>
          .conflict (EClause.ofLiterals p T ls (by
            have hout' : avbeOut view.doms is i k = .conflict ls := by
              rw [← avbeOutFA_eq view.doms is i k]
              exact hout
            rcases avbeOut_conflict_cases hout' with
              ⟨idx, hfix, hnone, rfl⟩ |
              ⟨idx, j, v, b, hfix, hent, hfk, hfj, hne, rfl⟩
            · exact avbe_entailed_out p is i k hmem hnone
            · exact avbe_entailed_pinVal p is i k hmem hent))
      | .prune pairs =>
          .prune (mkElemPruneArray p T pairs
            (fun l reason hlr =>
              avbePrunePairs_entailed p is i k hmem view.doms (by
                have hout' : avbeOut view.doms is i k = .prune pairs := by
                  rw [← avbeOutFA_eq view.doms is i k]
                  exact hout
                have hp := (avbeOut_prune_cases hout').1
                rwa [hp] at hlr))) }

theorem arrayVarBoolElementPropWith_run_conflict
    (p : CompiledProblem DomConstraint) (T : LitTable)
    (is : List Nat) (i k : Nat)
    (hmem : DomConstraint.arrayVarBoolElementSlot is i k ∈ p.constraints)
    (view : EngineView)
    {ec : EClause p T}
    (h : (arrayVarBoolElementPropWith p T is i k hmem).run view = .conflict ec) :
    (∃ idx : Int,
        (view.doms.getD i DomC.empty).fixedValue = some (.int idx) ∧
        avieEntry is idx = none ∧
        T.decodeClause ec.lits = [posNe i idx]) ∨
    (∃ (idx : Int) (j : Nat) (v b : Bool),
        (view.doms.getD i DomC.empty).fixedValue = some (.int idx) ∧
        avieEntry is idx = some j ∧
        (view.doms.getD k DomC.empty).fixedValue = some (.bool v) ∧
        (view.doms.getD j DomC.empty).fixedValue = some (.bool b) ∧
        b ≠ v ∧
        T.decodeClause ec.lits =
          [posNe i idx, posBool k (!v), posBool j v]) := by
  dsimp only [arrayVarBoolElementPropWith] at h
  split at h
  · cases h
  · rename_i ls hout
    injection h with hec
    subst hec
    have hout' : avbeOut view.doms is i k = .conflict ls := by
      rw [← avbeOutFA_eq view.doms is i k]
      exact hout
    rcases avbeOut_conflict_cases hout' with
      ⟨idx, hfix, hnone, rfl⟩ |
      ⟨idx, j, v, b, hfix, hent, hfk, hfj, hne, rfl⟩
    · exact Or.inl ⟨idx, hfix, hnone, LitTable.decodeClause_map_pLit T _⟩
    · exact Or.inr ⟨idx, j, v, b, hfix, hent, hfk, hfj, hne,
        LitTable.decodeClause_map_pLit T _⟩
  · cases h

theorem arrayVarBoolElementPropWith_conflict_entailed
    (p : CompiledProblem DomConstraint) (T : LitTable)
    (is : List Nat) (i k : Nat)
    (hmem : DomConstraint.arrayVarBoolElementSlot is i k ∈ p.constraints)
    (view : EngineView)
    {ec : EClause p T}
    (h : (arrayVarBoolElementPropWith p T is i k hmem).run view = .conflict ec) :
    Entailed p (T.decodeClause ec.lits) := by
  rcases arrayVarBoolElementPropWith_run_conflict p T is i k hmem view h with
    ⟨idx, hfix, hnone, hdec⟩ |
    ⟨idx, j, v, b, hfix, hent, hfk, hfj, hne, hdec⟩
  · rw [hdec]
    exact avbe_entailed_out p is i k hmem hnone
  · rw [hdec]
    exact avbe_entailed_pinVal p is i k hmem hent

theorem arrayVarBoolElementPropWith_conflict_lits_false
    (p : CompiledProblem DomConstraint) (T : LitTable)
    (is : List Nat) (i k : Nat)
    (hmem : DomConstraint.arrayVarBoolElementSlot is i k ∈ p.constraints)
    (view : EngineView)
    (hWF : ViewWF view
      (dcSlotsFull (.arrayVarBoolElementSlot is i k)).toArray)
    {ec : EClause p T}
    (h : (arrayVarBoolElementPropWith p T is i k hmem).run view = .conflict ec) :
    ∀ l ∈ T.decodeClause ec.lits,
      (view.doms.getD l.atom.slot DomC.empty).evalLit l = some false := by
  have hWF' : ViewWF view (is ++ [i, k]).toArray := by
    simpa [dcSlotsFull] using hWF
  have hdi_wf : (view.doms.getD i DomC.empty).WF :=
    hWF'.dom_wf (s := i) (by simp)
  rcases arrayVarBoolElementPropWith_run_conflict p T is i k hmem view h with
    ⟨idx, hfix, hnone, hdec⟩ |
    ⟨idx, j, v, b, hfix, hent, hfk, hfj, hne, hdec⟩
  · intro l hl
    rw [hdec] at hl
    rw [List.mem_singleton] at hl
    subst hl
    have hmem : (view.doms.getD i DomC.empty).mem (.int idx) = true :=
      (DomC.fixedValue_sound _ hdi_wf hfix).1
    exact DomC.evalLit_posNe_of_fixed hfix hmem
  · intro l hl
    rw [hdec] at hl
    rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hl
    have hdj_wf : (view.doms.getD j DomC.empty).WF :=
      hWF'.dom_wf (s := j) (by simp [avieEntry_mem hent])
    rcases hl with rfl | rfl | rfl
    · have hmem : (view.doms.getD i DomC.empty).mem (.int idx) = true :=
        (DomC.fixedValue_sound _ hdi_wf hfix).1
      exact DomC.evalLit_posNe_of_fixed hfix hmem
    · simpa [posBool, Atom.slot] using
        DomC.evalLit_posBool_false_of_fixed_other hfk (by cases v <;> simp)
    · simpa [posBool, Atom.slot] using
        DomC.evalLit_posBool_false_of_fixed_other hfj hne

theorem arrayVarBoolElementPropWith_run_prune
    (p : CompiledProblem DomConstraint) (T : LitTable)
    (is : List Nat) (i k : Nat)
    (hmem : DomConstraint.arrayVarBoolElementSlot is i k ∈ p.constraints)
    (view : EngineView)
    {ps : Array (PLit × EClause p T)}
    (h : (arrayVarBoolElementPropWith p T is i k hmem).run view = .prune ps) :
    ∃ (pairs : List (Literal × Clause)),
      pairs = avbePrunePairs view.doms is i k ∧
      ((∃ idx : Int,
          (view.doms.getD i DomC.empty).fixedValue = some (.int idx)) ∨
       (view.doms.getD i DomC.empty).fixedValue = none) ∧
      (∀ q ∈ ps.toList, ∃ (l : Literal) (reason : Clause),
        (l, reason) ∈ pairs ∧ q.1.lit = l ∧ T.decodeClause q.2.lits = reason) := by
  dsimp only [arrayVarBoolElementPropWith] at h
  split at h
  · cases h
  · cases h
  · rename_i pairs hout
    injection h with hps
    subst hps
    have hout' : avbeOut view.doms is i k = .prune pairs := by
      rw [← avbeOutFA_eq view.doms is i k]
      exact hout
    obtain ⟨hpairs, hsource⟩ := avbeOut_prune_cases hout'
    exact ⟨pairs, hpairs, hsource,
      fun q hq => mkElemPruneArray_mem p T pairs _ hq⟩

theorem arrayVarBoolElementPropWith_prune_reason_entailed
    (p : CompiledProblem DomConstraint) (T : LitTable)
    (is : List Nat) (i k : Nat)
    (hmem : DomConstraint.arrayVarBoolElementSlot is i k ∈ p.constraints)
    (view : EngineView)
    {ps : Array (PLit × EClause p T)}
    (h : (arrayVarBoolElementPropWith p T is i k hmem).run view = .prune ps)
    {q : PLit × EClause p T} (hq : q ∈ ps.toList) :
    Entailed p (T.decodeClause q.2.lits) := by
  obtain ⟨pairs, hpairs, hsource, hmemq⟩ :=
    arrayVarBoolElementPropWith_run_prune p T is i k hmem view h
  obtain ⟨l, reason, hlr, hlit, hdec⟩ := hmemq q hq
  rw [hdec]
  rw [hpairs] at hlr
  exact avbePrunePairs_entailed p is i k hmem view.doms hlr

theorem arrayVarBoolElementPropWith_prune_lit_none
    (p : CompiledProblem DomConstraint) (T : LitTable)
    (is : List Nat) (i k : Nat)
    (hmem : DomConstraint.arrayVarBoolElementSlot is i k ∈ p.constraints)
    (view : EngineView)
    (hWF : ViewWF view
      (dcSlotsFull (.arrayVarBoolElementSlot is i k)).toArray)
    {ps : Array (PLit × EClause p T)}
    (h : (arrayVarBoolElementPropWith p T is i k hmem).run view = .prune ps)
    {q : PLit × EClause p T} (hq : q ∈ ps.toList) :
    (view.doms.getD q.1.lit.atom.slot DomC.empty).evalLit q.1.lit = none ∧
      ∀ q' ∈ T.decodeClause q.2.lits, q' ≠ q.1.lit →
        (view.doms.getD q'.atom.slot DomC.empty).evalLit q' = some false := by
  obtain ⟨pairs, hpairs, hsource, hmemq⟩ :=
    arrayVarBoolElementPropWith_run_prune p T is i k hmem view h
  obtain ⟨l, reason, hlr, hlit, hdec⟩ := hmemq q hq
  rw [hpairs] at hlr
  have hsound := avbePrunePairs_eval p is i k hmem view hWF hlr
  refine ⟨?_, ?_⟩
  · rw [hlit]
    exact hsound.1
  · intro q' hq' hne
    rw [hdec] at hq'
    exact hsound.2 q' hq' (by rwa [hlit] at hne)

/-! ### Malformed-input no-ops for the stage-3 decision -/

theorem avbeOut_eq_fix_of_index_bounds_none {doms : Array DomC}
    {is : List Nat} {i k : Nat}
    (h : intBounds (doms.getD i DomC.empty) = none) :
    avbeOut doms is i k = .fix := by
  unfold avbeOut
  dsimp only
  split
  · rename_i hbi hbk
    rw [h] at hbi
    simp at hbi
  · rfl

theorem avbeOut_eq_fix_of_result_bounds_none {doms : Array DomC}
    {is : List Nat} {i k : Nat}
    (h : intBounds (doms.getD k DomC.empty) = none) :
    avbeOut doms is i k = .fix := by
  unfold avbeOut
  dsimp only
  split
  · rename_i hbi hbk
    rw [h] at hbk
    simp at hbk
  · rfl

theorem avbeOut_eq_fix_of_guard_false {doms : Array DomC}
    {is : List Nat} {i k : Nat}
    (h : avbeGuardB doms is i k = false) :
    avbeOut doms is i k = .fix := by
  unfold avbeOut
  dsimp only
  split
  · split
    · rfl
    · rename_i hc
      simp [h] at hc
  · rfl

/-- Malformed input for the stage-3 propagator: unusable index or result
bounds, or a non-Boolean index/result/table slot, all yield a no-op. -/
theorem arrayVarBoolElementPropWith_run_fix_of_malformed
    (p : CompiledProblem DomConstraint) (T : LitTable)
    (is : List Nat) (i k : Nat)
    (hmem : DomConstraint.arrayVarBoolElementSlot is i k ∈ p.constraints)
    (view : EngineView)
    (h : intBounds (view.doms.getD i DomC.empty) = none ∨
      intBounds (view.doms.getD k DomC.empty) = none ∨
      avbeGuardB view.doms is i k = false) :
    (arrayVarBoolElementPropWith p T is i k hmem).run view = .fix := by
  have ha : avbeOut view.doms is i k = .fix := by
    rcases h with h | h | h
    · exact avbeOut_eq_fix_of_index_bounds_none h
    · exact avbeOut_eq_fix_of_result_bounds_none h
    · exact avbeOut_eq_fix_of_guard_false h
  dsimp only [arrayVarBoolElementPropWith]
  split
  · rfl
  · rename_i ls hout
    have hout' : avbeOut view.doms is i k = .conflict ls := by
      rw [← avbeOutFA_eq view.doms is i k]
      exact hout
    exact absurd hout' (by rw [ha]; simp)
  · rename_i pairs hout
    have hout' : avbeOut view.doms is i k = .prune pairs := by
      rw [← avbeOutFA_eq view.doms is i k]
      exact hout
    exact absurd hout' (by rw [ha]; simp)

end LeanFzn.Engine
