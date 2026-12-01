/-
# `Pair`: the bridge between the checker's `Value` and the reference `Val`

Purpose: `LeanFzn.Specification.Upstream.Val` (the reference library's
  argument grammar, importing the AST only) and `LeanFzn.Semantics.Value`
  (the checker's) are separate types on purpose: the reference library must
  not share code with the project's own semantics.  `Pair` is the typed
  correspondence between them, so the equivalence theorems
  (`fullInterp n vs ↔ UpstreamHolds n (toVals vs)` and their per-family
  forms) can be stated in this library without the reference library
  importing `Semantics`.
Imports: `LeanFzn.Semantics.StdLib` (for `Value`, `intVals`) and
  `LeanFzn.Specification.Upstream.Upstream`.  This module belongs to the
  `LeanFzn/Specification/UpstreamLink/` library, which is allowed to import
  the implementation semantics; `audits/check_module_boundaries.py` keeps
  the *reference* library AST-only and this library off everything else.
DAG: Upstream.Upstream -> this module -> (Arith and the W4.2-W4.4
equivalence modules).

## What is proved here

* `Pair v x`: `x` is the reference reading of the checker value `v`.  It is
  a *predicate*, not a function, so a hypothesis about an arbitrarily
  built `Val` (for example the `IsInts`/`IsBools` decoding hypotheses the
  reference dispatch produces) can be stripped back to `Pair`.
* `toVal`/`toVals`: the function view, using the checker value's own
  constructors (a set deploys through `deploySet`, the constant deployment
  the reference library reads).  Both are *structural* (mutual), so they
  reduce on constructors and the family proofs can unfold them by
  `rfl`.
* `toVal_pair`/`pairList_toVal`: the function view satisfies the
  correspondence, pointwise and on lists.
* `Pair.uniq`/`PairList.uniq`: the reference value is determined by the
  checker value, so `toVal` is the unique witness of `Pair`.
* `Pair.isInts`/`Pair.isBools` and the `iff` workhorses
  (`isInts_toVals_iff`, `isBools_toVals_iff`): a converted list's
  reference decode pins the checker list as the encoding (`intVals`/
  `boolVals`) of the same integers or Booleans, and conversely.  These are
  what the family equivalences consume.
-/
import LeanFzn.Semantics.StdLib
import LeanFzn.Specification.Upstream.Upstream

namespace LeanFzn.Specification.UpstreamLink

open LeanFzn LeanFzn.Semantics
open LeanFzn.Specification.Upstream

/-! ## The correspondence -/

/-- The member list of an `IntSetValue` as a `SetLiteral` the reference
    library can read.  `Upstream.setMembers` reads the same list. -/
def deploySet : IntSetValue → SetLiteral
  | .enumeration is => .intSet is
  | .interval lo hi => .intRange lo hi

mutual
/-- `x` is the reference reading of the checker value `v`.  A set is paired
    with the constant deployment of the same member list: an `IntSetValue`
    is a constant set argument in the evaluated fragment, and `SetLiteral`
    is the AST's constant set (`deploySet`). -/
inductive Pair : Value → Val → Prop
  | int (i : Int) : Pair (.int i) (.int i)
  | bool (b : Bool) : Pair (.bool b) (.bool b)
  | set (s : IntSetValue) (t : SetLiteral) : deploySet s = t →
      Pair (.setOfInt s) (.setOfInt t)
  | array {vs : List Value} {xs : List Val} :
      PairList vs xs → Pair (.array vs) (.array xs)

/-- Point-wise `Pair` on two value lists. -/
inductive PairList : List Value → List Val → Prop
  | nil : PairList [] []
  | cons {v x} {vs xs} : Pair v x → PairList vs xs → PairList (v :: vs) (x :: xs)
end

/-! ## The function view -/

mutual
/-- The reference reading of a checker value. -/
def toVal : Value → Val
  | .int i => .int i
  | .bool b => .bool b
  | .setOfInt s => .setOfInt (deploySet s)
  | .array vs => .array (toVals vs)

/-- The reference readings of a checker value list.  Defined mutually with
    `toVal` so both are *structural* and reduce on constructors; a
    `vs.map toVal` body would compile to well-founded recursion and stop
    reducing definitionally. -/
def toVals : List Value → List Val
  | [] => []
  | v :: vs => toVal v :: toVals vs
end

/-- The `map` view of `toVals` (kept for statements that read better with
    `List.map`). -/
theorem map_toVal (vs : List Value) : vs.map toVal = toVals vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [List.map_cons, toVals, ih]

/-- The Boolean encoding of a `List Bool`, the `IsBools` counterpart of
    `intVals`. -/
def boolVals : List Bool → List Value
  | [] => []
  | b :: bs => .bool b :: boolVals bs

mutual
/-- The function view satisfies the correspondence. -/
theorem toVal_pair : (v : Value) → Pair v (toVal v)
  | .int i => Pair.int i
  | .bool b => Pair.bool b
  | .setOfInt s => Pair.set s (deploySet s) rfl
  | .array vs => Pair.array (pairList_toVal vs)

/-- Point-wise version for `PairList`. -/
theorem pairList_toVal : (vs : List Value) → PairList vs (toVals vs)
  | [] => PairList.nil
  | v :: vs => PairList.cons (toVal_pair v) (pairList_toVal vs)
end

/-- `Pair` determines the reference value, so `toVal` is the unique
    witness.  Proved with the mutual recursor: the `induction` tactic does
    not accept mutually inductive types, but the generated recursors carry
    both motives and the cross hypotheses. -/
theorem Pair.uniq {v : Value} {x : Val} (h : Pair v x) : x = toVal v :=
  Pair.rec
    (motive_1 := fun a y _ => y = toVal a)
    (motive_2 := fun as ys _ => ys = toVals as)
    (fun _ => rfl)
    (fun _ => rfl)
    (fun s t hd => by simp [toVal, hd])
    (fun _ ih => congrArg Val.array ih)
    rfl
    (fun _ _ ih1 ih2 => by simp only [toVals, ih1, ih2])
    h

/-- `PairList` determines the reference list element-wise. -/
theorem PairList.uniq {vs : List Value} {xs : List Val} (h : PairList vs xs) :
    xs = toVals vs :=
  PairList.rec
    (motive_1 := fun a y _ => y = toVal a)
    (motive_2 := fun as ys _ => ys = toVals as)
    (fun _ => rfl)
    (fun _ => rfl)
    (fun s t hd => by simp [toVal, hd])
    (fun _ ih => congrArg Val.array ih)
    rfl
    (fun _ _ ih1 ih2 => by simp only [toVals, ih1, ih2])
    h

/-! ## Decoding correspondence

The reference dispatch decodes an array argument with `IsInts`/`IsBools`
*after* the conversion; the checker's helpers pattern-match the `Value`
constructors directly.  The lemmas below identify the two views: a
converted list decodes to `is` exactly when the checker list is the
encoding of `is`. -/

/-- The reference decode of a converted list is the checker list's integer
    encoding. -/
theorem isInts_toVals_iff {vs : List Value} {is : List Int} :
    IsInts (toVals vs) is ↔ vs = intVals is := by
  induction vs generalizing is with
  | nil =>
      cases is with
      | nil => exact ⟨fun _ => rfl, fun _ => IsInts.nil⟩
      | cons j js =>
          constructor
          · intro h; cases h
          · intro h; simp [intVals] at h
  | cons v vs ih =>
      cases v with
      | int i =>
          cases is with
          | nil =>
              constructor
              · intro h; cases h
              · intro h; simp [intVals] at h
          | cons j js =>
              show IsInts (Val.int i :: toVals vs) (j :: js) ↔
                Value.int i :: vs = intVals (j :: js)
              constructor
              · intro h
                cases h with
                | cons hrest => rw [ih.mp hrest]; rfl
              · intro h
                simp only [intVals, List.cons.injEq, Value.int.injEq] at h
                obtain ⟨hij, hvseq⟩ := h
                subst hij
                exact IsInts.cons (ih.mpr hvseq)
      | bool _ =>
          constructor
          · intro h; cases h
          · intro h; cases is <;> simp_all [intVals]
      | setOfInt _ =>
          constructor
          · intro h; cases h
          · intro h; cases is <;> simp_all [intVals]
      | array _ =>
          constructor
          · intro h; cases h
          · intro h; cases is <;> simp_all [intVals]

/-- An encoded integer list decodes in the reference sense. -/
theorem isInts_toVals (is : List Int) : IsInts (toVals (intVals is)) is :=
  isInts_toVals_iff.mpr rfl

/-- A paired list's reference integer decode pins the checker list as the
    encoding of the same integers. -/
theorem Pair.isInts {vs : List Value} {xs : List Val} (hp : PairList vs xs)
    (hi : IsInts xs is) : vs = intVals is := by
  have hxs : xs = toVals vs := PairList.uniq hp
  rw [hxs] at hi
  exact isInts_toVals_iff.mp hi

/-- The reference decode of a converted list is the checker list's Boolean
    encoding. -/
theorem isBools_toVals_iff {vs : List Value} {bs : List Bool} :
    IsBools (toVals vs) bs ↔ vs = boolVals bs := by
  induction vs generalizing bs with
  | nil =>
      cases bs with
      | nil => exact ⟨fun _ => rfl, fun _ => IsBools.nil⟩
      | cons b bs =>
          constructor
          · intro h; cases h
          · intro h; simp [boolVals] at h
  | cons v vs ih =>
      cases v with
      | bool b =>
          cases bs with
          | nil =>
              constructor
              · intro h; cases h
              · intro h; simp [boolVals] at h
          | cons c cs =>
              show IsBools (Val.bool b :: toVals vs) (c :: cs) ↔
                Value.bool b :: vs = boolVals (c :: cs)
              constructor
              · intro h
                cases h with
                | cons hrest => rw [ih.mp hrest]; rfl
              · intro h
                simp only [boolVals, List.cons.injEq, Value.bool.injEq] at h
                obtain ⟨hbc, hvseq⟩ := h
                subst hbc
                exact IsBools.cons (ih.mpr hvseq)
      | int _ =>
          constructor
          · intro h; cases h
          · intro h; cases bs <;> simp_all [boolVals]
      | setOfInt _ =>
          constructor
          · intro h; cases h
          · intro h; cases bs <;> simp_all [boolVals]
      | array _ =>
          constructor
          · intro h; cases h
          · intro h; cases bs <;> simp_all [boolVals]

/-- An encoded Boolean list decodes in the reference sense. -/
theorem isBools_toVals (bs : List Bool) : IsBools (toVals (boolVals bs)) bs :=
  isBools_toVals_iff.mpr rfl

/-- A paired list's reference Boolean decode pins the checker list as the
    encoding of the same Booleans. -/
theorem Pair.isBools {vs : List Value} {xs : List Val} (hp : PairList vs xs)
    (hb : IsBools xs bs) : vs = boolVals bs := by
  have hxs : xs = toVals vs := PairList.uniq hp
  rw [hxs] at hb
  exact isBools_toVals_iff.mp hb

/-! ## Inverse map from reference `Val` back to `Value`

Every `Val` is the image under `toVal` of a unique `Value` obtained by
converting set literals via `fromSetLiteral`. -/

/-- Inverse of `deploySet`: convert a syntactic `SetLiteral` into an `IntSetValue`. -/
def fromSetLiteral : SetLiteral → IntSetValue
  | .intSet is => .enumeration is
  | .intRange lo hi => .interval lo hi

/-- Deploying an inverse-converted set literal yields the original set literal. -/
theorem deploySet_fromSetLiteral (s : SetLiteral) :
    deploySet (fromSetLiteral s) = s := by
  cases s <;> rfl

/-- Converting a deployed `IntSetValue` yields the original `IntSetValue`. -/
theorem fromSetLiteral_deploySet (s : IntSetValue) :
    fromSetLiteral (deploySet s) = s := by
  cases s <;> rfl

mutual
/-- Inverse of `toVal`: convert a reference `Val` back to the checker's `Value`. -/
def fromVal : Val → Value
  | .int i => .int i
  | .bool b => .bool b
  | .setOfInt s => .setOfInt (fromSetLiteral s)
  | .array xs => .array (fromVals xs)

/-- List counterpart of `fromVal`, inverse to `toVals`. -/
def fromVals : List Val → List Value
  | [] => []
  | x :: xs => fromVal x :: fromVals xs
end

mutual
/-- Converting from `Val` to `Value` and back is the identity. -/
theorem toVal_fromVal : (x : Val) → toVal (fromVal x) = x
  | .int _ => rfl
  | .bool _ => rfl
  | .setOfInt s => by simp [fromVal, toVal, deploySet_fromSetLiteral]
  | .array xs => by simp [fromVal, toVal, toVals_fromVals xs]

/-- List counterpart of `toVal_fromVal`. -/
theorem toVals_fromVals : (xs : List Val) → toVals (fromVals xs) = xs
  | [] => rfl
  | x :: xs => by simp [fromVals, toVals, toVal_fromVal x, toVals_fromVals xs]
end

mutual
/-- Converting from `Value` to `Val` and back is the identity. -/
theorem fromVal_toVal : (v : Value) → fromVal (toVal v) = v
  | .int _ => rfl
  | .bool _ => rfl
  | .setOfInt s => by simp [toVal, fromVal, fromSetLiteral_deploySet]
  | .array vs => by simp [toVal, fromVal, fromVals_toVals vs]

/-- List counterpart of `fromVal_toVal`. -/
theorem fromVals_toVals : (vs : List Value) → fromVals (toVals vs) = vs
  | [] => rfl
  | v :: vs => by simp [toVals, fromVals, fromVal_toVal v, fromVals_toVals vs]
end

/-- `toVal` is injective. -/
theorem toVal_inj {v w : Value} (h : toVal v = toVal w) : v = w := by
  have h' := congrArg fromVal h
  rwa [fromVal_toVal, fromVal_toVal] at h'

/-- `toVals` is injective. -/
theorem toVals_inj {vs ws : List Value} (h : toVals vs = toVals ws) : vs = ws := by
  have h' := congrArg fromVals h
  rwa [fromVals_toVals, fromVals_toVals] at h'

/-- `toVals` preserves list length. -/
theorem toVals_length (vs : List Value) : (toVals vs).length = vs.length := by
  rw [← map_toVal, List.length_map]

/-- Membership in `toVals vs` holds iff an element of `vs` converts to `x`. -/
theorem mem_toVals_iff {x : Val} {vs : List Value} :
    x ∈ toVals vs ↔ ∃ v ∈ vs, toVal v = x := by
  rw [← map_toVal, List.mem_map]

end LeanFzn.Specification.UpstreamLink
