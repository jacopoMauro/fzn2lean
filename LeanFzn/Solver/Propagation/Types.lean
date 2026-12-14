/-
File: LeanFzn/Solver/Propagation/Types.lean

Purpose:
  Defines the operational vocabulary for a CP-SAT/lazy-clause-generation
  LeanFzn.Solver: integer atoms, signed literals, clauses, explanations, trails,
  decision levels, learned clauses, and propagation queues.

Dependencies:
  - LeanFzn.Solver.Core.Types: shared problems, assignments, slots, and domains.

DAG:
  LeanFzn.Solver.Core.Types -> LeanFzn.Solver.Propagation.Types
-/

import LeanFzn.Solver.Core.Semantics
open LeanFzn.Semantics



namespace LeanFzn.Solver.Propagation
open LeanFzn LeanFzn.Solver.Core

/-- Atomic propositions exposed to the Boolean reasoning layer. More integer
    encodings can be added without changing clauses or the implication trail. -/
inductive Atom where
  | boolEq (slot : Slot) (value : Bool)
  | intLe (slot : Slot) (upper : Int)
  | intNe (slot : Slot) (value : Int)
  deriving Repr, DecidableEq

/-- Fast inline hash for `Atom` avoiding generic `mixHash`/`lean_obj_once`. -/
@[inline] def Atom.hashFast (a : Atom) : UInt64 :=
  let h : UInt64 := match a with
    | .boolEq s v =>
        UInt64.ofNat s * (0x9e3779b97f4a7c15 : UInt64) +
          (if v then (0x94d049bb133111eb : UInt64) else 0)
    | .intLe s u =>
        UInt64.ofNat s * (0x9e3779b97f4a7c15 : UInt64) +
          u.toInt64.toUInt64 * (0xbf58476d1ce4e5b9 : UInt64) +
          (0x2545f4914f6cdd1d : UInt64)
    | .intNe s v =>
        UInt64.ofNat s * (0x9e3779b97f4a7c15 : UInt64) +
          v.toInt64.toUInt64 * (0x94d049bb133111eb : UInt64) +
          (0x369dea0f31a53f85 : UInt64)
  h ^^^ (h >>> (32 : UInt64))

@[inline] instance : Hashable Atom where
  hash := Atom.hashFast

/-- Inline field-wise equality for `Atom`. -/
@[inline] def Atom.beqFast (a b : Atom) : Bool :=
  match a, b with
  | .boolEq s1 v1, .boolEq s2 v2 => s1 == s2 && v1 == v2
  | .intLe s1 u1, .intLe s2 u2 => s1 == s2 && u1 == u2
  | .intNe s1 v1, .intNe s2 v2 => s1 == s2 && v1 == v2
  | _, _ => false

@[inline] instance : BEq Atom where
  beq := Atom.beqFast

instance : LawfulBEq Atom where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> simp [BEq.beq, Atom.beqFast] at h <;> simp [h]
  rfl {a} := by
    cases a <;> simp [BEq.beq, Atom.beqFast]

/-- A signed atom. Positive literals assert the atom; negative literals assert
    its negation. -/
structure Literal where
  atom : Atom
  positive : Bool
  deriving Repr, DecidableEq

/-- Fast inline hash for `Literal` folding the sign bit directly into the atom
    hash without generic `mixHash` chains or `lean_obj_once`. -/
@[inline] def Literal.hashFast (l : Literal) : UInt64 :=
  let tag : UInt64 := if l.positive then 0 else (0x517cc1b727220a95 : UInt64)
  let h : UInt64 := match l.atom with
    | .boolEq s v =>
        UInt64.ofNat s * (0x9e3779b97f4a7c15 : UInt64) +
          (if v then (0x94d049bb133111eb : UInt64) else 0) + tag
    | .intLe s u =>
        UInt64.ofNat s * (0x9e3779b97f4a7c15 : UInt64) +
          u.toInt64.toUInt64 * (0xbf58476d1ce4e5b9 : UInt64) +
          ((0x2545f4914f6cdd1d : UInt64) ^^^ tag)
    | .intNe s v =>
        UInt64.ofNat s * (0x9e3779b97f4a7c15 : UInt64) +
          v.toInt64.toUInt64 * (0x94d049bb133111eb : UInt64) +
          ((0x369dea0f31a53f85 : UInt64) ^^^ tag)
  h ^^^ (h >>> (32 : UInt64))

@[inline] instance : Hashable Literal where
  hash := Literal.hashFast

/-- Inline equality for `Literal` checking the 1-byte sign bit first before
    comparing the underlying `Atom`. -/
@[inline] def Literal.beqFast (a b : Literal) : Bool :=
  a.positive == b.positive && Atom.beqFast a.atom b.atom

@[inline] instance : BEq Literal where
  beq := Literal.beqFast

instance : LawfulBEq Literal where
  eq_of_beq {a b} h := by
    cases a with
    | mk a1 p1 =>
      cases b with
      | mk a2 p2 =>
        simp only [BEq.beq, Literal.beqFast, Bool.and_eq_true] at h
        have hp : p1 = p2 := beq_iff_eq.mp h.1
        have hat : a1 = a2 := LawfulBEq.eq_of_beq (α := Atom) (show (BEq.beq a1 a2) = true from h.2)
        rw [hat, hp]
  rfl {a} := by
    cases a with
    | mk at_ p =>
      cases at_ <;> simp [BEq.beq, Literal.beqFast, Atom.beqFast]

/-- SAT-style disjunction of literals. -/
abbrev Clause := List Literal

/-- Explanation attached to an implied literal. It must eventually be proved
    entailed by the compiled problem and earlier trail facts. -/
structure Reason where
  clause : Clause
  deriving Repr

/-- One entry in the implication trail. A missing reason marks a decision. -/
structure TrailEntry where
  literal : Literal
  level : Nat
  reason : Option Reason
  deriving Repr

/-- Output of conflict analysis: an entailed clause, the level to restore,
    and the literal asserted by that clause after backjumping. -/
structure ConflictAnalysis where
  learned : Clause
  backjumpLevel : Nat
  asserting : Literal
  deriving Repr

/-- Identifies a registered propagator in the wake-up queue. -/
abbrev PropagatorId := Nat

/-- Operational state of the LCG LeanFzn.Solver. -/
structure State where
  domains : List Domain
  trail : List TrailEntry
  decisionLevel : Nat
  clauses : List Clause
  learned : List Clause
  queue : List PropagatorId
  conflict : Option Clause
  deriving Repr

/-! The `queue` field is reserved for the two-watched-literal
    propagation schedule (L0.4's wake-up queue). The current engine
    sweeps the whole propagator list each round and never reads it;
    it stays a (write-only) placeholder so the future scheduler can
    drop in without a state-shape change. -/

/-- A compiled problem plus its initial SAT clauses. Constraint-specific
    propagators are registered separately so algorithms and proofs can be
    layered independently. -/
structure Problem (Constraint : Type) (Objective : Type := Unit) extends
    Core.Problem Constraint Objective where
  clauses : List Clause

end LeanFzn.Solver.Propagation
