/-
File: LeanFzn/Compiler/SetIn.lean

Purpose:
  The constant-set membership normalization of the certified compiler
  front end (PLAN.md §3.0 item 2).  FlatZinc's `set_in(x, S)` and its
  literal-reified forms constrain a variable to a CONSTANT set.  When
  `x` is a plain, initializer-free declared scalar `var int` with a
  finite declared domain, the constraint is exactly a restriction of
  that domain:

  * `set_in(x, S)` and `set_in_reif(x, S, true)`: keep `dom(x) ∩ S`;
  * `set_in_reif(x, S, false)`: keep `dom(x) \ S`, which is finite
    because the declared domain is finite (the form the C0 coverage
    table §11.5 recorded as blocked by the "infinite complement" of a
    finite set).

  `restrictSetInModel m` rewrites the declaration and DROPS the
  subsumed constraint; `compileModelFull` then runs the unchanged
  `compileModel` on the rewritten model, so search never branches on
  an excluded value.  Every other shape (literal subjects, aliases,
  parameter/variable set arguments, and any variable whose declaration
  is not a finite int range/enumeration) keeps its
  `setInSlot`/`setInReifSlot` leaf constraint unchanged.

  The correctness theorems are in `Proofs/SetIn`.

Dependencies:
  - LeanFzn.Compiler.Compile: `compileModel`, `CompiledProblem`.
-/

import LeanFzn.Compiler.Compile

namespace LeanFzn.Compiler
open LeanFzn.Semantics LeanFzn.Semantics.Evaluation

/-- The denoted value of a constant set argument: a set literal only.
    Parameter and variable set arguments are not constant and keep
    their leaf constraint. -/
def setArgDenote : BasicExpr → Option IntSetValue
  | .lit (.set s) => some s.denote
  | _ => none

/-- A variable type is a finite integer domain (range or enumeration),
    the only shape the restriction rewrites. -/
def isFiniteIntType : BasicVarType → Bool
  | .intRange _ _ => true
  | .intSet _ => true
  | _ => false

theorem isFiniteIntType_iff {ty : BasicVarType} :
    isFiniteIntType ty = true ↔
      (∃ lo hi, ty = .intRange lo hi) ∨ (∃ xs, ty = .intSet xs) := by
  cases ty <;> simp [isFiniteIntType]

/-- A variable is a plain, initializer-free scalar with a finite
    integer domain (the only shape the domain restriction rewrites). -/
def plainFiniteIntVar (m : Model) (x : String) : Bool :=
  m.variables.any fun d =>
    match d with
    | .basic ty n _ none => n.name == x && isFiniteIntType ty
    | _ => false

/-- One constant-set restriction: the set and whether membership is
    required (`true`) or forbidden (`false`). -/
abbrev SetInRestriction := IntSetValue × Bool

/-- The droppable constant-set membership shape: subject variable,
    set argument and membership polarity (a literal `set_in_reif`
    reification or `true` for the unreified form). -/
def setInShape (c : ConstraintItem) :
    Option (Ident × BasicExpr × Bool) :=
  match c.name.name, c.args with
  | "set_in", [.basic (.ident y), .basic s] => some (y, s, true)
  | "set_in_reif", [.basic (.ident y), .basic s, .basic (.lit (.bool b))] =>
      some (y, s, b)
  | _, _ => none

/-- The constant-set restrictions a constraint imposes on the variable
    named `x`, if the constraint has an accepted `set_in` shape and a
    literal (or absent) reification. -/
def setInCondOf (x : String) (c : ConstraintItem) :
    Option SetInRestriction :=
  match setInShape c with
  | some (y, s, b) =>
      if y.name = x then (setArgDenote s).map (fun sv => (sv, b))
      else none
  | none => none

/-- The restrictions the constraints of `m` impose on the variable
    named `x` (all of them are dropped from the normalized model when
    `x` is a plain finite int variable). -/
def setInConds (m : Model) (x : String) : List SetInRestriction :=
  m.constraints.filterMap (setInCondOf x)

/-- One restriction accepts an integer value. -/
def setInCondAccepts (sv : IntSetValue) (pos : Bool) (v : Int) : Bool :=
  if pos then decide (sv.Contains v) else !decide (sv.Contains v)

/-- All restrictions of a variable accept an integer value. -/
def setInAccepts (conds : List SetInRestriction) (v : Int) : Bool :=
  conds.all (fun q => setInCondAccepts q.1 q.2 v)

/-- The subject variable of a constant-set membership constraint, if
    the constraint has one of the droppable shapes. -/
def setInSubject (c : ConstraintItem) : Option String :=
  (setInShape c).map (fun p => p.1.name)

/-- The declared type restricted by the constant-set membership
    conditions on its name.  Types outside the finite integer fragment
    are left untouched. -/
def restrictVarType (m : Model) (name : String) : BasicVarType → BasicVarType
  | .intRange lo hi =>
      match setInConds m name with
      | [] => .intRange lo hi
      | conds => .intSet ((setElems (.interval lo hi)).filter (setInAccepts conds))
  | .intSet xs =>
      match setInConds m name with
      | [] => .intSet xs
      | conds => .intSet (xs.filter (setInAccepts conds))
  | ty => ty

/-- Does a declared type contain at least one value?  Only the finite
    integer types can be empty. -/
def finiteTypeNonempty : BasicVarType → Bool
  | .intRange lo hi => decide (lo ≤ hi)
  | .intSet xs => decide (xs ≠ [])
  | _ => true

/-- Does the restricted declared type still contain a value?  A
    restriction that would empty the domain is not applied: the
    membership constraints stay in the model, where the certified table
    encoder turns them into the corresponding (unsatisfiable) rows. -/
def restrictionPossible (m : Model) (name : String) (ty : BasicVarType) : Bool :=
  finiteTypeNonempty (restrictVarType m name ty)

/-- The per-declaration test used by `restrictionBad`. -/
def restrictionBadTest (m : Model) (x : String) : VarDeclItem → Bool
  | .basic ty n _ none =>
      n.name == x && isFiniteIntType ty &&
        !finiteTypeNonempty (restrictVarType m x ty)
  | _ => false

/-- Does some plain finite declaration of `x` have a restriction that
    would be empty? -/
def restrictionBad (m : Model) (x : String) : Bool :=
  m.variables.any (restrictionBadTest m x)

/-- Every plain finite declaration of `x` keeps a nonempty restricted
    domain.  Variables without a finite declaration are irrelevant. -/
def restrictAllPossible (m : Model) (x : String) : Bool :=
  !restrictionBad m x

/-- The constraint is a constant-set membership that the domain
    restriction subsumes: plain finite scalar subject, a constant set
    argument, and a restriction that keeps the domain nonempty. -/
def setInRestricts (m : Model) (c : ConstraintItem) : Bool :=
  match setInSubject c with
  | some x =>
      plainFiniteIntVar m x && (setInCondOf x c).isSome && restrictAllPossible m x
  | none => false

/-- The declaration with its finite int domain restricted by the
    constant-set membership conditions on its name, unless that would
    empty the domain. -/
def restrictVarDecl (m : Model) : VarDeclItem → VarDeclItem
  | .basic ty n anns none =>
      if restrictionPossible m n.name ty then
        .basic (restrictVarType m n.name ty) n anns none
      else .basic ty n anns none
  | d => d

/-- **The constant-set domain restriction**: intersect every plain
    finite scalar variable's declared domain with the constant sets of
    its `set_in` / literal-reified `set_in_reif` constraints and drop
    those constraints.  All other declarations and constraints are
    unchanged. -/
def restrictSetInModel (m : Model) : Model :=
  { m with
    variables := m.variables.map (restrictVarDecl m)
    constraints := m.constraints.filter (fun c => !setInRestricts m c) }

/-! ## Precomputed fast twin

The definitions above rescan the whole constraint list once per variable
and the whole variable list once per constraint.  On large models that is
quadratic.  The twin below collects the tagged restrictions in one pass
and uses hash-set membership for the finite-variable test; the equality
with the scanning definitions is proved in `Proofs/SetIn` and
`Proofs/Normalize`, and `compileModelFull` runs the twin. -/

/-- Every constant-set restriction of the model, tagged by subject name,
    collected in one pass over the constraints. -/
def setInRestrictionList (m : Model) :
    List (String × SetInRestriction) :=
  m.constraints.filterMap fun c =>
    match setInShape c with
    | some (y, s, b) => (setArgDenote s).map (fun sv => (y.name, (sv, b)))
    | none => none

/-- The restrictions of a precomputed tagged list that apply to the
    variable named `x`. -/
def setInCondsOf (rs : List (String × SetInRestriction)) (x : String) :
    List SetInRestriction :=
  rs.filterMap fun p => if p.1 = x then some p.2 else none

/-- Insert every subject name of a tagged restriction list into a hash
    set. -/
def insertSubjectNames (rs : List (String × SetInRestriction))
    (s : Std.HashSet String) : Std.HashSet String :=
  rs.foldl (fun s p => s.insert p.1) s

/-- The names of the variables that are the subject of a constant-set
    restriction. -/
def setInSubjectNames (rs : List (String × SetInRestriction)) :
    Std.HashSet String :=
  insertSubjectNames rs ∅

/-- The declared type restricted by a precomputed condition list (the
    match structure of `restrictVarType`). -/
def restrictVarTypeOf : List SetInRestriction → BasicVarType → BasicVarType
  | [], .intRange lo hi => .intRange lo hi
  | conds, .intRange lo hi =>
      .intSet ((setElems (.interval lo hi)).filter (setInAccepts conds))
  | [], .intSet xs => .intSet xs
  | conds, .intSet xs => .intSet (xs.filter (setInAccepts conds))
  | _, ty => ty

/-- The declaration with its domain restricted by a precomputed
    condition list, gated by the subject-name hash set and by the
    nonemptiness of the resulting domain. -/
def restrictVarDeclOf (rs : List (String × SetInRestriction))
    (subjects : Std.HashSet String) : VarDeclItem → VarDeclItem
  | .basic ty n anns none =>
      if subjects.contains n.name &&
          finiteTypeNonempty (restrictVarTypeOf (setInCondsOf rs n.name) ty) then
        .basic (restrictVarTypeOf (setInCondsOf rs n.name) ty) n anns none
      else .basic ty n anns none
  | d => d

/-- The per-declaration test used by `restrictionBadNames`. -/
def restrictionBadTestOf (rs : List (String × SetInRestriction))
    (x : String) : VarDeclItem → Bool
  | .basic ty n _ none =>
      n.name == x && isFiniteIntType ty &&
        !finiteTypeNonempty (restrictVarTypeOf (setInCondsOf rs n.name) ty)
  | _ => false

/-- One fold step of `restrictionBadNames`. -/
def restrictionBadStep (rs : List (String × SetInRestriction))
    (s : Std.HashSet String) : VarDeclItem → Std.HashSet String
  | .basic ty n _ none =>
      if isFiniteIntType ty &&
          !finiteTypeNonempty (restrictVarTypeOf (setInCondsOf rs n.name) ty) then
        s.insert n.name
      else s
  | _ => s

/-- The names of variables that have a plain finite declaration whose
    restriction would be empty. -/
def restrictionBadNames (rs : List (String × SetInRestriction)) (m : Model) :
    Std.HashSet String :=
  m.variables.foldl (restrictionBadStep rs) ∅

/-- The drop test with precomputed finite-variable and bad-restriction
    name sets. -/
def setInRestrictsOf (finites bad : Std.HashSet String)
    (c : ConstraintItem) : Bool :=
  match setInSubject c with
  | some x => finites.contains x && !bad.contains x && (setInCondOf x c).isSome
  | none => false

end LeanFzn.Compiler
