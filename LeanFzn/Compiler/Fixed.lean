/-
File: LeanFzn/Compiler/Fixed.lean

Purpose:
  Fixed-variable propagation for the certified compiler (C3).

  FlatZinc instances produced by hand, third-party flatterers or the V2
  differential harness frequently nail every variable to a literal: an
  integer `var k..k`, a Boolean `var bool: b = true`, a set
  `var set of U: s = {..}`.  Many builtins (Boolean comparisons and
  reifications, the `*_nonshifted` element forms, `int_pow`,
  `all_different_except_0`, and the extensional set relations) are not
  handled by the leaf compiler, but on fixed arguments they are ground
  and the existing literal fold decides them.

  This pass performs the substitution that exposes those ground calls:

  * `fixedEnv` recognises a scalar variable as fixed when its initializer
    is an `int`/`bool`/set literal, or when its declared domain is the
    singleton interval `k..k`;
  * fixed `int`/`bool` identifiers are replaced by their literal in a
    constraint argument list only when this makes the whole constraint
    ground, so the downstream literal fold decides it.  A partial
    substitution is avoided because several extractors require slot
    identifiers (for example `bool2int`, element rows and the array
    globals); the declaration is left alone in every case:
    the downstream `fragmentModel` turns its initializer into the ordinary
    fixed-value pins `int_eq` / `bool_not`, so the output store still
    assigns the source variable;
  * a fixed set identifier is replaced only in the arguments of the
    known extensional set predicates (`setExtensionalNames`).  Its
    declaration loses the literal initializer, and the definitional
    constraint `array_var_set_element(1, [L], s)` is appended: this is
    exactly the source initializer `s = L` and is already rewritten by
    the verified set-shape and set-expansion passes.

  The pass changes only declarations with set initializers and the
  constraint list.  `Compiler/Proofs/Fixed` proves that it preserves
  `SatisfiesDyn` in both directions and static well-formedness.

Dependencies:
  - LeanFzn.Compiler.Compile: model vocabulary and `lookupIdent`.
-/

import LeanFzn.Compiler.Compile

namespace LeanFzn.Compiler
open LeanFzn LeanFzn.Semantics

/-- A scalar value fixed by a declaration, retaining the source syntax of
    a set literal so it can be substituted back as a `BasicLiteral`. -/
inductive Fixed where
  | int (i : Int)
  | bool (b : Bool)
  | set (s : SetLiteral)
  deriving Repr, Inhabited

namespace Fixed

/-- The source literal spelling of a fixed value. -/
def literal : Fixed → BasicLiteral
  | .int i => .int i
  | .bool b => .bool b
  | .set s => .set s

/-- The semantic value of a fixed value. -/
def value : Fixed → Value
  | .int i => .int i
  | .bool b => .bool b
  | .set s => .setOfInt s.denote

end Fixed

/-- The fixed value forced by a scalar declaration, if any.  An explicit
    literal initializer wins; otherwise only the singleton integer
    interval `k..k` is recognised.  Set declarations yield a value only
    when their base type is a set type. -/
def fixedDeclValue : VarDeclItem → Option Fixed
  | .basic ty _ _ (some (.lit (.int i))) =>
      if ty.base = .int then some (.int i) else none
  | .basic ty _ _ (some (.lit (.bool b))) =>
      if ty.base = .bool then some (.bool b) else none
  | .basic ty _ _ (some (.lit (.set s))) =>
      if ty.base = .setOfInt then some (.set s) else none
  | .basic (.intRange lo hi) _ _ _ =>
      if lo = hi then some (.int lo) else none
  | _ => none

/-- The association pair contributed by one declaration. -/
def fixedEntry (d : VarDeclItem) : Option (Ident × Fixed) :=
  (fixedDeclValue d).map (fun f => (d.name, f))

/-- The fixed-variable environment of a model.  Later duplicates are
    shadowed by `lookupIdent`'s first-match order; well-formed models
    have no duplicate names. -/
def fixedEnv (m : Model) : Ident → Option Fixed :=
  fun x => lookupIdent x (m.variables.filterMap fixedEntry)

/-- The set-valued part of a fixed environment.  Substituting a fixed
    set value in an extensional set predicate is useful even when the
    other arguments are live, so this restricted view is used when the
    whole constraint is not ground. -/
def fixedSetOnlyEnv (env : Ident → Option Fixed) : Ident → Option Fixed :=
  fun x =>
    match env x with
    | some f@(.set _) => some f
    | _ => none

/-- Is this basic expression ground under the fixed environment? -/
def fixedGroundBasic (env : Ident → Option Fixed) : BasicExpr → Bool
  | .lit _ => true
  | .ident x => (env x).isSome

/-- Is this expression ground under the fixed environment? -/
def fixedGroundExpr (env : Ident → Option Fixed) : Expr → Bool
  | .basic b => fixedGroundBasic env b
  | .array es => es.all (fixedGroundBasic env)

/-- Does fixed substitution make every argument of this constraint
    ground?  Integer and Boolean substitution is applied only in that
    case.  A partial substitution could otherwise turn an accepted
    identifier shape into an unsupported literal shape, for example
    `bool2int(x, 0)` or an element row with a literal array entry; the
    downstream literal fold decides the fully ground call instead. -/
def fixedGroundConstraint (env : Ident → Option Fixed)
    (c : ConstraintItem) : Bool :=
  c.args.all (fixedGroundExpr env)

/-- The environment used for the substitution in one constraint. -/
def fixedConstraintEnv (env : Ident → Option Fixed)
    (c : ConstraintItem) : Ident → Option Fixed :=
  if fixedGroundConstraint env c then env else fixedSetOnlyEnv env

/-- Replace a fixed identifier in a basic expression.  Set values are
    substituted only when `allowSet` is set (inside an extensional set
    predicate); integer and Boolean values are always substituted. -/
def fixedBasic (env : Ident → Option Fixed) (allowSet : Bool) :
    BasicExpr → BasicExpr
  | .lit l => .lit l
  | .ident x =>
      match env x with
      | none => .ident x
      | some f =>
          match f with
          | .set _ => if allowSet then .lit f.literal else .ident x
          | _ => .lit f.literal

/-- Replace fixed identifiers in an expression, including every element
    of an explicit array. -/
def fixedExpr (env : Ident → Option Fixed) (allowSet : Bool) :
    Expr → Expr
  | .basic b => .basic (fixedBasic env allowSet b)
  | .array es => .array (es.map (fixedBasic env allowSet))

/-- The standard set predicates whose interpretation is extensional in
    every set argument (the selected element of an array of sets and the
    result set included).  Substituting a set value by a semantically
    equal literal in these positions is sound; the proof is in
    `Compiler/Proofs/Fixed`.  Predicates outside this list are left
    untouched, so the pass never weakens the rejection of an unsupported
    set shape. -/
def setExtensionalNames : List String :=
  [ "set_in", "set_in_reif", "dom", "set_card",
    "set_eq", "set_eq_reif", "set_ne", "set_ne_reif",
    "set_le", "set_le_reif", "set_lt", "set_lt_reif",
    "set_subset", "set_subset_reif", "set_superset", "set_superset_reif",
    "set_union", "set_intersect", "set_diff", "set_symdiff",
    "array_set_element", "array_var_set_element",
    "array_var_set_element_nonshifted" ]

/-- Does the predicate interpret its set arguments extensionally? -/
def setExtensionalB (n : String) : Bool :=
  setExtensionalNames.contains n

/-- Substitute a fixed environment in every argument of a constraint. -/
def fixedConstraintWith (env : Ident → Option Fixed) (c : ConstraintItem) :
    ConstraintItem :=
  { c with
    args := c.args.map
      (fixedExpr env (setExtensionalB c.name.name)) }

/-- Substitute fixed identifiers in one constraint.  The full
    substitution is used only when the constraint becomes ground; a
    partial substitution keeps fixed set values visible in extensional
    set positions but leaves integer and Boolean identifiers alone. -/
def fixedConstraint (env : Ident → Option Fixed) (c : ConstraintItem) :
    ConstraintItem :=
  fixedConstraintWith (fixedConstraintEnv env c) c

/-- The definitional row for a fixed set variable: index `1` into the
    one-element array `[L]` and return it in `s`, which is exactly the
    source initializer `s = L` up to `Value.SemEq`. -/
def setFixedConstraint (n : Ident) (s : SetLiteral) : ConstraintItem :=
  { name := Ident.mk "array_var_set_element"
    args := [Expr.basic (.lit (.int 1)),
             Expr.array [BasicExpr.lit (.set s)],
             Expr.basic (.ident n)]
    anns := [] }

/-- One declaration and the rows generated for it.  A scalar set
    declaration with a literal initializer loses the initializer; its
    value is fixed by `setFixedConstraint` instead.  Every other
    declaration is untouched. -/
def fixedDecl (d : VarDeclItem) : VarDeclItem × List ConstraintItem :=
  match d with
  | .basic ty n anns (some (.lit (.set s))) =>
      if ty.base = .setOfInt then
        (.basic ty n anns none, [setFixedConstraint n s])
      else (d, [])
  | _ => (d, [])

/-- Fixed-variable propagation: substitute fixed scalar identifiers in
    the constraints (set literals only in extensional positions) and
    turn fixed set initializers into explicit defining constraints. -/
def fixedModel (m : Model) : Model :=
  let env := fixedEnv m
  let ds := m.variables.map fixedDecl
  { m with
    variables := ds.map Prod.fst
    constraints :=
      m.constraints.map (fixedConstraint env) ++ ds.flatMap Prod.snd }

/-- Hash-map index of fixed variable values (first declaration wins,
    matching `lookupIdent` over `m.variables.filterMap fixedEntry`). -/
def fixedMapOf (vs : List VarDeclItem) : Std.HashMap String Fixed :=
  vs.foldr (fun d acc =>
    match fixedEntry d with
    | some (x, f) => acc.insert x.name f
    | none => acc) {}

private theorem fixedMapOf_getElem? (vs : List VarDeclItem) (x : Ident) :
    (fixedMapOf vs)[x.name]? = lookupIdent x (vs.filterMap fixedEntry) := by
  induction vs with
  | nil => simp [fixedMapOf, lookupIdent]
  | cons d ds ih =>
      simp only [fixedMapOf, List.foldr_cons, List.filterMap_cons] at ih ⊢
      cases h : fixedEntry d with
      | none => exact ih
      | some xf =>
          rcases xf with ⟨y, f⟩
          simp only [lookupIdent]
          rw [Std.HashMap.getElem?_insert]
          by_cases heq : y.name = x.name
          · simp [heq]
          · have hxy : x.name ≠ y.name := fun h' => heq h'.symm
            simp [heq, hxy, ih]

/-- Fast compiled twin of `fixedModel`: builds the fixed-variable hash map
    once per model instead of scanning `m.variables` on every identifier. -/
def fixedModelFast (m : Model) : Model :=
  let mp := fixedMapOf m.variables
  let env : Ident → Option Fixed := fun x => mp[x.name]?
  let ds := m.variables.map fixedDecl
  { m with
    variables := ds.map Prod.fst
    constraints :=
      m.constraints.map (fixedConstraint env) ++ ds.flatMap Prod.snd }

@[csimp] theorem fixedModel_eq_fast : @fixedModel = @fixedModelFast := by
  funext m
  have henv : fixedEnv m = fun x => (fixedMapOf m.variables)[x.name]? := by
    funext x
    exact (fixedMapOf_getElem? m.variables x).symm
  unfold fixedModel fixedModelFast
  rw [henv]

end LeanFzn.Compiler
