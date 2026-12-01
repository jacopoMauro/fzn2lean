/-
# AST-only model-level upstream semantics

Purpose: Define parameter honesty, variable domain respect, initializer
  equality, constraint/model satisfaction, objective evaluation, and optimality
  purely over `LeanFzn.Syntax.AST` and `LeanFzn.Specification.Upstream.Val`.
Imports: `LeanFzn.Specification.Upstream.Upstream` only (which imports
  `LeanFzn.Syntax.AST` only); `audits/check_module_boundaries.py` forbids any
  `Semantics`, `Checker`, `Compiler`, `Engine`, `Parser`, or `Integration`
  import.
DAG: AST -> Upstream.Upstream -> Upstream.Model -> UpstreamLink.Model.
-/
import LeanFzn.Specification.Upstream.Upstream

namespace LeanFzn.Specification.Upstream

open LeanFzn

/-- A store mapping variable and parameter identifiers to upstream reference values. -/
abbrev UpstreamStore := Ident → Option Val

/-- Upstream reference value denoted by a FlatZinc basic literal. -/
def valOfBasicLit : BasicLiteral → Val
  | .bool b => .bool b
  | .int i => .int i
  | .set s => .setOfInt s

/-- Evaluate a basic expression in an upstream store. -/
def evalBasic (store : UpstreamStore) : BasicExpr → Option Val
  | .lit l => some (valOfBasicLit l)
  | .ident x => store x

/-- Evaluate a FlatZinc expression in an upstream store. -/
def evalExpr (store : UpstreamStore) : Expr → Option Val
  | .basic e => evalBasic store e
  | .array es => (es.mapM (evalBasic store)).map Val.array

/-- Upstream domain membership for a declared basic variable type. -/
def UpstreamDomain : BasicVarType → Val → Prop
  | .par .bool, .bool _ => True
  | .par .int, .int _ => True
  | .par .setOfInt, .setOfInt _ => True
  | .intRange lo hi, .int x => lo ≤ x ∧ x ≤ hi
  | .intSet xs, .int x => x ∈ xs
  | .setOfIntRange lo hi, .setOfInt s => ∀ x, SetIn x s → lo ≤ x ∧ x ≤ hi
  | .setOfIntSet allowed, .setOfInt s => ∀ x, SetIn x s → x ∈ allowed
  | _, _ => False

/-- Declared identifier of a parameter declaration. -/
def UpstreamParName : ParDeclItem → Ident
  | .basic _ n _ | .array _ _ n _ => n

/-- Fixed reference value of a parameter declaration. -/
def UpstreamParVal : ParDeclItem → Val
  | .basic _ _ v => valOfBasicLit v
  | .array _ _ _ vs => .array (vs.map valOfBasicLit)

/-- Every declared parameter maps to its declared fixed value in `store`. -/
def UpstreamParamHonest (m : Model) (store : UpstreamStore) : Prop :=
  ∀ d ∈ m.parameters, store (UpstreamParName d) = some (UpstreamParVal d)

/-- Semantic equality of upstream scalar values (extensional equality on sets). -/
def UpstreamSemEq : Val → Val → Prop
  | .bool a, .bool b => a = b
  | .int a, .int b => a = b
  | .setOfInt a, .setOfInt b => ∀ x, SetIn x a ↔ SetIn x b
  | _, _ => False

/-- Pairwise relation between equal-length lists. -/
def UpstreamForall2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ UpstreamForall2 R as bs
  | _, _ => False

/-- Upstream variable-initializer constraint for a variable declaration. -/
def UpstreamInitHolds (store : UpstreamStore) : VarDeclItem → Prop
  | .basic _ _ _ none => True
  | .basic _ n _ (some v) =>
      ∃ val val', evalBasic store v = some val ∧ store n = some val' ∧
        UpstreamSemEq val val'
  | .array _ n _ es =>
      ∃ vs ws, es.mapM (evalBasic store) = some vs ∧ store n = some (.array ws) ∧
        UpstreamForall2 UpstreamSemEq vs ws

/-- Upstream variable-domain and array-length respect for all variable declarations. -/
def UpstreamVarsRespect (m : Model) (store : UpstreamStore) : Prop :=
  ∀ d ∈ m.variables, match d with
    | .basic ty n _ _ => ∃ v, store n = some v ∧ UpstreamDomain ty v
    | .array ty n _ _ => ∃ vs, store n = some (.array vs) ∧
        vs.length = ty.idx.hi.toNat ∧ ∀ v ∈ vs, UpstreamDomain ty.elem v

/-- Upstream satisfaction of a single constraint item. -/
def UpstreamConstraintHolds (store : UpstreamStore) (c : ConstraintItem) : Prop :=
  ∃ args, c.args.mapM (evalExpr store) = some args ∧ UpstreamHolds c.name.name args

/-- Dynamic upstream satisfaction of a FlatZinc model (constraints, variable domains,
    and initializers). -/
def UpstreamSatisfies (m : Model) (store : UpstreamStore) : Prop :=
  (∀ c ∈ m.constraints, UpstreamConstraintHolds store c) ∧
  UpstreamVarsRespect m store ∧
  (∀ d ∈ m.variables, UpstreamInitHolds store d)

/-- Upstream objective value of a store on a solve item. -/
def UpstreamObjective (store : UpstreamStore) : SolveItem → Option Int
  | .satisfy _ => none
  | .minimize _ e | .maximize _ e =>
      match evalBasic store e with
      | some (.int i) => some i
      | _ => none

/-- Objective attainment for optimization models in upstream semantics. -/
def UpstreamObjectiveAttained (m : Model) (store : UpstreamStore) : Prop :=
  match m.solve with
  | .satisfy _ => True
  | .minimize _ _ | .maximize _ _ => ∃ i, UpstreamObjective store m.solve = some i

/-- Upstream optimality among parameter-honest satisfying stores. -/
def UpstreamIsOptimal (m : Model) (store : UpstreamStore) : Prop :=
  match m.solve with
  | .satisfy _ => True
  | .minimize _ _ => ∀ other i j, UpstreamSatisfies m other → UpstreamParamHonest m other →
      UpstreamObjective store m.solve = some i → UpstreamObjective other m.solve = some j → i ≤ j
  | .maximize _ _ => ∀ other i j, UpstreamSatisfies m other → UpstreamParamHonest m other →
      UpstreamObjective store m.solve = some i → UpstreamObjective other m.solve = some j → j ≤ i

/-- Upstream solution: dynamic satisfaction, parameter honesty, objective attainment,
    and optimality. -/
def UpstreamIsSolution (m : Model) (store : UpstreamStore) : Prop :=
  UpstreamSatisfies m store ∧ UpstreamParamHonest m store ∧
    UpstreamObjectiveAttained m store ∧ UpstreamIsOptimal m store

end LeanFzn.Specification.Upstream
