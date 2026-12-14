/-
File: LeanFzn/Compiler/Normalize.lean

Purpose:
  The array front end of the certified compiler (PLAN.md task X1).
  FlatZinc models routinely declare parameter arrays
  (`array [1..n] of int: a = [..];`) and variable arrays that are pure
  aliases of declared scalar variables
  (`array [1..n] of var int: x :: output_array(..) = [v1,..,vn];`).
  `compileModel` handles scalar declarations only; this module reduces
  the array declarations to that fragment by SOURCE-LEVEL INLINING.
  Between array inlining and compilation it runs the L4 fragment sweep
  (`Fragment.fragmentModel`: scalar parameter substitution and
  supported scalar-initializer expansion), the L1/L2/L3 literal folds,
  and the constant-set membership domain restriction
  (`SetIn.restrictSetInModel`), so `set_in` over a plain declared scalar
  is a domain restriction rather than a leaf constraint.  The array part:

  * `arrayDefs m` lists, for every array declaration of `m`, the
    element expressions the array denotes (a parameter array: its
    literals; a variable array: its initializer);
  * `normalizeModel m` drops the array declarations and replaces every
    constraint argument that is the bare NAME of an array by the
    corresponding explicit array literal, which the unchanged
    `compileConstraints` already handles;
  * `compileModelFull m` runs the U1 bounds pass (`boundsModel`, which
    narrows unbounded `var int` declarations to intervals forced by the
    constraints, or rejects the model) and then `compileModel` on the
    normalized model, re-attaching the original model as `source` and a
    `toStore` that additionally gives every array name its (element-wise)
    value, so the produced store is a store of the ORIGINAL model.

  The variable-array alias gate (`arraysOkB`) is deliberately narrow so
  that the array's declared element type is automatically satisfied:
  the element type must be unrestricted `var int` / `var bool` / set,
  every element must be a literal of that base type or the name of a
  declared initializer-free scalar variable of that base type, and array
  names must not be reused as element or explicit-array identifiers.

  Set-valued variable arrays get one extra restriction (`setArrayUseOkB`):
  a set-array name may occur only as the array argument of the three
  set-element constraints.  This keeps the S5 shape pass complete: every
  surviving use of a variable set array is an element selection, whose
  semantics is extensional in the selected set value.

  `compileModel` and all its theorems are UNCHANGED; the correctness
  theorems for `compileModelFull` are in `Proofs/Normalize` (array
  inlining) and `Proofs/SetIn` (the constant-set domain restriction).

Dependencies:
  - LeanFzn.Compiler.Compile: `compileModel`, `CompiledProblem`.
  - LeanFzn.Compiler.SetIn: the constant-set domain restriction.
-/

import LeanFzn.Semantics.Admission
import LeanFzn.Compiler.Compile
import LeanFzn.Compiler.Bounds
import LeanFzn.Compiler.Fixed
import LeanFzn.Compiler.Fragment
import LeanFzn.Compiler.LiteralFold
import LeanFzn.Compiler.SetIn
import LeanFzn.Compiler.SetExpand
import LeanFzn.Compiler.SetShape
import Std.Data.HashSet.Lemmas

namespace LeanFzn.Compiler
open LeanFzn.Solver.Propagation.DomainFiltering
open LeanFzn LeanFzn.Semantics LeanFzn.Semantics.Evaluation

/-- A parameter array's definition: its literals as expressions. -/
def parArrayDef : ParDeclItem → Option (Ident × List BasicExpr)
  | .array _ _ n lits => some (n, lits.map BasicExpr.lit)
  | _ => none

/-- A variable array's definition: its initializer. -/
def varArrayDef : VarDeclItem → Option (Ident × List BasicExpr)
  | .array _ n _ es => some (n, es)
  | _ => none

/-- Every array declaration's element expressions, keyed by name
    (parameter arrays first). -/
def arrayDefs (m : Model) : List (Ident × List BasicExpr) :=
  m.parameters.filterMap parArrayDef ++ m.variables.filterMap varArrayDef

/-- One step of the `basicNamesOf` fold. -/
def basicNameStep (p : BasicVarType → Bool) (s : Std.HashSet String)
    (d : VarDeclItem) : Std.HashSet String :=
  match d with
  | .basic ty n _ none => cond (p ty) (s.insert n.name) s
  | _ => s

/-- The fold behind `basicNamesOf`; shared with the correctness lemma so
    the generated match auxiliary is the same term. -/
def basicNamesFold (ds : List VarDeclItem) (s : Std.HashSet String)
    (p : BasicVarType → Bool) : Std.HashSet String :=
  ds.foldl (basicNameStep p) s

/-- The names of the initializer-free basic variables whose type satisfies
    `p`, computed once per model.  This is the lookup table that makes the
    array gate linear in the number of elements; the naive form rescanned
    every variable for every array element. -/
def basicNamesOf (m : Model) (p : BasicVarType → Bool) : Std.HashSet String :=
  basicNamesFold m.variables ∅ p

/-- The precomputed array-gate lookup tables.  `allSets` covers every
    set-typed basic variable; `sets` keeps the finite-universe ones that
    the set-array element gate requires. -/
structure ArrayGate where
  ints : Std.HashSet String
  bools : Std.HashSet String
  allSets : Std.HashSet String
  sets : Std.HashSet String

/-- Build the array-gate tables in one pass over the variable declarations. -/
def arrayGate (m : Model) : ArrayGate :=
  { ints := basicNamesOf m (fun ty => decide (ty.base = .int)),
    bools := basicNamesOf m (fun ty => decide (ty.base = .bool)),
    allSets := basicNamesOf m (fun ty => decide (ty.base = .setOfInt)),
    sets := basicNamesOf m (fun ty => (setUniverse? ty).isSome) }

def isArrayPar : ParDeclItem → Bool
  | .array .. => true
  | _ => false

def isBasicVar : VarDeclItem → Bool
  | .basic .. => true
  | _ => false

/-- Inline a bare array name by its element list. -/
def inlineExpr (defs : List (Ident × List BasicExpr)) : Expr → Expr
  | .basic (.ident x) =>
      match lookupIdent x defs with
      | some es => .array es
      | none => .basic (.ident x)
  | e => e

def inlineConstraint (defs : List (Ident × List BasicExpr))
    (c : ConstraintItem) : ConstraintItem :=
  { c with args := c.args.map (inlineExpr defs) }

/-- The model without its array declarations, constraint array names
    inlined. -/
def normalizeModel (m : Model) : Model :=
  let defs := arrayDefs m
  { m with
    parameters := m.parameters.filter (fun d => !isArrayPar d)
    variables := m.variables.filter isBasicVar
    constraints := m.constraints.map (inlineConstraint defs) }

/-- Fast twin of `SetIn.restrictSetInModel`: collect the tagged
    constant-set restrictions once, gate the variable rewrite by the
    subject-name hash set, and gate the drop test by the hash set of
    plain finite integer variable names.  The equality with the scanning
    definition is `restrictSetInModelFast_eq` in `Proofs/Normalize`. -/
def restrictSetInModelFast (m : Model) : Model :=
  let rs := setInRestrictionList m
  let subjects := setInSubjectNames rs
  let finites := basicNamesOf m (fun ty => isFiniteIntType ty)
  let bad := restrictionBadNames rs m
  { m with
    variables := m.variables.map (restrictVarDeclOf rs subjects)
    constraints := m.constraints.filter (fun c => !setInRestrictsOf finites bad c) }

/-- The full source normalization: array inlining, fixed-variable
    propagation, the L4 fragment pass (scalar-parameter substitution and
    initializer expansion), literal folding, then the constant-set
    membership domain restriction. -/
def normalizeFull (m : Model) : Model :=
  restrictSetInModelFast
    (foldLiteralsModel (fragmentModel (fixedModel (normalizeModel m))))

/-- A variable-array element is acceptable: a literal of the array's
    base type, or the name of a declared initializer-free scalar
    variable of that base type that is not itself an array name. -/
def elemOkB (m : Model) (defs : List (Ident × List BasicExpr))
    (b : BaseType) : BasicExpr → Bool
  | .lit (.int _) => decide (b = .int)
  | .lit (.bool _) => decide (b = .bool)
  | .lit (.set _) => false
  | .ident x =>
      (lookupIdent x defs).isNone &&
      m.variables.any (fun d => match d with
        | .basic ty n _ none => n.name == x.name && decide (ty.base = b)
        | _ => false)

/-- A set-valued variable-array element is acceptable: a set literal, or
    the name of a declared initializer-free basic set variable with a
    finite universe (and not itself an array name). -/
def setElemOkB (m : Model) (defs : List (Ident × List BasicExpr)) :
    BasicExpr → Bool
  | .lit (.set _) => true
  | .ident x =>
      (lookupIdent x defs).isNone &&
      m.variables.any (fun d => match d with
        | .basic ty n _ none => n.name == x.name && (setUniverse? ty).isSome
        | _ => false)
  | _ => false

/-- A set literal whose denotation lies inside the given universe. -/
def setLitUnivOkB (us : List Int) : SetLiteral → Bool
  | .intSet xs => xs.all (fun x => us.contains x)
  | .intRange lo hi => (setElems (.interval lo hi)).all (fun x => us.contains x)

/-- A set-valued array element whose whole declared universe lies inside
    the given universe: a set literal inside it, or the name of a
    declared initializer-free basic set variable whose finite universe is
    inside it.  This static check is what keeps the dropped array
    declaration's element-type containment true at run time. -/
def setElemUnivOkB (m : Model) (defs : List (Ident × List BasicExpr))
    (us : List Int) : BasicExpr → Bool
  | .lit (.set s) => setLitUnivOkB us s
  | .ident x =>
      (lookupIdent x defs).isNone &&
      m.variables.any (fun d => match d with
        | .basic ty n _ none => n.name == x.name &&
            match setUniverse? ty with
            | some vs => vs.all (fun v => us.contains v)
            | none => false
        | _ => false)
  | _ => false

/-- A variable declaration passes the array gate: scalar declarations
    always; arrays only as unrestricted int/bool/set aliases of
    acceptable elements, or as set arrays whose element universe is
    contained in the declared element type. -/
def varArrayOkB (m : Model) (defs : List (Ident × List BasicExpr)) :
    VarDeclItem → Bool
  | .array ty _ _ es =>
      match ty.elem with
      | .par .int => es.all (elemOkB m defs .int)
      | .par .bool => es.all (elemOkB m defs .bool)
      | .par .setOfInt => es.all (setElemOkB m defs)
      | .setOfIntRange lo hi =>
          es.all (setElemUnivOkB m defs (setElems (.interval lo hi)))
      | .setOfIntSet xs =>
          es.all (setElemUnivOkB m defs
            ((IntSetValue.enumeration xs).sortElems))
      | _ => false
  | _ => true

/-- Fast twin of `elemOkB`: the per-type name tables replace the scan of
    the whole variable list for every array element. -/
def elemOkBFast (g : ArrayGate) (defs : List (Ident × List BasicExpr))
    (b : BaseType) : BasicExpr → Bool
  | .lit (.int _) => decide (b = .int)
  | .lit (.bool _) => decide (b = .bool)
  | .lit (.set _) => false
  | .ident x =>
      (lookupIdent x defs).isNone &&
      match b with
      | .int => g.ints.contains x.name
      | .bool => g.bools.contains x.name
      | .setOfInt => g.allSets.contains x.name

/-- Fast twin of `setElemOkB`. -/
def setElemOkBFast (g : ArrayGate) (defs : List (Ident × List BasicExpr)) :
    BasicExpr → Bool
  | .lit (.set _) => true
  | .ident x => (lookupIdent x defs).isNone && g.sets.contains x.name
  | _ => false

/-- Fast twin of `varArrayOkB`.  Ranged set arrays reuse the scanning
    universe check, since they are rare and the tables carry only names. -/
def varArrayOkBFast (g : ArrayGate) (m : Model)
    (defs : List (Ident × List BasicExpr)) :
    VarDeclItem → Bool
  | .array ty _ _ es =>
      match ty.elem with
      | .par .int => es.all (elemOkBFast g defs .int)
      | .par .bool => es.all (elemOkBFast g defs .bool)
      | .par .setOfInt => es.all (setElemOkBFast g defs)
      | .setOfIntRange lo hi =>
          es.all (setElemUnivOkB m defs (setElems (.interval lo hi)))
      | .setOfIntSet xs =>
          es.all (setElemUnivOkB m defs
            ((IntSetValue.enumeration xs).sortElems))
      | _ => false
  | _ => true

/-- A scalar initializer may not mention an array name: array definitions
    are inlined into constraints only. -/
def initializerOkB (defs : List (Ident × List BasicExpr)) :
    VarDeclItem → Bool
  | .basic _ _ _ (some b) =>
      match b with
      | .ident x => (lookupIdent x defs).isNone
      | .lit _ => true
  | _ => true

/-- A constraint argument passes the array gate: an explicit array
    literal must not mention an array name. -/
def explicitOkB (defs : List (Ident × List BasicExpr)) : Expr → Bool
  | .array es => es.all (fun b => match b with
      | .ident x => (lookupIdent x defs).isNone
      | _ => true)
  | _ => true

/-- The names of the variable arrays whose elements are sets. -/
def setArrayNames (m : Model) : List String :=
  m.variables.filterMap fun d =>
    match d with
    | .array ty n _ _ =>
        if ty.elem.base = .setOfInt then some n.name else none
    | .basic .. => none

/-- Does this basic expression mention one of the given names? -/
def mentionsName (names : List String) : BasicExpr → Bool
  | .ident x => names.contains x.name
  | _ => false

/-- Does this expression mention one of the given names? -/
def exprMentionsName (names : List String) : Expr → Bool
  | .basic b => mentionsName names b
  | .array es => es.any (mentionsName names)

/-- The array argument of a set-element constraint may be a bare array
    name or an explicit array whose elements mention no set-array name. -/
def elemArrayArgOkB (names : List String) : Expr → Bool
  | .array es => es.all (fun b => !mentionsName names b)
  | _ => true

/-- A set-array name may occur only as the array argument of the three
    set-element constraints; every other occurrence rejects the model.
    The index and target arguments must not mention a set-array name. -/
def setArrayUseOkB (names : List String) (c : ConstraintItem) : Bool :=
  match c.name.name, c.args with
  | "array_var_set_element", [a0, a1, a2] =>
      !exprMentionsName names a0 && elemArrayArgOkB names a1 &&
        !exprMentionsName names a2
  | "array_set_element", [a0, a1, a2] =>
      !exprMentionsName names a0 && elemArrayArgOkB names a1 &&
        !exprMentionsName names a2
  | "array_var_set_element_nonshifted", [a0, a1, a2] =>
      !exprMentionsName names a0 && elemArrayArgOkB names a1 &&
        !exprMentionsName names a2
  | _, _ => c.args.all (fun e => !exprMentionsName names e)

/-- The array gate.  The array-definition table is computed ONCE per
    model: the previous body recomputed it at every constraint (the
    partial application `explicitOkB (arrayDefs m)` was rebuilt inside
    the `List.all` lambda), which dominated the 1HZ5 compile time. -/
def arraysOkB (m : Model) : Bool :=
  let defs := arrayDefs m
  let snames := setArrayNames m
  let gate := arrayGate m
  m.variables.all (varArrayOkBFast gate m defs) &&
  m.variables.all (initializerOkB defs) &&
  m.constraints.all (fun c =>
    c.args.all (explicitOkB defs) && setArrayUseOkB snames c)

/-- The value of an array name under a store: its elements evaluated. -/
def arrayValue (defs : List (Ident × List BasicExpr)) (s : Store)
    (x : Ident) : Option Value :=
  (lookupIdent x defs).bind (fun es =>
    (es.mapM (BasicExpr.eval s)).map Value.array)

/-- The store extended with the array names' values (array names take
    precedence). -/
def fullStore (defs : List (Ident × List BasicExpr)) (s : Store) : Store :=
  fun x =>
    match arrayValue defs s x with
    | some v => some v
    | none => s x

/-- Hash-map index of array definitions (first entry wins, matching `lookupIdent`). -/
def arrayDefsMap (defs : List (Ident × List BasicExpr)) :
    Std.HashMap String (List BasicExpr) :=
  defs.foldr (fun kv acc => acc.insert kv.1.name kv.2) {}

private theorem arrayDefsMap_getElem? (defs : List (Ident × List BasicExpr)) (x : Ident) :
    (arrayDefsMap defs)[x.name]? = lookupIdent x defs := by
  induction defs with
  | nil => simp [arrayDefsMap, lookupIdent]
  | cons kv rest ih =>
      simp only [arrayDefsMap, List.foldr_cons, lookupIdent] at ih ⊢
      rw [Std.HashMap.getElem?_insert]
      by_cases heq : kv.1.name = x.name
      · simp [heq]
      · have hxy : x.name ≠ kv.1.name := fun h' => heq h'.symm
        simp [heq, hxy, ih]

/-- Fast compiled twin of `fullStore`: builds the array-definition hash map
    once per store instead of linearly scanning `defs` on every variable lookup. -/
def fullStoreFast (defs : List (Ident × List BasicExpr)) (s : Store) : Store :=
  let mp := arrayDefsMap defs
  fun x =>
    match (mp[x.name]?).bind (fun es => (es.mapM (BasicExpr.eval s)).map Value.array) with
    | some v => some v
    | none => s x

@[csimp] theorem fullStore_eq_fast : @fullStore = @fullStoreFast := by
  funext defs s x
  simp only [fullStore, fullStoreFast, arrayValue, arrayDefsMap_getElem?]

/-- Find an already-seen table with exactly the given elements.  The
    hash only narrows the candidates; the `==` test is what guarantees
    the returned list equals `xs` (see `findShared_eq`). -/
def findShared (tbl : List (UInt64 × List Int)) (xs : List Int) :
    Option (List Int) :=
  match tbl with
  | [] => none
  | _ =>
      let h := hash xs
      (tbl.find? fun p => p.1 == h && p.2 == xs).map Prod.snd

theorem findShared_eq {tbl : List (UInt64 × List Int)} {xs ys : List Int}
    (h : findShared tbl xs = some ys) : ys = xs := by
  unfold findShared at h
  split at h
  · simp at h
  · rename_i hne
    cases hf : tbl.find? (fun p => p.1 == hash xs && p.2 == xs) with
    | none => simp [hf] at h
    | some p =>
        simp [hf] at h
        subst h
        have hp := List.find?_some hf
        simp only [Bool.and_eq_true] at hp
        exact beq_iff_eq.mp hp.2

/-- Replace every `array_int_element` table by the first equal table seen
    earlier in the constraint list.  The replacement is value-preserving
    (`shareConstraints_fst`); it lets all occurrences of one repeated
    parameter array share a single list spine. -/
def shareConstraints (tbl : List (UInt64 × List Int)) :
    List DomConstraint → List DomConstraint × List (UInt64 × List Int)
  | [] => ([], tbl)
  | c :: cs =>
      match c with
      | .arrayIntElementSlot xs i k =>
          match findShared tbl xs with
          | some ys =>
              let r := shareConstraints tbl cs
              (.arrayIntElementSlot ys i k :: r.1, r.2)
          | none =>
              let r := shareConstraints ((hash xs, xs) :: tbl) cs
              (.arrayIntElementSlot xs i k :: r.1, r.2)
      | c =>
          let r := shareConstraints tbl cs
          (c :: r.1, r.2)

theorem shareConstraints_fst (tbl : List (UInt64 × List Int))
    (cs : List DomConstraint) : (shareConstraints tbl cs).1 = cs := by
  induction cs generalizing tbl with
  | nil => rfl
  | cons c cs ih =>
      unfold shareConstraints
      split
      · split
        · rename_i ys heq
          simp [findShared_eq heq, ih]
        · simp [ih]
      · simp [ih]

/-- Share repeated `array_int_element` table payloads in the compiled
    problem.  This changes no constraint's value (`shareArrays_eq`), so
    it is invisible to every preservation theorem; it only stops the
    front end from retaining one copy of a large parameter array per
    occurrence. -/
def shareArrays (p : CompiledProblem DomConstraint) :
    CompiledProblem DomConstraint :=
  { p with constraints := (shareConstraints [] p.constraints).1 }

theorem shareArrays_eq (p : CompiledProblem DomConstraint) :
    shareArrays p = p := by
  unfold shareArrays
  cases p
  simp [shareConstraints_fst]

/-- Re-attach the original model, the array-extended store, and the
    reconstruction of the expanded set variables from their fresh
    Booleans. -/
def relabel (m : Model) (se : SetExpansion)
    (p : CompiledProblem DomConstraint) : CompiledProblem DomConstraint :=
  -- Keep only the set table: the reconstruction reads `se.sets` (the
  -- `model` field is dead), and retaining the set-expansion model would
  -- keep the whole normalized (array-inlined) model alive through search.
  -- The array definitions are recomputed only when a solution store is
  -- actually requested, so their expression form is not retained either.
  let se' : SetExpansion := { se with model := m }
  let p' := shareArrays p
  { p' with
    source := m
    toStore := fun a =>
      let defs := arrayDefs m
      fullStore defs (setStore se' (p'.toStore a)) }

private theorem setInfoIndex_foldr_norm (is : List SetInfo) (x : String) :
    (is.foldr (fun i acc => acc.insert i.name i) ({} : Std.HashMap String SetInfo))[x]? =
      is.find? (fun i => decide (i.name = x)) := by
  induction is with
  | nil => simp
  | cons i rest ih =>
      simp only [List.foldr_cons, List.find?_cons]
      rw [Std.HashMap.getElem?_insert]
      by_cases h : i.name = x
      · simp [h]
      · simp [h, ih]

@[noinline] def mkFullStoreStep (mp : Std.HashMap String (List BasicExpr)) (s : Store) :
    StoreBox Store :=
  ⟨fun x =>
    match (mp[x.name]?).bind (fun es => (es.mapM (BasicExpr.eval s)).map Value.array) with
    | some v => some v
    | none => s x⟩

@[noinline] def mkSetStoreStep (idx : Std.HashMap String SetInfo) (s : Store) :
    StoreBox Store :=
  ⟨fun x =>
    match idx[x.name]? with
    | some i => some (.setOfInt (i.rebuilt s))
    | none => s x⟩

@[noinline] def mkRelabelStoreBox (mp? : Option (Std.HashMap String (List BasicExpr)))
    (sidx? : Option (Std.HashMap String SetInfo))
    (toS : List Value → Store) (a : List Value) : StoreBox Store :=
  let s0 := toS a
  match sidx?, mp? with
  | none, none => ⟨s0⟩
  | none, some mp => mkFullStoreStep mp s0
  | some idx, none => mkSetStoreStep idx s0
  | some idx, some mp =>
      let b1 := mkSetStoreStep idx s0
      mkFullStoreStep mp b1.val

/-- Fast compiled twin of `relabel`: builds `arrayDefsMap` and `se.infoIndex`
    once at compile time (skipping either wrapper when empty) and wraps `toStore`
    through `unboxFn` so `p'.toStore a` builds `a.toArray` once per incumbent
    instead of on every variable lookup. -/
def relabelFast (m : Model) (se : SetExpansion)
    (p : CompiledProblem DomConstraint) : CompiledProblem DomConstraint :=
  let p' := shareArrays p
  let defs := arrayDefs m
  let mp? := if defs.isEmpty then none else some (arrayDefsMap defs)
  let sidx? := if se.sets.isEmpty then none else some se.infoIndex
  { p' with
    source := m
    toStore := unboxFn (mkRelabelStoreBox mp? sidx? p'.toStore) }

@[csimp] theorem relabel_eq_fast : @relabel = @relabelFast := by
  funext m se p
  unfold relabel relabelFast
  dsimp only
  congr 1
  funext a x
  unfold unboxFn mkRelabelStoreBox
  dsimp only
  cases hsets : se.sets with
  | nil =>
      have hset0 : setStore { model := m, sets := [] } ((shareArrays p).toStore a) =
          (shareArrays p).toStore a := by
        funext y; simp [setStore, SetExpansion.infoOf]
      rw [hset0]
      cases hdefs : arrayDefs m with
      | nil =>
          simp [fullStore, arrayValue, lookupIdent]
      | cons kv rest =>
          simp only [List.isEmpty_nil, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true,
            mkFullStoreStep, fullStore, arrayValue, arrayDefsMap_getElem?]
  | cons hd tl =>
      have hidx : ∀ y : Ident, se.infoIndex[y.name]? =
          ({ model := m, sets := hd :: tl } : SetExpansion).infoOf y := by
        intro y
        simpa [SetExpansion.infoIndex, SetExpansion.infoOf, hsets] using
          setInfoIndex_foldr_norm (hd :: tl) y.name
      have hset1 : (mkSetStoreStep se.infoIndex ((shareArrays p).toStore a)).val =
          setStore { model := m, sets := hd :: tl } ((shareArrays p).toStore a) := by
        funext y
        simp only [mkSetStoreStep, setStore, hidx y]; rfl
      cases hdefs : arrayDefs m with
      | nil =>
          simp [hset1, fullStore, arrayValue, lookupIdent]
      | cons kv rest =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            hset1, mkFullStoreStep, fullStore, arrayValue, arrayDefsMap_getElem?]

/-- Compile a model with parameter arrays, variable-array aliases, constant-set
    membership and scalar set variables: expand the declared set variables
    (with the original model's names taken, so the fresh Booleans also avoid
    the array names normalization removed), run the U1 bounds pass, then
    `compileModel`, with the original model as `source` and a `toStore` that
    reconstructs arrays and set values. -/
def compileModelFull (m : Model) :
    Except String (CompiledProblem DomConstraint) :=
  if Admission.admittedB m && arraysOkB m then
    match shapeExpandModel (normalizeFull m) with
    | none => .error "unsupported set shape"
    | some sh =>
        match setExpandModel sh.model with
        | none => .error "unsupported set variable shape"
        | some se =>
            match boundsModel se.model with
            | none => .error "unbounded integer variable without certified bounds"
            | some mb =>
                match compileModel mb with
                | .error e => .error e
                | .ok p => .ok (relabel m se p)
  else .error "unsupported source fragment, array declaration or array argument"

/-- Source admission is checked before normalization can fold a global call
into an always-false row. Thus an unsupported shape cannot become UNSAT. -/
theorem compileModelFull_admitted {m : Model} {p : CompiledProblem DomConstraint}
    (h : compileModelFull m = .ok p) : Admission.Admitted m := by
  unfold compileModelFull at h
  split at h
  · rename_i hg
    exact (Admission.admittedB_iff m).mp ((Bool.and_eq_true _ _).mp hg).1
  · cases h

/-! ## External predicate declarations

MiniZinc emits a bodiless `predicate` declaration for every global
constraint that survives flattening (e.g.
`predicate fzn_all_different_int(array [int] of var int: xs);`).
`PredicateItem` has no body, so when the declared parameter list is
exactly the external signature of the same name, the declaration is a
transparent re-declaration of a predicate the compiler already
implements; erasing it does not change the model's variables,
parameters or constraints.  The gate below accepts exactly those
declarations and `compileModelExternal` then runs the ordinary
`compileModelFull` on the erased model. -/

/-- A predicate declaration whose declared parameter list is the external
    signature of the same name. -/
def externalPredicateB (p : PredicateItem) : Bool :=
  decide (LeanFzn.Semantics.Globals.fullSig p.name = [p.params.map (·.type)])

/-- Every model predicate declaration passes the external gate. -/
def externalPredicatesB (m : Model) : Bool :=
  m.predicates.all externalPredicateB

/-- Erase the (gated) external predicate declarations; variables,
    parameters and constraints are untouched. -/
def eraseExternalPredicates (m : Model) : Model :=
  { m with predicates := [] }

/-- Compile a model that may carry external predicate declarations.
    Declarations failing the gate are rejected with the historical
    message; accepted declarations are erased before compilation and the
    original model is re-attached as the problem's `source`. -/
def compileModelExternal (m : Model) :
    Except String (CompiledProblem DomConstraint) :=
  if externalPredicatesB m then
    match compileModelFull (eraseExternalPredicates m) with
    | .error e => .error e
    | .ok p => .ok { p with source := m }
  else .error "predicate items are outside the certified fragment"

end LeanFzn.Compiler
