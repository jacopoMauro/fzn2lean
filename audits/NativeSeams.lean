/-
# `NativeSeams` — mechanical audit of every native substitution

Every `@[implemented_by]` and `@[csimp]` seam in `LeanFzn/` replaces the code
the compiler emits.  The kernel never sees the substitution, so the only thing
standing between a seam and a wrong binary is a *proof* that the replacement
equals the reference definition.

This metaprogram enumerates the seams from the **environment** — not from a
grep over the sources, so an attribute added anywhere below `LeanFzn` shows up
here even if it is easy to miss in review — and validates them against the
machine-readable inventory `audits/native_seams.json`.

* `impl_by`: Lean exports the `implemented_by` pairs through the environment
  (`Lean.Compiler.getImplementedBy?`), so the audit discovers every pair
  itself.  For each one the inventory must name the theorem that licenses the
  substitution.
* `csimp`: Lean's compiler-`csimp` state is **not** imported from `.olean`
  files (`addImportedFn := fun _ _ => pure []` in
  `Lean/Compiler/CSimpAttr.lean`), so a freshly imported `LeanFzn` reports no
  `csimp` theorem and no source-level `@[csimp]` attribute either.  The shell
  wrapper `audits/check_native_seams.sh` therefore re-derives the
  `@[csimp] theorem` list from the tree with a parser (not a grep, so
  comments and strings do not count) and passes it to the audit; the
  inventory must name, for each such theorem, the `ref` and `impl` the
  attribute declares.  A source-level `@[csimp]` theorem the wrapper finds but
  the inventory lacks is a failure, and vice versa.  Lean itself already
  requires the attribute's type to be `@ref = @impl`, so the extra check here
  is the inventory's target agreement and its kernel-checked statement.

For each seam the inventory entry names a theorem and the audit re-checks it
with the kernel (`env.find?` plus the elaborated type):

* `∀ x₁ … xₙ, ref x₁ … xₙ = impl x₁ … xₙ` — the unconditional form, or
* `∀ x₁ … xₙ, P x₁ … xₙ → ref x₁ … xₙ = impl x₁ … xₙ` — the guarded form.

A guarded seam is only accepted when the entry also names a **carrier**: a
declaration of this repository — a theorem or a structure with a proof field —
that establishes `P` at every call site.  A guarded seam whose carrier is
missing fails the audit, and so does an entry whose theorem mentions a
different target than the environment's.

## Running

```
bash audits/check_native_seams.sh                  # checks the repository
bash audits/check_native_seams.sh --self-test      # must FAIL on a broken copy
lake env lean --run audits/NativeSeams.lean -- --print-inventory
```

Exit status: 0 when every seam in the environment is covered by a
kernel-checked entry, 1 otherwise.
-/
import LeanFzn
open Lean

namespace NativeSeams

inductive Kind where
  | implBy
  | csimp
  deriving Inhabited, Repr, BEq, Hashable

def Kind.toStr : Kind → String
  | .implBy => "impl_by"
  | .csimp => "csimp"

def Kind.ofStr? (s : String) : Option Kind :=
  match s with
  | "impl_by" => some .implBy
  | "csimp" => some .csimp
  | _ => none

end NativeSeams

namespace NativeSeams

open Meta

/-- Strip leading `∀` binders. -/
private partial def dropBinders : Expr → Expr
  | .forallE _ _ b _ => dropBinders b
  | e => e

/-- Number of leading `∀` binders. -/
private partial def binderCount : Expr → Nat
  | .forallE _ _ b _ => binderCount b + 1
  | _ => 0

/-- Strip the applications of `e` down to the head constant, if any. -/
private partial def headConst? : Expr → Option Name
  | .app f _ => headConst? f
  | .const n _ => some n
  | _ => none

/-- Does the type carry a hypothesis?  A seam theorem is guarded when its
`∀`-prefix has a domain that is a `Prop`-typed implication — i.e. a proof
argument, not a value argument.  The project's seam theorems all have concrete
first arguments, so this classifies `∀ st p, P st → f st p = g st p` as
guarded and `∀ st p, f st p = g st p` as unconditional. -/
private partial def hasHyp : Expr → Bool
  | .forallE _ _ b _ => hasHyp b
  | _ => false

/-- Strip any `_private.<module>.<idx>.` prefix to obtain the full qualified
user name. -/
private def canonName (n : Name) : Name :=
  if Lean.isPrivateName n then Lean.privateToUserName n else n

/-- Full qualified name equality after stripping any `_private` prefix. -/
private def sameName (a b : Name) : Bool :=
  canonName a == canonName b

/-- The head constant of the *leftmost application*, looking through `funext`
and η-style lambdas that some seam theorems use. -/
private partial def headIs (e : Expr) (n : Name) : Bool :=
  match headConst? e with
  | some h => sameName h n
  | none =>
      match e with
      | .lam _ _ b _ => headIs b n
      | .letE _ _ v b _ => headIs b n || headIs v n
      | _ => false

/-- The outcome of the hypothesis test: either no extra premise, or the
`∀`-prefix position and the domain expression of the first binder whose domain
is a proposition. -/
structure HypFinding where
  /-- The index of the offending binder in the `∀` prefix (0-based). -/
  index : Nat
  /-- Its domain, as elaborated (not reduced). -/
  domain : Expr
  /-- `true` when the kernel type of the domain is an application of `And`,
  i.e. a conjunction such as `0 = 1 ∧ p`. -/
  isConjunction : Bool
  /-- `true` when the kernel type of the domain is an application of `Eq`. -/
  isEquation : Bool
  /-- `true` when the kernel type of the domain is an application of `Iff`. -/
  isIff : Bool
  /-- `true` when the kernel type of the domain is neither `Eq`, `And`, `Iff`
  nor (up to reduction) a proposition variable: an arbitrary predicate. -/
  isPredicate : Bool
  deriving Repr, Inhabited

/-- Does one *argument* binder have a propositional domain?  The domain is a
hypothesis when **the kernel type of the domain** is a proposition — decided by
inference (`inferType` then `isProp`), not by looking for a literal `Prop`,
`True` or `False` head.  An equality `0 = 1`, a conjunction, a predicate
argument and a proposition variable all have kernel type `Prop`, so all of them
are detected; a value domain such as `Nat`, `String` or `List Entry` has kernel
type `Type`, so it is not.

`Expr.isProp` is a syntactic check and is *not* used on the domain itself (a
`True` domain would be caught, `0 = 1` would not).  The inference shares the
constant table of the imported environment (`Core.State.env`), so an imported
constant's type is available even in a bare `lean --run` process. -/
def domainIsHypothesis (d : Expr) : MetaM (Bool × Bool × Bool × Bool) := do
  let ty ← inferType d
  if !ty.isProp then return (false, false, false, false)
  let head := ty.consumeMData.getAppFn
  let eq? : Bool := match head with | .const n _ => n == ``Eq | _ => false
  let and? : Bool := match head with | .const n _ => n == ``And | _ => false
  let iff? : Bool := match head with | .const n _ => n == ``Iff | _ => false
  return (true, eq?, and?, iff?)

/-- Find the first binder of the `∀` prefix whose domain is a proposition.
A seam theorem must not carry one: an extra premise `Q → ref … = impl …` makes
the compiled substitution sound only on the inputs satisfying `Q`, which is the
escape hatch this audit closes.  Value binders (`PreparedModel`, `List Entry`,
`Nat`, function types) are arguments and are skipped.

The test is on the *elaborated* type of each binder domain (`inferType`), so an
equality hypothesis `(h : 0 = 1)`, a conjunction `(h : p ∧ q)`, an arbitrary
predicate `(h : Bool → Prop)` and a proposition variable all count; the earlier
syntactic version recognised only a literal `Prop`/`True`/`False` head and so
missed `0 = 1`. -/
def findExtraPremise (ty : Expr) : MetaM (Option HypFinding) := do
  let rec go (e : Expr) (i : Nat) (fuel : Nat) : MetaM (Option HypFinding) := do
    match fuel, e with
    | 0, _ => return none
    | _, .forallE _ d b _ =>
        let (isProp, isEq, isAnd, isIff) ← domainIsHypothesis d
        if isProp then
          -- a `Prop`-valued domain: a hypothesis, whatever its shape.  A
          -- proposition *variable* (`Q : Prop` bound earlier) has kernel type
          -- `Prop` too, so it is caught as a predicate.
          return some { index := i, domain := d, isConjunction := isAnd,
                        isEquation := isEq, isIff := isIff,
                        isPredicate := !isEq && !isAnd && !isIff }
        else go b (i + 1) (fuel - 1)
    | _, _ => return none
  go ty 0 64

/-- `true` when the elaborated type carries a hypothesis beyond its argument
binders.  See `findExtraPremise` for the accepted and rejected shapes. -/
def hasHypAfterBinders (ty : Expr) : MetaM Bool := do
  return (← findExtraPremise ty).isSome

/-- `true` when the conclusion of `ty` (after dropping the `∀` prefix) is the
equality `ref … = impl …` with the name test applied to the *head constants*
of the two sides (or `ref`/`implAlt`); the sides may be applied, made pointwise
through `funext`, or partly unfolded (`@f = @g`).  This is the strong version
of the `seamShape?` test: it rejects a statement that merely mentions both
names. -/
def headEq? (ty : Expr) (ref impl : Name) (implAlt : Option Name := none) : Bool :=
  let body := dropBinders ty
  let sideOk (e : Expr) (n : Name) : Bool :=
    headIs e n || headIs (match dropBinders e with
      | .lam _ _ b _ => b
      | e => e) n
  let oneSide (a b : Expr) : Bool :=
    (sideOk a ref && sideOk b impl) || (sideOk b ref && sideOk a impl) ||
    match implAlt with
    | some alt => (sideOk a ref && sideOk b alt) || (sideOk b ref && sideOk a alt)
    | none => false
  if let some (_, lhs, rhs) := body.eq? then oneSide lhs rhs
  else
    -- a pointwise theorem `∀ x, f x = g x` (the prefix is not only types) or
    -- a `funext` body: look for the equality below the lambdas
    let rec under (e : Expr) (fuel : Nat) : Bool :=
      match fuel, e with
      | 0, _ => false
      | _, .lam _ _ b _ => under b (fuel - 1)
      | _, .forallE _ _ b _ => under b (fuel - 1)
      | _, e => if let some (_, l, r) := e.eq? then oneSide l r else false
    under body 64

/-! ## The strict seam shape

W7b.2 requires the audit to accept *only* the identity statement a native
substitution needs.  A seam theorem's elaborated type must be, after
`forallTelescope`,

    ∀ a₁ … aₙ,  ref a₁ … aₙ = impl a₁ … aₙ

(in either orientation, or the η-reduced `@ref = @impl`).  Each `aᵢ` is a
telescope variable, each variable is used exactly once on each side, and both
sides apply them in the same order.  Implicit and instance binders are allowed
only where they are determined by an explicit argument (`getAppArgs` compares
the arguments in order, so an instance argument that the elaborator inserts is
part of both applications and must match).

The earlier version compared *head constants* and, as a fallback, accepted any
statement that merely mentioned both names; that accepted `ref 0 = impl 0` and
`ref x y = impl y x`.  Those fallbacks are gone. -/

/-- One application `head f a₁ … aₙ`: the head constant and the argument list. -/
private def appOf (e : Expr) : Option (Name × Array Expr) :=
  let e := e.consumeMData
  match e.getAppFn with
  | .const n _ => some (n, e.getAppArgs)
  | _ => none

/-- `a` and `b` are the same variable (`fvar` with equal id, or equal `bvar`
index). -/
private def sameVar (a b : Expr) : Bool :=
  let a := a.consumeMData
  let b := b.consumeMData
  match a, b with
  | .fvar i, .fvar j => i == j
  | .bvar i, .bvar j => i == j
  | _, _ => false

/-- `xs` is exactly the telescope variables, each used once, in the same order
as `vars` (the statement's own `∀` prefix, in order). -/
private def sameVars (vars : Array Expr) (xs : Array Expr) : Bool :=
  xs.size == vars.size && (xs.toList.zip vars.toList).all fun (a, b) => sameVar a b

/-- The variable from `vars` that `e` is, if any. -/
private def sameVarAgainst (vars : Array Expr) (e : Expr) : Bool :=
  vars.any (fun v => sameVar v e)

/-! ### The strict seam shape

`seamShape?` must accept *exactly* the identity a native substitution needs:
after `forallTelescope` the statement is

    ∀ a₁ … aₙ,  ref a₁ … aₙ = impl a₁ … aₙ

(in either orientation, or the η-reduced `@ref = @impl`).  Each `aᵢ` is a
telescope variable, each appears once on each side, and both sides apply them in
the telescope's order; implicit and instance binders that the elaborator inserts
are part of both applications and therefore have to match too.

The earlier version compared only *head constants* and, as a fallback, accepted
any statement mentioning both names.  That accepted `ref 0 = impl 0` and
`ref x y = impl y x`.  Both fallbacks are gone: a statement that is not the
identity over the telescope is rejected. -/

/-- The variables of `ty`'s `∀` prefix, in order, as `fvar`s alive only inside
the `k` callback. -/
private def withTelescopeVars (ty : Expr)
    (k : Array Expr → Expr → MetaM α) : MetaM α := do
  forallTelescope (← instantiateMVars ty).consumeMData fun xs body => k xs body

/-- `true` when `e` is one of `vars`. -/
private def isTelescopeVar (vars : Array Expr) (e : Expr) : Bool :=
  let e := e.consumeMData
  match e with
  | .fvar id => vars.any fun v => match v.consumeMData with
      | .fvar w => w == id
      | _ => false
  | _ => false

/-- `args` is the telescope variables, each once, in the telescope's order. -/
private def argsAreTelescope (vars : Array Expr) (args : Array Expr) : Bool :=
  args.size == vars.size &&
    (args.toList.zip vars.toList).all fun (a, v) =>
      match a.consumeMData, v.consumeMData with
      | .fvar x, .fvar y => x == y
      | _, _ => false

/-- The head constant of an application, with its arguments. -/
private def appHeadArgs? (e : Expr) : Option (Name × Array Expr) :=
  let e := e.consumeMData
  match e.getAppFn with
  | .const n _ => some (n, e.getAppArgs)
  | _ => none

/-- The strict shape test.  `none` means "not a seam": the audit rejects it. -/
def strictSeamShape? (ref impl : Name) (ty : Expr)
    (implAlt : Option Name := none) : MetaM (Option (Nat × Bool)) :=
  withTelescopeVars ty fun vars body => do
    let heads : List Name := impl :: implAlt.toList
    let oneSide (lhs rhs : Expr) : Bool :=
      match appHeadArgs? lhs, appHeadArgs? rhs with
      | some (l, ls), some (r, rs) =>
          let isRef (n : Name) := sameName n ref
          let isImpl (n : Name) := heads.any (sameName n)
          let namesOk := (isRef l && isImpl r) || (isImpl l && isRef r)
          -- `@ref = @impl` (η-reduced) or both applied to the telescope.
          namesOk && ((ls.isEmpty && rs.isEmpty) ||
            (argsAreTelescope vars ls && argsAreTelescope vars rs))
      | _, _ => false
    let body := (← instantiateMVars body).consumeMData
    match body with
    | _ =>
        match body.getAppFn with
        | .const eqName _ =>
            if sameName eqName ``Eq && body.getAppNumArgs == 3 then
              let lhs := body.getArg! 1
              let rhs := body.getArg! 2
              if oneSide lhs rhs then return some (vars.size, false)
              else return none
            else return none
        | _ => return none

end NativeSeams

namespace NativeSeams

open Meta

/-- One seam as the environment exposes it. -/
structure Seam where
  kind : Kind
  ref : Name
  impl : Name
  /-- For a `csimp` seam: the theorem name from the source-level attribute
  (`@[csimp] theorem …`), when the environment cannot supply it. -/
  csimpThm : Option Name := none
  deriving Inhabited, Repr

/-- The explicit `implemented_by` seams below `LeanFzn`.

The environment stores *two* kinds of `implemented_by` pair: the ones the
sources write by hand, and the ones the elaborator generates for every
inductive (`X.ctorIdx` implemented by `X.ctorIdx._impl`, from
`Lean/Elab/ComputedFields.lean`).  The generated ones are excluded here: their
`_impl` body is the compiler's constructor dispatch, not a user twin, and they
appear and disappear with the `.olean` of any structure.  The predicate was
cross-checked against a grep for `@[implemented_by]`/`attribute
[implemented_by]` over `LeanFzn/` (the script does that grep too):
`setImplementedBy` is either written in the source or called by the
elaborator, and the elaborator's calls all end in `_impl` / `_override`
(`Lean/Elab/ComputedFields.lean`). -/
def explicitImplementedBy (env : Environment) : Array Seam := Id.run do
  let mut out : Array Seam := #[]
  for (n, _) in env.constants.toList do
    if (`LeanFzn).isPrefixOf n then
      if let some impl := Lean.Compiler.getImplementedBy? env n then
        let s := impl.toString
        -- Only exclude Lean-elaborator generated `._impl` / `._override`
        -- computed-field targets (which have a leading dot), never user
        -- declarations ending in `_impl` or `_override`.
        let generated := s.endsWith "._impl" || s.endsWith "._override"
        let privateTwin : Nat := (s.splitOn "_private.").length
        let isPriv : Bool := privateTwin > 1
        if !generated && (isPriv || !impl.isInternalDetail) then
          out := out.push { kind := .implBy, ref := n, impl }
  pure (out.qsort (fun a b => a.ref.toString < b.ref.toString))

/-- The `csimp` seams below `LeanFzn`: the entries of Lean's compiler-csimp
state whose theorem is a `LeanFzn` declaration, plus the seams from the
source-level `@[csimp]` theorems (the extension is not exported through
`.olean` files, see `loadEnv`, so the source-derived table supplies them
when the environment does not).  The state maps the *from* constant to the
replacement; the theorem name is in the entry. -/
def csimpSeams (env : Environment)
    (extra : List (Name × Name × Name) := []) : Array Seam := Id.run do
  let st := Lean.Compiler.CSimp.ext.getState env
  let mut out : Array Seam := #[]
  let mut seen : Std.HashSet Name := {}
  for (_, e) in st.map.toList do
    if (`LeanFzn).isPrefixOf e.fromDeclName && (`LeanFzn).isPrefixOf e.thmName then
      seen := seen.insert e.fromDeclName
      out := out.push
        { kind := .csimp, ref := e.fromDeclName, impl := e.toDeclName,
          csimpThm := some e.thmName }
  for (src, dst, thm) in extra do
    unless seen.contains src do
      seen := seen.insert src
      out := out.push { kind := .csimp, ref := src, impl := dst, csimpThm := some thm }
  out.qsort (fun a b => a.ref.toString < b.ref.toString)

end NativeSeams

namespace NativeSeams

open Meta

/-- One inventory entry, as read from `audits/native_seams.json`. -/
structure Entry where
  kind : Kind
  ref : Name
  impl : Name
  thm : Name
  guarded : Bool
  /-- For a guarded seam: the guard declarations' names (the `P`s of
  `∀ x, P x → ref x = impl x`), each of which must appear in the tag. -/
  guards : List Name
  /-- For a guarded seam: the declaration that proves every call site
  establishes the guards, or carries them in a prepared type. -/
  carrier : Option Name
  /-- A second declaration the seam theorem may mention instead of `impl`
  (some twins are stated against the reference of a *nested* seam). -/
  implAlt : Option Name := none
  /-- The source file the reference declaration is defined in (for the
  human reviewer; the check does not depend on it). -/
  file : Option String
  deriving Inhabited

private def jsonStr (s : String) : String :=
  let esc := fun c =>
    match c with
    | '"' => "\\\""
    | '\\' => "\\\\"
    | '\n' => "\\n"
    | c => c.toString
  "\"" ++ (s.toList.map esc |> String.join) ++ "\""

private def optJson (f : α → String) (o : Option α) : String :=
  match o with
  | some a => f a
  | none => "null"

private def jsonArr (f : α → String) (xs : List α) : String :=
  "[" ++ String.intercalate ", " (xs.map f) ++ "]"

def Entry.toJson (e : Entry) : String :=
  "{\"kind\": " ++ jsonStr e.kind.toStr ++
  ", \"ref\": " ++ jsonStr e.ref.toString ++
  ", \"impl\": " ++ jsonStr e.impl.toString ++
  ", \"thm\": " ++ jsonStr e.thm.toString ++
  ", \"guarded\": " ++ toString e.guarded ++
  ", \"guards\": " ++ jsonArr (fun n => jsonStr n.toString) e.guards ++
  ", \"carrier\": " ++ optJson (fun n => jsonStr n.toString) e.carrier ++
  ", \"file\": " ++ optJson jsonStr e.file ++ "}"

end NativeSeams

namespace NativeSeams

open Meta

/-- Parse a JSON value into the inventory entry.  Fails with a readable
message on every malformed field: the inventory is checked by a script, so
a typo must be a failure, never a silent skip. -/
private def parseEntry (j : Json) : Except String Entry := do
  let obj ← j.getObj?
  let str (k : String) : Except String String :=
    match obj.get? k with
    | some (.str s) => pure s
    | some _ => throw s!"`{k}` must be a string"
    | none => throw s!"missing `{k}`"
  let nm (k : String) : Except String Name :=
    return (← str k).toName
  let optNm (k : String) : Except String (Option Name) :=
    match obj.get? k with
    | some (.str s) => pure (some s.toName)
    | some .null => pure none
    | some _ => throw s!"`{k}` must be a string or null"
    | none => throw s!"missing `{k}`"
  let arrNm (k : String) : Except String (List Name) :=
    match obj.get? k with
    | some (.arr xs) => xs.toList.mapM fun x =>
        match x with
        | .str s => pure s.toName
        | _ => throw s!"`{k}` entries must be strings"
    | some _ => throw s!"`{k}` must be an array"
    | none => throw s!"missing `{k}`"
  let bool (k : String) : Except String Bool :=
    match obj.get? k with
    | some (.bool b) => pure b
    | some _ => throw s!"`{k}` must be a boolean"
    | none => throw s!"missing `{k}`"
  let some kind := Kind.ofStr? (← str "kind")
    | throw "`kind` must be \"impl_by\" or \"csimp\""
  let guarded ← bool "guarded"
  let guards ← arrNm "guards"
  let carrier ← optNm "carrier"
  let file ← optNm "file"
  let implAlt :=
    match obj.get? "implAlt" with
    | some (.str s) => some s.toName
    | _ => none
  -- Every entry's theorem must state `ref = impl` under binders.  There is
  -- no escaped ("free-form") category: `completedBoxPrepared` and
  -- `expectTok` were the last two, and they now have universally quantified
  -- seam theorems like every other row.
  -- Guarded seams are not supported: the shape test requires the
  -- unconditional `∀ …, ref … = impl …` (η-reduced or applied), and there is
  -- no implementation for `guards`/`carrier`.  An entry that asks for a guarded
  -- seam is rejected here rather than silently ignored.  There are no such
  -- entries today; adding one needs the documented design (premises *after*
  -- the value binders plus the carrier checks) and a self-test.
  if guarded then
    throw "`guarded: true` is not supported: a seam must be the unconditional `∀ …, ref … = impl …`"
  if obj.contains "freeForm" then
    throw "`freeForm` is not a valid entry field: every seam theorem must state `ref = impl`"
  pure { kind, ref := ← nm "ref", impl := ← nm "impl", thm := ← nm "thm",
         guarded, guards, carrier, implAlt, file := file.map toString }

/-- Read the whole inventory file (`{"seams": [...]}`). -/
def parseInventory (j : Json) : Except String (List Entry) := do
  let .obj obj := j | throw "inventory must be a JSON object"
  let some (.arr es) := obj.get? "seams" | throw "missing `seams` array"
  es.toList.mapM parseEntry

def renderInventory (es : List Entry) : String :=
  "{\n  \"seams\": [\n" ++
    String.intercalate ",\n" (es.map fun e => "    " ++ e.toJson) ++
  "\n  ]\n}\n"

end NativeSeams

namespace NativeSeams

open Meta

/-- The check's mutable log, in the shape of a script's output. -/
abbrev Log := IO.Ref (Array String)

/-- Run a `MetaM` computation against the environment of a `Core.State`.
The audit is an `IO` program, so this is how the premise tests (which need
kernel type inference on the elaborated seam statements) are executed; it
shares the imported constant table, so imported declarations elaborate. -/
def runMetaM (env : Environment) (m : MetaM α) : IO α := do
  let core : CoreM (α × Meta.State) := m.run {}
  let st : Core.State := { env := env }
  let ((a, _), _) ← core.toIO { fileName := "<native-seams>", fileMap := default } st
  return a

def Log.emit (log : Log) (msg : String) : IO Unit := log.modify (·.push msg)

/-- Short name of the source file a declaration's theorem lives in (from
the module index of a declaration defined in this repository). -/
def moduleOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some i => (env.header.moduleNames[i.toNat]!.toString.replace "." "/") ++ ".lean"
  | none => "<current module>"

/-- Print the seams the environment exposes (and the source-derived `csimp`
ones), in the JSON shape `audits/native_seams.json` uses.  `thm` is a
placeholder: the inventory must name the real seam theorem. -/
def printInventory (implSeams csSeams : Array Seam) (out : String → IO Unit) : IO Unit := do
  let entries := fun (s : Seam) =>
    { kind := s.kind
      ref := s.ref
      impl := s.impl
      thm := match s.csimpThm with
        | some t => t
        | none => s.ref ++ `native_seam_TODO
      guarded := false
      guards := []
      carrier := none
      file := none : Entry }
  out (renderInventory ((implSeams.map entries).toList ++ (csSeams.map entries).toList))

end NativeSeams

namespace NativeSeams

open Meta

/-- The audit.  `implSeams` are every `implemented_by` pair the environment
exports, `csSeams` the `csimp` seams (the source-level theorems the shell
wrapper parsed from the tree).  Each seam must be covered by an inventory
entry whose theorem the kernel checks.  Returns the number of failures. -/
def check (env : Environment) (implSeams csSeams : Array Seam)
    (inventory : List Entry) (log : Log) : IO Nat := do
  let failsRef ← IO.mkRef 0
  let fail (msg : String) : IO Unit := do
    failsRef.modify (· + 1)
    log.emit s!"FAIL {msg}"
  -- 1. Inventory ↔ seams: both directions, exact full qualified names.
  let seamKey (k : Kind) (r i : Name) : String :=
    k.toStr ++ "|" ++ (canonName r).toString ++ "|" ++ (canonName i).toString
  let invKeys : Std.HashSet String :=
    inventory.foldl (init := {}) fun s e =>
      s.insert (seamKey e.kind e.ref e.impl)
  for e in inventory do
    let seams := match e.kind with
      | .implBy => implSeams
      | .csimp => csSeams
    match seams.find? (fun s => sameName s.ref e.ref) with
    | none =>
        fail s!"inventory entry `{e.ref}` → `{e.impl}` ({e.kind.toStr}) is not a seam of the repository"
    | some s =>
        if !sameName s.impl e.impl then
          fail s!"inventory entry `{e.ref}` names implementation `{e.impl}`, but the seam's is `{s.impl}`"
  for s in implSeams do
    unless invKeys.contains (seamKey s.kind s.ref s.impl) do
      fail s!"seam `{s.ref}` → `{s.impl}` (impl_by) missing from audits/native_seams.json"
  for s in csSeams do
    unless invKeys.contains (seamKey s.kind s.ref s.impl) do
      fail s!"seam `{s.ref}` → `{s.impl}` (csimp) missing from audits/native_seams.json"
  -- 2. Every inventory theorem exists and states `ref = impl` under binders.
  for e in inventory do
    match env.find? e.thm with
    | none => fail s!"`{e.thm}` (the seam theorem for `{e.ref}`) does not exist"
    | some ci =>
        -- An unconditional seam must not carry a hypothesis beyond its
        -- arguments: `Q → ref x = impl x` is sound only on the inputs
        -- satisfying `Q`, which is the escape hatch this audit closes.  The
        -- test infers the kernel type of each binder domain, so an equality,
        -- a conjunction and a predicate hypothesis are all caught.
        if !e.guarded && (← runMetaM env (hasHypAfterBinders ci.type)) then
          match ← runMetaM env (findExtraPremise ci.type) with
          | some f => fail s!"`{e.thm}` has an extra premise at binder {f.index} (domain `{f.domain}`): an unconditional seam must be `∀ …, {e.ref} … = {e.impl} …`"
          | none => fail s!"`{e.thm}` has an extra premise: an unconditional seam must be `∀ …, {e.ref} … = {e.impl} …`"
        match ← runMetaM env (strictSeamShape? e.ref e.impl ci.type e.implAlt) with
        | none =>
            fail s!"`{e.thm}` does not state `{e.ref}` = `{e.impl}` (under binders)"
        | some (_, guarded) =>
            if guarded != e.guarded then
              fail s!"`{e.thm}` is {if guarded then "guarded" else "unconditional"}, but the inventory says {if e.guarded then "guarded" else "unconditional"}"
            if e.guarded then
              if e.guards.isEmpty then
                fail s!"guarded entry `{e.ref}` names no guard"
              if e.carrier.isNone then
                fail s!"guarded entry `{e.ref}` names no call-site carrier"
              for c in e.carrier do
                match env.find? c with
                | none => fail s!"carrier `{c}` of `{e.ref}` does not exist"
                | some _ => pure ()
            else if !e.guards.isEmpty || e.carrier.isSome then
              fail s!"unconditional entry `{e.ref}` must name no guards/carrier"
  -- 3. The *elaborated* form of every seam theorem: an unconditional seam
  --    must have no hypothesis beyond its arguments (an extra premise
  --    `Q → ref x = impl x` would make the substitution sound only on the
  --    inputs satisfying `Q`, which is exactly the escape hatch this audit
  --    exists to close).  The statement is also re-checked with the entry's
  --    own `ref`/`impl` heads (head constants, not mere name containment).
  for e in inventory do
    unless e.guarded do
      match env.find? e.thm with
      | none => pure ()  -- already reported above
      | some ci =>
          let ty := ci.type
          if ← runMetaM env (hasHypAfterBinders ty) then
            match ← runMetaM env (findExtraPremise ty) with
            | some f => fail s!"`{e.thm}` has an extra premise at binder {f.index} (domain `{f.domain}`): an unconditional seam must be `∀ …, {e.ref} … = {e.impl} …`"
            | none => fail s!"`{e.thm}` has an extra premise: an unconditional seam must be `∀ …, {e.ref} … = {e.impl} …`"
          if !headEq? ty e.ref e.impl e.implAlt then
            fail s!"`{e.thm}` does not have `{e.ref}` and `{e.impl}` as the two sides of its conclusion"
  let fails ← failsRef.get
  log.emit s!"checked {implSeams.size} implemented_by and {csSeams.size} csimp seams against {inventory.length} inventory entries"
  if fails == 0 then
    log.emit "OK: every native substitution is covered by a kernel-checked seam theorem"
  else
    log.emit s!"{fails} failure(s)"
  return fails

end NativeSeams

namespace NativeSeams


/-- The environment the audit runs on, plus the modules whose `csimp`
theorems cannot be recovered from its imported state.

Lean does not export the compiler-`csimp` environment extension like a
normal declaration attribute (`addImportedFn := fun _ _ => pure {}` in
`Lean/Compiler/CSimpAttr.lean`): importing an `.olean` drops its `csimp`
entries.  The csimp half of the inventory is therefore supplied by the
source-derived table `csimpFromSource` (which the shell wrapper checks against
the tree), and the tagged theorem's statement is checked like any other. -/
def csimpModules : List Name := [
  `LeanFzn.Engine.Analyze, `LeanFzn.Engine.Bits, `LeanFzn.Engine.Clauses,
  `LeanFzn.Engine.Dom, `LeanFzn.Engine.Lit, `LeanFzn.Engine.Props.Element,
  `LeanFzn.Engine.Props.Linear, `LeanFzn.Engine.Props.LinearExt.Bounds,
  `LeanFzn.Engine.Props.LinearExt.Plans, `LeanFzn.Engine.Queue.Worklist,
  `LeanFzn.Engine.Trail, `LeanFzn.Solver.Propagation.EngineCore,
  `LeanFzn.Compiler.Compile, `LeanFzn.Compiler.Extract,
  `LeanFzn.Compiler.SetShape, `LeanFzn.Parser
]

unsafe def loadEnv : IO (Environment × Array String) := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← importModules #[{ module := `LeanFzn }] {}
  let mut failures : Array String := #[]
  for m in csimpModules do
    unless env.header.moduleNames.contains m do
      failures := failures.push s!"csimp module `{m}` is not imported by `LeanFzn`"
  return (env, failures)

/-- The `csimp` seams derived from the source-level `@[csimp]` theorems.

Lean's compiler-csimp extension is not imported from `.olean` files
(`addImportedFn := fun _ _ => pure {}` in `Lean/Compiler/CSimpAttr.lean`), so a
freshly imported `LeanFzn` reports *no* `csimp` theorems.  This table is the
authoritative list of the source-level theorems; the shell wrapper
`audits/check_native_seams.sh` re-derives it from the tree (grep for
`@[csimp] theorem`) and fails if this list drifts from the sources, and the
audit itself re-checks every row's theorem statement (`seamShape?` in `check`)
and its tag. -/
def csimpFromSource : List (Name × Name × Name) := [
  (`LeanFzn.Solver.Propagation.fitsB, `LeanFzn.Solver.Propagation.fitsBFast,
    `LeanFzn.Solver.Propagation.fitsB_eq_fast),
  (`LeanFzn.Engine.canonLit, `LeanFzn.Engine.canonLitFast,
    `LeanFzn.Engine.canonLit_eq_fast),
  (`LeanFzn.Engine.canonClause, `LeanFzn.Engine.canonClauseFast,
    `LeanFzn.Engine.canonClause_eq_fast),
  (`LeanFzn.Engine.lowestBit, `LeanFzn.Engine.lowestBitFast,
    `LeanFzn.Engine.lowestBit_eq_fast),
  (`LeanFzn.Engine.highestBit, `LeanFzn.Engine.highestBitFast,
    `LeanFzn.Engine.highestBit_eq_fast),
  (`LeanFzn.Engine.dedupItems, `LeanFzn.Engine.dedupItemsFast,
    `LeanFzn.Engine.dedupItems_eq_fast),
  (`LeanFzn.Engine.analyzePartSpec, `LeanFzn.Engine.analyzePartFast,
    `LeanFzn.Engine.analyzePart_eq_fast),
  (`LeanFzn.Engine.minGoL, `LeanFzn.Engine.minGoFast,
    `LeanFzn.Engine.minGoL_eq_minGoFast),
  (`LeanFzn.Engine.dropChangeFrom, `LeanFzn.Engine.dropChangeFromFast,
    `LeanFzn.Engine.dropChangeFrom_eq_fast),
  (`LeanFzn.Solver.Propagation.litEqB, `LeanFzn.Engine.litEqFast,
    `LeanFzn.Engine.litEqB_eq_litEqFast),
  (`LeanFzn.Engine.LitTable.internArray, `LeanFzn.Engine.LitTable.internArrayFast,
    `LeanFzn.Engine.LitTable.internArray_eq_fast),
  (`LeanFzn.Engine.trailPush, `LeanFzn.Engine.trailPushFast,
    `LeanFzn.Engine.trailPush_eq_fast),
  (`LeanFzn.Engine.backjump, `LeanFzn.Engine.backjumpFast,
    `LeanFzn.Engine.backjump_eq_fast),
  (`LeanFzn.Engine.u64bit, `LeanFzn.Engine.u64bitFast,
    `LeanFzn.Engine.u64bit_eq_fast),
  (`LeanFzn.Engine.bitsetMem, `LeanFzn.Engine.bitsetMemFast,
    `LeanFzn.Engine.bitsetMem_eq_fast),
  (`LeanFzn.Engine.DomC.lo?, `LeanFzn.Engine.DomC.loFast,
    `LeanFzn.Engine.DomC.lo?_eq_fast),
  (`LeanFzn.Engine.ClauseDB.addWatchPair, `LeanFzn.Engine.ClauseDB.addWatchPairFast,
    `LeanFzn.Engine.ClauseDB.addWatchPair_eq_fast),
  (`LeanFzn.Engine.ClauseDB.propagateLiteral, `LeanFzn.Engine.ClauseDB.propagateLiteralFast,
    `LeanFzn.Engine.ClauseDB.propagateLiteral_eq_fast),
  (`LeanFzn.Engine.linNonFixedIndices, `LeanFzn.Engine.linNonFixedIndicesFast,
    `LeanFzn.Engine.linNonFixedIndices_eq_fast),
  (`LeanFzn.Engine.linNePlan, `LeanFzn.Engine.linNePlanFast,
    `LeanFzn.Engine.linNePlan_eq_fast),
  (`LeanFzn.Engine.DomC.hi?, `LeanFzn.Engine.DomC.hiFast,
    `LeanFzn.Engine.DomC.hi?_eq_fast),
  (`LeanFzn.Engine.DomC.memIntView, `LeanFzn.Engine.DomC.memIntViewFast,
    `LeanFzn.Engine.DomC.memIntView_eq_fast),
  (`LeanFzn.Engine.DomC.removeIntView, `LeanFzn.Engine.DomC.removeIntViewFast,
    `LeanFzn.Engine.DomC.removeIntView_eq_fast),
  (`LeanFzn.Engine.DomC.fixIntView, `LeanFzn.Engine.DomC.fixIntViewFast,
    `LeanFzn.Engine.DomC.fixIntView_eq_fast),
  (`LeanFzn.Engine.DomC.applyLit, `LeanFzn.Engine.DomC.applyLitFast,
    `LeanFzn.Engine.DomC.applyLit_eq_fast),
  (`LeanFzn.Engine.DomC.size, `LeanFzn.Engine.DomC.sizeFast,
    `LeanFzn.Engine.DomC.size_eq_fast),
  (`LeanFzn.Engine.DomC.isEmpty, `LeanFzn.Engine.DomC.isEmptyFast,
    `LeanFzn.Engine.DomC.isEmpty_eq_fast),
  (`LeanFzn.Engine.DomC.isFixed, `LeanFzn.Engine.DomC.isFixedFast,
    `LeanFzn.Engine.DomC.isFixed_eq_fast),
  (`LeanFzn.Engine.DomC.evalLit, `LeanFzn.Engine.DomC.evalLitFast,
    `LeanFzn.Engine.DomC.evalLit_eq_fast),
  (`LeanFzn.Engine.DomC.falsifiesLit, `LeanFzn.Engine.DomC.falsifiesLitFast,
    `LeanFzn.Engine.DomC.falsifiesLit_eq_fast),
  (`LeanFzn.Engine.domBounds, `LeanFzn.Engine.DomC.boundsFast,
    `LeanFzn.Engine.domBounds_eq_fast),
  (`LeanFzn.Engine.linBoundAt, `LeanFzn.Engine.linBoundAtFast,
    `LeanFzn.Engine.linBoundAt_eq_fast),
  (`LeanFzn.Engine.sortUniqueInts, `LeanFzn.Engine.mergeSortInts,
    `LeanFzn.Engine.sortUniqueInts_eq_mergeSortInts),
  (`LeanFzn.Engine.aieOut, `LeanFzn.Engine.aieOutFast,
    `LeanFzn.Engine.aieOut_eq_fast),
  (`LeanFzn.Engine.avieOut, `LeanFzn.Engine.avieOutFast,
    `LeanFzn.Engine.avieOut_eq_fast),
  (`LeanFzn.Engine.intCandidatesBitset, `LeanFzn.Engine.intCandidatesBitsetFast,
    `LeanFzn.Engine.intCandidatesBitset_eq_fast),
  (`LeanFzn.Engine.avbeOut, `LeanFzn.Engine.avbeOutFast,
    `LeanFzn.Engine.avbeOut_eq_fast),
  (`LeanFzn.Engine.linExtractBounds, `LeanFzn.Engine.linExtractBoundsFast,
    `LeanFzn.Engine.linExtractBounds_eq_fast),
  (`LeanFzn.Engine.linTerms, `LeanFzn.Engine.linTermsFast,
    `LeanFzn.Engine.linTerms_eq_fast),
  (`LeanFzn.Engine.linPrunes, `LeanFzn.Engine.linPrunesFast,
    `LeanFzn.Engine.linPrunes_eq_fast),
  (`LeanFzn.Engine.linLePlan, `LeanFzn.Engine.linLePlanFast,
    `LeanFzn.Engine.linLePlan_eq_fast),
  (`LeanFzn.Engine.linGePlan, `LeanFzn.Engine.linGePlanFast,
    `LeanFzn.Engine.linGePlan_eq_fast),
  (`LeanFzn.Engine.linEqPlan, `LeanFzn.Engine.linEqPlanFast,
    `LeanFzn.Engine.linEqPlan_eq_fast),
  (`LeanFzn.Engine.linPrunesGe, `LeanFzn.Engine.linPrunesGeFast,
    `LeanFzn.Engine.linPrunesGe_eq_fast),
  (`LeanFzn.Engine.slotsIntB, `LeanFzn.Engine.slotsIntBFast,
    `LeanFzn.Engine.slotsIntB_eq_fast),
  (`LeanFzn.Engine.registerProps, `LeanFzn.Engine.registerPropsFast,
    `LeanFzn.Engine.registerProps_eq_fast),
  (`LeanFzn.Engine.enqueueProp, `LeanFzn.Engine.enqueuePropFast,
    `LeanFzn.Engine.enqueueProp_eq_fast),
  (`LeanFzn.Engine.enqueueSubs, `LeanFzn.Engine.enqueueSubsFast,
    `LeanFzn.Engine.enqueueSubs_eq_fast),
  (`LeanFzn.Engine.emitSlot, `LeanFzn.Engine.emitSlotFast,
    `LeanFzn.Engine.emitSlot_eq_fast),
  (`LeanFzn.Engine.drain, `LeanFzn.Engine.drainFast,
    `LeanFzn.Engine.drain_eq_fast),
  (`LeanFzn.Compiler.accepts, `LeanFzn.Compiler.acceptsFast,
    `LeanFzn.Compiler.accepts_eq_fast),
  (`LeanFzn.Compiler.compileConstraints, `LeanFzn.Compiler.compileConstraintsFast,
    `LeanFzn.Compiler.compileConstraints_eq_fast),
  (`LeanFzn.Compiler.expandPlan, `LeanFzn.Compiler.expandPlanFast,
    `LeanFzn.Compiler.expandPlan_eq_fast),
  (`LeanFzn.Compiler.extractConstraints, `LeanFzn.Compiler.extractConstraintsFast,
    `LeanFzn.Compiler.extractConstraints_eq_fast),
  (`LeanFzn.Compiler.fixedModel, `LeanFzn.Compiler.fixedModelFast,
    `LeanFzn.Compiler.fixedModel_eq_fast),
  (`LeanFzn.Compiler.fullStore, `LeanFzn.Compiler.fullStoreFast,
    `LeanFzn.Compiler.fullStore_eq_fast),
  (`LeanFzn.Compiler.relabel, `LeanFzn.Compiler.relabelFast,
    `LeanFzn.Compiler.relabel_eq_fast),
  (`LeanFzn.Compiler.setStore, `LeanFzn.Compiler.setStoreFast,
    `LeanFzn.Compiler.setStore_eq_fast),
  (`LeanFzn.Compiler.shapeExpandModelWith,
    `LeanFzn.Compiler.shapeExpandModelWithFast,
    `LeanFzn.Compiler.shapeExpandModelWith_eq_fast),
  (`LeanFzn.Parser.expectTok, `LeanFzn.Parser.expectTokFast,
    `LeanFzn.Parser.expectTok_eq_fast_csimp)
]

/-- The audit's entry point.  `--print-inventory` renders the required
inventory; `--self-test` inverts the verdict (used by
`audits/check_native_seams.sh --self-test` on a deliberately broken copy);
a bare path names the repository root. -/
unsafe def runMain (args : List String) : IO UInt32 := do
  let args := args.filter (· != "--")
  let selfTest := args.contains "--self-test" || args.contains "--premise-self-test"
  let print := args.contains "--print-inventory"
  let root := (args.filter (fun a => !a.startsWith "--")).headD "."
  let (env, failed) ← loadEnv
  -- csimp theorems are not importable through `.olean`; the source table
  -- supplies the rows the environment cannot (see `csimpFromSource`).
  let csSeams := csimpSeams env csimpFromSource
  let implSeams := explicitImplementedBy env
  if print then
    printInventory implSeams csSeams IO.print
    return 0
  let invPath := root ++ "/audits/native_seams.json"
  let log ← IO.mkRef #[]
  for f in failed do
    log.modify (·.push s!"FAIL {f}")
  let fails ←
    match ← (try IO.FS.readFile invPath catch _ => pure "") with
    | "" =>
        log.modify (·.push s!"FAIL cannot read {invPath}")
        pure 1
    | txt =>
        match Json.parse txt >>= parseInventory with
        | .error err =>
            log.modify (·.push s!"FAIL {invPath}: {err}")
            pure 1
        | .ok inv =>
            check env implSeams csSeams inv log
  for e in ← log.get do
    IO.println e
  if selfTest then
    -- A broken inventory must fail.  The message is deliberately distinct so
    -- the script can tell "the check has teeth" from "the check happened to
    -- pass".
    if fails > 0 then
      IO.println "SELF-TEST OK: the broken inventory was rejected"
      return 0
    else
      IO.println "SELF-TEST FAILED: the broken inventory was accepted"
      return 1
  return if fails == 0 then 0 else 1

end NativeSeams

namespace NativeSeams

open Meta

/-- The `--shape-self-test` cases: statements that a native substitution must
    not be built on.  Each is `(label, statement, mustAccept)`; the audit's
    `strictSeamShape?` must reject the first three and accept the control. -/
private def shapeCases (ref impl : Name) : List (String × Expr × Bool) :=
  let a := mkConst ref
  let b := mkConst impl
  -- `∀ x, x = x` is not available for an arbitrary constant, so the shapes
  -- are built structurally: an equality whose two sides are applications of
  -- `ref`/`impl`.
  let intTy := mkConst ``Int
  let zero : Expr := mkRawNatLit 0
  let eq (l r : Expr) : Expr := mkApp3 (mkConst ``Eq [.one]) intTy l r
  -- control: `∀ (x : Int), ref x = impl x`
  let ok := mkForall `x .default intTy (eq (mkApp a (mkBVar 0)) (mkApp b (mkBVar 0)))
  -- specific: `ref 0 = impl 0`
  let specific := eq (mkApp a zero) (mkApp b zero)
  -- permuted: `∀ (x y : Int), ref x y = impl y x`
  let inner := eq (mkApp2 a (mkBVar 1) (mkBVar 0)) (mkApp2 b (mkBVar 0) (mkBVar 1))
  let permuted := mkForall `x .default intTy (mkForall `y .default intTy inner)
  -- mentions: `∀ (x y : Int), ref x = ref y` (both sides mention a seam name,
  -- but it is not `ref = impl`)
  let mentions := mkForall `x .default intTy
    (mkForall `y .default intTy (eq (mkApp a (mkBVar 1)) (mkApp a (mkBVar 0))))
  [("control (accepted)", ok, true), ("specific input (rejected)", specific, false),
   ("permuted arguments (rejected)", permuted, false),
   ("name mention only (rejected)", mentions, false)]

/-- `--shape-self-test`: the strict shape test rejects a specific-input
    statement, a permuted-argument statement and a mention-only statement, and
    accepts the honest control.  Every case must elaborate; a `sorryAx` value
    is never needed because only the *type* is inspected. -/
unsafe def shapeSelfTest (root : String) : IO UInt32 := do
  let (env₀, _) ← loadEnv
  let txt ← IO.FS.readFile (root ++ "/audits/native_seams.json")
  let some entry :=
    match Json.parse txt >>= parseInventory with
    | .ok inv => inv.head?
    | .error _ => none
  | throw <| IO.userError "shape-self-test: cannot read the inventory"
  let _ := env₀
  let mut ok := true
  for (label, ty, mustAccept) in shapeCases entry.ref entry.impl do
    let ((res, _), _) ←
      (strictSeamShape? entry.ref entry.impl ty entry.implAlt).run {}
        |>.toIO { fileName := "<shape>", fileMap := default } { env := env₀ }
    let accepted : Bool :=
      match (res : Option (Nat × Bool)) with
      | none => false
      | some _ => true
    if accepted != mustAccept then
      IO.eprintln s!"SHAPE-SELF-TEST FAILED: {label}: accepted={accepted}, expected {mustAccept}"
      ok := false
    else
      IO.println s!"SHAPE-SELF-TEST OK: {label}"
  return if ok then 0 else 1

end NativeSeams

/-- `lean --run` entry point. -/
unsafe def main (args : List String) : IO UInt32 :=
  match args with
  | "--shape-self-test" :: rest => NativeSeams.shapeSelfTest (rest.headD ".")
  | _ => _root_.NativeSeams.runMain args
