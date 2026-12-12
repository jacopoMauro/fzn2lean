/-
# Model-level upstream correspondence and `ConstraintLinks`

Purpose: Connect the checker's model-level semantics (`ParamHonest`,
  `VarsRespect`, `SatisfiesDyn`, `Satisfies`, `IsSolution`) to the AST-only
  reference semantics in `LeanFzn.Specification.Upstream.Model`, and discharge
  `ConstraintLinks` for every well-formed model in the `upstreamNames` fragment.
Dependencies: `LeanFzn.Semantics.Globals`, `LeanFzn.Specification.Upstream.Model`,
  and the `UpstreamLink` family equivalences (`Pair`, `Arith`, `Boolean`,
  `Collections`). Obeys the `UpstreamLink` boundary rule (no `Checker`,
  `Compiler`, `Engine`, `Parser`, `Integration`, `Cli`, `Solver`, or `Legacy`).
DAG: Pair + Arith + Boolean + Collections -> this module -> Integration.Public.Upstream.
-/
import LeanFzn.Semantics.Globals
import LeanFzn.Specification.Upstream.Model
import LeanFzn.Specification.UpstreamLink.Pair
import LeanFzn.Specification.UpstreamLink.Arith
import LeanFzn.Specification.UpstreamLink.Boolean
import LeanFzn.Specification.UpstreamLink.Collections

namespace LeanFzn.Specification.UpstreamLink

open LeanFzn LeanFzn.Semantics LeanFzn.Semantics.Globals
open LeanFzn.Specification.Upstream

/-! ## Store bijection -/

/-- Lift a checker `Store` to an `UpstreamStore` via `toVal`. -/
def toUpstreamStore (store : Store) : UpstreamStore :=
  fun x => (store x).map toVal

/-- Lower an `UpstreamStore` back to a checker `Store` via `fromVal`. -/
def fromUpstreamStore (ustore : UpstreamStore) : Store :=
  fun x => (ustore x).map fromVal

/-- Lifting after lowering recovers the original `UpstreamStore`. -/
theorem toUpstreamStore_fromUpstreamStore (ustore : UpstreamStore) :
    toUpstreamStore (fromUpstreamStore ustore) = ustore := by
  funext x
  simp only [toUpstreamStore, fromUpstreamStore]
  cases hx : ustore x with
  | none => rfl
  | some v => simp [toVal_fromVal]

/-- Lowering after lifting recovers the original checker `Store`. -/
theorem fromUpstreamStore_toUpstreamStore (store : Store) :
    fromUpstreamStore (toUpstreamStore store) = store := by
  funext x
  simp only [fromUpstreamStore, toUpstreamStore]
  cases hx : store x with
  | none => rfl
  | some v => simp [fromVal_toVal]

/-! ## Evaluation correspondence -/

/-- Converting a denoted `BasicLiteral` gives the upstream literal value. -/
theorem toVal_basicLiteral_denote (l : BasicLiteral) :
    toVal l.denote = valOfBasicLit l := by
  cases l with
  | bool _ => rfl
  | int _ => rfl
  | set s => cases s <;> rfl

/-- Evaluating a `BasicExpr` in the lifted store maps the checker value by `toVal`. -/
theorem evalBasic_toUpstreamStore (store : Store) (b : BasicExpr) :
    evalBasic (toUpstreamStore store) b = (b.eval store).map toVal := by
  cases b with
  | lit l => simp [evalBasic, BasicExpr.eval, toVal_basicLiteral_denote]
  | ident x => rfl

/-- Evaluating a list of `BasicExpr`s in the lifted store maps the value list by `toVals`. -/
theorem mapM_evalBasic_toUpstreamStore (store : Store) (es : List BasicExpr) :
    es.mapM (evalBasic (toUpstreamStore store)) =
      (es.mapM (BasicExpr.eval store)).map toVals := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind,
        evalBasic_toUpstreamStore, ih]
      cases he : e.eval store with
      | none => simp
      | some v =>
          cases hes : es.mapM (BasicExpr.eval store) with
          | none => simp
          | some vs => rfl

/-- Evaluating an `Expr` in the lifted store maps the checker value by `toVal`. -/
theorem evalExpr_toUpstreamStore (store : Store) (e : Expr) :
    evalExpr (toUpstreamStore store) e = (e.eval store).map toVal := by
  cases e with
  | basic b => exact evalBasic_toUpstreamStore store b
  | array es =>
      simp only [evalExpr, Expr.eval, mapM_evalBasic_toUpstreamStore]
      cases hes : es.mapM (BasicExpr.eval store) with
      | none => simp
      | some vs => rfl

/-- Evaluating a list of `Expr`s in the lifted store maps the value list by `toVals`. -/
theorem mapM_evalExpr_toUpstreamStore (store : Store) (es : List Expr) :
    es.mapM (evalExpr (toUpstreamStore store)) =
      (es.mapM (Expr.eval store)).map toVals := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind,
        evalExpr_toUpstreamStore, ih]
      cases he : e.eval store with
      | none => simp
      | some v =>
          cases hes : es.mapM (Expr.eval store) with
          | none => simp
          | some vs => rfl

/-! ## Domains, parameters, initializers, and objectives -/

/-- `UpstreamDomain` agrees with `BasicVarType.contains` modulo `toVal`. -/
theorem upstreamDomain_toVal_iff (ty : BasicVarType) (v : Value) :
    UpstreamDomain ty (toVal v) ↔ ty.contains v := by
  cases ty with
  | par t =>
      cases t <;> cases v <;> simp [UpstreamDomain, BasicVarType.contains, toVal]
  | intRange lo hi =>
      cases v <;> simp [UpstreamDomain, BasicVarType.contains, toVal]
  | intSet xs =>
      cases v <;> simp [UpstreamDomain, BasicVarType.contains, toVal]
  | setOfIntRange lo hi =>
      cases v with
      | setOfInt s =>
          simp only [UpstreamDomain, BasicVarType.contains, toVal]
          constructor
          · intro h x hx
            exact h x ((contains_deploy s x).mp hx)
          · intro h x hx
            exact h x ((contains_deploy s x).mpr hx)
      | bool _ | int _ | array _ =>
          simp [UpstreamDomain, BasicVarType.contains, toVal]
  | setOfIntSet allowed =>
      cases v with
      | setOfInt s =>
          simp only [UpstreamDomain, BasicVarType.contains, toVal]
          constructor
          · intro h x hx
            exact h x ((contains_deploy s x).mp hx)
          · intro h x hx
            exact h x ((contains_deploy s x).mpr hx)
      | bool _ | int _ | array _ =>
          simp [UpstreamDomain, BasicVarType.contains, toVal]

private theorem toVals_map_denote (vs : List BasicLiteral) :
    toVals (vs.map (·.denote)) = vs.map valOfBasicLit := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      simp [List.map_cons, toVals, toVal_basicLiteral_denote, ih]

/-- Converting a parameter declaration's value gives `UpstreamParVal`. -/
theorem toVal_parDeclItem_value (d : ParDeclItem) :
    toVal d.value = UpstreamParVal d := by
  cases d with
  | basic _ _ v => exact toVal_basicLiteral_denote v
  | array _ _ _ vs =>
      simp [ParDeclItem.value, UpstreamParVal, toVal, toVals_map_denote]

private theorem upstreamParName_eq (d : ParDeclItem) : UpstreamParName d = d.name := by
  cases d <;> rfl

/-- `UpstreamParamHonest` on the lifted store holds iff `ParamHonest` holds. -/
theorem upstreamParamHonest_iff (m : Model) (store : Store) :
    UpstreamParamHonest m (toUpstreamStore store) ↔ ParamHonest m store := by
  unfold UpstreamParamHonest ParamHonest
  constructor
  · intro h d hd
    have h' := h d hd
    rw [upstreamParName_eq, toUpstreamStore] at h'
    cases hst : store d.name with
    | none => simp [hst] at h'
    | some v =>
        simp only [hst, Option.map_some, Option.some.injEq] at h'
        rw [← toVal_parDeclItem_value] at h'
        rw [toVal_inj h']
  · intro h d hd
    have h' := h d hd
    rw [upstreamParName_eq, toUpstreamStore, h']
    simp [toVal_parDeclItem_value]

/-- `UpstreamVarsRespect` on the lifted store holds iff `VarsRespect` holds. -/
theorem upstreamVarsRespect_iff (m : Model) (store : Store) :
    UpstreamVarsRespect m (toUpstreamStore store) ↔ VarsRespect m store := by
  unfold UpstreamVarsRespect VarsRespect
  constructor
  · intro h d hd
    have h' := h d hd
    cases d with
    | basic ty n _ _ =>
        obtain ⟨u, hu, hdom⟩ := h'
        simp only [toUpstreamStore] at hu
        cases hst : store n with
        | none => simp [hst] at hu
        | some v =>
            simp only [hst, Option.map_some, Option.some.injEq] at hu
            subst hu
            exact ⟨v, hst, (upstreamDomain_toVal_iff ty v).mp hdom⟩
    | array ty n _ _ =>
        obtain ⟨xs, hxs, hlen, hdom⟩ := h'
        simp only [toUpstreamStore] at hxs
        cases hst : store n with
        | none => simp [hst] at hxs
        | some v =>
            cases v with
            | bool _ | int _ | setOfInt _ => simp [hst, toVal] at hxs
            | array vs =>
                simp only [hst, Option.map_some, Option.some.injEq, toVal,
                  Val.array.injEq] at hxs
                subst hxs
                refine ⟨vs, hst, ?_, ?_⟩
                · simpa [toVals_length, IndexSet.length] using hlen
                · intro w hw
                  exact (upstreamDomain_toVal_iff ty.elem w).mp
                    (hdom (toVal w) (mem_toVals_iff.mpr ⟨w, hw, rfl⟩))
  · intro h d hd
    have h' := h d hd
    cases d with
    | basic ty n _ _ =>
        obtain ⟨v, hv, hcon⟩ := h'
        exact ⟨toVal v, by simp [toUpstreamStore, hv],
          (upstreamDomain_toVal_iff ty v).mpr hcon⟩
    | array ty n _ _ =>
        obtain ⟨vs, hvs, hlen, hcon⟩ := h'
        refine ⟨toVals vs, by simp [toUpstreamStore, hvs, toVal], ?_, ?_⟩
        · simpa [toVals_length, IndexSet.length] using hlen
        · intro x hx
          obtain ⟨w, hw, rfl⟩ := mem_toVals_iff.mp hx
          exact (upstreamDomain_toVal_iff ty.elem w).mpr (hcon w hw)

/-- `UpstreamSemEq` agrees with `Value.SemEq` modulo `toVal`. -/
theorem upstreamSemEq_toVal_iff (v w : Value) :
    UpstreamSemEq (toVal v) (toVal w) ↔ v.SemEq w := by
  cases v <;> cases w <;> simp only [toVal, UpstreamSemEq, Value.SemEq]
  case setOfInt.setOfInt s t =>
    constructor
    · intro h x
      exact (contains_deploy s x).trans ((h x).trans (contains_deploy t x).symm)
    · intro h x
      exact (contains_deploy s x).symm.trans ((h x).trans (contains_deploy t x))

/-- `UpstreamForall2 UpstreamSemEq` agrees with `Forall2 Value.SemEq` modulo `toVals`. -/
theorem upstreamForall2_toVals_iff {vs ws : List Value} :
    UpstreamForall2 UpstreamSemEq (toVals vs) (toVals ws) ↔ Forall2 Value.SemEq vs ws := by
  induction vs generalizing ws with
  | nil =>
      cases ws <;> simp [toVals, UpstreamForall2, Forall2]
  | cons v vs ih =>
      cases ws with
      | nil => simp [toVals, UpstreamForall2, Forall2]
      | cons w ws =>
          simp only [toVals, UpstreamForall2, Forall2, upstreamSemEq_toVal_iff, ih]

/-- `UpstreamInitHolds` on the lifted store holds iff `VarDeclItem.initializerHolds` holds. -/
theorem upstreamInitHolds_iff (store : Store) (d : VarDeclItem) :
    UpstreamInitHolds (toUpstreamStore store) d ↔ d.initializerHolds store := by
  cases d with
  | basic _ n _ init =>
      cases init with
      | none => exact Iff.rfl
      | some e =>
          simp only [UpstreamInitHolds, VarDeclItem.initializerHolds,
            evalBasic_toUpstreamStore, toUpstreamStore]
          constructor
          · rintro ⟨val, val', he, hn, hse⟩
            cases he0 : e.eval store with
            | none => simp [he0] at he
            | some v =>
                cases hn0 : store n with
                | none => simp [hn0] at hn
                | some w =>
                    simp only [he0, Option.map_some, Option.some.injEq] at he
                    simp only [hn0, Option.map_some, Option.some.injEq] at hn
                    subst he; subst hn
                    exact ⟨v, w, rfl, rfl, (upstreamSemEq_toVal_iff v w).mp hse⟩
          · rintro ⟨v, w, he, hn, hse⟩
            exact ⟨toVal v, toVal w, by simp [he], by simp [hn],
              (upstreamSemEq_toVal_iff v w).mpr hse⟩
  | array _ n _ es =>
      simp only [UpstreamInitHolds, VarDeclItem.initializerHolds,
        mapM_evalBasic_toUpstreamStore, toUpstreamStore]
      constructor
      · rintro ⟨vs, ws, hes, hn, hfor⟩
        cases hes0 : es.mapM (BasicExpr.eval store) with
        | none => simp [hes0] at hes
        | some vs0 =>
            cases hn0 : store n with
            | none => simp [hn0] at hn
            | some w =>
                cases w with
                | bool _ | int _ | setOfInt _ => simp [hn0, toVal] at hn
                | array ws0 =>
                    simp only [hes0, Option.map_some, Option.some.injEq] at hes
                    simp only [hn0, Option.map_some, Option.some.injEq, toVal,
                      Val.array.injEq] at hn
                    subst hes; subst hn
                    exact ⟨vs0, ws0, rfl, rfl, upstreamForall2_toVals_iff.mp hfor⟩
      · rintro ⟨vs0, ws0, hes, hn, hfor⟩
        exact ⟨toVals vs0, toVals ws0, by simp [hes], by simp [hn, toVal],
          upstreamForall2_toVals_iff.mpr hfor⟩

/-- Objective evaluation in the lifted store coincides with `SolveItem.objective`. -/
theorem upstreamObjective_toUpstreamStore (store : Store) (si : SolveItem) :
    UpstreamObjective (toUpstreamStore store) si = si.objective store := by
  cases si with
  | satisfy _ => rfl
  | minimize _ e =>
      simp only [UpstreamObjective, SolveItem.objective, evalBasic_toUpstreamStore]
      cases he : e.eval store with
      | none => rfl
      | some v => cases v <;> rfl
  | maximize _ e =>
      simp only [UpstreamObjective, SolveItem.objective, evalBasic_toUpstreamStore]
      cases he : e.eval store with
      | none => rfl
      | some v => cases v <;> rfl

/-- `UpstreamObjectiveAttained` on the lifted store holds iff `ObjectiveAttained` holds. -/
theorem upstreamObjectiveAttained_iff (m : Model) (store : Store) :
    UpstreamObjectiveAttained m (toUpstreamStore store) ↔ ObjectiveAttained m store := by
  cases h : m.solve <;>
    simp [UpstreamObjectiveAttained, ObjectiveAttained, h, upstreamObjective_toUpstreamStore]

/-! ## `ConstraintLinks` and fragment typing bridge -/

/-- The model-level obligation connecting checker constraint semantics to
    upstream constraint semantics on all parameter-honest, domain-respecting stores. -/
def ConstraintLinks (m : Model) : Prop :=
  ∀ store, ParamHonest m store → VarsRespect m store →
    ∀ c ∈ m.constraints, ∀ vs, c.args.mapM (Expr.eval store) = some vs →
      (fullInterp c.name vs ↔ UpstreamHolds c.name.name (toVals vs))

/-- Syntactic fragment condition: every constraint belongs to the 38
    upstream-modelled `upstreamNames` and uses the standard `fullSig` overload. -/
def UpstreamFragment (m : Model) : Prop :=
  ∀ c ∈ m.constraints,
    c.name.name ∈ upstreamNames ∧
    ∀ params ∈ m.sigEnv fullSig c.name, params ∈ fullSig c.name

/-- A model whose signature environment is the external one and whose
    constraints all have names in `upstreamNames` satisfies
    `UpstreamFragment`. -/
theorem upstreamFragment_of_sigEnv {m : Model}
    (hsig : m.sigEnv fullSig = fullSig)
    (hn : ∀ c ∈ m.constraints, c.name.name ∈ upstreamNames) :
    UpstreamFragment m := by
  intro c hc
  refine ⟨hn c hc, ?_⟩
  intro params hmem
  rwa [hsig] at hmem

/-- A model without local predicate declarations whose constraints all have names
    in `upstreamNames` satisfies `UpstreamFragment`. -/
theorem upstreamFragment_of_predicates_nil {m : Model}
    (hp : m.predicates = [])
    (hn : ∀ c ∈ m.constraints, c.name.name ∈ upstreamNames) :
    UpstreamFragment m := by
  refine upstreamFragment_of_sigEnv ?_ hn
  funext x
  unfold Model.sigEnv
  have hd : m.declaredSigs x = [] := by
    simp [Model.declaredSigs, hp, lookupIdent]
  rw [hd]

/-- Constructor-level base-type typing for `Value`. -/
def valueHasBaseType (t : BaseType) : Value → Prop
  | .bool _ => t = .bool
  | .int _ => t = .int
  | .setOfInt _ => t = .setOfInt
  | .array _ => False

/-- Predicate-parameter typing for `Value`. -/
def valueHasParamType (pt : PredParamType) (v : Value) : Prop :=
  match pt with
  | .basic bt => valueHasBaseType bt.baseType v
  | .array idx bt => ∃ vs, v = .array vs ∧ idx.acceptsLength vs.length ∧
      ∀ w ∈ vs, valueHasBaseType bt.baseType w

private theorem basicVarType_contains_hasBaseType {ty : BasicVarType} {v : Value}
    (h : ty.contains v) : valueHasBaseType ty.base v := by
  cases ty with
  | par t =>
      cases t <;> cases v <;>
        simp_all [BasicVarType.contains, BasicVarType.base, BasicParType.base, valueHasBaseType]
  | intRange _ _ => cases v <;> simp_all [BasicVarType.contains, BasicVarType.base, valueHasBaseType]
  | intSet _ => cases v <;> simp_all [BasicVarType.contains, BasicVarType.base, valueHasBaseType]
  | setOfIntRange _ _ => cases v <;> simp_all [BasicVarType.contains, BasicVarType.base, valueHasBaseType]
  | setOfIntSet _ => cases v <;> simp_all [BasicVarType.contains, BasicVarType.base, valueHasBaseType]

private theorem basicLiteral_denote_hasBaseType (l : BasicLiteral) :
    valueHasBaseType l.type l.denote := by
  cases l <;> rfl

private theorem hasBaseType_of_checkBase {m : Model} {store : Store} {sig}
    (hwf : WellFormed sig m) (hpar : ParamHonest m store) (hdom : VarsRespect m store)
    {b : BasicExpr} {bt : BasicPredParamType} (hb : b.checkBase m.staticEnv bt)
    {v : Value} (hv : b.eval store = some v) :
    valueHasBaseType bt.baseType v := by
  cases b with
  | lit l =>
      simp only [BasicExpr.checkBase] at hb
      simp only [BasicExpr.eval, Option.some.injEq] at hv
      subst hv
      rw [hb.1]
      exact basicLiteral_denote_hasBaseType l
  | ident x =>
      simp only [BasicExpr.checkBase] at hb
      cases henv : m.staticEnv x with
      | none => rw [henv] at hb; exact hb.elim
      | some info =>
          obtain ⟨ft, isVar⟩ := info
          rw [henv] at hb
          cases ft with
          | array _ _ => exact hb.elim
          | base t =>
              have hbt : bt.baseType = t := hb.1
              rw [hbt]
              cases isVar with
              | false =>
                  obtain ⟨d, hd, hdname, hdtype⟩ := staticEnv_param henv
                  have hp := hpar d hd
                  rw [hdname] at hp
                  simp only [BasicExpr.eval] at hv
                  rw [hp] at hv
                  have hveq : d.value = v := Option.some.inj hv
                  subst hveq
                  have hpt := hwf.parameterTypes d hd
                  cases d with
                  | basic tp _ l =>
                      have ht : tp.base = t := by simpa [ParDeclItem.type] using hdtype
                      rw [← ht]
                      change valueHasBaseType tp.base l.denote
                      rw [← hpt]
                      exact basicLiteral_denote_hasBaseType l
                  | array _ _ _ _ => simp [ParDeclItem.type] at hdtype
              | true =>
                  obtain ⟨d, hd, hdname, hdtype⟩ := staticEnv_var henv
                  have hdres := hdom d hd
                  cases d with
                  | basic ty n _ _ =>
                      obtain ⟨v0, hv0, hcon⟩ := hdres
                      simp only [VarDeclItem.name] at hdname hv0
                      rw [hdname] at hv0
                      simp only [BasicExpr.eval] at hv
                      rw [hv0] at hv
                      have hveq : v0 = v := Option.some.inj hv
                      subst hveq
                      have ht : ty.base = t := by simpa [VarDeclItem.type] using hdtype
                      rw [← ht]
                      exact basicVarType_contains_hasBaseType hcon
                  | array _ _ _ _ => simp [VarDeclItem.type] at hdtype

private theorem eval_basicExprs_hasBaseType {m : Model} {store : Store} {sig}
    (hwf : WellFormed sig m) (hpar : ParamHonest m store) (hdom : VarsRespect m store)
    {bt : BasicPredParamType} :
    ∀ {es : List BasicExpr} {vs : List Value},
      (∀ b ∈ es, b.checkBase m.staticEnv bt) →
      es.mapM (BasicExpr.eval store) = some vs →
      vs.length = es.length ∧ ∀ w ∈ vs, valueHasBaseType bt.baseType w
  | [], vs, _, hvs => by
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hvs
      subst hvs
      exact ⟨rfl, fun _ h => nomatch h⟩
  | b :: bs, vs, hch, hvs => by
      obtain ⟨w, ws', hw, hws, rfl⟩ := mapM_cons_inv hvs
      obtain ⟨hlen', hw'⟩ :=
        eval_basicExprs_hasBaseType hwf hpar hdom
          (fun x hx => hch x (List.mem_cons_of_mem _ hx)) hws
      refine ⟨by simp [hlen'], ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hasBaseType_of_checkBase hwf hpar hdom (hch b List.mem_cons_self) hw
      · exact hw' u hu

private theorem hasParamType_of_checkArg {m : Model} {store : Store} {sig}
    (hwf : WellFormed sig m) (hpar : ParamHonest m store) (hdom : VarsRespect m store)
    {e : Expr} {pt : PredParamType} (hc : e.checkArg m.staticEnv pt)
    {v : Value} (hv : e.eval store = some v) :
    valueHasParamType pt v := by
  cases pt with
  | basic bt =>
      cases e with
      | array _ => simp [Expr.checkArg] at hc
      | basic b =>
          simp only [Expr.checkArg, Expr.eval] at hc hv
          exact hasBaseType_of_checkBase hwf hpar hdom hc hv
  | array idx bt =>
      cases e with
      | array es =>
          simp only [Expr.checkArg, Expr.eval] at hc hv
          obtain ⟨hlen, hch⟩ := hc
          obtain ⟨vs, hvs, rfl⟩ := eval_array_inv hv
          obtain ⟨hllen, hws⟩ := eval_basicExprs_hasBaseType hwf hpar hdom hch hvs
          refine ⟨vs, rfl, ?_, hws⟩
          rw [hllen]
          exact hlen
      | basic b =>
          cases b with
          | lit _ => simp [Expr.checkArg] at hc
          | ident x =>
              simp only [Expr.checkArg, Expr.eval] at hc hv
              cases henv : m.staticEnv x with
              | none => rw [henv] at hc; exact hc.elim
              | some info =>
                  obtain ⟨ft, isVar⟩ := info
                  rw [henv] at hc
                  cases ft with
                  | base _ => exact hc.elim
                  | array n t =>
                      obtain ⟨hlen, hacc⟩ := hc
                      have hbt : bt.baseType = t := hacc.1
                      cases isVar with
                      | false =>
                          obtain ⟨d, hd, hdname, hdtype⟩ := staticEnv_param henv
                          have hp := hpar d hd
                          rw [hdname] at hp
                          change store x = some v at hv
                          rw [hp] at hv
                          have hveq : d.value = v := Option.some.inj hv
                          subst hveq
                          have hpt := hwf.parameterTypes d hd
                          cases d with
                          | basic _ _ _ => simp [ParDeclItem.type] at hdtype
                          | array idx' tp _ ls =>
                              simp only [ParDeclItem.type, FznType.array.injEq] at hdtype
                              obtain ⟨hidx, htp⟩ := hdtype
                              obtain ⟨hllen, hltypes⟩ := hpt
                              refine ⟨ls.map (·.denote), rfl, ?_, ?_⟩
                              · simp only [List.length_map, hllen, hidx]
                                exact hlen
                              · intro w hw
                                obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hw
                                rw [hbt, ← htp, ← hltypes l hl]
                                exact basicLiteral_denote_hasBaseType l
                      | true =>
                          obtain ⟨d, hd, hdname, hdtype⟩ := staticEnv_var henv
                          have hdres := hdom d hd
                          cases d with
                          | basic _ _ _ _ => simp [VarDeclItem.type] at hdtype
                          | array ty na _ _ =>
                              obtain ⟨vs, hvs, hvlen, hvcon⟩ := hdres
                              simp only [VarDeclItem.name] at hdname hvs
                              rw [hdname] at hvs
                              change store x = some v at hv
                              rw [hvs] at hv
                              have hveq : Value.array vs = v := Option.some.inj hv
                              subst hveq
                              simp only [VarDeclItem.type, FznType.array.injEq] at hdtype
                              obtain ⟨hidx, hte⟩ := hdtype
                              refine ⟨vs, rfl, ?_, ?_⟩
                              · rw [hvlen, hidx]
                                exact hlen
                              · intro w hw
                                rw [hbt, ← hte]
                                exact basicVarType_contains_hasBaseType (hvcon w hw)

private theorem forall2_hasParamType_of_checkArgs {m : Model} {store : Store} {sig}
    (hwf : WellFormed sig m) (hpar : ParamHonest m store) (hdom : VarsRespect m store) :
    ∀ {args : List Expr} {params : List PredParamType} {vs : List Value},
      Forall2 (Expr.checkArg m.staticEnv) args params →
      args.mapM (Expr.eval store) = some vs →
      Forall2 valueHasParamType params vs
  | [], [], [], _, _ => trivial
  | [], _ :: _, _, hc, _ => hc.elim
  | _ :: _, [], _, hc, _ => hc.elim
  | [], _, _ :: _, _, he => by simp at he
  | _ :: _, _, [], _, he => by
      obtain ⟨_, _, _, _, hcons⟩ := mapM_cons_inv he
      cases hcons
  | _ :: _, _ :: _, _ :: _, hc, he => by
      obtain ⟨hchead, hctail⟩ := hc
      obtain ⟨w, ws, hw, hws, hcons⟩ := mapM_cons_inv he
      cases hcons
      exact ⟨hasParamType_of_checkArg hwf hpar hdom hchead hw,
        forall2_hasParamType_of_checkArgs hwf hpar hdom hctail hws⟩

private theorem intVals_of_forall_hasBaseType {vs : List Value}
    (h : ∀ w ∈ vs, valueHasBaseType .int w) : ∃ is, vs = intVals is := by
  induction vs with
  | nil => exact ⟨[], rfl⟩
  | cons v vs ih =>
      have hv := h v List.mem_cons_self
      cases v with
      | int i =>
          obtain ⟨is, his⟩ := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
          exact ⟨i :: is, by rw [his]; rfl⟩
      | bool _ | setOfInt _ | array _ => cases hv

private theorem boolVals_of_forall_hasBaseType {vs : List Value}
    (h : ∀ w ∈ vs, valueHasBaseType .bool w) : ∃ bs, vs = boolVals bs := by
  induction vs with
  | nil => exact ⟨[], rfl⟩
  | cons v vs ih =>
      have hv := h v List.mem_cons_self
      cases v with
      | bool b =>
          obtain ⟨bs, hbs⟩ := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
          exact ⟨b :: bs, by rw [hbs]; rfl⟩
      | int _ | setOfInt _ | array _ => cases hv

private theorem hasIntBase_val {v : Value} (h : valueHasBaseType .int v) :
    ∃ i, v = .int i := by
  cases v with
  | int i => exact ⟨i, rfl⟩
  | bool _ | setOfInt _ | array _ => cases h

private theorem hasBoolBase_val {v : Value} (h : valueHasBaseType .bool v) :
    ∃ b, v = .bool b := by
  cases v with
  | bool b => exact ⟨b, rfl⟩
  | int _ | setOfInt _ | array _ => cases h

private theorem hasSetBase_val {v : Value} (h : valueHasBaseType .setOfInt v) :
    ∃ s, v = .setOfInt s := by
  cases v with
  | setOfInt s => exact ⟨s, rfl⟩
  | int _ | bool _ | array _ => cases h

private theorem forall2_inv1 {α β : Type} {R : α → β → Prop} {p0 : α} {vs : List β}
    (h : Forall2 R [p0] vs) : ∃ v0, vs = [v0] ∧ R p0 v0 := by
  rcases vs with _ | ⟨v0, _ | _⟩
  · cases h
  · exact ⟨v0, rfl, h.1⟩
  · cases h.2

private theorem forall2_inv2 {α β : Type} {R : α → β → Prop} {p0 p1 : α} {vs : List β}
    (h : Forall2 R [p0, p1] vs) : ∃ v0 v1, vs = [v0, v1] ∧ R p0 v0 ∧ R p1 v1 := by
  rcases vs with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
  · cases h
  · cases h.2
  · exact ⟨v0, v1, rfl, h.1, h.2.1⟩
  · cases h.2.2

private theorem forall2_inv3 {α β : Type} {R : α → β → Prop} {p0 p1 p2 : α} {vs : List β}
    (h : Forall2 R [p0, p1, p2] vs) :
    ∃ v0 v1 v2, vs = [v0, v1, v2] ∧ R p0 v0 ∧ R p1 v1 ∧ R p2 v2 := by
  rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩
  · cases h
  · cases h.2
  · cases h.2.2
  · exact ⟨v0, v1, v2, rfl, h.1, h.2.1, h.2.2.1⟩
  · cases h.2.2.2

private theorem forall2_inv4 {α β : Type} {R : α → β → Prop} {p0 p1 p2 p3 : α} {vs : List β}
    (h : Forall2 R [p0, p1, p2, p3] vs) :
    ∃ v0 v1 v2 v3, vs = [v0, v1, v2, v3] ∧ R p0 v0 ∧ R p1 v1 ∧ R p2 v2 ∧ R p3 v3 := by
  rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩
  · cases h
  · cases h.2
  · cases h.2.2
  · cases h.2.2.2
  · exact ⟨v0, v1, v2, v3, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · cases h.2.2.2.2

private theorem globalsSig_empty_of_upstream_std :
    (upstreamNames.filter (· != "fzn_all_different_int")).all
      (fun n => (globalsSig (Ident.mk n)).isEmpty) = true := rfl

private theorem fullSig_eq_stdSig_of_upstream {n : String} (hn : n ∈ upstreamNames)
    (hne : n ≠ "fzn_all_different_int") :
    fullSig (Ident.mk n) = stdSig (Ident.mk n) := by
  have hmem : n ∈ upstreamNames.filter (· != "fzn_all_different_int") := by
    rw [List.mem_filter]
    exact ⟨hn, by simp [hne]⟩
  have hall := List.all_eq_true.mp globalsSig_empty_of_upstream_std n hmem
  have hnil : globalsSig (Ident.mk n) = [] := by
    cases h : globalsSig (Ident.mk n) with
    | nil => rfl
    | cons _ _ => simp [h] at hall
  simp [fullSig, hnil]

private theorem fullInterp_upstream_iff_of_hasParamType
    {n : String} (hn : n ∈ upstreamNames)
    {params : List PredParamType} (hpar : params ∈ fullSig (Ident.mk n))
    {vs : List Value} (ht : Forall2 valueHasParamType params vs) :
    fullInterp (Ident.mk n) vs ↔ UpstreamHolds n (toVals vs) := by
  by_cases hfzn : n = "fzn_all_different_int"
  · subst hfzn
    have hsig : fullSig (Ident.mk "fzn_all_different_int") =
        [[.array .int (.var (.par .int))]] := rfl
    rw [hsig, List.mem_singleton] at hpar
    subst hpar
    obtain ⟨v0, rfl, ht0⟩ := forall2_inv1 ht
    obtain ⟨xs, rfl, _, hx⟩ := ht0
    obtain ⟨is, rfl⟩ := intVals_of_forall_hasBaseType hx
    exact fullInterp_fzn_all_different_int_iff is
  rw [fullSig_eq_stdSig_of_upstream hn hfzn] at hpar
  simp only [upstreamNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fullInterp_int_eq_iff vs
  · exact fullInterp_int_ne_iff vs
  · exact fullInterp_int_le_iff vs
  · exact fullInterp_int_lt_iff vs
  · exact fullInterp_int_plus_iff vs
  · exact fullInterp_int_times_iff vs
  · exact fullInterp_int_min_iff vs
  · exact fullInterp_int_max_iff vs
  · exact fullInterp_int_div_iff vs
  · exact fullInterp_int_mod_iff vs
  · exact fullInterp_int_abs_iff vs
  · -- int_lin_eq
    simp only [stdSig, List.mem_singleton] at hpar
    subst hpar
    obtain ⟨v0, v1, v2, rfl, ht0, ht1, ht2⟩ := forall2_inv3 ht
    obtain ⟨xs0, rfl, _, hx0⟩ := ht0
    obtain ⟨xs1, rfl, _, hx1⟩ := ht1
    obtain ⟨is, rfl⟩ := intVals_of_forall_hasBaseType hx0
    obtain ⟨js, rfl⟩ := intVals_of_forall_hasBaseType hx1
    obtain ⟨b, rfl⟩ := hasIntBase_val ht2
    exact fullInterp_int_lin_eq_iff _ ⟨is, js, b, rfl⟩
  · -- int_lin_le
    simp only [stdSig, List.mem_singleton] at hpar
    subst hpar
    obtain ⟨v0, v1, v2, rfl, ht0, ht1, ht2⟩ := forall2_inv3 ht
    obtain ⟨xs0, rfl, _, hx0⟩ := ht0
    obtain ⟨xs1, rfl, _, hx1⟩ := ht1
    obtain ⟨is, rfl⟩ := intVals_of_forall_hasBaseType hx0
    obtain ⟨js, rfl⟩ := intVals_of_forall_hasBaseType hx1
    obtain ⟨b, rfl⟩ := hasIntBase_val ht2
    exact fullInterp_int_lin_le_iff _ ⟨is, js, b, rfl⟩
  · -- int_lin_ne
    simp only [stdSig, List.mem_singleton] at hpar
    subst hpar
    obtain ⟨v0, v1, v2, rfl, ht0, ht1, ht2⟩ := forall2_inv3 ht
    obtain ⟨xs0, rfl, _, hx0⟩ := ht0
    obtain ⟨xs1, rfl, _, hx1⟩ := ht1
    obtain ⟨is, rfl⟩ := intVals_of_forall_hasBaseType hx0
    obtain ⟨js, rfl⟩ := intVals_of_forall_hasBaseType hx1
    obtain ⟨b, rfl⟩ := hasIntBase_val ht2
    exact fullInterp_int_lin_ne_iff _ ⟨is, js, b, rfl⟩
  · exact fullInterp_array_int_maximum_iff vs
  · exact fullInterp_array_int_minimum_iff vs
  · -- array_int_element
    simp only [stdSig, List.mem_singleton] at hpar
    subst hpar
    obtain ⟨v0, v1, v2, rfl, ht0, ht1, ht2⟩ := forall2_inv3 ht
    obtain ⟨i, rfl⟩ := hasIntBase_val ht0
    obtain ⟨xs, rfl, _, hx⟩ := ht1
    obtain ⟨is, rfl⟩ := intVals_of_forall_hasBaseType hx
    obtain ⟨y, rfl⟩ := hasIntBase_val ht2
    exact fullInterp_array_int_element_typed_iff i is y
  · -- array_var_int_element
    simp only [stdSig, List.mem_singleton] at hpar
    subst hpar
    obtain ⟨v0, v1, v2, rfl, ht0, ht1, ht2⟩ := forall2_inv3 ht
    obtain ⟨i, rfl⟩ := hasIntBase_val ht0
    obtain ⟨xs, rfl, _, hx⟩ := ht1
    obtain ⟨is, rfl⟩ := intVals_of_forall_hasBaseType hx
    obtain ⟨y, rfl⟩ := hasIntBase_val ht2
    exact fullInterp_array_var_int_element_typed_iff i is y
  · exact fullInterp_bool_not_iff vs
  · exact fullInterp_bool_and_iff vs
  · exact fullInterp_bool_or_iff vs
  · exact fullInterp_bool_eq_iff vs
  · exact fullInterp_bool_xor_iff vs
  · exact fullInterp_bool2int_iff vs
  · exact fullInterp_bool_clause_iff vs
  · exact fullInterp_array_bool_and_iff vs
  · -- array_var_bool_element
    simp only [stdSig, List.mem_singleton] at hpar
    subst hpar
    obtain ⟨v0, v1, v2, rfl, ht0, ht1, ht2⟩ := forall2_inv3 ht
    obtain ⟨i, rfl⟩ := hasIntBase_val ht0
    obtain ⟨xs, rfl, _, hx⟩ := ht1
    obtain ⟨bs, rfl⟩ := boolVals_of_forall_hasBaseType hx
    obtain ⟨y, rfl⟩ := hasBoolBase_val ht2
    exact fullInterp_array_var_bool_element_typed_iff i bs y
  · exact fullInterp_int_eq_reif_iff vs
  · exact fullInterp_int_ne_reif_iff vs
  · exact fullInterp_int_le_reif_iff vs
  · exact fullInterp_int_lt_reif_iff vs
  · -- int_lin_eq_reif
    simp only [stdSig, List.mem_singleton] at hpar
    subst hpar
    obtain ⟨v0, v1, v2, v3, rfl, ht0, ht1, ht2, ht3⟩ := forall2_inv4 ht
    obtain ⟨xs0, rfl, _, hx0⟩ := ht0
    obtain ⟨xs1, rfl, _, hx1⟩ := ht1
    obtain ⟨is, rfl⟩ := intVals_of_forall_hasBaseType hx0
    obtain ⟨js, rfl⟩ := intVals_of_forall_hasBaseType hx1
    obtain ⟨b, rfl⟩ := hasIntBase_val ht2
    obtain ⟨r, rfl⟩ := hasBoolBase_val ht3
    exact fullInterp_int_lin_eq_reif_iff _ ⟨is, js, b, r, rfl⟩
  · -- int_lin_le_reif
    simp only [stdSig, List.mem_singleton] at hpar
    subst hpar
    obtain ⟨v0, v1, v2, v3, rfl, ht0, ht1, ht2, ht3⟩ := forall2_inv4 ht
    obtain ⟨xs0, rfl, _, hx0⟩ := ht0
    obtain ⟨xs1, rfl, _, hx1⟩ := ht1
    obtain ⟨is, rfl⟩ := intVals_of_forall_hasBaseType hx0
    obtain ⟨js, rfl⟩ := intVals_of_forall_hasBaseType hx1
    obtain ⟨b, rfl⟩ := hasIntBase_val ht2
    obtain ⟨r, rfl⟩ := hasBoolBase_val ht3
    exact fullInterp_int_lin_le_reif_iff _ ⟨is, js, b, r, rfl⟩
  · -- int_lin_ne_reif
    simp only [stdSig, List.mem_singleton] at hpar
    subst hpar
    obtain ⟨v0, v1, v2, v3, rfl, ht0, ht1, ht2, ht3⟩ := forall2_inv4 ht
    obtain ⟨xs0, rfl, _, hx0⟩ := ht0
    obtain ⟨xs1, rfl, _, hx1⟩ := ht1
    obtain ⟨is, rfl⟩ := intVals_of_forall_hasBaseType hx0
    obtain ⟨js, rfl⟩ := intVals_of_forall_hasBaseType hx1
    obtain ⟨b, rfl⟩ := hasIntBase_val ht2
    obtain ⟨r, rfl⟩ := hasBoolBase_val ht3
    exact fullInterp_int_lin_ne_reif_iff _ ⟨is, js, b, r, rfl⟩
  · exact fullInterp_bool_clause_reif_iff vs
  · -- all_different
    simp only [stdSig, List.mem_singleton] at hpar
    subst hpar
    obtain ⟨v0, rfl, ht0⟩ := forall2_inv1 ht
    obtain ⟨xs, rfl, _, hx⟩ := ht0
    obtain ⟨is, rfl⟩ := intVals_of_forall_hasBaseType hx
    exact fullInterp_all_different_iff is
  · -- set_in
    simp only [stdSig, List.mem_singleton] at hpar
    subst hpar
    obtain ⟨v0, v1, rfl, ht0, ht1⟩ := forall2_inv2 ht
    obtain ⟨x, rfl⟩ := hasIntBase_val ht0
    obtain ⟨s, rfl⟩ := hasSetBase_val ht1
    exact fullInterp_set_in_iff x s
  · -- set_in_reif
    simp only [stdSig, List.mem_singleton] at hpar
    subst hpar
    obtain ⟨v0, v1, v2, rfl, ht0, ht1, ht2⟩ := forall2_inv3 ht
    obtain ⟨x, rfl⟩ := hasIntBase_val ht0
    obtain ⟨s, rfl⟩ := hasSetBase_val ht1
    obtain ⟨b, rfl⟩ := hasBoolBase_val ht2
    exact fullInterp_set_in_reif_iff x s b
  · exact fullInterp_array_bool_xor_iff vs
  · exact fullInterp_bool_eq_reif_iff vs
  · exact fullInterp_bool_le_reif_iff vs
  · exact fullInterp_bool_lt_reif_iff vs
  · exact absurd rfl hfzn

/-- `ConstraintLinks` holds unconditionally for every well-formed model in
    the `upstreamNames` fragment. -/
theorem constraintLinks_of_upstreamFragment {m : Model}
    (hwf : WellFormed fullSig m) (hfrag : UpstreamFragment m) :
    ConstraintLinks m := by
  intro store hpar hdom c hc vs hev
  obtain ⟨hn, hsig⟩ := hfrag c hc
  obtain ⟨params, hmem, hcheck⟩ := hwf.constraintsChecked c hc
  have hfsig : params ∈ fullSig (Ident.mk c.name.name) := by
    have hname : Ident.mk c.name.name = c.name := by cases c.name; rfl
    rw [hname]
    exact hsig params hmem
  have hpt : Forall2 valueHasParamType params vs :=
    forall2_hasParamType_of_checkArgs hwf hpar hdom hcheck hev
  have hname : Ident.mk c.name.name = c.name := by cases c.name; rfl
  rw [← hname]
  exact fullInterp_upstream_iff_of_hasParamType hn hfsig hpt

/-! ## Model-level satisfaction and optimality equivalences -/

private theorem constraintHolds_iff_upstream {m : Model} (hwf : WellFormed fullSig m)
    (hfrag : UpstreamFragment m) {store : Store} (hpar : ParamHonest m store)
    (hdom : VarsRespect m store) {c : ConstraintItem} (hc : c ∈ m.constraints) :
    c.Holds fullInterp store ↔ UpstreamConstraintHolds (toUpstreamStore store) c := by
  have hlink := constraintLinks_of_upstreamFragment hwf hfrag store hpar hdom c hc
  simp only [ConstraintItem.Holds, UpstreamConstraintHolds, mapM_evalExpr_toUpstreamStore]
  constructor
  · rintro ⟨vs, hev, hpred⟩
    exact ⟨toVals vs, by simp [hev], (hlink vs hev).mp hpred⟩
  · rintro ⟨args, hev, hup⟩
    cases hm : c.args.mapM (Expr.eval store) with
    | none => simp [hm] at hev
    | some vs =>
        simp only [hm, Option.map_some, Option.some.injEq] at hev
        subst hev
        exact ⟨vs, rfl, (hlink vs hm).mpr hup⟩

/-- Dynamic and static checker satisfaction is equivalent to `UpstreamSatisfies`
    for every well-formed model in the `upstreamNames` fragment under a
    parameter-honest store. -/
theorem satisfies_iff_upstreamSatisfies {m : Model}
    (hwf : WellFormed fullSig m) (hfrag : UpstreamFragment m)
    {store : Store} (hpar : ParamHonest m store) :
    Satisfies fullSig fullInterp m store ↔ UpstreamSatisfies m (toUpstreamStore store) := by
  constructor
  · rintro ⟨_, hcon, hdom, hinit⟩
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      exact (constraintHolds_iff_upstream hwf hfrag hpar hdom hc).mp (hcon c hc)
    · exact (upstreamVarsRespect_iff m store).mpr hdom
    · intro d hd
      exact (upstreamInitHolds_iff store d).mpr (hinit d hd)
  · rintro ⟨hcon, hdom_u, hinit_u⟩
    have hdom : VarsRespect m store := (upstreamVarsRespect_iff m store).mp hdom_u
    refine ⟨hwf, ?_, hdom, ?_⟩
    · intro c hc
      exact (constraintHolds_iff_upstream hwf hfrag hpar hdom hc).mpr (hcon c hc)
    · intro d hd
      exact (upstreamInitHolds_iff store d).mp (hinit_u d hd)

/-- Store-level equivalence pairing `Satisfies ∧ ParamHonest` with
    `UpstreamSatisfies ∧ UpstreamParamHonest`. -/
theorem satisfies_paramHonest_iff_upstream {m : Model}
    (hwf : WellFormed fullSig m) (hfrag : UpstreamFragment m) (store : Store) :
    (Satisfies fullSig fullInterp m store ∧ ParamHonest m store) ↔
      (UpstreamSatisfies m (toUpstreamStore store) ∧
        UpstreamParamHonest m (toUpstreamStore store)) := by
  constructor
  · rintro ⟨hsat, hpar⟩
    exact ⟨(satisfies_iff_upstreamSatisfies hwf hfrag hpar).mp hsat,
      (upstreamParamHonest_iff m store).mpr hpar⟩
  · rintro ⟨hsat_u, hpar_u⟩
    have hpar : ParamHonest m store := (upstreamParamHonest_iff m store).mp hpar_u
    exact ⟨(satisfies_iff_upstreamSatisfies hwf hfrag hpar).mpr hsat_u, hpar⟩

/-- Satisfiability equivalence: a parameter-honest checker solution exists iff
    a parameter-honest `UpstreamSatisfies` store exists. -/
theorem exists_satisfies_iff_upstream {m : Model}
    (hwf : WellFormed fullSig m) (hfrag : UpstreamFragment m) :
    (∃ store, Satisfies fullSig fullInterp m store ∧ ParamHonest m store) ↔
      (∃ ustore, UpstreamSatisfies m ustore ∧ UpstreamParamHonest m ustore) := by
  constructor
  · rintro ⟨store, hsat, hpar⟩
    exact ⟨toUpstreamStore store,
      (satisfies_paramHonest_iff_upstream hwf hfrag store).mp ⟨hsat, hpar⟩⟩
  · rintro ⟨ustore, hsat_u, hpar_u⟩
    refine ⟨fromUpstreamStore ustore, ?_⟩
    apply (satisfies_paramHonest_iff_upstream hwf hfrag (fromUpstreamStore ustore)).mpr
    rw [toUpstreamStore_fromUpstreamStore]
    exact ⟨hsat_u, hpar_u⟩

private theorem isOptimal_iff_upstream {m : Model}
    (hwf : WellFormed fullSig m) (hfrag : UpstreamFragment m) (store : Store) :
    IsOptimal fullSig fullInterp m store ↔ UpstreamIsOptimal m (toUpstreamStore store) := by
  have hm_eq : ∀ s : Store, m.solve.objective s = UpstreamObjective (toUpstreamStore s) m.solve :=
    fun s => (upstreamObjective_toUpstreamStore s m.solve).symm
  unfold IsOptimal UpstreamIsOptimal
  cases h : m.solve with
  | satisfy _ => trivial
  | minimize anns obj =>
      dsimp only
      constructor
      · intro hop other_u i j hsat_u hpar_u hst hot
        have hcomp := (satisfies_paramHonest_iff_upstream hwf hfrag (fromUpstreamStore other_u)).mpr
          (by rw [toUpstreamStore_fromUpstreamStore]; exact ⟨hsat_u, hpar_u⟩)
        have hot' : UpstreamObjective (toUpstreamStore (fromUpstreamStore other_u)) m.solve = some j := by
          rw [toUpstreamStore_fromUpstreamStore, h]
          exact hot
        rw [← hm_eq (fromUpstreamStore other_u), h] at hot'
        have hst' : (SolveItem.minimize anns obj).objective store = some i := by
          have := hm_eq store
          rw [h] at this
          exact this.trans hst
        exact hop (fromUpstreamStore other_u) i j hcomp.1 hcomp.2 hst' hot'
      · intro hop other i j hsat hpar hst hot
        have hcomp := (satisfies_paramHonest_iff_upstream hwf hfrag other).mp ⟨hsat, hpar⟩
        have hst' : UpstreamObjective (toUpstreamStore store) (SolveItem.minimize anns obj) = some i := by
          have := hm_eq store
          rw [h] at this
          exact this.symm.trans hst
        have hot' : UpstreamObjective (toUpstreamStore other) (SolveItem.minimize anns obj) = some j := by
          have := hm_eq other
          rw [h] at this
          exact this.symm.trans hot
        exact hop (toUpstreamStore other) i j hcomp.1 hcomp.2 hst' hot'
  | maximize anns obj =>
      dsimp only
      constructor
      · intro hop other_u i j hsat_u hpar_u hst hot
        have hcomp := (satisfies_paramHonest_iff_upstream hwf hfrag (fromUpstreamStore other_u)).mpr
          (by rw [toUpstreamStore_fromUpstreamStore]; exact ⟨hsat_u, hpar_u⟩)
        have hot' : UpstreamObjective (toUpstreamStore (fromUpstreamStore other_u)) m.solve = some j := by
          rw [toUpstreamStore_fromUpstreamStore, h]
          exact hot
        rw [← hm_eq (fromUpstreamStore other_u), h] at hot'
        have hst' : (SolveItem.maximize anns obj).objective store = some i := by
          have := hm_eq store
          rw [h] at this
          exact this.trans hst
        exact hop (fromUpstreamStore other_u) i j hcomp.1 hcomp.2 hst' hot'
      · intro hop other i j hsat hpar hst hot
        have hcomp := (satisfies_paramHonest_iff_upstream hwf hfrag other).mp ⟨hsat, hpar⟩
        have hst' : UpstreamObjective (toUpstreamStore store) (SolveItem.maximize anns obj) = some i := by
          have := hm_eq store
          rw [h] at this
          exact this.symm.trans hst
        have hot' : UpstreamObjective (toUpstreamStore other) (SolveItem.maximize anns obj) = some j := by
          have := hm_eq other
          rw [h] at this
          exact this.symm.trans hot
        exact hop (toUpstreamStore other) i j hcomp.1 hcomp.2 hst' hot'

/-- Full optimality solution equivalence (`IsSolution` vs `UpstreamIsSolution`). -/
theorem isSolution_iff_upstreamIsSolution {m : Model}
    (hwf : WellFormed fullSig m) (hfrag : UpstreamFragment m) (store : Store) :
    IsSolution fullSig fullInterp m store ↔
      UpstreamIsSolution m (toUpstreamStore store) := by
  unfold IsSolution UpstreamIsSolution
  constructor
  · rintro ⟨hsat, hpar, hatt, hopt⟩
    exact ⟨(satisfies_iff_upstreamSatisfies hwf hfrag hpar).mp hsat,
      (upstreamParamHonest_iff m store).mpr hpar,
      (upstreamObjectiveAttained_iff m store).mpr hatt,
      (isOptimal_iff_upstream hwf hfrag store).mp hopt⟩
  · rintro ⟨hsat_u, hpar_u, hatt_u, hopt_u⟩
    have hpar := (upstreamParamHonest_iff m store).mp hpar_u
    exact ⟨(satisfies_iff_upstreamSatisfies hwf hfrag hpar).mpr hsat_u,
      hpar,
      (upstreamObjectiveAttained_iff m store).mp hatt_u,
      (isOptimal_iff_upstream hwf hfrag store).mpr hopt_u⟩

end LeanFzn.Specification.UpstreamLink
