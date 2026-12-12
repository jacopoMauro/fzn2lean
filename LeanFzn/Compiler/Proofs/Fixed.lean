/-
File: LeanFzn/Compiler/Proofs/Fixed.lean

Purpose:
  Correctness of the fixed-variable propagation pass
  (`Compiler/Fixed.lean`, C3).

  `FixedCorr` relates the value of a fixed declaration to the literal
  substituted for it: equality for integers and Booleans, semantic
  equality for sets.  Under `FixedStoreOK` (every fixed identifier has a
  store value related to its literal) the pass preserves the evaluation
  of every expression, and `fixedConstraint_holds_iff` lifts this to
  constraints: set substitutions are confined to the extensional names,
  where `stdInterp_extensional_congr` supplies the congruence.

  The model-level equivalence and well-formedness preservation are in the
  later sections of this file.

Dependencies:
  - LeanFzn.Compiler.Proofs.SetCongr (value/argument congruence)
  - LeanFzn.Compiler.Proofs.Fragment (well-formedness helpers)
  - LeanFzn.Compiler.Proofs.SetShapeWF (the generated set-element signature)
-/

import LeanFzn.Compiler.Proofs.SetCongr
import LeanFzn.Compiler.Proofs.Fragment
import LeanFzn.Compiler.Proofs.SetShapeWF

namespace LeanFzn.Compiler
open LeanFzn LeanFzn.Semantics LeanFzn.Semantics.Globals

/-! ## Fixed values -/

/-- Relation between a fixed declaration's literal and the value a store
    gives the declared variable.  Integers and Booleans are exact; set
    values are compared by `Value.SemEq`, because a source solution may use
    any representation of the same set. -/
def FixedCorr : Fixed → Value → Prop
  | .int i, v => v = .int i
  | .bool b, v => v = .bool b
  | .set sl, v => Value.SemEq (.setOfInt sl.denote) v

/-- Every identifier recognized by the fixed environment has a store
    value related to its substituted literal. -/
def FixedStoreOK (env : Ident → Option Fixed) (s : Store) : Prop :=
  ∀ x f, env x = some f → ∃ v, s x = some v ∧ FixedCorr f v

/-- A `FixedStoreOK` store also serves the set-only view of the same
    environment. -/
theorem fixedStoreOK_setOnly {env : Ident → Option Fixed} {s : Store}
    (h : FixedStoreOK env s) : FixedStoreOK (fixedSetOnlyEnv env) s := by
  intro x f hx
  cases he : env x with
  | none => simp [fixedSetOnlyEnv, he] at hx
  | some g =>
      cases g with
      | int i => simp [fixedSetOnlyEnv, he] at hx
      | bool b => simp [fixedSetOnlyEnv, he] at hx
      | set sl =>
          simp only [fixedSetOnlyEnv, he] at hx
          have hfg : f = .set sl := (Option.some.inj hx).symm
          subst hfg
          exact h x (.set sl) he

/-- The set-only environment never introduces an entry that the full
    fixed environment does not have. -/
theorem fixedSetOnlyEnv_sub {env : Ident → Option Fixed} {x : Ident} {f : Fixed}
    (h : fixedSetOnlyEnv env x = some f) : env x = some f := by
  cases he : env x with
  | none => simp [fixedSetOnlyEnv, he] at h
  | some g =>
      cases g with
      | int i => simp [fixedSetOnlyEnv, he] at h
      | bool b => simp [fixedSetOnlyEnv, he] at h
      | set sl => simpa [fixedSetOnlyEnv, he] using h

/-- The environment selected for a constraint refines the full fixed
    environment. -/
theorem fixedConstraintEnv_sub {env : Ident → Option Fixed} {c : ConstraintItem} :
    ∀ x f, fixedConstraintEnv env c x = some f → env x = some f := by
  intro x f h
  by_cases hg : fixedGroundConstraint env c = true
  · simpa [fixedConstraintEnv, hg] using h
  · have h' : fixedSetOnlyEnv env x = some f := by
      simpa [fixedConstraintEnv, hg] using h
    exact fixedSetOnlyEnv_sub h'

/-- A `ValueCorr` pair is an `ArgCorr` pair (arrays only relate by
    syntactic equality, which is the reflexive case). -/
theorem argCorr_of_valueCorr {v w : Value} (h : ValueCorr v w) :
    ArgCorr v w := by
  cases h with
  | eq => exact argCorr_refl v
  | semEq hs =>
      cases v <;> cases w <;> simp [Value.SemEq] at hs ⊢
      · subst hs; exact ValueCorr.eq _
      · subst hs; exact ValueCorr.eq _
      · exact ValueCorr.semEq hs

/-- Basic-expression evaluation under fixed substitution.  In extensional
    positions (`allowSet = true`) the original and substituted values are
    `ValueCorr`-related; elsewhere they are equal. -/
theorem fixedBasic_eval_corr {env : Ident → Option Fixed} {s : Store}
    (hfix : FixedStoreOK env s) (allowSet : Bool) (b : BasicExpr) {v : Value}
    (hv : BasicExpr.eval s b = some v) :
    ∃ w, BasicExpr.eval s (fixedBasic env allowSet b) = some w ∧
      (allowSet = true → ValueCorr v w) ∧
      (allowSet = false → v = w) := by
  cases b with
  | lit l =>
      refine ⟨l.denote, ?_, ?_, ?_⟩
      · simp [fixedBasic, BasicExpr.eval]
      · intro _
        have hv' : v = l.denote := by simpa [BasicExpr.eval] using hv.symm
        rw [hv']
        exact ValueCorr.eq _
      · intro _
        simpa [BasicExpr.eval] using hv.symm
  | ident x =>
      unfold fixedBasic
      cases hx : env x with
      | none =>
          refine ⟨v, ?_, ?_, ?_⟩
          · simpa [hx, BasicExpr.eval] using hv
          · intro _; exact ValueCorr.eq _
          · intro _; rfl
      | some f =>
          obtain ⟨v0, hv0, hcorr⟩ := hfix x f hx
          have hveq : v = v0 := by
            simpa [BasicExpr.eval, hv0] using hv.symm
          cases f with
          | int i =>
              refine ⟨.int i, ?_, ?_, ?_⟩
              · simp [hx, BasicExpr.eval, Fixed.literal, BasicLiteral.denote]
              · intro _; subst hveq; rw [hcorr]; exact ValueCorr.eq _
              · intro _; subst hveq; exact hcorr
          | bool b0 =>
              refine ⟨.bool b0, ?_, ?_, ?_⟩
              · simp [hx, BasicExpr.eval, Fixed.literal, BasicLiteral.denote]
              · intro _; subst hveq; rw [hcorr]; exact ValueCorr.eq _
              · intro _; subst hveq; exact hcorr
          | set sl =>
              by_cases ha : allowSet
              · subst ha
                refine ⟨.setOfInt sl.denote, ?_, ?_, ?_⟩
                · simp [hx, BasicExpr.eval, Fixed.literal, BasicLiteral.denote]
                · intro _
                  subst hveq
                  exact ValueCorr.semEq (semEq_sym' (by simpa [FixedCorr] using hcorr))
                · intro hfalse; contradiction
              · refine ⟨v0, ?_, ?_, ?_⟩
                · simpa [hx, ha, BasicExpr.eval, hv0]
                · intro htrue; contradiction
                · intro _; exact hveq

/-- List-level version of `fixedBasic_eval_corr`. -/
theorem fixedBasic_mapM_corr {env : Ident → Option Fixed} {s : Store}
    (hfix : FixedStoreOK env s) (allowSet : Bool) :
    ∀ (es : List BasicExpr) {vs : List Value},
      es.mapM (BasicExpr.eval s) = some vs →
      ∃ ws, es.mapM (BasicExpr.eval s ∘ fixedBasic env allowSet) = some ws ∧
        (allowSet = true → ListCorr vs ws) ∧
        (allowSet = false → vs = ws) := by
  intro es
  induction es with
  | nil =>
      intro vs hv
      have hvs : vs = [] := by simpa [List.mapM_nil] using hv.symm
      subst hvs
      exact ⟨[], rfl, fun _ => ListCorr.nil, fun _ => rfl⟩
  | cons b rest ih =>
      intro vs hv
      obtain ⟨v, vs', hb, hrest, rfl⟩ := mapM_cons_inv hv
      obtain ⟨w, hw, hbcorr, hbeq⟩ := fixedBasic_eval_corr hfix allowSet b hb
      obtain ⟨ws, hws, hrcorr, hreq⟩ := ih hrest
      refine ⟨w :: ws, mapM_cons_some hw hws, ?_, ?_⟩
      · intro ht
        exact ListCorr.cons ((hbcorr ht)) (hrcorr ht)
      · intro hf
        subst hf
        have h1 : v = w := hbeq rfl
        have h2 : vs' = ws := hreq rfl
        rw [h1, h2]

/-- Expression evaluation under fixed substitution. -/
theorem fixedExpr_eval_corr {env : Ident → Option Fixed} {s : Store}
    (hfix : FixedStoreOK env s) (allowSet : Bool) (e : Expr) {v : Value}
    (hv : Expr.eval s e = some v) :
    ∃ w, Expr.eval s (fixedExpr env allowSet e) = some w ∧
      (allowSet = true → ArgCorr v w) ∧
      (allowSet = false → v = w) := by
  cases e with
  | basic b =>
      obtain ⟨w, hw, hbcorr, hbeq⟩ := fixedBasic_eval_corr hfix allowSet b hv
      refine ⟨w, ?_, ?_, ?_⟩
      · simpa [fixedExpr, Expr.eval] using hw
      · intro ht
        exact argCorr_of_valueCorr (hbcorr ht)
      · intro hf
        exact hbeq hf
  | array es =>
      simp only [Expr.eval] at hv
      cases hvs : es.mapM (BasicExpr.eval s) with
      | none => rw [hvs] at hv; simp at hv
      | some vs =>
          rw [hvs] at hv
          have hvarr : v = .array vs := by simpa using hv.symm
          subst hvarr
          obtain ⟨ws, hws, hrcorr, hreq⟩ :=
            fixedBasic_mapM_corr hfix allowSet es hvs
          refine ⟨.array ws, ?_, ?_, ?_⟩
          · simp [fixedExpr, Expr.eval, mapM_map_eq, hws]
          · intro ht
            exact hrcorr ht
          · intro hf
            have hEq : vs = ws := hreq hf
            subst hEq
            rfl

/-- Reverse of `fixedBasic_eval_corr`: evaluating the substituted expression
    determines an evaluation of the original expression, with the same
    correspondence. -/
theorem fixedBasic_eval_corr_rev {env : Ident → Option Fixed} {s : Store}
    (hfix : FixedStoreOK env s) (allowSet : Bool) (b : BasicExpr) {w : Value}
    (hw : BasicExpr.eval s (fixedBasic env allowSet b) = some w) :
    ∃ v, BasicExpr.eval s b = some v ∧
      (allowSet = true → ValueCorr v w) ∧
      (allowSet = false → v = w) := by
  cases b with
  | lit l =>
      refine ⟨l.denote, ?_, ?_, ?_⟩
      · rfl
      · intro _
        have hw' : w = l.denote := by
          simpa [fixedBasic, BasicExpr.eval] using hw.symm
        rw [hw']
        exact ValueCorr.eq _
      · intro _
        simpa [fixedBasic, BasicExpr.eval] using hw
  | ident x =>
      unfold fixedBasic at hw
      cases hx : env x with
      | none =>
          refine ⟨w, ?_, ?_, ?_⟩
          · simpa [hx, BasicExpr.eval] using hw
          · intro _; exact ValueCorr.eq _
          · intro _; rfl
      | some f =>
          obtain ⟨v0, hv0, hcorr⟩ := hfix x f hx
          cases f with
          | int i =>
              have hw' : w = .int i := by
                simpa [hx, BasicExpr.eval, Fixed.literal, BasicLiteral.denote] using hw.symm
              refine ⟨v0, ?_, ?_, ?_⟩
              · simpa [BasicExpr.eval, hv0]
              · intro _; rw [hw', hcorr]; exact ValueCorr.eq _
              · intro _; rw [hcorr, hw']
          | bool b0 =>
              have hw' : w = .bool b0 := by
                simpa [hx, BasicExpr.eval, Fixed.literal, BasicLiteral.denote] using hw.symm
              refine ⟨v0, ?_, ?_, ?_⟩
              · simpa [BasicExpr.eval, hv0]
              · intro _; rw [hw', hcorr]; exact ValueCorr.eq _
              · intro _; rw [hcorr, hw']
          | set sl =>
              by_cases ha : allowSet
              · subst ha
                have hw' : w = .setOfInt sl.denote := by
                  simpa [hx, BasicExpr.eval, Fixed.literal, BasicLiteral.denote] using hw.symm
                refine ⟨v0, ?_, ?_, ?_⟩
                · simpa [BasicExpr.eval, hv0]
                · intro _
                  rw [hw']
                  exact ValueCorr.semEq (semEq_sym' (by simpa [FixedCorr] using hcorr))
                · intro hfalse; contradiction
              · have hwv : w = v0 := by
                  simpa [hx, ha, BasicExpr.eval, hv0] using hw.symm
                refine ⟨v0, ?_, ?_, ?_⟩
                · simpa [BasicExpr.eval, hv0]
                · intro htrue; contradiction
                · intro _; exact hwv.symm

/-- List-level reverse of `fixedBasic_mapM_corr`. -/
theorem fixedBasic_mapM_corr_rev {env : Ident → Option Fixed} {s : Store}
    (hfix : FixedStoreOK env s) (allowSet : Bool) :
    ∀ (es : List BasicExpr) {ws : List Value},
      es.mapM (BasicExpr.eval s ∘ fixedBasic env allowSet) = some ws →
      ∃ vs, es.mapM (BasicExpr.eval s) = some vs ∧
        (allowSet = true → ListCorr vs ws) ∧
        (allowSet = false → vs = ws) := by
  intro es
  induction es with
  | nil =>
      intro ws hw
      have hws : ws = [] := by simpa [List.mapM_nil] using hw.symm
      subst hws
      exact ⟨[], rfl, fun _ => ListCorr.nil, fun _ => rfl⟩
  | cons b rest ih =>
      intro ws hw
      obtain ⟨w, ws', hb, hrest, rfl⟩ := mapM_cons_inv hw
      obtain ⟨v, hv, hbcorr, hbeq⟩ := fixedBasic_eval_corr_rev hfix allowSet b hb
      obtain ⟨vs, hvs, hrcorr, hreq⟩ := ih hrest
      refine ⟨v :: vs, mapM_cons_some hv hvs, ?_, ?_⟩
      · intro ht
        exact ListCorr.cons (hbcorr ht) (hrcorr ht)
      · intro hf
        subst hf
        have h1 : v = w := hbeq rfl
        have h2 : vs = ws' := hreq rfl
        rw [h1, h2]

/-- Reverse of `fixedExpr_eval_corr`. -/
theorem fixedExpr_eval_corr_rev {env : Ident → Option Fixed} {s : Store}
    (hfix : FixedStoreOK env s) (allowSet : Bool) (e : Expr) {w : Value}
    (hw : Expr.eval s (fixedExpr env allowSet e) = some w) :
    ∃ v, Expr.eval s e = some v ∧
      (allowSet = true → ArgCorr v w) ∧
      (allowSet = false → v = w) := by
  cases e with
  | basic b =>
      obtain ⟨v, hv, hbcorr, hbeq⟩ := fixedBasic_eval_corr_rev hfix allowSet b hw
      refine ⟨v, ?_, ?_, ?_⟩
      · simpa [fixedExpr, Expr.eval] using hv
      · intro ht
        exact argCorr_of_valueCorr (hbcorr ht)
      · intro hf
        exact hbeq hf
  | array es =>
      simp only [fixedExpr, Expr.eval] at hw
      rw [mapM_map_eq es] at hw
      cases hws : es.mapM (fun a => BasicExpr.eval s (fixedBasic env allowSet a)) with
      | none => rw [hws] at hw; simp at hw
      | some ws =>
          rw [hws] at hw
          have hwarr : w = .array ws := by simpa using hw.symm
          subst hwarr
          have hws' : es.mapM (BasicExpr.eval s ∘ fixedBasic env allowSet) = some ws := by
            simpa [Function.comp_def] using hws
          obtain ⟨vs, hvs, hrcorr, hreq⟩ :=
            fixedBasic_mapM_corr_rev hfix allowSet es hws' 
          refine ⟨.array vs, ?_, ?_, ?_⟩
          · simp [Expr.eval, hvs]
          · intro ht
            exact hrcorr ht
          · intro hf
            have hEq : vs = ws := hreq hf
            subst hEq
            rfl

/-- List-level forward correspondence for expression arguments. -/
theorem fixedExprList_corr {env : Ident → Option Fixed} {s : Store}
    (hfix : FixedStoreOK env s) (allowSet : Bool) :
    ∀ (es : List Expr) {vs : List Value},
      es.mapM (Expr.eval s) = some vs →
      ∃ ws, es.mapM (Expr.eval s ∘ fixedExpr env allowSet) = some ws ∧
        (allowSet = true → Forall2 ArgCorr vs ws) ∧
        (allowSet = false → vs = ws) := by
  intro es
  induction es with
  | nil =>
      intro vs hv
      have hvs : vs = [] := by simpa [List.mapM_nil] using hv.symm
      subst hvs
      exact ⟨[], rfl, fun _ => trivial, fun _ => rfl⟩
  | cons e rest ih =>
      intro vs hv
      obtain ⟨v, vs', he, hrest, rfl⟩ := mapM_cons_inv hv
      obtain ⟨w, hw, hecorr, heeq⟩ := fixedExpr_eval_corr hfix allowSet e he
      obtain ⟨ws, hws, hrcorr, hreq⟩ := ih hrest
      refine ⟨w :: ws, mapM_cons_some hw hws, ?_, ?_⟩
      · intro ht
        exact ⟨hecorr ht, hrcorr ht⟩
      · intro hf
        subst hf
        have h1 : v = w := heeq rfl
        have h2 : vs' = ws := hreq rfl
        rw [h1, h2]

/-- List-level reverse correspondence for expression arguments. -/
theorem fixedExprList_corr_rev {env : Ident → Option Fixed} {s : Store}
    (hfix : FixedStoreOK env s) (allowSet : Bool) :
    ∀ (es : List Expr) {ws : List Value},
      es.mapM (Expr.eval s ∘ fixedExpr env allowSet) = some ws →
      ∃ vs, es.mapM (Expr.eval s) = some vs ∧
        (allowSet = true → Forall2 ArgCorr vs ws) ∧
        (allowSet = false → vs = ws) := by
  intro es
  induction es with
  | nil =>
      intro ws hw
      have hws : ws = [] := by simpa [List.mapM_nil] using hw.symm
      subst hws
      exact ⟨[], rfl, fun _ => trivial, fun _ => rfl⟩
  | cons e rest ih =>
      intro ws hw
      obtain ⟨w, ws', he, hrest, rfl⟩ := mapM_cons_inv hw
      obtain ⟨v, hv, hecorr, heeq⟩ := fixedExpr_eval_corr_rev hfix allowSet e he
      obtain ⟨vs, hvs, hrcorr, hreq⟩ := ih hrest
      refine ⟨v :: vs, mapM_cons_some hv hvs, ?_, ?_⟩
      · intro ht
        exact ⟨hecorr ht, hrcorr ht⟩
      · intro hf
        subst hf
        have h1 : v = w := heeq rfl
        have h2 : vs = ws' := hreq rfl
        rw [h1, h2]

/-- Every extensional set name is a checkable standard-library name. -/
theorem setExtensionalNames_subset_checkable :
    setExtensionalNames.all
      (fun n => LeanFzn.Semantics.Evaluation.checkableNames.contains n) = true := by
  decide

/-- Extensional set names are outside the global-constraint families, so
    their interpretation is the standard one. -/
theorem setExtensionalNames_not_global {n : String}
    (h : n ∈ setExtensionalNames) : n ∉ globalsNames := by
  apply std_name_not_global
  have hc := (List.all_eq_true.mp setExtensionalNames_subset_checkable) n h
  exact List.contains_iff_mem.mp hc

/-- The full interpretation of an extensional set predicate is invariant
    under `ArgCorr`-related argument lists. -/
theorem fullInterp_setExtensional_congr {n : String}
    (hn : n ∈ setExtensionalNames) (args args' : List Value)
    (h : Forall2 ArgCorr args args') :
    fullInterp (Ident.mk n) args ↔ fullInterp (Ident.mk n) args' := by
  have hng : n ∉ globalsNames := setExtensionalNames_not_global hn
  rw [fullInterp_std_of_not_mem hng, fullInterp_std_of_not_mem hng]
  exact stdInterp_extensional_congr
    (by simpa [setExtensionalB, List.contains_iff_mem] using hn) args args' h

/-- Fixed substitution preserves the truth of one constraint, in both
    directions.  Outside the extensional set predicates the substitution
    is exact; inside them it is semantically sound by congruence of
    `stdInterp`. -/
theorem fixedConstraintWith_holds_iff {env : Ident → Option Fixed} {s : Store}
    (hfix : FixedStoreOK env s) (c : ConstraintItem) :
    c.Holds fullInterp s ↔ (fixedConstraintWith env c).Holds fullInterp s := by
  unfold ConstraintItem.Holds
  constructor
  · rintro ⟨args, hargs, hpred⟩
    obtain ⟨ws, hws, hcorr, heq⟩ :=
      fixedExprList_corr hfix (setExtensionalB c.name.name) c.args hargs
    refine ⟨ws, ?_, ?_⟩
    · simpa [fixedConstraintWith, mapM_map_eq] using hws
    · by_cases hset : setExtensionalB c.name.name = true
      · have hn : c.name.name ∈ setExtensionalNames := by
          simpa [setExtensionalB, List.contains_iff_mem] using hset
        exact (fullInterp_setExtensional_congr hn args ws (hcorr hset)).mp hpred
      · have hfalse : setExtensionalB c.name.name = false := by
          cases hb : setExtensionalB c.name.name with
          | false => rfl
          | true => exact absurd hb hset
        have hArgs : args = ws := heq hfalse
        rw [hArgs] at hpred
        simpa [fixedConstraintWith] using hpred
  · rintro ⟨ws, hws, hpred⟩
    obtain ⟨args, hargs, hcorr, heq⟩ :=
      fixedExprList_corr_rev hfix (setExtensionalB c.name.name) c.args
        (by simpa [fixedConstraintWith, mapM_map_eq] using hws)
    refine ⟨args, hargs, ?_⟩
    by_cases hset : setExtensionalB c.name.name = true
    · have hn : c.name.name ∈ setExtensionalNames := by
        simpa [setExtensionalB, List.contains_iff_mem] using hset
      exact (fullInterp_setExtensional_congr hn args ws (hcorr hset)).mpr hpred
    · have hfalse : setExtensionalB c.name.name = false := by
        cases hb : setExtensionalB c.name.name with
        | false => rfl
        | true => exact absurd hb hset
      have hArgs : args = ws := heq hfalse
      rw [← hArgs] at hpred
      simpa [fixedConstraintWith] using hpred

/-- The actual constraint rewrite preserves truth in both directions: a
    ground constraint uses the full environment, a non-ground one only
    substitutes fixed set values. -/
theorem fixedConstraint_holds_iff {env : Ident → Option Fixed} {s : Store}
    (hfix : FixedStoreOK env s) (c : ConstraintItem) :
    c.Holds fullInterp s ↔ (fixedConstraint env c).Holds fullInterp s := by
  by_cases hg : fixedGroundConstraint env c = true
  · simpa [fixedConstraint, fixedConstraintEnv, hg] using
      fixedConstraintWith_holds_iff hfix c
  · simpa [fixedConstraint, fixedConstraintEnv, hg] using
      fixedConstraintWith_holds_iff (fixedStoreOK_setOnly hfix) c

/-! ## The fixed environment and generated set constraints -/

/-- Classification of a declaration recognized as fixed. -/
theorem fixedDeclValue_spec {d : VarDeclItem} {f : Fixed}
    (h : fixedDeclValue d = some f) :
    (∃ ty n anns i, d = .basic ty n anns (some (.lit (.int i))) ∧
        ty.base = .int ∧ f = .int i) ∨
    (∃ ty n anns b, d = .basic ty n anns (some (.lit (.bool b))) ∧
        ty.base = .bool ∧ f = .bool b) ∨
    (∃ ty n anns sl, d = .basic ty n anns (some (.lit (.set sl))) ∧
        ty.base = .setOfInt ∧ f = .set sl) ∨
    (∃ lo hi n anns init,
        d = .basic (.intRange lo hi) n anns init ∧ lo = hi ∧ f = .int lo) := by
  cases d with
  | array ty n anns es => simp [fixedDeclValue] at h
  | basic ty n anns init =>
      cases init with
      | none =>
          cases ty with
          | par bt => simp [fixedDeclValue] at h
          | intSet xs => simp [fixedDeclValue] at h
          | setOfIntRange lo hi => simp [fixedDeclValue] at h
          | setOfIntSet xs => simp [fixedDeclValue] at h
          | intRange lo hi =>
              simp [fixedDeclValue] at h
              obtain ⟨hlo, hf⟩ := h
              exact Or.inr (Or.inr (Or.inr
                ⟨lo, hi, n, anns, none, rfl, hlo, hf.symm⟩))
      | some e =>
          cases e with
          | lit l =>
              cases l with
              | int i =>
                  by_cases hb : ty.base = .int
                  · simp [fixedDeclValue, hb] at h
                    exact Or.inl ⟨ty, n, anns, i, rfl, hb, h.symm⟩
                  · simp [fixedDeclValue, hb] at h
              | bool b0 =>
                  by_cases hb : ty.base = .bool
                  · simp [fixedDeclValue, hb] at h
                    exact Or.inr (Or.inl ⟨ty, n, anns, b0, rfl, hb, h.symm⟩)
                  · simp [fixedDeclValue, hb] at h
              | set sl =>
                  by_cases hb : ty.base = .setOfInt
                  · simp [fixedDeclValue, hb] at h
                    exact Or.inr (Or.inr (Or.inl
                      ⟨ty, n, anns, sl, rfl, hb, h.symm⟩))
                  · simp [fixedDeclValue, hb] at h
          | ident x =>
              cases ty with
              | intRange lo hi =>
                  simp [fixedDeclValue] at h
                  obtain ⟨hlo, hf⟩ := h
                  exact Or.inr (Or.inr (Or.inr
                    ⟨lo, hi, n, anns, some (.ident x), rfl, hlo, hf.symm⟩))
              | par bt => simp [fixedDeclValue] at h
              | intSet xs => simp [fixedDeclValue] at h
              | setOfIntRange lo hi => simp [fixedDeclValue] at h
              | setOfIntSet xs => simp [fixedDeclValue] at h

/-- The name in a `fixedEntry` pair is the declaration's name. -/
theorem fixedEntry_fst {d : VarDeclItem} {en : Ident} {g : Fixed}
    (h : fixedEntry d = some (en, g)) : en = d.name := by
  cases d with
  | basic ty n anns init =>
      cases init with
      | none => simp [fixedEntry] at h; exact h.2.symm
      | some e =>
          cases e with
          | lit l =>
              cases l with
              | int i => simp [fixedEntry] at h; exact h.2.symm
              | bool b => simp [fixedEntry] at h; exact h.2.symm
              | set sl => simp [fixedEntry] at h; exact h.2.symm
          | ident x => simp [fixedEntry] at h; exact h.2.symm
  | array ty n anns es => simp [fixedEntry] at h; exact h.2.symm

/-- The filtered fixed environment of a name-unique list finds any
    contributing declaration. -/
theorem lookupIdent_filterMap_fixedEntry {l : List VarDeclItem}
    {d : VarDeclItem} {f : Fixed}
    (hnu : (l.map VarDeclItem.name).Nodup) (hd : d ∈ l)
    (hf : fixedEntry d = some (d.name, f)) :
    lookupIdent d.name (l.filterMap fixedEntry) = some f := by
  induction l with
  | nil => cases hd
  | cons e es ih =>
      rw [List.map_cons, List.nodup_cons] at hnu
      rcases List.mem_cons.mp hd with rfl | htl
      · simp [hf, lookupIdent]
      · have hne : e.name ≠ d.name := by
          intro heq
          exact hnu.1 (List.mem_map.mpr ⟨d, htl, heq.symm⟩)
        cases he : fixedEntry e with
        | none => simp [he]; exact ih hnu.2 htl
        | some pair =>
            obtain ⟨en, g⟩ := pair
            have hen : en = e.name := fixedEntry_fst he
            have hne2 : (d.name).name ≠ en.name := by
              intro heq
              have h1 : d.name = en := ident_eq_of_name heq
              rw [hen] at h1
              exact hne h1.symm
            rw [List.filterMap_cons_some he, lookupIdent_cons_ne hne2]
            exact ih hnu.2 htl

/-- A declaration contributing a fixed value is found by `fixedEnv`,
    provided variable names are distinct. -/
theorem fixedEnv_of_mem {m : Model} {d : VarDeclItem} {f : Fixed}
    (hnu : (m.variables.map VarDeclItem.name).Nodup)
    (hd : d ∈ m.variables) (hf : fixedEntry d = some (d.name, f)) :
    fixedEnv m d.name = some f := by
  unfold fixedEnv
  exact lookupIdent_filterMap_fixedEntry hnu hd hf

/-- A literal integer initializer forces the stored value. -/
theorem initializerHolds_int_lit {s : Store} {ty : BasicVarType}
    {n : Ident} {anns : List Annotation} {i : Int}
    (h : (VarDeclItem.basic ty n anns (some (.lit (.int i)))).initializerHolds s) :
    ∃ v, s n = some v ∧ v = .int i := by
  obtain ⟨val, val', hev, hstore, hsem⟩ := h
  have hval : val = .int i := by
    simpa [BasicExpr.eval, BasicLiteral.denote] using hev.symm
  subst hval
  cases val' with
  | bool b => simp [Value.SemEq] at hsem
  | int k =>
      exact ⟨.int k, hstore, by simpa [FixedCorr] using hsem.symm⟩
  | setOfInt sv => simp [Value.SemEq] at hsem
  | array xs => simp [Value.SemEq] at hsem

/-- A literal Boolean initializer forces the stored value. -/
theorem initializerHolds_bool_lit {s : Store} {ty : BasicVarType}
    {n : Ident} {anns : List Annotation} {b : Bool}
    (h : (VarDeclItem.basic ty n anns (some (.lit (.bool b)))).initializerHolds s) :
    ∃ v, s n = some v ∧ v = .bool b := by
  obtain ⟨val, val', hev, hstore, hsem⟩ := h
  have hval : val = .bool b := by
    simpa [BasicExpr.eval, BasicLiteral.denote] using hev.symm
  subst hval
  cases val' with
  | bool b0 =>
      exact ⟨.bool b0, hstore, by simpa [Value.SemEq] using hsem.symm⟩
  | int k => simp [Value.SemEq] at hsem
  | setOfInt sv => simp [Value.SemEq] at hsem
  | array xs => simp [Value.SemEq] at hsem

/-- A literal set initializer forces the stored value up to set equality. -/
theorem initializerHolds_set_lit {s : Store} {ty : BasicVarType}
    {n : Ident} {anns : List Annotation} {sl : SetLiteral}
    (h : (VarDeclItem.basic ty n anns (some (.lit (.set sl)))).initializerHolds s) :
    ∃ v, s n = some v ∧ Value.SemEq (.setOfInt sl.denote) v := by
  obtain ⟨val, val', hev, hstore, hsem⟩ := h
  have hval : val = .setOfInt sl.denote := by
    simpa [BasicExpr.eval, BasicLiteral.denote] using hev.symm
  subst hval
  exact ⟨val', hstore, hsem⟩

/-- A singleton integer interval domain forces the stored value. -/
theorem varDomainOK_intRange {s : Store} {lo hi : Int} {n : Ident}
    {anns : List Annotation} {init : Option BasicExpr}
    (h : varDomainOK s (.basic (.intRange lo hi) n anns init)) (hlo : lo = hi) :
    ∃ v, s n = some v ∧ v = .int lo := by
  obtain ⟨v, hstore, hv⟩ := h
  cases v with
  | int k =>
      simp [BasicVarType.contains] at hv
      refine ⟨.int k, hstore, ?_⟩
      congr 1
      omega
  | bool b => simp [BasicVarType.contains] at hv
  | setOfInt sv => simp [BasicVarType.contains] at hv
  | array xs => simp [BasicVarType.contains] at hv

/-- The generated set-definition constraint holds for a store related to
    the fixed set literal. -/
theorem setFixedConstraint_holds {s : Store} {n : Ident} {sl : SetLiteral}
    {v : Value} (hstore : s n = some v)
    (hcorr : Value.SemEq (.setOfInt sl.denote) v) :
    (setFixedConstraint n sl).Holds fullInterp s := by
  cases v with
  | setOfInt sv =>
      refine ⟨[.int 1, .array [.setOfInt sl.denote], .setOfInt sv], ?_, ?_⟩
      · simp [setFixedConstraint, Expr.eval, BasicExpr.eval, BasicLiteral.denote, hstore]
      · rw [setFixedConstraint, fullInterp_array_var_set_element]
        simp only [stdInterp, valuesGet1]
        exact hcorr
  | bool b => simp [Value.SemEq] at hcorr
  | int i => simp [Value.SemEq] at hcorr
  | array xs => simp [Value.SemEq] at hcorr

/-- Inversion of the generated set-definition constraint. -/
theorem setFixedConstraint_holds_inv {s : Store} {n : Ident} {sl : SetLiteral}
    (h : (setFixedConstraint n sl).Holds fullInterp s) :
    ∃ v, s n = some v ∧ Value.SemEq (.setOfInt sl.denote) v := by
  have hinv := arrayVarSetElement_holds_inv (s := s)
    (i := .lit (.int 1)) (es := [.lit (.set sl)]) (T := n.name) (anns := [])
    (by simpa [setFixedConstraint] using h)
  obtain ⟨ii, xs, svT, hi, hxs, hstore, sv, hget, hmem⟩ := hinv
  have hii : ii = 1 := by
    simpa [BasicExpr.eval, BasicLiteral.denote] using hi.symm
  have hxs' : xs = [.setOfInt sl.denote] := by
    simpa [BasicExpr.eval, BasicLiteral.denote] using hxs.symm
  subst hxs'
  subst hii
  have hsv : sv = sl.denote := by
    simpa [valuesGet1] using hget.symm
  rw [hsv] at hmem
  refine ⟨.setOfInt svT, ?_, ?_⟩
  · simpa using hstore
  · simpa [Value.SemEq] using hmem

/-! ## The fixed store, from either side -/

/-- The domain condition is unchanged by `fixedDecl` (only the initializer
    field may change). -/
theorem fixedDecl_fst_varDomainOK_iff (s : Store) (d : VarDeclItem) :
    varDomainOK s (fixedDecl d).1 ↔ varDomainOK s d := by
  cases d with
  | array ty n anns es => simp [fixedDecl]
  | basic ty n anns init =>
      cases init with
      | none => simp [fixedDecl]
      | some e =>
          cases e with
          | lit l =>
              cases l with
              | int i => simp [fixedDecl]
              | bool b => simp [fixedDecl]
              | set sl =>
                  by_cases h : ty.base = .setOfInt
                  · simp [fixedDecl, h]; rfl
                  · simp [fixedDecl, h]
          | ident x => simp [fixedDecl]



/-- Value correspondence of one fixed declaration, derived from an
    initializer or a singleton interval domain. -/
theorem fixedCorr_of_source_value {d : VarDeclItem} {s : Store} {f : Fixed}
    (hf : fixedDeclValue d = some f)
    (hdom : varDomainOK s d) (hinit : d.initializerHolds s) :
    ∃ v, s d.name = some v ∧ FixedCorr f v := by
  rcases fixedDeclValue_spec hf with
    ⟨ty, n, anns, i, hd, hty, rfl⟩ |
    ⟨ty, n, anns, b, hd, hty, rfl⟩ |
    ⟨ty, n, anns, sl, hd, hty, rfl⟩ |
    ⟨lo, hi, n, anns, init, hd, hlo, rfl⟩
  · subst hd
    exact initializerHolds_int_lit hinit
  · subst hd
    exact initializerHolds_bool_lit hinit
  · subst hd
    exact initializerHolds_set_lit hinit
  · subst hd
    exact varDomainOK_intRange hdom hlo

/-- A source solution determines the fixed environment. -/
theorem fixedStoreOK_of_source {m : Model} {s : Store}
    (hnu : (m.variables.map VarDeclItem.name).Nodup)
    (hsat : SatisfiesDyn fullInterp m s) :
    FixedStoreOK (fixedEnv m) s := by
  rintro x f hx
  obtain ⟨y, hy, hyname⟩ := lookupIdent_inv_mem x _ f hx
  obtain ⟨d, hd, hdmap⟩ := List.mem_filterMap.mp hy
  have hy_eq : y = d.name := fixedEntry_fst hdmap
  have hx_eq : d.name = x := by
    apply ident_eq_of_name
    rw [show d.name.name = y.name from congrArg Ident.name hy_eq.symm, hyname]
  have hf : fixedDeclValue d = some f := by
    cases hv : fixedDeclValue d with
    | none => rw [fixedEntry, hv] at hdmap; simp at hdmap
    | some g =>
        rw [fixedEntry, hv] at hdmap
        have hpair : (d.name, g) = (y, f) := Option.some.inj hdmap
        have hgf : g = f := congrArg Prod.snd hpair
        rw [hgf]
  have hsatOK := (satisfiesDyn_iff_varDomainOK fullInterp m s).mp hsat
  have hdom : varDomainOK s d := hsatOK.2.1 d hd
  have hinit : d.initializerHolds s := hsatOK.2.2 d hd
  obtain ⟨v, hv, hcorr⟩ := fixedCorr_of_source_value hf hdom hinit
  exact ⟨v, by rw [← hx_eq]; exact hv, hcorr⟩

/-- A target solution determines the same fixed environment: scalar
    initializers survive, and set declarations are pinned by the
    generated defining constraint. -/
theorem fixedStoreOK_of_target {m : Model} {s : Store}
    (hsat : SatisfiesDyn fullInterp (fixedModel m) s) :
    FixedStoreOK (fixedEnv m) s := by
  rintro x f hx
  obtain ⟨y, hy, hyname⟩ := lookupIdent_inv_mem x _ f hx
  obtain ⟨d, hd, hdmap⟩ := List.mem_filterMap.mp hy
  have hy_eq : y = d.name := fixedEntry_fst hdmap
  have hx_eq : d.name = x := by
    apply ident_eq_of_name
    rw [show d.name.name = y.name from congrArg Ident.name hy_eq.symm, hyname]
  have hf : fixedDeclValue d = some f := by
    cases hv : fixedDeclValue d with
    | none => rw [fixedEntry, hv] at hdmap; simp at hdmap
    | some g =>
        rw [fixedEntry, hv] at hdmap
        have hpair : (d.name, g) = (y, f) := Option.some.inj hdmap
        have hgf : g = f := congrArg Prod.snd hpair
        rw [hgf]
  have hsatOK := (satisfiesDyn_iff_varDomainOK fullInterp (fixedModel m) s).mp hsat
  have hd' : (fixedDecl d).1 ∈ (fixedModel m).variables := by
    simp only [fixedModel]
    exact List.mem_map.mpr
      ⟨fixedDecl d, List.mem_map.mpr ⟨d, hd, rfl⟩, rfl⟩
  have hdom' : varDomainOK s (fixedDecl d).1 := hsatOK.2.1 _ hd'
  have hinit' : (fixedDecl d).1.initializerHolds s := hsatOK.2.2 _ hd'
  rcases fixedDeclValue_spec hf with
    ⟨ty, n, anns, i, hdshape, hty, rfl⟩ |
    ⟨ty, n, anns, b, hdshape, hty, rfl⟩ |
    ⟨ty, n, anns, sl, hdshape, hty, rfl⟩ |
    ⟨lo, hi, n, anns, init, hdshape, hlo, rfl⟩
  · subst hdshape
    have hsame : (fixedDecl (.basic ty n anns (some (.lit (.int i))))).1 =
        .basic ty n anns (some (.lit (.int i))) := by simp [fixedDecl]
    rw [hsame] at hinit'
    obtain ⟨v, hv, hcorr⟩ := initializerHolds_int_lit hinit'
    exact ⟨v, by rw [← hx_eq]; exact hv, hcorr⟩
  · subst hdshape
    have hsame : (fixedDecl (.basic ty n anns (some (.lit (.bool b))))).1 =
        .basic ty n anns (some (.lit (.bool b))) := by simp [fixedDecl]
    rw [hsame] at hinit'
    obtain ⟨v, hv, hcorr⟩ := initializerHolds_bool_lit hinit'
    exact ⟨v, by rw [← hx_eq]; exact hv, hcorr⟩
  · subst hdshape
    have hdecl : fixedDecl (.basic ty n anns (some (.lit (.set sl)))) =
        (.basic ty n anns none, [setFixedConstraint n sl]) := by
      simp [fixedDecl, hty]
    have hgen_mem : setFixedConstraint n sl ∈ (fixedModel m).constraints := by
      simp only [fixedModel]
      refine List.mem_append.mpr (Or.inr ?_)
      refine List.mem_flatMap.mpr
        ⟨fixedDecl (.basic ty n anns (some (.lit (.set sl)))),
          List.mem_map.mpr ⟨_, hd, rfl⟩, ?_⟩
      rw [hdecl]
      exact List.mem_singleton.mpr rfl
    obtain ⟨v, hv, hcorr⟩ := setFixedConstraint_holds_inv (hsat.1 _ hgen_mem)
    exact ⟨v, by rw [← hx_eq]; exact hv, hcorr⟩
  · subst hdshape
    have hdomd : varDomainOK s (.basic (.intRange lo hi) n anns init) :=
      (fixedDecl_fst_varDomainOK_iff s _).mp hdom'
    obtain ⟨v, hv, hcorr⟩ := varDomainOK_intRange hdomd hlo
    exact ⟨v, by rw [← hx_eq]; exact hv, hcorr⟩

/-! ## Static preservation -/

theorem fixedDecl_fst_name (d : VarDeclItem) : (fixedDecl d).1.name = d.name := by
  cases d with
  | array ty n anns es => simp [fixedDecl]
  | basic ty n anns init =>
      cases init with
      | none => simp [fixedDecl]
      | some e =>
          cases e with
          | lit l =>
              cases l with
              | int i => simp [fixedDecl]
              | bool b => simp [fixedDecl]
              | set sl =>
                  by_cases h : ty.base = .setOfInt
                  · simp [fixedDecl, h]; rfl
                  · simp [fixedDecl, h]
          | ident x => simp [fixedDecl]

theorem fixedDecl_fst_type (d : VarDeclItem) : (fixedDecl d).1.type = d.type := by
  cases d with
  | array ty n anns es => simp [fixedDecl]
  | basic ty n anns init =>
      cases init with
      | none => simp [fixedDecl]
      | some e =>
          cases e with
          | lit l =>
              cases l with
              | int i => simp [fixedDecl]
              | bool b => simp [fixedDecl]
              | set sl =>
                  by_cases h : ty.base = .setOfInt
                  · simp [fixedDecl, h]; rfl
                  · simp [fixedDecl, h]
          | ident x => simp [fixedDecl]

theorem fixedDecl_fst_shapeValue (d : VarDeclItem) :
    (fixedDecl d).1.shapeValue = d.shapeValue := by
  cases d with
  | array ty n anns es => simp [fixedDecl]
  | basic ty n anns init =>
      cases init with
      | none => simp [fixedDecl]
      | some e =>
          cases e with
          | lit l =>
              cases l with
              | int i => simp [fixedDecl]
              | bool b => simp [fixedDecl]
              | set sl =>
                  by_cases h : ty.base = .setOfInt
                  · simp [fixedDecl, h]; rfl
                  · simp [fixedDecl, h]
          | ident x => simp [fixedDecl]

theorem fixedModel_variables_static (m : Model) :
    (fixedModel m).variables.map (fun d => (d.name, (d.type, true))) =
      m.variables.map (fun d => (d.name, (d.type, true))) := by
  simp only [fixedModel]
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro d _
  simp [Function.comp_def, fixedDecl_fst_name, fixedDecl_fst_type]

theorem staticEnv_fixed (m : Model) :
    (fixedModel m).staticEnv = m.staticEnv := by
  unfold Model.staticEnv
  rw [show (fixedModel m).parameters = m.parameters from rfl,
    fixedModel_variables_static]

theorem shapeStore_fixed (m : Model) :
    (fixedModel m).shapeStore = m.shapeStore := by
  apply Model.shapeStore_eq_of (m := m) (m' := fixedModel m)
  · rfl
  · rw [show (fixedModel m).variables =
        (m.variables.map fixedDecl).map Prod.fst from rfl, List.map_map, List.map_map]
    apply List.map_congr_left
    intro d _
    exact Prod.ext (fixedDecl_fst_name d) (fixedDecl_fst_shapeValue d)

/-! ## Model-level equivalence -/

theorem fixedModel_variables_mem {m : Model} {d' : VarDeclItem} :
    d' ∈ (fixedModel m).variables ↔
      ∃ d ∈ m.variables, d' = (fixedDecl d).1 := by
  simp only [fixedModel]
  constructor
  · intro h
    obtain ⟨fd, hfd, rfl⟩ := List.mem_map.mp h
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hfd
    exact ⟨d, hd, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact List.mem_map.mpr
      ⟨fixedDecl d, List.mem_map.mpr ⟨d, hd, rfl⟩, rfl⟩

theorem fixedModel_constraints_mem {m : Model} {c' : ConstraintItem} :
    c' ∈ (fixedModel m).constraints ↔
      (∃ c ∈ m.constraints, c' = fixedConstraint (fixedEnv m) c) ∨
      (∃ d ∈ m.variables, c' ∈ (fixedDecl d).2) := by
  simp only [fixedModel]
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
      exact Or.inl ⟨c, hc, rfl⟩
    · obtain ⟨fd, hfd, hcgen⟩ := List.mem_flatMap.mp h
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hfd
      exact Or.inr ⟨d, hd, hcgen⟩
  · rintro (⟨c, hc, rfl⟩ | ⟨d, hd, hgen⟩)
    · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨c, hc, rfl⟩))
    · exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
        ⟨fixedDecl d, List.mem_map.mpr ⟨d, hd, rfl⟩, hgen⟩))

theorem fixedDecl_initializer_fwd {s : Store} (d : VarDeclItem) :
    d.initializerHolds s → (fixedDecl d).1.initializerHolds s := by
  cases d with
  | array ty n anns es => intro h; simpa [fixedDecl] using h
  | basic ty n anns init =>
      cases init with
      | none => intro h; simpa [fixedDecl] using h
      | some e =>
          cases e with
          | lit l =>
              cases l with
              | int i => intro h; simpa [fixedDecl] using h
              | bool b => intro h; simpa [fixedDecl] using h
              | set sl =>
                  by_cases hb : ty.base = .setOfInt
                  · intro _
                    simp [fixedDecl, hb, VarDeclItem.initializerHolds]
                  · intro h; simpa [fixedDecl, hb] using h
          | ident x => intro h; simpa [fixedDecl] using h

/-- Fixed-variable substitution preserves dynamic satisfaction in both
    directions, provided the store gives every fixed variable its literal
    value and variable names are distinct. -/
theorem fixed_satisfiesDyn {m : Model} {s : Store}
    (hnu : (m.variables.map VarDeclItem.name).Nodup)
    (hfix : FixedStoreOK (fixedEnv m) s) :
    SatisfiesDyn fullInterp m s ↔
      SatisfiesDyn fullInterp (fixedModel m) s := by
  rw [satisfiesDyn_iff_varDomainOK, satisfiesDyn_iff_varDomainOK]
  constructor
  · rintro ⟨hcons, hvars, hinit⟩
    refine ⟨?_, ?_, ?_⟩
    · intro c' hc'
      rcases (fixedModel_constraints_mem).mp hc' with
        ⟨c, hc, rfl⟩ | ⟨d, hd, hgen⟩
      · exact (fixedConstraint_holds_iff hfix c).mp (hcons c hc)
      · cases d with
        | array ty n anns es => simp [fixedDecl] at hgen
        | basic ty n anns init =>
            cases init with
            | none => simp [fixedDecl] at hgen
            | some e =>
                cases e with
                | lit l =>
                    cases l with
                    | int i => simp [fixedDecl] at hgen
                    | bool b => simp [fixedDecl] at hgen
                    | set sl =>
                        by_cases hb : ty.base = .setOfInt
                        · have hgen' : c' = setFixedConstraint n sl := by
                            simpa [fixedDecl, hb] using hgen
                          subst hgen'
                          have hfentry : fixedEntry
                              (.basic ty n anns (some (.lit (.set sl)))) =
                              some (n, .set sl) := by
                            simp [fixedEntry, fixedDeclValue, hb]
                            rfl
                          have henv : fixedEnv m n = some (.set sl) :=
                            fixedEnv_of_mem hnu hd hfentry
                          obtain ⟨v, hv, hcorr⟩ := hfix n (.set sl) henv
                          exact setFixedConstraint_holds hv hcorr
                        · simp [fixedDecl, hb] at hgen
                | ident x => simp [fixedDecl] at hgen
    · intro d' hd'
      obtain ⟨d, hd, rfl⟩ := fixedModel_variables_mem.mp hd'
      exact (fixedDecl_fst_varDomainOK_iff s d).mpr (hvars d hd)
    · intro d' hd'
      obtain ⟨d, hd, rfl⟩ := fixedModel_variables_mem.mp hd'
      exact fixedDecl_initializer_fwd d (hinit d hd)
  · rintro ⟨hcons, hvars, hinit⟩
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      have hc' : fixedConstraint (fixedEnv m) c ∈ (fixedModel m).constraints :=
        fixedModel_constraints_mem.mpr (Or.inl ⟨c, hc, rfl⟩)
      exact (fixedConstraint_holds_iff hfix c).mpr (hcons _ hc')
    · intro d hd
      have hd' : (fixedDecl d).1 ∈ (fixedModel m).variables :=
        fixedModel_variables_mem.mpr ⟨d, hd, rfl⟩
      exact (fixedDecl_fst_varDomainOK_iff s d).mp (hvars _ hd')
    · intro d hd
      cases d with
      | array ty n anns es =>
          exact hinit _ (fixedModel_variables_mem.mpr ⟨_, hd, rfl⟩)
      | basic ty n anns init =>
          cases init with
          | none =>
              exact hinit _ (fixedModel_variables_mem.mpr ⟨_, hd, rfl⟩)
          | some e =>
              cases e with
              | lit l =>
                  cases l with
                  | int i =>
                      exact hinit _ (fixedModel_variables_mem.mpr ⟨_, hd, rfl⟩)
                  | bool b =>
                      exact hinit _ (fixedModel_variables_mem.mpr ⟨_, hd, rfl⟩)
                  | set sl =>
                      by_cases hb : ty.base = .setOfInt
                      · have hdecl : fixedDecl
                            (.basic ty n anns (some (.lit (.set sl)))) =
                            (.basic ty n anns none, [setFixedConstraint n sl]) := by
                          simp [fixedDecl, hb]
                        have hgen_mem : setFixedConstraint n sl ∈
                            (fixedModel m).constraints := by
                          apply fixedModel_constraints_mem.mpr
                          exact Or.inr ⟨_, hd, by rw [hdecl]; exact List.mem_singleton.mpr rfl⟩
                        obtain ⟨v, hv, hcorr⟩ :=
                          setFixedConstraint_holds_inv (hcons _ hgen_mem)
                        exact ⟨.setOfInt sl.denote, v, rfl, hv, hcorr⟩
                      · have hi' : (fixedDecl
                            (.basic ty n anns (some (.lit (.set sl))))).1.initializerHolds s :=
                          hinit _ (fixedModel_variables_mem.mpr ⟨_, hd, rfl⟩)
                        simpa [fixedDecl, hb] using hi'
              | ident x =>
                  exact hinit _ (fixedModel_variables_mem.mpr ⟨_, hd, rfl⟩)

theorem fixed_covers {m : Model} {s : Store}
    (hnu : (m.variables.map VarDeclItem.name).Nodup)
    (hsat : SatisfiesDyn fullInterp m s) :
    SatisfiesDyn fullInterp (fixedModel m) s :=
  (fixed_satisfiesDyn hnu (fixedStoreOK_of_source hnu hsat)).mp hsat

theorem fixed_exact {m : Model} {s : Store}
    (hnu : (m.variables.map VarDeclItem.name).Nodup)
    (hsat : SatisfiesDyn fullInterp (fixedModel m) s) :
    SatisfiesDyn fullInterp m s :=
  (fixed_satisfiesDyn hnu (fixedStoreOK_of_target hsat)).mpr hsat

/-! ## Static shape and type facts -/

/-- The base type of a fixed value. -/
def Fixed.base : Fixed → BaseType
  | .int _ => .int
  | .bool _ => .bool
  | .set _ => .setOfInt

theorem Fixed.literal_type (f : Fixed) : f.literal.type = f.base := by
  cases f <;> rfl

theorem fixedDeclValue_base {d : VarDeclItem} {f : Fixed}
    (hf : fixedDeclValue d = some f) :
    ∃ t, d.type = FznType.base t ∧ f.base = t := by
  rcases fixedDeclValue_spec hf with
    ⟨ty, n, anns, i, hd, hty, rfl⟩ |
    ⟨ty, n, anns, b, hd, hty, rfl⟩ |
    ⟨ty, n, anns, sl, hd, hty, rfl⟩ |
    ⟨lo, hi, n, anns, init, hd, hlo, rfl⟩
  · subst hd
    exact ⟨ty.base, rfl, by simp [Fixed.base, hty]⟩
  · subst hd
    exact ⟨ty.base, rfl, by simp [Fixed.base, hty]⟩
  · subst hd
    exact ⟨ty.base, rfl, by simp [Fixed.base, hty]⟩
  · subst hd
    exact ⟨.int, rfl, by simp [Fixed.base]⟩

/-- Membership inversion for the fixed environment. -/
theorem fixedEnv_mem {m : Model} {x : Ident} {f : Fixed}
    (hx : fixedEnv m x = some f) :
    ∃ d ∈ m.variables, d.name = x ∧ fixedDeclValue d = some f := by
  obtain ⟨y, hy, hyname⟩ := lookupIdent_inv_mem x _ f hx
  obtain ⟨d, hd, hdmap⟩ := List.mem_filterMap.mp hy
  have hy_eq : y = d.name := fixedEntry_fst hdmap
  have hx_eq : d.name = x := by
    apply ident_eq_of_name
    rw [show d.name.name = y.name from congrArg Ident.name hy_eq.symm, hyname]
  have hf : fixedDeclValue d = some f := by
    cases hv : fixedDeclValue d with
    | none => rw [fixedEntry, hv] at hdmap; simp at hdmap
    | some g =>
        rw [fixedEntry, hv] at hdmap
        have hpair : (d.name, g) = (y, f) := Option.some.inj hdmap
        have hgf : g = f := congrArg Prod.snd hpair
        rw [hgf]
  exact ⟨d, hd, hx_eq, hf⟩

/-- A fixed identifier is always a scalar variable, and the fixed value
    has the variable's declared base type. -/
theorem fixedEnv_static {m : Model} (hwf : WellFormed fullSig m)
    {x : Ident} {f : Fixed} (hx : fixedEnv m x = some f) :
    ∃ t, m.staticEnv x = some (FznType.base t, true) ∧ f.base = t := by
  obtain ⟨d, hd, hx_eq, hf⟩ := fixedEnv_mem hx
  obtain ⟨t, hdtype, hfbase⟩ := fixedDeclValue_base hf
  have hstat := staticEnv_var_of_mem hwf hd
  refine ⟨t, ?_, hfbase⟩
  rw [← hx_eq, hstat, hdtype]

/-- A fixed identifier is never a parameter. -/
theorem fixedEnv_none_of_staticEnv_not_var {m : Model} (hwf : WellFormed fullSig m)
    {x : Ident} {ft : FznType}
    (hstat : m.staticEnv x = some (ft, false)) : fixedEnv m x = none := by
  cases hx : fixedEnv m x with
  | none => rfl
  | some f =>
      obtain ⟨t, hstat', -⟩ := fixedEnv_static hwf hx
      rw [hstat] at hstat'
      have hEq : (ft, false) = (FznType.base t, true) := Option.some.inj hstat'
      exact Bool.noConfusion (congrArg Prod.snd hEq)

/-- A fixed identifier is never an array. -/
theorem fixedEnv_none_of_staticEnv_array {m : Model} (hwf : WellFormed fullSig m)
    {x : Ident} {n : Nat} {t : BaseType} {isVar : Bool}
    (hstat : m.staticEnv x = some (FznType.array n t, isVar)) :
    fixedEnv m x = none := by
  cases hx : fixedEnv m x with
  | none => rfl
  | some f =>
      obtain ⟨t', hstat', -⟩ := fixedEnv_static hwf hx
      rw [hstat] at hstat'
      have hEq : (FznType.array n t, isVar) = (FznType.base t', true) :=
        Option.some.inj hstat'
      exact FznType.noConfusion (congrArg Prod.fst hEq)

/-- The shape value of a fixed declaration has the same constructor shape
    as the fixed literal. -/
theorem shapeValue_sameShape_of_fixedDeclValue {d : VarDeclItem} {f : Fixed}
    (hf : fixedDeclValue d = some f) :
    d.shapeValue.SameShape f.literal.denote := by
  rcases fixedDeclValue_spec hf with
    ⟨ty, n, anns, i, hd, hty, rfl⟩ |
    ⟨ty, n, anns, b, hd, hty, rfl⟩ |
    ⟨ty, n, anns, sl, hd, hty, rfl⟩ |
    ⟨lo, hi, n, anns, init, hd, hlo, rfl⟩
  · subst hd
    cases ty with
    | par t =>
        cases t with
        | bool => simp [BasicVarType.base, BasicParType.base] at hty
        | int => exact Value.SameShape.int _ _
        | setOfInt => simp [BasicVarType.base, BasicParType.base] at hty
    | intRange lo hi => exact Value.SameShape.int _ _
    | intSet xs => exact Value.SameShape.int _ _
    | setOfIntRange lo hi => simp [BasicVarType.base, BasicParType.base] at hty
    | setOfIntSet xs => simp [BasicVarType.base, BasicParType.base] at hty
  · subst hd
    cases ty with
    | par t =>
        cases t with
        | bool => exact Value.SameShape.bool _ _
        | int => simp [BasicVarType.base, BasicParType.base] at hty
        | setOfInt => simp [BasicVarType.base, BasicParType.base] at hty
    | intRange lo hi => simp [BasicVarType.base, BasicParType.base] at hty
    | intSet xs => simp [BasicVarType.base, BasicParType.base] at hty
    | setOfIntRange lo hi => simp [BasicVarType.base, BasicParType.base] at hty
    | setOfIntSet xs => simp [BasicVarType.base, BasicParType.base] at hty
  · subst hd
    cases ty with
    | par t =>
        cases t with
        | bool => simp [BasicVarType.base, BasicParType.base] at hty
        | int => simp [BasicVarType.base, BasicParType.base] at hty
        | setOfInt => exact Value.SameShape.setOfInt _ _
    | intRange lo hi => simp [BasicVarType.base, BasicParType.base] at hty
    | intSet xs => simp [BasicVarType.base, BasicParType.base] at hty
    | setOfIntRange lo hi => exact Value.SameShape.setOfInt _ _
    | setOfIntSet xs => exact Value.SameShape.setOfInt _ _
  · subst hd
    exact Value.SameShape.int _ _

/-! ## Shape evaluation -/

theorem fixedBasic_eval_sameShape {m : Model} (hwf : WellFormed fullSig m)
    {env : Ident → Option Fixed}
    (hsub : ∀ x f, env x = some f → fixedEnv m x = some f)
    (allowSet : Bool) (b : BasicExpr) {v : Value}
    (hv : BasicExpr.eval m.shapeStore b = some v) :
    ∃ w, BasicExpr.eval m.shapeStore (fixedBasic env allowSet b) = some w ∧
      v.SameShape w := by
  cases b with
  | lit l =>
      refine ⟨l.denote, rfl, ?_⟩
      have hv' : v = l.denote := by simpa [BasicExpr.eval] using hv.symm
      rw [hv']
      exact Value.SameShape.refl _
  | ident x =>
      cases hx : env x with
      | none =>
          exact ⟨v, by simpa [fixedBasic, hx, BasicExpr.eval] using hv,
            Value.SameShape.refl v⟩
      | some f =>
          obtain ⟨d, hd, hdname, hfd⟩ := fixedEnv_mem (hsub x f hx)
          have hsd : m.shapeStore d.name = some d.shapeValue :=
            shapeStore_var hwf.valueNamesUnique hd
          have hv0 : m.shapeStore x = some v := by
            simpa [BasicExpr.eval] using hv
          have hv' : v = d.shapeValue := by
            rw [← hdname] at hv0
            exact (Option.some.inj (hsd.symm.trans hv0)).symm
          cases f with
          | int i =>
              refine ⟨.int i, ?_, ?_⟩
              · simp [fixedBasic, hx, BasicExpr.eval, Fixed.literal, BasicLiteral.denote]
              · rw [hv']
                exact shapeValue_sameShape_of_fixedDeclValue hfd
          | bool b =>
              refine ⟨.bool b, ?_, ?_⟩
              · simp [fixedBasic, hx, BasicExpr.eval, Fixed.literal, BasicLiteral.denote]
              · rw [hv']
                exact shapeValue_sameShape_of_fixedDeclValue hfd
          | set sl =>
              by_cases ha : allowSet = true
              · refine ⟨.setOfInt sl.denote, ?_, ?_⟩
                · simp [fixedBasic, hx, ha, BasicExpr.eval, Fixed.literal,
                    BasicLiteral.denote, SetLiteral.denote]
                · rw [hv']
                  exact shapeValue_sameShape_of_fixedDeclValue hfd
              · exact ⟨v, by simpa [fixedBasic, hx, ha, BasicExpr.eval] using hv,
                  Value.SameShape.refl v⟩

theorem fixedBasic_mapM_sameShape {m : Model} (hwf : WellFormed fullSig m)
    {env : Ident → Option Fixed}
    (hsub : ∀ x f, env x = some f → fixedEnv m x = some f)
    (allowSet : Bool) : ∀ (es : List BasicExpr) {vs : List Value},
      es.mapM (BasicExpr.eval m.shapeStore) = some vs →
      ∃ ws, es.mapM (BasicExpr.eval m.shapeStore ∘ fixedBasic env allowSet) = some ws ∧
        Value.SameShapeList vs ws := by
  intro es
  induction es with
  | nil =>
      intro vs hv
      have hvs : vs = [] := by simpa [List.mapM_nil] using hv.symm
      subst hvs
      exact ⟨[], rfl, ListSameShape.nil⟩
  | cons b rest ih =>
      intro vs hv
      obtain ⟨v, vs', hb, hrest, rfl⟩ := mapM_cons_inv hv
      obtain ⟨w, hw, hshape⟩ := fixedBasic_eval_sameShape hwf hsub allowSet b hb
      obtain ⟨ws, hws, hlist⟩ := ih hrest
      exact ⟨w :: ws, mapM_cons_some hw hws,
        ListSameShape.cons hshape hlist⟩

theorem fixedExpr_eval_sameShape {m : Model} (hwf : WellFormed fullSig m)
    {env : Ident → Option Fixed}
    (hsub : ∀ x f, env x = some f → fixedEnv m x = some f)
    (allowSet : Bool) (e : Expr) {v : Value}
    (hv : Expr.eval m.shapeStore e = some v) :
    ∃ w, Expr.eval m.shapeStore (fixedExpr env allowSet e) = some w ∧
      v.SameShape w := by
  cases e with
  | basic b =>
      obtain ⟨w, hw, hshape⟩ := fixedBasic_eval_sameShape hwf hsub allowSet b hv
      exact ⟨w, by simpa [fixedExpr, Expr.eval] using hw, hshape⟩
  | array es =>
      simp only [Expr.eval] at hv
      cases hmap : es.mapM (BasicExpr.eval m.shapeStore) with
      | none => rw [hmap] at hv; simp at hv
      | some vs =>
          rw [hmap] at hv
          have hv' : v = .array vs := by simpa using hv.symm
          subst hv'
          obtain ⟨ws, hws, hlist⟩ := fixedBasic_mapM_sameShape hwf hsub allowSet es hmap
          refine ⟨.array ws, ?_, Value.SameShape.array hlist⟩
          simp only [fixedExpr, Expr.eval]
          rw [mapM_map_eq]
          have hws' : List.mapM
              (fun a => BasicExpr.eval m.shapeStore (fixedBasic env allowSet a)) es =
              some ws := by
            simpa [Function.comp_def] using hws
          rw [hws']
          rfl

/-! ## Argument checking and par-position invariance -/

/-- A refining environment misses every identifier the full environment
    misses. -/
theorem env_none_of_fixedEnv_none {m : Model} {env : Ident → Option Fixed}
    (hsub : ∀ x f, env x = some f → fixedEnv m x = some f)
    {x : Ident} (h : fixedEnv m x = none) : env x = none := by
  cases he : env x with
  | none => rfl
  | some f =>
      rw [hsub x f he] at h
      simp at h

theorem fixedBasic_eq_of_par_checkBase {m : Model} (hwf : WellFormed fullSig m)
    {env : Ident → Option Fixed}
    (hsub : ∀ x f, env x = some f → fixedEnv m x = some f)
    (allowSet : Bool) {b : BasicExpr} {bt : BasicPredParamType}
    (h : b.checkBase m.staticEnv bt) (hpar : bt.isPar = true) :
    fixedBasic env allowSet b = b := by
  cases b with
  | lit l => rfl
  | ident x =>
      simp only [BasicExpr.checkBase] at h
      cases hx : m.staticEnv x with
      | none => simp [hx] at h
      | some info =>
          obtain ⟨ft, isVar⟩ := info
          cases ft with
          | base t =>
              rw [hx] at h
              have hisVar : isVar = false := h.2 hpar
              subst hisVar
              have hnone := fixedEnv_none_of_staticEnv_not_var hwf (x := x) hx
              simp [fixedBasic, env_none_of_fixedEnv_none hsub hnone]
          | array n t => simp [hx] at h

theorem fixedExpr_eq_of_par_checkArg {m : Model} (hwf : WellFormed fullSig m)
    {env : Ident → Option Fixed}
    (hsub : ∀ x f, env x = some f → fixedEnv m x = some f)
    (allowSet : Bool) {e : Expr} {pt : PredParamType}
    (h : e.checkArg m.staticEnv pt) (hpar : pt.isPar = true) :
    fixedExpr env allowSet e = e := by
  cases e with
  | basic b =>
      cases pt with
      | basic bt =>
          simpa [fixedExpr] using
            fixedBasic_eq_of_par_checkBase hwf hsub allowSet h hpar
      | array idx bt =>
          cases b with
          | lit l => simp [Expr.checkArg] at h
          | ident x =>
              cases hx : m.staticEnv x with
              | none => simp [Expr.checkArg, hx] at h
              | some info =>
                  obtain ⟨ft, isVar⟩ := info
                  cases ft with
                  | base t => simp [Expr.checkArg, hx] at h
                  | array n t =>
                      have h' : idx.acceptsLength n ∧ bt.accepts t isVar := by
                        simpa [Expr.checkArg, hx] using h
                      have hisVar : isVar = false := h'.2.2 hpar
                      subst hisVar
                      have hnone := fixedEnv_none_of_staticEnv_array hwf (x := x) hx
                      simp [fixedExpr, fixedBasic, env_none_of_fixedEnv_none hsub hnone]
  | array es =>
      cases pt with
      | basic bt => simp [Expr.checkArg] at h
      | array idx bt =>
          have h' : idx.acceptsLength es.length ∧
              ∀ b ∈ es, b.checkBase m.staticEnv bt := by
            simpa [Expr.checkArg] using h
          have hmap : es.map (fixedBasic env allowSet) = es := by
            have hcongr := List.map_congr_left
              (l := es) (f := fixedBasic env allowSet) (g := id)
              (fun b hb => by
                simpa using fixedBasic_eq_of_par_checkBase hwf hsub allowSet (h'.2 b hb) hpar)
            simpa using hcongr
          simp [fixedExpr, hmap]

theorem fixedBasic_checkBase {m : Model} (hwf : WellFormed fullSig m)
    {env : Ident → Option Fixed}
    (hsub : ∀ x f, env x = some f → fixedEnv m x = some f)
    (allowSet : Bool) {b : BasicExpr} {bt : BasicPredParamType}
    (h : b.checkBase m.staticEnv bt) :
    (fixedBasic env allowSet b).checkBase m.staticEnv bt := by
  cases b with
  | lit l => simpa [fixedBasic] using h
  | ident x =>
      cases hx : m.staticEnv x with
      | none => simp [BasicExpr.checkBase, hx] at h
      | some info =>
          obtain ⟨ft, isVar⟩ := info
          cases ft with
          | base t =>
              have h' : bt.accepts t isVar := by
                simpa [BasicExpr.checkBase, hx] using h
              cases hfix : env x with
              | none => simpa [fixedBasic, hfix, BasicExpr.checkBase, hx] using h'
              | some f =>
                  obtain ⟨t', hstat, hbase⟩ := fixedEnv_static hwf (hsub x f hfix)
                  rw [hx] at hstat
                  have hEq : (FznType.base t, isVar) = (FznType.base t', true) :=
                    Option.some.inj hstat
                  have ht : t = t' := by
                    simpa using congrArg Prod.fst hEq
                  rw [ht] at h'
                  cases f with
                  | int i =>
                      simp only [fixedBasic, hfix, BasicExpr.checkBase, hx]
                      rw [Fixed.literal_type, hbase]
                      exact ⟨h'.1, fun _ => rfl⟩
                  | bool b =>
                      simp only [fixedBasic, hfix, BasicExpr.checkBase, hx]
                      rw [Fixed.literal_type, hbase]
                      exact ⟨h'.1, fun _ => rfl⟩
                  | set sl =>
                      cases allowSet with
                      | true =>
                          simp only [fixedBasic, hfix, ↓reduceIte]
                          change BasicExpr.checkBase m.staticEnv
                            (BasicExpr.lit (Fixed.set sl).literal) bt
                          simp only [BasicExpr.checkBase]
                          rw [Fixed.literal_type, hbase]
                          exact ⟨h'.1, fun _ => rfl⟩
                      | false =>
                          simp only [fixedBasic, hfix, ↓reduceIte]
                          change BasicExpr.checkBase m.staticEnv
                            (BasicExpr.ident x) bt
                          simpa [BasicExpr.checkBase, hx, ht] using h'
          | array n t => simp [BasicExpr.checkBase, hx] at h

theorem fixedExpr_checkArg {m : Model} (hwf : WellFormed fullSig m)
    {env : Ident → Option Fixed}
    (hsub : ∀ x f, env x = some f → fixedEnv m x = some f)
    (allowSet : Bool) {e : Expr} {pt : PredParamType}
    (h : e.checkArg m.staticEnv pt) :
    (fixedExpr env allowSet e).checkArg m.staticEnv pt := by
  cases e with
  | basic b =>
      cases pt with
      | basic bt =>
          simpa [fixedExpr, Expr.checkArg] using fixedBasic_checkBase hwf hsub allowSet h
      | array idx bt =>
          cases b with
          | lit l => simp [Expr.checkArg] at h
          | ident x =>
              cases hx : m.staticEnv x with
              | none => simp [Expr.checkArg, hx] at h
              | some info =>
                  obtain ⟨ft, isVar⟩ := info
                  cases ft with
                  | base t => simp [Expr.checkArg, hx] at h
                  | array n t =>
                      have hnone := fixedEnv_none_of_staticEnv_array hwf (x := x) hx
                      simpa [fixedExpr, fixedBasic, env_none_of_fixedEnv_none hsub hnone] using h
  | array es =>
      cases pt with
      | basic bt => simp [Expr.checkArg] at h
      | array idx bt =>
          have h' : idx.acceptsLength es.length ∧
              ∀ b ∈ es, b.checkBase m.staticEnv bt := by
            simpa [Expr.checkArg] using h
          refine ⟨?_, ?_⟩
          · simpa [fixedExpr] using h'.1
          · intro b hb
            obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
            exact fixedBasic_checkBase hwf hsub allowSet (h'.2 b0 hb0)

theorem forall2_fixedExpr_checkArg {m : Model} (hwf : WellFormed fullSig m)
    {env : Ident → Option Fixed}
    (hsub : ∀ x f, env x = some f → fixedEnv m x = some f)
    (allowSet : Bool) :
    ∀ {es : List Expr} {params : List PredParamType},
      Forall2 (Expr.checkArg m.staticEnv) es params →
      Forall2 (Expr.checkArg m.staticEnv)
        (es.map (fixedExpr env allowSet)) params := by
  intro es
  induction es with
  | nil =>
      intro params h
      cases params with
      | nil => trivial
      | cons _ _ => simp [Forall2] at h
  | cons e es ih =>
      intro params h
      cases params with
      | nil => simp [Forall2] at h
      | cons pt pts =>
          obtain ⟨hhead, htail⟩ := h
          exact ⟨fixedExpr_checkArg hwf hsub allowSet hhead, ih htail⟩

/-- Fixed substitution agrees with the shape evaluation at every predicate
    parameter position. -/
theorem fixedExprList_argsAgree {m : Model} (hwf : WellFormed fullSig m)
    {env : Ident → Option Fixed}
    (hsub : ∀ x f, env x = some f → fixedEnv m x = some f)
    (allowSet : Bool) :
    ∀ (es : List Expr) (params : List PredParamType) {vs ws : List Value},
      Forall2 (Expr.checkArg m.staticEnv) es params →
      es.mapM (Expr.eval m.shapeStore) = some vs →
      es.mapM (Expr.eval m.shapeStore ∘ fixedExpr env allowSet) = some ws →
      ArgsAgree params vs ws := by
  intro es
  induction es with
  | nil =>
      intro params vs ws hcheck hv hw
      cases params with
      | nil =>
          simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hv hw
          subst hv; subst hw
          exact trivial
      | cons _ _ => simp [Forall2] at hcheck
  | cons e es ih =>
      intro params vs ws hcheck hv hw
      cases params with
      | nil => simp [Forall2] at hcheck
      | cons pt pts =>
          obtain ⟨hhead, htail⟩ := hcheck
          obtain ⟨v, vs', hve, hvs, rfl⟩ := mapM_cons_inv hv
          obtain ⟨w, ws', hwe, hws, rfl⟩ := mapM_cons_inv hw
          refine ⟨?_, ih pts htail hvs hws⟩
          cases hpar : pt.isPar with
          | false =>
              obtain ⟨w0, hw0, hshape⟩ :=
                fixedExpr_eval_sameShape hwf hsub allowSet e hve
              have hwe' : Expr.eval m.shapeStore (fixedExpr env allowSet e) = some w := by
                simpa [Function.comp_def] using hwe
              have hw_eq : w0 = w := Option.some.inj (hw0.symm.trans hwe')
              subst hw_eq
              simpa [Value.Agree, hpar] using hshape
          | true =>
              have heq : fixedExpr env allowSet e = e :=
                fixedExpr_eq_of_par_checkArg hwf hsub allowSet hhead hpar
              have hwe' : Expr.eval m.shapeStore e = some w := by
                simpa [Function.comp_def, heq] using hwe
              have hv_eq : v = w := Option.some.inj (hve.symm.trans hwe')
              simpa [Value.Agree, hpar] using hv_eq

/-! ## Static well-formedness preservation -/

/-- Fixed propagation does not change the signature environment. -/
theorem sigEnv_fixed (m : Model) :
    (fixedModel m).sigEnv fullSig = m.sigEnv fullSig := rfl

/-- The generated set-definition row checks against the standard
    `array_var_set_element` signature. -/
theorem checkArgs_setFixedConstraint {m : Model} (hwf : WellFormed fullSig m)
    {ty : BasicVarType} {n : Ident} {anns : List Annotation} {sl : SetLiteral}
    (hd : VarDeclItem.basic ty n anns (some (.lit (.set sl))) ∈ m.variables)
    (hb : ty.base = .setOfInt) :
    Forall2 (Expr.checkArg (fixedModel m).staticEnv)
      (setFixedConstraint n sl).args
      [.basic (.var (.par .int)), .array .int (.var (.par .setOfInt)),
       .basic (.var (.par .setOfInt))] := by
  have hstat0 := staticEnv_var_of_mem hwf hd
  have hstat : m.staticEnv n = some (FznType.base .setOfInt, true) := by
    simpa [VarDeclItem.name, VarDeclItem.type, hb] using hstat0
  have hstat' : (fixedModel m).staticEnv n =
      some (FznType.base .setOfInt, true) := by
    simpa [staticEnv_fixed] using hstat
  simp only [setFixedConstraint, Forall2]
  refine ⟨?_, ?_, ?_, trivial⟩
  · simp [Expr.checkArg, BasicExpr.checkBase, BasicPredParamType.accepts,
      BasicPredParamType.baseType, BasicPredParamType.isPar, BasicVarType.base,
      BasicParType.base, BasicLiteral.type]
  · simp only [Expr.checkArg, PredIndexSet.acceptsLength, List.mem_singleton,
      forall_const]
    unfold BasicExpr.checkBase
    simp [BasicPredParamType.accepts, BasicPredParamType.baseType,
      BasicPredParamType.isPar, BasicVarType.base, BasicParType.base,
      BasicLiteral.type]
  · simp [Expr.checkArg, BasicExpr.checkBase, BasicPredParamType.accepts,
      BasicPredParamType.baseType, BasicPredParamType.isPar, BasicVarType.base,
      BasicParType.base, hstat']

/-- Fixed propagation preserves static well-formedness. -/
theorem wf_fixed {m : Model} (hwf : WellFormed fullSig m)
    (hpred : m.predicates = []) :
    WellFormed fullSig (fixedModel m) := by
  have hSig : (fixedModel m).sigEnv fullSig = m.sigEnv fullSig := sigEnv_fixed m
  have hvars : (fixedModel m).variables.map VarDeclItem.name =
      m.variables.map VarDeclItem.name := by
    simp only [fixedModel]
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro d _
    simp [Function.comp_def, fixedDecl_fst_name]
  refine
    { predNamesUnique := by simpa [fixedModel] using hwf.predNamesUnique
      valueNamesUnique := ?_
      predParamsUnique := by simpa [fixedModel] using hwf.predParamsUnique
      parameterTypes := by simpa [fixedModel] using hwf.parameterTypes
      variableArrayLengths := ?_
      variableInitializers := ?_
      objectiveType := ?_
      constraintsChecked := ?_
      constraintsDecode := ?_ }
  · rw [show (fixedModel m).parameters = m.parameters from rfl, hvars]
    exact hwf.valueNamesUnique
  · intro d' hd'
    obtain ⟨d, hd, rfl⟩ := fixedModel_variables_mem.mp hd'
    cases d with
    | array ty n anns es =>
        simpa [fixedDecl] using hwf.variableArrayLengths _ hd
    | basic ty n anns init =>
        cases init with
        | none => simp [fixedDecl]
        | some e =>
            cases e with
            | ident x => simp [fixedDecl]
            | lit l =>
                cases l with
                | int i => simp [fixedDecl]
                | bool b => simp [fixedDecl]
                | set sl =>
                    by_cases hb : ty.base = .setOfInt
                    · simp [fixedDecl, hb]
                    · simp [fixedDecl, hb]
  · intro d' hd'
    obtain ⟨d, hd, rfl⟩ := fixedModel_variables_mem.mp hd'
    rw [staticEnv_fixed m]
    cases d with
    | array ty n anns es =>
        simpa [fixedDecl] using hwf.variableInitializers _ hd
    | basic ty n anns init =>
        cases init with
        | none => simpa [fixedDecl] using hwf.variableInitializers _ hd
        | some e =>
            cases e with
            | ident x => simpa [fixedDecl] using hwf.variableInitializers _ hd
            | lit l =>
                cases l with
                | int i => simpa [fixedDecl] using hwf.variableInitializers _ hd
                | bool b => simpa [fixedDecl] using hwf.variableInitializers _ hd
                | set sl =>
                    by_cases hb : ty.base = .setOfInt
                    · simp [fixedDecl, hb]
                    · simpa [fixedDecl, hb] using hwf.variableInitializers _ hd
  · rw [show (fixedModel m).solve = m.solve from rfl, staticEnv_fixed m]
    exact hwf.objectiveType
  · intro c' hc'
    rcases fixedModel_constraints_mem.mp hc' with
      ⟨c, hc, rfl⟩ | ⟨d, hd, hgen⟩
    · obtain ⟨params, hmem, hcheck⟩ := hwf.constraintsChecked c hc
      refine ⟨params, ?_, ?_⟩
      · rw [hSig]; exact hmem
      · simpa [fixedConstraint, fixedConstraintWith, staticEnv_fixed] using
          forall2_fixedExpr_checkArg hwf
            (fixedConstraintEnv_sub (env := fixedEnv m) (c := c))
            (setExtensionalB c.name.name) hcheck
    · cases d with
      | array ty n anns es => simp [fixedDecl] at hgen
      | basic ty n anns init =>
          cases init with
          | none => simp [fixedDecl] at hgen
          | some e =>
              cases e with
              | ident x => simp [fixedDecl] at hgen
              | lit l =>
                  cases l with
                  | int i => simp [fixedDecl] at hgen
                  | bool b => simp [fixedDecl] at hgen
                  | set sl =>
                      by_cases hb : ty.base = .setOfInt
                      · have hc' : c' = setFixedConstraint n sl := by
                          simpa [fixedDecl, hb] using hgen
                        subst hc'
                        exact ⟨_, by
                          rw [hSig, Model.sigEnv_eq_of_predicates_nil hpred]
                          exact SigEnv.mem_of_eq_singleton fullSig_array_var_set_element,
                          checkArgs_setFixedConstraint hwf hd hb⟩
                      · simp [fixedDecl, hb] at hgen
  · intro c' hc'
    rcases fixedModel_constraints_mem.mp hc' with
      ⟨c, hc, rfl⟩ | ⟨d, hd, hgen⟩
    · obtain ⟨params, hmem, vs, hcheck, hmap, hdec⟩ :=
        hwf.constraintsDecode c hc
      have hcheck' := forall2_fixedExpr_checkArg hwf
        (fixedConstraintEnv_sub (env := fixedEnv m) (c := c))
        (setExtensionalB c.name.name) hcheck
      obtain ⟨ws, hws⟩ := exists_mapM_eval_of_forall2 hwf.valueNamesUnique hcheck'
      refine ⟨params, ?_, ws, ?_, ?_, ?_⟩
      · rw [hSig]; exact hmem
      · simpa [fixedConstraint, fixedConstraintWith, staticEnv_fixed] using hcheck'
      · simpa [fixedConstraint, fixedConstraintWith, shapeStore_fixed] using hws
      · have hwcomp : c.args.mapM
            (Expr.eval m.shapeStore ∘ fixedExpr (fixedConstraintEnv (fixedEnv m) c)
              (setExtensionalB c.name.name)) = some ws := by
          rw [← mapM_map_eq c.args]
          simpa [Function.comp_def] using hws
        have hagree := fixedExprList_argsAgree hwf
          (fixedConstraintEnv_sub (env := fixedEnv m) (c := c))
          (setExtensionalB c.name.name) c.args params hcheck hmap hwcomp
        change fullDecodes c.name.name params ws = true
        rw [← fullDecodes_agree hagree c.name.name]
        exact hdec
    · cases d with
      | array ty n anns es => simp [fixedDecl] at hgen
      | basic ty n anns init =>
          cases init with
          | none => simp [fixedDecl] at hgen
          | some e =>
              cases e with
              | ident x => simp [fixedDecl] at hgen
              | lit l =>
                  cases l with
                  | int i => simp [fixedDecl] at hgen
                  | bool b => simp [fixedDecl] at hgen
                  | set sl =>
                      by_cases hb : ty.base = .setOfInt
                      · have hc' : c' = setFixedConstraint n sl := by
                          simpa [fixedDecl, hb] using hgen
                        subst hc'
                        have hstat0 := staticEnv_var_of_mem hwf hd
                        have hstat : m.staticEnv n =
                            some (FznType.base .setOfInt, true) := by
                          simpa [VarDeclItem.name, VarDeclItem.type, hb] using hstat0
                        have hshape : m.shapeStore n = some ty.dummy := by
                          have := shapeStore_var (m := m) hwf.valueNamesUnique hd
                          simpa [VarDeclItem.name, VarDeclItem.shapeValue] using this
                        refine ⟨_, by
                          rw [hSig, Model.sigEnv_eq_of_predicates_nil hpred]
                          exact SigEnv.mem_of_eq_singleton fullSig_array_var_set_element,
                          [.int 1, .array [.setOfInt sl.denote], ty.dummy],
                          checkArgs_setFixedConstraint hwf hd hb, ?_, ?_⟩
                        · simp [setFixedConstraint, Expr.eval, BasicExpr.eval,
                            BasicLiteral.denote, SetLiteral.denote, shapeStore_fixed,
                            hshape]
                        · exact fullDecodes_true_of_not_mem_globals
                            (n := "array_var_set_element") (by decide) (by decide) _ _
                      · simp [fixedDecl, hb] at hgen
