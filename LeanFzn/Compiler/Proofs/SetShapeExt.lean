/-
File: LeanFzn/Compiler/Proofs/SetShapeExt.lean

Purpose:
  Correctness of the direct table encodings and of the extended shape
  traversal (`shapeRewriteConstraintExt`): enumeration of the finite
  candidate values of scalar arguments, generation of one negative
  Boolean clause per falsifying assignment, and the top-level soundness
  and completeness theorems of the shape pass.

Dependencies:
  - LeanFzn.Compiler.Proofs.SetShape (shape-state framework)
  - LeanFzn.Compiler.Proofs.SetCongr (extensionality of set predicates)
-/

import LeanFzn.Compiler.Proofs.SetShape
import LeanFzn.Compiler.Proofs.SetCongr

set_option maxHeartbeats 1000000

namespace LeanFzn.Compiler
open LeanFzn LeanFzn.Semantics LeanFzn.Semantics.Evaluation
open LeanFzn.Semantics.Globals
open LeanFzn.Solver.Propagation.DomainFiltering

/-! ## Domains from dynamic satisfaction

A `SatisfiesDyn` witness already contains the variable-domain component
needed by the traversal's soundness and completeness lemmas. -/

/-- The variable-domain component of `SatisfiesDyn`. -/
def ShapeVarDomains (m : Model) (s : Store) : Prop :=
  ∀ d ∈ m.variables, match d with
    | .basic ty n _ _ => ∃ v, s n = some v ∧ ty.contains v
    | .array ty n _ _ => ∃ vs, s n = some (.array vs) ∧
        vs.length = ty.idx.length ∧ ∀ v ∈ vs, ty.elem.contains v

/-- A satisfing store has the traversal's integer-domain fact. -/
theorem ShapeIntDomains.of_varDomains {m : Model} {s : Store}
    (hnd : (m.variables.map (fun d => d.name.name)).Nodup)
    (hdom : ShapeVarDomains m s) : ShapeIntDomains m s := by
  intro x vals hvals
  obtain ⟨ty, anns, init, hd, hfin⟩ := modelIntValues?_some hvals
  obtain ⟨v, hv, hcont⟩ := hdom (.basic ty (Ident.mk x) anns init) hd
  obtain ⟨i, rfl⟩ := contains_of_finiteIntValues hfin hcont
  refine ⟨⟨i, hv⟩, ?_⟩
  intro j hj
  have hji : j = i := Value.int.inj (Option.some.inj (hj.symm.trans hv))
  subst hji
  exact modelIntValues?_mem_of_contains hnd hd hvals hcont

/-- A satisfying store has the traversal's set-domain fact. -/
theorem ShapeSetDomains.of_varDomains {m : Model} {s : Store}
    (hnd : (m.variables.map (fun d => d.name.name)).Nodup)
    (hdom : ShapeVarDomains m s) : ShapeSetDomains m s := by
  refine ⟨?_, ?_⟩
  · intro S us hus
    obtain ⟨ty, anns, init, hd, hset⟩ := modelSetUniverse?_some hus
    obtain ⟨v, hv, hcont⟩ := hdom (.basic ty (Ident.mk S) anns init) hd
    obtain ⟨sv, rfl⟩ := contains_of_setUniverse hset hcont
    exact ⟨sv, hv⟩
  · intro S us hus sv hsv w hcw
    obtain ⟨ty, anns, init, hd, hset⟩ := modelSetUniverse?_some hus
    obtain ⟨v, hv, hcont⟩ := hdom (.basic ty (Ident.mk S) anns init) hd
    have hveq : v = .setOfInt sv :=
      Option.some.inj (hv.symm.trans hsv)
    subst hveq
    exact modelSetUniverse?_mem_of_contains hnd hd hus hcont hcw

/-- The traversal's integer-domain fact is inherited by the interpreted
    store. -/
theorem ShapeIntDomains.encStore {taken : List String} {m : Model}
    {st : ShapeState} {s : Store}
    (hwf : st.WF taken m) (hsup : ∀ x ∈ setTaken m, x ∈ taken)
    (h : ShapeIntDomains m s) : ShapeIntDomains m (st.encStore s) := by
  intro x vals hvals
  obtain ⟨ty, anns, init, hd, hfin⟩ := modelIntValues?_some hvals
  have hxmem : x ∈ m.variables.map (fun d => d.name.name) :=
    List.mem_map.mpr ⟨_, hd, rfl⟩
  have hxt : x ∈ taken := hsup x (List.mem_append_right _ hxmem)
  have heq : st.encStore s (Ident.mk x) = s (Ident.mk x) :=
    ShapeState.encStore_at_taken hwf hxt
  obtain ⟨hint, hmem⟩ := h x vals hvals
  refine ⟨?_, ?_⟩
  · rw [heq]; exact hint
  · intro i hi
    rw [heq] at hi
    exact hmem i hi

/-- The traversal's set-domain fact is inherited by the interpreted
    store. -/
theorem ShapeSetDomains.encStore {taken : List String} {m : Model}
    {st : ShapeState} {s : Store}
    (hwf : st.WF taken m) (hsup : ∀ x ∈ setTaken m, x ∈ taken)
    (h : ShapeSetDomains m s) : ShapeSetDomains m (st.encStore s) := by
  constructor
  · intro S us hus
    obtain ⟨ty, anns, init, hd, hun⟩ := modelSetUniverse?_some hus
    obtain ⟨sv, hsv⟩ := h.1 S us hus
    have hxmem : S ∈ m.variables.map (fun d => d.name.name) :=
      List.mem_map.mpr ⟨_, hd, rfl⟩
    have hxt : S ∈ taken := hsup S (List.mem_append_right _ hxmem)
    refine ⟨sv, ?_⟩
    rw [ShapeState.encStore_at_taken hwf hxt]
    exact hsv
  · intro S us hus sv hsv w hcw
    obtain ⟨ty, anns, init, hd, hun⟩ := modelSetUniverse?_some hus
    have hxmem : S ∈ m.variables.map (fun d => d.name.name) :=
      List.mem_map.mpr ⟨_, hd, rfl⟩
    have hxt : S ∈ taken := hsup S (List.mem_append_right _ hxmem)
    have heq : st.encStore s (Ident.mk S) = s (Ident.mk S) :=
      ShapeState.encStore_at_taken hwf hxt
    rw [heq] at hsv
    exact h.2 S us hus sv hsv w hcw


/-! ## Boolean domains -/

theorem modelIsBool?_go_true {ds : List VarDeclItem} {n : String}
    (h : modelIsBool?.go n ds = true) :
    ∃ ty anns init, (.basic ty (Ident.mk n) anns init : VarDeclItem) ∈ ds ∧
      ty = .par .bool := by
  induction ds with
  | nil => simp [modelIsBool?.go] at h
  | cons d ds ih =>
      cases d with
      | basic ty x anns init =>
          simp only [modelIsBool?.go] at h
          by_cases hx : x.name = n
          · rw [if_pos hx] at h
            cases ty with
            | par t =>
                cases t with
                | bool =>
                    subst hx
                    exact ⟨.par .bool, anns, init, by simp, rfl⟩
                | int => simp at h
                | setOfInt => simp at h
            | intRange lo hi => simp at h
            | intSet xs => simp at h
            | setOfIntRange lo hi => simp at h
            | setOfIntSet xs => simp at h
          · rw [if_neg hx] at h
            obtain ⟨ty, anns, init, hd, hty⟩ := ih h
            exact ⟨ty, anns, init, List.mem_cons_of_mem _ hd, hty⟩
      | array ty a anns init =>
          simp only [modelIsBool?.go] at h
          obtain ⟨ty', anns', init', hd, hty⟩ := ih h
          exact ⟨ty', anns', init', List.mem_cons_of_mem _ hd, hty⟩

/-- Every declared Boolean variable has a Boolean value. -/
def ShapeBoolDomains (m : Model) (s : Store) : Prop :=
  ∀ x, modelIsBool? m x = true → ∃ p, s (Ident.mk x) = some (.bool p)

theorem ShapeBoolDomains.of_varDomains {m : Model} {s : Store}
    (hdom : ShapeVarDomains m s) : ShapeBoolDomains m s := by
  intro x hb
  obtain ⟨ty, anns, init, hd, hty⟩ := modelIsBool?_go_true hb
  subst hty
  obtain ⟨v, hv, hcont⟩ := hdom (.basic (.par .bool) (Ident.mk x) anns init) hd
  cases v with
  | bool p => exact ⟨p, hv⟩
  | int i => simp [BasicVarType.contains] at hcont
  | setOfInt sv => simp [BasicVarType.contains] at hcont
  | array xs => simp [BasicVarType.contains] at hcont

theorem ShapeBoolDomains.encStore {taken : List String} {m : Model}
    {st : ShapeState} {s : Store}
    (hwf : st.WF taken m) (hsup : ∀ x ∈ setTaken m, x ∈ taken)
    (h : ShapeBoolDomains m s) : ShapeBoolDomains m (st.encStore s) := by
  intro x hb
  obtain ⟨ty, anns, init, hd, hty⟩ := modelIsBool?_go_true hb
  subst hty
  have hxmem : x ∈ m.variables.map (fun d => d.name.name) :=
    List.mem_map.mpr ⟨_, hd, rfl⟩
  have hxt : x ∈ taken := hsup x (List.mem_append_right _ hxmem)
  obtain ⟨p, hp⟩ := h x hb
  refine ⟨p, ?_⟩
  rw [ShapeState.encStore_at_taken hwf hxt]
  exact hp

/-! ## Shape alternatives -/

/-- Every listed name reads as a Boolean in the store. -/
def ShapeAlt.BoolNames (s : Store) (a : ShapeAlt) : Prop :=
  (∀ x ∈ a.pos, ∃ p, s (Ident.mk x) = some (.bool p)) ∧
    (∀ y ∈ a.neg, ∃ p, s (Ident.mk y) = some (.bool p))

/-- The conjunction of literals of an alternative holds in the store. -/
def ShapeAlt.True (s : Store) (a : ShapeAlt) : Prop :=
  (∀ x ∈ a.pos, s (Ident.mk x) = some (.bool true)) ∧
    (∀ y ∈ a.neg, s (Ident.mk y) = some (.bool false))

/-- The conjunction of literals of a combo holds in the store. -/
def ShapeCombo.True (s : Store) (c : ShapeCombo) : Prop :=
  (∀ x ∈ c.pos, s (Ident.mk x) = some (.bool true)) ∧
    (∀ y ∈ c.neg, s (Ident.mk y) = some (.bool false))

def ShapeCombo.BoolNames (s : Store) (c : ShapeCombo) : Prop :=
  (∀ x ∈ c.pos, ∃ p, s (Ident.mk x) = some (.bool p)) ∧
    (∀ y ∈ c.neg, ∃ p, s (Ident.mk y) = some (.bool p))

/-- Non-array values (the values of scalar table arguments). -/
def Value.IsBase : Value → Prop
  | .array _ => False
  | _ => True

/-- Boolean or integer values. -/
def Value.IsAtomic : Value → Prop
  | .bool _ => True
  | .int _ => True
  | _ => False


/-! ## Sublists and integer alternatives -/

theorem shapeSublists_subset {us : List Int} :
    ∀ {sub : List Int}, sub ∈ shapeSublists us → ∀ v ∈ sub, v ∈ us := by
  induction us with
  | nil =>
      intro sub h v hv
      simp only [shapeSublists, List.mem_singleton] at h
      subst h
      simp at hv
  | cons w ws ih =>
      intro sub h v hv
      simp only [shapeSublists, List.mem_append, List.mem_map] at h
      rcases h with ⟨t, ht, rfl⟩ | h
      · rcases List.mem_cons.mp hv with rfl | hv'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih ht v hv')
      · exact List.mem_cons_of_mem _ (ih h v hv)

theorem filter_mem_shapeSublists (p : Int → Bool) :
    ∀ us : List Int, us.filter p ∈ shapeSublists us := by
  intro us
  induction us with
  | nil => simp [shapeSublists]
  | cons w ws ih =>
      simp only [shapeSublists, List.filter_cons]
      by_cases hw : p w
      · rw [if_pos hw]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨ws.filter p, ih, rfl⟩)
      · rw [if_neg hw]
        exact List.mem_append_right _ ih

theorem shapeIntVarAlts_aux_subset (taken : List String) (x : String) :
    ∀ (vals : List Int) {st : ShapeState} {alts : List ShapeAlt} {st' : ShapeState},
      shapeIntVarAlts taken st x vals = some (alts, st') →
      ∀ a ∈ st.aux, a ∈ st'.aux
  | [], st, alts, st', h => by
      simp only [shapeIntVarAlts, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact fun a ha => ha
  | v :: vs, st, alts, st', h => by
      cases hfb : st.freshBool taken (.eq x v) with
      | mk b st1 =>
        cases hrec : shapeIntVarAlts taken st1 x vs with
        | none => simp [shapeIntVarAlts, hfb, hrec] at h
        | some p =>
          cases p with
          | mk alts1 st2 =>
            simp only [shapeIntVarAlts, hfb, hrec, Option.some.injEq,
              Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact fun a ha => shapeIntVarAlts_aux_subset taken x vs hrec a
              (ShapeState.freshBool_aux_subset hfb a ha)

theorem shapeIntVarAlts_cons_subset (taken : List String) (x : String) :
    ∀ (vals : List Int) {st : ShapeState} {alts : List ShapeAlt} {st' : ShapeState},
      shapeIntVarAlts taken st x vals = some (alts, st') →
      ∀ c ∈ st.cons, c ∈ st'.cons
  | [], st, alts, st', h => by
      simp only [shapeIntVarAlts, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact fun c hc => hc
  | v :: vs, st, alts, st', h => by
      cases hfb : st.freshBool taken (.eq x v) with
      | mk b st1 =>
        cases hrec : shapeIntVarAlts taken st1 x vs with
        | none => simp [shapeIntVarAlts, hfb, hrec] at h
        | some p =>
          cases p with
          | mk alts1 st2 =>
            simp only [shapeIntVarAlts, hfb, hrec, Option.some.injEq,
              Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact fun c hc => shapeIntVarAlts_cons_subset taken x vs hrec c
              (ShapeState.freshBool_cons_subset hfb c hc)

theorem shapeIntVarAlts_cacheLe (taken : List String) (x : String) :
    ∀ (vals : List Int) {st : ShapeState} {alts : List ShapeAlt} {st' : ShapeState},
      shapeIntVarAlts taken st x vals = some (alts, st') → st.CacheLe st'
  | [], st, alts, st', h => by
      simp only [shapeIntVarAlts, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ShapeState.CacheLe.refl st
  | v :: vs, st, alts, st', h => by
      cases hfb : st.freshBool taken (.eq x v) with
      | mk b st1 =>
        cases hrec : shapeIntVarAlts taken st1 x vs with
        | none => simp [shapeIntVarAlts, hfb, hrec] at h
        | some p =>
          cases p with
          | mk alts1 st2 =>
            simp only [shapeIntVarAlts, hfb, hrec, Option.some.injEq,
              Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact (ShapeState.freshAux_cacheLe hfb).trans
              (shapeIntVarAlts_cacheLe taken x vs hrec)

theorem shapeSetBits_aux_subset (taken : List String) (S : String) :
    ∀ (us : List Int) {st : ShapeState} {bits : List (Int × String)} {st' : ShapeState},
      shapeSetBits taken st S us = some (bits, st') →
      ∀ a ∈ st.aux, a ∈ st'.aux
  | [], st, bits, st', h => by
      simp only [shapeSetBits, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact fun a ha => ha
  | v :: vs, st, bits, st', h => by
      cases hfb : st.freshBool taken (.member S v) with
      | mk b st1 =>
        cases hrec : shapeSetBits taken st1 S vs with
        | none => simp [shapeSetBits, hfb, hrec] at h
        | some p =>
          cases p with
          | mk bits1 st2 =>
            simp only [shapeSetBits, hfb, hrec, Option.some.injEq,
              Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact fun a ha => shapeSetBits_aux_subset taken S vs hrec a
              (ShapeState.freshBool_aux_subset hfb a ha)

theorem shapeSetBits_cons_subset (taken : List String) (S : String) :
    ∀ (us : List Int) {st : ShapeState} {bits : List (Int × String)} {st' : ShapeState},
      shapeSetBits taken st S us = some (bits, st') →
      ∀ c ∈ st.cons, c ∈ st'.cons
  | [], st, bits, st', h => by
      simp only [shapeSetBits, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact fun c hc => hc
  | v :: vs, st, bits, st', h => by
      cases hfb : st.freshBool taken (.member S v) with
      | mk b st1 =>
        cases hrec : shapeSetBits taken st1 S vs with
        | none => simp [shapeSetBits, hfb, hrec] at h
        | some p =>
          cases p with
          | mk bits1 st2 =>
            simp only [shapeSetBits, hfb, hrec, Option.some.injEq,
              Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact fun c hc => shapeSetBits_cons_subset taken S vs hrec c
              (ShapeState.freshBool_cons_subset hfb c hc)

theorem shapeSetBits_cacheLe (taken : List String) (S : String) :
    ∀ (us : List Int) {st : ShapeState} {bits : List (Int × String)} {st' : ShapeState},
      shapeSetBits taken st S us = some (bits, st') → st.CacheLe st'
  | [], st, bits, st', h => by
      simp only [shapeSetBits, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ShapeState.CacheLe.refl st
  | v :: vs, st, bits, st', h => by
      cases hfb : st.freshBool taken (.member S v) with
      | mk b st1 =>
        cases hrec : shapeSetBits taken st1 S vs with
        | none => simp [shapeSetBits, hfb, hrec] at h
        | some p =>
          cases p with
          | mk bits1 st2 =>
            simp only [shapeSetBits, hfb, hrec, Option.some.injEq,
              Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact (ShapeState.freshAux_cacheLe hfb).trans
              (shapeSetBits_cacheLe taken S vs hrec)

theorem shapeSetVarAlts_aux_subset (taken : List String) (S : String) :
    ∀ (us : List Int) (subs : List (List Int)) {st : ShapeState}
      {alts : List ShapeAlt} {st' : ShapeState},
      shapeSetVarAlts taken st S us subs = some (alts, st') →
      ∀ a ∈ st.aux, a ∈ st'.aux
  | us, subs, st, alts, st', h => by
      unfold shapeSetVarAlts at h
      cases hb : shapeSetBits taken st S us with
      | none => simp [hb] at h
      | some p =>
        cases p with
        | mk bits st1 =>
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact shapeSetBits_aux_subset taken S us hb

theorem shapeSetVarAlts_cons_subset (taken : List String) (S : String) :
    ∀ (us : List Int) (subs : List (List Int)) {st : ShapeState}
      {alts : List ShapeAlt} {st' : ShapeState},
      shapeSetVarAlts taken st S us subs = some (alts, st') →
      ∀ c ∈ st.cons, c ∈ st'.cons
  | us, subs, st, alts, st', h => by
      unfold shapeSetVarAlts at h
      cases hb : shapeSetBits taken st S us with
      | none => simp [hb] at h
      | some p =>
        cases p with
        | mk bits st1 =>
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact shapeSetBits_cons_subset taken S us hb

theorem shapeSetVarAlts_cacheLe (taken : List String) (S : String) :
    ∀ (us : List Int) (subs : List (List Int)) {st : ShapeState}
      {alts : List ShapeAlt} {st' : ShapeState},
      shapeSetVarAlts taken st S us subs = some (alts, st') → st.CacheLe st'
  | us, subs, st, alts, st', h => by
      unfold shapeSetVarAlts at h
      cases hb : shapeSetBits taken st S us with
      | none => simp [hb] at h
      | some p =>
        cases p with
        | mk bits st1 =>
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact shapeSetBits_cacheLe taken S us hb

theorem shapeAlts_aux_subset {L : ShapeLookup} (taken : List String) :
    ∀ {st : ShapeState} {e : BasicExpr} {alts : List ShapeAlt} {st' : ShapeState},
      shapeAlts L taken st e = some (alts, st') → ∀ a ∈ st.aux, a ∈ st'.aux
  | st, .lit l, alts, st', h => by
      cases l with
      | int k => simp only [shapeAlts, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact fun a ha => ha
      | bool b => simp only [shapeAlts, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact fun a ha => ha
      | set sl => simp only [shapeAlts, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact fun a ha => ha
  | st, .ident x, alts, st', h => by
      cases hv : L.intV x.name with
      | some vals =>
          simp only [shapeAlts, hv] at h
          exact shapeIntVarAlts_aux_subset taken x.name vals h
      | none =>
          cases hu : L.setU x.name with
          | some us =>
              simp only [shapeAlts, hv, hu] at h
              by_cases hlen : us.length ≤ 10
              · simp only [if_pos hlen] at h
                exact shapeSetVarAlts_aux_subset taken x.name us (shapeSublists us) h
              · simp only [if_neg hlen] at h
                exact absurd h (by simp)
          | none =>
              simp only [shapeAlts, hv, hu] at h
              cases hb : L.isBool x.name with
              | true =>
                  simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  exact fun a ha => ha
              | false => simp [hb] at h

theorem shapeAlts_cons_subset {L : ShapeLookup} (taken : List String) :
    ∀ {st : ShapeState} {e : BasicExpr} {alts : List ShapeAlt} {st' : ShapeState},
      shapeAlts L taken st e = some (alts, st') → ∀ c ∈ st.cons, c ∈ st'.cons
  | st, .lit l, alts, st', h => by
      cases l with
      | int k => simp only [shapeAlts, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact fun c hc => hc
      | bool b => simp only [shapeAlts, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact fun c hc => hc
      | set sl => simp only [shapeAlts, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact fun c hc => hc
  | st, .ident x, alts, st', h => by
      cases hv : L.intV x.name with
      | some vals =>
          simp only [shapeAlts, hv] at h
          exact shapeIntVarAlts_cons_subset taken x.name vals h
      | none =>
          cases hu : L.setU x.name with
          | some us =>
              simp only [shapeAlts, hv, hu] at h
              by_cases hlen : us.length ≤ 10
              · simp only [if_pos hlen] at h
                exact shapeSetVarAlts_cons_subset taken x.name us (shapeSublists us) h
              · simp only [if_neg hlen] at h
                exact absurd h (by simp)
          | none =>
              simp only [shapeAlts, hv, hu] at h
              cases hb : L.isBool x.name with
              | true =>
                  simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  exact fun c hc => hc
              | false => simp [hb] at h

theorem shapeAlts_cacheLe {L : ShapeLookup} (taken : List String) :
    ∀ {st : ShapeState} {e : BasicExpr} {alts : List ShapeAlt} {st' : ShapeState},
      shapeAlts L taken st e = some (alts, st') → st.CacheLe st'
  | st, .lit l, alts, st', h => by
      cases l with
      | int k => simp only [shapeAlts, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ShapeState.CacheLe.refl st
      | bool b => simp only [shapeAlts, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ShapeState.CacheLe.refl st
      | set sl => simp only [shapeAlts, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ShapeState.CacheLe.refl st
  | st, .ident x, alts, st', h => by
      cases hv : L.intV x.name with
      | some vals =>
          simp only [shapeAlts, hv] at h
          exact shapeIntVarAlts_cacheLe taken x.name vals h
      | none =>
          cases hu : L.setU x.name with
          | some us =>
              simp only [shapeAlts, hv, hu] at h
              by_cases hlen : us.length ≤ 10
              · simp only [if_pos hlen] at h
                exact shapeSetVarAlts_cacheLe taken x.name us (shapeSublists us) h
              · simp only [if_neg hlen] at h
                exact absurd h (by simp)
          | none =>
              simp only [shapeAlts, hv, hu] at h
              cases hb : L.isBool x.name with
              | true =>
                  simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  exact ShapeState.CacheLe.refl st
              | false => simp [hb] at h

theorem shapeAltsList_aux_subset {L : ShapeLookup} (taken : List String) :
    ∀ {st : ShapeState} {flat : List BasicExpr} {alts : List (List ShapeAlt)}
      {st' : ShapeState},
      shapeAltsList L taken st flat = some (alts, st') →
      ∀ a ∈ st.aux, a ∈ st'.aux
  | st, [], alts, st', h => by
      simp only [shapeAltsList, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact fun a ha => ha
  | st, e :: es, alts, st', h => by
      cases ha : shapeAlts L taken st e with
      | none => simp [shapeAltsList, ha] at h
      | some p =>
        cases p with
        | mk as st1 =>
          cases hr : shapeAltsList L taken st1 es with
          | none => simp [shapeAltsList, ha, hr] at h
          | some q =>
            cases q with
            | mk rest st2 =>
              simp only [shapeAltsList, ha, hr, Option.some.injEq,
                Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact fun a ha' => shapeAltsList_aux_subset taken hr a
                (shapeAlts_aux_subset taken ha a ha')

theorem shapeAltsList_cons_subset {L : ShapeLookup} (taken : List String) :
    ∀ {st : ShapeState} {flat : List BasicExpr} {alts : List (List ShapeAlt)}
      {st' : ShapeState},
      shapeAltsList L taken st flat = some (alts, st') →
      ∀ c ∈ st.cons, c ∈ st'.cons
  | st, [], alts, st', h => by
      simp only [shapeAltsList, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact fun c hc => hc
  | st, e :: es, alts, st', h => by
      cases ha : shapeAlts L taken st e with
      | none => simp [shapeAltsList, ha] at h
      | some p =>
        cases p with
        | mk as st1 =>
          cases hr : shapeAltsList L taken st1 es with
          | none => simp [shapeAltsList, ha, hr] at h
          | some q =>
            cases q with
            | mk rest st2 =>
              simp only [shapeAltsList, ha, hr, Option.some.injEq,
                Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact fun c hc => shapeAltsList_cons_subset taken hr c
                (shapeAlts_cons_subset taken ha c hc)

theorem shapeAltsList_cacheLe {L : ShapeLookup} (taken : List String) :
    ∀ {st : ShapeState} {flat : List BasicExpr} {alts : List (List ShapeAlt)}
      {st' : ShapeState},
      shapeAltsList L taken st flat = some (alts, st') → st.CacheLe st'
  | st, [], alts, st', h => by
      simp only [shapeAltsList, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ShapeState.CacheLe.refl st
  | st, e :: es, alts, st', h => by
      cases ha : shapeAlts L taken st e with
      | none => simp [shapeAltsList, ha] at h
      | some p =>
        cases p with
        | mk as st1 =>
          cases hr : shapeAltsList L taken st1 es with
          | none => simp [shapeAltsList, ha, hr] at h
          | some q =>
            cases q with
            | mk rest st2 =>
              simp only [shapeAltsList, ha, hr, Option.some.injEq,
                Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact (shapeAlts_cacheLe taken ha).trans
                (shapeAltsList_cacheLe taken hr)

theorem shapeIntVarAlts_spec {taken : List String} {st : ShapeState}
    {x : String} {vals : List Int} {alts : List ShapeAlt} {st' : ShapeState}
    {s : Store} {i : Int}
    (h : shapeIntVarAlts taken st x vals = some (alts, st'))
    (hdefs : st'.DefHolds s)
    (hx : s (Ident.mk x) = some (.int i)) :
    (∀ a ∈ alts, a.True s → a.val = .int i) ∧
      (∀ a ∈ alts, ShapeAlt.BoolNames s a) ∧
      (i ∈ vals → ∃ a ∈ alts, a.True s) := by
  induction vals generalizing st alts st' with
  | nil =>
      simp only [shapeIntVarAlts, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun a ha => absurd ha (by simp), fun a ha => absurd ha (by simp),
        fun hi => absurd hi (by simp)⟩
  | cons v vs ih =>
      cases hfb : st.freshBool taken (.eq x v) with
      | mk b st1 =>
        cases hrec : shapeIntVarAlts taken st1 x vs with
        | none => simp [shapeIntVarAlts, hfb, hrec] at h
        | some p =>
          cases p with
          | mk alts1 st2 =>
            simp only [shapeIntVarAlts, hfb, hrec, Option.some.injEq,
              Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hdefs1 : st1.DefHolds s :=
              ShapeState.DefHolds.mono (st := st1) (st' := st2)
                (shapeIntVarAlts_aux_subset taken x vs hrec)
                (shapeIntVarAlts_cacheLe taken x vs hrec) hdefs
            have hbitdef : (⟨b, .par .bool, .eq x v⟩ : ShapeAux).definition.Holds
                fullInterp s :=
              ShapeState.freshAux_def hfb hdefs1
            obtain ⟨i', hxi', hb⟩ := (ShapeAux.holds_eq x v b s).mp hbitdef
            have hi' : i' = i := Value.int.inj (Option.some.inj (hxi'.symm.trans hx))
            have hsound1 := (ih hrec hdefs).1
            have hbool1 := (ih hrec hdefs).2.1
            have hex1 := (ih hrec hdefs).2.2
            refine ⟨?_, ?_, ?_⟩
            · intro a ha hat
              rcases List.mem_cons.mp ha with rfl | ha
              · have hbt : s (Ident.mk b) = some (.bool true) := hat.1 b (by simp)
                rw [hb] at hbt
                have hiv : i' = v := of_decide_eq_true (Value.bool.inj (Option.some.inj hbt))
                exact congrArg Value.int ((hi'.symm.trans hiv).symm)
              · exact hsound1 a ha hat
            · intro a ha
              rcases List.mem_cons.mp ha with rfl | ha
              · refine ⟨?_, ?_⟩
                · intro y hy
                  rcases List.mem_cons.mp hy with rfl | hy
                  · rw [hb]
                    exact ⟨decide (i' = v), rfl⟩
                  · simp at hy
                · intro y hy
                  simp at hy
              · exact hbool1 a ha
            · intro hi
              rcases List.mem_cons.mp hi with hiv | hi'
              · refine ⟨⟨.int v, [b], []⟩, by simp, ?_⟩
                refine ⟨?_, ?_⟩
                · intro y hy
                  rcases List.mem_cons.mp hy with rfl | hy
                  · rw [hb]
                    simp [hi', hiv]
                  · simp at hy
                · intro y hy
                  simp at hy
              · obtain ⟨a, ha, hat⟩ := hex1 hi'
                exact ⟨a, List.mem_cons_of_mem _ ha, hat⟩


/-! ## Membership bits for set alternatives -/

/-- Every membership bit is allocated for a value of the universe. -/
theorem shapeSetBits_fst_mem {taken : List String} {S : String} :
    ∀ {us : List Int} {st : ShapeState} {bits : List (Int × String)}
      {st' : ShapeState},
      shapeSetBits taken st S us = some (bits, st') → ∀ p ∈ bits, p.1 ∈ us
  | [], st, bits, st', h => by
      simp only [shapeSetBits, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      intro p hp
      simp at hp
  | v :: vs, st, bits, st', h => by
      cases hfb : st.freshBool taken (.member S v) with
      | mk b st1 =>
        cases hrec : shapeSetBits taken st1 S vs with
        | none => simp [shapeSetBits, hfb, hrec] at h
        | some q =>
          cases q with
          | mk bits1 st2 =>
            simp only [shapeSetBits, hfb, hrec, Option.some.injEq,
              Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (shapeSetBits_fst_mem hrec p hp)

/-- The membership bits read the actual set membership. -/
theorem shapeSetBits_spec {taken : List String} {S : String}
    {us : List Int} {st : ShapeState} {bits : List (Int × String)}
    {st' : ShapeState} {s : Store} {sv : IntSetValue}
    (h : shapeSetBits taken st S us = some (bits, st'))
    (hdefs : st'.DefHolds s)
    (hS : s (Ident.mk S) = some (.setOfInt sv)) :
    (∀ p ∈ bits, s (Ident.mk p.2) = some (.bool (decide (sv.Contains p.1)))) ∧
      (∀ v ∈ us, ∃ b, (v, b) ∈ bits) := by
  induction us generalizing st bits st' with
  | nil =>
      simp only [shapeSetBits, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun p hp => absurd hp (by simp), fun v hv => absurd hv (by simp)⟩
  | cons v vs ih =>
      cases hfb : st.freshBool taken (.member S v) with
      | mk b st1 =>
        cases hrec : shapeSetBits taken st1 S vs with
        | none => simp [shapeSetBits, hfb, hrec] at h
        | some q =>
          cases q with
          | mk bits1 st2 =>
            simp only [shapeSetBits, hfb, hrec, Option.some.injEq,
              Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hdefs1 : st1.DefHolds s :=
              ShapeState.DefHolds.mono (st := st1) (st' := st2)
                (shapeSetBits_aux_subset taken S vs hrec)
                (shapeSetBits_cacheLe taken S vs hrec) hdefs
            have hbitdef :
                (⟨b, .par .bool, .member S v⟩ : ShapeAux).definition.Holds
                  fullInterp s :=
              ShapeState.freshAux_def hfb hdefs1
            obtain ⟨sv', hsv', hbit⟩ :=
              (ShapeAux.holds_member S v b s).mp hbitdef
            have hsvEq : sv' = sv := by
              have h := Option.some.inj (hsv'.symm.trans hS)
              simpa using h
            subst hsvEq
            refine ⟨?_, ?_⟩
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp
              · exact hbit
              · exact (ih hrec hdefs).1 p hp
            · intro w hw
              rcases List.mem_cons.mp hw with rfl | hw
              · exact ⟨b, by simp⟩
              · obtain ⟨b', hb'⟩ := (ih hrec hdefs).2 w hw
                exact ⟨b', List.mem_cons_of_mem _ hb'⟩

/-- A value in the positive part of a set alternative lies in the subset. -/
theorem shapeAltOfBits_pos {bits : List (Int × String)} {sub : List Int} {b : String} :
    b ∈ (shapeAltOfBits bits sub).pos ↔ ∃ v, (v, b) ∈ bits ∧ v ∈ sub := by
  simp only [shapeAltOfBits, List.mem_filterMap]
  constructor
  · rintro ⟨⟨v, b'⟩, hmem, hif⟩
    by_cases hv : v ∈ sub
    · rw [if_pos hv] at hif
      obtain rfl := Option.some.inj hif
      exact ⟨v, hmem, hv⟩
    · rw [if_neg hv] at hif
      simp at hif
  · rintro ⟨v, hmem, hv⟩
    exact ⟨⟨v, b⟩, hmem, by simp [hv]⟩

/-- A value in the negative part of a set alternative lies outside the subset. -/
theorem shapeAltOfBits_neg {bits : List (Int × String)} {sub : List Int} {b : String} :
    b ∈ (shapeAltOfBits bits sub).neg ↔ ∃ v, (v, b) ∈ bits ∧ v ∉ sub := by
  simp only [shapeAltOfBits, List.mem_filterMap]
  constructor
  · rintro ⟨⟨v, b'⟩, hmem, hif⟩
    by_cases hv : v ∈ sub
    · rw [if_pos hv] at hif
      simp at hif
    · rw [if_neg hv] at hif
      obtain rfl := Option.some.inj hif
      exact ⟨v, hmem, hv⟩
  · rintro ⟨v, hmem, hv⟩
    exact ⟨⟨v, b⟩, hmem, by simp [hv]⟩

/-- Every alternative produced by `shapeAltOfBits` lists Boolean names. -/
theorem shapeAltOfBits_boolNames {s : Store} {bits : List (Int × String)}
    {sub : List Int} {sv : IntSetValue}
    (hbits : ∀ p ∈ bits, s (Ident.mk p.2) = some (.bool (decide (sv.Contains p.1)))) :
    ShapeAlt.BoolNames s (shapeAltOfBits bits sub) := by
  constructor
  · intro b hb
    rw [shapeAltOfBits_pos] at hb
    obtain ⟨v, hvbits, _⟩ := hb
    exact ⟨decide (sv.Contains v), hbits (v, b) hvbits⟩
  · intro b hb
    rw [shapeAltOfBits_neg] at hb
    obtain ⟨v, hvbits, _⟩ := hb
    exact ⟨decide (sv.Contains v), hbits (v, b) hvbits⟩

/-- The alternative for the actual membership subset is true. -/
theorem shapeAltOfBits_filter_true {s : Store} {bits : List (Int × String)}
    {us sub : List Int} {sv : IntSetValue}
    (hbits : ∀ p ∈ bits, s (Ident.mk p.2) = some (.bool (decide (sv.Contains p.1))))
    (hcover : ∀ p ∈ bits, p.1 ∈ us)
    (hsub : sub = us.filter (fun v => decide (sv.Contains v))) :
    (shapeAltOfBits bits sub).True s := by
  subst hsub
  constructor
  · intro b hb
    rw [shapeAltOfBits_pos] at hb
    obtain ⟨v, hvbits, hvsub⟩ := hb
    have hp : decide (sv.Contains v) = true := (List.mem_filter.mp hvsub).2
    rw [hbits (v, b) hvbits, hp]
  · intro b hb
    rw [shapeAltOfBits_neg] at hb
    obtain ⟨v, hvbits, hvsub⟩ := hb
    have hvus : v ∈ us := hcover (v, b) hvbits
    have hp : decide (sv.Contains v) = false := by
      by_cases hc : sv.Contains v
      · have : v ∈ us.filter (fun v => decide (sv.Contains v)) :=
          List.mem_filter.mpr ⟨hvus, by simp [hc]⟩
        exact absurd this hvsub
      · simp [hc]
    rw [hbits (v, b) hvbits, hp]

/-- The alternatives of a set variable are Boolean-named and semantically
    equal to the actual set value whenever they are true. -/
theorem shapeSetVarAlts_spec {taken : List String} {S : String}
    {us : List Int} {subs : List (List Int)} {st : ShapeState}
    {alts : List ShapeAlt} {st' : ShapeState} {s : Store} {sv : IntSetValue}
    (h : shapeSetVarAlts taken st S us subs = some (alts, st'))
    (hdefs : st'.DefHolds s)
    (hS : s (Ident.mk S) = some (.setOfInt sv))
    (hdecl : ∀ w, w ∉ us → ¬ sv.Contains w)
    (hsub : ∀ sub ∈ subs, ∀ v ∈ sub, v ∈ us) :
    (∀ a ∈ alts, ShapeAlt.BoolNames s a) ∧
      (∀ a ∈ alts, a.True s → Value.SemEq a.val (.setOfInt sv)) := by
  unfold shapeSetVarAlts at h
  cases hb : shapeSetBits taken st S us with
  | none => simp [hb] at h
  | some q =>
    cases q with
    | mk bits st1 =>
      simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hbits := shapeSetBits_spec hb hdefs hS
      have hcover := shapeSetBits_fst_mem hb
      constructor
      · intro a ha
        obtain ⟨sub, hsubmem, rfl⟩ := List.mem_map.mp ha
        exact shapeAltOfBits_boolNames hbits.1
      · intro a ha
        obtain ⟨sub, hsubmem, rfl⟩ := List.mem_map.mp ha
        intro hat x
        constructor
        · intro hx
          have hxus : x ∈ us := hsub sub hsubmem x hx
          obtain ⟨b, hb⟩ := hbits.2 x hxus
          have hbpos : b ∈ (shapeAltOfBits bits sub).pos := by
            rw [shapeAltOfBits_pos]
            exact ⟨x, hb, hx⟩
          have hbt : s (Ident.mk b) = some (.bool true) := hat.1 b hbpos
          have hval := hbits.1 (x, b) hb
          rw [hval] at hbt
          exact of_decide_eq_true (Value.bool.inj (Option.some.inj hbt))
        · intro hc
          by_cases hx : x ∈ sub
          · exact hx
          · by_cases hxus : x ∈ us
            · obtain ⟨b, hb⟩ := hbits.2 x hxus
              have hbneg : b ∈ (shapeAltOfBits bits sub).neg := by
                rw [shapeAltOfBits_neg]
                exact ⟨x, hb, hx⟩
              have hbf : s (Ident.mk b) = some (.bool false) := hat.2 b hbneg
              have hval := hbits.1 (x, b) hb
              rw [hval] at hbf
              exact absurd hc (of_decide_eq_false (Value.bool.inj (Option.some.inj hbf)))
            · exact absurd hc (hdecl x hxus)

/-- The alternative for the actual membership subset exists. -/
theorem shapeSetVarAlts_exists {taken : List String} {S : String}
    {us : List Int} {subs : List (List Int)} {st : ShapeState}
    {alts : List ShapeAlt} {st' : ShapeState} {s : Store} {sv : IntSetValue}
    (h : shapeSetVarAlts taken st S us subs = some (alts, st'))
    (hdefs : st'.DefHolds s)
    (hS : s (Ident.mk S) = some (.setOfInt sv))
    (hdecl : ∀ w, w ∉ us → ¬ sv.Contains w)
    (hmem : (us.filter (fun v => decide (sv.Contains v))) ∈ subs) :
    ∃ a ∈ alts, a.True s := by
  unfold shapeSetVarAlts at h
  cases hb : shapeSetBits taken st S us with
  | none => simp [hb] at h
  | some q =>
    cases q with
    | mk bits st1 =>
      simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hbits := shapeSetBits_spec hb hdefs hS
      refine ⟨shapeAltOfBits bits (us.filter (fun v => decide (sv.Contains v))),
        List.mem_map.mpr ⟨_, hmem, rfl⟩, ?_⟩
      exact shapeAltOfBits_filter_true hbits.1 (shapeSetBits_fst_mem hb) rfl

/-! ## Boolean alternatives -/

theorem shapeBoolVarAlts_boolNames {x : String} {s : Store}
    (hx : ∃ b, s (Ident.mk x) = some (.bool b)) :
    ∀ a ∈ shapeBoolVarAlts x, ShapeAlt.BoolNames s a := by
  intro a ha
  simp only [shapeBoolVarAlts, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact ⟨fun y hy => by
      simp only [List.mem_singleton] at hy
      subst hy
      exact hx, fun y hy => by simp at hy⟩
  · exact ⟨fun y hy => by simp at hy, fun y hy => by
      simp only [List.mem_singleton] at hy
      subst hy
      exact hx⟩

theorem shapeBoolVarAlts_sound {x : String} {s : Store} {p : Bool}
    (hx : s (Ident.mk x) = some (.bool p)) {a : ShapeAlt}
    (ha : a ∈ shapeBoolVarAlts x) (ht : a.True s) :
    Value.SemEq a.val (.bool p) := by
  simp only [shapeBoolVarAlts, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · have h : s (Ident.mk x) = some (.bool true) := ht.1 x (by simp)
    rw [hx] at h
    have hp : p = true := Value.bool.inj (Option.some.inj h)
    subst hp
    rfl
  · have h : s (Ident.mk x) = some (.bool false) := ht.2 x (by simp)
    rw [hx] at h
    have hp : p = false := Value.bool.inj (Option.some.inj h)
    subst hp
    rfl

theorem shapeBoolVarAlts_exists {x : String} {s : Store} {p : Bool}
    (hx : s (Ident.mk x) = some (.bool p)) :
    ∃ a ∈ shapeBoolVarAlts x, a.True s := by
  cases p
  · exact ⟨⟨.bool false, [], [x]⟩, by simp [shapeBoolVarAlts],
      by simp [ShapeAlt.True, hx]⟩
  · exact ⟨⟨.bool true, [x], []⟩, by simp [shapeBoolVarAlts],
      by simp [ShapeAlt.True, hx]⟩

/-! ## Literal alternatives -/

theorem shapeAlt_nil_spec {s : Store} {d v : Value} (hv : v = d)
    (hd : Value.IsBase d) :
    (∀ a ∈ ([⟨d, [], []⟩] : List ShapeAlt), ShapeAlt.BoolNames s a) ∧
      (∀ a ∈ ([⟨d, [], []⟩] : List ShapeAlt), a.True s → Value.SemEq a.val v) ∧
      (∃ a ∈ ([⟨d, [], []⟩] : List ShapeAlt), a.True s) := by
  rw [hv]
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    exact ⟨fun y hy => by simp at hy, fun y hy => by simp at hy⟩
  · intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    intro _
    cases d with
    | bool b => rfl
    | int i => rfl
    | setOfInt sv => intro x; rfl
    | array xs => simp [Value.IsBase] at hd
  · exact ⟨⟨d, [], []⟩, by simp, by simp [ShapeAlt.True]⟩


/-! ## Alternative specifications -/

/-- Every candidate of an argument is a base value, lists only Boolean
    names, and is semantically equal to the actual value whenever its
    conjunction holds. -/
def ShapeAltCorr (s : Store) (a : ShapeAlt) (v : Value) : Prop :=
  Value.IsBase a.val ∧ ShapeAlt.BoolNames s a ∧
    (a.True s → Value.SemEq a.val v)

/-- A nonempty candidate list whose elements satisfy `ShapeAltCorr` and at
    least one of which is true. -/
def ShapeAltsCorr (s : Store) (as : List ShapeAlt) (v : Value) : Prop :=
  (∀ a ∈ as, ShapeAltCorr s a v) ∧ ∃ a ∈ as, a.True s

/-- Positionwise `ShapeAltsCorr` between a per-argument alternative list
    and the actual argument values. -/
def ShapeAltsListCorr (s : Store) (alts : List (List ShapeAlt))
    (vals : List Value) : Prop :=
  Forall2 (fun as v => ShapeAltsCorr s as v) alts vals

theorem shapeAltOfBits_isBase (bits : List (Int × String)) (sub : List Int) :
    Value.IsBase (shapeAltOfBits bits sub).val := by
  simp [shapeAltOfBits, Value.IsBase]

theorem shapeBoolVarAlts_isBase (x : String) :
    ∀ a ∈ shapeBoolVarAlts x, Value.IsBase a.val := by
  intro a ha
  simp only [shapeBoolVarAlts, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> simp [Value.IsBase]

theorem shapeIntVarAlts_isBase (taken : List String) (x : String) :
    ∀ (vals : List Int) {st : ShapeState} {alts : List ShapeAlt} {st' : ShapeState},
      shapeIntVarAlts taken st x vals = some (alts, st') →
      ∀ a ∈ alts, Value.IsBase a.val
  | [], st, alts, st', h => by
      simp only [shapeIntVarAlts, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      intro a ha
      simp at ha
  | v :: vs, st, alts, st', h => by
      cases hfb : st.freshBool taken (.eq x v) with
      | mk b st1 =>
        cases hrec : shapeIntVarAlts taken st1 x vs with
        | none => simp [shapeIntVarAlts, hfb, hrec] at h
        | some p =>
          cases p with
          | mk alts1 st2 =>
            simp only [shapeIntVarAlts, hfb, hrec, Option.some.injEq,
              Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            intro a ha
            rcases List.mem_cons.mp ha with rfl | ha
            · simp [Value.IsBase]
            · exact shapeIntVarAlts_isBase taken x vs hrec a ha

theorem shapeSetVarAlts_isBase (taken : List String) (S : String) :
    ∀ (us : List Int) (subs : List (List Int)) {st : ShapeState}
      {alts : List ShapeAlt} {st' : ShapeState},
      shapeSetVarAlts taken st S us subs = some (alts, st') →
      ∀ a ∈ alts, Value.IsBase a.val
  | us, subs, st, alts, st', h => by
      unfold shapeSetVarAlts at h
      cases hb : shapeSetBits taken st S us with
      | none => simp [hb] at h
      | some p =>
        cases p with
        | mk bits st1 =>
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          intro a ha
          obtain ⟨sub, _, rfl⟩ := List.mem_map.mp ha
          exact shapeAltOfBits_isBase bits sub

theorem shapeLiteral_isBase (l : BasicLiteral) : Value.IsBase l.denote := by
  cases l <;> simp [BasicLiteral.denote, SetLiteral.denote, Value.IsBase]

theorem valueSemEq_refl {v : Value} (hv : Value.IsBase v) : Value.SemEq v v := by
  cases v with
  | bool b => rfl
  | int i => rfl
  | setOfInt sv => intro x; rfl
  | array xs => simp [Value.IsBase] at hv

theorem shapeAlts_spec {m : Model} {taken : List String} {st : ShapeState}
    {e : BasicExpr} {alts : List ShapeAlt} {st' : ShapeState}
    {s : Store} {v : Value}
    (h : shapeAlts (ShapeLookup.spec m) taken st e = some (alts, st'))
    (hdefs : st'.DefHolds s)
    (hval : e.eval s = some v)
    (hint : ShapeIntDomains m s) (hset : ShapeSetDomains m s)
    (hbool : ShapeBoolDomains m s) :
    ShapeAltsCorr s alts v := by
  cases e with
  | lit l =>
      cases l with
      | int k =>
          simp only [shapeAlts, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hv : v = .int k := by
            simpa [BasicExpr.eval, BasicLiteral.denote] using hval.symm
          subst hv
          have hspec := shapeAlt_nil_spec (s := s) (d := .int k) rfl
            (by simp [Value.IsBase])
          refine ⟨?_, ⟨⟨.int k, [], []⟩, by simp, by simp [ShapeAlt.True]⟩⟩
          intro a ha
          simp only [List.mem_singleton] at ha
          subst ha
          exact ⟨by simp [Value.IsBase], hspec.1 _ (by simp),
            hspec.2.1 _ (by simp)⟩
      | bool b =>
          simp only [shapeAlts, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hv : v = .bool b := by
            simpa [BasicExpr.eval, BasicLiteral.denote] using hval.symm
          subst hv
          have hspec := shapeAlt_nil_spec (s := s) (d := .bool b) rfl
            (by simp [Value.IsBase])
          refine ⟨?_, ⟨⟨.bool b, [], []⟩, by simp, by simp [ShapeAlt.True]⟩⟩
          intro a ha
          simp only [List.mem_singleton] at ha
          subst ha
          exact ⟨by simp [Value.IsBase], hspec.1 _ (by simp),
            hspec.2.1 _ (by simp)⟩
      | set sl =>
          simp only [shapeAlts, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hv : v = .setOfInt sl.denote := by
            simpa [BasicExpr.eval, BasicLiteral.denote, SetLiteral.denote]
              using hval.symm
          subst hv
          have hspec := shapeAlt_nil_spec (s := s) (d := .setOfInt sl.denote) rfl
            (by simp [Value.IsBase])
          refine ⟨?_, ⟨⟨.setOfInt sl.denote, [], []⟩, by simp,
            by simp [ShapeAlt.True]⟩⟩
          intro a ha
          simp only [List.mem_singleton] at ha
          subst ha
          exact ⟨by simp [Value.IsBase], hspec.1 _ (by simp),
            hspec.2.1 _ (by simp)⟩
  | ident x =>
      simp only [shapeAlts, ShapeLookup.spec] at h
      cases hv : modelIntValues? m x.name with
      | some vals =>
          simp only [hv] at h
          obtain ⟨⟨i, hxi⟩, hi⟩ := hint x.name vals hv
          have hval' : s (Ident.mk x.name) = some v := by
            simpa [BasicExpr.eval] using hval
          have hv' : v = .int i := Option.some.inj (hval'.symm.trans hxi)
          obtain ⟨hsound, hbn, hex⟩ := shapeIntVarAlts_spec h hdefs hxi
          refine ⟨?_, ?_⟩
          · intro a ha
            refine ⟨shapeIntVarAlts_isBase taken x.name vals h a ha,
              hbn a ha, ?_⟩
            intro hat
            rw [hv', hsound a ha hat]
            exact valueSemEq_refl (by simp [Value.IsBase])
          · exact hex (hi i hxi)
      | none =>
          cases hu : modelSetUniverse? m x.name with
          | some us =>
              simp only [hv, hu] at h
              by_cases hlen : us.length ≤ 10
              · simp only [if_pos hlen] at h
                obtain ⟨sv, hsv⟩ := hset.1 x.name us hu
                have hval' : s (Ident.mk x.name) = some v := by
                  simpa [BasicExpr.eval] using hval
                have hv' : v = .setOfInt sv :=
                  Option.some.inj (hval'.symm.trans hsv)
                have hdecl := hset.not_contains hu hsv
                have hsub : ∀ sub ∈ shapeSublists us, ∀ v ∈ sub, v ∈ us :=
                  fun sub hmem => shapeSublists_subset hmem
                obtain ⟨hbn, hsound⟩ :=
                  shapeSetVarAlts_spec h hdefs hsv hdecl hsub
                refine ⟨?_, ?_⟩
                · intro a ha
                  refine ⟨shapeSetVarAlts_isBase taken x.name us
                      (shapeSublists us) h a ha, hbn a ha, ?_⟩
                  intro hat
                  rw [hv']
                  exact hsound a ha hat
                · obtain ⟨a, ha, hat⟩ :=
                    shapeSetVarAlts_exists h hdefs hsv hdecl
                      (filter_mem_shapeSublists (fun v => decide (sv.Contains v)) us)
                  exact ⟨a, ha, hat⟩
              · rw [if_neg hlen] at h
                cases h
          | none =>
              simp only [hv, hu] at h
              cases hb : modelIsBool? m x.name with
              | true =>
                  simp only [hv, hu, hb, if_true] at h
                  obtain ⟨rfl, rfl⟩ := h
                  obtain ⟨p, hp⟩ := hbool x.name hb
                  have hval' : s (Ident.mk x.name) = some v := by
                    simpa [BasicExpr.eval] using hval
                  have hv' : v = .bool p :=
                    Option.some.inj (hval'.symm.trans hp)
                  refine ⟨?_, ?_⟩
                  · intro a ha
                    refine ⟨shapeBoolVarAlts_isBase x.name a ha,
                      shapeBoolVarAlts_boolNames ⟨p, hp⟩ a ha, ?_⟩
                    intro hat
                    rw [hv']
                    exact shapeBoolVarAlts_sound hp ha hat
                  · exact shapeBoolVarAlts_exists hp
              | false => simp [hb] at h

theorem shapeAltsList_spec {m : Model} {taken : List String} {st : ShapeState}
    {flat : List BasicExpr} {alts : List (List ShapeAlt)} {st' : ShapeState}
    {s : Store} {vals : List Value}
    (h : shapeAltsList (ShapeLookup.spec m) taken st flat = some (alts, st'))
    (hdefs : st'.DefHolds s)
    (hvals : flat.mapM (BasicExpr.eval s) = some vals)
    (hint : ShapeIntDomains m s) (hset : ShapeSetDomains m s)
    (hbool : ShapeBoolDomains m s) :
    ShapeAltsListCorr s alts vals := by
  induction flat generalizing st alts st' vals with
  | nil =>
      simp only [shapeAltsList, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hvals' : vals = [] := by
        simpa [List.mapM_nil] using hvals.symm
      subst hvals'
      simp [ShapeAltsListCorr, Forall2]
  | cons e es ih =>
      obtain ⟨v, vs, hv, hvs, rfl⟩ := mapM_cons_inv hvals
      cases ha : shapeAlts (ShapeLookup.spec m) taken st e with
      | none => simp [shapeAltsList, ha] at h
      | some p =>
        cases p with
        | mk as st1 =>
          cases hr : shapeAltsList (ShapeLookup.spec m) taken st1 es with
          | none => simp [shapeAltsList, ha, hr] at h
          | some q =>
            cases q with
            | mk rest st2 =>
              simp only [shapeAltsList, ha, hr, Option.some.injEq,
                Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hdefs1 : st1.DefHolds s :=
                ShapeState.DefHolds.mono (st := st1) (st' := st2)
                  (shapeAltsList_aux_subset taken hr)
                  (shapeAltsList_cacheLe taken hr) hdefs
              have hspec := shapeAlts_spec ha hdefs1 hv hint hset hbool
              change ShapeAltsCorr s as v ∧ ShapeAltsListCorr s rest vs
              exact ⟨hspec, ih hr hdefs hvs⟩

/-! ## Combination tables -/

theorem shapeCombos_boolNames {s : Store} {alts : List (List ShapeAlt)}
    (hbn : ∀ as ∈ alts, ∀ a ∈ as, ShapeAlt.BoolNames s a) :
    ∀ c ∈ shapeCombos alts, ShapeCombo.BoolNames s c := by
  induction alts with
  | nil =>
      intro c hc
      simp only [shapeCombos, List.mem_singleton] at hc
      subst hc
      exact ⟨fun x hx => by simp at hx, fun y hy => by simp at hy⟩
  | cons as rest ih =>
      intro c hc
      simp only [shapeCombos, List.mem_flatMap, List.mem_map] at hc
      obtain ⟨c', hc', a, ha, rfl⟩ := hc
      obtain ⟨hpos1, hneg1⟩ := hbn as (by simp) a ha
      obtain ⟨hpos2, hneg2⟩ := ih (fun bs hbs => hbn bs (by simp [hbs])) c' hc'
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hpos1 x hx
        · exact hpos2 x hx
      · intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hneg1 y hy
        · exact hneg2 y hy

theorem shapeCombos_base {alts : List (List ShapeAlt)}
    (hb : ∀ as ∈ alts, ∀ a ∈ as, Value.IsBase a.val) :
    ∀ c ∈ shapeCombos alts, ∀ v ∈ c.vals, Value.IsBase v := by
  induction alts with
  | nil =>
      intro c hc v hv
      simp only [shapeCombos, List.mem_singleton] at hc
      subst hc
      simp at hv
  | cons as rest ih =>
      intro c hc v hv
      simp only [shapeCombos, List.mem_flatMap, List.mem_map] at hc
      obtain ⟨c', hc', a, ha, rfl⟩ := hc
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hb as (by simp) a ha
      · exact ih (fun bs hbs => hb bs (by simp [hbs])) c' hc' v hv

theorem shapeCombos_true_sound {s : Store} {alts : List (List ShapeAlt)}
    {vs : List Value}
    (hcorr : ShapeAltsListCorr s alts vs) :
    ∀ c ∈ shapeCombos alts, c.True s → Forall2 Value.SemEq c.vals vs := by
  induction alts generalizing vs with
  | nil =>
      cases vs with
      | nil =>
          intro c hc _
          simp only [shapeCombos, List.mem_singleton] at hc
          subst hc
          exact trivial
      | cons v vs => simp [ShapeAltsListCorr, Forall2] at hcorr
  | cons as rest ih =>
      cases vs with
      | nil => simp [ShapeAltsListCorr, Forall2] at hcorr
      | cons v vs =>
          simp only [ShapeAltsListCorr, Forall2] at hcorr
          obtain ⟨hscorr, hrest⟩ := hcorr
          intro c hc ht
          simp only [shapeCombos, List.mem_flatMap, List.mem_map] at hc
          obtain ⟨c', hc', a, ha, rfl⟩ := hc
          have ht' : c'.True s := by
            refine ⟨?_, ?_⟩
            · intro x hx
              exact ht.1 x (List.mem_append_right _ hx)
            · intro y hy
              exact ht.2 y (List.mem_append_right _ hy)
          have hta : a.True s := by
            refine ⟨?_, ?_⟩
            · intro x hx
              exact ht.1 x (List.mem_append_left _ hx)
            · intro y hy
              exact ht.2 y (List.mem_append_left _ hy)
          have hscorr' : (∀ a ∈ as, ShapeAltCorr s a v) ∧ ∃ a ∈ as, a.True s :=
            hscorr
          have haSound := (hscorr'.1 a ha).2.2 hta
          exact ⟨haSound, ih hrest c' hc' ht'⟩

theorem shapeCombos_exists_true {s : Store} {alts : List (List ShapeAlt)}
    {vs : List Value}
    (hcorr : ShapeAltsListCorr s alts vs) :
    ∃ c ∈ shapeCombos alts, c.True s ∧ Forall2 Value.SemEq c.vals vs := by
  induction alts generalizing vs with
  | nil =>
      cases vs with
      | nil =>
          exact ⟨⟨[], [], []⟩, by simp [shapeCombos],
            by simp [ShapeCombo.True], trivial⟩
      | cons v vs => simp [ShapeAltsListCorr, Forall2] at hcorr
  | cons as rest ih =>
      cases vs with
      | nil => simp [ShapeAltsListCorr, Forall2] at hcorr
      | cons v vs =>
          simp only [ShapeAltsListCorr, Forall2] at hcorr
          obtain ⟨hscorr, hrest⟩ := hcorr
          have hscorr' : (∀ a ∈ as, ShapeAltCorr s a v) ∧ ∃ a ∈ as, a.True s :=
            hscorr
          obtain ⟨a, ha, hta⟩ := hscorr'.2
          obtain ⟨c', hc', htc', hsem⟩ := ih hrest
          refine ⟨⟨a.val :: c'.vals, a.pos ++ c'.pos, a.neg ++ c'.neg⟩,
            ?_, ?_, ?_⟩
          · simp only [shapeCombos, List.mem_flatMap, List.mem_map]
            exact ⟨c', hc', a, ha, rfl⟩
          · refine ⟨?_, ?_⟩
            · intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact hta.1 x hx
              · exact htc'.1 x hx
            · intro y hy
              rcases List.mem_append.mp hy with hy | hy
              · exact hta.2 y hy
              · exact htc'.2 y hy
          · exact ⟨(hscorr.1 a ha).2.2 hta, hsem⟩

/-! ## Shape-table well-formedness -/

theorem setExtensionalNames_subset_checkable' :
    setExtensionalNames.all
      (fun n => LeanFzn.Semantics.Evaluation.checkableNames.contains n) = true := by
  decide

theorem setExtensionalNames_not_global' {n : String}
    (h : n ∈ setExtensionalNames) : n ∉ globalsNames := by
  apply std_name_not_global
  have hc := (List.all_eq_true.mp setExtensionalNames_subset_checkable') n h
  exact List.contains_iff_mem.mp hc

theorem fullInterp_std_of_not_mem' {n : String} (h : n ∉ globalsNames)
    (args : List Value) :
    fullInterp (Ident.mk n) args = stdInterp (Ident.mk n) args := by
  simp [fullInterp, h]

theorem fullInterp_setExtensional_congr' {n : String}
    (hn : n ∈ setExtensionalNames) (args args' : List Value)
    (h : Forall2 ArgCorr args args') :
    fullInterp (Ident.mk n) args ↔ fullInterp (Ident.mk n) args' := by
  have hng : n ∉ globalsNames := setExtensionalNames_not_global' hn
  rw [fullInterp_std_of_not_mem' hng, fullInterp_std_of_not_mem' hng]
  exact stdInterp_extensional_congr
    (by simpa [setExtensionalB, List.contains_iff_mem] using hn) args args' h

def ShapeTypedVal : ShapeArgType → Value → Prop
  | .boolT, v => ∃ b, v = .bool b
  | .intT, v => ∃ i, v = .int i
  | .setT, v => ∃ s, v = .setOfInt s

def ShapeListTyped (tys : List ShapeArgType) (vs : List Value) : Prop :=
  Forall2 ShapeTypedVal tys vs

def ShapeAltsTyped (tys : List ShapeArgType) (alts : List (List ShapeAlt)) : Prop :=
  Forall2 (fun t as => ∀ a ∈ as, ShapeTypedVal t a.val) tys alts

theorem shapeTypedVal_base {t : ShapeArgType} {v : Value}
    (h : ShapeTypedVal t v) : Value.IsBase v := by
  cases t with
  | boolT => obtain ⟨b, rfl⟩ := h; simp [Value.IsBase]
  | intT => obtain ⟨i, rfl⟩ := h; simp [Value.IsBase]
  | setT => obtain ⟨s, rfl⟩ := h; simp [Value.IsBase]

theorem shapeListTyped_base {tys : List ShapeArgType} {vs : List Value}
    (h : ShapeListTyped tys vs) : ∀ v ∈ vs, Value.IsBase v := by
  induction tys generalizing vs with
  | nil =>
      cases vs with
      | nil => intro v hv; cases hv
      | cons _ _ => simp [ShapeListTyped, Forall2] at h
  | cons t ts ih =>
      cases vs with
      | nil => simp [ShapeListTyped, Forall2] at h
      | cons v vs =>
          simp only [ShapeListTyped, Forall2] at h
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact shapeTypedVal_base h.1
          · exact ih h.2 w hw

theorem modelIntValues?_go_isBool_false : ∀ (ds : List VarDeclItem) (x : String)
    {vals : List Int}, modelIntValues?.go x ds = some vals →
      modelIsBool?.go x ds = false
  | [], x, vals, h => by simp [modelIntValues?.go] at h
  | d :: ds, x, vals, h => by
      cases d with
      | array ty n anns es =>
          simp only [modelIntValues?.go, modelIsBool?.go] at h ⊢
          exact modelIntValues?_go_isBool_false ds x h
      | basic ty n anns init =>
          simp only [modelIntValues?.go, modelIsBool?.go] at h ⊢
          by_cases hx : n.name = x
          · simp only [if_pos hx] at h ⊢
            cases ty with
            | par t => cases t <;> simp_all [setUniverse?]
            | intRange lo hi => simp_all [setUniverse?]
            | intSet xs => simp_all [setUniverse?]
            | setOfIntRange lo hi => simp_all [setUniverse?]
            | setOfIntSet xs => simp_all [setUniverse?]
          · simp only [if_neg hx] at h ⊢
            exact modelIntValues?_go_isBool_false ds x h

theorem modelIntValues?_isBool_false {m : Model} {x : String} {vals : List Int}
    (h : modelIntValues? m x = some vals) : modelIsBool? m x = false := by
  unfold modelIsBool?
  unfold modelIntValues? at h
  exact modelIntValues?_go_isBool_false m.variables x h

theorem modelSetUniverse?_go_isBool_false : ∀ (ds : List VarDeclItem) (x : String)
    {us : List Int}, modelSetUniverse?.go x ds = some us →
      modelIsBool?.go x ds = false
  | [], x, us, h => by simp [modelSetUniverse?.go] at h
  | d :: ds, x, us, h => by
      cases d with
      | array ty n anns es =>
          simp only [modelSetUniverse?.go, modelIsBool?.go] at h ⊢
          exact modelSetUniverse?_go_isBool_false ds x h
      | basic ty n anns init =>
          simp only [modelSetUniverse?.go, modelIsBool?.go] at h ⊢
          by_cases hx : n.name = x
          · simp only [if_pos hx] at h ⊢
            cases ty with
            | par t => cases t <;> simp_all [setUniverse?]
            | intRange lo hi => simp_all [setUniverse?]
            | intSet xs => simp_all [setUniverse?]
            | setOfIntRange lo hi => simp_all [setUniverse?]
            | setOfIntSet xs => simp_all [setUniverse?]
          · simp only [if_neg hx] at h ⊢
            exact modelSetUniverse?_go_isBool_false ds x h

theorem modelSetUniverse?_isBool_false {m : Model} {x : String} {us : List Int}
    (h : modelSetUniverse? m x = some us) : modelIsBool? m x = false := by
  unfold modelIsBool?
  unfold modelSetUniverse? at h
  exact modelSetUniverse?_go_isBool_false m.variables x h

theorem modelIntValues?_go_setUniverse_none : ∀ (ds : List VarDeclItem) (x : String)
    {vals : List Int}, modelIntValues?.go x ds = some vals →
      modelSetUniverse?.go x ds = none
  | [], x, vals, h => by simp [modelIntValues?.go] at h
  | d :: ds, x, vals, h => by
      cases d with
      | array ty n anns es =>
          simp only [modelIntValues?.go, modelSetUniverse?.go] at h ⊢
          exact modelIntValues?_go_setUniverse_none ds x h
      | basic ty n anns init =>
          simp only [modelIntValues?.go, modelSetUniverse?.go] at h ⊢
          by_cases hx : n.name = x
          · simp only [if_pos hx] at h ⊢
            cases ty with
            | par t => cases t <;> simp_all [setUniverse?, finiteIntValues?]
            | intRange lo hi => simp_all [setUniverse?, finiteIntValues?]
            | intSet xs => simp_all [setUniverse?, finiteIntValues?]
            | setOfIntRange lo hi => simp_all [setUniverse?, finiteIntValues?]
            | setOfIntSet xs => simp_all [setUniverse?, finiteIntValues?]
          · simp only [if_neg hx] at h ⊢
            exact modelIntValues?_go_setUniverse_none ds x h

theorem modelIntValues?_setUniverse_none {m : Model} {x : String} {vals : List Int}
    (h : modelIntValues? m x = some vals) : modelSetUniverse? m x = none := by
  unfold modelSetUniverse?
  unfold modelIntValues? at h
  exact modelIntValues?_go_setUniverse_none m.variables x h

theorem shapeIntVarAlts_typed {taken : List String} {x : String} :
    ∀ (vals : List Int) {st : ShapeState} {alts : List ShapeAlt} {st' : ShapeState},
      shapeIntVarAlts taken st x vals = some (alts, st') →
      ∀ a ∈ alts, ShapeTypedVal .intT a.val
  | [], st, alts, st', h => by
      simp only [shapeIntVarAlts, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      intro a ha; simp at ha
  | v :: vs, st, alts, st', h => by
      simp only [shapeIntVarAlts] at h
      cases hb : st.freshBool taken (.eq x v) with
      | mk b st1 =>
        simp only [hb] at h
        cases hr : shapeIntVarAlts taken st1 x vs with
        | none => simp [hr] at h
        | some p =>
          cases p with
          | mk alts2 st2 =>
            simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            intro a ha
            rcases List.mem_cons.mp ha with rfl | ha
            · exact ⟨v, rfl⟩
            · exact shapeIntVarAlts_typed vs hr a ha

theorem shapeSetVarAlts_typed {taken : List String} {S : String} :
    ∀ (us : List Int) (subs : List (List Int)) {st : ShapeState}
      {alts : List ShapeAlt} {st' : ShapeState},
      shapeSetVarAlts taken st S us subs = some (alts, st') →
      ∀ a ∈ alts, ShapeTypedVal .setT a.val
  | us, subs, st, alts, st', h => by
      unfold shapeSetVarAlts at h
      cases hb : shapeSetBits taken st S us with
      | none => simp [hb] at h
      | some p =>
        cases p with
        | mk bits st1 =>
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          intro a ha
          obtain ⟨sub, _, rfl⟩ := List.mem_map.mp ha
          exact ⟨_, rfl⟩

theorem shapeBoolVarAlts_typed {x : String} :
    ∀ a ∈ shapeBoolVarAlts x, ShapeTypedVal .boolT a.val := by
  intro a ha
  simp only [shapeBoolVarAlts, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> exact ⟨_, rfl⟩

theorem shapeAlts_typed {m : Model} {taken : List String} {t : ShapeArgType}
    {e : BasicExpr} {st : ShapeState} {alts : List ShapeAlt} {st' : ShapeState}
    (ht : shapeArgTypeOk (ShapeLookup.spec m) t e = true)
    (h : shapeAlts (ShapeLookup.spec m) taken st e = some (alts, st')) :
    ∀ a ∈ alts, ShapeTypedVal t a.val := by
  cases t with
  | boolT =>
    cases e with
    | lit l =>
      cases l with
      | bool b =>
        simp only [shapeAlts, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        intro a ha
        simp only [List.mem_singleton] at ha
        subst ha
        exact ⟨b, rfl⟩
      | int k => simp [shapeArgTypeOk] at ht
      | set sl => simp [shapeArgTypeOk] at ht
    | ident x =>
      simp only [shapeArgTypeOk, ShapeLookup.spec] at ht
      simp only [shapeAlts, ShapeLookup.spec] at h
      cases hv : modelIntValues? m x.name with
      | some vals =>
          rw [modelIntValues?_isBool_false hv] at ht
          simp at ht
      | none =>
        cases hu : modelSetUniverse? m x.name with
        | some us =>
            rw [modelSetUniverse?_isBool_false hu] at ht
            simp at ht
        | none =>
          simp only [hv, hu, ht] at h
          obtain ⟨rfl, rfl⟩ := h
          exact shapeBoolVarAlts_typed
  | intT =>
    cases e with
    | lit l =>
      cases l with
      | bool b => simp [shapeArgTypeOk] at ht
      | int k =>
        simp only [shapeAlts, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        intro a ha
        simp only [List.mem_singleton] at ha
        subst ha
        exact ⟨k, rfl⟩
      | set sl => simp [shapeArgTypeOk] at ht
    | ident x =>
      simp only [shapeArgTypeOk, ShapeLookup.spec] at ht
      simp only [shapeAlts, ShapeLookup.spec] at h
      cases hv : modelIntValues? m x.name with
      | some vals =>
          simp only [hv] at h
          exact shapeIntVarAlts_typed vals h
      | none => simp [hv] at ht
  | setT =>
    cases e with
    | lit l =>
      cases l with
      | bool b => simp [shapeArgTypeOk] at ht
      | int k => simp [shapeArgTypeOk] at ht
      | set sl =>
        simp only [shapeAlts, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        intro a ha
        simp only [List.mem_singleton] at ha
        subst ha
        exact ⟨_, rfl⟩
    | ident x =>
      simp only [shapeArgTypeOk, ShapeLookup.spec] at ht
      simp only [shapeAlts, ShapeLookup.spec] at h
      cases hv : modelIntValues? m x.name with
      | some vals =>
          rw [modelIntValues?_setUniverse_none hv] at ht
          simp at ht
      | none =>
        cases hu : modelSetUniverse? m x.name with
        | some us =>
          by_cases hlen : us.length ≤ 10
          · simp only [hv, hu, if_pos hlen] at h
            exact shapeSetVarAlts_typed us (shapeSublists us) h
          · simp only [hv, hu, if_neg hlen] at h
            cases h
        | none => simp [hv, hu] at ht

theorem shapeAltsList_typed {m : Model} {taken : List String} :
    ∀ {tys : List ShapeArgType} {flat : List BasicExpr} {st : ShapeState}
      {alts : List (List ShapeAlt)} {st' : ShapeState},
      shapeZipOk (ShapeLookup.spec m) tys flat = true →
      shapeAltsList (ShapeLookup.spec m) taken st flat = some (alts, st') →
      ShapeAltsTyped tys alts := by
  intro tys
  induction tys with
  | nil =>
    intro flat st alts st' hz h
    cases flat with
    | nil =>
      simp only [shapeAltsList, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact trivial
    | cons e es => simp [shapeZipOk] at hz
  | cons t ts ih =>
    intro flat st alts st' hz h
    cases flat with
    | nil => simp [shapeZipOk] at hz
    | cons e es =>
      simp only [shapeZipOk, Bool.and_eq_true] at hz
      simp only [shapeAltsList] at h
      cases ha : shapeAlts (ShapeLookup.spec m) taken st e with
      | none => simp [ha] at h
      | some p =>
        cases p with
        | mk as st1 =>
          cases hr : shapeAltsList (ShapeLookup.spec m) taken st1 es with
          | none => simp [ha, hr] at h
          | some q =>
            cases q with
            | mk rest st2 =>
              simp only [ha, hr, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨shapeAlts_typed hz.1 ha, ih hz.2 hr⟩

theorem shapeCombos_typed {tys : List ShapeArgType} {alts : List (List ShapeAlt)}
    (h : ShapeAltsTyped tys alts) :
    ∀ c ∈ shapeCombos alts, ShapeListTyped tys c.vals := by
  induction alts generalizing tys with
  | nil =>
    cases tys with
    | nil =>
      intro c hc
      simp only [shapeCombos, List.mem_singleton] at hc
      subst hc
      exact trivial
    | cons t ts => simp [ShapeAltsTyped, Forall2] at h
  | cons as rest ih =>
    cases tys with
    | nil => simp [ShapeAltsTyped, Forall2] at h
    | cons t ts =>
      simp only [ShapeAltsTyped, Forall2] at h
      obtain ⟨has, hrest⟩ := h
      intro c hc
      simp only [shapeCombos, List.mem_flatMap, List.mem_map] at hc
      obtain ⟨c', hc', a, ha, rfl⟩ := hc
      exact ⟨has a ha, ih hrest c' hc'⟩

theorem eq_of_semEq_typed_nonset {tys : List ShapeArgType}
    (hn : ∀ t ∈ tys, t ≠ .setT) :
    ∀ {cv fv : List Value}, ShapeListTyped tys cv → ShapeListTyped tys fv →
      Forall2 Value.SemEq cv fv → cv = fv := by
  induction tys with
  | nil =>
    intro cv fv hc hf hs
    cases cv with
    | nil =>
        cases fv with
        | nil => rfl
        | cons _ _ => simp [ShapeListTyped, Forall2] at hf
    | cons _ _ => simp [ShapeListTyped, Forall2] at hc
  | cons t ts ih =>
    intro cv fv hc hf hs
    cases cv with
    | nil => simp [ShapeListTyped, Forall2] at hc
    | cons v cv =>
      cases fv with
      | nil => simp [ShapeListTyped, Forall2] at hf
      | cons w fv =>
        simp only [ShapeListTyped, Forall2] at hc hf hs
        obtain ⟨hvt, hct⟩ := hc
        obtain ⟨hwt, hst⟩ := hf
        obtain ⟨hvw, hsw⟩ := hs
        have ht : t ≠ .setT := hn t (by simp)
        cases t with
        | boolT =>
          obtain ⟨b, rfl⟩ := hvt
          obtain ⟨b', rfl⟩ := hwt
          have hb : b = b' := hvw
          subst hb
          rw [ih (fun u hu => hn u (by simp [hu])) hct hst hsw]
        | intT =>
          obtain ⟨i, rfl⟩ := hvt
          obtain ⟨i', rfl⟩ := hwt
          have hi : i = i' := hvw
          subst hi
          rw [ih (fun u hu => hn u (by simp [hu])) hct hst hsw]
        | setT => exact absurd rfl ht

theorem argCorr_of_semEq_base {v w : Value} (h : Value.SemEq v w)
    (hv : Value.IsBase v) : ArgCorr v w := by
  cases v with
  | bool b =>
    have hb : w = .bool b := by
      cases w <;> simp_all [Value.SemEq]
    subst hb; exact ValueCorr.eq _
  | int i =>
    have hi : w = .int i := by
      cases w <;> simp_all [Value.SemEq]
    subst hi; exact ValueCorr.eq _
  | setOfInt s =>
    exact ValueCorr.semEq h
  | array xs => simp [Value.IsBase] at hv

theorem forall2_argCorr_of_semEq_base {cv fv : List Value}
    (hs : Forall2 Value.SemEq cv fv) (hb : ∀ v ∈ cv, Value.IsBase v) :
    Forall2 ArgCorr cv fv := by
  induction cv generalizing fv with
  | nil =>
    cases fv with
    | nil => exact trivial
    | cons _ _ => simp [Forall2] at hs
  | cons v cv ih =>
    cases fv with
    | nil => simp [Forall2] at hs
    | cons w fv =>
      simp only [Forall2] at hs
      obtain ⟨hvw, hsw⟩ := hs
      exact ⟨argCorr_of_semEq_base hvw (hb v (by simp)),
        ih hsw (fun u hu => hb u (List.mem_cons_of_mem _ hu))⟩


theorem shapeArgTypeOk_total {m : Model} {s : Store} {t : ShapeArgType}
    {e : BasicExpr}
    (ht : shapeArgTypeOk (ShapeLookup.spec m) t e = true)
    (hint : ShapeIntDomains m s) (hset : ShapeSetDomains m s)
    (hbool : ShapeBoolDomains m s) :
    ∃ v, e.eval s = some v := by
  cases t with
  | boolT =>
    cases e with
    | lit l =>
      cases l with
      | bool b => exact ⟨_, rfl⟩
      | int k => simp [shapeArgTypeOk] at ht
      | set sl => simp [shapeArgTypeOk] at ht
    | ident x =>
      simp only [shapeArgTypeOk, ShapeLookup.spec] at ht
      obtain ⟨p, hp⟩ := hbool x.name ht
      exact ⟨_, hp⟩
  | intT =>
    cases e with
    | lit l =>
      cases l with
      | bool b => simp [shapeArgTypeOk] at ht
      | int k => exact ⟨_, rfl⟩
      | set sl => simp [shapeArgTypeOk] at ht
    | ident x =>
      simp only [shapeArgTypeOk, ShapeLookup.spec] at ht
      cases hv : modelIntValues? m x.name with
      | none => simp [hv] at ht
      | some vals =>
          obtain ⟨⟨i, hi⟩, _⟩ := hint x.name vals hv
          exact ⟨_, hi⟩
  | setT =>
    cases e with
    | lit l =>
      cases l with
      | bool b => simp [shapeArgTypeOk] at ht
      | int k => simp [shapeArgTypeOk] at ht
      | set sl => exact ⟨_, rfl⟩
    | ident x =>
      simp only [shapeArgTypeOk, ShapeLookup.spec] at ht
      cases hu : modelSetUniverse? m x.name with
      | none => simp [hu] at ht
      | some us =>
          obtain ⟨sv, hsv⟩ := hset.1 x.name us hu
          exact ⟨_, hsv⟩

theorem shapeZipOk_total {m : Model} {s : Store} :
    ∀ {tys : List ShapeArgType} {flat : List BasicExpr},
      shapeZipOk (ShapeLookup.spec m) tys flat = true →
      ShapeIntDomains m s → ShapeSetDomains m s → ShapeBoolDomains m s →
      ∃ fv, flat.mapM (BasicExpr.eval s) = some fv := by
  intro tys
  induction tys with
  | nil =>
    intro flat hz hint hset hbool
    cases flat with
    | nil => exact ⟨[], rfl⟩
    | cons _ _ => simp [shapeZipOk] at hz
  | cons t ts ih =>
    intro flat hz hint hset hbool
    cases flat with
    | nil => simp [shapeZipOk] at hz
    | cons e es =>
      simp only [shapeZipOk, Bool.and_eq_true] at hz
      obtain ⟨v, hv⟩ := shapeArgTypeOk_total hz.1 hint hset hbool
      obtain ⟨fv, hfv⟩ := ih hz.2 hint hset hbool
      exact ⟨v :: fv, by simp [List.mapM_cons, hv, hfv]⟩

theorem shapeAll_total {m : Model} {s : Store} {t : ShapeArgType}
    {es : List BasicExpr}
    (ha : es.all (shapeArgTypeOk (ShapeLookup.spec m) t) = true)
    (hint : ShapeIntDomains m s) (hset : ShapeSetDomains m s)
    (hbool : ShapeBoolDomains m s) :
    ∃ vs, es.mapM (BasicExpr.eval s) = some vs := by
  induction es with
  | nil => exact ⟨[], rfl⟩
  | cons e es ih =>
      simp only [List.all_cons, Bool.and_eq_true] at ha
      obtain ⟨v, hv⟩ := shapeArgTypeOk_total ha.1 hint hset hbool
      obtain ⟨vs, hvs⟩ := ih ha.2
      exact ⟨v :: vs, by simp [List.mapM_cons, hv, hvs]⟩

theorem table_congr {name : String} {tys : List ShapeArgType}
    {pack : List Value → List Value}
    (hcheck : name ∈ fullCheckableNames)
    (hnonset : name ∉ setExtensionalNames → ∀ t ∈ tys, t ≠ .setT)
    (hpackid : name ∈ setExtensionalNames → pack = fun vs => vs)
    {cv fv : List Value} (hsem : Forall2 Value.SemEq cv fv)
    (hc : ShapeListTyped tys cv) (hf : ShapeListTyped tys fv) :
    fullInterpB (Ident.mk name) (pack cv) = fullInterpB (Ident.mk name) (pack fv) := by
  by_cases hset : name ∈ setExtensionalNames
  · have hpid := hpackid hset
    subst hpid
    have hbase : ∀ v ∈ cv, Value.IsBase v := shapeListTyped_base hc
    have harg : Forall2 ArgCorr cv fv := forall2_argCorr_of_semEq_base hsem hbase
    have hiff := fullInterp_setExtensional_congr' hset cv fv harg
    have h1 := fullInterpB_iff (n := name) (args := cv) hcheck
    have h2 := fullInterpB_iff (n := name) (args := fv) hcheck
    exact Bool.eq_iff_iff.mpr (h1.trans (hiff.trans h2.symm))
  · have hns := hnonset hset
    have heq : cv = fv := eq_of_semEq_typed_nonset hns hc hf hsem
    subst heq
    rfl

structure ShapeTableSpec (m : Model) (name : String) (args : List Expr)
    (flat : List BasicExpr) (tys : List ShapeArgType)
    (pack : List Value → List Value) : Prop where
  zip : shapeZipOk (ShapeLookup.spec m) tys flat = true
  args_flat : ∀ (s : Store) (av : List Value),
    args.mapM (Expr.eval s) = some av →
      ∃ fv, flat.mapM (BasicExpr.eval s) = some fv ∧ av = pack fv
  flat_args : ∀ (s : Store) (fv : List Value),
    flat.mapM (BasicExpr.eval s) = some fv →
      args.mapM (Expr.eval s) = some (pack fv)
  checkable : name ∈ fullCheckableNames
  nonset : name ∉ setExtensionalNames → ∀ t ∈ tys, t ≠ .setT
  pack_id : name ∈ setExtensionalNames → pack = fun vs => vs
  congr : ∀ {cv fv : List Value}, Forall2 Value.SemEq cv fv →
    ShapeListTyped tys cv → ShapeListTyped tys fv →
    fullInterpB (Ident.mk name) (pack cv) = fullInterpB (Ident.mk name) (pack fv)

theorem shapeTableSig_nonset {name : String} {sig : List ShapeArgType}
    (h : shapeTableSig name = some sig)
    (hset : name ∉ LeanFzn.Compiler.setExtensionalNames) :
    ∀ t ∈ sig, t ≠ .setT := by
  unfold shapeTableSig at h
  split at h <;> simp_all
  all_goals
    subst sig
    intro t ht
    cases t <;> simp_all [LeanFzn.Compiler.setExtensionalNames]

theorem shapeTableSig_checkable {name : String} {sig : List ShapeArgType}
    (h : shapeTableSig name = some sig) :
    name ∈ fullCheckableNames := by
  unfold shapeTableSig at h
  split at h <;>
    simp_all [fullCheckableNames, LeanFzn.Semantics.Evaluation.checkableNames,
      LeanFzn.Semantics.Evaluation.stdNames, LeanFzn.Semantics.Evaluation.setNames]

theorem mapM_map_eq' {α β γ : Type} {f : α → β} {g : β → Option γ}
    (l : List α) : (l.map f).mapM g = l.mapM (fun a => g (f a)) := by
  induction l with
  | nil => rfl
  | cons a rest ih => rw [List.map_cons, List.mapM_cons, List.mapM_cons, ih]

theorem shapeLitValues_eval {es : List BasicExpr} {vs : List Value}
    (h : shapeLitValues es = some vs) (s : Store) :
    es.mapM (BasicExpr.eval s) = some vs := by
  induction es generalizing vs with
  | nil =>
      simp only [shapeLitValues, Option.some.injEq] at h
      subst h
      rfl
  | cons e es ih =>
      cases e with
      | lit l =>
          simp only [shapeLitValues] at h
          split at h
          · rename_i vs' hv
            simp only [Option.some.injEq] at h
            subst h
            simp only [List.mapM_cons]
            rw [ih hv]
            simp [BasicExpr.eval]
          · simp at h
      | ident x => simp [shapeLitValues] at h

theorem shapeZipOk_replicate {L : ShapeLookup} {t : ShapeArgType} :
    ∀ {es : List BasicExpr},
      es.all (shapeArgTypeOk L t) = true →
      shapeZipOk L (List.replicate es.length t) es = true := by
  intro es
  induction es with
  | nil => intro _; rfl
  | cons e es ih =>
      intro h
      simp only [List.all_cons, Bool.and_eq_true] at h
      obtain ⟨he, hes⟩ := h
      simp only [List.length_cons, List.replicate_succ, shapeZipOk, he, ih hes,
        Bool.and_self]

theorem shapeZipOk_append {L : ShapeLookup} :
    ∀ {ts1 ts2 : List ShapeArgType} {es1 es2 : List BasicExpr},
      ts1.length = es1.length →
      shapeZipOk L (ts1 ++ ts2) (es1 ++ es2) =
        (shapeZipOk L ts1 es1 && shapeZipOk L ts2 es2) := by
  intro ts1
  induction ts1 with
  | nil =>
      intro ts2 es1 es2 h
      cases es1 with
      | nil => simp [shapeZipOk]
      | cons _ _ => simp at h
  | cons t ts ih =>
      intro ts2 es1 es2 h
      cases es1 with
      | nil => simp at h
      | cons e es =>
          have h' : ts.length = es.length := Nat.succ.inj h
          simp only [List.cons_append, shapeZipOk, ih h', Bool.and_assoc]

theorem mapM_length_value {α : Type} (f : α → Option Value) :
    ∀ {es : List α} {vs : List Value}, es.mapM f = some vs → vs.length = es.length := by
  intro es
  induction es with
  | nil =>
      intro vs h
      have h' : ([] : List Value) = vs := by simpa using h.symm
      subst h'
      rfl
  | cons e es ih =>
      intro vs h
      obtain ⟨v, w, hv, hw, rfl⟩ := mapM_cons_inv h
      simp only [List.length_cons, ih hw]

theorem shapeArgsExprs_spec :
    ∀ {args : List Expr} {flat : List BasicExpr},
      shapeArgsExprs args = some flat → args = flat.map Expr.basic := by
  intro args
  induction args with
  | nil =>
      intro flat h
      simp only [shapeArgsExprs, Option.some.injEq] at h
      subst h
      rfl
  | cons a args ih =>
      intro flat h
      cases a with
      | basic b =>
          simp only [shapeArgsExprs] at h
          split at h
          · rename_i rest hr
            simp only [Option.some.injEq] at h
            subst h
            rw [ih hr]
            rfl
          · simp at h
      | array es => simp [shapeArgsExprs] at h

theorem mapM_array_inv {s : Store} {es : List BasicExpr} {av : Value}
    (h : Expr.eval s (.array es) = some av) :
    ∃ vs, es.mapM (BasicExpr.eval s) = some vs ∧ av = .array vs := by
  simp only [Expr.eval] at h
  cases hm : es.mapM (BasicExpr.eval s) with
  | none => rw [hm] at h; simp at h
  | some vs =>
      rw [hm] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨vs, rfl, h.symm⟩

theorem mapM_nil_inv {f : α → Option β} {vs : List β}
    (h : ([] : List α).mapM f = some vs) : vs = [] := by
  simpa [List.mapM_nil] using h.symm

theorem shapeTableFlat_spec_names {m : Model} {name : String} {args : List Expr}
    {flat : List BasicExpr} {tys : List ShapeArgType}
    {pack : List Value → List Value}
    (h : shapeTableFlat (ShapeLookup.spec m) name args = some (flat, tys, pack))
    (hnames : shapeTableNames.contains name = true) :
    ShapeTableSpec m name args flat tys pack := by
  unfold shapeTableFlat at h
  rw [if_pos hnames] at h
  cases hs : shapeTableSig name with
  | none => simp [hs] at h
  | some sig =>
    cases ha : shapeArgsExprs args with
    | none => simp [hs, ha] at h
    | some flat' =>
      simp only [hs, ha] at h
      split at h
      · rename_i hz
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hfl, hsig, hpack⟩ := h
        subst hsig
        subst hpack
        rw [hfl] at hz
        have hz' : shapeZipOk (ShapeLookup.spec m) sig flat = true ∧
            constScalarGate name args = true := by
          simpa only [Bool.and_eq_true] using hz
        refine ⟨hz'.1, ?_, ?_, shapeTableSig_checkable hs, shapeTableSig_nonset hs,
          fun _ => rfl, ?_⟩
        · intro s av hav
          have hargs : args = flat'.map Expr.basic := shapeArgsExprs_spec ha
          refine ⟨av, ?_, rfl⟩
          rw [← hfl]
          rw [hargs, mapM_map_eq'] at hav
          simpa [Expr.eval] using hav
        · intro s fv hfv
          have hargs : args = flat'.map Expr.basic := shapeArgsExprs_spec ha
          rw [← hfl] at hfv
          rw [hargs, mapM_map_eq']
          simpa [Expr.eval] using hfv
        · exact table_congr (shapeTableSig_checkable hs) (shapeTableSig_nonset hs)
            (fun _ => rfl)
      · simp at h
theorem mapM_append_two {α : Type} (f : α → Option Value) (l1 l2 : List α) :
    (l1 ++ l2).mapM f =
      (l1.mapM f).bind (fun v1 => (l2.mapM f).bind (fun v2 => some (v1 ++ v2))) := by
  rw [List.mapM_append]
  simp only [Option.pure_def]
  simp only [Option.bind_eq_bind, Option.bind_assoc, Option.bind_some]

theorem mapM_append_single {α : Type} (f : α → Option Value) :
    ∀ (l : List α) (a : α), (l ++ [a]).mapM f =
      (l.mapM f).bind (fun vs => (f a).bind (fun v => some (vs ++ [v]))) := by
  intro l
  induction l with
  | nil =>
      intro a
      simp only [List.nil_append, List.mapM_cons, List.mapM_nil, Option.pure_def]
      rfl
  | cons b bs ih =>
      intro a
      simp only [List.cons_append, List.mapM_cons, ih, Option.pure_def]
      simp only [Option.bind_eq_bind, Option.bind_assoc, Option.bind_some]
      rfl

theorem mapM_append_two_inv {α : Type} (f : α → Option Value) :
    ∀ {l1 l2 : List α} {vs : List Value},
      (l1 ++ l2).mapM f = some vs →
      ∃ v1 v2, l1.mapM f = some v1 ∧ l2.mapM f = some v2 ∧ vs = v1 ++ v2 := by
  intro l1
  induction l1 with
  | nil =>
      intro l2 vs h
      exact ⟨[], vs, rfl, by simpa using h, by simp⟩
  | cons a rest ih =>
      intro l2 vs h
      obtain ⟨v, w, hv, hw, rfl⟩ := mapM_cons_inv h
      obtain ⟨v1, v2, h1, h2, rfl⟩ := ih hw
      exact ⟨v :: v1, v2, by simp [List.mapM_cons, hv, h1], h2, by simp⟩

theorem mapM_append_single_inv {α : Type} (f : α → Option Value) :
    ∀ {l : List α} {a : α} {vs : List Value},
      (l ++ [a]).mapM f = some vs →
      ∃ v1 v2, l.mapM f = some v1 ∧ f a = some v2 ∧ vs = v1 ++ [v2] := by
  intro l
  induction l with
  | nil =>
      intro a vs h
      simp only [List.nil_append, List.mapM_cons, List.mapM_nil,
        Option.pure_def] at h
      obtain ⟨v, hv, hvs⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨[], v, rfl, hv, by simpa using hvs.symm⟩
  | cons b bs ih =>
      intro a vs h
      obtain ⟨v, w, hv, hw, rfl⟩ := mapM_cons_inv h
      obtain ⟨v1, v2, h1, h2, rfl⟩ := ih hw
      exact ⟨v :: v1, v2, by simp [List.mapM_cons, hv, h1], h2, by simp⟩

theorem mem_replicate_nonset {n : Nat} {t0 : ShapeArgType} (h0 : t0 ≠ .setT) :
    ∀ t ∈ List.replicate n t0, t ≠ .setT := by
  intro t ht
  simp only [List.mem_replicate] at ht
  obtain ⟨_, ht⟩ := ht
  subst ht
  exact h0

theorem shapeTableFlat_spec_xor {m : Model} {args : List Expr}
    {flat : List BasicExpr} {tys : List ShapeArgType} {pack : List Value → List Value}
    (h : shapeTableFlat (ShapeLookup.spec m) "array_bool_xor" args = some (flat, tys, pack)) :
    ShapeTableSpec m "array_bool_xor" args flat tys pack := by
  simp only [shapeTableFlat] at h
  rw [if_neg (by decide : ¬ shapeTableNames.contains "array_bool_xor" = true)] at h
  split at h
  · rename_i es hname
    by_cases hall : List.all es (shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.boolT) = true
    · rw [if_pos hall] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hflat, htys, hpack⟩ := h
      subst hflat
      subst htys
      rw [← hpack]
      refine ⟨shapeZipOk_replicate hall, ?_, ?_, by decide, ?_, ?_, ?_⟩
      · intro s av hav
        obtain ⟨v, rest, hv, hrest, rfl⟩ := mapM_cons_inv hav
        have hrest' : rest = [] := by
          simpa using hrest
        subst hrest'
        obtain ⟨vs, hvs, rfl⟩ := mapM_array_inv hv
        exact ⟨vs, hvs, rfl⟩
      · intro s fv hfv
        simp only [Expr.eval, hfv, Option.map_some, List.mapM_cons,
          List.mapM_nil, Option.pure_def, shapePackArray]
        rfl
      · intro _ t ht
        simp only [List.mem_replicate] at ht
        obtain ⟨_, ht⟩ := ht
        subst ht
        simp
      · intro hset
        exact absurd hset (by decide)
      · exact table_congr (by decide) (fun _ => by
          intro t ht
          simp only [List.mem_replicate] at ht
          obtain ⟨_, ht⟩ := ht
          subst ht
          simp) (fun hset => absurd hset (by decide))
    · rw [if_neg hall] at h
      simp at h
  all_goals simp_all
theorem shapeTableFlat_spec_alldiff {m : Model} {args : List Expr}
    {flat : List BasicExpr} {tys : List ShapeArgType} {pack : List Value → List Value}
    (h : shapeTableFlat (ShapeLookup.spec m) "all_different_except_0" args = some (flat, tys, pack)) :
    ShapeTableSpec m "all_different_except_0" args flat tys pack := by
  simp only [shapeTableFlat] at h
  rw [if_neg (by decide : ¬ shapeTableNames.contains "all_different_except_0" = true)] at h
  split at h
  case h_2 =>
    rename_i es hname
    by_cases hall : List.all es (shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.intT) = true
    · rw [if_pos hall] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hflat, htys, hpack⟩ := h
      subst hflat
      subst htys
      rw [← hpack]
      refine ⟨shapeZipOk_replicate hall, ?_, ?_, by decide, ?_, ?_, ?_⟩
      · intro s av hav
        obtain ⟨v, rest, hv, hrest, rfl⟩ := mapM_cons_inv hav
        have hrest' : rest = [] := by
          simpa using hrest
        subst hrest'
        obtain ⟨vs, hvs, rfl⟩ := mapM_array_inv hv
        exact ⟨vs, hvs, rfl⟩
      · intro s fv hfv
        simp only [Expr.eval, hfv, Option.map_some, List.mapM_cons,
          List.mapM_nil, Option.pure_def, shapePackArray]
        rfl
      · intro _ t ht
        simp only [List.mem_replicate] at ht
        obtain ⟨_, ht⟩ := ht
        subst ht
        simp
      · intro hset
        exact absurd hset (by decide)
      · exact table_congr (by decide) (fun _ => by
          intro t ht
          simp only [List.mem_replicate] at ht
          obtain ⟨_, ht⟩ := ht
          subst ht
          simp) (fun hset => absurd hset (by decide))
    · rw [if_neg hall] at h
      simp at h
  all_goals simp_all
theorem shapeTableFlat_spec_or {m : Model} {args : List Expr}
    {flat : List BasicExpr} {tys : List ShapeArgType} {pack : List Value → List Value}
    (h : shapeTableFlat (ShapeLookup.spec m) "array_bool_or" args = some (flat, tys, pack)) :
    ShapeTableSpec m "array_bool_or" args flat tys pack := by
  simp only [shapeTableFlat] at h
  rw [if_neg (by decide : ¬ shapeTableNames.contains "array_bool_or" = true)] at h
  split at h
  case h_3 =>
    rename_i es r hname
    by_cases hall : (List.all es (shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.boolT) &&
        shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.boolT r) = true
    · rw [if_pos hall] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hflat, htys, hpack⟩ := h
      subst hflat
      subst htys
      rw [← hpack]
      have hparts : List.all es (shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.boolT) = true ∧
          shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.boolT r = true := by
        simpa [Bool.and_eq_true] using hall
      have hnon : "array_bool_or" ∉ setExtensionalNames := by decide
      refine ⟨?_, ?_, ?_, by decide, ?_, ?_, ?_⟩
      · rw [shapeZipOk_append (by simp)]
        simp only [shapeZipOk_replicate hparts.1, shapeZipOk, hparts.2,
          Bool.and_true, Bool.true_and]
      · intro s av hav
        obtain ⟨v, rest, hv, hrest, rfl⟩ := mapM_cons_inv hav
        obtain ⟨w, rest2, hw, hrest2, rfl⟩ := mapM_cons_inv hrest
        have hrest2' : rest2 = [] := by simpa using hrest2
        subst hrest2'
        obtain ⟨fvs, hfs, rfl⟩ := mapM_array_inv hv
        refine ⟨fvs ++ [w], ?_, ?_⟩
        · have hr : BasicExpr.eval s r = some w := by simpa [Expr.eval] using hw
          rw [mapM_append_single, hfs, hr]
          rfl
        · simp only [shapePackOr]
          rw [← mapM_length_value (BasicExpr.eval s) hfs]
          simp
      · intro s fv hfv
        obtain ⟨fvs, rv, hfs, hrv, rfl⟩ :=
          mapM_append_single_inv (BasicExpr.eval s) hfv
        have hlen : fvs.length = es.length := mapM_length_value (BasicExpr.eval s) hfs
        have htake : (fvs ++ [rv]).take fvs.length = fvs := by simp
        have hdrop : (fvs ++ [rv]).drop fvs.length = [rv] := by simp
        rw [show es.length = fvs.length from hlen.symm]
        simp only [Expr.eval, hfs, hrv, Option.map_some, List.mapM_cons,
          List.mapM_nil, Option.pure_def, shapePackOr, htake, hdrop]
        rfl
      · intro _ t ht
        simp only [List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | rfl
        · exact mem_replicate_nonset (by decide) t ht
        · simp
      · intro hset
        exact absurd hset hnon
      · exact table_congr (by decide) (fun _ => by
          intro t ht
          simp only [List.mem_append, List.mem_singleton] at ht
          rcases ht with ht | rfl
          · exact mem_replicate_nonset (by decide) t ht
          · simp)
          (fun hset => absurd hset hnon)
    · rw [if_neg hall] at h
      simp at h
  all_goals simp_all
theorem shapeTableFlat_spec_clause {m : Model} {args : List Expr}
    {flat : List BasicExpr} {tys : List ShapeArgType} {pack : List Value → List Value}
    (h : shapeTableFlat (ShapeLookup.spec m) "bool_clause_reif" args = some (flat, tys, pack)) :
    ShapeTableSpec m "bool_clause_reif" args flat tys pack := by
  simp only [shapeTableFlat] at h
  rw [if_neg (by decide : ¬ shapeTableNames.contains "bool_clause_reif" = true)] at h
  split at h
  case h_4 =>
    rename_i xs ys r hname
    by_cases hall : (List.all xs (shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.boolT) &&
        List.all ys (shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.boolT) &&
        shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.boolT r) = true
    · rw [if_pos hall] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hflat, htys, hpack⟩ := h
      subst hflat
      subst htys
      rw [← hpack]
      have hparts : List.all xs (shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.boolT) = true ∧
          List.all ys (shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.boolT) = true ∧
          shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.boolT r = true := by
        simpa [Bool.and_eq_true, and_assoc] using hall
      have hnon : "bool_clause_reif" ∉ setExtensionalNames := by decide
      refine ⟨?_, ?_, ?_, by decide, ?_, ?_, ?_⟩
      · rw [shapeZipOk_append (by simp :
            (List.replicate xs.length ShapeArgType.boolT ++
              List.replicate ys.length ShapeArgType.boolT).length = (xs ++ ys).length)]
        rw [shapeZipOk_append (by simp :
            (List.replicate xs.length ShapeArgType.boolT).length = xs.length)]
        simp only [shapeZipOk_replicate hparts.1, shapeZipOk_replicate hparts.2.1,
          shapeZipOk, hparts.2.2, Bool.and_true, Bool.true_and]
      · intro s av hav
        obtain ⟨v1, rest1, hv1, hrest1, rfl⟩ := mapM_cons_inv hav
        obtain ⟨v2, rest2, hv2, hrest2, rfl⟩ := mapM_cons_inv hrest1
        obtain ⟨rv, rest3, hrv, hrest3, rfl⟩ := mapM_cons_inv hrest2
        have hrest3' : rest3 = [] := by simpa using hrest3
        subst hrest3'
        obtain ⟨fxs, hfxs, rfl⟩ := mapM_array_inv hv1
        obtain ⟨fys, hfys, rfl⟩ := mapM_array_inv hv2
        have hrv' : BasicExpr.eval s r = some rv := by simpa [Expr.eval] using hrv
        refine ⟨fxs ++ fys ++ [rv], ?_, ?_⟩
        · rw [List.append_assoc]
          rw [mapM_append_two, hfxs]
          rw [mapM_append_single, hfys, hrv']
          simp only [Option.bind_eq_bind, Option.bind_assoc, Option.bind_some,
            List.append_assoc]
        · simp only [shapePackClauseReif, List.append_assoc]
          rw [← mapM_length_value (BasicExpr.eval s) hfxs,
            ← mapM_length_value (BasicExpr.eval s) hfys]
          simp
      · intro s fv hfv
        obtain ⟨fxy, rv, hfxy, hrv, rfl⟩ :=
          mapM_append_single_inv (BasicExpr.eval s) hfv
        obtain ⟨fxs, fys, hfxs, hfys, rfl⟩ :=
          mapM_append_two_inv (BasicExpr.eval s) hfxy
        have hlx : fxs.length = xs.length := mapM_length_value (BasicExpr.eval s) hfxs
        have hly : fys.length = ys.length := mapM_length_value (BasicExpr.eval s) hfys
        have hpackv : shapePackClauseReif xs.length ys.length (fxs ++ fys ++ [rv]) =
            [.array fxs, .array fys, rv] := by
          simp only [shapePackClauseReif]
          rw [show xs.length = fxs.length from hlx.symm,
            show ys.length = fys.length from hly.symm]
          simp [List.append_assoc]
        rw [hpackv]
        simp only [Expr.eval, hfxs, hfys, hrv, Option.map_some, List.mapM_cons,
          List.mapM_nil, Option.pure_def]
        rfl
      · intro _ t ht
        simp only [List.mem_append, List.mem_singleton] at ht
        rcases ht with (ht | ht) | rfl
        · exact mem_replicate_nonset (by decide) t ht
        · exact mem_replicate_nonset (by decide) t ht
        · simp
      · intro hset
        exact absurd hset hnon
      · exact table_congr (by decide) (fun _ => by
          intro t ht
          simp only [List.mem_append, List.mem_singleton] at ht
          rcases ht with (ht | ht) | rfl
          · exact mem_replicate_nonset (by decide) t ht
          · exact mem_replicate_nonset (by decide) t ht
          · simp)
          (fun hset => absurd hset hnon)
    · rw [if_neg hall] at h
      simp at h
  all_goals simp_all
theorem shapeTableFlat_spec_abelem {m : Model} {args : List Expr}
    {flat : List BasicExpr} {tys : List ShapeArgType} {pack : List Value → List Value}
    (h : shapeTableFlat (ShapeLookup.spec m) "array_bool_element" args = some (flat, tys, pack)) :
    ShapeTableSpec m "array_bool_element" args flat tys pack := by
  simp only [shapeTableFlat] at h
  rw [if_neg (by decide : ¬ shapeTableNames.contains "array_bool_element" = true)] at h
  split at h
  case h_5 =>
    rename_i i es y heq
    cases hl : shapeLitValues es with
    | none => simp [hl] at h
    | some vs =>
      simp only [hl] at h
      by_cases hall : (shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.intT i &&
          shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.boolT y) = true
      · rw [if_pos hall] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hflat, htys, hpack⟩ := h
        subst hflat
        subst htys
        rw [← hpack]
        have hparts : shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.intT i = true ∧
            shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.boolT y = true := by
          simpa [Bool.and_eq_true] using hall
        have hnon : "array_bool_element" ∉ setExtensionalNames := by decide
        refine ⟨?_, ?_, ?_, by decide, ?_, ?_, ?_⟩
        · simp [shapeZipOk, hparts.1, hparts.2]
        · intro s av hav
          obtain ⟨iv, rest1, hiv, hrest1, rfl⟩ := mapM_cons_inv hav
          obtain ⟨v, rest2, hv, hrest2, rfl⟩ := mapM_cons_inv hrest1
          obtain ⟨yv, rest3, hyv, hrest3, rfl⟩ := mapM_cons_inv hrest2
          have hrest3' : rest3 = [] := by simpa using hrest3
          subst hrest3'
          obtain ⟨evs, hevs, rfl⟩ := mapM_array_inv hv
          have hev : es.mapM (BasicExpr.eval s) = some vs := shapeLitValues_eval hl s
          have heq' : evs = vs := Option.some.inj (hevs.symm.trans hev)
          subst heq'
          have hiv' : BasicExpr.eval s i = some iv := by simpa [Expr.eval] using hiv
          have hyv' : BasicExpr.eval s y = some yv := by simpa [Expr.eval] using hyv
          refine ⟨[iv, yv], ?_, ?_⟩
          · simp [hiv', hyv']
          · simp only [shapePackElem]
        · intro s fv hfv
          obtain ⟨iv, rest, hiv, hrest, rfl⟩ := mapM_cons_inv hfv
          obtain ⟨yv, rest2, hyv, hrest2, rfl⟩ := mapM_cons_inv hrest
          have hrest2' : rest2 = [] := by simpa using hrest2
          subst hrest2'
          have hev : es.mapM (BasicExpr.eval s) = some vs := shapeLitValues_eval hl s
          simp only [Expr.eval, hev, hiv, hyv, Option.map_some, List.mapM_cons,
            List.mapM_nil, Option.pure_def, shapePackElem]
          rfl
        · intro _ t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl <;> simp
        · intro hset
          exact absurd hset hnon
        · exact table_congr (by decide) (fun _ => by
            intro t ht
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl <;> simp)
            (fun hset => absurd hset hnon)
      · rw [if_neg hall] at h
        simp at h
  all_goals simp_all
theorem shapeTableFlat_spec_aielem {m : Model} {args : List Expr}
    {flat : List BasicExpr} {tys : List ShapeArgType} {pack : List Value → List Value}
    (h : shapeTableFlat (ShapeLookup.spec m) "array_int_element" args = some (flat, tys, pack)) :
    ShapeTableSpec m "array_int_element" args flat tys pack := by
  simp only [shapeTableFlat] at h
  rw [if_neg (by decide : ¬ shapeTableNames.contains "array_int_element" = true)] at h
  split at h
  case h_6 =>
    rename_i i es y heq
    cases hl : shapeLitValues es with
    | none => simp [hl] at h
    | some vs =>
      simp only [hl] at h
      by_cases hall : (shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.intT i &&
          shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.intT y) = true
      · rw [if_pos hall] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hflat, htys, hpack⟩ := h
        subst hflat
        subst htys
        rw [← hpack]
        have hparts : shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.intT i = true ∧
            shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.intT y = true := by
          simpa [Bool.and_eq_true] using hall
        have hnon : "array_int_element" ∉ setExtensionalNames := by decide
        refine ⟨?_, ?_, ?_, by decide, ?_, ?_, ?_⟩
        · simp [shapeZipOk, hparts.1, hparts.2]
        · intro s av hav
          obtain ⟨iv, rest1, hiv, hrest1, rfl⟩ := mapM_cons_inv hav
          obtain ⟨v, rest2, hv, hrest2, rfl⟩ := mapM_cons_inv hrest1
          obtain ⟨yv, rest3, hyv, hrest3, rfl⟩ := mapM_cons_inv hrest2
          have hrest3' : rest3 = [] := by simpa using hrest3
          subst hrest3'
          obtain ⟨evs, hevs, rfl⟩ := mapM_array_inv hv
          have hev : es.mapM (BasicExpr.eval s) = some vs := shapeLitValues_eval hl s
          have heq' : evs = vs := Option.some.inj (hevs.symm.trans hev)
          subst heq'
          have hiv' : BasicExpr.eval s i = some iv := by simpa [Expr.eval] using hiv
          have hyv' : BasicExpr.eval s y = some yv := by simpa [Expr.eval] using hyv
          refine ⟨[iv, yv], ?_, ?_⟩
          · simp [hiv', hyv']
          · simp only [shapePackElem]
        · intro s fv hfv
          obtain ⟨iv, rest, hiv, hrest, rfl⟩ := mapM_cons_inv hfv
          obtain ⟨yv, rest2, hyv, hrest2, rfl⟩ := mapM_cons_inv hrest
          have hrest2' : rest2 = [] := by simpa using hrest2
          subst hrest2'
          have hev : es.mapM (BasicExpr.eval s) = some vs := shapeLitValues_eval hl s
          simp only [Expr.eval, hev, hiv, hyv, Option.map_some, List.mapM_cons,
            List.mapM_nil, Option.pure_def, shapePackElem]
          rfl
        · intro _ t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl <;> simp
        · intro hset
          exact absurd hset hnon
        · exact table_congr (by decide) (fun _ => by
            intro t ht
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl <;> simp)
            (fun hset => absurd hset hnon)
      · rw [if_neg hall] at h
        simp at h
  all_goals simp_all
theorem shapePackElemArray_cons {iv yv : Value} {evs : List Value} {n : Nat}
    (h : evs.length = n) :
    shapePackElemArray n (iv :: (evs ++ [yv])) = [iv, .array evs, yv] := by
  simp only [shapePackElemArray]
  rw [show n = evs.length from h.symm]
  simp

theorem shapePackElemArray_head {rv : Value} {evs : List Value} {n : Nat}
    (h : evs.length = n) :
    shapePackElemArray n (rv :: evs) = [rv, .array evs] := by
  simp only [shapePackElemArray]
  rw [show n = evs.length from h.symm]
  simp

theorem shapeElemArray_spec {m : Model} {name : String} {t : ShapeArgType}
    {i : BasicExpr} {es : List BasicExpr} {y : BasicExpr}
    {flat : List BasicExpr} {tys : List ShapeArgType} {pack : List Value → List Value}
    (h : (if es.all (shapeArgTypeOk (ShapeLookup.spec m) t) &&
        shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.intT i &&
        shapeArgTypeOk (ShapeLookup.spec m) t y &&
        basicLitB i then
          some (i :: es ++ [y],
            ShapeArgType.intT :: List.replicate es.length t ++ [t],
            shapePackElemArray es.length)
        else none) = some (flat, tys, pack))
    (ht : t ≠ ShapeArgType.setT)
    (hcheck : name ∈ fullCheckableNames)
    (hnon : name ∉ setExtensionalNames) :
    ShapeTableSpec m name [.basic i, .array es, .basic y] flat tys pack := by
  by_cases hall : (es.all (shapeArgTypeOk (ShapeLookup.spec m) t) &&
      shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.intT i &&
      shapeArgTypeOk (ShapeLookup.spec m) t y &&
      basicLitB i) = true
  · rw [if_pos hall] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hflat, htys, hpack⟩ := h
    subst hflat
    subst htys
    rw [← hpack]
    have hparts : es.all (shapeArgTypeOk (ShapeLookup.spec m) t) = true ∧
        shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.intT i = true ∧
        shapeArgTypeOk (ShapeLookup.spec m) t y = true ∧
        basicLitB i = true := by
      simpa [Bool.and_eq_true, and_assoc] using hall
    refine ⟨?_, ?_, ?_, hcheck, ?_, ?_, ?_⟩
    · show shapeZipOk (ShapeLookup.spec m)
        (ShapeArgType.intT :: (List.replicate es.length t ++ [t]))
        (i :: (es ++ [y])) = true
      simp only [shapeZipOk, hparts.2.1, Bool.true_and]
      rw [shapeZipOk_append (by simp)]
      have hz : shapeZipOk (ShapeLookup.spec m) (List.replicate es.length t) es = true :=
        shapeZipOk_replicate hparts.1
      simp only [hz, shapeZipOk, hparts.2.2.1, Bool.and_self]
    · intro s av hav
      obtain ⟨iv, rest1, hiv, hrest1, rfl⟩ := mapM_cons_inv hav
      obtain ⟨v, rest2, hv, hrest2, rfl⟩ := mapM_cons_inv hrest1
      obtain ⟨yv, rest3, hyv, hrest3, rfl⟩ := mapM_cons_inv hrest2
      have hrest3' : rest3 = [] := by simpa using hrest3
      subst hrest3'
      obtain ⟨evs, hevs, rfl⟩ := mapM_array_inv hv
      have hiv' : BasicExpr.eval s i = some iv := by simpa [Expr.eval] using hiv
      have hyv' : BasicExpr.eval s y = some yv := by simpa [Expr.eval] using hyv
      refine ⟨iv :: (evs ++ [yv]), ?_, ?_⟩
      · simp only [List.mapM_cons, hiv', mapM_append_single, hevs, hyv',
          Option.bind_some]
        rfl
      · rw [shapePackElemArray_cons (mapM_length_value (BasicExpr.eval s) hevs)]
    · intro s fv hfv
      obtain ⟨iv, rest, hiv, hrest, rfl⟩ := mapM_cons_inv hfv
      obtain ⟨evs, yv, hevs, hyv, rfl⟩ :=
        mapM_append_single_inv (BasicExpr.eval s) hrest
      have hlen : evs.length = es.length := mapM_length_value (BasicExpr.eval s) hevs
      have hpackv : shapePackElemArray es.length (iv :: (evs ++ [yv])) =
          [iv, .array evs, yv] := shapePackElemArray_cons hlen
      rw [hpackv]
      have hiv' : BasicExpr.eval s i = some iv := by simpa [Expr.eval] using hiv
      have hyv' : BasicExpr.eval s y = some yv := by simpa [Expr.eval] using hyv
      simp only [Expr.eval, hiv', hevs, hyv', Option.map_some, List.mapM_cons,
        List.mapM_nil, Option.pure_def]
      rfl
    · intro _ t' ht'
      change t' ∈ (ShapeArgType.intT :: (List.replicate es.length t ++ [t])) at ht'
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil] at ht'
      rcases ht' with rfl | ht' | rfl | hnil
      · simp
      · exact mem_replicate_nonset ht t' ht'
      · exact ht
      · simp at hnil
    · intro hset
      exact absurd hset hnon
    · exact table_congr hcheck (fun _ => by
        intro t' ht'
        change t' ∈ (ShapeArgType.intT :: (List.replicate es.length t ++ [t])) at ht'
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil] at ht'
        rcases ht' with rfl | ht' | rfl | hnil
        · simp
        · exact mem_replicate_nonset ht t' ht'
        · exact ht
        · simp at hnil)
        (fun hset => absurd hset hnon)
  · rw [if_neg hall] at h
    simp at h

/-- The `[r, array es]` flat shape used by the constant-argument array
    extremes: the first argument is the result, the rest are the array
    elements. -/
theorem shapeHeadArray_spec {m : Model} {name : String}
    {r : BasicExpr} {es : List BasicExpr}
    {flat : List BasicExpr} {tys : List ShapeArgType} {pack : List Value → List Value}
    (h : (if shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.intT r &&
        es.all (shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.intT) &&
        argsHaveLit [.basic r, .array es] && es.length > 0 then
          some (r :: es,
            ShapeArgType.intT :: List.replicate es.length ShapeArgType.intT,
            shapePackElemArray es.length)
        else none) = some (flat, tys, pack))
    (hcheck : name ∈ fullCheckableNames)
    (hnon : name ∉ setExtensionalNames) :
    ShapeTableSpec m name [.basic r, .array es] flat tys pack := by
  by_cases hall : (shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.intT r &&
      es.all (shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.intT) &&
      argsHaveLit [.basic r, .array es] && es.length > 0) = true
  · rw [if_pos hall] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hflat, htys, hpack⟩ := h
    subst hflat
    subst htys
    rw [← hpack]
    have hparts : shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.intT r = true ∧
        es.all (shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.intT) = true ∧
        argsHaveLit [.basic r, .array es] = true ∧ es.length > 0 := by
      simpa [Bool.and_eq_true, and_assoc] using hall
    refine ⟨?_, ?_, ?_, hcheck, ?_, ?_, ?_⟩
    · show shapeZipOk (ShapeLookup.spec m)
        (ShapeArgType.intT :: List.replicate es.length ShapeArgType.intT) (r :: es) = true
      simp only [shapeZipOk, hparts.1, Bool.true_and]
      exact shapeZipOk_replicate hparts.2.1
    · intro s av hav
      obtain ⟨rv, rest1, hrv, hrest1, rfl⟩ := mapM_cons_inv hav
      obtain ⟨v, rest2, hv, hrest2, rfl⟩ := mapM_cons_inv hrest1
      have hrest2' : rest2 = [] := by simpa using hrest2
      subst hrest2'
      obtain ⟨evs, hevs, rfl⟩ := mapM_array_inv hv
      have hrv' : BasicExpr.eval s r = some rv := by simpa [Expr.eval] using hrv
      refine ⟨rv :: evs, ?_, ?_⟩
      · simp only [List.mapM_cons, hrv', hevs, Option.map_some, List.mapM_nil,
          Option.pure_def]
        rfl
      · rw [shapePackElemArray_head (mapM_length_value (BasicExpr.eval s) hevs)]
    · intro s fv hfv
      obtain ⟨rv, rest, hrv, hrest, rfl⟩ := mapM_cons_inv hfv
      have hlen : rest.length = es.length :=
        mapM_length_value (BasicExpr.eval s) hrest
      have hpackv : shapePackElemArray es.length (rv :: rest) = [rv, .array rest] :=
        shapePackElemArray_head hlen
      rw [hpackv]
      simp only [Expr.eval, hrv, hrest, Option.map_some, List.mapM_cons,
        List.mapM_nil, Option.pure_def]
      rfl
    · intro _ t ht
      change t ∈ (ShapeArgType.intT :: List.replicate es.length ShapeArgType.intT) at ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · simp
      · exact mem_replicate_nonset (by decide) t ht
    · intro hset
      exact absurd hset hnon
    · exact table_congr hcheck (fun _ => by
        intro t ht
        change t ∈ (ShapeArgType.intT :: List.replicate es.length ShapeArgType.intT) at ht
        simp only [List.mem_cons] at ht
        rcases ht with rfl | ht
        · simp
        · exact mem_replicate_nonset (by decide) t ht)
        (fun hset => absurd hset hnon)
  · rw [if_neg hall] at h
    simp at h

theorem shapeTableFlat_spec_avmax {m : Model} {args : List Expr}
    {flat : List BasicExpr} {tys : List ShapeArgType} {pack : List Value → List Value}
    (h : shapeTableFlat (ShapeLookup.spec m) "array_int_maximum" args =
      some (flat, tys, pack)) :
    ShapeTableSpec m "array_int_maximum" args flat tys pack := by
  simp only [shapeTableFlat] at h
  rw [if_neg (by decide : ¬ shapeTableNames.contains "array_int_maximum" = true)] at h
  split at h
  case h_20 =>
    rename_i r es heq
    exact shapeHeadArray_spec h (by decide) (by decide)
  all_goals simp_all

theorem shapeTableFlat_spec_avmin {m : Model} {args : List Expr}
    {flat : List BasicExpr} {tys : List ShapeArgType} {pack : List Value → List Value}
    (h : shapeTableFlat (ShapeLookup.spec m) "array_int_minimum" args =
      some (flat, tys, pack)) :
    ShapeTableSpec m "array_int_minimum" args flat tys pack := by
  simp only [shapeTableFlat] at h
  rw [if_neg (by decide : ¬ shapeTableNames.contains "array_int_minimum" = true)] at h
  split at h
  case h_21 =>
    rename_i r es heq
    exact shapeHeadArray_spec h (by decide) (by decide)
  all_goals simp_all

theorem shapeTableFlat_spec_avbelem {m : Model} {args : List Expr}
    {flat : List BasicExpr} {tys : List ShapeArgType} {pack : List Value → List Value}
    (h : shapeTableFlat (ShapeLookup.spec m) "array_var_bool_element" args = some (flat, tys, pack)) :
    ShapeTableSpec m "array_var_bool_element" args flat tys pack := by
  simp only [shapeTableFlat] at h
  rw [if_neg (by decide : ¬ shapeTableNames.contains "array_var_bool_element" = true)] at h
  split at h
  case h_7 =>
    rename_i i es y heq
    exact shapeElemArray_spec h (by decide) (by decide) (by decide)
  all_goals simp_all

theorem shapeTableFlat_spec_avielem {m : Model} {args : List Expr}
    {flat : List BasicExpr} {tys : List ShapeArgType} {pack : List Value → List Value}
    (h : shapeTableFlat (ShapeLookup.spec m) "array_var_int_element" args = some (flat, tys, pack)) :
    ShapeTableSpec m "array_var_int_element" args flat tys pack := by
  simp only [shapeTableFlat] at h
  rw [if_neg (by decide : ¬ shapeTableNames.contains "array_var_int_element" = true)] at h
  split at h
  case h_8 =>
    rename_i i es y heq
    exact shapeElemArray_spec h (by decide) (by decide) (by decide)
  all_goals simp_all

theorem shapeTableFlat_spec_avbelem_nonshifted {m : Model} {args : List Expr}
    {flat : List BasicExpr} {tys : List ShapeArgType} {pack : List Value → List Value}
    (h : shapeTableFlat (ShapeLookup.spec m) "array_var_bool_element_nonshifted" args =
      some (flat, tys, pack)) :
    ShapeTableSpec m "array_var_bool_element_nonshifted" args flat tys pack := by
  simp only [shapeTableFlat] at h
  rw [if_neg (by decide : ¬ shapeTableNames.contains
    "array_var_bool_element_nonshifted" = true)] at h
  split at h
  case h_18 =>
    rename_i i es y heq
    exact shapeElemArray_spec h (by decide) (by decide) (by decide)
  all_goals simp_all

theorem shapeTableFlat_spec_avielem_nonshifted {m : Model} {args : List Expr}
    {flat : List BasicExpr} {tys : List ShapeArgType} {pack : List Value → List Value}
    (h : shapeTableFlat (ShapeLookup.spec m) "array_var_int_element_nonshifted" args =
      some (flat, tys, pack)) :
    ShapeTableSpec m "array_var_int_element_nonshifted" args flat tys pack := by
  simp only [shapeTableFlat] at h
  rw [if_neg (by decide : ¬ shapeTableNames.contains
    "array_var_int_element_nonshifted" = true)] at h
  split at h
  case h_19 =>
    rename_i i es y heq
    exact shapeElemArray_spec h (by decide) (by decide) (by decide)
  all_goals simp_all

theorem shapePackLin_append {kvs xvs rvs : List Value} {n : Nat}
    (h : xvs.length = n) :
    shapePackLin kvs n (xvs ++ rvs) = [.array kvs, .array xvs] ++ rvs := by
  simp only [shapePackLin]
  rw [show n = xvs.length from h.symm]
  simp

theorem shapeLinFlat_length {L : ShapeLookup} {ks xs : List BasicExpr}
    {b : BasicExpr} {flat : List BasicExpr} {tys : List ShapeArgType}
    {pack : List Value → List Value}
    (h : shapeLinFlat L ks xs b = some (flat, tys, pack)) :
    ks.length = xs.length := by
  unfold shapeLinFlat at h
  cases hl : shapeLitValues ks with
  | none => simp [hl] at h
  | some kvs =>
    simp only [hl] at h
    by_cases hall : (kvs.length = xs.length &&
        xs.all (shapeArgTypeOk L ShapeArgType.intT) &&
        shapeArgTypeOk L ShapeArgType.intT b &&
        basicHasLit xs) = true
    · rw [if_pos hall] at h
      have hparts : kvs.length = xs.length ∧
          xs.all (shapeArgTypeOk L ShapeArgType.intT) = true ∧
          shapeArgTypeOk L ShapeArgType.intT b = true ∧
          basicHasLit xs = true := by
        simpa [Bool.and_eq_true, and_assoc] using hall
      have hkl : kvs.length = ks.length :=
        mapM_length_value (BasicExpr.eval (fun _ => none)) (shapeLitValues_eval hl _)
      exact hkl.symm.trans hparts.1
    · rw [if_neg hall] at h
      simp at h

theorem shapeLinReifFlat_length {L : ShapeLookup} {ks xs : List BasicExpr}
    {b r : BasicExpr} {flat : List BasicExpr} {tys : List ShapeArgType}
    {pack : List Value → List Value}
    (h : shapeLinReifFlat L ks xs b r = some (flat, tys, pack)) :
    ks.length = xs.length := by
  unfold shapeLinReifFlat at h
  cases hl : shapeLitValues ks with
  | none => simp [hl] at h
  | some kvs =>
    simp only [hl] at h
    by_cases hall : (kvs.length = xs.length &&
        xs.all (shapeArgTypeOk L ShapeArgType.intT) &&
        shapeArgTypeOk L ShapeArgType.intT b &&
        shapeArgTypeOk L ShapeArgType.boolT r &&
        (basicHasLit xs || exprLitB (.basic r))) = true
    · rw [if_pos hall] at h
      have hparts : kvs.length = xs.length ∧
          xs.all (shapeArgTypeOk L ShapeArgType.intT) = true ∧
          shapeArgTypeOk L ShapeArgType.intT b = true ∧
          shapeArgTypeOk L ShapeArgType.boolT r = true ∧
          (basicHasLit xs || exprLitB (.basic r)) = true := by
        simpa [Bool.and_eq_true, and_assoc] using hall
      have hkl : kvs.length = ks.length :=
        mapM_length_value (BasicExpr.eval (fun _ => none)) (shapeLitValues_eval hl _)
      exact hkl.symm.trans hparts.1
    · rw [if_neg hall] at h
      simp at h

theorem shapeLinFlat_spec {m : Model} {name : String}
    {ks xs : List BasicExpr} {b : BasicExpr}
    {flat : List BasicExpr} {tys : List ShapeArgType} {pack : List Value → List Value}
    (h : shapeLinFlat (ShapeLookup.spec m) ks xs b = some (flat, tys, pack))
    (hname : name = "int_lin_eq" ∨ name = "int_lin_le" ∨ name = "int_lin_ne") :
    ShapeTableSpec m name [.array ks, .array xs, .basic b] flat tys pack := by
  unfold shapeLinFlat at h
  cases hl : shapeLitValues ks with
  | none => simp [hl] at h
  | some kvs =>
    simp only [hl] at h
    by_cases hall : (kvs.length = xs.length &&
        xs.all (shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.intT) &&
        shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.intT b &&
        basicHasLit xs) = true
    · rw [if_pos hall] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hflat, htys, hpack⟩ := h
      subst hflat
      subst htys
      rw [← hpack]
      have hparts : kvs.length = xs.length ∧
          xs.all (shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.intT) = true ∧
          shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.intT b = true ∧
          basicHasLit xs = true := by
        simpa [Bool.and_eq_true, and_assoc] using hall
      have hkl : kvs.length = ks.length :=
        mapM_length_value (BasicExpr.eval (fun _ => none)) (shapeLitValues_eval hl _)
      have hcheck : name ∈ fullCheckableNames := by
        rcases hname with rfl | rfl | rfl <;> decide
      have hnon : name ∉ setExtensionalNames := by
        rcases hname with rfl | rfl | rfl <;> decide
      refine ⟨?_, ?_, ?_, hcheck, ?_, ?_, ?_⟩
      · rw [shapeZipOk_append (by simp)]
        simp only [shapeZipOk_replicate hparts.2.1, shapeZipOk, hparts.2.2.1,
          Bool.and_true, Bool.and_self]
      · intro s av hav
        obtain ⟨v1, rest1, hv1, hrest1, rfl⟩ := mapM_cons_inv hav
        obtain ⟨v2, rest2, hv2, hrest2, rfl⟩ := mapM_cons_inv hrest1
        obtain ⟨bv, rest3, hbv, hrest3, rfl⟩ := mapM_cons_inv hrest2
        have hrest3' : rest3 = [] := by simpa using hrest3
        subst hrest3'
        obtain ⟨kvs', hkvs', rfl⟩ := mapM_array_inv hv1
        obtain ⟨xvs, hxvs, rfl⟩ := mapM_array_inv hv2
        have hkve : kvs' = kvs :=
          Option.some.inj (hkvs'.symm.trans (shapeLitValues_eval hl s))
        subst hkve
        have hbv' : BasicExpr.eval s b = some bv := by simpa [Expr.eval] using hbv
        refine ⟨xvs ++ [bv], ?_, ?_⟩
        · rw [mapM_append_single, hxvs, hbv']
          rfl
        · rw [shapePackLin_append (mapM_length_value (BasicExpr.eval s) hxvs)]
          simp
      · intro s fv hfv
        obtain ⟨xvs, rv, hxvs, hrv, rfl⟩ :=
          mapM_append_single_inv (BasicExpr.eval s) hfv
        have hlenx : xvs.length = xs.length := mapM_length_value (BasicExpr.eval s) hxvs
        have hpackv : shapePackLin kvs xs.length (xvs ++ [rv]) =
            [.array kvs, .array xvs, rv] := by
          rw [shapePackLin_append hlenx]
          simp
        rw [hpackv]
        simp only [Expr.eval, shapeLitValues_eval hl s, hxvs, hrv, Option.map_some,
          List.mapM_cons, List.mapM_nil, Option.pure_def]
        rfl
      · intro _ t ht
        simp only [List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | rfl
        · exact mem_replicate_nonset (by decide) t ht
        · simp
      · intro hset
        exact absurd hset hnon
      · exact table_congr hcheck (fun _ => by
          intro t ht
          simp only [List.mem_append, List.mem_singleton] at ht
          rcases ht with ht | rfl
          · exact mem_replicate_nonset (by decide) t ht
          · simp)
          (fun hset => absurd hset hnon)
    · rw [if_neg hall] at h
      simp at h

theorem shapeLinReifFlat_spec {m : Model} {name : String}
    {ks xs : List BasicExpr} {b r : BasicExpr}
    {flat : List BasicExpr} {tys : List ShapeArgType} {pack : List Value → List Value}
    (h : shapeLinReifFlat (ShapeLookup.spec m) ks xs b r = some (flat, tys, pack))
    (hname : name = "int_lin_eq_reif" ∨ name = "int_lin_le_reif" ∨
      name = "int_lin_ne_reif") :
    ShapeTableSpec m name [.array ks, .array xs, .basic b, .basic r] flat tys pack := by
  unfold shapeLinReifFlat at h
  cases hl : shapeLitValues ks with
  | none => simp [hl] at h
  | some kvs =>
    simp only [hl] at h
    by_cases hall : (kvs.length = xs.length &&
        xs.all (shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.intT) &&
        shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.intT b &&
        shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.boolT r &&
        (basicHasLit xs || exprLitB (.basic r))) = true
    · rw [if_pos hall] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hflat, htys, hpack⟩ := h
      subst hflat
      subst htys
      rw [← hpack]
      have hparts : kvs.length = xs.length ∧
          xs.all (shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.intT) = true ∧
          shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.intT b = true ∧
          shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.boolT r = true ∧
          (basicHasLit xs || exprLitB (.basic r)) = true := by
        simpa [Bool.and_eq_true, and_assoc] using hall
      have hkl : kvs.length = ks.length :=
        mapM_length_value (BasicExpr.eval (fun _ => none)) (shapeLitValues_eval hl _)
      have hcheck : name ∈ fullCheckableNames := by
        rcases hname with rfl | rfl | rfl <;> decide
      have hnon : name ∉ setExtensionalNames := by
        rcases hname with rfl | rfl | rfl <;> decide
      refine ⟨?_, ?_, ?_, hcheck, ?_, ?_, ?_⟩
      · rw [shapeZipOk_append (by simp)]
        simp only [shapeZipOk_replicate hparts.2.1, shapeZipOk, hparts.2.2.1,
          hparts.2.2.2.1, Bool.and_true, Bool.and_self]
      · intro s av hav
        obtain ⟨v1, rest1, hv1, hrest1, rfl⟩ := mapM_cons_inv hav
        obtain ⟨v2, rest2, hv2, hrest2, rfl⟩ := mapM_cons_inv hrest1
        obtain ⟨bv, rest3, hbv, hrest3, rfl⟩ := mapM_cons_inv hrest2
        obtain ⟨rv, rest4, hrv, hrest4, rfl⟩ := mapM_cons_inv hrest3
        have hrest4' : rest4 = [] := by simpa using hrest4
        subst hrest4'
        obtain ⟨kvs', hkvs', rfl⟩ := mapM_array_inv hv1
        obtain ⟨xvs, hxvs, rfl⟩ := mapM_array_inv hv2
        have hkve : kvs' = kvs :=
          Option.some.inj (hkvs'.symm.trans (shapeLitValues_eval hl s))
        subst hkve
        have hbv' : BasicExpr.eval s b = some bv := by simpa [Expr.eval] using hbv
        have hrv' : BasicExpr.eval s r = some rv := by simpa [Expr.eval] using hrv
        have hbr : [b, r].mapM (BasicExpr.eval s) = some [bv, rv] := by
          simp only [List.mapM_cons, List.mapM_nil, Option.pure_def, hbv', hrv']
          rfl
        refine ⟨xvs ++ [bv, rv], ?_, ?_⟩
        · rw [mapM_append_two, hxvs, hbr]
          rfl
        · rw [shapePackLin_append (mapM_length_value (BasicExpr.eval s) hxvs)]
          simp
      · intro s fv hfv
        obtain ⟨xvs, restv, hxvs, hrestv, rfl⟩ :=
          mapM_append_two_inv (BasicExpr.eval s) hfv
        obtain ⟨bv, rest3, hbv, hrest3, rfl⟩ := mapM_cons_inv hrestv
        obtain ⟨rv, rest4, hrv, hrest4, rfl⟩ := mapM_cons_inv hrest3
        have hrest4' : rest4 = [] := by simpa using hrest4
        subst hrest4'
        have hlenx : xvs.length = xs.length := mapM_length_value (BasicExpr.eval s) hxvs
        have hpackv : shapePackLin kvs xs.length (xvs ++ [bv, rv]) =
            [.array kvs, .array xvs, bv, rv] := by
          rw [shapePackLin_append hlenx]
          simp
        rw [hpackv]
        simp only [Expr.eval, shapeLitValues_eval hl s, hxvs, hbv, hrv, Option.map_some,
          List.mapM_cons, List.mapM_nil, Option.pure_def]
        rfl
      · intro _ t ht
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with ht | rfl | rfl
        · exact mem_replicate_nonset (by decide) t ht
        · simp
        · simp
      · intro hset
        exact absurd hset hnon
      · exact table_congr hcheck (fun _ => by
          intro t ht
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with ht | rfl | rfl
          · exact mem_replicate_nonset (by decide) t ht
          · simp
          · simp)
          (fun hset => absurd hset hnon)
    · rw [if_neg hall] at h
      simp at h

theorem shapeTableFlat_spec_int_lin_eq {m : Model} {args : List Expr}
    {flat : List BasicExpr} {tys : List ShapeArgType} {pack : List Value → List Value}
    (h : shapeTableFlat (ShapeLookup.spec m) "int_lin_eq" args = some (flat, tys, pack)) :
    ShapeTableSpec m "int_lin_eq" args flat tys pack := by
  simp only [shapeTableFlat] at h
  rw [if_neg (by decide : ¬ shapeTableNames.contains "int_lin_eq" = true)] at h
  split at h
  case h_12 => exact shapeLinFlat_spec h (Or.inl rfl)
  all_goals simp_all

theorem shapeTableFlat_spec_int_lin_le {m : Model} {args : List Expr}
    {flat : List BasicExpr} {tys : List ShapeArgType} {pack : List Value → List Value}
    (h : shapeTableFlat (ShapeLookup.spec m) "int_lin_le" args = some (flat, tys, pack)) :
    ShapeTableSpec m "int_lin_le" args flat tys pack := by
  simp only [shapeTableFlat] at h
  rw [if_neg (by decide : ¬ shapeTableNames.contains "int_lin_le" = true)] at h
  split at h
  case h_13 => exact shapeLinFlat_spec h (Or.inr (Or.inl rfl))
  all_goals simp_all

theorem shapeTableFlat_spec_int_lin_ne {m : Model} {args : List Expr}
    {flat : List BasicExpr} {tys : List ShapeArgType} {pack : List Value → List Value}
    (h : shapeTableFlat (ShapeLookup.spec m) "int_lin_ne" args = some (flat, tys, pack)) :
    ShapeTableSpec m "int_lin_ne" args flat tys pack := by
  simp only [shapeTableFlat] at h
  rw [if_neg (by decide : ¬ shapeTableNames.contains "int_lin_ne" = true)] at h
  split at h
  case h_14 => exact shapeLinFlat_spec h (Or.inr (Or.inr rfl))
  all_goals simp_all

theorem shapeTableFlat_spec_int_lin_eq_reif {m : Model} {args : List Expr}
    {flat : List BasicExpr} {tys : List ShapeArgType} {pack : List Value → List Value}
    (h : shapeTableFlat (ShapeLookup.spec m) "int_lin_eq_reif" args =
      some (flat, tys, pack)) :
    ShapeTableSpec m "int_lin_eq_reif" args flat tys pack := by
  simp only [shapeTableFlat] at h
  rw [if_neg (by decide : ¬ shapeTableNames.contains "int_lin_eq_reif" = true)] at h
  split at h
  case h_15 => exact shapeLinReifFlat_spec h (Or.inl rfl)
  all_goals simp_all

theorem shapeTableFlat_spec_int_lin_le_reif {m : Model} {args : List Expr}
    {flat : List BasicExpr} {tys : List ShapeArgType} {pack : List Value → List Value}
    (h : shapeTableFlat (ShapeLookup.spec m) "int_lin_le_reif" args =
      some (flat, tys, pack)) :
    ShapeTableSpec m "int_lin_le_reif" args flat tys pack := by
  simp only [shapeTableFlat] at h
  rw [if_neg (by decide : ¬ shapeTableNames.contains "int_lin_le_reif" = true)] at h
  split at h
  case h_16 => exact shapeLinReifFlat_spec h (Or.inr (Or.inl rfl))
  all_goals simp_all

theorem shapeTableFlat_spec_int_lin_ne_reif {m : Model} {args : List Expr}
    {flat : List BasicExpr} {tys : List ShapeArgType} {pack : List Value → List Value}
    (h : shapeTableFlat (ShapeLookup.spec m) "int_lin_ne_reif" args =
      some (flat, tys, pack)) :
    ShapeTableSpec m "int_lin_ne_reif" args flat tys pack := by
  simp only [shapeTableFlat] at h
  rw [if_neg (by decide : ¬ shapeTableNames.contains "int_lin_ne_reif" = true)] at h
  split at h
  case h_17 => exact shapeLinReifFlat_spec h (Or.inr (Or.inr rfl))
  all_goals simp_all

theorem shapeTableFlat_spec_bclause {m : Model} {args : List Expr}
    {flat : List BasicExpr} {tys : List ShapeArgType} {pack : List Value → List Value}
    (h : shapeTableFlat (ShapeLookup.spec m) "bool_clause" args = some (flat, tys, pack)) :
    ShapeTableSpec m "bool_clause" args flat tys pack := by
  simp only [shapeTableFlat] at h
  rw [if_neg (by decide : ¬ shapeTableNames.contains "bool_clause" = true)] at h
  split at h
  case h_9 =>
    rename_i xs ys heq
    by_cases hall : (List.all xs (shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.boolT) &&
        List.all ys (shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.boolT) &&
        argsHaveLit [.array xs, .array ys]) = true
    · rw [if_pos hall] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hflat, htys, hpack⟩ := h
      subst hflat
      subst htys
      rw [← hpack]
      have hparts : List.all xs (shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.boolT) = true ∧
          List.all ys (shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.boolT) = true ∧
          argsHaveLit [.array xs, .array ys] = true := by
        simpa [Bool.and_eq_true, and_assoc] using hall
      have hnon : "bool_clause" ∉ setExtensionalNames := by decide
      refine ⟨?_, ?_, ?_, by decide, ?_, ?_, ?_⟩
      · rw [shapeZipOk_append (by simp)]
        simp only [shapeZipOk_replicate hparts.1, shapeZipOk_replicate hparts.2.1,
          Bool.and_self]
      · intro s av hav
        obtain ⟨v1, rest1, hv1, hrest1, rfl⟩ := mapM_cons_inv hav
        obtain ⟨v2, rest2, hv2, hrest2, rfl⟩ := mapM_cons_inv hrest1
        have hrest2' : rest2 = [] := by simpa using hrest2
        subst hrest2'
        obtain ⟨fxs, hfxs, rfl⟩ := mapM_array_inv hv1
        obtain ⟨fys, hfys, rfl⟩ := mapM_array_inv hv2
        refine ⟨fxs ++ fys, ?_, ?_⟩
        · rw [mapM_append_two, hfxs, hfys]
          rfl
        · simp only [shapePackClause]
          rw [← mapM_length_value (BasicExpr.eval s) hfxs]
          simp
      · intro s fv hfv
        obtain ⟨fxs, fys, hfxs, hfys, rfl⟩ :=
          mapM_append_two_inv (BasicExpr.eval s) hfv
        have hlx : fxs.length = xs.length := mapM_length_value (BasicExpr.eval s) hfxs
        have hly : fys.length = ys.length := mapM_length_value (BasicExpr.eval s) hfys
        have hpackv : shapePackClause xs.length (fxs ++ fys) =
            [.array fxs, .array fys] := by
          simp only [shapePackClause]
          rw [show xs.length = fxs.length from hlx.symm]
          simp
        rw [hpackv]
        simp only [Expr.eval, hfxs, hfys, Option.map_some, List.mapM_cons,
          List.mapM_nil, Option.pure_def]
        rfl
      · intro _ t ht
        simp only [List.mem_append, List.mem_replicate] at ht
        rcases ht with (⟨_, ht⟩ | ⟨_, ht⟩) <;> subst ht <;> simp
      · intro hset
        exact absurd hset hnon
      · exact table_congr (by decide) (fun _ => by
          intro t ht
          simp only [List.mem_append, List.mem_replicate] at ht
          rcases ht with (⟨_, ht⟩ | ⟨_, ht⟩) <;> subst ht <;> simp)
          (fun hset => absurd hset hnon)
    · rw [if_neg hall] at h
      simp at h
  all_goals simp_all
theorem shapeTableFlat_spec_aband {m : Model} {args : List Expr}
    {flat : List BasicExpr} {tys : List ShapeArgType} {pack : List Value → List Value}
    (h : shapeTableFlat (ShapeLookup.spec m) "array_bool_and" args = some (flat, tys, pack)) :
    ShapeTableSpec m "array_bool_and" args flat tys pack := by
  simp only [shapeTableFlat] at h
  rw [if_neg (by decide : ¬ shapeTableNames.contains "array_bool_and" = true)] at h
  split at h
  case h_10 =>
    rename_i es r hname
    by_cases hall : (List.all es (shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.boolT) &&
        shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.boolT r &&
        argsHaveLit [.array es, .basic r]) = true
    · rw [if_pos hall] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hflat, htys, hpack⟩ := h
      subst hflat
      subst htys
      rw [← hpack]
      have hparts : List.all es (shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.boolT) = true ∧
          shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.boolT r = true ∧
          argsHaveLit [.array es, .basic r] = true := by
        simpa [Bool.and_eq_true, and_assoc] using hall
      have hnon : "array_bool_and" ∉ setExtensionalNames := by decide
      refine ⟨?_, ?_, ?_, by decide, ?_, ?_, ?_⟩
      · rw [shapeZipOk_append (by simp)]
        simp only [shapeZipOk_replicate hparts.1, shapeZipOk, hparts.2.1,
          Bool.and_true, Bool.and_self]
      · intro s av hav
        obtain ⟨v, rest, hv, hrest, rfl⟩ := mapM_cons_inv hav
        obtain ⟨w, rest2, hw, hrest2, rfl⟩ := mapM_cons_inv hrest
        have hrest2' : rest2 = [] := by simpa using hrest2
        subst hrest2'
        obtain ⟨fvs, hfs, rfl⟩ := mapM_array_inv hv
        refine ⟨fvs ++ [w], ?_, ?_⟩
        · have hr : BasicExpr.eval s r = some w := by simpa [Expr.eval] using hw
          rw [mapM_append_single, hfs, hr]
          rfl
        · simp only [shapePackOr]
          rw [← mapM_length_value (BasicExpr.eval s) hfs]
          simp
      · intro s fv hfv
        obtain ⟨fvs, rv, hfs, hrv, rfl⟩ :=
          mapM_append_single_inv (BasicExpr.eval s) hfv
        have hlen : fvs.length = es.length := mapM_length_value (BasicExpr.eval s) hfs
        have htake : (fvs ++ [rv]).take fvs.length = fvs := by simp
        have hdrop : (fvs ++ [rv]).drop fvs.length = [rv] := by simp
        rw [show es.length = fvs.length from hlen.symm]
        simp only [Expr.eval, hfs, hrv, Option.map_some, List.mapM_cons,
          List.mapM_nil, Option.pure_def, shapePackOr, htake, hdrop]
        rfl
      · intro _ t ht
        simp only [List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | rfl
        · exact mem_replicate_nonset (by decide) t ht
        · simp
      · intro hset
        exact absurd hset hnon
      · exact table_congr (by decide) (fun _ => by
          intro t ht
          simp only [List.mem_append, List.mem_singleton] at ht
          rcases ht with ht | rfl
          · exact mem_replicate_nonset (by decide) t ht
          · simp)
          (fun hset => absurd hset hnon)
    · rw [if_neg hall] at h
      simp at h
  all_goals simp_all
theorem shapeTableFlat_spec_adiff {m : Model} {args : List Expr}
    {flat : List BasicExpr} {tys : List ShapeArgType} {pack : List Value → List Value}
    (h : shapeTableFlat (ShapeLookup.spec m) "all_different" args = some (flat, tys, pack)) :
    ShapeTableSpec m "all_different" args flat tys pack := by
  simp only [shapeTableFlat] at h
  rw [if_neg (by decide : ¬ shapeTableNames.contains "all_different" = true)] at h
  split at h
  case h_11 =>
    rename_i es hname
    by_cases hall : (List.all es (shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.intT) &&
        argsHaveLit [.array es]) = true
    · rw [if_pos hall] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hflat, htys, hpack⟩ := h
      subst hflat
      subst htys
      rw [← hpack]
      have hparts : List.all es (shapeArgTypeOk (ShapeLookup.spec m) ShapeArgType.intT) = true ∧
          argsHaveLit [.array es] = true := by
        simpa [Bool.and_eq_true] using hall
      have hnon : "all_different" ∉ setExtensionalNames := by decide
      refine ⟨shapeZipOk_replicate hparts.1, ?_, ?_, by decide, ?_, ?_, ?_⟩
      · intro s av hav
        obtain ⟨v, rest, hv, hrest, rfl⟩ := mapM_cons_inv hav
        have hrest' : rest = [] := by
          simpa using hrest
        subst hrest'
        obtain ⟨vs, hvs, rfl⟩ := mapM_array_inv hv
        exact ⟨vs, hvs, rfl⟩
      · intro s fv hfv
        simp only [Expr.eval, hfv, Option.map_some, List.mapM_cons,
          List.mapM_nil, Option.pure_def, shapePackArray]
        rfl
      · intro _ t ht
        exact mem_replicate_nonset (by decide) t ht
      · intro hset
        exact absurd hset hnon
      · exact table_congr (by decide) (fun _ => mem_replicate_nonset (by decide))
          (fun hset => absurd hset hnon)
    · rw [if_neg hall] at h
      simp at h
  all_goals simp_all
theorem shapeTableFlat_spec {m : Model} {name : String} {args : List Expr}
    {flat : List BasicExpr} {tys : List ShapeArgType} {pack : List Value → List Value}
    (h : shapeTableFlat (ShapeLookup.spec m) name args = some (flat, tys, pack)) :
    ShapeTableSpec m name args flat tys pack := by
  by_cases hnames : shapeTableNames.contains name = true
  · exact shapeTableFlat_spec_names h hnames
  · by_cases h1 : name = "array_bool_xor"
    · subst h1
      exact shapeTableFlat_spec_xor h
    · by_cases h2 : name = "all_different_except_0"
      · subst h2
        exact shapeTableFlat_spec_alldiff h
      · by_cases h3 : name = "array_bool_or"
        · subst h3
          exact shapeTableFlat_spec_or h
        · by_cases h4 : name = "bool_clause_reif"
          · subst h4
            exact shapeTableFlat_spec_clause h
          · by_cases h5 : name = "array_bool_element"
            · subst h5
              exact shapeTableFlat_spec_abelem h
            · by_cases h6 : name = "array_int_element"
              · subst h6
                exact shapeTableFlat_spec_aielem h
              · by_cases h7 : name = "array_var_bool_element"
                · subst h7
                  exact shapeTableFlat_spec_avbelem h
                · by_cases h8 : name = "array_var_int_element"
                  · subst h8
                    exact shapeTableFlat_spec_avielem h
                  · by_cases h9 : name = "bool_clause"
                    · subst h9
                      exact shapeTableFlat_spec_bclause h
                    · by_cases h10 : name = "array_bool_and"
                      · subst h10
                        exact shapeTableFlat_spec_aband h
                      · by_cases h11 : name = "all_different"
                        · subst h11
                          exact shapeTableFlat_spec_adiff h
                        · by_cases h12 : name = "int_lin_eq"
                          · subst h12
                            exact shapeTableFlat_spec_int_lin_eq h
                          · by_cases h13 : name = "int_lin_le"
                            · subst h13
                              exact shapeTableFlat_spec_int_lin_le h
                            · by_cases h14 : name = "int_lin_ne"
                              · subst h14
                                exact shapeTableFlat_spec_int_lin_ne h
                              · by_cases h15 : name = "int_lin_eq_reif"
                                · subst h15
                                  exact shapeTableFlat_spec_int_lin_eq_reif h
                                · by_cases h16 : name = "int_lin_le_reif"
                                  · subst h16
                                    exact shapeTableFlat_spec_int_lin_le_reif h
                                  · by_cases h17 : name = "int_lin_ne_reif"
                                    · subst h17
                                      exact shapeTableFlat_spec_int_lin_ne_reif h
                                    · by_cases h18 : name = "array_var_bool_element_nonshifted"
                                      · subst h18
                                        exact shapeTableFlat_spec_avbelem_nonshifted h
                                      · by_cases h19 : name = "array_var_int_element_nonshifted"
                                        · subst h19
                                          exact shapeTableFlat_spec_avielem_nonshifted h
                                        · by_cases h20 : name = "array_int_maximum"
                                          · subst h20
                                            exact shapeTableFlat_spec_avmax h
                                          · by_cases h21 : name = "array_int_minimum"
                                            · subst h21
                                              exact shapeTableFlat_spec_avmin h
                                            · simp only [shapeTableFlat] at h
                                              rw [if_neg hnames] at h
                                              split at h <;> simp_all

def ShapeFlatOK (L : ShapeLookup) : BasicExpr → Prop
  | .lit _ => True
  | .ident x => (∃ vals, L.intV x.name = some vals) ∨
      (∃ us, L.setU x.name = some us) ∨ L.isBool x.name = true

theorem shapeAlts_flatOK {L : ShapeLookup} {taken : List String}
    {st : ShapeState} {e : BasicExpr} {alts : List ShapeAlt} {st' : ShapeState}
    (h : shapeAlts L taken st e = some (alts, st')) : ShapeFlatOK L e := by
  cases e with
  | lit l => simp [ShapeFlatOK]
  | ident x =>
      simp only [shapeAlts] at h
      cases hv : L.intV x.name with
      | some vals => exact Or.inl ⟨vals, hv⟩
      | none =>
        cases hu : L.setU x.name with
        | some us => exact Or.inr (Or.inl ⟨us, hu⟩)
        | none =>
          cases hb : L.isBool x.name with
          | true => exact Or.inr (Or.inr hb)
          | false => simp [hv, hu, hb] at h

/-- A Boolean lookup names a declared variable, hence a taken name. -/
theorem modelIsBool?_name_taken {taken : List String} {m : Model}
    (hwf : WellFormed fullSig m) (hsup : ∀ x ∈ setTaken m, x ∈ taken)
    {x : String} (h : modelIsBool? m x = true) : x ∈ taken := by
  obtain ⟨ty, anns, init, hd, hty⟩ := modelIsBool?_go_true h
  have hmem : x ∈ m.variables.map (fun d => d.name.name) :=
    List.mem_map.mpr ⟨_, hd, rfl⟩
  exact hsup x (List.mem_append_right _ hmem)

theorem shapeIntVarAlts_wf {m : Model} {taken : List String} {x : String}
    (hxmem : x ∈ taken) (hwell : ∃ vals, modelIntValues? m x = some vals) :
    ∀ {vals : List Int} {st : ShapeState} {alts : List ShapeAlt} {st' : ShapeState},
      st.WF taken m → shapeIntVarAlts taken st x vals = some (alts, st') →
      st'.WF taken m := by
  intro vals
  induction vals with
  | nil =>
      intro st alts st' hwf h
      simp only [shapeIntVarAlts, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hwf
  | cons v vs ih =>
      intro st alts st' hwf h
      simp only [shapeIntVarAlts] at h
      cases hb : st.freshBool taken (.eq x v) with
      | mk b st1 =>
        simp only [hb] at h
        cases hr : shapeIntVarAlts taken st1 x vs with
        | none => simp [hr] at h
        | some p =>
          cases p with
          | mk alts2 st2 =>
            simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hwf1 : st1.WF taken m := by
              have h' := ShapeState.freshBool_wf hwf (.eq x v)
                (by
                  intro d hd
                  simp only [ShapeKind.deps, ShapeKind.sourceDeps,
                    ShapeKind.auxDeps, List.append_nil, List.mem_singleton] at hd
                  subst hd
                  exact Or.inl hxmem)
                (by
                  intro d hd
                  simp only [ShapeKind.sourceDeps, List.mem_singleton] at hd
                  subst hd
                  exact hxmem)
                (by
                  intro d hd
                  simp only [ShapeKind.auxDeps, List.not_mem_nil] at hd)
                (by simp [ShapeAux.TyOk])
                hwell
              simpa only [hb] using h'
            exact ih hwf1 hr

theorem shapeSetBits_wf {m : Model} {taken : List String} {S : String}
    (hSmem : S ∈ taken) (hwell : ∃ us, modelSetUniverse? m S = some us) :
    ∀ {us : List Int} {st : ShapeState} {bits : List (Int × String)} {st' : ShapeState},
      st.WF taken m → shapeSetBits taken st S us = some (bits, st') →
      st'.WF taken m := by
  intro us
  induction us with
  | nil =>
      intro st bits st' hwf h
      simp only [shapeSetBits, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hwf
  | cons v vs ih =>
      intro st bits st' hwf h
      simp only [shapeSetBits] at h
      cases hb : st.freshBool taken (.member S v) with
      | mk b st1 =>
        simp only [hb] at h
        cases hr : shapeSetBits taken st1 S vs with
        | none => simp [hr] at h
        | some p =>
          cases p with
          | mk bits2 st2 =>
            simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hwf1 : st1.WF taken m := by
              have h' := ShapeState.freshBool_wf hwf (.member S v)
                (by
                  intro d hd
                  simp only [ShapeKind.deps, ShapeKind.sourceDeps,
                    ShapeKind.auxDeps, List.append_nil, List.mem_singleton] at hd
                  subst hd
                  exact Or.inl hSmem)
                (by
                  intro d hd
                  simp only [ShapeKind.sourceDeps, List.mem_singleton] at hd
                  subst hd
                  exact hSmem)
                (by
                  intro d hd
                  simp only [ShapeKind.auxDeps, List.not_mem_nil] at hd)
                (by simp [ShapeAux.TyOk])
                hwell
              simpa only [hb] using h'
            exact ih hwf1 hr

theorem shapeSetVarAlts_wf {m : Model} {taken : List String} {S : String}
    (hSmem : S ∈ taken) (hwell : ∃ us, modelSetUniverse? m S = some us) :
    ∀ {us : List Int} {subs : List (List Int)} {st : ShapeState}
      {alts : List ShapeAlt} {st' : ShapeState},
      st.WF taken m → shapeSetVarAlts taken st S us subs = some (alts, st') →
      st'.WF taken m := by
  intro us subs st alts st' hwf h
  unfold shapeSetVarAlts at h
  cases hb : shapeSetBits taken st S us with
  | none => simp [hb] at h
  | some p =>
    cases p with
    | mk bits st1 =>
      simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact shapeSetBits_wf hSmem hwell hwf hb

theorem shapeAlts_wf {m : Model} {taken : List String} :
    ∀ {st : ShapeState} {e : BasicExpr} {alts : List ShapeAlt} {st' : ShapeState},
      WellFormed fullSig m → (∀ x ∈ setTaken m, x ∈ taken) → st.WF taken m →
      shapeAlts (ShapeLookup.spec m) taken st e = some (alts, st') →
      st'.WF taken m := by
  intro st e alts st' hmwf hsup hwf h
  cases e with
  | lit l =>
      cases l <;> simp only [shapeAlts, Option.some.injEq, Prod.mk.injEq] at h <;>
        (obtain ⟨rfl, rfl⟩ := h; exact hwf)
  | ident x =>
      simp only [shapeAlts, ShapeLookup.spec] at h
      cases hv : modelIntValues? m x.name with
      | some vals =>
        simp only [hv] at h
        exact shapeIntVarAlts_wf
          (modelIntValues?_name_taken hmwf hsup hv) ⟨vals, hv⟩ hwf h
      | none =>
        cases hu : modelSetUniverse? m x.name with
        | some us =>
          by_cases hlen : us.length ≤ 10
          · simp only [hv, hu, if_pos hlen] at h
            exact shapeSetVarAlts_wf
              (modelSetUniverse?_name_taken hmwf hsup hu) ⟨us, hu⟩ hwf h
          · simp only [hv, hu, if_neg hlen] at h
            cases h
        | none =>
          cases hb : modelIsBool? m x.name with
          | true =>
            simp only [hv, hu, hb] at h
            obtain ⟨rfl, rfl⟩ := h
            exact hwf
          | false => simp [hv, hu, hb] at h

theorem shapeAltsList_wf {m : Model} {taken : List String} :
    ∀ {st : ShapeState} {es : List BasicExpr}
      {alts : List (List ShapeAlt)} {st' : ShapeState},
      WellFormed fullSig m → (∀ x ∈ setTaken m, x ∈ taken) → st.WF taken m →
      shapeAltsList (ShapeLookup.spec m) taken st es = some (alts, st') →
      st'.WF taken m := by
  intro st es
  induction es generalizing st with
  | nil =>
      intro alts st' hmwf hsup hwf h
      simp only [shapeAltsList, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hwf
  | cons e es ih =>
      intro alts st' hmwf hsup hwf h
      simp only [shapeAltsList] at h
      cases ha : shapeAlts (ShapeLookup.spec m) taken st e with
      | none => simp [ha] at h
      | some p =>
        cases p with
        | mk as st1 =>
          cases hr : shapeAltsList (ShapeLookup.spec m) taken st1 es with
          | none => simp [ha, hr] at h
          | some q =>
            cases q with
            | mk rest st2 =>
              simp only [ha, hr, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ih hmwf hsup (shapeAlts_wf hmwf hsup hwf ha) hr

theorem shapeIntVarAlts_newHolds {taken : List String} {x : String} :
    ∀ (vals : List Int) {st : ShapeState} {alts : List ShapeAlt} {st' : ShapeState}
      {s : Store},
      shapeIntVarAlts taken st x vals = some (alts, st') → st'.DefHolds s →
      st.NewHolds st' s := by
  intro vals
  induction vals with
  | nil =>
      intro st alts st' s h hdefs
      simp only [shapeIntVarAlts, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      intro c hc
      exact Or.inl hc
  | cons v vs ih =>
      intro st alts st' s h hdefs
      simp only [shapeIntVarAlts] at h
      cases hb : st.freshBool taken (.eq x v) with
      | mk b st1 =>
        simp only [hb] at h
        cases hr : shapeIntVarAlts taken st1 x vs with
        | none => simp [hr] at h
        | some p =>
          cases p with
          | mk alts2 st2 =>
            simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hdefs1 : st1.DefHolds s :=
              ShapeState.DefHolds.mono
                (shapeIntVarAlts_aux_subset taken x vs hr)
                (shapeIntVarAlts_cacheLe taken x vs hr) hdefs
            exact ShapeState.newHolds_trans
              (ShapeState.freshBool_newHolds hb hdefs1) (ih hr hdefs)

theorem shapeSetBits_newHolds {taken : List String} {S : String} :
    ∀ (us : List Int) {st : ShapeState} {bits : List (Int × String)}
      {st' : ShapeState} {s : Store},
      shapeSetBits taken st S us = some (bits, st') → st'.DefHolds s →
      st.NewHolds st' s := by
  intro us
  induction us with
  | nil =>
      intro st bits st' s h hdefs
      simp only [shapeSetBits, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      intro c hc
      exact Or.inl hc
  | cons v vs ih =>
      intro st bits st' s h hdefs
      simp only [shapeSetBits] at h
      cases hb : st.freshBool taken (.member S v) with
      | mk b st1 =>
        simp only [hb] at h
        cases hr : shapeSetBits taken st1 S vs with
        | none => simp [hr] at h
        | some p =>
          cases p with
          | mk bits2 st2 =>
            simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hdefs1 : st1.DefHolds s :=
              ShapeState.DefHolds.mono
                (shapeSetBits_aux_subset taken S vs hr)
                (shapeSetBits_cacheLe taken S vs hr) hdefs
            exact ShapeState.newHolds_trans
              (ShapeState.freshBool_newHolds hb hdefs1) (ih hr hdefs)

theorem shapeSetVarAlts_newHolds {taken : List String} {S : String} :
    ∀ (us : List Int) (subs : List (List Int)) {st : ShapeState}
      {alts : List ShapeAlt} {st' : ShapeState} {s : Store},
      shapeSetVarAlts taken st S us subs = some (alts, st') → st'.DefHolds s →
      st.NewHolds st' s := by
  intro us subs st alts st' s h hdefs
  unfold shapeSetVarAlts at h
  cases hb : shapeSetBits taken st S us with
  | none => simp [hb] at h
  | some p =>
    cases p with
    | mk bits st1 =>
      simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact shapeSetBits_newHolds us hb hdefs

theorem shapeAlts_newHolds {m : Model} {taken : List String} :
    ∀ {st : ShapeState} {e : BasicExpr} {alts : List ShapeAlt} {st' : ShapeState}
      {s : Store},
      shapeAlts (ShapeLookup.spec m) taken st e = some (alts, st') →
      st'.DefHolds s → st.NewHolds st' s := by
  intro st e alts st' s h hdefs
  cases e with
  | lit l =>
      cases l <;> simp only [shapeAlts] at h <;>
        (obtain ⟨rfl, rfl⟩ := h; intro c hc; exact Or.inl hc)
  | ident x =>
      simp only [shapeAlts, ShapeLookup.spec] at h
      cases hv : modelIntValues? m x.name with
      | some vals =>
        simp only [hv] at h
        exact shapeIntVarAlts_newHolds vals h hdefs
      | none =>
        cases hu : modelSetUniverse? m x.name with
        | some us =>
          by_cases hlen : us.length ≤ 10
          · simp only [hv, hu, if_pos hlen] at h
            exact shapeSetVarAlts_newHolds us (shapeSublists us) h hdefs
          · simp only [hv, hu, if_neg hlen] at h
            cases h
        | none =>
          cases hb : modelIsBool? m x.name with
          | true =>
            simp only [hv, hu, hb] at h
            obtain ⟨rfl, rfl⟩ := h
            intro c hc
            exact Or.inl hc
          | false => simp [hv, hu, hb] at h

theorem shapeAltsList_newHolds {m : Model} {taken : List String} :
    ∀ {st : ShapeState} {flat : List BasicExpr} {alts : List (List ShapeAlt)}
      {st' : ShapeState} {s : Store},
      shapeAltsList (ShapeLookup.spec m) taken st flat = some (alts, st') →
      st'.DefHolds s → st.NewHolds st' s := by
  intro st flat
  induction flat generalizing st with
  | nil =>
      intro alts st' s h hdefs
      simp only [shapeAltsList, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      intro c hc
      exact Or.inl hc
  | cons e es ih =>
      intro alts st' s h hdefs
      simp only [shapeAltsList] at h
      cases ha : shapeAlts (ShapeLookup.spec m) taken st e with
      | none => simp [ha] at h
      | some p =>
        cases p with
        | mk as st1 =>
          cases hr : shapeAltsList (ShapeLookup.spec m) taken st1 es with
          | none => simp [ha, hr] at h
          | some q =>
            cases q with
            | mk rest st2 =>
              simp only [ha, hr, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hdefs1 : st1.DefHolds s :=
                ShapeState.DefHolds.mono
                  (shapeAltsList_aux_subset taken hr)
                  (shapeAltsList_cacheLe taken hr) hdefs
              exact ShapeState.newHolds_trans
                (shapeAlts_newHolds ha hdefs1) (ih hr hdefs)

/-! ## End Stage B -/


/-! ## Direct-table proof helpers -/

theorem shapeArgTypeOk_typed {m : Model} {t : ShapeArgType} {e : BasicExpr}
    (ht : shapeArgTypeOk (ShapeLookup.spec m) t e = true)
    {s : Store} {v : Value}
    (hint : ShapeIntDomains m s) (hset : ShapeSetDomains m s)
    (hbool : ShapeBoolDomains m s)
    (hv : BasicExpr.eval s e = some v) :
    ShapeTypedVal t v := by
  cases t with
  | boolT =>
    cases e with
    | lit l =>
      cases l with
      | bool b =>
        have hv' : v = .bool b := by
          simpa [BasicExpr.eval, BasicLiteral.denote] using hv.symm
        exact ⟨b, hv'⟩
      | int k => simp [shapeArgTypeOk] at ht
      | set sl => simp [shapeArgTypeOk] at ht
    | ident x =>
      simp only [shapeArgTypeOk, ShapeLookup.spec] at ht
      obtain ⟨p, hp⟩ := hbool x.name ht
      have hv' : s (Ident.mk x.name) = some v := by simpa [BasicExpr.eval] using hv
      exact ⟨p, Option.some.inj (hv'.symm.trans hp)⟩
  | intT =>
    cases e with
    | lit l =>
      cases l with
      | bool b => simp [shapeArgTypeOk] at ht
      | int k =>
        have hv' : v = .int k := by
          simpa [BasicExpr.eval, BasicLiteral.denote] using hv.symm
        exact ⟨k, hv'⟩
      | set sl => simp [shapeArgTypeOk] at ht
    | ident x =>
      simp only [shapeArgTypeOk, ShapeLookup.spec] at ht
      cases hV : modelIntValues? m x.name with
      | none => simp [hV] at ht
      | some vals =>
        obtain ⟨⟨i, hi⟩, _⟩ := hint x.name vals hV
        have hv' : s (Ident.mk x.name) = some v := by simpa [BasicExpr.eval] using hv
        exact ⟨i, Option.some.inj (hv'.symm.trans hi)⟩
  | setT =>
    cases e with
    | lit l =>
      cases l with
      | bool b => simp [shapeArgTypeOk] at ht
      | int k => simp [shapeArgTypeOk] at ht
      | set sl =>
        have hv' : v = .setOfInt sl.denote := by
          simpa [BasicExpr.eval, BasicLiteral.denote, SetLiteral.denote] using hv.symm
        exact ⟨sl.denote, hv'⟩
    | ident x =>
      simp only [shapeArgTypeOk, ShapeLookup.spec] at ht
      cases hU : modelSetUniverse? m x.name with
      | none => simp [hU] at ht
      | some us =>
        obtain ⟨sv, hsv⟩ := hset.1 x.name us hU
        have hv' : s (Ident.mk x.name) = some v := by simpa [BasicExpr.eval] using hv
        exact ⟨sv, Option.some.inj (hv'.symm.trans hsv)⟩

theorem shapeZipOk_typed {m : Model} {tys : List ShapeArgType} {flat : List BasicExpr}
    (hz : shapeZipOk (ShapeLookup.spec m) tys flat = true)
    {s : Store} {fv : List Value}
    (hint : ShapeIntDomains m s) (hset : ShapeSetDomains m s)
    (hbool : ShapeBoolDomains m s)
    (hfv : flat.mapM (BasicExpr.eval s) = some fv) :
    ShapeListTyped tys fv := by
  induction tys generalizing flat fv with
  | nil =>
    cases flat with
    | nil =>
      have hfv' : fv = [] := by simpa [List.mapM_nil] using hfv.symm
      subst hfv'
      exact trivial
    | cons e es => simp [shapeZipOk] at hz
  | cons t ts ih =>
    cases flat with
    | nil => simp [shapeZipOk] at hz
    | cons e es =>
      obtain ⟨v, rest, hv, hrest, rfl⟩ := mapM_cons_inv hfv
      simp only [shapeZipOk, Bool.and_eq_true] at hz
      exact ⟨shapeArgTypeOk_typed hz.1 hint hset hbool hv, ih hz.2 hrest⟩

/-- A `bool_clause` forbidding a true combination does not hold. -/
theorem shapeTableClause_false {s : Store} {c : ShapeCombo}
    (h : c.True s) : ¬ (shapeTableClause c).Holds fullInterp s := by
  intro hh
  have hargs : (shapeTableClause c).args =
      [.array (c.neg.map shapeName), .array (c.pos.map shapeName)] := rfl
  have hname : (shapeTableClause c).name.name = "bool_clause" := rfl
  have hcl := holds_bool_clause_shape (s := s) (pos := c.neg) (neg := c.pos)
    (c := shapeTableClause c) hname hargs hh
  rcases hcl with ⟨x, hx, hxt⟩ | ⟨y, hy, hyf⟩
  · have h1 := h.2 x hx
    rw [h1] at hxt
    exact absurd hxt (by simp)
  · have h1 := h.1 y hy
    rw [h1] at hyf
    exact absurd hyf (by simp)

/-- A combination all of whose names are Boolean is true when its
    forbidding clause fails. -/
theorem ShapeCombo.true_of_not_clause {s : Store} {c : ShapeCombo}
    (hbn : c.BoolNames s) (h : ¬ (shapeTableClause c).Holds fullInterp s) :
    c.True s := by
  by_cases hnt : c.True s
  · exact hnt
  · exfalso
    apply h
    have hcl := (holds_bool_clause_shape_bool (s := s) (pos := c.neg) (neg := c.pos)
    (bp := fun x => match s (Ident.mk x) with
      | some (.bool p) => p
      | _ => false)
    (bn := fun y => match s (Ident.mk y) with
      | some (.bool p) => p
      | _ => false)
    (fun x hx => by
      obtain ⟨p, hp⟩ := hbn.2 x hx
      simp [hp])
    (fun y hy => by
      obtain ⟨p, hp⟩ := hbn.1 y hy
      simp [hp])
    (by
      by_cases hA : ∃ x ∈ c.neg, s (Ident.mk x) ≠ some (.bool false)
      · left
        rcases hA with ⟨x, hx, hne⟩
        obtain ⟨p, hp⟩ := hbn.2 x hx
        refine ⟨x, hx, ?_⟩
        simp only [hp] at hne ⊢
        cases p with
        | true => rfl
        | false => exact absurd rfl hne
      · right
        have hneg : ∀ x ∈ c.neg, s (Ident.mk x) = some (.bool false) := by
          intro x hx
          by_cases h : s (Ident.mk x) = some (.bool false)
          · exact h
          · exact absurd ⟨x, hx, h⟩ hA
        by_cases hB : ∃ y ∈ c.pos, s (Ident.mk y) ≠ some (.bool true)
        · rcases hB with ⟨y, hy, hne⟩
          obtain ⟨p, hp⟩ := hbn.1 y hy
          refine ⟨y, hy, ?_⟩
          simp only [hp] at hne ⊢
          cases p with
          | true => exact absurd rfl hne
          | false => rfl
        · exfalso
          apply hnt
          refine ⟨?_, hneg⟩
          intro y hy
          by_cases h : s (Ident.mk y) = some (.bool true)
          · exact h
          · exact absurd ⟨y, hy, h⟩ hB))
    simpa [shapeTableClause] using hcl

theorem shapeTableClause_mem_of_false {name : String}
    {pack : List Value → List Value} {cs : List ShapeCombo} {c : ShapeCombo}
    (hc : c ∈ cs) (hf : fullInterpB (Ident.mk name) (pack c.vals) = false) :
    shapeTableClause c ∈ shapeTableClauses name pack cs := by
  unfold shapeTableClauses
  rw [List.mem_filterMap]
  exact ⟨c, hc, by simp [hf]⟩

/-! ## Correctness of one direct table -/

theorem shapeAltsList_boolNames {s : Store} {alts : List (List ShapeAlt)}
    {vs : List Value} (h : ShapeAltsListCorr s alts vs) :
    ∀ as ∈ alts, ∀ a ∈ as, ShapeAlt.BoolNames s a := by
  induction alts generalizing vs with
  | nil => intro as has; simp at has
  | cons as rest ih =>
    cases vs with
    | nil => simp [ShapeAltsListCorr, Forall2] at h
    | cons v vs =>
      simp only [ShapeAltsListCorr, Forall2] at h
      obtain ⟨hhead, htail⟩ := h
      intro as' has'
      rcases List.mem_cons.mp has' with rfl | has'
      · intro a ha
        exact (hhead.1 a ha).2.1
      · exact ih htail as' has'

theorem shapeTable_sound {m : Model} {taken : List String} {st st' : ShapeState}
    {name : String} {args : List Expr} {anns : List Annotation}
    {flat : List BasicExpr} {tys : List ShapeArgType}
    {pack : List Value → List Value} {alts : List (List ShapeAlt)}
    (htab : shapeTableFlat (ShapeLookup.spec m) name args = some (flat, tys, pack))
    (halt : shapeAltsList (ShapeLookup.spec m) taken st flat = some (alts, st'))
    {s : Store} (hdefs : st'.DefHolds s)
    (hholds : (st'.emitList (shapeTableClauses name pack (shapeCombos alts))).Holds s)
    (hint : ShapeIntDomains m s) (hset : ShapeSetDomains m s)
    (hbool : ShapeBoolDomains m s) :
    (ConstraintItem.mk (Ident.mk name) args anns).Holds fullInterp s := by
  have hspec := shapeTableFlat_spec htab
  obtain ⟨fv, hfv⟩ := shapeZipOk_total hspec.zip hint hset hbool
  have hargs : args.mapM (Expr.eval s) = some (pack fv) := hspec.flat_args s fv hfv
  refine ⟨pack fv, hargs, ?_⟩
  have hbiff := fullInterpB_iff (n := name) (args := pack fv) hspec.checkable
  by_cases hb : fullInterpB (Ident.mk name) (pack fv) = true
  · exact hbiff.mp hb
  · exfalso
    have hbf : fullInterpB (Ident.mk name) (pack fv) = false := by
      cases h : fullInterpB (Ident.mk name) (pack fv) with
      | false => rfl
      | true => exact absurd h hb
    have hcorr := shapeAltsList_spec halt hdefs hfv hint hset hbool
    obtain ⟨combo, hcombo, htrue, hsem⟩ := shapeCombos_exists_true hcorr
    have halt_typed : ShapeAltsTyped tys alts := shapeAltsList_typed hspec.zip halt
    have hct : ShapeListTyped tys combo.vals := shapeCombos_typed halt_typed combo hcombo
    have hft : ShapeListTyped tys fv := shapeZipOk_typed hspec.zip hint hset hbool hfv
    have hcongr := hspec.congr hsem hct hft
    have hcf : fullInterpB (Ident.mk name) (pack combo.vals) = false := by
      rw [hcongr]; exact hbf
    have hmem := shapeTableClause_mem_of_false hcombo hcf
    have hch : (shapeTableClause combo).Holds fullInterp s :=
      hholds _ (by
        show shapeTableClause combo ∈
          (st'.emitList (shapeTableClauses name pack (shapeCombos alts))).cons
        rw [show (st'.emitList (shapeTableClauses name pack (shapeCombos alts))).cons =
          (shapeTableClauses name pack (shapeCombos alts)).reverse ++ st'.cons from rfl]
        exact List.mem_append_left _ (List.mem_reverse.mpr hmem))
    exact shapeTableClause_false htrue hch

theorem shapeTable_newHolds {m : Model} {taken : List String} {st st' : ShapeState}
    {name : String} {args : List Expr} {anns : List Annotation}
    {flat : List BasicExpr} {tys : List ShapeArgType}
    {pack : List Value → List Value} {alts : List (List ShapeAlt)}
    (htab : shapeTableFlat (ShapeLookup.spec m) name args = some (flat, tys, pack))
    (halt : shapeAltsList (ShapeLookup.spec m) taken st flat = some (alts, st'))
    {s s' : Store}
    (hdefs : st'.DefHolds s')
    (hsrc : (ConstraintItem.mk (Ident.mk name) args anns).Holds fullInterp s)
    (hint : ShapeIntDomains m s) (hset : ShapeSetDomains m s)
    (hbool : ShapeBoolDomains m s)
    (hint' : ShapeIntDomains m s') (hset' : ShapeSetDomains m s')
    (hbool' : ShapeBoolDomains m s')
    (hagree : ∀ x ∈ taken, s' (Ident.mk x) = s (Ident.mk x))
    (hnames : ∀ x ∈ constraintNames
      (ConstraintItem.mk (Ident.mk name) args anns), x ∈ taken) :
    st.NewHolds (st'.emitList (shapeTableClauses name pack (shapeCombos alts))) s' := by
  have hspec := shapeTableFlat_spec htab
  refine ShapeState.newHolds_trans (shapeAltsList_newHolds halt hdefs) ?_
  refine ShapeState.newHolds_emitList ?_
  intro c0 hc0
  unfold shapeTableClauses at hc0
  rw [List.mem_filterMap] at hc0
  obtain ⟨combo, hcombo, hc0'⟩ := hc0
  by_cases hb : fullInterpB (Ident.mk name) (pack combo.vals) = true
  · rw [if_pos hb] at hc0'
    simp at hc0'
  · have hbf : fullInterpB (Ident.mk name) (pack combo.vals) = false := by
      cases h : fullInterpB (Ident.mk name) (pack combo.vals) with
      | false => rfl
      | true => exact absurd h hb
    rw [if_neg hb] at hc0'
    have hc0eq : c0 = shapeTableClause combo := (Option.some.inj hc0').symm
    subst hc0eq
    by_cases hch : (shapeTableClause combo).Holds fullInterp s'
    · exact hch
    · exfalso
      obtain ⟨fv', hfv'⟩ := shapeZipOk_total hspec.zip hint' hset' hbool'
      have hcorr' := shapeAltsList_spec halt hdefs hfv' hint' hset' hbool'
      have hbn_alts : ∀ as ∈ alts, ∀ a ∈ as, ShapeAlt.BoolNames s' a :=
        shapeAltsList_boolNames hcorr'
      have hbn := shapeCombos_boolNames hbn_alts combo hcombo
      have htrue : combo.True s' := ShapeCombo.true_of_not_clause hbn hch
      have hsem : Forall2 Value.SemEq combo.vals fv' :=
        shapeCombos_true_sound hcorr' combo hcombo htrue
      have halt_typed : ShapeAltsTyped tys alts := shapeAltsList_typed hspec.zip halt
      have hct : ShapeListTyped tys combo.vals := shapeCombos_typed halt_typed combo hcombo
      have hft : ShapeListTyped tys fv' := shapeZipOk_typed hspec.zip hint' hset' hbool' hfv'
      have hcongr := hspec.congr hsem hct hft
      have hcf' : fullInterpB (Ident.mk name) (pack fv') = false := by
        rw [← hcongr]; exact hbf
      obtain ⟨av, havs, hinterp⟩ := hsrc
      have hargs_agree : args.mapM (Expr.eval s') = args.mapM (Expr.eval s) := by
        apply mapM_congr_set
        intro e he
        apply exprNames_eval_agree
        intro x hx
        exact hagree x (hnames x (by
          simp only [constraintNames, List.mem_flatMap]
          exact ⟨e, he, hx⟩))
      have hargs' : args.mapM (Expr.eval s') = some (pack fv') :=
        hspec.flat_args s' fv' hfv'
      have hpacks : pack fv' = av := by
        have h1 : some (pack fv') = some av := by
          rw [← hargs', hargs_agree, havs]
        exact Option.some.inj h1
      have hbtrue : fullInterpB (Ident.mk name) (pack fv') = true := by
        rw [hpacks]
        exact (fullInterpB_iff (n := name) (args := av) hspec.checkable).mpr hinterp
      rw [hbtrue] at hcf'
      exact absurd hcf' (by simp)

/-! ## Correctness of the extended rewrite -/

theorem fullInterp_array_var_bool_element_nonshifted_rename (args : List Value) :
    fullInterp (Ident.mk "array_var_bool_element_nonshifted") args ↔
      fullInterp (Ident.mk "array_var_bool_element") args := by
  rw [fullInterp_std_of_not_mem' (by decide : "array_var_bool_element_nonshifted" ∉ globalsNames),
    fullInterp_std_of_not_mem' (by decide : "array_var_bool_element" ∉ globalsNames)]
  simp [stdInterp]

theorem fullInterp_array_var_int_element_nonshifted_rename (args : List Value) :
    fullInterp (Ident.mk "array_var_int_element_nonshifted") args ↔
      fullInterp (Ident.mk "array_var_int_element") args := by
  rw [fullInterp_std_of_not_mem' (by decide : "array_var_int_element_nonshifted" ∉ globalsNames),
    fullInterp_std_of_not_mem' (by decide : "array_var_int_element" ∉ globalsNames)]
  simp [stdInterp]

theorem fullInterp_array_bool_element_rename (args : List Value) :
    fullInterp (Ident.mk "array_bool_element") args ↔
      fullInterp (Ident.mk "array_var_bool_element") args := by
  rw [fullInterp_std_of_not_mem' (by decide : "array_bool_element" ∉ globalsNames),
    fullInterp_std_of_not_mem' (by decide : "array_var_bool_element" ∉ globalsNames)]
  simp [stdInterp]

theorem fullInterp_array_set_element_rename (args : List Value) :
    fullInterp (Ident.mk "array_set_element") args ↔
      fullInterp (Ident.mk "array_var_set_element") args := by
  rw [fullInterp_std_of_not_mem' (by decide : "array_set_element" ∉ globalsNames),
    fullInterp_std_of_not_mem' (by decide : "array_var_set_element" ∉ globalsNames)]
  simp [stdInterp]

theorem fullInterp_array_var_set_element_nonshifted_rename (args : List Value) :
    fullInterp (Ident.mk "array_var_set_element_nonshifted") args ↔
      fullInterp (Ident.mk "array_var_set_element") args := by
  rw [fullInterp_std_of_not_mem' (by decide : "array_var_set_element_nonshifted" ∉ globalsNames),
    fullInterp_std_of_not_mem' (by decide : "array_var_set_element" ∉ globalsNames)]
  simp [stdInterp]

theorem holds_rename {s : Store} {n n' : String} {args : List Expr}
    {anns : List Annotation}
    (hiff : ∀ vs, fullInterp (Ident.mk n) vs ↔ fullInterp (Ident.mk n') vs) :
    (ConstraintItem.mk (Ident.mk n) args anns).Holds fullInterp s ↔
      (ConstraintItem.mk (Ident.mk n') args anns).Holds fullInterp s := by
  constructor
  · rintro ⟨vs, hvs, hp⟩
    exact ⟨vs, hvs, (hiff vs).mp hp⟩
  · rintro ⟨vs, hvs, hp⟩
    exact ⟨vs, hvs, (hiff vs).mpr hp⟩

theorem fullInterp_dom_set_in (args : List Value) :
    fullInterp (Ident.mk "dom") args ↔ fullInterp (Ident.mk "set_in") args := by
  rw [fullInterp_std_of_not_mem' (by decide : "dom" ∉ globalsNames),
    fullInterp_std_of_not_mem' (by decide : "set_in" ∉ globalsNames)]
  simp [stdInterp]

theorem renameExt_sound {taken : List String} {m : Model}
    {st : ShapeState} {c : ConstraintItem} {st' : ShapeState}
    {cs' : List ConstraintItem} {s : Store} {newName : String}
    (h : renameExt (ShapeLookup.spec m) taken st c newName = some (st', cs'))
    (hdefs : st'.DefHolds s)
    (hholds : (st'.emitList cs').Holds s)
    (hint : ShapeIntDomains m s) (hset : ShapeSetDomains m s)
    (hiff : ∀ vs, fullInterp c.name vs ↔ fullInterp (Ident.mk newName) vs) :
    c.Holds fullInterp s := by
  obtain ⟨nm, args, anns⟩ := c
  simp only [renameExt] at h
  cases hr : shapeRewriteConstraintL (ShapeLookup.spec m) taken st
      { name := Ident.mk newName, args := args, anns := anns } with
  | none =>
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hc' : (ConstraintItem.mk (Ident.mk newName) args anns).Holds fullInterp s :=
        hholds _ (by simp [ShapeState.emitList])
      exact (holds_rename hiff).mpr hc'
  | some p =>
      obtain ⟨st1, cs1⟩ := p
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hr' : shapeRewriteConstraint taken m st
          (ConstraintItem.mk (Ident.mk newName) args anns) = some (st1, cs1) := by
        rw [← shapeRewriteConstraintL_spec]
        exact hr
      have hc' : (ConstraintItem.mk (Ident.mk newName) args anns).Holds fullInterp s :=
        shapeRewriteConstraint_sound hr' hdefs hholds hint hset
      exact (holds_rename hiff).mpr hc'

theorem renameExt_wf {taken : List String} {m : Model}
    {st : ShapeState} {c : ConstraintItem} {st' : ShapeState}
    {cs' : List ConstraintItem} {newName : String}
    (hwf : st.WF taken m) (hmwf : WellFormed fullSig m)
    (hsup : ∀ x ∈ setTaken m, x ∈ taken)
    (h : renameExt (ShapeLookup.spec m) taken st c newName = some (st', cs')) :
    st'.WF taken m := by
  obtain ⟨nm, args, anns⟩ := c
  simp only [renameExt] at h
  cases hr : shapeRewriteConstraintL (ShapeLookup.spec m) taken st
      { name := Ident.mk newName, args := args, anns := anns } with
  | none =>
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hwf
  | some p =>
      obtain ⟨st1, cs1⟩ := p
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact shapeRewriteConstraint_wf hwf hmwf hsup (by
        rw [← shapeRewriteConstraintL_spec]; exact hr)

theorem renameExt_aux_subset {taken : List String} {m : Model}
    {st : ShapeState} {c : ConstraintItem} {st' : ShapeState}
    {cs' : List ConstraintItem} {newName : String}
    (h : renameExt (ShapeLookup.spec m) taken st c newName = some (st', cs')) :
    ∀ a ∈ st.aux, a ∈ st'.aux := by
  obtain ⟨nm, args, anns⟩ := c
  simp only [renameExt] at h
  cases hr : shapeRewriteConstraintL (ShapeLookup.spec m) taken st
      { name := Ident.mk newName, args := args, anns := anns } with
  | none =>
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact fun a ha => ha
  | some p =>
      obtain ⟨st1, cs1⟩ := p
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact shapeRewriteConstraint_aux_subset (by
        rw [← shapeRewriteConstraintL_spec]; exact hr)

theorem renameExt_cacheLe {taken : List String} {m : Model}
    {st : ShapeState} {c : ConstraintItem} {st' : ShapeState}
    {cs' : List ConstraintItem} {newName : String}
    (h : renameExt (ShapeLookup.spec m) taken st c newName = some (st', cs')) :
    st.CacheLe st' := by
  obtain ⟨nm, args, anns⟩ := c
  simp only [renameExt] at h
  cases hr : shapeRewriteConstraintL (ShapeLookup.spec m) taken st
      { name := Ident.mk newName, args := args, anns := anns } with
  | none =>
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ShapeState.CacheLe.refl st
  | some p =>
      obtain ⟨st1, cs1⟩ := p
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact shapeRewriteConstraint_cacheLe (by
        rw [← shapeRewriteConstraintL_spec]; exact hr)

theorem renameExt_cons_subset {taken : List String} {m : Model}
    {st : ShapeState} {c : ConstraintItem} {st' : ShapeState}
    {cs' : List ConstraintItem} {newName : String}
    (h : renameExt (ShapeLookup.spec m) taken st c newName = some (st', cs')) :
    ∀ c' ∈ st.cons, c' ∈ st'.cons := by
  obtain ⟨nm, args, anns⟩ := c
  simp only [renameExt] at h
  cases hr : shapeRewriteConstraintL (ShapeLookup.spec m) taken st
      { name := Ident.mk newName, args := args, anns := anns } with
  | none =>
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact fun c' hc' => hc'
  | some p =>
      obtain ⟨st1, cs1⟩ := p
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact shapeRewriteConstraint_cons_subset (by
        rw [← shapeRewriteConstraintL_spec]; exact hr)

theorem renameExt_newHolds {taken : List String} {m : Model}
    {st : ShapeState} {c : ConstraintItem} {st' : ShapeState}
    {cs' : List ConstraintItem} {s s' : Store} {newName : String}
    (h : renameExt (ShapeLookup.spec m) taken st c newName = some (st', cs'))
    (hdefs : st'.DefHolds s')
    (hsrc : c.Holds fullInterp s)
    (hiff : ∀ vs, fullInterp c.name vs ↔ fullInterp (Ident.mk newName) vs)
    (hint : ShapeIntDomains m s) (hset : ShapeSetDomains m s)
    (hset' : ShapeSetDomains m s')
    (hagree : ∀ x ∈ constraintNames c, s' (Ident.mk x) = s (Ident.mk x)) :
    st.NewHolds (st'.emitList cs') s' := by
  obtain ⟨nm, args, anns⟩ := c
  simp only [renameExt] at h
  cases hr : shapeRewriteConstraintL (ShapeLookup.spec m) taken st
      { name := Ident.mk newName, args := args, anns := anns } with
  | none =>
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      apply ShapeState.newHolds_emitList_singleton
      have hsrc' : (ConstraintItem.mk (Ident.mk newName) args anns).Holds fullInterp s :=
        (holds_rename hiff).mp hsrc
      exact (holds_of_names_agree (s := s') (t := s) (pred := fullInterp)
        (c := ConstraintItem.mk (Ident.mk newName) args anns)
        (fun x hx => hagree x (by simpa only [constraintNames] using hx))).mpr hsrc'
  | some p =>
      obtain ⟨st1, cs1⟩ := p
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hr' : shapeRewriteConstraint taken m st
          (ConstraintItem.mk (Ident.mk newName) args anns) = some (st1, cs1) := by
        rw [← shapeRewriteConstraintL_spec]; exact hr
      have hsrc' : (ConstraintItem.mk (Ident.mk newName) args anns).Holds fullInterp s :=
        (holds_rename hiff).mp hsrc
      exact shapeRewriteConstraint_newHolds hr' hdefs hsrc' hint hset hset'
        (fun x hx => hagree x (by simpa only [constraintNames] using hx))

theorem shapeRewriteConstraintL_dom_setIn {taken : List String} {m : Model}
    {st : ShapeState} {xarg sarg : BasicExpr} {st' : ShapeState}
    {cs' : List ConstraintItem}
    (h : (match sarg with
          | .ident S =>
              match (ShapeLookup.spec m).setU S.name with
              | none => none
              | some _ =>
                  match xarg with
                  | .ident x =>
                      match (ShapeLookup.spec m).intV x.name with
                      | some vals =>
                          rewriteVarMemberL (ShapeLookup.spec m) taken st
                            x.name S.name vals (shapeBool true)
                      | none => none
                  | .lit (.int _) =>
                      some (st, [shapeConstraint "set_in"
                        [.basic xarg, .basic sarg]])
                  | _ => none
          | _ => none) = some (st', cs')) :
    shapeRewriteConstraintL (ShapeLookup.spec m) taken st
      (shapeConstraint "set_in" [.basic xarg, .basic sarg]) = some (st', cs') := by
  split at h
  case h_1 =>
    rename_i S
    split at h
    case h_1 => simp at h
    case h_2 =>
      rename_i us hus
      split at h
      case h_1 =>
        rename_i kx kn
        split at h
        case h_1 =>
          rename_i vals hvals
          simpa only [shapeRewriteConstraintL, shapeConstraint, hus, hvals] using h
        case h_2 => simp at h
      case h_2 =>
        rename_i kx n
        simpa only [shapeRewriteConstraintL, shapeConstraint, hus] using h
      case h_3 => simp at h
  case h_2 => simp at h

theorem shapeRewriteConstraintExt_sound {taken : List String} {m : Model}
    {st : ShapeState} {c : ConstraintItem} {st' : ShapeState}
    {cs' : List ConstraintItem} {s : Store}
    (h : shapeRewriteConstraintExt (ShapeLookup.spec m) taken st c = some (st', cs'))
    (hdefs : st'.DefHolds s)
    (hholds : (st'.emitList cs').Holds s)
    (hint : ShapeIntDomains m s) (hset : ShapeSetDomains m s)
    (hbool : ShapeBoolDomains m s) :
    c.Holds fullInterp s := by
  rcases c with ⟨nm, args, anns⟩
  unfold shapeRewriteConstraintExt at h
  split at h
  · rename_i flat tys pack htab
    split at h
    · rename_i hcount
      cases halt : shapeAltsList (ShapeLookup.spec m) taken st flat with
      | none => simp [halt] at h
      | some p =>
        obtain ⟨alts, st1⟩ := p
        simp only [halt, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact shapeTable_sound htab halt hdefs hholds hint hset hbool
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hholds _ (by simp [ShapeState.emitList])
  · split at h
    case h_1 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_var_bool_element_nonshifted" := ident_eq_of_name hnm
      subst nm
      exact renameExt_sound h hdefs hholds hint hset
        (fullInterp_array_var_bool_element_nonshifted_rename)
    case h_2 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_var_int_element_nonshifted" := ident_eq_of_name hnm
      subst nm
      exact renameExt_sound h hdefs hholds hint hset
        (fullInterp_array_var_int_element_nonshifted_rename)
    case h_3 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_var_set_element_nonshifted" := ident_eq_of_name hnm
      subst nm
      exact renameExt_sound h hdefs hholds hint hset
        (fullInterp_array_var_set_element_nonshifted_rename)
    case h_4 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_bool_element" := ident_eq_of_name hnm
      subst nm
      exact renameExt_sound h hdefs hholds hint hset
        (fullInterp_array_bool_element_rename)
    case h_5 =>
      rename_i _h0 _h1 _h2 _h3 xarg sarg hnm hargs
      have hnm' : nm = Ident.mk "dom" := ident_eq_of_name hnm
      have hargs' : args = [.basic xarg, .basic sarg] := hargs
      subst nm
      subst args
      split at h
      case h_1 =>
        rename_i S
        split at h
        case h_1 => simp at h
        case h_2 =>
          rename_i us hus
          split at h
          case h_1 =>
            rename_i kx kn
            split at h
            case h_1 =>
              rename_i vals hvals
              have hLset : shapeRewriteConstraintL (ShapeLookup.spec m) taken st
                  (shapeConstraint "set_in"
                    [.basic (.ident kn), .basic (.ident S)]) = some (st', cs') := by
                simpa only [shapeRewriteConstraintL, shapeConstraint, hus, hvals] using h
              have hr' : shapeRewriteConstraint taken m st
                  (shapeConstraint "set_in"
                    [.basic (.ident kn), .basic (.ident S)]) = some (st', cs') := by
                rw [← shapeRewriteConstraintL_spec]
                exact hLset
              have hsetin := shapeRewriteConstraint_sound hr' hdefs hholds hint hset
              obtain ⟨vs, hvs, hp⟩ := hsetin
              exact ⟨vs, hvs, (fullInterp_dom_set_in vs).mpr hp⟩
            case h_2 => simp at h
          case h_2 =>
            rename_i kx n
            have hLset : shapeRewriteConstraintL (ShapeLookup.spec m) taken st
                (shapeConstraint "set_in"
                  [.basic (.lit (.int n)), .basic (.ident S)]) = some (st', cs') := by
              simpa only [shapeRewriteConstraintL, shapeConstraint, hus] using h
            have hr' : shapeRewriteConstraint taken m st
                (shapeConstraint "set_in"
                  [.basic (.lit (.int n)), .basic (.ident S)]) = some (st', cs') := by
              rw [← shapeRewriteConstraintL_spec]
              exact hLset
            have hsetin := shapeRewriteConstraint_sound hr' hdefs hholds hint hset
            obtain ⟨vs, hvs, hp⟩ := hsetin
            exact ⟨vs, hvs, (fullInterp_dom_set_in vs).mpr hp⟩
          case h_3 => simp at h
      case h_2 => simp at h
    case h_6 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_set_element" := ident_eq_of_name hnm
      subst nm
      exact renameExt_sound h hdefs hholds hint hset
        (fullInterp_array_set_element_rename)
    case h_7 => simp at h

theorem shapeRewriteConstraintExt_wf {taken : List String} {m : Model}
    {st : ShapeState} {c : ConstraintItem} {st' : ShapeState}
    {cs' : List ConstraintItem}
    (hwf : st.WF taken m) (hmwf : WellFormed fullSig m)
    (hsup : ∀ x ∈ setTaken m, x ∈ taken)
    (h : shapeRewriteConstraintExt (ShapeLookup.spec m) taken st c = some (st', cs')) :
    st'.WF taken m := by
  rcases c with ⟨nm, args, anns⟩
  unfold shapeRewriteConstraintExt at h
  split at h
  · rename_i flat tys pack htab
    split at h
    · rename_i hcount
      cases halt : shapeAltsList (ShapeLookup.spec m) taken st flat with
      | none => simp [halt] at h
      | some p =>
        obtain ⟨alts, st1⟩ := p
        simp only [halt, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact shapeAltsList_wf hmwf hsup hwf halt
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hwf
  · split at h
    case h_1 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_var_bool_element_nonshifted" := ident_eq_of_name hnm
      subst nm
      exact renameExt_wf hwf hmwf hsup h
    case h_2 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_var_int_element_nonshifted" := ident_eq_of_name hnm
      subst nm
      exact renameExt_wf hwf hmwf hsup h
    case h_3 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_var_set_element_nonshifted" := ident_eq_of_name hnm
      subst nm
      exact renameExt_wf hwf hmwf hsup h
    case h_4 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_bool_element" := ident_eq_of_name hnm
      subst nm
      exact renameExt_wf hwf hmwf hsup h
    case h_5 =>
      rename_i _h0 _h1 _h2 _h3 xarg sarg hnm hargs
      have hnm' : nm = Ident.mk "dom" := ident_eq_of_name hnm
      have hargs' : args = [.basic xarg, .basic sarg] := hargs
      subst nm
      subst args
      have hLset := shapeRewriteConstraintL_dom_setIn (m := m) (taken := taken) (st := st) h
      have hr' : shapeRewriteConstraint taken m st
          (shapeConstraint "set_in" [.basic xarg, .basic sarg]) = some (st', cs') := by
        rw [← shapeRewriteConstraintL_spec]
        exact hLset
      exact shapeRewriteConstraint_wf hwf hmwf hsup hr' 
    case h_6 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_set_element" := ident_eq_of_name hnm
      subst nm
      exact renameExt_wf hwf hmwf hsup h
    case h_7 => simp at h

theorem shapeRewriteConstraintExt_aux_subset {taken : List String} {m : Model}
    {st : ShapeState} {c : ConstraintItem} {st' : ShapeState}
    {cs' : List ConstraintItem}
    (h : shapeRewriteConstraintExt (ShapeLookup.spec m) taken st c = some (st', cs')) :
    ∀ a ∈ st.aux, a ∈ st'.aux := by
  rcases c with ⟨nm, args, anns⟩
  unfold shapeRewriteConstraintExt at h
  split at h
  · rename_i flat tys pack htab
    split at h
    · rename_i hcount
      cases halt : shapeAltsList (ShapeLookup.spec m) taken st flat with
      | none => simp [halt] at h
      | some p =>
        obtain ⟨alts, st1⟩ := p
        simp only [halt, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact fun a ha => shapeAltsList_aux_subset taken halt a ha
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact fun a ha => ha
  · split at h
    case h_1 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_var_bool_element_nonshifted" := ident_eq_of_name hnm
      subst nm
      exact renameExt_aux_subset h
    case h_2 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_var_int_element_nonshifted" := ident_eq_of_name hnm
      subst nm
      exact renameExt_aux_subset h
    case h_3 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_var_set_element_nonshifted" := ident_eq_of_name hnm
      subst nm
      exact renameExt_aux_subset h
    case h_4 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_bool_element" := ident_eq_of_name hnm
      subst nm
      exact renameExt_aux_subset h
    case h_5 =>
      rename_i _h0 _h1 _h2 _h3 xarg sarg hnm hargs
      have hnm' : nm = Ident.mk "dom" := ident_eq_of_name hnm
      have hargs' : args = [.basic xarg, .basic sarg] := hargs
      subst nm
      subst args
      have hLset := shapeRewriteConstraintL_dom_setIn (m := m) (taken := taken) (st := st) h
      have hr' : shapeRewriteConstraint taken m st
          (shapeConstraint "set_in" [.basic xarg, .basic sarg]) = some (st', cs') := by
        rw [← shapeRewriteConstraintL_spec]
        exact hLset
      exact shapeRewriteConstraint_aux_subset hr' 
    case h_6 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_set_element" := ident_eq_of_name hnm
      subst nm
      exact renameExt_aux_subset h
    case h_7 => simp at h

theorem shapeRewriteConstraintExt_cacheLe {taken : List String} {m : Model}
    {st : ShapeState} {c : ConstraintItem} {st' : ShapeState}
    {cs' : List ConstraintItem}
    (h : shapeRewriteConstraintExt (ShapeLookup.spec m) taken st c = some (st', cs')) :
    st.CacheLe st' := by
  rcases c with ⟨nm, args, anns⟩
  unfold shapeRewriteConstraintExt at h
  split at h
  · rename_i flat tys pack htab
    split at h
    · rename_i hcount
      cases halt : shapeAltsList (ShapeLookup.spec m) taken st flat with
      | none => simp [halt] at h
      | some p =>
        obtain ⟨alts, st1⟩ := p
        simp only [halt, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact shapeAltsList_cacheLe taken halt
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ShapeState.CacheLe.refl st
  · split at h
    case h_1 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_var_bool_element_nonshifted" := ident_eq_of_name hnm
      subst nm
      exact renameExt_cacheLe h
    case h_2 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_var_int_element_nonshifted" := ident_eq_of_name hnm
      subst nm
      exact renameExt_cacheLe h
    case h_3 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_var_set_element_nonshifted" := ident_eq_of_name hnm
      subst nm
      exact renameExt_cacheLe h
    case h_4 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_bool_element" := ident_eq_of_name hnm
      subst nm
      exact renameExt_cacheLe h
    case h_5 =>
      rename_i _h0 _h1 _h2 _h3 xarg sarg hnm hargs
      have hnm' : nm = Ident.mk "dom" := ident_eq_of_name hnm
      have hargs' : args = [.basic xarg, .basic sarg] := hargs
      subst nm
      subst args
      have hLset := shapeRewriteConstraintL_dom_setIn (m := m) (taken := taken) (st := st) h
      have hr' : shapeRewriteConstraint taken m st
          (shapeConstraint "set_in" [.basic xarg, .basic sarg]) = some (st', cs') := by
        rw [← shapeRewriteConstraintL_spec]
        exact hLset
      exact shapeRewriteConstraint_cacheLe hr' 
    case h_6 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_set_element" := ident_eq_of_name hnm
      subst nm
      exact renameExt_cacheLe h
    case h_7 => simp at h

theorem shapeRewriteConstraintExt_cons_subset {taken : List String} {m : Model}
    {st : ShapeState} {c : ConstraintItem} {st' : ShapeState}
    {cs' : List ConstraintItem}
    (h : shapeRewriteConstraintExt (ShapeLookup.spec m) taken st c = some (st', cs')) :
    ∀ c' ∈ st.cons, c' ∈ st'.cons := by
  rcases c with ⟨nm, args, anns⟩
  unfold shapeRewriteConstraintExt at h
  split at h
  · rename_i flat tys pack htab
    split at h
    · rename_i hcount
      cases halt : shapeAltsList (ShapeLookup.spec m) taken st flat with
      | none => simp [halt] at h
      | some p =>
        obtain ⟨alts, st1⟩ := p
        simp only [halt, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact fun c' hc' => shapeAltsList_cons_subset taken halt c' hc'
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact fun c' hc' => hc'
  · split at h
    case h_1 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_var_bool_element_nonshifted" := ident_eq_of_name hnm
      subst nm
      exact renameExt_cons_subset h
    case h_2 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_var_int_element_nonshifted" := ident_eq_of_name hnm
      subst nm
      exact renameExt_cons_subset h
    case h_3 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_var_set_element_nonshifted" := ident_eq_of_name hnm
      subst nm
      exact renameExt_cons_subset h
    case h_4 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_bool_element" := ident_eq_of_name hnm
      subst nm
      exact renameExt_cons_subset h
    case h_5 =>
      rename_i _h0 _h1 _h2 _h3 xarg sarg hnm hargs
      have hnm' : nm = Ident.mk "dom" := ident_eq_of_name hnm
      have hargs' : args = [.basic xarg, .basic sarg] := hargs
      subst nm
      subst args
      have hLset := shapeRewriteConstraintL_dom_setIn (m := m) (taken := taken) (st := st) h
      have hr' : shapeRewriteConstraint taken m st
          (shapeConstraint "set_in" [.basic xarg, .basic sarg]) = some (st', cs') := by
        rw [← shapeRewriteConstraintL_spec]
        exact hLset
      exact shapeRewriteConstraint_cons_subset hr' 
    case h_6 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_set_element" := ident_eq_of_name hnm
      subst nm
      exact renameExt_cons_subset h
    case h_7 => simp at h

theorem shapeRewriteConstraintExt_newHolds {taken : List String} {m : Model}
    {st : ShapeState} {c : ConstraintItem} {st' : ShapeState}
    {cs' : List ConstraintItem} {s s' : Store}
    (h : shapeRewriteConstraintExt (ShapeLookup.spec m) taken st c = some (st', cs'))
    (hdefs : st'.DefHolds s')
    (hsrc : c.Holds fullInterp s)
    (hint : ShapeIntDomains m s) (hset : ShapeSetDomains m s)
    (hbool : ShapeBoolDomains m s)
    (hint' : ShapeIntDomains m s') (hset' : ShapeSetDomains m s')
    (hbool' : ShapeBoolDomains m s')
    (hagree : ∀ x ∈ taken, s' (Ident.mk x) = s (Ident.mk x))
    (hnames : ∀ x ∈ constraintNames c, x ∈ taken) :
    st.NewHolds (st'.emitList cs') s' := by
  rcases c with ⟨nm, args, anns⟩
  unfold shapeRewriteConstraintExt at h
  split at h
  · rename_i flat tys pack htab
    split at h
    · rename_i hcount
      cases halt : shapeAltsList (ShapeLookup.spec m) taken st flat with
      | none => simp [halt] at h
      | some p =>
        obtain ⟨alts, st1⟩ := p
        simp only [halt, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact shapeTable_newHolds htab halt hdefs hsrc hint hset hbool hint' hset'
          hbool' hagree hnames
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ShapeState.newHolds_emitList_singleton
        ((holds_of_names_agree (s := s') (t := s) (pred := fullInterp)
          (c := ConstraintItem.mk nm args anns)
          (fun x hx => hagree x (hnames x hx))).mpr hsrc)
  · split at h
    case h_1 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_var_bool_element_nonshifted" := ident_eq_of_name hnm
      subst nm
      exact renameExt_newHolds h hdefs hsrc fullInterp_array_var_bool_element_nonshifted_rename hint hset hset'
        (fun x hx => hagree x (hnames x hx))
    case h_2 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_var_int_element_nonshifted" := ident_eq_of_name hnm
      subst nm
      exact renameExt_newHolds h hdefs hsrc fullInterp_array_var_int_element_nonshifted_rename hint hset hset'
        (fun x hx => hagree x (hnames x hx))
    case h_3 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_var_set_element_nonshifted" := ident_eq_of_name hnm
      subst nm
      exact renameExt_newHolds h hdefs hsrc fullInterp_array_var_set_element_nonshifted_rename hint hset hset'
        (fun x hx => hagree x (hnames x hx))
    case h_4 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_bool_element" := ident_eq_of_name hnm
      subst nm
      exact renameExt_newHolds h hdefs hsrc fullInterp_array_bool_element_rename hint hset hset'
        (fun x hx => hagree x (hnames x hx))
    case h_5 =>
      rename_i _h0 _h1 _h2 _h3 xarg sarg hnm hargs
      have hnm' : nm = Ident.mk "dom" := ident_eq_of_name hnm
      have hargs' : args = [.basic xarg, .basic sarg] := hargs
      subst nm
      subst args
      have hLset := shapeRewriteConstraintL_dom_setIn (m := m) (taken := taken) (st := st) h
      have hr' : shapeRewriteConstraint taken m st
          (shapeConstraint "set_in" [.basic xarg, .basic sarg]) = some (st', cs') := by
        rw [← shapeRewriteConstraintL_spec]
        exact hLset
      have hsrc' : (shapeConstraint "set_in"
          [.basic xarg, .basic sarg]).Holds fullInterp s := by
        obtain ⟨vs, hvs, hp⟩ := hsrc
        exact ⟨vs, hvs, (fullInterp_dom_set_in vs).mp hp⟩
      have hagree' : ∀ x ∈ constraintNames
          (shapeConstraint "set_in" [.basic xarg, .basic sarg]),
          s' (Ident.mk x) = s (Ident.mk x) := by
        intro x hx
        exact hagree x (hnames x (by simpa [constraintNames, shapeConstraint] using hx))
      exact shapeRewriteConstraint_newHolds hr' hdefs hsrc' hint hset hset' hagree' 
    case h_6 =>
      rename_i _h0 _h1 _h2 _h3 hnm
      have hnm' : nm = Ident.mk "array_set_element" := ident_eq_of_name hnm
      subst nm
      exact renameExt_newHolds h hdefs hsrc fullInterp_array_set_element_rename hint hset hset'
        (fun x hx => hagree x (hnames x hx))
    case h_7 => simp at h

/-! ## Traversal invariants and correctness -/

/-- The initial shape state is well-formed. -/
theorem ShapeState.initial_wf (taken : List String) (m : Model) :
    (ShapeState.initial taken).WF taken m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha; simp [ShapeState.initial] at ha
  · rfl
  · exact ⟨[], by simp, by simp, by simp [ShapeState.initial]⟩
  · rfl
  · simp [ShapeState.initial, ShapeAux.depsOk]
  · simp [ShapeState.initial, ShapeAux.KindDeps]
  · intro a ha; simp [ShapeState.initial] at ha
  · intro a ha; simp [ShapeState.initial] at ha
  · intro k n hk; simp [ShapeState.initial] at hk

/-- **The shape traversal preserves well-formedness.** -/
theorem shapeExpandConstraints_wf {taken : List String} {m : Model}
    {cs : List ConstraintItem} {st stF : ShapeState}
    (hwf : st.WF taken m) (hmwf : WellFormed fullSig m)
    (hsup : ∀ x ∈ setTaken m, x ∈ taken)
    (h : shapeExpandConstraints taken m cs st = some stF) :
    stF.WF taken m := by
  induction cs generalizing st with
  | nil =>
      simp only [shapeExpandConstraints, Option.some.injEq] at h
      subst h
      exact hwf
  | cons c cs ih =>
      simp only [shapeExpandConstraints] at h
      cases he : shapeRewriteConstraintExt (ShapeLookup.spec m) taken st c with
      | some p =>
          obtain ⟨st1, cs'⟩ := p
          simp only [he] at h
          exact ih (ShapeState.emitList_wf
            (shapeRewriteConstraintExt_wf hwf hmwf hsup he)) h
      | none =>
          cases hr : shapeRewriteConstraint taken m st c with
          | none => simp [he, hr] at h
          | some p =>
              obtain ⟨st1, cs'⟩ := p
              simp only [he, hr] at h
              exact ih (ShapeState.emitList_wf
                (shapeRewriteConstraint_wf hwf hmwf hsup hr)) h

/-- **The shape traversal keeps every old auxiliary.** -/
theorem shapeExpandConstraints_aux_subset {taken : List String} {m : Model}
    {cs : List ConstraintItem} {st stF : ShapeState}
    (h : shapeExpandConstraints taken m cs st = some stF) :
    ∀ a ∈ st.aux, a ∈ stF.aux := by
  induction cs generalizing st with
  | nil =>
      simp only [shapeExpandConstraints, Option.some.injEq] at h
      subst h
      exact fun a ha => ha
  | cons c cs ih =>
      simp only [shapeExpandConstraints] at h
      cases he : shapeRewriteConstraintExt (ShapeLookup.spec m) taken st c with
      | some p =>
          obtain ⟨st1, cs'⟩ := p
          simp only [he] at h
          intro a ha
          exact ih h a (shapeRewriteConstraintExt_aux_subset he a ha)
      | none =>
          cases hr : shapeRewriteConstraint taken m st c with
          | none => simp [he, hr] at h
          | some p =>
              obtain ⟨st1, cs'⟩ := p
              simp only [he, hr] at h
              intro a ha
              exact ih h a (shapeRewriteConstraint_aux_subset hr a ha)

/-- **The shape traversal preserves cache lookups.** -/
theorem shapeExpandConstraints_cacheLe {taken : List String} {m : Model}
    {cs : List ConstraintItem} {st stF : ShapeState}
    (h : shapeExpandConstraints taken m cs st = some stF) :
    st.CacheLe stF := by
  induction cs generalizing st with
  | nil =>
      simp only [shapeExpandConstraints, Option.some.injEq] at h
      subst h
      exact ShapeState.CacheLe.refl st
  | cons c cs ih =>
      simp only [shapeExpandConstraints] at h
      cases he : shapeRewriteConstraintExt (ShapeLookup.spec m) taken st c with
      | some p =>
          obtain ⟨st1, cs'⟩ := p
          simp only [he] at h
          exact (shapeRewriteConstraintExt_cacheLe he).trans
            ((ShapeState.emitList_cacheLe st1 cs').trans (ih h))
      | none =>
          cases hr : shapeRewriteConstraint taken m st c with
          | none => simp [he, hr] at h
          | some p =>
              obtain ⟨st1, cs'⟩ := p
              simp only [he, hr] at h
              exact (shapeRewriteConstraint_cacheLe hr).trans
                ((ShapeState.emitList_cacheLe st1 cs').trans (ih h))

/-- **The shape traversal keeps every old constraint.** -/
theorem shapeExpandConstraints_cons_subset {taken : List String} {m : Model}
    {cs : List ConstraintItem} {st stF : ShapeState}
    (h : shapeExpandConstraints taken m cs st = some stF) :
    ∀ c ∈ st.cons, c ∈ stF.cons := by
  induction cs generalizing st with
  | nil =>
      simp only [shapeExpandConstraints, Option.some.injEq] at h
      subst h
      exact fun c hc => hc
  | cons c cs ih =>
      simp only [shapeExpandConstraints] at h
      cases he : shapeRewriteConstraintExt (ShapeLookup.spec m) taken st c with
      | some p =>
          obtain ⟨st1, cs'⟩ := p
          simp only [he] at h
          intro c' hc'
          exact ih h c' (ShapeState.emitList_cons_subset c'
            (shapeRewriteConstraintExt_cons_subset he c' hc'))
      | none =>
          cases hr : shapeRewriteConstraint taken m st c with
          | none => simp [he, hr] at h
          | some p =>
              obtain ⟨st1, cs'⟩ := p
              simp only [he, hr] at h
              intro c' hc'
              exact ih h c' (ShapeState.emitList_cons_subset c'
                (shapeRewriteConstraint_cons_subset hr c' hc'))

/-- **Soundness of the traversal**: satisfaction of the final emitted rows
    forces every source constraint. -/
theorem shapeExpandConstraints_sound {taken : List String} {m : Model}
    {cs : List ConstraintItem} {st stF : ShapeState} {s : Store}
    (h : shapeExpandConstraints taken m cs st = some stF)
    (hdefs : stF.DefHolds s) (hholds : stF.Holds s)
    (hint : ShapeIntDomains m s) (hset : ShapeSetDomains m s)
    (hbool : ShapeBoolDomains m s) :
    ∀ c ∈ cs, c.Holds fullInterp s := by
  induction cs generalizing st with
  | nil => intro c hc; simp at hc
  | cons c cs ih =>
      simp only [shapeExpandConstraints] at h
      cases he : shapeRewriteConstraintExt (ShapeLookup.spec m) taken st c with
      | some p =>
          obtain ⟨st1, cs'⟩ := p
          simp only [he] at h
          have haux : ∀ a ∈ st1.aux, a ∈ stF.aux :=
            shapeExpandConstraints_aux_subset (st := st1.emitList cs') h
          have hcons' : ∀ c' ∈ (st1.emitList cs').cons, c' ∈ stF.cons :=
            shapeExpandConstraints_cons_subset (st := st1.emitList cs') h
          have hcache : st1.CacheLe stF :=
            (ShapeState.emitList_cacheLe st1 cs').trans
              (shapeExpandConstraints_cacheLe h)
          have hdefs1 : st1.DefHolds s := ShapeState.DefHolds.mono haux hcache hdefs
          have hholds1 : (st1.emitList cs').Holds s :=
            ShapeState.holds_mono hcons' hholds
          intro c' hc'
          rcases List.mem_cons.mp hc' with rfl | hc'in
          · exact shapeRewriteConstraintExt_sound he hdefs1 hholds1 hint hset hbool
          · exact ih (st := st1.emitList cs') h c' hc'in
      | none =>
          cases hr : shapeRewriteConstraint taken m st c with
          | none => simp [he, hr] at h
          | some p =>
              obtain ⟨st1, cs'⟩ := p
              simp only [he, hr] at h
              have haux : ∀ a ∈ st1.aux, a ∈ stF.aux :=
                shapeExpandConstraints_aux_subset (st := st1.emitList cs') h
              have hcons' : ∀ c' ∈ (st1.emitList cs').cons, c' ∈ stF.cons :=
                shapeExpandConstraints_cons_subset (st := st1.emitList cs') h
              have hcons : ∀ c' ∈ st1.cons, c' ∈ stF.cons := fun c' hc' =>
                hcons' c' (ShapeState.emitList_cons_subset c' hc')
              have hcache : st1.CacheLe stF :=
                (ShapeState.emitList_cacheLe st1 cs').trans
                  (shapeExpandConstraints_cacheLe h)
              have hdefs1 : st1.DefHolds s := ShapeState.DefHolds.mono haux hcache hdefs
              have hholds1 : (st1.emitList cs').Holds s :=
                ShapeState.holds_mono hcons' hholds
              intro c' hc'
              rcases List.mem_cons.mp hc' with rfl | hc'in
              · exact shapeRewriteConstraint_sound hr hdefs1 hholds1 hint hset
              · exact ih (st := st1.emitList cs') h c' hc'in

/-- **Completeness of the traversal**: every source constraint yields a
    `NewHolds` chain from the initial state to the final state. -/
theorem shapeExpandConstraints_newHolds {taken : List String} {m : Model}
    {cs : List ConstraintItem} {st stF : ShapeState} {s s' : Store}
    (h : shapeExpandConstraints taken m cs st = some stF)
    (hdefs : stF.DefHolds s')
    (hsrc : ∀ c ∈ cs, c.Holds fullInterp s)
    (hint : ShapeIntDomains m s) (hset : ShapeSetDomains m s)
    (hbool : ShapeBoolDomains m s)
    (hint' : ShapeIntDomains m s') (hset' : ShapeSetDomains m s')
    (hbool' : ShapeBoolDomains m s')
    (hagree : ∀ x ∈ taken, s' (Ident.mk x) = s (Ident.mk x))
    (hnames : ∀ c ∈ cs, ∀ x ∈ constraintNames c, x ∈ taken) :
    st.NewHolds stF s' := by
  induction cs generalizing st with
  | nil =>
      simp only [shapeExpandConstraints, Option.some.injEq] at h
      subst h
      intro c hc
      exact Or.inl hc
  | cons c cs ih =>
      simp only [shapeExpandConstraints] at h
      cases he : shapeRewriteConstraintExt (ShapeLookup.spec m) taken st c with
      | some p =>
          obtain ⟨st1, cs'⟩ := p
          simp only [he] at h
          have hsub : ∀ a ∈ st1.aux, a ∈ stF.aux :=
            shapeExpandConstraints_aux_subset (st := st1.emitList cs') h
          have hcache : st1.CacheLe stF :=
            (ShapeState.emitList_cacheLe st1 cs').trans
              (shapeExpandConstraints_cacheLe h)
          have hdefs1 : st1.DefHolds s' := ShapeState.DefHolds.mono hsub hcache hdefs
          exact ShapeState.newHolds_trans
            (shapeRewriteConstraintExt_newHolds he hdefs1 (hsrc c (by simp))
              hint hset hbool hint' hset' hbool'
              hagree
              (hnames c (by simp)))
            (ih (st := st1.emitList cs') h
              (fun c' hc' => hsrc c' (List.mem_cons_of_mem _ hc'))
              (fun c' hc' => hnames c' (List.mem_cons_of_mem _ hc')))
      | none =>
          cases hr : shapeRewriteConstraint taken m st c with
          | none => simp [he, hr] at h
          | some p =>
              obtain ⟨st1, cs'⟩ := p
              simp only [he, hr] at h
              have hsub : ∀ a ∈ st1.aux, a ∈ stF.aux :=
                shapeExpandConstraints_aux_subset (st := st1.emitList cs') h
              have hcache : st1.CacheLe stF :=
                (ShapeState.emitList_cacheLe st1 cs').trans
                  (shapeExpandConstraints_cacheLe h)
              have hdefs1 : st1.DefHolds s' := ShapeState.DefHolds.mono hsub hcache hdefs
              exact ShapeState.newHolds_trans
                (shapeRewriteConstraint_newHolds hr hdefs1 (hsrc c (by simp)) hint hset
                  hset' (fun x hx => hagree x (hnames c (by simp) x hx)))
                (ih (st := st1.emitList cs') h
                  (fun c' hc' => hsrc c' (List.mem_cons_of_mem _ hc'))
                  (fun c' hc' => hnames c' (List.mem_cons_of_mem _ hc')))

/-! ## Initializers under the interpreted store -/

/-- An initializer whose names are not auxiliary names has the same
    `initializerHolds` value in the interpreted store. -/
theorem initializerHolds_encodeAux_iff {s : Store} {as : List ShapeAux}
    {d : VarDeclItem}
    (hn : d.name.name ∉ as.map (fun a => a.name))
    (h : ∀ x ∈ varDeclNames d, x ∉ as.map (fun a => a.name)) :
    d.initializerHolds (encodeAuxStore s as) ↔ d.initializerHolds s := by
  cases d with
  | basic ty n anns init =>
      cases init with
      | none => simp [VarDeclItem.initializerHolds]
      | some e =>
          have he : e.eval (encodeAuxStore s as) = e.eval s :=
            basicNames_eval_encodeAux (by
              intro x hx
              exact h x (by simpa [varDeclNames] using hx))
          have hn' : encodeAuxStore s as n = s n :=
            encodeAuxStore_not_mem s as n (by simpa [VarDeclItem.name] using hn)
          simp only [VarDeclItem.initializerHolds]
          rw [he, hn']
  | array ty n anns es =>
      have hall : ∀ b ∈ es,
          BasicExpr.eval (encodeAuxStore s as) b = BasicExpr.eval s b := by
        intro b hb
        exact basicNames_eval_encodeAux (by
          intro x hx
          exact h x (by
            simp only [varDeclNames, List.mem_flatMap]
            exact ⟨b, hb, hx⟩))
      have hmap : es.mapM (BasicExpr.eval (encodeAuxStore s as)) =
          es.mapM (BasicExpr.eval s) := by
        rw [mapM_congr_set hall]
      have hn' : encodeAuxStore s as n = s n :=
        encodeAuxStore_not_mem s as n (by simpa [VarDeclItem.name] using hn)
      simp only [VarDeclItem.initializerHolds]
      rw [hmap, hn']

/-! ## Inversion of the shape pass -/

/-- The invariants of a successful set-shape pass.  The state is the
    accumulator reached by traversing the source constraints from the
    initial state; the result model is that state's declarations and
    emitted rows. -/
def ShapeExpansion.Inv (taken : List String) (m : Model)
    (sh : ShapeExpansion) : Prop :=
  sh.model.parameters = m.parameters ∧
    sh.model.predicates = m.predicates ∧
    sh.model.solve = m.solve ∧
    ∃ state : ShapeState,
      shapeExpandConstraints taken m m.constraints (ShapeState.initial taken) =
        some state ∧
      sh.model.variables = state.decls.reverse ++ m.variables ∧
      sh.model.constraints = state.cons.reverse ∧
      sh.aux = state.aux.reverse

/-- Inversion of a successful shape pass. -/
theorem shapeExpandModelWith_inv {taken : List String} {m : Model}
    {sh : ShapeExpansion} (h : shapeExpandModelWith taken m = some sh) :
    sh.Inv taken m := by
  unfold shapeExpandModelWith at h
  cases hc : shapeExpandConstraints taken m m.constraints
      (ShapeState.initial taken) with
  | none => simp [hc] at h
  | some stF =>
      rw [hc] at h
      simp at h
      subst h
      exact ⟨rfl, rfl, rfl, stF, hc, rfl, rfl, rfl⟩

/-- The shape pass leaves parameters, predicates and the solve item
    untouched. -/
theorem shapeExpandModelWith_fields {taken : List String} {m : Model}
    {sh : ShapeExpansion} (h : shapeExpandModelWith taken m = some sh) :
    sh.model.parameters = m.parameters ∧
      sh.model.predicates = m.predicates ∧
      sh.model.solve = m.solve := by
  obtain ⟨hp, hpr, hs, _⟩ := shapeExpandModelWith_inv h
  exact ⟨hp, hpr, hs⟩

/-- The shape pass leaves parameters, predicates and the solve item
    untouched (unnamed variant). -/
theorem shapeExpandModel_fields {m : Model} {sh : ShapeExpansion}
    (h : shapeExpandModel m = some sh) :
    sh.model.parameters = m.parameters ∧
      sh.model.predicates = m.predicates ∧
      sh.model.solve = m.solve :=
  shapeExpandModelWith_fields h

/-- Every source declaration survives the shape pass. -/
theorem shapeExpandModel_variables_mem {m : Model} {sh : ShapeExpansion}
    (h : shapeExpandModel m = some sh) {d : VarDeclItem}
    (hd : d ∈ m.variables) : d ∈ sh.model.variables := by
  obtain ⟨_, _, _, stF, _, hvars, _, _⟩ := shapeExpandModelWith_inv h
  rw [hvars]
  exact List.mem_append_right _ hd

/-- The completeness store of a shape expansion: read the source store
    through the auxiliaries' functional definitions (allocation order). -/
def ShapeExpansion.encStore (sh : ShapeExpansion) (s : Store) : Store :=
  fun x => encodeAuxStore s sh.aux.reverse x

/-- The expansion store is the final state's interpreted store. -/
theorem ShapeExpansion.encStore_eq_of {sh : ShapeExpansion} {stF : ShapeState}
    {s : Store} (haux : sh.aux = stF.aux.reverse) :
    sh.encStore s = stF.encStore s := by
  funext x
  show encodeAuxStore s sh.aux.reverse x = encodeAuxStore s stF.aux x
  rw [haux, List.reverse_reverse]

/-- A taken source name reads the same in the expansion store. -/
theorem ShapeExpansion.encStore_at_taken {taken : List String} {m : Model}
    {stF : ShapeState} (hstwf : stF.WF taken m) {x : Ident}
    (hx : x.name ∈ taken) (s : Store) :
    stF.encStore s x = s x :=
  ShapeState.encStore_at_taken hstwf hx

/-! ## Model-level correctness of the shape pass -/

/-- **Soundness of the shape pass**: a store satisfying the expanded
    model satisfies the source model at the very same store, because
    every rewritten row forces its source constraint in that store. -/
theorem shapeExpand_sound {taken : List String} {m : Model}
    {sh : ShapeExpansion} {t : Store}
    (hwf : WellFormed fullSig m)
    (hsup : ∀ x ∈ setTaken m, x ∈ taken)
    (h : shapeExpandModelWith taken m = some sh)
    (hs : SatisfiesDyn fullInterp sh.model t) :
    SatisfiesDyn fullInterp m t := by
  obtain ⟨_, _, _, stF, hexp, hvars, hcons, haux⟩ :=
    shapeExpandModelWith_inv h
  obtain ⟨hconsSat, hdomSat, hinitSat⟩ := hs
  have hnd : (m.variables.map (fun d => d.name.name)).Nodup :=
    nodup_name_of_nodup_ident
      (List.nodup_append.mp hwf.valueNamesUnique).2.1
  have hstwf : stF.WF taken m :=
    shapeExpandConstraints_wf (ShapeState.initial_wf taken m) hwf hsup hexp
  have hmemsub : ∀ d ∈ m.variables, d ∈ sh.model.variables := by
    intro d hd
    rw [hvars]
    exact List.mem_append_right _ hd
  have hvdom : ShapeVarDomains m t := by
    intro d hd
    exact hdomSat d (hmemsub d hd)
  have hint : ShapeIntDomains m t := ShapeIntDomains.of_varDomains hnd hvdom
  have hset : ShapeSetDomains m t := ShapeSetDomains.of_varDomains hnd hvdom
  have hbool : ShapeBoolDomains m t := ShapeBoolDomains.of_varDomains hvdom
  have hholds : stF.Holds t := by
    intro c hc
    exact hconsSat c (by
      rw [hcons]
      exact List.mem_reverse.mpr hc)
  have hdefs : stF.DefHolds t := ShapeState.DefHolds.of_holds hstwf hholds
  refine ⟨?_, hvdom, ?_⟩
  · intro c hc
    exact shapeExpandConstraints_sound hexp hdefs hholds hint hset hbool c hc
  · intro d hd
    exact hinitSat d (hmemsub d hd)

/-- **Completeness of the shape pass**: every source store extends to the
    expansion store, in which every auxiliary takes its functional value
    and every rewritten row holds. -/
theorem shapeExpand_complete {taken : List String} {m : Model}
    {sh : ShapeExpansion} {s : Store}
    (hwf : WellFormed fullSig m)
    (hsup : ∀ x ∈ setTaken m, x ∈ taken)
    (h : shapeExpandModelWith taken m = some sh)
    (hsat : SatisfiesDyn fullInterp m s) :
    SatisfiesDyn fullInterp sh.model (sh.encStore s) := by
  obtain ⟨_, _, _, stF, hexp, hvars, hcons, haux⟩ :=
    shapeExpandModelWith_inv h
  have hsat' := hsat
  obtain ⟨hconsSat, hdomSat, hinitSat⟩ := hsat
  have hnd : (m.variables.map (fun d => d.name.name)).Nodup :=
    nodup_name_of_nodup_ident
      (List.nodup_append.mp hwf.valueNamesUnique).2.1
  have hstwf : stF.WF taken m :=
    shapeExpandConstraints_wf (ShapeState.initial_wf taken m) hwf hsup hexp
  have henc : sh.encStore s = stF.encStore s :=
    ShapeExpansion.encStore_eq_of haux
  have hint : ShapeIntDomains m s := ShapeIntDomains.of_varDomains hnd
    (fun d hd => hdomSat d hd)
  have hset : ShapeSetDomains m s := ShapeSetDomains.of_varDomains hnd
    (fun d hd => hdomSat d hd)
  have hset' : ShapeSetDomains m (stF.encStore s) :=
    ShapeSetDomains.encStore hstwf hsup hset
  have hbool : ShapeBoolDomains m s := ShapeBoolDomains.of_varDomains
    (fun d hd => hdomSat d hd)
  have hint' : ShapeIntDomains m (stF.encStore s) :=
    ShapeIntDomains.encStore hstwf hsup hint
  have hbool' : ShapeBoolDomains m (stF.encStore s) :=
    ShapeBoolDomains.encStore hstwf hsup hbool
  have hdefs : stF.DefHolds (stF.encStore s) := by
    refine ⟨fun a ha => ShapeState.aux_definition_holds hnd hsat' hstwf ha, ?_⟩
    intro k n hk
    obtain ⟨a, ha, hname, hkind, hty⟩ := hstwf.cacheOk k n hk
    have hdef := ShapeState.aux_definition_holds hnd hsat' hstwf ha
    cases a with
    | mk an aty ak =>
        simp only at hname hkind hty
        subst hname
        subst hkind
        subst hty
        simpa using hdef
  have hnew : (ShapeState.initial taken).NewHolds stF (stF.encStore s) :=
    shapeExpandConstraints_newHolds hexp hdefs hconsSat hint hset hbool
      hint' hset' hbool'
      (fun x hx => ShapeState.encStore_at_taken hstwf hx)
      (fun c hc x hx => hsup x (wf_constraint_names_taken hwf c hc x hx))
  have hholds0 : (ShapeState.initial taken).Holds (stF.encStore s) := by
    intro c hc
    simp [ShapeState.initial] at hc
  have hfinalHolds : stF.Holds (stF.encStore s) :=
    ShapeState.holds_of_new hholds0 hnew
  rw [henc]
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    rw [hcons] at hc
    exact hfinalHolds c (List.mem_reverse.mp hc)
  · intro d hd
    rw [hvars] at hd
    rcases List.mem_append.mp hd with hdAux | hdSrc
    · rw [hstwf.auxDecls] at hdAux
      obtain ⟨a, ha, had⟩ := List.mem_map.mp (List.mem_reverse.mp hdAux)
      subst had
      have hdef := ShapeState.encStore_aux_defined (s := s) hstwf ha
      have hval : a.value (stF.encStore s) ≠ none :=
        ShapeState.encStore_aux_total hnd hsat' hstwf ha
      cases hv : a.value (stF.encStore s) with
      | none => exact absurd hv hval
      | some v =>
          refine ⟨v, ?_, ?_⟩
          · unfold ShapeAux.defined at hdef
            simpa [VarDeclItem.name] using hdef.trans hv
          · exact ShapeAux.value_contains (hstwf.tyOk a ha) hv
    · cases d with
      | basic ty n anns init =>
          obtain ⟨v, hv, hcont⟩ := hdomSat (.basic ty n anns init) hdSrc
          have hname : n.name ∈ taken :=
            hsup _ (List.mem_append_right _
              (List.mem_map.mpr ⟨.basic ty n anns init, hdSrc, rfl⟩))
          refine ⟨v, ?_, hcont⟩
          rw [ShapeState.encStore_at_taken hstwf (x := n) hname]
          exact hv
      | array ty n anns es =>
          obtain ⟨vs, hv, hlen, hcont⟩ := hdomSat (.array ty n anns es) hdSrc
          have hname : n.name ∈ taken :=
            hsup _ (List.mem_append_right _
              (List.mem_map.mpr ⟨.array ty n anns es, hdSrc, rfl⟩))
          refine ⟨vs, ?_, hlen, hcont⟩
          rw [ShapeState.encStore_at_taken hstwf (x := n) hname]
          exact hv
  · intro d hd
    rw [hvars] at hd
    rcases List.mem_append.mp hd with hdAux | hdSrc
    · rw [hstwf.auxDecls] at hdAux
      obtain ⟨a, ha, had⟩ := List.mem_map.mp (List.mem_reverse.mp hdAux)
      subst had
      trivial
    · exact (initializerHolds_encodeAux_iff
        (s := s) (as := stF.aux)
        (by
          intro hmem
          obtain ⟨a, ha, han⟩ := List.mem_map.mp hmem
          exact hstwf.namesAvoid a ha (han ▸
            hsup d.name.name
              (List.mem_append_right _ (List.mem_map.mpr ⟨d, hdSrc, rfl⟩))))
        (by
          intro x hx hmem
          obtain ⟨a, ha, han⟩ := List.mem_map.mp hmem
          exact hstwf.namesAvoid a ha (han ▸
            hsup x (wf_init_names_taken hwf d hdSrc x hx)))
        (d := d)).mpr (hinitSat d hdSrc)

end LeanFzn.Compiler
