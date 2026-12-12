/-
Purpose: Upstream-stated SAT, UNSAT, incumbent-soundness, and optimality
  theorems for the public gated Core solver routes, derived from the gated
  verdict theorems and `LeanFzn.Specification.UpstreamLink.Model`.
Dependencies: `LeanFzn.Integration.Public.Solve`,
  `LeanFzn.Integration.Public.Optimize`, `LeanFzn.Specification.UpstreamLink.Model`.
DAG: UpstreamLink.Model + Integration.Public.{Solve, Optimize} -> this module -> Integration.
-/
import LeanFzn.Integration.Public.Solve
import LeanFzn.Integration.Public.Optimize
import LeanFzn.Integration.Public.Seed
import LeanFzn.Integration.Public.Lns
import LeanFzn.Specification.UpstreamLink.Model

namespace LeanFzn.Core

open LeanFzn LeanFzn.Semantics LeanFzn.Semantics.Globals
open LeanFzn.Compiler LeanFzn.Engine LeanFzn.Solver.Propagation
open LeanFzn.Solver.Propagation.DomainFiltering LeanFzn.Integration
open LeanFzn.Specification

private theorem compileModelFull_predicates_nil {m : Model}
    {p : CompiledProblem DomConstraint} (hc : compileModelFull m = .ok p) :
    m.predicates = [] := by
  obtain ⟨_, sh, se, mb, p0, hsh, hse, hbm, hcn, _⟩ := compileFull_inv hc
  have hshfields := shapeExpandModel_fields hsh
  have hsefields := setExpandModel_fields hse
  have h1 := compileModel_predicates_nil hcn
  rw [boundsModel_predicates hbm] at h1
  rw [hsefields.2.1] at h1
  rw [hshfields.2.1] at h1
  simpa [normalizeFull, restrictSetInModelFast_eq, restrictSetInModel, foldLiteralsModel,
    foldSetCardModel, foldGroundModel, foldReifModel, fragmentModel, expandInitModel,
    substParamsModel, normalizeModel, fixedModel] using h1

private theorem compileModelOpt_sigEnv {m : Model}
    {p : CompiledProblem DomConstraint} {spec : ObjectiveSpec}
    (hc : compileModelOpt m = .ok (p, spec)) :
    m.sigEnv fullSig = fullSig := by
  unfold compileModelOpt at hc
  cases ho : objectiveOf m.solve with
  | none => simp [ho] at hc
  | some pair =>
      simp only [ho] at hc
      split at hc
      · cases hcf : compileModelExternal (satisfyPart m) with
        | error e => simp [hcf] at hc
        | ok p0 =>
            have hsig := compileModelExternal_sigEnv hcf
            have hs : (satisfyPart m).sigEnv fullSig = m.sigEnv fullSig := rfl
            rwa [hs] at hsig
      · cases hc

private theorem gatedOptimizeCore_sigEnv {o : SearchConfig} {fuel : Nat}
    {g : GatedModel} {p : CompiledProblem DomConstraint} {run : OptRun}
    (h : gatedOptimizeCore g o fuel = .ok (p, run)) :
    g.model.sigEnv fullSig = fullSig := by
  have hopt : optimizeCertified (coreSolver o fuel) g.model = .ok (p, run) := h
  unfold optimizeCertified at hopt
  cases hc : compileModelOpt g.model with
  | error e => simp [hc] at hopt
  | ok ps => exact compileModelOpt_sigEnv hc

private theorem gatedSolveModel_sat_facts {g : GatedModel} {o : SearchConfig}
    {fuel : Nat} {store : Store} (h : gatedSolveModel g o fuel = .sat store) :
    g.model.sigEnv fullSig = fullSig ∧
      LeanFzn.Semantics.ParamHonest g.model store := by
  have hraw : solveModel g.model o fuel = .sat store := h
  unfold solveModel solveModelWithStats at hraw
  cases hc : compileModelExternal g.model with
  | error e => simp [hc] at hraw
  | ok p =>
      simp only [hc] at hraw
      split at hraw
      · cases hs : coreSolveFullPre p o none fuel with
        | mk r st =>
            cases r with
            | sat a =>
                simp [hs] at hraw
                cases hraw
                have hwf := (@LeanFzn.Checker.wellFormedFastB_iff g.model).mp g.wfFast
                obtain ⟨hm, ha⟩ := coreSolveFullPre_sat hs
                exact ⟨compileModelExternal_sigEnv hc,
                  (compileModelExternal_exact hc hwf hm ha).2⟩
            | unsat => simp [hs] at hraw
            | gaveUp => simp [hs] at hraw
      · cases hraw

private theorem gatedSolveModel_unsat_sigEnv {g : GatedModel}
    {o : SearchConfig} {fuel : Nat} (h : gatedSolveModel g o fuel = .unsat) :
    g.model.sigEnv fullSig = fullSig := by
  have hraw : solveModel g.model o fuel = .unsat := h
  unfold solveModel solveModelWithStats at hraw
  cases hc : compileModelExternal g.model with
  | error e => simp [hc] at hraw
  | ok p => exact compileModelExternal_sigEnv hc

/-- Upstream-stated SAT witness soundness for the gated satisfaction route on the
    `upstreamNames` fragment. -/
theorem gatedSolveModel_sat_upstream {g : GatedModel} {o : SearchConfig} {fuel : Nat}
    {store : Store} (h : gatedSolveModel g o fuel = .sat store)
    (hfrag : ∀ c ∈ g.model.constraints, c.name.name ∈ Upstream.upstreamNames) :
    Upstream.UpstreamSatisfies g.model (UpstreamLink.toUpstreamStore store) ∧
      Upstream.UpstreamParamHonest g.model (UpstreamLink.toUpstreamStore store) := by
  obtain ⟨_, hwf, hsat, _⟩ := gatedSolveModel_sat_correct h
  obtain ⟨hsig, hpar⟩ := gatedSolveModel_sat_facts h
  have huf := UpstreamLink.upstreamFragment_of_sigEnv hsig hfrag
  exact (UpstreamLink.satisfies_paramHonest_iff_upstream hwf huf store).mp ⟨hsat, hpar⟩

/-- Upstream-stated UNSAT soundness for the gated satisfaction route on the
    `upstreamNames` fragment. -/
theorem gatedSolveModel_unsat_upstream {g : GatedModel} {o : SearchConfig} {fuel : Nat}
    (h : gatedSolveModel g o fuel = .unsat)
    (hfrag : ∀ c ∈ g.model.constraints, c.name.name ∈ Upstream.upstreamNames) :
    ¬ ∃ ustore, Upstream.UpstreamSatisfies g.model ustore ∧
      Upstream.UpstreamParamHonest g.model ustore := by
  obtain ⟨_, hwf, hunsat⟩ := gatedSolveModel_unsat_correct h
  have hsig := gatedSolveModel_unsat_sigEnv h
  have huf := UpstreamLink.upstreamFragment_of_sigEnv hsig hfrag
  intro hex
  exact hunsat ((UpstreamLink.exists_satisfies_iff_upstream hwf huf).mpr hex)

/-- Upstream-stated incumbent soundness for the gated Core optimization route on
    the `upstreamNames` fragment. -/
theorem gatedOptimizeCore_solution_upstream {o : SearchConfig} {fuel : Nat}
    {g : GatedModel} {p : CompiledProblem DomConstraint} {run : OptRun}
    (h : gatedOptimizeCore g o fuel = .ok (p, run))
    (hfrag : ∀ c ∈ g.model.constraints, c.name.name ∈ Upstream.upstreamNames)
    {s : List Value × Int} (hs : s ∈ run.sols) :
    Upstream.UpstreamSatisfies g.model (UpstreamLink.toUpstreamStore (p.toStore s.1)) ∧
      Upstream.UpstreamParamHonest g.model (UpstreamLink.toUpstreamStore (p.toStore s.1)) ∧
      Upstream.UpstreamObjective (UpstreamLink.toUpstreamStore (p.toStore s.1))
        g.model.solve = some s.2 := by
  have hwf := (@LeanFzn.Checker.wellFormedFastB_iff g.model).mp g.wfFast
  obtain ⟨hsat, hpar, hobj⟩ := gatedOptimizeCore_solution_sound h hs
  have hsig := gatedOptimizeCore_sigEnv h
  have huf := UpstreamLink.upstreamFragment_of_sigEnv hsig hfrag
  have hpair :=
    (UpstreamLink.satisfies_paramHonest_iff_upstream hwf huf (p.toStore s.1)).mp ⟨hsat, hpar⟩
  refine ⟨hpair.1, hpair.2, ?_⟩
  simpa [UpstreamLink.upstreamObjective_toUpstreamStore] using hobj

/-- Upstream-stated optimality of the last incumbent on a completed gated Core
    optimization run in the `upstreamNames` fragment. -/
theorem gatedOptimizeCore_optimal_upstream {o : SearchConfig} {fuel : Nat}
    {g : GatedModel} {p : CompiledProblem DomConstraint} {run : OptRun}
    (h : gatedOptimizeCore g o fuel = .ok (p, run))
    (hfrag : ∀ c ∈ g.model.constraints, c.name.name ∈ Upstream.upstreamNames)
    (hcomp : run.complete = true) {s : List Value × Int}
    (hlast : run.sols.getLast? = some s) :
    Upstream.UpstreamIsSolution g.model (UpstreamLink.toUpstreamStore (p.toStore s.1)) := by
  have hwf := (@LeanFzn.Checker.wellFormedFastB_iff g.model).mp g.wfFast
  have hsol := gatedOptimizeCore_optimal h hcomp hlast
  have hsig := gatedOptimizeCore_sigEnv h
  have huf := UpstreamLink.upstreamFragment_of_sigEnv hsig hfrag
  exact (UpstreamLink.isSolution_iff_upstreamIsSolution hwf huf (p.toStore s.1)).mp hsol

/-- Upstream-stated UNSAT soundness on an empty completed gated Core optimization
    run in the `upstreamNames` fragment. -/
theorem gatedOptimizeCore_unsat_upstream {o : SearchConfig} {fuel : Nat}
    {g : GatedModel} {p : CompiledProblem DomConstraint} {run : OptRun}
    (h : gatedOptimizeCore g o fuel = .ok (p, run))
    (hfrag : ∀ c ∈ g.model.constraints, c.name.name ∈ Upstream.upstreamNames)
    (hcomp : run.complete = true) (hnil : run.sols = []) :
    ¬ ∃ ustore, Upstream.UpstreamSatisfies g.model ustore ∧
      Upstream.UpstreamParamHonest g.model ustore := by
  obtain ⟨_, hwf, hunsat⟩ := gatedOptimizeCore_unsat h hcomp hnil
  have hsig := gatedOptimizeCore_sigEnv h
  have huf := UpstreamLink.upstreamFragment_of_sigEnv hsig hfrag
  intro hex
  exact hunsat ((UpstreamLink.exists_satisfies_iff_upstream hwf huf).mpr hex)

private theorem gatedOptimizeCoreSeed_sigEnv {o : SearchConfig}
    {g : GatedModel} {p : CompiledProblem DomConstraint} {run : OptRun}
    {seeds : List Nat} (h : gatedOptimizeCoreSeed o g = .ok ⟨p, run, seeds⟩) :
    g.model.sigEnv fullSig = fullSig := by
  have hraw : optimizeCoreSeed o g.model = .ok ⟨p, run, seeds⟩ := h
  unfold optimizeCoreSeed at hraw
  cases hc : compileModelOpt g.model with
  | error e => simp [hc] at hraw
  | ok ps => exact compileModelOpt_sigEnv hc

private theorem gatedOptimizeCoreLns_sigEnv {o : SearchConfig}
    {g : GatedModel} {p : CompiledProblem DomConstraint} {run : OptRun}
    (h : gatedOptimizeCoreLns o g = .ok (p, run)) :
    g.model.sigEnv fullSig = fullSig := by
  have hraw : optimizeCoreLns o g.model = .ok (p, run) := h
  unfold optimizeCoreLns at hraw
  cases hc : compileModelOpt g.model with
  | error e => simp [hc] at hraw
  | ok ps => exact compileModelOpt_sigEnv hc

/-- Upstream-stated incumbent soundness for the gated seeded Core optimization
    route on the `upstreamNames` fragment. -/
theorem gatedOptimizeCoreSeed_solution_upstream {o : SearchConfig}
    {g : GatedModel} {p : CompiledProblem DomConstraint} {run : OptRun}
    {seeds : List Nat} (h : gatedOptimizeCoreSeed o g = .ok ⟨p, run, seeds⟩)
    (hfrag : ∀ c ∈ g.model.constraints, c.name.name ∈ Upstream.upstreamNames)
    {s : List Value × Int} (hs : s ∈ run.sols) :
    Upstream.UpstreamSatisfies g.model (UpstreamLink.toUpstreamStore (p.toStore s.1)) ∧
      Upstream.UpstreamParamHonest g.model (UpstreamLink.toUpstreamStore (p.toStore s.1)) ∧
      Upstream.UpstreamObjective (UpstreamLink.toUpstreamStore (p.toStore s.1))
        g.model.solve = some s.2 := by
  have hwf := (@LeanFzn.Checker.wellFormedFastB_iff g.model).mp g.wfFast
  obtain ⟨hsat, hpar, hobj⟩ := gatedOptimizeCoreSeed_solution_sound h hs
  have hsig := gatedOptimizeCoreSeed_sigEnv h
  have huf := UpstreamLink.upstreamFragment_of_sigEnv hsig hfrag
  have hpair :=
    (UpstreamLink.satisfies_paramHonest_iff_upstream hwf huf (p.toStore s.1)).mp ⟨hsat, hpar⟩
  refine ⟨hpair.1, hpair.2, ?_⟩
  simpa [UpstreamLink.upstreamObjective_toUpstreamStore] using hobj

/-- Upstream-stated optimality of the last incumbent on a completed gated
    seeded Core optimization run in the `upstreamNames` fragment. -/
theorem gatedOptimizeCoreSeed_optimal_upstream {o : SearchConfig}
    {g : GatedModel} {p : CompiledProblem DomConstraint} {run : OptRun}
    {seeds : List Nat} (h : gatedOptimizeCoreSeed o g = .ok ⟨p, run, seeds⟩)
    (hfrag : ∀ c ∈ g.model.constraints, c.name.name ∈ Upstream.upstreamNames)
    (hcomp : run.complete = true) {s : List Value × Int}
    (hlast : run.sols.getLast? = some s) :
    Upstream.UpstreamIsSolution g.model (UpstreamLink.toUpstreamStore (p.toStore s.1)) := by
  have hwf := (@LeanFzn.Checker.wellFormedFastB_iff g.model).mp g.wfFast
  have hsol := gatedOptimizeCoreSeed_optimal h hcomp hlast
  have hsig := gatedOptimizeCoreSeed_sigEnv h
  have huf := UpstreamLink.upstreamFragment_of_sigEnv hsig hfrag
  exact (UpstreamLink.isSolution_iff_upstreamIsSolution hwf huf (p.toStore s.1)).mp hsol

/-- Upstream-stated UNSAT soundness on an empty completed gated seeded Core
    optimization run in the `upstreamNames` fragment. -/
theorem gatedOptimizeCoreSeed_unsat_upstream {o : SearchConfig}
    {g : GatedModel} {p : CompiledProblem DomConstraint} {run : OptRun}
    {seeds : List Nat} (h : gatedOptimizeCoreSeed o g = .ok ⟨p, run, seeds⟩)
    (hfrag : ∀ c ∈ g.model.constraints, c.name.name ∈ Upstream.upstreamNames)
    (hcomp : run.complete = true) (hnil : run.sols = []) :
    ¬ ∃ ustore, Upstream.UpstreamSatisfies g.model ustore ∧
      Upstream.UpstreamParamHonest g.model ustore := by
  obtain ⟨_, hwf, hunsat⟩ := gatedOptimizeCoreSeed_unsat h hcomp hnil
  have hsig := gatedOptimizeCoreSeed_sigEnv h
  have huf := UpstreamLink.upstreamFragment_of_sigEnv hsig hfrag
  intro hex
  exact hunsat ((UpstreamLink.exists_satisfies_iff_upstream hwf huf).mpr hex)

/-- Upstream-stated incumbent soundness for the gated LNS Core optimization
    route on the `upstreamNames` fragment. -/
theorem gatedOptimizeCoreLns_solution_upstream {o : SearchConfig}
    {g : GatedModel} {p : CompiledProblem DomConstraint} {run : OptRun}
    (h : gatedOptimizeCoreLns o g = .ok (p, run))
    (hfrag : ∀ c ∈ g.model.constraints, c.name.name ∈ Upstream.upstreamNames)
    {s : List Value × Int} (hs : s ∈ run.sols) :
    Upstream.UpstreamSatisfies g.model (UpstreamLink.toUpstreamStore (p.toStore s.1)) ∧
      Upstream.UpstreamParamHonest g.model (UpstreamLink.toUpstreamStore (p.toStore s.1)) ∧
      Upstream.UpstreamObjective (UpstreamLink.toUpstreamStore (p.toStore s.1))
        g.model.solve = some s.2 := by
  have hwf := (@LeanFzn.Checker.wellFormedFastB_iff g.model).mp g.wfFast
  obtain ⟨hsat, hpar, hobj⟩ := gatedOptimizeCoreLns_solution_sound h hs
  have hsig := gatedOptimizeCoreLns_sigEnv h
  have huf := UpstreamLink.upstreamFragment_of_sigEnv hsig hfrag
  have hpair :=
    (UpstreamLink.satisfies_paramHonest_iff_upstream hwf huf (p.toStore s.1)).mp ⟨hsat, hpar⟩
  refine ⟨hpair.1, hpair.2, ?_⟩
  simpa [UpstreamLink.upstreamObjective_toUpstreamStore] using hobj

/-- Upstream-stated optimality of the last incumbent on a completed gated LNS
    Core optimization run in the `upstreamNames` fragment. -/
theorem gatedOptimizeCoreLns_optimal_upstream {o : SearchConfig}
    {g : GatedModel} {p : CompiledProblem DomConstraint} {run : OptRun}
    (h : gatedOptimizeCoreLns o g = .ok (p, run))
    (hfrag : ∀ c ∈ g.model.constraints, c.name.name ∈ Upstream.upstreamNames)
    (hcomp : run.complete = true) {s : List Value × Int}
    (hlast : run.sols.getLast? = some s) :
    Upstream.UpstreamIsSolution g.model (UpstreamLink.toUpstreamStore (p.toStore s.1)) := by
  have hwf := (@LeanFzn.Checker.wellFormedFastB_iff g.model).mp g.wfFast
  have hsol := gatedOptimizeCoreLns_optimal h hcomp hlast
  have hsig := gatedOptimizeCoreLns_sigEnv h
  have huf := UpstreamLink.upstreamFragment_of_sigEnv hsig hfrag
  exact (UpstreamLink.isSolution_iff_upstreamIsSolution hwf huf (p.toStore s.1)).mp hsol

/-- Upstream-stated UNSAT soundness on an empty completed gated LNS Core
    optimization run in the `upstreamNames` fragment. -/
theorem gatedOptimizeCoreLns_unsat_upstream {o : SearchConfig}
    {g : GatedModel} {p : CompiledProblem DomConstraint} {run : OptRun}
    (h : gatedOptimizeCoreLns o g = .ok (p, run))
    (hfrag : ∀ c ∈ g.model.constraints, c.name.name ∈ Upstream.upstreamNames)
    (hcomp : run.complete = true) (hnil : run.sols = []) :
    ¬ ∃ ustore, Upstream.UpstreamSatisfies g.model ustore ∧
      Upstream.UpstreamParamHonest g.model ustore := by
  obtain ⟨_, hwf, hunsat⟩ := gatedOptimizeCoreLns_unsat h hcomp hnil
  have hsig := gatedOptimizeCoreLns_sigEnv h
  have huf := UpstreamLink.upstreamFragment_of_sigEnv hsig hfrag
  intro hex
  exact hunsat ((UpstreamLink.exists_satisfies_iff_upstream hwf huf).mpr hex)

end LeanFzn.Core
