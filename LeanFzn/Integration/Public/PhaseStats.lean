/-
Purpose: Dev-only `--phase-stats` wall-clock and VmRSS/VmHWM diagnostics
  (PLAN.md task E1).  Each phase line goes to stderr and reports the
  cumulative wall time since the CLI started, the current resident set and
  the peak resident set from `/proc/self/status`.
Dependencies: the public solve/optimize entries and the compiler pipeline
  stages (Normalize/SetShape/SetExpand/Bounds/Compile/Objective).
DAG: compiler + engine -> this observation-only wrapper -> Driver/Cli.
The satisfaction entry carries erased proofs connecting its timed stages to
the pure certified solver. Its existing array-rejection diagnostic differs
from the pure route; all other satisfaction results and counters agree.
Optimization correspondence remains a separate proof obligation.
-/
import LeanFzn.Integration.Public.Solve
import LeanFzn.Integration.Public.Optimize
import LeanFzn.Compiler.Objective

namespace LeanFzn.Core
open LeanFzn LeanFzn.Engine LeanFzn.Semantics LeanFzn.Compiler
open LeanFzn.Solver.Core LeanFzn.Solver.Propagation
open LeanFzn.Solver.Propagation.DomainFiltering LeanFzn.Integration
open LeanFzn.Semantics.Globals

/-- Clock origin for one `--phase-stats` run. -/
structure PhaseCtx where
  startMs : Nat

/-- Start the diagnostic clock.  Called immediately before the model source
    is read, so the `parse` line includes the file read and the parser. -/
def PhaseCtx.new : IO PhaseCtx := do
  return { startMs := ← IO.monoMsNow }

/-- Extract the first integer from a `/proc/self/status` line with the given
    prefix (`VmRSS:` / `VmHWM:`); 0 when the field is absent. -/
private def statusField (line : String) (key : String) : Option Nat :=
  if line.startsWith key then
    String.toNat? (String.ofList (line.toList.filter Char.isDigit))
  else
    none

/-- Current `VmRSS` and `VmHWM` in kB.  A read failure reports zeroes rather
    than disturbing the run. -/
private def readMemKB : IO (Nat × Nat) := do
  try
    let status ← IO.FS.readFile "/proc/self/status"
    let fields := status.splitOn "\n"
    let rss := (fields.findSome? (fun l => statusField l "VmRSS:")).getD 0
    let hwm := (fields.findSome? (fun l => statusField l "VmHWM:")).getD 0
    return (rss, hwm)
  catch _ =>
    return (0, 0)

/-- Emit one phase line: this phase's wall time, the cumulative wall time
    since the CLI started, and the current/peak RSS. -/
def PhaseCtx.report (ps : PhaseCtx) (name : String) (t0 : Nat) : IO Unit := do
  let t1 ← IO.monoMsNow
  let (rss, hwm) ← readMemKB
  IO.eprintln s!"leanfzn: phase {name} ms={t1 - t0} wall_ms={t1 - ps.startMs} rss_kb={rss} hwm_kb={hwm}"

/-- The pure value calculated by the phased compiler, including its
    historically distinct array diagnostic. -/
def compileModelFullPhaseValue (m : Model) : Except String (CompiledProblem DomConstraint) :=
  if !arraysOkB m then .error "unsupported array declaration or array argument"
  else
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

/-- Timed calculation with an erased proof of the returned value. -/
private def timedValChecked {α : Type} (ps : PhaseCtx) (name : String) (act : Unit → α) :
    IO {v : α // v = act ()} := do
  let t0 ← IO.monoMsNow
  let ⟨v, hv⟩ ← (pure ⟨act (), rfl⟩ : IO {v // v = act ()})
  ps.report name t0
  return ⟨v, hv⟩

/-- The timed compiler returns the value of its explicit pure model. -/
def compileModelFullPhasedChecked (ps : PhaseCtx) (m : Model) :
    IO {v // v = compileModelFullPhaseValue m} := do
  if ha : !arraysOkB m then
    return ⟨.error "unsupported array declaration or array argument", by
      simp [compileModelFullPhaseValue, ha]⟩
  else
    let ⟨m1, hm1⟩ ← timedValChecked ps "normalize" (fun _ => normalizeFull m)
    let ⟨sh?, hsh⟩ ← timedValChecked ps "set-shape" (fun _ => shapeExpandModel m1)
    match hs : sh? with
    | none => return ⟨.error "unsupported set shape", by
        simp [compileModelFullPhaseValue, ha, ← hm1, ← hsh, hs]⟩
    | some sh =>
      let ⟨se?, hse⟩ ← timedValChecked ps "set-expand" (fun _ => setExpandModel sh.model)
      match he : se? with
      | none => return ⟨.error "unsupported set variable shape", by
          simp [compileModelFullPhaseValue, ha, ← hm1, ← hsh, hs, ← hse, he]⟩
      | some se =>
        let ⟨mb?, hmb⟩ ← timedValChecked ps "bounds" (fun _ => boundsModel se.model)
        match hb : mb? with
        | none => return ⟨.error "unbounded integer variable without certified bounds", by
            simp [compileModelFullPhaseValue, ha, ← hm1, ← hsh, hs, ← hse, he, ← hmb, hb]⟩
        | some mb =>
          let ⟨p?, hp⟩ ← timedValChecked ps "compile" (fun _ => compileModel mb)
          match hc : p? with
          | .error e => return ⟨.error e, by
              simp [compileModelFullPhaseValue, ha, ← hm1, ← hsh, hs, ← hse, he, ← hmb, hb, ← hp, hc]⟩
          | .ok p => return ⟨.ok (relabel m se p), by
              simp [compileModelFullPhaseValue, ha, ← hm1, ← hsh, hs, ← hse, he, ← hmb, hb, ← hp, hc]⟩

/-- Compile while retaining the existing timed phase lines. -/
def compileModelFullPhased (ps : PhaseCtx) (m : Model) :
    IO (Except String (CompiledProblem DomConstraint)) := do
  return (← compileModelFullPhasedChecked ps m).val

/-- `compileModelOpt` with the same compile-phase lines; the objective
    index lookup is part of `compile`. -/
def compileModelOptPhased (ps : PhaseCtx) (m : Model) :
    IO (Except String (CompiledProblem DomConstraint × ObjectiveSpec)) := do
  match objectiveOf m.solve with
  | none => return .error "not an optimization model with a variable objective"
  | some (dir, x) =>
      if objVarOkB m x then
        match ← compileModelFullPhased ps (satisfyPart m) with
        | .error e => return .error e
        | .ok p =>
            match nameIndex p.names x.name with
            | none => return .error "objective variable has no search slot"
            | some i => return .ok ({ p with source := m }, ⟨i, dir, x⟩)
      else return .error "objective is not a declared var int"

/-- A cheap upper bound on `(Dom.enum d).length`: the small bitset holds at
    most 64 values, a hole interval at most its span, and the general case
    is exactly its value list.  `Dom.enum` is never materialised just to
    size the round budget below. -/
private def domCardBound (d : Dom) : Nat :=
  match d.rep with
  | .small _ _ _ => 64
  | .holes lo hi _ => if hi < lo then 0 else (hi - lo + 1).toNat
  | .general vs => vs.length

/-- The measured search returns the certified preprocessed search result;
    equality witnesses are erased and never allocated in the search loop. -/
def coreSolveFullWithPhasedChecked (ps : PhaseCtx) (tag : String)
    (p : CompiledProblem DomConstraint) (o : SearchConfig)
    (prev : Option (List Value)) (fuel : Nat) :
    IO {v // v = coreSolveFullPre p o prev fuel} := do
  let q := presolveProblem o p
  let T : LitTable := {}
  let t0 ← IO.monoMsNow
  match hinit : initState q T with
  | none =>
      ps.report s!"{tag}initState" t0
      return ⟨(.gaveUp, { gaveUp := 1, gaveUpCause := "entry guard or domain conversion failed" }), by
        change initState (presolveProblem o p) {} = none at hinit
        unfold coreSolveFullPre coreSolveFullWith initStateBundled
        split <;> simp_all [coreSolveFullWithBundled]⟩
  | some st0 =>
      let stSeed := seedPhases st0 prev
      let prio := annotPrioArray q
      let orders := configOrders q o
      ps.report s!"{tag}initState" t0
      let t1 ← IO.monoMsNow
      ps.report s!"{tag}search-start" t1
      let res := coreSolveFrom q T o stSeed
        ((seedPhases_rootInv (initState_rootInv hinit LitTable.inv_empty) prev).init_congr
          (seedPhases_doms st0 prev))
        ((initState_propsSound hinit).congr (seedPhases_props st0 prev))
        prio orders fuel
      let ⟨r, hr⟩ ← (pure ⟨res, rfl⟩ : IO {v // v = res})
      ps.report s!"{tag}search-end" t1
      return ⟨r, by
        rw [hr]
        change initState (presolveProblem o p) {} = some st0 at hinit
        unfold coreSolveFullPre coreSolveFullWith initStateBundled
        split
        · simp_all
        · rename_i st hst
          have heq : st0 = st := Option.some.inj (hinit.symm.trans hst)
          subst st
          rfl⟩

/-- Search while retaining the existing timed phase lines. -/
def coreSolveFullWithPhased (ps : PhaseCtx) (tag : String)
    (p : CompiledProblem DomConstraint) (o : SearchConfig)
    (prev : Option (List Value)) (fuel : Nat) : IO (CoreResult × EngineStats) := do
  return (← coreSolveFullWithPhasedChecked ps tag p o prev fuel).val

/-- The deterministic result of the phased satisfaction route. -/
def solveCompiledPhaseValue (compiled : Except String (CompiledProblem DomConstraint))
    (o : SearchConfig) (fuel : Nat) : Result × EngineStats :=
  match compiled with
  | .error e => (.unsupported e, {})
  | .ok p =>
      if gateOkFast (propagationProblem p) then
        let (r, st) := coreSolveFullPre p o none fuel
        match r with
        | .sat a => (.sat (p.toStore a), st)
        | .unsat => (.unsat, st)
        | .gaveUp => (.unknown (giveUpReason st), st)
      else (.unsupported "Core requires nonempty finite integer/Boolean domains", {})

/-- The only difference from the certified pure route is the phased
    array-rejection diagnostic; both routes retain their existing messages. -/
theorem solveModelPhaseValue_eq (g : GatedModel) (o : SearchConfig) (fuel : Nat) :
    solveCompiledPhaseValue (compileModelFullPhaseValue g.model) o fuel =
      if arraysOkB g.model then gatedSolveModelWithStats g o fuel
      else (.unsupported "unsupported array declaration or array argument", {}) := by
  have ha := (LeanFzn.Semantics.Admission.admittedB_iff g.model).mpr g.admitted
  unfold solveCompiledPhaseValue gatedSolveModelWithStats solveModelWithStats
  cases h : arraysOkB g.model <;>
    simp [compileModelFullPhaseValue, compileModelFull, ha, h]
  cases hs : shapeExpandModel (normalizeFull g.model) with
  | none => simp
  | some sh =>
    cases he : setExpandModel sh.model with
    | none => simp [he]
    | some se =>
      cases hb : boundsModel se.model with
      | none => simp [he, hb]
      | some mb =>
        cases hc : compileModel mb with
        | error e => simp [he, hb, hc]
        | ok p =>
          simp only [he, hb, hc]
          cases hg : gateOkFast (propagationProblem (relabel g.model se p)) <;> simp
          cases hr : coreSolveFullPre (relabel g.model se p) o none fuel with
          | mk r st => cases r <;> rfl

/-- The measured satisfaction calculation returns its deterministic result. -/
def solveModelWithPhaseStatsChecked (ps : PhaseCtx) (m : Model)
    (o : SearchConfig := {}) (fuel : Nat := coreFuel) :
    IO {v // v = solveCompiledPhaseValue (compileModelFullPhaseValue m) o fuel} := do
  let ⟨compiled, hc⟩ ← compileModelFullPhasedChecked ps m
  match he : compiled with
  | .error e => return ⟨(.unsupported e, {}), by simp [solveCompiledPhaseValue, ← hc, he]⟩
  | .ok p =>
    if hg : gateOkFast (propagationProblem p) then
      let ⟨result, hr⟩ ← coreSolveFullWithPhasedChecked ps "" p o none fuel
      match hres : result with
      | (.sat a, st) => return ⟨(.sat (p.toStore a), st), by
          simp [solveCompiledPhaseValue, ← hc, he, hg, ← hr, hres]⟩
      | (.unsat, st) => return ⟨(.unsat, st), by
          simp [solveCompiledPhaseValue, ← hc, he, hg, ← hr, hres]⟩
      | (.gaveUp, st) => return ⟨(.unknown (giveUpReason st), st), by
          simp [solveCompiledPhaseValue, ← hc, he, hg, ← hr, hres]⟩
    else return ⟨(.unsupported "Core requires nonempty finite integer/Boolean domains", {}), by
      simp [solveCompiledPhaseValue, ← hc, he, hg]⟩

/-- `solveModelWithStats` with compile/initState/search phase lines. -/
def solveModelWithPhaseStats (ps : PhaseCtx) (m : Model)
    (o : SearchConfig := {}) (fuel : Nat := coreFuel) :
    IO (Result × EngineStats) := do
  return (← solveModelWithPhaseStatsChecked ps m o fuel).val

/-- One optimization round with the per-round `initState`/search split.
    `coreSolveStatsWith prev p o fuel` is `coreSolveFullPre` on
    `roundConfig o prev`; `coreSolveFullWithPhased` replicates exactly that
    call, so the verdict and counters are the pure loop's. -/
def coreSolveRoundPhased (ps : PhaseCtx) (tag : String)
    (prev : Option (List Value)) (p : CompiledProblem DomConstraint)
    (o : SearchConfig) (fuel : Nat) : IO (CertVerdict × EngineStats) := do
  let (r, st) ← coreSolveFullWithPhased ps tag p (roundConfig o prev) prev fuel
  match r with
  | .sat a => return (.sat a, st)
  | .unsat => return (.unsat, st)
  | .gaveUp => return (.fail, st)

/-- The streaming branch-and-bound recursion of `optimizeStreamCoreStatsLoop`
    with a `round-k-setup` (bound problem), `round-k-initState`,
    `round-k-search-start` and `round-k-search` line per round.  The emitted
    incumbents and the aggregate counters are those of the pure loop: every
    round runs the same `coreSolveFullPre` on the same `curP`.

    The recursion counts down an explicit budget rather than using
    `termination_by`: `domCardBound` of the objective domain plus two bounds
    the number of rounds, because every successful round strictly decreases
    `meas` (`meas_decr`) and `meas none` is at most the objective-domain
    cardinality plus one, so the final UNSAT/give-up round still runs and the
    zero branch is unreachable.  The budget is computed from the compact
    domain representation, never by enumerating the domain. -/
def optLoopPhased {α : Type} (ps : PhaseCtx) (o : SearchConfig) (fuel : Nat)
    (p0 : CompiledProblem DomConstraint) (spec : ObjectiveSpec)
    (f : List Value → α) (emit : α → IO Unit) :
    Nat → Nat → Option (List Value) → Option Int → IO (OptRun × List α × EngineStats)
  | 0, _, _, bo => pure (⟨[], false, bo⟩, [], {})
  | n + 1, k, prev, bo => do
      let t0 ← IO.monoMsNow
      let cp := curP p0 spec bo
      let _ ← pure (cp.domains.length + cp.constraints.length)
      ps.report s!"round-{k}-setup" t0
      let (r, st) ← coreSolveRoundPhased ps s!"round-{k}-" prev cp o fuel
      match r with
      | .unsat => pure (⟨[], true, bo⟩, [], st)
      | .fail => pure (⟨[], false, bo⟩, [], st)
      | .sat a =>
          match a[spec.slot]? with
          | some (.int v) =>
              emit (f a) >>= fun _ =>
                optLoopPhased ps o fuel p0 spec f emit n (k + 1) (some a) (some v) >>= fun r =>
                  pure (⟨(a, v) :: r.1.sols, r.1.complete, r.1.lastBound⟩,
                    f a :: r.2.1, st.add r.2.2)
          | _ => pure (⟨[], false, bo⟩, [], st)

/-- Prepared entry with the same phase split as `coreSolveFullWithPhased`. -/
def coreSolveFullWithPreparedPhasedChecked (ps : PhaseCtx) (tag : String)
    (p : CompiledProblem DomConstraint) (o : SearchConfig)
    (prev : Option (List Value)) (fuel : Nat) (doms : Array DomC)
    (hconv : convertDomains (presolveProblem o p).domains = some doms) :
    IO {v // v = coreSolveFullPre p o prev fuel} := do
  let q := presolveProblem o p
  let T : LitTable := {}
  let t0 ← IO.monoMsNow
  match hinit : initStatePrepared q T doms hconv with
  | none =>
      ps.report s!"{tag}initState" t0
      have hinit' : initState q T = none := by
        rw [← initStatePrepared_eq hconv]
        exact hinit
      return ⟨(.gaveUp, { gaveUp := 1, gaveUpCause := "entry guard or domain conversion failed" }), by
        change initState (presolveProblem o p) {} = none at hinit'
        unfold coreSolveFullPre coreSolveFullWith initStateBundled
        split <;> simp_all [coreSolveFullWithBundled]⟩
  | some st0 =>
      let hinit' : initState q T = some st0 := by
        rw [← initStatePrepared_eq hconv]
        exact hinit
      let stSeed := seedPhases st0 prev
      let prio := annotPrioArray q
      let orders := configOrders q o
      ps.report s!"{tag}initState" t0
      let t1 ← IO.monoMsNow
      ps.report s!"{tag}search-start" t1
      let res := coreSolveFrom q T o stSeed
        ((seedPhases_rootInv (initState_rootInv hinit' LitTable.inv_empty) prev).init_congr
          (seedPhases_doms st0 prev))
        ((initState_propsSound hinit').congr (seedPhases_props st0 prev))
        prio orders fuel
      let ⟨r, hr⟩ ← (pure ⟨res, rfl⟩ : IO {v // v = res})
      ps.report s!"{tag}search-end" t1
      return ⟨r, by
        rw [hr]
        change initState (presolveProblem o p) {} = some st0 at hinit'
        unfold coreSolveFullPre coreSolveFullWith initStateBundled
        split
        · simp_all
        · rename_i st hst
          have heq : st0 = st := Option.some.inj (hinit'.symm.trans hst)
          subst st
          rfl⟩

/-- Prepared measured search projected from its erased equality witness. -/
def coreSolveFullWithPreparedPhased (ps : PhaseCtx) (tag : String)
    (p : CompiledProblem DomConstraint) (o : SearchConfig)
    (prev : Option (List Value)) (fuel : Nat) (doms : Array DomC)
    (hconv : convertDomains (presolveProblem o p).domains = some doms) :
    IO (CoreResult × EngineStats) := do
  return (← coreSolveFullWithPreparedPhasedChecked ps tag p o prev fuel doms hconv).val

/-- One optimization round using the converted domains prepared for the run. -/
def coreSolveRoundPreparedPhased (ps : PhaseCtx) (tag : String)
    (prev : Option (List Value)) (p : CompiledProblem DomConstraint)
    (o : SearchConfig) (fuel : Nat) (doms : Array DomC)
    (hconv : convertDomains (presolveProblem (roundConfig o prev) p).domains = some doms) :
    IO (CertVerdict × EngineStats) := do
  let (r, st) ← coreSolveFullWithPreparedPhased ps tag p (roundConfig o prev) prev fuel doms hconv
  match r with
  | .sat a => return (.sat a, st)
  | .unsat => return (.unsat, st)
  | .gaveUp => return (.fail, st)

/-- The streaming branch-and-bound recursion with the prepared domain array
    shared by every round.  Its counts, emissions and counters are those of
    `optLoopPhased`; only the per-round domain conversion moves out. -/
def optLoopPreparedPhased {α : Type} (ps : PhaseCtx) (o : SearchConfig) (fuel : Nat)
    (p0 : CompiledProblem DomConstraint) (spec : ObjectiveSpec)
    (doms : Array DomC)
    (h0 : convertDomains (presolveProblem o p0).domains = some doms)
    (f : List Value → α) (emit : α → IO Unit) :
    Nat → Nat → Option (List Value) → Option Int → IO (OptRun × List α × EngineStats)
  | 0, _, _, bo => pure (⟨[], false, bo⟩, [], {})
  | n + 1, k, prev, bo => do
      let t0 ← IO.monoMsNow
      let cp := curP p0 spec bo
      let _ ← pure (cp.domains.length + cp.constraints.length)
      ps.report s!"round-{k}-setup" t0
      have h0' : convertDomains p0.domains = some doms := by
        rwa [presolveProblem_domains] at h0
      have hcp : convertDomains cp.domains = some doms := by
        rw [curP_domains]
        exact h0'
      have hconv : convertDomains (presolveProblem (roundConfig o prev) cp).domains = some doms := by
        rw [presolveProblem_domains]
        exact hcp
      let (r, st) ← coreSolveRoundPreparedPhased ps s!"round-{k}-" prev cp o fuel doms hconv
      match r with
      | .unsat => pure (⟨[], true, bo⟩, [], st)
      | .fail => pure (⟨[], false, bo⟩, [], st)
      | .sat a =>
          match a[spec.slot]? with
          | some (.int v) =>
              emit (f a) >>= fun _ =>
                optLoopPreparedPhased ps o fuel p0 spec doms h0 f emit n (k + 1) (some a) (some v) >>= fun r =>
                  pure (⟨(a, v) :: r.1.sols, r.1.complete, r.1.lastBound⟩,
                    f a :: r.2.1, st.add r.2.2)
          | _ => pure (⟨[], false, bo⟩, [], st)

/-- `optimizeStreamCoreStats` with compile and per-round phase lines.  The
    ordinary `timing:` line is reproduced so `--stats` output keeps its
    shape (its numbers are wall-clock measurements and always vary). -/
def optimizeStreamCoreStatsPhased (ps : PhaseCtx) (o : SearchConfig) (m : Model)
    (emit : Store → IO Unit) : IO (Except String (OptSummary × EngineStats)) := do
  let t0 ← IO.monoMsNow
  match ← compileModelOptPhased ps m with
  | .error e => pure (.error e)
  | .ok (p, spec) =>
      let t1 ← IO.monoMsNow
      let r ←
        match hdoms : convertDomains (presolveProblem o p).domains with
        | some doms =>
            optLoopPreparedPhased ps o coreFuel p spec doms hdoms
              (fun a => p.toStore a) emit
              (domCardBound (p.domainsArray.getD spec.slot Dom.empty) + 2) 1 none none
        | none =>
            optLoopPhased ps o coreFuel p spec (fun a => p.toStore a) emit
              (domCardBound (p.domainsArray.getD spec.slot Dom.empty) + 2) 1 none none
      ps.report "search-end" t1
      let t2 ← IO.monoMsNow
      if o.stats then
        IO.eprintln s!"leanfzn: timing: compile_ms={t1 - t0} search_ms={t2 - t1}"
      return .ok (⟨p, r.1, r.2.1⟩, r.2.2)

/-! ## Gate-carrying phased entries

The phased routes exist only for `--phase-stats`.  They take the `GatedModel`
so the admission and well-formedness facts come from `gate`, never from a
second check. Satisfaction returns an erased proof of the computed result;
optimization correspondence remains an open obligation. -/

/-- The gated timed calculation returns the pure solver's exact result,
    except for the pre-existing phased array diagnostic. -/
def solveGatedModelWithPhaseStatsChecked (ps : PhaseCtx) (g : GatedModel)
    (o : SearchConfig := {}) (fuel : Nat := coreFuel) :
    IO {v // v = if arraysOkB g.model then gatedSolveModelWithStats g o fuel
      else (.unsupported "unsupported array declaration or array argument", {})} := do
  let ⟨v, hv⟩ ← solveModelWithPhaseStatsChecked ps g.model o fuel
  return ⟨v, hv.trans (solveModelPhaseValue_eq g o fuel)⟩

/-- A SAT result produced by the checked phased route is a satisfying store. -/
theorem phasedSatisfaction_sat_correct {g : GatedModel} {o : SearchConfig} {fuel : Nat}
    (v : {v // v = if arraysOkB g.model then gatedSolveModelWithStats g o fuel
      else (.unsupported "unsupported array declaration or array argument", {})})
    {store : Store} (h : v.val.1 = .sat store) :
    LeanFzn.Semantics.Admission.Admitted g.model ∧
      WellFormed fullSig g.model ∧ Satisfies fullSig fullInterp g.model store ∧
      (g.model.variables.all fun d => LeanFzn.Parser.Lexer.printableSolutionNameB d.name.name) = true := by
  have hv := v.property
  cases ha : arraysOkB g.model with
  | false => simp [ha] at hv; rw [hv] at h; cases h
  | true =>
    simp [ha] at hv
    apply gatedSolveModel_sat_correct
    change (gatedSolveModelWithStats g o fuel).1 = .sat store
    rw [← hv]
    exact h

/-- An UNSAT result produced by the checked phased route excludes each
    parameter-honest satisfying store. -/
theorem phasedSatisfaction_unsat_correct {g : GatedModel} {o : SearchConfig} {fuel : Nat}
    (v : {v // v = if arraysOkB g.model then gatedSolveModelWithStats g o fuel
      else (.unsupported "unsupported array declaration or array argument", {})})
    (h : v.val.1 = .unsat) :
    LeanFzn.Semantics.Admission.Admitted g.model ∧
      WellFormed fullSig g.model ∧
      ¬ ∃ store, Satisfies fullSig fullInterp g.model store ∧
        LeanFzn.Semantics.ParamHonest g.model store := by
  have hv := v.property
  cases ha : arraysOkB g.model with
  | false => simp [ha] at hv; rw [hv] at h; cases h
  | true =>
    simp [ha] at hv
    apply gatedSolveModel_unsat_correct
    change (gatedSolveModelWithStats g o fuel).1 = .unsat
    rw [← hv]
    exact h

/-- The gated phase-instrumented satisfaction route. -/
def solveGatedModelWithPhaseStats (ps : PhaseCtx) (g : GatedModel)
    (o : SearchConfig := {}) (fuel : Nat := coreFuel) :
    IO (Result × EngineStats) :=
  (solveGatedModelWithPhaseStatsChecked ps g o fuel).map Subtype.val

/-- The gated phase-instrumented optimization route. -/
def optimizeStreamGatedCoreStatsPhased (ps : PhaseCtx) (o : SearchConfig)
    (g : GatedModel) (emit : Store → IO Unit) :
    IO (Except String (OptSummary × EngineStats)) :=
  optimizeStreamCoreStatsPhased ps o g.model emit

end LeanFzn.Core
