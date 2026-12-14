/-
Purpose: Fuel-bounded priority propagation fixpoint and public propagation entry.
Dependencies: LeanFzn.Engine.Queue.Apply
DAG: Definitions/specifications -> queue proofs -> compatibility Engine.Queue.
-/
import LeanFzn.Engine.Queue.Apply

open LeanFzn LeanFzn.Compiler LeanFzn.Semantics LeanFzn.Solver.Core
open LeanFzn.Solver.Propagation
open LeanFzn.Solver.Propagation.DomainFiltering

namespace LeanFzn.Engine

/-- Drain the pending literals, then the high worklist, then the low
worklist, until no work remains or a conflict is found.  Every recursive
call is on a structurally smaller fuel, so the loop is total without any
`partial`/`unsafe` escape hatch. -/
def drain (p : CompiledProblem DomConstraint) (T : LitTable)
    (st : EngineState p T) (pending : Array Pending) : Nat → PRes p T
  | 0 => { st, conflict := none, fuel := 0, failed := false }
  | f + 1 =>
    match pending.back? with
    | some item =>
        let pending := pending.pop
        let (st, conf, neg, failed) := insertPending st item
        match conf with
        | some c => { st, conflict := some c, fuel := f, failed := false }
        | none =>
          if failed then { st, conflict := none, fuel := f, failed := true }
          else
            match neg with
            | none => drain p T st pending f
            | some nl =>
                let (db, out) := st.db.propagateLiteral p T st.doms nl
                let st := { st with db := db }
                match out with
                | .none => drain p T st pending f
                | .conflict ec _ =>
                    let (ec, st) := canonClause st ec
                    { st, conflict := some ec, fuel := f, failed := false }
                | .prune ps => drain p T st (pushClausePrunes pending ps) f
    | none =>
        if st.queueHigh.size > 0 then
          let id := st.queueHigh[st.queueHigh.size - 1]!
          let st := setInQueue { st with queueHigh := st.queueHigh.pop } id 0
          match st.props[id]? with
          | none => drain p T st pending f
          | some pr =>
            match pr.run { doms := st.doms, level := st.level } with
            | .fix => drain p T st pending f
            | .conflict ec =>
                let (ec, st) := canonClause st ec
                { st, conflict := some ec, fuel := f, failed := false }
            | .prune ps =>
                let (st, pending, failed) := pushPropPrunes st pending ps
                if failed then { st, conflict := none, fuel := f, failed := true }
                else drain p T st pending f
        else if st.queueLow.size > 0 then
          let id := st.queueLow[st.queueLow.size - 1]!
          let st := setInQueue { st with queueLow := st.queueLow.pop } id 0
          match st.props[id]? with
          | none => drain p T st pending f
          | some pr =>
            match pr.run { doms := st.doms, level := st.level } with
            | .fix => drain p T st pending f
            | .conflict ec =>
                let (ec, st) := canonClause st ec
                { st, conflict := some ec, fuel := f, failed := false }
            | .prune ps =>
                let (st, pending, failed) := pushPropPrunes st pending ps
                if failed then { st, conflict := none, fuel := f, failed := true }
                else drain p T st pending f
        else { st, conflict := none, fuel := f + 1, failed := false }

/-- Run propagation to fixpoint from an empty pending worklist. -/
def propagate (p : CompiledProblem DomConstraint) (T : LitTable)
    (st : EngineState p T) (fuel : Nat) : PRes p T :=
  drain p T st #[] fuel

/-! ### Unpacked propagation loop (`S1`)

`drain` threads the 23-field `EngineState` (and 13-field `EngineStats`) through
every queue pop, `setInQueue`, `insertPending`, `trailPush`, `emitSlot`, and
`pushPropPrunes`, emitting 44–88 `lean_inc`/`lean_dec` reference-count
operations per step.  `drainFast` destructures `EngineState` once at entry,
passes the immutable fields read-only and the hot mutable fields as separate
loop parameters, and repacks `EngineState` once at exit.  `drain_eq_fast`
proves exact equality with `drain` and `@[csimp]` installs it in compiled code. -/

/-- Zero-allocation CPS hinted intern on unpacked `LitTable` fields. -/
@[inline] private def withInternPack {α : Type}
    (lits : Array Literal) (lookup : Std.HashMap Literal Nat) (neg boolIdx : Array Nat)
    (l : PLit)
    (k : PLit → Array Literal → Std.HashMap Literal Nat → Array Nat → Array Nat → α) : α :=
  let onMiss (_ : Unit) : α :=
    let r := LitTable.internOneFast lits lookup neg boolIdx l.lit
    match r.2 with
    | ⟨lits', lookup', neg', boolIdx'⟩ => k r.1 lits' lookup' neg' boolIdx'
  let tryBool (_ : Unit) : α :=
    match l.lit.atom with
    | .boolEq s v =>
        let key := boolLitKey s v l.lit.positive
        if hk : key < boolIdx.size then
          let enc := boolIdx[key]
          if enc != 0 then
            let idx := enc - 1
            if hidx : idx < lits.size then
              if lits[idx] == l.lit then k ⟨idx, l.lit⟩ lits lookup neg boolIdx
              else onMiss ()
            else onMiss ()
          else onMiss ()
        else onMiss ()
    | _ => onMiss ()
  if hi : l.idx < lits.size then
    if lits[l.idx] == l.lit then k l lits lookup neg boolIdx
    else tryBool ()
  else tryBool ()

private theorem withInternPack_eq {α : Type} (tab : LitTable) (l : PLit)
    (k : PLit → Array Literal → Std.HashMap Literal Nat → Array Nat → Array Nat → α) :
    withInternPack tab.lits tab.lookup tab.neg tab.boolIdx l k =
      let r := tab.internPack l
      k r.1 r.2.lits r.2.lookup r.2.neg r.2.boolIdx := by
  cases tab with
  | mk lits lookup neg boolIdx =>
      unfold withInternPack LitTable.internPack
      dsimp only
      have hmiss :
          (let r := LitTable.internOneFast lits lookup neg boolIdx l.lit
           match r.2 with
           | ⟨lits', lookup', neg', boolIdx'⟩ => k r.1 lits' lookup' neg' boolIdx') =
          (let r := LitTable.intern ⟨lits, lookup, neg, boolIdx⟩ l.lit
           k r.1 r.2.lits r.2.lookup r.2.neg r.2.boolIdx) := by
        rw [LitTable.internOneFast_eq ⟨lits, lookup, neg, boolIdx⟩ l.lit]
      have htry :
          (match l.lit.atom with
           | .boolEq s v =>
               let key := boolLitKey s v l.lit.positive
               if hk : key < boolIdx.size then
                 let enc := boolIdx[key]
                 if enc != 0 then
                   let idx := enc - 1
                   if hidx : idx < lits.size then
                     if lits[idx] == l.lit then k ⟨idx, l.lit⟩ lits lookup neg boolIdx
                     else
                       let r := LitTable.internOneFast lits lookup neg boolIdx l.lit
                       match r.2 with
                       | ⟨lits', lookup', neg', boolIdx'⟩ => k r.1 lits' lookup' neg' boolIdx'
                   else
                     let r := LitTable.internOneFast lits lookup neg boolIdx l.lit
                     match r.2 with
                     | ⟨lits', lookup', neg', boolIdx'⟩ => k r.1 lits' lookup' neg' boolIdx'
                 else
                   let r := LitTable.internOneFast lits lookup neg boolIdx l.lit
                   match r.2 with
                   | ⟨lits', lookup', neg', boolIdx'⟩ => k r.1 lits' lookup' neg' boolIdx'
               else
                 let r := LitTable.internOneFast lits lookup neg boolIdx l.lit
                 match r.2 with
                 | ⟨lits', lookup', neg', boolIdx'⟩ => k r.1 lits' lookup' neg' boolIdx'
           | _ =>
               let r := LitTable.internOneFast lits lookup neg boolIdx l.lit
               match r.2 with
               | ⟨lits', lookup', neg', boolIdx'⟩ => k r.1 lits' lookup' neg' boolIdx') =
          (match LitTable.lookupBoolHint lits boolIdx l.lit with
           | some idx => k ⟨idx, l.lit⟩ lits lookup neg boolIdx
           | none =>
               let r := LitTable.intern ⟨lits, lookup, neg, boolIdx⟩ l.lit
               k r.1 r.2.lits r.2.lookup r.2.neg r.2.boolIdx) := by
        unfold LitTable.lookupBoolHint
        cases l.lit.atom with
        | boolEq s v =>
            dsimp only
            split
            · split
              · split
                · split
                  · rfl
                  · exact hmiss
                · exact hmiss
              · exact hmiss
            · exact hmiss
        | intLe _ _ => exact hmiss
        | intNe _ _ => exact hmiss
      by_cases hi : l.idx < lits.size
      · simp only [hi, ↓reduceDIte, Array.getElem?_eq_getElem hi]
        by_cases heq : lits[l.idx]'hi = l.lit
        · simp [heq]
        · have hb : (lits[l.idx]'hi == l.lit) = false := beq_false_of_ne heq
          have hbo : (some (lits[l.idx]'hi) == some l.lit) = false :=
            beq_false_of_ne (fun e => heq (Option.some.inj e))
          simp only [hb, hbo, Bool.false_eq_true, ↓reduceIte]
          rw [htry]
          cases LitTable.lookupBoolHint lits boolIdx l.lit <;> rfl
      · simp only [hi, ↓reduceDIte, Array.getElem?_eq_none (Nat.le_of_not_lt hi)]
        have hbo : ((none : Option Literal) == some l.lit) = false := rfl
        simp only [hbo, Bool.false_eq_true, ↓reduceIte]
        rw [htry]
        cases LitTable.lookupBoolHint lits boolIdx l.lit <;> rfl

/-- Zero-allocation CPS negation-index lookup/intern on unpacked `LitTable`
fields. -/
@[inline] private def withInternNeg {α : Type}
    (lits : Array Literal) (lookup : Std.HashMap Literal Nat) (neg boolIdx : Array Nat)
    (l : PLit)
    (k : Nat → Array Literal → Std.HashMap Literal Nat → Array Nat → Array Nat → α) : α :=
  let onMiss (_ : Unit) : α :=
    let r := LitTable.internOneFast lits lookup neg boolIdx l.lit.negate
    match r.2 with
    | ⟨lits', lookup', neg', boolIdx'⟩ =>
        let neg'' := (neg'.set! l.idx (r.1.idx + 1)).set! r.1.idx (l.idx + 1)
        k r.1.idx lits' lookup' neg'' boolIdx'
  if hi : l.idx < neg.size then
    let v := neg[l.idx]
    if v != 0 then k (v - 1) lits lookup neg boolIdx
    else onMiss ()
  else onMiss ()

private theorem withInternNeg_eq {α : Type} (tab : LitTable) (l : PLit)
    (k : Nat → Array Literal → Std.HashMap Literal Nat → Array Nat → Array Nat → α) :
    withInternNeg tab.lits tab.lookup tab.neg tab.boolIdx l k =
      let r := tab.internNeg l
      k r.1.idx r.2.lits r.2.lookup r.2.neg r.2.boolIdx := by
  cases tab with
  | mk lits lookup neg boolIdx =>
      unfold withInternNeg LitTable.internNeg
      dsimp only
      have hmiss :
          (let r := LitTable.internOneFast lits lookup neg boolIdx l.lit.negate
           match r.2 with
           | ⟨lits', lookup', neg', boolIdx'⟩ =>
               let neg'' := (neg'.set! l.idx (r.1.idx + 1)).set! r.1.idx (l.idx + 1)
               k r.1.idx lits' lookup' neg'' boolIdx') =
          (let r := LitTable.intern ⟨lits, lookup, neg, boolIdx⟩ l.lit.negate
           let neg'' := (r.2.neg.set! l.idx (r.1.idx + 1)).set! r.1.idx (l.idx + 1)
           k r.1.idx r.2.lits r.2.lookup neg'' r.2.boolIdx) := by
        rw [LitTable.internOneFast_eq ⟨lits, lookup, neg, boolIdx⟩ l.lit.negate]
      by_cases hi : l.idx < neg.size
      · simp only [hi, ↓reduceDIte, Array.getElem?_eq_getElem hi]
        cases hv : neg[l.idx]'hi with
        | zero =>
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            exact hmiss
        | succ j =>
            simp
      · simp only [hi, ↓reduceDIte, Array.getElem?_eq_none (Nat.le_of_not_lt hi)]
        exact hmiss

/-- Unpacked clause canonicalisation on `LitTable`. -/
@[inline] private def canonClauseInTab (T : LitTable) (tab : LitTable) (c : EClause p T) :
    EClause p T × LitTable :=
  let r := canonClauseTab T tab c
  (c.reindex r.1 (canonPointwise (canonClauseTab_lits T tab c)), r.2)

private theorem canonClauseInTab_eq (st : EngineState p T) (c : EClause p T) :
    canonClause st c =
      let r := canonClauseInTab T st.table c
      (r.1, { st with table := r.2 }) := by
  rfl

/-- Unpacked reason lookup without projecting through `EngineState`. -/
@[inline] private def reasonClauseRaw (db : ClauseDB p T)
    (reasons : Array (EClause p T)) : ReasonRef → Option (EClause p T)
  | .decision => none
  | .learned id => (db.clauses[id]?).map (fun sc => sc.e)
  | .reason id => reasons[id]?

/-- Unpacked propagator-prune push loop on `(reasons, pending)`. -/
private def pushPropPrunesGo (ps : Array (PLit × EClause p T)) (i : Nat)
    (reasons : Array (EClause p T)) (pending : Array Pending) :
    Array (EClause p T) × Array Pending :=
  if h : i < ps.size then
    let pe := ps[i]
    let rid := reasons.size
    pushPropPrunesGo ps (i + 1) (reasons.push pe.2)
      (pending.push { lit := pe.1, reason := .reason rid, count := true })
  else (reasons, pending)
termination_by ps.size - i
decreasing_by omega

private theorem pushPropPrunes_drop (ps : Array (PLit × EClause p T)) :
    ∀ (k i : Nat) (st : EngineState p T) (pending : Array Pending), ps.size - i = k →
      (ps.toList.drop i).foldl (fun (acc : EngineState p T × Array Pending × Bool) pe =>
        let (st, pend, failed) := acc
        if failed then acc
        else
          let rid := st.reasons.size
          let st := { st with reasons := st.reasons.push pe.2 }
          (st, pend.push { lit := pe.1, reason := .reason rid, count := true }, false))
        (st, pending, false) =
      let r := pushPropPrunesGo ps i st.reasons pending
      ({ st with reasons := r.1 }, r.2, false) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro i st pending hk
      by_cases hi : i < ps.size
      · have hdrop : ps.toList.drop i = ps[i] :: ps.toList.drop (i + 1) := by
          rw [List.drop_eq_getElem_cons (by simpa using hi)]
          simp
        rw [hdrop, List.foldl_cons, pushPropPrunesGo.eq_1]
        simp only [hi, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        exact ih (ps.size - (i + 1)) (by omega) (i + 1) _ _ rfl
      · have hdrop : ps.toList.drop i = [] :=
          List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt hi)
        rw [hdrop, List.foldl_nil, pushPropPrunesGo.eq_1]
        simp only [hi, ↓reduceDIte]

private theorem pushPropPrunes_eq_go (st : EngineState p T) (pending : Array Pending)
    (ps : Array (PLit × EClause p T)) :
    pushPropPrunes st pending ps =
      let r := pushPropPrunesGo ps 0 st.reasons pending
      ({ st with reasons := r.1 }, r.2, false) := by
  unfold pushPropPrunes
  rw [← Array.foldl_toList]
  have h := pushPropPrunes_drop ps ps.size 0 st pending (by omega)
  simpa using h

/-- Result of the unpacked propagation loop, carrying only the fields that
`drain` may mutate. -/
private structure DrainOut (p : CompiledProblem DomConstraint) (T : LitTable) where
  table : LitTable
  doms : Array DomC
  trail : Array Entry
  changeIndex : Array (Array Nat)
  db : ClauseDB p T
  reasons : Array (EClause p T)
  reasonCap : Array Nat
  queueHigh : Array PropId
  queueLow : Array PropId
  inQueue : ByteArray
  propagations : Nat
  conflict : Option (EClause p T)
  fuel : Nat
  failed : Bool

/-- Result of the tight propagator-pop loop while `pending` is empty. -/
private inductive PropsStep (p : CompiledProblem DomConstraint) (T : LitTable) where
  | done (qh ql : Array PropId) (iq : ByteArray) (fuel : Nat)
  | conflict (qh ql : Array PropId) (iq : ByteArray) (ec : EClause p T) (fuel : Nat)
  | prune (qh ql : Array PropId) (iq : ByteArray) (ps : Array (PLit × EClause p T)) (fuel : Nat)

/-- Tight propagator-pop loop when `pending` is empty: reuses one `EngineView`
across consecutive `.fix` pops, skips `Option` boxing on `props[id]`, and keeps
only `(qh, ql, iq, fuel)` live. -/
private def drainPropsFast (p : CompiledProblem DomConstraint) (T : LitTable)
    (props : Array (PropV2 p T)) (view : EngineView)
    (qh ql : Array PropId) (iq : ByteArray) : Nat → PropsStep p T
  | 0 => .done qh ql iq 0
  | f + 1 =>
      if hq : qh.size > 0 then
        let id := qh[qh.size - 1]
        let qh := qh.pop
        let iq := if hid : id < iq.size then iq.set id 0 hid else iq
        if hp : id < props.size then
          match (props[id]).run view with
          | .fix => drainPropsFast p T props view qh ql iq f
          | .conflict ec => .conflict qh ql iq ec f
          | .prune ps => .prune qh ql iq ps f
        else drainPropsFast p T props view qh ql iq f
      else if hql : ql.size > 0 then
        let id := ql[ql.size - 1]
        let ql := ql.pop
        let iq := if hid : id < iq.size then iq.set id 0 hid else iq
        if hp : id < props.size then
          match (props[id]).run view with
          | .fix => drainPropsFast p T props view qh ql iq f
          | .conflict ec => .conflict qh ql iq ec f
          | .prune ps => .prune qh ql iq ps f
        else drainPropsFast p T props view qh ql iq f
      else .done qh ql iq (f + 1)

private theorem drainPropsFast_prune_lt {p : CompiledProblem DomConstraint} {T : LitTable}
    {props : Array (PropV2 p T)} {view : EngineView}
    {qh ql : Array PropId} {iq : ByteArray} {fuel : Nat}
    {qh' ql' : Array PropId} {iq' : ByteArray} {ps : Array (PLit × EClause p T)} {f' : Nat}
    (h : drainPropsFast p T props view qh ql iq fuel = .prune qh' ql' iq' ps f') :
    f' < fuel := by
  induction fuel generalizing qh ql iq with
  | zero => simp [drainPropsFast] at h
  | succ f ih =>
      unfold drainPropsFast at h
      split at h
      · dsimp only at h
        split at h
        · split at h
          · exact Nat.lt_trans (ih h) (Nat.lt_succ_self f)
          · cases h
          · cases h; exact Nat.lt_succ_self _
        · exact Nat.lt_trans (ih h) (Nat.lt_succ_self f)
      · split at h
        · dsimp only at h
          split at h
          · split at h
            · exact Nat.lt_trans (ih h) (Nat.lt_succ_self f)
            · cases h
            · cases h; exact Nat.lt_succ_self _
          · exact Nat.lt_trans (ih h) (Nat.lt_succ_self f)
        · cases h

/-- Unpacked propagation fixpoint loop: immutable fields (`props`, `subs`,
`level`) are read-only; hot mutable fields (including unpacked `LitTable`
arrays) stay in separate parameters so neither `EngineState`, `EngineStats`,
nor `LitTable` is allocated inside the loop on cache hits. -/
private def drainLoopFast (p : CompiledProblem DomConstraint) (T : LitTable)
    (props : Array (PropV2 p T)) (subs : Array (Array PropId)) (level : Nat)
    (lits : Array Literal) (lookup : Std.HashMap Literal Nat) (neg boolIdx : Array Nat)
    (doms : Array DomC) (trail : Array Entry)
    (ci : Array (Array Nat)) (db : ClauseDB p T) (reasons : Array (EClause p T))
    (rcap : Array Nat) (qh ql : Array PropId) (iq : ByteArray)
    (propsCnt : Nat) (pending : Array Pending) (fuel : Nat) : DrainOut p T :=
  match fuel with
  | 0 =>
      { table := ⟨lits, lookup, neg, boolIdx⟩, doms := doms, trail := trail,
        changeIndex := ci, db := db, reasons := reasons, reasonCap := rcap,
        queueHigh := qh, queueLow := ql, inQueue := iq, propagations := propsCnt,
        conflict := none, fuel := 0, failed := false }
  | f + 1 =>
      match pending.back? with
      | some item =>
          let pending := pending.pop
          let slot := item.lit.slot
          let d := doms.getD slot DomC.empty
          let ev := d.evalLitCode item.lit.lit
          if ev == 2 then
            drainLoopFast p T props subs level lits lookup neg boolIdx doms trail ci db
              reasons rcap qh ql iq propsCnt pending f
          else if ev == 1 then
            match reasonClauseRaw db reasons item.reason with
            | some ec =>
                let (ec, tab) := canonClauseInTab T ⟨lits, lookup, neg, boolIdx⟩ ec
                { table := tab, doms := doms, trail := trail, changeIndex := ci, db := db,
                  reasons := reasons, reasonCap := rcap, queueHigh := qh, queueLow := ql,
                  inQueue := iq, propagations := propsCnt, conflict := some ec, fuel := f,
                  failed := false }
            | none =>
                { table := ⟨lits, lookup, neg, boolIdx⟩, doms := doms, trail := trail,
                  changeIndex := ci, db := db, reasons := reasons, reasonCap := rcap,
                  queueHigh := qh, queueLow := ql, inQueue := iq, propagations := propsCnt,
                  conflict := none, fuel := f, failed := true }
          else
            let d' := d.applyLit item.lit.lit
            if d'.isEmpty then
              match reasonClauseRaw db reasons item.reason with
              | some ec =>
                  let (ec, tab) := canonClauseInTab T ⟨lits, lookup, neg, boolIdx⟩ ec
                  { table := tab, doms := doms, trail := trail, changeIndex := ci, db := db,
                    reasons := reasons, reasonCap := rcap, queueHigh := qh, queueLow := ql,
                    inQueue := iq, propagations := propsCnt, conflict := some ec, fuel := f,
                    failed := false }
              | none =>
                  { table := ⟨lits, lookup, neg, boolIdx⟩, doms := doms, trail := trail,
                    changeIndex := ci, db := db, reasons := reasons, reasonCap := rcap,
                    queueHigh := qh, queueLow := ql, inQueue := iq, propagations := propsCnt,
                    conflict := none, fuel := f, failed := true }
            else
              withInternPack lits lookup neg boolIdx item.lit fun l lits lookup neg boolIdx =>
                let doms := if hslot : slot < doms.size then doms.set slot d' hslot else doms
                let propsCnt := propsCnt + (if item.count then 1 else 0)
                let pos := trail.size
                let e : Entry :=
                  { lit := l, level := level, reason := item.reason, slot := slot, prev := d }
                let trail := trail.push e
                let ci :=
                  if slot < ci.size then ci.modify slot (·.push pos)
                  else ci.setGrow slot #[pos] #[]
                let rcap :=
                  if rcap.size = level + 1 then
                    rcap.set! level (max (rcap.getD level 0) (reasonStep 0 e))
                  else rcap
                let (qh, ql, iq) := emitSlotQ props subs slot d d' qh ql iq
                withInternNeg lits lookup neg boolIdx l fun nj lits lookup neg boolIdx =>
                  if hnj : nj < db.watch.size then
                    if (db.watch[nj]).isEmpty then
                      drainLoopFast p T props subs level lits lookup neg boolIdx doms trail ci db
                        reasons rcap qh ql iq propsCnt pending f
                    else
                      let (db, out) := db.propagateLiteral p T doms ⟨nj, l.lit.negate⟩
                      match out with
                      | .none =>
                          drainLoopFast p T props subs level lits lookup neg boolIdx doms trail ci db
                            reasons rcap qh ql iq propsCnt pending f
                      | .conflict ec _ =>
                          let (ec, tab) := canonClauseInTab T ⟨lits, lookup, neg, boolIdx⟩ ec
                          { table := tab, doms := doms, trail := trail, changeIndex := ci, db := db,
                            reasons := reasons, reasonCap := rcap, queueHigh := qh, queueLow := ql,
                            inQueue := iq, propagations := propsCnt, conflict := some ec, fuel := f,
                            failed := false }
                      | .prune ps =>
                          drainLoopFast p T props subs level lits lookup neg boolIdx doms trail ci db
                            reasons rcap qh ql iq propsCnt (pushClausePrunes pending ps) f
                  else
                    drainLoopFast p T props subs level lits lookup neg boolIdx doms trail ci db
                      reasons rcap qh ql iq propsCnt pending f
      | none =>
          if qh.size == 0 && ql.size == 0 then
            { table := ⟨lits, lookup, neg, boolIdx⟩, doms := doms, trail := trail,
              changeIndex := ci, db := db, reasons := reasons, reasonCap := rcap,
              queueHigh := qh, queueLow := ql, inQueue := iq, propagations := propsCnt,
              conflict := none, fuel := f + 1, failed := false }
          else
            match hstep : drainPropsFast p T props { doms := doms, level := level } qh ql iq (f + 1) with
            | .done qh ql iq f' =>
                { table := ⟨lits, lookup, neg, boolIdx⟩, doms := doms, trail := trail,
                  changeIndex := ci, db := db, reasons := reasons, reasonCap := rcap,
                  queueHigh := qh, queueLow := ql, inQueue := iq, propagations := propsCnt,
                  conflict := none, fuel := f', failed := false }
            | .conflict qh ql iq ec f' =>
                let (ec, tab) := canonClauseInTab T ⟨lits, lookup, neg, boolIdx⟩ ec
                { table := tab, doms := doms, trail := trail, changeIndex := ci, db := db,
                  reasons := reasons, reasonCap := rcap, queueHigh := qh, queueLow := ql,
                  inQueue := iq, propagations := propsCnt, conflict := some ec, fuel := f',
                  failed := false }
            | .prune qh ql iq ps f' =>
                let (reasons, pending) := pushPropPrunesGo ps 0 reasons pending
                drainLoopFast p T props subs level lits lookup neg boolIdx doms trail ci db
                  reasons rcap qh ql iq propsCnt pending f'
termination_by fuel
decreasing_by
  all_goals first | omega | exact drainPropsFast_prune_lt hstep

/-- Reassemble `PRes` from an unpacked `DrainOut` and the untouched fields of
the input `EngineState`. -/
@[inline] private def packDrainOut (st : EngineState p T) (out : DrainOut p T) : PRes p T :=
  { st := { st with
      table := out.table
      doms := out.doms
      trail := out.trail
      changeIndex := out.changeIndex
      db := out.db
      reasons := out.reasons
      reasonCap := out.reasonCap
      queueHigh := out.queueHigh
      queueLow := out.queueLow
      inQueue := out.inQueue
      stats := { st.stats with propagations := out.propagations } }
    conflict := out.conflict
    fuel := out.fuel
    failed := out.failed }

private theorem drain_empty_eq_propsFast (p : CompiledProblem DomConstraint) (T : LitTable) :
    ∀ (fuel : Nat) (st : EngineState p T) (pending : Array Pending),
      pending.back? = none →
      (∀ (fuel' : Nat) (st' : EngineState p T) (pend' : Array Pending), fuel' < fuel →
        drain p T st' pend' fuel' =
          packDrainOut st'
            (drainLoopFast p T st'.props st'.subs st'.level
              st'.table.lits st'.table.lookup st'.table.neg st'.table.boolIdx
              st'.doms st'.trail st'.changeIndex st'.db st'.reasons st'.reasonCap
              st'.queueHigh st'.queueLow st'.inQueue st'.stats.propagations pend' fuel')) →
      drain p T st pending fuel =
        match drainPropsFast p T st.props { doms := st.doms, level := st.level }
            st.queueHigh st.queueLow st.inQueue fuel with
        | .done qh ql iq f' =>
            { st := { st with queueHigh := qh, queueLow := ql, inQueue := iq }
              conflict := none, fuel := f', failed := false }
        | .conflict qh ql iq ec f' =>
            let (ec, tab) := canonClauseInTab T st.table ec
            { st := { st with table := tab, queueHigh := qh, queueLow := ql, inQueue := iq }
              conflict := some ec, fuel := f', failed := false }
        | .prune qh ql iq ps f' =>
            let (reasons, pending) := pushPropPrunesGo ps 0 st.reasons pending
            packDrainOut st
              (drainLoopFast p T st.props st.subs st.level
                st.table.lits st.table.lookup st.table.neg st.table.boolIdx
                st.doms st.trail st.changeIndex st.db reasons st.reasonCap
                qh ql iq st.stats.propagations pending f') := by
  intro fuel
  induction fuel with
  | zero =>
      intro st pending _ _
      rfl
  | succ f ih =>
      intro st pending hback hrec
      unfold drain
      rw [hback, drainPropsFast]
      dsimp only
      by_cases hq : st.queueHigh.size > 0
      · simp only [hq, ↓reduceDIte, ↓reduceIte]
        have hidx : st.queueHigh[st.queueHigh.size - 1]! =
            st.queueHigh[st.queueHigh.size - 1]'(by omega) :=
          getElem!_pos st.queueHigh (st.queueHigh.size - 1) (by omega)
        rw [hidx]
        have hiq_eq : (setInQueue { st with queueHigh := st.queueHigh.pop }
              (st.queueHigh[st.queueHigh.size - 1]'(by omega)) 0) =
            { st with
              queueHigh := st.queueHigh.pop
              inQueue :=
                if hid : st.queueHigh[st.queueHigh.size - 1]'(by omega) < st.inQueue.size then
                  st.inQueue.set (st.queueHigh[st.queueHigh.size - 1]'(by omega)) 0 hid
                else st.inQueue } := by
          unfold setInQueue
          by_cases hid : st.queueHigh[st.queueHigh.size - 1]'(by omega) < st.inQueue.size
          · simp [hid, byteArray_set!_eq_set hid]
          · simp [hid]
        rw [hiq_eq]
        dsimp only
        by_cases hp : st.queueHigh[st.queueHigh.size - 1]'(by omega) < st.props.size
        · simp only [hp, ↓reduceDIte, Array.getElem?_eq_getElem hp]
          cases hrun : (st.props[st.queueHigh[st.queueHigh.size - 1]'(by omega)]'hp).run
              { doms := st.doms, level := st.level } with
          | fix =>
              dsimp only
              have hsub := ih
                { st with
                  queueHigh := st.queueHigh.pop
                  inQueue :=
                    if hid : st.queueHigh[st.queueHigh.size - 1]'(by omega) < st.inQueue.size then
                      st.inQueue.set (st.queueHigh[st.queueHigh.size - 1]'(by omega)) 0 hid
                    else st.inQueue }
                pending hback (fun fuel' st' pend' hlt => hrec fuel' st' pend' (Nat.lt_trans hlt (Nat.lt_succ_self f)))
              simpa [packDrainOut] using hsub
          | conflict ec =>
              dsimp only
              rfl
          | prune ps =>
              dsimp only
              rw [pushPropPrunes_eq_go]
              dsimp only
              have hstep := hrec f
                { st with
                  queueHigh := st.queueHigh.pop
                  inQueue :=
                    if hid : st.queueHigh[st.queueHigh.size - 1]'(by omega) < st.inQueue.size then
                      st.inQueue.set (st.queueHigh[st.queueHigh.size - 1]'(by omega)) 0 hid
                    else st.inQueue
                  reasons := (pushPropPrunesGo ps 0 st.reasons pending).1 }
                (pushPropPrunesGo ps 0 st.reasons pending).2 (Nat.lt_succ_self f)
              simpa [packDrainOut] using hstep
        · simp only [hp, ↓reduceDIte, Array.getElem?_eq_none (Nat.le_of_not_lt hp)]
          have hsub := ih
            { st with
              queueHigh := st.queueHigh.pop
              inQueue :=
                if hid : st.queueHigh[st.queueHigh.size - 1]'(by omega) < st.inQueue.size then
                  st.inQueue.set (st.queueHigh[st.queueHigh.size - 1]'(by omega)) 0 hid
                else st.inQueue }
            pending hback (fun fuel' st' pend' hlt => hrec fuel' st' pend' (Nat.lt_trans hlt (Nat.lt_succ_self f)))
          simpa [packDrainOut] using hsub
      · simp only [hq, ↓reduceDIte, ↓reduceIte]
        by_cases hql : st.queueLow.size > 0
        · simp only [hql, ↓reduceDIte, ↓reduceIte]
          have hidx : st.queueLow[st.queueLow.size - 1]! =
              st.queueLow[st.queueLow.size - 1]'(by omega) :=
            getElem!_pos st.queueLow (st.queueLow.size - 1) (by omega)
          rw [hidx]
          have hiq_eq : (setInQueue { st with queueLow := st.queueLow.pop }
                (st.queueLow[st.queueLow.size - 1]'(by omega)) 0) =
              { st with
                queueLow := st.queueLow.pop
                inQueue :=
                  if hid : st.queueLow[st.queueLow.size - 1]'(by omega) < st.inQueue.size then
                    st.inQueue.set (st.queueLow[st.queueLow.size - 1]'(by omega)) 0 hid
                  else st.inQueue } := by
            unfold setInQueue
            by_cases hid : st.queueLow[st.queueLow.size - 1]'(by omega) < st.inQueue.size
            · simp [hid, byteArray_set!_eq_set hid]
            · simp [hid]
          rw [hiq_eq]
          dsimp only
          by_cases hp : st.queueLow[st.queueLow.size - 1]'(by omega) < st.props.size
          · simp only [hp, ↓reduceDIte, Array.getElem?_eq_getElem hp]
            cases hrun : (st.props[st.queueLow[st.queueLow.size - 1]'(by omega)]'hp).run
                { doms := st.doms, level := st.level } with
            | fix =>
                dsimp only
                have hsub := ih
                  { st with
                    queueLow := st.queueLow.pop
                    inQueue :=
                      if hid : st.queueLow[st.queueLow.size - 1]'(by omega) < st.inQueue.size then
                        st.inQueue.set (st.queueLow[st.queueLow.size - 1]'(by omega)) 0 hid
                      else st.inQueue }
                  pending hback (fun fuel' st' pend' hlt => hrec fuel' st' pend' (Nat.lt_trans hlt (Nat.lt_succ_self f)))
                simpa [packDrainOut] using hsub
            | conflict ec =>
                dsimp only
                rfl
            | prune ps =>
                dsimp only
                rw [pushPropPrunes_eq_go]
                dsimp only
                have hstep := hrec f
                  { st with
                    queueLow := st.queueLow.pop
                    inQueue :=
                      if hid : st.queueLow[st.queueLow.size - 1]'(by omega) < st.inQueue.size then
                        st.inQueue.set (st.queueLow[st.queueLow.size - 1]'(by omega)) 0 hid
                      else st.inQueue
                    reasons := (pushPropPrunesGo ps 0 st.reasons pending).1 }
                  (pushPropPrunesGo ps 0 st.reasons pending).2 (Nat.lt_succ_self f)
                simpa [packDrainOut] using hstep
          · simp only [hp, ↓reduceDIte, Array.getElem?_eq_none (Nat.le_of_not_lt hp)]
            have hsub := ih
              { st with
                queueLow := st.queueLow.pop
                inQueue :=
                  if hid : st.queueLow[st.queueLow.size - 1]'(by omega) < st.inQueue.size then
                    st.inQueue.set (st.queueLow[st.queueLow.size - 1]'(by omega)) 0 hid
                  else st.inQueue }
              pending hback (fun fuel' st' pend' hlt => hrec fuel' st' pend' (Nat.lt_trans hlt (Nat.lt_succ_self f)))
            simpa [packDrainOut] using hsub
        · simp only [hql, ↓reduceDIte, ↓reduceIte]

private theorem drain_eq_packDrainOut (p : CompiledProblem DomConstraint) (T : LitTable) :
    ∀ (fuel : Nat) (st : EngineState p T) (pending : Array Pending),
      drain p T st pending fuel =
        packDrainOut st
          (drainLoopFast p T st.props st.subs st.level
            st.table.lits st.table.lookup st.table.neg st.table.boolIdx
            st.doms st.trail st.changeIndex st.db st.reasons st.reasonCap
            st.queueHigh st.queueLow st.inQueue st.stats.propagations pending fuel) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih_strong =>
      cases fuel with
      | zero =>
          intro st pending
          rw [drain, drainLoopFast]
          rfl
      | succ f =>
          have ih : ∀ (st : EngineState p T) (pending : Array Pending),
              drain p T st pending f =
                packDrainOut st
                  (drainLoopFast p T st.props st.subs st.level
                    st.table.lits st.table.lookup st.table.neg st.table.boolIdx
                    st.doms st.trail st.changeIndex st.db st.reasons st.reasonCap
                    st.queueHigh st.queueLow st.inQueue st.stats.propagations pending f) :=
            fun st' pend' => ih_strong f (Nat.lt_succ_self f) st' pend'
          intro st pending
          rw [drainLoopFast]
          cases hback : pending.back? with
      | some item =>
          unfold drain
          rw [hback]
          unfold insertPending
          dsimp only
          have hc2 := DomC.evalLitCode_eq_two_iff (st.doms.getD item.lit.slot DomC.empty) item.lit.lit
          have hc1 := DomC.evalLitCode_eq_one_iff (st.doms.getD item.lit.slot DomC.empty) item.lit.lit
          have htri : (st.doms.getD item.lit.slot DomC.empty).evalLit item.lit.lit = some true ∨
              (st.doms.getD item.lit.slot DomC.empty).evalLit item.lit.lit = some false ∨
              (st.doms.getD item.lit.slot DomC.empty).evalLit item.lit.lit = none := by
            cases (st.doms.getD item.lit.slot DomC.empty).evalLit item.lit.lit with
            | none => exact Or.inr (Or.inr rfl)
            | some b =>
                cases b with
                | false => exact Or.inr (Or.inl rfl)
                | true => exact Or.inl rfl
          rcases htri with hev | hev | hev
          · have h2t : ((st.doms.getD item.lit.slot DomC.empty).evalLitCode item.lit.lit == 2) = true :=
              hc2.mpr hev
            simp only [hev, h2t, ↓reduceIte]
            rw [ih]
            rfl
          · have h2f : ((st.doms.getD item.lit.slot DomC.empty).evalLitCode item.lit.lit == 2) = false := by
              cases h : ((st.doms.getD item.lit.slot DomC.empty).evalLitCode item.lit.lit == 2)
              · rfl
              · have := hc2.mp h; rw [hev] at this; cases this
            have h1t : ((st.doms.getD item.lit.slot DomC.empty).evalLitCode item.lit.lit == 1) = true :=
              hc1.mpr hev
            simp only [hev, h2f, h1t, Bool.false_eq_true, ↓reduceIte]
            cases hrc : reasonClauseRaw st.db st.reasons item.reason with
            | none =>
                have hrc' : reasonClause? st item.reason = none := hrc
                rw [hrc']; rfl
            | some ec =>
                have hrc' : reasonClause? st item.reason = some ec := hrc
                rw [hrc']; rfl
          · have h2f : ((st.doms.getD item.lit.slot DomC.empty).evalLitCode item.lit.lit == 2) = false := by
              cases h : ((st.doms.getD item.lit.slot DomC.empty).evalLitCode item.lit.lit == 2)
              · rfl
              · have := hc2.mp h; rw [hev] at this; cases this
            have h1f : ((st.doms.getD item.lit.slot DomC.empty).evalLitCode item.lit.lit == 1) = false := by
              cases h : ((st.doms.getD item.lit.slot DomC.empty).evalLitCode item.lit.lit == 1)
              · rfl
              · have := hc1.mp h; rw [hev] at this; cases this
            simp only [hev, h2f, h1f, Bool.false_eq_true, ↓reduceIte]
            by_cases hemp : ((st.doms.getD item.lit.slot DomC.empty).applyLit item.lit.lit).isEmpty = true
            · simp only [hemp, ↓reduceIte]
              cases hrc : reasonClauseRaw st.db st.reasons item.reason with
              | none =>
                  have hrc' : reasonClause? st item.reason = none := hrc
                  rw [hrc']; rfl
              | some ec =>
                  have hrc' : reasonClause? st item.reason = some ec := hrc
                  rw [hrc']; rfl
            · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
              rw [withInternPack_eq st.table item.lit]
              unfold canonPack
              dsimp only
              obtain ⟨l, tab', hpk⟩ : ∃ l tab', st.table.internPack item.lit = (l, tab') :=
                ⟨_, _, rfl⟩
              simp only [hpk]
              rw [trailPush_eq_fast]
              unfold trailPushFast
              dsimp only
              rw [emitSlot_eq_Q]
              unfold canonNegLit
              dsimp only
              rw [withInternNeg_eq tab' l]
              have hlit : (tab'.internNeg l).1.lit = l.lit.negate :=
                LitTable.internNeg_fst_lit tab' l
              obtain ⟨nl, tab'', hneg⟩ : ∃ nl tab'', tab'.internNeg l = (nl, tab'') :=
                ⟨_, _, rfl⟩
              rw [hneg] at hlit
              cases nl with
              | mk nj nlit =>
                  dsimp only at hlit ⊢
                  subst hlit
                  simp only [hneg]
                  have hdomSet : (if hslot : item.lit.slot < st.doms.size then
                      st.doms.set item.lit.slot ((st.doms.getD item.lit.slot DomC.empty).applyLit item.lit.lit) hslot
                    else st.doms) =
                      st.doms.set! item.lit.slot ((st.doms.getD item.lit.slot DomC.empty).applyLit item.lit.lit) := by
                    rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds]
                  rw [hdomSet]
                  by_cases hnj : nj < st.db.watch.size
                  · simp only [hnj, ↓reduceDIte]
                    by_cases hwemp : (st.db.watch[nj]'hnj).isEmpty = true
                    · simp only [hwemp, ↓reduceIte]
                      rw [ClauseDB.propagateLiteral_of_isEmpty st.db _ ⟨nj, l.lit.negate⟩ hnj hwemp]
                      dsimp only
                      rw [ih]
                      rfl
                    · simp only [hwemp, Bool.false_eq_true, ↓reduceIte]
                      cases st.db.propagateLiteral p T
                          (st.doms.set! item.lit.slot ((st.doms.getD item.lit.slot DomC.empty).applyLit item.lit.lit))
                          ⟨nj, l.lit.negate⟩ with
                      | mk db' out =>
                          cases out with
                          | none =>
                              dsimp only
                              rw [ih]
                              rfl
                          | conflict ec id =>
                              rfl
                          | prune ps =>
                              dsimp only
                              rw [ih]
                              rfl
                  · simp only [hnj, ↓reduceDIte]
                    rw [ClauseDB.propagateLiteral_of_not_lt st.db _ ⟨nj, l.lit.negate⟩ hnj]
                    dsimp only
                    rw [ih]
                    rfl
      | none =>
          have hrec : ∀ (fuel' : Nat) (st' : EngineState p T) (pend' : Array Pending), fuel' < f + 1 →
              drain p T st' pend' fuel' =
                packDrainOut st'
                  (drainLoopFast p T st'.props st'.subs st'.level
                    st'.table.lits st'.table.lookup st'.table.neg st'.table.boolIdx
                    st'.doms st'.trail st'.changeIndex st'.db st'.reasons st'.reasonCap
                    st'.queueHigh st'.queueLow st'.inQueue st'.stats.propagations pend' fuel') :=
            fun fuel' st' pend' hlt => ih_strong fuel' hlt st' pend'
          by_cases hemp : (st.queueHigh.size == 0 && st.queueLow.size == 0) = true
          · simp only [hemp, ↓reduceIte]
            have hq0 : ¬ st.queueHigh.size > 0 := by
              simp only [Bool.and_eq_true, beq_iff_eq] at hemp; omega
            have hql0 : ¬ st.queueLow.size > 0 := by
              simp only [Bool.and_eq_true, beq_iff_eq] at hemp; omega
            unfold drain
            rw [hback]
            simp [hq0, hql0, packDrainOut]
          · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
            rw [drain_empty_eq_propsFast p T (f + 1) st pending hback hrec]
            cases drainPropsFast p T st.props { doms := st.doms, level := st.level }
                st.queueHigh st.queueLow st.inQueue (f + 1) <;> rfl

/-- Runtime twin of `drain`: destructures `EngineState` and `LitTable` once,
runs `drainLoopFast` on unpacked registers, and repacks once on exit. -/
def drainFast (p : CompiledProblem DomConstraint) (T : LitTable)
    (st : EngineState p T) (pending : Array Pending) (fuel : Nat) : PRes p T :=
  match st with
  | ⟨⟨lits, lookup, neg, boolIdx⟩, doms, trail, levelStart, level, changeIndex, db, reasons,
      reasonCap, props, subs, queueHigh, queueLow, inQueue, activity, activityInc, activityHeap,
      phases, restarts, lastRestartConflict, nextReduce, slotWeight, stats⟩ =>
      let out :=
        drainLoopFast p T props subs level lits lookup neg boolIdx doms trail changeIndex db reasons
          reasonCap queueHigh queueLow inQueue stats.propagations pending fuel
      { st := ⟨out.table, out.doms, out.trail, levelStart, level, out.changeIndex,
          out.db, out.reasons, out.reasonCap, props, subs, out.queueHigh, out.queueLow,
          out.inQueue, activity, activityInc, activityHeap, phases, restarts,
          lastRestartConflict, nextReduce, slotWeight,
          { stats with propagations := out.propagations }⟩
        conflict := out.conflict
        fuel := out.fuel
        failed := out.failed }

@[csimp] theorem drain_eq_fast : @drain = @drainFast := by
  funext p T st pending fuel
  rw [drain_eq_packDrainOut]
  cases st with
  | mk tab => cases tab; rfl

end LeanFzn.Engine
