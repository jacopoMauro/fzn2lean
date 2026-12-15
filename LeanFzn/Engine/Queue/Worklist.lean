/-
Purpose: Event subscriptions, worklist registration and enqueue operations.
Dependencies: LeanFzn.Engine.Queue.Types
DAG: Definitions/specifications -> queue proofs -> compatibility Engine.Queue.
-/
import LeanFzn.Engine.Queue.Types

open LeanFzn LeanFzn.Compiler LeanFzn.Semantics LeanFzn.Solver.Core
open LeanFzn.Solver.Propagation
open LeanFzn.Solver.Propagation.DomainFiltering

namespace LeanFzn.Engine

/-- Grow the subscription array to at least `n` rows. -/
def ensureSubs (st : EngineState p T) (n : Nat) : EngineState p T :=
  if st.subs.size < n then
    { st with subs := st.subs ++ Array.replicate (n - st.subs.size) #[] }
  else st

/-- Grow the `inQueue` byte array to at least `n` bytes. -/
def ensureInQueue (st : EngineState p T) (n : Nat) : EngineState p T :=
  let rec go (b : ByteArray) : ByteArray :=
    if b.size < n then go (b.push 0) else b
  termination_by n - b.size
  { st with inQueue := go st.inQueue }

/-- Priority class of a registered propagator: small constraints (up to 16
variables, e.g. binary/ternary reified and small linear/clause props) first,
wider global/sum constraints second so wide sums settle after small waves.
This is a performance choice only. -/
@[inline] def propIsHigh (pr : PropV2 p T) : Bool := pr.vars.size ≤ 16

/-- Set one `inQueue` byte, if the slot exists. -/
def setInQueue (st : EngineState p T) (id : Nat) (v : UInt8) : EngineState p T :=
  if id < st.inQueue.size then { st with inQueue := st.inQueue.set! id v } else st

/-- Enqueue a propagator unless it is already pending. -/
def enqueueProp (st : EngineState p T) (id : Nat) : EngineState p T :=
  if h : id < st.props.size then
    let pr := st.props[id]
    let st := ensureInQueue st (id + 1)
    if st.inQueue.get! id == 0 then
      if propIsHigh pr then
        { st with
          queueHigh := st.queueHigh.push id
          inQueue := st.inQueue.set! id 1 }
      else
        { st with
          queueLow := st.queueLow.push id
          inQueue := st.inQueue.set! id 2 }
    else st
  else st

/-- Enqueue the subscribers of `(slot, kind)`. -/
def enqueueSubs (st : EngineState p T) (s : Slot) (k : EventKind) : EngineState p T :=
  let idx := s * 3 + k.toNat
  if h : idx < st.subs.size then
    (st.subs[idx]).foldl (fun st id => enqueueProp st id) st
  else st

/-- Did a bound change between two domains? -/
def boundsChanged (a b : DomC) : Bool :=
  a.lo? != b.lo? || a.hi? != b.hi?

/-- Emit the monotone event triple of §6: always `domain`, plus `bounds`
when a bound moved, plus `fix` when the domain just became a singleton. -/
def emitSlot (st : EngineState p T) (s : Slot) (old new : DomC) : EngineState p T :=
  if old == new then st
  else
    let st := enqueueSubs st s .domain
    let st := if boundsChanged old new then enqueueSubs st s .bounds else st
    if !old.isFixed && new.isFixed then enqueueSubs st s .fix else st

/-- Register every propagator in `state.props` into `state.subs`. -/
def registerProps (st : EngineState p T) : EngineState p T :=
  let rec go (n : Nat) (id : Nat) (st : EngineState p T) : EngineState p T :=
    if h : id < n then
      match st.props[id]? with
      | some pr =>
        let st := pr.events.foldl (fun st (s, k) =>
          let idx := s * 3 + k.toNat
          let st := ensureSubs st (idx + 1)
          let lst := st.subs.getD idx #[]
          { st with subs := st.subs.set! idx (lst.push id) }) st
        go n (id + 1) st
      | none => st
    else st
  termination_by n - id
  decreasing_by omega
  go st.props.size 0 st

/-! ### Compiled form of `registerProps`

`registerProps` reads a subscriber list with `getD` and writes back the
pushed copy, so the list is shared while it is pushed and every push
copies it: quadratic in the length of one slot's list (a pinned slot
shared by a million rows).  The twin pushes through `Array.modify`, which
moves the list out first.  `registerProps_eq_fast` proves the two equal and
`@[csimp]` runs the twin. -/

/-- One subscription step of `registerProps`, pushing in place. -/
def registerStepFast (id : Nat) (st : EngineState p T) (e : Slot × EventKind) :
    EngineState p T :=
  let idx := e.1 * 3 + e.2.toNat
  let st := ensureSubs st (idx + 1)
  { st with subs := st.subs.modify idx (·.push id) }

/-- Geometric-growth subscriber table resize via `Array.push`, avoiding
O(N²) exact-size `Array.append` reallocation during registration. -/
private def ensureSubsPushGo (n : Nat) (subs : Array (Array PropId)) :
    Array (Array PropId) :=
  if subs.size < n then ensureSubsPushGo n (subs.push #[]) else subs
termination_by n - subs.size
decreasing_by simp; omega

private theorem ensureSubsPushGo_eq (n : Nat) :
    ∀ (k : Nat) (subs : Array (Array PropId)), n - subs.size = k →
      ensureSubsPushGo n subs =
        if subs.size < n then subs ++ Array.replicate (n - subs.size) #[] else subs := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro subs hk
      rw [ensureSubsPushGo.eq_1]
      by_cases hlt : subs.size < n
      · simp only [hlt, ↓reduceIte]
        have hrec := ih (n - (subs.push #[]).size) (by simp; omega) (subs.push #[]) rfl
        rw [hrec]
        apply Array.toList_inj.mp
        by_cases hlt2 : (subs.push #[]).size < n
        · rw [ite_eq_left hlt2]
          simp only [Array.toList_append, Array.toList_push, Array.toList_replicate, Array.size_push]
          have hsub : n - subs.size = (n - (subs.size + 1)) + 1 := by simp at hlt2; omega
          rw [hsub, List.replicate_succ, List.append_assoc, List.singleton_append]
        · rw [ite_eq_right hlt2]
          simp only [Array.size_push] at hlt2
          simp only [Array.toList_append, Array.toList_push, Array.toList_replicate]
          have hsub : n - subs.size = 1 := by omega
          rw [hsub, List.replicate_one]
      · simp only [hlt, ↓reduceIte]

private def registerEventsArrGo (id : Nat) (events : Array (Slot × EventKind))
    (j : Nat) (subs : Array (Array PropId)) : Array (Array PropId) :=
  if hj : j < events.size then
    let e := events[j]
    let idx := e.1 * 3 + e.2.toNat
    let subs := ensureSubsPushGo (idx + 1) subs
    registerEventsArrGo id events (j + 1) (subs.modify idx (·.push id))
  else subs
termination_by events.size - j
decreasing_by omega

def registerPropsArrGo (props : Array (PropV2 p T)) (id : Nat)
    (subs : Array (Array PropId)) : Array (Array PropId) :=
  if hi : id < props.size then
    registerPropsArrGo props (id + 1) (registerEventsArrGo id props[id].events 0 subs)
  else subs
termination_by props.size - id
decreasing_by omega

/-- `registerProps` with unpacked `subs`, pre-allocated capacity, geometric push
growth, and in-place `Array.modify`. -/
def registerPropsFast (st : EngineState p T) : EngineState p T :=
  match st with
  | ⟨table, doms, trail, levelStart, level, changeIndex, db, reasons, reasonCap, props,
      subs, queueHigh, queueLow, inQueue, activity, activityInc, activityHeap, phases,
      restarts, lastRestartConflict, nextReduce, slotWeight, stats⟩ =>
      let subs0 := if subs.isEmpty then Array.mkEmpty (doms.size * 3) else subs
      let subs' := registerPropsArrGo props 0 subs0
      ⟨table, doms, trail, levelStart, level, changeIndex, db, reasons, reasonCap, props,
        subs', queueHigh, queueLow, inQueue, activity, activityInc, activityHeap, phases,
        restarts, lastRestartConflict, nextReduce, slotWeight, stats⟩

theorem array_modify_eq_set! {α : Type} [Inhabited α] (a : Array α) (i : Nat)
    (f : α → α) : a.modify i f = a.set! i (f (a.getD i default)) := by
  apply Array.ext_getElem?
  intro j
  rw [Array.getElem?_modify, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i < a.size
    · simp [hi, Array.getD_eq_getD_getElem?]
    · simp [hi, Array.getElem?_eq_none (Nat.le_of_not_lt hi)]
  · simp [hij]

theorem registerStepFast_eq (id : Nat) (st : EngineState p T) (e : Slot × EventKind) :
    registerStepFast id st e =
      (let idx := e.1 * 3 + e.2.toNat
       let st := ensureSubs st (idx + 1)
       let lst := st.subs.getD idx #[]
       { st with subs := st.subs.set! idx (lst.push id) }) := by
  simp only [registerStepFast, array_modify_eq_set!]
  rfl

private theorem registerEventsArrGo_eq (id : Nat) (events : Array (Slot × EventKind)) :
    ∀ (k j : Nat) (st : EngineState p T), events.size - j = k →
      (events.toList.drop j).foldl (fun st (e : Slot × EventKind) =>
        let idx := e.1 * 3 + e.2.toNat
        let st := ensureSubs st (idx + 1)
        let lst := st.subs.getD idx #[]
        { st with subs := st.subs.set! idx (lst.push id) }) st =
      { st with subs := registerEventsArrGo id events j st.subs } := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro j st hk
      rw [registerEventsArrGo.eq_1]
      by_cases hj : j < events.size
      · simp only [hj, ↓reduceDIte]
        have hdrop : events.toList.drop j = events[j] :: events.toList.drop (j + 1) := by
          rw [List.drop_eq_getElem_cons (by simpa using hj)]; simp
        rw [hdrop, List.foldl_cons]
        have hstep :
            (let idx := (events[j]'hj).1 * 3 + (events[j]'hj).2.toNat
             let st' := ensureSubs st (idx + 1)
             let lst := st'.subs.getD idx #[]
             { st' with subs := st'.subs.set! idx (lst.push id) }) =
            { st with
              subs := (ensureSubsPushGo ((events[j]'hj).1 * 3 + (events[j]'hj).2.toNat + 1)
                st.subs).modify ((events[j]'hj).1 * 3 + (events[j]'hj).2.toNat) (·.push id) } := by
          dsimp only
          rw [ensureSubsPushGo_eq _ _ _ rfl, array_modify_eq_set!]
          unfold ensureSubs
          split <;> rfl
        rw [hstep]
        exact ih (events.size - (j + 1)) (by omega) (j + 1) _ rfl
      · simp only [hj, ↓reduceDIte]
        rw [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt hj), List.foldl_nil]

theorem registerPropsArrGo_eq :
    ∀ (k id : Nat) (st : EngineState p T), st.props.size - id = k →
      registerProps.go st.props.size id st =
        { st with subs := registerPropsArrGo st.props id st.subs } := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro id st hk
      rw [registerProps.go.eq_def, registerPropsArrGo.eq_1]
      by_cases hid : id < st.props.size
      · simp only [hid, ↓reduceDIte, Array.getElem?_eq_getElem hid]
        have hev :
            st.props[id].events.foldl (fun st (x : Slot × EventKind) =>
              let idx := x.1 * 3 + x.2.toNat
              let st := ensureSubs st (idx + 1)
              let lst := st.subs.getD idx #[]
              { st with subs := st.subs.set! idx (lst.push id) }) st =
            { st with subs := registerEventsArrGo id st.props[id].events 0 st.subs } := by
          rw [← Array.foldl_toList]
          simpa using registerEventsArrGo_eq id st.props[id].events st.props[id].events.size 0 st (by omega)
        rw [hev]
        exact ih (st.props.size - (id + 1)) (by omega) (id + 1)
          { st with subs := registerEventsArrGo id st.props[id].events 0 st.subs } rfl
      · simp only [hid, ↓reduceDIte]

@[csimp] theorem registerProps_eq_fast :
    @registerProps = @registerPropsFast := by
  funext p T st
  unfold registerProps
  rw [registerPropsArrGo_eq st.props.size 0 st (by omega)]
  cases st with
  | mk table doms trail levelStart level changeIndex db reasons reasonCap props
      subs queueHigh queueLow inQueue activity activityInc activityHeap phases
      restarts lastRestartConflict nextReduce slotWeight stats =>
      unfold registerPropsFast
      dsimp only
      have hsub0 : (if subs.isEmpty then Array.mkEmpty (doms.size * 3) else subs) = subs := by
        by_cases he : subs.isEmpty = true
        · rw [ite_eq_left he]
          apply Array.toList_inj.mp
          rw [Array.isEmpty_iff_size_eq_zero, ← Array.length_toList, List.length_eq_zero_iff] at he
          rw [he]; rfl
        · rw [ite_eq_right he]
      rw [hsub0]

/-! ### Unpacked queue-triple runtime twins (`S1`)

`enqueueProp`, `enqueueSubs`, and `emitSlot` thread the 23-field `EngineState`
through every subscriber step, causing 44 `lean_inc`/`lean_dec` reference-count
operations per subscriber and calling `ensureInQueue` out-of-line even when
`inQueue` is already sized.  The helpers below unpack `(queueHigh, queueLow,
inQueue)` once, check `id < iq.size && iq[id] == 0` before touching `props[id]`
or growing `inQueue`, and thread only the three queue registers through the
subscriber loop. -/

/-- Grow a `ByteArray` to at least `n` bytes, identical to `ensureInQueue.go`. -/
private def ensureBytesGo (n : Nat) (b : ByteArray) : ByteArray :=
  if b.size < n then ensureBytesGo n (b.push 0) else b
termination_by n - b.size

private theorem ensureBytesGo_eq (n : Nat) (b : ByteArray) :
    ensureBytesGo n b = ensureInQueue.go n b := by
  induction h : n - b.size using Nat.strongRecOn generalizing b with
  | ind k ih =>
      rw [ensureBytesGo.eq_1, ensureInQueue.go.eq_1]
      by_cases hlt : b.size < n
      · simp only [hlt, ↓reduceIte]
        exact ih (n - (b.push 0).size) (by simp [ByteArray.size_push]; omega) (b.push 0) rfl
      · simp only [hlt, ↓reduceIte]

private theorem ensureBytesGo_of_le {n : Nat} {b : ByteArray} (h : n ≤ b.size) :
    ensureBytesGo n b = b := by
  rw [ensureBytesGo.eq_1]
  have hlt : ¬ b.size < n := by omega
  simp only [hlt, ↓reduceIte]

private theorem byteArray_get!_eq_getElem {b : ByteArray} {i : Nat} (h : i < b.size) :
    b.get! i = b[i] := by
  simp [ByteArray.get!, h]; rfl

theorem byteArray_set!_eq_set {b : ByteArray} {i : Nat} {v : UInt8} (h : i < b.size) :
    b.set! i v = b.set i v h := by
  cases b with
  | mk data =>
      simp only [ByteArray.set!, ByteArray.set]
      simp only [ByteArray.size] at h
      congr 1
      rw [Array.set!_eq_setIfInBounds]
      unfold Array.setIfInBounds
      rw [dite_eq_left h]

/-- Unpacked single-propagator enqueue on `(qh, ql, iq)`.  Checks `iq[id] == 0`
before touching `props[id]` or growing `iq`. -/
@[inline] def enqueuePropQ (props : Array (PropV2 p T)) (id : Nat)
    (qh ql : Array PropId) (iq : ByteArray) :
    Array PropId × Array PropId × ByteArray :=
  if h1 : id < props.size then
    if h2 : id < iq.size then
      if iq[id] == 0 then
        if propIsHigh props[id] then
          (qh.push id, ql, iq.set id 1 h2)
        else
          (qh, ql.push id, iq.set id 2 h2)
      else (qh, ql, iq)
    else
      let iq' := ensureBytesGo (id + 1) iq
      if iq'.get! id == 0 then
        if propIsHigh props[id] then
          (qh.push id, ql, iq'.set! id 1)
        else
          (qh, ql.push id, iq'.set! id 2)
      else (qh, ql, iq')
  else (qh, ql, iq)

theorem enqueueProp_eq_Q (st : EngineState p T) (id : Nat) :
    enqueueProp st id =
      let r := enqueuePropQ st.props id st.queueHigh st.queueLow st.inQueue
      { st with queueHigh := r.1, queueLow := r.2.1, inQueue := r.2.2 } := by
  unfold enqueueProp enqueuePropQ ensureInQueue
  by_cases h1 : id < st.props.size
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : id < st.inQueue.size
    · have hgo : ensureInQueue.go (id + 1) st.inQueue = st.inQueue := by
        rw [← ensureBytesGo_eq, ensureBytesGo_of_le (by omega)]
      simp only [h2, ↓reduceDIte, hgo, byteArray_get!_eq_getElem h2, byteArray_set!_eq_set h2]
      split
      · split <;> rfl
      · rfl
    · simp only [h2, ↓reduceDIte, ← ensureBytesGo_eq]
      split
      · split <;> rfl
      · rfl
  · simp only [h1, ↓reduceDIte]

/-- Tail-recursive subscriber loop over `ids[i..)` updating `(qh, ql, iq)` in
place without touching `EngineState`. -/
def enqueueSubsQGo (props : Array (PropV2 p T)) (ids : Array PropId)
    (i : Nat) (qh ql : Array PropId) (iq : ByteArray) :
    Array PropId × Array PropId × ByteArray :=
  if h : i < ids.size then
    let id := ids[i]
    if h1 : id < props.size then
      if h2 : id < iq.size then
        if iq[id] == 0 then
          if propIsHigh props[id] then
            enqueueSubsQGo props ids (i + 1) (qh.push id) ql (iq.set id 1 h2)
          else
            enqueueSubsQGo props ids (i + 1) qh (ql.push id) (iq.set id 2 h2)
        else enqueueSubsQGo props ids (i + 1) qh ql iq
      else
        let iq' := ensureBytesGo (id + 1) iq
        if iq'.get! id == 0 then
          if propIsHigh props[id] then
            enqueueSubsQGo props ids (i + 1) (qh.push id) ql (iq'.set! id 1)
          else
            enqueueSubsQGo props ids (i + 1) qh (ql.push id) (iq'.set! id 2)
        else enqueueSubsQGo props ids (i + 1) qh ql iq'
    else enqueueSubsQGo props ids (i + 1) qh ql iq
  else (qh, ql, iq)
termination_by ids.size - i
decreasing_by all_goals omega

private theorem enqueueSubsQGo_step (props : Array (PropV2 p T)) (ids : Array PropId)
    {i : Nat} (hi : i < ids.size) (qh ql : Array PropId) (iq : ByteArray) :
    enqueueSubsQGo props ids i qh ql iq =
      let r := enqueuePropQ props ids[i] qh ql iq
      enqueueSubsQGo props ids (i + 1) r.1 r.2.1 r.2.2 := by
  rw [enqueueSubsQGo.eq_1]
  simp only [hi, ↓reduceDIte, enqueuePropQ]
  by_cases h1 : ids[i] < props.size
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : ids[i] < iq.size
    · simp only [h2, ↓reduceDIte]
      by_cases h0 : (iq[ids[i]] == 0) = true
      · simp only [h0, ↓reduceIte]
        by_cases hp : propIsHigh props[ids[i]] = true <;> simp [hp]
      · simp [h0]
    · simp only [h2, ↓reduceDIte]
      by_cases h0 : ((ensureBytesGo (ids[i] + 1) iq).get! ids[i] == 0) = true
      · simp only [h0, ↓reduceIte]
        by_cases hp : propIsHigh props[ids[i]] = true <;> simp [hp]
      · simp [h0]
  · simp [h1]

private theorem foldl_enqueueProp_drop (ids : Array PropId) :
    ∀ (k i : Nat) (st : EngineState p T), ids.size - i = k →
      (ids.toList.drop i).foldl (fun st id => enqueueProp st id) st =
        let r := enqueueSubsQGo st.props ids i st.queueHigh st.queueLow st.inQueue
        { st with queueHigh := r.1, queueLow := r.2.1, inQueue := r.2.2 } := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro i st hk
      by_cases hi : i < ids.size
      · have hdrop : ids.toList.drop i = ids[i] :: ids.toList.drop (i + 1) := by
          rw [List.drop_eq_getElem_cons (by simpa using hi)]
          simp
        rw [hdrop, List.foldl_cons, enqueueSubsQGo_step st.props ids hi]
        rw [ih (ids.size - (i + 1)) (by omega) (i + 1) (enqueueProp st ids[i]) rfl]
        rw [enqueueProp_eq_Q st ids[i]]
      · have hdrop : ids.toList.drop i = [] :=
          List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt hi)
        rw [hdrop, List.foldl_nil, enqueueSubsQGo.eq_1]
        simp [hi]

/-- Unpacked subscriber enqueue for `(s, k)`, short-circuiting empty
subscriber rows without calling `enqueueSubsQGo` or allocating a return tuple. -/
@[inline] def enqueueSubsQ (props : Array (PropV2 p T)) (subs : Array (Array PropId))
    (s : Slot) (k : EventKind) (qh ql : Array PropId) (iq : ByteArray) :
    Array PropId × Array PropId × ByteArray :=
  let idx := s * 3 + k.toNat
  if h : idx < subs.size then
    let ids := subs[idx]
    if ids.size == 0 then (qh, ql, iq)
    else enqueueSubsQGo props ids 0 qh ql iq
  else (qh, ql, iq)

theorem enqueueSubs_eq_Q (st : EngineState p T) (s : Slot) (k : EventKind) :
    enqueueSubs st s k =
      let r := enqueueSubsQ st.props st.subs s k st.queueHigh st.queueLow st.inQueue
      { st with queueHigh := r.1, queueLow := r.2.1, inQueue := r.2.2 } := by
  unfold enqueueSubs enqueueSubsQ
  dsimp only
  split
  · rename_i h
    rw [← Array.foldl_toList]
    have hgo := foldl_enqueueProp_drop (st.subs[s * 3 + k.toNat]) (st.subs[s * 3 + k.toNat]).size 0 st (by omega)
    by_cases hz : (st.subs[s * 3 + k.toNat].size == 0) = true
    · simp only [hz, ↓reduceIte]
      have hsz : st.subs[s * 3 + k.toNat].size = 0 := beq_iff_eq.mp hz
      have hnil : st.subs[s * 3 + k.toNat].toList = [] :=
        List.length_eq_zero_iff.mp (by rw [Array.length_toList]; exact hsz)
      rw [hnil, List.foldl_nil]
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      simpa using hgo
  · rfl

/-- Zero-allocation bounds-change check for `.bool`, `.bounds`, and single-word
`.bitset` domains, falling back to `lo?`/`hi?` for other representations. -/
@[inline] def boundsChangedFast (a b : DomC) : Bool :=
  match a, b with
  | .bool ba, .bool bb => (ba &&& 3) != (bb &&& 3)
  | .bounds lo1 hi1, .bounds lo2 hi2 =>
      if hi1 < lo1 then !(hi2 < lo2)
      else if hi2 < lo2 then true
      else lo1 != lo2 || hi1 != hi2
  | .bitset lo1 w1, .bitset lo2 w2 =>
      if h1 : w1.size = 1 then
        if h2 : w2.size = 1 then
          let x1 := w1[0]'(by omega)
          let x2 := w2[0]'(by omega)
          if x1 == 0 then x2 != 0
          else if x2 == 0 then true
          else if lo1 == lo2 then
            lowestBit x1 != lowestBit x2 || highestBit x1 != highestBit x2
          else
            lo1 + ((lowestBit x1 : Nat) : Int) != lo2 + ((lowestBit x2 : Nat) : Int) ||
            lo1 + ((highestBit x1 : Nat) : Int) != lo2 + ((highestBit x2 : Nat) : Int)
        else a.lo? != b.lo? || a.hi? != b.hi?
      else a.lo? != b.lo? || a.hi? != b.hi?
  | a, b => a.lo? != b.lo? || a.hi? != b.hi?

private theorem u8_and_three_and (x mask : UInt8) (hm : mask &&& 3 = mask) :
    x &&& mask = (x &&& 3) &&& mask := by
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  have hmask : mask.toNat.testBit j = (mask.toNat.testBit j && (3 : UInt8).toNat.testBit j) := by
    have h := congrArg (fun u : UInt8 => u.toNat.testBit j) hm.symm
    simpa [UInt8.toNat_and, Nat.testBit_and] using h
  simp only [UInt8.toNat_and, Nat.testBit_and]
  cases hx : x.toNat.testBit j <;> cases h3 : (3 : UInt8).toNat.testBit j <;>
    cases hmj : mask.toNat.testBit j <;> simp_all

private theorem bool_bounds_eq (ba bb : UInt8) :
    ((DomC.bool ba).lo? != (DomC.bool bb).lo? || (DomC.bool ba).hi? != (DomC.bool bb).hi?) =
      ((ba &&& 3) != (bb &&& 3)) := by
  have h1a : (ba &&& 1) = ((ba &&& 3) &&& 1) := u8_and_three_and ba 1 (by decide)
  have h2a : (ba &&& 2) = ((ba &&& 3) &&& 2) := u8_and_three_and ba 2 (by decide)
  have h1b : (bb &&& 1) = ((bb &&& 3) &&& 1) := u8_and_three_and bb 1 (by decide)
  have h2b : (bb &&& 2) = ((bb &&& 3) &&& 2) := u8_and_three_and bb 2 (by decide)
  have hlt3 : ∀ x : UInt8, x &&& 3 = 0 ∨ x &&& 3 = 1 ∨ x &&& 3 = 2 ∨ x &&& 3 = 3 := by
    intro x
    have hlt : (x &&& 3).toNat < 4 := by
      rw [UInt8.toNat_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    rcases (show (x &&& 3).toNat = 0 ∨ (x &&& 3).toNat = 1 ∨ (x &&& 3).toNat = 2 ∨ (x &&& 3).toNat = 3 by omega) with h | h | h | h
    · left; exact UInt8.toNat_inj.mp h
    · right; left; exact UInt8.toNat_inj.mp h
    · right; right; left; exact UInt8.toNat_inj.mp h
    · right; right; right; exact UInt8.toNat_inj.mp h
  simp only [DomC.lo?, DomC.hi?, h1a, h2a, h1b, h2b]
  rcases hlt3 ba with ha | ha | ha | ha <;> rcases hlt3 bb with hb | hb | hb | hb <;>
    rw [ha, hb] <;> decide

theorem boundsChangedFast_eq (a b : DomC) :
    boundsChangedFast a b = boundsChanged a b := by
  unfold boundsChangedFast boundsChanged
  cases a with
  | bool ba =>
      cases b with
      | bool bb => exact (bool_bounds_eq ba bb).symm
      | _ => rfl
  | bounds lo1 hi1 =>
      cases b with
      | bounds lo2 hi2 =>
          simp only [DomC.lo?, DomC.hi?]
          by_cases h1 : hi1 < lo1 <;> by_cases h2 : hi2 < lo2
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
          · simp only [h1, h2, ↓reduceIte, bne]
            by_cases e1 : lo1 = lo2 <;> by_cases e2 : hi1 = hi2 <;> simp [e1, e2]
      | _ => rfl
  | bitset lo1 w1 =>
      cases b with
      | bitset lo2 w2 =>
          by_cases h1 : w1.size = 1
          · simp only [h1, ↓reduceDIte]
            by_cases h2 : w2.size = 1
            · simp only [h2, ↓reduceDIte]
              rw [← DomC.loFast_eq (.bitset lo1 w1), ← DomC.hiFast_eq (.bitset lo1 w1),
                  ← DomC.loFast_eq (.bitset lo2 w2), ← DomC.hiFast_eq (.bitset lo2 w2)]
              simp only [DomC.loFast, DomC.hiFast, h1, h2, ↓reduceDIte]
              by_cases hx1 : (w1[0]'(by omega) == 0) = true <;>
                by_cases hx2 : (w2[0]'(by omega) == 0) = true
              · simp [hx1, hx2, bne]
              · simp [hx1, hx2, bne]
              · simp [hx1, hx2, bne]
              · simp only [hx1, hx2, Bool.false_eq_true, ↓reduceIte]
                by_cases hlo : (lo1 == lo2) = true
                · simp only [hlo, ↓reduceIte]
                  have hloEq : lo1 = lo2 := beq_iff_eq.mp hlo
                  subst hloEq
                  have h1eq : (lo1 + ((lowestBit (w1[0]'(by omega)) : Nat) : Int) ==
                      lo1 + ((lowestBit (w2[0]'(by omega)) : Nat) : Int)) =
                      (lowestBit (w1[0]'(by omega)) == lowestBit (w2[0]'(by omega))) := by
                    by_cases he : lowestBit (w1[0]'(by omega)) = lowestBit (w2[0]'(by omega))
                    · simp [he]
                    · have hne : lo1 + ((lowestBit (w1[0]'(by omega)) : Nat) : Int) ≠
                          lo1 + ((lowestBit (w2[0]'(by omega)) : Nat) : Int) := by
                        intro h; apply he; omega
                      simp [beq_false_of_ne he, beq_false_of_ne hne]
                  have h2eq : (lo1 + ((highestBit (w1[0]'(by omega)) : Nat) : Int) ==
                      lo1 + ((highestBit (w2[0]'(by omega)) : Nat) : Int)) =
                      (highestBit (w1[0]'(by omega)) == highestBit (w2[0]'(by omega))) := by
                    by_cases he : highestBit (w1[0]'(by omega)) = highestBit (w2[0]'(by omega))
                    · simp [he]
                    · have hne : lo1 + ((highestBit (w1[0]'(by omega)) : Nat) : Int) ≠
                          lo1 + ((highestBit (w2[0]'(by omega)) : Nat) : Int) := by
                        intro h; apply he; omega
                      simp [beq_false_of_ne he, beq_false_of_ne hne]
                  simp [bne, h1eq, h2eq]
                · simp [hlo, bne]
            · simp [h2]
          · simp [h1]
      | _ => rfl
  | boundsHoles _ _ _ => rfl
  | sparse _ => rfl

/-- Unpacked `emitSlot`: threads `(qh, ql, iq)` across `.domain`, `.bounds`,
and `.fix` without touching `EngineState`. -/
@[inline] def emitSlotQ (props : Array (PropV2 p T)) (subs : Array (Array PropId))
    (s : Slot) (old new : DomC) (qh ql : Array PropId) (iq : ByteArray) :
    Array PropId × Array PropId × ByteArray :=
  if old == new then (qh, ql, iq)
  else
    let (qh, ql, iq) := enqueueSubsQ props subs s .domain qh ql iq
    let (qh, ql, iq) :=
      if boundsChangedFast old new then enqueueSubsQ props subs s .bounds qh ql iq
      else (qh, ql, iq)
    if !old.isFixed && new.isFixed then enqueueSubsQ props subs s .fix qh ql iq
    else (qh, ql, iq)

theorem emitSlot_eq_Q (st : EngineState p T) (s : Slot) (old new : DomC) :
    emitSlot st s old new =
      let r := emitSlotQ st.props st.subs s old new st.queueHigh st.queueLow st.inQueue
      { st with queueHigh := r.1, queueLow := r.2.1, inQueue := r.2.2 } := by
  unfold emitSlot emitSlotQ
  rw [boundsChangedFast_eq]
  by_cases heq : (old == new) = true
  · simp [heq]
  · simp only [heq, Bool.false_eq_true, ↓reduceIte]
    rw [enqueueSubs_eq_Q st s .domain]
    dsimp only
    by_cases hb : boundsChanged old new = true
    · simp only [hb, ↓reduceIte]
      rw [enqueueSubs_eq_Q _ s .bounds]
      dsimp only
      by_cases hf : (!old.isFixed && new.isFixed) = true
      · simp only [hf, ↓reduceIte]
        rw [enqueueSubs_eq_Q _ s .fix]
      · simp only [hf, Bool.false_eq_true, ↓reduceIte]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      by_cases hf : (!old.isFixed && new.isFixed) = true
      · simp only [hf, ↓reduceIte]
        rw [enqueueSubs_eq_Q _ s .fix]
      · simp only [hf, Bool.false_eq_true, ↓reduceIte]

/-- Unpacked initial-enqueue loop over `i .. props.size - 1`, avoiding
`List.range` and per-propagator `EngineState` repacks in `initStateCore`. -/
def enqueueAllPropsGo (props : Array (PropV2 p T)) (i : Nat)
    (qh ql : Array PropId) (iq : ByteArray) :
    Array PropId × Array PropId × ByteArray :=
  if h1 : i < props.size then
    if h2 : i < iq.size then
      if iq[i] == 0 then
        if propIsHigh props[i] then
          enqueueAllPropsGo props (i + 1) (qh.push i) ql (iq.set i 1 h2)
        else
          enqueueAllPropsGo props (i + 1) qh (ql.push i) (iq.set i 2 h2)
      else enqueueAllPropsGo props (i + 1) qh ql iq
    else
      let iq' := ensureBytesGo (i + 1) iq
      if iq'.get! i == 0 then
        if propIsHigh props[i] then
          enqueueAllPropsGo props (i + 1) (qh.push i) ql (iq'.set! i 1)
        else
          enqueueAllPropsGo props (i + 1) qh (ql.push i) (iq'.set! i 2)
      else enqueueAllPropsGo props (i + 1) qh ql iq'
  else (qh, ql, iq)
termination_by props.size - i
decreasing_by all_goals omega

private theorem enqueueAllPropsGo_step (props : Array (PropV2 p T))
    {i : Nat} (hi : i < props.size) (qh ql : Array PropId) (iq : ByteArray) :
    enqueueAllPropsGo props i qh ql iq =
      let r := enqueuePropQ props i qh ql iq
      enqueueAllPropsGo props (i + 1) r.1 r.2.1 r.2.2 := by
  rw [enqueueAllPropsGo.eq_1]
  simp only [hi, ↓reduceDIte, enqueuePropQ]
  by_cases h2 : i < iq.size
  · simp only [h2, ↓reduceDIte]
    by_cases h0 : (iq[i] == 0) = true
    · simp only [h0, ↓reduceIte]
      by_cases hp : propIsHigh props[i] = true <;> simp [hp]
    · simp [h0]
  · simp only [h2, ↓reduceDIte]
    by_cases h0 : ((ensureBytesGo (i + 1) iq).get! i == 0) = true
    · simp only [h0, ↓reduceIte]
      by_cases hp : propIsHigh props[i] = true <;> simp [hp]
    · simp [h0]

private theorem foldl_enqueueProp_range' :
    ∀ (k i : Nat) (st : EngineState p T), st.props.size - i = k →
      (List.range' i (st.props.size - i)).foldl (fun st j => enqueueProp st j) st =
        let r := enqueueAllPropsGo st.props i st.queueHigh st.queueLow st.inQueue
        { st with queueHigh := r.1, queueLow := r.2.1, inQueue := r.2.2 } := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro i st hk
      by_cases hi : i < st.props.size
      · have hsub : st.props.size - i = (st.props.size - (i + 1)) + 1 := by omega
        rw [hsub, List.range'_succ, List.foldl_cons, enqueueAllPropsGo_step st.props hi]
        have heq := enqueueProp_eq_Q st i
        have hps : (enqueueProp st i).props = st.props := by rw [heq]
        have hrec := ih (st.props.size - (i + 1)) (by omega) (i + 1) (enqueueProp st i) (by rw [hps])
        rw [hps] at hrec
        rw [hrec, heq]
      · have hz : st.props.size - i = 0 := by omega
        rw [hz, List.range'_zero, List.foldl_nil, enqueueAllPropsGo.eq_1]
        simp [hi]

theorem enqueueAllProps_eq_foldl (st : EngineState p T) :
    (List.range st.props.size).foldl (fun st i => enqueueProp st i) st =
      let r := enqueueAllPropsGo st.props 0 st.queueHigh st.queueLow st.inQueue
      { st with queueHigh := r.1, queueLow := r.2.1, inQueue := r.2.2 } := by
  have hr : List.range st.props.size = List.range' 0 (st.props.size - 0) := by
    rw [Nat.sub_zero, List.range_eq_range']
  rw [hr]
  exact foldl_enqueueProp_range' st.props.size 0 st (by omega)

/-- Runtime twin of `enqueueProp`: checks `inQueue[id] == 0` before touching
`props[id]` or `EngineState`, destructuring `st` only when actually enqueuing. -/
def enqueuePropFast (st : EngineState p T) (id : Nat) : EngineState p T :=
  if h1 : id < st.props.size then
    if h2 : id < st.inQueue.size then
      if st.inQueue[id] == 0 then
        match st with
        | ⟨table, doms, trail, levelStart, level, changeIndex, db, reasons, reasonCap, props,
            subs, queueHigh, queueLow, inQueue, activity, activityInc, activityHeap, phases,
            restarts, lastRestartConflict, nextReduce, slotWeight, stats⟩ =>
            if propIsHigh props[id] then
              ⟨table, doms, trail, levelStart, level, changeIndex, db, reasons, reasonCap, props,
                subs, queueHigh.push id, queueLow, inQueue.set id 1 h2, activity, activityInc,
                activityHeap, phases, restarts, lastRestartConflict, nextReduce, slotWeight, stats⟩
            else
              ⟨table, doms, trail, levelStart, level, changeIndex, db, reasons, reasonCap, props,
                subs, queueHigh, queueLow.push id, inQueue.set id 2 h2, activity, activityInc,
                activityHeap, phases, restarts, lastRestartConflict, nextReduce, slotWeight, stats⟩
      else st
    else
      match st with
      | ⟨table, doms, trail, levelStart, level, changeIndex, db, reasons, reasonCap, props,
          subs, queueHigh, queueLow, inQueue, activity, activityInc, activityHeap, phases,
          restarts, lastRestartConflict, nextReduce, slotWeight, stats⟩ =>
          let r := enqueuePropQ props id queueHigh queueLow inQueue
          ⟨table, doms, trail, levelStart, level, changeIndex, db, reasons, reasonCap, props,
            subs, r.1, r.2.1, r.2.2, activity, activityInc, activityHeap, phases,
            restarts, lastRestartConflict, nextReduce, slotWeight, stats⟩
  else st

@[csimp] theorem enqueueProp_eq_fast : @enqueueProp = @enqueuePropFast := by
  funext p T st id
  rw [enqueueProp_eq_Q]
  cases st with
  | mk table doms trail levelStart level changeIndex db reasons reasonCap props
      subs queueHigh queueLow inQueue activity activityInc activityHeap phases
      restarts lastRestartConflict nextReduce slotWeight stats =>
      unfold enqueuePropFast enqueuePropQ
      by_cases h1 : id < props.size
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : id < inQueue.size
        · simp only [h2, ↓reduceDIte]
          by_cases h0 : (inQueue[id] == 0) = true
          · simp only [h0, ↓reduceIte]
            by_cases hp : propIsHigh props[id] = true <;> simp [hp]
          · simp [h0]
        · simp only [h2, ↓reduceDIte]
      · simp only [h1, ↓reduceDIte]

/-- Runtime twin of `enqueueSubs`: unpacks `EngineState` once across the entire
subscriber loop. -/
def enqueueSubsFast (st : EngineState p T) (s : Slot) (k : EventKind) : EngineState p T :=
  match st with
  | ⟨table, doms, trail, levelStart, level, changeIndex, db, reasons, reasonCap, props,
      subs, queueHigh, queueLow, inQueue, activity, activityInc, activityHeap, phases,
      restarts, lastRestartConflict, nextReduce, slotWeight, stats⟩ =>
      let r := enqueueSubsQ props subs s k queueHigh queueLow inQueue
      ⟨table, doms, trail, levelStart, level, changeIndex, db, reasons, reasonCap, props,
        subs, r.1, r.2.1, r.2.2, activity, activityInc, activityHeap, phases,
        restarts, lastRestartConflict, nextReduce, slotWeight, stats⟩

@[csimp] theorem enqueueSubs_eq_fast : @enqueueSubs = @enqueueSubsFast := by
  funext p T st s k
  rw [enqueueSubs_eq_Q]
  cases st; rfl

/-- Runtime twin of `emitSlot`: unpacks `EngineState` once across `.domain`,
`.bounds`, and `.fix`. -/
def emitSlotFast (st : EngineState p T) (s : Slot) (old new : DomC) : EngineState p T :=
  if old == new then st
  else
    match st with
    | ⟨table, doms, trail, levelStart, level, changeIndex, db, reasons, reasonCap, props,
        subs, queueHigh, queueLow, inQueue, activity, activityInc, activityHeap, phases,
        restarts, lastRestartConflict, nextReduce, slotWeight, stats⟩ =>
        let r := emitSlotQ props subs s old new queueHigh queueLow inQueue
        ⟨table, doms, trail, levelStart, level, changeIndex, db, reasons, reasonCap, props,
          subs, r.1, r.2.1, r.2.2, activity, activityInc, activityHeap, phases,
          restarts, lastRestartConflict, nextReduce, slotWeight, stats⟩

@[csimp] theorem emitSlot_eq_fast : @emitSlot = @emitSlotFast := by
  funext p T st s old new
  rw [emitSlot_eq_Q]
  cases st
  unfold emitSlotFast
  by_cases h : (old == new) = true
  · simp [h, emitSlotQ]
  · simp [h]

end LeanFzn.Engine
