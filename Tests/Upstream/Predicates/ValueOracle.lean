/-
Purpose: JSON-lines value oracle for the per-predicate upstream differential
  harness (`Tests/Upstream/Predicates/differential.py`).
Dependencies: LeanFzn.Semantics.Globals (`fullInterpB`, `fullCheckableNames`)
  plus the conformance-witness modules listed below, whose kernel-checked
  `fullInterpB` applications are harvested at compile time.
DAG: semantic families -> these fixtures -> this executable; nothing in the
  library imports them.
Why: the harness needs LeanFzn's own answer on generated instances.  Every
  registered `(name, args, value)` fixture is re-proved by the kernel at
  compile time (`fullInterpB ⟨name⟩ args = <value>` by `decide`), so a fixture
  that compiled is a checked fact.  The only non-proof work in `main` is JSON
  parsing/serialisation of the *arguments*; a registered fixture's value wins
  over the raw `fullInterpB` answer on the same arguments.

Protocol (one request per stdin line, one response per stdout line, in order):
  request:  {"kind":"names"}   (sent once, first)
  response: {"predicates":[...], "fixtures":[{"name":..,"args":..,"value":..}]}
  request:  {"kind":"eval","name":<string>,"args":<Value JSON>}
  response: {"lean":true|false}
  request:  {"kind":"quit"}
A malformed request line yields {"error":<string>} on that line, so the
harness can tell a protocol mistake from a LeanFzn answer.

Argument JSON grammar (the same grammar the harness emits):
  int   {"i": -3}      bool {"b": true}
  set   {"s": [1, 3]}  array {"a": [<value>, ...]}
-/
import LeanFzn.Semantics.Globals
import Lean.Data.Json
import Tests.Semantics.ConformanceT10Counting
import Tests.Semantics.ConformanceT10PackSched
import Tests.Semantics.ConformanceGraph
open Lean LeanFzn LeanFzn.Semantics LeanFzn.Semantics.Globals

namespace Tests.Upstream.Predicates.ValueOracle

/-! ## Value JSON codec -/

/-- A JSON integer as an `Int` (exponent must make it integral). -/
def jsonInt? (n : JsonNumber) : Option Int :=
  if n.exponent == 0 then some n.mantissa
  else
    let p := 10 ^ n.exponent
    if n.mantissa % (p : Int) == 0 then some (n.mantissa / (p : Int)) else none

/-- Parse the argument dialect back into a `Value`:

    int   `{"i": -3}`   bool `{"b": true}`
    set   `{"s": [{"i": 1}, {"i": 3}]}`   array `{"a": [<value>, ...]}`

    A set element is a `Value` in the same dialect, so an element is
    `{"i": n}`; a JSON *number* inside `"s"` is rejected (the earlier version
    silently failed on every non-empty set because it required the elements to
    be bare numbers). -/
partial def valueOfJson (j : Json) : Option Value :=
  match j.getObj? with
  | .error _ => none
  | .ok o =>
    match o.get? "i", o.get? "b", o.get? "s", o.get? "a" with
    | some (.num i), none, none, none => (jsonInt? i).map Value.int
    | none, some (.bool b), none, none => some (Value.bool b)
    | none, none, some (.arr xs), none =>
        -- elements are `Value`s in the same dialect (`{"i": n}`); a bare
        -- number is not an element, so it is rejected rather than skipped.
        (xs.toList.mapM valueOfJson) >>= fun vs =>
          (vs.mapM (fun v => match v with
            | Value.int i => some i
            | _ => none)).map
            (fun is => Value.setOfInt (IntSetValue.enumeration is))
    | none, none, none, some (.arr xs) =>
        (xs.toList.mapM valueOfJson).map Value.array
    | _, _, _, _ => none

/-- Elements of a set as JSON integers.  Reversed intervals are empty (the
    `IntSetValue.Contains` convention); enumerations keep their order. -/
def setElemsJson (s : IntSetValue) : List Json :=
  match s with
  | .enumeration xs => xs.map (fun i => Json.num (JsonNumber.mk i 0))
  | .interval lo hi =>
      let n := (hi - lo + 1).toNat
      List.ofFn fun k : Fin n =>
        Json.num (JsonNumber.mk (lo + (k : Int)) 0)

/-- Emit a `Value` in the grammar `valueOfJson` accepts. -/
def valueToJson : Value → Json
  | .int i => Json.mkObj [("i", Json.num (JsonNumber.mk i 0))]
  | .bool b => Json.mkObj [("b", Json.bool b)]
  | .setOfInt s => Json.mkObj [("s", Json.arr (setElemsJson s).toArray)]
  | .array vs => Json.mkObj [("a", Json.arr (vs.map valueToJson).toArray)]

/-! ## Fixture harvesting

`Tests.Semantics.*` conformance witnesses are `theorem`s, erased at runtime.
Each one listed at `fixture`/`stdFixture` below is re-proved here as a
Boolean-valued definition, so the compiler checks the registered
`(name, args, value)` triple; a malformed witness makes this module fail to
compile.  The literal shape of a witness is parsed by
`Tests/Upstream/Predicates/extract_fixtures.py`, which writes this block and
the `import` lines above it; `test_extract_fixtures.py` re-runs the parser on
the source files and fails when this file and the witnesses disagree. -/

/-- A registered instance with its kernel-checked value. -/
structure Fixture where
  name : String
  args : List Value
  value : Bool

-- Each harvested witness becomes a small `def` whose value is the *kernel
-- checked* Boolean: the argument lists below are the witnesses' own literal
-- terms, and `decide` re-proves `fullInterpB ... = <value>` at compile time.
-- A witness with a different answer would make this module fail to compile.

/-! ## Registry and main loop -/

-- FIXTURE-DEFS-BEGIN
private def w_t10_counting_distribute_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 2), (Value.int 1)]), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 1), (Value.int 1), (Value.int 2)])]
  { name := "fzn_distribute", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_distribute"⟩ fixtArgs = true) && true }
private def w_t10_counting_distribute_longer_cover_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 2)]), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 1), (Value.int 1), (Value.int 2)])]
  { name := "fzn_distribute", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_distribute"⟩ fixtArgs = true) && true }
private def w_t10_counting_distribute_longer_count_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 2), (Value.int 0)]), (Value.array [(Value.int 1)]), (Value.array [(Value.int 1), (Value.int 1), (Value.int 2)])]
  { name := "fzn_distribute", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_distribute"⟩ fixtArgs = false) && false }
private def w_t10_counting_distribute_wrong_count_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 1), (Value.int 1), (Value.int 2)])]
  { name := "fzn_distribute", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_distribute"⟩ fixtArgs = false) && false }
private def w_t10_counting_gcc_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 1), (Value.int 2)]), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 1)])]
  { name := "fzn_global_cardinality", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_global_cardinality"⟩ fixtArgs = true) && true }
private def w_t10_counting_gcc_short_counts_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 1), (Value.int 2)]), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2)])]
  { name := "fzn_global_cardinality", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_global_cardinality"⟩ fixtArgs = false) && false }
private def w_t10_counting_gcc_longer_counts_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 1), (Value.int 2)]), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 1), (Value.int 0)])]
  { name := "fzn_global_cardinality", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_global_cardinality"⟩ fixtArgs = true) && true }
private def w_t10_counting_gcc_duplicate_cover_sum_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 1)]), (Value.array [(Value.int 1), (Value.int 1)]), (Value.array [(Value.int 2), (Value.int 2)])]
  { name := "fzn_global_cardinality", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_global_cardinality"⟩ fixtArgs = false) && false }
private def w_t10_counting_gcc_closed_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 1), (Value.int 2)]), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 1)])]
  { name := "fzn_global_cardinality_closed", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_global_cardinality_closed"⟩ fixtArgs = true) && true }
private def w_t10_counting_gcc_closed_outside_cover_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 3)]), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 1), (Value.int 1)])]
  { name := "fzn_global_cardinality_closed", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_global_cardinality_closed"⟩ fixtArgs = false) && false }
private def w_t10_counting_gcc_closed_short_counts_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 1)]), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2)])]
  { name := "fzn_global_cardinality_closed", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_global_cardinality_closed"⟩ fixtArgs = false) && false }
private def w_t10_counting_gcc_low_up_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 1), (Value.int 2)]), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 1), (Value.int 0)]), (Value.array [(Value.int 2), (Value.int 1)])]
  { name := "fzn_global_cardinality_low_up", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_global_cardinality_low_up"⟩ fixtArgs = true) && true }
private def w_t10_counting_gcc_low_up_short_low_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 1), (Value.int 2)]), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 1)]), (Value.array [(Value.int 2), (Value.int 1)])]
  { name := "fzn_global_cardinality_low_up", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_global_cardinality_low_up"⟩ fixtArgs = false) && false }
private def w_t10_counting_gcc_low_up_short_up_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 1)]), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 1), (Value.int 0)]), (Value.array [(Value.int 2)])]
  { name := "fzn_global_cardinality_low_up", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_global_cardinality_low_up"⟩ fixtArgs = false) && false }
private def w_t10_counting_gcc_low_up_longer_bounds_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 1), (Value.int 2)]), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 1), (Value.int 0), (Value.int 9)]), (Value.array [(Value.int 2), (Value.int 1), (Value.int 9)])]
  { name := "fzn_global_cardinality_low_up", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_global_cardinality_low_up"⟩ fixtArgs = true) && true }
private def w_t2_closed_low_up_aggregate_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1)]), (Value.array [(Value.int 1), (Value.int 1)]), (Value.array [(Value.int 1), (Value.int 1)]), (Value.array [(Value.int 1), (Value.int 1)])]
  { name := "fzn_global_cardinality_low_up_closed", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_global_cardinality_low_up_closed"⟩ fixtArgs = false) && false }
private def w_t10_counting_gcc_low_up_closed_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 1), (Value.int 2)]), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 1), (Value.int 0)]), (Value.array [(Value.int 2), (Value.int 1)])]
  { name := "fzn_global_cardinality_low_up_closed", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_global_cardinality_low_up_closed"⟩ fixtArgs = true) && true }
private def w_t10_counting_gcc_low_up_closed_outside_cover_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 3)]), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 1), (Value.int 0)]), (Value.array [(Value.int 2), (Value.int 1)])]
  { name := "fzn_global_cardinality_low_up_closed", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_global_cardinality_low_up_closed"⟩ fixtArgs = false) && false }
private def w_t10_counting_gcc_low_up_closed_short_low_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 1)]), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 1)]), (Value.array [(Value.int 2), (Value.int 1)])]
  { name := "fzn_global_cardinality_low_up_closed", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_global_cardinality_low_up_closed"⟩ fixtArgs = false) && false }
private def w_t10_stdlin_int_lin_eq_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 3), (Value.int 4)]), (Value.int 11)]
  { name := "int_lin_eq", args := fixtArgs,
    value := decide (fullInterpB ⟨"int_lin_eq"⟩ fixtArgs = true) && true }
private def w_t10_stdlin_int_lin_eq_short_values_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 3)]), (Value.int 3)]
  { name := "int_lin_eq", args := fixtArgs,
    value := decide (fullInterpB ⟨"int_lin_eq"⟩ fixtArgs = false) && false }
private def w_t10_stdlin_int_lin_eq_long_values_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 3), (Value.int 4), (Value.int 5)]), (Value.int 11)]
  { name := "int_lin_eq", args := fixtArgs,
    value := decide (fullInterpB ⟨"int_lin_eq"⟩ fixtArgs = false) && false }
private def w_t10_stdlin_int_lin_le_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 3), (Value.int 4)]), (Value.int 11)]
  { name := "int_lin_le", args := fixtArgs,
    value := decide (fullInterpB ⟨"int_lin_le"⟩ fixtArgs = true) && true }
private def w_t10_stdlin_int_lin_le_mismatch_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 3)]), (Value.int 3)]
  { name := "int_lin_le", args := fixtArgs,
    value := decide (fullInterpB ⟨"int_lin_le"⟩ fixtArgs = false) && false }
private def w_t10_stdlin_int_lin_ne_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 3), (Value.int 4)]), (Value.int 10)]
  { name := "int_lin_ne", args := fixtArgs,
    value := decide (fullInterpB ⟨"int_lin_ne"⟩ fixtArgs = true) && true }
private def w_t10_stdlin_int_lin_ne_mismatch_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 3)]), (Value.int 3)]
  { name := "int_lin_ne", args := fixtArgs,
    value := decide (fullInterpB ⟨"int_lin_ne"⟩ fixtArgs = false) && false }
private def w_t10_stdlin_int_lin_eq_reif_accepts_true : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 3), (Value.int 4)]), (Value.int 11), (Value.bool true)]
  { name := "int_lin_eq_reif", args := fixtArgs,
    value := decide (fullInterpB ⟨"int_lin_eq_reif"⟩ fixtArgs = true) && true }
private def w_t10_stdlin_int_lin_eq_reif_accepts_false : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 3), (Value.int 4)]), (Value.int 10), (Value.bool false)]
  { name := "int_lin_eq_reif", args := fixtArgs,
    value := decide (fullInterpB ⟨"int_lin_eq_reif"⟩ fixtArgs = true) && true }
private def w_t10_stdlin_int_lin_eq_reif_mismatch_false_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 3)]), (Value.int 10), (Value.bool false)]
  { name := "int_lin_eq_reif", args := fixtArgs,
    value := decide (fullInterpB ⟨"int_lin_eq_reif"⟩ fixtArgs = false) && false }
private def w_t10_stdlin_int_lin_le_reif_accepts_false : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 3), (Value.int 4)]), (Value.int 10), (Value.bool false)]
  { name := "int_lin_le_reif", args := fixtArgs,
    value := decide (fullInterpB ⟨"int_lin_le_reif"⟩ fixtArgs = true) && true }
private def w_t10_stdlin_int_lin_le_reif_mismatch_false_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 3)]), (Value.int 10), (Value.bool false)]
  { name := "int_lin_le_reif", args := fixtArgs,
    value := decide (fullInterpB ⟨"int_lin_le_reif"⟩ fixtArgs = false) && false }
private def w_t10_stdlin_int_lin_ne_reif_accepts_false : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 3), (Value.int 4)]), (Value.int 11), (Value.bool false)]
  { name := "int_lin_ne_reif", args := fixtArgs,
    value := decide (fullInterpB ⟨"int_lin_ne_reif"⟩ fixtArgs = true) && true }
private def w_t10_stdlin_int_lin_ne_reif_mismatch_false_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 3)]), (Value.int 11), (Value.bool false)]
  { name := "int_lin_ne_reif", args := fixtArgs,
    value := decide (fullInterpB ⟨"int_lin_ne_reif"⟩ fixtArgs = false) && false }
private def w_t10_stdlin_bool_lin_eq_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.bool true), (Value.bool false)]), (Value.int 1)]
  { name := "bool_lin_eq", args := fixtArgs,
    value := decide (fullInterpB ⟨"bool_lin_eq"⟩ fixtArgs = true) && true }
private def w_t10_stdlin_bool_lin_eq_mismatch_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.bool true)]), (Value.int 1)]
  { name := "bool_lin_eq", args := fixtArgs,
    value := decide (fullInterpB ⟨"bool_lin_eq"⟩ fixtArgs = false) && false }
private def w_t10_stdlin_bool_lin_le_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.bool true), (Value.bool false)]), (Value.int 1)]
  { name := "bool_lin_le", args := fixtArgs,
    value := decide (fullInterpB ⟨"bool_lin_le"⟩ fixtArgs = true) && true }
private def w_t10_stdlin_bool_lin_le_mismatch_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.bool true)]), (Value.int 1)]
  { name := "bool_lin_le", args := fixtArgs,
    value := decide (fullInterpB ⟨"bool_lin_le"⟩ fixtArgs = false) && false }
private def w_t10_packsched_bin_packing_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.int 5), (Value.array [(Value.int 1), (Value.int 1)]), (Value.array [(Value.int 3), (Value.int 2)])]
  { name := "fzn_bin_packing", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_bin_packing"⟩ fixtArgs = true) && true }
private def w_t10_packsched_bin_packing_empty_bin_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.int (-3)), (Value.array ([] : List Value)), (Value.array [(Value.int 1), (Value.int 2)])]
  { name := "fzn_bin_packing", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_bin_packing"⟩ fixtArgs = true) && true }
private def w_t10_packsched_bin_packing_mismatch_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.int 5), (Value.array [(Value.int 1)]), (Value.array [(Value.int 3), (Value.int 2)])]
  { name := "fzn_bin_packing", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_bin_packing"⟩ fixtArgs = false) && false }
private def w_t10_packsched_bin_packing_negative_weight_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.int 5), (Value.array [(Value.int 1)]), (Value.array [(Value.int (-1))])]
  { name := "fzn_bin_packing", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_bin_packing"⟩ fixtArgs = false) && false }
private def w_t10_packsched_bin_packing_capa_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 5), (Value.int 4)]), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 3), (Value.int 2)])]
  { name := "fzn_bin_packing_capa", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_bin_packing_capa"⟩ fixtArgs = true) && true }
private def w_t10_packsched_bin_packing_capa_longer_weight_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 5)]), (Value.array [(Value.int 1)]), (Value.array [(Value.int 3), (Value.int 99)])]
  { name := "fzn_bin_packing_capa", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_bin_packing_capa"⟩ fixtArgs = true) && true }
private def w_t10_packsched_bin_packing_capa_mismatch_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 5)]), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 3)])]
  { name := "fzn_bin_packing_capa", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_bin_packing_capa"⟩ fixtArgs = false) && false }
private def w_t10_packsched_bin_packing_capa_bin_zero_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 5)]), (Value.array [(Value.int 0)]), (Value.array [(Value.int 3)])]
  { name := "fzn_bin_packing_capa", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_bin_packing_capa"⟩ fixtArgs = false) && false }
private def w_t10_packsched_bin_packing_capa_bin_high_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 5)]), (Value.array [(Value.int 2)]), (Value.array [(Value.int 3)])]
  { name := "fzn_bin_packing_capa", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_bin_packing_capa"⟩ fixtArgs = false) && false }
private def w_t10_packsched_bin_packing_load_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 3), (Value.int 2)]), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 3), (Value.int 2)])]
  { name := "fzn_bin_packing_load", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_bin_packing_load"⟩ fixtArgs = true) && true }
private def w_t10_packsched_bin_packing_load_longer_weight_zero_tail_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 3)]), (Value.array [(Value.int 1)]), (Value.array [(Value.int 3), (Value.int 0)])]
  { name := "fzn_bin_packing_load", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_bin_packing_load"⟩ fixtArgs = true) && true }
private def w_t10_packsched_bin_packing_load_longer_weight_nonzero_tail_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 3)]), (Value.array [(Value.int 1)]), (Value.array [(Value.int 3), (Value.int 5)])]
  { name := "fzn_bin_packing_load", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_bin_packing_load"⟩ fixtArgs = false) && false }
private def w_t10_packsched_bin_packing_load_mismatch_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 4), (Value.int 0)]), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 4)])]
  { name := "fzn_bin_packing_load", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_bin_packing_load"⟩ fixtArgs = false) && false }
private def w_t10_packsched_bin_packing_load_bin_zero_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 0)]), (Value.array [(Value.int 0)]), (Value.array [(Value.int 0)])]
  { name := "fzn_bin_packing_load", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_bin_packing_load"⟩ fixtArgs = false) && false }
private def w_t10_packsched_bin_packing_load_bin_high_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 0)]), (Value.array [(Value.int 2)]), (Value.array [(Value.int 0)])]
  { name := "fzn_bin_packing_load", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_bin_packing_load"⟩ fixtArgs = false) && false }
private def w_t10_packsched_knapsack_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 2), (Value.int 3)]), (Value.array [(Value.int 4), (Value.int 5)]), (Value.array [(Value.int 1), (Value.int 1)]), (Value.int 5), (Value.int 9)]
  { name := "fzn_knapsack", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_knapsack"⟩ fixtArgs = true) && true }
private def w_t10_packsched_knapsack_weight_mismatch_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 2), (Value.int 3)]), (Value.array [(Value.int 4)]), (Value.array [(Value.int 1)]), (Value.int 2), (Value.int 4)]
  { name := "fzn_knapsack", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_knapsack"⟩ fixtArgs = false) && false }
private def w_t10_packsched_knapsack_profit_mismatch_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 2)]), (Value.array [(Value.int 4), (Value.int 5)]), (Value.array [(Value.int 1)]), (Value.int 2), (Value.int 4)]
  { name := "fzn_knapsack", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_knapsack"⟩ fixtArgs = false) && false }
private def w_t10_packsched_knapsack_longer_xs_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 2)]), (Value.array [(Value.int 4)]), (Value.array [(Value.int 1), (Value.int 0), (Value.int 7)]), (Value.int 2), (Value.int 4)]
  { name := "fzn_knapsack", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_knapsack"⟩ fixtArgs = true) && true }
private def w_t10_packsched_knapsack_unequal_parameter_lengths_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 2)]), (Value.array [(Value.int 4), (Value.int 5)]), (Value.array [(Value.int 1), (Value.int 0)]), (Value.int 2), (Value.int 4)]
  { name := "fzn_knapsack", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_knapsack"⟩ fixtArgs = true) && true }
private def w_t10_packsched_diffn_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 0), (Value.int 5)]), (Value.array [(Value.int 0), (Value.int 0)]), (Value.array [(Value.int 2), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 2)])]
  { name := "fzn_diffn", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_diffn"⟩ fixtArgs = true) && true }
private def w_t10_packsched_diffn_singleton_empty_parallel_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 0)]), (Value.array ([] : List Value)), (Value.array ([] : List Value)), (Value.array ([] : List Value))]
  { name := "fzn_diffn", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_diffn"⟩ fixtArgs = true) && true }
private def w_t10_packsched_diffn_singleton_sparse_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 0)]), (Value.array ([] : List Value)), (Value.array [(Value.int 2)]), (Value.array [(Value.int 2)])]
  { name := "fzn_diffn", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_diffn"⟩ fixtArgs = true) && true }
private def w_t10_packsched_diffn_masked_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 0), (Value.int 5)]), (Value.array ([] : List Value)), (Value.array [(Value.int 2), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 2)])]
  { name := "fzn_diffn", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_diffn"⟩ fixtArgs = true) && true }
private def w_t10_packsched_diffn_masked_short_y_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 0), (Value.int 5)]), (Value.array [(Value.int 0)]), (Value.array [(Value.int 2), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 2)])]
  { name := "fzn_diffn", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_diffn"⟩ fixtArgs = true) && true }
private def w_t10_packsched_diffn_mismatch_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 0), (Value.int 1)]), (Value.array [(Value.int 0)]), (Value.array [(Value.int 2), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 2)])]
  { name := "fzn_diffn", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_diffn"⟩ fixtArgs = false) && false }
private def w_t10_packsched_diffn_longer_trailing_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 0)]), (Value.array [(Value.int 0), (Value.int 0)]), (Value.array [(Value.int 2), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 2)])]
  { name := "fzn_diffn", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_diffn"⟩ fixtArgs = true) && true }
private def w_t10_packsched_diffn_nonstrict_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 0), (Value.int 2)]), (Value.array [(Value.int 0), (Value.int 0)]), (Value.array [(Value.int 2), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 2)])]
  { name := "fzn_diffn_nonstrict", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_diffn_nonstrict"⟩ fixtArgs = true) && true }
private def w_t10_packsched_diffn_nonstrict_singleton_empty_parallel_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 0)]), (Value.array ([] : List Value)), (Value.array ([] : List Value)), (Value.array ([] : List Value))]
  { name := "fzn_diffn_nonstrict", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_diffn_nonstrict"⟩ fixtArgs = true) && true }
private def w_t10_packsched_diffn_nonstrict_singleton_sparse_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 0)]), (Value.array ([] : List Value)), (Value.array [(Value.int 2)]), (Value.array [(Value.int 2)])]
  { name := "fzn_diffn_nonstrict", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_diffn_nonstrict"⟩ fixtArgs = true) && true }
private def w_t10_packsched_diffn_nonstrict_masked_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 0), (Value.int 5)]), (Value.array ([] : List Value)), (Value.array [(Value.int 2), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 2)])]
  { name := "fzn_diffn_nonstrict", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_diffn_nonstrict"⟩ fixtArgs = true) && true }
private def w_t10_packsched_diffn_nonstrict_mismatch_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 0), (Value.int 1)]), (Value.array [(Value.int 0)]), (Value.array [(Value.int 2), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 2)])]
  { name := "fzn_diffn_nonstrict", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_diffn_nonstrict"⟩ fixtArgs = false) && false }
private def w_t10_packsched_diffn_nonstrict_longer_trailing_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 0)]), (Value.array [(Value.int 0), (Value.int 0)]), (Value.array [(Value.int 2), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 2)])]
  { name := "fzn_diffn_nonstrict", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_diffn_nonstrict"⟩ fixtArgs = true) && true }
private def w_t10_packsched_geost_nonoverlap_k_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 0), (Value.int 5)]), (Value.array [(Value.int 2), (Value.int 2)]), (Value.array [(Value.int 5), (Value.int 0)]), (Value.array [(Value.int 2), (Value.int 2)])]
  { name := "fzn_geost_nonoverlap_k", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_geost_nonoverlap_k"⟩ fixtArgs = true) && true }
private def w_t10_packsched_geost_nonoverlap_k_masked_early_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 0), (Value.int 5)]), (Value.array [(Value.int 2)]), (Value.array [(Value.int 5), (Value.int 0)]), (Value.array [(Value.int 2), (Value.int 2)])]
  { name := "fzn_geost_nonoverlap_k", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_geost_nonoverlap_k"⟩ fixtArgs = true) && true }
private def w_t10_packsched_geost_nonoverlap_k_masked_late_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 0), (Value.int 5)]), (Value.array ([] : List Value)), (Value.array [(Value.int 5), (Value.int 0)]), (Value.array [(Value.int 2), (Value.int 2)])]
  { name := "fzn_geost_nonoverlap_k", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_geost_nonoverlap_k"⟩ fixtArgs = true) && true }
private def w_t10_packsched_geost_nonoverlap_k_mismatch_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 0), (Value.int 5)]), (Value.array ([] : List Value)), (Value.array [(Value.int 5), (Value.int 5)]), (Value.array [(Value.int 2), (Value.int 2)])]
  { name := "fzn_geost_nonoverlap_k", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_geost_nonoverlap_k"⟩ fixtArgs = false) && false }
private def w_t10_packsched_geost_nonoverlap_k_longer_trailing_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 0)]), (Value.array [(Value.int 2), (Value.int 2)]), (Value.array [(Value.int 5), (Value.int 5)]), (Value.array [(Value.int 2), (Value.int 2)])]
  { name := "fzn_geost_nonoverlap_k", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_geost_nonoverlap_k"⟩ fixtArgs = true) && true }
private def w_t10_packsched_disjunctive_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 0), (Value.int 5)]), (Value.array [(Value.int 2), (Value.int 2)])]
  { name := "fzn_disjunctive", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_disjunctive"⟩ fixtArgs = true) && true }
private def w_t10_packsched_disjunctive_longer_start_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 0), (Value.int 5), (Value.int 9)]), (Value.array [(Value.int 2), (Value.int 2)])]
  { name := "fzn_disjunctive", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_disjunctive"⟩ fixtArgs = true) && true }
private def w_t10_packsched_disjunctive_singleton_zero_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array ([] : List Value)), (Value.array [(Value.int 0)])]
  { name := "fzn_disjunctive", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_disjunctive"⟩ fixtArgs = true) && true }
private def w_t10_packsched_disjunctive_singleton_positive_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array ([] : List Value)), (Value.array [(Value.int 5)])]
  { name := "fzn_disjunctive", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_disjunctive"⟩ fixtArgs = true) && true }
private def w_t10_packsched_disjunctive_zero_masked_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array ([] : List Value)), (Value.array [(Value.int 0), (Value.int 5)])]
  { name := "fzn_disjunctive", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_disjunctive"⟩ fixtArgs = true) && true }
private def w_t10_packsched_disjunctive_second_zero_masked_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array ([] : List Value)), (Value.array [(Value.int 5), (Value.int 0)])]
  { name := "fzn_disjunctive", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_disjunctive"⟩ fixtArgs = true) && true }
private def w_t10_packsched_disjunctive_short_start_zero_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 0)]), (Value.array [(Value.int 2), (Value.int 0)])]
  { name := "fzn_disjunctive", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_disjunctive"⟩ fixtArgs = true) && true }
private def w_t10_packsched_disjunctive_mismatch_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 0)]), (Value.array [(Value.int 2), (Value.int 2)])]
  { name := "fzn_disjunctive", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_disjunctive"⟩ fixtArgs = false) && false }
private def w_t10_packsched_disjunctive_strict_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 0), (Value.int 5)]), (Value.array [(Value.int 2), (Value.int 2)])]
  { name := "fzn_disjunctive_strict", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_disjunctive_strict"⟩ fixtArgs = true) && true }
private def w_t10_packsched_disjunctive_strict_longer_start_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 0), (Value.int 5), (Value.int 7)]), (Value.array [(Value.int 2), (Value.int 2)])]
  { name := "fzn_disjunctive_strict", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_disjunctive_strict"⟩ fixtArgs = true) && true }
private def w_t10_packsched_disjunctive_strict_singleton_zero_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array ([] : List Value)), (Value.array [(Value.int 0)])]
  { name := "fzn_disjunctive_strict", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_disjunctive_strict"⟩ fixtArgs = true) && true }
private def w_t10_packsched_disjunctive_strict_singleton_positive_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array ([] : List Value)), (Value.array [(Value.int 5)])]
  { name := "fzn_disjunctive_strict", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_disjunctive_strict"⟩ fixtArgs = true) && true }
private def w_t10_packsched_disjunctive_strict_mismatch_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 0), (Value.int 5)]), (Value.array [(Value.int 2), (Value.int 2), (Value.int 1)])]
  { name := "fzn_disjunctive_strict", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_disjunctive_strict"⟩ fixtArgs = false) && false }
private def w_t10_packsched_if_then_else_int_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.bool false), (Value.bool true)]), (Value.array [(Value.int 10), (Value.int 20)]), (Value.int 20)]
  { name := "fzn_if_then_else_int", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_if_then_else_int"⟩ fixtArgs = true) && true }
private def w_t10_packsched_if_then_else_int_longer_x_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.bool true)]), (Value.array [(Value.int 10), (Value.int 99)]), (Value.int 10)]
  { name := "fzn_if_then_else_int", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_if_then_else_int"⟩ fixtArgs = true) && true }
private def w_t10_packsched_if_then_else_int_all_false_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.bool false), (Value.bool false)]), (Value.array ([] : List Value)), (Value.int 7)]
  { name := "fzn_if_then_else_int", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_if_then_else_int"⟩ fixtArgs = true) && true }
private def w_t10_packsched_if_then_else_int_first_true_short_x_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.bool true), (Value.bool true)]), (Value.array [(Value.int 10)]), (Value.int 10)]
  { name := "fzn_if_then_else_int", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_if_then_else_int"⟩ fixtArgs = true) && true }
private def w_t10_packsched_if_then_else_int_mismatch_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.bool false), (Value.bool true)]), (Value.array [(Value.int 10)]), (Value.int 10)]
  { name := "fzn_if_then_else_int", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_if_then_else_int"⟩ fixtArgs = false) && false }
private def w_t10_packsched_if_then_else_int_wrong_value_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.bool true)]), (Value.array [(Value.int 10)]), (Value.int 11)]
  { name := "fzn_if_then_else_int", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_if_then_else_int"⟩ fixtArgs = false) && false }
private def w_t10_packsched_if_then_else_bool_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.bool true), (Value.bool false)]), (Value.array [(Value.bool false), (Value.bool true)]), (Value.bool false)]
  { name := "fzn_if_then_else_bool", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_if_then_else_bool"⟩ fixtArgs = true) && true }
private def w_t10_packsched_if_then_else_bool_all_false_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.bool false)]), (Value.array ([] : List Value)), (Value.bool false)]
  { name := "fzn_if_then_else_bool", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_if_then_else_bool"⟩ fixtArgs = true) && true }
private def w_t10_packsched_if_then_else_bool_first_true_short_x_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.bool true), (Value.bool true)]), (Value.array [(Value.bool false)]), (Value.bool false)]
  { name := "fzn_if_then_else_bool", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_if_then_else_bool"⟩ fixtArgs = true) && true }
private def w_t10_packsched_if_then_else_bool_missing_selected_defaults_false : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.bool false), (Value.bool true)]), (Value.array [(Value.bool false)]), (Value.bool false)]
  { name := "fzn_if_then_else_bool", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_if_then_else_bool"⟩ fixtArgs = true) && true }
private def w_t10_packsched_if_then_else_bool_missing_selected_wrong_value_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.bool false), (Value.bool true)]), (Value.array [(Value.bool false)]), (Value.bool true)]
  { name := "fzn_if_then_else_bool", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_if_then_else_bool"⟩ fixtArgs = false) && false }
private def w_t10_packsched_if_then_else_bool_wrong_value_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.bool true)]), (Value.array [(Value.bool true)]), (Value.bool false)]
  { name := "fzn_if_then_else_bool", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_if_then_else_bool"⟩ fixtArgs = false) && false }
private def w_t10_packsched_if_then_else_set_all_false_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.bool false)]), (Value.array ([] : List Value)), (Value.setOfInt (.enumeration [9]))]
  { name := "fzn_if_then_else_set", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_if_then_else_set"⟩ fixtArgs = true) && true }
private def w_t10_packsched_if_then_else_var_int_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.bool false), (Value.bool true)]), (Value.array [(Value.int 10), (Value.int 20)]), (Value.int 20)]
  { name := "fzn_if_then_else_var_int", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_if_then_else_var_int"⟩ fixtArgs = true) && true }
private def w_t10_packsched_if_then_else_var_int_all_false_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.bool false)]), (Value.array ([] : List Value)), (Value.int 7)]
  { name := "fzn_if_then_else_var_int", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_if_then_else_var_int"⟩ fixtArgs = true) && true }
private def w_t10_packsched_if_then_else_var_int_first_true_short_x_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.bool true), (Value.bool true)]), (Value.array [(Value.int 10)]), (Value.int 10)]
  { name := "fzn_if_then_else_var_int", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_if_then_else_var_int"⟩ fixtArgs = true) && true }
private def w_t10_packsched_if_then_else_var_int_mismatch_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.bool false), (Value.bool true)]), (Value.array [(Value.int 10)]), (Value.int 10)]
  { name := "fzn_if_then_else_var_int", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_if_then_else_var_int"⟩ fixtArgs = false) && false }
private def w_t10_packsched_if_then_else_var_bool_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.bool false)]), (Value.array [(Value.bool false)]), (Value.bool false)]
  { name := "fzn_if_then_else_var_bool", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_if_then_else_var_bool"⟩ fixtArgs = true) && true }
private def w_t10_packsched_if_then_else_var_bool_all_false_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.bool false)]), (Value.array ([] : List Value)), (Value.bool true)]
  { name := "fzn_if_then_else_var_bool", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_if_then_else_var_bool"⟩ fixtArgs = true) && true }
private def w_t10_packsched_if_then_else_var_bool_first_true_short_x_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true)]), (Value.bool true)]
  { name := "fzn_if_then_else_var_bool", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_if_then_else_var_bool"⟩ fixtArgs = true) && true }
private def w_t10_packsched_if_then_else_var_bool_missing_selected_defaults_false : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.bool false), (Value.bool true)]), (Value.array ([] : List Value)), (Value.bool false)]
  { name := "fzn_if_then_else_var_bool", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_if_then_else_var_bool"⟩ fixtArgs = true) && true }
private def w_t10_packsched_if_then_else_var_bool_missing_selected_wrong_value_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.bool false), (Value.bool true)]), (Value.array [(Value.bool true)]), (Value.bool true)]
  { name := "fzn_if_then_else_var_bool", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_if_then_else_var_bool"⟩ fixtArgs = false) && false }
private def w_t10_packsched_if_then_else_var_set_all_false_accepts : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.bool false)]), (Value.array ([] : List Value)), (Value.setOfInt (.enumeration [9]))]
  { name := "fzn_if_then_else_var_set", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_if_then_else_var_set"⟩ fixtArgs = true) && true }
private def w_graph_circuit_two_cycle_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 2), (Value.int 1)])]
  { name := "fzn_circuit", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_circuit"⟩ fixtArgs = true) && true }
private def w_graph_circuit_fixed_point_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)])]
  { name := "fzn_circuit", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_circuit"⟩ fixtArgs = false) && false }
private def w_graph_subcircuit_all_fixed_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2), (Value.int 3)])]
  { name := "fzn_subcircuit", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_subcircuit"⟩ fixtArgs = true) && true }
private def w_graph_subcircuit_cycle_with_fixed_point_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 2), (Value.int 1), (Value.int 3)])]
  { name := "fzn_subcircuit", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_subcircuit"⟩ fixtArgs = true) && true }
private def w_graph_subcircuit_two_cycles_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 2), (Value.int 1), (Value.int 4), (Value.int 3)])]
  { name := "fzn_subcircuit", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_subcircuit"⟩ fixtArgs = false) && false }
private def w_graph_subcircuit_duplicate_value_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 2), (Value.int 2)])]
  { name := "fzn_subcircuit", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_subcircuit"⟩ fixtArgs = false) && false }
private def w_graph_subgraph_int_isolated_selected_node_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.int 2), (Value.int 1), (Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.array [(Value.bool true), (Value.bool false)]), (Value.array [(Value.bool false)])]
  { name := "fzn_subgraph", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_subgraph"⟩ fixtArgs = true) && true }
private def w_graph_subgraph_int_unselected_endpoint_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.int 2), (Value.int 1), (Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.array [(Value.bool true), (Value.bool false)]), (Value.array [(Value.bool true)])]
  { name := "fzn_subgraph", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_subgraph"⟩ fixtArgs = false) && false }
private def w_graph_subgraph_int_unread_extra_edge_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.int 2), (Value.int 1), (Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.array [(Value.bool true), (Value.bool false)]), (Value.array [(Value.bool false), (Value.bool true)])]
  { name := "fzn_subgraph", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_subgraph"⟩ fixtArgs = true) && true }
private def w_graph_subgraph_enum_isolated_selected_node_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.array [(Value.bool true), (Value.bool false)]), (Value.array [(Value.bool false)])]
  { name := "fzn_subgraph", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_subgraph"⟩ fixtArgs = true) && true }
private def w_graph_subgraph_enum_unselected_endpoint_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.array [(Value.bool true), (Value.bool false)]), (Value.array [(Value.bool true)])]
  { name := "fzn_subgraph", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_subgraph"⟩ fixtArgs = false) && false }
private def w_graph_subgraph_enum_short_es_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 2)]), (Value.array [(Value.bool true), (Value.bool true)]), (Value.array [(Value.bool false)])]
  { name := "fzn_subgraph", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_subgraph"⟩ fixtArgs = false) && false }
private def w_graph_subgraph_enum_out_of_range_to_unselected_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1)]), (Value.array [(Value.int 4)]), (Value.array [(Value.bool true), (Value.bool false), (Value.bool false)]), (Value.array [(Value.bool false)])]
  { name := "fzn_subgraph", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_subgraph"⟩ fixtArgs = true) && true }
private def w_graph_dag_unselected_endpoints_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.array [(Value.bool false), (Value.bool false)]), (Value.array [(Value.bool true)])]
  { name := "fzn_dag", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_dag"⟩ fixtArgs = false) && false }
private def w_graph_dag_selected_edge_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.array [(Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true)])]
  { name := "fzn_dag", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_dag"⟩ fixtArgs = true) && true }
private def w_graph_dag_unselected_edge_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.array [(Value.bool true), (Value.bool true)]), (Value.array [(Value.bool false)])]
  { name := "fzn_dag", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_dag"⟩ fixtArgs = true) && true }
private def w_graph_dag_int_form_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.int 2), (Value.int 1), (Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.array [(Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true)])]
  { name := "fzn_dag", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_dag"⟩ fixtArgs = false) && false }
private def w_graph_connected_edge_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.array [(Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true)])]
  { name := "fzn_connected", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_connected"⟩ fixtArgs = true) && true }
private def w_graph_connected_no_edge_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.array [(Value.bool true), (Value.bool true)]), (Value.array [(Value.bool false)])]
  { name := "fzn_connected", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_connected"⟩ fixtArgs = false) && false }
private def w_graph_dconnected_edge_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.array [(Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true)])]
  { name := "fzn_dconnected", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_dconnected"⟩ fixtArgs = true) && true }
private def w_graph_dconnected_no_edge_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.array [(Value.bool true), (Value.bool true)]), (Value.array [(Value.bool false)])]
  { name := "fzn_dconnected", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_dconnected"⟩ fixtArgs = false) && false }
private def w_graph_reachable_int_isolated_selected_node_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.int 2), (Value.int 1), (Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.int 1), (Value.array [(Value.bool true), (Value.bool false)]), (Value.array [(Value.bool false)])]
  { name := "fzn_reachable", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_reachable"⟩ fixtArgs = true) && true }
private def w_graph_reachable_int_unreachable_selected_node_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.int 2), (Value.int 1), (Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.int 1), (Value.array [(Value.bool true), (Value.bool true)]), (Value.array [(Value.bool false)])]
  { name := "fzn_reachable", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_reachable"⟩ fixtArgs = false) && false }
private def w_graph_reachable_int_undirected_path_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.int 3), (Value.int 2), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.int 1), (Value.array [(Value.bool true), (Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true), (Value.bool true)])]
  { name := "fzn_reachable", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_reachable"⟩ fixtArgs = true) && true }
private def w_graph_reachable_int_undirected_cut_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.int 3), (Value.int 2), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.int 1), (Value.array [(Value.bool true), (Value.bool true), (Value.bool false)]), (Value.array [(Value.bool true), (Value.bool true)])]
  { name := "fzn_reachable", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_reachable"⟩ fixtArgs = false) && false }
private def w_graph_reachable_int_extra_es_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.int 3), (Value.int 2), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.int 1), (Value.array [(Value.bool true), (Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true), (Value.bool true), (Value.bool false)])]
  { name := "fzn_reachable", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_reachable"⟩ fixtArgs = false) && false }
private def w_graph_reachable_enum_isolated_selected_node_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.int 1), (Value.array [(Value.bool true), (Value.bool false)]), (Value.array [(Value.bool false)])]
  { name := "fzn_reachable", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_reachable"⟩ fixtArgs = true) && true }
private def w_graph_reachable_enum_unreachable_selected_node_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.int 1), (Value.array [(Value.bool true), (Value.bool true)]), (Value.array [(Value.bool false)])]
  { name := "fzn_reachable", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_reachable"⟩ fixtArgs = false) && false }
private def w_graph_reachable_enum_old_abi_root_last_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.array [(Value.bool true), (Value.bool false)]), (Value.array [(Value.bool false)]), (Value.int 1)]
  { name := "fzn_reachable", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_reachable"⟩ fixtArgs = false) && false }
private def w_graph_reachable_enum_out_of_range_to_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1)]), (Value.array [(Value.int 4)]), (Value.int 1), (Value.array [(Value.bool true), (Value.bool false), (Value.bool false)]), (Value.array [(Value.bool false)])]
  { name := "fzn_reachable", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_reachable"⟩ fixtArgs = false) && false }
private def w_graph_dreachable_int_isolated_selected_node_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.int 2), (Value.int 1), (Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.int 1), (Value.array [(Value.bool true), (Value.bool false)]), (Value.array [(Value.bool false)])]
  { name := "fzn_dreachable", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_dreachable"⟩ fixtArgs = true) && true }
private def w_graph_dreachable_int_unreachable_selected_node_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.int 2), (Value.int 1), (Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.int 1), (Value.array [(Value.bool true), (Value.bool true)]), (Value.array [(Value.bool false)])]
  { name := "fzn_dreachable", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_dreachable"⟩ fixtArgs = false) && false }
private def w_graph_dreachable_int_terminal_zero_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.int 2), (Value.int 1), (Value.array [(Value.int 1)]), (Value.array [(Value.int 0)]), (Value.int 1), (Value.array [(Value.bool true), (Value.bool false)]), (Value.array [(Value.bool true)])]
  { name := "fzn_dreachable", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_dreachable"⟩ fixtArgs = false) && false }
private def w_graph_dreachable_enum_isolated_selected_node_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.int 1), (Value.array [(Value.bool true), (Value.bool false)]), (Value.array [(Value.bool false)])]
  { name := "fzn_dreachable", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_dreachable"⟩ fixtArgs = true) && true }
private def w_graph_dreachable_enum_unreachable_selected_node_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.int 1), (Value.array [(Value.bool true), (Value.bool true)]), (Value.array [(Value.bool false)])]
  { name := "fzn_dreachable", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_dreachable"⟩ fixtArgs = false) && false }
private def w_graph_dreachable_enum_from_to_length_mismatch_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.int 1), (Value.array [(Value.bool true), (Value.bool false), (Value.bool false)]), (Value.array [(Value.bool false)])]
  { name := "fzn_dreachable", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_dreachable"⟩ fixtArgs = false) && false }
private def w_graph_dreachable_enum_out_of_range_to_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1)]), (Value.array [(Value.int 4)]), (Value.int 1), (Value.array [(Value.bool true), (Value.bool false), (Value.bool false)]), (Value.array [(Value.bool false)])]
  { name := "fzn_dreachable", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_dreachable"⟩ fixtArgs = false) && false }
private def w_graph_tree_int_path_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.int 3), (Value.int 2), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.int 1), (Value.array [(Value.bool true), (Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true), (Value.bool true)])]
  { name := "fzn_tree", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_tree"⟩ fixtArgs = true) && true }
private def w_graph_tree_int_cycle_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.int 2), (Value.int 2), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 1)]), (Value.int 1), (Value.array [(Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true), (Value.bool true)])]
  { name := "fzn_tree", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_tree"⟩ fixtArgs = false) && false }
private def w_graph_tree_int_unread_extra_edge_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.int 3), (Value.int 2), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.int 1), (Value.array [(Value.bool true), (Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true), (Value.bool true), (Value.bool false)])]
  { name := "fzn_tree", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_tree"⟩ fixtArgs = true) && true }
private def w_graph_tree_enum_path_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.int 1), (Value.array [(Value.bool true), (Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true), (Value.bool true)])]
  { name := "fzn_tree", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_tree"⟩ fixtArgs = true) && true }
private def w_graph_tree_enum_missing_node_selected_edge_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.int 1), (Value.array [(Value.bool true), (Value.bool true), (Value.bool false)]), (Value.array [(Value.bool true), (Value.bool true)])]
  { name := "fzn_tree", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_tree"⟩ fixtArgs = false) && false }
private def w_graph_dtree_int_path_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.int 3), (Value.int 2), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.int 1), (Value.array [(Value.bool true), (Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true), (Value.bool true)])]
  { name := "fzn_dtree", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_dtree"⟩ fixtArgs = true) && true }
private def w_graph_dtree_int_cycle_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.int 2), (Value.int 2), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 1)]), (Value.int 1), (Value.array [(Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true), (Value.bool true)])]
  { name := "fzn_dtree", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_dtree"⟩ fixtArgs = false) && false }
private def w_graph_dtree_int_nonselected_node_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.int 2), (Value.int 1), (Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.int 1), (Value.array [(Value.bool true), (Value.bool false)]), (Value.array [(Value.bool false)])]
  { name := "fzn_dtree", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_dtree"⟩ fixtArgs = true) && true }
private def w_graph_dtree_int_extra_node_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.int 2), (Value.int 1), (Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.int 1), (Value.array [(Value.bool true), (Value.bool false), (Value.bool true)]), (Value.array [(Value.bool false)])]
  { name := "fzn_dtree", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_dtree"⟩ fixtArgs = false) && false }
private def w_graph_dtree_enum_path_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.int 1), (Value.array [(Value.bool true), (Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true), (Value.bool true)])]
  { name := "fzn_dtree", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_dtree"⟩ fixtArgs = true) && true }
private def w_graph_dtree_enum_length_mismatch_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.int 1), (Value.array [(Value.bool true), (Value.bool false), (Value.bool false)]), (Value.array [(Value.bool false)])]
  { name := "fzn_dtree", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_dtree"⟩ fixtArgs = false) && false }
private def w_graph_path_int_path_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.int 3), (Value.int 2), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.int 1), (Value.int 3), (Value.array [(Value.bool true), (Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true), (Value.bool true)])]
  { name := "fzn_path", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_path"⟩ fixtArgs = true) && true }
private def w_graph_path_int_cycle_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.int 2), (Value.int 2), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 1)]), (Value.int 1), (Value.int 2), (Value.array [(Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true), (Value.bool true)])]
  { name := "fzn_path", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_path"⟩ fixtArgs = false) && false }
private def w_graph_path_enum_path_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.int 1), (Value.int 3), (Value.array [(Value.bool true), (Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true), (Value.bool true)])]
  { name := "fzn_path", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_path"⟩ fixtArgs = true) && true }
private def w_graph_path_enum_branch_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 3), (Value.int 4)]), (Value.int 1), (Value.int 3), (Value.array [(Value.bool true), (Value.bool true), (Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true), (Value.bool true), (Value.bool true)])]
  { name := "fzn_path", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_path"⟩ fixtArgs = false) && false }
private def w_graph_path_enum_old_abi_order_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.array [(Value.bool true), (Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true), (Value.bool true)]), (Value.int 1), (Value.int 3)]
  { name := "fzn_path", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_path"⟩ fixtArgs = false) && false }
private def w_graph_dpath_int_path_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.int 3), (Value.int 2), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.int 1), (Value.int 3), (Value.array [(Value.bool true), (Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true), (Value.bool true)])]
  { name := "fzn_dpath", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_dpath"⟩ fixtArgs = true) && true }
private def w_graph_dpath_int_converging_edges_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.int 3), (Value.int 2), (Value.array [(Value.int 1), (Value.int 3)]), (Value.array [(Value.int 2), (Value.int 2)]), (Value.int 1), (Value.int 3), (Value.array [(Value.bool true), (Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true), (Value.bool true)])]
  { name := "fzn_dpath", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_dpath"⟩ fixtArgs = false) && false }
private def w_graph_dpath_enum_path_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.int 1), (Value.int 3), (Value.array [(Value.bool true), (Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true), (Value.bool true)])]
  { name := "fzn_dpath", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_dpath"⟩ fixtArgs = true) && true }
private def w_graph_dpath_enum_converging_edges_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 3)]), (Value.array [(Value.int 2), (Value.int 2)]), (Value.int 1), (Value.int 3), (Value.array [(Value.bool true), (Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true), (Value.bool true)])]
  { name := "fzn_dpath", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_dpath"⟩ fixtArgs = false) && false }
private def w_graph_bounded_path_int_weight_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.int 3), (Value.int 2), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.int 1), (Value.int 3), (Value.array [(Value.bool true), (Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true), (Value.bool true)]), (Value.int 5)]
  { name := "fzn_bounded_path", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_bounded_path"⟩ fixtArgs = true) && true }
private def w_graph_bounded_path_int_weight_mismatch_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.int 3), (Value.int 2), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.int 1), (Value.int 3), (Value.array [(Value.bool true), (Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true), (Value.bool true)]), (Value.int 4)]
  { name := "fzn_bounded_path", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_bounded_path"⟩ fixtArgs = false) && false }
private def w_graph_bounded_path_int_short_weight_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.int 3), (Value.int 2), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.array [(Value.int 2)]), (Value.int 1), (Value.int 3), (Value.array [(Value.bool true), (Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true), (Value.bool true)]), (Value.int 2)]
  { name := "fzn_bounded_path", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_bounded_path"⟩ fixtArgs = false) && false }
private def w_graph_bounded_path_enum_weight_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.int 1), (Value.int 3), (Value.array [(Value.bool true), (Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true), (Value.bool true)]), (Value.int 5)]
  { name := "fzn_bounded_path", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_bounded_path"⟩ fixtArgs = true) && true }
private def w_graph_bounded_path_enum_weight_mismatch_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.int 1), (Value.int 3), (Value.array [(Value.bool true), (Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true), (Value.bool true)]), (Value.int 4)]
  { name := "fzn_bounded_path", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_bounded_path"⟩ fixtArgs = false) && false }
private def w_graph_bounded_path_enum_short_weight_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.array [(Value.int 2)]), (Value.int 1), (Value.int 3), (Value.array [(Value.bool true), (Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true), (Value.bool true)]), (Value.int 2)]
  { name := "fzn_bounded_path", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_bounded_path"⟩ fixtArgs = false) && false }
private def w_graph_bounded_dpath_int_weight_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.int 3), (Value.int 2), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.int 1), (Value.int 3), (Value.array [(Value.bool true), (Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true), (Value.bool true)]), (Value.int 5)]
  { name := "fzn_bounded_dpath", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_bounded_dpath"⟩ fixtArgs = true) && true }
private def w_graph_bounded_dpath_int_weight_mismatch_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.int 3), (Value.int 2), (Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.int 1), (Value.int 3), (Value.array [(Value.bool true), (Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true), (Value.bool true)]), (Value.int 4)]
  { name := "fzn_bounded_dpath", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_bounded_dpath"⟩ fixtArgs = false) && false }
private def w_graph_bounded_dpath_enum_weight_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.int 1), (Value.int 3), (Value.array [(Value.bool true), (Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true), (Value.bool true)]), (Value.int 5)]
  { name := "fzn_bounded_dpath", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_bounded_dpath"⟩ fixtArgs = true) && true }
private def w_graph_bounded_dpath_enum_weight_mismatch_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.array [(Value.int 1), (Value.int 2)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.array [(Value.int 2), (Value.int 3)]), (Value.int 1), (Value.int 3), (Value.array [(Value.bool true), (Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true), (Value.bool true)]), (Value.int 4)]
  { name := "fzn_bounded_dpath", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_bounded_dpath"⟩ fixtArgs = false) && false }
private def w_graph_steiner_isolated_selected_root_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.int 2), (Value.int 0), (Value.array ([] : List Value)), (Value.array ([] : List Value)), (Value.array ([] : List Value)), (Value.array [(Value.bool true), (Value.bool false)]), (Value.array ([] : List Value)), (Value.int 0)]
  { name := "fzn_steiner", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_steiner"⟩ fixtArgs = true) && true }
private def w_graph_steiner_tree_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.int 2), (Value.int 1), (Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.array [(Value.int 5)]), (Value.array [(Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true)]), (Value.int 5)]
  { name := "fzn_steiner", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_steiner"⟩ fixtArgs = true) && true }
private def w_graph_steiner_unselected_node_selected_edge_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.int 2), (Value.int 1), (Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.array [(Value.int 5)]), (Value.array [(Value.bool true), (Value.bool false)]), (Value.array [(Value.bool true)]), (Value.int 5)]
  { name := "fzn_steiner", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_steiner"⟩ fixtArgs = false) && false }
private def w_graph_steiner_weight_mismatch_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.int 2), (Value.int 1), (Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.array [(Value.int 5)]), (Value.array [(Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true)]), (Value.int 4)]
  { name := "fzn_steiner", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_steiner"⟩ fixtArgs = false) && false }
private def w_graph_dsteiner_tree_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.int 2), (Value.int 1), (Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.array [(Value.int 5)]), (Value.int 1), (Value.array [(Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true)]), (Value.int 5)]
  { name := "fzn_dsteiner", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_dsteiner"⟩ fixtArgs = true) && true }
private def w_graph_dsteiner_wrong_root_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.int 2), (Value.int 1), (Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.array [(Value.int 5)]), (Value.int 2), (Value.array [(Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true)]), (Value.int 5)]
  { name := "fzn_dsteiner", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_dsteiner"⟩ fixtArgs = false) && false }
private def w_graph_dsteiner_weight_mismatch_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.int 2), (Value.int 1), (Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.array [(Value.int 5)]), (Value.int 1), (Value.array [(Value.bool true), (Value.bool true)]), (Value.array [(Value.bool true)]), (Value.int 4)]
  { name := "fzn_dsteiner", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_dsteiner"⟩ fixtArgs = false) && false }
private def w_graph_wst_tree_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.int 2), (Value.int 1), (Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.array [(Value.int 5)]), (Value.array [(Value.bool true)]), (Value.int 5)]
  { name := "fzn_wst", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_wst"⟩ fixtArgs = true) && true }
private def w_graph_wst_weight_mismatch_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.int 2), (Value.int 1), (Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.array [(Value.int 5)]), (Value.array [(Value.bool true)]), (Value.int 4)]
  { name := "fzn_wst", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_wst"⟩ fixtArgs = false) && false }
private def w_graph_wst_node_count_change_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.int 3), (Value.int 1), (Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.array [(Value.int 5)]), (Value.array [(Value.bool true)]), (Value.int 5)]
  { name := "fzn_wst", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_wst"⟩ fixtArgs = false) && false }
private def w_graph_dwst_tree_accepted : Fixture :=
  let fixtArgs : List Value := [(Value.int 2), (Value.int 1), (Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.array [(Value.int 5)]), (Value.int 1), (Value.array [(Value.bool true)]), (Value.int 5)]
  { name := "fzn_dwst", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_dwst"⟩ fixtArgs = true) && true }
private def w_graph_dwst_wrong_root_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.int 2), (Value.int 1), (Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.array [(Value.int 5)]), (Value.int 2), (Value.array [(Value.bool true)]), (Value.int 5)]
  { name := "fzn_dwst", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_dwst"⟩ fixtArgs = false) && false }
private def w_graph_dwst_weight_mismatch_rejected : Fixture :=
  let fixtArgs : List Value := [(Value.int 2), (Value.int 1), (Value.array [(Value.int 1)]), (Value.array [(Value.int 2)]), (Value.array [(Value.int 5)]), (Value.int 1), (Value.array [(Value.bool true)]), (Value.int 4)]
  { name := "fzn_dwst", args := fixtArgs,
    value := decide (fullInterpB ⟨"fzn_dwst"⟩ fixtArgs = false) && false }
-- FIXTURE-DEFS-END

/-- Every registered fixture, in source order.  Each `fixture` definition
    above re-proves its witness with the kernel; a duplicate `(name, args)`
    pair with a different value is rejected by `extract_fixtures.py`. -/
def allFixtures : List Fixture := [
-- FIXTURES-LIST-BEGIN
  w_t10_counting_distribute_accepts,
  w_t10_counting_distribute_longer_cover_accepts,
  w_t10_counting_distribute_longer_count_rejected,
  w_t10_counting_distribute_wrong_count_rejected,
  w_t10_counting_gcc_accepts,
  w_t10_counting_gcc_short_counts_rejected,
  w_t10_counting_gcc_longer_counts_accepts,
  w_t10_counting_gcc_duplicate_cover_sum_rejected,
  w_t10_counting_gcc_closed_accepts,
  w_t10_counting_gcc_closed_outside_cover_rejected,
  w_t10_counting_gcc_closed_short_counts_rejected,
  w_t10_counting_gcc_low_up_accepts,
  w_t10_counting_gcc_low_up_short_low_rejected,
  w_t10_counting_gcc_low_up_short_up_rejected,
  w_t10_counting_gcc_low_up_longer_bounds_accepts,
  w_t2_closed_low_up_aggregate_rejected,
  w_t10_counting_gcc_low_up_closed_accepts,
  w_t10_counting_gcc_low_up_closed_outside_cover_rejected,
  w_t10_counting_gcc_low_up_closed_short_low_rejected,
  w_t10_stdlin_int_lin_eq_accepts,
  w_t10_stdlin_int_lin_eq_short_values_rejected,
  w_t10_stdlin_int_lin_eq_long_values_rejected,
  w_t10_stdlin_int_lin_le_accepts,
  w_t10_stdlin_int_lin_le_mismatch_rejected,
  w_t10_stdlin_int_lin_ne_accepts,
  w_t10_stdlin_int_lin_ne_mismatch_rejected,
  w_t10_stdlin_int_lin_eq_reif_accepts_true,
  w_t10_stdlin_int_lin_eq_reif_accepts_false,
  w_t10_stdlin_int_lin_eq_reif_mismatch_false_rejected,
  w_t10_stdlin_int_lin_le_reif_accepts_false,
  w_t10_stdlin_int_lin_le_reif_mismatch_false_rejected,
  w_t10_stdlin_int_lin_ne_reif_accepts_false,
  w_t10_stdlin_int_lin_ne_reif_mismatch_false_rejected,
  w_t10_stdlin_bool_lin_eq_accepts,
  w_t10_stdlin_bool_lin_eq_mismatch_rejected,
  w_t10_stdlin_bool_lin_le_accepts,
  w_t10_stdlin_bool_lin_le_mismatch_rejected,
  w_t10_packsched_bin_packing_accepts,
  w_t10_packsched_bin_packing_empty_bin_accepts,
  w_t10_packsched_bin_packing_mismatch_rejected,
  w_t10_packsched_bin_packing_negative_weight_rejected,
  w_t10_packsched_bin_packing_capa_accepts,
  w_t10_packsched_bin_packing_capa_longer_weight_accepts,
  w_t10_packsched_bin_packing_capa_mismatch_rejected,
  w_t10_packsched_bin_packing_capa_bin_zero_rejected,
  w_t10_packsched_bin_packing_capa_bin_high_rejected,
  w_t10_packsched_bin_packing_load_accepts,
  w_t10_packsched_bin_packing_load_longer_weight_zero_tail_accepts,
  w_t10_packsched_bin_packing_load_longer_weight_nonzero_tail_rejected,
  w_t10_packsched_bin_packing_load_mismatch_rejected,
  w_t10_packsched_bin_packing_load_bin_zero_rejected,
  w_t10_packsched_bin_packing_load_bin_high_rejected,
  w_t10_packsched_knapsack_accepts,
  w_t10_packsched_knapsack_weight_mismatch_rejected,
  w_t10_packsched_knapsack_profit_mismatch_rejected,
  w_t10_packsched_knapsack_longer_xs_accepts,
  w_t10_packsched_knapsack_unequal_parameter_lengths_accepts,
  w_t10_packsched_diffn_accepts,
  w_t10_packsched_diffn_singleton_empty_parallel_accepts,
  w_t10_packsched_diffn_singleton_sparse_accepts,
  w_t10_packsched_diffn_masked_accepts,
  w_t10_packsched_diffn_masked_short_y_accepts,
  w_t10_packsched_diffn_mismatch_rejected,
  w_t10_packsched_diffn_longer_trailing_accepts,
  w_t10_packsched_diffn_nonstrict_accepts,
  w_t10_packsched_diffn_nonstrict_singleton_empty_parallel_accepts,
  w_t10_packsched_diffn_nonstrict_singleton_sparse_accepts,
  w_t10_packsched_diffn_nonstrict_masked_accepts,
  w_t10_packsched_diffn_nonstrict_mismatch_rejected,
  w_t10_packsched_diffn_nonstrict_longer_trailing_accepts,
  w_t10_packsched_geost_nonoverlap_k_accepts,
  w_t10_packsched_geost_nonoverlap_k_masked_early_accepts,
  w_t10_packsched_geost_nonoverlap_k_masked_late_accepts,
  w_t10_packsched_geost_nonoverlap_k_mismatch_rejected,
  w_t10_packsched_geost_nonoverlap_k_longer_trailing_accepts,
  w_t10_packsched_disjunctive_accepts,
  w_t10_packsched_disjunctive_longer_start_accepts,
  w_t10_packsched_disjunctive_singleton_zero_accepts,
  w_t10_packsched_disjunctive_singleton_positive_accepts,
  w_t10_packsched_disjunctive_zero_masked_accepts,
  w_t10_packsched_disjunctive_second_zero_masked_accepts,
  w_t10_packsched_disjunctive_short_start_zero_accepts,
  w_t10_packsched_disjunctive_mismatch_rejected,
  w_t10_packsched_disjunctive_strict_accepts,
  w_t10_packsched_disjunctive_strict_longer_start_accepts,
  w_t10_packsched_disjunctive_strict_singleton_zero_accepts,
  w_t10_packsched_disjunctive_strict_singleton_positive_accepts,
  w_t10_packsched_disjunctive_strict_mismatch_rejected,
  w_t10_packsched_if_then_else_int_accepts,
  w_t10_packsched_if_then_else_int_longer_x_accepts,
  w_t10_packsched_if_then_else_int_all_false_accepts,
  w_t10_packsched_if_then_else_int_first_true_short_x_accepts,
  w_t10_packsched_if_then_else_int_mismatch_rejected,
  w_t10_packsched_if_then_else_int_wrong_value_rejected,
  w_t10_packsched_if_then_else_bool_accepts,
  w_t10_packsched_if_then_else_bool_all_false_accepts,
  w_t10_packsched_if_then_else_bool_first_true_short_x_accepts,
  w_t10_packsched_if_then_else_bool_missing_selected_defaults_false,
  w_t10_packsched_if_then_else_bool_missing_selected_wrong_value_rejected,
  w_t10_packsched_if_then_else_bool_wrong_value_rejected,
  w_t10_packsched_if_then_else_set_all_false_accepts,
  w_t10_packsched_if_then_else_var_int_accepts,
  w_t10_packsched_if_then_else_var_int_all_false_accepts,
  w_t10_packsched_if_then_else_var_int_first_true_short_x_accepts,
  w_t10_packsched_if_then_else_var_int_mismatch_rejected,
  w_t10_packsched_if_then_else_var_bool_accepts,
  w_t10_packsched_if_then_else_var_bool_all_false_accepts,
  w_t10_packsched_if_then_else_var_bool_first_true_short_x_accepts,
  w_t10_packsched_if_then_else_var_bool_missing_selected_defaults_false,
  w_t10_packsched_if_then_else_var_bool_missing_selected_wrong_value_rejected,
  w_t10_packsched_if_then_else_var_set_all_false_accepts,
  w_graph_circuit_two_cycle_accepted,
  w_graph_circuit_fixed_point_rejected,
  w_graph_subcircuit_all_fixed_accepted,
  w_graph_subcircuit_cycle_with_fixed_point_accepted,
  w_graph_subcircuit_two_cycles_rejected,
  w_graph_subcircuit_duplicate_value_rejected,
  w_graph_subgraph_int_isolated_selected_node_accepted,
  w_graph_subgraph_int_unselected_endpoint_rejected,
  w_graph_subgraph_int_unread_extra_edge_accepted,
  w_graph_subgraph_enum_isolated_selected_node_accepted,
  w_graph_subgraph_enum_unselected_endpoint_rejected,
  w_graph_subgraph_enum_short_es_rejected,
  w_graph_subgraph_enum_out_of_range_to_unselected_accepted,
  w_graph_dag_unselected_endpoints_rejected,
  w_graph_dag_selected_edge_accepted,
  w_graph_dag_unselected_edge_accepted,
  w_graph_dag_int_form_rejected,
  w_graph_connected_edge_accepted,
  w_graph_connected_no_edge_rejected,
  w_graph_dconnected_edge_accepted,
  w_graph_dconnected_no_edge_rejected,
  w_graph_reachable_int_isolated_selected_node_accepted,
  w_graph_reachable_int_unreachable_selected_node_rejected,
  w_graph_reachable_int_undirected_path_accepted,
  w_graph_reachable_int_undirected_cut_rejected,
  w_graph_reachable_int_extra_es_rejected,
  w_graph_reachable_enum_isolated_selected_node_accepted,
  w_graph_reachable_enum_unreachable_selected_node_rejected,
  w_graph_reachable_enum_old_abi_root_last_rejected,
  w_graph_reachable_enum_out_of_range_to_rejected,
  w_graph_dreachable_int_isolated_selected_node_accepted,
  w_graph_dreachable_int_unreachable_selected_node_rejected,
  w_graph_dreachable_int_terminal_zero_rejected,
  w_graph_dreachable_enum_isolated_selected_node_accepted,
  w_graph_dreachable_enum_unreachable_selected_node_rejected,
  w_graph_dreachable_enum_from_to_length_mismatch_rejected,
  w_graph_dreachable_enum_out_of_range_to_rejected,
  w_graph_tree_int_path_accepted,
  w_graph_tree_int_cycle_rejected,
  w_graph_tree_int_unread_extra_edge_accepted,
  w_graph_tree_enum_path_accepted,
  w_graph_tree_enum_missing_node_selected_edge_rejected,
  w_graph_dtree_int_path_accepted,
  w_graph_dtree_int_cycle_rejected,
  w_graph_dtree_int_nonselected_node_accepted,
  w_graph_dtree_int_extra_node_rejected,
  w_graph_dtree_enum_path_accepted,
  w_graph_dtree_enum_length_mismatch_rejected,
  w_graph_path_int_path_accepted,
  w_graph_path_int_cycle_rejected,
  w_graph_path_enum_path_accepted,
  w_graph_path_enum_branch_rejected,
  w_graph_path_enum_old_abi_order_rejected,
  w_graph_dpath_int_path_accepted,
  w_graph_dpath_int_converging_edges_rejected,
  w_graph_dpath_enum_path_accepted,
  w_graph_dpath_enum_converging_edges_rejected,
  w_graph_bounded_path_int_weight_accepted,
  w_graph_bounded_path_int_weight_mismatch_rejected,
  w_graph_bounded_path_int_short_weight_rejected,
  w_graph_bounded_path_enum_weight_accepted,
  w_graph_bounded_path_enum_weight_mismatch_rejected,
  w_graph_bounded_path_enum_short_weight_rejected,
  w_graph_bounded_dpath_int_weight_accepted,
  w_graph_bounded_dpath_int_weight_mismatch_rejected,
  w_graph_bounded_dpath_enum_weight_accepted,
  w_graph_bounded_dpath_enum_weight_mismatch_rejected,
  w_graph_steiner_isolated_selected_root_accepted,
  w_graph_steiner_tree_accepted,
  w_graph_steiner_unselected_node_selected_edge_rejected,
  w_graph_steiner_weight_mismatch_rejected,
  w_graph_dsteiner_tree_accepted,
  w_graph_dsteiner_wrong_root_rejected,
  w_graph_dsteiner_weight_mismatch_rejected,
  w_graph_wst_tree_accepted,
  w_graph_wst_weight_mismatch_rejected,
  w_graph_wst_node_count_change_rejected,
  w_graph_dwst_tree_accepted,
  w_graph_dwst_wrong_root_rejected,
  w_graph_dwst_weight_mismatch_rejected
-- FIXTURES-LIST-END
]

/-- Registered instance -> checked value. -/
def fixtureValue (name : String) (args : List Value) : Option Bool :=
  allFixtures.foldr (fun f acc =>
    if f.name == name && toString (repr f.args) == toString (repr args) then
      some f.value
    else acc)
    none

/-- Split a list into chunks of at most `n` elements. -/
def chunked (n : Nat) : List α → List (List α)
  | [] => []
  | x :: xs =>
      if n = 0 then [(x :: xs)]
      else (x :: xs).take n :: chunked n ((x :: xs).drop n)
termination_by l => l.length
decreasing_by
  simp_wf
  have hpos : 0 < n := Nat.pos_of_ne_zero ‹n ≠ 0›
  exact Nat.sub_lt (by simp) hpos

/-- The `{"kind":"names"}` response: the checkable names (in chunks, so no
    line approaches a pipe buffer), every registered fixture, then
    `{"kind":"names-end"}`.  One JSON object per line. -/
def namesLines : List Json :=
  ((chunked 16 fullCheckableNames).map fun these =>
      Json.mkObj
        [ ("kind", Json.str "names-part")
        , ("predicates", Json.arr (these.toArray.map Json.str))])
  ++ allFixtures.map (fun f =>
       Json.mkObj
         [ ("kind", Json.str "fixture")
         , ("name", Json.str f.name)
         , ("args", Json.arr (f.args.map valueToJson).toArray)
         , ("value", Json.bool f.value)])
  ++ [Json.mkObj [("kind", Json.str "names-end")]]

/-- An error response line. -/
def bad (msg : String) : Json := Json.mkObj [("error", Json.str msg)]

/-- Answer one request.  A malformed request answers `{"error":...}` instead
    of exiting, so a protocol mistake is never mistaken for a verdict. -/
def handle (line : String) : IO Unit := do
  let s := line.trimAscii.toString
  match Json.parse s with
  | .error e => IO.println (Json.compress (bad e))
  | .ok j =>
    match (j.getObjVal? "kind").toOption.bind (fun k => k.getStr?.toOption) with
    | some "quit" => pure ()
    | some "names" => namesLines.forM fun l => IO.println (Json.compress l)
    | some "eval" =>
      match (j.getObjVal? "name").toOption.bind (fun k => k.getStr?.toOption),
            (j.getObjVal? "args").toOption.bind (fun a =>
              match a.getArr? with
              | .ok xs => xs.toList.mapM valueOfJson
              | .error _ => none) with
      | some name, some args =>
        match fixtureValue name args with
        | some v => IO.println (Json.compress (Json.mkObj
            [("lean", Json.bool v), ("source", Json.str "fixture"),
             ("decodes", Json.bool (globalsDecodes name args &&
                linearDecodes name args))]))
        | none => IO.println (Json.compress (Json.mkObj
            [("lean", Json.bool (fullInterpB ⟨name⟩ args)),
             ("source", Json.str "fullInterpB"),
             -- The value-level part of the `WellFormed` decodability gate
             -- (GC2): `false` means LeanFzn rejects the call as malformed.
             ("decodes", Json.bool (globalsDecodes name args &&
                linearDecodes name args))]))
      | some _, none => IO.println (Json.compress (bad "eval: bad \"args\""))
      | none, _ => IO.println (Json.compress (bad "eval: bad \"name\""))
    | some other => IO.println (Json.compress (bad s!"unknown kind {other}"))
    | none => IO.println (Json.compress (bad "missing \"kind\""))

/-- Read one line; `none` at EOF. -/
def getLineOrEof : IO (Option String) := do
  let line ← (← IO.getStdin).getLine
  return if line.isEmpty then none else some line

/-- Serve `<request>` lines until EOF.  The protocol is request/response, one
    line each, in order. -/
partial def loop : IO Unit := do
  match ← getLineOrEof with
  | none => return
  | some line => handle line; (← IO.getStdout).flush; loop

end Tests.Upstream.Predicates.ValueOracle

/-- Process entry point.  It is deliberately outside the namespace: a `lean_exe`
    target looks for the *root-level* `main`, and a namespaced one shadows
    nothing but is also not found there. -/
def main : IO Unit := Tests.Upstream.Predicates.ValueOracle.loop
