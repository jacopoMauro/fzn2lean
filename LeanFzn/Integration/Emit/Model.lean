/-
Purpose: Render source-model stores independently of any solving backend.
Dependencies: Emit.Basic supplies FlatZinc scalar rendering and separators.
DAG: source store -> shared output -> public Core or explicit legacy driver.
-/
import LeanFzn.Integration.Emit.Basic

namespace LeanFzn.Integration
open LeanFzn LeanFzn.Semantics

/-- Emit a solution text for the certified path's satisfying store
    (the FlatZinc convention, ending with the `----------`
    separator). Every declared variable must read a value — the
    SAT theorem guarantees it; a `none` read is a loud failure. -/
def certifiedEntriesFor (ds : List VarDeclItem) (store : Store) : List String :=
  ds.filterMap fun d =>
    match store (VarDeclItem.name d) with
    | some v => some (emitDeclEntry d v)
    | none => panic!
      s!"internal error: certified store has no value for \
         '{(VarDeclItem.name d).name}'"

/-- Emit all declared-variable entries for the certified path's satisfying
    store. Kept as a direct definition for existing proofs and callers. -/
def certifiedEntries (m : Model) (store : Store) : List String :=
  m.variables.filterMap fun d =>
    match store (VarDeclItem.name d) with
    | some v => some (emitDeclEntry d v)
    | none => panic!
      s!"internal error: certified store has no value for \
         '{(VarDeclItem.name d).name}'"

theorem certifiedEntriesFor_variables (m : Model) (store : Store) :
    certifiedEntriesFor m.variables store = certifiedEntries m store := rfl

/-- The annotation list of a variable declaration. -/
def varDeclAnns : VarDeclItem → List Annotation
  | .basic _ _ anns _ | .array _ _ anns _ => anns

/-- An annotation marks a declared variable for output when its name is
    `output_var` or `output_array`, in identifier or call form.  Annotation
    arguments are never inspected. -/
def isOutputAnnotation : Annotation → Bool
  | .ident x => x.name == "output_var" || x.name == "output_array"
  | .call x _ => x.name == "output_var" || x.name == "output_array"

/-- Whether a declared variable carries an `output_var` or `output_array`
    annotation in the parsed AST. -/
def isOutputDecl (d : VarDeclItem) : Bool :=
  (varDeclAnns d).any isOutputAnnotation

/-- Declared variables marked for FlatZinc text output, in declaration order. -/
def outputVariables (m : Model) : List VarDeclItem :=
  m.variables.filter isOutputDecl

/-- Emit only the output-selected declared-variable entries for `store`. -/
def selectedEntries (m : Model) (store : Store) : List String :=
  certifiedEntriesFor (outputVariables m) store

/-- Format a list of canonical entry lines with the FlatZinc separator. -/
def formatEntriesWithSeparator (entries : List String) : String :=
  "\n".intercalate entries ++ (if entries.isEmpty then "" else "\n") ++ solutionSeparator

/-- One complete solution text (entries then the separator). An
    optimisation driver (O1) can concatenate several of these and append
    `optimumMarker`. -/
def emitCertifiedSolution (m : Model) (store : Store) : String :=
  let entries := certifiedEntries m store
  "\n".intercalate entries ++ (if entries.isEmpty then "" else "\n") ++ solutionSeparator

/-- One projected FlatZinc solution text containing only `output_var` /
    `output_array` declarations in declaration order, followed by `----------`.
    When no declaration has an output annotation, emits `----------`. -/
def emitSelectedSolution (m : Model) (store : Store) : String :=
  formatEntriesWithSeparator (selectedEntries m store)


end LeanFzn.Integration
