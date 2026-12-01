/-
Purpose: Close the solver-to-checker text boundary: actual certified emission
has independent solution syntax, parses completely, and preserves every value.
Dependencies: TokenRoundTrip supplies syntax/value derivations, LexerLayout
verifies rendered text, and SolutionParser/SolutionSeparators connect the real
parser and status-marker handling to those independent derivations.
DAG: emitter + lexical/syntactic proofs -> Emit.RoundTrip; runtime emission does
not import this proof module.
-/
import LeanFzn.Integration.Emit.TokenRoundTrip
import LeanFzn.Checker.Proofs.SolutionParser
import LeanFzn.Checker.Proofs.SolutionSeparators
import LeanFzn.Parser.Proofs.LexerRender
import LeanFzn.Parser.Proofs.LexerLayout

namespace LeanFzn.Integration
open LeanFzn LeanFzn.Semantics LeanFzn.Checker.Solution LeanFzn.Parser.Lexer

/-- Stripping the actual emitter's status marker preserves every assignment,
and gives exactly the canonically rendered declaration token chunks. -/
theorem strip_emitCertifiedSolution (m : Model) (store : Store)
    (hn : ∀ d ∈ m.variables, PrintableSolutionName d.name.name)
    (h : ∀ d ∈ m.variables, ∃ v, store d.name = some v ∧ DeclValueFits d v) :
    stripSeparators (emitCertifiedSolution m store) =
      String.intercalate "\n"
        ((emittedStoreTokenLines m.variables store).map renderSolutionTokens) := by
  rw [emitCertifiedSolution, certifiedEntries_eq_render]
  apply stripSeparators_terminated
  · intro line hl
    obtain ⟨ts, hts, rfl⟩ := List.mem_map.mp hl
    exact renderSolutionTokens_noNewline ts
      (printable_emittedStoreTokenLines m.variables store hn h ts hts)
  · intro line hl
    obtain ⟨ts, hts, rfl⟩ := List.mem_map.mp hl
    obtain ⟨d, hd, hlookup⟩ := List.mem_filterMap.mp hts
    obtain ⟨v, hv, _⟩ := h d hd
    simp only [hv, Option.map_some, Option.some.injEq] at hlookup
    subst ts
    exact renderSolutionTokens_ident_notStatus (hn d hd)

/-- The actual declaration-aware solver output has independently specified
solution syntax and exactly the normalized values emitted for its typed store. -/
theorem emitCertifiedSolution_grammar (m : Model) (store : Store)
    (hn : ∀ d ∈ m.variables, PrintableSolutionName d.name.name)
    (h : ∀ d ∈ m.variables, ∃ v, store d.name = some v ∧ DeclValueFits d v) :
    SolutionGrammar (stripSeparators (emitCertifiedSolution m store))
      (emittedStoreEntries m.variables store) := by
  refine ⟨(emittedStoreTokenLines m.variables store).flatten.toArray, ?_, ?_⟩
  · rw [strip_emitCertifiedSolution m store hn h]
    exact tokenize_renderSolutionTokenLines _
      (printable_emittedStoreTokenLines m.variables store hn h)
  · simpa only [List.toList_toArray] using
      emittedStoreTokens_grammar m.variables store h

/-- Full string-level solver/checker round trip. This is about the real
`emitCertifiedSolution`, not a token-only surrogate or a parser-success
precondition. Legal names and the ordinary store typing contract suffice. -/
theorem parse_emitCertifiedSolution (m : Model) (store : Store)
    (hn : ∀ d ∈ m.variables, PrintableSolutionName d.name.name)
    (h : ∀ d ∈ m.variables, ∃ v, store d.name = some v ∧ DeclValueFits d v) :
    parseSolution (stripSeparators (emitCertifiedSolution m store)) =
      .ok (emittedStoreEntries m.variables store) := by
  exact parseSolution_eq_ok_iff_grammar.mpr (emitCertifiedSolution_grammar m store hn h)

/-- A satisfying store supplies the output typing contract automatically.
Identifier legality is separate because static model semantics admits raw
`String` names; it is not a hypothesis about the parser's behavior. -/
theorem parse_emitCertifiedSolution_of_satisfies
    {sig : SigEnv} {pred : PredicateInterpretation} {m : Model} {store : Store}
    (hs : Satisfies sig pred m store)
    (hn : ∀ d ∈ m.variables, PrintableSolutionName d.name.name) :
    parseSolution (stripSeparators (emitCertifiedSolution m store)) =
      .ok (emittedStoreEntries m.variables store) := by
  exact parse_emitCertifiedSolution m store hn
    (fun _ hd => declValueFits_of_satisfiesDyn hs.2 hd)

/-- The complete semantic round trip: all and only the declared names are
read, in order, every decoded assignment denotes its original store value,
and every declared variable is represented. Set equality is extensional and
array equality compares corresponding scalar values in their original order. -/
theorem emitCertifiedSolution_roundTrip
    {sig : SigEnv} {pred : PredicateInterpretation} {m : Model} {store : Store}
    (hs : Satisfies sig pred m store)
    (hn : ∀ d ∈ m.variables, PrintableSolutionName d.name.name) :
    ∃ es,
      parseSolution (stripSeparators (emitCertifiedSolution m store)) = .ok es ∧
      es.map Entry.name = m.variables.map (fun d => d.name.name) ∧
      (∀ e ∈ es, ∃ d ∈ m.variables, ∃ v,
        e.name = d.name.name ∧ store d.name = some v ∧ SolValueMatches e.value v) ∧
      (∀ d ∈ m.variables, ∃ v, store d.name = some v ∧
        emittedDeclEntry d v ∈ es ∧ SolValueMatches (emittedDeclEntry d v).value v) := by
  have hfit : ∀ d ∈ m.variables, ∃ v, store d.name = some v ∧ DeclValueFits d v :=
    fun _ hd => declValueFits_of_satisfiesDyn hs.2 hd
  refine ⟨emittedStoreEntries m.variables store,
    parse_emitCertifiedSolution_of_satisfies hs hn,
    emittedStoreEntries_names m.variables store hfit,
    emittedStoreEntries_denote m.variables store hfit, ?_⟩
  intro d hd
  obtain ⟨v, hv, htyped⟩ := hfit d hd
  exact ⟨v, hv, emittedStoreEntries_covers hd hv, emittedDeclEntry_denotes htyped⟩

/-! ## Output selection (`output_var` / `output_array`) and projection theorems -/

/-- Stripping the status marker from projected output preserves the canonical
    token lines for `outputVariables m`. -/
theorem strip_emitSelectedSolution (m : Model) (store : Store)
    (hn : ∀ d ∈ outputVariables m, PrintableSolutionName d.name.name)
    (h : ∀ d ∈ outputVariables m, ∃ v, store d.name = some v ∧ DeclValueFits d v) :
    stripSeparators (emitSelectedSolution m store) =
      String.intercalate "\n"
        ((emittedStoreTokenLines (outputVariables m) store).map renderSolutionTokens) := by
  rw [emitSelectedSolution, formatEntriesWithSeparator, selectedEntries_eq_render]
  apply stripSeparators_terminated
  · intro line hl
    obtain ⟨ts, hts, rfl⟩ := List.mem_map.mp hl
    exact renderSolutionTokens_noNewline ts
      (printable_emittedStoreTokenLines (outputVariables m) store hn h ts hts)
  · intro line hl
    obtain ⟨ts, hts, rfl⟩ := List.mem_map.mp hl
    obtain ⟨d, hd, hlookup⟩ := List.mem_filterMap.mp hts
    obtain ⟨v, hv, _⟩ := h d hd
    simp only [hv, Option.map_some, Option.some.injEq] at hlookup
    subst ts
    exact renderSolutionTokens_ident_notStatus (hn d hd)

/-- Projected output satisfies the independent solution grammar at the
    selected-variable entries. -/
theorem emitSelectedSolution_grammar (m : Model) (store : Store)
    (hn : ∀ d ∈ outputVariables m, PrintableSolutionName d.name.name)
    (h : ∀ d ∈ outputVariables m, ∃ v, store d.name = some v ∧ DeclValueFits d v) :
    SolutionGrammar (stripSeparators (emitSelectedSolution m store))
      (emittedStoreEntries (outputVariables m) store) := by
  refine ⟨(emittedStoreTokenLines (outputVariables m) store).flatten.toArray, ?_, ?_⟩
  · rw [strip_emitSelectedSolution m store hn h]
    exact tokenize_renderSolutionTokenLines _
      (printable_emittedStoreTokenLines (outputVariables m) store hn h)
  · simpa only [List.toList_toArray] using
      emittedStoreTokens_grammar (outputVariables m) store h

/-- Projected solution text parses to the exact decoded entries of
    `outputVariables m`. -/
theorem parse_emitSelectedSolution (m : Model) (store : Store)
    (hn : ∀ d ∈ outputVariables m, PrintableSolutionName d.name.name)
    (h : ∀ d ∈ outputVariables m, ∃ v, store d.name = some v ∧ DeclValueFits d v) :
    parseSolution (stripSeparators (emitSelectedSolution m store)) =
      .ok (emittedStoreEntries (outputVariables m) store) :=
  parseSolution_eq_ok_iff_grammar.mpr (emitSelectedSolution_grammar m store hn h)

/-- A satisfying store automatically supplies store typing for projected output. -/
theorem parse_emitSelectedSolution_of_satisfies
    {sig : SigEnv} {pred : PredicateInterpretation} {m : Model} {store : Store}
    (hs : Satisfies sig pred m store)
    (hn : ∀ d ∈ m.variables, PrintableSolutionName d.name.name) :
    parseSolution (stripSeparators (emitSelectedSolution m store)) =
      .ok (emittedStoreEntries (outputVariables m) store) := by
  apply parse_emitSelectedSolution m store
  · intro d hd
    exact hn d (List.mem_filter.mp hd).1
  · intro d hd
    exact declValueFits_of_satisfiesDyn hs.2 (List.mem_filter.mp hd).1

/-- **W8 projection theorem:** Projected output parses cleanly, is an
    order-preserving sublist of full certified output, preserves the exact
    `output_var`/`output_array` declaration order, matches each store value,
    and omits no output-annotated declaration. -/
theorem emitSelectedSolution_projection
    {sig : SigEnv} {pred : PredicateInterpretation} {m : Model} {store : Store}
    (hs : Satisfies sig pred m store)
    (hn : ∀ d ∈ m.variables, PrintableSolutionName d.name.name) :
    ∃ es full,
      parseSolution (stripSeparators (emitSelectedSolution m store)) = .ok es ∧
      parseSolution (stripSeparators (emitCertifiedSolution m store)) = .ok full ∧
      List.Sublist es full ∧
      es.map Entry.name = (outputVariables m).map (fun d => d.name.name) ∧
      (∀ e ∈ es, ∃ d ∈ m.variables, ∃ v,
        isOutputDecl d = true ∧ e.name = d.name.name ∧
        store d.name = some v ∧ SolValueMatches e.value v) ∧
      (∀ d ∈ m.variables, isOutputDecl d = true →
        ∃ v, store d.name = some v ∧
          emittedDeclEntry d v ∈ es ∧ SolValueMatches (emittedDeclEntry d v).value v) := by
  have hfit_sel : ∀ d ∈ outputVariables m, ∃ v, store d.name = some v ∧ DeclValueFits d v :=
    fun _ hd => declValueFits_of_satisfiesDyn hs.2 (List.mem_filter.mp hd).1
  refine ⟨emittedStoreEntries (outputVariables m) store,
    emittedStoreEntries m.variables store,
    parse_emitSelectedSolution_of_satisfies hs hn,
    parse_emitCertifiedSolution_of_satisfies hs hn,
    emittedStoreEntries_outputVariables_sublist m store,
    emittedStoreEntries_names (outputVariables m) store hfit_sel, ?_, ?_⟩
  · intro e he
    obtain ⟨d, hdsel, v, hname, hv, hmatch⟩ :=
      emittedStoreEntries_denote (outputVariables m) store hfit_sel e he
    exact ⟨d, (List.mem_filter.mp hdsel).1, v,
      (List.mem_filter.mp hdsel).2, hname, hv, hmatch⟩
  · intro d hd hout
    have hdsel : d ∈ outputVariables m := List.mem_filter.mpr ⟨hd, hout⟩
    obtain ⟨v, hv, htyped⟩ := hfit_sel d hdsel
    exact ⟨v, hv, emittedStoreEntries_covers hdsel hv, emittedDeclEntry_denotes htyped⟩

/-- **W8 filter-projection theorem:** When declaration names are unique (as
    guaranteed by `WellFormed`), the decoded selected-output entries are
    literally the full decoded entries filtered by `outputVariables m`. -/
theorem emitSelectedSolution_filter_projection
    {sig : SigEnv} {pred : PredicateInterpretation} {m : Model} {store : Store}
    (hs : Satisfies sig pred m store)
    (hn : ∀ d ∈ m.variables, PrintableSolutionName d.name.name)
    (hnd : (m.variables.map (fun d => d.name.name)).Nodup) :
    ∃ es full,
      parseSolution (stripSeparators (emitSelectedSolution m store)) = .ok es ∧
      parseSolution (stripSeparators (emitCertifiedSolution m store)) = .ok full ∧
      es = full.filter (fun e => ((outputVariables m).map (fun d => d.name.name)).contains e.name) := by
  refine ⟨emittedStoreEntries (outputVariables m) store,
    emittedStoreEntries m.variables store,
    parse_emitSelectedSolution_of_satisfies hs hn,
    parse_emitCertifiedSolution_of_satisfies hs hn,
    emittedStoreEntries_outputVariables_eq_filter m store hnd⟩

end LeanFzn.Integration
