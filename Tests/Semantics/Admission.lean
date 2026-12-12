/-
Purpose: Kernel-evaluated boundary regressions for T2 source admission.
Dependencies: Semantics.Admission and its explicit source/model predicates.
DAG: Source semantics -> admission -> these regression proof leaves.
-/
import LeanFzn.Semantics.Admission

open LeanFzn LeanFzn.Semantics LeanFzn.Semantics.Admission
namespace Tests.Semantics.Admission

def i (n : Int) : Expr := .basic (.lit (.int n))
def a (ns : List Int) : Expr := .array (ns.map (fun n => .lit (.int n)))
def model (name : String) (args : List Expr) : Model :=
  ⟨[], [], [], [⟨⟨name⟩, args, []⟩], .satisfy []⟩

example : admittedB (model "fzn_bin_packing" [i 1, a [1], a [1]]) = true := by decide
example : admittedB (model "fzn_bin_packing" [i (-1), a [], a []]) = false := by decide
example : admittedB (model "fzn_bin_packing" [i 1, a [1], a [-1]]) = false := by decide
example : admittedB (model "fzn_bin_packing" [i 1, a [1], a []]) = false := by decide
example : admittedB (model "fzn_cumulative" [a [0], a [1], a [0], i 0]) = true := by decide
example : admittedB (model "fzn_cumulative" [a [0], a [-1], a [0], i 0]) = false := by decide
-- A length mismatch is now a GC2 well-formedness error (exit 2), not an
-- admission error (exit 3): only the value contract remains here.
example : admittedB (model "fzn_cumulative" [a [], a [1], a [], i 0]) = true := by decide
example : admittedB (model "fzn_cumulatives_decomp"
    [a [0], a [0], a [1], a [0], a [], .basic (.lit (.bool true))]) = false := by decide
example : admittedB (model "fzn_geost" []) = false := by decide
example : admittedB (model "fzn_geost_bb" []) = false := by decide
example : admittedB (model "fzn_geost_smallest_bb" []) = false := by decide
example : admittedB (model "fzn_cost_mdd" []) = false := by decide
example : admittedB (model "fzn_mdd_nondet" []) = false := by decide
-- The unequal bound lengths are a GC2 gate failure, not an admission
-- failure; the closed variant's empty-cover value contract still holds.
example : admittedB (model "fzn_global_cardinality_low_up_closed"
    [a [], a [1], a [], a [0]]) = true := by decide
example : admittedB (model "fzn_global_cardinality_low_up_closed"
    [a [], a [], a [1], a [0]]) = false := by decide

-- C1 regression: BasicPredParamType.isPar classifies range/set parameter types as par.
example : BasicPredParamType.isPar (.intRange 1 5) = true := by decide
example : BasicPredParamType.isPar (.intSet [1, 3, 5]) = true := by decide
example : BasicPredParamType.isPar (.setOfIntRange 1 5) = true := by decide
example : BasicPredParamType.isPar (.setOfIntSet [1, 3]) = true := by decide
example : BasicPredParamType.isPar (.var (.par .int)) = false := by decide
example : acceptsB (.intRange 1 5) .int true = false := by decide
example : acceptsB (.intRange 1 5) .int false = true := by decide
example : acceptsB (.setOfIntRange 1 5) .setOfInt true = false := by decide
example : acceptsB (.setOfIntRange 1 5) .setOfInt false = true := by decide

-- C2 regression: incompatible shadowing of built-ins/globals is rejected by admission,
-- while compatible external re-declarations and unused unknown predicates are admitted.
private def predModel (p : PredicateItem) : Model :=
  ⟨[p], [], [], [], .satisfy []⟩

example : admittedB (predModel ⟨⟨"all_different"⟩,
    [⟨.array .int (.var (.par .setOfInt)), ⟨"xs"⟩⟩]⟩) = false := by decide
example : admittedB (predModel ⟨⟨"int_eq"⟩,
    [⟨.basic (.var (.par .int)), ⟨"x"⟩⟩]⟩) = false := by decide
example : admittedB (predModel ⟨⟨"int_lin_eq"⟩,
    [⟨.array .int (.var (.par .int)), ⟨"as"⟩⟩,
     ⟨.array .int (.var (.par .int)), ⟨"bs"⟩⟩,
     ⟨.basic (.var (.par .int)), ⟨"c"⟩⟩]⟩) = false := by decide
example : admittedB (predModel ⟨⟨"fzn_all_different_int"⟩,
    [⟨.array .int (.var (.par .int)), ⟨"xs"⟩⟩]⟩) = true := by decide
example : admittedB (predModel ⟨⟨"my_unused_pred"⟩,
    [⟨.basic (.var (.par .int)), ⟨"x"⟩⟩]⟩) = true := by decide

-- M2 regression: unrepresentable nested-matrix globals are rejected by admission (exit 3).
example : admittedB (model "fzn_diffn_k" []) = false := by decide
example : admittedB (model "fzn_diffn_nonstrict_k" []) = false := by decide
example : admittedB (model "fzn_lex2" []) = false := by decide
example : admittedB (model "fzn_strict_lex2" []) = false := by decide
example : admittedB (model "fzn_lex_chain_less_int" []) = false := by decide
example : admittedB (model "fzn_lex_chain_lesseq_int" []) = false := by decide
example : admittedB (model "fzn_lex_chain_lesseq_orbitope" []) = false := by decide
example : admittedB (model "fzn_lex_chain_greater_int" []) = false := by decide
example : admittedB (model "fzn_lex_chain_greatereq_int" []) = false := by decide
example : admittedB (model "fzn_lex_chain_greatereq_orbitope" []) = false := by decide

end Tests.Semantics.Admission
