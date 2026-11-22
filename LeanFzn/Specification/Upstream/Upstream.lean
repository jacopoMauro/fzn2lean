/-
# The upstream reference semantics for the solver-compiled fragment

Purpose: `UpstreamHolds` — the truth of a compiled FlatZinc constraint under
  the MiniZinc 2.10.1 documentation and the pinned stdlib decompositions,
  defined without sharing code with the project's `fullInterp`.
Imports: `LeanFzn.Syntax.AST` only (plus the Lean core library).  This module
  belongs to the boundary-restricted library `LeanFzn/Specification/Upstream/`
  and must not import `Semantics`, `Checker`, `Compiler`, `Engine`, `Parser` or
  `Integration`; `audits/check_module_boundaries.py` enforces the rule.
DAG: AST -> this module -> (UpstreamLink: equivalences and solver theorems).

## Shape

The evaluated arguments of a compiled occurrence have a *decoded shape*: the
constructor tags and the decoded contents the decomposition needs.  Rather
than one decoder per family, the shape is factored out once:

* `IsInts xs is` — `xs` is the value list of the integer list `is`;
* `IsBools xs bs` — `xs` is the value list of the Boolean list `bs`;
* `IsConstSet v ss` — `v` is a set literal with a constant deployment `ss`.

Every family is then stated over the decoded values under that hypothesis.
The hypothesis is exactly the typing hypothesis FlatZinc's signature supplies
(a `var int` argument holds an integer, …), and `UpstreamLink` proves from P0's
admission premise that every compiled occurrence satisfies it.

A name outside the compiled fragment, or an argument list of the wrong length
or with the wrong constructor tag, is `False`: an unmodelled constraint is
never silently true.
-/
import LeanFzn.Syntax.AST

namespace LeanFzn.Specification.Upstream

open LeanFzn

/-! ## Values

The library owns its value grammar: `LeanFzn.Syntax.AST` has no `Value` type
(`Value` lives in `LeanFzn.Semantics.Model`, which this library may not
import), and a reference semantics must talk about the concrete argument
values of a constraint call.  `Val` is exactly the part of the argument
grammar the compiled families use: integers, Booleans, integer sets and
arrays.  `LeanFzn.Specification.UpstreamLink` proves that the checker's own
`LeanFzn.Semantics.Value` corresponds to `Val` (`Pair`). -/

/-- A concrete FlatZinc value, restricted to the compiled fragment. -/
inductive Val where
  | int (i : Int)
  | bool (b : Bool)
  | setOfInt (s : SetLiteral)
  | array (vs : List Val)


/-! ## Decoded shapes -/

/-- `xs` is the evaluated value list of the integer list `is`. -/
inductive IsInts : List Val → List Int → Prop
  | nil : IsInts [] []
  | cons {x : Int} {xs : List Val} {is : List Int} :
      IsInts xs is → IsInts (Val.int x :: xs) (x :: is)

/-- `xs` is the evaluated value list of the Boolean list `bs`. -/
inductive IsBools : List Val → List Bool → Prop
  | nil : IsBools [] []
  | cons {b : Bool} {xs : List Val} {bs : List Bool} :
      IsBools xs bs → IsBools (Val.bool b :: xs) (b :: bs)

/-- A constant integer set, deployed from the AST's set literal.  Members of
    `{...}` are the listed integers; members of `lo..hi` are every integer in
    the closed interval (a reversed interval is empty, R1 of
    `specification/flatzinc_specification_assumptions.md`). -/
def setMembers : SetLiteral → List Int
  | .intSet xs => xs
  | .intRange lo hi => (List.range (hi + 1 - lo).toNat).map (fun k => lo + (Int.ofNat k))

/-- `v` is the set literal `s`, so the decomposition reads the constant set
    `s`'s member list.  A `var set of int` variable is not a literal and so
    has no constant deployment here. -/
def IsConstSet : Val → SetLiteral → Prop
  | .setOfInt s, t => s = t
  | _, _ => False

/-! ## Integer families

`specification/minizinc-2.10.1/lib-flatzinc-int.html` and
`share/minizinc/std/flatzinc_builtins.mzn` from the pinned MiniZinc 2.10.1
tree (`upstream_commit` in
`specification/minizinc-2.10.1/semantic_conformance.json`).  Line references
are to `flatzinc_builtins.mzn` unless another file is named.  The decompositions
themselves are installed by `audits/install_oracles.sh` under
`tmp/oracles/minizinc/share/minizinc/std/`. -/

/-- `int_eq(x, y)`: `x = y`.  Source: `flatzinc_builtins.mzn` line 19. -/
def IntEq (x y : Int) : Prop := x = y

/-- `int_ne(x, y)`: `x ≠ y`.  Source: `flatzinc_builtins.mzn` line 46. -/
def IntNe (x y : Int) : Prop := x ≠ y

/-- `int_le(x, y)`: `x ≤ y`.  Source: `flatzinc_builtins.mzn` line 22. -/
def IntLe (x y : Int) : Prop := x ≤ y

/-- `int_lt(x, y)`: `x < y`.  Source: `flatzinc_builtins.mzn` line 48. -/
def IntLt (x y : Int) : Prop := x < y

/-- `int_plus(x, y, z)`: `x + y = z`.  Source: line 28. -/
def IntPlus (x y z : Int) : Prop := z = x + y

/-- `int_times(x, y, z)`: `x * y = z`.  Source: line 59. -/
def IntTimes (x y z : Int) : Prop := z = x * y

/-- `int_min(x, y, z)`: `min(x, y) = z`.  Source: line 49. -/
def IntMin (x y z : Int) : Prop := z = min x y

/-- `int_max(x, y, z)`: `max(x, y) = z`.  Source: line 47. -/
def IntMax (x y z : Int) : Prop := z = max x y

/-- `int_div(x, y, z)`: `x / y = z` with the quotient *truncated* toward zero
    ("rounded to the value closest to zero", line 43).  `div_t`
    (`stdlib/stdlib_internal.mzn` lines 2746-2750) is defined only for a
    nonzero divisor; G2 of `specification/flatzinc_specification_assumptions.md`
    records that a zero divisor is not defined, so this predicate is `False`
    there. -/
def IntDiv (x y z : Int) : Prop := y ≠ 0 ∧ z = Int.tdiv x y

/-- `int_mod(x, y, z)`: `x mod y = z`, nonzero divisor.  `mod_t`
    (`stdlib/stdlib_internal.mzn` lines 2770-2774) delegates to `int_mod`
    itself, so the truncating remainder is stated from the handbook text;
    G2 records the zero-divisor case.  Source: line 58. -/
def IntMod (x y z : Int) : Prop := y ≠ 0 ∧ z = Int.tmod x y

/-- `int_abs(x, y)`: `y` is the absolute value of `x`.  Source: line 18. -/
def IntAbs (x y : Int) : Prop := y = (if x < 0 then -x else x)

/-- Sum of the pair-wise products of two index-aligned integer lists, `none`
    when their lengths differ (the FlatZinc signature gives `as` and `xs` the
    same index set). -/
def dot (as_ xs : List Int) : Option Int :=
  match as_, xs with
  | [], [] => some 0
  | a :: as_, x :: xs =>
      match dot as_ xs with
      | some r => some (a * x + r)
      | none => none
  | _, _ => none

/-- `int_lin_eq(as, xs, y)`: `y = Σ_i as[i]*xs[i]`.  Source: line 30 and
    `lib-flatzinc-int.html`. -/
def IntLinEq (as_ xs : List Int) (y : Int) : Prop := dot as_ xs = some y

/-- `int_lin_le(as, xs, y)`: `Σ_i as[i]*xs[i] ≤ y`.  Source: line 44. -/
def IntLinLe (as_ xs : List Int) (y : Int) : Prop := ∃ d, dot as_ xs = some d ∧ d ≤ y

/-- `int_lin_ne(as, xs, y)`: `y ≠ Σ_i as[i]*xs[i]`.  Source: line 32. -/
def IntLinNe (as_ xs : List Int) (y : Int) : Prop := ∃ d, dot as_ xs = some d ∧ d ≠ y

/-- Maximum of an integer list, `none` on the empty list. -/
def maxList : List Int → Option Int
  | [] => none
  | m :: rest => some (rest.foldl (fun acc x => max acc x) m)

/-- Minimum of an integer list, `none` on the empty list. -/
def minList : List Int → Option Int
  | [] => none
  | m :: rest => some (rest.foldl (fun acc x => min acc x) m)

/-- `array_int_maximum(m, xs)`: `m` is the maximum of `xs` (`|xs| > 0`).
    Source: line 303 and `redefinitions-2.0.mzn` lines 9-16 (a running
    `max` fold with `m = y[u]`). -/
def ArrayIntMaximum (m : Int) (xs : List Int) : Prop := maxList xs = some m

/-- `array_int_minimum(m, xs)`: `m` is the minimum of `xs` (`|xs| > 0`).
    Source: line 307 and `redefinitions-2.0.mzn` lines 27-34. -/
def ArrayIntMinimum (m : Int) (xs : List Int) : Prop := minList xs = some m

/-- `array_int_element(i, xs, y)` and `array_var_int_element(i, xs, y)`:
    `xs[i] = y` (`element_int.mzn` line 5, "Requires that 'y' is the ith
    element of the array 'x'").  FlatZinc arrays are `1..n`, so the element
    at `i` is the list entry at zero-based position `i-1`; `i` outside `1..n`
    is `False`.  Source: lines 274 and 282. -/
def ArrayIntElementAt (i : Int) (xs : List Int) (y : Int) : Prop :=
  xs[(i - 1).toNat]? = some y

/-! ## Boolean families

`flatzinc_builtins.mzn` lines 65-96; the Boolean builtins are relational
(`bool_and(x, y, b)` constrains `b ↔ x ∧ y`). -/

/-- `bool_eq(x, y)`: `x = y`.  Source: line 75. -/
def BoolEq (x y : Bool) : Prop := x = y

/-- `bool_not(x, y)`: `y = ¬x`.  Source: line 92. -/
def BoolNot (x y : Bool) : Prop := y = !x

/-- `bool_and(x, y, b)`: `b ↔ x ∧ y`.  Source: line 69. -/
def BoolAnd (x y b : Bool) : Prop := b = (x && y)

/-- `bool_or(x, y, b)`: `b ↔ x ∨ y`.  Source: line 94. -/
def BoolOr (x y b : Bool) : Prop := b = (x || y)

/-- `bool_xor(x, y, b)`: `b ↔ x ⊕ y`.  Source: line 96. -/
def BoolXor (x y b : Bool) : Prop := b = (x ^^ y)

/-- `bool2int(x, y)`: `y ∈ {0,1}` and `x ↔ y = 1`.  Source: line 65. -/
def Bool2Int (x : Bool) (y : Int) : Prop := y = (if x then 1 else 0)

/-- `bool_clause(xs, ys)`: `⋁_i xs[i] ∨ ⋁_j ¬ys[j]`.  Source: lines 73-76. -/
def BoolClause (xs ys : List Bool) : Prop :=
  (∃ x ∈ xs, x = true) ∨ (∃ y ∈ ys, y = false)

/-- `array_bool_and(xs, b)`: `b ↔ ⋀_i xs[i]`.  Source: line 268. -/
def ArrayBoolAnd (xs : List Bool) (b : Bool) : Prop := b = xs.all id

/-- `array_bool_xor(xs)`: `⊕_i xs[i]`, an odd number of `true`s.
    Source: line 270. -/
def ArrayBoolXor (xs : List Bool) : Prop := (xs.count true) % 2 = 1

/-- `array_var_bool_element(i, xs, y)`: `xs[i] = y`, read as the integer
    element is.  Source: line 280 and `element_bool.mzn`. -/
def ArrayBoolElementAt (i : Int) (xs : List Bool) (y : Bool) : Prop :=
  xs[(i - 1).toNat]? = some y

/-! ## Reified families

`specification/minizinc-2.10.1/lib-flatzinc-reification.html`; every
declaration is "Constrains \a b ↔ P" for the plain predicate `P`.  The chapter
says the `false` direction is checked outward and the `true` direction is used
to propagate, and that together they give the equivalence, so the reference
semantics states `b = true ∧ P` or `b = false ∧ ¬P`. -/

/-- Reification of a deterministic Boolean relation: `b` is `p`'s value. -/
def ReifiesB (p b : Bool) : Prop := b = p

/-- Reification of a proposition: `b = true ∧ P` or `b = false ∧ ¬P`. -/
def Reifies (P : Prop) (b : Bool) : Prop := (b = true ∧ P) ∨ (b = false ∧ ¬ P)

/-- `int_eq_reif(x, y, b)`: `b ↔ x = y`.  Source: line 20. -/
def IntEqReif (x y : Int) (b : Bool) : Prop := ReifiesB (x = y) b

/-- `int_ne_reif(x, y, b)`: `b ↔ x ≠ y`.  Source: line 50. -/
def IntNeReif (x y : Int) (b : Bool) : Prop := ReifiesB (x ≠ y) b

/-- `int_le_reif(x, y, b)`: `b ↔ x ≤ y`.  Source: line 23. -/
def IntLeReif (x y : Int) (b : Bool) : Prop := ReifiesB (x ≤ y) b

/-- `int_lt_reif(x, y, b)`: `b ↔ x < y`.  Source: line 49. -/
def IntLtReif (x y : Int) (b : Bool) : Prop := ReifiesB (x < y) b

/-- `int_lin_eq_reif(as, xs, y, b)`: `b ↔ y = Σ_i as[i]*xs[i]`.
    Source: line 31. -/
def IntLinEqReif (as_ xs : List Int) (y : Int) (b : Bool) : Prop :=
  Reifies (IntLinEq as_ xs y) b

/-- `int_lin_le_reif(as, xs, y, b)`: `b ↔ Σ_i as[i]*xs[i] ≤ y`.  Source:
    line 45. -/
def IntLinLeReif (as_ xs : List Int) (y : Int) (b : Bool) : Prop :=
  Reifies (IntLinLe as_ xs y) b

/-- `int_lin_ne_reif(as, xs, y, b)`: `b ↔ y ≠ Σ_i as[i]*xs[i]`.  Source:
    line 34. -/
def IntLinNeReif (as_ xs : List Int) (y : Int) (b : Bool) : Prop :=
  Reifies (IntLinNe as_ xs y) b

/-- `bool_eq_reif(x, y, b)`: `b ↔ x = y`.  Source: line 77. -/
def BoolEqReif (x y b : Bool) : Prop := ReifiesB (x = y) b

/-- `bool_le_reif(x, y, b)`: `b ↔ x ≤ y`.  Source: line 79. -/
def BoolLeReif (x y b : Bool) : Prop := ReifiesB (x ≤ y) b

/-- `bool_lt_reif(x, y, b)`: `b ↔ x < y`.  Source: line 88. -/
def BoolLtReif (x y b : Bool) : Prop := ReifiesB (x < y) b

/-- `bool_clause_reif(xs, ys, b)`: `b ↔ ⋁_i xs[i] ∨ ⋁_j ¬ys[j]`.
    Source: line 301 and `redefinitions-2.0.mzn` lines 4-7
    (`clause(xs, ys ++ [b]) /\ ...`), the same equivalence. -/
def BoolClauseReif (xs ys : List Bool) (b : Bool) : Prop :=
  Reifies (BoolClause xs ys) b

/-! ## Globals -/

/-- `all_different(xs)`: the elements are pairwise distinct.
    Source: `fzn_all_different_int.mzn` line 5 and `all_different.mzn`
    line 20 ("Constrain the elements in the array \a xs to be pairwise
    different"). -/
def AllDifferent (xs : List Int) : Prop :=
  ∀ i, (h : i < xs.length) → ∀ j, (h' : j < xs.length) → i < j → xs[i] ≠ xs[j]

/-- `set_in(x, s)`: `x ∈ s` for a constant set `s`.  Source: line 62. -/
def SetIn (x : Int) (s : SetLiteral) : Prop := ∃ m, m ∈ setMembers s ∧ m = x

theorem setIn_iff (x : Int) (s : SetLiteral) : SetIn x s ↔ x ∈ setMembers s := by
  unfold SetIn
  exact ⟨fun ⟨m, hm, hmx⟩ => hmx ▸ hm, fun h => ⟨x, h, rfl⟩⟩

/-- `set_in_reif(x, s, b)`: `b ↔ x ∈ s` for a constant set `s`.
    Source: line 136. -/
def SetInReif (x : Int) (s : SetLiteral) (b : Bool) : Prop :=
  (b = true ∧ SetIn x s) ∨ (b = false ∧ ¬ SetIn x s)

/-! ## The dispatch -/

/-- The upstream meaning of the constraint call `n` on the argument list
    `args`: the family relations are *decoded first*, and a list of the right
    length whose arguments do not decode is `False` (never silently true). -/
def UpstreamHolds (n : String) (args : List Val) : Prop :=
  match n, args with
  | "int_eq", [.int x, .int y] => IntEq x y
  | "int_ne", [.int x, .int y] => IntNe x y
  | "int_le", [.int x, .int y] => IntLe x y
  | "int_lt", [.int x, .int y] => IntLt x y
  | "int_plus", [.int x, .int y, .int z] => IntPlus x y z
  | "int_times", [.int x, .int y, .int z] => IntTimes x y z
  | "int_min", [.int x, .int y, .int z] => IntMin x y z
  | "int_max", [.int x, .int y, .int z] => IntMax x y z
  | "int_div", [.int x, .int y, .int z] => IntDiv x y z
  | "int_mod", [.int x, .int y, .int z] => IntMod x y z
  | "int_abs", [.int x, .int y] => IntAbs x y
  | "bool_not", [.bool x, .bool y] => BoolNot x y
  | "bool_and", [.bool x, .bool y, .bool b] => BoolAnd x y b
  | "bool_or", [.bool x, .bool y, .bool b] => BoolOr x y b
  | "bool_eq", [.bool x, .bool y] => BoolEq x y
  | "bool_xor", [.bool x, .bool y, .bool b] => BoolXor x y b
  | "bool2int", [.bool x, .int y] => Bool2Int x y
  | "int_eq_reif", [.int x, .int y, .bool b] => IntEqReif x y b
  | "int_ne_reif", [.int x, .int y, .bool b] => IntNeReif x y b
  | "int_le_reif", [.int x, .int y, .bool b] => IntLeReif x y b
  | "int_lt_reif", [.int x, .int y, .bool b] => IntLtReif x y b
  | "set_in_reif", [.int x, .setOfInt s, .bool b] => SetInReif x s b
  | "set_in", [.int x, .setOfInt s] => SetIn x s
  | _, _ => False

/-- The names with an upstream reading: exactly the compiled fragment of
    README ("accepted constraint families"). -/
def upstreamNames : List String :=
  ["int_eq", "int_ne", "int_le", "int_lt", "int_plus", "int_times",
   "int_min", "int_max", "int_div", "int_mod", "int_abs", "int_lin_eq",
   "int_lin_le", "int_lin_ne", "array_int_maximum", "array_int_minimum",
   "array_int_element", "array_var_int_element", "bool_not", "bool_and",
   "bool_or", "bool_eq", "bool_xor", "bool2int", "bool_clause",
   "array_bool_and", "array_var_bool_element", "int_eq_reif", "int_ne_reif",
   "int_le_reif", "int_lt_reif", "int_lin_eq_reif", "int_lin_le_reif",
   "int_lin_ne_reif", "bool_clause_reif", "all_different", "set_in",
   "set_in_reif"]



/-! ## Shape lemmas: `IsInts`/`IsBools` are unique

The decoding hypotheses are functional: a value list determines its integer
list (if any) and its Boolean list (if any).  These lemmas let the
equivalence proofs at the link layer replace a quantified hypothesis by the
decoded value it forces. -/

namespace IsInts

/-- `IsInts` is a function of its right argument. -/
theorem uniq {xs : List Val} {is js : List Int} (h1 : IsInts xs is) (h2 : IsInts xs js) :
    is = js := by
  induction h1 with
  | nil => cases h2; rfl
  | cons ih =>
      cases h2 with
      | cons h2' =>
        have h := uniq ih h2'
        simp [h]

end IsInts

namespace IsBools

/-- `IsBools` is a function of its left argument. -/
theorem uniq {xs : List Val} {bs cs : List Bool} (h1 : IsBools xs bs) (h2 : IsBools xs cs) :
    bs = cs := by
  induction h1 with
  | nil => cases h2; rfl
  | cons ih =>
      cases h2 with
      | cons h2' =>
        have h := uniq ih h2'
        simp [h]

end IsBools

end LeanFzn.Specification.Upstream
