/-
Purpose: Classify a *failed* parse whose source contains a floating-point marker.
Dependencies: Lean core only.
DAG: Token/Lexer -> FloatScan -> Cli error path; no parser or proof module imports it.

This module only selects a diagnostic message and an exit class.  It runs on the
raw source after `Parser.parseModel` has already failed, so it cannot accept a
model the parser refused and cannot change a SAT/UNSAT/optimal verdict.  The
scan is deliberately separate from the lexer: the lexer's theorems in
`Lexer.lean`/`Lexical.lean` are untouched.

Comments (`%` to LF/EOF) and string literals are skipped, so a marker in a
comment or string is not reported.  Markers are whole tokens:

* the keyword `float`;
* a float literal `[-]?[0-9]+\.[0-9]+([eE][-+]?[0-9]+)?` or
  `[-]?[0-9]+[eE][-+]?[0-9]+`;
* a FlatZinc float builtin identifier (`float_*`, `array_float_*`, `int2float`).
-/
namespace LeanFzn.Parser

/-- A floating-point marker found outside comments and string literals. -/
structure FloatHint where
  /-- 1-based source line of the marker. -/
  line : Nat
  /-- 1-based source column of the marker's first character. -/
  column : Nat
  /-- The marker's exact source spelling. -/
  token : String
  deriving Repr, DecidableEq, Inhabited

/-- The user-facing unsupported-scope message. -/
def FloatHint.message (h : FloatHint) : String :=
  s!"unsupported model: LeanFzn does not support floating-point variables or values (found '{h.token}' at line {h.line}, column {h.column}). LeanFzn supports integer, Boolean and set models."

private def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

private def isAlpha (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')

private def isIdentStart (c : Char) : Bool := isAlpha c || c = '_'

private def isIdentChar (c : Char) : Bool := isIdentStart c || isDigit c

private def isExponentLetter (c : Char) : Bool := c = 'e' || c = 'E'

/-- Advance a 1-based line/column pair over the given characters. -/
private def advance (line col : Nat) (cs : List Char) : Nat × Nat :=
  cs.foldl
    (fun (lc : Nat × Nat) c =>
      if c = '\n' then (lc.1 + 1, 1) else (lc.1, lc.2 + 1))
    (line, col)

/-- Split a list into the longest prefix satisfying `p` and the rest. -/
private def takeRun (p : Char → Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: rest =>
      if p c then
        let (yes, no) := takeRun p rest
        (c :: yes, no)
      else
        ([], c :: rest)

/-- Skip to just past the next LF/EOF after the opening `%`. -/
private def skipComment (cs : List Char) (line col : Nat) :
    Nat × Nat × List Char :=
  match cs with
  | [] => (line, col, [])
  | '\n' :: rest => (line + 1, 1, rest)
  | _ :: rest => skipComment rest line (col + 1)

/-- Skip a string literal to just past its closing unescaped quote, stopping
    at a raw newline or EOF (FlatZinc string literals cannot span raw newlines). -/
private def skipString (cs : List Char) (line col : Nat) :
    Nat × Nat × List Char :=
  match cs with
  | [] => (line, col, [])
  | '"' :: rest => (line, col + 1, rest)
  | '\n' :: rest => (line + 1, 1, rest)
  | '\\' :: rest =>
      match rest with
      | [] => (line, col + 1, [])
      | '\n' :: rest' => (line + 1, 1, rest')
      | _ :: rest' => skipString rest' line (col + 2)
  | _ :: rest =>
      skipString rest line (col + 1)

/-- The exponent suffix `[eE][-+]?[0-9]+`, if present. -/
private def takeExponent : List Char → Option (List Char × List Char)
  | c :: rest =>
      if isExponentLetter c then
        match rest with
        | s :: rest' =>
            if s = '+' || s = '-' then
              let (ds, rest'') := takeRun isDigit rest'
              if ds.isEmpty then none else some (c :: s :: ds, rest'')
            else
              let (ds, rest'') := takeRun isDigit rest
              if ds.isEmpty then none else some (c :: ds, rest'')
        | [] => none
      else
        none
  | [] => none

/-- Whether the remaining input after a candidate float literal is a valid
    token boundary (not immediately followed by an identifier character or a
    lone `.`, while allowing the range operator `..` as in `0.0..10.0`). -/
private def validFloatEnd : List Char → Bool
  | [] => true
  | '.' :: '.' :: _ => true
  | '.' :: _ => false
  | c :: _ => !isIdentChar c

/-- Whether the next non-whitespace character in `cs` is `'('` (a predicate
    call or declaration, distinguishing `float_eq(...)` from a variable named
    `float_x`). -/
private def followedByLParen : List Char → Bool
  | [] => false
  | c :: rest =>
      if c = ' ' || c = '\t' || c = '\r' || c = '\n' then followedByLParen rest
      else c = '('

/-- Scan a number starting at a decimal digit.  Returns whether it is a float
    literal, its exact spelling when it is one, the remaining input, and the
    number of characters consumed either way. -/
private def scanNumber (sign : Bool) (cs : List Char) :
    Bool × String × List Char × Nat :=
  let (ds, rest) := takeRun isDigit cs
  let base : Nat := (if sign then 1 else 0) + ds.length
  let spelled : List Char := if sign then '-' :: ds else ds
  match rest with
  | '.' :: d :: rest' =>
      if isDigit d then
        let (frac, rest'') := takeRun isDigit (d :: rest')
        match takeExponent rest'' with
        | some (e, rest''') =>
            if validFloatEnd rest''' then
              (true, String.ofList (spelled ++ ['.'] ++ frac ++ e), rest''',
               base + 1 + frac.length + e.length)
            else
              (false, "", rest''', base + 1 + frac.length + e.length)
        | none =>
            if validFloatEnd rest'' then
              (true, String.ofList (spelled ++ ['.'] ++ frac), rest'',
               base + 1 + frac.length)
            else
              (false, "", rest'', base + 1 + frac.length)
      else
        (false, "", rest, base)
  | _ =>
      match takeExponent rest with
      | some (e, rest'') =>
          if validFloatEnd rest'' then
            (true, String.ofList (spelled ++ e), rest'', base + e.length)
          else
            (false, "", rest'', base + e.length)
      | none => (false, "", rest, base)

/-- Fuel-bounded scan of the source.  Every iteration consumes at least one
    character, so `cs.length + 1` fuel is enough; the bound only has to make
    totality obvious and cannot change the first marker found. -/
private def scan (fuel : Nat) (cs : List Char) (line col : Nat) :
    Option FloatHint :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      match cs with
      | [] => none
      | c :: rest =>
          if c = '%' then
            let (l, co, rest') := skipComment rest line (col + 1)
            scan fuel rest' l co
          else if c = '"' then
            let (l, co, rest') := skipString rest line (col + 1)
            scan fuel rest' l co
          else if isIdentStart c then
            let (wordRest, rest') := takeRun isIdentChar rest
            let word := String.ofList (c :: wordRest)
            let (l, co) := advance line col (c :: wordRest)
            let isFloatBuiltin :=
              word = "int2float" || word.startsWith "float_" ||
              word.startsWith "array_float_" || word.startsWith "array_var_float_"
            if word = "float" || (isFloatBuiltin && followedByLParen rest') then
              some ⟨line, col, word⟩
            else
              scan fuel rest' l co
          else if isDigit c then
            let (isFloat, text, rest', consumed) := scanNumber false (c :: rest)
            if isFloat then some ⟨line, col, text⟩
            else scan fuel rest' line (col + consumed)
          else if c = '-' then
            match rest with
            | d :: rest' =>
                if isDigit d then
                  let (isFloat, text, rest'', consumed) :=
                    scanNumber true (d :: rest')
                  if isFloat then some ⟨line, col, text⟩
                  else scan fuel rest'' line (col + consumed)
                else
                  scan fuel rest line (col + 1)
            | [] => none
          else if c = '\n' then
            scan fuel rest (line + 1) 1
          else
            scan fuel rest line (col + 1)
  termination_by fuel

/-- The first floating-point marker in `src`, outside comments and string
    literals.  Called only after the parser has rejected `src`. -/
def firstFloatHint? (src : String) : Option FloatHint :=
  let cs := src.toList
  scan (cs.length + 1) cs 1 1

end LeanFzn.Parser
