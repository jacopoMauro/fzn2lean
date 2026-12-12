#!/usr/bin/env bash
# audits/check_native_seams.sh — mechanically check every native substitution.
#
# W7: no compiled replacement may depend on an unchecked attribute.  This
# script has two halves:
#
#   1. the Python scanner (`audits/native_seams_scan.py`) parses the tree for
#      every `@[implemented_by]` / `attribute [implemented_by]` and
#      `@[csimp]` / `attribute [csimp]` seam, blanking comments first — so an
#      attribute in a comment or docstring does not count and an attribute in
#      code cannot hide;
#   2. the Lean metaprogram (`audits/NativeSeams.lean`) enumerates the
#      `implemented_by` pairs from the environment and validates the
#      inventory `audits/native_seams.json`: every seam has exactly one entry,
#      every entry's theorem exists and its elaborated type is
#      `∀ …, ref … = impl …` (or a guarded form with a named carrier).
#
# Both halves must agree on the `csimp` rows: the inventory's `thm` for a
# `csimp` seam is the source-level theorem the attribute names, and the Lean
# side re-checks the kernel statement.
#
# Usage:
#   bash audits/check_native_seams.sh                 # check the repository
#   bash audits/check_native_seams.sh --self-test     # must FAIL (broken copy)
#   bash audits/check_native_seams.sh --print-inventory
#
# Exit status: 0 when every seam is covered by a kernel-checked theorem, 1
# otherwise.  `--self-test` inverts the verdict: it copies the tree, breaks one
# inventory entry, and succeeds only when the audit rejects the copy.
set -uo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT" || exit 1
MODE="${1:-}"


if [ "$MODE" = "--print-inventory" ]; then
  python3 "$ROOT/audits/native_seams_scan.py" all
  exit $?
fi

if [ "$MODE" = "--self-test" ]; then
  TMP="$(mktemp -d)"
  trap 'rm -rf "$TMP"' EXIT
  # A copy of the repository's audit inputs with one broken entry.
  mkdir -p "$TMP/audits"
  cp "$ROOT/audits/NativeSeams.lean" "$TMP/audits/"
  cp "$ROOT/audits/native_seams_scan.py" "$TMP/audits/"
  python3 - "$ROOT/audits/native_seams.json" "$TMP/audits/native_seams.json" <<'PY'
import json, sys
data = json.load(open(sys.argv[1], encoding="utf-8"))
target = next(e for e in data["seams"] if e["kind"] == "impl_by")
target["impl"] = target["impl"] + "_not_the_real_target"
json.dump(data, open(sys.argv[2], "w", encoding="utf-8"), indent=1)
PY
  # The audit imports `LeanFzn` and reads the inventory from the root it is
  # given; run it against the broken copy.
  if lake env lean --run "$ROOT/audits/NativeSeams.lean" -- "$TMP" \
       >"$TMP/out.log" 2>&1; then
    echo "SELF-TEST FAILED: the broken inventory was accepted" >&2
    cat "$TMP/out.log" >&2
    exit 1
  fi
  if ! grep -q '^FAIL ' "$TMP/out.log"; then
    echo "SELF-TEST FAILED: the audit failed without a FAIL line" >&2
    cat "$TMP/out.log" >&2
    exit 1
  fi
  echo "SELF-TEST OK: the broken inventory was rejected"

  # Second case: a seam theorem with an *extra premise*.  A valid seam
  # theorem is `forall ..., ref ... = impl ...`; one of the form
  # `forall ..., Q -> ref ... = impl ...` is only sound on the inputs
  # satisfying `Q`, so the audit must reject it even though the names and
  # the orientation are exactly right.
  #
  # The audit infers the *kernel type* of each binder domain, so the test
  # covers four premise shapes that a syntactic `Prop`-head test would miss
  # or accept by accident: an equality (`0 = 1`), a conjunction
  # (`True ∧ True`), an inequality (`1 < 2`, a predicate neither `Eq` nor
  # `And`), and a disjunction (`True ∨ False`) carrying a proof binder.  For
  # each, one scratch theorem is elaborated into a copy of the audit module
  # (inside its namespace, before the module trailer) and the inventory is
  # pointed at it; the audit must reject it on the *statement* test.
  for case in eq and pred propvar; do
    mkdir -p "$TMP/$case/audits"
    cp "$ROOT/audits/NativeSeams.lean" "$TMP/$case/audits/NativeSeams.lean"
    cp "$ROOT/audits/native_seams_scan.py" "$TMP/$case/audits/"
    cat >"$TMP/block-$case.lean" <<'LEAN'
-- Self-test scratch declarations, inserted inside `namespace NativeSeams`.

/-- The scratch seam theorem: a valid seam theorem's type with one extra
    premise in front.  The premise shape differs per case; the audit must
    reject all of them on the statement test (an extra premise is not a
    seam).  The conclusion is the real seam statement, so a rejection cannot
    be blamed on a bogus conclusion. -/
def withPremise (ci : ConstantInfo) (shape : String) : MetaM (Expr × Expr) := do
  Meta.forallTelescope ci.type fun xs body => do
    let close (extra : Array Expr) : MetaM (Expr × Expr) := do
      let ty ← Meta.mkForallFVars (xs ++ extra) body
      let body' ← instantiateMVars body
      let val ← Meta.mkLambdaFVars (xs ++ extra)
        (mkApp2 (mkConst ``sorryAx [.zero]) body' (mkConst ``Bool.true))
      return (ty, val)
    match shape with
    | "eq" =>
        Meta.withLocalDeclD `h (mkApp3 (mkConst ``Eq [.one]) (mkConst ``Nat)
          (mkNatLit 0) (mkNatLit 1)) fun h => close #[h]
    | "and" =>
        Meta.withLocalDeclD `h (mkApp2 (mkConst ``And) (mkConst ``True)
          (mkConst ``True)) fun h => close #[h]
    | "pred" =>
        -- an arbitrary predicate: the binder's domain is `1 < 2`
        -- (`LT.lt 1 2`, a proposition that is neither `Eq` nor `And`).
        Meta.withLocalDeclD `h (mkApp4 (mkConst ``LT.lt [.zero]) (mkConst ``Nat)
          (mkConst ``instLTNat) (mkNatLit 1) (mkNatLit 2)) fun h => close #[h]
    | "propvar" =>
        -- `forall ..., p -> ref ... = impl ...` with `p := True ∨ False`:
        -- a disjunctive hypothesis (the case a syntactic `True`-only test
        -- cannot see).
        Meta.withLocalDeclD `h (mkApp2 (mkConst ``Or) (mkConst ``True)
          (mkConst ``False)) fun h => close #[h]
    | _ => throwError "self-test: unknown premise shape {shape}"

/-- Run the audit against an environment that also holds the extra-premise
    declaration. -/
unsafe def selfTestMain (args : List String) (shape : String) : IO UInt32 := do
  let (env₀, failures) ← loadEnv
  let env ←
    match env₀.find? `LeanFzn.Parser.expectTok_eq_fast_csimp with
    | none => throw <| IO.userError "self-test: `expectTok_eq_fast_csimp` is missing"
    | some ci =>
        let (((ty, val), _), _) ←
          (withPremise ci shape).run {} |>.toIO
            { fileName := "<native-seams-self-test>", fileMap := default }
            { env := env₀ }
        let decl : Declaration :=
          .thmDecl { name := `NativeSeams.expectTokFast_eq_with_premise,
                     levelParams := [], type := ty, value := val }
        match env₀.addDeclCore 0 0 decl none with
        | .ok env => pure env
        | .error ex =>
            let msg ← (ex.toMessageData {}).toString
            throw <| IO.userError s!"self-test: scratch declaration rejected: {msg}"
  let root := (args.filter (fun a => !a.startsWith "--")).headD "."
  let log ← IO.mkRef #[]
  for f in failures do log.modify (·.push s!"FAIL {f}")
  let fails ←
    match ← (try IO.FS.readFile (root ++ "/audits/native_seams.json")
              catch _ => pure "") with
    | "" => do log.modify (·.push "FAIL cannot read the inventory"); pure 1
    | txt =>
        match Json.parse txt >>= parseInventory with
        | .error err => do log.modify (·.push s!"FAIL {err}"); pure 1
        | .ok inv =>
            check env (explicitImplementedBy env)
              (csimpSeams env csimpFromSource) inv log
  for e in ← log.get do IO.println e
  return if fails == 0 then 0 else 1
LEAN
    python3 - "$TMP/$case/audits/NativeSeams.lean" "$TMP/block-$case.lean" \
        "$case" <<'PY'
import sys
src, block_path, case = sys.argv[1], sys.argv[2], sys.argv[3]
s = open(src, encoding="utf-8").read()
block = open(block_path, encoding="utf-8").read()
anchor = "\nend NativeSeams\n"
assert s.rindex(anchor) > 0, "expected the module trailer"
i = s.rindex(anchor)
s = s[:i] + "\n" + block + s[i:]
old = "_root_.NativeSeams.runMain args"
assert s.count(old) == 1, "expected one runMain call"
s = s.replace(old, "  NativeSeams.selfTestMain args \"%s\"" % case)
open(src, "w", encoding="utf-8").write(s)
PY
    python3 - "$ROOT/audits/native_seams.json" \
        "$TMP/$case/audits/native_seams.json" <<'PY'
import json, sys
data = json.load(open(sys.argv[1], encoding="utf-8"))
target = next(e for e in data["seams"]
              if e["ref"] == "LeanFzn.Parser.expectTok")
target["thm"] = "NativeSeams.expectTokFast_eq_with_premise"
json.dump(data, open(sys.argv[2], "w", encoding="utf-8"), indent=1)
PY
    if lake env lean --run "$TMP/$case/audits/NativeSeams.lean" -- "$TMP/$case" \
         >"$TMP/$case.log" 2>&1; then
      echo "SELF-TEST FAILED: a seam theorem with an extra $case premise was accepted" >&2
      cat "$TMP/$case.log" >&2
      exit 1
    fi
    if ! grep -q 'extra premise' "$TMP/$case.log"; then
      echo "SELF-TEST FAILED: the extra-$case-premise case gave no such FAIL line" >&2
      cat "$TMP/$case.log" >&2
      exit 1
    fi
    echo "SELF-TEST OK: a seam theorem with an extra $case premise was rejected"
  done

  # Third case: the strict shape test rejects a specific-input statement
  # (`ref 0 = impl 0`), a permuted form (`ref x y = impl y x`) and a
  # mention-only form, and accepts the honest control.
  if lake env lean --run "$ROOT/audits/NativeSeams.lean" --shape-self-test "$ROOT" \
       >"$TMP/shape.log" 2>&1; then
    echo "SELF-TEST OK: the strict shape test rejects specific, permuted and mention-only statements"
  else
    echo "SELF-TEST FAILED: the strict shape self-test failed" >&2
    cat "$TMP/shape.log" >&2
    exit 1
  fi

  # Fourth case: a `guarded: true` entry must be rejected by the parser
  # (guarded seams are not implemented; the shape test is the unconditional
  # identity).
  mkdir -p "$TMP/guarded/audits"
  cp "$ROOT/audits/NativeSeams.lean" "$ROOT/audits/native_seams_scan.py" \
     "$TMP/guarded/audits/"
  python3 - "$ROOT/audits/native_seams.json" \
      "$TMP/guarded/audits/native_seams.json" <<'PY'
import json, sys
data = json.load(open(sys.argv[1], encoding="utf-8"))
data["seams"][0]["guarded"] = True
json.dump(data, open(sys.argv[2], "w", encoding="utf-8"), indent=1)
PY
  if lake env lean --run "$ROOT/audits/NativeSeams.lean" -- "$TMP/guarded" \
       >"$TMP/guarded.log" 2>&1; then
    echo "SELF-TEST FAILED: a guarded entry was accepted" >&2
    cat "$TMP/guarded.log" >&2
    exit 1
  fi
  if ! grep -q 'guarded: true' "$TMP/guarded.log"; then
    echo "SELF-TEST FAILED: the guarded entry gave no such message" >&2
    cat "$TMP/guarded.log" >&2
    exit 1
  fi
  echo "SELF-TEST OK: a guarded entry was rejected"
  exit 0
fi

fail=0

# 0. Scratch outputs live under `tmp/`, which a fresh checkout (and CI) does
#    not have.  Create it rather than assuming it exists.
mkdir -p "$ROOT/tmp" || {
  echo "FAIL: cannot create the scratch directory $ROOT/tmp" >&2
  exit 1
}

# 1. The scanner must find every attribute the Lean environment reports.
echo "native-seams: scanning the tree"
python3 "$ROOT/audits/native_seams_scan.py" all 2>/dev/null >"$ROOT/tmp/native_seams_scan.tsv"
scan_rc=$?
if [ $scan_rc -ne 0 ]; then
  echo "FAIL: audits/native_seams_scan.py exited $scan_rc" >&2
  exit 1
fi
scan_count=$(grep -c '^[^#]' "$ROOT/tmp/native_seams_scan.tsv" || true)
echo "native-seams: $scan_count seams in the tree"

# 1b. Cross-check the source scan against audits/native_seams.json so no
#     newly added @[csimp] or @[implemented_by] in LeanFzn/ can bypass the audit.
#     The regex scanner cannot resolve `open` namespaces across modules, so this
#     check matches (kind, file, ref_leaf, impl_leaf); NativeSeams.lean then
#     enforces exact full-qualified Name equality against the Lean environment.
if ! python3 - "$ROOT" <<'PY'
import json, sys

root = sys.argv[1]
def leaf(name):
    return name.rsplit(".", 1)[-1]

scan = set()
with open(root + "/tmp/native_seams_scan.tsv", encoding="utf-8") as f:
    for line in f:
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        kind, ref, impl, _thm, path = line.split("\t")
        scan.add((kind, path, leaf(ref), leaf(impl)))

data = json.load(open(root + "/audits/native_seams.json", encoding="utf-8"))
inv = {(e["kind"], e["file"], leaf(e["ref"]), leaf(e["impl"])) for e in data["seams"]}

missing_from_inv = sorted(scan - inv)
stale_in_inv = sorted(inv - scan)
if missing_from_inv or stale_in_inv:
    for kind, path, ref, impl in missing_from_inv:
        print(f"FAIL: source seam ({kind}) in {path}: {ref} -> {impl} is missing from audits/native_seams.json", file=sys.stderr)
    for kind, path, ref, impl in stale_in_inv:
        print(f"FAIL: inventory seam ({kind}) in {path}: {ref} -> {impl} was not found in LeanFzn/ sources", file=sys.stderr)
    sys.exit(1)
PY
then
  fail=1
fi

# 2. The scanner's self-check: every `#check` of an inventory theorem must
#    resolve, so a renamed or deleted seam theorem fails after a build.
python3 - "$ROOT" <<'PY' >"$ROOT/tmp/native_seams_check.lean"
import json, sys
root = sys.argv[1]
data = json.load(open(root + "/audits/native_seams.json", encoding="utf-8"))
print("import LeanFzn")
for e in data["seams"]:
    print(f"#check {e['thm']}")
PY
if ! lake env lean "$ROOT/tmp/native_seams_check.lean" >"$ROOT/tmp/native_seams_check.log" 2>&1; then
  echo "FAIL: a seam theorem named in audits/native_seams.json does not check:" >&2
  grep -E 'error' "$ROOT/tmp/native_seams_check.log" | head -20 >&2
  fail=1
fi

# 3. The Lean audit: environment coverage, inventory agreement, theorem shape.
if lake env lean --run "$ROOT/audits/NativeSeams.lean" -- "$ROOT" \
     >"$ROOT/tmp/native_seams.log" 2>&1; then
  tail -2 "$ROOT/tmp/native_seams.log"
else
  echo "FAIL: audits/NativeSeams.lean rejected the inventory:" >&2
  grep -E '^FAIL ' "$ROOT/tmp/native_seams.log" | head -30 >&2
  fail=1
fi

if [ $fail -eq 0 ]; then
  echo "native-seams check PASSED"
  exit 0
fi
echo "native-seams check FAILED"
exit 1
