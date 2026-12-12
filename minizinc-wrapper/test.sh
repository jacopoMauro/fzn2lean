#!/usr/bin/env bash
# Smoke test of the MiniZinc integration. Uses a temporary copy of the in-tree
# leanfzn.msc with absolute paths (MiniZinc 2.10 does not resolve a relative
# "executable"), so it does not need install.sh. Every solution found is re-checked by
# `leanfzn check` against the FlatZinc MiniZinc produced.
#
# The default route uses mznlib/ only, so all_different decomposes. The native
# route builds a temporary mznlib from mznlib/ plus mznlib-optional/ and a
# temporary .msc/MZN_SOLVER_PATH, and checks that all_different stays native.
#   ./test.sh [path/to/minizinc]
set -uo pipefail
MZN="${1:-minizinc}"
DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEANFZN="${LEANFZN_BIN:-$DIR/../.lake/build/bin/leanfzn}"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
MSC="$TMP/leanfzn.msc"
python3 - "$DIR" "$MSC" <<'PY'
import json, os, sys
d, target = sys.argv[1], sys.argv[2]
msc = json.load(open(os.path.join(d, "leanfzn.msc")))
msc["executable"] = os.path.join(d, msc["executable"])
msc["mznlib"] = os.path.join(d, msc["mznlib"])
json.dump(msc, open(target, "w"), indent=2)
PY

# Opt-in route: default mznlib + the optional predicate, in a temporary mznlib
# referenced by a temporary solver configuration.
NATIVE_LIB="$TMP/mznlib-native"
NATIVE_DIR="$TMP/native-solver"
NATIVE_MSC="$NATIVE_DIR/leanfzn.msc"
mkdir -p "$NATIVE_LIB" "$NATIVE_DIR"
cp -R "$DIR/mznlib/." "$NATIVE_LIB/"
cp "$DIR/mznlib-optional/fzn_all_different_int.mzn" "$NATIVE_LIB/"
python3 - "$DIR" "$NATIVE_MSC" "$NATIVE_LIB" <<'PY'
import json, os, sys
d, target, mznlib = sys.argv[1], sys.argv[2], sys.argv[3]
msc = json.load(open(os.path.join(d, "leanfzn.msc")))
msc["executable"] = os.path.join(d, msc["executable"])
msc["mznlib"] = mznlib
json.dump(msc, open(target, "w"), indent=2)
PY
fail=0

echo "minizinc: $("$MZN" --version | head -1)"

report() {
  local name="$1" want="$2" out="$3" code="$4"; shift 4
  if [ "$code" -eq 0 ] && grep -qE "$want" <<<"$out"; then
    echo "PASS  $name $*"
  else
    echo "FAIL  $name $*  (expected /$want/)"; echo "$out" | tail -5 | sed 's/^/      /'
    fail=1
  fi
}

# Default route: explicitly drop any caller-provided MZN_SOLVER_PATH so this
# run can only use the default mznlib.
run() {
  local name="$1" want="$2"; shift 2
  local out
  out="$(env -u MZN_SOLVER_PATH "$MZN" --solver "$MSC" "$DIR/examples/$name.mzn" "$@" 2>&1)"
  local code=$?
  report "$name" "$want" "$out" "$code" "$@"
}

# Opt-in route: select the temporary solver configuration through
# MZN_SOLVER_PATH and pass the same .msc explicitly.
run_native() {
  local name="$1" want="$2"; shift 2
  local out
  out="$(env MZN_SOLVER_PATH="$NATIVE_DIR" "$MZN" --solver "$NATIVE_MSC" \
    "$DIR/examples/$name.mzn" "$@" 2>&1)"
  local code=$?
  report "native $name" "$want" "$out" "$code" "$@"
}

run queens         '^q = \['
run all_different_example  '^x = \['
run packing        'value = 51'
run packing        '^==========$'
run unsat          '=====UNSATISFIABLE====='
run float          'floating-point'
run golomb         'length = [0-9]+' -t 3000
run packing        '%%%mzn-stat: failures=' -s

# Satisfaction: -a and -n 2 must not pretend to enumerate.  Each run returns
# exactly the one certified solution, prints the limitation note on stderr and
# ends without the optimisation `==========` marker.
run_sat_limit() {
  local label="$1"; shift
  local out="$TMP/sat-limit.out" err="$TMP/sat-limit.err"
  if env -u MZN_SOLVER_PATH "$MZN" --solver "$MSC" "$DIR/examples/queens.mzn" "$@" \
       >"$out" 2>"$err" \
     && [ "$(grep -c '^q = \[' "$out")" -eq 1 ] \
     && [ "$(grep -c '^----------$' "$out")" -eq 1 ] \
     && ! grep -q '^==========$' "$out" \
     && grep -q 'leanfzn reports one solution per satisfaction model' "$err"; then
    echo "PASS  queens $label (one solution, stderr note)"
  else
    echo "FAIL  queens $label (expected one solution, stderr note, no ==========)"
    tail -5 "$out" 2>/dev/null | sed 's/^/      /'
    tail -5 "$err" 2>/dev/null | sed 's/^/      /'
    fail=1
  fi
}
run_sat_limit -a -a
run_sat_limit '-n 2' -n 2

# Optimisation keeps -a: every improving solution is streamed, and a proved
# optimum still ends with `==========`.
opt_out="$TMP/packing-a.out"; opt_err="$TMP/packing-a.err"
if env -u MZN_SOLVER_PATH "$MZN" --solver "$MSC" "$DIR/examples/packing.mzn" -a \
     >"$opt_out" 2>"$opt_err" \
   && [ "$(grep -c '^take = ' "$opt_out")" -gt 1 ] \
   && grep -q 'value = 51' "$opt_out" \
   && grep -q '^==========$' "$opt_out" \
   && ! grep -q 'leanfzn reports one solution per satisfaction model' "$opt_err"; then
  echo "PASS  packing -a (streams improving solutions, ==========)"
else
  echo "FAIL  packing -a (expected >1 improving solution and ==========)"
  tail -5 "$opt_out" 2>/dev/null | sed 's/^/      /'
  tail -5 "$opt_err" 2>/dev/null | sed 's/^/      /'
  fail=1
fi

# The default library must leave all_different to MiniZinc's int_ne
# decomposition, and the optional library must keep it as one fzn_* call.
if env -u MZN_SOLVER_PATH "$MZN" -c --solver "$MSC" "$DIR/examples/all_different_example.mzn" \
     --fzn "$TMP/default-all_different.fzn" --ozn "$TMP/default-all_different.ozn" >/dev/null 2>&1 \
   && [ -f "$TMP/default-all_different.fzn" ] \
   && grep -qE '^constraint int_(lin_)?ne' "$TMP/default-all_different.fzn" \
   && ! grep -q 'fzn_all_different_int' "$TMP/default-all_different.fzn"; then
  echo "PASS  default all_different decomposition"
else
  echo "FAIL  default all_different decomposition"
  fail=1
fi

run_native all_different_example '^x = \['

if env MZN_SOLVER_PATH="$NATIVE_DIR" "$MZN" -c --solver "$NATIVE_MSC" \
     "$DIR/examples/all_different_example.mzn" \
     --fzn "$TMP/native-all_different.fzn" --ozn "$TMP/native-all_different.ozn" >/dev/null 2>&1 \
   && [ -f "$TMP/native-all_different.fzn" ] \
   && grep -q 'fzn_all_different_int' "$TMP/native-all_different.fzn" \
   && ! grep -qE '^constraint int_(lin_)?ne' "$TMP/native-all_different.fzn"; then
  echo "PASS  native all_different global"
else
  echo "FAIL  native all_different global"
  fail=1
fi

# Independent check: solve the flattened model directly and verify every
# emitted solution with the verified checker.
for name in queens packing; do
  if env -u MZN_SOLVER_PATH "$MZN" -c --solver "$MSC" "$DIR/examples/$name.mzn" \
       --fzn "$TMP/$name.fzn" --ozn "$TMP/$name.ozn" >/dev/null 2>&1 \
     && "$LEANFZN" solve --all-vars "$TMP/$name.fzn" > "$TMP/$name.sol" 2>/dev/null \
     && grep -qx -- '----------' "$TMP/$name.sol" \
     && "$LEANFZN" check "$TMP/$name.fzn" "$TMP/$name.sol" >/dev/null 2>&1; then
    echo "PASS  check $name"
  else
    echo "FAIL  check $name"; fail=1
  fi
done

# The native global must also pass the verified checker end to end.
if "$LEANFZN" solve --all-vars "$TMP/native-all_different.fzn" > "$TMP/native-all_different.sol" 2>/dev/null \
   && grep -qx -- '----------' "$TMP/native-all_different.sol" \
   && "$LEANFZN" check "$TMP/native-all_different.fzn" "$TMP/native-all_different.sol" >/dev/null 2>&1; then
  echo "PASS  check native all_different"
else
  echo "FAIL  check native all_different"; fail=1
fi

[ "$fail" = 0 ] && echo "all tests passed" || echo "some tests FAILED"
exit "$fail"
