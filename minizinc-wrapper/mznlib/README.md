# LeanFzn global-constraint library (default, no `fzn_*` files)

MiniZinc searches this directory before its standard library when it
flattens a model for LeanFzn. A file `fzn_<global>.mzn` that declares the
predicate without a body keeps that global as one FlatZinc constraint;
every global without a file here is decomposed by the standard library.

This default directory contains no `fzn_*` files. Every global in a MiniZinc
model therefore reaches LeanFzn as MiniZinc's standard-library decomposition,
including `all_different`, which becomes the standard `int_ne` decomposition.

## Optional native `all_different`

The compiler and solver do support a hand-written
`fzn_all_different_int(array [int] of var int: xs)` declaration: the
external-predicate gate accepts the matching bodiless predicate, erases it,
and compiles the call to the proved `.allDiff` domain constraint. Arrays that
mix identifiers and integer literals pin each literal into an auxiliary
singleton slot before extraction, and the solver uses the proved all-different
propagator.

That wrapper is kept outside the default library at
`../mznlib-optional/fzn_all_different_int.mzn`. It is **not** installed by
default, and neither `leanfzn.msc` nor `install.sh` refers to the optional
directory.

The wrapper is withheld because a 30 s A/B on a 20-instance corpus shows a
systematic, family/instance-specific outcome regression with the native global:

- native: complete=2, solution=6, unknown=12, 8 witness checks;
- standard decomposition: complete=2, solution=7, unknown=11, 9 witness
  checks;
- native lost `stripboard_w20_h15_l7_c6_n24` (0 solutions vs 5; the
  decomposed route's last objective was 68);
- native was worse on `cgt_5_h27_r0.05_s0.8_0` (objective 32496 with 4
  solutions vs 22772 with 6);
- a separate three-repetition cgt check with the P2 binary found
  `cgt_3_h39_r0.05_s0.5_0` in 3/3 decomposed runs and 0/3 native runs.

The A/B used `minizinc-wrapper/challenge_test.py` with `-t 30000` from the
repository root with `LEANFZN_BIN=$PWD/.lake/build/bin/leanfzn`. The default
route used the registered `leanfzn` solver, whose `mznlib` had no `fzn_*` file.
The native route pointed `MZN_SOLVER_PATH` at a temporary solver directory
containing a `.msc` whose `mznlib` included `fzn_all_different_int.mzn`
(recreate it with the recipe below before rerunning the native arm). The
commands were:

```bash
# default / standard decomposition
env -u MZN_SOLVER_PATH LEANFZN_BIN=$PWD/.lake/build/bin/leanfzn \
  python3 -B minizinc-wrapper/challenge_test.py --years 2025 2026 \
  --only stripboard ihtc-2024-marte cgt multiple-constant-multiplication \
  --time-limit 30000 --jobs 1 \
  --out tmp/p2-measure/corpus-merged-decomp

# opt-in native global (with $NATIVE_SOLVER_DIR configured as below)
MZN_SOLVER_PATH="$NATIVE_SOLVER_DIR" LEANFZN_BIN=$PWD/.lake/build/bin/leanfzn \
  python3 -B minizinc-wrapper/challenge_test.py --years 2025 2026 \
  --only stripboard ihtc-2024-marte cgt multiple-constant-multiplication \
  --time-limit 30000 --jobs 1 \
  --out tmp/p2-measure/corpus-merged-native
```

The authoring measurement logs were written under ignored `tmp/p2-measure/`
(`corpus-merged-decomp.log`, `corpus-merged-native.log`, and `cgt-reps.log`).

Enabling the native global is opt-in. Copy the default library and then the
optional predicate into a custom mznlib, and point a custom `.msc` at it (or
put that directory on `MZN_SOLVER_PATH`):

```bash
cd minizinc-wrapper
mkdir -p /path/to/mznlib-native
cp -R mznlib/. /path/to/mznlib-native/
cp mznlib-optional/fzn_all_different_int.mzn /path/to/mznlib-native/
# set "mznlib" to /path/to/mznlib-native in a copy of leanfzn.msc
```

`../test.sh` exercises both routes: the default suite uses this directory and
checks that `all_different` decomposes, and the native test builds a temporary
mznlib from this directory plus the optional file and solves through a
temporary `.msc`/`MZN_SOLVER_PATH`.

Add a global to this default directory only after `leanfzn solve` compiles the
`fzn_*` constraint through a proved translation (see `../README.md`, "Keeping
globals intact") and the corpus A/B supports keeping it native. Otherwise every
model that uses the bodiless declaration becomes `=====UNSUPPORTED=====`.
