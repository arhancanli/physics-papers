#!/bin/sh
# Compiles the files one after the other, then compares the printed statement and axioms with axioms.txt.
#   sh build.sh            uses the Mathlib of this folder (once before: lake exe cache get)
#   sh build.sh PROJECT    uses the Mathlib of another Lean project with Mathlib v4.35.0; nothing is written there
# The results go to the folder build. LEAN_OPTS is passed to the compiler, for example LEAN_OPTS="-j2".
here=$(cd "$(dirname "$0")" && pwd); project=${1:-$here}; out=$here/build; mkdir -p "$out/PairOrder" "$out/BoseHubbard" "$out/HardCore" "$out/Doped"
cd "$project" || exit 1
command -v lake > /dev/null || { echo "FAILED: lake not found; install elan and open a new terminal"; exit 1; }
base=$(lake env printenv LEAN_PATH) || { echo "FAILED: no Lean project with Mathlib in $project"; exit 1; }
run() { lake env sh -c 'LEAN_PATH=$1; export LEAN_PATH; shift; exec lean "$@"' sh "$base:$out" "--root=$here" $LEAN_OPTS "$@"; }
for s in PairOrder.Core PairOrder.Model PairOrder.Fock BoseHubbard.Fock BoseHubbard.Variational BoseHubbard.Positivity BoseHubbard.Model BoseHubbard.Folding BoseHubbard.Tensor BoseHubbard.Convexity BoseHubbard.SecondOrder BoseHubbard.Torus HardCore.Statement HardCore.Exchange HardCore.Correlation HardCore.Space HardCore.Limit HardCore.Unique HardCore.Facts HardCore.Comm HardCore.Modes HardCore.Twist HardCore.Lattice HardCore.Blocks0 HardCore.BlocksP0 HardCore.BlocksP1 HardCore.BlocksP2 HardCore.BlocksP3 HardCore.BlocksP4 HardCore.BlocksP5 HardCore.BlocksP6 HardCore.BlocksP7 HardCore.Blocks HardCore.Sums HardCore.Final HardCore.Main Doped.Statement Doped.Local Doped.Frame Doped.Pictures Doped.Sigma Doped.Connect Doped.Colours Doped.Hops Doped.Diagonal Doped.Bosons Doped.Exchange Doped.Smear Doped.Chains Doped.Pairs Doped.Collapse Doped.Trial Doped.Ground Doped.Final Doped.Symmetry Doped.Controls Doped.FockGround Doped.FaceRange; do
  f=$(echo "$s" | tr . /)
  run -o "$out/$f.olean" "$here/$f.lean" > "$out/$s.log" 2>&1 || { echo "FAILED $s, see build/$s.log"; exit 1; }
  grep -q "declaration uses" "$out/$s.log" && { echo "FAILED $s: a proof is missing"; exit 1; }
  echo "OK $s"
done
run "$here/Check.lean" > "$out/axioms.txt" 2>&1 && cmp "$out/axioms.txt" "$here/axioms.txt" || { echo "FAILED: build/axioms.txt is not axioms.txt"; exit 1; }
echo "OK: 58 files compiled; the statement and the axioms are those of axioms.txt"
