#!/bin/sh
# Compiles the files one after the other, compares the printed definitions, statements and axioms with axioms.txt, runs the control.
#   sh build.sh                    uses the Mathlib of this folder (once before: lake exe cache get)
#   sh build.sh PROJECT            uses the Mathlib of another Lean project with Mathlib v4.35.0; nothing is written there
#   sh build.sh PROJECT STEP ...   only these steps: names of files in BoseHubbard/ without .lean, or check, or control
# LEAN_OPTS is passed to the compiler, for example LEAN_OPTS="-j2 -M4000". The results go to the folder build.
here=$(cd "$(dirname "$0")" && pwd); project=${1:-$here}; [ $# -gt 0 ] && shift
steps=${*:-Fock Variational Positivity Model Folding Tensor Convexity SecondOrder Torus Occupation InfraredBound Statements SumRules Continuity Moments LatticeSum Excluded35 Excluded30 Condensate Textbook Plain check control}
out=$here/build; mkdir -p "$out/BoseHubbard"
cd "$project" || exit 1
base=$(lake env printenv LEAN_PATH) || { echo "FAILED: no Lean project with Mathlib in $project"; exit 1; }
run() { LEAN_PATH=$base:$out lake env sh -c 'LEAN_PATH=$1; export LEAN_PATH; shift; exec lean "$@"' sh "$base:$out" "--root=$here" $LEAN_OPTS "$@"; }
for s in $steps; do
  t=$(date +%s)
  case $s in
  check)
    run "$here/Check.lean" > "$out/axioms.txt" 2>&1 && cmp "$out/axioms.txt" "$here/axioms.txt" || { echo "FAILED: the output build/axioms.txt is not axioms.txt"; exit 1; }
    echo "OK check: definitions, statements and axioms as in axioms.txt" ;;
  control)
    run "$here/Control.lean" > "$out/control.log" 2>&1 && { echo "FAILED: the false statement was accepted"; exit 1; }
    first=$(grep -n '^theorem refused' "$here/Control.lean" | cut -d: -f1)
    grep -E 'Control\.lean:[0-9]+:[0-9]+: error' "$out/control.log" | sed -E 's/.*Control\.lean:([0-9]+):.*/\1/' > "$out/control.lines"
    [ -s "$out/control.lines" ] || { echo "FAILED: the compiler stopped without an error message, see build/control.log"; exit 1; }
    awk -v a="$first" '$1 < a {bad = 1} END {exit bad}' "$out/control.lines" || { echo "FAILED: an error in the true statement"; exit 1; }
    echo "OK control: true statement accepted, false statement refused with $(wc -l < "$out/control.lines" | tr -d ' ') errors" ;;
  *)
    run -o "$out/BoseHubbard/$s.olean" "$here/BoseHubbard/$s.lean" > "$out/$s.log" 2>&1 || { echo "FAILED $s, see build/$s.log"; grep -E ': error' "$out/$s.log" | head -5; exit 1; }
    echo "OK $s ($(( $(date +%s) - t )) s)" ;;
  esac
done
echo "DONE"
