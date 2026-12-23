#!/bin/sh
# Compiles the files one after the other, compares the printed definitions, statements and axioms with axioms.txt, runs the control.
#   sh build.sh                    uses the Mathlib of this folder (once before: lake exe cache get)
#   sh build.sh PROJECT            uses the Mathlib of another Lean project with Mathlib v4.35.0; nothing is written there
#   sh build.sh PROJECT STEP ...   only these steps: names of modules, for example XYTwist.Line or PT2Number, or check, or control
# LEAN_OPTS is passed to the compiler, for example LEAN_OPTS="-j2 -M7500". The results go to the folder build.
here=$(cd "$(dirname "$0")" && pwd); project=${1:-$here}; [ $# -gt 0 ] && shift
steps=${*:-PTMirror PTTorus PTSpin PTInfra PTState PTLocal PTGreen PTLimit PTStatement PTGap PTNumber PT2Walk PT2Heat PT2Number XYTwist.Def XYTwist.Fold XYTwist.Cut XYTwist.Torus XYTwist.Measure XYTwist.Master XYTwist.Final XYTwist.Plane XYTwist.Twist XYTwist.Line XYTwist.Textbook XYTwist.Sharp XYTwist.Gauss XYTwist.Proj XYTwist.Corr XYTwist.CorrMaster XYTwist.Plane2 XYTwist.Series XYTwist.Sum2 XYTwist.Noise2 XYTwist.Two XYTwist.Textbook2 check control}
out=$here/build; mkdir -p "$out/XYTwist"
cd "$project" || exit 1
command -v lake > /dev/null || { echo "FAILED: lake not found; install elan and open a new terminal"; exit 1; }
base=$(lake env printenv LEAN_PATH) || { echo "FAILED: no Lean project with Mathlib in $project"; exit 1; }
run() { root=$1; shift; lake env sh -c 'LEAN_PATH=$1; export LEAN_PATH; shift; exec lean "$@"' sh "$base:$out" "--root=$root" $LEAN_OPTS "$@"; }
for s in $steps; do
  t=$(date +%s)
  case $s in
  check)
    run "$here" "$here/Check.lean" > "$out/axioms.txt" 2>&1 && cmp "$out/axioms.txt" "$here/axioms.txt" || { echo "FAILED: the output build/axioms.txt is not axioms.txt"; exit 1; }
    echo "OK check: definitions, statements and axioms as in axioms.txt ($(( $(date +%s) - t )) s)" ;;
  control)
    run "$here" "$here/Control.lean" > "$out/control.log" 2>&1 || { echo "FAILED: see build/control.log"; exit 1; }
    want='twist_cost, unchanged: statement changed false; ACCEPTED|twist_cost with 3: statement changed true; REFUSED|wgo_le, unchanged: statement changed false; ACCEPTED|wgo_le, exact value: statement changed true; ACCEPTED|wgo_le, exact value minus one: statement changed true; REFUSED|twist_cost_two, unchanged: statement changed false; ACCEPTED|twist_cost_two with 3 phi^2: statement changed true; REFUSED|twist_cost_million, unchanged: statement changed false; ACCEPTED|twist_cost_million with 3: statement changed true; REFUSED|vgo_le, unchanged: statement changed false; ACCEPTED|vgo_le, exact value: statement changed true; ACCEPTED|vgo_le, exact value minus one: statement changed true; REFUSED|'
    have=$(sed -nE 's/^(.*: info: )?((twist_cost|wgo_le|vgo_le)[^;]*; (ACCEPTED|REFUSED)).*/\2/p' "$out/control.log" | tr '\n' '|')
    [ "$have" = "$want" ] || { echo "FAILED: the control is not as expected: $have"; exit 1; }
    echo "OK control: the kernel accepts the seven true statements and refuses the five false ones ($(( $(date +%s) - t )) s)" ;;
  *)
    f=$(echo "$s" | tr . /); case $s in PT*) root=$here/LatticeSum ;; *) root=$here ;; esac
    run "$root" -o "$out/$f.olean" "$root/$f.lean" > "$out/$s.log" 2>&1 || { echo "FAILED $s, see build/$s.log"; grep -E ': error' "$out/$s.log" | head -5; exit 1; }
    echo "OK $s ($(( $(date +%s) - t )) s)" ;;
  esac
done
echo "DONE"
