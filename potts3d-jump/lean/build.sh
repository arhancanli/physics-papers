#!/bin/sh
# Compiles the files one after the other and compares the printed definitions, statements and axioms with axioms.txt.
#   sh build.sh                    uses the Mathlib of this folder (once before: lake exe cache get)
#   sh build.sh PROJECT            uses the Mathlib of another Lean project with Mathlib v4.35.0; nothing is written there
#   sh build.sh PROJECT STEP ...   only these steps: names of files without .lean, or check
# LEAN_OPTS is passed to the compiler, for example LEAN_OPTS="-j2 -M7500". The results go to the folder build.
here=$(cd "$(dirname "$0")" && pwd); project=${1:-$here}; [ $# -gt 0 ] && shift
steps=${*:-PTStatement PTMirror PTTorus PTSpin PTInfra PTState PTLocal PTGreen PTLimit PTGap PTNumber PTFormula PTPressure PTMain PT2Mono PT2Walk PT2Heat PT2Number PT2Main PT3Entropy PT3Cube PT3Limit PT3Excl PT3Sym PT3Pattern PT3Six PT3QA PT3Main PT3Moves PT4Fk PT4Three PT4Torus PT4Walk PT4Tail PT4Energy PT4Final PT4Fast PT4T1 PT4W1a PT4W1b PT4V1 PT4T2 PT4W2a PT4W2b PT4V2 PT4T3 PT4W3a PT4W3b PT4V3 PT4T4 PT4W4a PT4W4b PT4V4 PT4All PT4Final7 PT4Check Audit/Model Audit/Theorem18 Audit/Theorem7 Audit/Sanity check}
out=$here/build; mkdir -p "$out/Audit"
cd "$project" || exit 1
command -v lake > /dev/null || { echo "FAILED: lake not found; install elan and open a new terminal"; exit 1; }
base=$(lake env printenv LEAN_PATH) || { echo "FAILED: no Lean project with Mathlib in $project"; exit 1; }
run() { LEAN_PATH=$base:$out lake env sh -c 'LEAN_PATH=$1; export LEAN_PATH; shift; exec lean "$@"' sh "$base:$out" "--root=$here" $LEAN_OPTS "$@"; }
for s in $steps; do
  t=$(date +%s)
  case $s in
  check)
    run "$here/Check.lean" > "$out/axioms.txt" 2>&1 && cmp "$out/axioms.txt" "$here/axioms.txt" || { echo "FAILED: the output build/axioms.txt is not axioms.txt"; exit 1; }
    echo "OK check: definitions, statements and axioms as in axioms.txt" ;;
  *)
    run -o "$out/$s.olean" "$here/$s.lean" > "$out/$s.log" 2>&1 || { echo "FAILED $s, see build/$s.log"; grep -E ': error' "$out/$s.log" | head -5; exit 1; }
    grep -q "declaration uses .sorry" "$out/$s.log" && { echo "FAILED $s: sorry"; exit 1; }
    echo "OK $s ($(( $(date +%s) - t )) s)" ;;
  esac
done
echo "DONE"
