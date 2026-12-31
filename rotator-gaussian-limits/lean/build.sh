#!/bin/sh
# Compiles the files one after the other, compares the printed definitions, statements and axioms with axioms.txt, runs the control.
#   sh build.sh                    uses the Mathlib of this folder (once before: lake exe cache get)
#   sh build.sh PROJECT            uses the Mathlib of another Lean project with Mathlib v4.35.0; nothing is written there
#   sh build.sh PROJECT STEP ...   only these steps: names of modules, for example RotatorCurrents.Fock, or check, or control
# LEAN_OPTS is passed to the compiler, for example LEAN_OPTS="-j2 -M4000". The results go to the folder build.
here=$(cd "$(dirname "$0")" && pwd); project=${1:-$here}; [ $# -gt 0 ] && shift
steps=${*:-RotatorCurrents.Core RotatorCurrents.Count RotatorCurrents.Visit RotatorCurrents.Pieces RotatorCurrents.Order RotatorCurrents.Twice RotatorCurrents.Mixing RotatorCurrents.Loops RotatorCurrents.NineB RotatorCurrents.NineC RotatorCurrents.Series RotatorCurrents.Product RotatorCurrents.Law RotatorCurrents.Ends RotatorCurrents.Ten RotatorCurrents.Ginibre RotatorCurrents.Wick RotatorCurrents.Pairings RotatorCurrents.Spin RotatorCurrents.Mono RotatorCurrents.LocalTime RotatorCurrents.Split RotatorCurrents.Convolve RotatorCurrents.Walk RotatorCurrents.Tree RotatorCurrents.First RotatorCurrents.After RotatorCurrents.Four RotatorCurrents.Reflect RotatorCurrents.Symmetric RotatorCurrents.Double RotatorCurrents.Summary check control}
out=$here/build; mkdir -p "$out/RotatorCurrents"
cd "$project" || exit 1
command -v lake > /dev/null || { echo "FAILED: lake not found; install elan and open a new terminal"; exit 1; }
base=$(lake env printenv LEAN_PATH) || { echo "FAILED: no Lean project with Mathlib in $project"; exit 1; }
run() { LEAN_PATH=$base:$out lake env sh -c 'LEAN_PATH=$1; export LEAN_PATH; shift; exec lean "$@"' sh "$base:$out" "--root=$here" $LEAN_OPTS "$@"; }
for s in $steps; do
  t=$(date +%s)
  case $s in
  check)
    run "$here/Statements.lean" > "$out/axioms.raw" 2>&1; rc=$?; sed "s|$here/||g" "$out/axioms.raw" > "$out/axioms.txt"   # no local paths in the output
    [ $rc = 0 ] && cmp "$out/axioms.txt" "$here/axioms.txt" || { echo "FAILED: the output build/axioms.txt is not axioms.txt"; exit 1; }
    echo "OK check: definitions, statements and axioms as in axioms.txt" ;;
  control)
    run "$here/Control.lean" > "$out/control.log" 2>&1 && { echo "FAILED: every changed statement was accepted"; exit 1; }
    sed -nE 's/.*Control\.lean:([0-9]+):[0-9]+: error.*/E \1/p' "$out/control.log" > "$out/control.lines"
    grep -nE '^namespace (accepted|refused)' "$here/Control.lean" | sed -E 's/:namespace / /; s/^/P /' >> "$out/control.lines"
    awk '$1 == "P" {n++; at[n] = $2; name[n] = $3} $1 == "E" {e++; err[e] = $2}
      END {for (i = 1; i <= n; i++) {c = 0; for (j = 1; j <= e; j++) if (err[j] > at[i] && (i == n || err[j] < at[i+1])) {c++; used++}
             print "  " name[i] ": " c " errors"; if ((name[i] ~ /^accepted/) != (c == 0)) bad = 1}
           exit (bad || n != 13 || used != e)}' "$out/control.lines" || { echo "FAILED: the control is not as expected, see build/control.log"; exit 1; }
    echo "OK control: no error in the unchanged parts, errors in every changed part" ;;
  *)
    f=$(echo "$s" | tr . /)
    run -o "$out/$f.olean" "$here/$f.lean" > "$out/$f.log" 2>&1 || { echo "FAILED $s, see build/$f.log"; grep -E ': error' "$out/$f.log" | head -5; exit 1; }
    echo "OK $s ($(( $(date +%s) - t )) s)" ;;
  esac
done
echo "DONE"
