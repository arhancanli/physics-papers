#!/bin/sh
# Compiles the files one after the other, compares the printed definitions, statements and axioms with axioms.txt, runs the control.
#   sh build.sh                    uses the Mathlib of this folder (once before: lake exe cache get)
#   sh build.sh PROJECT            uses the Mathlib of another Lean project with Mathlib v4.35.0; nothing is written there
#   sh build.sh PROJECT STEP ...   only these steps: names of modules, for example TwoCopies.Arc, or check, or control
# LEAN_OPTS is passed to the compiler, for example LEAN_OPTS="-j2 -M7500". The results go to the folder build.
here=$(cd "$(dirname "$0")" && pwd); project=${1:-$here}; [ $# -gt 0 ] && shift
steps=${*:-TwoCopiesStatement TwoCopies.Arc TwoCopies.Fock TwoCopies.Trace TwoCopies.Energy TwoCopies.State TwoCopies.Torus TwoCopies.Order TwoCopies.Examples TwoCopiesMain check control}
out=$here/build; mkdir -p "$out/TwoCopies"
cd "$project" || exit 1
command -v lake > /dev/null || { echo "FAILED: lake not found; install elan and open a new terminal"; exit 1; }
base=$(lake env printenv LEAN_PATH) || { echo "FAILED: no Lean project with Mathlib in $project"; exit 1; }
run() { lake env sh -c 'LEAN_PATH=$1; export LEAN_PATH; shift; exec lean "$@"' sh "$base:$out" "--root=$here" $LEAN_OPTS "$@"; }
for s in $steps; do
  t=$(date +%s)
  case $s in
  check)
    run "$here/Check.lean" > "$out/axioms.txt" 2>&1 && cmp "$out/axioms.txt" "$here/axioms.txt" || { echo "FAILED: the output build/axioms.txt is not axioms.txt"; exit 1; }
    echo "OK check: definitions, statements and axioms as in axioms.txt ($(( $(date +%s) - t )) s)" ;;
  control)
    run "$here/Control.lean" > "$out/control.log" 2>&1 || { echo "FAILED: see build/control.log"; exit 1; }
    want='traces, unchanged: ACCEPTED|energies, unchanged: ACCEPTED|reference state, unchanged: ACCEPTED|torus, unchanged: ACCEPTED|traces with the bound 1.01: REFUSED|energies with the bound 1.01: REFUSED|energies with different potentials: REFUSED|energies with attraction: REFUSED|'
    have=$(sed -nE 's/^(.*: info: )?((traces|energies|reference state|torus)[a-z0-9 ,.]*: (ACCEPTED|REFUSED)).*/\2/p' "$out/control.log" | tr '\n' '|')
    [ "$have" = "$want" ] || { echo "FAILED: the control is not as expected: $have"; exit 1; }
    n=$(grep -cE "'TwoCopies.not_(Trace101|Energy101|EnergyPot)' depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$out/control.log")
    [ "$n" = 3 ] || { echo "FAILED: the three refutations are missing"; exit 1; }
    echo "OK control: the kernel accepts the four statements and refuses the four false ones; three of these are refuted ($(( $(date +%s) - t )) s)" ;;
  *)
    f=$(echo "$s" | tr . /)
    run -o "$out/$f.olean" "$here/$f.lean" > "$out/$s.log" 2>&1 || { echo "FAILED $s, see build/$s.log"; grep -E ': error' "$out/$s.log" | head -5; exit 1; }
    echo "OK $s ($(( $(date +%s) - t )) s)" ;;
  esac
done
echo "DONE"
