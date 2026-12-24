#!/bin/sh
# Two further checks of the files compiled by build.sh, with programs that come with the Lean toolchain.
# 1. leanchecker replays every declaration of the compiled files through the kernel of Lean, one module per run
#    (one run over many modules needs much more memory).
# 2. leanexport writes the theorems named below with everything they depend on, Mathlib included, and nanoda_bin, a kernel written in Rust
#    independently of Lean, checks them; an axiom besides the three standard ones is an error.  Control: without Classical.choice it has to refuse.
#   sh recheck.sh [PROJECT [STEP ...]]      PROJECT as in build.sh; STEP: names of modules, or nanoda, or nanoda-control
here=$(cd "$(dirname "$0")" && pwd); project=${1:-$here}; [ $# -gt 0 ] && shift
steps=${*:-TwoCopiesStatement TwoCopies.Arc TwoCopies.Fock TwoCopies.Trace TwoCopies.Energy TwoCopies.State TwoCopies.Torus TwoCopies.Order TwoCopies.Examples TwoCopiesMain nanoda nanoda-control}
theorems="TwoCopies.two_copies_trace TwoCopies.two_copies_energy TwoCopies.comparison TwoCopies.comparison_torus TwoCopies.E_isLeast TwoCopies.E_K_one TwoCopies.exists_ordered_ground TwoCopies.dc_le TwoCopies.E_bond TwoCopies.E_no_hops TwoCopies.energy_false_for_two TwoCopies.trace_false_for_two"
out=$here/build
cd "$project" || exit 1
command -v lake > /dev/null || { echo "FAILED: lake not found; install elan and open a new terminal"; exit 1; }
base=$(lake env printenv LEAN_PATH) || exit 1
bin=$(dirname "$(lake env sh -c 'elan which lean 2>/dev/null || command -v lean')")
LEAN_PATH=$base:$out; export LEAN_PATH
kernel() { # NAME AXIOMS THEOREMS...    the status of leanexport goes to build/NAME.export
  name=$1; axioms=$2; shift 2
  cat > "$out/$name.json" <<J
{"use_stdin": true, "permitted_axioms": [$axioms],
 "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true, "num_threads": 1, "print_success_message": true}
J
  { "$bin/leanexport" TwoCopiesMain -- "$@" 2> "$out/$name.err"; echo $? > "$out/$name.export"; } | "$bin/nanoda_bin" "$out/$name.json" > "$out/$name.log" 2>&1
}
for s in $steps; do
  t=$(date +%s)
  case $s in
  nanoda)
    kernel nanoda '"propext", "Classical.choice", "Quot.sound"' $theorems || { echo "FAILED nanoda, see build/nanoda.log"; exit 1; }
    [ "$(cat "$out/nanoda.export")" = 0 ] || { echo "FAILED leanexport, see build/nanoda.err"; exit 1; }
    sed -n 's/^\(Checked [0-9]* declarations with no typechecker errors\).*/\1/p' "$out/nanoda.log" ;;
  nanoda-control)
    if kernel nanoda-control '"propext", "Quot.sound"' TwoCopies.comparison_torus; then echo "FAILED: nanoda accepted an axiom that was not permitted"; exit 1; fi
    grep -q 'Classical.choice' "$out/nanoda-control.log" || { echo "FAILED: nanoda refused for another reason, see build/nanoda-control.log"; exit 1; } ;;
  *) "$bin/leanchecker" "$s" > "$out/$s.check" 2>&1 || { echo "FAILED leanchecker $s"; cat "$out/$s.check"; exit 1; } ;;
  esac
  echo "OK $s ($(( $(date +%s) - t )) s)"
done
echo "DONE"
