#!/bin/sh
# Two further checks of the files compiled by build.sh, with programs that come with the Lean toolchain.
# 1. leanchecker replays every declaration of the compiled files through the kernel of Lean, one module per run
#    (one run over all modules needs more than 30 GB of memory).
# 2. leanexport writes the theorems named below with everything they depend on, Mathlib included, and nanoda_bin, a kernel written in Rust
#    independently of Lean, checks them; an axiom besides the three standard ones is an error.
#   sh recheck.sh [PROJECT [STEP ...]]      PROJECT as in build.sh; STEP: names of modules, or nanoda
here=$(cd "$(dirname "$0")" && pwd); project=${1:-$here}; [ $# -gt 0 ] && shift
steps=${*:-HardCore.Statement HardCore.Exchange HardCore.Correlation HardCore.Space HardCore.Limit HardCore.Unique HardCore.Facts HardCore.Comm HardCore.Modes HardCore.Twist HardCore.Lattice HardCore.Blocks HardCore.Sums HardCore.Final HardCore.Main HardCore.Sanity HardCore.Textbook BoseHubbard.Fock BoseHubbard.Variational BoseHubbard.Positivity BoseHubbard.Model BoseHubbard.Folding BoseHubbard.Tensor BoseHubbard.Convexity BoseHubbard.SecondOrder BoseHubbard.Torus nanoda}
theorems="HardCore.condensation HardCore.dilute HardCore.everyDensity HardCore.fails_without_hopping Textbook.ground_iff Textbook.cond_largest Textbook.condensation Textbook.dilute Textbook.thermodynamic Textbook.not_empty Textbook.three_false Textbook.no_hopping_false"
out=$here/build
cd "$project" || exit 1
command -v lake > /dev/null || { echo "FAILED: lake not found; install elan and open a new terminal"; exit 1; }
base=$(lake env printenv LEAN_PATH) || exit 1
bin=$(dirname "$(lake env sh -c 'elan which lean 2>/dev/null || command -v lean')")
LEAN_PATH=$base:$out; export LEAN_PATH
for s in $steps; do
  t=$(date +%s)
  case $s in
  nanoda)
    cat > "$out/nanoda.json" <<J
{"use_stdin": true, "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
 "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true, "num_threads": 1, "print_success_message": true}
J
    rm -f "$out/export.failed"
    { "$bin/leanexport" HardCore.Textbook -- $theorems || echo failed > "$out/export.failed"; } | "$bin/nanoda_bin" "$out/nanoda.json" > "$out/nanoda.log" 2>&1 || { echo "FAILED nanoda, see build/nanoda.log"; exit 1; }
    [ ! -e "$out/export.failed" ] || { echo "FAILED leanexport"; exit 1; }
    sed -n 's/^\(Checked [0-9]* declarations with no typechecker errors\).*/\1/p' "$out/nanoda.log" ;;
  *) "$bin/leanchecker" "$s" > "$out/$s.check" 2>&1 || { echo "FAILED leanchecker $s"; cat "$out/$s.check"; exit 1; } ;;
  esac
  echo "OK $s ($(( $(date +%s) - t )) s)"
done
echo "DONE"
