#!/bin/sh
# Two further checks of the files compiled by build.sh, with programs that come with the Lean toolchain.
# 1. leanchecker replays every declaration of the compiled files through the kernel of Lean.
# 2. leanexport writes the theorems explicit_plain, two_phases_plain, density_matrix_plain, condensate_four and transition with everything they depend on to a text file (more than 200 MB, build/two_phases.export), and nanoda_bin,
#    a kernel written in Rust independently of Lean, checks this file and lists the axioms.
#   sh recheck.sh [PROJECT [STEP ...]]      PROJECT as in build.sh; STEP: names of files, or export, or nanoda
here=$(cd "$(dirname "$0")" && pwd); project=${1:-$here}; [ $# -gt 0 ] && shift
steps=${*:-Fock Variational Positivity Model Folding Tensor Convexity SecondOrder Torus Occupation InfraredBound Statements SumRules Continuity Moments LatticeSum Excluded35 Excluded30 Condensate Textbook Excitations WeightedSums FixedPoint ChargeGap Insulator NeutralGap TwoPhases AnyState FalseStatements Plain export nanoda}
out=$here/build
cd "$project" || exit 1
command -v lake > /dev/null || { echo "FAILED: lake not found; install elan and open a new terminal"; exit 1; }
base=$(lake env printenv LEAN_PATH) || exit 1
bin=$(dirname "$(lake env sh -c 'elan which lean 2>/dev/null || command -v lean')")
LEAN_PATH=$base:$out; export LEAN_PATH
for s in $steps; do
  case $s in
  export) "$bin/leanexport" BoseHubbard.Plain -- explicit_plain two_phases_plain density_matrix_plain BoseHubbard.condensate_four BoseHubbard.transition > "$out/two_phases.export" || { echo "FAILED leanexport"; exit 1; } ;;
  nanoda)
    cat > "$out/nanoda.json" <<J
{"export_file_path": "$out/two_phases.export", "use_stdin": false, "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
 "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true, "num_threads": 1,
 "pp_declars": ["explicit_plain", "two_phases_plain", "density_matrix_plain", "BoseHubbard.condensate_four", "BoseHubbard.transition"], "pp_to_stdout": true, "print_success_message": true}
J
    "$bin/nanoda_bin" "$out/nanoda.json" > "$out/nanoda.log" 2>&1 || { echo "FAILED nanoda, see build/nanoda.log"; exit 1; }
    tail -1 "$out/nanoda.log" ;;
  *) "$bin/leanchecker" "BoseHubbard.$s" > "$out/$s.check" 2>&1 || { echo "FAILED leanchecker $s"; cat "$out/$s.check"; exit 1; } ;;
  esac
  echo "OK $s"
done
echo "DONE"
