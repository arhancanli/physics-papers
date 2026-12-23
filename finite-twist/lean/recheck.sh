#!/bin/sh
# Two further checks of the files compiled by build.sh, with programs that come with the Lean toolchain.
# 1. leanchecker replays every declaration of the compiled files through the kernel of Lean, one module per run
#    (one run over all modules needs more than 30 GB of memory).
# 2. leanexport writes the theorems named below with everything they depend on, Mathlib included, and nanoda_bin, a kernel written in Rust
#    independently of Lean, checks them; an axiom besides the three standard ones is an error.
#   sh recheck.sh [PROJECT [STEP ...]]      PROJECT as in build.sh; STEP: names of modules, or nanoda
here=$(cd "$(dirname "$0")" && pwd); project=${1:-$here}; [ $# -gt 0 ] && shift
steps=${*:-XYTwist.Def XYTwist.Fold XYTwist.Cut XYTwist.Torus XYTwist.Measure XYTwist.Master XYTwist.Final XYTwist.Plane XYTwist.Twist XYTwist.Line XYTwist.Textbook XYTwist.Sharp XYTwist.Gauss XYTwist.Proj XYTwist.Corr XYTwist.CorrMaster XYTwist.Plane2 XYTwist.Series XYTwist.Sum2 XYTwist.Noise2 XYTwist.Two XYTwist.Textbook2 PTMirror PTTorus PTSpin PTInfra PTState PTLocal PTGreen PTLimit PTStatement PTGap PTNumber PT2Walk PT2Heat PT2Number nanoda}
theorems="Textbook.plane_twist Textbook.uniform_twist Textbook.plane_eq_uniform Textbook.per_length Textbook.uniform_upper Textbook.graph Textbook.low_eigen Textbook.spin_half Textbook.S_eq Textbook.H_eq Textbook.not_empty Textbook.too_large Textbook.wrong_sign Textbook.no_hopping XYT.twist_cost XYT.gaussian_domination XYT.energy_bound XYT.diamagnetic XYT.lowest_exists XYT.Modes.master Potts.LS.green_le_sharp Potts.LS.wgo_le Textbook.D.two_plane Textbook.D.two_uniform Textbook.D.two_upper Textbook.D.two_limit Textbook.D.two_not_empty Textbook.D.two_too_large Textbook.D.two_wrong_sign Textbook.D.two_no_hopping Textbook.D.three_plane Textbook.D.three_uniform Textbook.D.plane_eq_uniform Textbook.D.graph Textbook.D.low_eigen Textbook.D.H_eq Textbook.D.uniform_upper XYT.twist_cost_two XYT.twist_cost_million XYT.Meas.corr_master XYT.corr_bound XYT.noise_sum XYT.rho_sum Potts.LS.green_le_million XYT.vgo_le"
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
    { "$bin/leanexport" XYTwist.Textbook2 -- $theorems || echo failed > "$out/export.failed"; } | "$bin/nanoda_bin" "$out/nanoda.json" > "$out/nanoda.log" 2>&1 || { echo "FAILED nanoda, see build/nanoda.log"; exit 1; }
    [ ! -e "$out/export.failed" ] || { echo "FAILED leanexport"; exit 1; }
    sed -n 's/^\(Checked [0-9]* declarations with no typechecker errors\).*/\1/p' "$out/nanoda.log" ;;
  *) "$bin/leanchecker" "$s" > "$out/$s.check" 2>&1 || { echo "FAILED leanchecker $s"; cat "$out/$s.check"; exit 1; } ;;
  esac
  echo "OK $s ($(( $(date +%s) - t )) s)"
done
echo "DONE"
