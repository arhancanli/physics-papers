#!/bin/sh
# Two further checks of the files compiled by build.sh, with programs that come with the Lean toolchain.
# 1. leanchecker replays every declaration of the compiled files through the kernel of Lean, one module per run
#    (one run over all modules needs more than 30 GB of memory).
# 2. leanexport writes the theorems named below with everything they depend on, Mathlib included, and nanoda_bin, a kernel written in Rust
#    independently of Lean, checks them; an axiom besides the three standard ones is an error.
#   sh recheck.sh [PROJECT [STEP ...]]      PROJECT as in build.sh; STEP: names of modules, or nanoda
here=$(cd "$(dirname "$0")" && pwd); project=${1:-$here}; [ $# -gt 0 ] && shift
steps=${*:-NoFluxStatement Flux.Def Flux.Arc Flux.Main Flux.Dual XYTwist.Def XYTwist.Fold XYTwist.Cut XYTwist.Torus Flux.Slice NoFlux Flux.Examples NoFluxExamples Flux.Expel XYLocal.Var XYLocal.Diss XYLocal.Master XYLocal.Star XYLocal.Mat XYLocal.Step XYLocal.Local Flux.Bridge XYTwist.Measure XYTwist.Master XYTwist.Final XYTwist.Plane XYLocal.Kernel PTMirror PTTorus PTSpin PTInfra PTState PTLocal PTGreen PTLimit PTStatement PTGap PTNumber PT2Walk PT2Heat PT2Number XYLocal.Three Flux.Final NoFluxBosons nanoda}
theorems="NoFlux.noFluxBelow NoFlux.noFluxLarge NoFlux.fluxCosts NoFlux.fluxAbove NoFlux.local_iff NoFlux.M_le NoFlux.M_zero NoFlux.H₁_lt_pi NoFlux.bosons_local NoFlux.bosons_no_flux QFlux.flux_weight_three QFlux.flux_weight QFlux.weight_duality QFlux.example_dirac NoFlux.Examples.aM_local NoFlux.Examples.C_nonneg NoFlux.Examples.M_le_volume NoFlux.Examples.uniform_field NoFlux.Examples.uniform_energy NoFlux.Examples.no_matter NoFlux.Examples.big_false NoFlux.Examples.small_true NoFlux.Examples.half_false NoFlux.Examples.everySize_false NoFlux.Examples.noConstant_false"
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
    { "$bin/leanexport" NoFluxBosons NoFluxExamples -- $theorems || echo failed > "$out/export.failed"; } | "$bin/nanoda_bin" "$out/nanoda.json" > "$out/nanoda.log" 2>&1 || { echo "FAILED nanoda, see build/nanoda.log"; exit 1; }
    [ ! -e "$out/export.failed" ] || { echo "FAILED leanexport"; exit 1; }
    sed -n 's/^\(Checked [0-9]* declarations with no typechecker errors\).*/\1/p' "$out/nanoda.log" ;;
  *) "$bin/leanchecker" "$s" > "$out/$s.check" 2>&1 || { echo "FAILED leanchecker $s"; cat "$out/$s.check"; exit 1; } ;;
  esac
  echo "OK $s ($(( $(date +%s) - t )) s)"
done
echo "DONE"
