#!/bin/sh
# Two further checks of the files compiled by build.sh, with programs that come with the Lean toolchain.
# 1. leanchecker replays every declaration of the compiled files through the kernel of Lean, one module per run
#    (one run over all modules needs more than 30 GB of memory).
# 2. leanexport writes the theorems named below with everything they depend on, Mathlib included, and nanoda_bin, a kernel written in Rust
#    independently of Lean, checks them; an axiom besides the three standard ones is an error.
#   sh recheck.sh [PROJECT [STEP ...]]      PROJECT as in build.sh; STEP: names of modules, or nanoda (block with attraction), or nanodaRepulsion
here=$(cd "$(dirname "$0")" && pwd); project=${1:-$here}; [ $# -gt 0 ] && shift
steps=${*:-nanoda nanodaRepulsion Electrons.Induction GDMax GDSquare GDFock GDTheorem GDTrace GDCar GDElectron PGCarU GDTrotterExp GDTrotterSum GDLimit GDWords GDBlocks GDTrotterOrd GDTrotterCube GDTrotterLim GDTrotterSys GDTrotterWords GDTrotterPos GDFinite GDTheoremF GDTorus GDTrotterModel GDTrotterTK GDTrotter GDTrotterSymm XYTwist.Def Electrons.Fock Electrons.OneOrbital Electrons.Block Electrons.SortedExponentials Electrons.SubFock Electrons.StorageAlgebra Electrons.FewestBonds XYTwist.Fold XYTwist.Cut Electrons.Halving Electrons.OneOrbitalTorus Electrons.BlockTorus Electrons.Storage Electrons.NormOnePair Electrons.Norm Electrons.Reflection Electrons.CutSum Electrons.SourceForm Electrons.SourceDomination Electrons.SlicedTime Electrons.SortedTrace Electrons.TimeOrder Electrons.Slot Electrons.ManySlots Electrons.SlotNorm Electrons.LocalOperators Electrons.SymmetricSlot Electrons.SlotAdjoint Electrons.SlotBound Electrons.Insertions Electrons.Conjugation Electrons.ClusterBound Electrons.SourceFlow Electrons.SlicedInequality Electrons.SlotPositive Electrons.Units Electrons.SlicedTorus Electrons.SingleSteps Electrons.StepDerivative Electrons.RiemannSums Electrons.TimeIntegral Electrons.ImaginaryTime Pairs.OneBlock Electrons.SmallSources Electrons.AllSources Pairs.Definitions Pairs.PairWord Pairs.Hopping Dressing.Kraus Dressing.Size Dressing.Taylor Dressing.Generator Dressing.Dress Dressing.BrokenPairs Dressing.OneBlock Dressing.Torus Dressing.Kernel Dressing.Bridge Pairs.Mirror Pairs.Magnet Pairs.OperatorInequality Field.Statement Flux.Def Flux.Arc Flux.Main Flux.Dual XYTwist.Torus Flux.Slice Field.Expel Field.Electrons Measurement.Flow Measurement.Cone Measurement.Spin Measurement.Basic Measurement.State Measurement.Errors XYLocal.Var XYLocal.Mat Measurement.Noise XYLocal.Diss XYLocal.Master XYLocal.Star XYLocal.Step XYLocal.Local XYTwist.Measure XYTwist.Master XYTwist.Final XYTwist.Plane XYLocal.Kernel PTMirror PTTorus PTSpin PTInfra PTState PTLocal PTGreen PTLimit PTStatement PTGap PTNumber PT2Walk PT2Heat PT2Number XYLocal.Three Measurement.Kernel Measurement.Feedback Measurement.Star Measurement.Destroyed Measurement.Rate Measurement.Electrons Measurement.GapCosts Measurement.Local Measurement.LocalExplicit BlockTwo.Code BlockTwo.Block BlockTwo.Integrals BlockTwo.Coupling BlockTwo.Anisotropy OperatorInequalityStatement Final.Statement Field.Weak Field.Phases Final.Plain Final.NoFlux Pairs.HalfFilling Final.PlainHalf Final.NoFluxHalf Electrons.Pentagon Electrons.PentagonInequality OperatorInequality NoFluxElectronsStatement NoFluxElectrons Repulsion.Fock Repulsion.Block Repulsion.LowestPair Repulsion.Cholesky Repulsion.TrialVector Repulsion.Sectors Repulsion.DataSmall Repulsion.Data14 Repulsion.Data15 Repulsion.Data20 Repulsion.Data21 Repulsion.Symmetry Repulsion.Decay Repulsion.Checks Repulsion.DataVectors Repulsion.DataChecks Repulsion.Near Repulsion.Five Repulsion.Final RepulsiveElectronsStatement RepulsiveElectrons}
theorems="NoFluxElectrons.statement NoFluxElectrons.comparison NoFluxElectrons.car NoFluxElectrons.E_isLeast NoFluxElectrons.Ehalf_isLeast ElectronFlux.noFluxBelow ElectronFlux.noFluxBelowHalf ElectronFlux.onlySmallPhases ElectronFlux.fluxAbove ElectronFlux.localII EM.electrons_local_ex EF.tri_J0 EF.tri_an OpIneq.inequality OpIneq.noFieldLowers OpIneq.paperBlocks EF.op_all EF.op2 EF.dressing_pb EF.few_broken EF.Pb_V2 EF.half_ground EM.basic_err EM.feed EM.star_torus EM.sqrtR_three NoFlux.noFlux_H₀"
repulsive="RepulsiveElectrons.statement RepulsiveElectrons.comparison RepulsiveElectrons.car RepulsiveElectrons.E_isLeast RepulsiveElectrons.Ehalf_isLeast RB.five"
out=$here/build
cd "$project" || exit 1
command -v lake > /dev/null || { echo "FAILED: lake not found; install elan and open a new terminal"; exit 1; }
base=$(lake env printenv LEAN_PATH) || exit 1
bin=$(dirname "$(lake env sh -c 'elan which lean 2>/dev/null || command -v lean')")
LEAN_PATH=$base:$out; export LEAN_PATH
for s in $steps; do
  t=$(date +%s)
  case $s in
  nanoda|nanodaRepulsion)
    case $s in nanoda) roots="NoFluxElectrons OperatorInequality"; names=$theorems ;; *) roots=RepulsiveElectrons; names=$repulsive ;; esac
    cat > "$out/$s.json" <<J
{"use_stdin": true, "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
 "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true, "num_threads": 1, "print_success_message": true}
J
    rm -f "$out/export.failed"
    { "$bin/leanexport" $roots -- $names || echo failed > "$out/export.failed"; } | "$bin/nanoda_bin" "$out/$s.json" > "$out/$s.log" 2>&1 || { echo "FAILED $s, see build/$s.log"; exit 1; }
    [ ! -e "$out/export.failed" ] || { echo "FAILED leanexport"; exit 1; }
    sed -n 's/^\(Checked [0-9]* declarations with no typechecker errors\).*/\1/p' "$out/$s.log" ;;
  *) "$bin/leanchecker" "$s" > "$out/$s.check" 2>&1 || { echo "FAILED leanchecker $s"; cat "$out/$s.check"; exit 1; } ;;
  esac
  echo "OK $s ($(( $(date +%s) - t )) s)"
done
echo "DONE"
