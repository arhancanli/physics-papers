#!/bin/sh
# Compiles the files one after the other, compares the printed definitions, statements and axioms with axioms.txt and axiomsRepulsion.txt, runs the two controls.
#   sh build.sh                    uses the Mathlib of this folder (once before: lake exe cache get)
#   sh build.sh PROJECT            uses the Mathlib of another Lean project with Mathlib v4.35.0; nothing is written there
#   sh build.sh PROJECT STEP ...   only these steps: names of modules, for example Final.NoFlux or GDTorus, or check, or control
# LEAN_OPTS is passed to the compiler, for example LEAN_OPTS="-j2 -M7500". The results go to the folder build.
here=$(cd "$(dirname "$0")" && pwd); project=${1:-$here}; [ $# -gt 0 ] && shift
steps=${*:-Electrons.Induction GDMax GDSquare GDFock GDTheorem GDTrace GDCar GDElectron PGCarU GDTrotterExp GDTrotterSum GDLimit GDWords GDBlocks GDTrotterOrd GDTrotterCube GDTrotterLim GDTrotterSys GDTrotterWords GDTrotterPos GDFinite GDTheoremF GDTorus GDTrotterModel GDTrotterTK GDTrotter GDTrotterSymm XYTwist.Def Electrons.Fock Electrons.OneOrbital Electrons.Block Electrons.SortedExponentials Electrons.SubFock Electrons.StorageAlgebra Electrons.FewestBonds XYTwist.Fold XYTwist.Cut Electrons.Halving Electrons.OneOrbitalTorus Electrons.BlockTorus Electrons.Storage Electrons.NormOnePair Electrons.Norm Electrons.Reflection Electrons.CutSum Electrons.SourceForm Electrons.SourceDomination Electrons.SlicedTime Electrons.SortedTrace Electrons.TimeOrder Electrons.Slot Electrons.ManySlots Electrons.SlotNorm Electrons.LocalOperators Electrons.SymmetricSlot Electrons.SlotAdjoint Electrons.SlotBound Electrons.Insertions Electrons.Conjugation Electrons.ClusterBound Electrons.SourceFlow Electrons.SlicedInequality Electrons.SlotPositive Electrons.Units Electrons.SlicedTorus Electrons.SingleSteps Electrons.StepDerivative Electrons.RiemannSums Electrons.TimeIntegral Electrons.ImaginaryTime Pairs.OneBlock Electrons.SmallSources Electrons.AllSources Pairs.Definitions Pairs.PairWord Pairs.Hopping Dressing.Kraus Dressing.Size Dressing.Taylor Dressing.Generator Dressing.Dress Dressing.BrokenPairs Dressing.OneBlock Dressing.Torus Dressing.Kernel Dressing.Bridge Pairs.Mirror Pairs.Magnet Pairs.OperatorInequality Field.Statement Flux.Def Flux.Arc Flux.Main Flux.Dual XYTwist.Torus Flux.Slice Field.Expel Field.Electrons Measurement.Flow Measurement.Cone Measurement.Spin Measurement.Basic Measurement.State Measurement.Errors XYLocal.Var XYLocal.Mat Measurement.Noise XYLocal.Diss XYLocal.Master XYLocal.Star XYLocal.Step XYLocal.Local XYTwist.Measure XYTwist.Master XYTwist.Final XYTwist.Plane XYLocal.Kernel PTMirror PTTorus PTSpin PTInfra PTState PTLocal PTGreen PTLimit PTStatement PTGap PTNumber PT2Walk PT2Heat PT2Number XYLocal.Three Measurement.Kernel Measurement.Feedback Measurement.Star Measurement.Destroyed Measurement.Rate Measurement.Electrons Measurement.GapCosts Measurement.Local Measurement.LocalExplicit BlockTwo.Code BlockTwo.Block BlockTwo.Integrals BlockTwo.Coupling BlockTwo.Anisotropy OperatorInequalityStatement Final.Statement Field.Weak Field.Phases Final.Plain Final.NoFlux Pairs.HalfFilling Final.PlainHalf Final.NoFluxHalf Electrons.Pentagon Electrons.PentagonInequality OperatorInequality NoFluxElectronsStatement NoFluxElectrons Repulsion.Fock Repulsion.Block Repulsion.LowestPair Repulsion.Cholesky Repulsion.TrialVector Repulsion.Sectors Repulsion.DataSmall Repulsion.Data14 Repulsion.Data15 Repulsion.Data20 Repulsion.Data21 Repulsion.Symmetry Repulsion.Decay Repulsion.Checks Repulsion.DataVectors Repulsion.DataChecks Repulsion.Near Repulsion.Five Repulsion.Final RepulsiveElectronsStatement RepulsiveElectrons check control}
out=$here/build; mkdir -p "$out/Electrons" "$out/XYTwist" "$out/Pairs" "$out/Dressing" "$out/Field" "$out/Flux" "$out/Measurement" "$out/XYLocal" "$out/BlockTwo" "$out/Final" "$out/Repulsion"
cd "$project" || exit 1
command -v lake > /dev/null || { echo "FAILED: lake not found; install elan and open a new terminal"; exit 1; }
base=$(lake env printenv LEAN_PATH) || { echo "FAILED: no Lean project with Mathlib in $project"; exit 1; }
run() { root=$1; shift; lake env sh -c 'LEAN_PATH=$1; export LEAN_PATH; shift; exec lean "$@"' sh "$base:$out" "--root=$root" $LEAN_OPTS "$@"; }
for s in $steps; do
  t=$(date +%s)
  case $s in
  check)
    for c in "" Repulsion; do
      run "$here" "$here/Check$c.lean" > "$out/axioms$c.txt" 2>&1 && cmp "$out/axioms$c.txt" "$here/axioms$c.txt" || { echo "FAILED: the output build/axioms$c.txt is not axioms$c.txt"; exit 1; }
      echo "OK check: definitions, statements and axioms as in axioms$c.txt ($(( $(date +%s) - t )) s)"
    done ;;
  control)
    # every control in a process of its own
    for c in "" Repulsion; do
      n=$(grep -c '^run_cmd' "$here/Control$c.lean"); k=1; : > "$out/control$c.log"
      while [ $k -le $n ]; do
        awk -v k=$k '/^run_cmd/{i++; if (i != k) next} {print}' "$here/Control$c.lean" > "$out/Control$c$k.lean"
        what=$(sed -n 's/^run_cmd try1 "\([^"]*\)".*/\1/p' "$out/Control$c$k.lean")
        run "$here" "$out/Control$c$k.lean" > "$out/one.log" 2>&1
        grep -o "CTRL.*" "$out/one.log" >> "$out/control$c.log" || echo "CTRL $what: UNDECIDED: the run ended without an answer" >> "$out/control$c.log"
        rm -f "$out/Control$c$k.lean" "$out/one.log"; k=$((k+1))
      done
      case "$c" in "") p='10^4'; q=two ;; *) p='10^5'; q=four ;; esac
      want="all, unchanged: ACCEPTED|half filling, unchanged: ACCEPTED|$p becomes 10^2: REFUSED|2 pi in the place of the first pi: REFUSED|B modulo 2 pi: REFUSED|half filling: $p becomes 10^2: REFUSED|half filling: B modulo 2 pi: REFUSED|half filling: $q electrons per cluster: REFUSED|"
      have=$(sed -nE 's/^.*CTRL (.*: (ACCEPTED|REFUSED|UNDECIDED)).*/\1/p' "$out/control$c.log" | tr '\n' '|')
      [ "$have" = "$want" ] || { echo "FAILED: the control Control$c.lean is not as expected: $have"; exit 1; }
      echo "OK control: Control$c.lean: the kernel accepts the two proved statements and refuses the six changed ones ($(( $(date +%s) - t )) s)"
    done
    cat "$out/control.log" "$out/controlRepulsion.log" > "$out/control.both"; mv "$out/control.both" "$out/control.log" ;;
  *)
    f=$(echo "$s" | tr . /); case $s in GD*|PG*) root=$here/GaussianDomination ;; PT*) root=$here/LatticeSum ;; *) root=$here ;; esac
    run "$root" -o "$out/$f.olean" "$root/$f.lean" > "$out/$s.log" 2>&1 || { echo "FAILED $s, see build/$s.log"; grep -E ': error' "$out/$s.log" | head -5; exit 1; }
    echo "OK $s ($(( $(date +%s) - t )) s)" ;;
  esac
done
echo "DONE"
