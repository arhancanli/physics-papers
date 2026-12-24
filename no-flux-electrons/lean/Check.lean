import NoFluxElectrons
import OperatorInequality

/-! Definitions, statements and axioms. The output is compared with `axioms.txt`. -/
set_option pp.fieldNotation false
#print NoFluxElectrons.Point
#print NoFluxElectrons.Bond
#print NoFluxElectrons.next
#print NoFluxElectrons.IsField
#print NoFluxElectrons.Mode
#print NoFluxElectrons.State
#print NoFluxElectrons.Op
#print NoFluxElectrons.c
#print NoFluxElectrons.cluster
#print NoFluxElectrons.a
#print NoFluxElectrons.sgn
#print NoFluxElectrons.H
#print NoFluxElectrons.E
#print NoFluxElectrons.Ehalf
#print NoFluxElectrons.G
#print NoFluxElectrons.IsMinimiser
#print NoFluxElectrons.NoFluxBelow
#print NoFluxElectrons.Statement
#print NoFluxElectrons.Comparison
#check @NoFluxElectrons.statement
#check @NoFluxElectrons.comparison
#check @NoFluxElectrons.car
#check @NoFluxElectrons.E_isLeast
#check @NoFluxElectrons.Ehalf_isLeast
#print ElectronFlux.NoFluxBelow
#print ElectronFlux.NoFluxBelowHalf
#print ElectronFlux.OnlySmallPhases
#print ElectronFlux.FluxAbove
#print ElectronFlux.Ee
#print ElectronFlux.Ehalf
#print ElectronFlux.turn
#print ElectronFlux.LocalII
#print NoFlux.IsMinimiser
#print NoFlux.G
#print NoFlux.IsField
#print NoFlux.curl
#print NoFlux.tip
#print NoFlux.H₁
#print NoFlux.M
#print NoFlux.Admissible
#print NoFlux.LocalMatter
#print OpIneq.Point
#print OpIneq.Bond
#print OpIneq.tip
#print OpIneq.sgn
#print OpIneq.ann
#print OpIneq.Mode
#print OpIneq.c
#print OpIneq.Block
#print OpIneq.Block.Mirror
#print OpIneq.blockH
#print OpIneq.a
#print OpIneq.H
#print OpIneq.E
#print OpIneq.blockII
#print OpIneq.Inequality
#print OpIneq.NoFieldLowers
#print EF.PB
#print EF.PB.J0
#print EF.PB.an
#check @ElectronFlux.noFluxBelow
#check @ElectronFlux.noFluxBelowHalf
#check @ElectronFlux.onlySmallPhases
#check @ElectronFlux.fluxAbove
#check @ElectronFlux.localII
#check @EM.electrons_local_ex
#check @EF.tri_J0
#check @EF.tri_an
#check @OpIneq.inequality
#check @OpIneq.noFieldLowers
#check @OpIneq.paperBlocks
#check @EF.op_all
#check @EF.op2
#check @EF.dressing_pb
#check @EF.few_broken
#check @EF.Pb_V2
#check @EF.half_ground
#check @EM.basic_err
#check @EM.feed
#check @EM.star_torus
#check @EM.sqrtR_three
#check @NoFlux.noFlux_H₀
#print axioms NoFluxElectrons.statement
#print axioms NoFluxElectrons.comparison
#print axioms NoFluxElectrons.car
#print axioms NoFluxElectrons.E_isLeast
#print axioms NoFluxElectrons.Ehalf_isLeast
#print axioms ElectronFlux.noFluxBelow
#print axioms ElectronFlux.noFluxBelowHalf
#print axioms ElectronFlux.onlySmallPhases
#print axioms ElectronFlux.fluxAbove
#print axioms ElectronFlux.localII
#print axioms EM.electrons_local_ex
#print axioms EF.tri_J0
#print axioms EF.tri_an
#print axioms OpIneq.inequality
#print axioms OpIneq.noFieldLowers
#print axioms OpIneq.paperBlocks
#print axioms EF.op_all
#print axioms EF.op2
#print axioms EF.dressing_pb
#print axioms EF.few_broken
#print axioms EF.Pb_V2
#print axioms EF.half_ground
#print axioms EM.basic_err
#print axioms EM.feed
#print axioms EM.star_torus
#print axioms EM.sqrtR_three
#print axioms NoFlux.noFlux_H₀
