import NoFluxBosons
import NoFluxExamples

/-! Definitions, statements and axioms. The output is compared with `axioms.txt`. -/
set_option pp.fieldNotation false
#print NoFlux.Site
#print NoFlux.Bond
#print NoFlux.tip
#print NoFlux.Plaq
#print NoFlux.curl
#print NoFlux.IsField
#print NoFlux.flux
#print NoFlux.Admissible
#print NoFlux.M
#print NoFlux.G
#print NoFlux.IsMinimiser
#print NoFlux.LocalMatter
#print NoFlux.H₁
#print NoFlux.NoFluxBelow
#print NoFlux.NoFluxLarge
#print NoFlux.FluxCosts
#print NoFlux.FluxAbove
#check @NoFlux.noFluxBelow
#check @NoFlux.noFluxLarge
#check @NoFlux.fluxCosts
#check @NoFlux.fluxAbove
#check @NoFlux.M_zero
#check @NoFlux.M_nonneg
#check @NoFlux.M_le
#check @NoFlux.local_iff
#check @NoFlux.H₁_lt_pi
#check @NoFlux.flux_quant
#print QFlux.groundEnergy
#print XYT.IsLowest
#print XYT.H
#print XYT.hop
#print XYT.S
#check @QFlux.groundEnergy_spec
#check @NoFlux.bosons_local
#check @NoFlux.bosons_no_flux
#check @QFlux.flux_weight
#check @QFlux.flux_weight_three
#check @QFlux.example_dirac
#check @NoFlux.Examples.aM_local
#check @NoFlux.Examples.C_nonneg
#check @NoFlux.Examples.M_le_volume
#check @NoFlux.Examples.uniform_field
#check @NoFlux.Examples.uniform_energy
#check @NoFlux.Examples.no_matter
#print NoFlux.Examples.Below
#print NoFlux.Examples.Hbig
#print NoFlux.Examples.Hsmall
#print NoFlux.Examples.Hopen
#print NoFlux.Examples.AboveWith
#print NoFlux.Examples.EverySize
#print NoFlux.Examples.NoConstant
#check @NoFlux.Examples.big_false
#check @NoFlux.Examples.small_true
#check @NoFlux.Examples.half_false
#check @NoFlux.Examples.everySize_false
#check @NoFlux.Examples.noConstant_false
#print axioms NoFlux.noFluxBelow
#print axioms NoFlux.noFluxLarge
#print axioms NoFlux.fluxCosts
#print axioms NoFlux.fluxAbove
#print axioms NoFlux.bosons_local
#print axioms NoFlux.bosons_no_flux
#print axioms QFlux.flux_weight_three
#print axioms NoFlux.Examples.no_matter
#print axioms NoFlux.Examples.big_false
#print axioms NoFlux.Examples.small_true
#print axioms NoFlux.Examples.half_false
#print axioms NoFlux.Examples.everySize_false
#print axioms NoFlux.Examples.noConstant_false
