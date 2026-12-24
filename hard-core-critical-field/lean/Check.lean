import Meissner

/-! Definitions, statements and axioms. The output is compared with `axioms.txt`. -/
set_option pp.fieldNotation false
#print Meissner.Site
#print Meissner.Bond
#print Meissner.tip
#print Meissner.Plaq
#print Meissner.S
#print Meissner.H
#print Meissner.E
#print Meissner.curl
#print Meissner.IsField
#print Meissner.flux
#print Meissner.G
#print Meissner.IsMinimiser
#print Meissner.H₀
#print Meissner.NoFluxBelow
#print Meissner.FluxCosts
#print Meissner.FluxAbove
#check @Meissner.noFluxBelow
#check @Meissner.fluxCosts
#check @Meissner.fluxAbove
#check @Meissner.E_isLeast
#check @Meissner.H₀_range
#check @Meissner.exists_flux
#check @QFlux.no_flux_plain
#check @QFlux.no_flux_large
#check @QFlux.localBound_holds
#print QFlux.Gauge
#print QFlux.curl
#print QFlux.IsField
#print QFlux.energy
#print QFlux.IsLocalWeight
#check @QFlux.flux_quantised
#check @QFlux.flux_inequality
#check @QFlux.weight_duality
#check @QFlux.flux_weight
#check @QFlux.example_dirac
#check @QFlux.uniform_isField
#check @QFlux.example_uniform
#check @QFlux.flux_weight_three
#check @QFlux.expulsion
#check @QFlux.flux_enters
#print XYT.S
#print XYT.hop
#print XYT.H
#print XYT.IsLowest
#print XYT.Lap
#print XYT.phiM
#print XYT.phiA
#print XYT.jd
#print XYT.kap
#print XYT.trW
#print XYT.pn
#check @XYT.lowest_exists
#check @XYT.gaussian_domination
#check @XYT.energy_bound
#check @XYT.diamagnetic
#check @XYT.master_var
#check @XYT.local_inequality
#check @XYT.hm_pow_norm
#check @XYT.kernel
#check @XYT.trW_three
#check @XYT.local_bound_three
#print Potts.LS.eps
#check @Potts.LS.green_le_sharp
#check @Potts.LS.wgo_le
#print axioms Meissner.noFluxBelow
#print axioms Meissner.fluxCosts
#print axioms Meissner.fluxAbove
#print axioms Meissner.E_isLeast
#print axioms Meissner.H₀_range
#print axioms Meissner.exists_flux
#print axioms QFlux.no_flux_plain
#print axioms QFlux.no_flux_large
#print axioms QFlux.localBound_holds
#print axioms QFlux.flux_quantised
#print axioms QFlux.flux_inequality
#print axioms QFlux.weight_duality
#print axioms QFlux.flux_weight
#print axioms QFlux.example_dirac
#print axioms QFlux.uniform_isField
#print axioms QFlux.example_uniform
#print axioms QFlux.flux_weight_three
#print axioms QFlux.expulsion
#print axioms QFlux.flux_enters
#print axioms XYT.lowest_exists
#print axioms XYT.gaussian_domination
#print axioms XYT.energy_bound
#print axioms XYT.diamagnetic
#print axioms XYT.master_var
#print axioms XYT.local_inequality
#print axioms XYT.hm_pow_norm
#print axioms XYT.kernel
#print axioms XYT.trW_three
#print axioms XYT.local_bound_three
#print axioms Potts.LS.green_le_sharp
#print axioms Potts.LS.wgo_le
