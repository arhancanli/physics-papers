import BoseConvex.Series
import BoseConvex.Sanity
import BoseConvex.SanityHeat

/-! Prints the definitions, the statements and the axioms. The output must be the file `axioms.txt`. -/

#print BoseHubbard.Conf
#print BoseHubbard.ham
#print BoseHubbard.energy
#print BoseHubbard.chi
#print BoseHubbard.heat
#check @BoseHubbard.energy_convex
#check @BoseHubbard.finite_time
#check @BoseHubbard.energy_isLeast
#check @BoseHubbard.heat_series
#check @BoseHubbard.one_site
#check @BoseHubbard.one_site_gap
#check @BoseHubbard.fails_for_attraction
#check @BoseHubbard.free
#check @BoseHubbard.free_equality
#check @BoseHubbard.two_sites_free
#check @BoseHubbard.ham_two_sites
#check @BoseHubbard.one_site_heat
#check @BoseHubbard.finite_time_sharp
#print axioms BoseHubbard.energy_convex
#print axioms BoseHubbard.finite_time
#print axioms BoseHubbard.energy_isLeast
#print axioms BoseHubbard.heat_series
#print axioms BoseHubbard.one_site
#print axioms BoseHubbard.one_site_gap
#print axioms BoseHubbard.fails_for_attraction
#print axioms BoseHubbard.free
#print axioms BoseHubbard.free_equality
#print axioms BoseHubbard.two_sites_free
#print axioms BoseHubbard.ham_two_sites
#print axioms BoseHubbard.one_site_heat
#print axioms BoseHubbard.finite_time_sharp
