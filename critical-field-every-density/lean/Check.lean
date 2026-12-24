import TwoCopiesMain

/-! Definitions, statements and axioms. The output is compared with `axioms.txt`. -/
set_option pp.fieldNotation false
#print TwoCopies.S
#print TwoCopies.H
#print TwoCopies.K
#print TwoCopies.E
#print TwoCopies.Con
#print TwoCopies.TraceInequality
#print TwoCopies.EnergyInequality
#print TwoCopies.IsState
#print TwoCopies.StateInequality
#print TwoCopies.Site
#print TwoCopies.Bond
#print TwoCopies.tip
#print TwoCopies.order
#print TwoCopies.TorusInequality
#check @TwoCopies.two_copies_trace
#check @TwoCopies.two_copies_energy
#check @TwoCopies.comparison
#check @TwoCopies.comparison_torus
#check @TwoCopies.E_isLeast
#check @TwoCopies.E_K_one
#check @TwoCopies.exists_ordered_ground
#check @TwoCopies.dc_le
#print TwoCopies.s₁
#print TwoCopies.t₁
#check @TwoCopies.E_bond
#check @TwoCopies.E_no_hops
#check @TwoCopies.energy_false_for_two
#check @TwoCopies.trace_false_for_two
#print axioms TwoCopies.two_copies_trace
#print axioms TwoCopies.two_copies_energy
#print axioms TwoCopies.comparison
#print axioms TwoCopies.comparison_torus
#print axioms TwoCopies.E_isLeast
#print axioms TwoCopies.E_K_one
#print axioms TwoCopies.exists_ordered_ground
#print axioms TwoCopies.dc_le
#print axioms TwoCopies.E_bond
#print axioms TwoCopies.E_no_hops
#print axioms TwoCopies.energy_false_for_two
#print axioms TwoCopies.trace_false_for_two
