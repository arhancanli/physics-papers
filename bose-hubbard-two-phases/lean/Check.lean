/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.Plain
import BoseHubbard.FalseStatements

/-! Prints the definitions, the statements and the axioms. The output must be the file `axioms.txt`. -/

open BoseHubbard
#print Plain.Site
#print Plain.unit
#print Plain.IP
#print Plain.Ham
#print Plain.Has
#print Plain.En
#print Plain.Ground
#print Plain.ann
#print Plain.zero
#print Plain.rho
#print Tor
#print ev
#print Fock
#print cF
#print dF
#print particles
#print sec
#print Hbh
#print IsGround
#print gamma0
#check @explicit_plain
#check @two_phases_plain
#check @density_matrix_plain
#check @gap_perp
#check @ground_eig
#check @ground_unique_phase
#check @gamma0_le
#check @fock_space
#check @mem_particles_iff
#check @ev_spec
#check @condensate
#check @condensate_four
#check @insulator
#check @no_state
#check @charge_gap
#check @neutral_gap
#check @transition
#check @two_phases
#check @Mott.gap
#check @Mott.gap_fixed
#check @insulator_from_five_is_false
#check @condensate_up_to_468_is_false
#print axioms fold_Ham
#print axioms BH.phase
#print axioms BH.convex
#print axioms graph_convex
#print axioms BH.second
#print axioms BH.second_inverse
#print axioms infrared
#print axioms infrared_any
#print axioms BH.chem
#print axioms sum_gam
#print axioms sum_kin
#print axioms mom1
#print axioms mom2
#print axioms green_le
#print axioms excluded
#print axioms excluded2
#print axioms no_value
#print axioms ground_exists
#print axioms Mott.F_bd
#print axioms Mott.exists_v
#print axioms Mott.energy
#print axioms gap_perp
#print axioms ground_eig
#print axioms ground_unique_phase
#print axioms gamma0_le
#print axioms fock_space
#print axioms mem_particles_iff
#print axioms ev_spec
#print axioms condensate
#print axioms condensate_four
#print axioms insulator
#print axioms no_state
#print axioms charge_gap
#print axioms neutral_gap
#print axioms transition
#print axioms two_phases
#print axioms Mott.gap
#print axioms Mott.gap_fixed
#print axioms insulator_from_five_is_false
#print axioms condensate_up_to_468_is_false
#print axioms explicit_plain
#print axioms two_phases_plain
#print axioms density_matrix_plain
