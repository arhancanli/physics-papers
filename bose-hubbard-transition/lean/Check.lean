/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.Plain

/-! Prints the definitions, the statements and the axioms. The output must be the file `axioms.txt`. -/

open BoseHubbard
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
#print Plain.Site
#print Plain.unit
#print Plain.IP
#print Plain.Ham
#check @fock_space
#check @mem_particles_iff
#check @ev_spec
#check @condensate
#check @condensate_four
#check @condensate'
#check @condensate_plain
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
#print axioms fock_space
#print axioms mem_particles_iff
#print axioms ev_spec
#print axioms ground_exists
#print axioms ground_eig
#print axioms ground_unique_phase
#print axioms gamma0_le
#print axioms condensate
#print axioms condensate_four
#print axioms condensate'
#print axioms condensate_plain
