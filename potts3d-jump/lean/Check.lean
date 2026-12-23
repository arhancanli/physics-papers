/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PT4Check
import PT4Final
import Audit.Theorem7
import Audit.Sanity

/-! Prints the definitions, the statements and the axioms. `build.sh` compares the output with `axioms.txt`. -/

#print Potts.Site
#print Potts.equalBonds
#print Potts.favoured
#print Potts.Z
#print Potts.press
#print Potts.IsPressure
#print Potts.IsDensity
#print Potts.JumpStatement
#print Potts.FullJump
#print Audit.torus
#print Audit.mono
#print Audit.num
#print Audit.wt
#print Audit.share
#print Audit.Words
#check @potts_three_dimensions_q_ge_7
#check @Potts.potts_full_7
#check @Potts.potts_full_8
#check @Potts.potts_jump_18
#check @Potts.JumpStatement.full
#check @Potts.energy_not_diff
#check @Potts.FK.three_point
#check @Potts.press_le_cube
#check @Audit.mono_eq
#check @Audit.theorem_1_1
#check @Audit.audit_18
#check @Audit.full_not_two
#check @Audit.not_two
#print axioms potts_three_dimensions_q_ge_7
#print axioms Potts.potts_full_7
#print axioms Potts.potts_full_8
#print axioms Potts.potts_jump_18
#print axioms Potts.JumpStatement.full
#print axioms Potts.energy_not_diff
#print axioms Potts.FK.three_point
#print axioms Potts.press_le_cube
#print axioms Audit.mono_eq
#print axioms Audit.theorem_1_1
#print axioms Audit.audit_18
#print axioms Audit.full_not_two
#print axioms Audit.not_two
#print axioms Potts.chessboard
#print axioms Potts.gaussian_domination
#print axioms Potts.theta_mono
#print axioms Potts.green_bound_sharp
#print axioms Potts.FK.fk_fkg
#print axioms Potts.weak_jump_7
#print axioms Potts.six
#print axioms Audit.order_parameter
#print axioms Audit.density_one
#print axioms Audit.density_zero
