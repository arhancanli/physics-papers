/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VZero.Plain
import VZero.Sanity

/-! Prints the definitions, the statements and the axioms. The output must be the file `axioms.txt`. -/

#print VZero.Fock
#print VZero.ip
#print VZero.wt
#print VZero.co
#print VZero.prH
#print VZero.Pr
#print VZero.Ham
#print VZero.Boson
#print VZero.Gap
#check @VZero.gap_third
#check @VZero.no_eigenvalue
#check @Plain.bare
#check @Plain.bare_eigenvalue
#check @VZero.Boson.one
#check @VZero.gram_F
#check @VZero.price3
#check @VZero.price4
#check @VZero.Tg_all
#check @VZero.gap_of_fourBody
#check @Sanity.inner_monomial
#check @Sanity.Pr_eq_self_iff
#check @Sanity.Pr_rel
#check @Sanity.Pr_eq_zero_iff
#check @Sanity.lau_boson
#check @Sanity.lau_ne_zero
#check @Sanity.lau_zero
#check @Sanity.not_gap_one
#check @Sanity.not_gap_three
#check @Sanity.ham_zero
#print axioms VZero.gap_third
#print axioms VZero.no_eigenvalue
#print axioms Plain.bare
#print axioms Plain.bare_eigenvalue
#print axioms VZero.Boson.one
#print axioms VZero.gram_F
#print axioms VZero.price3
#print axioms VZero.price4
#print axioms VZero.Tg_all
#print axioms VZero.gap_of_fourBody
#print axioms Sanity.inner_monomial
#print axioms Sanity.Pr_eq_self_iff
#print axioms Sanity.Pr_rel
#print axioms Sanity.Pr_eq_zero_iff
#print axioms Sanity.lau_boson
#print axioms Sanity.lau_ne_zero
#print axioms Sanity.lau_zero
#print axioms Sanity.not_gap_one
#print axioms Sanity.not_gap_three
#print axioms Sanity.ham_zero
