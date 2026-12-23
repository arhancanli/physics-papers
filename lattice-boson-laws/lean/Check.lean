import Occupation.Levels
import Laws.Sanity

/-! Prints the definitions, the statements and the axioms. The output must be the file `axioms.txt`. -/

#print Occupation.ann
#print Occupation.cre
#print Occupation.nop
#print Occupation.hamil
#print Occupation.InSec
#print Occupation.ipr
#print Occupation.EigSet
#print Occupation.IsGround
#print Occupation.Hyp
#print Occupation.rho
#print Occupation.rho2
#print Occupation.gma
#print Occupation.gma4
#print Laws.IP
#print Laws.Ham
#print Laws.Has
#print Laws.Eigen
#print Laws.num
#print Laws.num2
#print Laws.gam
#print Laws.gam4
#print Laws.Model
#print Laws.Law1
#print Laws.Law2
#print Laws.FourPoint
#print Laws.t2
#print Laws.HamW
#print BoseHubbard.Conf
#print BoseHubbard.ham
#print BoseHubbard.energy
#check @Laws.law1
#check @Laws.law2
#check @Laws.four_point
#check @Occupation.density
#check @Occupation.gaps
#check @Occupation.gaps_mult
#check @Occupation.convex
#check @Occupation.wick
#check @Occupation.simple
#check @Occupation.energy_eq
#check @Occupation.ground_ex
#check @Occupation.eig_eq
#check @Occupation.wv_ham
#check @Occupation.ip_eq
#check @Laws.two_sites
#check @Laws.fails_with_neighbour_repulsion
#check @BoseHubbard.energy_convex
#print axioms Laws.law1
#print axioms Laws.law2
#print axioms Laws.four_point
#print axioms Occupation.density
#print axioms Occupation.gaps
#print axioms Occupation.gaps_mult
#print axioms Occupation.convex
#print axioms Occupation.wick
#print axioms Occupation.simple
#print axioms Occupation.energy_eq
#print axioms Occupation.ground_ex
#print axioms Occupation.eig_eq
#print axioms Occupation.wv_ham
#print axioms Occupation.ip_eq
#print axioms Laws.two_sites
#print axioms Laws.fails_with_neighbour_repulsion
#print axioms BoseHubbard.energy_convex
