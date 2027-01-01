/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeGap.GapNumbers
import KagomeFront.ReduceAll

/-! # The joining file with the trees put in (1 January 2027)

`Pic.beginningsK` (ReduceAll.lean) proves `BeginningsK` by evaluation in the kernel.  Left are `Certificate` and `Ears`: numbers that only programs have checked. -/

namespace KagomeGap.Join

open KagomeFront

/-- **CONDITIONAL on the seven windows of Table 1 (`Certificate`) and on `f < 1` for the other windows (`Ears`)** -/
theorem gap_of_two (cert : Certificate) (ears : Ears) : Kagome.GapOnParallelograms := gap_of_numbers Pic.beginningsK cert ears

end KagomeGap.Join

#print axioms KagomeFront.Pic.beginningsK
#print axioms KagomeFront.leftW_lA
#print axioms KagomeFront.legalises_lA
#print axioms KagomeGap.Join.gap_of_two
