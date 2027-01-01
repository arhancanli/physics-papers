/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeGap.GapTwo
import KagomeFront.EarsDone
/-! # The uniform gap from `Certificate` alone. imports the 911 trees through GapTwo -/
namespace KagomeGap.Join
open KagomeFront
/-- **CONDITIONAL on the seven windows of Table 1 (`Certificate`), and on nothing else** -/
theorem gap_of_certificate (cert : Certificate) : Kagome.GapOnParallelograms := gap_of_two cert KagomeFront.Ear.ears
end KagomeGap.Join
#print axioms KagomeGap.Join.gap_of_certificate
