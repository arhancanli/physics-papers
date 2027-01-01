/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.FinDefs

/-! # The finite check, lost steps 0 to 2; kernel `decide` -/

namespace KagomeFront

theorem fin0 : FinI 0 := by decide +kernel
theorem fin1 : FinI 1 := by decide +kernel
theorem fin2 : FinI 2 := by decide +kernel

end KagomeFront
