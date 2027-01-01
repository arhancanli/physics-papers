/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.FinDefs

/-! # The finite check, lost steps 3 to 5; kernel `decide` -/

namespace KagomeFront

theorem fin3 : FinI 3 := by decide +kernel
theorem fin4 : FinI 4 := by decide +kernel
theorem fin5 : FinI 5 := by decide +kernel

end KagomeFront
