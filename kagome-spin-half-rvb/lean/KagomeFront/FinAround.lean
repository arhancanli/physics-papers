/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.FinLow
import KagomeFront.FinHigh

/-! # The finite check, all lost steps -/

namespace KagomeFront

open Win Pic

/-- **the third corner is dead, or the step is cut** -/
theorem fin_around {i : ℕ} (i6 : i < 6) : FinI i := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fin0, fin1, fin2, fin3, fin4, fin5]

/-- control: a chain of one edge without a corner, class `N = 1`, step 0: the corner `(-2, 1)` beside the triangle `((-3, 2), true)` of the patch is alive, and nothing is cut there -/
theorem fin_control : ((-3, 2), true) ∈ P0 ∧ ((-3, 2), 1) ∈ sides ((-3, 2), false) ∧ ((-3, 2), 1) ∈ sides ((-3, 2), true) ∧ (-2, 1) ∈ clT (co ((-3, 2), false)) ∧ Pic.dead 1 0 (-2, 1) = false := by decide +kernel

end KagomeFront
#print axioms KagomeFront.fin_around
