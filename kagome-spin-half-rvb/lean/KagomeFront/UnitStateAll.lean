/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.ReduceAll
import KagomeFront.UnitState

/-! # One unit of the walk, line A, without hypotheses -/

namespace KagomeFront

theorem unit_state_line_A : ∃ J₀ J₁ : ℕ, ∀ (c : Params) (K Kf : ℝ), Room c K Kf → c.η = 616177 → 14 * 616177 ≤ K → 0 ≤ c.K₂ → (J₀ : ℝ) ≤ c.J + c.K₁ + c.K₃ → (J₁ : ℝ) ≤ c.J → c.p₀ ≤ 1 / 10 ^ 24 → c.q ≤ 800 →
    73 * 1048576 ≤ c.n → UnitS c K Kf := unit_state Pic.beginningsK

end KagomeFront

#print axioms KagomeFront.unit_state_line_A
