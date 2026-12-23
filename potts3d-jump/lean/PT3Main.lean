/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PT3QA

/-!
# The jump for every `q ≥ 8`

For `q = 8, ..., 17` one certificate on six corners of the cube at one temperature is enough (`PT3QA`); for `q ≥ 18` the closed formula (`PT2Main`).
-/

open Finset

namespace Potts

theorem JumpStatement.mono {q : ℕ} {δ δ' : ℝ} (h : JumpStatement q δ) (hδ : δ' ≤ δ) : JumpStatement q δ' := by
  obtain ⟨p, θ, hp, hθ, hm, β', h0, h1, h2⟩ := h
  exact ⟨p, θ, hp, hθ, hm, β', h0, fun β a b => (h1 β a b).trans (by linarith), fun β a => le_trans (by linarith) (h2 β a)⟩

/-- **The jump for every `q ≥ 8`**: the density of the favoured colour does not decrease in `β > 0` and has one jump over the interval from `0.4356` to
`0.5644`. -/
theorem potts_jump_8 {q : ℕ} (hq : 8 ≤ q) : JumpStatement q (161 / 2500) := by
  rcases Nat.lt_or_ge q 18 with h | h
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 ∨ q = 17 := by omega
    · exact (WeakJumpStatement.jump (m := 7) (by norm_num) weak_jump_8).mono (by norm_num)
    · exact (WeakJumpStatement.jump (m := 8) (by norm_num) weak_jump_9).mono (by norm_num)
    · exact (WeakJumpStatement.jump (m := 9) (by norm_num) weak_jump_10).mono (by norm_num)
    · exact (WeakJumpStatement.jump (m := 10) (by norm_num) weak_jump_11).mono (by norm_num)
    · exact (WeakJumpStatement.jump (m := 11) (by norm_num) weak_jump_12).mono (by norm_num)
    · exact (WeakJumpStatement.jump (m := 12) (by norm_num) weak_jump_13).mono (by norm_num)
    · exact (WeakJumpStatement.jump (m := 13) (by norm_num) weak_jump_14).mono (by norm_num)
    · exact (WeakJumpStatement.jump (m := 14) (by norm_num) weak_jump_15).mono (by norm_num)
    · exact (WeakJumpStatement.jump (m := 15) (by norm_num) weak_jump_16).mono (by norm_num)
    · exact (WeakJumpStatement.jump (m := 16) (by norm_num) weak_jump_17).mono (by norm_num)
  · exact (potts_jump_18 h).mono (by norm_num)

end Potts

#print axioms Potts.press_le_cube
#print axioms Potts.six
#print axioms Potts.weak_jump_8
#print axioms Potts.potts_jump_8
