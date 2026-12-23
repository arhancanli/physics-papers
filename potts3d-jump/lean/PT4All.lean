/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PT3Main
import PT4V1
import PT4V2
import PT4V3
import PT4V4

/-!
# The jump for every `q ≥ 7`

For `q = 7` four certificates on the whole cube at `w = 1.1245` exclude the densities from `0.5298` to `0.8763`; `T_7(w) ≤ 0.8763`.
-/

namespace Potts

theorem weak_jump_7 : WeakJumpStatement 7 (149 / 5000) := by
  refine weak_jump_of_windows (m := 6) (w₀ := 2249 / 2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  rintro p θ β hp hθ hβ hw ⟨h1, h2⟩
  have hT : Tq (6 + 1 : ℕ) (2249 / 2000) ≤ 8763 / 10000 := by norm_num [Tq]
  have h3 := h2.trans hT
  rcases le_total (θ β) (14 / 25) with a | a
  · exact win7_1 hp hθ hβ hw ⟨by linarith, a⟩
  rcases le_total (θ β) (119 / 200) with b | b
  · exact win7_2 hp hθ hβ hw ⟨a, b⟩
  rcases le_total (θ β) (67 / 100) with c | c
  · exact win7_3 hp hθ hβ hw ⟨b, c⟩
  · exact win7_4 hp hθ hβ hw ⟨c, h3⟩

/-- **The jump for every `q ≥ 7`**: the density of the favoured colour does not decrease in `β > 0` and has one jump over the interval from `0.4702` to
`0.5298`. -/
theorem potts_jump_7 {q : ℕ} (hq : 7 ≤ q) : JumpStatement q (149 / 5000) := by
  rcases hq.eq_or_lt with rfl | h
  · exact WeakJumpStatement.jump (m := 6) (by norm_num) weak_jump_7
  · exact (potts_jump_8 h).mono (by norm_num)

end Potts

#print axioms Potts.weak_jump_7
#print axioms Potts.potts_jump_7
