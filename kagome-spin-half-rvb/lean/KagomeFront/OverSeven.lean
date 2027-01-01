/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.OverSum

/-! # The overshoot upwards, `D o = 7`, that ends on `K'`

The corner `p (o + 1)` is the lower neighbour of a node of `K'`, and the next node of the plan lies on `K'`.  **`over_seven`**: the overshoot does not cross the half-row on the left of `y`; the only points that could be there are the centre of a triangle and points of the plan. -/

set_option maxHeartbeats 3200000

namespace KagomeFront

open Finset Win

variable {x : ℕ → ℤ} {w : ℤ} {B : Board} {y : ℤ × ℤ}

theorem over_seven (ly : LeftY x y ∨ -3 < y.2) {X : ℤ × ℤ} {e : ℤ} (ye : y = third X (X + u e) 1 ∨ y = third X (X + u e) 2) {b : ℕ} (mn : B.o + 1 < B.n) (off : OffP B.Γ y) (v1 : (B.Γ.p (B.o + 1)).1 = x b) (v2 : (B.Γ.p (B.o + 1)).2 = -(b : ℤ) - 1) (sb1 : x (b + 1) = x b + 1)
    (s1 : (B.Γ.p (B.o + 1 + 1)).1 = (B.Γ.p (B.o + 1)).1 + 1) (s2 : (B.Γ.p (B.o + 1 + 1)).2 = (B.Γ.p (B.o + 1)).2) (dm : (B.Γ.p (B.o + 1)).2 ≤ -5) : eg y (B.Γ.p (B.o + 1)) (kn x b) = 0 := by
  have k2 : (kn x b).2 = -(b : ℤ) := rfl
  have k1 : (kn x b).1 = x b := rfl
  by_contra c
  obtain ⟨r, r0, r2, h⟩ := eg_ne c
  obtain ⟨E1, E2⟩ : y.2 = -3 * (b : ℤ) - 3 + r ∧ 3 * x b < y.1 := by
    rcases cl_ne h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> unfold third at h1 h2 h3 <;> dsimp only at h1 h2 h3 <;> interval_cases r <;> constructor <;> omega
  have ly : LeftY x y := ly.resolve_right (by omega)
  obtain ⟨z0, z1, z2, z3⟩ := kf4 x b
  interval_cases r
  · have q := ly.2 (3 * b + 3) (by push_cast; omega)
    rw [z3] at q
    have o1 := off (B.o + 1) mn 1 (by norm_num) (by norm_num)
    have o2 := off (B.o + 1) mn 2 (by norm_num) (by norm_num)
    rcases (show y.1 = 3 * x b + 1 ∨ y.1 = 3 * x b + 2 by omega) with q | q
    · exact o1 (Prod.ext (by unfold third; dsimp only; omega) (by unfold third; dsimp only; omega))
    · exact o2 (Prod.ext (by unfold third; dsimp only; omega) (by unfold third; dsimp only; omega))
  · have q := ly.2 (3 * b + 2) (by push_cast; omega)
    rw [z2] at q
    have y0 : y.1 = 3 * x b + 1 := by omega
    rcases u6 e with h | h | h | h | h | h <;> rw [h] at ye <;> rcases ye with ye | ye <;> have y1 := congrArg Prod.fst ye <;> have y2 := congrArg Prod.snd ye <;> simp only [third, Prod.fst_add, Prod.snd_add] at y1 y2 <;> omega
  · have q := ly.2 (3 * b + 1) (by push_cast; omega)
    rw [z1] at q; omega

end KagomeFront

#print axioms KagomeFront.over_seven
