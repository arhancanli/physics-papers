/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Overshoot

/-! # Lemma 7.2 for a plan that joins the old one, without the assumption that the whole new plan is simple

Consequences of the history: assigned and counted directions agree, and whenever `N` leaves `Γ`, it leaves to the left. -/

namespace KagomeFront.JoiningPlan

variable {g : ℤ} {n₁ n₂ y o C : ℕ} (f : JoiningPlan g n₁ n₂ y o C)

/-- **Every departure is to the left.**  If a node of `N` lies on `Γ` and the next nodes differ, the assigned direction of `N` is larger than the direction of `Γ`,
by at most `2` seen from the step with which `Γ` arrives. -/
theorem departs_to_the_left {i j : ℕ} (h1 : y ≤ j) (h2 : j < n₂) (hi : i + 1 < n₁) (hm : f.w.p j = f.v.p (i + 1))
    (hne : f.w.p (j + 1) ≠ f.v.p (i + 1 + 1)) : f.v.D (i + 1) < f.w.D j - f.δ ∧ f.w.D j - f.δ ≤ f.v.D i + 2 := by
  have hC := f.C_lt
  obtain ⟨I, J, a1, a2, a3, a4, a5, a6, a7, _⟩ := f.history h1 h2
  have hJ : J = j := by
    rcases Nat.eq_or_lt_of_le a3 with h | h
    · exact h
    · exact absurd hm (a5 j h le_rfl (i + 1) (by omega))
  subst hJ
  have hI := f.v.index_eq (by omega) (by omega) (a4.symm.trans hm)
  obtain rfl : I = i := by omega
  refine ⟨?_, a7⟩
  rcases lt_or_eq_of_le a6 with h | h
  · exact h
  · exact absurd (f.next_of_same hi h2 hm (by have := f.δ_turns; omega)) hne

/-- **Counted and assigned directions agree:** if the directions of `N` are counted along the chain from `p (y-1)` on, then `δ = 0`. -/
theorem counted_is_assigned {Y : ℕ} (hY : Y + 1 = y) (h : -2 ≤ f.w.D y - f.v.D Y ∧ f.w.D y - f.v.D Y ≤ 2) : f.δ = 0 := by
  subst hY
  have hC := f.C_lt
  have hyo := f.y_le
  have hoC := f.o_le
  obtain ⟨I, J, a1, a2, a3, a4, a5, a6, a7, _⟩ := f.history le_rfl f.y_lt
  obtain rfl : J = Y + 1 := by omega
  have hI := f.v.index_eq (by omega) (by omega) (a4.symm.trans f.start)
  obtain rfl : I = Y := by omega
  have t := f.v.turn I (by omega)
  have := f.δ_turns
  omega

end KagomeFront.JoiningPlan
