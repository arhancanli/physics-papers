/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.CloseLost

/-! # Two parts of `SeesArm` from what other files give

* **`touch_num`**: the numbers `f₁` of a unit that touches `K'`, its overshoot included, from `UnitAway` (`front_wide`) and the ears lemma for the model (`E`).
* **`outC_of_free`**: `OutC` from escape paths: a path on the lattice of steps from each recorded point out of the region that meets no point of an edge of `K'` or of the closed arm. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Finset

theorem touch_num {m : Model} {f₁ : ℝ} (E : ∀ A C j z w, LooksWideW A C j z w → m.Num z w f₁) {Ω₀ : Set (ℤ × ℤ)} {K₀ : Set Win.Step} {B : Board} {z : Cell} (F : FitsIn Ω₀ K₀ B z) (hF : B.Fine) (co : z.Coarse) (hK : WholeK K₀) (inK : ∀ q ∈ K₀, q ∈ z.M)
    {n : ℕ} (n6 : n ≤ 6) (o2 : 3 < n → B.o + 1 < B.n) (W : UnitAway Ω₀ K₀ B n) : ∀ i (h : i < (List.replicate n f₁).length), m.Num (z.cuts (B.steps i)) (B.stepAt i) (List.replicate n f₁)[i] := fun i h => by
  rw [List.getElem_replicate]
  obtain ⟨A, C, j, q⟩ := front_wide F hF co hK inK n6 o2 W i (by simpa using h)
  exact E _ _ _ _ _ q

/-- a path out of the region that meets no point of an edge of `K'` or of the arm `P` -/
def Free7 (x : ℕ → ℤ) (n : ℝ) (P : ℕ → ℤ × ℤ) (e : ℕ) (y : ℤ × ℤ) : Prop := ∃ (k : ℕ) (r : ℕ → ℤ × ℤ), r 0 = y ∧ (∀ i, i < k → Nb (r i) (r (i + 1))) ∧ (∃ j, 3 * n < av j (r k)) ∧
  ∀ i, i ≤ k → ∀ (a b : ℤ × ℤ) (ρ : ℤ), cutBy x P e a b → 0 ≤ ρ → ρ ≤ 3 → r i ≠ third a b ρ

theorem outC_of_free {x : ℕ → ℤ} {n : ℝ} {P : ℕ → ℤ × ℤ} {e : ℕ} {L : Set (ℤ × ℤ)} (h : ∀ y ∈ L, Free7 x n P e y) : OutC x n P e L := fun M q H y hy => by
  obtain ⟨k, r, h0, rs, far, no⟩ := h y hy
  have on : ∀ i', i' < M → ∃ (a b : ℤ × ℤ) (ρ : ℤ), cutBy x P e a b ∧ 0 ≤ ρ ∧ ρ ≤ 3 ∧ q i' = third a b ρ := fun i' hi => by
    rcases (H.edge i' hi).2 with ⟨a, b, ρ, c, r0, r2, e1, e2⟩ | ⟨a, b, ρ, c, r0, r2, e1, e2⟩
    · exact ⟨a, b, ρ, c, r0, by omega, e1⟩
    · exact ⟨a, b, ρ + 1, c, by omega, by omega, e2⟩
  have M0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with g | g
    · have := H.round
      rw [g] at this; simp [wind] at this
    · exact g
  have E : Esc ∅ (3 * n) M q y := ⟨k, r, h0, rs, far, fun i hi => ⟨fun h => h, fun i' hi' g => by
    rcases Nat.lt_or_ge i' M with l | l
    · obtain ⟨a, b, ρ, c, r0, r3, e'⟩ := on i' l
      exact no i hi a b ρ c r0 r3 (g.symm.trans e')
    · obtain rfl : i' = M := by omega
      obtain ⟨a, b, ρ, c, r0, r3, e'⟩ := on 0 M0
      exact no i hi a b ρ c r0 r3 (g.symm.trans (H.closed.trans e'))⟩⟩
  exact E.outside ⟨fun i hi => (H.edge i hi).1, H.closed, H.size⟩

end KagomeFront

#print axioms KagomeFront.touch_num
#print axioms KagomeFront.outC_of_free
