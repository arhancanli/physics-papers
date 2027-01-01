import KagomeGap.FrameB0

/-! `frame_one`: the coordinates of a step `u₁` -/

namespace KagomeGap.Kagome
open Finset

theorem frame_one {l c i a j b : ℕ} (hl : 1 ≤ l) (hc : i + 2 ≤ c) (hc' : c + l + 2 ≤ i + a) {E : Site} (bE : ∀ β, InB i a j b E β) (oE : OnLine l c j E) (dE : E.d = 1) : Fr l c i a j b E := by
  have hl' := hl
  have low := @low_one l c i a j b hl hc hc' E bE oE dE
  have t1 := bE true
  have t2 := bE false
  obtain ⟨ρ, W, h1, h2, h3, hW, hk, h⟩ := on_split hl oE
  clear bE oE
  obtain ⟨x, y, d⟩ := E
  dsimp only at dE; subst dE
  obtain ⟨-, h4, h5⟩ := h.resolve_right (fun q => absurd (show (1 : Fin 3) = 2 from q.1) (by decide))
  dsimp only at h1 h5
  simp only [InB, c1t, c1f, r1t, r1f] at t1 t2
  obtain ⟨c₀, n₀, t, e1, e2, e3, t0⟩ : ∃ c₀ n₀ t : ℤ, 2 * x + y = 3 * c₀ + t ∧ y - x = 3 * n₀ + t ∧ ρ = 3 * (c₀ - c) + t ∧ (t = 0 ∨ t = 1 ∨ t = 2) :=
    ⟨c + ρ / 3, j + 3 * W + ρ / 3, ρ % 3, by omega, by omega, by omega, by omega⟩
  have W0 : 0 ≤ W := by rcases t0 with rfl | rfl | rfl <;> omega
  have e4 : n₀ = j + 3 * W + (c₀ - c) := by omega
  have b1 : (c : ℤ) ≤ c₀ ∧ c₀ < c + l := by rcases t0 with rfl | rfl | rfl <;> omega
  have b2 : (j : ℤ) ≤ n₀ := by omega
  clear h1 hk h3 h4 hl
  rcases t0 with rfl | rfl | rfl
  · obtain rfl : x = c₀ - n₀ := by omega
    obtain rfl : y = c₀ + 2 * n₀ := by omega
    exact one0 hl' hc hc' hW e4 b1 b2 (by omega) fun c' q z z' S bS oS lt β => low (by geo) (by geo) q bS oS lt β
  · obtain rfl : x = c₀ - n₀ := by omega
    obtain rfl : y = c₀ + 2 * n₀ + 1 := by omega
    exact one1 hl' hc hc' hW e4 b1 b2 (by omega) fun c' q z z' S bS oS lt β => low (by geo) (by geo) q bS oS lt β
  · obtain rfl : x = c₀ - n₀ := by omega
    obtain rfl : y = c₀ + 2 * n₀ + 2 := by omega
    exact one2 hl' hc hc' hW e4 b1 b2 (by omega)
end KagomeGap.Kagome
