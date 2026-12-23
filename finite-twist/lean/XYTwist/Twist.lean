/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYTwist.Plane

/-!
# The cost of a fixed twist in three dimensions, from ONE elementary lattice sum

`LatticeSum K L₀`: for even `L ≥ L₀` and `0 < |φ| ≤ π`:  `∑_q 1/l_q ≤ 0.27 L³ + K / l₁`,  `l_q = ∑_μ (2 - 2 cos (A_μ + 2π q_μ/L))`, `l₁ = 2 - 2 cos (φ/L)`.
(The left side divided by `L³`, without the lowest modes, tends to `0.2527`.)  This is a statement about real numbers only.
`twist_of_sum`: it implies `E(φ) ≥ E(0) + φ² L / 500 - K` for `L ≥ max L₀ 100`.
-/

open Matrix Finset

namespace XYT

/-- The twist `φ`, spread evenly over the bonds in the direction 0. -/
noncomputable def twist (d L : ℕ) [NeZero d] (φ : ℝ) : Bond d L → ℝ := fun b => if b.2 = 0 then φ / L else 0

/-- A fixed twist costs an energy of order `φ² L`, `d = 3`: `E(φ) ≥ E(0) + c φ² L - C` for even `L ≥ L₀` and `|φ| ≤ π`. -/
def TwistCost (c C : ℝ) (L₀ : ℕ) : Prop :=
  ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L → ∀ φ : ℝ, |φ| ≤ Real.pi → ∀ E₀ E : ℝ,
    IsLowest (H (d := 3) (L := L) 0) E₀ → IsLowest (H (twist 3 L φ)) E → E₀ + c * φ ^ 2 * L - C ≤ E

/-- The eigenvalues of the covariant Laplacian of the twist. -/
noncomputable def lq (L : ℕ) (φ : ℝ) (q : Site 3 L) : ℝ := ∑ μ : Fin 3, (2 - 2 * Real.cos ((if μ = 0 then φ / L else 0) + 2 * Real.pi * (q μ).val / L))

def LatticeSum (K : ℝ) (L₀ : ℕ) : Prop :=
  ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L → ∀ φ : ℝ, φ ≠ 0 → |φ| ≤ Real.pi →
    ∑ q : Site 3 L, 1 / lq L φ q ≤ 27 / 100 * (L : ℝ) ^ 3 + K / (2 - 2 * Real.cos (φ / L))

theorem cos_low {L k : ℕ} (hk : k < L) {φ : ℝ} (hφ : |φ| ≤ Real.pi) : Real.cos (φ / L + 2 * Real.pi * k / L) ≤ Real.cos (φ / L) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast (Nat.zero_le k).trans_lt hk
  have hp := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_le.1 hφ
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hk2 : (k : ℝ) + 1 ≤ L := by exact_mod_cast hk
  have e : φ / L + 2 * Real.pi * k / L = (φ + 2 * Real.pi * k) / L := by ring
  have hx : |φ / L| ≤ Real.pi / L := by rw [abs_div, abs_of_pos hL]; exact div_le_div_of_nonneg_right hφ hL.le
  have g1 : Real.pi / L ≤ (φ + 2 * Real.pi * k) / L := div_le_div_of_nonneg_right (by nlinarith) hL.le
  have g2 : (φ + 2 * Real.pi * k) / L ≤ 2 * Real.pi - Real.pi / L := by
    rw [div_le_iff₀ hL, sub_mul, div_mul_cancel₀ _ hL.ne']; nlinarith
  rw [e, ← Real.cos_abs (φ / L)]
  by_cases h : (φ + 2 * Real.pi * k) / L ≤ Real.pi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) h (hx.trans g1)
  · rw [← Real.cos_two_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (by linarith)

theorem twist_of_sum {K : ℝ} {L₀ : ℕ} (hK : 0 ≤ K) (h : LatticeSum K L₀) : TwistCost (1 / 500) K (max L₀ 100) := by
  intro L _ hL hL₀ φ hφ E₀ E h₀ hE
  have hL1 : (100 : ℝ) ≤ L := by exact_mod_cast (le_max_right _ _).trans hL₀
  have hLp : (0 : ℝ) < L := by linarith
  by_cases h0 : φ = 0
  · have := diamagnetic hL h₀ _ hE
    subst h0; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul]; linarith
  have hS := h L hL ((le_max_left _ _).trans hL₀) φ h0 hφ
  set l₁ : ℝ := 2 - 2 * Real.cos (φ / L) with hl₁
  -- size of `l₁`
  have hx0 : φ / L ≠ 0 := div_ne_zero h0 hLp.ne'
  have hx : |φ / L| ≤ 1 / 25 := by
    rw [abs_div, abs_of_pos hLp, div_le_iff₀ hLp]
    have := Real.pi_le_four; linarith
  have hx2 : (φ / L) ^ 2 ≤ 1 / 625 := by rw [← sq_abs]; nlinarith [abs_nonneg (φ / L)]
  have hxp : 0 < (φ / L) ^ 2 := by positivity
  have hb := abs_le.1 (Real.cos_bound (x := φ / L) (by linarith))
  have hx4 : |φ / L| ^ 4 = (φ / L) ^ 2 * (φ / L) ^ 2 := by rw [← sq_abs (φ / L)]; ring
  rw [hx4] at hb
  have hl_lo : 99 / 100 * (φ / L) ^ 2 ≤ l₁ := by rw [hl₁]; nlinarith [hb.2]
  have hl_hi : l₁ ≤ 1 / 500 := by rw [hl₁]; nlinarith [hb.1]
  have hl : 0 < l₁ := lt_of_lt_of_le (by positivity) hl_lo
  have hj : ∀ q : Site 3 L, l₁ ≤ lq L φ q := by
    intro q
    unfold lq
    rw [Fin.sum_univ_three, if_pos rfl]
    have h1 := cos_low (ZMod.val_lt (q 0)) hφ
    have h2 := Real.cos_le_one ((if (1 : Fin 3) = 0 then φ / L else 0) + 2 * Real.pi * (q 1).val / L)
    have h3 := Real.cos_le_one ((if (2 : Fin 3) = 0 then φ / L else 0) + 2 * Real.pi * (q 2).val / L)
    rw [hl₁]; linarith
  have key := (plane (d := 3) (L := L) fun μ => if μ = 0 then φ / L else 0).final_bound hL h₀ hE rfl hl hj
    (X := l₁ / 20) (β := 1 / 11) (by positivity) (by norm_num) (by linarith) (by norm_num)
  change _ + _ - _ * (∑ q : Site 3 L, 1 / lq L φ q - _ + _) ≤ E at key
  have hV : ((Fintype.card (Site 3 L) : ℕ) : ℝ) = (L : ℝ) ^ 3 := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; ring
  rw [hV] at key
  set Sig : ℝ := ∑ q : Site 3 L, 1 / lq L φ q with hSig
  have hV0 : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
  have hKl : 0 ≤ K / l₁ := div_nonneg hK hl.le
  -- the noise
  have n1 : l₁ / 20 / (4 * (1 / 11) * (1 - 1 / 11 * (l₁ / 20))) ≤ l₁ * (139 / 1000) := by
    rw [div_le_iff₀ (by nlinarith)]; nlinarith
  have n0 : 0 ≤ l₁ / 20 / (4 * (1 / 11) * (1 - 1 / 11 * (l₁ / 20))) := div_nonneg (by linarith) (by nlinarith)
  have n2 : Sig - 2 * (1 / 11) * (L : ℝ) ^ 3 + 2 * ((3 : ℕ) : ℝ) * (1 / 11) ^ 2 * (L : ℝ) ^ 3 ≤ 1378 / 10000 * (L : ℝ) ^ 3 + K / l₁ := by
    push_cast; linarith
  have hM : 0 ≤ 1378 / 10000 * (L : ℝ) ^ 3 + K / l₁ := by positivity
  have n3 := mul_le_mul_of_nonneg_left n2 n0
  have n4 := mul_le_mul_of_nonneg_right n1 hM
  have n5 : l₁ * (139 / 1000) * (1378 / 10000 * (L : ℝ) ^ 3 + K / l₁) = 139 / 1000 * (1378 / 10000) * (l₁ * (L : ℝ) ^ 3) + 139 / 1000 * K := by
    field_simp
  have n6 : 99 / 100 * (φ ^ 2 * L) ≤ l₁ * (L : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_right hl_lo hV0.le
    have e : 99 / 100 * (φ / L) ^ 2 * (L : ℝ) ^ 3 = 99 / 100 * (φ ^ 2 * L) := by field_simp
    linarith
  have n7 : l₁ / 20 * (L : ℝ) ^ 3 * (1 - l₁ / 20 / (2 * l₁) - 2 * (1 / 11) * ((3 : ℕ) : ℝ)) = 189 / 8800 * (l₁ * (L : ℝ) ^ 3) := by
    push_cast; field_simp; norm_num
  rw [n7] at key
  have n8 : 0 ≤ φ ^ 2 * L := by positivity
  linarith
end XYT
