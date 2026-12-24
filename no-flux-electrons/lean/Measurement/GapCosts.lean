/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYLocal.Three

/-!
# Sanity lemmas and the plain form of the theorem

* `weight_iff`: the condition `W ≤ Δ_A` in words: `Σ W_x |f_x|² ≤ Σ_b |f_x - e^{iA_b} f_{x+e}|²` for all `f`.
* `phiA_sq`: `phiA²` is the mean of `1/Δ_A` and `1/(4d - Δ_A)`.
* `local_bound_plain`: the bound for `d = 3` without the abbreviations `Lap`, `phiA`, `jd`, `kap`.
* `gap_costs`: a gap `l` of the covariant Laplacian costs an energy proportional to the volume.
-/

open Matrix Finset
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace XYT
variable {d L : ℕ} [NeZero L]

theorem weight_iff (A : Bond d L → ℝ) (W : Site d L → ℝ) : (Lap A - diagonal fun x => (W x : ℂ)).PosSemidef ↔
    ∀ f : Site d L → ℂ, ∑ x, W x * ‖f x‖ ^ 2 ≤ ∑ b : Bond d L, ‖f b.1 - Complex.exp (Complex.I * A b) * f (tip b)‖ ^ 2 := by
  have h : ∀ f : Site d L → ℂ, (br (Lap A - diagonal fun x => (W x : ℂ)) f f).re
      = ∑ b : Bond d L, ‖f b.1 - Complex.exp (Complex.I * A b) * f (tip b)‖ ^ 2 - ∑ x, W x * ‖f x‖ ^ 2 := fun f => by
    rw [br_subM, Complex.sub_re, Lap_quad, br_diag]; simp only [Complex.normSq_eq_norm_sq]
  constructor
  · intro hp f
    have := br_nonneg hp f
    rw [h] at this; linarith
  · intro hf
    refine psd_of_br ?_ fun f => ?_
    · refine (Lap_psd A).1.sub ?_
      unfold IsHermitian; rw [diagonal_conjTranspose]; congr 1; funext x; simp
    · rw [h]; linarith [hf f]

theorem phiA_sq (hL : Even L) (A : Bond d L → ℝ) (hA : (Lap A).PosDef) :
    phiA A * phiA A = (1 / 2 : ℂ) • ((Lap A)⁻¹ + (((4 * d : ℝ) : ℂ) • (1 : Matrix (Site d L) (Site d L) ℂ) - Lap A)⁻¹) :=
  phiM_sq hA (flip_pos hL A hA)

/-- **The local bound, plain form.**  `H A = -Σ_b (e^{iA_b} S⁺_x S⁻_{x+e} + h.c.)`, `E₀`, `E` the lowest eigenvalues for the gauge fields `0` and `A`. -/
theorem local_bound_plain {L : ℕ} [NeZero L] (hL : Even L) (h10 : 10000000000 ≤ L) (A : Bond 3 L → ℝ) {E₀ E : ℝ}
    (h₀ : IsLowest (H (0 : Bond 3 L → ℝ)) E₀) (hE : IsLowest (H A) E) (W : Site 3 L → ℝ) (hW : ∀ x, 0 ≤ W x)
    (h : ∀ f : Site 3 L → ℂ, ∑ x, W x * ‖f x‖ ^ 2 ≤ ∑ b : Bond 3 L, ‖f b.1 - Complex.exp (Complex.I * A b) * f (tip b)‖ ^ 2) :
    1 / 3000 * ∑ x, W x - 4 ≤ E - E₀ :=
  local_bound_three hL h10 h₀ A hE hW ((weight_iff A W).2 h)

/-- The weight may be a constant: the lowest eigenvalue `l` of the covariant Laplacian. -/
theorem gap_costs {L : ℕ} [NeZero L] (hL : Even L) (h10 : 10000000000 ≤ L) (A : Bond 3 L → ℝ) {E₀ E : ℝ}
    (h₀ : IsLowest (H (0 : Bond 3 L → ℝ)) E₀) (hE : IsLowest (H A) E) {l : ℝ} (hl : 0 ≤ l)
    (h : ∀ f : Site 3 L → ℂ, l * ∑ x, ‖f x‖ ^ 2 ≤ ∑ b : Bond 3 L, ‖f b.1 - Complex.exp (Complex.I * A b) * f (tip b)‖ ^ 2) :
    l * (L : ℝ) ^ 3 / 3000 - 4 ≤ E - E₀ := by
  have h1 := local_bound_plain hL h10 A h₀ hE (fun _ => l) (fun _ => hl) fun f => by rw [← mul_sum]; exact h f
  have h2 : ∑ _x : Site 3 L, l = l * (L : ℝ) ^ 3 := by simp [Site, ZMod.card, mul_comm]
  rw [h2] at h1; linarith
end XYT
