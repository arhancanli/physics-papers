/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.Halving

/-!
# The norm of `e^{-A*} e^{A}` for a pair annihilator `A = σ b`: one pair of modes

This is one half of the analytic core of the reflection step WITH sources in the integrated form (Lemma 4.4 of the paper, `‖e^{-A*} e^{A}‖ ≤ e^{σ²/2}`).
`b`: a partial isometry with `b² = 0`; for `b = β β'` (two different modes) this holds (not proved here).  Then `e^{A} = 1 + σ b`, `e^{-A*} = 1 - σ b*`.
`one_pair`: `‖(1 - σ b*)(1 + σ b) ψ‖² ≤ e^{σ²} ‖ψ‖²` for every vector, `σ` real.  The general antisymmetric matrix: `pair_norm` in `Electrons/Norm.lean`.
-/

open Matrix Finset
open scoped ComplexConjugate

noncomputable section

namespace EF

/-- `2 + z² ≤ e^z + e^{-z}`: the larger singular value `x` of `[[1, σ], [-σ, 1 - σ²]]` satisfies `x² + x⁻² = 2 + σ⁴`, so `x² ≤ e^{σ²}`. -/
theorem scalar_bound {z : ℝ} (hz : 0 ≤ z) : 2 + z ^ 2 ≤ Real.exp z + Real.exp (-z) := by
  have h1 : Real.cosh z = 2 * Real.sinh (z / 2) ^ 2 + 1 := by
    have h := Real.cosh_two_mul (z / 2)
    rw [show 2 * (z / 2) = z by ring] at h
    rw [h, Real.cosh_sq]; ring
  have h2 : z / 2 ≤ Real.sinh (z / 2) := Real.self_le_sinh_iff.2 (by linarith)
  have h3 : (z / 2) ^ 2 ≤ Real.sinh (z / 2) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
  have h4 : Real.exp z + Real.exp (-z) = 2 * Real.cosh z := by rw [Real.cosh_eq]; ring
  rw [h4, h1]; nlinarith

section pair
variable {m : Type} [Fintype m] [DecidableEq m]

theorem ev_sq (ψ : m → ℂ) (C : Matrix m m ℂ) : ev ψ (Cᴴ * C) = ev (C *ᵥ ψ) 1 := by
  unfold ev; rw [one_mulVec, ← mulVec_mulVec, star_mulVec, dotProduct_mulVec]
theorem ev_sq_nonneg (ψ : m → ℂ) (C : Matrix m m ℂ) : 0 ≤ (ev ψ (Cᴴ * C)).re := by
  rw [ev_sq]; exact ev_one_nonneg _

/-- **One pair of modes.** -/
theorem one_pair {b : Matrix m m ℂ} (h0 : b * b = 0) (h1 : b * bᴴ * b = b) (σ : ℝ) (ψ : m → ℂ) :
    (ev (((1 - (σ : ℂ) • bᴴ) * (1 + (σ : ℂ) • b)) *ᵥ ψ) 1).re ≤ Real.exp (σ ^ 2) * (ev ψ 1).re := by
  have h0' : bᴴ * bᴴ = 0 := by rw [← conjTranspose_mul, h0, conjTranspose_zero]
  have h1' : bᴴ * (b * bᴴ) = bᴴ := by
    have := congrArg conjTranspose h1
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at this
  have h1a : b * (bᴴ * b) = b := by rw [← mul_assoc, h1]
  have a0 : ∀ X, b * (b * X) = 0 := fun X => by rw [← mul_assoc, h0, zero_mul]
  have a0' : ∀ X, bᴴ * (bᴴ * X) = 0 := fun X => by rw [← mul_assoc, h0', zero_mul]
  have a1 : ∀ X, b * (bᴴ * (b * X)) = b * X := fun X => by rw [← mul_assoc, ← mul_assoc, h1]
  have a1' : ∀ X, bᴴ * (b * (bᴴ * X)) = bᴴ * X := fun X => by rw [← mul_assoc b, ← mul_assoc, h1']
  -- the square of the operator
  have sq : ((1 - (σ : ℂ) • bᴴ) * (1 + (σ : ℂ) • b))ᴴ * ((1 - (σ : ℂ) • bᴴ) * (1 + (σ : ℂ) • b))
      = 1 + ((σ ^ 2 : ℝ) : ℂ) • (b * bᴴ) + ((σ ^ 4 - σ ^ 2 : ℝ) : ℂ) • (bᴴ * b) + ((σ ^ 3 : ℝ) : ℂ) • (b + bᴴ) := by
    have e1 : ((1 - (σ : ℂ) • bᴴ) * (1 + (σ : ℂ) • b))ᴴ = (1 + (σ : ℂ) • bᴴ) * (1 - (σ : ℂ) • b) := by
      simp only [conjTranspose_mul, conjTranspose_add, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, conjTranspose_conjTranspose,
        RCLike.star_def, Complex.conj_ofReal]
    rw [e1]
    simp only [mul_add, mul_sub, add_mul, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc, a0, a0', a1, a1', h0, h0', h1a, h1',
      mul_zero, smul_zero, smul_smul, smul_add, smul_sub, sub_zero, add_zero, zero_add]
    push_cast
    module
  have hN : ev (((1 - (σ : ℂ) • bᴴ) * (1 + (σ : ℂ) • b)) *ᵥ ψ) 1
      = ev ψ (((1 - (σ : ℂ) • bᴴ) * (1 + (σ : ℂ) • b))ᴴ * ((1 - (σ : ℂ) • bᴴ) * (1 + (σ : ℂ) • b))) := (ev_sq ψ _).symm
  rw [hN, sq]
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp
  set z := σ ^ 2 with hz
  have z0 : 0 < z := by positivity
  set E := Real.exp z with hE
  have hE0 : 0 < E := Real.exp_pos z
  have ha : 0 < E - 1 - z := by have := Real.add_one_lt_exp z0.ne'; linarith
  have hb := scalar_bound z0.le
  rw [Real.exp_neg, ← hE] at hb
  have hd : z ^ 3 ≤ (E - 1 - z) * (E - 1 + z - z ^ 2) := by
    have h2 := mul_le_mul_of_nonneg_left hb hE0.le
    rw [mul_add E E, mul_inv_cancel₀ hE0.ne'] at h2
    nlinarith
  have hd' : 0 ≤ (E - 1 + z - z ^ 2) - z ^ 3 / (E - 1 - z) := by
    rw [sub_nonneg, div_le_iff₀ ha]; linarith
  -- three non-negative terms
  have t1 := ev_sq_nonneg ψ (1 - b * bᴴ - bᴴ * b)
  have t2 := ev_sq_nonneg ψ (((E - 1 - z : ℝ) : ℂ) • (b * bᴴ) - ((σ ^ 3 : ℝ) : ℂ) • b)
  have t3 := ev_sq_nonneg ψ b
  have s1 : (1 - b * bᴴ - bᴴ * b)ᴴ * (1 - b * bᴴ - bᴴ * b) = 1 - b * bᴴ - bᴴ * b := by
    simp only [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, conjTranspose_conjTranspose]
    simp only [mul_sub, sub_mul, one_mul, mul_one, mul_assoc, a0, a0', a1, a1', h0, h0', h1a, h1', mul_zero, sub_zero]
    abel
  have s2 : (((E - 1 - z : ℝ) : ℂ) • (b * bᴴ) - ((σ ^ 3 : ℝ) : ℂ) • b)ᴴ * (((E - 1 - z : ℝ) : ℂ) • (b * bᴴ) - ((σ ^ 3 : ℝ) : ℂ) • b)
      = (((E - 1 - z) ^ 2 : ℝ) : ℂ) • (b * bᴴ) - (((E - 1 - z) * σ ^ 3 : ℝ) : ℂ) • (b + bᴴ) + (((σ ^ 3) ^ 2 : ℝ) : ℂ) • (bᴴ * b) := by
    simp only [conjTranspose_mul, conjTranspose_sub, conjTranspose_smul, conjTranspose_conjTranspose, RCLike.star_def, Complex.conj_ofReal]
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, a0, a0', a1, a1', h0, h0', h1a, h1', mul_zero, smul_zero, sub_zero, smul_smul]
    push_cast
    module
  rw [s1] at t1; rw [s2] at t2
  simp only [ev_add, ev_sub, ev_smul, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul] at t1 t2 t3 ⊢
  set A := (ev ψ (b * bᴴ)).re
  set D := (ev ψ (bᴴ * b)).re
  set X := (ev ψ b).re + (ev ψ bᴴ).re
  set I := (ev ψ 1).re
  have hE1 : 0 < E - 1 := by linarith
  have u1 := mul_nonneg hE1.le t1
  have u2 := mul_nonneg (inv_nonneg.2 ha.le) t2
  have u3 := mul_nonneg hd' t3
  have k1 : (E - 1 - z)⁻¹ * ((E - 1 - z) ^ 2 * A - (E - 1 - z) * σ ^ 3 * X + (σ ^ 3) ^ 2 * D)
      = (E - 1 - z) * A - σ ^ 3 * X + z ^ 3 / (E - 1 - z) * D := by
    have h6 : (σ ^ 3) ^ 2 = z ^ 3 := by rw [hz]; ring
    rw [h6]; field_simp
  rw [k1] at u2
  have h4 : σ ^ 4 = z ^ 2 := by rw [hz]; ring
  rw [h4]
  linarith
end pair
end EF
