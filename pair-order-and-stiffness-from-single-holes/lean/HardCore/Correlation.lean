/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import HardCore.Exchange

/-!
# The correlation of the particle numbers is at most `|⟨a*_x a_y⟩|²`

With `A = P*_x M_x`: `n_{1x} - n_{2x} = i (A - A*)` and `i (a*_{1x} a_{2x} - a*_{2x} a_{1x}) = A + A*`. The matrix elements of the product of two operators
of the first kind are bounded by those of the second kind, which are nonnegative; `ψ ⊗ ψ` has nonnegative amplitudes.

The lower bound `⟨n_x n_y⟩ ≥ ⟨n_x⟩ ⟨n_y⟩ - |⟨a*_x a_y⟩|²` for hard cores is due to K. Misaki; for soft cores the same argument works.
-/

namespace BoseHubbard
open Finset Sum
open scoped ComplexConjugate InnerProductSpace

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- `P*_x M_x + M*_x P_x`. -/
noncomputable def Sx (x : Λ) : Module.End ℂ (Two Λ) := dF (inl x) * cF (inr x) + dF (inr x) * cF (inl x)
/-- `i P*_x M_x - i M*_x P_x`. -/
noncomputable def Nx (x : Λ) : Module.End ℂ (Two Λ) := Complex.I • (dF (inl x) * cF (inr x)) + (-Complex.I) • (dF (inr x) * cF (inl x))

theorem maj_NS (x : Λ) : Maj (Nx x) (Sx x) := by
  have h1 := ((maj_d (inl x)).mul (maj_c (inr x))).smul (z := Complex.I) (r := 1) (by simp)
  have h2 := ((maj_d (inr x)).mul (maj_c (inl x))).smul (z := -Complex.I) (r := 1) (by simp)
  have h := h1.add h2
  simp only [Complex.ofReal_one, one_smul] at h
  exact h

theorem maj_NN (x y : Λ) : Maj (Nx x * Nx y) (Sx x * Sx y) := (maj_NS x).mul (maj_NS y)
theorem maj_mNN (x y : Λ) : Maj (-(Nx x * Nx y)) (Sx x * Sx y) := by
  have := (maj_NN x y).smul (z := -1) (r := 1) (by simp)
  simpa only [Complex.ofReal_one, one_smul, neg_smul] using this

/-- The comparison, for a state whose amplitudes are nonnegative up to a common phase. -/
theorem abs_NN_le {G : Two Λ} {r : ℂ} (hr : ‖r‖ = 1) (h : ab G = r • G) (x y : Λ) :
    |(⟪G, Nx x (Nx y G)⟫_ℂ).re| ≤ (⟪G, Sx x (Sx y G)⟫_ℂ).re := by
  have h1 := inner_le_of_dom (dom_ab G) (maj_NN x y _ _ (dom_ab G))
  have h2 := inner_le_of_dom (dom_ab G) (maj_mNN x y _ _ (dom_ab G))
  have h3 : ⟪ab G, (Sx x * Sx y) (ab G)⟫_ℂ = ⟪G, Sx x (Sx y G)⟫_ℂ := by
    rw [h, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', hr]
    simp
  rw [h3] at h1 h2
  rw [LinearMap.neg_apply, inner_neg_right, Complex.neg_re] at h2
  exact abs_le.mpr ⟨by simpa using neg_le.mp h2, h1⟩

theorem rot_N (x : Λ) (F : Two Λ) : Nx x (rot F) = rot (dF (inl x) (cF (inl x) F) - dF (inr x) (cF (inr x) F)) := by
  rw [Nx, ← dr_term, map_sub, rot_d, rot_d, rot_c, rot_c]; rfl

theorem rot_S (x : Λ) (F : Two Λ) :
    Sx x (rot F) = Complex.I • rot (dF (inl x) (cF (inr x) F) - dF (inr x) (cF (inl x) F)) := by
  have h : (rd (inl x) * rc (inr x) - rd (inr x) * rc (inl x) : Module.End ℂ (Two Λ)) = (-Complex.I) • Sx x := by
    simp only [rd, rc, Sum.elim_inl, Sum.elim_inr, rt, mul_exp, nInI, Complex.I_mul_I, Function.comp, Sx]; module
  have h2 : rot (dF (inl x) (cF (inr x) F) - dF (inr x) (cF (inl x) F)) = (-Complex.I) • Sx x (rot F) := by
    rw [map_sub, rot_d, rot_d, rot_c, rot_c, ← LinearMap.smul_apply, ← h]; rfl
  rw [h2, smul_smul, InI, one_smul]

/-- `⟨(n_{1x} - n_{2x}) (n_{1y} - n_{2y})⟩ = 2 ⟨n_x n_y⟩ - 2 ⟨n_x⟩ ⟨n_y⟩`. -/
theorem mean_NN {ψ : Fock Λ} (h1 : ⟪ψ, ψ⟫_ℂ = 1) (x y : Λ) :
    ⟪rot (tens ψ ψ), Nx x (Nx y (rot (tens ψ ψ)))⟫_ℂ
      = 2 * ⟪ψ, dF x (cF x (dF y (cF y ψ)))⟫_ℂ - 2 * (⟪ψ, dF x (cF x ψ)⟫_ℂ * ⟪ψ, dF y (cF y ψ)⟫_ℂ) := by
  have e : ∀ f g h : Fock Λ, tens f (g - h) = tens f g - tens f h ∧ tens (g - h) f = tens g f - tens h f := fun f g h => by
    simp only [tens, map_sub, LinearMap.sub_apply, and_self]
  rw [rot_N, rot_N, rot_inner]
  simp only [← tens_d1, ← tens_d2, ← tens_c1, ← tens_c2, map_sub, inner_sub_right, tens_inner, h1]
  ring

/-- `⟨I_x I_y⟩ = 2 ⟨a*_x a_y⟩ ⟨a*_y a_x⟩` for `x ≠ y`. -/
theorem mean_SS {N : ℕ} {ψ : Fock Λ} (hψ : ψ ∈ particles Λ N) (x y : Λ) (hxy : x ≠ y) :
    ⟪rot (tens ψ ψ), Sx x (Sx y (rot (tens ψ ψ)))⟫_ℂ = 2 * (⟪ψ, dF x (cF y ψ)⟫_ℂ * ⟪ψ, dF y (cF x ψ)⟫_ℂ) := by
  rw [particles_eq] at hψ
  have s1 : ⟪ψ, dF x (dF y ψ)⟫_ℂ = 0 := by
    refine inner_sec_zero (j := N) (k := (N + 1) + 1) (by omega) hψ ?_
    exact ((sh_d x).congr (ch_single _ x)).mem (((sh_d y).congr (ch_single _ y)).mem hψ)
  have s2 : ⟪ψ, cF x (cF y ψ)⟫_ℂ = 0 := by
    refine inner_sec_zero (j := N) (k := (N + -1) + -1) (by omega) hψ ?_
    exact ((sh_c x).congr (congrArg Neg.neg (ch_single _ x))).mem (((sh_c y).congr (congrArg Neg.neg (ch_single _ y))).mem hψ)
  have s3 : ∀ f : Fock Λ, cF x (dF y f) = dF y (cF x f) := fun f => by
    have := congrArg (fun A : Module.End ℂ (Fock Λ) => A f) (fock_ccr.cd x y)
    simpa [hxy] using this
  rw [rot_S, map_smul, rot_S, inner_smul_right, inner_smul_right, rot_inner]
  simp only [← tens_d1, ← tens_d2, ← tens_c1, ← tens_c2, map_sub, inner_sub_right, tens_inner, s1, s2, s3]
  linear_combination (-(2 * (⟪ψ, dF x (cF y ψ)⟫_ℂ * ⟪ψ, dF y (cF x ψ)⟫_ℂ))) * Complex.I_mul_I

variable (M : BH Λ)

/-- **The correlation of the particle numbers at two sites is at most `|⟨a*_x a_y⟩|²`.** -/
theorem BH.law1 [Nonempty Λ] (hu : ∃ x, 0 < M.u x) {N : ℕ} {ψ : Fock Λ} (hψ : ψ ∈ particles Λ N)
    (h1 : ⟪ψ, ψ⟫_ℂ = 1) (hE : M.H ψ = (M.E N : ℂ) • ψ) (x y : Λ) (hxy : x ≠ y) :
    |(⟪ψ, dF x (cF x (dF y (cF y ψ)))⟫_ℂ).re - (⟪ψ, dF x (cF x ψ)⟫_ℂ).re * (⟪ψ, dF y (cF y ψ)⟫_ℂ).re| ≤ ‖⟪ψ, dF x (cF y ψ)⟫_ℂ‖ ^ 2 := by
  obtain ⟨r, hr, h⟩ := M.fold_nonneg hu hψ hE
  have h2 := abs_NN_le hr h x y
  rw [mean_NN h1, mean_SS hψ x y hxy] at h2
  have h3 : ∀ z : Λ, ⟪ψ, dF z (cF z ψ)⟫_ℂ = ((⟪ψ, dF z (cF z ψ)⟫_ℂ).re : ℂ) := fun z => by
    have : ⟪ψ, dF z (cF z ψ)⟫_ℂ = ⟪cF z ψ, cF z ψ⟫_ℂ := (adj_c z _ _).symm
    rw [this, inner_self_eq_norm_sq_to_K]; norm_cast
  have h4 : ⟪ψ, dF y (cF x ψ)⟫_ℂ = conj ⟪ψ, dF x (cF y ψ)⟫_ℂ := by
    rw [← adj_c, ← adj_c, inner_conj_symm]
  rw [h4, Complex.mul_conj, h3 x, h3 y, Complex.normSq_eq_norm_sq] at h2
  have h5 : (2 * (((‖⟪ψ, dF x (cF y ψ)⟫_ℂ‖ ^ 2 : ℝ)) : ℂ)).re = 2 * ‖⟪ψ, dF x (cF y ψ)⟫_ℂ‖ ^ 2 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h6 : (2 * ⟪ψ, dF x (cF x (dF y (cF y ψ)))⟫_ℂ - 2 * (((⟪ψ, dF x (cF x ψ)⟫_ℂ).re : ℂ) * ((⟪ψ, dF y (cF y ψ)⟫_ℂ).re : ℂ))).re
      = 2 * ((⟪ψ, dF x (cF x (dF y (cF y ψ)))⟫_ℂ).re - (⟪ψ, dF x (cF x ψ)⟫_ℂ).re * (⟪ψ, dF y (cF y ψ)⟫_ℂ).re) := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]; ring
  rw [h5, h6, abs_mul, abs_two] at h2
  linarith

end BoseHubbard
