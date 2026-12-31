/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroConductivity.Scalar

/-!
# Three integrals over the time circle
-/

open MeasureTheory Real

namespace ZeroConductivity

theorem int_exp {c β : ℝ} (hc : 0 < c) : ∫ τ in (0 : ℝ)..β, exp (-c * τ) ≤ 1 / c := by
  have h : ∀ τ ∈ Set.uIcc (0 : ℝ) β, HasDerivAt (fun s => -(exp (-c * s)) / c) (exp (-c * τ)) τ := fun τ _ => by
    have h1 := (((hasDerivAt_id τ).const_mul (-c)).exp.fun_neg).div_const c
    refine h1.congr_deriv ?_
    simp only [id]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h ((by fun_prop : Continuous fun τ => exp (-c * τ)).intervalIntegrable _ _)]
  have := exp_pos (-c * β)
  rw [mul_zero, exp_zero, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) hc.le

theorem int_sq_exp {c β : ℝ} (hc : 0 < c) (hβ : 0 ≤ β) : ∫ τ in (0 : ℝ)..β, τ ^ 2 * exp (-c * τ) ≤ 2 / c ^ 3 := by
  have h : ∀ τ ∈ Set.uIcc (0 : ℝ) β, HasDerivAt (fun s => -(exp (-c * s)) * (s ^ 2 / c + 2 * s / c ^ 2 + 2 / c ^ 3)) (τ ^ 2 * exp (-c * τ)) τ :=
    fun τ _ => by
    have h1 := (((hasDerivAt_id τ).const_mul (-c)).exp.fun_neg)
    have h2 := ((((hasDerivAt_id τ).fun_pow 2).div_const c).fun_add (((hasDerivAt_id τ).const_mul 2).div_const (c ^ 2))).add_const (2 / c ^ 3)
    refine (h1.fun_mul h2).congr_deriv ?_
    simp only [id]; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h ((by fun_prop : Continuous fun τ => τ ^ 2 * exp (-c * τ)).intervalIntegrable _ _)]
  have h1 : 0 ≤ exp (-c * β) * (β ^ 2 / c + 2 * β / c ^ 2 + 2 / c ^ 3) := by positivity
  rw [mul_zero, exp_zero]
  have h2 : (0 : ℝ) ^ 2 / c + 2 * 0 / c ^ 2 + 2 / c ^ 3 = 2 / c ^ 3 := by simp
  rw [h2]; linarith

theorem gw_sq (D β τ : ℝ) : gw D β τ ^ 2 ≤ 2 * (exp (-(2 * D) * τ) + exp (-(2 * D) * (β - τ))) / (1 - exp (-D * β)) ^ 2 := by
  rw [gw, div_pow]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have e : ∀ s : ℝ, exp (-(2 * D) * s) = exp (-D * s) ^ 2 := fun s => by rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [e, e]
  nlinarith [sq_nonneg (exp (-D * τ) - exp (-D * (β - τ)))]

theorem gw_continuous (D β : ℝ) : Continuous fun τ => gw D β τ := by unfold gw; fun_prop

/-- `∫ g² ≤ 2 / (Δ (1 - e^{-Δβ})²)`. -/
theorem int_gw {D β : ℝ} (hD : 0 < D) (hβ : 0 < β) : ∫ τ in (0 : ℝ)..β, gw D β τ ^ 2 ≤ 2 / (D * (1 - exp (-D * β)) ^ 2) := by
  have hN : 0 < (1 - exp (-D * β)) ^ 2 := by
    have : exp (-D * β) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    exact pow_pos (by linarith) 2
  have c1 : Continuous fun τ => exp (-(2 * D) * τ) := by fun_prop
  have c2 : Continuous fun τ => exp (-(2 * D) * (β - τ)) := by fun_prop
  calc _ ≤ ∫ τ in (0 : ℝ)..β, 2 * (exp (-(2 * D) * τ) + exp (-(2 * D) * (β - τ))) / (1 - exp (-D * β)) ^ 2 :=
        intervalIntegral.integral_mono_on hβ.le (((gw_continuous D β).pow 2).intervalIntegrable _ _)
          ((((c1.add c2).const_mul 2).div_const _).intervalIntegrable _ _) fun τ _ => gw_sq D β τ
    _ = 2 * ((∫ τ in (0 : ℝ)..β, exp (-(2 * D) * τ)) + ∫ τ in (0 : ℝ)..β, exp (-(2 * D) * (β - τ))) / (1 - exp (-D * β)) ^ 2 := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
    _ ≤ 2 * (1 / (2 * D) + 1 / (2 * D)) / (1 - exp (-D * β)) ^ 2 := by
        have h1 := int_exp (c := 2 * D) (β := β) (by positivity)
        have h2 : ∫ τ in (0 : ℝ)..β, exp (-(2 * D) * (β - τ)) = ∫ τ in (0 : ℝ)..β, exp (-(2 * D) * τ) := by
          rw [intervalIntegral.integral_comp_sub_left (fun s => exp (-(2 * D) * s)) β]; simp
        rw [h2]
        exact div_le_div_of_nonneg_right (by linarith) hN.le
    _ = _ := by field_simp; ring

/-- `∫ min(τ, β-τ)² g² ≤ 1 / (Δ³ (1 - e^{-Δβ})²)`. -/
theorem int_min_gw {D β : ℝ} (hD : 0 < D) (hβ : 0 < β) :
    ∫ τ in (0 : ℝ)..β, min τ (β - τ) ^ 2 * gw D β τ ^ 2 ≤ 1 / (D ^ 3 * (1 - exp (-D * β)) ^ 2) := by
  have hN : 0 < (1 - exp (-D * β)) ^ 2 := by
    have : exp (-D * β) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    exact pow_pos (by linarith) 2
  have c1 : Continuous fun τ => τ ^ 2 * exp (-(2 * D) * τ) := by fun_prop
  have c2 : Continuous fun τ => (β - τ) ^ 2 * exp (-(2 * D) * (β - τ)) := by fun_prop
  have c0 : Continuous fun τ => min τ (β - τ) ^ 2 * gw D β τ ^ 2 :=
    ((continuous_id.min (continuous_const.sub continuous_id)).pow 2).mul ((gw_continuous D β).pow 2)
  calc _ ≤ ∫ τ in (0 : ℝ)..β, 2 * (τ ^ 2 * exp (-(2 * D) * τ) + (β - τ) ^ 2 * exp (-(2 * D) * (β - τ))) / (1 - exp (-D * β)) ^ 2 := by
        refine intervalIntegral.integral_mono_on hβ.le (c0.intervalIntegrable _ _)
          ((((c1.add c2).const_mul 2).div_const _).intervalIntegrable _ _) fun τ hτ => ?_
        have h0 : 0 ≤ min τ (β - τ) := le_min hτ.1 (by linarith [hτ.2])
        have m1 : min τ (β - τ) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ h0 (min_le_left _ _) 2
        have m2 : min τ (β - τ) ^ 2 ≤ (β - τ) ^ 2 := pow_le_pow_left₀ h0 (min_le_right _ _) 2
        calc _ ≤ min τ (β - τ) ^ 2 * (2 * (exp (-(2 * D) * τ) + exp (-(2 * D) * (β - τ))) / (1 - exp (-D * β)) ^ 2) :=
              mul_le_mul_of_nonneg_left (gw_sq D β τ) (sq_nonneg _)
          _ = 2 * (min τ (β - τ) ^ 2 * exp (-(2 * D) * τ) + min τ (β - τ) ^ 2 * exp (-(2 * D) * (β - τ))) / (1 - exp (-D * β)) ^ 2 := by ring
          _ ≤ _ := by
              refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hN.le
              exact add_le_add (mul_le_mul_of_nonneg_right m1 (exp_pos _).le) (mul_le_mul_of_nonneg_right m2 (exp_pos _).le)
    _ = 2 * ((∫ τ in (0 : ℝ)..β, τ ^ 2 * exp (-(2 * D) * τ)) + ∫ τ in (0 : ℝ)..β, (β - τ) ^ 2 * exp (-(2 * D) * (β - τ)))
          / (1 - exp (-D * β)) ^ 2 := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
    _ ≤ 2 * (2 / (2 * D) ^ 3 + 2 / (2 * D) ^ 3) / (1 - exp (-D * β)) ^ 2 := by
        have h1 := int_sq_exp (c := 2 * D) (β := β) (by positivity) hβ.le
        have h2 : ∫ τ in (0 : ℝ)..β, (β - τ) ^ 2 * exp (-(2 * D) * (β - τ)) = ∫ τ in (0 : ℝ)..β, τ ^ 2 * exp (-(2 * D) * τ) := by
          rw [intervalIntegral.integral_comp_sub_left (fun s => s ^ 2 * exp (-(2 * D) * s)) β]; simp
        rw [h2]
        exact div_le_div_of_nonneg_right (by linarith) hN.le
    _ = _ := by field_simp; norm_num

end ZeroConductivity
