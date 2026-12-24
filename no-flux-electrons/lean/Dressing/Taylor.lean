/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Dressing.Size

/-!
# Third order Taylor expansion of `e^{tV} F e^{-tV}` with a remainder that is a sum of local terms

`QE_mvt`: a derivative of size `c` gives a difference of size `t c`.  `QE_taylor`: `e^{tV} F e^{-tV} = F + t[V,F] + (t²/2)[V,[V,F]] + R`, `QE θ R (t³ c)`.
-/

open Matrix Finset Filter Topology MeasureTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section der
variable {n : Type} [Fintype n] [DecidableEq n]
theorem eeD (H : Matrix n n ℂ) (t : ℝ) : HasDerivAt (ee H) (ee H t * H) t := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) H t
  have e : (fun u : ℝ => NormedSpace.exp (u • H)) = ee H := by funext u; unfold ee; rw [rsm]
  rw [e, rsm] at h
  exact h
theorem ee_comm (H : Matrix n n ℂ) (t : ℝ) : ee H t * H = H * ee H t := by
  unfold ee; exact ((((Commute.refl H).smul_right (t : ℂ)).exp_right)).eq.symm
theorem At_deriv (H F : Matrix n n ℂ) (t : ℝ) : HasDerivAt (fun s => At H s F) (At H t (ad H F)) t := by
  have h1 : HasDerivAt (fun s : ℝ => ee H (-s)) (-(ee H (-t) * H)) t := by
    exact ((eeD H (-t)).scomp (h := fun s : ℝ => -s) t (hasDerivAt_neg t)).congr_deriv (by rw [neg_one_smul])
  have h2 := ((eeD H t).mul_const F).mul h1
  refine h2.congr_deriv ?_
  try simp only [Pi.mul_apply]
  unfold At ad; rw [ee_comm H (-t)]; noncomm_ring
theorem At_zero (H F : Matrix n n ℂ) : At H 0 F = F := by unfold At; rw [neg_zero, ee_zero, one_mul, mul_one]
theorem ad_add (V F G : Matrix n n ℂ) : ad V (F + G) = ad V F + ad V G := by unfold ad; noncomm_ring
theorem ad_sub (V F G : Matrix n n ℂ) : ad V (F - G) = ad V F - ad V G := by unfold ad; noncomm_ring
theorem ad_smul (V F : Matrix n n ℂ) (c : ℂ) : ad V (c • F) = c • ad V F := by unfold ad; rw [mul_smul_comm, smul_mul_assoc, smul_sub]
theorem ad_neg (V F : Matrix n n ℂ) : ad V (-F) = -ad V F := by unfold ad; noncomm_ring
theorem ad_sum {ι : Type} (s : Finset ι) (V : Matrix n n ℂ) (F : ι → Matrix n n ℂ) : ad V (∑ i ∈ s, F i) = ∑ i ∈ s, ad V (F i) := by
  unfold ad; rw [mul_sum, sum_mul, sum_sub_distrib]
theorem ad_sumL {ι : Type} (s : Finset ι) (V : ι → Matrix n n ℂ) (F : Matrix n n ℂ) : ad (∑ i ∈ s, V i) F = ∑ i ∈ s, ad (V i) F := by
  unfold ad; rw [mul_sum, sum_mul, sum_sub_distrib]
end der

section taylor
variable {Λ A : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A] [LinearOrder A]

theorem QE_mvt {θ c t : ℝ} (hθ : 0 ≤ θ) (hc : 0 ≤ c) (ht : 0 ≤ t) {f f' : ℝ → Mat (Λ ×ₗ A)} (hd : ∀ s, HasDerivAt f (f' s) s) (hf : Continuous f')
    (h : ∀ s, 0 ≤ s → s ≤ t → QE θ (f' s) c) : QE θ (f t - f 0) (t * c) := by
  rcases ht.eq_or_lt with h' | ht'
  · rw [← h', sub_self]; exact QE_zero (by rw [zero_mul])
  have e : f t - f 0 = ∫ s in (0 : ℝ)..t, f' s := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hf.intervalIntegrable _ _)).symm
  have v : volume.real (Set.Ioc 0 t) = t := by rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht]
  have h1 : (⨍ s in Set.Ioc 0 t, f' s) ∈ {F : Mat (Λ ×ₗ A) | QE θ F c} := by
    refine (QE_convex θ c).set_average_mem (QE_closed hθ c) ?_ ?_ ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => h s hs.1.le hs.2)) ?_
    · rw [Real.volume_Ioc, sub_zero]; exact (ENNReal.ofReal_pos.2 ht').ne'
    · rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    · exact (hf.integrableOn_Icc (a := 0) (b := t)).mono_set Set.Ioc_subset_Icc_self
  rw [setAverage_eq, v] at h1
  have h2 := QE_smul (F := t⁻¹ • ∫ s in Set.Ioc 0 t, f' s) h1 (t : ℂ)
  rw [← rsm, smul_smul, mul_inv_cancel₀ ht'.ne', one_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht'] at h2
  rwa [e, intervalIntegral.integral_of_le ht]

/-- **Taylor, third order.** -/
theorem QE_taylor (V F : Mat (Λ ×ₗ A)) {θ c t : ℝ} (hθ : 0 ≤ θ) (hc : 0 ≤ c) (ht : 0 ≤ t) (h : ∀ s, 0 ≤ s → s ≤ t → QE θ (At V s (ad V (ad V (ad V F)))) c) :
    QE θ (At V t F - F - (t : ℂ) • ad V F - ((t ^ 2 / 2 : ℝ) : ℂ) • ad V (ad V F)) (t ^ 3 * c) := by
  have lin : ∀ (G : Mat (Λ ×ₗ A)) (s : ℝ), HasDerivAt (fun s : ℝ => (s : ℂ) • G) G s := fun G s => by
    exact ((hasDerivAt_id s).ofReal_comp.smul_const G).congr_deriv (by rw [Complex.ofReal_one, one_smul])
  have quad : ∀ (G : Mat (Λ ×ₗ A)) (s : ℝ), HasDerivAt (fun s : ℝ => ((s ^ 2 / 2 : ℝ) : ℂ) • G) ((s : ℂ) • G) s := fun G s => by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) s s := by
      have := ((hasDerivAt_id s).pow 2).div_const 2
      refine (this.congr_deriv ?_)
      simp
    exact h1.ofReal_comp.smul_const G
  have h1 : ∀ s, 0 ≤ s → s ≤ t → QE θ (At V s (ad V (ad V F)) - ad V (ad V F)) (t * c) := fun s s0 s1 => by
    have := QE_mvt hθ hc s0 (fun s => At_deriv V (ad V (ad V F)) s) (At_cont V _) fun r r0 r1 => h r r0 (r1.trans s1)
    rw [At_zero] at this
    exact QE_mono this (le_refl _) (mul_le_mul_of_nonneg_right s1 hc)
  have tc : 0 ≤ t * c := mul_nonneg ht hc
  have h2 : ∀ s, 0 ≤ s → s ≤ t → QE θ (At V s (ad V F) - ad V F - (s : ℂ) • ad V (ad V F)) (t * (t * c)) := fun s s0 s1 => by
    have := QE_mvt (f := fun s => At V s (ad V F) - (s : ℂ) • ad V (ad V F)) hθ tc s0 (fun s => (At_deriv V (ad V F) s).sub (lin _ s)) ((At_cont V _).sub continuous_const)
      fun r r0 r1 => h1 r r0 (r1.trans s1)
    simp only [At_zero, Complex.ofReal_zero, zero_smul, sub_zero] at this
    rw [sub_right_comm] at this
    exact QE_mono this (le_refl _) (mul_le_mul_of_nonneg_right s1 tc)
  have h3 := QE_mvt (f := fun s => At V s F - (s : ℂ) • ad V F - ((s ^ 2 / 2 : ℝ) : ℂ) • ad V (ad V F)) hθ (mul_nonneg ht tc) ht
    (fun s => ((At_deriv V F s).sub (lin _ s)).sub (quad _ s)) (((At_cont V _).sub continuous_const).sub (Complex.continuous_ofReal.smul continuous_const)) h2
  simp only [At_zero, Complex.ofReal_zero, zero_smul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at h3
  have e : At V t F - F - (t : ℂ) • ad V F - ((t ^ 2 / 2 : ℝ) : ℂ) • ad V (ad V F) = At V t F - (t : ℂ) • ad V F - ((t ^ 2 / 2 : ℝ) : ℂ) • ad V (ad V F) - F := by abel
  rw [e]
  exact QE_mono h3 (le_refl _) (le_of_eq (by ring))
end taylor
end EF
