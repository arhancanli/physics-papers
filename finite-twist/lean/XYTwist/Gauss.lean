/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Gaussian weights with unit variance: products of square roots, and the first moments

`kk a ξ = ∏_ν √(density of N(a_ν, 1) at ξ_ν)`.  `kk_mul`: `kk a ξ * kk a' ξ = exp(-|a - a'|²/8) * gg ((a + a')/2) ξ`, `gg m` = density with mean `m`.
`HI f I`: the complex function `f` is integrable and has the integral `I`.
-/

open MeasureTheory ProbabilityTheory Finset

namespace XYT
section one

theorem pdf_int {m : ℝ} {f : ℝ → ℝ} (h : Integrable f (gaussianReal m 1)) :
    Integrable (fun x => gaussianPDFReal m 1 x * f x) ∧ ∫ x, gaussianPDFReal m 1 x * f x = ∫ x, f x ∂gaussianReal m 1 := by
  constructor
  · rw [gaussianReal_of_var_ne_zero _ one_ne_zero] at h
    have h2 := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF m 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)).1 h
    simpa only [toReal_gaussianPDF, smul_eq_mul] using h2
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]; simp only [smul_eq_mul]

theorem m0 (m : ℝ) : Integrable (fun x => gaussianPDFReal m 1 x * 1) ∧ ∫ x, gaussianPDFReal m 1 x * 1 = 1 := by
  obtain ⟨h1, h2⟩ := pdf_int (m := m) (f := fun _ => 1) (integrable_const _)
  exact ⟨h1, by rw [h2]; simp⟩
theorem m1 (m : ℝ) : Integrable (fun x => gaussianPDFReal m 1 x * x) ∧ ∫ x, gaussianPDFReal m 1 x * x = m := by
  obtain ⟨h1, h2⟩ := pdf_int (m := m) (f := fun x => x) ((memLp_id_gaussianReal (μ := m) (v := 1) 1).integrable le_rfl)
  exact ⟨h1, by rw [h2]; exact integral_id_gaussianReal⟩
theorem m2 (m : ℝ) : Integrable (fun x => gaussianPDFReal m 1 x * (x * x)) ∧ ∫ x, gaussianPDFReal m 1 x * (x * x) = m * m + 1 := by
  have hs : Integrable (fun x : ℝ => x ^ 2) (gaussianReal m 1) := (memLp_id_gaussianReal (μ := m) (v := 1) 2).integrable_sq
  obtain ⟨h1, h2⟩ := pdf_int (m := m) (f := fun x => x * x) (by simpa only [pow_two] using hs)
  refine ⟨h1, ?_⟩
  have hv := variance_eq_sub (memLp_id_gaussianReal (μ := m) (v := 1) 2)
  rw [variance_id_gaussianReal] at hv
  have e1 : ∫ x, id x ∂gaussianReal m 1 = m := integral_id_gaussianReal
  have e2 : ∫ x, (id ^ 2 : ℝ → ℝ) x ∂gaussianReal m 1 = ∫ x, x * x ∂gaussianReal m 1 := by
    congr 1; funext x; simp [pow_two]
  rw [e1, e2] at hv
  rw [h2]; push_cast at hv; linarith

theorem sqrt_mul_pdf (a a' x : ℝ) : √(gaussianPDFReal a 1 x) * √(gaussianPDFReal a' 1 x)
    = Real.exp (-(a - a') ^ 2 / 8) * gaussianPDFReal ((a + a') / 2) 1 x := by
  have p : ∀ m, 0 < gaussianPDFReal m 1 x := fun m => gaussianPDFReal_pos m 1 x one_ne_zero
  rw [← Real.sqrt_mul (p a).le, Real.sqrt_eq_iff_mul_self_eq (mul_pos (p a) (p a')).le (mul_pos (Real.exp_pos _) (p _)).le]
  simp only [gaussianPDFReal_def]
  have e : ∀ c u v w z : ℝ, Real.exp u * (c * Real.exp v) * (Real.exp u * (c * Real.exp v)) = c * c * Real.exp (u + v + (u + v)) := by
    intro c u v _ _; rw [Real.exp_add, Real.exp_add]; ring
  rw [e _ _ _ 0 0, show ∀ c u v : ℝ, c * Real.exp u * (c * Real.exp v) = c * c * Real.exp (u + v) from fun c u v => by rw [Real.exp_add]; ring]
  congr 2; push_cast; ring
end one

section many
variable {J : Type} [Fintype J] [DecidableEq J]

/-- The density with mean `m`. -/
noncomputable def gg (m ξ : J → ℝ) : ℝ := ∏ ν, gaussianPDFReal (m ν) 1 (ξ ν)
/-- The square root of the density with mean `a`. -/
noncomputable def kk (a ξ : J → ℝ) : ℝ := ∏ ν, √(gaussianPDFReal (a ν) 1 (ξ ν))

omit [DecidableEq J] in
theorem kk_mul (a a' ξ : J → ℝ) : kk a ξ * kk a' ξ = Real.exp (-(∑ ν, (a ν - a' ν) ^ 2) / 8) * gg (fun ν => (a ν + a' ν) / 2) ξ := by
  unfold kk gg
  rw [← prod_mul_distrib, neg_div, sum_div, ← sum_neg_distrib, Real.exp_sum, ← prod_mul_distrib]
  exact prod_congr rfl fun ν _ => by rw [sqrt_mul_pdf, neg_div]

/-- Products of functions of one coordinate. -/
theorem prod_int (m : J → ℝ) (f : J → ℝ → ℝ) (I : J → ℝ) (h : ∀ ν, Integrable (fun x => gaussianPDFReal (m ν) 1 x * f ν x)
    ∧ ∫ x, gaussianPDFReal (m ν) 1 x * f ν x = I ν) :
    Integrable (fun ξ : J → ℝ => gg m ξ * ∏ ν, f ν (ξ ν)) ∧ ∫ ξ : J → ℝ, gg m ξ * ∏ ν, f ν (ξ ν) = ∏ ν, I ν := by
  have e : (fun ξ : J → ℝ => gg m ξ * ∏ ν, f ν (ξ ν)) = fun ξ => ∏ ν, gaussianPDFReal (m ν) 1 (ξ ν) * f ν (ξ ν) := by
    funext ξ; rw [gg, prod_mul_distrib]
  rw [e]
  refine ⟨Integrable.fintype_prod (f := fun ν x => gaussianPDFReal (m ν) 1 x * f ν x) fun ν => (h ν).1, ?_⟩
  rw [integral_fintype_prod_volume_eq_prod (fun ν x => gaussianPDFReal (m ν) 1 x * f ν x)]
  exact prod_congr rfl fun ν _ => (h ν).2

theorem g0 (m : J → ℝ) : Integrable (fun ξ : J → ℝ => gg m ξ) ∧ ∫ ξ : J → ℝ, gg m ξ = 1 := by
  have h := prod_int m (fun _ _ => 1) (fun _ => 1) fun ν => m0 (m ν)
  simpa using h
theorem g1 (m : J → ℝ) (ν : J) : Integrable (fun ξ : J → ℝ => gg m ξ * ξ ν) ∧ ∫ ξ : J → ℝ, gg m ξ * ξ ν = m ν := by
  have h := prod_int m (fun κ x => if κ = ν then x else 1) (fun κ => if κ = ν then m κ else 1) fun κ => by
    by_cases e : κ = ν
    · simp only [if_pos e]; exact m1 (m κ)
    · simp only [if_neg e]; exact m0 (m κ)
  simpa only [prod_ite_eq', mem_univ, if_true] using h
theorem g2 (m : J → ℝ) (ν μ : J) : Integrable (fun ξ : J → ℝ => gg m ξ * (ξ ν * ξ μ))
    ∧ ∫ ξ : J → ℝ, gg m ξ * (ξ ν * ξ μ) = m ν * m μ + if ν = μ then 1 else 0 := by
  by_cases hn : ν = μ
  · subst hn
    have h := prod_int m (fun κ x => if κ = ν then x * x else 1) (fun κ => if κ = ν then m κ * m κ + 1 else 1) fun κ => by
      by_cases e : κ = ν
      · simp only [if_pos e]; exact m2 (m κ)
      · simp only [if_neg e]; exact m0 (m κ)
    simpa only [prod_ite_eq', mem_univ, if_true] using h
  · have h := prod_int m (fun κ x => (if κ = ν then x else 1) * (if κ = μ then x else 1)) (fun κ => (if κ = ν then m κ else 1) * (if κ = μ then m κ else 1)) fun κ => by
      by_cases e : κ = ν
      · have e' : κ ≠ μ := fun h => hn (e.symm.trans h)
        simp only [if_pos e, if_neg e', mul_one]; exact m1 (m κ)
      · by_cases e' : κ = μ
        · simp only [if_neg e, if_pos e', one_mul]; exact m1 (m κ)
        · simpa only [if_neg e, if_neg e', mul_one] using m0 (m κ)
    simpa only [prod_mul_distrib, prod_ite_eq', mem_univ, if_true, if_neg hn, add_zero] using h

/-- Integrable with integral `I`. -/
def HI (f : (J → ℝ) → ℂ) (I : ℂ) : Prop := Integrable f ∧ ∫ ξ, f ξ = I

omit [DecidableEq J] in
theorem HI.sum {ι : Type} (s : Finset ι) {f : ι → (J → ℝ) → ℂ} {I : ι → ℂ} (h : ∀ i ∈ s, HI (f i) (I i)) : HI (fun ξ => ∑ i ∈ s, f i ξ) (∑ i ∈ s, I i) :=
  ⟨integrable_finset_sum _ fun i hi => (h i hi).1, by rw [integral_finset_sum _ fun i hi => (h i hi).1]; exact sum_congr rfl fun i hi => (h i hi).2⟩
omit [DecidableEq J] in
theorem HI.mul {f : (J → ℝ) → ℂ} {I : ℂ} (h : HI f I) (c : ℂ) : HI (fun ξ => c * f ξ) (c * I) :=
  ⟨h.1.const_mul c, by rw [integral_const_mul, h.2]⟩
omit [DecidableEq J] in
theorem HI.re {f : (J → ℝ) → ℂ} {I : ℂ} (h : HI f I) : Integrable (fun ξ => (f ξ).re) ∧ ∫ ξ, (f ξ).re = I.re :=
  ⟨h.1.re, by rw [← h.2]; exact integral_re h.1⟩
omit [DecidableEq J] in
theorem HI.congr {f g : (J → ℝ) → ℂ} {I I' : ℂ} (h : HI f I) (e : ∀ ξ, g ξ = f ξ) (e' : I' = I) : HI g I' := by
  rw [show g = f from funext e, e']; exact h
omit [DecidableEq J] in
theorem HI.ofReal {f : (J → ℝ) → ℝ} {I : ℝ} (h : Integrable f ∧ ∫ ξ, f ξ = I) : HI (fun ξ => (f ξ : ℂ)) (I : ℂ) :=
  ⟨h.1.ofReal, by have h3 := integral_ofReal (μ := volume) (𝕜 := ℂ) (f := f); rw [h.2] at h3; exact h3⟩

/-- The overlap. -/
noncomputable def ov (a a' : J → ℝ) : ℝ := Real.exp (-(∑ ν, (a ν - a' ν) ^ 2) / 8)

theorem h0 (a a' : J → ℝ) : HI (fun ξ => ((kk a ξ * kk a' ξ : ℝ) : ℂ)) (ov a a' : ℝ) := by
  refine HI.ofReal ?_
  obtain ⟨h1, h2⟩ := g0 fun ν => (a ν + a' ν) / 2
  simp only [kk_mul]
  exact ⟨h1.const_mul _, by rw [integral_const_mul, h2, mul_one]; rfl⟩
theorem h1 (a a' : J → ℝ) (ν : J) : HI (fun ξ => ((ξ ν * (kk a ξ * kk a' ξ) : ℝ) : ℂ)) ((ov a a' * ((a ν + a' ν) / 2) : ℝ)) := by
  refine HI.ofReal ?_
  obtain ⟨h1, h2⟩ := g1 (fun ν => (a ν + a' ν) / 2) ν
  have e : (fun ξ : J → ℝ => ξ ν * (kk a ξ * kk a' ξ)) = fun ξ => ov a a' * (gg (fun ν => (a ν + a' ν) / 2) ξ * ξ ν) := by
    funext ξ; rw [kk_mul, ov]; ring
  rw [e]; exact ⟨h1.const_mul _, by rw [integral_const_mul, h2]⟩
theorem h2 (a : J → ℝ) (ν μ : J) : HI (fun ξ => ((ξ ν * ξ μ * (kk a ξ * kk a ξ) : ℝ) : ℂ)) ((a ν * a μ + if ν = μ then 1 else 0 : ℝ)) := by
  refine HI.ofReal ?_
  obtain ⟨h1, h2⟩ := g2 a ν μ
  have e : (fun ξ : J → ℝ => ξ ν * ξ μ * (kk a ξ * kk a ξ)) = fun ξ => gg a ξ * (ξ ν * ξ μ) := by
    funext ξ
    rw [kk_mul]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, neg_zero, zero_div, Real.exp_zero, one_mul, add_self_div_two]
    ring
  rw [e]; exact ⟨h1, h2⟩
end many
end XYT
