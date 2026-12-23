/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYTwist.Final
import XYTwist.Proj

/-!
# The master inequality for a correlated measurement of one spin component

`Meas m N`: real numbers `B ν x` (what is measured), complex `r j ν` (how the mode `j` is estimated), `∑_ν r_{jν} B_{νx} = conj (u_j x)`, noise `∑_ν |r_{jν}|² = nu j`,
`∑_ν B_{νx}² = D₀`, and `∑_ν B_{νx} B_{νy} = 0` for nearest neighbours.  With `o = exp (-D₀/8)`:
`corr_master`: `E(0) + ∑_j l_j [τ_j (o n_j + (1-o) s_j) - τ_j² s_j/2 - τ_j² nu_j] ≤ o ⟨H_A⟩ + (1-o)²/2 · (number of bonds)`.
-/

open Matrix Finset MeasureTheory
open scoped ComplexConjugate

namespace XYT

section hi
variable {N : Type} [Fintype N]
theorem HI.add {f g : (N → ℝ) → ℂ} {I I' : ℂ} (h : HI f I) (h' : HI g I') : HI (fun ξ => f ξ + g ξ) (I + I') :=
  ⟨h.1.add h'.1, by rw [integral_add h.1 h'.1, h.2, h'.2]⟩
theorem HI.sub {f g : (N → ℝ) → ℂ} {I I' : ℂ} (h : HI f I) (h' : HI g I') : HI (fun ξ => f ξ - g ξ) (I - I') :=
  ⟨h.1.sub h'.1, by rw [integral_sub h.1 h'.1, h.2, h'.2]⟩
theorem HI.nonneg {f : (N → ℝ) → ℂ} {I : ℂ} (h : HI f I) (h' : ∀ ξ, 0 ≤ (f ξ).re) : 0 ≤ I.re := by
  rw [← h.re.2]; exact integral_nonneg h'
end hi

section general
variable {Λ N : Type} [Fintype Λ] [DecidableEq Λ] [Fintype N] [DecidableEq N] (α : Bool) (B : N → Λ → ℝ) (ψ : Cfg Λ → ℂ)

theorem vl_sq (c : Bool) : (vl c - vl (!c)) ^ 2 = 1 := by cases c <;> norm_num [vl]
theorem vl_add (c : Bool) : vl c + vl (!c) = 0 := by cases c <;> norm_num [vl]
omit [Fintype N] [DecidableEq N] in
theorem am_fl (σ : Cfg Λ) (y : Λ) (ν : N) : am B σ ν - am B (fl y σ) ν = B ν y * (vl (σ y) - vl (!σ y)) := by
  unfold am; rw [← sum_sub_distrib, sum_eq_single y]
  · rw [fl, Function.update_self]; ring
  · intro x _ h; rw [fl, Function.update_of_ne h, sub_self]
  · simp
omit [DecidableEq N] in
theorem ov_fl {D₀ : ℝ} (hD : ∀ x, ∑ ν, B ν x ^ 2 = D₀) (σ : Cfg Λ) (y : Λ) : ov (am B σ) (am B (fl y σ)) = Real.exp (-D₀ / 8) := by
  unfold ov; congr 3
  rw [← hD y]; exact sum_congr rfl fun ν _ => by rw [am_fl, mul_pow, vl_sq, mul_one]
omit [DecidableEq N] in
theorem ov_fl2 {D₀ : ℝ} (hD : ∀ x, ∑ ν, B ν x ^ 2 = D₀) {x y : Λ} (h : x ≠ y) (h0 : ∑ ν, B ν x * B ν y = 0) (σ : Cfg Λ) :
    ov (am B σ) (am B (fl x (fl y σ))) = Real.exp (-D₀ / 8) ^ 2 := by
  unfold ov; rw [pow_two, ← Real.exp_add]; congr 1
  have e : ∀ ν, (am B σ ν - am B (fl x (fl y σ)) ν) ^ 2
      = B ν x ^ 2 + B ν y ^ 2 + 2 * ((vl (σ x) - vl (!σ x)) * (vl (σ y) - vl (!σ y))) * (B ν x * B ν y) := fun ν => by
    have a1 := am_fl B σ y ν
    have a2 := am_fl B (fl y σ) x ν
    rw [show fl y σ x = σ x from Function.update_of_ne h _ _] at a2
    rw [show am B σ ν - am B (fl x (fl y σ)) ν = B ν y * (vl (σ y) - vl (!σ y)) + B ν x * (vl (σ x) - vl (!σ x)) by linarith]
    linear_combination (B ν y ^ 2) * vl_sq (σ y) + (B ν x ^ 2) * vl_sq (σ x)
  simp only [e, sum_add_distrib, ← mul_sum, h0, hD]; ring
omit [DecidableEq N] in
theorem ov_self (a : N → ℝ) : ov a a = 1 := by simp [ov]
omit [Fintype N] [DecidableEq N] in
theorem am_mid (σ : Cfg Λ) (y : Λ) (ν : N) : (am B σ ν + am B (fl y σ) ν) / 2 = ∑ x, if x = y then 0 else B ν x * vl (σ x) := by
  unfold am; rw [← sum_add_distrib, sum_div]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x = y
  · subst h; rw [if_pos rfl, fl, Function.update_self, ← mul_add, vl_add]; simp
  · rw [if_neg h, fl, Function.update_of_ne h]; ring

theorem hRid (σ : Cfg Λ) : (1 : Op Λ) * Pj α σ = Pj α (id σ) * 1 := by simp
theorem dg_vl (x : Λ) : Dg α (fun σ => (vl (σ x) : ℂ)) = sp α x := (sp_eq α x).symm
theorem dg_vl2 (x y : Λ) : Dg α (fun σ => (vl (σ x) : ℂ) * vl (σ y)) = sp α x * sp α y := by rw [sp_eq α y, sp_Dg]

theorem E_PP (x y : Λ) : HI (fun ξ => ev (Kr α B ξ *ᵥ ψ) (sp α x * sp α y)) (ev ψ (sp α x * sp α y)) := by
  have h := e0 α B ψ (hRid α) (fun _ => rfl) fun σ => (vl (σ x) : ℂ) * vl (σ y)
  simpa only [id, ov_self, Complex.ofReal_one, one_mul, dg_vl2, mul_one] using h
theorem E_PQ {D₀ : ℝ} (hD : ∀ x, ∑ ν, B ν x ^ 2 = D₀) (x y : Λ) :
    HI (fun ξ => ev (Kr α B ξ *ᵥ ψ) (sp α x * sp (!α) y)) (Real.exp (-D₀ / 8) * ev ψ (sp α x * sp (!α) y)) := by
  have h := e0 α B ψ (sp_oth α y) (fl_fl y) fun σ => (vl (σ x) : ℂ)
  simpa only [ov_fl B hD, dg_vl, Dg_smul, smul_mul_assoc, ev_smul] using h
theorem E_QQ {D₀ : ℝ} (hD : ∀ x, ∑ ν, B ν x ^ 2 = D₀) {x y : Λ} (hxy : x ≠ y) (h0 : ∑ ν, B ν x * B ν y = 0) :
    HI (fun ξ => ev (Kr α B ξ *ᵥ ψ) (sp (!α) x * sp (!α) y)) (Real.exp (-D₀ / 8) ^ 2 * ev ψ (sp (!α) x * sp (!α) y)) := by
  have hR : ∀ σ, sp (!α) x * sp (!α) y * Pj α σ = Pj α (fl x (fl y σ)) * (sp (!α) x * sp (!α) y) := fun σ => by
    rw [mul_assoc, sp_oth, ← mul_assoc, sp_oth, mul_assoc]
  have hf : ∀ σ : Cfg Λ, fl x (fl y (fl x (fl y σ))) = σ := fun σ => by rw [fl_comm hxy (fl x (fl y σ)), fl_fl, fl_fl]
  have h := e0 α B ψ hR hf fun _ => 1
  simp only [ov_fl2 B hD hxy h0, Dg_one, one_mul, Dg_smul, smul_mul_assoc, ev_smul] at h
  simpa using h
theorem M_P (ν : N) (y : Λ) : HI (fun ξ => (ξ ν : ℂ) * ev (Kr α B ξ *ᵥ ψ) (sp α y)) (∑ x, (B ν x : ℂ) * ev ψ (sp α x * sp α y)) := by
  have h := e1 α B ψ (hRid α) (fun _ => rfl) (fun σ => (vl (σ y) : ℂ)) ν
  simp only [id, ov_self, one_mul, add_self_div_two, dg_vl, mul_one] at h
  refine HI.congr h (fun _ => rfl) ?_
  have e : (fun σ : Cfg Λ => ((am B σ ν : ℝ) : ℂ) * (vl (σ y) : ℂ)) = fun σ => ∑ x, (B ν x : ℂ) * ((vl (σ x) : ℂ) * vl (σ y)) := by
    funext σ; unfold am; push_cast; rw [sum_mul]; exact sum_congr rfl fun x _ => by ring
  rw [e, Dg_sum, ev_sum]; exact sum_congr rfl fun x _ => by rw [Dg_smul, ev_smul, dg_vl2]
theorem M_Q {D₀ : ℝ} (hD : ∀ x, ∑ ν, B ν x ^ 2 = D₀) (ν : N) (y : Λ) : HI (fun ξ => (ξ ν : ℂ) * ev (Kr α B ξ *ᵥ ψ) (sp (!α) y))
    (∑ x, (B ν x : ℂ) * (if x = y then 0 else Real.exp (-D₀ / 8) * ev ψ (sp α x * sp (!α) y))) := by
  have h := e1 α B ψ (sp_oth α y) (fl_fl y) (fun _ => 1) ν
  simp only [ov_fl B hD, am_mid, mul_one, Dg_one, one_mul] at h
  refine HI.congr h (fun _ => rfl) ?_
  have e : (fun σ : Cfg Λ => ((Real.exp (-D₀ / 8) * ∑ x, (if x = y then 0 else B ν x * vl (σ x)) : ℝ) : ℂ))
      = fun σ => ∑ x, (if x = y then (0 : ℂ) else (B ν x : ℂ) * Real.exp (-D₀ / 8)) * (vl (σ x) : ℂ) := by
    funext σ; push_cast; rw [mul_sum]; exact sum_congr rfl fun x _ => by split_ifs <;> push_cast <;> ring
  rw [e, Dg_sum, Finset.sum_mul, ev_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Dg_smul, dg_vl, smul_mul_assoc, ev_smul]; split_ifs <;> ring

theorem ev_Pj_nonneg (σ : Cfg Λ) : (ev ψ (Pj α σ)) = ((nrm (Pj α σ *ᵥ ψ) : ℝ) : ℂ) := by
  rw [Modes.nrm_mulVec, Pj_H, Pj_mul, if_pos rfl]
theorem sum_Pj : ∑ σ, nrm (Pj α σ *ᵥ ψ) = nrm ψ := by
  have h : ((∑ σ, nrm (Pj α σ *ᵥ ψ) : ℝ) : ℂ) = nrm ψ := by
    rw [Complex.ofReal_sum, ← ev_one, ← Pj_sum α, ev_sum]; exact sum_congr rfl fun σ _ => (ev_Pj_nonneg α ψ σ).symm
  exact_mod_cast h
/-- Correlations of two spins are real and at most `1/4`. -/
theorem pp_real (x y : Λ) : ∃ p : ℝ, ev ψ (sp α x * sp α y) = p ∧ |p| ≤ nrm ψ / 4 := by
  refine ⟨∑ σ, vl (σ x) * vl (σ y) * nrm (Pj α σ *ᵥ ψ), ?_, ?_⟩
  · rw [← dg_vl2, Dg, ev_sum]; push_cast
    exact sum_congr rfl fun σ _ => by rw [ev_smul, ev_Pj_nonneg]
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← sum_Pj α ψ, sum_div]
    refine sum_le_sum fun σ _ => ?_
    have h1 : |vl (σ x) * vl (σ y)| ≤ 1 / 4 := by cases σ x <;> cases σ y <;> norm_num [vl, abs_le]
    rw [abs_mul, abs_of_nonneg (nrm_nonneg _)]
    have := mul_le_mul_of_nonneg_right h1 (nrm_nonneg (Pj α σ *ᵥ ψ)); linarith
theorem pp_self (x : Λ) : ev ψ (sp α x * sp α x) = nrm ψ / 4 := by
  rw [← dg_vl2, ← ev_one, ← Dg_one α]
  have : (fun σ : Cfg Λ => (vl (σ x) : ℂ) * vl (σ x)) = fun σ => (1 / 4 : ℂ) * 1 := by
    funext σ; cases σ x <;> norm_num [vl]
  rw [this, Dg_smul, ev_smul]; ring
end general
end XYT
