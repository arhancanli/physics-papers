/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroConductivity.Main

/-!
# Density one, no mean current, conservation of the charge

Three facts that a reader needs in order to compare the definitions with the literature: in the ensemble `e^{-βH} / Tr e^{-βH}` on the space
of all particle numbers the mean number of electrons is exactly one at every site; the mean current is zero, so that the correlation in the
formula of Kubo need not be truncated; the operators in the current are the ones that change the charge.
-/

open Matrix Finset

namespace ZeroConductivity

section General
variable {n : Type} [Fintype n] [DecidableEq n]

/-- The mean of a commutator with an operator that commutes with `H` is zero. -/
theorem mean_cm {H Q' : Matrix n n ℂ} (h : cm Q' H = 0) (β : ℝ) (X : Matrix n n ℂ) : mean H β (cm Q' X) = 0 := by
  have hQ : Commute Q' H := sub_eq_zero.1 h
  have hc : Q' * NormedSpace.exp (β • -H) = NormedSpace.exp (β • -H) * Q' := ((hQ.neg_right.smul_right β).exp_right).eq
  have e : trace (NormedSpace.exp (β • -H) * (Q' * X - X * Q')) = 0 := by
    rw [mul_sub, trace_sub, ← mul_assoc, ← hc, mul_assoc, ← mul_assoc _ X, trace_mul_comm _ Q', sub_self]
  rw [mean, cm_apply, e, zero_div]

theorem mean_smul (H : Matrix n n ℂ) (β : ℝ) (a : ℂ) (X : Matrix n n ℂ) : mean H β (a • X) = a * mean H β X := by
  rw [mean, mean, mul_smul_comm, trace_smul, smul_eq_mul, mul_div_assoc]

theorem mean_sum {ι : Type} (s : Finset ι) (H : Matrix n n ℂ) (β : ℝ) (X : ι → Matrix n n ℂ) :
    mean H β (∑ i ∈ s, X i) = ∑ i ∈ s, mean H β (X i) := by
  simp only [mean]; rw [mul_sum, trace_sum, sum_div]

end General

variable {L : ℕ} [NeZero L]

theorem ham_eta (t U : ℝ) : cm (etaM (cE (Λ := Site L)) eps) (ham L t U) = 0 := by
  rw [ham_eq]
  exact etaM_HK (Kh_symm t) (fun x y h => eps_Kh x y h) (fun x => by unfold eps; split_ifs <;> simp) U

/-- **The density is one**: `⟨n_z⟩ = 1` at every site, for every size, every temperature and every `U`. -/
theorem density_one (t U β : ℝ) (z : Site L) : mean (ham L t U) β (num cE dE z) = 1 := by
  have hZ : trace (NormedSpace.exp (β • -ham L t U)) ≠ 0 := fun e => by
    have := part_pos (L := L) t U β; rw [e, Complex.zero_re] at this; exact lt_irrefl _ this
  have h1 := mean_cm (ham_eta (L := L) t U) β (dE z .up * dE z .dn)
  rw [etaM_pair car, mean_smul] at h1
  have h2 : -eps z ≠ 0 := by unfold eps; split_ifs <;> simp
  have h3 := (mul_eq_zero.1 h1).resolve_left h2
  rw [mean, mul_sub, mul_one, trace_sub, sub_div, div_self hZ] at h3
  exact sub_eq_zero.1 h3

/-- **The mean current is zero.** -/
theorem current_zero (e t U β : ℝ) (l : Fin 2) : mean (ham L t U) β (curJ L e t l) = 0 := by
  rw [curJ_eq, mean_smul, mean_sum, sum_eq_zero, mul_zero]
  intro b _
  have h1 := mean_cm (ham_eta (L := L) t U) β (pr dE (aS b.1) (nb b.1 b.2))
  rw [etaM_pr' car eps (aS_ne_nb _ _ _) (by simp [eps, aS]) (by simp [eps, nb_sub]), mean_smul] at h1
  rw [mean_smul, jb, (mul_eq_zero.1 h1).resolve_left (by simp), mul_zero]

/-- **Conservation of the charge**: for `N_θ = ∑_z θ_z n_z`, `i [H, N_θ] = t ∑_{x,k} (θ_x - θ_{x+δ_k}) j_{x,k}` with
`j_{x,k} = i ∑_s (c*_{x,s} c_{x+δ_k,s} - c*_{x+δ_k,s} c_{x,s})`. -/
theorem charge_conservation (t U : ℝ) (θ : Site L → ℂ) :
    Complex.I • (ham L t U * ∑ z, θ z • num cE dE z - (∑ z, θ z • num cE dE z) * ham L t U)
      = (t : ℂ) • ∑ p : ZMod L × ZMod L, ∑ k, (θ (aS p) - θ (nb p k)) • (Complex.I • (hop cE dE (aS p) (nb p k) - hop cE dE (nb p k) (aS p))) := by
  have h := ham_chg (L := L) t U θ
  rw [chg] at h
  rw [h, smul_smul, show Complex.I * (-Complex.I * (t : ℂ)) = t by linear_combination -(t : ℂ) * Complex.I_mul_I]
  congr 1
  exact Fintype.sum_prod_type _

end ZeroConductivity
