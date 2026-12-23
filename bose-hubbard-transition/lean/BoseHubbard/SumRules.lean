/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.Statements

/-!
# The chemical potential and the sum rules

1. `N (E_N - E_{N-1}) ≥ E_N + ⟨I⟩` with the interaction energy `I` (`BH.chem`; Lemma 3.3 of the paper).
2. `∑_p γ_p = N` (`sum_gam`) and `∑_p ε_p γ_p = 2dN - 2dVG` (`sum_kin`).
3. With `μ = E_N - E_{N-1}` and `M_0 = 2UN/V - 2d - μ`: `0 ≤ M_0` and an upper bound (`M0_bounds`).
-/

namespace BoseHubbard
open Finset Sum
open scoped ComplexConjugate InnerProductSpace

section chem
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (M : BH Λ)

/-- `⟨∑ (u_x/2) n_x (n_x - 1)⟩`. -/
noncomputable def BH.intr (f : Fock Λ) : ℝ := ∑ x, M.u x / 2 * ‖cF x (cF x f)‖ ^ 2

theorem BH.intr_nonneg (f : Fock Λ) : 0 ≤ M.intr f :=
  sum_nonneg fun x _ => mul_nonneg (div_nonneg (M.u_nonneg x) (by norm_num)) (sq_nonneg _)

theorem re_self (f : Fock Λ) : (⟪f, f⟫_ℂ).re = ‖f‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast

theorem re_dc (x y : Λ) (f : Fock Λ) : (⟪f, dF x (cF y f)⟫_ℂ).re = (⟪cF x f, cF y f⟫_ℂ).re := by rw [adj_c]
theorem re_ddcc (x : Λ) (f : Fock Λ) : (⟪f, dF x (dF x (cF x (cF x f)))⟫_ℂ).re = ‖cF x (cF x f)‖ ^ 2 := by
  rw [← adj_c, ← adj_c, re_self]

/-- Energy = - hopping + interaction + potential. -/
theorem BH.en_split (f : Fock Λ) : en M.H f = -(∑ x, ∑ y, M.t x y * (⟪cF x f, cF y f⟫_ℂ).re) + M.intr f + ∑ x, M.w x * ‖cF x f‖ ^ 2 := by
  have h3 : ∀ x, (⟪f, dF x (cF x f)⟫_ℂ).re = ‖cF x f‖ ^ 2 := fun x => by rw [re_dc, re_self]
  simp only [en, BH.H, Ham, BH.intr, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    Module.End.mul_apply, inner_add_right, inner_neg_right, inner_sum, inner_smul_right, Complex.add_re, Complex.neg_re, Complex.re_sum,
    Complex.re_ofReal_mul, re_ddcc, h3, re_dc]

/-- The energy of `a_x ψ`. -/
theorem BH.en_c {e : ℝ} {ψ : Fock Λ} (hE : M.H ψ = (e : ℂ) • ψ) (x : Λ) : en M.H (cF x ψ)
    = e * ‖cF x ψ‖ ^ 2 + ∑ y, M.t y x * (⟪cF y ψ, cF x ψ⟫_ℂ).re - M.u x * ‖cF x (cF x ψ)‖ ^ 2 - M.w x * ‖cF x ψ‖ ^ 2 := by
  have hs : ∀ f g, ⟪M.H f, g⟫_ℂ = ⟪f, M.H g⟫_ℂ := Ham_sym M.t_symm adj_d adj_c
  have h1 : dF x (M.H (cF x ψ)) = M.H (dF x (cF x ψ)) - (cmt M.H (dF x)) (cF x ψ) := by
    rw [cmt_eq, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]; abel
  have h2 : ⟪ψ, M.H (dF x (cF x ψ))⟫_ℂ = (e : ℂ) * ⟪ψ, dF x (cF x ψ)⟫_ℂ := by
    rw [← hs, hE, inner_smul_left, Complex.conj_ofReal]
  have h3 : (⟪ψ, dF x (cF x ψ)⟫_ℂ).re = ‖cF x ψ‖ ^ 2 := by rw [re_dc, re_self]
  rw [en, adj_c, h1, inner_sub_right, h2, M.cmt_H_d]
  simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    Module.End.mul_apply, inner_add_right, inner_neg_right, inner_sum, inner_smul_right, Complex.add_re, Complex.neg_re, Complex.sub_re,
    Complex.re_sum, Complex.re_ofReal_mul, re_ddcc, h3, re_dc]
  ring

theorem num_re {N : ℕ} {ψ : Fock Λ} (h : ψ ∈ particles Λ N) (h1 : ‖ψ‖ = 1) : ∑ x, ‖cF x ψ‖ ^ 2 = N := by
  have h2 : (⟪ψ, ∑ x, dF x (cF x ψ)⟫_ℂ).re = N := by
    rw [number_sum h, inner_smul_right, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, re_self, h1]; norm_num
  rw [← h2, inner_sum, Complex.re_sum]
  exact sum_congr rfl fun x _ => by rw [re_dc, re_self]

/-- **Lower bound on the chemical potential** (Lemma 3.3 of the paper): `N (E_N - E_{N-1}) ≥ E_N + ⟨I⟩`, `I = ∑ (u_x/2) n_x (n_x - 1)`. -/
theorem BH.chem [Nonempty Λ] {N : ℕ} (hN : 1 ≤ N) {ψ : Fock Λ} (hψ : M.GS N ψ) :
    M.E N + M.intr ψ ≤ N * (M.E N - M.E (N - 1)) := by
  have h1 := num_re hψ.mem hψ.norm
  have h2 : M.E (N - 1) * N ≤ ∑ x, en M.H (cF x ψ) := by
    rw [← h1, mul_sum]; exact sum_le_sum fun x _ => M.E_le (N - 1) _ (c_mem hN hψ.mem x)
  have h3 : M.E N = en M.H ψ := by rw [en_eig hψ.eig, hψ.norm]; ring
  have h5 := M.en_split ψ
  rw [← h3] at h5
  have a1 : ∑ x, ∑ y, M.t y x * (⟪cF y ψ, cF x ψ⟫_ℂ).re = ∑ x, ∑ y, M.t x y * (⟪cF x ψ, cF y ψ⟫_ℂ).re := sum_comm
  have a2 : ∑ x, M.u x * ‖cF x (cF x ψ)‖ ^ 2 = 2 * M.intr ψ := by
    rw [BH.intr, mul_sum]; exact sum_congr rfl fun x _ => by ring
  have h6 : ∑ x, en M.H (cF x ψ) = M.E N * ∑ x, ‖cF x ψ‖ ^ 2 + ∑ x, ∑ y, M.t x y * (⟪cF x ψ, cF y ψ⟫_ℂ).re - 2 * M.intr ψ
      - ∑ x, M.w x * ‖cF x ψ‖ ^ 2 := by
    rw [sum_congr rfl fun x _ => M.en_c hψ.eig x, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, a1, a2]
  rw [h1] at h6
  linarith
end chem

section four
variable {d L : ℕ} [NeZero L] {U : ℝ} {hU : 0 ≤ U} {N : ℕ} {ψ : Fock (Tor d L)}
local notation "s₀" => (((Real.sqrt (Vol d L))⁻¹ : ℝ) : ℂ)

theorem chr_comm (p x : Tor d L) : chr p x = chr x p := by
  rw [chr, chr]; congr 1; exact sum_congr rfl fun j _ => mul_comm _ _
theorem chr_zero_right (p : Tor d L) : chr p 0 = 1 := by rw [chr_comm, chr_zero]

/-- Orthogonality of the characters. -/
theorem chr_sum (z : Tor d L) : ∑ p : Tor d L, chr p z = if z = 0 then (Vol d L : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp only [chr_zero_right, sum_const, card_univ, nsmul_eq_mul, mul_one, Vol]; push_cast; rfl
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    have h1 : ∑ p : Tor d L, chr p z = chr z (ev j) * ∑ p : Tor d L, chr p z := by
      have e : ∀ p : Tor d L, chr (p + ev j) z = chr z (ev j) * chr p z := fun p => by
        rw [chr_comm (p + ev j) z, chr_add, chr_comm z p, mul_comm]
      rw [mul_sum, ← sum_congr rfl fun p _ => e p]
      exact (Equiv.sum_comp (Equiv.addRight (ev j : Tor d L)) (fun p => chr p z)).symm
    have h2 : chr z (ev j) ≠ 1 := fun h2 => by
      rw [chr_ev, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := L))] at h2
      exact hj (ZMod.injective_stdAddChar h2)
    have h3 : (1 - chr z (ev j)) * ∑ p : Tor d L, chr p z = 0 := by rw [sub_mul, one_mul, ← h1, sub_self]
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr h2.symm)

theorem ak_inv (x : Tor d L) (f : Fock (Tor d L)) : ∑ p, chr p x • ak p f = (s₀ * (Vol d L : ℂ)) • cF x f := by
  simp only [ak, am, LinearMap.sum_apply, LinearMap.smul_apply, smul_sum, smul_smul]
  rw [sum_comm]
  have h : ∀ z : Tor d L, ∑ p, (chr p x * conj (wv p z)) • cF z f = (s₀ * if x - z = 0 then (Vol d L : ℂ) else 0) • cF z f := fun z => by
    rw [← sum_smul, ← chr_sum, mul_sum]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    rw [wv, map_mul, Complex.conj_ofReal, sub_eq_add_neg, chr_add, chr_neg_right, chr_neg]; ring
  simp only [h]
  rw [sum_eq_single x (fun z _ hz => by rw [if_neg (sub_ne_zero.mpr hz.symm), mul_zero, zero_smul]) (by simp), sub_self, if_pos rfl]

/-- **Fourier representation of the one-particle density matrix**: `V ⟨a_x^* a_y⟩ = ∑_p γ_p e^{ip·(y-x)}`. -/
theorem four_kern (hψ : (torus d L U hU).GS N ψ) (x y : Tor d L) :
    (Vol d L : ℂ) * ⟪cF x ψ, cF y ψ⟫_ℂ = ∑ p, (gam ψ p : ℂ) * (conj (chr p x) * chr p y) := by
  have h1 : ⟪∑ p, chr p x • ak p ψ, cF y ψ⟫_ℂ = s₀ * ∑ p, (gam ψ p : ℂ) * (conj (chr p x) * chr p y) := by
    rw [sum_inner, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [inner_smul_left, kern_c hψ]; ring
  have h0 : s₀ ≠ 0 := by
    have := s_sqC (d := d) (L := L); intro h; rw [h, zero_mul, zero_mul] at this; exact zero_ne_one this
  rw [ak_inv, inner_smul_left, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, mul_assoc] at h1
  exact mul_left_cancel₀ h0 h1

/-- **Sum rule**: `∑_p γ_p = N`. -/
theorem sum_gam (hψ : (torus d L U hU).GS N ψ) : ∑ p, gam ψ p = N := by
  have h1 : ∀ x, Vol d L * ‖cF x ψ‖ ^ 2 = ∑ p, gam ψ p := fun x => by
    have h := four_kern hψ x x
    simp only [chr_conj, mul_one, inner_self_c] at h
    exact_mod_cast h
  have h2 : ∑ x : Tor d L, Vol d L * ‖cF x ψ‖ ^ 2 = Vol d L * ∑ p, gam ψ p := by
    simp only [h1]; rw [sum_const, nsmul_eq_mul, card_univ, Vol]
  rw [← mul_sum, num_re hψ.mem hψ.norm] at h2
  exact (mul_left_cancel₀ Vol_pos.ne' h2).symm

/-- **Kinetic energy**: `∑_p ε_p γ_p = 2 d N - 2 d V G`, `G = ⟨a_x^* a_{x+e_j}⟩` (any bond). -/
theorem sum_kin (hψ : (torus d L U hU).GS N ψ) (x : Tor d L) (j : Fin d) :
    ∑ p, eps p * gam ψ p = 2 * d * N - 2 * d * Vol d L * (⟪cF x ψ, cF (x + ev j) ψ⟫_ℂ).re := by
  have h1 : ∀ i : Fin d, Vol d L * (⟪cF x ψ, cF (x + ev j) ψ⟫_ℂ).re = ∑ p, gam ψ p * (chr p (ev i)).re := fun i => by
    have h := congrArg Complex.re (four_kern hψ 0 (0 + ev i))
    rw [Complex.re_ofReal_mul, bond_G hψ 0 x i j, Complex.re_sum] at h
    rw [h]
    refine sum_congr rfl fun p _ => ?_
    rw [Complex.re_ofReal_mul, chr_zero_right, map_one, one_mul, zero_add]
  have h2 : ∀ p : Tor d L, eps p * gam ψ p = 2 * d * gam ψ p - 2 * ∑ i, gam ψ p * (chr p (ev i)).re := fun p => by
    rw [eps_eq, sum_sub_distrib, ← mul_sum, ← mul_sum]; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  simp only [h2]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_gam hψ, sum_comm]
  simp only [← h1]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem bond_nonneg (hψ : (torus d L U hU).GS N ψ) (x y : Tor d L) : 0 ≤ (⟪cF x ψ, cF y ψ⟫_ℂ).re := by
  have hD : Dom 0 ψ := fun m => by rw [map_zero, norm_zero]; exact hψ.nonneg m
  have hD' : ∀ x, Dom 0 (cF x ψ) := fun x => by simpa using maj_c x _ _ hD
  simpa using inner_le_of_dom (hD' x) (hD' y)

theorem eps_zero : eps (0 : Tor d L) = 0 := by rw [eps_eq]; exact sum_eq_zero fun j _ => by rw [chr_zero]; norm_num
theorem eps_nonneg (p : Tor d L) : 0 ≤ eps p := by
  rw [eps_eq]; exact sum_nonneg fun j _ => by linarith [re_le p (ev j)]
theorem gam_nonneg (p : Tor d L) : 0 ≤ gam ψ p := sq_nonneg _

/-- `E_N = - 2 d V G + ⟨I⟩`. -/
theorem en_bond (hψ : (torus d L U hU).GS N ψ) (x : Tor d L) (j : Fin d) : (torus d L U hU).E N
    = -(2 * d * Vol d L * (⟪cF x ψ, cF (x + ev j) ψ⟫_ℂ).re) + (torus d L U hU).intr ψ := by
  have h3 : (torus d L U hU).E N = en (torus d L U hU).H ψ := by rw [en_eig hψ.eig, hψ.norm]; ring
  rw [h3, BH.en_split]
  have h1 := bond_sum (d := d) (L := L) (R := ℝ) fun a b => (⟪cF a ψ, cF b ψ⟫_ℂ).re
  have h2 : ∀ a (i : Fin d), (⟪cF a ψ, cF (a + ev i) ψ⟫_ℂ).re + (⟪cF (a + ev i) ψ, cF a ψ⟫_ℂ).re
      = 2 * (⟪cF x ψ, cF (x + ev j) ψ⟫_ℂ).re := fun a i => by
    rw [← inner_conj_symm (cF (a + ev i) ψ), Complex.conj_re, bond_G hψ a x i j]; ring
  simp only [h2] at h1
  have h4 : ∑ a, ∑ b, (torus d L U hU).t a b * (⟪cF a ψ, cF b ψ⟫_ℂ).re = 2 * d * Vol d L * (⟪cF x ψ, cF (x + ev j) ψ⟫_ℂ).re := by
    refine h1.trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Vol]; ring
  have h5 : ∀ a, (torus d L U hU).w a = 0 := fun _ => rfl
  simp only [h4, h5, zero_mul, sum_const_zero, add_zero]

/-- With `μ = E_N - E_{N-1}` and `M_0 = 2UN/V - 2d - μ`: `0 ≤ M_0` and `N M_0 ≤ N (2UN/V - 2d) + 2dVG`. -/
theorem M0_bounds (hUp : 0 < U) (hN : 1 ≤ N) (hψ : (torus d L U hU).GS N ψ) (x : Tor d L) (j : Fin d) :
    0 ≤ 2 * U * (N / Vol d L) - 2 * d - ((torus d L U hU).E N - (torus d L U hU).E (N - 1))
    ∧ N * (2 * U * (N / Vol d L) - 2 * d - ((torus d L U hU).E N - (torus d L U hU).E (N - 1)))
      ≤ N * (2 * U * (N / Vol d L) - 2 * d) + 2 * d * Vol d L * (⟪cF x ψ, cF (x + ev j) ψ⟫_ℂ).re := by
  constructor
  · have h0 := sum_rule_p hψ 0
    have h1 := (torus d L U hU).E_le (N + 1) _ (ap_mem (w := wv 0) hψ.mem)
    have h2 := (torus d L U hU).E_le (N - 1) _ (am_mem (w := wv 0) hN hψ.mem)
    have h3 := adk_norm hψ.norm (0 : Tor d L)
    have h4 : 2 * (torus d L U hU).E N < (torus d L U hU).E (N + 1) + (torus d L U hU).E (N - 1) := BH.convex _ ⟨0, hUp⟩ le_rfl hN
    rw [eps_zero] at h0
    change (torus d L U hU).E (N + 1) * ‖adk 0 ψ‖ ^ 2 ≤ en _ (adk 0 ψ) at h1
    change (torus d L U hU).E (N - 1) * ‖ak 0 ψ‖ ^ 2 ≤ en _ (ak 0 ψ) at h2
    have h5 := gam_nonneg (ψ := ψ) 0
    have h6 : ‖ak 0 ψ‖ ^ 2 = gam ψ 0 := rfl
    rw [h3] at h0 h1; rw [h6] at h0 h2
    nlinarith [mul_nonneg h5 (sub_nonneg.mpr h4.le)]
  · have h1 := (torus d L U hU).chem hN hψ
    have h2 := (torus d L U hU).intr_nonneg ψ
    have h3 := en_bond hψ x j
    nlinarith
end four
end BoseHubbard
