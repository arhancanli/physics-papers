/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.TwoPhases

/-!
# No condensate in any one-particle state

For `U ≥ 468`, `L ≥ 2` and `L³` bosons every ground state `ψ` satisfies `‖∑_x w_x a_x ψ‖² ≤ 2 ∑_x |w_x|²` for every function `w` on the lattice (`no_state`): the
largest eigenvalue of the one-particle density matrix is at most 2. The gaps are used as for momentum zero, with the sum rule for a general `w`; the ground state
is invariant under translations, so there is one particle at every site on average (`site_dens`).
-/

namespace BoseHubbard
open Finset
open scoped ComplexConjugate InnerProductSpace

variable {L : ℕ} [NeZero L] {U : ℝ}

/-- The ground state is invariant under translations, so there is one particle at every site on average. -/
theorem site_dens {hU0 : 0 ≤ U} {ψ : Fock (Tor 3 L)} (hψ : (torus 3 L U hU0).GS (L ^ 3) ψ) (y : Tor 3 L) : ‖cF y ψ‖ ^ 2 = 1 := by
  have h1 : ∀ z, ‖cF z ψ‖ ^ 2 = ‖cF (0 : Tor 3 L) ψ‖ ^ 2 := fun z => by
    have := BH.sym_inv _ hψ (sym_trans z) (rel_c _ 0) (rel_c _ 0)
    rw [show (Equiv.addRight z) (0 : Tor 3 L) = z from zero_add z, inner_self_c, inner_self_c] at this
    exact_mod_cast this
  have h2 : ∑ x, ‖cF x ψ‖ ^ 2 = ((L ^ 3 : ℕ) : ℝ) := by
    have h3 := congrArg (fun f => ⟪ψ, f⟫_ℂ) (number_sum hψ.mem)
    simp only [inner_sum, inner_smul_right, ← adj_c, inner_self_c, hψ.norm] at h3
    rw [one_pow, Complex.ofReal_one, mul_one] at h3
    exact_mod_cast h3
  rw [sum_congr rfl fun x _ => h1 x, sum_const, card_univ, card_tor, nsmul_eq_mul] at h2
  have h4 : ((L ^ 3 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast pow_ne_zero 3 (NeZero.ne L)
  rw [h1 y]
  exact mul_left_cancel₀ h4 (h2.trans (mul_one _).symm)

theorem hop_le (hU0 : 0 ≤ U) (w : Tor 3 L → ℂ) : -(∑ x, ∑ y, (tn x y : ℝ) * (conj (w x) * w y).re) ≤ 6 * ∑ x, ‖w x‖ ^ 2 := by
  have b : ∀ x y, -((tn x y : ℝ) * (conj (w x) * w y).re) ≤ (tn x y : ℝ) * ‖w x‖ ^ 2 / 2 + (tn y x : ℝ) * ‖w y‖ ^ 2 / 2 := fun x y => by
    have h1 := (abs_le.mp (Complex.abs_re_le_norm (conj (w x) * w y))).1
    rw [norm_mul, RCLike.norm_conj] at h1
    have h2 : (tn x y : ℝ) = tn y x := (torus 3 L U hU0).t_symm x y
    have h3 : (0 : ℝ) ≤ tn y x := Nat.cast_nonneg _
    rw [h2]
    nlinarith [mul_nonneg h3 (by linarith : 0 ≤ (conj (w x) * w y).re + ‖w x‖ * ‖w y‖), mul_nonneg h3 (sq_nonneg (‖w x‖ - ‖w y‖))]
  have e1 : ∑ x, ∑ y, (tn x y : ℝ) * ‖w x‖ ^ 2 / 2 = 3 * ∑ x, ‖w x‖ ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_div, ← sum_mul, tn_sumR]; push_cast; ring
  have e2 : ∑ x, ∑ y, (tn y x : ℝ) * ‖w y‖ ^ 2 / 2 = 3 * ∑ x, ‖w x‖ ^ 2 := by rw [sum_comm]; exact e1
  calc _ = ∑ x, ∑ y, -((tn x y : ℝ) * (conj (w x) * w y).re) := by simp only [sum_neg_distrib]
    _ ≤ ∑ x, ∑ y, ((tn x y : ℝ) * ‖w x‖ ^ 2 / 2 + (tn y x : ℝ) * ‖w y‖ ^ 2 / 2) := sum_le_sum fun x _ => sum_le_sum fun y _ => b x y
    _ = _ := by simp only [sum_add_distrib]; rw [e1, e2]; ring

/-- The sum rule for `a(w)`, one particle per site. -/
theorem sum_rule_any {hU0 : 0 ≤ U} {ψ : Fock (Tor 3 L)} (hψ : (torus 3 L U hU0).GS (L ^ 3) ψ) (w : Tor 3 L → ℂ) :
    (en (torus 3 L U hU0).H (ap w ψ) - (torus 3 L U hU0).E (L ^ 3) * ‖ap w ψ‖ ^ 2)
      + (en (torus 3 L U hU0).H (am w ψ) - (torus 3 L U hU0).E (L ^ 3) * ‖am w ψ‖ ^ 2)
      = -(∑ x, ∑ y, (tn x y : ℝ) * (conj (w x) * w y).re) + 2 * U * ∑ x, ‖w x‖ ^ 2 := by
  have hw0 : ∀ y, ((torus 3 L U hU0).w y : ℂ) = 0 := fun y => by show ((0 : ℝ) : ℂ) = 0; norm_num
  have ht : ∀ x y, ((torus 3 L U hU0).t x y : ℂ) = ((tn x y : ℝ) : ℂ) := fun x y => rfl
  have h7 : ∀ y, ⟪ψ, ((2 * ((torus 3 L U hU0).u y : ℂ) * (conj (w y) * w y)) • (dF y * cF y : Module.End ℂ (Fock (Tor 3 L)))) ψ⟫_ℂ
      = ((2 * U * ‖w y‖ ^ 2 : ℝ) : ℂ) := fun y => by
    rw [LinearMap.smul_apply, Module.End.mul_apply, inner_smul_right, ← adj_c, inner_self_c, site_dens hψ y, mul_comm (conj (w y)), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_one, mul_one, show ((torus 3 L U hU0).u y : ℂ) = (U : ℂ) from rfl]
    push_cast; ring
  rw [BH.sum_rule _ hψ.eig, BH.double_comm]
  simp only [hw0, ht, zero_mul, sum_const_zero, add_zero]
  rw [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, LinearMap.sum_apply, inner_add_right, inner_smul_right, inner_self_c, hψ.norm,
    inner_sum, sum_congr rfl fun y _ => h7 y, one_pow, Complex.ofReal_one, mul_one, ← Complex.ofReal_sum, Complex.add_re, Complex.ofReal_re, Complex.neg_re,
    Complex.re_sum, mul_sum]
  congr 2
  refine sum_congr rfl fun x _ => ?_
  rw [Complex.re_sum]
  exact sum_congr rfl fun y _ => Complex.re_ofReal_mul _ _

theorem any_le (hL : 2 ≤ L) (hU : 468 ≤ U) {hU0 : 0 ≤ U} {ψ : Fock (Tor 3 L)} (hψ : (torus 3 L U hU0).GS (L ^ 3) ψ) (w : Tor 3 L → ℂ) :
    ‖am w ψ‖ ^ 2 ≤ 2 * ∑ x, ‖w x‖ ^ 2 := by
  have h1 : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ (NeZero.pos L)
  obtain ⟨g1, g2⟩ := gap_up hL hU hU0
  have r := sum_rule_any hψ w
  have k := hop_le hU0 w
  have a := (torus 3 L U hU0).E_le (L ^ 3 + 1) (ap w ψ) (ap_mem hψ.mem)
  have b := (torus 3 L U hU0).E_le (L ^ 3 - 1) (am w ψ) (am_mem h1 hψ.mem)
  have hn : ‖ap w ψ‖ ^ 2 = ‖am w ψ‖ ^ 2 + ∑ x, ‖w x‖ ^ 2 := by
    have h0 := LinearMap.congr_fun (cmt_am_ap w w) ψ
    rw [cmt_eq, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply] at h0
    have h3 : am w (ap w ψ) = ap w (am w ψ) + (∑ x, w x * conj (w x)) • ψ := sub_eq_iff_eq_add'.mp h0
    have h4 : ⟪ap w ψ, ap w ψ⟫_ℂ = ⟪am w ψ, am w ψ⟫_ℂ + (∑ x, w x * conj (w x)) * ⟪ψ, ψ⟫_ℂ := by
      rw [ap_adj, am_adj, h3, inner_add_right, inner_smul_right]
    have h5 : ∑ x, w x * conj (w x) = ((∑ x, ‖w x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; exact sum_congr rfl fun x _ => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [inner_self_c, inner_self_c, inner_self_c, h5, hψ.norm] at h4
    have h6 : ‖ap w ψ‖ ^ 2 = ‖am w ψ‖ ^ 2 + (∑ x, ‖w x‖ ^ 2) * 1 ^ 2 := by exact_mod_cast h4
    rw [h6]; ring
  have hs : 0 ≤ ∑ x, ‖w x‖ ^ 2 := sum_nonneg fun x _ => by positivity
  have hg : 0 ≤ ‖am w ψ‖ ^ 2 := by positivity
  rw [hn] at a r
  generalize ‖am w ψ‖ ^ 2 = g at *
  generalize ∑ x, ‖w x‖ ^ 2 = s at *
  have h8 : (U - 170) * (g - 2 * s) ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_right g1 (add_nonneg hg hs), mul_le_mul_of_nonneg_right g2 hg, mul_nonneg (by linarith : (0 : ℝ) ≤ U - 431) hs]
  by_contra h9
  push Not at h9
  exact absurd h8 (not_le.mpr (mul_pos (by linarith) (by linarith)))

/-- **Theorem (no condensate in any one-particle state).**  For `L ≥ 2`, `U ≥ 468`, every ground state `ψ` of `L³` bosons on `(ℤ/L)³` and every `w`. -/
theorem no_state (hL : 2 ≤ L) (hU : 468 ≤ U) {ψ : Fock (Tor 3 L)} (hψ : IsGround L U (L ^ 3) ψ) (w : Tor 3 L → ℂ) :
    ‖∑ x, w x • cF x ψ‖ ^ 2 ≤ 2 * ∑ x, ‖w x‖ ^ 2 := by
  have hU0 : 0 ≤ U := by linarith
  obtain ⟨φ, hφ⟩ := (torus 3 L U hU0).exists_gs (L ^ 3)
  obtain ⟨r, hr, rfl⟩ := ground_gs hψ hφ
  have h := any_le hL hU hφ (fun x => conj (w x))
  have e : am (fun x => conj (w x)) φ = ∑ x, w x • cF x φ := by
    simp only [am, LinearMap.sum_apply, LinearMap.smul_apply, Complex.conj_conj]
  have e2 : ∑ x, w x • cF x (r • φ) = r • ∑ x, w x • cF x φ := by
    rw [smul_sum]; exact sum_congr rfl fun x _ => by rw [map_smul, smul_comm]
  rw [e2, norm_smul, hr, one_mul, ← e]
  simpa only [RCLike.norm_conj] using h
end BoseHubbard
