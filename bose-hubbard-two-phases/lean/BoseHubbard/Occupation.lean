/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.Torus

/-!
# Occupation numbers of the momentum modes

`γ_p = ⟨a_p^* a_p⟩` in the ground state. Proved here: different momenta are orthogonal, also with `H` in between; `⟨a_p a_p^*⟩ = γ_p + 1`; and the
sum rule: the excitation energies of `a_p^* ψ` and `a_p ψ` add up to `ε_p + 2Uρ - 2d`.
-/

namespace BoseHubbard
open Finset Sum
open scoped ComplexConjugate InnerProductSpace

variable {d L : ℕ} [NeZero L] {U : ℝ} {hU : 0 ≤ U} {N : ℕ} {ψ : Fock (Tor d L)}

local notation "s₀" => (((Real.sqrt (Vol d L))⁻¹ : ℝ) : ℂ)

theorem s_sqC : s₀ * s₀ * (Vol d L : ℂ) = 1 := by exact_mod_cast s_sq (d := d) (L := L)

/-- `γ_p = ⟨a_p^* a_p⟩`. -/
noncomputable def gam (ψ : Fock (Tor d L)) (p : Tor d L) : ℝ := ‖ak p ψ‖ ^ 2

theorem rel_ak (z p : Tor d L) (f : Fock (Tor d L)) :
    rel (Equiv.addRight z) (ak p f) = (chr p z • ak p) (rel (Equiv.addRight z) f) := by
  simp only [ak, am, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, rel_c, smul_sum, smul_smul]
  rw [← Equiv.sum_comp (Equiv.addRight z) (fun x => (chr p z * conj (wv p x)) • cF x (rel (Equiv.addRight z) f))]
  refine sum_congr rfl fun x _ => ?_
  congr 1
  show conj (wv p x) = chr p z * conj (wv p (x + z))
  rw [wv, wv, chr_add, map_mul, map_mul, map_mul]
  linear_combination -(conj s₀ * conj (chr p x)) * chr_conj p z
theorem rel_adk (z p : Tor d L) (f : Fock (Tor d L)) :
    rel (Equiv.addRight z) (adk p f) = (conj (chr p z) • adk p) (rel (Equiv.addRight z) f) := by
  simp only [adk, ap, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, rel_d, smul_sum, smul_smul]
  rw [← Equiv.sum_comp (Equiv.addRight z) (fun x => (conj (chr p z) * wv p x) • dF x (rel (Equiv.addRight z) f))]
  refine sum_congr rfl fun x _ => ?_
  congr 1
  show wv p x = conj (chr p z) * wv p (x + z)
  rw [wv, wv, chr_add]
  linear_combination -(s₀ * chr p x) * chr_conj p z
theorem rel_neg_ak (p : Tor d L) (f : Fock (Tor d L)) : rel (Equiv.neg _) (ak p f) = ak (-p) (rel (Equiv.neg _) f) := by
  simp only [ak, am, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, rel_c]
  rw [← Equiv.sum_comp (Equiv.neg _) (fun x => conj (wv (-p) x) • cF x (rel (Equiv.neg _) f))]
  refine sum_congr rfl fun x _ => ?_
  congr 2
  show wv p x = wv (-p) (-x)
  rw [wv, wv, chr_neg_right, neg_neg]

theorem chr_sep {p p' : Tor d L} (h : p ≠ p') : ∃ z, chr p z ≠ chr p' z := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h
  exact ⟨ev j, fun h' => hj (ZMod.injective_stdAddChar (by rwa [chr_ev, chr_ev] at h'))⟩

/-- Different momenta are orthogonal, also with `H` in between. -/
theorem ak_orth (hψ : (torus d L U hU).GS N ψ) {p p' : Tor d L} (h : p ≠ p') :
    ⟪ak p ψ, ak p' ψ⟫_ℂ = 0 ∧ ⟪ak p ψ, (torus d L U hU).H (ak p' ψ)⟫_ℂ = 0 := by
  obtain ⟨z, hz⟩ := chr_sep h
  have key : ∀ W : ℂ, conj (chr p z) * (chr p' z * W) = W → W = 0 := fun W hW => by
    by_contra h0
    have h1 : conj (chr p z) * chr p' z = 1 := by
      refine mul_right_cancel₀ h0 ?_; rw [mul_assoc, hW, one_mul]
    refine hz (mul_left_cancel₀ (a := conj (chr p z)) (fun h2 => ?_) ((chr_conj p z).trans h1.symm))
    have := chr_conj p z; rw [h2, zero_mul] at this; exact zero_ne_one this
  constructor
  · have := BH.sym_inv _ hψ (sym_trans z) (rel_ak z p) (rel_ak z p')
    rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right] at this
    exact key _ this
  · have := BH.sym_inv _ hψ (sym_trans z) (X := ak p) (Y := (torus d L U hU).H * ak p') (Y' := chr p' z • ((torus d L U hU).H * ak p'))
      (rel_ak z p) (fun f => by
        rw [Module.End.mul_apply, BH.rel_H _ (sym_trans z), rel_ak, LinearMap.smul_apply, map_smul]; rfl)
    rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right] at this
    exact key _ this

theorem inner_self_c (f : Fock (Tor d L)) : ⟪f, f⟫_ℂ = ((‖f‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast

theorem kern_c (hψ : (torus d L U hU).GS N ψ) (p y : Tor d L) : ⟪ak p ψ, cF y ψ⟫_ℂ = chr p y * (s₀ * (gam ψ p : ℂ)) := by
  have h1 : ∀ y, ⟪ak p ψ, cF y ψ⟫_ℂ = chr p y * ⟪ak p ψ, cF 0 ψ⟫_ℂ := fun y => by
    have := BH.sym_inv _ hψ (sym_trans y) (rel_ak y p) (rel_c _ 0)
    rw [LinearMap.smul_apply, inner_smul_left, show (Equiv.addRight y) (0 : Tor d L) = y from zero_add y] at this
    rw [← this, ← mul_assoc, mul_comm (chr p y), chr_conj, one_mul]
  have h2 : ((gam ψ p : ℝ) : ℂ) = (Vol d L : ℂ) * (s₀ * ⟪ak p ψ, cF 0 ψ⟫_ℂ) := by
    rw [gam, ← inner_self_c]
    conv_lhs => rw [ak, am, LinearMap.sum_apply, inner_sum]
    have h3 : ∀ x, ⟪(∑ x, conj (wv p x) • cF x : Module.End ℂ (Fock (Tor d L))) ψ, (conj (wv p x) • cF x : Module.End ℂ (Fock (Tor d L))) ψ⟫_ℂ
        = s₀ * ⟪ak p ψ, cF 0 ψ⟫_ℂ := fun x => by
      rw [LinearMap.smul_apply, inner_smul_right]
      show conj (wv p x) * ⟪ak p ψ, cF x ψ⟫_ℂ = _
      rw [h1, wv, map_mul, Complex.conj_ofReal]
      linear_combination (s₀ * ⟪ak p ψ, cF 0 ψ⟫_ℂ) * chr_conj p x
    simp only [← LinearMap.sum_apply, h3]
    rw [sum_const, nsmul_eq_mul, card_univ, Vol]; push_cast; rfl
  rw [h1, h2]
  linear_combination -(chr p y * ⟪ak p ψ, cF 0 ψ⟫_ℂ) * s_sqC (d := d) (L := L)

theorem kern_d (hψ : (torus d L U hU).GS N ψ) (p y : Tor d L) :
    ⟪adk p ψ, dF y ψ⟫_ℂ = conj (chr p y) * (s₀ * ((‖adk p ψ‖ ^ 2 : ℝ) : ℂ)) := by
  have h1 : ∀ y, ⟪adk p ψ, dF y ψ⟫_ℂ = conj (chr p y) * ⟪adk p ψ, dF 0 ψ⟫_ℂ := fun y => by
    have := BH.sym_inv _ hψ (sym_trans y) (rel_adk y p) (rel_d _ 0)
    rw [LinearMap.smul_apply, inner_smul_left, show (Equiv.addRight y) (0 : Tor d L) = y from zero_add y, Complex.conj_conj] at this
    rw [← this, ← mul_assoc, chr_conj, one_mul]
  have h2 : ((‖adk p ψ‖ ^ 2 : ℝ) : ℂ) = (Vol d L : ℂ) * (s₀ * ⟪adk p ψ, dF 0 ψ⟫_ℂ) := by
    rw [← inner_self_c]
    conv_lhs => rw [adk, ap, LinearMap.sum_apply, inner_sum]
    have h3 : ∀ x, ⟪(∑ x, wv p x • dF x : Module.End ℂ (Fock (Tor d L))) ψ, (wv p x • dF x : Module.End ℂ (Fock (Tor d L))) ψ⟫_ℂ
        = s₀ * ⟪adk p ψ, dF 0 ψ⟫_ℂ := fun x => by
      rw [LinearMap.smul_apply, inner_smul_right]
      show wv p x * ⟪adk p ψ, dF x ψ⟫_ℂ = _
      rw [h1, wv]
      linear_combination (s₀ * ⟪adk p ψ, dF 0 ψ⟫_ℂ) * chr_conj p x
    simp only [← LinearMap.sum_apply, h3]
    rw [sum_const, nsmul_eq_mul, card_univ, Vol]; push_cast; rfl
  rw [h1, h2]
  linear_combination -(conj (chr p y) * ⟪adk p ψ, dF 0 ψ⟫_ℂ) * s_sqC (d := d) (L := L)

theorem wv_sum (p : Tor d L) : ∑ x, wv p x * conj (wv p x) = 1 := by
  have h : ∀ x, wv p x * conj (wv p x) = s₀ * s₀ := fun x => by
    rw [wv, map_mul, Complex.conj_ofReal]; linear_combination (s₀ * s₀) * chr_conj p x
  simp only [h]
  rw [sum_const, nsmul_eq_mul, card_univ, mul_comm]; exact s_sqC

/-- `⟨a_p a_p^*⟩ = γ_p + 1`. -/
theorem adk_norm (h1 : ‖ψ‖ = 1) (p : Tor d L) : ‖adk p ψ‖ ^ 2 = gam ψ p + 1 := by
  have h : ⟪adk p ψ, adk p ψ⟫_ℂ = ⟪ak p ψ, ak p ψ⟫_ℂ + ⟪ψ, ψ⟫_ℂ := by
    have h0 := LinearMap.congr_fun (cmt_am_ap (wv p) (wv p)) ψ
    rw [wv_sum, one_smul, Module.End.one_apply, cmt_eq, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply] at h0
    have h3 : am (wv p) (ap (wv p) ψ) = ap (wv p) (am (wv p) ψ) + ψ := sub_eq_iff_eq_add'.mp h0
    rw [adk, ak, ap_adj, am_adj, ← inner_add_right, h3]
  rw [inner_self_c, inner_self_c, inner_self_c, h1] at h
  have h2 : ‖adk p ψ‖ ^ 2 = ‖ak p ψ‖ ^ 2 + 1 ^ 2 := by exact_mod_cast h
  rw [h2, gam]; ring

theorem number_sum {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {N : ℕ} {ψ : Fock Λ} (h : ψ ∈ particles Λ N) :
    ∑ x, dF x (cF x ψ) = (N : ℂ) • ψ := by
  rw [particles_eq, mem_iff_Num] at h
  rw [Num, LinearMap.sum_apply] at h
  simpa using h

/-- **The sum rule**: the excitation energies of `a_p^* ψ` and `a_p ψ` add up to `ε_p + 2Uρ - 2d`. -/
theorem sum_rule_p (hψ : (torus d L U hU).GS N ψ) (p : Tor d L) :
    (en (torus d L U hU).H (adk p ψ) - (torus d L U hU).E N * ‖adk p ψ‖ ^ 2)
      + (en (torus d L U hU).H (ak p ψ) - (torus d L U hU).E N * ‖ak p ψ‖ ^ 2) = eps p + 2 * U * (N / Vol d L) - 2 * d := by
  have hV : (Vol d L : ℂ) ≠ 0 := by exact_mod_cast (Vol_pos (d := d) (L := L)).ne'
  rw [adk, ak, BH.sum_rule _ hψ.eig, BH.double_comm]
  have hw : ∀ x, conj (wv p x) * wv p x = s₀ * s₀ := fun x => by
    rw [wv, map_mul, Complex.conj_ofReal]; linear_combination (s₀ * s₀) * chr_conj p x
  have h1 : ∑ x, ∑ y, ((torus d L U hU).t x y : ℂ) * (conj (wv p x) * wv p y) = ((2 * d - eps p : ℝ) : ℂ) := by
    have h2 : ∀ x y, ((torus d L U hU).t x y : ℂ) = (tn x y : ℂ) := fun x y => by
      show (((tn x y : ℕ) : ℝ) : ℂ) = _; push_cast; rfl
    simp only [h2]
    rw [bond_sum (fun x y => conj (wv p x) * wv p y)]
    have h3 : ∀ x (j : Fin d), conj (wv p x) * wv p (x + ev j) + conj (wv p (x + ev j)) * wv p x
        = s₀ * s₀ * ((2 * (chr p (ev j)).re : ℝ) : ℂ) := fun x j => by
      have h4 : ((2 * (chr p (ev j)).re : ℝ) : ℂ) = chr p (ev j) + conj (chr p (ev j)) := (Complex.add_conj _).symm
      rw [h4, wv, wv, chr_add, map_mul, map_mul, map_mul, Complex.conj_ofReal]
      linear_combination (s₀ * s₀ * (chr p (ev j) + conj (chr p (ev j)))) * chr_conj p x
    simp only [h3, ← mul_sum]
    rw [sum_const, nsmul_eq_mul, card_univ, eps_eq, sum_sub_distrib, ← Complex.ofReal_sum]
    have := s_sqC (d := d) (L := L)
    rw [show ((Fintype.card (Tor d L) : ℕ) : ℂ) = (Vol d L : ℂ) by rw [Vol]; push_cast; rfl]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast at this ⊢
    linear_combination (∑ j, 2 * ((chr p (ev j)).re : ℂ)) * this
  have hw0 : ∀ y, ((torus d L U hU).w y : ℂ) = 0 := fun y => by show ((0 : ℝ) : ℂ) = 0; norm_num
  have hu0 : ∀ y, ((torus d L U hU).u y : ℂ) = (U : ℂ) := fun y => rfl
  simp only [hw, hw0, hu0, h1, zero_mul, sum_const_zero, add_zero]
  rw [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, ← smul_sum, LinearMap.smul_apply, LinearMap.sum_apply]
  simp only [Module.End.mul_apply]
  rw [number_sum hψ.mem, smul_smul, ← add_smul, inner_smul_right, inner_self_c, hψ.norm]
  have h5 : s₀ * s₀ = ((1 / Vol d L : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; rw [eq_div_iff Vol_pos.ne']; exact s_sq
  rw [h5]
  have h6 : (-((2 * d - eps p : ℝ) : ℂ) + 2 * (U : ℂ) * ((1 / Vol d L : ℝ) : ℂ) * (N : ℂ)) * (((1 : ℝ) ^ 2 : ℝ) : ℂ)
      = ((eps p + 2 * U * (N / Vol d L) - 2 * d : ℝ) : ℂ) := by push_cast; ring
  rw [h6, Complex.ofReal_re]

end BoseHubbard
