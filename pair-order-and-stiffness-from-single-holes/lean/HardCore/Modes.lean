/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import HardCore.Comm

/-!
# Hard-core bosons on the torus `(ℤ/L)³`: momentum modes and sum rules

For the ground state `ψ` of `N` bosons and `V = L³`: `ga ψ p = V⁻¹ ‖∑ conj(e^{ip·x}) a_x ψ‖²` is the occupation of the mode `p`, `gc ψ p` the same with
`a*_x`; `G` is `⟨a*_x a_y⟩` for neighbours. Proved: `∑ ga = N`, `∑ cos(p_j) ga = V G`, `ga p ≤ ga 0`, `gc = ga + 1 - 2N/V`, `E_N = -6VG`,
`G ≥ ρ (1 - ρ)`, and the sum of the excitation energies.
-/

namespace BoseHubbard
open Finset
open scoped ComplexConjugate InnerProductSpace

section char
variable {d L : ℕ} [NeZero L]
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
theorem chr_sub (p q x : Tor d L) : chr (q - p) x = conj (chr p x) * chr q x := by
  rw [chr_comm, sub_eq_neg_add, chr_add, chr_neg_right, chr_neg, chr_comm x p, chr_comm x q]
theorem chr_orth (p q : Tor d L) : ∑ x, conj (chr p x) * chr q x = if p = q then (Vol d L : ℂ) else 0 := by
  rw [sum_congr rfl fun x _ => (chr_sub p q x).symm.trans (chr_comm _ _), chr_sum]; exact if_congr (by rw [sub_eq_zero, eq_comm]) rfl rfl
theorem chr_orth' (x z : Tor d L) : ∑ p, conj (chr p x) * chr p z = if x = z then (Vol d L : ℂ) else 0 := by
  have : ∀ p : Tor d L, conj (chr p x) * chr p z = conj (chr x p) * chr z p := fun p => by rw [chr_comm p x, chr_comm p z]
  rw [sum_congr rfl fun p _ => this p]; exact chr_orth x z

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {X Y : Tor d L → E}
theorem pair1 (hK : ∀ z x y, ⟪X (x + z), Y (y + z)⟫_ℂ = ⟪X x, Y y⟫_ℂ) (p y : Tor d L) :
    ⟪∑ x, chr p x • X x, Y y⟫_ℂ = conj (chr p y) * ⟪∑ x, chr p x • X x, Y 0⟫_ℂ := by
  rw [sum_inner, sum_inner, mul_sum, ← Equiv.sum_comp (Equiv.addRight y)]
  refine sum_congr rfl fun x _ => ?_
  have := hK y x 0
  rw [zero_add] at this
  rw [inner_smul_left, inner_smul_left, Equiv.coe_addRight, this, chr_add, map_mul]; ring
theorem pair2 (hK : ∀ z x y, ⟪X (x + z), Y (y + z)⟫_ℂ = ⟪X x, Y y⟫_ℂ) (p q : Tor d L) :
    ⟪∑ x, chr p x • X x, ∑ y, chr q y • Y y⟫_ℂ = if p = q then (Vol d L : ℂ) * ⟪∑ x, chr p x • X x, Y 0⟫_ℂ else 0 := by
  have e : ∀ y, ⟪∑ x, chr p x • X x, chr q y • Y y⟫_ℂ = conj (chr p y) * chr q y * ⟪∑ x, chr p x • X x, Y 0⟫_ℂ := fun y => by
    rw [inner_smul_right, pair1 hK p y]; ring
  rw [inner_sum, sum_congr rfl fun y _ => e y]
  rw [← sum_mul, chr_orth]; split_ifs <;> simp
end char

variable {L : ℕ} [NeZero L]

theorem ev_ne (hL : 3 ≤ L) (j : Fin 3) : (ev j : Tor 3 L) ≠ 0 := fun h => by
  have := congrFun h j
  rw [ev, Pi.single_eq_same, Pi.zero_apply, ← Nat.cast_one, ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd one_pos this; omega
theorem ev_add_ne (hL : 3 ≤ L) (i j : Fin 3) : (ev i + ev j : Tor 3 L) ≠ 0 := fun h => by
  have := congrFun h i
  rw [Pi.add_apply, ev, ev, Pi.single_eq_same, Pi.zero_apply] at this
  by_cases hij : i = j
  · subst hij
    rw [Pi.single_eq_same, one_add_one_eq_two, ← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd two_pos this; omega
  · rw [Pi.single_eq_of_ne hij, add_zero, ← Nat.cast_one, ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd one_pos this; omega
theorem ev_inj (hL : 3 ≤ L) {i j : Fin 3} (h : (ev i : Tor 3 L) = ev j) : i = j := by
  by_contra hij
  have := congrFun h i
  rw [ev, ev, Pi.single_eq_same, Pi.single_eq_of_ne hij, ← Nat.cast_one, ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd one_pos this; omega

/-- Hopping between nearest neighbours of the torus. -/
noncomputable def xy (hL : 3 ≤ L) : HB (Tor 3 L) where
  t x y := (tn x y : ℝ)
  symm := (torus 3 L 0 le_rfl).t_symm
  nonneg x y := Nat.cast_nonneg _
  diag x := by
    rw [tn, Nat.cast_eq_zero]
    refine sum_eq_zero fun j _ => ?_
    rw [if_neg fun h => ev_ne hL j (by simpa using h.symm), add_zero]
  conn := tn_conn

theorem card_tor : Fintype.card (Tor 3 L) = L ^ 3 := by simp [Tor, ZMod.card]

variable {hL : 3 ≤ L} {N : ℕ} (hN : N ≤ Fintype.card (Tor 3 L)) {ψ : Hc (Tor 3 L)} (h : (xy hL).GS N ψ)

/-- Occupation of the mode `p`, for `a` and for `a*`. -/
noncomputable def ga (ψ : Hc (Tor 3 L)) (p : Tor 3 L) : ℝ := ‖Cw (chr p) ψ‖ ^ 2 / Vol 3 L
noncomputable def gc (ψ : Hc (Tor 3 L)) (p : Tor 3 L) : ℝ := ‖Dw (chr p) ψ‖ ^ 2 / Vol 3 L
theorem ga_nonneg (p : Tor 3 L) : 0 ≤ ga ψ p := div_nonneg (sq_nonneg _) Vol_pos.le

theorem Dw_ap {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (w : Λ → ℂ) (f : Hc Λ) : Dw w f = ∑ x, w x • dB x f := by
  simp only [Dw, LinearMap.sum_apply, LinearMap.smul_apply]
theorem Cw_ap (p : Tor 3 L) (f : Hc (Tor 3 L)) : Cw (chr p) f = ∑ x, chr (-p) x • cB x f := by
  simp only [Cw, LinearMap.sum_apply, LinearMap.smul_apply, chr_neg]

section inv
include hN h
theorem inv_c (z x y : Tor 3 L) : ⟪cB (x + z) ψ, cB (y + z) ψ⟫_ℂ = ⟪cB x ψ, cB y ψ⟫_ℂ :=
  (xy hL).sym_inv hN h (π := Equiv.addRight z) (sym_trans (d := 3) (U := 0) (hU := le_rfl) z).t (R_c _ x) (R_c _ y)
theorem inv_d (z x y : Tor 3 L) : ⟪dB (x + z) ψ, dB (y + z) ψ⟫_ℂ = ⟪dB x ψ, dB y ψ⟫_ℂ :=
  (xy hL).sym_inv hN h (π := Equiv.addRight z) (sym_trans (d := 3) (U := 0) (hU := le_rfl) z).t (R_d _ x) (R_d _ y)
theorem inv_cH (z x y : Tor 3 L) : ⟪cB (x + z) ψ, (xy hL).H (cB (y + z) ψ)⟫_ℂ = ⟪cB x ψ, (xy hL).H (cB y ψ)⟫_ℂ :=
  (xy hL).sym_inv hN h (π := Equiv.addRight z) (sym_trans (d := 3) (U := 0) (hU := le_rfl) z).t (R_c _ x)
    (Y' := (xy hL).H * cB (y + z)) (Y := (xy hL).H * cB y) fun f => by
      rw [Module.End.mul_apply, R_H _ (sym_trans (d := 3) (U := 0) (hU := le_rfl) z).t]; exact congrArg _ (R_c _ y f)
theorem inv_dH (z x y : Tor 3 L) : ⟪dB (x + z) ψ, (xy hL).H (dB (y + z) ψ)⟫_ℂ = ⟪dB x ψ, (xy hL).H (dB y ψ)⟫_ℂ :=
  (xy hL).sym_inv hN h (π := Equiv.addRight z) (sym_trans (d := 3) (U := 0) (hU := le_rfl) z).t (R_d _ x)
    (Y' := (xy hL).H * dB (y + z)) (Y := (xy hL).H * dB y) fun f => by
      rw [Module.End.mul_apply, R_H _ (sym_trans (d := 3) (U := 0) (hU := le_rfl) z).t]; exact congrArg _ (R_d _ y f)

theorem Vne : (Vol 3 L : ℂ) ≠ 0 := by exact_mod_cast (Vol_pos (d := 3) (L := L)).ne'

theorem U_U (p q : Tor 3 L) : ⟪Dw (chr p) ψ, Dw (chr q) ψ⟫_ℂ = if p = q then ((Vol 3 L * gc ψ p : ℝ) : ℂ) else 0 := by
  have h1 := pair2 (X := fun x => dB x ψ) (Y := fun x => dB x ψ) (inv_d hN h) p q
  rw [Dw_ap, Dw_ap, h1]
  split_ifs with hpq
  · have h2 := pair2 (X := fun x => dB x ψ) (Y := fun x => dB x ψ) (inv_d hN h) p p
    rw [if_pos rfl, ← Dw_ap] at h2
    rw [← Dw_ap, ← h2, gc, mul_div_cancel₀ _ Vol_pos.ne', inner_self_eq_norm_sq_to_K]; norm_cast
  · rfl
theorem V_V (p q : Tor 3 L) : ⟪Cw (chr p) ψ, Cw (chr q) ψ⟫_ℂ = if p = q then ((Vol 3 L * ga ψ p : ℝ) : ℂ) else 0 := by
  have h1 := pair2 (X := fun x => cB x ψ) (Y := fun x => cB x ψ) (inv_c hN h) (-p) (-q)
  rw [Cw_ap, Cw_ap, h1]
  simp only [neg_inj]
  split_ifs with hpq
  · have h2 := pair2 (X := fun x => cB x ψ) (Y := fun x => cB x ψ) (inv_c hN h) (-p) (-p)
    rw [if_pos rfl, ← Cw_ap] at h2
    rw [← Cw_ap, ← h2, ga, mul_div_cancel₀ _ Vol_pos.ne', inner_self_eq_norm_sq_to_K]; norm_cast
  · rfl
theorem U_d (p y : Tor 3 L) : ⟪Dw (chr p) ψ, dB y ψ⟫_ℂ = conj (chr p y) * (gc ψ p : ℂ) := by
  have h1 := pair1 (X := fun x => dB x ψ) (Y := fun x => dB x ψ) (inv_d hN h) p y
  have h2 := pair2 (X := fun x => dB x ψ) (Y := fun x => dB x ψ) (inv_d hN h) p p
  rw [if_pos rfl, ← Dw_ap, U_U hN h, if_pos rfl, Complex.ofReal_mul] at h2
  rw [← Dw_ap] at h1
  rw [h1, ← mul_left_cancel₀ (Vne hN h) h2]
theorem V_c (p y : Tor 3 L) : ⟪Cw (chr p) ψ, cB y ψ⟫_ℂ = chr p y * (ga ψ p : ℂ) := by
  have h1 := pair1 (X := fun x => cB x ψ) (Y := fun x => cB x ψ) (inv_c hN h) (-p) y
  have h2 := pair2 (X := fun x => cB x ψ) (Y := fun x => cB x ψ) (inv_c hN h) (-p) (-p)
  rw [if_pos rfl, ← Cw_ap, V_V hN h, if_pos rfl, Complex.ofReal_mul] at h2
  rw [← Cw_ap] at h1
  rw [h1, ← mul_left_cancel₀ (Vne hN h) h2, chr_neg, Complex.conj_conj]
theorem U_HU {p q : Tor 3 L} (hpq : p ≠ q) : ⟪Dw (chr p) ψ, (xy hL).H (Dw (chr q) ψ)⟫_ℂ = 0 := by
  have h1 := pair2 (X := fun x => dB x ψ) (Y := fun x => (xy hL).H (dB x ψ)) (inv_dH hN h) p q
  rw [if_neg hpq] at h1
  rw [Dw_ap, Dw_ap, map_sum]; simpa only [map_smul] using h1
theorem V_HV {p q : Tor 3 L} (hpq : p ≠ q) : ⟪Cw (chr p) ψ, (xy hL).H (Cw (chr q) ψ)⟫_ℂ = 0 := by
  have h1 := pair2 (X := fun x => cB x ψ) (Y := fun x => (xy hL).H (cB x ψ)) (inv_cH hN h) (-p) (-q)
  rw [if_neg fun h => hpq (neg_inj.mp h)] at h1
  rw [Cw_ap, Cw_ap, map_sum]; simpa only [map_smul] using h1

/-- **Fourier representation** of `⟨a*_x a_y⟩`. -/
theorem four (x y : Tor 3 L) : (Vol 3 L : ℂ) * ⟪cB x ψ, cB y ψ⟫_ℂ = ∑ p, (ga ψ p : ℂ) * (conj (chr p x) * chr p y) := by
  have h1 : ∀ p, chr p y * (ga ψ p : ℂ) = ∑ z, chr p z * ⟪cB z ψ, cB y ψ⟫_ℂ := fun p => by
    rw [← V_c hN h, Cw_ap, sum_inner]
    exact sum_congr rfl fun z _ => by rw [inner_smul_left, chr_neg, Complex.conj_conj]
  have h2 : ∀ p, (ga ψ p : ℂ) * (conj (chr p x) * chr p y) = ∑ z, conj (chr p x) * chr p z * ⟪cB z ψ, cB y ψ⟫_ℂ := fun p => by
    rw [show (ga ψ p : ℂ) * (conj (chr p x) * chr p y) = conj (chr p x) * (chr p y * (ga ψ p : ℂ)) by ring, h1, mul_sum]
    exact sum_congr rfl fun z _ => by ring
  simp only [h2]
  rw [sum_comm]
  simp only [← sum_mul, chr_orth', ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]

theorem A_real (x y : Tor 3 L) : (⟪cB x ψ, cB y ψ⟫_ℂ).im = 0 ∧ 0 ≤ (⟪cB x ψ, cB y ψ⟫_ℂ).re := by
  have h1 : ∀ x s, (cB x ψ s).im = 0 ∧ 0 ≤ (cB x ψ s).re := fun x s => by
    rw [cB_ap]; split_ifs
    · simp
    · exact h.nonneg _
  rw [hc_inner, Complex.im_sum, Complex.re_sum]
  constructor
  · exact sum_eq_zero fun s _ => by rw [Complex.mul_im, Complex.conj_re, Complex.conj_im, (h1 x s).1, (h1 y s).1]; ring
  · exact sum_nonneg fun s _ => by
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, (h1 x s).1, (h1 y s).1]
      have := mul_nonneg (h1 x s).2 (h1 y s).2; simpa using this

theorem dens (x : Tor 3 L) : ‖cB x ψ‖ ^ 2 = N / Vol 3 L := by
  have h1 : ∀ y, ‖cB y ψ‖ ^ 2 = ‖cB x ψ‖ ^ 2 := fun y => by
    have := inv_c hN h (y - x) x x
    rw [add_sub_cancel] at this
    rw [hc_nsq, hc_nsq, this]
  have h2 := num_norm h.mem h.norm
  simp only [h1] at h2
  rw [sum_const, card_univ, nsmul_eq_mul] at h2
  rw [eq_div_iff Vol_pos.ne', mul_comm]; exact h2

/-- `∑ ga = N`. -/
theorem sum_ga : ∑ p, ga ψ p = N := by
  have h1 := four hN h 0 0
  simp only [chr_zero_right, map_one, mul_one, hc_self] at h1
  have h2 : Vol 3 L * ‖cB (0 : Tor 3 L) ψ‖ ^ 2 = ∑ p, ga ψ p := by exact_mod_cast h1
  rw [← h2, dens hN h, mul_div_cancel₀ _ Vol_pos.ne']
theorem ga_zero : Vol 3 L * ga ψ 0 = ∑ x, ∑ y, (⟪cB x ψ, cB y ψ⟫_ℂ).re := by
  have h1 := V_V hN h 0 0
  rw [if_pos rfl, Cw_ap, neg_zero] at h1
  simp only [chr_zero, one_smul, sum_inner, inner_sum] at h1
  have := congrArg Complex.re h1
  rw [Complex.ofReal_re] at this
  rw [← this, sum_comm, Complex.re_sum]; exact sum_congr rfl fun x _ => by rw [Complex.re_sum]
theorem ga_le (p : Tor 3 L) : ga ψ p ≤ ga ψ 0 := by
  refine le_of_mul_le_mul_left ?_ (Vol_pos (d := 3) (L := L))
  rw [ga_zero hN h]
  have h1 := V_V hN h p p
  rw [if_pos rfl, Cw_ap, sum_inner] at h1
  have h2 := congrArg Complex.re h1
  rw [Complex.ofReal_re, Complex.re_sum] at h2
  rw [← h2]
  refine sum_le_sum fun x _ => ?_
  rw [inner_sum, Complex.re_sum]
  refine sum_le_sum fun y _ => ?_
  have h3 := A_real hN h x y
  rw [inner_smul_left, inner_smul_right]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, norm_mul, RCLike.norm_conj, chr_norm, chr_norm, one_mul, one_mul, ← Complex.abs_re_eq_norm.mpr h3.1, abs_of_nonneg h3.2]

/-- `gc = ga + 1 - 2 N / V`. -/
theorem gc_eq (p : Tor 3 L) : gc ψ p = ga ψ p + (1 - 2 * (N / Vol 3 L)) := by
  have h1 : ∀ x y, ⟪dB x ψ, dB y ψ⟫_ℂ = ⟪cB y ψ, cB x ψ⟫_ℂ + if x = y then ((1 - 2 * (N / Vol 3 L) : ℝ) : ℂ) else 0 := fun x y => by
    split_ifs with hxy
    · subst hxy
      have h2 := congrArg (fun A : Module.End ℂ (Hc (Tor 3 L)) => ⟪ψ, A ψ⟫_ℂ) (anti x)
      simp only [LinearMap.add_apply, Module.End.mul_apply, Module.End.one_apply, inner_add_right, ← hadj, ← hadj',
        hc_self, h.norm] at h2
      rw [hc_self, hc_self]
      have h3 : ‖dB x ψ‖ ^ 2 + ‖cB x ψ‖ ^ 2 = 1 ^ 2 := by exact_mod_cast h2
      rw [dens hN h] at h3
      have h4 : ‖dB x ψ‖ ^ 2 = ‖cB x ψ‖ ^ 2 + (1 - 2 * (N / Vol 3 L)) := by rw [dens hN h]; linarith
      exact_mod_cast h4
    · rw [add_zero, hadj, ← Module.End.mul_apply, cd_comm hxy, Module.End.mul_apply, ← hadj']
  have h2 := U_U hN h p p
  have h3 := V_V hN h p p
  rw [if_pos rfl, Dw_ap, sum_inner] at h2
  rw [if_pos rfl, Cw_ap, sum_inner] at h3
  simp only [inner_sum, inner_smul_left, inner_smul_right, h1, chr_neg, Complex.conj_conj] at h2 h3
  have h4 : ∀ x y, chr p y * (conj (chr p x) * (⟪cB y ψ, cB x ψ⟫_ℂ + if x = y then ((1 - 2 * (N / Vol 3 L) : ℝ) : ℂ) else 0))
      = conj (chr p x) * (chr p y * ⟪cB y ψ, cB x ψ⟫_ℂ) + if x = y then ((1 - 2 * (N / Vol 3 L) : ℝ) : ℂ) else 0 := fun x y => by
    split_ifs with hxy
    · subst hxy; linear_combination ((1 - 2 * (N / Vol 3 L) : ℝ) : ℂ) * chr_conj p x
    · ring
  simp only [h4, sum_add_distrib, sum_ite_eq, mem_univ, if_true] at h2
  rw [sum_comm, sum_const, card_univ, nsmul_eq_mul] at h2
  have h5 : ∑ x, ∑ y, conj (chr p y) * (chr p x * ⟪cB x ψ, cB y ψ⟫_ℂ) = ∑ x, ∑ y, conj (chr p y) * (chr p x * ⟪cB x ψ, cB y ψ⟫_ℂ) := rfl
  rw [h3] at h2
  have h6 : (Vol 3 L : ℂ) = ((Fintype.card (Tor 3 L) : ℕ) : ℂ) := by rw [Vol]; push_cast; rfl
  rw [← h6] at h2
  have h7 : Vol 3 L * ga ψ p + Vol 3 L * (1 - 2 * (N / Vol 3 L)) = Vol 3 L * gc ψ p := by exact_mod_cast h2
  refine mul_left_cancel₀ (Vol_pos (d := 3) (L := L)).ne' ?_
  linarith
end inv
end BoseHubbard
