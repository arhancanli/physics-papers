/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import HardCore.Modes

/-!
# The uniform opposite twist

`Gb ψ = ⟨a*_x a_y⟩` for neighbours; `E_N = -6VG` and `G ≥ ρ (1 - ρ)`. The second-order inequality with the phases `±1` along one axis bounds a weighted sum
over all modes (`twist`), and with the bound for the double commutator one gets `∑_{p ∈ S} w_p a_p³ ≤ (3/4) M V G` (`master`), `w_p = ∑_j sin² p_j`.

The uniform opposite twist, which pairs every mode with itself, is due to K. Misaki.
-/

namespace BoseHubbard
open Finset
open scoped ComplexConjugate InnerProductSpace

variable {L : ℕ} [NeZero L] {hL : 3 ≤ L} {N : ℕ} (hN : N ≤ Fintype.card (Tor 3 L)) {ψ : Hc (Tor 3 L)} (h : (xy hL).GS N ψ)

/-- `⟨a*_x a_y⟩` for neighbours, and `⟨n_x n_y⟩` for neighbours. -/
noncomputable def Gb (ψ : Hc (Tor 3 L)) : ℝ := (⟪cB 0 ψ, cB (ev 0) ψ⟫_ℂ).re
noncomputable def Pb (ψ : Hc (Tor 3 L)) : ℝ := ‖cB 0 (cB (ev 0) ψ)‖ ^ 2
/-- `∑_j cos p_j` and `∑_j sin² p_j`. -/
noncomputable def Cs (p : Tor 3 L) : ℝ := ∑ j, (chr p (ev j)).re
noncomputable def ws (p : Tor 3 L) : ℝ := ∑ j, (chr p (ev j)).im ^ 2

theorem xy_t (x y : Tor 3 L) : (xy hL).t x y = (tn x y : ℝ) := rfl
theorem ax0 (σ : Equiv.Perm (Fin 3)) : axes σ (0 : Tor 3 L) = 0 := rfl

include hN h
theorem bond_c (x : Tor 3 L) (j : Fin 3) : ⟪cB x ψ, cB (x + ev j) ψ⟫_ℂ = (Gb ψ : ℂ) := by
  have h1 := inv_c hN h x 0 (ev j)
  rw [zero_add, add_comm (ev j)] at h1
  have h2 := (xy hL).sym_inv hN h (π := axes (Equiv.swap 0 j)) (sym_axes (d := 3) (U := 0) (hU := le_rfl) _).t (R_c _ 0) (R_c _ (ev 0))
  rw [ax0, axes_ev, Equiv.symm_swap, Equiv.swap_apply_left] at h2
  rw [h1, h2]; exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact (A_real hN h 0 (ev 0)).1)
theorem bond_c' (x : Tor 3 L) (j : Fin 3) : ⟪cB (x + ev j) ψ, cB x ψ⟫_ℂ = (Gb ψ : ℂ) := by
  rw [← inner_conj_symm, bond_c hN h, Complex.conj_ofReal]
theorem bond_n (x : Tor 3 L) (j : Fin 3) : ‖cB x (cB (x + ev j) ψ)‖ ^ 2 = Pb ψ := by
  have e : ∀ (π : Equiv.Perm (Tor 3 L)) (x y : Tor 3 L) (f : Hc (Tor 3 L)), R π ((cB (π x) * cB (π y) : Module.End ℂ _) f) = (cB x * cB y : Module.End ℂ _) (R π f) :=
    fun π x y f => by simp only [Module.End.mul_apply, R_c]
  have h1 := (xy hL).sym_inv hN h (π := Equiv.addRight x) (sym_trans (d := 3) (U := 0) (hU := le_rfl) x).t (e _ 0 (ev j)) (e _ 0 (ev j))
  have h2 := (xy hL).sym_inv hN h (π := axes (Equiv.swap 0 j)) (sym_axes (d := 3) (U := 0) (hU := le_rfl) _).t (e _ 0 (ev 0)) (e _ 0 (ev 0))
  rw [ax0, axes_ev, Equiv.symm_swap, Equiv.swap_apply_left] at h2
  simp only [Equiv.coe_addRight, zero_add, add_comm (ev j) x] at h1
  rw [hc_nsq, Pb, hc_nsq]
  exact congrArg Complex.re (h1.trans h2)

theorem G_nonneg : 0 ≤ Gb ψ := (A_real hN h 0 (ev 0)).2

/-- `∑ cos(p_j) ga = V G`. -/
theorem sum_ga_cos (j : Fin 3) : ∑ p, ga ψ p * (chr p (ev j)).re = Vol 3 L * Gb ψ := by
  have h1 := congrArg Complex.re (four hN h 0 (0 + ev j))
  rw [bond_c hN h, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.re_sum] at h1
  rw [h1]
  refine sum_congr rfl fun p _ => ?_
  rw [Complex.re_ofReal_mul, chr_zero_right, map_one, one_mul, zero_add]
theorem sum_ga_Cs : ∑ p, ga ψ p * Cs p = 3 * (Vol 3 L * Gb ψ) := by
  simp only [Cs, mul_sum]
  rw [sum_comm]
  simp only [sum_ga_cos hN h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

/-- `E_N = - 6 V G`. -/
theorem E_bond : (xy hL).E N = -(6 * (Vol 3 L * Gb ψ)) := by
  have h1 : en (xy hL).H ψ = (xy hL).E N := by rw [en_eig h.eig, h.norm]; ring
  rw [← h1, HB.en_eq]
  have h2 := bond_sum (d := 3) (L := L) (R := ℝ) fun x y => (⟪cB x ψ, cB y ψ⟫_ℂ).re
  simp only [bond_c hN h, bond_c' hN h, Complex.ofReal_re, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  simp only [xy_t]
  rw [h2, Vol]; push_cast; ring

/-- `G ≥ ρ (1 - ρ)`. -/
theorem G_ge (h1 : 1 ≤ N) (h2 : N + 1 ≤ Fintype.card (Tor 3 L)) : N / Vol 3 L * (1 - N / Vol 3 L) ≤ Gb ψ := by
  have a1 := (xy hL).E_unif h1 hN
  have a2 : ∑ x : Tor 3 L, ∑ y, (xy hL).t x y = 6 * Vol 3 L := by
    have := bond_sum (d := 3) (L := L) (R := ℝ) fun _ _ => 1
    simp only [mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    simp only [xy_t]; rw [this, Vol]; push_cast; ring
  rw [a2, E_bond hN h] at a1
  have hV := Vol_pos (d := 3) (L := L)
  have hG := G_nonneg hN h
  rw [Vol] at *
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (Tor 3 L) = n + 2 := ⟨Fintype.card (Tor 3 L) - 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  rw [hn] at a1 hV h2 ⊢
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at a1
  have b1 : ((n + 1 : ℕ) + 1) * (n + 1).choose k = (n + 1 + 1).choose (k + 1) * (k + 1) := Nat.add_one_mul_choose_eq (n + 1) k
  have b2 : n.choose k * (n + 1) = (n + 1).choose k * (n + 1 - k) := Nat.choose_mul_succ_eq n k
  have b3 : ((n + 1 - k : ℕ) : ℝ) = n + 1 - k := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have b4 : (0 : ℝ) < (n + 2).choose (k + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have b1' : ((n : ℝ) + 2) * (n + 1).choose k = (n + 2).choose (k + 1) * (k + 1) := by
    have := congrArg (Nat.cast (R := ℝ)) b1; push_cast at this; linarith
  have b2' : (n.choose k : ℝ) * (n + 1) = (n + 1).choose k * (n + 1 - k) := by
    have := congrArg (Nat.cast (R := ℝ)) b2; push_cast at this; rw [b3] at this; exact this
  push_cast at a1 hV ⊢
  have c1 : (n.choose k : ℝ) ≤ Gb ψ * (n + 2).choose (k + 1) := by
    have : 6 * ((n : ℝ) + 2) * n.choose k ≤ 6 * ((n : ℝ) + 2) * (Gb ψ * (n + 2).choose (k + 1)) := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have c2 : (n.choose k : ℝ) * ((n + 1) * (n + 2)) = (n + 2).choose (k + 1) * ((k + 1) * (n + 1 - k)) := by
    linear_combination ((n : ℝ) + 2) * b2' + ((n : ℝ) + 1 - k) * b1'
  have c3 : ((k : ℝ) + 1) * (n + 1 - k) ≤ Gb ψ * ((n + 1) * (n + 2)) := by
    refine le_of_mul_le_mul_left ?_ b4
    rw [← c2]
    have : (0 : ℝ) ≤ (n + 1) * (n + 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right c1 this]
  have e : ((k : ℝ) + 1) / (n + 2) * (1 - ((k : ℝ) + 1) / (n + 2)) = (k + 1) * (n + 1 - k) / ((n + 2) * (n + 2)) := by
    field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hG (by positivity : (0 : ℝ) ≤ n + 2)]

/-- `⟨Z_x Z_y⟩` for neighbours. -/
theorem ZZ {x y : Tor 3 L} (hxy : x ≠ y) : ⟪ψ, Zz x (Zz y ψ)⟫_ℂ = ((1 - 4 * (N / Vol 3 L) + 4 * ‖cB x (cB y ψ)‖ ^ 2 : ℝ) : ℂ) := by
  have n1 : ∀ x, ⟪ψ, dB x (cB x ψ)⟫_ℂ = ((N / Vol 3 L : ℝ) : ℂ) := fun x => by rw [← hadj', hc_self, dens hN h]
  have n2 : ⟪ψ, dB x (cB x (dB y (cB y ψ)))⟫_ℂ = ((‖cB x (cB y ψ)‖ ^ 2 : ℝ) : ℂ) := by
    have e1 := LinearMap.congr_fun (cd_comm hxy) (cB y ψ)
    have e2 := LinearMap.congr_fun (cc_comm x y) ψ
    simp only [Module.End.mul_apply] at e1 e2
    rw [e1, ← hadj', ← hadj', ← e2, hc_self]
  rw [Zz_eq, Zz_eq]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply, map_sub, map_smul, inner_sub_right,
    inner_smul_right, n1, n2, hc_self, h.norm]
  push_cast; ring

theorem dbl_sum (p : Tor 3 L) : (en (xy hL).H (Dw (chr p) ψ) - (xy hL).E N * ‖Dw (chr p) ψ‖ ^ 2)
      + (en (xy hL).H (Cw (chr p) ψ) - (xy hL).E N * ‖Cw (chr p) ψ‖ ^ 2)
    = Vol 3 L * (12 * Gb ψ - 2 * (1 - 4 * (N / Vol 3 L) + 4 * Pb ψ) * Cs p) := by
  rw [HB.sum_rule _ h.eig]
  have ht : ∀ x u, (((xy hL).t x u : ℝ) : ℂ) = (tn x u : ℂ) := fun x u => by rw [xy_t]; push_cast; rfl
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, inner_sub_right, inner_sum, inner_smul_right,
    ht, chr_conj, mul_one, mul_assoc]
  rw [bond_sum (d := 3) (L := L) (R := ℂ) fun x u => 2 * ⟪ψ, dB x (cB u ψ)⟫_ℂ,
    bond_sum (d := 3) (L := L) (R := ℂ) fun x u => conj (chr p x) * (chr p u * ⟪ψ, Zz x (Zz u ψ)⟫_ℂ)]
  have hne : ∀ (x : Tor 3 L) j, x ≠ x + ev j := fun x j e => ev_ne hL j (by simpa using e.symm)
  have e1 : ∀ (x : Tor 3 L) j, conj (chr p x) * (chr p (x + ev j) * ⟪ψ, Zz x (Zz (x + ev j) ψ)⟫_ℂ)
      + conj (chr p (x + ev j)) * (chr p x * ⟪ψ, Zz (x + ev j) (Zz x ψ)⟫_ℂ)
      = ((2 * (1 - 4 * (N / Vol 3 L) + 4 * Pb ψ) * (chr p (ev j)).re : ℝ) : ℂ) := fun x j => by
    rw [ZZ hN h (hne x j), ZZ hN h (hne x j).symm, ← Module.End.mul_apply (cB (x + ev j)), cc_comm (x + ev j), Module.End.mul_apply,
      bond_n hN h, chr_add, map_mul]
    have h4 : ((2 * (1 - 4 * (N / Vol 3 L) + 4 * Pb ψ) * (chr p (ev j)).re : ℝ) : ℂ)
        = ((1 - 4 * (N / Vol 3 L) + 4 * Pb ψ : ℝ) : ℂ) * (chr p (ev j) + conj (chr p (ev j))) := by rw [Complex.add_conj]; push_cast; ring
    rw [h4]
    linear_combination (((1 - 4 * (N / Vol 3 L) + 4 * Pb ψ : ℝ) : ℂ) * (chr p (ev j) + conj (chr p (ev j)))) * chr_conj p x
  simp only [← hadj', bond_c hN h, bond_c' hN h, e1]
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  simp only [← Complex.ofReal_sum]
  rw [← Complex.ofReal_sub, Complex.ofReal_re, ← mul_sum]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Cs, Vol]; push_cast; ring

/-- The two mean excitation energies per site. -/
noncomputable def Ue (hL : 3 ≤ L) (N : ℕ) (ψ : Hc (Tor 3 L)) (p : Tor 3 L) : ℝ :=
  en (xy hL).H (Dw (chr p) ψ) / Vol 3 L - (xy hL).E N * gc ψ p
noncomputable def De (hL : 3 ≤ L) (N : ℕ) (ψ : Hc (Tor 3 L)) (p : Tor 3 L) : ℝ :=
  en (xy hL).H (Cw (chr p) ψ) / Vol 3 L - (xy hL).E N * ga ψ p

/-- **The twist by `±1` along the axis `e`.** -/
theorem twist (h1 : 1 ≤ N) (e : Fin 3) (γ : Tor 3 L → ℝ) :
    ∑ p, (4 * γ p * (chr p (ev e)).im ^ 2 * (gc ψ p * ga ψ p)
      - γ p ^ 2 * (chr p (ev e)).im ^ 2 * (Ue hL N ψ p * ga ψ p + De hL N ψ p * gc ψ p)) ≤ Vol 3 L * Gb ψ := by
  have hV := Vol_pos (d := 3) (L := L)
  have hVc : (Vol 3 L : ℂ) ≠ 0 := by exact_mod_cast hV.ne'
  let φ : Tor 3 L → Tor 3 L → ℝ := fun x y => (if y = x + ev e then 1 else 0) - if x = y + ev e then 1 else 0
  let κ : Tor 3 L → ℝ := fun p => γ p * (chr p (ev e)).im / Vol 3 L
  have f1 : ∀ (x : Tor 3 L) j, φ x (x + ev j) = if j = e then 1 else 0 := fun x j => by
    show (if x + ev j = x + ev e then (1 : ℝ) else 0) - (if x = x + ev j + ev e then 1 else 0) = _
    rw [if_neg (c := x = x + ev j + ev e) fun h => ev_add_ne hL j e (by rw [add_assoc] at h; simpa using h.symm), sub_zero]
    exact if_congr (by rw [add_right_inj]; exact ⟨ev_inj hL, fun h => by rw [h]⟩) rfl rfl
  have f0 : ∀ x y, φ y x = -φ x y := fun x y => by show _ - _ = -(_ - _); ring
  have f2 : ∀ (x : Tor 3 L) j, φ (x + ev j) x = -if j = e then 1 else 0 := fun x j => by rw [f0, f1]
  have hs := (xy hL).second hN h1 h (φ := φ) f0 (fun p => (κ p : ℂ) • Dw (chr p) ψ) (fun p => Cw (chr p) ψ)
    (fun p => (hs _ _).smul_mem _ (Dw_mem h.mem _)) (fun p => Cw_mem h1 h.mem _)
  -- the first-order term
  have l1 : ∀ p : Tor 3 L, -Complex.I * ∑ x, ∑ y, (((xy hL).t x y * φ x y : ℝ) : ℂ) * (⟪cB x ((κ p : ℂ) • Dw (chr p) ψ), ψ⟫_ℂ * ⟪Cw (chr p) ψ, cB y ψ⟫_ℂ)
      = ((2 * γ p * (chr p (ev e)).im ^ 2 * (gc ψ p * ga ψ p) : ℝ) : ℂ) := fun p => by
    have a1 : ∀ x y, (((xy hL).t x y * φ x y : ℝ) : ℂ) * (⟪cB x ((κ p : ℂ) • Dw (chr p) ψ), ψ⟫_ℂ * ⟪Cw (chr p) ψ, cB y ψ⟫_ℂ)
        = (tn x y : ℂ) * ((φ x y : ℂ) * ((κ p * gc ψ p * ga ψ p : ℝ) : ℂ) * (conj (chr p x) * chr p y)) := fun x y => by
      rw [hadj', inner_smul_left, Complex.conj_ofReal, U_d hN h, V_c hN h, xy_t]; push_cast; ring
    simp only [a1]
    rw [bond_sum (d := 3) (L := L) (R := ℂ) fun x y => (φ x y : ℂ) * ((κ p * gc ψ p * ga ψ p : ℝ) : ℂ) * (conj (chr p x) * chr p y)]
    have a2 : ∀ (x : Tor 3 L) j, (φ x (x + ev j) : ℂ) * ((κ p * gc ψ p * ga ψ p : ℝ) : ℂ) * (conj (chr p x) * chr p (x + ev j))
        + (φ (x + ev j) x : ℂ) * ((κ p * gc ψ p * ga ψ p : ℝ) : ℂ) * (conj (chr p (x + ev j)) * chr p x)
        = if j = e then ((κ p * gc ψ p * ga ψ p : ℝ) : ℂ) * (chr p (ev e) - conj (chr p (ev e))) else 0 := fun x j => by
      rw [f1, f2, chr_add, map_mul]
      split_ifs with hj
      · subst hj; push_cast
        linear_combination ((κ p : ℂ) * gc ψ p * ga ψ p * (chr p (ev j) - conj (chr p (ev j)))) * chr_conj p x
      · push_cast; ring
    simp only [a2, sum_ite_eq', mem_univ, if_true]
    rw [sum_const, card_univ, nsmul_eq_mul, Complex.sub_conj]
    have a3 : ((Fintype.card (Tor 3 L) : ℕ) : ℂ) = (Vol 3 L : ℂ) := by rw [Vol]; push_cast; rfl
    have a4 : (Vol 3 L : ℂ) * κ p = γ p * (chr p (ev e)).im := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1; show Vol 3 L * (γ p * (chr p (ev e)).im / Vol 3 L) = _; field_simp
    rw [a3]; push_cast
    linear_combination (-2 * Complex.I ^ 2 * gc ψ p * ga ψ p * (chr p (ev e)).im) * a4
      - 2 * γ p * (chr p (ev e)).im ^ 2 * gc ψ p * ga ψ p * Complex.I_sq
  -- the second-order term
  have l2 : ∀ p, ∑ q, (⟪(κ p : ℂ) • Dw (chr p) ψ, (xy hL).H ((κ q : ℂ) • Dw (chr q) ψ)⟫_ℂ * ⟪Cw (chr p) ψ, Cw (chr q) ψ⟫_ℂ
      + ⟪(κ p : ℂ) • Dw (chr p) ψ, (κ q : ℂ) • Dw (chr q) ψ⟫_ℂ * ⟪Cw (chr p) ψ, (xy hL).H (Cw (chr q) ψ)⟫_ℂ
      - ((2 * (xy hL).E N : ℝ) : ℂ) * (⟪(κ p : ℂ) • Dw (chr p) ψ, (κ q : ℂ) • Dw (chr q) ψ⟫_ℂ * ⟪Cw (chr p) ψ, Cw (chr q) ψ⟫_ℂ))
      = ⟪(κ p : ℂ) • Dw (chr p) ψ, (xy hL).H ((κ p : ℂ) • Dw (chr p) ψ)⟫_ℂ * ((Vol 3 L * ga ψ p : ℝ) : ℂ)
      + ((κ p ^ 2 * (Vol 3 L * gc ψ p) : ℝ) : ℂ) * ⟪Cw (chr p) ψ, (xy hL).H (Cw (chr p) ψ)⟫_ℂ
      - ((2 * (xy hL).E N : ℝ) : ℂ) * (((κ p ^ 2 * (Vol 3 L * gc ψ p) : ℝ) : ℂ) * ((Vol 3 L * ga ψ p : ℝ) : ℂ)) := fun p => by
    have b1 : ⟪(κ p : ℂ) • Dw (chr p) ψ, (κ p : ℂ) • Dw (chr p) ψ⟫_ℂ = ((κ p ^ 2 * (Vol 3 L * gc ψ p) : ℝ) : ℂ) := by
      rw [inner_smul_left, inner_smul_right, U_U hN h, if_pos rfl, Complex.conj_ofReal]; push_cast; ring
    rw [sum_eq_single p]
    · rw [b1, V_V hN h, if_pos rfl]
    · intro q _ hq
      rw [map_smul, inner_smul_right, inner_smul_left, U_HU hN h hq.symm, V_HV hN h hq.symm, V_V hN h, if_neg hq.symm]; ring
    · simp
  have l3 : ∀ p, (⟪(κ p : ℂ) • Dw (chr p) ψ, (xy hL).H ((κ p : ℂ) • Dw (chr p) ψ)⟫_ℂ * ((Vol 3 L * ga ψ p : ℝ) : ℂ)
      + ((κ p ^ 2 * (Vol 3 L * gc ψ p) : ℝ) : ℂ) * ⟪Cw (chr p) ψ, (xy hL).H (Cw (chr p) ψ)⟫_ℂ
      - ((2 * (xy hL).E N : ℝ) : ℂ) * (((κ p ^ 2 * (Vol 3 L * gc ψ p) : ℝ) : ℂ) * ((Vol 3 L * ga ψ p : ℝ) : ℂ))).re
      = γ p ^ 2 * (chr p (ev e)).im ^ 2 * (Ue hL N ψ p * ga ψ p + De hL N ψ p * gc ψ p) := fun p => by
    have b2 : (⟪(κ p : ℂ) • Dw (chr p) ψ, (xy hL).H ((κ p : ℂ) • Dw (chr p) ψ)⟫_ℂ).re = κ p ^ 2 * en (xy hL).H (Dw (chr p) ψ) := by
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.re_ofReal_mul, en]; ring
    have b3 : κ p * Vol 3 L = γ p * (chr p (ev e)).im := by show γ p * (chr p (ev e)).im / Vol 3 L * Vol 3 L = _; field_simp
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.sub_re, Complex.add_re, Complex.re_mul_ofReal, Complex.re_ofReal_mul, Complex.ofReal_re, b2,
      ← en, ← mul_pow, ← b3, Ue, De]
    have hV' := hV.ne'
    field_simp
    ring
  simp only [l1, l2] at hs
  rw [Complex.re_sum, Complex.re_sum] at hs
  simp only [l3, Complex.ofReal_re] at hs
  have r1 : ∑ x, ∑ y, (xy hL).t x y * φ x y ^ 2 * (⟪cB x ψ, cB y ψ⟫_ℂ).re = 2 * (Vol 3 L * Gb ψ) := by
    have := bond_sum (d := 3) (L := L) (R := ℝ) fun x y => φ x y ^ 2 * (⟪cB x ψ, cB y ψ⟫_ℂ).re
    simp only [xy_t, mul_assoc]
    rw [this]
    have a2 : ∀ (x : Tor 3 L) j, φ x (x + ev j) ^ 2 * (⟪cB x ψ, cB (x + ev j) ψ⟫_ℂ).re + φ (x + ev j) x ^ 2 * (⟪cB (x + ev j) ψ, cB x ψ⟫_ℂ).re
        = if j = e then 2 * Gb ψ else 0 := fun x j => by
      rw [f1, f2, bond_c hN h, bond_c' hN h, Complex.ofReal_re]; split_ifs <;> ring
    simp only [a2, sum_ite_eq', mem_univ, if_true]
    rw [sum_const, card_univ, nsmul_eq_mul, Vol]; ring
  rw [r1] at hs
  rw [sum_sub_distrib]
  have r2 : ∑ p, 4 * γ p * (chr p (ev e)).im ^ 2 * (gc ψ p * ga ψ p) = 2 * ∑ p, 2 * γ p * (chr p (ev e)).im ^ 2 * (gc ψ p * ga ψ p) := by
    rw [mul_sum]; exact sum_congr rfl fun p _ => by ring
  rw [r2]; linarith

/-- The mean excitation energy of the trial state of the mode `p`. -/
theorem exc_le (h1 : 1 ≤ N) (h2 : 2 * N ≤ Fintype.card (Tor 3 L)) (p : Tor 3 L) (hC : 0 ≤ Cs p) :
    Ue hL N ψ p * ga ψ p + De hL N ψ p * gc ψ p
      ≤ (12 * Gb ψ - 2 * Cs p * ((1 - 2 * (N / Vol 3 L)) ^ 2 - 4 * Gb ψ ^ 2) + 6 * (1 - 2 * (N / Vol 3 L)) * (Gb ψ / (N / Vol 3 L))) * gc ψ p := by
  have hV := Vol_pos (d := 3) (L := L)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast h1
  have hr : (0 : ℝ) ≤ 1 - 2 * (N / Vol 3 L) := by
    rw [sub_nonneg, mul_div_assoc', div_le_one hV, Vol]; exact_mod_cast h2
  have hc := gc_eq hN h p
  have ha := ga_nonneg (ψ := ψ) p
  have hcard : N + 1 ≤ Fintype.card (Tor 3 L) := by omega
  have s1 : Ue hL N ψ p + De hL N ψ p = 12 * Gb ψ - 2 * (1 - 4 * (N / Vol 3 L) + 4 * Pb ψ) * Cs p := by
    have := dbl_sum hN h p
    have hV' := hV.ne'
    refine mul_left_cancel₀ hV' ?_
    rw [← this, Ue, De, gc, ga]; field_simp
  have s2 : ((xy hL).E (N + 1) - (xy hL).E N) * gc ψ p ≤ Ue hL N ψ p := by
    have := (xy hL).E_le hcard _ (Dw_mem h.mem (chr p))
    rw [Ue, sub_mul, sub_le_sub_iff_right, gc, mul_div_assoc', div_le_div_iff_of_pos_right hV]; exact this
  have s3 := (xy hL).convex h1 hcard
  have s4 := (xy hL).chem h1 hN h
  rw [E_bond hN h] at s4
  set μ := (xy hL).E N - (xy hL).E (N - 1) with hμ
  have s4' : -(6 * (Vol 3 L * Gb ψ)) ≤ N * μ := by rw [hμ, E_bond hN h]; exact s4
  have s5 : -μ ≤ 6 * (Gb ψ / (N / Vol 3 L)) := by
    rw [show 6 * (Gb ψ / (N / Vol 3 L)) = 6 * (Vol 3 L * Gb ψ) / N by field_simp, le_div_iff₀ hN0]; linarith
  have s6 : (1 - 2 * (N / Vol 3 L)) ^ 2 - 4 * Gb ψ ^ 2 ≤ 1 - 4 * (N / Vol 3 L) + 4 * Pb ψ := by
    have := (xy hL).corr hN h (x := 0) (y := 0 + ev 0) (fun e => ev_ne hL 0 (by simpa using e.symm))
    rw [bond_n hN h, dens hN h, dens hN h, bond_c hN h, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
    nlinarith
  have hc0 : 0 ≤ gc ψ p := by rw [hc]; linarith
  have t1 : 0 ≤ Ue hL N ψ p - μ * gc ψ p := by
    have : μ * gc ψ p ≤ ((xy hL).E (N + 1) - (xy hL).E N) * gc ψ p := mul_le_mul_of_nonneg_right (by rw [hμ]; linarith) hc0
    linarith
  have t2 : Ue hL N ψ p * ga ψ p + De hL N ψ p * gc ψ p ≤ (Ue hL N ψ p + De hL N ψ p - μ * (gc ψ p - ga ψ p)) * gc ψ p := by
    nlinarith [mul_nonneg t1 (by rw [hc]; linarith : 0 ≤ gc ψ p - ga ψ p)]
  refine t2.trans (mul_le_mul_of_nonneg_right ?_ hc0)
  rw [s1, show gc ψ p - ga ψ p = 1 - 2 * (N / Vol 3 L) by rw [hc]; ring]
  have t3 := mul_le_mul_of_nonneg_right s5 hr
  have t4 := mul_le_mul_of_nonneg_left s6 hC
  linarith

/-- **The weighted sum of the cubes of the occupations.** -/
theorem master (h1 : 1 ≤ N) (h2 : 2 * N ≤ Fintype.card (Tor 3 L)) (S : Finset (Tor 3 L)) {Mb : ℝ} (hM : 0 < Mb)
    (hS : ∀ p ∈ S, 0 ≤ Cs p ∧ 12 * Gb ψ - 2 * Cs p * ((1 - 2 * (N / Vol 3 L)) ^ 2 - 4 * Gb ψ ^ 2)
      + 6 * (1 - 2 * (N / Vol 3 L)) * (Gb ψ / (N / Vol 3 L)) ≤ Mb) :
    ∑ p ∈ S, ws p * ga ψ p ^ 3 ≤ 3 / 4 * Mb * (Vol 3 L * Gb ψ) := by
  classical
  have hr : (0 : ℝ) ≤ 1 - 2 * (N / Vol 3 L) := by
    rw [sub_nonneg, mul_div_assoc', div_le_one Vol_pos, Vol]; exact_mod_cast h2
  have key : ∀ e : Fin 3, ∑ p ∈ S, 4 / Mb * ((chr p (ev e)).im ^ 2 * ga ψ p ^ 3) ≤ Vol 3 L * Gb ψ := fun e => by
    refine le_trans ?_ (twist hN h h1 e fun p => if p ∈ S then 2 * ga ψ p / Mb else 0)
    rw [← sum_filter_add_sum_filter_not univ (fun p => p ∈ S)]
    have z : ∑ p ∈ univ.filter (fun p => p ∉ S), (4 * (if p ∈ S then 2 * ga ψ p / Mb else 0) * (chr p (ev e)).im ^ 2 * (gc ψ p * ga ψ p)
        - (if p ∈ S then 2 * ga ψ p / Mb else 0) ^ 2 * (chr p (ev e)).im ^ 2 * (Ue hL N ψ p * ga ψ p + De hL N ψ p * gc ψ p)) = 0 :=
      sum_eq_zero fun p hp => by rw [if_neg (mem_filter.mp hp).2]; ring
    rw [z, add_zero, filter_mem_eq_inter, univ_inter]
    refine sum_le_sum fun p hp => ?_
    rw [if_pos hp]
    have ha := ga_nonneg (ψ := ψ) p
    have hc := gc_eq hN h p
    have q := (exc_le hN h h1 h2 p (hS p hp).1).trans (mul_le_mul_of_nonneg_right (hS p hp).2 (by rw [hc]; linarith))
    have hs := sq_nonneg (chr p (ev e)).im
    have q2 : (2 * ga ψ p / Mb) ^ 2 * (chr p (ev e)).im ^ 2 * (Ue hL N ψ p * ga ψ p + De hL N ψ p * gc ψ p)
        ≤ (2 * ga ψ p / Mb) ^ 2 * (chr p (ev e)).im ^ 2 * (Mb * gc ψ p) := mul_le_mul_of_nonneg_left q (by positivity)
    have q3 : (2 * ga ψ p / Mb) ^ 2 * (chr p (ev e)).im ^ 2 * (Mb * gc ψ p) = 4 / Mb * ((chr p (ev e)).im ^ 2 * ga ψ p ^ 2 * gc ψ p) := by
      field_simp; ring
    have q4 : 4 * (2 * ga ψ p / Mb) * (chr p (ev e)).im ^ 2 * (gc ψ p * ga ψ p) = 8 / Mb * ((chr p (ev e)).im ^ 2 * ga ψ p ^ 2 * gc ψ p) := by
      field_simp; ring
    have q5 : 4 / Mb * ((chr p (ev e)).im ^ 2 * ga ψ p ^ 3) ≤ 4 / Mb * ((chr p (ev e)).im ^ 2 * ga ψ p ^ 2 * gc ψ p) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : ga ψ p ≤ gc ψ p := by rw [hc]; linarith
      nlinarith [mul_nonneg (mul_nonneg hs (sq_nonneg (ga ψ p))) (sub_nonneg.mpr this)]
    rw [q4]; rw [q3] at q2
    have q6 : 8 / Mb * ((chr p (ev e)).im ^ 2 * ga ψ p ^ 2 * gc ψ p) = 2 * (4 / Mb * ((chr p (ev e)).im ^ 2 * ga ψ p ^ 2 * gc ψ p)) := by ring
    linarith
  have h3 := sum_le_sum fun e (_ : e ∈ (univ : Finset (Fin 3))) => key e
  rw [sum_comm] at h3
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have h4 : ∑ p ∈ S, ∑ e : Fin 3, 4 / Mb * ((chr p (ev e)).im ^ 2 * ga ψ p ^ 3) = 4 / Mb * ∑ p ∈ S, ws p * ga ψ p ^ 3 := by
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [← mul_sum, ws, sum_mul]
  rw [h4, div_mul_eq_mul_div, div_le_iff₀ hM] at h3
  push_cast at h3; linarith
end BoseHubbard
