/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.Occupation

/-!
# The infrared bound at every momentum

For the ground state of `N ≥ 1` bosons on `(ℤ/L)^d`, `U > 0`, and every momentum `q ≠ 0`:
`ε_q γ_0 (2γ_q + 1)² ≤ G V (M_q + (γ_q + 1) M_0 / γ_0)`,
with `V = L^d`, `G = ⟨a_x^* a_{x+e_j}⟩`, `M_q = ε_q + 2UN/V - 2d - μ` and any `μ` between `E_N - E_{N-1}` and `E_{N+1} - E_N`. The second-order
inequality is used with `φ_xy = (e^{iq·y} - e^{iq·x})/(2i)` and with a combination of the four product vectors in which a particle leaves or enters
the mode of momentum zero.
-/

namespace BoseHubbard
open Finset Sum
open scoped ComplexConjugate InnerProductSpace

section General
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

theorem ap_mem {w : Λ → ℂ} {N : ℕ} {ψ : Fock Λ} (h : ψ ∈ particles Λ N) : ap w ψ ∈ particles Λ (N + 1) := by
  rw [particles_eq] at h ⊢
  have h1 : Sh (ch (fun _ : Λ => (1 : ℤ))) 1 (ap w) := Sh.sum fun x _ => Sh.smul _ ((sh_d x).congr (by rw [ch_single]))
  have h2 := h1.mem h
  rwa [show (N : ℤ) + 1 = ((N + 1 : ℕ) : ℤ) by push_cast; rfl] at h2
theorem am_mem {w : Λ → ℂ} {N : ℕ} (hN : 1 ≤ N) {ψ : Fock Λ} (h : ψ ∈ particles Λ N) : am w ψ ∈ particles Λ (N - 1) := by
  rw [particles_eq] at h ⊢
  have h1 : Sh (ch (fun _ : Λ => (1 : ℤ))) (-1) (am w) := Sh.sum fun x _ => Sh.smul _ ((sh_c x).congr (by rw [ch_single]))
  have h2 := h1.mem h
  rwa [show (N : ℤ) + -1 = ((N - 1 : ℕ) : ℤ) by push_cast [Nat.cast_sub hN]; ring] at h2
theorem c_mem {N : ℕ} (hN : 1 ≤ N) {ψ : Fock Λ} (h : ψ ∈ particles Λ N) (x : Λ) : cF x ψ ∈ particles Λ (N - 1) := by
  have := am_mem (w := Pi.single x 1) hN h
  have e : am (Pi.single x 1) = (cF x : Module.End ℂ (Fock Λ)) := by
    rw [am, sum_eq_single x]
    · simp
    · intro y _ hy; rw [Pi.single_eq_of_ne hy]; simp
    · simp
  rwa [e] at this
theorem part_orth {a b : ℕ} (hab : a ≠ b) {f g : Fock Λ} (hf : f ∈ particles Λ a) (hg : g ∈ particles Λ b) : ⟪f, g⟫_ℂ = 0 :=
  orth (fun m (h : _ = _) (h' : _ = _) => hab (h.symm.trans h')) hf hg

theorem en_real (M : BH Λ) (X : Fock Λ) : ⟪X, M.H X⟫_ℂ = ((en M.H X : ℝ) : ℂ) := by
  have h : conj ⟪X, M.H X⟫_ℂ = ⟪X, M.H X⟫_ℂ := by rw [inner_conj_symm]; exact Ham_sym M.t_symm adj_d adj_c _ _
  exact (Complex.conj_eq_iff_re.mp h).symm

/-- The energy of a combination of four orthogonal product states. -/
theorem en_four (M : BH Λ) (E : ℝ) {X1 X2 Y1 Y2 : Fock Λ} (c1 c2 : ℝ)
    (a1 : ⟪X1, Y1⟫_ℂ = 0) (a2 : ⟪X1, Y2⟫_ℂ = 0) (a3 : ⟪X2, Y1⟫_ℂ = 0) (a4 : ⟪X2, Y2⟫_ℂ = 0)
    (b1 : ⟪Y1, X1⟫_ℂ = 0) (b2 : ⟪Y2, X1⟫_ℂ = 0) (b3 : ⟪Y1, X2⟫_ℂ = 0) (b4 : ⟪Y2, X2⟫_ℂ = 0)
    (a1' : ⟪X1, M.H Y1⟫_ℂ = 0) (a2' : ⟪X1, M.H Y2⟫_ℂ = 0) (a3' : ⟪X2, M.H Y1⟫_ℂ = 0) (a4' : ⟪X2, M.H Y2⟫_ℂ = 0)
    (b1' : ⟪Y1, M.H X1⟫_ℂ = 0) (b2' : ⟪Y2, M.H X1⟫_ℂ = 0) (b3' : ⟪Y1, M.H X2⟫_ℂ = 0) (b4' : ⟪Y2, M.H X2⟫_ℂ = 0)
    (d1 : ⟪Y1, Y2⟫_ℂ = 0) (d2 : ⟪Y2, Y1⟫_ℂ = 0) (d1' : ⟪Y1, M.H Y2⟫_ℂ = 0) (d2' : ⟪Y2, M.H Y1⟫_ℂ = 0) :
    en M.K ((c1 : ℂ) • (tens X1 Y1 + tens Y1 X1) + (c2 : ℂ) • (tens X2 Y2 + tens Y2 X2))
        - 2 * E * ‖(c1 : ℂ) • (tens X1 Y1 + tens Y1 X1) + (c2 : ℂ) • (tens X2 Y2 + tens Y2 X2)‖ ^ 2
      = 2 * (c1 ^ 2 * ((en M.H X1 - E * ‖X1‖ ^ 2) * ‖Y1‖ ^ 2 + ‖X1‖ ^ 2 * (en M.H Y1 - E * ‖Y1‖ ^ 2))
        + c2 ^ 2 * ((en M.H X2 - E * ‖X2‖ ^ 2) * ‖Y2‖ ^ 2 + ‖X2‖ ^ 2 * (en M.H Y2 - E * ‖Y2‖ ^ 2))) := by
  have ns : ∀ f : Fock Λ, ⟪f, f⟫_ℂ = ((‖f‖ ^ 2 : ℝ) : ℂ) := fun f => by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  set η := (c1 : ℂ) • (tens X1 Y1 + tens Y1 X1) + (c2 : ℂ) • (tens X2 Y2 + tens Y2 X2) with hη
  have h1 : ⟪η, M.K η⟫_ℂ = ((2 * (c1 ^ 2 * (en M.H X1 * ‖Y1‖ ^ 2 + ‖X1‖ ^ 2 * en M.H Y1)
      + c2 ^ 2 * (en M.H X2 * ‖Y2‖ ^ 2 + ‖X2‖ ^ 2 * en M.H Y2)) : ℝ) : ℂ) := by
    simp only [hη, map_add, map_smul, M.K_tens, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, tens_inner,
      a1, a2, a3, a4, b1, b2, b3, b4, a1', a2', a3', a4', b1', b2', b3', b4', d1, d2, d1', d2', ns, en_real, Complex.conj_ofReal,
      mul_zero, zero_mul, add_zero, zero_add]
    push_cast; ring
  have h2 : ⟪η, η⟫_ℂ = ((2 * (c1 ^ 2 * (‖X1‖ ^ 2 * ‖Y1‖ ^ 2) + c2 ^ 2 * (‖X2‖ ^ 2 * ‖Y2‖ ^ 2)) : ℝ) : ℂ) := by
    simp only [hη, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, tens_inner,
      a1, a2, a3, a4, b1, b2, b3, b4, d1, d2, ns, Complex.conj_ofReal, mul_zero, zero_mul, add_zero, zero_add]
    push_cast; ring
  rw [show ⟪η, η⟫_ℂ = ((‖η‖ ^ 2 : ℝ) : ℂ) by rw [inner_self_eq_norm_sq_to_K]; norm_cast] at h2
  have h3 : ‖η‖ ^ 2 = 2 * (c1 ^ 2 * (‖X1‖ ^ 2 * ‖Y1‖ ^ 2) + c2 ^ 2 * (‖X2‖ ^ 2 * ‖Y2‖ ^ 2)) := by exact_mod_cast h2
  rw [en, h1, Complex.ofReal_re, h3]; ring

/-- The last algebraic step. -/
theorem fin_alg {ε V G g0 gq uq u0 vq v0 : ℝ} (hε : 0 < ε) (hg0 : 0 < g0) (hgq : 0 ≤ gq) (h1 : 0 ≤ uq) (h2 : 0 ≤ u0)
    (h3 : 0 ≤ vq) (h4 : 0 ≤ v0)
    (H : ∀ c1 c2 : ℝ, 2 * ε * (c1 * ((gq + 1) * g0) - c2 * ((g0 + 1) * gq))
      - 2 * (c1 ^ 2 * (uq * g0 + (gq + 1) * v0) + c2 ^ 2 * (u0 * gq + (g0 + 1) * vq)) ≤ G * V * ε / 2) :
    ε * g0 * (2 * gq + 1) ^ 2 ≤ G * V * ((uq + vq) + (gq + 1) * ((u0 + v0) / g0)) := by
  set T := g0 * (uq + vq) + (gq + 1) * (u0 + v0) with hT
  have key : ∀ l : ℝ, 0 ≤ (2 * T) * (l * l) + (-(2 * ε * g0 * (2 * gq + 1))) * l + G * V * ε / 2 := by
    intro l
    set r := g0 / (g0 + 1) with hr
    have r1 : r * (g0 + 1) = g0 := div_mul_cancel₀ _ (by positivity)
    have r0 : 0 ≤ r := by positivity
    have r2 : r ≤ 1 := by rw [hr, div_le_one (by positivity)]; linarith
    have h5 := H l (-(l * r))
    have h6 : (-(l * r)) ^ 2 * (u0 * gq + (g0 + 1) * vq) ≤ l ^ 2 * (u0 * (gq + 1) + g0 * vq) := by
      have e : (-(l * r)) ^ 2 * (u0 * gq + (g0 + 1) * vq) = l ^ 2 * (r ^ 2 * (u0 * gq) + r * (r * (g0 + 1)) * vq) := by ring
      rw [e, r1]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (sq_nonneg l)
      · calc r ^ 2 * (u0 * gq) ≤ 1 * (u0 * gq) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
          _ ≤ u0 * (gq + 1) := by nlinarith
      · calc r * g0 * vq ≤ 1 * g0 * vq := by gcongr
          _ = g0 * vq := by ring
    have h7 : -(l * r) * ((g0 + 1) * gq) = -(l * (g0 * gq)) := by linear_combination (-(l * gq)) * r1
    rw [h7] at h5
    rw [hT]; nlinarith
  have h5 := discrim_le_zero key
  rw [discrim] at h5
  have h6 : ε * g0 ^ 2 * (2 * gq + 1) ^ 2 ≤ G * V * T := by
    by_contra h7
    push_neg at h7
    have h8 := mul_lt_mul_of_pos_left h7 hε
    nlinarith
  have h9 : G * V * ((uq + vq) + (gq + 1) * ((u0 + v0) / g0)) = G * V * T / g0 := by rw [hT]; field_simp
  rw [h9, le_div_iff₀ hg0]; nlinarith
end General

variable {d L : ℕ} [NeZero L] {U : ℝ} {hU : 0 ≤ U} {N : ℕ} {ψ : Fock (Tor d L)}
local notation "s₀" => (((Real.sqrt (Vol d L))⁻¹ : ℝ) : ℂ)

/-- `⟨a_x^* a_{x+e_j}⟩` is the same number for all bonds. -/
theorem bond_G (hψ : (torus d L U hU).GS N ψ) (x x' : Tor d L) (j j' : Fin d) :
    ⟪cF x ψ, cF (x + ev j) ψ⟫_ℂ = ⟪cF x' ψ, cF (x' + ev j') ψ⟫_ℂ := by
  have h1 : ∀ (x : Tor d L) j, ⟪cF x ψ, cF (x + ev j) ψ⟫_ℂ = ⟪cF 0 ψ, cF (ev j) ψ⟫_ℂ := fun x j => by
    have := BH.sym_inv _ hψ (sym_trans x) (rel_c _ 0) (rel_c _ (ev j))
    rwa [show (Equiv.addRight x) (0 : Tor d L) = x from zero_add x, show (Equiv.addRight x) (ev j : Tor d L) = x + ev j from add_comm _ _] at this
  have h2 := BH.sym_inv _ hψ (sym_axes (Equiv.swap j j')) (rel_c _ 0) (rel_c _ (ev j'))
  rw [axes_ev, Equiv.symm_swap, Equiv.swap_apply_right, show axes (Equiv.swap j j') (0 : Tor d L) = 0 from rfl] at h2
  rw [h1, h1, h2]

/-- The bond function `φ_{xy} = (e^{iq·y} - e^{iq·x})/(2i)`; on `(x, x+e_j)` it is `sin(q_j/2) e^{iq_j/2} e^{iq·x}`. -/
noncomputable def phq (q x y : Tor d L) : ℂ := -(Complex.I / 2) * (chr q y - chr q x)
theorem phq_anti (q x y : Tor d L) : phq q y x = -phq q x y := by rw [phq, phq]; ring
theorem phq_sq (q x : Tor d L) (j : Fin d) : ‖phq q x (x + ev j)‖ ^ 2 = (2 - 2 * (chr q (ev j)).re) / 4 := by
  have h1 : ‖phq q x (x + ev j)‖ = ‖chr q (ev j) - 1‖ / 2 := by
    rw [phq, chr_add, show -(Complex.I / 2) * (chr q x * chr q (ev j) - chr q x) = -(Complex.I / 2) * (chr q x * (chr q (ev j) - 1)) by ring,
      norm_mul, norm_mul, chr_norm, norm_neg, norm_div, Complex.norm_I]
    norm_num; ring
  have h2 := Complex.normSq_eq_norm_sq (chr q (ev j))
  rw [chr_norm, Complex.normSq_apply] at h2
  rw [h1, div_pow, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  linear_combination (1 / 4 : ℝ) * h2

theorem rhs_eq (hψ : (torus d L U hU).GS N ψ) (q x' : Tor d L) (j' : Fin d) :
    ∑ x, ∑ y, (torus d L U hU).t x y * ‖phq q x y‖ ^ 2 * (⟪cF x ψ, cF y ψ⟫_ℂ).re
      = (⟪cF x' ψ, cF (x' + ev j') ψ⟫_ℂ).re * Vol d L * eps q / 2 := by
  have h1 : ∀ x y, (torus d L U hU).t x y * ‖phq q x y‖ ^ 2 * (⟪cF x ψ, cF y ψ⟫_ℂ).re
      = (tn x y : ℝ) * (‖phq q x y‖ ^ 2 * (⟪cF x ψ, cF y ψ⟫_ℂ).re) := fun x y => mul_assoc _ _ _
  simp only [h1]
  rw [bond_sum (fun x y => ‖phq q x y‖ ^ 2 * (⟪cF x ψ, cF y ψ⟫_ℂ).re)]
  have h2 : ∀ x (j : Fin d), ‖phq q x (x + ev j)‖ ^ 2 * (⟪cF x ψ, cF (x + ev j) ψ⟫_ℂ).re
      + ‖phq q (x + ev j) x‖ ^ 2 * (⟪cF (x + ev j) ψ, cF x ψ⟫_ℂ).re
      = (⟪cF x' ψ, cF (x' + ev j') ψ⟫_ℂ).re / 2 * (2 - 2 * (chr q (ev j)).re) := fun x j => by
    rw [phq_anti q x, norm_neg, phq_sq, ← inner_conj_symm (cF (x + ev j) ψ), Complex.conj_re, bond_G hψ x x' j j']; ring
  simp only [h2, ← mul_sum]
  rw [← eps_eq, sum_const, nsmul_eq_mul, card_univ, Vol]; ring

/-- `-i ∑_{x,y} t_xy φ_xy e^{-ik·x} e^{ip·y}` for `(k,p) = (q,0)` and `(0,-q)`. -/
theorem bsumA (q : Tor d L) : -Complex.I * ∑ x, ∑ y, (tn x y : ℂ) * (phq q x y * (conj (chr q x) * chr 0 y))
    = ((Vol d L * eps q / 2 : ℝ) : ℂ) := by
  rw [bond_sum (fun x y => phq q x y * (conj (chr q x) * chr 0 y)), mul_sum]
  have h : ∀ x (j : Fin d), -Complex.I * (phq q x (x + ev j) * (conj (chr q x) * chr 0 (x + ev j))
      + phq q (x + ev j) x * (conj (chr q (x + ev j)) * chr 0 x)) = (((2 - 2 * (chr q (ev j)).re) / 2 : ℝ) : ℂ) := fun x j => by
    have hc := chr_conj q x
    have hω := chr_conj q (ev j)
    have hre := Complex.add_conj (chr q (ev j))
    rw [phq, phq, chr_add, map_mul, chr_zero, chr_zero]
    push_cast at hre ⊢
    generalize chr q (ev j) = w at *
    generalize chr q x = c at *
    linear_combination ((conj c * c) * (w - 1 + conj w - w * conj w) / 2) * Complex.I_mul_I - (w - 1 + conj w - w * conj w) / 2 * hc
      + (1 / 2 : ℂ) * hω - (1 / 2 : ℂ) * hre
  simp only [mul_sum, h]
  simp only [← Complex.ofReal_sum]
  rw [← sum_div, ← eps_eq, sum_const, nsmul_eq_mul, card_univ, Vol]; congr 1; ring

theorem bsumB (q : Tor d L) : -Complex.I * ∑ x, ∑ y, (tn x y : ℂ) * (phq q x y * (conj (chr 0 x) * chr (-q) y))
    = -((Vol d L * eps q / 2 : ℝ) : ℂ) := by
  rw [bond_sum (fun x y => phq q x y * (conj (chr 0 x) * chr (-q) y)), mul_sum]
  have h : ∀ x (j : Fin d), -Complex.I * (phq q x (x + ev j) * (conj (chr 0 x) * chr (-q) (x + ev j))
      + phq q (x + ev j) x * (conj (chr 0 (x + ev j)) * chr (-q) x)) = ((-((2 - 2 * (chr q (ev j)).re) / 2) : ℝ) : ℂ) := fun x j => by
    have hc := chr_conj q x
    have hω := chr_conj q (ev j)
    have hre := Complex.add_conj (chr q (ev j))
    rw [phq, phq, chr_neg, chr_neg, chr_add, map_mul, chr_zero, chr_zero, map_one]
    push_cast at hre ⊢
    generalize chr q (ev j) = w at *
    generalize chr q x = c at *
    linear_combination ((conj c * c) * (w * conj w - conj w + 1 - w) / 2) * Complex.I_mul_I - (w * conj w - conj w + 1 - w) / 2 * hc
      - (1 / 2 : ℂ) * hω + (1 / 2 : ℂ) * hre
  simp only [mul_sum, h]
  simp only [← Complex.ofReal_sum]
  rw [sum_neg_distrib, ← sum_div, ← eps_eq, sum_const, nsmul_eq_mul, card_univ, Vol, ← Complex.ofReal_neg]; congr 1; ring

/-- The overlap of `(a_k^* ψ) ⊗ (a_p ψ)`, and of the exchanged vector, with `W_φ Ψ`. -/
theorem overlap (hN : 1 ≤ N) (hψ : (torus d L U hU).GS N ψ) (φ : Tor d L → Tor d L → ℂ) (k p : Tor d L) :
    ⟪tens (adk k ψ) (ak p ψ) + tens (ak p ψ) (adk k ψ), (torus d L U hU).W φ (tens ψ ψ)⟫_ℂ
      = 2 * (s₀ * s₀ * ((‖adk k ψ‖ ^ 2 * gam ψ p : ℝ) : ℂ)
        * (-Complex.I * ∑ x, ∑ y, (tn x y : ℂ) * (φ x y * (conj (chr k x) * chr p y)))) := by
  have hX : adk k ψ ∈ particles (Tor d L) (N + 1) := ap_mem hψ.mem
  have hY : ak p ψ ∈ particles (Tor d L) (N - 1) := am_mem hN hψ.mem
  have hJ : ∀ x y, ⟪tens (adk k ψ) (ak p ψ) + tens (ak p ψ) (adk k ψ), Jb x y (tens ψ ψ)⟫_ℂ
      = 2 * (s₀ * s₀ * ((‖adk k ψ‖ ^ 2 * gam ψ p : ℝ) : ℂ)) * (conj (chr k x) * chr p y) := fun x y => by
    have z1 : ⟪adk k ψ, cF y ψ⟫_ℂ = 0 := part_orth (by omega) hX (c_mem hN hψ.mem y)
    rw [Jb_tens, inner_add_left, inner_add_right, inner_add_right, tens_inner, tens_inner, tens_inner, tens_inner, z1,
      kern_c hψ, kern_d hψ]
    push_cast; ring
  simp only [BH.W, LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_right, inner_sum, hJ]
  have ht : ∀ x y, ((torus d L U hU).t x y : ℂ) = (tn x y : ℂ) := fun x y => by
    show (((tn x y : ℕ) : ℝ) : ℂ) = _; push_cast; rfl
  simp only [ht, mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

/-- `γ_0 ≥ ρ`: the zero mode is occupied at least as in a uniform distribution. -/
theorem gam0_ge (hψ : (torus d L U hU).GS N ψ) : N / Vol d L ≤ gam ψ 0 := by
  have h0 : ak 0 ψ = s₀ • ∑ x, cF x ψ := by
    rw [ak, am, LinearMap.sum_apply, smul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [LinearMap.smul_apply, wv, chr_zero, mul_one, Complex.conj_ofReal]
  have hD : Dom 0 ψ := fun m => by rw [map_zero, norm_zero]; exact hψ.nonneg m
  have hD' : ∀ x, Dom 0 (cF x ψ) := fun x => by simpa using maj_c x _ _ hD
  have h1 : ∀ x y, 0 ≤ (⟪cF x ψ, cF y ψ⟫_ℂ).re := fun x y => by simpa using inner_le_of_dom (hD' x) (hD' y)
  have h2 : (N : ℝ) = ∑ x, (⟪cF x ψ, cF x ψ⟫_ℂ).re := by
    have h3 : ∑ x, ⟪cF x ψ, cF x ψ⟫_ℂ = (N : ℂ) := by
      simp only [adj_c]
      rw [← inner_sum, number_sum hψ.mem, inner_smul_right, inner_self_c, hψ.norm]; norm_num
    rw [← Complex.re_sum, h3, Complex.natCast_re]
  have h4 : ‖∑ x, cF x ψ‖ ^ 2 = ∑ x, ∑ y, (⟪cF x ψ, cF y ψ⟫_ℂ).re := by
    have h5 := congrArg Complex.re (inner_self_c (∑ x, cF x ψ))
    rw [Complex.ofReal_re] at h5
    rw [← h5, sum_inner, Complex.re_sum]
    exact sum_congr rfl fun x _ => by rw [inner_sum, Complex.re_sum]
  have h6 : (N : ℝ) ≤ ‖∑ x, cF x ψ‖ ^ 2 := by
    rw [h2, h4]; exact sum_le_sum fun x _ => single_le_sum (f := fun y => (⟪cF x ψ, cF y ψ⟫_ℂ).re) (fun y _ => h1 x y) (mem_univ x)
  have h7 : 0 ≤ (Real.sqrt (Vol d L))⁻¹ := by positivity
  rw [gam, h0, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg h7, div_eq_inv_mul]
  have h8 : (Real.sqrt (Vol d L))⁻¹ ^ 2 = (Vol d L)⁻¹ := by rw [inv_pow, Real.sq_sqrt Vol_pos.le]
  rw [h8]; exact mul_le_mul_of_nonneg_left h6 (inv_nonneg.mpr Vol_pos.le)

/-- **Infrared bound at every momentum.**  Let `ψ` be the ground state of `N ≥ 1` bosons on the torus `(ℤ/L)^d`, `U > 0`,
`γ_p = ⟨a_p^* a_p⟩`, `G = ⟨a_x^* a_{x+e_j}⟩` (any bond), `μ` between `E_N - E_{N-1}` and `E_{N+1} - E_N` and
`M_p = ε_p + 2UN/V - 2d - μ`.  Then `ε_q γ_0 (2γ_q + 1)² ≤ G V (M_q + (γ_q + 1) M_0 / γ_0)` for every `q ≠ 0`. -/
theorem infrared (hUp : 0 < U) (hN : 1 ≤ N) (hψ : (torus d L U hU).GS N ψ) {μ : ℝ}
    (hμ1 : (torus d L U hU).E N - (torus d L U hU).E (N - 1) ≤ μ) (hμ2 : μ ≤ (torus d L U hU).E (N + 1) - (torus d L U hU).E N)
    {q : Tor d L} (hq : q ≠ 0) (x : Tor d L) (j : Fin d) :
    eps q * gam ψ 0 * (2 * gam ψ q + 1) ^ 2 ≤ (⟪cF x ψ, cF (x + ev j) ψ⟫_ℂ).re * Vol d L *
      ((eps q + 2 * U * (N / Vol d L) - 2 * d - μ)
        + (gam ψ q + 1) * ((eps (0 : Tor d L) + 2 * U * (N / Vol d L) - 2 * d - μ) / gam ψ 0)) := by
  set M := torus d L U hU with hM
  have hs : ∀ f g, ⟪M.H f, g⟫_ℂ = ⟪f, M.H g⟫_ℂ := Ham_sym M.t_symm adj_d adj_c
  have hHm : ∀ {a : ℕ} {f}, f ∈ particles (Tor d L) a → M.H f ∈ particles (Tor d L) a := fun {a f} h => (M.inv a).inv f h
  have hX : ∀ k, adk k ψ ∈ particles (Tor d L) (N + 1) := fun k => ap_mem hψ.mem
  have hY : ∀ p, ak p ψ ∈ particles (Tor d L) (N - 1) := fun p => am_mem hN hψ.mem
  have n1 : N + 1 ≠ N - 1 := by omega
  -- the excitation energies
  let u : Tor d L → ℝ := fun p => en M.H (adk p ψ) - M.E N * ‖adk p ψ‖ ^ 2 - μ * ‖adk p ψ‖ ^ 2
  let v : Tor d L → ℝ := fun p => en M.H (ak p ψ) - M.E N * ‖ak p ψ‖ ^ 2 + μ * ‖ak p ψ‖ ^ 2
  have hu0 : ∀ p, 0 ≤ u p := fun p => by
    have h1 := M.E_le (N + 1) _ (hX p)
    have h2 := mul_le_mul_of_nonneg_right hμ2 (sq_nonneg ‖adk p ψ‖)
    show 0 ≤ _ - _ - _; linarith
  have hv0 : ∀ p, 0 ≤ v p := fun p => by
    have h1 := M.E_le (N - 1) _ (hY p)
    have h2 := mul_le_mul_of_nonneg_right hμ1 (sq_nonneg ‖ak p ψ‖)
    show 0 ≤ _ - _ + _; linarith
  have hM' : ∀ p, u p + v p = eps p + 2 * U * (N / Vol d L) - 2 * d - μ := fun p => by
    have h1 := sum_rule_p hψ p
    have h2 := adk_norm hψ.norm p
    show _ - _ - _ + (_ - _ + _) = _
    rw [← h1, h2, gam]; ring
  -- reflection
  have hneg1 : gam ψ (-q) = gam ψ q := by
    have h1 := BH.sym_inv _ hψ sym_neg (rel_neg_ak q) (rel_neg_ak q)
    rw [inner_self_c, inner_self_c] at h1
    exact_mod_cast h1
  have hneg2 : en M.H (ak (-q) ψ) = en M.H (ak q ψ) := by
    have h1 := BH.sym_inv _ hψ sym_neg (X := ak q) (Y := M.H * ak q) (Y' := M.H * ak (-q)) (rel_neg_ak q) (fun f => by
      rw [Module.End.mul_apply, BH.rel_H _ sym_neg, rel_neg_ak]; rfl)
    exact congrArg Complex.re h1
  have hv : v (-q) = v q := by
    show en M.H (ak (-q) ψ) - M.E N * gam ψ (-q) + μ * gam ψ (-q) = en M.H (ak q ψ) - M.E N * gam ψ q + μ * gam ψ q
    rw [hneg1, hneg2]
  have hg0 : 0 < gam ψ 0 := lt_of_lt_of_le (div_pos (by exact_mod_cast hN) Vol_pos) (gam0_ge hψ)
  have hq0 : (0 : Tor d L) ≠ -q := fun h => hq (by rw [← neg_neg q, ← h, neg_zero])
  rw [← hM', ← hM']
  refine fin_alg (eps_pos hq) hg0 (sq_nonneg _) (hu0 q) (hu0 0) (hv0 q) (hv0 0) fun c1 c2 => ?_
  have hΦ : ∀ k p, tens (adk k ψ) (ak p ψ) + tens (ak p ψ) (adk k ψ) ∈ sec (T2 N) := fun k p =>
    (sec (T2 N)).add_mem
      (fun m hm => tens_mem (hX k) (hY p) m fun h => hm (by rw [T2, Set.mem_setOf_eq, h.1, h.2]; omega))
      (fun m hm => tens_mem (hY p) (hX k) m fun h => hm (by rw [T2, Set.mem_setOf_eq, h.1, h.2]; omega))
  have hsec := M.second ⟨0, hUp⟩ hψ (phq_anti q)
    ((sec (T2 N)).add_mem ((sec (T2 N)).smul_mem (c1 : ℂ) (hΦ q 0)) ((sec (T2 N)).smul_mem (c2 : ℂ) (hΦ 0 (-q))))
  rw [rhs_eq hψ q x j, en_four M (M.E N) c1 c2 (part_orth n1 (hX q) (hY 0)) (part_orth n1 (hX q) (hY (-q)))
    (part_orth n1 (hX 0) (hY 0)) (part_orth n1 (hX 0) (hY (-q))) (part_orth n1.symm (hY 0) (hX q)) (part_orth n1.symm (hY (-q)) (hX q))
    (part_orth n1.symm (hY 0) (hX 0)) (part_orth n1.symm (hY (-q)) (hX 0))
    (part_orth n1 (hX q) (hHm (hY 0))) (part_orth n1 (hX q) (hHm (hY (-q)))) (part_orth n1 (hX 0) (hHm (hY 0)))
    (part_orth n1 (hX 0) (hHm (hY (-q)))) (part_orth n1.symm (hY 0) (hHm (hX q))) (part_orth n1.symm (hY (-q)) (hHm (hX q)))
    (part_orth n1.symm (hY 0) (hHm (hX 0))) (part_orth n1.symm (hY (-q)) (hHm (hX 0)))
    (ak_orth hψ hq0).1 (ak_orth hψ hq0.symm).1 (ak_orth hψ hq0).2 (ak_orth hψ hq0.symm).2] at hsec
  have hW : (⟪(c1 : ℂ) • (tens (adk q ψ) (ak 0 ψ) + tens (ak 0 ψ) (adk q ψ))
      + (c2 : ℂ) • (tens (adk 0 ψ) (ak (-q) ψ) + tens (ak (-q) ψ) (adk 0 ψ)), M.W (phq q) (tens ψ ψ)⟫_ℂ).re
      = eps q * (c1 * (‖adk q ψ‖ ^ 2 * gam ψ 0) - c2 * (‖adk 0 ψ‖ ^ 2 * gam ψ (-q))) := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, overlap hN hψ (phq q) q 0, overlap hN hψ (phq q) 0 (-q), bsumA, bsumB, Complex.conj_ofReal, Complex.conj_ofReal]
    have e : (c1 : ℂ) * (2 * (s₀ * s₀ * ((‖adk q ψ‖ ^ 2 * gam ψ 0 : ℝ) : ℂ) * ((Vol d L * eps q / 2 : ℝ) : ℂ)))
        + (c2 : ℂ) * (2 * (s₀ * s₀ * ((‖adk 0 ψ‖ ^ 2 * gam ψ (-q) : ℝ) : ℂ) * -((Vol d L * eps q / 2 : ℝ) : ℂ)))
        = ((eps q * (c1 * (‖adk q ψ‖ ^ 2 * gam ψ 0) - c2 * (‖adk 0 ψ‖ ^ 2 * gam ψ (-q))) : ℝ) : ℂ) := by
      have hs2 := s_sqC (d := d) (L := L)
      push_cast at hs2 ⊢
      linear_combination ((eps q : ℂ) * (c1 * (‖adk q ψ‖ ^ 2 * gam ψ 0) - c2 * (‖adk 0 ψ‖ ^ 2 * gam ψ (-q)))) * hs2
    rw [e, Complex.ofReal_re]
  have f1 : ∀ p, en M.H (adk p ψ) - M.E N * ‖adk p ψ‖ ^ 2 = u p + μ * ‖adk p ψ‖ ^ 2 := fun p => by show _ = _ - _ - _ + _; ring
  have f2 : ∀ p, en M.H (ak p ψ) - M.E N * ‖ak p ψ‖ ^ 2 = v p - μ * ‖ak p ψ‖ ^ 2 := fun p => by show _ = _ - _ + _ - _; ring
  have f3 : ∀ p, ‖ak p ψ‖ ^ 2 = gam ψ p := fun p => rfl
  rw [hW, f1, f1, f2, f2, f3, f3, adk_norm hψ.norm, adk_norm hψ.norm, hv, hneg1] at hsec
  linear_combination hsec

end BoseHubbard
