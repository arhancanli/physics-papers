/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Measurement.State

/-!
# The basic inequality with explicit errors, all of them weighted with `W`
-/

open Matrix Finset Filter Topology
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace EM
open EF

variable {n Λ U : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype Λ] [Fintype U] {a t : U → Λ → ℂ} {S P : Λ → Matrix n n ℂ}

omit [Nonempty n] in
theorem Spin.norm_S (hS : Spin S P) (x : Λ) : ‖S x‖ ≤ 1 := norm_le_of_ev zero_le_one fun φ => by
  have h1 := ev_sq_nonneg φ (S x)ᴴ
  have h2 := ev_sq_nonneg φ (1 - P x)
  rw [conjTranspose_conjTranspose] at h1
  rw [hS.QH, hS.QQ, ← hS.anti x, ev_sub, ev_add, Complex.sub_re, Complex.add_re] at h2
  rw [← ev_sq, one_pow, one_mul]; linarith
omit [Nonempty n] in
theorem Spin.norm_SH (hS : Spin S P) (x : Λ) : ‖(S x)ᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hS.norm_S x

omit [Nonempty n] in
theorem Spin.fl_Q (hS : Spin S P) (s : ℝ) (x : Λ) : fl (Gen a S) s (1 - P x) = 1 - P x := by
  have h := fl_eigen (L := Gen a S) (v := 1 - P x) (c := 0) (by rw [hS.Gen_Q, zero_smul]) s
  rwa [mul_zero, Real.exp_zero, one_smul] at h

/-- The error of one block in a state. -/
theorem err_one (hS : Spin S P) (hb : Bi a t) (hb' : ∀ x, ∑ m, t m x * a m x = 1 / 2) {τ θ : ℝ} (hτ : 0 ≤ τ) (hθ : 0 ≤ θ) {ψ : n → ℂ} (h1 : (ev ψ 1).re = 1)
    {x : Λ} {X1 X2 R2 : Matrix n n ℂ} {c e r : ℝ} (hc : 0 < c) (he : 0 < e) (hr : 0 < r) (n1 : ‖X1‖ ≤ c) (n2 : ‖X2‖ ≤ c) (n3 : ‖R2‖ ≤ e) (hq : (ev ψ (1 - P x)).re ≤ r ^ 2) :
    -(4 * c * r + 4 * e) ≤ (ev ψ (fl (Gen a S) τ (fl (Gen a S) θ ((1 - P x) * X1 + X2 * (1 - P x) + R2) * (S x)ᴴ + (S x)ᴴ * fl (Gen a S) θ ((1 - P x) * X1 + X2 * (1 - P x) + R2)))).re := by
  have qh := hS.QH x
  have e1 : fl (Gen a S) θ ((1 - P x) * X1 + X2 * (1 - P x) + R2) = (1 - P x) * fl (Gen a S) θ X1 + fl (Gen a S) θ X2 * (1 - P x) + fl (Gen a S) θ R2 := by
    rw [map_add, map_add, fl_mulL θ (hS.QS x) (hS.QSH x), fl_mulR θ qh (hS.QS x) (hS.QSH x)]
  obtain ⟨A, hA⟩ : ∃ A, A = fl (Gen a S) θ X1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = fl (Gen a S) θ X2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = fl (Gen a S) θ R2 := ⟨_, rfl⟩
  have nA : ‖A‖ ≤ 2 * c := hA ▸ fl_norm hb hb' hθ hc n1
  have nB : ‖B‖ ≤ 2 * c := hB ▸ fl_norm hb hb' hθ hc n2
  have nD : ‖D‖ ≤ 2 * e := hD ▸ fl_norm hb hb' hθ he n3
  have sH := hS.norm_SH x
  have m1 : ∀ {X Y : Matrix n n ℂ} {k l : ℝ}, 0 ≤ k → ‖X‖ ≤ k → ‖Y‖ ≤ l → ‖X * Y‖ ≤ k * l := fun {X Y k l} hk hX hY =>
    (norm_mul_le X Y).trans (mul_le_mul hX hY (norm_nonneg _) hk)
  rw [e1, ← hA, ← hB, ← hD]
  have e2 : ((1 - P x) * A + B * (1 - P x) + D) * (S x)ᴴ + (S x)ᴴ * ((1 - P x) * A + B * (1 - P x) + D)
      = (1 - P x) * (A * (S x)ᴴ) + ((1 - P x) * ((S x)ᴴ * B)ᴴ)ᴴ + (D * (S x)ᴴ + (S x)ᴴ * D) := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, qh]
    simp only [add_mul, mul_add, mul_assoc, hS.Q0H, mul_zero]
    rw [← mul_assoc (S x)ᴴ (1 - P x) A, hS.Q1H, zero_mul]; abel
  have hq' : (ev ψ (fl (Gen a S) τ (1 - P x))).re ≤ r ^ 2 := by rw [hS.fl_Q]; exact hq
  have b1 := st_small (S := S) hb hb' hτ h1 qh (hS.QQ x) hr (show 0 < 2 * c * 1 by linarith) hq' (m1 (by linarith) nA sH)
  have b2 := st_small (S := S) hb hb' hτ h1 qh (hS.QQ x) (B := ((S x)ᴴ * B)ᴴ) hr (show 0 < 1 * (2 * c) by linarith) hq'
    (by rw [Matrix.l2_opNorm_conjTranspose]; exact m1 zero_le_one sH nB)
  have b3 := st_norm (S := S) hb hb' hτ h1 (X := -(D * (S x)ᴴ + (S x)ᴴ * D)) (K := 4 * e) (by
    rw [norm_neg]; refine (norm_add_le _ _).trans ?_
    linarith [m1 (by linarith) nD sH, m1 zero_le_one sH nD])
  rw [map_neg, ev_neg, Complex.neg_re] at b3
  rw [e2, map_add, map_add, fl_H, ev_add, ev_add, ev_H, Complex.add_re, Complex.add_re, Complex.conj_re]
  linarith

/-- **The basic inequality with its errors.**  `γ_x = Γ_xx`; `ν = 2 ∑_m ⟨t_m, Z t_m⟩` is the noise; `ρ_s(u₀) = ⟨ψ, e^{s Gen} u₀ ψ⟩`. -/
theorem basic_err [DecidableEq Λ] (hS : Spin S P) (hb : Bi a t) (hb' : ∀ x, ∑ m, t m x * a m x = 1 / 2) {Z : Matrix Λ Λ ℂ} (hZ : Z.PosSemidef) {W : Λ → ℝ} (hW : ∀ x, 0 ≤ W x)
    {b : ℝ} (hb0 : 0 ≤ b) (hZW : ((diagonal fun x => ((b * W x : ℝ) : ℂ)) - Z).PosSemidef) {X1 X2 R2 : Λ → Matrix n n ℂ} {c e r : ℝ} (hc : 0 < c) (he : 0 < e) (hr : 0 < r) (hr1 : r ≤ 1)
    (n1 : ∀ x, ‖X1 x‖ ≤ c) (n2 : ∀ x, ‖X2 x‖ ≤ c) (n3 : ∀ x, ‖R2 x‖ ≤ e) {u0 : Matrix n n ℂ}
    (h0 : ((u0, fun x => ((-(W x / 2) : ℝ) : ℂ) • (S x + ((1 - P x) * X1 x + X2 x * (1 - P x) + R2 x)), 1) : Tr n Λ) ∈ Cone (n := n) Z)
    {ψ : n → ℂ} (h1 : (ev ψ 1).re = 1) (hq : ∀ x, (ev ψ (1 - P x)).re ≤ r ^ 2) {s : ℝ} (hs : 0 ≤ s) :
    (1 / 2 * ∑ x, W x * (Real.exp (-((Gam a x x).re / 2 * s)) * (1 - r ^ 2) - (4 * c * r + 4 * e)) - s * (b * ∑ x, W x) - 2 * ∑ m, (ev (t m) Z).re) * s
      ≤ (ev ψ (fl (Gen a S) s u0)).re := by
  have hγ : ∀ x, 0 ≤ (Gam a x x).re := fun x => by
    unfold Gam; rw [Complex.re_sum]
    exact sum_nonneg fun m _ => by rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]; exact Complex.normSq_nonneg _
  have sW : 0 ≤ b * ∑ x, W x := mul_nonneg hb0 (sum_nonneg fun x _ => hW x)
  refine basic Z _ hS hZ hb hb' h0 ψ hs fun θ θ0 θ1 => ?_
  have hτ : 0 ≤ s - θ := by linarith
  obtain ⟨E, hE⟩ : ∃ E : Λ → Matrix n n ℂ, ∀ x, E x = fl (Gen a S) θ ((1 - P x) * X1 x + X2 x * (1 - P x) + R2 x) * (S x)ᴴ + (S x)ᴴ * fl (Gen a S) θ ((1 - P x) * X1 x + X2 x * (1 - P x) + R2 x) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : Matrix n n ℂ, X = ∑ x, ∑ y, Ce (Gam a y y).re θ • (Z x y • (S y * (S x)ᴴ + (S x)ᴴ * S y)) := ⟨_, rfl⟩
  have e1 : ∑ x, (vsol a S Z (fun x => ((-(W x / 2) : ℝ) : ℂ) • (S x + ((1 - P x) * X1 x + X2 x * (1 - P x) + R2 x))) θ x * (S x)ᴴ
        + (S x)ᴴ * vsol a S Z (fun x => ((-(W x / 2) : ℝ) : ℂ) • (S x + ((1 - P x) * X1 x + X2 x * (1 - P x) + R2 x))) θ x)
      = ∑ x, ((-(W x / 2) : ℝ) : ℂ) • (((Real.exp (-((Gam a x x).re / 2 * θ)) : ℝ) : ℂ) • P x + E x) + X := by
    rw [hX, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    unfold vsol
    have k1 : fl (Gen a S) θ (S x) = ((Real.exp (-((Gam a x x).re / 2 * θ)) : ℝ) : ℂ) • S x := by
      have h := fl_S (a := a) hS θ 1 x
      rwa [one_smul, rsm] at h
    rw [fl_smul, map_add, k1, hE, ← hS.anti x, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
    have k2 : ∑ y, Ce (Gam a y y).re θ • (Z x y • (S y * (S x)ᴴ + (S x)ᴴ * S y))
        = ∑ y, Ce (Gam a y y).re θ • (Z x y • S y) * (S x)ᴴ + ∑ y, (S x)ᴴ * (Ce (Gam a y y).re θ • (Z x y • S y)) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun y _ => by rw [smul_add, smul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm]
    rw [k2]
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_add]; abel
  have e2 : (ev ψ (fl (Gen a S) (s - θ) X)).re ≤ s * (b * ∑ x, W x) := by
    have h2 := Gen_pos (S := S) hb hb' hτ (X := ((s * (b * ∑ x, W x) : ℝ) : ℂ) • (1 : Matrix n n ℂ) - X) (fun φ => by
      have h3 := cross_le hS hZ hW hb0 hZW θ0 (fun y => Ce_nonneg (Gam a y y).re θ0) (fun y => Ce_le (hγ y) θ0) φ
      rw [← hX] at h3
      rw [ev_sub, ev_smul, Complex.sub_re, Complex.re_ofReal_mul, sub_nonneg]
      exact h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right θ1 sW) (ev_one_nonneg φ))) ψ
    rw [map_sub, fl_smul, fl_one, ev_sub, ev_smul, Complex.sub_re, Complex.re_ofReal_mul, h1] at h2; linarith
  have e3 : ∀ x, (ev ψ (fl (Gen a S) (s - θ) (((-(W x / 2) : ℝ) : ℂ) • (((Real.exp (-((Gam a x x).re / 2 * θ)) : ℝ) : ℂ) • P x + E x)))).re
      ≤ -(1 / 2 * (W x * (Real.exp (-((Gam a x x).re / 2 * s)) * (1 - r ^ 2) - (4 * c * r + 4 * e)))) := fun x => by
    have h2 := err_one hS hb hb' hτ θ0 h1 hc he hr (n1 x) (n2 x) (n3 x) (hq x)
    rw [← hE] at h2
    have h3 : (ev ψ (fl (Gen a S) (s - θ) (P x))).re = 1 - (ev ψ (1 - P x)).re := by
      have h4 := hS.fl_Q (a := a) (s - θ) x
      rw [map_sub, fl_one, sub_right_inj] at h4
      rw [h4, ev_sub, Complex.sub_re, h1]; ring
    rw [fl_smul, map_add, fl_smul, ev_smul, ev_add, ev_smul, Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul, h3]
    have h5 : Real.exp (-((Gam a x x).re / 2 * s)) ≤ Real.exp (-((Gam a x x).re / 2 * θ)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left θ1 (by linarith [hγ x])))
    have h6 : 0 ≤ 1 - r ^ 2 := by nlinarith
    have h7 : Real.exp (-((Gam a x x).re / 2 * s)) * (1 - r ^ 2) ≤ Real.exp (-((Gam a x x).re / 2 * θ)) * (1 - (ev ψ (1 - P x)).re) :=
      mul_le_mul h5 (by linarith [hq x]) h6 (Real.exp_pos _).le
    have h8 := mul_le_mul_of_nonneg_left (add_le_add h7 h2) (hW x)
    linarith
  rw [e1, map_add, map_sum, ev_add, ev_sum, Complex.add_re, Complex.re_sum, h1, mul_one]
  have e4 := sum_le_sum fun x (_ : x ∈ univ) => e3 x
  rw [sum_neg_distrib, ← mul_sum] at e4
  linarith
end EM

#print axioms EM.basic_err
