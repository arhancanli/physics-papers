/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Measurement.Basic

/-!
# The basic inequality with its errors

`fl_norm`: the semigroup on operators at most doubles a norm (it is a contraction; the factor 2 is not needed sharp).
`spin_psd`: `∑ M_xy d_x d_y (S_y S_x* + S_x* S_y) ≥ 0` for `M ≥ 0`.  `cross_le`: the second order of the signal is weighted with `W`.
**`basic_err`**: `s (½ ∑ W_x (e^{-γ_x s/2} (1 - r²) - 4 c r - 4 e) - s b ∑ W_x - ν) ≤ Re ρ_s(H - E₀)`.
-/

open Matrix Finset Filter Topology
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace EM
open EF

variable {n Λ U : Type} [Fintype n] [DecidableEq n] [Fintype Λ] [Fintype U] {a t : U → Λ → ℂ} {S P : Λ → Matrix n n ℂ}

theorem ev_real {X : Matrix n n ℂ} (hX : Xᴴ = X) (φ : n → ℂ) : ((ev φ X).re : ℂ) = ev φ X := Complex.conj_eq_iff_re.1 (by rw [← ev_H, hX])

/-- A Hermitian matrix between `-c` and `c` has norm at most `c`. -/
theorem norm_of_between {M : Matrix n n ℂ} (hM : Mᴴ = M) {c : ℝ} (hc : 0 < c) (h1 : ∀ φ, 0 ≤ (ev φ ((c : ℂ) • (1 : Matrix n n ℂ) - M)).re)
    (h2 : ∀ φ, 0 ≤ (ev φ ((c : ℂ) • (1 : Matrix n n ℂ) + M)).re) : ‖M‖ ≤ c := by
  refine norm_le_of_ev hc.le fun ψ => ?_
  obtain ⟨A, hA⟩ : ∃ A, A = (c : ℂ) • (1 : Matrix n n ℂ) - M := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (c : ℂ) • (1 : Matrix n n ℂ) + M := ⟨_, rfl⟩
  have aH : Aᴴ = A := by rw [hA, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hM, RCLike.star_def, Complex.conj_ofReal]
  have bH : Bᴴ = B := by rw [hB, conjTranspose_add, conjTranspose_smul, conjTranspose_one, hM, RCLike.star_def, Complex.conj_ofReal]
  have k1 := h2 (A *ᵥ ψ)
  have k2 := h1 (B *ᵥ ψ)
  rw [← hB, ev_sand, aH] at k1
  rw [← hA, ev_sand, bH] at k2
  have e : A * B * A + B * A * B = ((2 * c ^ 3 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - ((2 * c : ℝ) : ℂ) • (Mᴴ * M) := by
    rw [hM, hA, hB]
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, mul_assoc]
    push_cast; module
  have k3 : 0 ≤ (ev ψ (A * B * A + B * A * B)).re := by rw [ev_add, Complex.add_re]; exact add_nonneg k1 k2
  rw [e, ev_sub, ev_smul, ev_smul, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, ev_sq] at k3
  have : 0 ≤ (2 * c) * (c ^ 2 * (ev ψ 1).re - (ev (M *ᵥ ψ) 1).re) := by nlinarith
  linarith [nonneg_of_mul_nonneg_right this (by linarith : (0 : ℝ) < 2 * c)]

variable [Nonempty n]
theorem fl_norm_h (hb : Bi a t) (hb' : ∀ x, ∑ m, t m x * a m x = 1 / 2) {s : ℝ} (hs : 0 ≤ s) {X : Matrix n n ℂ} (hX : Xᴴ = X) {c : ℝ} (hc : 0 < c) (h : ‖X‖ ≤ c) :
    ‖fl (Gen a S) s X‖ ≤ c := by
  have h0 : ∀ φ, 0 ≤ (ev φ (1 : Matrix n n ℂ)).re := fun φ => ev_one_nonneg φ
  refine norm_of_between (by rw [← fl_H, hX]) hc (fun φ => ?_) fun φ => ?_
  · have h1 := Gen_pos (S := S) hb hb' hs (X := (c : ℂ) • (1 : Matrix n n ℂ) - X) (fun φ => by
      rw [ev_sub, ev_smul, Complex.sub_re, Complex.re_ofReal_mul, sub_nonneg]
      exact (ev_re_le φ X).trans (mul_le_mul_of_nonneg_right h (h0 φ))) φ
    rwa [map_sub, fl_smul, fl_one] at h1
  · have h1 := Gen_pos (S := S) hb hb' hs (X := (c : ℂ) • (1 : Matrix n n ℂ) + X) (fun φ => by
      have h2 := (ev_re_le φ (-X)).trans (mul_le_mul_of_nonneg_right (show ‖-X‖ ≤ c by rwa [norm_neg]) (h0 φ))
      rw [ev_neg, Complex.neg_re] at h2
      rw [ev_add, ev_smul, Complex.add_re, Complex.re_ofReal_mul]; linarith) φ
    rwa [map_add, fl_smul, fl_one] at h1

theorem fl_norm (hb : Bi a t) (hb' : ∀ x, ∑ m, t m x * a m x = 1 / 2) {s : ℝ} (hs : 0 ≤ s) {X : Matrix n n ℂ} {c : ℝ} (hc : 0 < c) (h : ‖X‖ ≤ c) :
    ‖fl (Gen a S) s X‖ ≤ 2 * c := by
  obtain ⟨A, hA⟩ : ∃ A, A = (1 / 2 : ℂ) • (X + Xᴴ) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (-(Complex.I / 2)) • (X - Xᴴ) := ⟨_, rfl⟩
  have hX : X = A + Complex.I • B := by
    rw [hA, hB, smul_smul, show Complex.I * -(Complex.I / 2) = 1 / 2 by linear_combination (-(1 / 2)) * Complex.I_mul_I]; module
  have aH : Aᴴ = A := by rw [hA, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]; congr 1; simp
  have bH : Bᴴ = B := by
    rw [hB, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, ← neg_sub, smul_neg, ← neg_smul]; congr 1
    simp [neg_div]
  have hH : ‖Xᴴ‖ ≤ c := by rwa [Matrix.l2_opNorm_conjTranspose]
  have aN : ‖A‖ ≤ c := by
    rw [hA, norm_smul]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]; linarith [norm_add_le X Xᴴ]
  have bN : ‖B‖ ≤ c := by
    rw [hB, norm_smul]
    have : ‖(-(Complex.I / 2) : ℂ)‖ = 1 / 2 := by rw [norm_neg, norm_div, Complex.norm_I]; norm_num
    rw [this]; linarith [norm_sub_le X Xᴴ]
  have h1 := fl_norm_h (S := S) hb hb' hs aH hc aN
  have h2 := fl_norm_h (S := S) hb hb' hs bH hc bN
  rw [hX, map_add, fl_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul]; linarith

/-! ### Two inequalities for a state -/
section state
variable (hb : Bi a t) (hb' : ∀ x, ∑ m, t m x * a m x = 1 / 2) {τ : ℝ} (hτ : 0 ≤ τ) {ψ : n → ℂ} (h1 : (ev ψ 1).re = 1)
include hb hb' hτ h1

theorem st_norm {X : Matrix n n ℂ} {K : ℝ} (h : ‖X‖ ≤ K) : (ev ψ (fl (Gen a S) τ X)).re ≤ K := by
  have h2 := Gen_pos (S := S) hb hb' hτ (X := (K : ℂ) • (1 : Matrix n n ℂ) - X) (fun φ => by
    rw [ev_sub, ev_smul, Complex.sub_re, Complex.re_ofReal_mul, sub_nonneg]
    exact (ev_re_le φ X).trans (mul_le_mul_of_nonneg_right h (ev_one_nonneg φ))) ψ
  rw [map_sub, fl_smul, fl_one, ev_sub, ev_smul, Complex.sub_re, Complex.re_ofReal_mul, h1] at h2; linarith

theorem st_small {Q B : Matrix n n ℂ} (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) {r K : ℝ} (hr : 0 < r) (hK : 0 < K) (hq : (ev ψ (fl (Gen a S) τ Q)).re ≤ r ^ 2) (hB : ‖B‖ ≤ K) :
    -(ev ψ (fl (Gen a S) τ (Q * B))).re ≤ K * r := by
  have h2 := Gen_pos (S := S) hb hb' hτ (X := (((K : ℂ) • Q + (r : ℂ) • B)ᴴ * ((K : ℂ) • Q + (r : ℂ) • B))) (fun φ => ev_sq_nonneg φ _) ψ
  have e : ((K : ℂ) • Q + (r : ℂ) • B)ᴴ * ((K : ℂ) • Q + (r : ℂ) • B)
      = ((K ^ 2 : ℝ) : ℂ) • Q + ((K * r : ℝ) : ℂ) • (Q * B + (Q * B)ᴴ) + ((r ^ 2 : ℝ) : ℂ) • (Bᴴ * B) := by
    simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_mul, hQ, RCLike.star_def, Complex.conj_ofReal, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul, hQQ]
    push_cast; module
  have h3 : (ev ψ (fl (Gen a S) τ (Bᴴ * B))).re ≤ K ^ 2 := by
    refine st_norm hb hb' hτ h1 ((norm_mul_le _ _).trans ?_)
    rw [Matrix.l2_opNorm_conjTranspose, sq]; exact mul_le_mul hB hB (norm_nonneg _) hK.le
  rw [e, map_add, map_add, fl_smul, fl_smul, fl_smul, map_add, fl_H, ev_add, ev_add, ev_smul, ev_smul, ev_smul, ev_add, ev_H, Complex.add_re, Complex.add_re,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.add_re, Complex.conj_re] at h2
  have h4 := mul_le_mul_of_nonneg_left hq (sq_nonneg K)
  have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg r)
  have h6 : 0 < 2 * (K * r) := by positivity
  have h7 : 0 ≤ 2 * (K * r) * (K * r + (ev ψ (fl (Gen a S) τ (Q * B))).re) := by nlinarith
  linarith [nonneg_of_mul_nonneg_right h7 h6]
end state

/-! ### The form `∑ M_xy d_x d_y (S_y S_x* + S_x* S_y)` -/
omit [Nonempty n] in
theorem spin_psd (S : Λ → Matrix n n ℂ) {M : Matrix Λ Λ ℂ} (hM : M.PosSemidef) (d : Λ → ℝ) (φ : n → ℂ) :
    0 ≤ (∑ x, ∑ y, ((d x * d y : ℝ) : ℂ) * (M x y * ev φ (S y * (S x)ᴴ + (S x)ᴴ * S y))).re := by
  classical
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hM.nonneg
  rw [star_eq_conjTranspose] at hB
  let N : Λ → Matrix n n ℂ := fun k => ∑ y, (B k y * d y) • S y
  have hNH : ∀ k, (N k)ᴴ = ∑ x, (conj (B k x) * d x) • (S x)ᴴ := fun k => by
    simp only [N]; rw [conjTranspose_sum]; exact sum_congr rfl fun x _ => by rw [conjTranspose_smul, RCLike.star_def, map_mul, Complex.conj_ofReal]
  have h1 : ∀ k, ev φ (N k * (N k)ᴴ + (N k)ᴴ * N k) = ∑ x, ∑ y, ((d x * d y : ℝ) : ℂ) * ((conj (B k x) * B k y) * ev φ (S y * (S x)ᴴ + (S x)ᴴ * S y)) := fun k => by
    have e : N k * (N k)ᴴ + (N k)ᴴ * N k = ∑ x, ∑ y, (((d x * d y : ℝ) : ℂ) * (conj (B k x) * B k y)) • (S y * (S x)ᴴ + (S x)ᴴ * S y) := by
      rw [hNH]; simp only [N]
      rw [Finset.mul_sum, Finset.sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_add]; push_cast
      congr 2 <;> ring
    rw [e, ev_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [ev_sum]; exact sum_congr rfl fun y _ => by rw [ev_smul, mul_assoc]
  have h2 : ∑ x, ∑ y, ((d x * d y : ℝ) : ℂ) * (M x y * ev φ (S y * (S x)ᴴ + (S x)ᴴ * S y)) = ∑ k, ev φ (N k * (N k)ᴴ + (N k)ᴴ * N k) := by
    rw [sum_congr rfl fun k _ => h1 k]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_sum, ← sum_mul]; congr 2
    rw [hB, mul_apply]; rfl
  rw [h2, Complex.re_sum]
  refine sum_nonneg fun k _ => ?_
  rw [ev_add, Complex.add_re]
  refine add_nonneg ?_ (ev_sq_nonneg φ _)
  have := ev_sq_nonneg φ (N k)ᴴ
  rwa [conjTranspose_conjTranspose] at this

omit [Nonempty n] in
/-- The second order of the signal is weighted with `W`. -/
theorem cross_le [DecidableEq Λ] (hS : Spin S P) {Z : Matrix Λ Λ ℂ} (hZ : Z.PosSemidef) {W : Λ → ℝ} (hW : ∀ x, 0 ≤ W x) {b : ℝ} (hb0 : 0 ≤ b)
    (hZW : ((diagonal fun x => ((b * W x : ℝ) : ℂ)) - Z).PosSemidef) {θ : ℝ} (hθ : 0 ≤ θ) {C : Λ → ℝ} (hC : ∀ x, 0 ≤ C x) (hC' : ∀ x, C x ≤ θ) (φ : n → ℂ) :
    (ev φ (∑ x, ∑ y, C y • (Z x y • (S y * (S x)ᴴ + (S x)ᴴ * S y)))).re ≤ θ * (b * ∑ x, W x) * (ev φ 1).re := by
  let T : Λ → Λ → ℂ := fun x y => ev φ (S y * (S x)ᴴ + (S x)ᴴ * S y)
  have T0 := ev_one_nonneg φ
  have hTs : ∀ x y, conj (T x y) = T y x := fun x y => by
    show conj (ev φ _) = ev φ _
    rw [← ev_H, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  have hTx : ∀ x, 0 ≤ (T x x).re ∧ (T x x).re ≤ (ev φ 1).re := fun x => by
    have e : T x x = ev φ (P x) := by show ev φ _ = _; rw [hS.anti]
    have h1 := ev_sq_nonneg φ (P x)
    have h2 := ev_sq_nonneg φ (1 - P x)
    rw [hS.PH, hS.PP] at h1
    rw [hS.QH, hS.QQ, ev_sub, Complex.sub_re] at h2
    rw [e]; exact ⟨h1, by linarith⟩
  have q0 : ∀ d : Λ → ℝ, 0 ≤ (∑ x, ∑ y, ((d x * d y : ℝ) : ℂ) * (Z x y * T x y)).re := fun d => spin_psd S hZ d φ
  have q1 : ∀ d : Λ → ℝ, (∀ x, 0 ≤ d x) → (∀ x, d x ≤ θ) → (∑ x, ∑ y, ((d x * d y : ℝ) : ℂ) * (Z x y * T x y)).re ≤ θ ^ 2 * (b * ∑ x, W x) * (ev φ 1).re := fun d d0 d1 => by
    have h := spin_psd S hZW d φ
    have e : ∑ x, ∑ y, ((d x * d y : ℝ) : ℂ) * (((diagonal fun x => ((b * W x : ℝ) : ℂ)) - Z) x y * ev φ (S y * (S x)ᴴ + (S x)ᴴ * S y))
        = ∑ x, ((d x * d x * (b * W x) : ℝ) : ℂ) * T x x - ∑ x, ∑ y, ((d x * d y : ℝ) : ℂ) * (Z x y * T x y) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [eq_sub_iff_add_eq, ← sum_add_distrib, sum_eq_single x]
      · rw [Matrix.sub_apply, diagonal_apply_eq]; push_cast; ring
      · intro y _ hy; rw [Matrix.sub_apply, diagonal_apply_ne _ (Ne.symm hy)]; ring
      · simp
    rw [e, Complex.sub_re, Complex.re_sum, sub_nonneg] at h
    refine h.trans ?_
    rw [mul_sum, mul_sum, sum_mul]
    refine sum_le_sum fun x _ => ?_
    rw [Complex.re_ofReal_mul]
    have h2 : d x * d x ≤ θ ^ 2 := by rw [sq]; exact mul_le_mul (d1 x) (d1 x) (d0 x) hθ
    exact mul_le_mul (mul_le_mul_of_nonneg_right h2 (mul_nonneg hb0 (hW x))) (hTx x).2 (hTx x).1 (mul_nonneg (sq_nonneg _) (mul_nonneg hb0 (hW x)))
  have e0 : ev φ (∑ x, ∑ y, C y • (Z x y • (S y * (S x)ᴴ + (S x)ᴴ * S y))) = ∑ x, ∑ y, (C y : ℂ) * (Z x y * T x y) := by
    rw [ev_sum]; refine sum_congr rfl fun x _ => ?_
    rw [ev_sum]; exact sum_congr rfl fun y _ => by rw [rsm, ev_smul, ev_smul]
  have e1 : (∑ x, ∑ y, (C x : ℂ) * (Z x y * T x y)).re = (∑ x, ∑ y, (C y : ℂ) * (Z x y * T x y)).re := by
    rw [← Complex.conj_re, map_sum]
    simp only [map_sum]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [map_mul, map_mul, Complex.conj_ofReal, hTs, ← RCLike.star_def, hZ.1.apply]
  rcases hθ.eq_or_lt with h | hθ
  · have hC0 : ∀ y, C y = 0 := fun y => le_antisymm (by rw [h]; exact hC' y) (hC y)
    rw [e0]; simp [hC0, ← h]
  have h3 := q0 fun x => θ - C x
  have e2 : (∑ x, ∑ y, (((θ - C x) * (θ - C y) : ℝ) : ℂ) * (Z x y * T x y)).re
      = (∑ x, ∑ y, ((θ * θ : ℝ) : ℂ) * (Z x y * T x y)).re - θ * ((∑ x, ∑ y, (C x : ℂ) * (Z x y * T x y)).re + (∑ x, ∑ y, (C y : ℂ) * (Z x y * T x y)).re)
        + (∑ x, ∑ y, ((C x * C y : ℝ) : ℂ) * (Z x y * T x y)).re := by
    rw [← Complex.add_re, ← Complex.re_ofReal_mul, ← Complex.sub_re, ← Complex.add_re]; congr 1
    simp only [mul_add, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    push_cast; ring
  rw [e2, e1] at h3
  have h4 := q1 (fun _ => θ) (fun _ => hθ.le) fun _ => le_refl _
  have h5 := q1 C hC hC'
  rw [e0]
  have h6 : 0 ≤ 2 * θ * (θ * (b * ∑ x, W x) * (ev φ 1).re - (∑ x, ∑ y, (C y : ℂ) * (Z x y * T x y)).re) := by nlinarith
  linarith [nonneg_of_mul_nonneg_right h6 (by linarith : (0 : ℝ) < 2 * θ)]
end EM
