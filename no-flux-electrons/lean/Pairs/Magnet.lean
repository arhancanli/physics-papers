/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pairs.Hopping
import Pairs.Mirror

/-!
# The second order between the kernels of the blocks is a magnet with the charge `2e`

`Pb_V2`: for one bond, `P_b ½[T_b + G_b, y_b - y_b*] P_b = h_b + c₀ P_b`,
`h_b = -(J₀/2)(e^{iA} S⁺_x S⁻_y + e^{-iA} S⁻_x S⁺_y) + J₀ an S³_x S³_y` (paper, equation (hb)).  The electrons see `A/2`, the magnet sees `A`; the signs `s_b` have dropped out.
`V2_off`: the terms with two different bonds have no part between the kernels, on tori with all sides at least 4.
`second_order`: both together for the sum over all pairs of bonds.
-/

open Matrix Finset GD MeasureTheory Filter
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

theorem swap4' {R : Type} [Ring R] {a b c d e f : R} (h1 : b * c = c * b) (h2 : d * e = -(e * d)) (h3 : b * e = e * b) : a * b * (c * d) * (e * f) = -(a * c * e * (b * d * f)) := by
  calc a * b * (c * d) * (e * f) = a * (b * c) * (d * e) * f := by simp only [mul_assoc]
    _ = -(a * c * (b * e) * d * f) := by rw [h1, h2]; simp only [mul_assoc, mul_neg, neg_mul]
    _ = _ := by rw [h3]; simp only [mul_assoc]

namespace PB
variable {A J : Type} [Fintype A] [LinearOrder A] [Fintype J] {κ : FreeAlgebra ℝ (A × A)} {ω : J → A → ℝ} (B : PB κ ω)

theorem ker_ev {X : Mat A} (h : B.p * X * B.p = X) : Ez X := by
  unfold Ez; calc P * X * P = P * (B.p * X * B.p) * P := by rw [h]
    _ = (P * B.p) * X * (B.p * P) := by simp only [mul_assoc]
    _ = _ := by rw [B.P_p, B.p_P, h]
theorem kb_ker {v w : Finset A → ℂ} (hv : B.p *ᵥ v = v) (hw : B.p *ᵥ w = w) : B.p * kb v w * B.p = kb v w := by rw [mul_kb, kb_mul, hv, B.p_H, hw]
theorem Sp_eq : B.p * B.Sp * B.p = B.Sp := B.kb_ker B.p_fp B.p_fm
theorem S3_eq : B.p * B.S3 * B.p = B.S3 := by
  unfold S3; rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, B.kb_ker B.p_fp B.p_fp, B.kb_ker B.p_fm B.p_fm]
theorem S3_H : B.S3ᴴ = B.S3 := by unfold S3; rw [conjTranspose_smul, conjTranspose_sub, kb_H, kb_H]; congr 1; simp

/-- The part of `p a_i* e^{-uk} a_j p` proportional to `p`. -/
def mm (i j : J) (u : ℝ) : ℝ := (B.mup i j u + B.mum i j u) / 2
theorem mm_cont (i j : J) : Continuous (B.mm i j) := ((dot_cont (κ := κ) _ _ _ _).add (dot_cont _ _ _ _)).div_const 2
theorem mm_le (i j : J) (u : ℝ) : |B.mm i j u| ≤ qq ω ^ 2 * Real.exp (-(B.g * |u|)) := by
  have hi : ‖(oo ω i)ᴴ‖ ≤ qq ω := by rw [Matrix.l2_opNorm_conjTranspose]; exact oo_norm ω i
  have h1 := B.word_dot (Od_oo ω j) hi (oo_norm ω j) u B.p_fp B.p_fp B.unit_p B.unit_p
  have h2 := B.word_dot (Od_oo ω j) hi (oo_norm ω j) u B.p_fm B.p_fm B.unit_m B.unit_m
  unfold mm mup mum; rw [sq, abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
theorem word1 (i j : J) (u : ℝ) : B.p * ((oo ω i)ᴴ * ee (kk κ) (-|u|) * oo ω j) * B.p = (B.mm i j u : ℂ) • B.p + ((2 * B.xi i j u : ℝ) : ℂ) • B.S3 := by
  rw [B.mup_op]; unfold mm xi S3 p; push_cast; module
theorem word2 (i j : J) (u : ℝ) : B.p * (oo ω i * ee (kk κ) (-|u|) * (oo ω j)ᴴ) * B.p = (B.mm i j u : ℂ) • B.p - ((2 * B.xi i j u : ℝ) : ℂ) • B.S3 := by
  rw [B.mup_op']; unfold mm xi S3 p; push_cast; module
theorem word3 (i j : J) (u : ℝ) : B.p * ((oo ω i)ᴴ * ee (kk κ) (-|u|) * (oo ω j)ᴴ) * B.p = -((B.rho i j u : ℂ) • B.Sp) := by
  have h := congrArg conjTranspose (B.rho_op j i u)
  simp only [conjTranspose_mul, conjTranspose_smul, B.p_H, ee_H B.k_H, B.Sm_H, RCLike.star_def, Complex.conj_ofReal] at h
  rw [B.rho_anti i j u, Complex.ofReal_neg, neg_smul] at h
  rw [← h]; simp only [mul_assoc]

theorem sq_int {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ u, |f u| ≤ qq ω ^ 2 * Real.exp (-(B.g * |u|))) : IntegrableOn (fun u => f u ^ 2) (Set.Ioi 0) := by
  refine ((exp_neg_integrableOn_Ioi 0 (b := 2 * B.g) (by have := B.g_pos; linarith)).const_mul ((qq ω ^ 2) ^ 2)).mono' (hf.pow 2).aestronglyMeasurable.restrict ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  calc _ ≤ (qq ω ^ 2 * Real.exp (-(B.g * |u|))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h u) 2
    _ = _ := by rw [mul_pow, abs_of_pos hu, ← Real.exp_nat_mul]; congr 2; push_cast; ring
theorem rho_int (i j : J) : IntegrableOn (fun u => B.rho i j u ^ 2) (Set.Ioi 0) := B.sq_int (B.rho_cont i j) (B.rho_le i j)
theorem xi_int (i j : J) : IntegrableOn (fun u => B.xi i j u ^ 2) (Set.Ioi 0) := B.sq_int (B.xi_cont i j) (B.xi_le i j)
theorem mm_int (i j : J) : IntegrableOn (fun u => B.mm i j u ^ 2) (Set.Ioi 0) := B.sq_int (B.mm_cont i j) (B.mm_le i j)
theorem J0_nonneg : 0 ≤ B.J0 := by
  unfold J0; exact mul_nonneg zero_le_two (sum_nonneg fun i _ => sum_nonneg fun j _ => integral_nonneg fun u => sq_nonneg _)
/-- The constant energy `c₀` of one bond. -/
def c0 : ℝ := -(2 * ∑ i, ∑ j, ∫ u in Set.Ioi (0 : ℝ), B.mm i j u ^ 2)
end PB

section bond
variable {d : ℕ} {L : Fin d → ℕ} [hn : ∀ μ, NeZero (L μ)] {A J : Type} [Fintype A] [LinearOrder A] [Fintype J]
variable {κ : FreeAlgebra ℝ (A × A)} {ω : J → A → ℝ} (B : PB κ ω) (𝒜 : Bnd L → ℝ) (β : Bnd L)

/-- The hopping of a pair on the bond, with the phase `A`. -/
def hop2 : Mat (Blk L ×ₗ A) :=
  Complex.exp (Complex.I * 𝒜 β) • (emB β.1 B.Sp * emB (nx β) B.Sm) + Complex.exp (-(Complex.I * 𝒜 β)) • (emB β.1 B.Sm * emB (nx β) B.Sp)

theorem uu_sq : uu 𝒜 β * uu 𝒜 β = Complex.exp (Complex.I * 𝒜 β) := by
  unfold uu; rw [← Complex.exp_add]; congr 1; push_cast; ring
theorem uu_csq : conj (uu 𝒜 β) * conj (uu 𝒜 β) = Complex.exp (-(Complex.I * 𝒜 β)) := by rw [← map_mul, uu_sq, conj_exp]
theorem uu_one : uu 𝒜 β * conj (uu 𝒜 β) = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, uu_norm]; simp
theorem ss : (sT β : ℂ) * sT β = 1 := by exact_mod_cast sT_sq β

/-- `P_b T_b e^{-tk_b} T_b P_b` in the letters of the two ends; one sign comes from the exchange of two odd operators. -/
theorem PTF (t : ℝ) : Pj B β * Tb ω 𝒜 β * Fb' B 𝒜 β t = ∑ τ, ∑ τ', -(cT (sT β) (uu 𝒜 β) τ * cT (sT β) (uu 𝒜 β) τ') •
    (emB β.1 (B.p * (lX ω τ * ee (kk κ) (-t) * lX ω τ') * B.p) * emB (nx β) (B.p * (lY ω τ * ee (kk κ) (-t) * lY ω τ') * B.p)) := by
  rw [F_form, Tb_form, mul_sum _ _ (Pj B β), sum_mul]
  refine sum_congr rfl fun τ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun τ' _ => ?_
  rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm (cT (sT β) (uu 𝒜 β) τ'), neg_smul, ← smul_neg]; congr 1
  unfold Pj
  have hO : Oz (ee (kk κ) (-t) * lX ω τ' * B.p) := (((Ev_blk κ).ee _).mulO (Od_lX ω τ')).mulE B.Ev_p
  rw [swap4' (ends_comm' B β _).eq (emB_anti (nx_ne β).symm (Od_lY ω τ) hO) (ends_comm' B β _).eq]
  simp only [← map_mul, mul_assoc]

/-- **The value of `P_b T_b e^{-tk_b} T_b P_b`.** -/
theorem PTF_val {t : ℝ} (ht : 0 ≤ t) : Pj B β * Tb ω 𝒜 β * Fb' B 𝒜 β t
    = ∑ i, ∑ j, (((B.rho i j t ^ 2 : ℝ) : ℂ) • hop2 B 𝒜 β - ((8 * B.xi i j t ^ 2 : ℝ) : ℂ) • (emB β.1 B.S3 * emB (nx β) B.S3) + ((2 * B.mm i j t ^ 2 : ℝ) : ℂ) • Pj B β) := by
  have e1 : ∀ i j, B.p * (oo ω i * ee (kk κ) (-t) * oo ω j) * B.p = (B.rho i j t : ℂ) • B.Sm := fun i j => by have := B.rho_op i j t; rwa [abs_of_nonneg ht] at this
  have e2 : ∀ i j, B.p * ((oo ω i)ᴴ * ee (kk κ) (-t) * (oo ω j)ᴴ) * B.p = -((B.rho i j t : ℂ) • B.Sp) := fun i j => by have := B.word3 i j t; rwa [abs_of_nonneg ht] at this
  have e3 : ∀ i j, B.p * ((oo ω i)ᴴ * ee (kk κ) (-t) * oo ω j) * B.p = (B.mm i j t : ℂ) • B.p + ((2 * B.xi i j t : ℝ) : ℂ) • B.S3 := fun i j => by
    have := B.word1 i j t; rwa [abs_of_nonneg ht] at this
  have e4 : ∀ i j, B.p * (oo ω i * ee (kk κ) (-t) * (oo ω j)ᴴ) * B.p = (B.mm i j t : ℂ) • B.p - ((2 * B.xi i j t : ℝ) : ℂ) • B.S3 := fun i j => by
    have := B.word2 i j t; rwa [abs_of_nonneg ht] at this
  rw [PTF, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, cT, lX, lY, if_true, Bool.false_eq_true, if_false, e1, e2, e3, e4]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have c1 : -(-((sT β : ℂ) * uu 𝒜 β) * -((sT β : ℂ) * uu 𝒜 β)) = -Complex.exp (Complex.I * 𝒜 β) := by rw [← uu_sq]; linear_combination (-(uu 𝒜 β * uu 𝒜 β)) * ss β
  have c2 : -(((sT β : ℂ) * conj (uu 𝒜 β)) * ((sT β : ℂ) * conj (uu 𝒜 β))) = -Complex.exp (-(Complex.I * 𝒜 β)) := by
    rw [← uu_csq]; linear_combination (-(conj (uu 𝒜 β) * conj (uu 𝒜 β))) * ss β
  have c3 : -(-((sT β : ℂ) * uu 𝒜 β) * ((sT β : ℂ) * conj (uu 𝒜 β))) = 1 := by linear_combination ((sT β : ℂ) * sT β) * uu_one 𝒜 β + ss β
  have c4 : -(((sT β : ℂ) * conj (uu 𝒜 β)) * -((sT β : ℂ) * uu 𝒜 β)) = 1 := by linear_combination ((sT β : ℂ) * sT β) * uu_one 𝒜 β + ss β
  rw [c1, c2, c3, c4]
  simp only [map_add, map_sub, map_neg, map_smul, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, smul_neg, one_smul]
  unfold hop2 Pj
  push_cast
  module

theorem dsum_int {f : J → J → ℝ → ℝ} (hf : ∀ i j, IntegrableOn (f i j) (Set.Ioi 0)) (c : ℝ) (M : Mat (Blk L ×ₗ A)) :
    ∑ i, ∑ j, ∫ t in Set.Ioi (0 : ℝ), ((c * f i j t : ℝ) : ℂ) • M = ((c * ∑ i, ∑ j, ∫ t in Set.Ioi (0 : ℝ), f i j t : ℝ) : ℂ) • M := by
  have h : ∀ i j, ∫ t in Set.Ioi (0 : ℝ), ((c * f i j t : ℝ) : ℂ) • M = ((c * ∫ t in Set.Ioi (0 : ℝ), f i j t : ℝ) : ℂ) • M := fun i j => by
    have e : ∫ t in Set.Ioi (0 : ℝ), ((c * f i j t : ℝ) : ℂ) = ((∫ t in Set.Ioi (0 : ℝ), c * f i j t : ℝ) : ℂ) := integral_ofReal
    rw [integral_smul_const, e, integral_const_mul]
  simp only [h, ← sum_smul, ← Complex.ofReal_sum, ← mul_sum]

/-- **`P_b T_b y_b` is the magnet plus a constant.** -/
theorem PTy (hJ : B.J0 ≠ 0) : Pj B β * Tb ω 𝒜 β * yb B 𝒜 β = hb B 𝒜 β + (B.c0 : ℂ) • Pj B β := by
  have h1 : Pj B β * Tb ω 𝒜 β * yb B 𝒜 β = -∫ t in Set.Ioi (0 : ℝ), Pj B β * Tb ω 𝒜 β * Fb' B 𝒜 β t := by
    rw [yb_def, mul_neg, integral_const_mul_of_integrable (F_int B 𝒜 β)]
  have i1 : ∀ i j, IntegrableOn (fun t => ((1 * B.rho i j t ^ 2 : ℝ) : ℂ) • hop2 B 𝒜 β) (Set.Ioi 0) := fun i j => (((B.rho_int i j).const_mul 1).ofReal (𝕜 := ℂ)).smul_const _
  have i2 : ∀ i j, IntegrableOn (fun t => ((8 * B.xi i j t ^ 2 : ℝ) : ℂ) • (emB β.1 B.S3 * emB (nx β) B.S3 : Mat (Blk L ×ₗ A))) (Set.Ioi 0) := fun i j =>
    (((B.xi_int i j).const_mul 8).ofReal (𝕜 := ℂ)).smul_const _
  have i3 : ∀ i j, IntegrableOn (fun t => ((2 * B.mm i j t ^ 2 : ℝ) : ℂ) • (Pj B β : Mat (Blk L ×ₗ A))) (Set.Ioi 0) := fun i j =>
    (((B.mm_int i j).const_mul 2).ofReal (𝕜 := ℂ)).smul_const _
  let F : J → J → ℝ → Mat (Blk L ×ₗ A) := fun i j t => ((1 * B.rho i j t ^ 2 : ℝ) : ℂ) • hop2 B 𝒜 β - ((8 * B.xi i j t ^ 2 : ℝ) : ℂ) • (emB β.1 B.S3 * emB (nx β) B.S3)
    + ((2 * B.mm i j t ^ 2 : ℝ) : ℂ) • Pj B β
  have hF : ∀ i j, IntegrableOn (F i j) (Set.Ioi 0) := fun i j => ((i1 i j).sub (i2 i j)).add (i3 i j)
  have h2 : ∫ t in Set.Ioi (0 : ℝ), Pj B β * Tb ω 𝒜 β * Fb' B 𝒜 β t = ∑ i, ∑ j, ∫ t in Set.Ioi (0 : ℝ), F i j t := by
    calc _ = ∫ t in Set.Ioi (0 : ℝ), ∑ i, ∑ j, F i j t := setIntegral_congr_fun measurableSet_Ioi fun t ht => (PTF_val B 𝒜 β (le_of_lt ht)).trans (by simp only [F, one_mul])
      _ = ∑ i, ∫ t in Set.Ioi (0 : ℝ), ∑ j, F i j t := integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hF i j
      _ = _ := sum_congr rfl fun i _ => integral_finset_sum _ fun j _ => hF i j
  have h3 : ∀ i j, ∫ t in Set.Ioi (0 : ℝ), F i j t = (∫ t in Set.Ioi (0 : ℝ), ((1 * B.rho i j t ^ 2 : ℝ) : ℂ) • hop2 B 𝒜 β)
      - (∫ t in Set.Ioi (0 : ℝ), ((8 * B.xi i j t ^ 2 : ℝ) : ℂ) • (emB β.1 B.S3 * emB (nx β) B.S3)) + ∫ t in Set.Ioi (0 : ℝ), ((2 * B.mm i j t ^ 2 : ℝ) : ℂ) • Pj B β := fun i j => by
    have a1 := integral_add ((i1 i j).sub (i2 i j)) (i3 i j)
    have a2 := integral_sub (i1 i j) (i2 i j)
    rw [← a2]; exact a1
  rw [h1, h2]
  simp only [h3, sum_add_distrib, sum_sub_distrib]
  rw [dsum_int B.rho_int, dsum_int B.xi_int, dsum_int B.mm_int]
  have hA : B.J0 * B.an = 8 * ∑ i, ∑ j, ∫ u in Set.Ioi (0 : ℝ), B.xi i j u ^ 2 := by unfold PB.an; field_simp
  unfold hb PB.c0
  rw [hA, show B.J0 / 2 = 1 * ∑ i, ∑ j, ∫ u in Set.Ioi (0 : ℝ), B.rho i j u ^ 2 by unfold PB.J0; ring, Complex.ofReal_neg]
  unfold hop2; module

theorem ends_H {X Y : Mat A} (hX : Ez X) (β : Bnd L) : (emB β.1 X * emB (nx β) Y : Mat (Blk L ×ₗ A))ᴴ = emB β.1 Xᴴ * emB (nx β) Yᴴ := by
  rw [conjTranspose_mul, ← emB_H, ← emB_H]; exact (emB_comm (nx_ne β) hX.H _).eq.symm
theorem hb_H : (hb B 𝒜 β)ᴴ = hb B 𝒜 β := by
  unfold hb
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, ends_H (B.ker_ev B.Sp_eq), ends_H (B.ker_ev B.Sm_eq),
    ends_H (B.ker_ev B.S3_eq), B.Sp_H, B.Sm_H, B.S3_H]
  have e1 : star (Complex.exp (Complex.I * 𝒜 β)) = Complex.exp (-(Complex.I * 𝒜 β)) := conj_exp _
  have e2 : star (Complex.exp (-(Complex.I * 𝒜 β))) = Complex.exp (Complex.I * 𝒜 β) := by rw [← e1, star_star]
  rw [e1, e2, RCLike.star_def, map_neg, Complex.conj_ofReal, Complex.conj_ofReal, add_comm (Complex.exp (-(Complex.I * 𝒜 β)) • _)]
theorem Tb_H : (Tb ω 𝒜 β)ᴴ = Tb ω 𝒜 β := Kb_H _ _ _ _ _ _

/-- **One bond in second order.** -/
theorem Pb_V2 (hJ : B.J0 ≠ 0) : Pj B β * V2 B 𝒜 β β * Pj B β = hb B 𝒜 β + (B.c0 : ℂ) • Pj B β := by
  have hZ := PTy B 𝒜 β hJ
  have hZ' : (yb B 𝒜 β)ᴴ * Tb ω 𝒜 β * Pj B β = hb B 𝒜 β + (B.c0 : ℂ) • Pj B β := by
    have := congrArg conjTranspose hZ
    rwa [conjTranspose_mul, conjTranspose_mul, Pb_H, Tb_H, conjTranspose_add, conjTranspose_smul, Pb_H, hb_H, RCLike.star_def, Complex.conj_ofReal, ← mul_assoc] at this
  have q1 : Pj B β * (1 - Pj B β) = (0 : Mat (Blk L ×ₗ A)) := by rw [mul_sub, mul_one, Pb_sq, sub_self]
  have q2 : (1 - Pj B β) * Pj B β = (0 : Mat (Blk L ×ₗ A)) := by rw [sub_mul, one_mul, Pb_sq, sub_self]
  have g1 : Pj B β * Gj B 𝒜 β = 0 := by unfold Gj; rw [← mul_assoc, ← mul_assoc, q1, zero_mul, zero_mul]
  have g2 : Gj B 𝒜 β * Pj B β = 0 := by unfold Gj; rw [mul_assoc, q2, mul_zero]
  have y1 := Pb_yb B 𝒜 β
  have y2 : (yb B 𝒜 β)ᴴ * Pj B β = 0 := by have := congrArg conjTranspose y1; rwa [conjTranspose_mul, Pb_H, conjTranspose_zero] at this
  have y3 := yb_Pb B 𝒜 β
  have y4 : Pj B β * (yb B 𝒜 β)ᴴ = (yb B 𝒜 β)ᴴ := by have := congrArg conjTranspose y3; rwa [conjTranspose_mul, Pb_H] at this
  unfold V2
  rw [mul_smul_comm, smul_mul_assoc]
  have e1 : Pj B β * ((Tb ω 𝒜 β + Gj B 𝒜 β) * (yb B 𝒜 β - (yb B 𝒜 β)ᴴ)) * Pj B β = Pj B β * Tb ω 𝒜 β * yb B 𝒜 β := by
    calc _ = (Pj B β * Tb ω 𝒜 β + Pj B β * Gj B 𝒜 β) * (yb B 𝒜 β * Pj B β - (yb B 𝒜 β)ᴴ * Pj B β) := by simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
      _ = _ := by rw [g1, y2, y3, add_zero, sub_zero]
  have e2 : Pj B β * ((yb B 𝒜 β - (yb B 𝒜 β)ᴴ) * (Tb ω 𝒜 β + Gj B 𝒜 β)) * Pj B β = -((yb B 𝒜 β)ᴴ * Tb ω 𝒜 β * Pj B β) := by
    calc _ = (Pj B β * yb B 𝒜 β - Pj B β * (yb B 𝒜 β)ᴴ) * (Tb ω 𝒜 β * Pj B β + Gj B 𝒜 β * Pj B β) := by simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
      _ = _ := by rw [y1, y4, g2, add_zero, zero_sub, neg_mul, mul_assoc]
  rw [mul_sub, sub_mul, e1, e2, hZ, hZ', sub_neg_eq_add, ← two_smul ℂ, smul_smul]; norm_num

/-! ### Two different bonds -/
/-- Two bonds with the same two ends are equal (sides at least 4). -/
theorem ends_inj (h2 : ∀ μ, 2 ≤ L μ) {β β' : Bnd L} (h : β ≠ β') : ∃ z, (z = β.1 ∨ z = nx β) ∧ z ≠ β'.1 ∧ z ≠ nx β' := by
  by_contra hc
  push_neg at hc
  have a1 := hc β.1 (Or.inl rfl); have a2 := hc (nx β) (Or.inr rfl)
  have hne := nx_ne β
  have one : ∀ μ, (1 : ZMod (2 * L μ)) ≠ 0 := fun μ => by
    haveI : Fact (1 < 2 * L μ) := ⟨by have := h2 μ; omega⟩; exact one_ne_zero
  have two : ∀ μ, (1 + 1 : ZMod (2 * L μ)) ≠ 0 := fun μ h0 => by
    have h3 : ((2 : ℕ) : ZMod (2 * L μ)) = 0 := by push_cast; rw [← h0]; norm_num
    rw [ZMod.natCast_eq_zero_iff] at h3
    have := Nat.le_of_dvd (by norm_num) h3; have := h2 μ; omega
  have sh : ∀ (x : Blk L) (μ : Fin d), shift x μ μ = x μ + 1 := fun x μ => Function.update_self (β := fun a => ZMod (2 * L a)) μ (x μ + 1) x
  have sn : ∀ (x : Blk L) {μ ν : Fin d}, ν ≠ μ → shift x μ ν = x ν := fun x μ ν hν => Function.update_of_ne (β := fun a => ZMod (2 * L a)) hν (x μ + 1) x
  obtain ⟨x, μ⟩ := β; obtain ⟨x', μ'⟩ := β'
  try simp only at a1 a2 hne
  by_cases e : x = x'
  · subst e
    have e2 : nx (⟨x, μ⟩ : Bnd L) = nx ⟨x, μ'⟩ := a2 (Ne.symm hne)
    have e3 : μ = μ' := by
      by_contra hμ
      have := congrFun e2 μ; simp only [nx, sh, sn x hμ] at this
      exact one μ (add_eq_left.1 this)
    subst e3; exact h rfl
  · have e1 : x = shift x' μ' := a1 e
    have e2 : shift x μ = x' := by
      by_contra h0
      exact hne ((a1 e).trans (a2 h0).symm)
    by_cases hμ : μ = μ'
    · subst hμ
      have := congrFun e1 μ; rw [sh, ← e2, sh, add_assoc] at this
      exact two μ (add_eq_left.1 this.symm)
    · have := congrFun e1 μ; rw [sn x' hμ, ← e2, sh] at this
      exact one μ (add_eq_left.1 this.symm)

theorem p_end_T {z : Blk L} (hz : z = β.1 ∨ z = nx β) : emB z B.p * Tb ω 𝒜 β * emB z B.p = 0 := by
  rw [Tb_form, mul_sum, sum_mul]
  refine sum_eq_zero fun τ _ => ?_
  rw [mul_smul_comm, smul_mul_assoc]
  rcases hz with rfl | rfl
  · rw [← mul_assoc, mul_assoc (emB β.1 B.p * _), ← (ends_comm B β _).eq, ← mul_assoc, ← map_mul, ← map_mul, B.p_odd_p (Od_lX ω τ), map_zero, zero_mul, smul_zero]
  · rw [← mul_assoc, (ends_comm' B β _).eq, mul_assoc, mul_assoc, ← map_mul, ← map_mul, ← mul_assoc B.p, B.p_odd_p (Od_lY ω τ), map_zero, mul_zero, smul_zero]
theorem p_end_G {z : Blk L} (hz : z = β.1 ∨ z = nx β) : emB z B.p * Gj B 𝒜 β * emB z B.p = 0 := by
  have h0 := p_end_T B 𝒜 β hz
  have h1 : emB z B.p * Pj B β = Pj B β * emB z B.p ∧ Pj B β * emB z B.p = (Pj B β : Mat (Blk L ×ₗ A)) := by
    unfold Pj
    rcases hz with rfl | rfl
    · have e : (emB β.1 B.p * emB (nx β) B.p * emB β.1 B.p : Mat (Blk L ×ₗ A)) = emB β.1 B.p * emB (nx β) B.p := by
        rw [mul_assoc, (ends_comm' B β _).eq, ← mul_assoc, ← map_mul, B.p_sq]
      exact ⟨by rw [e, ← mul_assoc, ← map_mul, B.p_sq], e⟩
    · have e : (emB β.1 B.p * emB (nx β) B.p * emB (nx β) B.p : Mat (Blk L ×ₗ A)) = emB β.1 B.p * emB (nx β) B.p := by rw [mul_assoc, ← map_mul, B.p_sq]
      exact ⟨by rw [e, ← mul_assoc, (ends_comm' B β _).eq, mul_assoc, ← map_mul, B.p_sq], e⟩
  have h2 : emB z B.p * (1 - Pj B β) = (1 - Pj B β) * emB z B.p := by rw [mul_sub, sub_mul, mul_one, one_mul, h1.1]
  unfold Gj
  calc _ = (emB z B.p * (1 - Pj B β)) * Tb ω 𝒜 β * ((1 - Pj B β) * emB z B.p) := by simp only [mul_assoc]
    _ = ((1 - Pj B β) * emB z B.p) * Tb ω 𝒜 β * (emB z B.p * (1 - Pj B β)) := by rw [h2]
    _ = (1 - Pj B β) * (emB z B.p * Tb ω 𝒜 β * emB z B.p) * (1 - Pj B β) := by simp only [mul_assoc]
    _ = 0 := by rw [h0, mul_zero, zero_mul]
/-- **Two different bonds have no part between the kernels.** -/
theorem V2_off (h2 : ∀ μ, 2 ≤ L μ) {β β' : Bnd L} (h : β ≠ β') : ∃ z, (z = β.1 ∨ z = nx β) ∧ emB z B.p * V2 B 𝒜 β β' * emB z B.p = 0 := by
  obtain ⟨z, hz, h3, h4⟩ := ends_inj h2 h
  refine ⟨z, hz, ?_⟩
  set Y := yb B 𝒜 β' - (yb B 𝒜 β')ᴴ with hY
  have hL : Loc {β'.1, nx β'} Y := (yb_loc B 𝒜 β').sub (yb_loc B 𝒜 β').H
  have hc : Commute (emB z B.p) Y := Loc_comm (Z := {z}) (by rw [disjoint_singleton_left, mem_insert, mem_singleton, not_or]; exact ⟨h3, h4⟩) (emB_loc z B.Ev_p) hL
  have h0 : emB z B.p * (Tb ω 𝒜 β + Gj B 𝒜 β) * emB z B.p = 0 := by rw [mul_add, add_mul, p_end_T B 𝒜 β hz, p_end_G B 𝒜 β hz, add_zero]
  unfold V2
  rw [← hY, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
  have e1 : emB z B.p * ((Tb ω 𝒜 β + Gj B 𝒜 β) * Y) * emB z B.p = emB z B.p * (Tb ω 𝒜 β + Gj B 𝒜 β) * emB z B.p * Y := by
    rw [mul_assoc, mul_assoc _ Y, ← hc.eq]; simp only [mul_assoc]
  have e2 : emB z B.p * (Y * (Tb ω 𝒜 β + Gj B 𝒜 β)) * emB z B.p = Y * (emB z B.p * (Tb ω 𝒜 β + Gj B 𝒜 β) * emB z B.p) := by
    rw [← mul_assoc, hc.eq]; simp only [mul_assoc]
  rw [e1, e2, h0, zero_mul, mul_zero, sub_zero, smul_zero]

/-- **The second order between the kernels of all blocks is the magnet `∑_b h_b` and a constant.**  `Π` is any operator with `p_z Π = Π = Π p_z` for all points `z`,
for example the product of all `p_z`. -/
theorem second_order (hJ : B.J0 ≠ 0) (h2 : ∀ μ, 2 ≤ L μ) {Pi : Mat (Blk L ×ₗ A)} (hl : ∀ z, emB z B.p * Pi = Pi) (hr : ∀ z, Pi * emB z B.p = Pi) :
    Pi * (∑ β, ∑ β', V2 B 𝒜 β β') * Pi = Pi * (∑ β, (hb B 𝒜 β + (B.c0 : ℂ) • 1)) * Pi := by
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun β _ => ?_
  have hb1 : Pi * Pj B β = Pi := by unfold Pj; rw [← mul_assoc, hr, hr]
  have hb2 : Pj B β * Pi = Pi := by unfold Pj; rw [mul_assoc, hl, hl]
  rw [sum_eq_single β]
  · calc _ = Pi * (Pj B β * V2 B 𝒜 β β * Pj B β) * Pi := by
          rw [show Pi * (Pj B β * V2 B 𝒜 β β * Pj B β) * Pi = (Pi * Pj B β) * V2 B 𝒜 β β * (Pj B β * Pi) by simp only [mul_assoc], hb1, hb2]
      _ = _ := by rw [Pb_V2 B 𝒜 β hJ, mul_add, mul_add, add_mul, add_mul, mul_smul_comm, mul_smul_comm, hb1, mul_one]
  · intro β' _ hne
    obtain ⟨z, -, h0⟩ := V2_off B 𝒜 h2 (Ne.symm hne)
    calc _ = Pi * (emB z B.p * V2 B 𝒜 β β' * emB z B.p) * Pi := by
          rw [show Pi * (emB z B.p * V2 B 𝒜 β β' * emB z B.p) * Pi = (Pi * emB z B.p) * V2 B 𝒜 β β' * (emB z B.p * Pi) by simp only [mul_assoc], hr, hl]
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  · intro h; exact absurd (mem_univ _) h
end bond
end EF

#print axioms EF.Pb_V2
#print axioms EF.V2_off
#print axioms EF.second_order
