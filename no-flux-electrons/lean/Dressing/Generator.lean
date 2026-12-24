/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Dressing.Taylor

/-!
# The dressing of the pairs: `e^{-λW} H e^{λW} = K + λ G + (λ²/2)[T + G, W] + λ³ R`, `R` a sum of local terms, uniformly in the volume

`Sys`: blocks `k_x ≥ g (1 - P_x)`, `k_x P_x = 0`, hopping terms `T_b` on pairs of blocks with `P_x T_b P_x = 0`.  `Gen`: the solution `y_b` of `k_b y_b = - T_b P_b`, `P_b y_b = 0`.
`dress`: the statement with `V = -W = ∑_b (y_b* - y_b)`.  The constants depend on `g`, `‖T_b‖`, `‖k_x‖` and the number of bonds at a block only.
-/

open Matrix Finset Filter Topology
open scoped ComplexConjugate Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section res
variable {n : Type} [Fintype n] [DecidableEq n]

theorem ev_proj {X : Matrix n n ℂ} (h1 : Xᴴ = X) (h2 : X * X = X) (ψ : n → ℂ) : 0 ≤ (ev ψ X).re := by
  have := ev_sq_nonneg ψ X; rwa [h1, h2] at this

/-- `M ≥ g > 0` has an inverse of norm at most `1/g`. -/
theorem exists_res {M : Matrix n n ℂ} (hM : Mᴴ = M) {g : ℝ} (hg : 0 < g) (h : ∀ ψ, g * (ev ψ 1).re ≤ (ev ψ M).re) : ∃ R, R * M = 1 ∧ M * R = 1 ∧ ‖R‖ ≤ 1 / g := by
  have key : ∀ ψ, g ^ 2 * (ev ψ 1).re ≤ (ev (M *ᵥ ψ) 1).re := fun ψ => by
    have h1 := ev_sq_nonneg ψ (M - (g : ℂ) • 1)
    have e : (M - (g : ℂ) • (1 : Matrix n n ℂ))ᴴ * (M - (g : ℂ) • 1) = Mᴴ * M - ((2 * g : ℝ) : ℂ) • M + ((g ^ 2 : ℝ) : ℂ) • 1 := by
      rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, RCLike.star_def, Complex.conj_ofReal, hM]
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
      push_cast; module
    rw [e, ev_add, ev_sub, ev_smul, ev_smul, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, ev_sq] at h1
    nlinarith [h ψ]
  have inj : Function.Injective M.mulVec := by
    intro φ χ e
    by_contra hne
    have h0 : φ - χ ≠ 0 := sub_ne_zero.2 hne
    have h1 := key (φ - χ)
    have h2 : M *ᵥ (φ - χ) = 0 := by rw [mulVec_sub]; exact sub_eq_zero.2 e
    rw [h2] at h1
    have h3 : (ev (0 : n → ℂ) 1).re = 0 := by unfold ev; simp
    have := ev_one_pos h0
    rw [h3] at h1; nlinarith [mul_pos (pow_pos hg 2) this]
  have hu : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 (Matrix.mulVec_injective_iff_isUnit.1 inj)
  refine ⟨M⁻¹, Matrix.nonsing_inv_mul M hu, Matrix.mul_nonsing_inv M hu, norm_le_of_ev (by positivity) fun ψ => ?_⟩
  have h1 := key (M⁻¹ *ᵥ ψ)
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv M hu, one_mulVec] at h1
  rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_comm]; exact h1

/-- `e^{tV}` is unitary if `V* = -V`. -/
theorem ee_uni {V : Matrix n n ℂ} (hV : Vᴴ = -V) (t : ℝ) : (ee V t)ᴴ = ee V (-t) := by
  unfold ee; rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hV, RCLike.star_def, Complex.conj_ofReal, smul_neg, Complex.ofReal_neg, neg_smul]
theorem ee_uni_norm {V : Matrix n n ℂ} (hV : Vᴴ = -V) (t : ℝ) : ‖ee V t‖ ≤ 1 := norm_le_of_ev zero_le_one fun ψ => by
  rw [← ev_sq, ee_uni hV, ee_add, neg_add_cancel, ee_zero, one_pow, one_mul]
theorem At_uni_norm {V : Matrix n n ℂ} (hV : Vᴴ = -V) (t : ℝ) (F : Matrix n n ℂ) : ‖At V t F‖ ≤ ‖F‖ := by
  unfold At
  calc _ ≤ ‖ee V t * F‖ * ‖ee V (-t)‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖ee V t * F‖ * 1 := mul_le_mul_of_nonneg_left (ee_uni_norm hV _) (norm_nonneg _)
    _ ≤ ‖ee V t‖ * ‖F‖ := by rw [mul_one]; exact Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * ‖F‖ := mul_le_mul_of_nonneg_right (ee_uni_norm hV _) (norm_nonneg _)
    _ = _ := one_mul _
end res

section sys
variable {Λ A B : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A] [LinearOrder A] [Fintype B]

/-- Blocks with a kernel, and hopping between them. -/
structure Sys (k pr : Λ → Mat (Λ ×ₗ A)) (T : B → Mat (Λ ×ₗ A)) (p q : B → Λ) (g τ κ₁ D : ℝ) : Prop where
  ne : ∀ b, p b ≠ q b
  kloc : ∀ x, Loc {x} (k x)
  ploc : ∀ x, Loc {x} (pr x)
  tloc : ∀ b, Loc {p b, q b} (T b)
  kH : ∀ x, (k x)ᴴ = k x
  pH : ∀ x, (pr x)ᴴ = pr x
  tH : ∀ b, (T b)ᴴ = T b
  pp : ∀ x, pr x * pr x = pr x
  kp : ∀ x, k x * pr x = 0
  g0 : 0 < g
  gap : ∀ x ψ, g * (ev ψ (1 - pr x)).re ≤ (ev ψ (k x)).re
  odd1 : ∀ b, pr (p b) * T b * pr (p b) = 0
  odd2 : ∀ b, pr (q b) * T b * pr (q b) = 0
  τ0 : 0 ≤ τ
  κ0 : 0 ≤ κ₁
  D0 : 0 ≤ D
  kn : ∀ x, ‖k x‖ ≤ κ₁
  tn : ∀ b, ‖T b‖ ≤ τ
  deg : ∀ z, ∑ b, (if z ∈ ({p b, q b} : Finset Λ) then (1 : ℝ) else 0) ≤ D

variable {k pr : Λ → Mat (Λ ×ₗ A)} {T : B → Mat (Λ ×ₗ A)} {p q : B → Λ} {g τ κ₁ D : ℝ}

/-- `P_b = P_x P_y`. -/
def PrB (pr : Λ → Mat (Λ ×ₗ A)) (p q : B → Λ) (b : B) : Mat (Λ ×ₗ A) := pr (p b) * pr (q b)
/-- `G_b = Q_b T_b Q_b`, `Q_b = 1 - P_b`. -/
def GrB (pr : Λ → Mat (Λ ×ₗ A)) (T : B → Mat (Λ ×ₗ A)) (p q : B → Λ) (b : B) : Mat (Λ ×ₗ A) := (1 - PrB pr p q b) * T b * (1 - PrB pr p q b)

/-- `y_b = - k_b^{-1} T_b P_b`. -/
structure Gen (k pr : Λ → Mat (Λ ×ₗ A)) (T : B → Mat (Λ ×ₗ A)) (p q : B → Λ) (c : ℝ) (y : B → Mat (Λ ×ₗ A)) : Prop where
  loc : ∀ b, Loc {p b, q b} (y b)
  Py : ∀ b, PrB pr p q b * y b = 0
  yP : ∀ b, y b * PrB pr p q b = y b
  ky : ∀ b, (k (p b) + k (q b)) * y b = -(T b * PrB pr p q b)
  yk : ∀ b, y b * (k (p b) + k (q b)) = 0
  nor : ∀ b, ‖y b‖ ≤ c

theorem Loc_H {Z : Finset Λ} {F : Mat (Λ ×ₗ A)} (h : Loc Z F) : Loc Z Fᴴ := by
  refine ⟨fun G hG => ?_, ?_⟩
  · have h1 := h.1 Gᴴ fun x hx α => by
      obtain ⟨a1, a2⟩ := hG x hx α
      exact ⟨by have := congrArg conjTranspose a2.eq; rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at this; exact this.symm,
        by have := congrArg conjTranspose a1.eq; rw [conjTranspose_mul, conjTranspose_mul] at this; exact this.symm⟩
    have := congrArg conjTranspose h1.eq
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at this; exact this.symm
  · have := congrArg conjTranspose h.2.eq
    rw [conjTranspose_mul, conjTranspose_mul, P_H] at this; exact this.symm

namespace Sys
variable (S : Sys k pr T p q g τ κ₁ D)
include S

theorem pcomm (b : B) : Commute (pr (p b)) (pr (q b)) := Loc_comm (disjoint_singleton.2 (S.ne b)) (S.ploc _) (S.ploc _)
theorem PbH (b : B) : (PrB pr p q b)ᴴ = PrB pr p q b := by unfold PrB; rw [conjTranspose_mul, S.pH, S.pH]; exact (S.pcomm b).eq.symm
theorem PbP (b : B) : PrB pr p q b * PrB pr p q b = PrB pr p q b := by
  unfold PrB
  calc _ = pr (p b) * (pr (q b) * pr (p b)) * pr (q b) := by noncomm_ring
    _ = (pr (p b) * pr (p b)) * (pr (q b) * pr (q b)) := by rw [← (S.pcomm b).eq]; noncomm_ring
    _ = _ := by rw [S.pp, S.pp]
theorem Pbloc (b : B) : Loc {p b, q b} (PrB pr p q b) := ((S.ploc _).mono (by simp)).mul ((S.ploc _).mono (by simp))
theorem pk (x : Λ) : pr x * k x = 0 := by have := congrArg conjTranspose (S.kp x); rwa [conjTranspose_mul, S.kH, S.pH, conjTranspose_zero] at this
theorem kcomm (b : B) : Commute (k (q b)) (pr (p b)) := (Loc_comm (disjoint_singleton.2 (S.ne b)) (S.ploc _) (S.kloc _)).symm
theorem kbP (b : B) : (k (p b) + k (q b)) * PrB pr p q b = 0 := by
  unfold PrB
  rw [add_mul, ← mul_assoc, S.kp, zero_mul, ← mul_assoc, (S.kcomm b).eq, mul_assoc, S.kp, mul_zero, add_zero]
theorem Pkb (b : B) : PrB pr p q b * (k (p b) + k (q b)) = 0 := by
  have := congrArg conjTranspose (S.kbP b); rwa [conjTranspose_mul, conjTranspose_add, S.kH, S.kH, S.PbH, conjTranspose_zero] at this
theorem PTP (b : B) : PrB pr p q b * T b * PrB pr p q b = 0 := by
  calc _ = (pr (q b) * pr (p b)) * T b * (pr (p b) * pr (q b)) := by rw [← (S.pcomm b).eq]; rfl
    _ = pr (q b) * (pr (p b) * T b * pr (p b)) * pr (q b) := by simp only [mul_assoc]
    _ = 0 := by rw [S.odd1, mul_zero, zero_mul]
theorem pn (x : Λ) : ‖pr x‖ ≤ 1 := norm_le_of_ev zero_le_one fun ψ => by
  rw [← ev_sq, S.pH, S.pp, one_pow, one_mul]
  have := ev_proj (X := 1 - pr x) (by rw [conjTranspose_sub, conjTranspose_one, S.pH]) (by rw [sub_mul, one_mul, mul_sub, mul_one, S.pp, sub_self, sub_zero]) ψ
  rw [ev_sub, Complex.sub_re] at this; linarith
theorem Pbn (b : B) : ‖PrB pr p q b‖ ≤ 1 := (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul (S.pn _) (S.pn _) (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul 1)))
theorem TG (b : B) : T b - GrB pr T p q b = PrB pr p q b * T b + T b * PrB pr p q b := by
  have : GrB pr T p q b = T b - PrB pr p q b * T b - T b * PrB pr p q b + PrB pr p q b * T b * PrB pr p q b := by unfold GrB; noncomm_ring
  rw [this, S.PTP]; abel
theorem TGn (b : B) : ‖T b - GrB pr T p q b‖ ≤ 2 * τ := by
  rw [S.TG, two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul (S.Pbn b) (S.tn b) (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _)))
  · exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul (S.tn b) (S.Pbn b) (norm_nonneg _) S.τ0).trans (le_of_eq (mul_one _)))
theorem TGloc (b : B) : Loc {p b, q b} (T b - GrB pr T p q b) := by rw [S.TG]; exact ((S.Pbloc b).mul (S.tloc b)).add ((S.tloc b).mul (S.Pbloc b))

/-- **The generator exists.** -/
theorem exists_gen : ∃ y, Gen k pr T p q (τ / min g 1) y := by
  have g1 : 0 < min g 1 := lt_min S.g0 one_pos
  have h : ∀ b, ∃ y : Mat (Λ ×ₗ A), Loc {p b, q b} y ∧ PrB pr p q b * y = 0 ∧ y * PrB pr p q b = y ∧ (k (p b) + k (q b)) * y = -(T b * PrB pr p q b) ∧ y * (k (p b) + k (q b)) = 0 ∧ ‖y‖ ≤ τ / min g 1 := fun b => by
    set P₀ := PrB pr p q b with hP
    set k₀ := k (p b) + k (q b) with hk
    have PH' : P₀ᴴ = P₀ := S.PbH b
    have PP' : P₀ * P₀ = P₀ := S.PbP b
    have Pk' : P₀ * k₀ = 0 := S.Pkb b
    have PT' : P₀ * T b * P₀ = 0 := S.PTP b
    have MH : (k₀ + P₀)ᴴ = k₀ + P₀ := by rw [conjTranspose_add, PH', hk, conjTranspose_add, S.kH, S.kH]
    have low : ∀ ψ, min g 1 * (ev ψ 1).re ≤ (ev ψ (k₀ + P₀)).re := fun ψ => by
      have a1 := S.gap (p b) ψ
      have a2 := S.gap (q b) ψ
      have a3 := ev_proj (X := P₀) (S.PbH b) (S.PbP b) ψ
      have a4 := ev_proj (X := 1 - P₀) (by rw [conjTranspose_sub, conjTranspose_one, PH']) (by rw [sub_mul, one_mul, mul_sub, mul_one, PP', sub_self, sub_zero]) ψ
      have c1 : Commute (1 - pr (p b)) (1 - pr (q b)) := ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (S.pcomm b)))
      have q1 : ∀ x, (1 - pr x) * (1 - pr x) = 1 - pr x := fun x => by rw [sub_mul, one_mul, mul_sub, mul_one, S.pp, sub_self, sub_zero]
      have a5 := ev_proj (X := (1 - pr (p b)) * (1 - pr (q b))) (by rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_sub, conjTranspose_one, S.pH, S.pH]; exact c1.eq.symm)
        (by
          calc _ = (1 - pr (p b)) * ((1 - pr (q b)) * (1 - pr (p b))) * (1 - pr (q b)) := by simp only [mul_assoc]
            _ = ((1 - pr (p b)) * (1 - pr (p b))) * ((1 - pr (q b)) * (1 - pr (q b))) := by rw [← c1.eq]; simp only [mul_assoc]
            _ = _ := by rw [q1, q1]) ψ
      have e : (1 - pr (p b)) * (1 - pr (q b)) = (1 - pr (p b)) + (1 - pr (q b)) - (1 - P₀) := by rw [hP]; unfold PrB; noncomm_ring
      rw [e, ev_sub, ev_add, Complex.sub_re, Complex.add_re] at a5
      rw [ev_add, hk, ev_add, Complex.add_re, Complex.add_re]
      have a6 : (ev ψ (1 - P₀)).re + (ev ψ P₀).re = (ev ψ 1).re := by rw [ev_sub, Complex.sub_re]; ring
      rw [← a6, mul_add]
      have a7 : min g 1 * (ev ψ (1 - P₀)).re ≤ g * (ev ψ (1 - P₀)).re := mul_le_mul_of_nonneg_right (min_le_left _ _) a4
      have a8 : min g 1 * (ev ψ P₀).re ≤ 1 * (ev ψ P₀).re := mul_le_mul_of_nonneg_right (min_le_right _ _) a3
      have a9 := mul_le_mul_of_nonneg_left a5 S.g0.le
      nlinarith
    obtain ⟨R, r1, r2, r3⟩ := exists_res MH g1 low
    have PM : P₀ * (k₀ + P₀) = P₀ := by rw [mul_add, Pk', PP', zero_add]
    have PR : P₀ * R = P₀ := by
      calc P₀ * R = P₀ * (k₀ + P₀) * R := by rw [PM]
        _ = P₀ := by rw [mul_assoc, r2, mul_one]
    have l1 : Loc {p b, q b} (k₀ + P₀) := (((S.kloc _).mono (by simp)).add ((S.kloc _).mono (by simp))).add (S.Pbloc b)
    have Py : P₀ * -(R * T b * P₀) = 0 := by rw [mul_neg, ← mul_assoc, ← mul_assoc, PR, PT', neg_zero]
    refine ⟨-(R * T b * P₀), (((l1.inv r1 r2).mul (S.tloc b)).mul (S.Pbloc b)).neg, Py, by rw [neg_mul, mul_assoc, PP'], ?_, by rw [neg_mul, mul_assoc, Pk', mul_zero, neg_zero], ?_⟩
    · have : k₀ * -(R * T b * P₀) = (k₀ + P₀) * -(R * T b * P₀) := by rw [add_mul k₀ P₀, Py, add_zero]
      rw [this, mul_neg, ← mul_assoc, ← mul_assoc, r2, one_mul]
    · rw [norm_neg]
      calc _ ≤ ‖R * T b‖ * ‖P₀‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖R * T b‖ * 1 := mul_le_mul_of_nonneg_left (S.Pbn b) (norm_nonneg _)
        _ ≤ 1 / min g 1 * τ := by rw [mul_one]; exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul r3 (S.tn b) (norm_nonneg _) (by positivity))
        _ = _ := by ring
  choose y h1 h2 h3 h4 h5 h6 using h
  exact ⟨y, h1, h2, h3, h4, h5, h6⟩
end Sys

/-- `v_b = y_b* - y_b`. -/
def vb (y : B → Mat (Λ ×ₗ A)) (b : B) : Mat (Λ ×ₗ A) := (y b)ᴴ - y b
/-- `V = - W = ∑_b (y_b* - y_b)`. -/
def Vv (y : B → Mat (Λ ×ₗ A)) : Mat (Λ ×ₗ A) := ∑ b, vb y b

theorem Vv_H (y : B → Mat (Λ ×ₗ A)) : (Vv y)ᴴ = -Vv y := by
  unfold Vv vb; rw [conjTranspose_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun b _ => by rw [conjTranspose_sub, conjTranspose_conjTranspose, neg_sub]

variable {c : ℝ} {y : B → Mat (Λ ×ₗ A)}
theorem Gen.vloc (h : Gen k pr T p q c y) (b : B) : Loc {p b, q b} (vb y b) := (Loc_H (h.loc b)).sub (h.loc b)
theorem Gen.vn (h : Gen k pr T p q c y) (b : B) : ‖vb y b‖ ≤ 2 * c := by
  unfold vb; refine (norm_sub_le _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]; linarith [h.nor b]

/-- `[V, K] = -(T - G)`. -/
theorem Gen.adK (h : Gen k pr T p q c y) (S : Sys k pr T p q g τ κ₁ D) : ad (Vv y) (∑ x, k x) = -∑ b, (T b - GrB pr T p q b) := by
  unfold Vv; rw [ad_sumL, ← sum_neg_distrib]
  refine sum_congr rfl fun b _ => ?_
  have h1 : ∑ x, k x = (k (p b) + k (q b)) + ∑ x ∈ univ \ {p b, q b}, k x := by
    rw [add_comm, ← sum_pair (f := k) (S.ne b), sum_sdiff (subset_univ _)]
  have h2 : ad (vb y b) (∑ x ∈ univ \ {p b, q b}, k x) = 0 := by
    rw [ad_sum]; refine sum_eq_zero fun x hx => ?_
    have hx' : Disjoint ({p b, q b} : Finset Λ) {x} := disjoint_singleton_right.2 (mem_sdiff.1 hx).2
    exact sub_eq_zero.2 (Loc_comm hx' (h.vloc b) (S.kloc x)).eq
  have hk : (k (p b) + k (q b))ᴴ = k (p b) + k (q b) := by rw [conjTranspose_add, S.kH, S.kH]
  have a1 : (y b)ᴴ * (k (p b) + k (q b)) = -(PrB pr p q b * T b) := by
    have := congrArg conjTranspose (h.ky b); rwa [conjTranspose_mul, hk, conjTranspose_neg, conjTranspose_mul, S.PbH, S.tH] at this
  have a2 : (k (p b) + k (q b)) * (y b)ᴴ = 0 := by
    have := congrArg conjTranspose (h.yk b); rwa [conjTranspose_mul, hk, conjTranspose_zero] at this
  rw [h1, ad_add, h2, add_zero]
  unfold ad vb; rw [sub_mul, mul_sub, a1, a2, h.yk, h.ky, S.TG]; abel
end sys
end EF
