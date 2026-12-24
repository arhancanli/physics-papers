/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Dressing.Generator

/-!
# Theorem A: the dressed Hamiltonian up to third order, uniformly in the volume and the phases

`dress`: `e^{λV} (K + λT) e^{-λV} = K + λ G + (λ²/2) [V, T + G] + λ³ R`, `QE 1 R C`: `R` is a sum of even local terms `R_Z` with `∑_{Z ∋ z} ‖R_Z‖ e^{|Z|} ≤ C` for every block `z`.
`At_near`: `‖e^{tV} F e^{-tV} - F‖ ≤ C t ‖F‖` for an operator of one block.
-/

open Matrix Finset Filter Topology
open scoped ComplexConjugate Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section lin
variable {n : Type} [Fintype n] [DecidableEq n]
theorem At_add (V F G : Matrix n n ℂ) (t : ℝ) : At V t (F + G) = At V t F + At V t G := by unfold At; noncomm_ring
theorem At_sub (V F G : Matrix n n ℂ) (t : ℝ) : At V t (F - G) = At V t F - At V t G := by unfold At; noncomm_ring
theorem At_smul (V F : Matrix n n ℂ) (t : ℝ) (c : ℂ) : At V t (c • F) = c • At V t F := by unfold At; rw [mul_smul_comm, smul_mul_assoc]
theorem At_mul (V F G : Matrix n n ℂ) (t : ℝ) : At V t (F * G) = At V t F * At V t G := by
  unfold At
  calc _ = ee V t * F * 1 * G * ee V (-t) := by noncomm_ring
    _ = ee V t * F * (ee V (-t) * ee V t) * G * ee V (-t) := by rw [ee_add, neg_add_cancel, ee_zero]
    _ = _ := by noncomm_ring
end lin

section dress
variable {Λ A : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A] [LinearOrder A]

/-- A sum of strictly local terms. -/
theorem QE_sum {κ : Type} [Fintype κ] {Z : κ → Finset Λ} {t : κ → Mat (Λ ×ₗ A)} (h1 : ∀ j, Loc (Z j) (t j)) (h2 : ∀ j, (Z j).Nonempty) {θ m M D : ℝ} (hθ : 0 ≤ θ)
    (hm : ∀ j, ((Z j).card : ℝ) ≤ m) (hM0 : 0 ≤ M) (hM : ∀ j, ‖t j‖ ≤ M) (hD : ∀ z, ∑ j, (if z ∈ Z j then (1 : ℝ) else 0) ≤ D) : QE θ (∑ j, t j) (D * (M * Real.exp (θ * m))) := by
  refine QE_fam h1 (fun j => Or.inl (h2 j)) fun z => ?_
  calc _ ≤ ∑ j, (if z ∈ Z j then (1 : ℝ) else 0) * (M * Real.exp (θ * m)) := sum_le_sum fun j _ => by
        split_ifs
        · rw [one_mul]; exact mul_le_mul (hM j) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hm j) hθ)) (Real.exp_pos _).le hM0
        · rw [zero_mul]
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hD z) (by positivity)

variable {B : Type} [Fintype B] {k pr : Λ → Mat (Λ ×ₗ A)} {T : B → Mat (Λ ×ₗ A)} {p q : B → Λ} {g τ κ₁ D c : ℝ} {y : B → Mat (Λ ×ₗ A)}

theorem two_card (b : B) : ((({p b, q b} : Finset Λ).card : ℕ) : ℝ) ≤ 2 := by exact_mod_cast card_le_two

/-- The size of the generator at one block. -/
theorem Gen.nu (S : Sys k pr T p q g τ κ₁ D) (h : Gen k pr T p q c y) (hc : 0 ≤ c) (z : Λ) :
    ∑ b, (if z ∈ ({p b, q b} : Finset Λ) then ‖vb y b‖ * Real.exp (5 * (((({p b, q b} : Finset Λ).card : ℕ) : ℝ) - 1)) else 0) ≤ D * (2 * c * Real.exp 5) + 1 := by
  calc _ ≤ ∑ b, (if z ∈ ({p b, q b} : Finset Λ) then (1 : ℝ) else 0) * (2 * c * Real.exp 5) := sum_le_sum fun b _ => by
        split_ifs
        · rw [one_mul]
          exact mul_le_mul (h.vn b) (Real.exp_le_exp.2 (by linarith [two_card (p := p) (q := q) b])) (Real.exp_pos _).le (by linarith)
        · rw [zero_mul]
    _ ≤ D * (2 * c * Real.exp 5) := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (S.deg z) (by positivity)
    _ ≤ _ := by linarith

/-- The constant `8ν`. -/
def cN (c D : ℝ) : ℝ := 8 * (D * (2 * c * Real.exp 5) + 1)
/-- The constant of Theorem A. -/
def cR (c τ D : ℝ) : ℝ := cN c D ^ 2 * (D * (2 * τ * Real.exp 8)) * Real.exp 2 + cN c D ^ 3 * (D * (τ * Real.exp 10)) * Real.exp 2 + cN c D ^ 2 * (D * (τ * Real.exp 10))

theorem cN_pos {c D : ℝ} (hc : 0 ≤ c) (hD : 0 ≤ D) : 8 ≤ cN c D := by
  have : 0 ≤ D * (2 * c * Real.exp 5) := by positivity
  unfold cN; linarith

/-- **Theorem A.** `λ ≤ 4 / cN`; `c` bounds `‖y_b‖`; nothing depends on the volume, the phases or `‖k_x‖`. -/
theorem dress (S : Sys k pr T p q g τ κ₁ D) (h : Gen k pr T p q c y) (hc : 0 ≤ c) {lam : ℝ} (l0 : 0 < lam) (l1 : lam * cN c D ≤ 4) :
    ∃ R, QE 1 R (cR c τ D) ∧ At (Vv y) lam (∑ x, k x + (lam : ℂ) • ∑ b, T b)
      = ∑ x, k x + (lam : ℂ) • ∑ b, GrB pr T p q b + ((lam ^ 2 / 2 : ℝ) : ℂ) • ad (Vv y) (∑ b, T b + ∑ b, GrB pr T p q b) + ((lam ^ 3 : ℝ) : ℂ) • R := by
  have τ0 := S.τ0
  have D0 := S.D0
  set ν := D * (2 * c * Real.exp 5) + 1 with hν
  have ν0 : 0 < ν := by rw [hν]; positivity
  have eN : cN c D = 8 * ν := rfl
  have N8 := cN_pos hc D0
  have N0 : 0 ≤ cN c D := by linarith
  have lν : 2 * ν * lam ≤ 1 := by rw [eN] at l1; linarith
  have lam1 : lam ≤ 1 := by nlinarith
  have hy := h.vloc
  have hn := h.nu S hc
  have two : ∀ b, ((({p b, q b} : Finset Λ).card : ℕ) : ℝ) ≤ 2 := two_card (p := p) (q := q)
  have ne2 : ∀ b, ({p b, q b} : Finset Λ).Nonempty := fun b => ⟨p b, by simp⟩
  -- the commutator and the conjugation
  have adE : ∀ (θ θ' e : ℝ) (F : Mat (Λ ×ₗ A)), 0 ≤ θ → θ ≤ 5 → θ' = θ + 1 → 0 ≤ e → QE θ' F e → QE θ (ad (Vv y) F) (cN c D * e) := fun θ θ' e F a1 a2 a0 a3 a4 =>
    QE_mono (QE_ad hy ν0.le zero_le_two two hn ν0 a1 a2 a3 (a0 ▸ a4)) (le_refl _) (le_of_eq (by rw [eN]; ring))
  have AtE : ∀ (e : ℝ) (F : Mat (Λ ×ₗ A)), 0 ≤ e → QE 2 F e → ∀ s, 0 ≤ s → s ≤ lam → QE 1 (At (Vv y) s F) (e * Real.exp 2) := fun e F a1 a2 s s0 s1 => by
    have b1 : 2 * ν * s ≤ 1 := (mul_le_mul_of_nonneg_left s1 (by linarith)).trans lν
    refine QE_mono (QE_At hy ν0.le zero_le_two two hn zero_le_one s0 (by linarith) a1 (QE_mono a2 (by linarith) (le_refl _))) (le_refl _) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) a1)
    nlinarith
  set e1 := D * (2 * τ * Real.exp 8) with he1
  set e2 := D * (τ * Real.exp 10) with he2
  have e10 : 0 ≤ e1 := by rw [he1]; positivity
  have e20 : 0 ≤ e2 := by rw [he2]; positivity
  have K1 : QE 4 (ad (Vv y) (∑ x, k x)) e1 := by
    rw [h.adK S]
    exact QE_neg (QE_mono (QE_sum S.TGloc ne2 (θ := 4) (m := 2) (by norm_num) two (by linarith) S.TGn S.deg) (le_refl _) (le_of_eq (by rw [he1]; norm_num)))
  have K2 := adE 3 4 _ _ (by norm_num) (by norm_num) (by norm_num) e10 K1
  have K3 := adE 2 3 _ _ (by norm_num) (by norm_num) (by norm_num) (mul_nonneg N0 e10) K2
  have T0 : QE 5 (∑ b, T b) e2 := QE_mono (QE_sum S.tloc ne2 (θ := 5) (m := 2) (by norm_num) two τ0 S.tn S.deg) (le_refl _) (le_of_eq (by rw [he2]; norm_num))
  have T1 := adE 4 5 _ _ (by norm_num) (by norm_num) (by norm_num) e20 T0
  have T2 := adE 3 4 _ _ (by norm_num) (by norm_num) (by norm_num) (mul_nonneg N0 e20) T1
  have T3 := adE 2 3 _ _ (by norm_num) (by norm_num) (by norm_num) (mul_nonneg N0 (mul_nonneg N0 e20)) T2
  have r1 := QE_taylor (Vv y) (∑ x, k x) zero_le_one (mul_nonneg (mul_nonneg N0 (mul_nonneg N0 e10)) (Real.exp_pos 2).le) l0.le (AtE _ _ (mul_nonneg N0 (mul_nonneg N0 e10)) K3)
  have r2 := QE_taylor (Vv y) (∑ b, T b) zero_le_one (mul_nonneg (mul_nonneg N0 (mul_nonneg N0 (mul_nonneg N0 e20))) (Real.exp_pos 2).le) l0.le (AtE _ _ (mul_nonneg N0 (mul_nonneg N0 (mul_nonneg N0 e20))) T3)
  set ρ1 := At (Vv y) lam (∑ x, k x) - ∑ x, k x - (lam : ℂ) • ad (Vv y) (∑ x, k x) - ((lam ^ 2 / 2 : ℝ) : ℂ) • ad (Vv y) (ad (Vv y) (∑ x, k x)) with hρ1
  set ρ2 := At (Vv y) lam (∑ b, T b) - ∑ b, T b - (lam : ℂ) • ad (Vv y) (∑ b, T b) - ((lam ^ 2 / 2 : ℝ) : ℂ) • ad (Vv y) (ad (Vv y) (∑ b, T b)) with hρ2
  have l3 : 0 < lam ^ 3 := by positivity
  refine ⟨(((lam ^ 3)⁻¹ : ℝ) : ℂ) • (ρ1 + (lam : ℂ) • ρ2) + ((1 / 2 : ℝ) : ℂ) • ad (Vv y) (ad (Vv y) (∑ b, T b)), ?_, ?_⟩
  · refine QE_mono (QE_add (QE_smul (QE_add r1 (QE_smul r2 _)) _) (QE_smul (QE_mono T2 (by norm_num) (le_refl _)) _)) (le_refl _) ?_
    rw [Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos l0, abs_of_pos (inv_pos.2 l3), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have f1 : (lam ^ 3)⁻¹ * (lam ^ 3 * (cN c D * (cN c D * e1) * Real.exp 2) + lam * (lam ^ 3 * (cN c D * (cN c D * (cN c D * e2)) * Real.exp 2)))
        = cN c D * (cN c D * e1) * Real.exp 2 + lam * (cN c D * (cN c D * (cN c D * e2)) * Real.exp 2) := by field_simp
    rw [f1]
    have f2 : 0 ≤ cN c D * (cN c D * (cN c D * e2)) * Real.exp 2 := mul_nonneg (mul_nonneg N0 (mul_nonneg N0 (mul_nonneg N0 e20))) (Real.exp_pos 2).le
    have f3 := mul_le_mul_of_nonneg_right lam1 f2
    have f4 : 0 ≤ cN c D * (cN c D * e2) := mul_nonneg N0 (mul_nonneg N0 e20)
    have f5 : cR c τ D = cN c D * (cN c D * e1) * Real.exp 2 + cN c D * (cN c D * (cN c D * e2)) * Real.exp 2 + cN c D * (cN c D * e2) := by unfold cR; rw [he1, he2]; ring
    rw [f5]; linarith
  · have i1 : ((lam ^ 3 : ℝ) : ℂ) • (((lam ^ 3)⁻¹ : ℝ) : ℂ) • (ρ1 + (lam : ℂ) • ρ2) = ρ1 + (lam : ℂ) • ρ2 := by
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ l3.ne', Complex.ofReal_one, one_smul]
    have i2 : ad (Vv y) (∑ x, k x) = ∑ b, GrB pr T p q b - ∑ b, T b := by rw [h.adK S, sum_sub_distrib, neg_sub]
    rw [smul_add _ _ (((1 / 2 : ℝ) : ℂ) • _), i1, At_add, At_smul, hρ1, hρ2, i2]
    simp only [ad_sub, ad_add]
    generalize At (Vv y) lam (∑ x, k x) = X1
    generalize At (Vv y) lam (∑ b, T b) = X2
    generalize ad (Vv y) (ad (Vv y) (∑ b, T b)) = X3
    generalize ad (Vv y) (∑ b, T b) = X4
    generalize ad (Vv y) (∑ b, GrB pr T p q b) = X5
    push_cast
    module

/-- The commutator of `V` with an operator of one block, uniformly in the volume. -/
theorem Gen.ad_one (S : Sys k pr T p q g τ κ₁ D) (h : Gen k pr T p q c y) (hc : 0 ≤ c) {x : Λ} {F : Mat (Λ ×ₗ A)} (hF : LocO {x} F) : ‖ad (Vv y) F‖ ≤ D * (4 * c) * ‖F‖ := by
  unfold Vv; rw [ad_sumL]
  calc _ ≤ ∑ b, (if x ∈ ({p b, q b} : Finset Λ) then (1 : ℝ) else 0) * (4 * c * ‖F‖) := (norm_sum_le _ _).trans (sum_le_sum fun b _ => by
        split_ifs with hx
        · rw [one_mul]; unfold ad
          calc _ ≤ ‖vb y b * F‖ + ‖F * vb y b‖ := norm_sub_le _ _
            _ ≤ ‖vb y b‖ * ‖F‖ + ‖F‖ * ‖vb y b‖ := add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
            _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (h.vn b) (norm_nonneg F)]
        · have : ad (vb y b) F = 0 := sub_eq_zero.2 (hF _ _ (disjoint_singleton_left.2 hx) (h.vloc b)).symm.eq
          rw [this, norm_zero, zero_mul])
    _ ≤ D * (4 * c * ‖F‖) := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (S.deg x) (by positivity)
    _ = _ := by ring

theorem At_near (S : Sys k pr T p q g τ κ₁ D) (h : Gen k pr T p q c y) (hc : 0 ≤ c) {x : Λ} {F : Mat (Λ ×ₗ A)} (hF : LocO {x} F) {t : ℝ} (ht : 0 ≤ t) :
    ‖At (Vv y) t F - F‖ ≤ D * (4 * c) * ‖F‖ * t := by
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => At (Vv y) s F) (f' := fun s => At (Vv y) s (ad (Vv y) F)) (a := 0) (b := t) (C := D * (4 * c) * ‖F‖)
    (fun s _ => (At_deriv (Vv y) F s).hasDerivWithinAt) (fun s _ => (At_uni_norm (Vv_H y) s _).trans (h.ad_one S hc hF)) t ⟨ht, le_refl _⟩
  rwa [At_zero, sub_zero] at h1
end dress
end EF
