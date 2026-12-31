/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroConductivity.Rule
import ZeroConductivity.Ham

/-!
# Two identities for thermal correlations

`cur_cur`: `Tr (e^{-(β-τ)H} j_b e^{-τH} j_b') = 2 Tr (e^{-(β-τ)H} P_b* e^{-τH} P_b')`, from the pseudospin.
`ward`: `∫_0^β Tr (e^{-(β-τ)H} X e^{-τH} [H, ρ]) dτ = Tr (e^{-βH} [X, ρ])`, the conservation of charge.
-/

open Matrix Finset Filter Topology MeasureTheory
open scoped Kronecker ComplexOrder Matrix.Norms.Operator

namespace ZeroConductivity

section General
variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]

/-- `Tr (e^{-(β-τ)H} X e^{-τH} Y)`. -/
noncomputable def cor (H : Matrix n n ℂ) (β τ : ℝ) (X Y : Matrix n n ℂ) : ℂ :=
  trace (NormedSpace.exp ((β - τ) • -H) * X * NormedSpace.exp (τ • -H) * Y)

/-- The trace as a continuous linear map. -/
noncomputable def trL : Matrix n n ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (traceLinearMap n ℝ ℂ)

omit [DecidableEq n] [Nonempty n] in
theorem trL_apply (X : Matrix n n ℂ) : trL X = trace X := rfl

omit [Nonempty n] in
theorem cor_continuous (H X Y : Matrix n n ℂ) (β : ℝ) : Continuous fun τ => cor H β τ X Y := by
  have h : Continuous fun Z : Matrix n n ℂ => NormedSpace.exp Z := by
    letI : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
    exact NormedSpace.exp_continuous
  have h1 : Continuous fun τ : ℝ => NormedSpace.exp ((β - τ) • -H) := h.comp (by fun_prop)
  have h2 : Continuous fun τ : ℝ => NormedSpace.exp (τ • -H) := h.comp (by fun_prop)
  exact (((h1.mul continuous_const).mul h2).mul continuous_const).matrix_trace

omit [Nonempty n] in
/-- **The conservation law**, integrated over the time circle. -/
theorem ward (H X R : Matrix n n ℂ) (β : ℝ) :
    ∫ τ in (0 : ℝ)..β, cor H β τ X (H * R - R * H) = trace (NormedSpace.exp (β • -H) * (X * R - R * X)) := by
  have e1 : ∀ τ : ℝ, HasDerivAt (fun s : ℝ => NormedSpace.exp (s • -H)) (NormedSpace.exp (τ • -H) * -H) τ := fun τ =>
    hasDerivAt_exp_smul_const (𝕂 := ℝ) (-H) τ
  have e2 : ∀ τ : ℝ, HasDerivAt (fun s : ℝ => NormedSpace.exp ((β - s) • -H)) (-(NormedSpace.exp ((β - τ) • -H) * -H)) τ := fun τ =>
    HasDerivAt.comp_const_sub β τ (e1 (β - τ))
  have e3 : ∀ τ : ℝ, HasDerivAt (fun s : ℝ => -cor H β s X R) (cor H β τ X (H * R - R * H)) τ := fun τ => by
    have h := ((((e2 τ).mul_const X).fun_mul (e1 τ)).mul_const R)
    have h1 := (trL.hasFDerivAt.comp_hasDerivAt τ h).fun_neg
    refine h1.congr_deriv ?_
    set A := NormedSpace.exp ((β - τ) • -H)
    set B := NormedSpace.exp (τ • -H)
    have hc : A * H = H * A := by
      have : Commute H ((β - τ) • -H) := ((Commute.refl H).neg_right).smul_right _
      exact (this.exp_right).symm.eq
    have t1 : trace (A * H * X * B * R) = trace (A * X * B * (R * H)) := by
      rw [hc, mul_assoc, mul_assoc, mul_assoc, trace_mul_comm]; simp only [mul_assoc]
    change -trace ((-(A * -H) * X * B + A * X * (B * -H)) * R) = trace (A * X * B * (H * R - R * H))
    rw [show -(A * -H) * X * B + A * X * (B * -H) = A * H * X * B - A * X * B * H by noncomm_ring, sub_mul, trace_sub, t1,
      mul_sub, trace_sub, neg_sub]
    simp only [mul_assoc]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => e3 τ) ((cor_continuous H X _ β).intervalIntegrable _ _)]
  simp only [cor, sub_self, zero_smul, NormedSpace.exp_zero, sub_zero, one_mul, mul_one]
  rw [mul_sub, trace_sub, neg_sub_neg, ← mul_assoc, show X * NormedSpace.exp (β • -H) * R = X * (NormedSpace.exp (β • -H) * R) by
    rw [mul_assoc], trace_mul_comm X]
  simp only [mul_assoc]

omit [Nonempty n] in
/-- An operator that commutes with `H` can be moved around the time circle. -/
theorem cor_invariant {H Q : Matrix n n ℂ} (h : cm Q H = 0) (X Y : Matrix n n ℂ) (β τ : ℝ) :
    cor H β τ (cm Q X) Y + cor H β τ X (cm Q Y) = 0 := by
  have hQ : Commute Q H := sub_eq_zero.1 h
  have hc : ∀ s : ℝ, Q * NormedSpace.exp (s • -H) = NormedSpace.exp (s • -H) * Q := fun s =>
    ((hQ.neg_right.smul_right s).exp_right).eq
  unfold cor
  set A := NormedSpace.exp ((β - τ) • -H)
  set B := NormedSpace.exp (τ • -H)
  have hA : Q * A = A * Q := hc _
  have hB : Q * B = B * Q := hc _
  rw [← trace_add, cm_apply, cm_apply]
  have e : A * (Q * X - X * Q) * B * Y + A * X * B * (Q * Y - Y * Q) = Q * (A * X * B * Y) - (A * X * B * Y) * Q := by
    calc _ = (A * Q) * X * B * Y - A * X * (Q * B) * Y + A * X * (B * Q) * Y - A * X * B * Y * Q := by noncomm_ring
      _ = _ := by rw [← hA, hB]; noncomm_ring
  rw [e, trace_sub, trace_mul_comm Q, sub_self]

end General

variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

/-- On a graph with two sublattices the Hamiltonian commutes with `η⁺`. -/
theorem etaP_HK {K : Λ → Λ → ℝ} (hKs : ∀ x y, K x y = K y x) {ε : Λ → ℂ} (hε : ∀ x y, K x y ≠ 0 → ε x + ε y = 0) (U : ℝ) :
    cm (etaP dE ε) (HK K U) = 0 := by
  have h1 : cm (etaP dE ε) (Kin K) = 0 := by
    have e1 : cm (etaP dE ε) (Kin K) = - ∑ x, ∑ y, ((K x y : ℝ) : ℂ) • ε y • pr (dE (Λ := Λ)) x y := by
      simp only [Kin, map_sum, map_smul, etaP_hop car, neg_smul, smul_neg, sum_neg_distrib]
    have e2 : ∑ x, ∑ y, ((K x y : ℝ) : ℂ) • ε y • pr (dE (Λ := Λ)) x y = ∑ x, ∑ y, ((K x y : ℝ) : ℂ) • ε x • pr dE x y := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      rw [hKs y x, pr_symm car]
    have e3 : ∑ x, ∑ y, ((K x y : ℝ) : ℂ) • ε y • pr (dE (Λ := Λ)) x y + ∑ x, ∑ y, ((K x y : ℝ) : ℂ) • ε y • pr dE x y = 0 := by
      conv_lhs => arg 1; rw [e2]
      rw [← sum_add_distrib]
      refine sum_eq_zero fun x _ => ?_
      rw [← sum_add_distrib]
      refine sum_eq_zero fun y _ => ?_
      by_cases h : K x y = 0
      · simp [h]
      · rw [← smul_add, ← add_smul, hε x y h, zero_smul, smul_zero]
    rw [← two_smul ℂ, smul_eq_zero] at e3
    rw [e1, e3.resolve_left two_ne_zero, neg_zero]
  rw [HK, map_sub, map_smul, map_sum, h1, sum_eq_zero fun z _ => etaP_int car ε z, smul_zero, sub_zero]

theorem etaM_HK {K : Λ → Λ → ℝ} (hKs : ∀ x y, K x y = K y x) {ε : Λ → ℂ} (hε : ∀ x y, K x y ≠ 0 → ε x + ε y = 0)
    (hr : ∀ x, star (ε x) = ε x) (U : ℝ) : cm (etaM cE ε) (HK K U) = 0 := by
  have h := congrArg conjTranspose (etaP_HK hKs hε U)
  have e : (etaP (dE (Λ := Λ)) ε)ᴴ = etaM cE ε := by
    rw [etaP, conjTranspose_sum, etaM]
    refine sum_congr rfl fun z _ => ?_
    rw [conjTranspose_smul, conjTranspose_mul, dE, dE, conjTranspose_conjTranspose, conjTranspose_conjTranspose, hr]
  rw [cm_apply, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, e, (HK_herm U hKs).eq, conjTranspose_zero] at h
  rw [cm_swap, cm_apply, h, neg_zero]

/-- **The correlation of two currents is the correlation of two pairs.** -/
theorem cur_cur {K : Λ → Λ → ℝ} (hKs : ∀ x y, K x y = K y x) {ε : Λ → ℂ} (hε : ∀ x y, K x y ≠ 0 → ε x + ε y = 0)
    (hr : ∀ x, star (ε x) = ε x) (U β τ : ℝ) {x y x' y' : Λ} (h1 : ε x = 1) (h2 : ε y = -1) (h1' : ε x' = 1) (h2' : ε y' = -1)
    (hn : x' ≠ y') : cor (HK K U) β τ (cur cE dE x y) (cur cE dE x' y') = 2 * cor (HK K U) β τ (prs cE x y) (pr dE x' y') := by
  have h := cor_invariant (etaM_HK hKs hε hr U) (cur cE dE x y) (pr dE x' y') β τ
  rw [etaM_cur car ε h1 h2, etaM_pr' car ε hn h1' h2'] at h
  have e1 : cor (HK K U) β τ ((2 * Complex.I) • prs cE x y) (pr dE x' y') = 2 * Complex.I * cor (HK K U) β τ (prs cE x y) (pr dE x' y') := by
    unfold cor; rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, trace_smul, smul_eq_mul]
  have e2 : cor (HK K U) β τ (cur cE dE x y) ((-Complex.I) • cur cE dE x' y')
      = -Complex.I * cor (HK K U) β τ (cur cE dE x y) (cur cE dE x' y') := by
    unfold cor; rw [mul_smul_comm, trace_smul, smul_eq_mul]
  rw [e1, e2] at h
  refine mul_left_cancel₀ Complex.I_ne_zero ?_
  linear_combination -h

/-- `[H, ρ_θ] = ∑ K_{xy} (θ_x - θ_y) ∑_s c*_{xs} c_{ys}`. -/
theorem HK_chg (K : Λ → Λ → ℝ) (U : ℝ) (θ : Λ → ℂ) :
    HK K U * chg cE dE θ - chg cE dE θ * HK K U = ∑ x, ∑ y, ((K x y : ℝ) : ℂ) • (θ x - θ y) • hop cE dE x y := by
  have h : cm (chg (cE (Λ := Λ)) dE θ) (HK K U) = - ∑ x, ∑ y, ((K x y : ℝ) : ℂ) • (θ x - θ y) • hop cE dE x y := by
    rw [HK, map_sub, map_smul, map_sum, sum_eq_zero fun z _ => by rw [cm_mul, map_sub, chg_num car, cm_one]; simp, smul_zero, zero_sub]
    simp only [Kin, map_sum, map_smul, chg_hop car]
  rw [← cm_apply, cm_swap, h, neg_neg]

end ZeroConductivity
