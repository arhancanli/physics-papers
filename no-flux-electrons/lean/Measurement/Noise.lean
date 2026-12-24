/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Measurement.Spin
import XYLocal.Mat

/-!
# The choice of the measurement (matrices only)

`D` = Laplacian, `D' = E D E` its mirror image (`E` = sign of the sublattice), `0 ≤ W ≤ D`, `R = ½ (D⁻¹ + D'⁻¹)`, `Γ = c ((W R W)^{1/2} + ε)`.
**`choice`**: modes `a` with `∑ conj(a_mx) a_my = Γ_xy`, the dual modes `t`, `Γ_xy = 0` between the sublattices, `Γ_xx ≤ c (W_x R_xx^{1/2} + ε)`, and the noise
`2 ∑_m ⟨t_m, κ W D⁻¹ W t_m⟩ ≤ (κ/2c) ∑_x W_x R_xx^{1/2}`.
-/

open Matrix Finset
open scoped ComplexConjugate ComplexOrder MatrixOrder

noncomputable section

namespace EM
open XYT (pd_inv_mul pd_mul_inv half_pos br br_nonneg)

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

theorem tr_psd {A B : Matrix Λ Λ ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (trace (A * B)).re := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hA.nonneg
  rw [star_eq_conjTranspose] at hC
  have h : trace (A * B) = trace (C * B * Cᴴ) := by rw [hC, mul_assoc, trace_mul_comm]
  have h2 := hB.mul_mul_conjTranspose_same C
  rw [h, trace, Complex.re_sum]
  exact sum_nonneg fun x _ => (Complex.le_def.1 (h2.diag_nonneg (i := x))).1

theorem diag_br (X : Matrix Λ Λ ℂ) (x : Λ) : br X (Pi.single x 1) (Pi.single x 1) = X x x := by
  unfold br; simp

/-- `W_x (D⁻¹)_xx ≤ 1` for `W ≤ D`. -/
theorem inv_diag {D : Matrix Λ Λ ℂ} (hD : D.PosDef) {W : Λ → ℝ} (hW : ∀ x, 0 ≤ W x) (hWD : (D - diagonal fun x => (W x : ℂ)).PosSemidef) (x : Λ) :
    0 ≤ (D⁻¹ x x).re ∧ W x * (D⁻¹ x x).re ≤ 1 := by
  have hd : 0 ≤ (D⁻¹ x x).re := (Complex.le_def.1 (hD.inv.posSemidef.diag_nonneg (i := x))).1
  have hdi : D⁻¹ x x = ((D⁻¹ x x).re : ℂ) := Complex.ext rfl (Complex.le_def.1 (hD.inv.posSemidef.diag_nonneg (i := x))).2.symm
  refine ⟨hd, ?_⟩
  let v : Λ → ℂ := D⁻¹ *ᵥ Pi.single x 1
  have h1 := br_nonneg hWD v
  have hv : ∀ y, v y = D⁻¹ y x := fun y => by simp [v]
  have e1 : br D v v = D⁻¹ x x := by
    unfold br
    rw [show D *ᵥ v = Pi.single x 1 by simp only [v]; rw [mulVec_mulVec, pd_mul_inv hD, one_mulVec]]
    rw [dotProduct_single, mul_one, Pi.star_apply, hv, hdi, RCLike.star_def, Complex.conj_ofReal]
  rw [XYT.br_subM, Complex.sub_re, e1] at h1
  have e2 : W x * (D⁻¹ x x).re ^ 2 ≤ (br (diagonal fun x => (W x : ℂ)) v v).re := by
    unfold br; rw [dotProduct, Complex.re_sum]
    have e3 : ∀ y, (star v y * ((diagonal fun x => (W x : ℂ)) *ᵥ v) y).re = W y * Complex.normSq (v y) := fun y => by
      rw [mulVec_diagonal, Pi.star_apply, RCLike.star_def, show conj (v y) * ((W y : ℂ) * v y) = (W y : ℂ) * (conj (v y) * v y) by ring, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp only [e3]
    have e4 : W x * (D⁻¹ x x).re ^ 2 = W x * Complex.normSq (v x) := by rw [hv, hdi, Complex.normSq_ofReal, Complex.ofReal_re]; ring
    rw [e4]
    exact single_le_sum (f := fun y => W y * Complex.normSq (v y)) (fun y _ => mul_nonneg (hW y) (Complex.normSq_nonneg _)) (mem_univ x)
  rcases hd.eq_or_lt with h | h
  · rw [← h, mul_zero]; exact zero_le_one
  · have : 0 ≤ (D⁻¹ x x).re * (1 - W x * (D⁻¹ x x).re) := by nlinarith
    linarith [nonneg_of_mul_nonneg_right this h]

/-- **The choice.** -/
theorem choice {D D' : Matrix Λ Λ ℂ} (hD : D.PosDef) (hD' : D'.PosDef) {s : Λ → ℝ} (hs : ∀ x, s x * s x = 1)
    (hED : diagonal (fun x => (s x : ℂ)) * D * diagonal (fun x => (s x : ℂ)) = D') {W : Λ → ℝ} (hW : ∀ x, 0 ≤ W x)
    {c ε κ : ℝ} (hc : 0 < c) (hε : 0 < ε) (hκ : 0 ≤ κ) :
    ∃ a t : Λ → Λ → ℂ, Bi a t ∧ (∀ x, ∑ m, t m x * a m x = 1 / 2) ∧ (∀ x y, s y = -s x → Gam a x y = 0) ∧
      (∀ x, (Gam a x x).re ≤ c * (W x * Real.sqrt (((D⁻¹ x x).re + (D'⁻¹ x x).re) / 2) + ε)) ∧
      2 * ∑ m, (EF.ev (t m) ((κ : ℂ) • (diagonal (fun x => (W x : ℂ)) * D⁻¹ * diagonal fun x => (W x : ℂ)))).re
        ≤ κ / (2 * c) * ∑ x, W x * Real.sqrt (((D⁻¹ x x).re + (D'⁻¹ x x).re) / 2) := by
  obtain ⟨E, hE⟩ : ∃ E : Matrix Λ Λ ℂ, E = diagonal (fun x => (s x : ℂ)) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Matrix Λ Λ ℂ, w = diagonal (fun x => (W x : ℂ)) := ⟨_, rfl⟩
  have EE : E * E = 1 := by rw [hE, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext x; exact_mod_cast hs x
  have EH : Eᴴ = E := by rw [hE, diagonal_conjTranspose]; congr 1; funext x; simp
  have wH : wᴴ = w := by rw [hw, diagonal_conjTranspose]; congr 1; funext x; simp
  have Ew : E * w = w * E := by rw [hE, hw, diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext x; ring
  rw [← hE] at hED
  rw [← hw]
  have c1 : ∀ X : Matrix Λ Λ ℂ, E * (E * X) = X := fun X => by rw [← mul_assoc, EE, one_mul]
  -- the inverses
  have Di : E * D⁻¹ * E = D'⁻¹ := by
    refine (inv_eq_right_inv ?_).symm
    rw [← hED]
    calc E * D * E * (E * D⁻¹ * E) = E * (D * (E * (E * D⁻¹))) * E := by simp only [mul_assoc]
      _ = 1 := by rw [c1, pd_mul_inv hD, mul_one, EE]
  have Di' : E * D'⁻¹ * E = D⁻¹ := by
    rw [← Di]
    calc E * (E * D⁻¹ * E) * E = E * (E * D⁻¹) * (E * E) := by simp only [mul_assoc]
      _ = _ := by rw [c1, EE, mul_one]
  obtain ⟨R, hR⟩ : ∃ R : Matrix Λ Λ ℂ, R = (1 / 2 : ℂ) • (D⁻¹ + D'⁻¹) := ⟨_, rfl⟩
  have Rp : R.PosSemidef := by rw [hR]; exact (half_pos hD hD').posSemidef
  have ER : E * R * E = R := by rw [hR, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, Di, Di', add_comm]
  obtain ⟨N, hN⟩ : ∃ N : Matrix Λ Λ ℂ, N = w * R * w := ⟨_, rfl⟩
  have Np : N.PosSemidef := by have := Rp.mul_mul_conjTranspose_same w; rwa [wH, ← hN] at this
  have EN : E * N * E = N := by
    rw [hN]
    calc E * (w * R * w) * E = (E * w) * R * (w * E) := by simp only [mul_assoc]
      _ = (w * E) * R * (E * w) := by rw [← Ew]
      _ = w * (E * R * E) * w := by simp only [mul_assoc]
      _ = _ := by rw [ER]
  -- its square root
  obtain ⟨rt, rt2, rtp⟩ : ∃ rt : Matrix Λ Λ ℂ, rt * rt = N ∧ rt.PosSemidef := ⟨CFC.sqrt N, CFC.sqrt_mul_sqrt_self _ Np.nonneg, (CFC.sqrt_nonneg N).posSemidef⟩
  have Ert : E * rt * E = rt := by
    have h1 : (E * rt * E).PosSemidef := by have := rtp.mul_mul_conjTranspose_same E; rwa [EH] at this
    have h2 : (E * rt * E) * (E * rt * E) = N := by
      calc (E * rt * E) * (E * rt * E) = E * rt * (E * (E * rt)) * E := by simp only [mul_assoc]
        _ = E * (rt * rt) * E := by rw [c1]; simp only [mul_assoc]
        _ = _ := by rw [rt2, EN]
    have h3 := CFC.sqrt_unique h2 h1.nonneg
    have h4 := CFC.sqrt_unique rt2 rtp.nonneg
    rw [← h3, h4]
  -- `Γ`
  obtain ⟨G, hG⟩ : ∃ G : Matrix Λ Λ ℂ, G = (c : ℂ) • (rt + (ε : ℂ) • 1) := ⟨_, rfl⟩
  have pε : ((ε : ℂ) • (1 : Matrix Λ Λ ℂ)).PosDef := PosDef.one.smul (by exact_mod_cast hε)
  have rεp : (rt + (ε : ℂ) • 1).PosDef := by rw [add_comm]; exact pε.add_posSemidef rtp
  have Gp : G.PosDef := by rw [hG]; exact rεp.smul (by exact_mod_cast hc)
  have EG : E * G * E = G := by
    rw [hG, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, Ert, mul_smul_comm, smul_mul_assoc, mul_one, EE]
  obtain ⟨A, A2, Ap⟩ : ∃ A : Matrix Λ Λ ℂ, A * A = G ∧ A.PosSemidef := ⟨CFC.sqrt G, CFC.sqrt_mul_sqrt_self _ Gp.posSemidef.nonneg, (CFC.sqrt_nonneg G).posSemidef⟩
  have Au : IsUnit A.det := by
    have h1 := (isUnit_iff_isUnit_det _).1 Gp.isUnit
    rw [← A2, det_mul] at h1; exact isUnit_of_mul_isUnit_left h1
  have AiA : A⁻¹ * A = 1 := nonsing_inv_mul _ Au
  have AAi : A * A⁻¹ = 1 := mul_nonsing_inv _ Au
  have AiH : (A⁻¹)ᴴ = A⁻¹ := by rw [conjTranspose_nonsing_inv, Ap.1.eq]
  have Gi : A⁻¹ * A⁻¹ = G⁻¹ := by
    refine (inv_eq_right_inv ?_).symm
    calc G * (A⁻¹ * A⁻¹) = A * (A * A⁻¹) * A⁻¹ := by rw [← A2]; simp only [mul_assoc]
      _ = 1 := by rw [AAi, mul_one, AAi]
  have gam : ∀ x y, Gam (fun m y => A m y) x y = G x y := fun x y => by
    unfold Gam
    have : G = Aᴴ * A := by rw [Ap.1.eq, A2]
    rw [this, mul_apply]; rfl
  have tA : ∀ x y, ∑ m, ((1 / 2 : ℂ) * A⁻¹ x m) * A m y = (1 / 2 : ℂ) * (1 : Matrix Λ Λ ℂ) x y := fun x y => by
    rw [← AiA, mul_apply, mul_sum]; exact sum_congr rfl fun m _ => by ring
  have rx : ∀ x, 0 ≤ (R x x).re ∧ (R x x).re = ((D⁻¹ x x).re + (D'⁻¹ x x).re) / 2 := fun x => by
    refine ⟨(Complex.le_def.1 (Rp.diag_nonneg (i := x))).1, ?_⟩
    rw [hR, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.add_re]; ring
  -- the diagonal of the square root
  have dg : ∀ x, 0 ≤ (rt x x).re ∧ (rt x x).re ≤ W x * Real.sqrt (((D⁻¹ x x).re + (D'⁻¹ x x).re) / 2) := fun x => by
    have h0 : 0 ≤ (rt x x).re := (Complex.le_def.1 (rtp.diag_nonneg (i := x))).1
    refine ⟨h0, ?_⟩
    have h1 : N x x = ((W x ^ 2 * (R x x).re : ℝ) : ℂ) := by
      have hRr : R x x = ((R x x).re : ℂ) := Complex.ext rfl (Complex.le_def.1 (Rp.diag_nonneg (i := x))).2.symm
      rw [hN, hw, mul_diagonal, diagonal_mul]; nth_rewrite 1 [hRr]; push_cast; ring
    have h2 : (N x x).re = ∑ y, Complex.normSq (rt y x) := by
      have : N = rtᴴ * rt := by rw [rtp.1.eq, rt2]
      rw [this, mul_apply, Complex.re_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [conjTranspose_apply, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    have h3 : (rt x x).re ^ 2 ≤ W x ^ 2 * (R x x).re := by
      have h4 : (N x x).re = W x ^ 2 * (R x x).re := by rw [h1, Complex.ofReal_re]
      rw [← h4, h2]
      refine le_trans ?_ (single_le_sum (f := fun y => Complex.normSq (rt y x)) (fun y _ => Complex.normSq_nonneg _) (mem_univ x))
      rw [Complex.normSq_apply]; nlinarith [mul_self_nonneg (rt x x).im]
    rw [← (rx x).2]
    refine le_of_sq_le_sq ?_ (mul_nonneg (hW x) (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt (rx x).1]; exact h3
  refine ⟨fun m y => A m y, fun m y => (1 / 2 : ℂ) * A⁻¹ y m, fun x y hxy => ?_, fun x => ?_, fun x y hxy => ?_, fun x => ?_, ?_⟩
  · rw [tA, one_apply_ne hxy, mul_zero]
  · rw [tA, one_apply_eq, mul_one]
  · rw [gam]
    have h2 := congrFun (congrFun EG x) y
    rw [hE, mul_diagonal, diagonal_mul, hxy] at h2
    have h3 : (s x : ℂ) * s x = 1 := by exact_mod_cast hs x
    have h4 : (s x : ℂ) * G x y * ((-s x : ℝ) : ℂ) = -G x y := by
      calc _ = -((s x : ℂ) * s x * G x y) := by push_cast; ring
        _ = _ := by rw [h3, one_mul]
    rw [h4] at h2
    have h5 : (2 : ℂ) * G x y = 0 := by rw [two_mul]; nth_rewrite 1 [← h2]; ring
    simpa using h5
  · rw [gam, hG, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, smul_eq_mul, mul_one, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_left (add_le_add (dg x).2 (le_refl _)) hc.le
  · -- the noise
    have h1 : ∀ X : Matrix Λ Λ ℂ, ∑ m, EF.ev (fun y => (1 / 2 : ℂ) * A⁻¹ y m) X = (1 / 4 : ℂ) * trace (X * G⁻¹) := fun X => by
      have e : trace (X * G⁻¹) = trace (A⁻¹ * X * A⁻¹) := by rw [← Gi, ← mul_assoc, trace_mul_comm]; simp only [mul_assoc]
      rw [e, trace, mul_sum]
      refine sum_congr rfl fun m _ => ?_
      have e2 : (fun y => (1 / 2 : ℂ) * A⁻¹ y m) = (1 / 2 : ℂ) • (A⁻¹ *ᵥ Pi.single m 1) := by funext y; simp
      have e3 : EF.ev (A⁻¹ *ᵥ Pi.single m 1) X = (A⁻¹ * X * A⁻¹) m m := by
        unfold EF.ev
        rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, AiH]; simp
      rw [e2, diag_apply, ← e3]
      unfold EF.ev
      rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]; congr 1
      simp; norm_num
    have EGi : E * G⁻¹ * E = G⁻¹ := by
      refine (inv_eq_right_inv ?_).symm
      nth_rewrite 1 [← EG]
      calc E * G * E * (E * G⁻¹ * E) = E * (G * (E * (E * G⁻¹))) * E := by simp only [mul_assoc]
        _ = 1 := by rw [c1, pd_mul_inv Gp, mul_one, EE]
    have h2 : trace (w * D⁻¹ * w * G⁻¹) = trace (N * G⁻¹) := by
      have e1 : trace (w * D'⁻¹ * w * G⁻¹) = trace (w * D⁻¹ * w * G⁻¹) := by
        rw [← Di]
        calc trace (w * (E * D⁻¹ * E) * w * G⁻¹) = trace (E * (w * D⁻¹ * w * (E * G⁻¹))) := by
              congr 1
              calc w * (E * D⁻¹ * E) * w * G⁻¹ = (w * E) * D⁻¹ * (E * w) * G⁻¹ := by simp only [mul_assoc]
                _ = (E * w) * D⁻¹ * (w * E) * G⁻¹ := by rw [← Ew]
                _ = _ := by simp only [mul_assoc]
          _ = trace (w * D⁻¹ * w * (E * G⁻¹ * E)) := by rw [trace_mul_comm]; simp only [mul_assoc]
          _ = _ := by rw [EGi]
      rw [hN, hR, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, trace_smul, mul_add, add_mul, add_mul, trace_add, e1, smul_eq_mul]; ring
    have h3 : (trace (N * G⁻¹)).re ≤ 1 / c * ∑ x, (rt x x).re := by
      have cc : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      have e1 : G⁻¹ = (c : ℂ)⁻¹ • (rt + (ε : ℂ) • 1)⁻¹ := by
        refine inv_eq_right_inv ?_
        rw [hG, smul_mul_smul_comm, mul_inv_cancel₀ cc, pd_mul_inv rεp, one_smul]
      have e2 : rt * (rt + (ε : ℂ) • 1)⁻¹ = 1 - (ε : ℂ) • (rt + (ε : ℂ) • 1)⁻¹ := by
        have := pd_mul_inv rεp
        rw [add_mul, smul_mul_assoc, one_mul] at this
        exact eq_sub_of_add_eq this
      have e3 : N * G⁻¹ = (c : ℂ)⁻¹ • (rt - (ε : ℂ) • (rt * (rt + (ε : ℂ) • 1)⁻¹)) := by
        rw [e1, ← rt2, mul_smul_comm, mul_assoc, e2, mul_sub, mul_one, mul_smul_comm, ← e2]
      have e4 := tr_psd rtp rεp.inv.posSemidef
      rw [e3, trace_smul, trace_sub, trace_smul, smul_eq_mul, smul_eq_mul, show (c : ℂ)⁻¹ = ((1 / c : ℝ) : ℂ) by push_cast; rw [one_div], Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul,
        trace, Complex.re_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := mul_nonneg hε.le e4
      show ∑ x, (rt x x).re - _ ≤ _
      linarith
    rw [← Complex.re_sum, h1, smul_mul_assoc, trace_smul, h2, smul_eq_mul, show (1 / 4 : ℂ) * ((κ : ℂ) * trace (N * G⁻¹)) = ((κ / 4 : ℝ) : ℂ) * trace (N * G⁻¹) by push_cast; ring, Complex.re_ofReal_mul]
    have h4 := sum_le_sum fun x (_ : x ∈ univ) => (dg x).2
    have h5 : (trace (N * G⁻¹)).re ≤ 1 / c * ∑ x, W x * Real.sqrt (((D⁻¹ x x).re + (D'⁻¹ x x).re) / 2) := h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    calc 2 * (κ / 4 * (trace (N * G⁻¹)).re) ≤ 2 * (κ / 4 * (1 / c * ∑ x, W x * Real.sqrt (((D⁻¹ x x).re + (D'⁻¹ x x).re) / 2))) := by gcongr
      _ = _ := by field_simp; ring
end EM
