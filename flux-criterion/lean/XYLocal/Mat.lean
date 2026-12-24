/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYLocal.Var

/-!
# The matrices of the construction

`D > 0`, `D' = E D E > 0`, `D + D' = N`, `E` a diagonal matrix of signs, `G = ((D⁻¹ + D'⁻¹)/2)^{1/2}`, `0 ≤ W ≤ D` diagonal.
`exists_Y`: there is `Y ≥ 0`, commuting with `E`, with `G Y + Y G = W`, `(G Y G)_xx ≤ (N/2)^{1/2}/2` and `Tr D⁻¹ Y = Tr G Y G = Tr W G / 2`.
-/

open Matrix Finset
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace XYT
variable {n : Type} [Fintype n] [DecidableEq n]

/-- `phi = ((D⁻¹ + D'⁻¹)/2)^{1/2}`. -/
noncomputable def phiM (D D' : Matrix n n ℂ) : Matrix n n ℂ := CFC.sqrt ((1 / 2 : ℂ) • (D⁻¹ + D'⁻¹))

theorem half_pos {D D' : Matrix n n ℂ} (hD : D.PosDef) (hD' : D'.PosDef) : ((1 / 2 : ℂ) • (D⁻¹ + D'⁻¹)).PosDef :=
  (hD.inv.add hD'.inv).smul (by rw [Complex.lt_def]; norm_num)
theorem phiM_sq {D D' : Matrix n n ℂ} (hD : D.PosDef) (hD' : D'.PosDef) : phiM D D' * phiM D D' = (1 / 2 : ℂ) • (D⁻¹ + D'⁻¹) :=
  CFC.sqrt_mul_sqrt_self _ (half_pos hD hD').posSemidef.nonneg
theorem phiM_pos {D D' : Matrix n n ℂ} (hD : D.PosDef) (hD' : D'.PosDef) : (phiM D D').PosDef := by
  have h1 : (phiM D D').PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  refine h1.posDef_iff_isUnit.2 ?_
  exact (CFC.isUnit_sqrt_iff _ (half_pos hD hD').posSemidef.nonneg).2 (half_pos hD hD').isUnit

theorem pd_inv_mul {D : Matrix n n ℂ} (hD : D.PosDef) : D⁻¹ * D = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hD.isUnit)
theorem pd_mul_inv {D : Matrix n n ℂ} (hD : D.PosDef) : D * D⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hD.isUnit)

/-- `⟨u, D⁻¹ u⟩ ≥ 2 a |u|² - a² ⟨u, D u⟩`. -/
theorem inv_ge {D : Matrix n n ℂ} (hD : D.PosDef) (a : ℝ) (u : n → ℂ) :
    2 * a * (br 1 u u).re - a ^ 2 * (br D u u).re ≤ (br D⁻¹ u u).re := by
  have h := br_nonneg hD.posSemidef (D⁻¹ *ᵥ u - (a : ℂ) • u)
  have e1 : br D (D⁻¹ *ᵥ u) (D⁻¹ *ᵥ u) = br D⁻¹ u u := by rw [br_mul, hD.inv.1.eq, pd_inv_mul hD, one_mul]
  have e2 : br D u (D⁻¹ *ᵥ u) = br 1 u u := by
    have := br_mul D 1 D⁻¹ u u
    rw [one_mulVec, conjTranspose_one, one_mul, pd_mul_inv hD] at this; exact this
  have e3 : br D (D⁻¹ *ᵥ u) u = br 1 u u := by
    have := br_mul D D⁻¹ 1 u u
    rw [one_mulVec, hD.inv.1.eq, mul_one, pd_inv_mul hD] at this; exact this
  simp only [br_subL, br_subR, br_smulL, br_smulR, Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul, e1, e2, e3] at h
  nlinarith

theorem br_one_pos {u : n → ℂ} (hu : u ≠ 0) : 0 < (br 1 u u).re := (Complex.lt_def.1 ((PosDef.one (n := n) (R := ℂ)).dotProduct_mulVec_pos hu)).1

theorem lyap_psd [Nonempty n] {G Y : Matrix n n ℂ} (hG : G.PosDef) (hY : Y.IsHermitian) (h : (G * Y + Y * G).PosSemidef) : Y.PosSemidef := by
  obtain ⟨e, ⟨v, hv, hv'⟩, h2⟩ := exists_lowest hY
  have h3 := br_nonneg h v
  have e1 : br (G * Y) v v = e * br G v v := by
    have := br_mul G 1 Y v v
    rw [one_mulVec, conjTranspose_one, one_mul, hv', br_smulR] at this; exact this.symm
  have e2 : br (Y * G) v v = e * br G v v := by
    have := br_mul G Y 1 v v
    rw [one_mulVec, hY.eq, mul_one, hv', br_smulL, Complex.conj_ofReal] at this; exact this.symm
  rw [br_addM, e1, e2, Complex.add_re, Complex.re_ofReal_mul] at h3
  have h4 : 0 < (br G v v).re := (Complex.lt_def.1 (hG.dotProduct_mulVec_pos hv)).1
  have h5 : 0 ≤ e := by nlinarith
  have h6 : Y = (Y - (e : ℂ) • (1 : Matrix n n ℂ)) + (e : ℂ) • (1 : Matrix n n ℂ) := by abel
  rw [h6]
  exact h2.add (PosSemidef.one.smul (by rw [Complex.le_def]; simpa using h5))

theorem lyap [Nonempty n] {G W : Matrix n n ℂ} (hG : G.PosDef) (hW : W.PosSemidef) : ∃ Y : Matrix n n ℂ, Y.PosSemidef ∧ G * Y + Y * G = W := by
  let U : Matrix n n ℂ := (hG.1.eigenvectorUnitary : Matrix n n ℂ)
  let g := hG.1.eigenvalues
  have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hG.1.eigenvectorUnitary
  have hU' : Uᴴ * U = 1 := Unitary.coe_star_mul_self hG.1.eigenvectorUnitary
  have hg : ∀ i, 0 < g i := hG.eigenvalues_pos
  have hs : G = U * diagonal (fun i => (g i : ℂ)) * Uᴴ := by
    have h2 := hG.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h2; exact h2
  let W' := Uᴴ * W * U
  have hW' : W'.IsHermitian := (hW.conjTranspose_mul_mul_same U).1
  let Z : Matrix n n ℂ := Matrix.of fun i j => W' i j / ((g i + g j : ℝ) : ℂ)
  have hZ : Z.IsHermitian := IsHermitian.ext fun i j => by
    simp only [Z, of_apply, star_div₀]; rw [hW'.apply, RCLike.star_def, Complex.conj_ofReal, add_comm]
  have e : diagonal (fun i => (g i : ℂ)) * Z + Z * diagonal (fun i => (g i : ℂ)) = W' := by
    ext i j
    rw [Matrix.add_apply, diagonal_mul, mul_diagonal]
    simp only [Z, of_apply]
    have : ((g i + g j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (add_pos (hg i) (hg j)).ne'
    push_cast at this ⊢
    field_simp
  have hY : (U * Z * Uᴴ).IsHermitian := by
    unfold IsHermitian; rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hZ.eq, mul_assoc]
  have h1 : G * (U * Z * Uᴴ) + (U * Z * Uᴴ) * G = W := by
    calc G * (U * Z * Uᴴ) + (U * Z * Uᴴ) * G
        = U * (diagonal (fun i => (g i : ℂ)) * (Uᴴ * U) * Z + Z * (Uᴴ * U) * diagonal (fun i => (g i : ℂ))) * Uᴴ := by
          conv_lhs => rw [hs]
          noncomm_ring
      _ = (U * Uᴴ) * W * (U * Uᴴ) := by rw [hU', mul_one, mul_one, e]; simp only [W', mul_assoc]
      _ = W := by rw [hU, one_mul, mul_one]
  exact ⟨_, lyap_psd hG hY (h1 ▸ hW), h1⟩

theorem trace_br (Y : Matrix n n ℂ) (x : n) : br Y (Pi.single x 1) (Pi.single x 1) = Y x x := by
  simp [br, ← Pi.single_star]

/-- **The construction.** -/
theorem exists_Y [Nonempty n] {D D' : Matrix n n ℂ} (hD : D.PosDef) (hD' : D'.PosDef) {N : ℝ} (hN : 0 < N) (hs : D + D' = (N : ℂ) • (1 : Matrix n n ℂ))
    {E : Matrix n n ℂ} (hE : E * E = 1) (hEH : Eᴴ = E) (hED : E * D * E = D') {W : Matrix n n ℂ} (hW : W.PosSemidef) (hWE : E * W * E = W)
    (hWD : (D - W).PosSemidef) :
    ∃ Y : Matrix n n ℂ, Y.PosSemidef ∧ phiM D D' * Y + Y * phiM D D' = W ∧ E * (phiM D D' * Y * phiM D D') * E = phiM D D' * Y * phiM D D'
      ∧ (∀ x, ((phiM D D' * Y * phiM D D') x x).re ≤ Real.sqrt (N / 2) / 2)
      ∧ trace (D⁻¹ * Y) = trace (phiM D D' * Y * phiM D D') ∧ 2 * trace (phiM D D' * Y * phiM D D') = trace (W * phiM D D') := by
  have hG := phiM_pos hD hD'
  have hP := phiM_sq hD hD'
  have hiE : E * D⁻¹ * E = D'⁻¹ := by
    refine (inv_eq_left_inv ?_).symm
    calc E * D⁻¹ * E * D' = E * D⁻¹ * (E * E) * D * E := by rw [← hED]; noncomm_ring
      _ = E * (D⁻¹ * D) * E := by rw [hE]; noncomm_ring
      _ = 1 := by rw [pd_inv_mul hD, mul_one, hE]
  have hiE' : E * D'⁻¹ * E = D⁻¹ := by
    calc E * D'⁻¹ * E = (E * E) * D⁻¹ * (E * E) := by rw [← hiE]; noncomm_ring
      _ = D⁻¹ := by rw [hE, one_mul, mul_one]
  have hGE : E * phiM D D' * E = phiM D D' := by
    have h1 : (E * phiM D D' * E).PosSemidef := by
      have := hG.posSemidef.mul_mul_conjTranspose_same E
      rwa [hEH] at this
    refine (CFC.sqrt_unique ?_ h1.nonneg).symm
    calc E * phiM D D' * E * (E * phiM D D' * E) = E * phiM D D' * (E * E) * phiM D D' * E := by noncomm_ring
      _ = E * (phiM D D' * phiM D D') * E := by rw [hE]; noncomm_ring
      _ = (1 / 2 : ℂ) • (E * D⁻¹ * E + E * D'⁻¹ * E) := by rw [hP, mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
      _ = _ := by rw [hiE, hiE', add_comm]
  obtain ⟨Y₀, hY₀, h₀⟩ := lyap hG hW
  generalize hGG : phiM D D' = G at *
  let Y := (1 / 2 : ℂ) • (Y₀ + E * Y₀ * E)
  have hEY : (E * Y₀ * E).PosSemidef := by
    have := hY₀.mul_mul_conjTranspose_same E
    rwa [hEH] at this
  have hY : Y.PosSemidef := (hY₀.add hEY).smul (by rw [Complex.le_def]; norm_num)
  have hYE : E * Y * E = Y := by
    simp only [Y]
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    calc E * (Y₀ + E * Y₀ * E) * E = E * Y₀ * E + (E * E) * Y₀ * (E * E) := by noncomm_ring
      _ = _ := by rw [hE, one_mul, mul_one, add_comm]
  have hGE' : E * G = G * E := by
    calc E * G = E * G * (E * E) := by rw [hE, mul_one]
      _ = (E * G * E) * E := by noncomm_ring
      _ = _ := by rw [hGE]
  have h1 : G * Y + Y * G = W := by
    have h2 : G * (E * Y₀ * E) + (E * Y₀ * E) * G = W := by
      calc G * (E * Y₀ * E) + (E * Y₀ * E) * G = (G * E) * Y₀ * E + E * Y₀ * (E * G) := by noncomm_ring
        _ = E * (G * Y₀ + Y₀ * G) * E := by rw [← hGE']; nth_rewrite 2 [hGE']; noncomm_ring
        _ = W := by rw [h₀, hWE]
    calc G * Y + Y * G = (1 / 2 : ℂ) • ((G * Y₀ + Y₀ * G) + (G * (E * Y₀ * E) + (E * Y₀ * E) * G)) := by
          simp only [Y, mul_smul_comm, smul_mul_assoc]; rw [← smul_add]; congr 1; noncomm_ring
      _ = W := by rw [h₀, h2]; module
  have hZE : E * (G * Y * G) * E = G * Y * G := by
    calc E * (G * Y * G) * E = (E * G) * Y * (G * E) := by noncomm_ring
      _ = G * (E * Y * E) * G := by rw [hGE', ← hGE']; rw [hGE']; nth_rewrite 2 [← hGE']; noncomm_ring
      _ = _ := by rw [hYE]
  have hZ : (G * Y * G).PosSemidef := by
    have := hY.mul_mul_conjTranspose_same G
    rwa [hG.1.eq] at this
  refine ⟨Y, hY, h1, hZE, fun x => ?_, ?_, ?_⟩
  · -- the size of `Z = G Y G`
    obtain ⟨g, ⟨u, hu, hu'⟩, hg⟩ := exists_lowest hG.1
    have hg0 : 0 < g := by
      have h2 : 0 < (br G u u).re := (Complex.lt_def.1 (hG.dotProduct_mulVec_pos hu)).1
      have h3 : br G u u = (g : ℂ) * br 1 u u := by unfold br; rw [hu', dotProduct_smul, smul_eq_mul, one_mulVec]
      rw [h3, Complex.re_ofReal_mul] at h2
      by_contra hc
      nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hc)) (br_one_pos hu).le]
    have hg1 : 2 / N ≤ g ^ 2 := by
      have a1 := inv_ge hD (2 / N) u
      have a2 := inv_ge hD' (2 / N) u
      have a3 : (br D u u).re + (br D' u u).re = N * (br 1 u u).re := by rw [← Complex.add_re, ← br_addM, hs, br_smulM, Complex.re_ofReal_mul]
      have a4 : g ^ 2 * (br 1 u u).re = 1 / 2 * ((br D⁻¹ u u).re + (br D'⁻¹ u u).re) := by
        have b1 := congrArg (fun X => (br X u u).re) hP
        have b2 : br (G * G) u u = ((g ^ 2 : ℝ) : ℂ) * br 1 u u := by
          have := br_mul 1 G G u u
          rw [hG.1.eq, mul_one, hu', br_smulL, br_smulR, Complex.conj_ofReal, ← mul_assoc] at this
          rw [← this]; push_cast; ring
        rw [b2, br_smulM, br_addM, Complex.re_ofReal_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
          Complex.add_re] at b1
        exact b1
      have a5 := br_one_pos hu
      have a6 : 2 * (2 / N) * (br 1 u u).re - (2 / N) ^ 2 * (br D u u).re + (2 * (2 / N) * (br 1 u u).re - (2 / N) ^ 2 * (br D' u u).re)
          = 2 * (2 / N * (br 1 u u).re) := by
        have : (2 / N) ^ 2 * (br D u u).re + (2 / N) ^ 2 * (br D' u u).re = (2 / N) ^ 2 * (N * (br 1 u u).re) := by rw [← a3]; ring
        have e : (2 / N) ^ 2 * (N * (br 1 u u).re) = 2 * (2 / N * (br 1 u u).re) := by field_simp
        linarith
      have a7 : 2 / N * (br 1 u u).re ≤ g ^ 2 * (br 1 u u).re := by rw [a4]; linarith
      exact le_of_mul_le_mul_right a7 a5
    have hg2 : 1 / g ≤ Real.sqrt (N / 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
      have := mul_le_mul_of_nonneg_left hg1 hN.le
      rw [mul_div_cancel₀ _ hN.ne'] at this
      linarith
    have hWG : ∀ v, (br (G * W * G) v v).re ≤ (br 1 v v).re := fun v => by
      let y := G⁻¹ *ᵥ v
      have b0 : G *ᵥ y = v := by simp only [y]; rw [mulVec_mulVec, pd_mul_inv hG, one_mulVec]
      let a := D⁻¹ *ᵥ y
      let b := D'⁻¹ *ᵥ y
      have b1 : G *ᵥ v = (1 / 2 : ℂ) • (a + b) := by
        rw [← b0, mulVec_mulVec, hP, smul_mulVec, add_mulVec]
      have b2 : br (G * W * G) v v = br W (G *ᵥ v) (G *ᵥ v) := by rw [br_mul, hG.1.eq]
      have hWD' : (D' - W).PosSemidef := by
        have := hWD.mul_mul_conjTranspose_same E
        rwa [hEH, mul_sub, sub_mul, hED, hWE] at this
      have b3 := br_nonneg hWD a
      have b4 := br_nonneg hWD' b
      have b5 := br_nonneg hW (a - b)
      have b6 : br D a a = br D⁻¹ y y := by simp only [a]; rw [br_mul, hD.inv.1.eq, pd_inv_mul hD, one_mul]
      have b7 : br D' b b = br D'⁻¹ y y := by simp only [b]; rw [br_mul, hD'.inv.1.eq, pd_inv_mul hD', one_mul]
      have b8 : (br 1 v v).re = 1 / 2 * ((br D⁻¹ y y).re + (br D'⁻¹ y y).re) := by
        rw [← b0, br_mul, hG.1.eq, mul_one, hP, br_smulM, br_addM, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
          Complex.add_re]
      rw [br_subM, Complex.sub_re, b6] at b3
      rw [br_subM, Complex.sub_re, b7] at b4
      simp only [br_subL, br_subR, Complex.sub_re] at b5
      rw [b2, b1, b8, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]
      simp only [br_smulL, br_smulR, br_addL, br_addR, Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.add_re]
      linarith
    obtain ⟨e, ⟨v, hv, hv'⟩, he⟩ := exists_lowest hZ.1.neg
    have hv2 : (G * Y * G) *ᵥ v = ((-e : ℝ) : ℂ) • v := by
      rw [neg_mulVec] at hv'
      rw [← neg_neg ((G * Y * G) *ᵥ v), hv']; push_cast; module
    have hev : (br (G * (G * Y * G) + (G * Y * G) * G) v v).re = 2 * (-e) * (br G v v).re := by
      have e1 := br_mul G 1 (G * Y * G) v v
      have e2 := br_mul G (G * Y * G) 1 v v
      rw [one_mulVec, conjTranspose_one, one_mul, hv2, br_smulR] at e1
      rw [one_mulVec, hZ.1.eq, mul_one, hv2, br_smulL, Complex.conj_ofReal] at e2
      rw [br_addM, ← e1, ← e2, Complex.add_re, Complex.re_ofReal_mul]; ring
    have hGW : G * (G * Y * G) + (G * Y * G) * G = G * W * G := by rw [← h1]; noncomm_ring
    have c1 := hWG v
    rw [← hGW, hev] at c1
    have c2 := br_nonneg hg v
    rw [br_subM, br_smulM, Complex.sub_re, Complex.re_ofReal_mul] at c2
    have c3 := br_one_pos hv
    have c4 : -e ≤ Real.sqrt (N / 2) / 2 := by
      rcases le_or_gt (-e) 0 with h | h
      · exact h.trans (by positivity)
      · have d1 : 2 * (-e) * g * (br 1 v v).re ≤ 1 * (br 1 v v).re := by nlinarith
        have d2 := le_of_mul_le_mul_right d1 c3
        have d3 : 2 * (-e) ≤ 1 / g := by rw [le_div_iff₀ hg0]; exact d2
        linarith
    have c5 := br_nonneg he (Pi.single x 1)
    rw [br_subM, br_smulM, trace_br, trace_br, Matrix.neg_apply, one_apply_eq, mul_one, Complex.sub_re, Complex.neg_re, Complex.ofReal_re] at c5
    linarith
  · have h2 : trace (D'⁻¹ * Y) = trace (D⁻¹ * Y) := by
      rw [← hiE, show E * D⁻¹ * E * Y = E * (D⁻¹ * E * Y) by simp only [mul_assoc], trace_mul_comm,
        show D⁻¹ * E * Y * E = D⁻¹ * (E * Y * E) by simp only [mul_assoc], hYE]
    have h3 : trace (G * Y * G) = trace (G * G * Y) := by rw [mul_assoc G Y G, trace_mul_comm G (Y * G), mul_assoc Y G G, trace_mul_comm Y (G * G)]
    rw [h3, hP, smul_mul_assoc, add_mul, trace_smul, trace_add, h2, smul_eq_mul]
    ring
  · rw [← h1, add_mul, trace_add, two_mul]
    congr 1
    rw [mul_assoc Y, trace_mul_comm Y, mul_assoc G Y, trace_mul_comm G (Y * G), mul_assoc Y, trace_mul_comm Y]
end XYT
