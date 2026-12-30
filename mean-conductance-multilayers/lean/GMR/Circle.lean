import GMR.Defs

/-!
# Means over one phase
-/

open MeasureTheory ComplexConjugate Polynomial Metric

noncomputable section

namespace GMR

theorem norm_factor (x : UnitAddCircle) : ‖factor x‖ = 1 := Circle.norm_coe _

theorem factor_add (x y : UnitAddCircle) : factor (x + y) = factor x * factor y := by
  simp [factor, AddCircle.toCircle_add]

theorem continuous_factor : Continuous factor :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

theorem factor_coe (x : ℝ) : factor (x : UnitAddCircle) = Complex.exp (2 * Real.pi * x * Complex.I) := by
  have := fourier_coe_apply (T := (1 : ℝ)) (n := 1) (x := x)
  rw [fourier_one] at this
  rw [factor, this]; congr 1; push_cast; ring

/-- Every number of modulus one is a phase factor. -/
theorem exists_factor {z : ℂ} (hz : ‖z‖ = 1) : ∃ c : UnitAddCircle, factor c = z := by
  let w : Circle := ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
  obtain ⟨c, hc⟩ := (AddCircle.homeomorphCircle (T := 1) one_ne_zero).surjective w
  refine ⟨c, ?_⟩
  have : AddCircle.toCircle c = w := by rw [← hc, AddCircle.homeomorphCircle_apply]
  rw [factor, this]

/-- The uniform distribution of a phase does not change under `x ↦ n x + c`, `n ≠ 0`. -/
theorem integral_phase_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : UnitAddCircle → E} (hF : AEStronglyMeasurable F phase)
    {n : ℤ} (hn : n ≠ 0) (c : UnitAddCircle) :
    ∫ x, F (n • x + c) ∂phase = ∫ x, F x ∂phase := by
  have h1 : MeasurePreserving (fun x : UnitAddCircle => x + c) phase phase :=
    measurePreserving_add_right _ c
  have h2 : MeasurePreserving (fun x : UnitAddCircle => n • x) phase phase :=
    Measure.measurePreserving_zsmul phase hn
  have h := h1.comp h2
  have e := integral_map (μ := phase) (f := F) h.measurable.aemeasurable (by rw [h.map_eq]; exact hF)
  rw [h.map_eq] at e
  exact e.symm

/-- The mean over a phase as a mean over the unit circle of the complex plane. -/
theorem integral_phase_eq_circleAverage (g : ℂ → ℝ) :
    ∫ x, g (factor x) ∂phase = Real.circleAverage g 0 1 := by
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← UnitAddCircle.intervalIntegral_preimage 0 (fun x => g (factor x)), Real.circleAverage_def]
  have h : ∀ x : ℝ, g (factor (x : UnitAddCircle)) = (fun θ => g (circleMap 0 1 θ)) (2 * Real.pi * x) := by
    intro x
    simp only [factor_coe, circleMap]
    congr 1; push_cast; ring_nf
  simp_rw [h]
  rw [zero_add, intervalIntegral.integral_comp_mul_left (fun θ => g (circleMap 0 1 θ))
    (by positivity : (2 * Real.pi) ≠ 0)]
  simp

/-- Real part of a holomorphic function: the mean over the circle is the value at the centre. -/
theorem circleAverage_re {h : ℂ → ℂ} (hh : ∀ z ∈ closedBall (0 : ℂ) 1, DifferentiableAt ℂ h z) :
    Real.circleAverage (fun z => (h z).re) 0 1 = (h 0).re := by
  have hc : ContinuousOn h (closedBall 0 |1|) := fun z hz =>
    (hh z (by simpa using hz)).continuousAt.continuousWithinAt
  have h1 := circleAverage_of_differentiable_on_off_countable (s := ∅) Set.countable_empty hc
    (fun z hz => hh z (ball_subset_closedBall (by simpa using hz.1)))
  have hi : CircleIntegrable h 0 1 := by
    refine ContinuousOn.circleIntegrable zero_le_one (hc.mono ?_)
    simpa using sphere_subset_closedBall
  have h2 := Complex.reCLM.circleAverage_comp_comm hi
  rw [h1] at h2
  simpa [Function.comp_def] using h2

theorem countable_exceptional : {θ : ℝ | (circleMap 0 1 θ) ^ 2 = 1}.Countable := by
  refine (Set.countable_range (fun n : ℤ => (n : ℝ) * Real.pi)).mono ?_
  intro θ hθ
  simp only [Set.mem_ofPred_eq, circleMap, zero_add, Complex.ofReal_one, one_mul,
    ← Complex.exp_nat_mul] at hθ
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hθ
  refine ⟨n, ?_⟩
  have h2 := congrArg Complex.im hn
  simp at h2
  simp only
  linarith

/-- Values at `ω² = 1` do not matter for the mean over the circle. -/
theorem circleAverage_congr_off {f g : ℂ → ℝ} (h : ∀ ω : ℂ, ‖ω‖ = 1 → ω ^ 2 ≠ 1 → f ω = g ω) :
    Real.circleAverage f 0 1 = Real.circleAverage g 0 1 := by
  rw [Real.circleAverage_def, Real.circleAverage_def]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [countable_exceptional.ae_notMem volume] with θ hθ _
  exact h _ (by simp) hθ

/-- **The mean by subtraction of the poles.**  If `f = 1 + Re 2R/((1-ω²)B)` on the unit circle,
with polynomials `R`, `B`, no zero of `B` in the closed disc, `R(0) = 0`, `R(1) = k₁ B(1)`,
`R(-1) = k₂ B(-1)` with real `k₁`, `k₂`, then the mean of `f` is `1 - (k₁+k₂)/2`. -/
theorem mean_of_poly {B R : ℂ[X]} {k₁ k₂ : ℝ} (hB : ∀ ω : ℂ, ‖ω‖ ≤ 1 → B.eval ω ≠ 0)
    (h1 : R.eval 1 = k₁ * B.eval 1) (h2 : R.eval (-1) = k₂ * B.eval (-1)) (h0 : R.eval 0 = 0)
    {f : ℂ → ℝ} (hf : ∀ ω : ℂ, ‖ω‖ = 1 → ω ^ 2 ≠ 1 →
      f ω = 1 + (2 * R.eval ω / ((1 - ω ^ 2) * B.eval ω)).re) :
    Real.circleAverage f 0 1 = 1 - (k₁ + k₂) / 2 := by
  let N : ℂ[X] := 2 * R - C ((k₁ / 2 : ℝ) : ℂ) * (1 + X) ^ 2 * B - C ((k₂ / 2 : ℝ) : ℂ) * (1 - X) ^ 2 * B
  have hN : ∀ ω : ℂ, N.eval ω = 2 * R.eval ω - (k₁ / 2) * (1 + ω) ^ 2 * B.eval ω -
      (k₂ / 2) * (1 - ω) ^ 2 * B.eval ω := fun ω => by simp [N]
  obtain ⟨M, hM⟩ : (X - C 1) ∣ N := by
    rw [dvd_iff_isRoot, IsRoot, hN, h1]; ring
  have hM1 : M.eval (-1) = 0 := by
    have e := hN (-1)
    rw [h2, hM] at e
    simp only [eval_mul, eval_sub, eval_X, eval_C] at e
    linear_combination (-1 / 2) * e
  obtain ⟨Q, hQ⟩ : (X - C (-1)) ∣ M := by rw [dvd_iff_isRoot]; exact hM1
  have hNQ : ∀ ω : ℂ, N.eval ω = (ω ^ 2 - 1) * Q.eval ω := fun ω => by
    rw [hM, hQ]; simp only [eval_mul, eval_sub, eval_X, eval_C]; ring
  let h : ℂ → ℂ := fun ω => 1 - Q.eval ω / B.eval ω
  have hd : ∀ z ∈ closedBall (0 : ℂ) 1, DifferentiableAt ℂ h z := fun z hz =>
    (differentiableAt_const _).sub (Q.differentiableAt.div B.differentiableAt
      (hB z (by simpa using hz)))
  have hval : h 0 = ((1 - (k₁ + k₂) / 2 : ℝ) : ℂ) := by
    have e := hNQ 0
    rw [hN, h0] at e
    have hb := hB 0 (by simp)
    have : Q.eval 0 = ((k₁ + k₂) / 2 : ℂ) * B.eval 0 := by linear_combination e
    simp only [h, this]; field_simp; push_cast; ring
  rw [circleAverage_congr_off (g := fun z => (h z).re), circleAverage_re hd, hval,
    Complex.ofReal_re]
  intro ω hω h2ω
  rw [hf ω hω h2ω]
  have hb := hB ω hω.le
  have hw : ω * conj ω = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω]; simp
  have ha : (1 : ℂ) - ω ≠ 0 := fun e => h2ω (by linear_combination (-(1 + ω)) * e)
  have hb' : (1 : ℂ) + ω ≠ 0 := fun e => h2ω (by linear_combination (ω - 1) * e)
  have hab : (1 : ℂ) - ω ^ 2 ≠ 0 := fun e => h2ω (by linear_combination -e)
  -- the subtracted functions are purely imaginary on the circle
  have im1 : ((1 + ω) / (1 - ω)).re = 0 := by
    have h3 : conj ((1 + ω) / (1 - ω)) = -((1 + ω) / (1 - ω)) := by
      have ha' : (1 : ℂ) - conj ω ≠ 0 := by
        have := (map_ne_zero (starRingEnd ℂ)).2 ha; simpa using this
      rw [map_div₀, map_add, map_sub, map_one, ← neg_div, div_eq_div_iff ha' ha]
      linear_combination (-2) * hw
    have h4 := congrArg Complex.re h3
    rw [Complex.conj_re, Complex.neg_re] at h4; linarith
  have im2 : ((1 - ω) / (1 + ω)).re = 0 := by
    have h3 : conj ((1 - ω) / (1 + ω)) = -((1 - ω) / (1 + ω)) := by
      have ha' : (1 : ℂ) + conj ω ≠ 0 := by
        have := (map_ne_zero (starRingEnd ℂ)).2 hb'; simpa using this
      rw [map_div₀, map_add, map_sub, map_one, ← neg_div, div_eq_div_iff ha' hb']
      linear_combination (-2) * hw
    have h4 := congrArg Complex.re h3
    rw [Complex.conj_re, Complex.neg_re] at h4; linarith
  have key : h ω = 1 + 2 * R.eval ω / ((1 - ω ^ 2) * B.eval ω) -
      ((k₁ / 2 : ℝ) : ℂ) * ((1 + ω) / (1 - ω)) - ((k₂ / 2 : ℝ) : ℂ) * ((1 - ω) / (1 + ω)) := by
    have e := hNQ ω
    rw [hN] at e
    have : Q.eval ω = -(2 * R.eval ω - (k₁ / 2) * (1 + ω) ^ 2 * B.eval ω -
      (k₂ / 2) * (1 - ω) ^ 2 * B.eval ω) / (1 - ω ^ 2) := by
      rw [eq_div_iff hab]; linear_combination e
    simp only [h, this]
    have hf1 : (1 - ω ^ 2) = (1 - ω) * (1 + ω) := by ring
    rw [hf1]
    push_cast
    field_simp
    ring
  simp only [key, Complex.sub_re, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, im1, im2,
    mul_zero, sub_zero]

/-- The mean of `1/(p + q cos)` over one period is `1/√(p²-q²)`. -/
theorem mean_inv_cos {p q : ℝ} (hq : |q| < p) :
    ∫ x, 1 / (p + q * (factor x).re) ∂phase = 1 / Real.sqrt (p ^ 2 - q ^ 2) := by
  have hp : 0 < p := lt_of_le_of_lt (abs_nonneg q) hq
  have hs2 : 0 < p ^ 2 - q ^ 2 := by nlinarith [sq_abs q, abs_nonneg q]
  set s := Real.sqrt (p ^ 2 - q ^ 2) with hs
  have hspos : 0 < s := Real.sqrt_pos.2 hs2
  have hss : s ^ 2 = p ^ 2 - q ^ 2 := Real.sq_sqrt hs2.le
  have hps : 0 < p + s := by positivity
  set κ := q / (p + s) with hκ
  have hκq : κ * (p + s) = q := by rw [hκ]; field_simp
  have hκ1 : |κ| < 1 := by
    rw [hκ, abs_div, abs_of_pos hps, div_lt_one hps]; linarith
  let h : ℂ → ℂ := fun ω => (1 - κ * ω) / (1 + κ * ω)
  have hne : ∀ z : ℂ, ‖z‖ ≤ 1 → (1 + κ * z : ℂ) ≠ 0 := by
    intro z hz e
    have : ‖(κ * z : ℂ)‖ = 1 := by
      rw [show (κ * z : ℂ) = -1 by linear_combination e]; simp
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at this
    nlinarith [abs_nonneg κ, norm_nonneg z]
  have hd : ∀ z ∈ closedBall (0 : ℂ) 1, DifferentiableAt ℂ h z := fun z hz =>
    DifferentiableAt.div (by fun_prop) (by fun_prop) (hne z (by simpa using hz))
  have hm := circleAverage_re hd
  rw [integral_phase_eq_circleAverage (fun ω => 1 / (p + q * ω.re))]
  have he : ∀ ω : ℂ, ‖ω‖ = 1 → ω ^ 2 ≠ 1 → 1 / (p + q * ω.re) = (1 / s) • (h ω).re := by
    intro ω hω _
    have hn : ω.re * ω.re + ω.im * ω.im = 1 := by
      have := Complex.normSq_eq_norm_sq ω; rw [hω, Complex.normSq_apply] at this; simpa using this
    have hre : (h ω).re = (1 - κ ^ 2) / (1 + κ ^ 2 + 2 * κ * ω.re) := by
      have e1 : Complex.normSq (1 + κ * ω) = 1 + κ ^ 2 + 2 * κ * ω.re := by
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
        linear_combination κ ^ 2 * hn
      simp only [h, Complex.div_re, e1]
      rw [← add_div]; congr 1
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
      linear_combination (-κ ^ 2) * hn
    have hr1 : |ω.re| ≤ 1 := by rw [← hω]; exact Complex.abs_re_le_norm ω
    have hpos : 0 < p + q * ω.re := by
      have h5 : |q * ω.re| ≤ |q| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hr1
      linarith [neg_abs_le (q * ω.re)]
    have hc : (p + s) / 2 * (1 + κ ^ 2 + 2 * κ * ω.re) = p + q * ω.re := by
      have : (p + s) * (κ ^ 2 * (p + s)) = q ^ 2 := by rw [← hκq]; ring
      have h6 : (p + s) * ((p + s) / 2 * (1 + κ ^ 2 + 2 * κ * ω.re)) = (p + s) * (p + q * ω.re) := by
        linear_combination (1 / 2 : ℝ) * this + (p + s) * ω.re * hκq + (1 / 2 : ℝ) * hss
      exact mul_left_cancel₀ hps.ne' h6
    have hc2 : (p + s) / 2 * (1 - κ ^ 2) = s := by
      have : (p + s) * (κ ^ 2 * (p + s)) = q ^ 2 := by rw [← hκq]; ring
      have h6 : (p + s) * ((p + s) / 2 * (1 - κ ^ 2)) = (p + s) * s := by
        linear_combination (-1 / 2 : ℝ) * this - (1 / 2 : ℝ) * hss
      exact mul_left_cancel₀ hps.ne' h6
    have hd0 : 0 < 1 + κ ^ 2 + 2 * κ * ω.re := by
      by_contra hcon
      push_neg at hcon
      have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (p + s) / 2) hcon
      linarith
    rw [hre, smul_eq_mul, ← hc]
    have hps2 : (p + s) / 2 ≠ 0 := by positivity
    rw [one_div_mul_eq_div, div_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(1 + κ ^ 2 + 2 * κ * ω.re)) * hc2
  rw [circleAverage_congr_off he, Real.circleAverage_fun_smul, hm]
  simp [h]

end GMR
