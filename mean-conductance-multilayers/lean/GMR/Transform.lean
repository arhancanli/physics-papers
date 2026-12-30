import GMR.Words

/-!
# Different laws of random layers are separated

A law of a resistance is determined by its moments `E[T R^m]`, and by the numbers
`E ph s x`, `0 ≤ s ≤ 1`, where `ph s` is the mean of `(1 + 2x + 2√(x(1+x)) cos θ)^(-s)`.  The
functions `ph s` are positive and multiplicative under the composition of layers, so a common
factor can be cancelled.
-/

open MeasureTheory Filter Topology ProbabilityTheory ComplexConjugate

noncomputable section

namespace GMR

/-! ### Moments determine a law -/

/-- Finite measures on `[0, 1]` with the same moments are equal. -/
theorem ext_of_moments {ρ σ : Measure ℝ} [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (hρ : ∀ᵐ x ∂ρ, x ∈ Set.Icc (0 : ℝ) 1) (hσ : ∀ᵐ x ∂σ, x ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ n : ℕ, ∫ x, x ^ n ∂ρ = ∫ x, x ^ n ∂σ) : ρ = σ := by
  have hint : ∀ {τ : Measure ℝ} [IsFiniteMeasure τ], (∀ᵐ x ∂τ, x ∈ Set.Icc (0 : ℝ) 1) →
      ∀ p : Polynomial ℝ, Integrable (fun x => p.eval x) τ := by
    intro τ _ hτ p
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      p.continuous.continuousOn
    exact Integrable.of_bound p.continuous.aestronglyMeasurable C (hτ.mono fun x hx => hC x hx)
  have hpoly : ∀ p : Polynomial ℝ, ∫ x, p.eval x ∂ρ = ∫ x, p.eval x ∂σ := by
    intro p
    have e : ∀ {τ : Measure ℝ} [IsFiniteMeasure τ], (∀ᵐ x ∂τ, x ∈ Set.Icc (0 : ℝ) 1) →
        ∫ x, p.eval x ∂τ = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * ∫ x, x ^ i ∂τ := by
      intro τ _ hτ
      simp only [Polynomial.eval_eq_sum_range]
      rw [integral_finset_sum]
      · simp only [integral_const_mul]
      · intro i _
        have := hint hτ (Polynomial.X ^ i)
        simp only [Polynomial.eval_pow, Polynomial.eval_X] at this
        exact this.const_mul (p.coeff i)
    rw [e hρ, e hσ]; simp only [h]
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  refine eq_of_forall_dist_le fun ε hε => ?_
  set M := ρ.real Set.univ + σ.real Set.univ + 1 with hM
  have hMpos : 0 < M := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 F F.continuous.continuousOn (ε / M)
    (by positivity)
  have close : ∀ {τ : Measure ℝ} [IsFiniteMeasure τ], (∀ᵐ x ∂τ, x ∈ Set.Icc (0 : ℝ) 1) →
      |∫ x, p.eval x ∂τ - ∫ x, F x ∂τ| ≤ ε / M * τ.real Set.univ := by
    intro τ _ hτ
    rw [← integral_sub (hint hτ p) (F.integrable τ)]
    have h1 := norm_integral_le_of_norm_le_const (μ := τ) (f := fun x => p.eval x - F x) (C := ε / M)
      (hτ.mono fun x hx => by rw [Real.norm_eq_abs]; exact (hp x hx).le)
    rwa [Real.norm_eq_abs] at h1
  have c1 := abs_le.1 (close hρ)
  have c2 := abs_le.1 (close hσ)
  rw [hpoly p] at c1
  have e : ε / M * ρ.real Set.univ + ε / M * σ.real Set.univ ≤ ε := by
    rw [← mul_add, div_mul_eq_mul_div, div_le_iff₀ hMpos]
    exact mul_le_mul_of_nonneg_left (by linarith) hε.le
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [c1.1, c1.2, c2.1, c2.2]

/-- A law on `[0, ∞)` is determined by the integrals of `g v^n`. -/
theorem law_ext {μ ν : Measure ℝ} (hμ : Law μ) (hν : Law ν) {g v h G : ℝ → ℝ}
    (mg : Measurable g) (mv : Measurable v) (mh : Measurable h) (mG : Measurable G)
    (g0 : ∀ x, 0 < g x) (g1 : ∀ x, g x ≤ 1) (v01 : ∀ x, v x ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ x, 0 ≤ x → h (v x) = x) (hG : ∀ x, 0 ≤ x → G (v x) = g x)
    (hm : ∀ n : ℕ, ∫ x, g x * v x ^ n ∂μ = ∫ x, g x * v x ^ n ∂ν) : μ = ν := by
  let dens : Measure ℝ → Measure ℝ := fun τ =>
    (τ.withDensity fun x => ((Real.toNNReal (g x) : NNReal) : ENNReal)).map v
  have form : ∀ (τ : Measure ℝ) (K : ℝ → ℝ), Measurable K →
      ∫ t, K t ∂(dens τ) = ∫ x, g x * K (v x) ∂τ := by
    intro τ K hK
    simp only [dens]
    rw [integral_map mv.aemeasurable hK.aestronglyMeasurable,
      integral_withDensity_eq_integral_smul mg.real_toNNReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (g0 x).le, smul_eq_mul]
  have fin : ∀ {τ : Measure ℝ}, Law τ → IsFiniteMeasure (dens τ) := by
    intro τ hτ
    have := hτ.prob
    have : IsFiniteMeasure (τ.withDensity fun x => ((Real.toNNReal (g x) : NNReal) : ENNReal)) := by
      refine isFiniteMeasure_withDensity (ne_of_lt ?_)
      calc ∫⁻ x, ((Real.toNNReal (g x) : NNReal) : ENNReal) ∂τ ≤ ∫⁻ _, 1 ∂τ := by
            refine lintegral_mono fun x => ?_
            have : Real.toNNReal (g x) ≤ 1 := by rw [Real.toNNReal_le_one]; exact g1 x
            exact ENNReal.coe_le_one_iff.2 this
        _ < ⊤ := by simp
    exact Measure.isFiniteMeasure_map _ _
  have supp : ∀ τ : Measure ℝ, ∀ᵐ t ∂(dens τ), t ∈ Set.Icc (0 : ℝ) 1 := by
    intro τ
    simp only [dens]
    exact (ae_map_iff mv.aemeasurable (p := fun t => t ∈ Set.Icc (0 : ℝ) 1) measurableSet_Icc).2
      (Eventually.of_forall v01)
  have f1 := fin hμ
  have f2 := fin hν
  have key : dens μ = dens ν := by
    refine ext_of_moments (supp μ) (supp ν) fun n => ?_
    rw [form μ (fun t => t ^ n) (measurable_id.pow_const n), form ν (fun t => t ^ n) (measurable_id.pow_const n)]
    exact hm n
  have i1 := hμ.prob
  have i2 := hν.prob
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  have back : ∀ {τ : Measure ℝ}, Law τ → ∫ x, F x ∂τ = ∫ t, F (h t) / G t ∂(dens τ) := by
    intro τ hτ
    rw [form τ (fun t => F (h t) / G t) ((F.continuous.measurable.comp mh).div mG)]
    refine integral_congr_ae ?_
    filter_upwards [hτ.nonneg] with x hx
    rw [hv x hx, hG x hx, mul_div_cancel₀ _ (g0 x).ne']
  rw [back hμ, back hν, key]

/-- The moments `E[T R^m]` determine the law. -/
theorem law_ext_moment {X Y : LawT} (h : ∀ m, moment X.1 m = moment Y.1 m) : X = Y := by
  refine Subtype.ext (law_ext X.2 Y.2 (g := fun x => 1 / (1 + |x|)) (v := fun x => |x| / (1 + |x|))
    (h := fun t => t / (1 - t)) (G := fun t => 1 - t) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (fun x => by positivity) (fun x => ?_) (fun x => ⟨by positivity, (frac_lt x).le⟩)
    (fun x hx => ?_) (fun x hx => ?_) fun n => h n)
  · rw [div_le_one (by positivity)]; linarith [abs_nonneg x]
  · have : 1 + |x| ≠ 0 := by positivity
    rw [abs_of_nonneg hx] at *
    field_simp; ring
  · have : 1 + |x| ≠ 0 := by positivity
    field_simp; ring

/-- Different laws are separated by the form. -/
theorem formT_strict_of_ne {X Y : LawT} (h : X ≠ Y) : 2 * formT X Y < formT X X + formT Y Y := by
  have hs := hasSum_sq_sub X Y
  have h0 : 0 ≤ formT X X + formT Y Y - 2 * formT X Y := hs.nonneg fun m => sq_nonneg _
  rcases h0.lt_or_eq with h1 | h1
  · linarith
  · exfalso
    rw [← h1] at hs
    have h2 := (hasSum_zero_iff_of_nonneg fun m => sq_nonneg _).1 hs
    refine h (law_ext_moment fun m => ?_)
    have h3 := congrFun h2 m
    simp only [Pi.zero_apply] at h3
    linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h3]

/-! ### A multiplicative family of functions -/

/-- `1 + 2x + 2√(x(1+x)) cos θ`. -/
def yy (x : ℝ) (θ : UnitAddCircle) : ℝ :=
  1 + 2 * |x| + 2 * Real.sqrt (|x| * (1 + |x|)) * (factor θ).re

theorem two_sqrt_lt (a : ℝ) (ha : 0 ≤ a) : 2 * Real.sqrt (a * (1 + a)) < 1 + 2 * a := by
  have h1 : Real.sqrt (a * (1 + a)) ^ 2 = a * (1 + a) := Real.sq_sqrt (by positivity)
  have h2 := Real.sqrt_nonneg (a * (1 + a))
  nlinarith

theorem yy_pos (x : ℝ) (θ : UnitAddCircle) : 0 < yy x θ := by
  have h1 := two_sqrt_lt |x| (abs_nonneg x)
  have h2 := (abs_le.1 (abs_factor_re θ)).1
  have h3 := Real.sqrt_nonneg (|x| * (1 + |x|))
  unfold yy; nlinarith

theorem continuous_yy : Continuous fun p : ℝ × UnitAddCircle => yy p.1 p.2 := by
  unfold yy
  have h2 : Continuous fun p : ℝ × UnitAddCircle => (factor p.2).re :=
    Complex.continuous_re.comp (continuous_factor.comp continuous_snd)
  fun_prop

theorem continuous_yy_rpow (s : ℝ) : Continuous fun p : ℝ × UnitAddCircle => yy p.1 p.2 ^ s :=
  continuous_yy.rpow_const fun p => Or.inl (yy_pos _ _).ne'

/-- The mean of the power `-s`. -/
def ph (s x : ℝ) : ℝ := ∫ θ, yy x θ ^ (-s) ∂phase

theorem integrable_circle {f : UnitAddCircle → ℝ} (hf : Continuous f) : Integrable f phase :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem continuous_yy_right (s x : ℝ) : Continuous fun θ => yy x θ ^ s :=
  (continuous_yy_rpow s).comp (Continuous.prodMk_right x)

theorem continuous_ph (s : ℝ) : Continuous (ph s) := by
  have := continuous_parametric_integral_of_continuous (μ := phase)
    (f := fun x θ => yy x θ ^ (-s)) (continuous_yy_rpow (-s)) (s := Set.univ) isCompact_univ
  have e : ph s = fun x => ∫ θ, yy x θ ^ (-s) ∂phase := rfl
  rw [e]; simpa using this

theorem ph_pos (s x : ℝ) : 0 < ph s x := by
  rw [ph, integral_pos_iff_support_of_nonneg (fun θ => (Real.rpow_pos_of_pos (yy_pos x θ) _).le)
    (integrable_circle (continuous_yy_right _ _))]
  have : (Function.support fun θ => yy x θ ^ (-s)) = Set.univ := by
    ext θ; simp [(Real.rpow_pos_of_pos (yy_pos x θ) (-s)).ne']
  rw [this]; simp

theorem mean_yy_inv (x c : ℝ) (hc : 0 ≤ c) :
    ∫ θ, 1 / (yy x θ + c) ∂phase = 1 / Real.sqrt ((1 + c) ^ 2 + 4 * c * |x|) := by
  have ha := abs_nonneg x
  have h1 := two_sqrt_lt |x| ha
  have h3 := Real.sqrt_nonneg (|x| * (1 + |x|))
  have h := mean_inv_cos (p := 1 + 2 * |x| + c) (q := 2 * Real.sqrt (|x| * (1 + |x|)))
    (by rw [abs_of_nonneg (by positivity)]; linarith)
  have e : ∀ θ, yy x θ + c = 1 + 2 * |x| + c + 2 * Real.sqrt (|x| * (1 + |x|)) * (factor θ).re := by
    intro θ; unfold yy; ring
  simp only [e]
  rw [h]
  congr 2
  rw [mul_pow, Real.sq_sqrt (by positivity)]; ring

theorem rpow_bound {y s : ℝ} (hy : 0 < y) (h0 : 0 ≤ s) (h1 : s ≤ 1) : y ^ (-s) ≤ 1 + 1 / (y + 0) := by
  have hy' : 0 < 1 / y := by positivity
  rw [add_zero]
  rcases le_total 1 y with h | h
  · have := Real.rpow_le_one_of_one_le_of_nonpos h (by linarith : -s ≤ 0)
    linarith
  · have h2 := Real.rpow_le_rpow_of_exponent_ge hy h (by linarith : (-1 : ℝ) ≤ -s)
    rw [Real.rpow_neg_one, inv_eq_one_div] at h2
    linarith

theorem abs_ph_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (x : ℝ) : |ph s x| ≤ 2 := by
  rw [abs_of_pos (ph_pos s x)]
  have hc : Continuous fun θ : UnitAddCircle => 1 / (yy x θ + 0) := by
    have := (continuous_yy.comp (Continuous.prodMk_right x)).add (continuous_const (y := (0 : ℝ)))
    exact continuous_const.div this fun θ => by simpa using (yy_pos x θ).ne'
  calc ph s x ≤ ∫ θ, (1 + 1 / (yy x θ + 0)) ∂phase :=
        integral_mono (integrable_circle (continuous_yy_right _ _))
          (integrable_circle (continuous_const.add hc)) fun θ => rpow_bound (yy_pos x θ) h0 h1
    _ = 2 := by
        rw [integral_add (integrable_const _) (integrable_circle hc), mean_yy_inv x 0 le_rfl]
        norm_num

theorem integral_rot_meas {F : ℝ → ℝ} (hF : Measurable F) (k : ℝ) (c : ℂ) :
    ∫ θ, F (k + 2 * (c * factor θ).re) ∂phase = ∫ θ, F (k + 2 * ‖c‖ * (factor θ).re) ∂phase := by
  by_cases hc : c = 0
  · simp [hc]
  · have hn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hc
    obtain ⟨x₀, hx₀⟩ := exists_factor (z := c / ‖c‖) (by rw [norm_div]; simp [hc])
    have hi : Continuous fun θ : UnitAddCircle => k + 2 * ‖c‖ * (factor θ).re :=
      continuous_const.add (continuous_const.mul (Complex.continuous_re.comp continuous_factor))
    have hm : AEStronglyMeasurable (fun θ : UnitAddCircle => F (k + 2 * ‖c‖ * (factor θ).re)) phase :=
      (hF.comp hi.measurable).aestronglyMeasurable
    rw [← integral_phase_affine hm (n := 1) one_ne_zero x₀]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only [one_zsmul, factor_add, hx₀]
    congr 2
    rw [mul_assoc]; congr 1
    rw [← Complex.re_ofReal_mul]; congr 1
    field_simp

theorem norm_add_sq' (X Y : ℂ) : ‖X + Y‖ ^ 2 = ‖X‖ ^ 2 + ‖Y‖ ^ 2 + 2 * (X * conj Y).re := by
  simp only [← Complex.normSq_eq_norm_sq]; exact Complex.normSq_add X Y

/-- One mean of a power, for complex coefficients `P`, `Q` with `|P|² = Y x`, `|Q|² = Y (1 + x)`. -/
theorem power_mean (s : ℝ) {x Y : ℝ} (hx : 0 ≤ x) (hY : 0 < Y) {P Q : ℂ} (hP : ‖P‖ ^ 2 = Y * x)
    (hQ : ‖Q‖ ^ 2 = Y * (1 + x)) :
    (∀ θ, 0 < ‖P * factor θ + Q‖ ^ 2) ∧
      ∫ θ, (‖P * factor θ + Q‖ ^ 2) ^ (-s) ∂phase = Y ^ (-s) * ph s x := by
  have hx1 : 0 ≤ 1 + x := by linarith
  have hn : ‖P * conj Q‖ = Y * Real.sqrt (x * (1 + x)) := by
    rw [norm_mul, Complex.norm_conj]
    have h1 : ‖P‖ = Real.sqrt (Y * x) := by rw [← hP, Real.sqrt_sq (norm_nonneg _)]
    have h2 : ‖Q‖ = Real.sqrt (Y * (1 + x)) := by rw [← hQ, Real.sqrt_sq (norm_nonneg _)]
    rw [h1, h2, ← Real.sqrt_mul (by positivity), show Y * x * (Y * (1 + x)) = Y ^ 2 * (x * (1 + x)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hY.le]
  have e : ∀ θ, ‖P * factor θ + Q‖ ^ 2 = Y * (1 + 2 * x) + 2 * (P * conj Q * factor θ).re := by
    intro θ
    rw [norm_add_sq', norm_mul, norm_factor, mul_one, hP, hQ,
      show P * factor θ * conj Q = P * conj Q * factor θ by ring]
    ring
  constructor
  · intro θ
    rw [e]
    have h1 : |(P * conj Q * factor θ).re| ≤ Y * Real.sqrt (x * (1 + x)) := by
      have := Complex.abs_re_le_norm (P * conj Q * factor θ)
      rwa [norm_mul, norm_factor, mul_one, hn] at this
    have h2 := mul_lt_mul_of_pos_left (two_sqrt_lt x hx) hY
    have h3 := (abs_le.1 h1).1
    nlinarith
  · simp only [e]
    rw [integral_rot_meas (F := fun y => y ^ (-s)) (measurable_id.pow_const _), hn, ph,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only
    rw [← Real.mul_rpow hY.le (yy_pos x θ).le]
    congr 1
    unfold yy; rw [abs_of_nonneg hx]; ring

/-- **The functions `ph s` are multiplicative** under the composition of layers with a random
phase. -/
theorem ph_mul (s : ℝ) {b x : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) : mean1 (ph s) b x = ph s b * ph s x := by
  have hb1 : 0 ≤ 1 + b := by linarith
  have hx1 : 0 ≤ 1 + x := by linarith
  have hsq : ∀ {p q r s : ℝ}, 0 ≤ p → 0 ≤ q → 0 ≤ r → 0 ≤ s →
      Real.sqrt p * Real.sqrt q * (Real.sqrt r * Real.sqrt s) = Real.sqrt (p * q * (r * s)) := by
    intro p q r s hp hq hr hs
    rw [Real.sqrt_mul (mul_nonneg hp hq), Real.sqrt_mul hp, Real.sqrt_mul hr]
  let V : UnitAddCircle → UnitAddCircle → ℂ := fun u ζ =>
    ((Real.sqrt x * Real.sqrt (1 + b) : ℝ) * factor u + (Real.sqrt (1 + x) * Real.sqrt b : ℝ)) * factor ζ +
      ((Real.sqrt x * Real.sqrt b : ℝ) * factor u + (Real.sqrt (1 + x) * Real.sqrt (1 + b) : ℝ))
  -- first association
  have h1 : ∀ u, ∫ ζ, (‖V u ζ‖ ^ 2) ^ (-s) ∂phase = ph s (step b x u) := by
    intro u
    have h := (power_mean s (x := step b x u) (Y := 1) (step_nonneg hb hx u) one_pos
      (P := (Real.sqrt x * Real.sqrt (1 + b) : ℝ) * factor u + (Real.sqrt (1 + x) * Real.sqrt b : ℝ))
      (Q := (Real.sqrt x * Real.sqrt b : ℝ) * factor u + (Real.sqrt (1 + x) * Real.sqrt (1 + b) : ℝ))
      ?_ ?_).2
    · rw [Real.one_rpow, one_mul] at h; exact h
    · rw [normSq_two _ _ _ (norm_factor u), hsq hx hb1 hx1 hb, mul_pow, mul_pow, Real.sq_sqrt hx,
        Real.sq_sqrt hb1, Real.sq_sqrt hx1, Real.sq_sqrt hb,
        show x * (1 + b) * ((1 + x) * b) = b * (1 + b) * (x * (1 + x)) by ring]
      unfold step; ring
    · rw [normSq_two _ _ _ (norm_factor u), hsq hx hb hx1 hb1, mul_pow, mul_pow, Real.sq_sqrt hx,
        Real.sq_sqrt hb1, Real.sq_sqrt hx1, Real.sq_sqrt hb,
        show x * b * ((1 + x) * (1 + b)) = b * (1 + b) * (x * (1 + x)) by ring]
      unfold step; ring
  -- second association
  have h2 : ∀ ζ, (∀ u, 0 < ‖V u ζ‖ ^ 2) ∧
      ∫ u, (‖V u ζ‖ ^ 2) ^ (-s) ∂phase = yy b ζ ^ (-s) * ph s x := by
    intro ζ
    have e : ∀ u, V u ζ = ((Real.sqrt x : ℝ) *
          ((Real.sqrt (1 + b) : ℝ) * factor ζ + (Real.sqrt b : ℝ))) * factor u +
        (Real.sqrt (1 + x) : ℝ) * ((Real.sqrt b : ℝ) * factor ζ + (Real.sqrt (1 + b) : ℝ)) := by
      intro u; simp only [V]; push_cast; ring
    have y1 : ‖(Real.sqrt (1 + b) : ℝ) * factor ζ + (Real.sqrt b : ℝ)‖ ^ 2 = yy b ζ := by
      rw [normSq_two _ _ _ (norm_factor ζ), Real.sq_sqrt hb1, Real.sq_sqrt hb, ← Real.sqrt_mul hb1]
      unfold yy; rw [abs_of_nonneg hb, mul_comm (1 + b) b]; ring
    have y2 : ‖(Real.sqrt b : ℝ) * factor ζ + (Real.sqrt (1 + b) : ℝ)‖ ^ 2 = yy b ζ := by
      rw [normSq_two _ _ _ (norm_factor ζ), Real.sq_sqrt hb1, Real.sq_sqrt hb, ← Real.sqrt_mul hb]
      unfold yy; rw [abs_of_nonneg hb]; ring
    simp only [e]
    refine power_mean s hx (yy_pos b ζ) ?_ ?_
    · rw [norm_mul, mul_pow, y1, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hx, mul_comm]
    · rw [norm_mul, mul_pow, y2, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hx1, mul_comm]
  have hcont : Continuous (Function.uncurry fun u ζ => (‖V u ζ‖ ^ 2) ^ (-s)) := by
    have c1 : Continuous fun p : UnitAddCircle × UnitAddCircle => factor p.1 :=
      continuous_factor.comp continuous_fst
    have c2 : Continuous fun p : UnitAddCircle × UnitAddCircle => factor p.2 :=
      continuous_factor.comp continuous_snd
    have c3 : Continuous fun p : UnitAddCircle × UnitAddCircle => ‖V p.1 p.2‖ ^ 2 := by
      simp only [V]; fun_prop
    exact c3.rpow_const fun p => Or.inl ((h2 p.2).1 p.1).ne'
  calc mean1 (ph s) b x = ∫ u, ∫ ζ, (‖V u ζ‖ ^ 2) ^ (-s) ∂phase ∂phase := by simp only [h1]; rfl
    _ = ∫ ζ, ∫ u, (‖V u ζ‖ ^ 2) ^ (-s) ∂phase ∂phase :=
        integral_integral_swap (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    _ = _ := by simp only [(h2 _).2]; rw [integral_mul_const]; rfl

theorem integral_ph_push {μ lam : Measure ℝ} (hμ : Law μ) (hl : Law lam) {s : ℝ} (h0 : 0 ≤ s)
    (h1 : s ≤ 1) : ∫ x, ph s x ∂(push μ lam) = (∫ x, ph s x ∂μ) * ∫ x, ph s x ∂lam := by
  rw [integral_push hμ hl (continuous_ph s) (abs_ph_le h0 h1), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hl.nonneg] with x hx
  rw [← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [hμ.nonneg] with b hb
  exact ph_mul s hb hx

theorem integral_ph_pos {μ : Measure ℝ} (hμ : Law μ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    0 < ∫ x, ph s x ∂μ := by
  have := hμ.prob
  rw [integral_pos_iff_support_of_nonneg (fun x => (ph_pos s x).le)
    (integrable_of_bdd (continuous_ph s) (abs_ph_le h0 h1))]
  have : Function.support (ph s) = Set.univ := by ext x; simp [(ph_pos s x).ne']
  rw [this]; simp

/-! ### The family determines the law -/

section determine

/-- Logarithm of the horocyclic factor. -/
def lg (p : ℝ × UnitAddCircle) : ℝ := Real.log (yy p.1 p.2)

theorem continuous_lg : Continuous lg := continuous_yy.log fun p => (yy_pos _ _).ne'

theorem exp_lg (t : ℝ) (p : ℝ × UnitAddCircle) : Real.exp (t * lg p) = yy p.1 p.2 ^ t := by
  rw [Real.rpow_def_of_pos (yy_pos _ _), mul_comm]; rfl

theorem integrable_yy_rpow {τ : Measure ℝ} (hτ : Law τ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    Integrable (fun p : ℝ × UnitAddCircle => yy p.1 p.2 ^ (-s)) (τ.prod phase) := by
  have := hτ.prob
  rw [integrable_prod_iff (continuous_yy_rpow (-s)).aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun x => integrable_circle (continuous_yy_right _ _), ?_⟩
  have e : ∀ x, ∫ θ, ‖yy x θ ^ (-s)‖ ∂phase = ph s x := by
    intro x; unfold ph
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (yy_pos x θ) (-s))]
  simp only [e]
  exact integrable_of_bdd (continuous_ph s) (abs_ph_le h0 h1)

theorem mgf_lg {τ : Measure ℝ} (hτ : Law τ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    mgf lg (τ.prod phase) (-s) = ∫ x, ph s x ∂τ := by
  have := hτ.prob
  unfold mgf
  simp only [exp_lg]
  rw [integral_prod _ (integrable_yy_rpow hτ h0 h1)]
  rfl

theorem strip_subset {τ : Measure ℝ} (hτ : Law τ) :
    {z : ℂ | z.re ∈ Set.Ioo (-1 : ℝ) 0} ⊆ {z | z.re ∈ interior (integrableExpSet lg (τ.prod phase))} := by
  intro z hz
  have : Set.Ioo (-1 : ℝ) 0 ⊆ integrableExpSet lg (τ.prod phase) := by
    intro t ht
    show Integrable (fun p => Real.exp (t * lg p)) (τ.prod phase)
    simp only [exp_lg]
    have := integrable_yy_rpow hτ (s := -t) (by linarith [ht.2]) (by linarith [ht.1])
    rwa [neg_neg] at this
  exact interior_maximal this isOpen_Ioo hz

variable {μ ν : Measure ℝ}

theorem complexMGF_eq (hμ : Law μ) (hν : Law ν)
    (h : ∀ s, 0 ≤ s → s ≤ 1 → ∫ x, ph s x ∂μ = ∫ x, ph s x ∂ν) :
    Set.EqOn (complexMGF lg (μ.prod phase)) (complexMGF lg (ν.prod phase))
      {z : ℂ | z.re ∈ Set.Ioo (-1 : ℝ) 0} := by
  have a1 := (analyticOnNhd_complexMGF (X := lg) (μ := μ.prod phase)).mono (strip_subset hμ)
  have a2 := (analyticOnNhd_complexMGF (X := lg) (μ := ν.prod phase)).mono (strip_subset hν)
  have hconv : Convex ℝ {z : ℂ | z.re ∈ Set.Ioo (-1 : ℝ) 0} :=
    (convex_Ioo (-1 : ℝ) 0).linear_preimage Complex.reLm
  refine a1.eqOn_of_preconnected_of_frequently_eq a2 hconv.isPreconnected
    (z₀ := (((-1 / 2 : ℝ)) : ℂ)) ?_ ?_
  · simp only [Set.mem_ofPred_eq, Complex.ofReal_re]; constructor <;> norm_num
  · have t1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (-1 / 2 : ℝ)) (𝓝[≠] (((-1 / 2 : ℝ)) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
      refine eventually_nhdsWithin_of_forall fun t ht => ?_
      exact fun e => ht (Complex.ofReal_injective e)
    have t2 : ∀ᶠ t : ℝ in 𝓝[≠] (-1 / 2 : ℝ),
        complexMGF lg (μ.prod phase) (t : ℂ) = complexMGF lg (ν.prod phase) (t : ℂ) := by
      refine nhdsWithin_le_nhds ?_
      filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < -1 / 2 by norm_num) (show (-1 / 2 : ℝ) < 0 by norm_num)]
        with t ht
      have e := h (-t) (by linarith [ht.2]) (by linarith [ht.1])
      rw [← mgf_lg hμ (by linarith [ht.2]) (by linarith [ht.1]),
        ← mgf_lg hν (by linarith [ht.2]) (by linarith [ht.1]), neg_neg] at e
      rw [complexMGF_ofReal, complexMGF_ofReal, e]
    exact t1.frequently t2.frequently

/-- The law of the logarithm, weighted with the power `-1/2`. -/
def tilt (τ : Measure ℝ) : Measure ℝ :=
  ((τ.prod phase).withDensity fun p => ((Real.toNNReal (yy p.1 p.2 ^ (-(1 / 2) : ℝ)) : NNReal) : ENNReal)).map lg

theorem integral_tilt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (τ : Measure ℝ) {K : ℝ → E}
    (hK : Continuous K) :
    ∫ l, K l ∂(tilt τ) = ∫ p, (yy p.1 p.2 ^ (-(1 / 2) : ℝ)) • K (lg p) ∂(τ.prod phase) := by
  unfold tilt
  rw [integral_map continuous_lg.aemeasurable hK.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul (continuous_yy_rpow _).measurable.real_toNNReal]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (Real.rpow_pos_of_pos (yy_pos _ _) _).le]

theorem finite_tilt {τ : Measure ℝ} (hτ : Law τ) : IsFiniteMeasure (tilt τ) := by
  have := hτ.prob
  have h := (integrable_yy_rpow hτ (s := 1 / 2) (by norm_num) (by norm_num)).lintegral_lt_top
  have : IsFiniteMeasure ((τ.prod phase).withDensity
      fun p => ((Real.toNNReal (yy p.1 p.2 ^ (-(1 / 2) : ℝ)) : NNReal) : ENNReal)) :=
    isFiniteMeasure_withDensity h.ne
  exact Measure.isFiniteMeasure_map _ _

theorem tilt_eq (hμ : Law μ) (hν : Law ν)
    (h : ∀ s, 0 ≤ s → s ≤ 1 → ∫ x, ph s x ∂μ = ∫ x, ph s x ∂ν) : tilt μ = tilt ν := by
  have f1 := finite_tilt hμ
  have f2 := finite_tilt hν
  have key : ∀ (τ : Measure ℝ) (t : ℝ), charFun (tilt τ) t =
      complexMGF lg (τ.prod phase) (((-1 / 2 : ℝ) : ℂ) + t * Complex.I) := by
    intro τ t
    rw [charFun_apply_real, integral_tilt τ (by fun_prop)]
    unfold complexMGF
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only
    rw [← exp_lg, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [key, key]
  refine complexMGF_eq hμ hν h ?_
  simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
  constructor <;> norm_num

theorem stieltjes_c {τ : Measure ℝ} (hτ : Law τ) {c : ℝ} (hc : 0 < c) :
    ∫ l, Real.exp (1 / 2 * l) / (Real.exp l + c) ∂(tilt τ) =
      ∫ x, 1 / Real.sqrt ((1 + c) ^ 2 + 4 * c * |x|) ∂τ := by
  have := hτ.prob
  have hK : Continuous fun l : ℝ => Real.exp (1 / 2 * l) / (Real.exp l + c) :=
    Continuous.div (by fun_prop) (by fun_prop) fun l => by positivity
  rw [integral_tilt τ hK]
  have e : ∀ p : ℝ × UnitAddCircle, (yy p.1 p.2 ^ (-(1 / 2) : ℝ)) •
      (Real.exp (1 / 2 * lg p) / (Real.exp (lg p) + c)) = 1 / (yy p.1 p.2 + c) := by
    intro p
    have hy := yy_pos p.1 p.2
    have h1 := exp_lg 1 p
    rw [one_mul, Real.rpow_one] at h1
    rw [exp_lg, h1, smul_eq_mul, ← mul_div_assoc, ← Real.rpow_add hy]
    norm_num
  simp only [e]
  have hcont : Continuous fun p : ℝ × UnitAddCircle => 1 / (yy p.1 p.2 + c) :=
    continuous_const.div (continuous_yy.add continuous_const) fun p => by
      have := yy_pos p.1 p.2; positivity
  have hb : ∀ p : ℝ × UnitAddCircle, |1 / (yy p.1 p.2 + c)| ≤ 1 / c := by
    intro p
    have := yy_pos p.1 p.2
    rw [abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le hc (by linarith)
  rw [integral_prod _ (integrable_of_bdd hcont hb)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact mean_yy_inv x c hc.le

theorem hasDerivAt_stieltjes {τ : Measure ℝ} (hτ : Law τ) {a w : ℝ} (ha : a ≤ 0) (hw : 1 < w) :
    HasDerivAt (fun w => ∫ x, (w + |x|) ^ a ∂τ) (a * ∫ x, (w + |x|) ^ (a - 1) ∂τ) w := by
  have := hτ.prob
  have hpos : ∀ v : ℝ, 1 < v → ∀ x : ℝ, 1 ≤ v + |x| := fun v hv x => by linarith [abs_nonneg x]
  have hcont : ∀ (v : ℝ), 1 < v → ∀ e : ℝ, Continuous fun x : ℝ => (v + |x|) ^ e := fun v hv e =>
    Continuous.rpow_const (by fun_prop) fun x => Or.inl (by linarith [hpos v hv x])
  have hb : ∀ (v : ℝ), 1 < v → ∀ e : ℝ, e ≤ 0 → ∀ x : ℝ, |(v + |x|) ^ e| ≤ 1 := by
    intro v hv e he x
    rw [abs_of_nonneg (Real.rpow_nonneg (by linarith [hpos v hv x]) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (hpos v hv x) he
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := τ) (x₀ := w) (s := Set.Ioi 1)
    (F := fun v x => (v + |x|) ^ a) (F' := fun v x => a * (v + |x|) ^ (a - 1)) (bound := fun _ => |a|)
    (Ioi_mem_nhds hw)
    (by filter_upwards [Ioi_mem_nhds hw] with v hv using (hcont v hv a).aestronglyMeasurable)
    (integrable_of_bdd (hcont w hw a) (hb w hw a ha))
    ((hcont w hw (a - 1)).aestronglyMeasurable.const_mul a)
    (Eventually.of_forall fun x v hv => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hb v hv (a - 1) (by linarith) x))
    (integrable_const _)
    (Eventually.of_forall fun x v hv => by
      have h1 : HasDerivAt (fun v : ℝ => v + |x|) 1 v := (hasDerivAt_id v).add_const _
      have h2 := h1.rpow_const (p := a) (Or.inl (by linarith [hpos v hv x]))
      simpa [mul_comm, mul_assoc] using h2)).2
  rwa [integral_const_mul] at h

/-- **The numbers `E ph s`, `0 ≤ s ≤ 1`, determine the law.** -/
theorem ext_of_ph (hμ : Law μ) (hν : Law ν)
    (h : ∀ s, 0 ≤ s → s ≤ 1 → ∫ x, ph s x ∂μ = ∫ x, ph s x ∂ν) : μ = ν := by
  have hT := tilt_eq hμ hν h
  have base : ∀ w : ℝ, 1 < w → ∫ x, (w + |x|) ^ (-(1 / 2) : ℝ) ∂μ = ∫ x, (w + |x|) ^ (-(1 / 2) : ℝ) ∂ν := by
    intro w hw
    have hw2 : 0 < w * (w - 1) := mul_pos (by linarith) (by linarith)
    set r := Real.sqrt (w * (w - 1)) with hr
    have hr2 : r ^ 2 = w * (w - 1) := Real.sq_sqrt hw2.le
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    set c := 2 * w - 1 + 2 * r with hc
    have hc0 : 0 < c := by linarith
    have hcw : (1 + c) ^ 2 = 4 * c * w := by rw [hc]; linear_combination 4 * hr2
    have e : ∀ x : ℝ, (w + |x|) ^ (-(1 / 2) : ℝ) =
        Real.sqrt (4 * c) * (1 / Real.sqrt ((1 + c) ^ 2 + 4 * c * |x|)) := by
      intro x
      have hx : 0 < w + |x| := by positivity
      have h3 : Real.sqrt (4 * c * (w + |x|)) = Real.sqrt (4 * c) * Real.sqrt (w + |x|) :=
        Real.sqrt_mul (by positivity) _
      rw [hcw, ← mul_add, h3, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
      have h1 : Real.sqrt (4 * c) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      rw [one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ h1, one_mul]
    simp only [e, integral_const_mul]
    rw [← stieltjes_c hμ hc0, ← stieltjes_c hν hc0, hT]
  have all : ∀ n : ℕ, ∀ w : ℝ, 1 < w →
      ∫ x, (w + |x|) ^ (-(1 / 2) - n : ℝ) ∂μ = ∫ x, (w + |x|) ^ (-(1 / 2) - n : ℝ) ∂ν := by
    intro n
    induction n with
    | zero => intro w hw; simpa using base w hw
    | succ n ih =>
      intro w hw
      have ha : (-(1 / 2) - n : ℝ) ≤ 0 := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have ha0 : (-(1 / 2) - n : ℝ) ≠ 0 := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have d1 := hasDerivAt_stieltjes hμ ha hw
      have d2 := hasDerivAt_stieltjes hν ha hw
      have d3 := d2.congr_of_eventuallyEq (f₁ := fun w => ∫ x, (w + |x|) ^ (-(1 / 2) - n : ℝ) ∂μ)
        (by filter_upwards [Ioi_mem_nhds hw] with v hv using ih v hv)
      have := mul_left_cancel₀ ha0 (d1.unique d3)
      have e : (-(1 / 2) - ((n + 1 : ℕ) : ℝ) : ℝ) = -(1 / 2) - n - 1 := by push_cast; ring
      rw [e]; exact this
  refine law_ext hμ hν (g := fun x => (2 + |x|) ^ (-(1 / 2) : ℝ)) (v := fun x => (2 + |x|)⁻¹)
    (h := fun t => t⁻¹ - 2) (G := fun t => t ^ (1 / 2 : ℝ)) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (fun x => by positivity) (fun x => ?_) (fun x => ⟨by positivity, ?_⟩)
    (fun x hx => ?_) (fun x hx => ?_) fun n => ?_
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg x]) (by norm_num)
  · exact inv_le_one_of_one_le₀ (by linarith [abs_nonneg x])
  · rw [inv_inv, abs_of_nonneg hx]; ring
  · have h2 : 0 ≤ 2 + |x| := by positivity
    rw [Real.inv_rpow h2, Real.rpow_neg h2]
  · have e : ∀ x : ℝ, (2 + |x|) ^ (-(1 / 2) : ℝ) * ((2 + |x|)⁻¹) ^ n = (2 + |x|) ^ (-(1 / 2) - n : ℝ) := by
      intro x
      have h2 : 0 < 2 + |x| := by positivity
      rw [Real.rpow_sub h2, Real.rpow_natCast, inv_pow]; rfl
    simp only [e]
    exact all n 2 (by norm_num)

end determine

/-! ### Cancellation and the strict inequality -/

theorem push_cancel {μ ν Z : LawT} (h : pushT μ Z = pushT ν Z) : μ = ν := by
  refine Subtype.ext (ext_of_ph μ.2 ν.2 fun s h0 h1 => ?_)
  have e := congrArg (fun X : LawT => ∫ x, ph s x ∂X.1) h
  simp only [pushT, integral_ph_push μ.2 Z.2 h0 h1, integral_ph_push ν.2 Z.2 h0 h1] at e
  exact mul_right_cancel₀ (integral_ph_pos Z.2 h0 h1).ne' e

theorem push_cancel_two {μ ν Z : LawT} (h : pushT μ (pushT μ Z) = pushT ν (pushT ν Z)) : μ = ν := by
  refine Subtype.ext (ext_of_ph μ.2 ν.2 fun s h0 h1 => ?_)
  have e := congrArg (fun X : LawT => ∫ x, ph s x ∂X.1) h
  simp only [pushT] at e
  rw [integral_ph_push μ.2 (law_push μ.2 Z.2) h0 h1, integral_ph_push ν.2 (law_push ν.2 Z.2) h0 h1,
    integral_ph_push μ.2 Z.2 h0 h1, integral_ph_push ν.2 Z.2 h0 h1, ← mul_assoc, ← mul_assoc] at e
  have e2 := mul_right_cancel₀ (integral_ph_pos Z.2 h0 h1).ne' e
  exact (mul_self_inj_of_nonneg (integral_ph_pos μ.2 h0 h1).le (integral_ph_pos ν.2 h0 h1).le).1 e2

/-- **Strict inequality for two different laws**, even number of layers. -/
theorem word_strict_law {μ ν : LawT} (hne : μ ≠ ν) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : Even (p + q)) :
    wordT μ ν p q + wordT μ ν q p < wordT μ ν (p + q) 0 + wordT μ ν 0 (p + q) := by
  refine word_strict_of μ ν (fun r s => formT_strict_of_ne fun e => hne ?_)
    (fun r s => formT_strict_of_ne fun e => hne ?_) hp hq h
  · rw [← two_push_left, ← two_push_right] at e; exact push_cancel e
  · rw [show r + 2 = r + 1 + 1 by ring, show s + 2 = s + 1 + 1 by ring, ← two_push_left, ← two_push_left,
      ← two_push_right, ← two_push_right] at e
    exact push_cancel_two e

end GMR
