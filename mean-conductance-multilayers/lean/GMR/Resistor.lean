import GMR.Circle

/-!
# Independent spacer phases: the law of the resistance

`x = 1/T - 1` is the resistance of a part of the stack without the contact resistance.  Adding a
layer with the resistance `b` behind a spacer with the phase `θ` gives
`b + x + 2 b x + 2 √(b(1+b)x(1+x)) cos θ`.  The averages over `θ` for different layers commute, and
the mean transmission of two parts in series is `∑ f_m f'_m`, a positive form in the laws of the
two parts.
-/

open MeasureTheory ComplexConjugate Filter Topology BoundedContinuousFunction

noncomputable section

namespace GMR

/-- Resistance of a part `x` and a layer `b` in series with the phase `θ` in between. -/
def step (b x : ℝ) (θ : UnitAddCircle) : ℝ :=
  b + x + 2 * b * x + 2 * Real.sqrt (b * (1 + b) * (x * (1 + x))) * (factor θ).re

theorem step_symm (b x : ℝ) (θ : UnitAddCircle) : step b x θ = step x b θ := by
  unfold step; rw [mul_comm (b * (1 + b))]; ring

theorem continuous_step : Continuous fun p : ℝ × ℝ × UnitAddCircle => step p.1 p.2.1 p.2.2 := by
  unfold step
  have := continuous_factor
  have h2 : Continuous fun p : ℝ × ℝ × UnitAddCircle => (factor p.2.2).re :=
    Complex.continuous_re.comp (this.comp (continuous_snd.comp continuous_snd))
  fun_prop

theorem abs_factor_re (θ : UnitAddCircle) : |(factor θ).re| ≤ 1 := by
  rw [← norm_factor θ]; exact Complex.abs_re_le_norm _

theorem sqrt_bound {b x : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) :
    2 * Real.sqrt (b * (1 + b) * (x * (1 + x))) ≤ b + x + 2 * b * x := by
  have h : Real.sqrt (b * (1 + b) * (x * (1 + x))) ≤ (b + x + 2 * b * x) / 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg (b - x)]
  linarith

theorem step_nonneg {b x : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) (θ : UnitAddCircle) : 0 ≤ step b x θ := by
  have h1 := sqrt_bound hb hx
  have h2 := (abs_le.1 (abs_factor_re θ)).1
  have h3 := Real.sqrt_nonneg (b * (1 + b) * (x * (1 + x)))
  unfold step; nlinarith

/-- Mean over the phase of the spacer. -/
def mean1 (F : ℝ → ℝ) (b x : ℝ) : ℝ := ∫ θ, F (step b x θ) ∂phase

theorem continuous_mean1 {F : ℝ → ℝ} (hF : Continuous F) :
    Continuous fun p : ℝ × ℝ => mean1 F p.1 p.2 := by
  have h : Continuous (Function.uncurry fun (p : ℝ × ℝ) (θ : UnitAddCircle) => F (step p.1 p.2 θ)) :=
    hF.comp (continuous_step.comp
      ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  have := continuous_parametric_integral_of_continuous (μ := phase) h (s := Set.univ) isCompact_univ
  simpa [mean1] using this

theorem abs_integral_le_of_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) : |∫ x, f x ∂μ| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
    (Eventually.of_forall fun x => by simpa using h x)
  simpa using this

theorem abs_mean1_le {F : ℝ → ℝ} {C : ℝ} (h : ∀ x, |F x| ≤ C) (b x : ℝ) : |mean1 F b x| ≤ C :=
  abs_integral_le_of_prob phase fun _ => h _

/-- Only the modulus of the coefficient of the phase factor matters. -/
theorem integral_rot {F : ℝ → ℝ} (hF : Continuous F) (k : ℝ) (c : ℂ) :
    ∫ θ, F (k + 2 * (c * factor θ).re) ∂phase = ∫ θ, F (k + 2 * ‖c‖ * (factor θ).re) ∂phase := by
  by_cases hc : c = 0
  · simp [hc]
  · have hn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hc
    obtain ⟨x₀, hx₀⟩ := exists_factor (z := c / ‖c‖) (by rw [norm_div]; simp [hc])
    have hcont : Continuous fun θ : UnitAddCircle => F (k + 2 * ‖c‖ * (factor θ).re) :=
      hF.comp (continuous_const.add (continuous_const.mul
        (Complex.continuous_re.comp continuous_factor)))
    rw [← integral_phase_affine hcont.aestronglyMeasurable (n := 1) one_ne_zero x₀]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only [one_zsmul, factor_add, hx₀]
    congr 2
    rw [mul_assoc]; congr 1
    rw [← Complex.re_ofReal_mul]; congr 1
    field_simp

section comm
variable {a b x : ℝ}

theorem normSq_two (p q : ℝ) (u : ℂ) (hu : ‖u‖ = 1) :
    ‖(p : ℂ) * u + q‖ ^ 2 = p ^ 2 + q ^ 2 + 2 * (p * q) * u.re := by
  have hn : u.re * u.re + u.im * u.im = 1 := by
    have := Complex.normSq_eq_norm_sq u; rw [hu, Complex.normSq_apply] at this; simpa using this
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  linear_combination p ^ 2 * hn

/-- `|P v + Q|²` for complex `P`, `Q` with `|Q|² = 1 + z`, `|P|² = z`, weighted by a layer. -/
theorem layer_mean {F : ℝ → ℝ} (hF : Continuous F) {b z : ℝ} (hb : 0 ≤ b) (hz : 0 ≤ z) {P Q : ℂ}
    (hP : ‖P‖ ^ 2 = z) (hQ : ‖Q‖ ^ 2 = 1 + z) :
    ∫ θ, F (‖P * factor θ * (Real.sqrt b : ℝ) + Q * (Real.sqrt (1 + b) : ℝ)‖ ^ 2 - 1) ∂phase =
      mean1 F b z := by
  set c : ℂ := P * conj Q * (Real.sqrt b * Real.sqrt (1 + b) : ℝ) with hc
  have hb1 : 0 ≤ 1 + b := by linarith
  have hcn : ‖c‖ = Real.sqrt (b * (1 + b) * (z * (1 + z))) := by
    rw [hc, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), ← Real.sqrt_mul hb]
    have h1 : ‖P‖ = Real.sqrt z := by rw [← hP, Real.sqrt_sq (norm_nonneg _)]
    have h2 : ‖Q‖ = Real.sqrt (1 + z) := by rw [← hQ, Real.sqrt_sq (norm_nonneg _)]
    rw [h1, h2, ← Real.sqrt_mul hz, ← Real.sqrt_mul (by positivity)]
    congr 1; ring
  have key : ∀ θ, ‖P * factor θ * (Real.sqrt b : ℝ) + Q * (Real.sqrt (1 + b) : ℝ)‖ ^ 2 - 1 =
      (b + z + 2 * b * z) + 2 * (c * factor θ).re := by
    intro θ
    have e : ∀ X Y : ℂ, ‖X + Y‖ ^ 2 = ‖X‖ ^ 2 + ‖Y‖ ^ 2 + 2 * (X * conj Y).re := by
      intro X Y
      simp only [← Complex.normSq_eq_norm_sq]; exact Complex.normSq_add X Y
    rw [e, norm_mul, norm_mul, norm_mul, norm_factor, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, hP, hQ,
      Real.sq_sqrt hb, Real.sq_sqrt hb1]
    have : P * factor θ * (Real.sqrt b : ℝ) * conj (Q * (Real.sqrt (1 + b) : ℝ)) = c * factor θ := by
      rw [hc, map_mul, Complex.conj_ofReal]; push_cast; ring
    rw [this]; ring
  simp only [key]
  rw [integral_rot hF, hcn]
  rfl

theorem twice (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) {F : ℝ → ℝ} (hF : Continuous F) :
    mean1 (fun y => mean1 F b y) a x = mean1 (fun y => mean1 F x y) a b := by
  have ha1 : 0 ≤ 1 + a := by linarith
  have hb1 : 0 ≤ 1 + b := by linarith
  have hx1 : 0 ≤ 1 + x := by linarith
  let W : UnitAddCircle → UnitAddCircle → ℂ := fun u v =>
    ((Real.sqrt x * Real.sqrt (1 + a) : ℝ) * factor u + (Real.sqrt (1 + x) * Real.sqrt a : ℝ)) *
        factor v * (Real.sqrt b : ℝ) +
      ((Real.sqrt x * Real.sqrt a : ℝ) * factor u + (Real.sqrt (1 + x) * Real.sqrt (1 + a) : ℝ)) *
        (Real.sqrt (1 + b) : ℝ)
  have hsq : ∀ {p q r s : ℝ}, 0 ≤ p → 0 ≤ q → 0 ≤ r → 0 ≤ s →
      Real.sqrt p * Real.sqrt q * (Real.sqrt r * Real.sqrt s) = Real.sqrt (p * q * (r * s)) := by
    intro p q r s hp hq hr hs
    rw [Real.sqrt_mul (mul_nonneg hp hq), Real.sqrt_mul hp, Real.sqrt_mul hr]
  -- first association
  have h1 : ∀ u, ∫ v, F (‖W u v‖ ^ 2 - 1) ∂phase = mean1 F b (step a x u) := by
    intro u
    refine layer_mean hF hb (step_nonneg ha hx u) ?_ ?_
    · rw [normSq_two _ _ _ (norm_factor u), hsq hx ha1 hx1 ha, mul_pow, mul_pow, Real.sq_sqrt hx,
        Real.sq_sqrt ha1, Real.sq_sqrt hx1, Real.sq_sqrt ha,
        show x * (1 + a) * ((1 + x) * a) = a * (1 + a) * (x * (1 + x)) by ring]
      unfold step; ring
    · rw [normSq_two _ _ _ (norm_factor u), hsq hx ha hx1 ha1, mul_pow, mul_pow, Real.sq_sqrt hx,
        Real.sq_sqrt ha1, Real.sq_sqrt hx1, Real.sq_sqrt ha,
        show x * a * ((1 + x) * (1 + a)) = a * (1 + a) * (x * (1 + x)) by ring]
      unfold step; ring
  -- second association
  have h2 : ∀ v, ∫ u, F (‖W u v‖ ^ 2 - 1) ∂phase = mean1 F x (step a b v) := by
    intro v
    have e : ∀ u, W u v =
        ((Real.sqrt b * Real.sqrt (1 + a) : ℝ) * factor v + (Real.sqrt (1 + b) * Real.sqrt a : ℝ)) *
          factor u * (Real.sqrt x : ℝ) +
        ((Real.sqrt b * Real.sqrt a : ℝ) * factor v + (Real.sqrt (1 + b) * Real.sqrt (1 + a) : ℝ)) *
          (Real.sqrt (1 + x) : ℝ) := by
      intro u; simp only [W]; push_cast; ring
    simp only [e]
    refine layer_mean hF hx (step_nonneg ha hb v) ?_ ?_
    · rw [normSq_two _ _ _ (norm_factor v), hsq hb ha1 hb1 ha, mul_pow, mul_pow, Real.sq_sqrt hb,
        Real.sq_sqrt ha1, Real.sq_sqrt hb1, Real.sq_sqrt ha,
        show b * (1 + a) * ((1 + b) * a) = a * (1 + a) * (b * (1 + b)) by ring]
      unfold step; ring
    · rw [normSq_two _ _ _ (norm_factor v), hsq hb ha hb1 ha1, mul_pow, mul_pow, Real.sq_sqrt hb,
        Real.sq_sqrt ha1, Real.sq_sqrt hb1, Real.sq_sqrt ha,
        show b * a * ((1 + b) * (1 + a)) = a * (1 + a) * (b * (1 + b)) by ring]
      unfold step; ring
  have hcont : Continuous (Function.uncurry fun u v => F (‖W u v‖ ^ 2 - 1)) := by
    have c1 : Continuous fun p : UnitAddCircle × UnitAddCircle => factor p.1 :=
      continuous_factor.comp continuous_fst
    have c2 : Continuous fun p : UnitAddCircle × UnitAddCircle => factor p.2 :=
      continuous_factor.comp continuous_snd
    refine hF.comp ?_
    simp only [W]
    fun_prop
  calc mean1 (fun y => mean1 F b y) a x = ∫ u, ∫ v, F (‖W u v‖ ^ 2 - 1) ∂phase ∂phase := by
        simp only [h1]; rfl
    _ = ∫ v, ∫ u, F (‖W u v‖ ^ 2 - 1) ∂phase ∂phase := by
        refine integral_integral_swap ?_
        exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    _ = _ := by simp only [h2]; rfl

/-- **The averages over the phases commute.** -/
theorem mean1_comm (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) {F : ℝ → ℝ} (hF : Continuous F) :
    mean1 (fun y => mean1 F b y) a x = mean1 (fun y => mean1 F a y) b x := by
  rw [twice ha hb hx hF, twice hb ha hx hF]
  unfold mean1
  simp only [step_symm a b]

end comm

/-- Mean transmission of two parts in series, as a function of the two resistances. -/
def ker (x y : ℝ) : ℝ := 1 / (1 + |x| + |y|)

theorem ker_symm (x y : ℝ) : ker x y = ker y x := by unfold ker; congr 1; ring

theorem ker_pos (x y : ℝ) : 0 < ker x y := by unfold ker; positivity

theorem abs_ker_le (x y : ℝ) : |ker x y| ≤ 1 := by
  rw [abs_of_pos (ker_pos x y), ker, div_le_one (by positivity)]
  linarith [abs_nonneg x, abs_nonneg y]

theorem continuous_ker : Continuous fun p : ℝ × ℝ => ker p.1 p.2 := by
  unfold ker
  exact continuous_const.div (by fun_prop) fun p => by positivity

/-- **Three layers with two independent phases** (equation (three) of the paper). -/
theorem mean1_ker {b x y : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    mean1 (fun z => ker z y) b x = 1 / Real.sqrt ((1 + b + x + y) ^ 2 + 4 * b * x * y) := by
  set q := 2 * Real.sqrt (b * (1 + b) * (x * (1 + x))) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq2 : q ^ 2 = 4 * (b * (1 + b) * (x * (1 + x))) := by
    rw [hq, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have e1 : ∀ θ, ker (step b x θ) y = 1 / ((1 + b + x + y + 2 * b * x) + q * (factor θ).re) := by
    intro θ
    unfold ker
    rw [abs_of_nonneg (step_nonneg hb hx θ), abs_of_nonneg hy]
    congr 1; unfold step; ring
  have hdisc : (1 + b + x + y + 2 * b * x) ^ 2 - q ^ 2 = (1 + b + x + y) ^ 2 + 4 * b * x * y := by
    rw [hq2]; ring
  have hlt : |q| < 1 + b + x + y + 2 * b * x := by
    rw [abs_of_nonneg hq0]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    have : 0 < (1 + b + x + y) ^ 2 + 4 * b * x * y := by positivity
    linarith
  unfold mean1
  simp only [e1]
  rw [mean_inv_cos hlt, hdisc]

theorem mean1_ker_symm {b x y : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    mean1 (fun z => ker z y) b x = mean1 (fun z => ker x z) b y := by
  have h : (fun z => ker x z) = fun z => ker z x := by funext z; exact ker_symm x z
  rw [h, mean1_ker hb hx hy, mean1_ker hb hy hx]
  congr 2; ring

/-! ### Laws of resistances -/

/-- A law of a resistance: a probability measure on `[0, ∞)`. -/
structure Law (μ : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  nonneg : ∀ᵐ x ∂μ, 0 ≤ x

theorem law_dirac {b : ℝ} (hb : 0 ≤ b) : Law (Measure.dirac b) :=
  ⟨inferInstance, by rw [ae_dirac_eq]; exact hb⟩

/-- Law of the resistance after a layer with the law `μ` has been added to a part with the law
`lam`, with a uniformly distributed phase, everything independent. -/
def push (μ lam : Measure ℝ) : Measure ℝ :=
  (lam.prod (μ.prod phase)).map fun p => step p.2.1 p.1 p.2.2

theorem continuous_step' : Continuous fun p : ℝ × ℝ × UnitAddCircle => step p.2.1 p.1 p.2.2 :=
  continuous_step.comp (by fun_prop : Continuous fun p : ℝ × ℝ × UnitAddCircle => (p.2.1, p.1, p.2.2))

theorem law_push {μ lam : Measure ℝ} (hμ : Law μ) (hl : Law lam) : Law (push μ lam) := by
  have := hμ.prob
  have := hl.prob
  refine ⟨(Measure.isProbabilityMeasure_map_iff continuous_step'.aemeasurable).2 inferInstance, ?_⟩
  unfold push
  rw [ae_map_iff continuous_step'.aemeasurable measurableSet_Ici]
  have h1 : ∀ᵐ p ∂(lam.prod (μ.prod phase)), 0 ≤ p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hl.nonneg
  have h2 : ∀ᵐ p ∂(lam.prod (μ.prod phase)), 0 ≤ p.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hμ.nonneg)
  filter_upwards [h1, h2] with p hp1 hp2
  exact step_nonneg hp2 hp1 _

theorem integrable_of_bdd {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α]
    [SecondCountableTopology α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Continuous f) {C : ℝ} (h : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun x => by simpa using h x)

theorem continuous_integral_param {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {μ : Measure ℝ} [IsFiniteMeasure μ] {f : X → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) {C : ℝ} (h : ∀ x y, |f x y| ≤ C) :
    Continuous fun x => ∫ y, f x y ∂μ :=
  continuous_of_dominated (bound := fun _ => C)
    (fun x => (hf.comp (Continuous.prodMk_right x)).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun y => by simpa using h x y) (integrable_const C)
    (Eventually.of_forall fun y => hf.comp (Continuous.prodMk_left y))

theorem integral_push {μ lam : Measure ℝ} (hμ : Law μ) (hl : Law lam) {F : ℝ → ℝ}
    (hF : Continuous F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    ∫ y, F y ∂(push μ lam) = ∫ x, ∫ b, mean1 F b x ∂μ ∂lam := by
  have := hμ.prob
  have := hl.prob
  unfold push
  have hi : Integrable (fun p : ℝ × ℝ × UnitAddCircle => F (step p.2.1 p.1 p.2.2))
      (lam.prod (μ.prod phase)) := integrable_of_bdd (hF.comp continuous_step') fun p => hC _
  rw [integral_map continuous_step'.aemeasurable hF.aestronglyMeasurable, integral_prod _ hi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hc : Continuous fun p : ℝ × UnitAddCircle => F (step p.1 x p.2) :=
    hF.comp (continuous_step.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
  have hi2 : Integrable (fun p : ℝ × UnitAddCircle => F (step p.1 x p.2)) (μ.prod phase) :=
    integrable_of_bdd hc fun p => hC _
  exact integral_prod _ hi2

/-- The laws after the two layers in both orders are the same. -/
theorem push_comm {μ ν lam : Measure ℝ} (hμ : Law μ) (hν : Law ν) (hl : Law lam) :
    push μ (push ν lam) = push ν (push μ lam) := by
  have i1 := hμ.prob
  have i2 := hν.prob
  have i3 := hl.prob
  have i4 := (law_push hμ (law_push hν hl)).prob
  have i5 := (law_push hν (law_push hμ hl)).prob
  have expand : ∀ {μ ν : Measure ℝ}, Law μ → Law ν → ∀ F : ℝ →ᵇ ℝ,
      ∫ y, F y ∂(push μ (push ν lam)) =
        ∫ x, ∫ b, ∫ a, mean1 (fun y => mean1 F a y) b x ∂μ ∂ν ∂lam := by
    intro μ ν hμ hν F
    have i1 := hμ.prob
    have i2 := hν.prob
    have hC : ∀ x, |F x| ≤ ‖F‖ := fun x => by simpa using F.norm_coe_le_norm x
    have c1 := continuous_mean1 F.continuous
    have b1 := abs_mean1_le hC
    have c2 : Continuous (Function.uncurry fun (y a : ℝ) => mean1 F a y) :=
      c1.comp (continuous_snd.prodMk continuous_fst)
    rw [integral_push hμ (law_push hν hl) F.continuous hC,
      integral_push hν hl (continuous_integral_param c2 fun y a => b1 a y)
        fun y => abs_integral_le_of_prob μ fun a => b1 a y]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    simp only [mean1]
    refine integral_integral_swap (f := fun θ a => ∫ φ, F (step a (step b x θ) φ) ∂phase) ?_
    refine integrable_of_bdd (C := ‖F‖) ?_ fun p => b1 _ _
    have : Continuous fun p : UnitAddCircle × ℝ => (p.2, step b x p.1) :=
      continuous_snd.prodMk (continuous_step.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_fst)))
    exact c1.comp this
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  rw [expand hμ hν F, expand hν hμ F]
  have hC : ∀ x, |F x| ≤ ‖F‖ := fun x => by simpa using F.norm_coe_le_norm x
  have c1 := continuous_mean1 F.continuous
  have b1 := abs_mean1_le hC
  refine integral_congr_ae ?_
  filter_upwards [hl.nonneg] with x hx
  have hcont : Continuous fun p : ℝ × ℝ => mean1 (fun y => mean1 F p.2 y) p.1 x := by
    have h : Continuous (Function.uncurry fun (p : ℝ × ℝ) (θ : UnitAddCircle) =>
        mean1 F p.2 (step p.1 x θ)) := by
      have h1 : Continuous fun q : (ℝ × ℝ) × UnitAddCircle => step q.1.1 x q.2 :=
        continuous_step.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_const.prodMk continuous_snd))
      exact c1.comp ((continuous_snd.comp continuous_fst).prodMk h1)
    have := continuous_parametric_integral_of_continuous (μ := phase) h (s := Set.univ) isCompact_univ
    simpa [mean1] using this
  calc ∫ b, ∫ a, mean1 (fun y => mean1 F a y) b x ∂μ ∂ν
      = ∫ b, ∫ a, mean1 (fun y => mean1 F b y) a x ∂μ ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hν.nonneg] with b hb
        refine integral_congr_ae ?_
        filter_upwards [hμ.nonneg] with a ha
        exact mean1_comm hb ha hx F.continuous
    _ = ∫ a, ∫ b, mean1 (fun y => mean1 F b y) a x ∂ν ∂μ := by
        refine integral_integral_swap (f := fun b a => mean1 (fun y => mean1 F b y) a x) ?_
        have hc2 : Continuous fun p : ℝ × ℝ => mean1 (fun y => mean1 F p.1 y) p.2 x :=
          hcont.comp (continuous_snd.prodMk continuous_fst)
        exact integrable_of_bdd (C := ‖F‖) hc2
          fun p => abs_mean1_le (fun y => b1 p.1 y) p.2 x

/-! ### The form -/

/-- Mean transmission of two independent parts in series with a uniform phase in between. -/
def form (lam lam' : Measure ℝ) : ℝ := ∫ x, ∫ y, ker x y ∂lam' ∂lam

/-- A layer may be moved from the left part to the right part. -/
theorem form_push {μ lam lam' : Measure ℝ} (hμ : Law μ) (hl : Law lam) (hl' : Law lam') :
    form (push μ lam) lam' = form lam (push μ lam') := by
  have i1 := hμ.prob
  have i2 := hl.prob
  have i3 := hl'.prob
  unfold form
  have b0 : ∀ x y, |ker x y| ≤ 1 := abs_ker_le
  rw [integral_push hμ hl (continuous_integral_param (f := fun x y => ker x y) continuous_ker b0)
    fun x => abs_integral_le_of_prob lam' fun y => b0 x y]
  refine integral_congr_ae ?_
  filter_upwards [hl.nonneg] with x hx
  have cx : Continuous fun y => ker x y := continuous_ker.comp (Continuous.prodMk_right x)
  rw [integral_push hμ hl' cx (b0 x)]
  have cm := continuous_mean1 cx
  have bm := abs_mean1_le (b0 x)
  calc ∫ b, mean1 (fun z => ∫ y, ker z y ∂lam') b x ∂μ
      = ∫ b, ∫ y, mean1 (fun z => ker x z) b y ∂lam' ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hμ.nonneg] with b hb
        calc mean1 (fun z => ∫ y, ker z y ∂lam') b x
            = ∫ y, mean1 (fun z => ker z y) b x ∂lam' := by
              unfold mean1
              refine integral_integral_swap (f := fun θ y => ker (step b x θ) y) ?_
              have hc3 : Continuous fun p : UnitAddCircle × ℝ => ker (step b x p.1) p.2 := by
                have h1 : Continuous fun p : UnitAddCircle × ℝ => step b x p.1 :=
                  continuous_step.comp (continuous_const.prodMk (continuous_const.prodMk continuous_fst))
                exact continuous_ker.comp (h1.prodMk continuous_snd)
              exact integrable_of_bdd (C := 1) hc3 fun p => b0 _ _
          _ = _ := by
              refine integral_congr_ae ?_
              filter_upwards [hl'.nonneg] with y hy
              exact mean1_ker_symm hb hx hy
    _ = ∫ y, ∫ b, mean1 (fun z => ker x z) b y ∂μ ∂lam' :=
        integral_integral_swap (f := fun b y => mean1 (fun z => ker x z) b y)
          (integrable_of_bdd (C := 1) cm fun p => bm _ _)

/-- `T R^m` as a function of the resistance. -/
def hh (m : ℕ) (x : ℝ) : ℝ := 1 / (1 + |x|) * (|x| / (1 + |x|)) ^ m

theorem continuous_hh (m : ℕ) : Continuous (hh m) := by
  unfold hh
  have h : ∀ x : ℝ, 1 + |x| ≠ 0 := fun x => by positivity
  exact (continuous_const.div (by fun_prop) h).mul (((continuous_abs).div (by fun_prop) h).pow m)

theorem hh_nonneg (m : ℕ) (x : ℝ) : 0 ≤ hh m x := by unfold hh; positivity

theorem frac_lt (x : ℝ) : |x| / (1 + |x|) < 1 := by rw [div_lt_one (by positivity)]; linarith

theorem abs_hh_le (m : ℕ) (x : ℝ) : |hh m x| ≤ 1 := by
  rw [abs_of_nonneg (hh_nonneg m x)]
  unfold hh
  have h1 : 1 / (1 + |x|) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [abs_nonneg x]
  have h2 : (|x| / (1 + |x|)) ^ m ≤ 1 := pow_le_one₀ (by positivity) (frac_lt x).le
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
    _ = 1 := one_mul 1

theorem hasSum_ker (x y : ℝ) : HasSum (fun m => hh m x * hh m y) (ker x y) := by
  have h0 : 0 ≤ |x| / (1 + |x|) * (|y| / (1 + |y|)) := by positivity
  have h1 : |x| / (1 + |x|) * (|y| / (1 + |y|)) < 1 :=
    mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (frac_lt x) (frac_lt y).le
  have h := (hasSum_geometric_of_lt_one h0 h1).mul_left (1 / (1 + |x|) * (1 / (1 + |y|)))
  have e : 1 / (1 + |x|) * (1 / (1 + |y|)) * (1 - |x| / (1 + |x|) * (|y| / (1 + |y|)))⁻¹ = ker x y := by
    have hx : (1 + |x|) ≠ 0 := by positivity
    have hy : (1 + |y|) ≠ 0 := by positivity
    have e2 : 1 - |x| / (1 + |x|) * (|y| / (1 + |y|)) = (1 + |x| + |y|) / ((1 + |x|) * (1 + |y|)) := by
      field_simp; ring
    rw [e2, ker]
    have : 1 + |x| + |y| ≠ 0 := by positivity
    field_simp
  rw [e] at h
  refine h.congr_fun ?_
  intro m; unfold hh; rw [mul_pow]; ring

/-- The moments `E[T R^m]` of a law. -/
def moment (lam : Measure ℝ) (m : ℕ) : ℝ := ∫ x, hh m x ∂lam

/-- **Positive weights:** the mean transmission of two parts is `∑ E[T R^m] E'[T R^m]`. -/
theorem hasSum_form (lam lam' : Measure ℝ) [IsProbabilityMeasure lam] [IsProbabilityMeasure lam'] :
    HasSum (fun m => moment lam m * moment lam' m) (form lam lam') := by
  have hint : Integrable (fun p : ℝ × ℝ => ker p.1 p.2) (lam.prod lam') :=
    integrable_of_bdd (C := 1) continuous_ker fun p => abs_ker_le _ _
  have h := hasSum_integral_of_dominated_convergence (μ := lam.prod lam')
    (F := fun m (p : ℝ × ℝ) => hh m p.1 * hh m p.2) (f := fun p => ker p.1 p.2)
    (fun m p => hh m p.1 * hh m p.2)
    (fun m => (((continuous_hh m).comp continuous_fst).mul
      ((continuous_hh m).comp continuous_snd)).aestronglyMeasurable)
    (fun m => Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hh_nonneg _ _) (hh_nonneg _ _))])
    (Eventually.of_forall fun p => (hasSum_ker p.1 p.2).summable)
    (by simpa only [(hasSum_ker _ _).tsum_eq] using hint)
    (Eventually.of_forall fun p => hasSum_ker p.1 p.2)
  have e1 : ∫ p, ker p.1 p.2 ∂(lam.prod lam') = form lam lam' := integral_prod _ hint
  rw [e1] at h
  refine h.congr_fun fun m => ?_
  exact (integral_prod_mul (hh m) (hh m)).symm

end GMR
