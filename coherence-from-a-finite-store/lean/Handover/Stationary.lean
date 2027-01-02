import Handover.OneCut
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Stationary beams: growth law, Lorentzian line. -/

open scoped InnerProductSpace
open MeasureTheory Set

noncomputable section

namespace Handover

/-- The law for numbers that some cut reaches. -/
theorem reaches_le {n : ℕ} {x y : ℝ} {g : ℂ} (h : Reaches n x y g) : ‖g‖ ≤ c n * ((x + y + 1) / 2) := by
  obtain ⟨H, _, _, _, C, ι, ω, rfl, rfl, rfl⟩ := h
  obtain ⟨_, _, h1, h2⟩ := one_cut H n C ι ω
  exact h1.trans h2

/-! ### Algebra of the Lorentzian line -/

lemma cot_sq (n : ℕ) : Real.cot (Real.pi / (2 * (n + 2))) ^ 4 = ((1 + c n) / (1 - c n)) ^ 2 := by
  have e : c n = 2 * Real.cos (Real.pi / (2 * (n + 2))) ^ 2 - 1 := by
    rw [← Real.cos_two_mul, c]; congr 1; field_simp
  have h1 : Real.sin (Real.pi / (2 * (n + 2))) ^ 2 = 1 - Real.cos (Real.pi / (2 * (n + 2))) ^ 2 := Real.sin_sq _
  rw [Real.cot_eq_cos_div_sin, div_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, h1, ← div_pow, e]
  congr 1
  rw [show 1 + (2 * Real.cos (Real.pi / (2 * (n + 2))) ^ 2 - 1) = 2 * Real.cos (Real.pi / (2 * (n + 2))) ^ 2 by ring,
    show 1 - (2 * Real.cos (Real.pi / (2 * (n + 2))) ^ 2 - 1) = 2 * (1 - Real.cos (Real.pi / (2 * (n + 2))) ^ 2) by ring,
    mul_div_mul_left _ _ two_ne_zero]

lemma deriv_line {C b y : ℝ} (hb : 0 < b) (hy : 0 < y) :
    deriv (fun y => C * b / (b + y)) y = -(C * b) / (b + y) ^ 2 := by
  have h := (hasDerivAt_const y (C * b)).div ((hasDerivAt_id y).const_add b) (by simp; positivity)
  rw [show (fun y => C * b / (b + y)) = (fun _ : ℝ => C * b) / (fun y => b + id y) from rfl, h.deriv]
  simp

theorem lorentz_algebra : LorentzAlgebra := by
  intro n C b hC hb
  have c0 := c_nonneg n
  have c1 := c_lt_one n
  have d : 0 < 1 - c n := by linarith
  have key : 1 + 2 * C ≤ Real.cot (Real.pi / (2 * (n + 2))) ^ 4 ↔ C * (1 - c n) ^ 2 ≤ 2 * c n := by
    rw [cot_sq, div_pow, le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith
  rw [key]
  have form : ∀ y > 0, (-y * deriv (fun y => C * b / (b + y)) y ≤ c n * (C * b / (b + y) + 1 / 2) ↔
      2 * C * b * (y * (1 - c n) - c n * b) ≤ c n * (b + y) ^ 2) := by
    intro y hy
    have p : 0 < b + y := by linarith
    have e : c n * (C * b / (b + y) + 1 / 2) - -y * deriv (fun y => C * b / (b + y)) y
        = (c n * (b + y) ^ 2 - 2 * C * b * (y * (1 - c n) - c n * b)) / (2 * (b + y) ^ 2) := by
      rw [deriv_line hb hy]; field_simp; ring
    rw [← sub_nonneg, e, ← sub_nonneg (b := 2 * C * b * (y * (1 - c n) - c n * b))]
    constructor
    · intro h; by_contra hn
      exact absurd h (not_le.mpr (div_neg_of_neg_of_pos (not_le.mp hn) (by positivity)))
    · intro h; exact div_nonneg h (by positivity)
  constructor
  · intro h
    have hy : 0 < b * (1 + c n) / (1 - c n) := by positivity
    have k := (form _ hy).mp (h _ hy)
    have e1 : b * (1 + c n) / (1 - c n) * (1 - c n) - c n * b = b := by field_simp; ring
    have e2 : b + b * (1 + c n) / (1 - c n) = 2 * b / (1 - c n) := by field_simp; ring
    rw [e1, e2, div_pow, mul_div_assoc', le_div_iff₀ (by positivity)] at k
    have b2 : 0 < 2 * b ^ 2 := by positivity
    nlinarith
  · intro h y hy
    rw [form y hy]
    have sq : 4 * b * (y * (1 - c n) - c n * b) ≤ (b + y) ^ 2 * (1 - c n) ^ 2 := by
      nlinarith [sq_nonneg (b * (1 + c n) - (1 - c n) * y)]
    rcases le_or_gt (y * (1 - c n) - c n * b) 0 with s | s
    · have : 2 * C * b * (y * (1 - c n) - c n * b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) s
      have : 0 ≤ c n * (b + y) ^ 2 := by positivity
      linarith
    · refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (1 - c n) ^ 2)
      have i1 := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 2 * b * (y * (1 - c n) - c n * b))
      have i2 := mul_le_mul_of_nonneg_left sq c0
      nlinarith

/-! ### The growth law -/

lemma int_abs {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) : Integrable fun x => f |x| := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn f (Ici (-0)) := by rw [neg_zero]; exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hf
    exact h1.comp_neg_Iic.congr_fun (fun x hx => by simp only [abs_of_nonpos (mem_Iic.mp hx)]) measurableSet_Iic
  · exact hf.congr_fun (fun x hx => by simp only [abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi

lemma int_exp {a : ℝ} (ha : 0 < a) : Integrable fun t : ℝ => Real.exp (-(a * |t|)) := by
  have h := int_abs (f := fun t => Real.exp (-a * t)) (exp_neg_integrableOn_Ioi 0 ha)
  simpa only [neg_mul] using h

lemma t_exp_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    t * Real.exp (-(a * t)) ≤ 2 / a * Real.exp (-(a / 2 * t)) := by
  have h1 : a / 2 * t ≤ Real.exp (a / 2 * t) := by linarith [Real.add_one_le_exp (a / 2 * t)]
  have e : Real.exp (-(a * t)) = Real.exp (-(a / 2 * t)) * Real.exp (-(a / 2 * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e1 : Real.exp (a / 2 * t) * Real.exp (-(a / 2 * t)) = 1 := by rw [← Real.exp_add]; simp
  have h2 : a / 2 * t * Real.exp (-(a / 2 * t)) ≤ 1 := by
    rw [← e1]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have h3 : t * Real.exp (-(a / 2 * t)) ≤ 2 / a := by
    rw [le_div_iff₀ ha]; linarith
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

section Beam

variable {n : ℕ} (β : Beam n)
include β

lemma Beam.g_meas : AEStronglyMeasurable (fun t => (β.G t).re) volume :=
  Complex.continuous_re.comp_aestronglyMeasurable β.meas

lemma Beam.g_bound (t : ℝ) : |(β.G t).re| ≤ β.flux := (Complex.abs_re_le_norm _).trans (β.bound t)

lemma Beam.flux_nonneg : 0 ≤ β.flux := (norm_nonneg _).trans (β.bound 0)

lemma exp_meas (f : ℝ → ℝ) (hf : Continuous f) : AEStronglyMeasurable (fun t => f t * (β.G t).re) volume :=
  hf.aestronglyMeasurable.mul β.g_meas

/-- Derivative of the photon number with respect to the rate of the mode. -/
lemma Beam.hasDeriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt (photons β.G) (∫ t : ℝ, -(|t| * Real.exp (-(y * |t|))) * (β.G t).re) y := by
  have F0 := β.flux_nonneg
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (s := Ioi (y / 2))
    (bound := fun t => 2 / (y / 2) * Real.exp (-(y / 2 / 2 * |t|)) * β.flux)
    (F := fun x t => Real.exp (-(x * |t|)) * (β.G t).re)
    (F' := fun x t => -(|t| * Real.exp (-(x * |t|))) * (β.G t).re) (Ioi_mem_nhds (by linarith)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Filter.Eventually.of_forall fun x => exp_meas β (fun t => Real.exp (-(x * |t|))) (by fun_prop)
  · refine ((int_exp hy).mul_const β.flux).mono' (exp_meas β _ (by fun_prop)) (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (β.g_bound t) (Real.exp_pos _).le
  · exact exp_meas β (fun t => -(|t| * Real.exp (-(y * |t|)))) (by fun_prop)
  · refine Filter.Eventually.of_forall fun t x hx => ?_
    have a0 := abs_nonneg t
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg a0 (Real.exp_pos _).le)]
    refine mul_le_mul ?_ (β.g_bound t) (abs_nonneg _) (by positivity)
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) a0) (t_exp_le (by positivity) a0)
    exact neg_le_neg (mul_le_mul_of_nonneg_right (le_of_lt hx) a0)
  · exact ((int_exp (by positivity)).const_mul _).mul_const _
  · refine Filter.Eventually.of_forall fun t x _ => ?_
    have h : HasDerivAt (fun x => Real.exp (-(x * |t|)) * (β.G t).re)
        (Real.exp (-(x * |t|)) * -(1 * |t|) * (β.G t).re) x :=
      (((hasDerivAt_id x).mul_const |t|).neg.exp).mul_const (β.G t).re
    exact h.congr_deriv (by ring)

/-- The coherence of the exponential modes is `-y N'(y)`. -/
lemma Beam.re_coh {y : ℝ} (hy : 0 < y) :
    ((((2 * y : ℝ) : ℂ) * ∫ τ in Ioi (0 : ℝ), ((τ * Real.exp (-(y * τ)) : ℝ) : ℂ) * β.G (-τ))).re
      = -y * deriv (photons β.G) y := by
  have F0 := β.flux_nonneg
  have gabs : ∀ t, (β.G |t|).re = (β.G t).re := fun t => by
    rcases abs_cases t with ⟨e, _⟩ | ⟨e, _⟩
    · rw [e]
    · rw [e, β.herm, Complex.conj_re]
  have mG : AEStronglyMeasurable (fun τ => β.G (-τ)) volume := by
    have : (fun τ => β.G (-τ)) = fun τ => starRingEnd ℂ (β.G τ) := funext β.herm
    rw [this]; exact Complex.continuous_conj.comp_aestronglyMeasurable β.meas
  have int : IntegrableOn (fun τ : ℝ => ((τ * Real.exp (-(y * τ)) : ℝ) : ℂ) * β.G (-τ)) (Ioi 0) := by
    refine Integrable.mono' (((int_exp (half_pos hy)).const_mul (2 / y)).mul_const β.flux).integrableOn
      (((Complex.continuous_ofReal.comp (by fun_prop : Continuous fun τ : ℝ => τ * Real.exp (-(y * τ)))).aestronglyMeasurable.mul
        mG).restrict) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun τ hτ => ?_)
    have hτ' : 0 < τ := hτ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos hτ']
    exact mul_le_mul (t_exp_le hy hτ'.le) (β.bound _) (norm_nonneg _) (by positivity)
  rw [(β.hasDeriv hy).deriv, Complex.re_ofReal_mul]
  have e1 : (∫ τ in Ioi (0 : ℝ), ((τ * Real.exp (-(y * τ)) : ℝ) : ℂ) * β.G (-τ)).re
      = ∫ τ in Ioi (0 : ℝ), τ * Real.exp (-(y * τ)) * (β.G τ).re := by
    have := (Complex.reCLM.integral_comp_comm int).symm
    simp only [Complex.reCLM_apply] at this
    rw [this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    simp only [Complex.re_ofReal_mul, β.herm, Complex.conj_re]
  have e2 : ∫ t : ℝ, -(|t| * Real.exp (-(y * |t|))) * (β.G t).re
      = -(2 * ∫ τ in Ioi (0 : ℝ), τ * Real.exp (-(y * τ)) * (β.G τ).re) := by
    rw [← integral_comp_abs (f := fun τ => τ * Real.exp (-(y * τ)) * (β.G τ).re), ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [gabs]; ring
  rw [e1, e2]; ring

lemma Beam.growth {y : ℝ} (hy : 0 < y) :
    -y * deriv (photons β.G) y ≤ c n * (photons β.G y + 1 / 2) := by
  rw [← β.re_coh hy]
  refine (Complex.re_le_norm _).trans ((reaches_le (β.cut y hy)).trans (le_of_eq ?_))
  ring

end Beam

theorem growth : Growth := by
  intro n β
  refine ⟨fun y hy => ⟨(β.hasDeriv hy).differentiableAt, β.growth hy⟩, ?_⟩
  have der : ∀ y > 0, HasDerivAt (fun y => (photons β.G y + 1 / 2) * y ^ c n)
      (deriv (photons β.G) y * y ^ c n + (photons β.G y + 1 / 2) * (c n * y ^ (c n - 1))) y := fun y hy => by
    have h1 := (β.hasDeriv hy).differentiableAt.hasDerivAt.add_const (1 / 2 : ℝ)
    exact h1.mul (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hy)))
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) (fun y hy => (der y hy).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]; exact fun y hy => (der y hy).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro y hy
    have hy' : 0 < y := hy
    rw [(der y hy).deriv, show y ^ c n = y * y ^ (c n - 1) by
      rw [Real.rpow_sub_one hy'.ne', mul_div_cancel₀ _ hy'.ne']]
    have p : 0 < y ^ (c n - 1) := Real.rpow_pos_of_pos hy' _
    nlinarith [mul_nonneg p.le (sub_nonneg.mpr (β.growth hy'))]

theorem lorentz_beam : LorentzBeam := by
  intro n β C b hC hb h
  refine (lorentz_algebra n C b hC hb).mp fun y hy => ?_
  have e : photons β.G =ᶠ[nhds y] fun y => C * b / (b + y) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hy) fun z hz => h z hz
  have k := β.growth hy
  rwa [e.deriv_eq, h y hy] at k

end Handover
