import GMR.Circle

/-!
# Thick spacers: the sum over the transverse wave vectors replaces the mean over the phases

The wave number `kz` across the layers has an absolutely continuous distribution under the uniform
measure of the Fermi disc, so the phases `D d_j kz` of thick spacers become uniformly distributed
and independent, jointly with every integrable function of the wave vector (Riemann-Lebesgue).
-/

open MeasureTheory Filter Topology ComplexConjugate UnitAddTorus

noncomputable section

namespace GMR

theorem continuous_kz (kF : ℝ) : Continuous (kz kF) := by unfold kz; fun_prop

theorem measurableSet_fermiDisc (kF : ℝ) : MeasurableSet (fermiDisc kF) :=
  (isOpen_lt (by fun_prop) continuous_const).measurableSet

/-- Lebesgue measure on the Fermi disc. -/
abbrev disc (kF : ℝ) : Measure (ℝ × ℝ) := volume.restrict (fermiDisc kF)

instance (kF : ℝ) : IsFiniteMeasure (disc kF) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  refine lt_of_le_of_lt (measure_mono ?_) (measure_closedBall_lt_top (x := (0 : ℝ × ℝ)) (r := |kF|))
  intro k hk
  simp only [fermiDisc, Set.mem_ofPred_eq] at hk
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  exact ⟨abs_le_abs_of_sq_le_sq (by nlinarith [sq_nonneg k.2]),
    abs_le_abs_of_sq_le_sq (by nlinarith [sq_nonneg k.1])⟩
where abs_le_abs_of_sq_le_sq {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) : ‖a‖ ≤ |b| := sq_le_sq.1 h

/-- The distribution of the wave number across the layers has a density. -/
theorem map_kz_ac (kF : ℝ) : (disc kF).map (kz kF) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [Measure.map_apply (continuous_kz kF).measurable hs,
    Measure.restrict_apply ((continuous_kz kF).measurable hs)]
  set T := kz kF ⁻¹' s ∩ fermiDisc kF with hTdef
  have hT : MeasurableSet T := ((continuous_kz kF).measurable hs).inter (measurableSet_fermiDisc kF)
  let h : ℝ → ℝ := fun r => Real.sqrt (kF ^ 2 - r ^ 2)
  have hR : volume (h '' (s ∩ Set.Ioo 0 |kF|)) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_
      (measure_mono_null Set.inter_subset_left h0)
    intro r hr
    have : kF ^ 2 - r ^ 2 ≠ 0 := by
      have h1 := hr.2.1
      have h2 := hr.2.2
      have : r ^ 2 < kF ^ 2 := by rw [← sq_abs kF]; nlinarith
      linarith
    have hd : DifferentiableAt ℝ (fun r : ℝ => kF ^ 2 - r ^ 2) r := by fun_prop
    exact (hd.sqrt this).differentiableWithinAt
  rw [← lintegral_indicator_one hT, ← lintegral_comp_polarCoord_symm]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  rw [EventuallyEq, ae_restrict_iff' polarCoord.open_target.measurableSet]
  have h2 : ∀ᵐ p : ℝ × ℝ, p.1 ∉ h '' (s ∩ Set.Ioo 0 |kF|) :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae
      (measure_eq_zero_iff_ae_notMem.1 hR)
  filter_upwards [h2] with p hp hpt
  have hr : 0 < p.1 := by
    rw [polarCoord_target] at hpt; exact hpt.1
  have : polarCoord.symm p ∉ T := by
    intro hmem
    apply hp
    have hsum : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
      simp only [polarCoord_symm_apply]
      nlinarith [Real.sin_sq_add_cos_sq p.2]
    have h3 : p.1 ^ 2 < kF ^ 2 := by rw [← hsum]; exact hmem.2
    have h4 : h p.1 ∈ s := by
      have := hmem.1
      simp only [Set.mem_preimage, kz, hsum] at this
      exact this
    have h5 : 0 < kF ^ 2 - p.1 ^ 2 := by linarith
    refine ⟨h p.1, ⟨h4, Real.sqrt_pos.2 h5, ?_⟩, ?_⟩
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt h5.le (by nlinarith)
    · show Real.sqrt (kF ^ 2 - Real.sqrt (kF ^ 2 - p.1 ^ 2) ^ 2) = p.1
      rw [Real.sq_sqrt h5.le, sub_sub_cancel, Real.sqrt_sq hr.le]
  show ENNReal.ofReal p.1 • T.indicator (1 : ℝ × ℝ → ENNReal) (polarCoord.symm p) = 0
  rw [Set.indicator_of_notMem this, smul_zero]

/-- **Riemann-Lebesgue on the Fermi disc.** -/
theorem riemann_lebesgue_disc (kF : ℝ) (E : Set (ℝ × ℝ)) :
    Tendsto (fun c : ℝ => ∫ k in E, Complex.exp (Complex.I * (c * kz kF k : ℝ)) ∂(disc kF))
      (cocompact ℝ) (𝓝 0) := by
  set ρ := ((disc kF).restrict E).map (kz kF) with hρdef
  have hρ : ρ ≪ volume :=
    (Measure.AbsolutelyContinuous.map Measure.restrict_le_self.absolutelyContinuous
      (continuous_kz kF).measurable).trans (map_kz_ac kF)
  have h1 : ∀ c : ℝ, ∫ k in E, Complex.exp (Complex.I * (c * kz kF k : ℝ)) ∂(disc kF) =
      ∫ v : ℝ, Real.fourierChar (-(v * (-(1 / (2 * Real.pi)) * c))) • ((ρ.rnDeriv volume v).toReal : ℂ) := by
    intro c
    have hc : Continuous fun v : ℝ => Complex.exp (Complex.I * (c * v : ℝ)) := by fun_prop
    have e1 : ∫ k in E, Complex.exp (Complex.I * (c * kz kF k : ℝ)) ∂(disc kF) =
        ∫ v, Complex.exp (Complex.I * (c * v : ℝ)) ∂ρ := by
      rw [hρdef, integral_map (continuous_kz kF).aemeasurable hc.aestronglyMeasurable]
    rw [e1, ← integral_rnDeriv_smul hρ]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, Complex.real_smul]
    rw [mul_comm]
    congr 2
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp
  simp only [h1]
  have h2 : Tendsto (fun c : ℝ => -(1 / (2 * Real.pi)) * c) (cocompact ℝ) (cocompact ℝ) :=
    (Homeomorph.mulLeft₀ (-(1 / (2 * Real.pi))) (by
      have := Real.pi_pos; simp [Real.pi_ne_zero])).isClosedEmbedding.tendsto_cocompact
  exact (Real.tendsto_integral_exp_smul_cocompact
    (fun v => ((ρ.rnDeriv volume v).toReal : ℂ))).comp h2

/-! ### Phases of thick spacers on the torus -/

section torus
variable {n : ℕ}

/-- Uniform distribution on the torus of `n` phases. -/
abbrev tor (n : ℕ) : Measure (Fin n → UnitAddCircle) := Measure.pi fun _ => phase

/-- The phases `D d_j kz / 2π` of the spacers of the thickness `D d_j`. -/
def pt (d : Fin n → ℝ) (kF D : ℝ) (k : ℝ × ℝ) : Fin n → UnitAddCircle :=
  fun j => ((D * d j * kz kF k / (2 * Real.pi) : ℝ) : UnitAddCircle)

theorem factor_pt (d : Fin n → ℝ) (kF D : ℝ) (k : ℝ × ℝ) (j : Fin n) :
    factor (pt d kF D k j) = Complex.exp (Complex.I * (kz kF k * (D * d j) : ℝ)) := by
  unfold pt
  rw [factor_coe]
  congr 1
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast; field_simp

theorem measurable_pt (d : Fin n → ℝ) (kF D : ℝ) : Measurable (pt d kF D) := by
  refine measurable_pi_iff.2 fun j => ?_
  exact (AddCircle.continuous_mk'  _).measurable.comp
    (((continuous_kz kF).measurable.const_mul _).div_const _)

theorem mFourier_pt (m : Fin n → ℤ) (d : Fin n → ℝ) (kF D : ℝ) (k : ℝ × ℝ) :
    mFourier m (pt d kF D k) = Complex.exp (Complex.I * ((D * ∑ j, (m j : ℝ) * d j) * kz kF k : ℝ)) := by
  simp only [mFourier, ContinuousMap.coe_mk, pt, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

theorem integral_mFourier {m : Fin n → ℤ} (hm : m ≠ 0) : ∫ x, mFourier m x ∂(tor n) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hm
  have h1 : ∫ x : UnitAddCircle, (fourier (m i) x : ℂ) ∂phase = 0 :=
    integral_eq_zero_of_add_right_eq_neg (μ := phase) (fourier_add_half_inv_index hi one_pos)
  have h2 : ∫ x, mFourier m x ∂(tor n) = ∏ j, ∫ x : UnitAddCircle, (fourier (m j) x : ℂ) ∂phase :=
    integral_fintype_prod_eq_prod (fun j (x : UnitAddCircle) => (fourier (m j) x : ℂ))
  rw [h2]
  exact Finset.prod_eq_zero (Finset.mem_univ i) h1

/-- Limits are stable under uniform approximation. -/
theorem isClosed_tendsto {V : Type*} [SeminormedAddCommGroup V] {L : ℝ → V → ℂ} {L' : V → ℂ} {M : ℝ}
    (h1 : ∀ D v w, ‖L D v - L D w‖ ≤ M * ‖v - w‖) (h2 : ∀ v w, ‖L' v - L' w‖ ≤ M * ‖v - w‖) :
    IsClosed {v | Tendsto (fun D => L D v) atTop (𝓝 (L' v))} := by
  refine isClosed_of_closure_subset fun v hv => ?_
  rw [Set.mem_ofPred_eq, Metric.tendsto_nhds]
  intro ε hε
  have hM : 0 < |M| + 1 := by positivity
  obtain ⟨w, hw, hvw⟩ := Metric.mem_closure_iff.1 hv (ε / (3 * (|M| + 1))) (by positivity)
  have hb : M * ‖v - w‖ < ε / 3 := by
    rw [dist_eq_norm] at hvw
    calc M * ‖v - w‖ ≤ (|M| + 1) * ‖v - w‖ :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self M]) (norm_nonneg _)
      _ < (|M| + 1) * (ε / (3 * (|M| + 1))) := mul_lt_mul_of_pos_left hvw hM
      _ = ε / 3 := by field_simp
  filter_upwards [Metric.tendsto_nhds.1 hw (ε / 3) (by positivity)] with D hD
  rw [dist_eq_norm] at hD ⊢
  have e : L D v - L' v = (L D v - L D w) + (L D w - L' w) - (L' v - L' w) := by ring
  have t1 := norm_sub_le ((L D v - L D w) + (L D w - L' w)) (L' v - L' w)
  have t2 := norm_add_le (L D v - L D w) (L D w - L' w)
  rw [e]
  linarith [h1 D v w, h2 v w]

abbrev CT (n : ℕ) := C(Fin n → UnitAddCircle, ℂ)

theorem integrable_eval {μ : Measure (ℝ × ℝ)} {H : ℝ × ℝ → CT n} (hH : Integrable H μ)
    {p : ℝ × ℝ → Fin n → UnitAddCircle} (hp : Measurable p) : Integrable (fun k => H k (p k)) μ := by
  refine Integrable.mono hH ?_ (Eventually.of_forall fun k => (H k).norm_coe_le_norm _)
  exact (continuous_eval (F := CT n)).comp_aestronglyMeasurable
    (hH.1.prodMk hp.aestronglyMeasurable)

theorem integrable_CT (c : CT n) : Integrable (fun x => c x) (tor n) :=
  c.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem norm_mean_sub_le (c c' : CT n) :
    ‖∫ x, c x ∂(tor n) - ∫ x, c' x ∂(tor n)‖ ≤ ‖c - c'‖ := by
  rw [← integral_sub (integrable_CT c) (integrable_CT c')]
  have := norm_integral_le_of_norm_le_const (μ := tor n) (f := fun x => c x - c' x) (C := ‖c - c'‖)
    (Eventually.of_forall fun x => (c - c').norm_coe_le_norm x)
  simpa using this

theorem continuous_mean_CT : Continuous fun c : CT n => ∫ x, c x ∂(tor n) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun c c' => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]; exact norm_mean_sub_le c c').continuous

theorem norm_mean_le (c : CT n) : ‖∫ x, c x ∂(tor n)‖ ≤ ‖c‖ := by
  have := norm_mean_sub_le c 0; simpa using this

theorem integrable_mean {μ : Measure (ℝ × ℝ)} {H : ℝ × ℝ → CT n} (hH : Integrable H μ) :
    Integrable (fun k => ∫ x, H k x ∂(tor n)) μ :=
  Integrable.mono hH (continuous_mean_CT.comp_aestronglyMeasurable hH.1)
    (Eventually.of_forall fun k => norm_mean_le _)

variable {d : Fin n → ℝ}

/-- The limit for one continuous function of the phases and one set of wave vectors. -/
theorem limit_const (kF : ℝ) (hd : ∀ m : Fin n → ℤ, m ≠ 0 → ∑ j, (m j : ℝ) * d j ≠ 0)
    (s : Set (ℝ × ℝ)) (c : CT n) :
    Tendsto (fun D : ℝ => ∫ k in s, c (pt d kF D k) ∂(disc kF)) atTop
      (𝓝 (∫ _ in s, (∫ x, c x ∂(tor n)) ∂(disc kF))) := by
  have hi : ∀ (c : CT n) (D : ℝ), Integrable (fun k => c (pt d kF D k)) ((disc kF).restrict s) :=
    fun c D => integrable_eval (integrable_const c) (measurable_pt d kF D)
  set W : Set (CT n) := {c | Tendsto (fun D : ℝ => ∫ k in s, c (pt d kF D k) ∂(disc kF)) atTop
      (𝓝 (∫ _ in s, (∫ x, c x ∂(tor n)) ∂(disc kF)))} with hW
  have hclosed : IsClosed W := by
    refine isClosed_tendsto (M := ((disc kF).restrict s).real Set.univ) ?_ ?_
    · intro D c c'
      rw [← integral_sub (hi c D) (hi c' D), mul_comm]
      exact norm_integral_le_of_norm_le_const
        (Eventually.of_forall fun k => (c - c').norm_coe_le_norm _)
    · intro c c'
      rw [← integral_sub (integrable_const _) (integrable_const _), mul_comm]
      exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun k => norm_mean_sub_le c c')
  have hspan : (Submodule.span ℂ (Set.range (mFourier (d := Fin n))) : Set (CT n)) ⊆ W := by
    intro c hc
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨m, rfl⟩ := hc
      by_cases hm : m = 0
      · subst hm
        simp only [hW, Set.mem_ofPred_eq, mFourier_zero, ContinuousMap.one_apply]
        have : ∫ _ : Fin n → UnitAddCircle, (1 : ℂ) ∂(tor n) = 1 := by simp
        rw [this]; exact tendsto_const_nhds
      · simp only [hW, Set.mem_ofPred_eq, mFourier_pt, integral_mFourier hm, integral_zero]
        have hσ := hd m hm
        have h2 : Tendsto (fun D : ℝ => D * ∑ j, (m j : ℝ) * d j) atTop (cocompact ℝ) :=
          ((Homeomorph.mulRight₀ _ hσ).isClosedEmbedding.tendsto_cocompact).mono_left atTop_le_cocompact
        exact (riemann_lebesgue_disc kF s).comp h2
    | zero => simp [hW]
    | add c c' _ _ h h' =>
      simp only [hW, Set.mem_ofPred_eq, ContinuousMap.add_apply] at h h' ⊢
      have e1 : ∀ D, ∫ k in s, (c (pt d kF D k) + c' (pt d kF D k)) ∂(disc kF) =
          ∫ k in s, c (pt d kF D k) ∂(disc kF) + ∫ k in s, c' (pt d kF D k) ∂(disc kF) :=
        fun D => integral_add (hi c D) (hi c' D)
      simp only [e1]
      rw [integral_add (integrable_CT c) (integrable_CT c'), integral_add (integrable_const _) (integrable_const _)]
      exact h.add h'
    | smul a c _ h =>
      simp only [hW, Set.mem_ofPred_eq, ContinuousMap.smul_apply, integral_smul] at h ⊢
      exact h.const_smul a
  have hcl : closure (Submodule.span ℂ (Set.range (mFourier (d := Fin n))) : Set (CT n)) ⊆ W :=
    closure_minimal hspan hclosed
  apply hcl
  have h3 := span_mFourier_closure_eq_top (d := Fin n)
  have h4 : c ∈ (Submodule.span ℂ (Set.range (mFourier (d := Fin n)))).topologicalClosure := by
    rw [h3]; trivial
  exact h4

/-- **Joint limit.**  For thick spacers with rationally independent thicknesses the phases may be
replaced by independent, uniformly distributed ones, for each function `H` of the wave vector with
values in the continuous functions of the phases. -/
theorem joint_limit (kF : ℝ) (hd : ∀ m : Fin n → ℤ, m ≠ 0 → ∑ j, (m j : ℝ) * d j ≠ 0)
    {H : ℝ × ℝ → CT n} (hH : Integrable H (disc kF)) :
    Tendsto (fun D : ℝ => ∫ k, H k (pt d kF D k) ∂(disc kF)) atTop
      (𝓝 (∫ k, (∫ x, H k x ∂(tor n)) ∂(disc kF))) := by
  refine Integrable.induction (P := fun H : ℝ × ℝ → CT n =>
    Tendsto (fun D : ℝ => ∫ k, H k (pt d kF D k) ∂(disc kF)) atTop
      (𝓝 (∫ k, (∫ x, H k x ∂(tor n)) ∂(disc kF)))) ?_ ?_ ?_ ?_ hH
  · intro c s hs _
    have e1 : ∀ D, ∫ k, (s.indicator (fun _ => c) k : CT n) (pt d kF D k) ∂(disc kF) =
        ∫ k in s, c (pt d kF D k) ∂(disc kF) := by
      intro D
      rw [← integral_indicator hs]
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      by_cases h : k ∈ s <;> simp [h]
    have e2 : ∫ k, (∫ x, (s.indicator (fun _ => c) k : CT n) x ∂(tor n)) ∂(disc kF) =
        ∫ _ in s, (∫ x, c x ∂(tor n)) ∂(disc kF) := by
      rw [← integral_indicator hs]
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      by_cases h : k ∈ s <;> simp [h]
    simp only [e1, e2]
    exact limit_const kF hd s c
  · intro f g _ hf hg h h'
    simp only [Pi.add_apply, ContinuousMap.add_apply]
    have e1 : ∀ D, ∫ k, (f k (pt d kF D k) + g k (pt d kF D k)) ∂(disc kF) =
        ∫ k, f k (pt d kF D k) ∂(disc kF) + ∫ k, g k (pt d kF D k) ∂(disc kF) := fun D =>
      integral_add (integrable_eval hf (measurable_pt d kF D)) (integrable_eval hg (measurable_pt d kF D))
    have e2 : ∀ k, ∫ x, (f k x + g k x) ∂(tor n) = ∫ x, f k x ∂(tor n) + ∫ x, g k x ∂(tor n) :=
      fun k => integral_add (integrable_CT _) (integrable_CT _)
    simp only [e1, e2]
    rw [integral_add (integrable_mean hf) (integrable_mean hg)]
    exact h.add h'
  · have key : ∀ f g : (ℝ × ℝ) →₁[disc kF] (CT n), ∫ k, ‖f k - g k‖ ∂(disc kF) = ‖f - g‖ := by
      intro f g
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub f g] with k hk
      rw [hk]; rfl
    refine isClosed_tendsto (M := 1) (L := fun D (f : (ℝ × ℝ) →₁[disc kF] (CT n)) =>
      ∫ k, f k (pt d kF D k) ∂(disc kF)) (L' := fun f => ∫ k, (∫ x, f k x ∂(tor n)) ∂(disc kF)) ?_ ?_
    · intro D f g
      have hf := L1.integrable_coeFn f
      have hg := L1.integrable_coeFn g
      rw [← integral_sub (integrable_eval hf (measurable_pt d kF D))
        (integrable_eval hg (measurable_pt d kF D)), one_mul, ← key]
      refine norm_integral_le_of_norm_le (hf.sub hg).norm (Eventually.of_forall fun k => ?_)
      exact (f k - g k).norm_coe_le_norm _
    · intro f g
      have hf := L1.integrable_coeFn f
      have hg := L1.integrable_coeFn g
      rw [← integral_sub (integrable_mean hf) (integrable_mean hg), one_mul, ← key]
      exact norm_integral_le_of_norm_le (hf.sub hg).norm
        (Eventually.of_forall fun k => norm_mean_sub_le _ _)
  · intro f g hfg _ h
    have e1 : ∀ D, ∫ k, g k (pt d kF D k) ∂(disc kF) = ∫ k, f k (pt d kF D k) ∂(disc kF) := fun D =>
      integral_congr_ae (by filter_upwards [hfg] with k hk; rw [hk])
    have e2 : ∫ k, (∫ x, g k x ∂(tor n)) ∂(disc kF) = ∫ k, (∫ x, f k x ∂(tor n)) ∂(disc kF) :=
      integral_congr_ae (by filter_upwards [hfg] with k hk; rw [hk])
    simp only [e1, e2]; exact h

end torus

end GMR
