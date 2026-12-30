import GMR.EqualSpacers
import GMR.RandomSpacers
import GMR.Fermi

/-!
# Theorem 3: three dimensions, thick spacers, no average
-/

open MeasureTheory Filter Topology ComplexConjugate

noncomputable section

namespace GMR

/-- The scattering amplitudes depend measurably on the wave vector in the plane. -/
structure MeasurableLayer (A : ℝ × ℝ → Scatterer) : Prop where
  r : Measurable fun k => (A k).r
  t : Measurable fun k => (A k).t
  r' : Measurable fun k => (A k).r'
  t' : Measurable fun k => (A k).t'

theorem measurable_stack {S : ℝ × ℝ → ℕ → Scatterer} (h : ∀ j, MeasurableLayer fun k => S k j)
    (u : ℕ → ℂ) (n : ℕ) : MeasurableLayer fun k => stack (S k) u n := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    have hs := h (n + 1)
    have i1 := ih.r
    have i2 := ih.t
    have i3 := ih.r'
    have i4 := ih.t'
    have s1 := hs.r
    have s2 := hs.t
    have s3 := hs.r'
    have s4 := hs.t'
    constructor <;> simp only [stack, comp] <;> fun_prop

/-! ### Stacks with completely reflecting layers -/

theorem stack_congr_layers {S S' : ℕ → Scatterer} {u : ℕ → ℂ} {n : ℕ} (h : ∀ j ≤ n, S j = S' j) :
    stack S u n = stack S' u n := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    simp only [stack]; rw [ih fun j hj => h j (by omega), h (n + 1) le_rfl]

theorem stack_t_zero {S : ℕ → Scatterer} {u : ℕ → ℂ} {n : ℕ} (h : ∃ j ≤ n, (S j).t = 0) :
    (stack S u n).t = 0 := by
  induction n with
  | zero =>
    obtain ⟨j, hj, h0⟩ := h
    obtain rfl : j = 0 := by omega
    exact h0
  | succ n ih =>
    obtain ⟨j, hj, h0⟩ := h
    simp only [stack, comp]
    by_cases e : j = n + 1
    · rw [← e, h0]; simp
    · rw [ih ⟨j, by omega, h0⟩]; simp

section general
variable {S : ℕ → Scatterer}

theorem stackT_good (hU : ∀ j, (S j).Unitary) (N : ℕ) :
    (∀ u : ℕ → ℂ, stackT S u N = 0) ∨ ∃ S' : ℕ → Scatterer, (∀ j, (S' j).Unitary) ∧
      (∀ j, (S' j).t ≠ 0) ∧ ∀ u, stackT S u N = stackT S' u N := by
  by_cases h : ∃ j ≤ N - 1, (S j).t = 0
  · left; intro u
    unfold stackT Scatterer.transmission; rw [stack_t_zero h]; simp
  · right
    push Not at h
    refine ⟨fun j => S (min j (N - 1)), fun j => hU _, fun j => h _ (min_le_right _ _), fun u => ?_⟩
    unfold stackT
    rw [stack_congr_layers (S' := fun j => S (min j (N - 1))) fun j hj => by rw [min_eq_left hj]]

theorem continuous_stackT (hU : ∀ j, (S j).Unitary) (N : ℕ) {X : Type*} [TopologicalSpace X]
    {u : X → ℕ → ℂ} (hc : ∀ j, Continuous fun x => u x j) (hu : ∀ x j, ‖u x j‖ = 1) :
    Continuous fun x => stackT S (u x) N := by
  rcases stackT_good hU N with h | ⟨S', hU', ht', h⟩
  · simp only [h]; exact continuous_const
  · simp only [h]
    exact ((continuous_stack hU' ht' hc hu _).1.norm).pow 2

theorem stackT_nonneg (S : ℕ → Scatterer) (u : ℕ → ℂ) (N : ℕ) : 0 ≤ stackT S u N := by
  unfold stackT Scatterer.transmission; positivity

theorem stackT_le_one (hU : ∀ j, (S j).Unitary) (N : ℕ) {u : ℕ → ℂ} (hu : ∀ j, ‖u j‖ = 1) :
    stackT S u N ≤ 1 := by
  rcases stackT_good hU N with h | ⟨S', hU', ht', h⟩
  · rw [h]; exact zero_le_one
  · rw [h]; exact (stack_good hU' ht' hu _).le_one

variable {n : ℕ}

theorem continuous_stackT_torus (hU : ∀ j, (S j).Unitary) (σ : ℕ → Fin n) (N : ℕ) :
    Continuous fun x : Fin n → UnitAddCircle => stackT S (fun j => factor (x (σ j))) N := by
  have hc : ∀ j, Continuous fun x : Fin n → UnitAddCircle => factor (x (σ j)) := fun j =>
    continuous_factor.comp (continuous_apply (σ j))
  exact continuous_stackT hU N (u := fun (x : Fin n → UnitAddCircle) j => factor (x (σ j))) hc
    fun x j => norm_factor _

/-- Transmission of the stack as a continuous function on the torus; the spacer `j` has the phase
number `σ j`. -/
def TC (hU : ∀ j, (S j).Unitary) (σ : ℕ → Fin n) (N : ℕ) : CT n where
  toFun x := ((stackT S (fun j => factor (x (σ j))) N : ℝ) : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp (continuous_stackT_torus hU σ N)

theorem norm_TC_le (hU : ∀ j, (S j).Unitary) (σ : ℕ → Fin n) (N : ℕ) : ‖TC hU σ N‖ ≤ 1 := by
  rw [ContinuousMap.norm_le _ zero_le_one]
  intro x
  show ‖((stackT S (fun j => factor (x (σ j))) N : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg (stackT_nonneg _ _ _)]
  exact stackT_le_one hU N fun j => norm_factor _

end general

section limit
variable {n : ℕ} {S : ℝ × ℝ → ℕ → Scatterer}

theorem integrable_TC (kF : ℝ) (hU : ∀ k j, (S k j).Unitary) (hS : ∀ j, MeasurableLayer fun k => S k j)
    (σ : ℕ → Fin n) (N : ℕ) : Integrable (fun k => TC (hU k) σ N) (disc kF) := by
  have hm : Measurable fun k => TC (hU k) σ N := by
    rw [ContinuousMap.measurable_iff_eval]
    intro x
    show Measurable fun k => ((stackT (S k) (fun j => factor (x (σ j))) N : ℝ) : ℂ)
    exact Complex.measurable_ofReal.comp ((measurable_stack hS _ (N - 1)).t.norm.pow_const 2)
  exact Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun k => norm_TC_le _ _ _)

/-- Mean over the phases. -/
def torMean (S : ℕ → Scatterer) (σ : ℕ → Fin n) (N : ℕ) : ℝ :=
  ∫ x, stackT S (fun j => factor (x (σ j))) N ∂(tor n)

theorem integral_TC {S : ℕ → Scatterer} (hU : ∀ j, (S j).Unitary) (σ : ℕ → Fin n) (N : ℕ) :
    ∫ x, TC hU σ N x ∂(tor n) = ((torMean S σ N : ℝ) : ℂ) := by
  exact integral_complex_ofReal (μ := tor n) (f := fun x => stackT S (fun j => factor (x (σ j))) N)

theorem integrable_torMean (kF : ℝ) (hU : ∀ k j, (S k j).Unitary)
    (hS : ∀ j, MeasurableLayer fun k => S k j) (σ : ℕ → Fin n) (N : ℕ) :
    Integrable (fun k => torMean (S k) σ N) (disc kF) := by
  have h := (integrable_mean (integrable_TC kF hU hS σ N)).re
  refine h.congr (Eventually.of_forall fun k => ?_)
  simp only [integral_TC]; simp

/-- The sum over the transverse wave vectors tends to the sum of the means. -/
theorem limit_stack (kF : ℝ) (hU : ∀ k j, (S k j).Unitary)
    (hS : ∀ j, MeasurableLayer fun k => S k j) (σ : ℕ → Fin n) (N : ℕ) {d : Fin n → ℝ}
    (hd : ∀ m : Fin n → ℤ, m ≠ 0 → ∑ j, (m j : ℝ) * d j ≠ 0) :
    Tendsto (fun D : ℝ => ∫ k in fermiDisc kF, stackT (S k)
        (fun j => Complex.exp (Complex.I * (kz kF k * (D * d (σ j)) : ℝ))) N) atTop
      (𝓝 (∫ k in fermiDisc kF, torMean (S k) σ N)) := by
  have h := joint_limit kF hd (integrable_TC kF hU hS σ N)
  have h1 := (Complex.continuous_re.tendsto _).comp h
  have e1 : ∀ D : ℝ, ∫ k, TC (hU k) σ N (pt d kF D k) ∂(disc kF) =
      ((∫ k in fermiDisc kF, stackT (S k)
        (fun j => Complex.exp (Complex.I * (kz kF k * (D * d (σ j)) : ℝ))) N : ℝ) : ℂ) := by
    intro D
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun k => ?_))
      (integral_complex_ofReal (μ := disc kF) (f := fun k => stackT (S k)
        (fun j => Complex.exp (Complex.I * (kz kF k * (D * d (σ j)) : ℝ))) N))
    show ((stackT (S k) (fun j => factor (pt d kF D k (σ j))) N : ℝ) : ℂ) = _
    simp only [factor_pt]
  have e2 : ∫ k, (∫ x, TC (hU k) σ N x ∂(tor n)) ∂(disc kF) =
      ((∫ k in fermiDisc kF, torMean (S k) σ N : ℝ) : ℂ) := by
    simp only [integral_TC]
    exact integral_complex_ofReal (μ := disc kF) (f := fun k => torMean (S k) σ N)
  simp only [Function.comp_def, e1, e2, Complex.ofReal_re] at h1
  exact h1

end limit

/-! ### Pointwise comparison, completely reflecting layers included -/

section pointwise
variable {A B : Scatterer}

theorem seen_zero_one (A B : Scatterer) (s : Bool) :
    (seen A B alternating s 0 = A ∧ seen A B alternating s 1 = B) ∨
      (seen A B alternating s 0 = B ∧ seen A B alternating s 1 = A) := by
  cases s <;> simp [seen, alternating]

theorem stackT_alternating_zero (h : A.t = 0 ∨ B.t = 0) (s : Bool) (u : ℕ → ℂ) {N : ℕ} (hN : 2 ≤ N) :
    stackT (seen A B alternating s) u N = 0 := by
  unfold stackT Scatterer.transmission
  rw [stack_t_zero]; · simp
  rcases seen_zero_one A B s with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h with h | h
  · exact ⟨0, by omega, by rw [h0, h]⟩
  · exact ⟨1, by omega, by rw [h1, h]⟩
  · exact ⟨1, by omega, by rw [h1, h]⟩
  · exact ⟨0, by omega, by rw [h0, h]⟩

theorem transmission_ne_iff (hA : A.Unitary) (hB : B.Unitary) :
    A.transmission ≠ B.transmission ↔ ‖A.r‖ ≠ ‖B.r‖ := by
  rw [hA.transmission_eq, hB.transmission_eq, not_iff_not]
  constructor
  · intro h
    have : ‖A.r‖ ^ 2 = ‖B.r‖ ^ 2 := by linarith
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  · intro h; rw [h]

theorem meanTEqual_nonneg (S : ℕ → Scatterer) (N : ℕ) : 0 ≤ meanTEqual S N :=
  integral_nonneg fun _ => stackT_nonneg _ _ _

theorem meanTIndep_nonneg (S : ℕ → Scatterer) (N : ℕ) : 0 ≤ meanTIndep S N :=
  integral_nonneg fun _ => stackT_nonneg _ _ _

theorem equal_pointwise (hA : A.Unitary) (hB : B.Unitary) (mA : A.Mirror) (mB : B.Mirror) {N : ℕ}
    (hN : 2 ≤ N) : conductanceEqual A B alternating N ≤ conductanceEqual A B parallel N ∧
      (A.transmission ≠ B.transmission →
        conductanceEqual A B alternating N < conductanceEqual A B parallel N) := by
  by_cases h0 : A.t = 0 ∨ B.t = 0
  · have e : conductanceEqual A B alternating N = 0 := by
      unfold conductanceEqual meanTEqual
      simp only [stackT_alternating_zero h0 _ _ hN]; simp
    have e2 : conductanceEqual A B parallel N = meanTEqual (alt A A) N + meanTEqual (alt B B) N := by
      rw [conductanceEqual, Fintype.sum_bool, seen_parallel_true, seen_parallel_false]
    have pos : ∀ {C : Scatterer}, C.Unitary → C.Mirror → C.t ≠ 0 → 0 < meanTEqual (alt C C) N := by
      intro C hC mC tC
      rw [meanTEqual_like hC mC tC (by omega)]
      have h1 := hC.norm_r_lt tC
      have h2 := Real.tanh_lt_one (N * Real.artanh ‖C.r‖)
      nlinarith [norm_nonneg C.r]
    rw [e, e2]
    refine ⟨add_nonneg (meanTEqual_nonneg _ _) (meanTEqual_nonneg _ _), fun hne => ?_⟩
    by_cases tA : A.t = 0
    · have tB : B.t ≠ 0 := by
        intro tB; apply hne; unfold Scatterer.transmission; rw [tA, tB]
      linarith [pos hB mB tB, meanTEqual_nonneg (alt A A) N]
    · linarith [pos hA mA tA, meanTEqual_nonneg (alt B B) N]
  · push Not at h0
    obtain ⟨tA, tB⟩ := h0
    have hs : A.transmission ≠ B.transmission →
        conductanceEqual A B alternating N < conductanceEqual A B parallel N := fun hne =>
      gap_pos hA hB mA mB tA tB ((transmission_ne_iff hA hB).1 hne) hN
    refine ⟨?_, hs⟩
    by_cases hne : A.transmission = B.transmission
    · have hr : ‖A.r‖ = ‖B.r‖ := by
        by_contra hr; exact (transmission_ne_iff hA hB).2 hr hne
      have hg := gap_formula hA hB mA mB tA tB (N := N) (by omega)
      simp only [hr, sub_self, mul_zero, zero_mul, add_zero, Real.cosh_zero] at hg
      have : cc N 0 = 1 := by unfold cc; split_ifs <;> simp
      rw [this, sub_self, mul_zero] at hg
      linarith
    · exact (hs hne).le

theorem wordT_same (μ : LawT) (p q : ℕ) : wordT μ μ p q = wordT μ μ (p + q) 0 := by
  unfold wordT two; rw [← Function.iterate_add_apply]; rfl

theorem indep_pointwise (hA : A.Unitary) (hB : B.Unitary) {N : ℕ} (hN : 2 ≤ N) (hev : Even N ∨ N = 3) :
    conductanceIndep A B alternating N ≤ conductanceIndep A B parallel N ∧
      (A.transmission ≠ B.transmission →
        conductanceIndep A B alternating N < conductanceIndep A B parallel N) := by
  by_cases h0 : A.t = 0 ∨ B.t = 0
  · have e : conductanceIndep A B alternating N = 0 := by
      unfold conductanceIndep meanTIndep
      simp only [stackT_alternating_zero h0 _ _ hN]; simp
    have e2 : conductanceIndep A B parallel N = meanTIndep (fun _ => A) N + meanTIndep (fun _ => B) N := by
      have s1 : seen A B parallel true = fun _ => A := by funext j; simp [seen, parallel]
      have s2 : seen A B parallel false = fun _ => B := by funext j; simp [seen, parallel]
      rw [conductanceIndep, Fintype.sum_bool, s1, s2]
    have pos : ∀ {C : Scatterer}, C.Unitary → C.t ≠ 0 → 0 < meanTIndep (fun _ => C) N := by
      intro C hC tC
      rw [meanTIndep_like hC hC tC tC (by omega)]
      exact wordT_pos _ _ _ _
    rw [e, e2]
    refine ⟨add_nonneg (meanTIndep_nonneg _ _) (meanTIndep_nonneg _ _), fun hne => ?_⟩
    by_cases tA : A.t = 0
    · have tB : B.t ≠ 0 := by
        intro tB; apply hne; unfold Scatterer.transmission; rw [tA, tB]
      linarith [pos hB tB, meanTIndep_nonneg (fun _ => A) N]
    · linarith [pos hA tA, meanTIndep_nonneg (fun _ => B) N]
  · push Not at h0
    obtain ⟨tA, tB⟩ := h0
    have hs : A.transmission ≠ B.transmission →
        conductanceIndep A B alternating N < conductanceIndep A B parallel N := fun hne =>
      alternating_strict hA hB tA tB hne hN hev
    refine ⟨?_, hs⟩
    by_cases hne : A.transmission = B.transmission
    · have hr : res A = res B := by unfold res; rw [hne]
      have hf : fixedT (res B) (hB.good tB).res_nonneg = fixedT (res A) (hA.good tA).res_nonneg := by
        apply Subtype.ext; simp only [fixedT, hr]
      rw [conductanceIndep_eq hA hB tA tB _ (by omega), conductanceIndep_eq hA hB tA tB _ (by omega),
        hf]
      have hfl := flipped_le alternating N
      have hfp := flipped_le parallel N
      rw [wordT_same _ (N - flipped alternating N), wordT_same _ (flipped alternating N),
        wordT_same _ (N - flipped parallel N), wordT_same _ (flipped parallel N)]
      rw [Nat.sub_add_cancel hfl, Nat.sub_add_cancel hfp, Nat.add_sub_cancel' hfl,
        Nat.add_sub_cancel' hfp]
    · exact (hs hne).le

end pointwise

/-! ### The two cases of Theorem 3 -/

/-- A layer without any scattering. -/
def nothing : Scatterer := ⟨0, 1, 0, 1⟩

theorem nothing_unitary : nothing.Unitary := by
  unfold Scatterer.Unitary nothing
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

theorem nothing_mirror : nothing.Mirror := ⟨rfl, rfl⟩

open Classical in
/-- Only the amplitudes inside the Fermi disc matter. -/
def inside (kF : ℝ) (A : ℝ × ℝ → Scatterer) (k : ℝ × ℝ) : Scatterer :=
  if k ∈ fermiDisc kF then A k else nothing

theorem inside_eq {kF : ℝ} {A : ℝ × ℝ → Scatterer} {k : ℝ × ℝ} (h : k ∈ fermiDisc kF) :
    inside kF A k = A k := by unfold inside; rw [if_pos h]

theorem inside_prop {kF : ℝ} {A : ℝ × ℝ → Scatterer} (P : Scatterer → Prop) (h0 : P nothing)
    (h : ∀ k ∈ fermiDisc kF, P (A k)) (k : ℝ × ℝ) : P (inside kF A k) := by
  unfold inside; split_ifs with hk
  · exact h k hk
  · exact h0

theorem measurable_inside {kF : ℝ} {A : ℝ × ℝ → Scatterer} (h : MeasurableLayer A) :
    MeasurableLayer (inside kF A) := by
  have hs := measurableSet_fermiDisc kF
  have key : ∀ f : Scatterer → ℂ, Measurable (fun k => f (A k)) → Measurable fun k => f (inside kF A k) := by
    intro f hf
    classical
    have : (fun k => f (inside kF A k)) = fun k => if k ∈ fermiDisc kF then f (A k) else f nothing := by
      funext k; unfold inside; split_ifs <;> rfl
    rw [this]; exact Measurable.ite hs hf measurable_const
  exact ⟨key _ h.r, key _ h.t, key _ h.r', key _ h.t'⟩

theorem conductance3D_inside (kF : ℝ) (A B : ℝ × ℝ → Scatterer) (m : ℕ → Bool) (d : ℕ → ℝ) (N : ℕ) :
    conductance3D kF (inside kF A) (inside kF B) m d N = conductance3D kF A B m d N := by
  unfold conductance3D
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  refine setIntegral_congr_fun (measurableSet_fermiDisc kF) fun k hk => ?_
  simp only [inside_eq hk]

section final
variable {kF : ℝ} {A B : ℝ × ℝ → Scatterer}

theorem measurable_seen (hA : MeasurableLayer A) (hB : MeasurableLayer B) (m : ℕ → Bool) (s : Bool)
    (j : ℕ) : MeasurableLayer fun k => seen (A k) (B k) m s j := by
  unfold seen; split_ifs <;> assumption

theorem unitary_seen (hA : ∀ k, (A k).Unitary) (hB : ∀ k, (B k).Unitary) (m : ℕ → Bool) (s : Bool)
    (k : ℝ × ℝ) (j : ℕ) : (seen (A k) (B k) m s j).Unitary := by
  unfold seen; split_ifs
  · exact hA k
  · exact hB k

theorem torMean_one (S : ℕ → Scatterer) (N : ℕ) :
    torMean S (fun _ => (0 : Fin 1)) N = meanTEqual S N :=
  (measurePreserving_funUnique phase (Fin 1)).integral_comp' (fun x => stackT S (fun _ => factor x) N)

theorem torMean_indep (S : ℕ → Scatterer) {N : ℕ} {σ : ℕ → Fin (N - 1)}
    (hσ : ∀ j < N - 1, (σ j : ℕ) = j) : torMean S σ N = meanTIndep S N := by
  unfold torMean meanTIndep
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [stackT]
  rw [stack_congr fun j hj => ?_]
  unfold factors
  rw [dif_pos hj]
  congr 2; exact Fin.ext (hσ j hj)

/-- From the limits and the pointwise comparison to the strict inequality for thick spacers. -/
theorem conclude {GA GP : ℝ → ℝ} {fA fP : ℝ × ℝ → ℝ} (iA : Integrable fA (disc kF))
    (iP : Integrable fP (disc kF))
    (hA : Tendsto GA atTop (𝓝 ((∫ k in fermiDisc kF, fA k) / (2 * Real.pi) ^ 2)))
    (hP : Tendsto GP atTop (𝓝 ((∫ k in fermiDisc kF, fP k) / (2 * Real.pi) ^ 2)))
    (hle : ∀ k, fA k ≤ fP k) {E : Set (ℝ × ℝ)} (hE : E ⊆ fermiDisc kF) (hE0 : volume E ≠ 0)
    (hlt : ∀ k ∈ E, fA k < fP k) : ∃ D₀, ∀ D > D₀, GA D < GP D := by
  have h1 : 0 < ∫ k in fermiDisc kF, (fP k - fA k) := by
    rw [integral_pos_iff_support_of_nonneg (fun k => sub_nonneg.2 (hle k)) (iP.sub iA)]
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 hE0) ?_
    rw [Measure.restrict_apply₀' (measurableSet_fermiDisc kF).nullMeasurableSet]
    refine measure_mono fun k hk => ⟨?_, hE hk⟩
    exact (sub_pos.2 (hlt k hk)).ne'
  rw [integral_sub iP iA] at h1
  have h2 : (∫ k in fermiDisc kF, fA k) / (2 * Real.pi) ^ 2 <
      (∫ k in fermiDisc kF, fP k) / (2 * Real.pi) ^ 2 :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  obtain ⟨D₀, h3⟩ := eventually_atTop.1 (hA.eventually_lt hP h2)
  exact ⟨D₀, fun D hD => h3 D hD.le⟩

/-- **Theorem 3 (a), convergence:** equal spacers.  As the thickness `D` grows, the conductance per
area of the given stack tends to the sum over the wave vectors of the mean conductance over one
phase; the closed forms of these means are `conductanceEqual_parallel` and
`conductanceEqual_alternating`. -/
theorem tendsto_equal (mA : MeasurableLayer A) (mB : MeasurableLayer B)
    (hA : ∀ k ∈ fermiDisc kF, (A k).Unitary) (hB : ∀ k ∈ fermiDisc kF, (B k).Unitary)
    (m : ℕ → Bool) (N : ℕ) :
    Tendsto (fun D : ℝ => conductance3D kF A B m (fun _ => D) N) atTop
      (𝓝 ((∫ k in fermiDisc kF, conductanceEqual (A k) (B k) m N) / (2 * Real.pi) ^ 2)) := by
  have hA' := inside_prop (kF := kF) (A := A) (·.Unitary) nothing_unitary hA
  have hB' := inside_prop (kF := kF) (A := B) (·.Unitary) nothing_unitary hB
  have hd : ∀ m : Fin 1 → ℤ, m ≠ 0 → ∑ j, (m j : ℝ) * (fun _ : Fin 1 => (1 : ℝ)) j ≠ 0 := by
    intro m hm
    simp only [Finset.univ_unique, Finset.sum_singleton, mul_one]
    intro h0
    apply hm; funext j
    rw [Subsingleton.elim j default]; exact_mod_cast h0
  have hU := fun s => unitary_seen hA' hB' m s
  have hS := fun s => measurable_seen (measurable_inside (kF := kF) mA) (measurable_inside (kF := kF) mB) m s
  have lim := tendsto_finset_sum (Finset.univ : Finset Bool) fun s _ =>
    (limit_stack kF (hU s) (hS s) (fun _ => (0 : Fin 1)) N hd).div_const ((2 * Real.pi) ^ 2)
  have e1 : (∑ s : Bool, (∫ k in fermiDisc kF,
      torMean (seen (inside kF A k) (inside kF B k) m s) (fun _ => (0 : Fin 1)) N) / (2 * Real.pi) ^ 2) =
      (∫ k in fermiDisc kF, conductanceEqual (A k) (B k) m N) / (2 * Real.pi) ^ 2 := by
    rw [← Finset.sum_div, ← integral_finset_sum _ fun s _ => integrable_torMean kF (hU s) (hS s) _ N]
    congr 1
    refine setIntegral_congr_fun (measurableSet_fermiDisc kF) fun k hk => ?_
    simp only [torMean_one, inside_eq hk]; rfl
  rw [e1] at lim
  refine lim.congr fun D => ?_
  rw [← conductance3D_inside]
  simp only [conductance3D, mul_one]

/-- **Theorem 3 (a), giant magnetoresistance in three dimensions, equal spacers.**
Magnetic layers of the same make, translation invariant in the plane and with mirror symmetry, are
separated by equal spacers of thickness `D`, free electron gases with the Fermi wave number `kF`.
`A k` and `B k` are the unitary scattering matrices that an electron with the wave vector `k` in the
plane meets if its spin is along or against the magnetisation of a layer.  If the two transmissions
differ on a set of wave vectors of positive measure, then for every number `N ≥ 2` of layers there
is a thickness beyond which this stack conducts strictly better when all layers are magnetised in
the same direction than when the directions alternate.  No average over samples is taken. -/
theorem giant_magnetoresistance_equal (mA : MeasurableLayer A) (mB : MeasurableLayer B)
    (hA : ∀ k ∈ fermiDisc kF, (A k).Unitary) (hB : ∀ k ∈ fermiDisc kF, (B k).Unitary)
    (sA : ∀ k ∈ fermiDisc kF, (A k).Mirror) (sB : ∀ k ∈ fermiDisc kF, (B k).Mirror)
    (hdiff : volume {k ∈ fermiDisc kF | (A k).transmission ≠ (B k).transmission} ≠ 0)
    {N : ℕ} (hN : 2 ≤ N) :
    ∃ D₀, ∀ D > D₀, conductance3D kF A B alternating (fun _ => D) N <
      conductance3D kF A B parallel (fun _ => D) N := by
  have hA' := inside_prop (kF := kF) (A := A) (·.Unitary) nothing_unitary hA
  have hB' := inside_prop (kF := kF) (A := B) (·.Unitary) nothing_unitary hB
  have sA' := inside_prop (kF := kF) (A := A) (·.Mirror) nothing_mirror sA
  have sB' := inside_prop (kF := kF) (A := B) (·.Mirror) nothing_mirror sB
  have mA' := measurable_inside (kF := kF) mA
  have mB' := measurable_inside (kF := kF) mB
  have hint : ∀ m, Integrable (fun k => conductanceEqual (inside kF A k) (inside kF B k) m N) (disc kF) := by
    intro m
    have := integrable_finset_sum (Finset.univ : Finset Bool) fun s _ =>
      integrable_torMean kF (unitary_seen hA' hB' m s) (measurable_seen mA' mB' m s) (fun _ => (0 : Fin 1)) N
    simpa only [torMean_one, conductanceEqual] using this
  have lim := fun m => tendsto_equal (kF := kF) mA' mB' (fun k _ => hA' k) (fun k _ => hB' k) m N
  simp only [conductance3D_inside] at lim
  refine conclude (hint alternating) (hint parallel) (lim alternating) (lim parallel)
    (fun k => (equal_pointwise (hA' k) (hB' k) (sA' k) (sB' k) hN).1) (fun k hk => hk.1) hdiff ?_
  intro k hk
  refine (equal_pointwise (hA' k) (hB' k) (sA' k) (sB' k) hN).2 ?_
  rw [inside_eq hk.1, inside_eq hk.1]; exact hk.2

/-- **Theorem 3 (b), convergence:** spacers of the thicknesses `D d_j` with rationally independent
`d_j`: the conductance per area tends to the sum of the means over independent phases. -/
theorem tendsto_generic (mA : MeasurableLayer A) (mB : MeasurableLayer B)
    (hA : ∀ k ∈ fermiDisc kF, (A k).Unitary) (hB : ∀ k ∈ fermiDisc kF, (B k).Unitary)
    (m : ℕ → Bool) {N : ℕ} (hN : 2 ≤ N) {d : ℕ → ℝ}
    (hd : LinearIndependent ℚ fun j : Fin (N - 1) => d j) :
    Tendsto (fun D : ℝ => conductance3D kF A B m (fun j => D * d j) N) atTop
      (𝓝 ((∫ k in fermiDisc kF, conductanceIndep (A k) (B k) m N) / (2 * Real.pi) ^ 2)) := by
  have hA' := inside_prop (kF := kF) (A := A) (·.Unitary) nothing_unitary hA
  have hB' := inside_prop (kF := kF) (A := B) (·.Unitary) nothing_unitary hB
  have hd' : ∀ m : Fin (N - 1) → ℤ, m ≠ 0 → ∑ j, (m j : ℝ) * (fun j : Fin (N - 1) => d j) j ≠ 0 := by
    intro m hm h0
    apply hm
    have := Fintype.linearIndependent_iff.1 hd (fun j => (m j : ℚ)) (by
      rw [← h0]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Rat.smul_def]; push_cast; rfl)
    funext j; exact_mod_cast this j
  let σ : ℕ → Fin (N - 1) := fun j => ⟨min j (N - 2), by omega⟩
  have hσ : ∀ j < N - 1, (σ j : ℕ) = j := fun j hj => by simp only [σ]; omega
  have hU := fun s => unitary_seen hA' hB' m s
  have hS := fun s => measurable_seen (measurable_inside (kF := kF) mA) (measurable_inside (kF := kF) mB) m s
  have lim := tendsto_finset_sum (Finset.univ : Finset Bool) fun s _ =>
    (limit_stack kF (hU s) (hS s) σ N hd').div_const ((2 * Real.pi) ^ 2)
  have e1 : (∑ s : Bool, (∫ k in fermiDisc kF,
      torMean (seen (inside kF A k) (inside kF B k) m s) σ N) / (2 * Real.pi) ^ 2) =
      (∫ k in fermiDisc kF, conductanceIndep (A k) (B k) m N) / (2 * Real.pi) ^ 2 := by
    rw [← Finset.sum_div, ← integral_finset_sum _ fun s _ => integrable_torMean kF (hU s) (hS s) _ N]
    congr 1
    refine setIntegral_congr_fun (measurableSet_fermiDisc kF) fun k hk => ?_
    simp only [torMean_indep _ hσ, inside_eq hk]; rfl
  rw [e1] at lim
  refine lim.congr fun D => ?_
  rw [← conductance3D_inside]
  unfold conductance3D
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp only [stackT]
  rw [stack_congr fun j hj => ?_]
  simp only [hσ j hj]

/-- **Theorem 3 (b), giant magnetoresistance in three dimensions, unequal spacers.**  As in
`giant_magnetoresistance_equal`, but the layers need no mirror symmetry and the spacers have the
thicknesses `D d_0, …, D d_{N-2}` with rationally independent `d_j`; the number of layers is three
or even. -/
theorem giant_magnetoresistance_generic (mA : MeasurableLayer A) (mB : MeasurableLayer B)
    (hA : ∀ k ∈ fermiDisc kF, (A k).Unitary) (hB : ∀ k ∈ fermiDisc kF, (B k).Unitary)
    (hdiff : volume {k ∈ fermiDisc kF | (A k).transmission ≠ (B k).transmission} ≠ 0)
    {N : ℕ} (hN : 2 ≤ N) (hev : Even N ∨ N = 3) {d : ℕ → ℝ}
    (hd : LinearIndependent ℚ fun j : Fin (N - 1) => d j) :
    ∃ D₀, ∀ D > D₀, conductance3D kF A B alternating (fun j => D * d j) N <
      conductance3D kF A B parallel (fun j => D * d j) N := by
  have hA' := inside_prop (kF := kF) (A := A) (·.Unitary) nothing_unitary hA
  have hB' := inside_prop (kF := kF) (A := B) (·.Unitary) nothing_unitary hB
  have mA' := measurable_inside (kF := kF) mA
  have mB' := measurable_inside (kF := kF) mB
  let σ : ℕ → Fin (N - 1) := fun j => ⟨min j (N - 2), by omega⟩
  have hσ : ∀ j < N - 1, (σ j : ℕ) = j := fun j hj => by simp only [σ]; omega
  have hint : ∀ m, Integrable (fun k => conductanceIndep (inside kF A k) (inside kF B k) m N) (disc kF) := by
    intro m
    have := integrable_finset_sum (Finset.univ : Finset Bool) fun s _ =>
      integrable_torMean kF (unitary_seen hA' hB' m s) (measurable_seen mA' mB' m s) σ N
    simpa only [torMean_indep _ hσ, conductanceIndep] using this
  have lim := fun m => tendsto_generic (kF := kF) mA' mB' (fun k _ => hA' k) (fun k _ => hB' k) m hN hd
  simp only [conductance3D_inside] at lim
  refine conclude (hint alternating) (hint parallel) (lim alternating) (lim parallel)
    (fun k => (indep_pointwise (hA' k) (hB' k) hN hev).1) (fun k hk => hk.1) hdiff ?_
  intro k hk
  refine (indep_pointwise (hA' k) (hB' k) hN hev).2 ?_
  rw [inside_eq hk.1, inside_eq hk.1]; exact hk.2

end final

end GMR
