import GMR.Main

/-!
# Instances, integrability and false variants

This file is about the STATEMENTS of the theorems in this folder, not about their proofs.

* explicit layers that satisfy all hypotheses of each main theorem, so that no theorem is empty;
* the functions under the integral signs are integrable, so that no mean is zero by convention;
* the inequality of Proposition 5 written with the conductance of the real stack of three layers;
* variants of the theorems that are false.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace GMR

/-! ### Layers for the examples -/

/-- Reflection amplitude `4/5`, mirror symmetric. -/
def demo2 : Scatterer := ⟨4 / 5, 3 / 5 * Complex.I, 4 / 5, 3 / 5 * Complex.I⟩

/-- Reflection amplitudes `4/5` from the left and `-4/5` from the right: no mirror symmetry. -/
def oneSided : Scatterer := ⟨4 / 5, 3 / 5, -(4 / 5), 3 / 5⟩

/-- Reflection amplitude `3i/5`, mirror symmetric. -/
def demoI : Scatterer := ⟨3 / 5 * Complex.I, 4 / 5, 3 / 5 * Complex.I, 4 / 5⟩

/-- A thin barrier: `r = -iκ/(1+iκ)`, `t = 1/(1+iκ)`. -/
def delta (κ : ℝ) : Scatterer :=
  ⟨-(Complex.I * κ) / (1 + Complex.I * κ), 1 / (1 + Complex.I * κ),
    -(Complex.I * κ) / (1 + Complex.I * κ), 1 / (1 + Complex.I * κ)⟩

theorem conj3 : (starRingEnd ℂ) 3 = 3 := Complex.conj_eq_iff_real.2 ⟨3, by norm_num⟩
theorem conj4 : (starRingEnd ℂ) 4 = 4 := Complex.conj_eq_iff_real.2 ⟨4, by norm_num⟩
theorem conj5 : (starRingEnd ℂ) 5 = 5 := Complex.conj_eq_iff_real.2 ⟨5, by norm_num⟩

theorem demo2_unitary : demo2.Unitary := by
  unfold Scatterer.Unitary demo2
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, conj3, conj4, conj5] <;>
    (try ring_nf) <;> (try simp) <;> (try norm_num)

theorem oneSided_unitary : oneSided.Unitary := by
  unfold Scatterer.Unitary oneSided
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, conj3, conj4, conj5] <;>
    ring_nf

theorem demoI_unitary : demoI.Unitary := by
  unfold Scatterer.Unitary demoI
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, conj3, conj4, conj5] <;>
    (try ring_nf) <;> (try simp) <;> (try norm_num)

theorem oneSided_not_mirror : ¬ oneSided.Mirror := by
  rintro ⟨h, -⟩
  have h2 : (-(4 / 5) : ℂ) = 4 / 5 := h
  norm_num at h2

theorem delta_den (κ : ℝ) : (1 + Complex.I * κ : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem delta_den' (κ : ℝ) : (1 + -(Complex.I * κ) : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem delta_unitary (κ : ℝ) : (delta κ).Unitary := by
  have h1 := delta_den κ
  have h2 := delta_den' κ
  unfold Scatterer.Unitary delta
  rw [Matrix.mem_unitaryGroup_iff]
  have e : (starRingEnd ℂ) (1 + Complex.I * κ) = 1 + -(Complex.I * κ) := by
    simp [Complex.conj_ofReal]
  have e1 : (starRingEnd ℂ) (-(Complex.I * κ) / (1 + Complex.I * κ)) =
      Complex.I * κ / (1 + -(Complex.I * κ)) := by
    rw [map_div₀, e]; simp [Complex.conj_ofReal]
  have e2 : (starRingEnd ℂ) (1 / (1 + Complex.I * κ)) = 1 / (1 + -(Complex.I * κ)) := by
    rw [map_div₀, e]; simp
  have d1 : -(Complex.I * κ) / (1 + Complex.I * κ) * (Complex.I * κ / (1 + -(Complex.I * κ))) +
      1 / (1 + Complex.I * κ) * (1 / (1 + -(Complex.I * κ))) = 1 := by
    field_simp; ring
  have d2 : -(Complex.I * κ) / (1 + Complex.I * κ) * (1 / (1 + -(Complex.I * κ))) +
      1 / (1 + Complex.I * κ) * (Complex.I * κ / (1 + -(Complex.I * κ))) = 0 := by
    field_simp; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.star_def, Fin.zero_eta,
      Fin.mk_one, Fin.isValue, e1, e2]
  · simpa using d1
  · simpa using d2
  · rw [add_comm]; simpa using d2
  · rw [add_comm]; simpa using d1

theorem delta_mirror (κ : ℝ) : (delta κ).Mirror := ⟨rfl, rfl⟩

theorem delta_transmission (κ : ℝ) : (delta κ).transmission = 1 / (1 + κ ^ 2) := by
  unfold Scatterer.transmission delta
  rw [Complex.sq_norm, Complex.normSq_div]
  congr 1
  · simp
  · rw [Complex.normSq_apply]; simp; ring

theorem demo2_t_ne : demo2.t ≠ 0 := by unfold demo2; simp
theorem oneSided_t_ne : oneSided.t ≠ 0 := by unfold oneSided; norm_num

theorem demo2_transmission : demo2.transmission = 9 / 25 := by
  unfold Scatterer.transmission demo2; norm_num [div_pow]
theorem oneSided_transmission : oneSided.transmission = 9 / 25 := by
  unfold Scatterer.transmission oneSided; norm_num [div_pow]

/-! ### Theorem 1: an instance with numbers -/

/-- All hypotheses of Theorem 1 hold for layers with the reflection amplitudes `3/5` and `4/5`. For
every number of layers the parallel state conducts better, and for many layers the conductances tend
to `3/5` and `2/5`. -/
theorem instance_one :
    (∀ N : ℕ, 2 ≤ N →
      conductanceEqual demo demo2 alternating N < conductanceEqual demo demo2 parallel N) ∧
    Tendsto (conductanceEqual demo demo2 parallel) atTop (𝓝 (3 / 5)) ∧
    Tendsto (conductanceEqual demo demo2 alternating) atTop (𝓝 (2 / 5)) := by
  have h := theorem_one demo_unitary demo2_unitary demo_mirror ⟨rfl, rfl⟩ demo_t_ne demo2_t_ne
  have n1 : ‖demo.r‖ = 3 / 5 := by unfold demo; norm_num
  have n2 : ‖demo2.r‖ = 4 / 5 := by unfold demo2; norm_num
  refine ⟨fun N hN => (h.1 N hN).2.2.2 ?_, ?_, ?_⟩
  · show ‖demo.r‖ ≠ ‖demo2.r‖
    rw [n1, n2]; norm_num
  · have h2 := h.2.1
    simp only [n1, n2] at h2
    convert h2 using 2; norm_num
  · have h2 := h.2.2.1
    simp only [n1, n2] at h2
    convert h2 using 2; norm_num

/-- The same layers, two of them: `481/697 = 0.690…` against `288/481 = 0.598…`. -/
theorem numbers_two : conductanceEqual demo demo2 parallel 2 = 481 / 697 ∧
    conductanceEqual demo demo2 alternating 2 = 288 / 481 := by
  have p1 : seen demo demo2 parallel true = alt demo demo := by funext j; simp [seen, parallel, alt]
  have p2 : seen demo demo2 parallel false = alt demo2 demo2 := by funext j; simp [seen, parallel, alt]
  have r1 : res demo = 9 / 16 := by unfold res; rw [demo_transmission]; norm_num
  have r2 : res demo2 = 16 / 9 := by unfold res; rw [demo2_transmission]; norm_num
  constructor
  · rw [conductanceEqual, Fintype.sum_bool, p1, p2, two_layers demo_unitary demo_unitary demo_t_ne demo_t_ne,
      two_layers demo2_unitary demo2_unitary demo2_t_ne demo2_t_ne, r1, r2]; norm_num
  · rw [conductanceEqual, Fintype.sum_bool, seen_alternating_true, seen_alternating_false,
      two_layers demo_unitary demo2_unitary demo_t_ne demo2_t_ne,
      two_layers demo2_unitary demo_unitary demo2_t_ne demo_t_ne, r1, r2]; norm_num

/-! ### Theorem 2 for one channel: instances -/

/-- Four layers, the second one flipped, one type of layer without mirror symmetry. -/
theorem instance_two : conductanceIndep demo oneSided (fun j => decide (j ≠ 1)) 4 <
    conductanceIndep demo oneSided parallel 4 := by
  have f : flipped (fun j => decide (j ≠ 1)) 4 = 1 := by decide
  exact independent_spacers_strict demo_unitary oneSided_unitary demo_t_ne oneSided_t_ne
    (by rw [demo_transmission, oneSided_transmission]; norm_num) _ (by decide) (by rw [f]; norm_num)
    (by rw [f]; norm_num)

/-- A fair coin. -/
def coin : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure coin := ⟨by
  simp only [coin, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

/-- Random layers: type `A` is `demo` or nothing at all, each with probability one half, type `B` is
always `demo`; the alternating state of six layers. -/
theorem instance_two_random :
    conductanceRandom coin (fun ω => if ω then demo else nothing) (fun _ => demo) alternating 6 <
      conductanceRandom coin (fun ω => if ω then demo else nothing) (fun _ => demo) parallel 6 := by
  have f : flipped alternating 6 = 3 := by decide
  refine random_layers_strict (ℙ := coin) ?_ (fun _ => demo_unitary) ?_ (fun _ => demo_t_ne)
    (measurable_of_finite _) (measurable_of_finite _) ?_ _ (by decide) (by rw [f]; norm_num)
    (by rw [f]; norm_num)
  · intro ω; cases ω
    · simpa using nothing_unitary
    · simpa using demo_unitary
  · intro ω; cases ω
    · simpa using nothing_t_ne
    · simpa using demo_t_ne
  · intro e
    have h := congrArg (fun μ : Measure ℝ => μ {(1 : ℝ)}) e
    rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _),
      Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)] at h
    have s1 : (fun ω : Bool => (if ω then demo else nothing).transmission) ⁻¹' {(1 : ℝ)} = {false} := by
      ext ω; cases ω <;> simp [demo_transmission, nothing_transmission]; norm_num
    have s2 : (fun _ : Bool => demo.transmission) ⁻¹' {(1 : ℝ)} = ∅ := by
      ext ω; simp [demo_transmission]; norm_num
    rw [s1, s2, measure_empty] at h
    simp [coin] at h

/-- In `random_layers` the numbers `a` and `b` are written as half the conductance of a stack in which
both spins meet the same type. They are the mean transmissions of the two spins in the parallel state. -/
theorem spin_up_parallel {Ω : Type} [MeasurableSpace Ω] (ℙ : Measure Ω) (A B : Ω → Scatterer) (N : ℕ) :
    ∫ ω : Fin N → Ω, meanTIndep (sampleStack A B parallel true ω) N ∂(Measure.pi fun _ => ℙ) =
      conductanceRandom ℙ A A parallel N / 2 := by
  have h1 : ∀ ω : Fin N → Ω, sampleStack A B parallel true ω = sampleStack A A parallel true ω := by
    intro ω; funext j; simp [sampleStack, seen, parallel]
  have h2 : ∀ ω : Fin N → Ω, sampleStack A A parallel false ω = sampleStack A A parallel true ω := by
    intro ω; funext j; simp [sampleStack, seen, parallel]
  simp only [conductanceRandom, Fintype.sum_bool, h1, h2]; ring

theorem spin_down_parallel {Ω : Type} [MeasurableSpace Ω] (ℙ : Measure Ω) (A B : Ω → Scatterer) (N : ℕ) :
    ∫ ω : Fin N → Ω, meanTIndep (sampleStack A B parallel false ω) N ∂(Measure.pi fun _ => ℙ) =
      conductanceRandom ℙ B B parallel N / 2 := by
  have h1 : ∀ ω : Fin N → Ω, sampleStack A B parallel false ω = sampleStack B B parallel false ω := by
    intro ω; funext j; simp [sampleStack, seen, parallel]
  have h2 : ∀ ω : Fin N → Ω, sampleStack B B parallel false ω = sampleStack B B parallel true ω := by
    intro ω; funext j; simp [sampleStack, seen, parallel]
  simp only [conductanceRandom, Fintype.sum_bool, h1, h2]; ring

/-! ### Proposition 5 for the stack of three layers -/

/-- **Proposition 5.** Three fixed layers in one channel, independent, uniformly distributed phases,
`ℓ` of the layers flipped: the bound of Theorem 2 holds although `N = 3` is odd. -/
theorem three_layers_bound {A B : Scatterer} (hA : A.Unitary) (hB : B.Unitary) (tA : A.t ≠ 0)
    (tB : B.t ≠ 0) (m : ℕ → Bool) :
    let a := meanTIndep (fun _ => A) 3
    let b := meanTIndep (fun _ => B) 3
    let ϑ := (flipped m 3 : ℝ) / 3
    conductanceIndep A B m 3 ≤ a ^ (1 - ϑ) * b ^ ϑ + a ^ ϑ * b ^ (1 - ϑ) ∧
      a ^ (1 - ϑ) * b ^ ϑ + a ^ ϑ * b ^ (1 - ϑ) ≤ a + b ∧
      conductanceIndep A B parallel 3 = a + b := by
  intro a b ϑ
  have ea : a = _ := meanTIndep_like hA hB tA tB (N := 3) (by norm_num)
  have eb : b = _ := (meanTIndep_like hB hA tB tA (N := 3) (by norm_num)).trans (wordT_swap _ _ _ _)
  have hpar := conductanceIndep_parallel hA hB tA tB (N := 3) (by norm_num)
  have ra := (hA.good tA).res_nonneg
  have rb := (hB.good tB).res_nonneg
  have key : ∀ p q : ℕ, p + q = 3 → ((p + q : ℕ) : ℝ) * Real.log (wordT (fixedT (res A) ra) (fixedT (res B) rb) p q) ≤
      p * Real.log (wordT (fixedT (res A) ra) (fixedT (res B) rb) (p + q) 0) +
        q * Real.log (wordT (fixedT (res A) ra) (fixedT (res B) rb) 0 (p + q)) := by
    intro p q hpq
    by_cases hr : res A = res B
    · have hf : fixedT (res B) rb = fixedT (res A) ra := by apply Subtype.ext; simp only [fixedT, hr]
      have h1 := wordT_same (fixedT (res A) ra) p q
      have h2 := wordT_same (fixedT (res A) ra) 0 (p + q)
      rw [zero_add] at h2
      rw [hf, h1, h2]; push_cast; linarith
    · have l1 := word_three_log ra rb hr
      have l2 := word_three_log rb ra (Ne.symm hr)
      rw [wordT_swap (fixedT (res B) _) (fixedT (res A) _), wordT_swap (fixedT (res B) _) (fixedT (res A) _),
        wordT_swap (fixedT (res B) _) (fixedT (res A) _)] at l2
      have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
      rcases hq with rfl | rfl | rfl | rfl
      · obtain rfl : p = 3 := by omega
        norm_num
      · obtain rfl : p = 2 := by omega
        norm_num; linarith
      · obtain rfl : p = 1 := by omega
        norm_num; linarith
      · obtain rfl : p = 0 := by omega
        norm_num
  set μ := fixedT (res A) ra
  set ν := fixedT (res B) rb
  have hf := flipped_le m 3
  have a0 : 0 < a := by rw [ea]; exact wordT_pos _ _ _ _
  have b0 : 0 < b := by rw [eb]; exact wordT_pos _ _ _ _
  have t0 : 0 ≤ ϑ := by positivity
  have t1 : 0 ≤ 1 - ϑ := by
    have : (flipped m 3 : ℝ) ≤ 3 := by exact_mod_cast hf
    simp only [ϑ]; linarith
  have s1 : 3 - flipped m 3 + flipped m 3 = 3 := by omega
  have s2 : flipped m 3 + (3 - flipped m 3) = 3 := by omega
  have esub : ((3 - flipped m 3 : ℕ) : ℝ) / (3 : ℕ) = 1 - ϑ := by
    rw [Nat.cast_sub hf]; simp only [ϑ]; push_cast; ring
  have et : ((flipped m 3 : ℕ) : ℝ) / (3 : ℕ) = ϑ := by simp only [ϑ]; push_cast; ring
  refine ⟨?_, two_means a0 b0 t1 t0 (by ring), hpar⟩
  rw [conductanceIndep_eq hA hB tA tB m (by norm_num)]
  have h1 := rpow_of_log (wordT_pos μ ν (3 - flipped m 3) (flipped m 3)) (wordT_pos μ ν _ 0)
    (wordT_pos μ ν 0 _) (by omega) (key _ _ s1)
  have h2 := rpow_of_log (wordT_pos μ ν (flipped m 3) (3 - flipped m 3)) (wordT_pos μ ν _ 0)
    (wordT_pos μ ν 0 _) (by omega) (key _ _ s2)
  rw [s1, ← ea, ← eb, esub, et] at h1
  rw [s2, ← ea, ← eb, esub, et] at h2
  exact add_le_add h1 h2

/-- An instance: the middle one of three layers is flipped. -/
theorem instance_five : conductanceIndep demo oneSided alternating 3 <
    conductanceIndep demo oneSided parallel 3 := by
  have f : flipped alternating 3 = 1 := by decide
  exact three_layers demo_unitary oneSided_unitary demo_t_ne oneSided_t_ne
    (by rw [demo_transmission, oneSided_transmission]; norm_num) _ (by rw [f]; norm_num) (by rw [f]; norm_num)

/-! ### Theorem 3: instances with thin barriers, whose transmission depends on the wave vector -/

/-- A thin barrier of strength `u` seen by an electron with the wave vector `k`; `kF = 1`. Its
transmission is `1 / (1 + (u / (2 k_z))²)`. -/
def barrier (u : ℝ) (k : ℝ × ℝ) : Scatterer := delta (u / (2 * kz 1 k))

theorem measurable_barrier (u : ℝ) : MeasurableLayer (barrier u) := by
  have h : Measurable (kz 1) := (continuous_kz 1).measurable
  constructor <;> simp only [barrier, delta] <;> fun_prop

theorem kz_pos {k : ℝ × ℝ} (hk : k ∈ fermiDisc 1) : 0 < kz 1 k := by
  have hk' : k.1 ^ 2 + k.2 ^ 2 < 1 ^ 2 := hk
  unfold kz; exact Real.sqrt_pos.2 (by linarith)

theorem barrier_differ : volume {k ∈ fermiDisc 1 |
    (barrier (1 / 20) k).transmission ≠ (barrier (1 / 5) k).transmission} ≠ 0 := by
  have h : {k ∈ fermiDisc 1 | (barrier (1 / 20) k).transmission ≠ (barrier (1 / 5) k).transmission} =
      fermiDisc 1 := by
    ext k
    simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro hk e
    have hz := kz_pos hk
    rw [barrier, barrier, delta_transmission, delta_transmission,
      div_eq_div_iff (by positivity) (by positivity)] at e
    have e2 : (1 / 5 / (2 * kz 1 k)) ^ 2 = 16 * (1 / 20 / (2 * kz 1 k)) ^ 2 := by ring
    have e3 : 0 < (1 / 20 / (2 * kz 1 k)) ^ 2 := by positivity
    linarith
  rw [h]
  have ho : IsOpen (fermiDisc 1) := isOpen_lt (by fun_prop) continuous_const
  exact (ho.measure_pos volume ⟨(0, 0), by simp [fermiDisc]⟩).ne'

/-- Theorem 3 (a) for two kinds of thin barriers, every number of layers. -/
theorem instance_three_equal {N : ℕ} (hN : 2 ≤ N) :
    ∃ D₀, ∀ D > D₀, conductance3D 1 (barrier (1 / 20)) (barrier (1 / 5)) alternating (fun _ => D) N <
      conductance3D 1 (barrier (1 / 20)) (barrier (1 / 5)) parallel (fun _ => D) N :=
  giant_magnetoresistance_equal (measurable_barrier _) (measurable_barrier _)
    (fun _ _ => delta_unitary _) (fun _ _ => delta_unitary _) (fun _ _ => delta_mirror _)
    (fun _ _ => delta_mirror _) barrier_differ hN

theorem one_sqrt_two : LinearIndependent ℚ
    fun j : Fin (3 - 1) => (fun i : ℕ => if i = 0 then (1 : ℝ) else √2) j := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : (g 0 : ℝ) + (g 1 : ℝ) * √2 = 0 := by
    have : ∑ i : Fin 2, g i • (fun i : ℕ => if i = 0 then (1 : ℝ) else √2) i = 0 := hg
    simpa [Fin.sum_univ_two, Rat.smul_def] using this
  have h1 : g 1 = 0 := by
    by_contra h
    apply irrational_sqrt_two
    refine ⟨-(g 0) / g 1, ?_⟩
    have h' : (g 1 : ℝ) ≠ 0 := by exact_mod_cast h
    push_cast
    rw [div_eq_iff h']; linarith
  have h0 : g 0 = 0 := by
    rw [h1] at hg'; simpa using hg'
  intro i
  have : i = (0 : Fin 2) ∨ i = (1 : Fin 2) := by fin_cases i <;> simp
  rcases this with rfl | rfl
  · exact h0
  · exact h1

/-- Theorem 3 (b) for the same barriers, three layers, spacers of the thicknesses `D` and `√2 D`. -/
theorem instance_three_generic :
    ∃ D₀, ∀ D > D₀, conductance3D 1 (barrier (1 / 20)) (barrier (1 / 5)) alternating
        (fun j => D * if j = 0 then 1 else √2) 3 <
      conductance3D 1 (barrier (1 / 20)) (barrier (1 / 5)) parallel
        (fun j => D * if j = 0 then 1 else √2) 3 :=
  giant_magnetoresistance_generic (measurable_barrier _) (measurable_barrier _)
    (fun _ _ => delta_unitary _) (fun _ _ => delta_unitary _) barrier_differ (by norm_num) (Or.inr rfl)
    one_sqrt_two

/-! ### No mean is zero by convention -/

theorem integrable_equal {S : ℕ → Scatterer} (hU : ∀ j, (S j).Unitary) (N : ℕ) :
    Integrable (fun x => stackT S (fun _ => factor x) N) phase :=
  (continuous_stackT hU N (u := fun x _ => factor x) (fun _ => continuous_factor)
    fun x _ => norm_factor x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integrable_indep {S : ℕ → Scatterer} (hU : ∀ j, (S j).Unitary) (N : ℕ) :
    Integrable (fun x : Fin (N - 1) → UnitAddCircle => stackT S (factors x) N)
      (Measure.pi fun _ => phase) :=
  (continuous_stackT hU N (u := fun x => factors x) (fun j => continuous_factors j)
    fun x j => norm_factors x j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem conductanceIndep_pos {A B : Scatterer} (hA : A.Unitary) (hB : B.Unitary) (tA : A.t ≠ 0)
    (tB : B.t ≠ 0) (m : ℕ → Bool) {N : ℕ} (hN : 1 ≤ N) : 0 < conductanceIndep A B m N := by
  rw [conductanceIndep_eq hA hB tA tB m hN]
  exact add_pos (wordT_pos _ _ _ _) (wordT_pos _ _ _ _)

theorem conductanceRandom_pos {Ω : Type} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {A B : Ω → Scatterer} (hA : ∀ ω, (A ω).Unitary) (hB : ∀ ω, (B ω).Unitary)
    (tA : ∀ ω, (A ω).t ≠ 0) (tB : ∀ ω, (B ω).t ≠ 0) (mA : Measurable fun ω => (A ω).t)
    (mB : Measurable fun ω => (B ω).t) (m : ℕ → Bool) {N : ℕ} (hN : 1 ≤ N) :
    0 < conductanceRandom ℙ A B m N := by
  rw [conductanceRandom_eq hA hB tA tB mA mB m hN]
  exact add_pos (wordT_pos _ _ _ _) (wordT_pos _ _ _ _)

/-- The mean over the phases is an integrable function of the random layers. -/
theorem integrable_random {Ω : Type} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {A B : Ω → Scatterer} (hA : ∀ ω, (A ω).Unitary) (hB : ∀ ω, (B ω).Unitary)
    (tA : ∀ ω, (A ω).t ≠ 0) (tB : ∀ ω, (B ω).t ≠ 0) (mA : Measurable fun ω => (A ω).t)
    (mB : Measurable fun ω => (B ω).t) (m : ℕ → Bool) (s : Bool) (n : ℕ) :
    Integrable (fun ω : Fin (n + 1) → Ω => meanTIndep (sampleStack A B m s ω) (n + 1))
      (Measure.pi fun _ => ℙ) := by
  have hU : ∀ (ω : Fin (n + 1) → Ω) j, (sampleStack A B m s ω j).Unitary := by
    intro ω j; unfold sampleStack seen; split_ifs
    · exact hA _
    · exact hB _
    · exact unit_layer
  have ht : ∀ (ω : Fin (n + 1) → Ω) j, (sampleStack A B m s ω j).t ≠ 0 := by
    intro ω j; unfold sampleStack seen; split_ifs
    · exact tA _
    · exact tB _
    · exact one_ne_zero
  let R : ℕ → Ω → ℝ := fun j => if s = m j then fun ω => res (A ω) else fun ω => res (B ω)
  have hR : ∀ j, Measurable (R j) := fun j => by
    simp only [R]; split_ifs
    · exact measurable_res mA
    · exact measurable_res mB
  have h0 : ∀ j ω, 0 ≤ R j ω := fun j ω => by
    simp only [R]; split_ifs
    · exact ((hA ω).good (tA ω)).res_nonneg
    · exact ((hB ω).good (tB ω)).res_nonneg
  have e : (fun ω : Fin (n + 1) → Ω => meanTIndep (sampleStack A B m s ω) (n + 1)) =
      fun ω => ∫ y, ker y 0 ∂(rl (samp R ω) n) := by
    funext ω
    rw [meanTIndep_eq (hU ω) (ht ω) n]
    simp only [formT, form, zeroT, integral_dirac]
    rw [lawOf_rl, rl_congr fun j hj => ?_]
    have hj' : j < n + 1 := by omega
    simp only [sampleStack, samp, hj', dite_true, R, seen]
    split_ifs <;> rfl
  have hm : Measurable fun ω : Fin (n + 1) → Ω => meanTIndep (sampleStack A B m s ω) (n + 1) := by
    rw [e]
    exact measurable_integral_rl (F := fun _ y => ker y 0) (C := 1)
      (continuous_ker.comp (continuous_snd.prodMk continuous_const)) (fun _ y => abs_ker_le y 0)
      (b := fun _ => (0 : ℝ)) measurable_const (rs := fun ω => samp R ω) (fun j => measurable_samp hR j)
      fun ω j => samp_nonneg h0 ω j
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
  have h1 : ∀ x : Fin (n + 1 - 1) → UnitAddCircle, ‖stackT (sampleStack A B m s ω) (factors x) (n + 1)‖ ≤ 1 := by
    intro x
    rw [Real.norm_of_nonneg (stackT_nonneg _ _ _)]
    exact stackT_le_one (hU ω) _ (norm_factors x)
  have h2 := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin (n + 1 - 1) => phase)
    (Eventually.of_forall h1)
  simpa [meanTIndep] using h2

theorem measurable_stack_phases {S : ℝ × ℝ → ℕ → Scatterer} (h : ∀ j, MeasurableLayer fun k => S k j)
    {u : ℝ × ℝ → ℕ → ℂ} (hu : ∀ j, Measurable fun k => u k j) (n : ℕ) :
    MeasurableLayer fun k => stack (S k) (u k) n := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    have hs := h (n + 1)
    have i0 := hu n
    have i1 := ih.r
    have i2 := ih.t
    have i3 := ih.r'
    have i4 := ih.t'
    have s1 := hs.r
    have s2 := hs.t
    have s3 := hs.r'
    have s4 := hs.t'
    constructor <;> simp only [stack, comp] <;> fun_prop

/-- The sum over the wave vectors in `conductance3D` is an integral of an integrable function. -/
theorem integrable_3D {kF : ℝ} {A B : ℝ × ℝ → Scatterer} (mA : MeasurableLayer A) (mB : MeasurableLayer B)
    (hA : ∀ k ∈ fermiDisc kF, (A k).Unitary) (hB : ∀ k ∈ fermiDisc kF, (B k).Unitary)
    (m : ℕ → Bool) (s : Bool) (d : ℕ → ℝ) (N : ℕ) :
    IntegrableOn (fun k => stackT (seen (A k) (B k) m s)
      (fun j => Complex.exp (Complex.I * (kz kF k * d j : ℝ))) N) (fermiDisc kF) := by
  have hz : Measurable (kz kF) := (continuous_kz kF).measurable
  have hu : ∀ j, Measurable fun k => Complex.exp (Complex.I * (kz kF k * d j : ℝ)) := by
    intro j; fun_prop
  have hs := fun j => measurable_seen mA mB m s j
  have hm := (measurable_stack_phases hs hu (N - 1)).t
  have hT : Measurable fun k => stackT (seen (A k) (B k) m s)
      (fun j => Complex.exp (Complex.I * (kz kF k * d j : ℝ))) N := by
    unfold stackT Scatterer.transmission; exact hm.norm.pow_const 2
  have : IsFiniteMeasure (volume.restrict (fermiDisc kF)) := inferInstanceAs (IsFiniteMeasure (disc kF))
  refine Integrable.of_bound hT.aestronglyMeasurable 1 ?_
  rw [ae_restrict_iff' (measurableSet_fermiDisc kF)]
  refine Eventually.of_forall fun k hk => ?_
  have hU : ∀ j, (seen (A k) (B k) m s j).Unitary := by
    intro j; unfold seen; split_ifs
    · exact hA k hk
    · exact hB k hk
  rw [Real.norm_of_nonneg (stackT_nonneg _ _ _)]
  refine stackT_le_one hU N fun j => ?_
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

/-! ### False variants -/

/-- The reversed inequality is false. -/
theorem reversed_fails : ¬ ∀ (A B : Scatterer), A.Unitary → B.Unitary → A.Mirror → B.Mirror → A.t ≠ 0 →
    B.t ≠ 0 → ‖A.r‖ ≠ ‖B.r‖ → conductanceEqual A B parallel 2 ≤ conductanceEqual A B alternating 2 := by
  intro h
  have h1 := h demo demo2 demo_unitary demo2_unitary demo_mirror ⟨rfl, rfl⟩ demo_t_ne demo2_t_ne
    (by unfold demo demo2; norm_num)
  rw [numbers_two.1, numbers_two.2] at h1
  norm_num at h1

/-- **"Thick enough" cannot be dropped in Theorem 3 (a):** two layers, all hypotheses satisfied, but
spacers of thickness zero: the order is reversed. -/
theorem thin_spacers_fail :
    conductance3D 1 (fun _ => nothing) (fun _ => demoI) parallel (fun _ => 0) 2 <
      conductance3D 1 (fun _ => nothing) (fun _ => demoI) alternating (fun _ => 0) 2 := by
  have e1 : stackT (seen nothing demoI parallel true) (fun _ => 1) 2 = 1 := by
    simp [stackT, stack, seen, parallel, comp, Scatterer.transmission, nothing]
  have e2 : stackT (seen nothing demoI parallel false) (fun _ => 1) 2 = 64 / 289 := by
    have : (comp demoI 1 demoI).t = 8 / 17 := by
      simp only [comp, demoI]
      have h0 : (1 - 1 ^ 2 * (3 / 5 * Complex.I) * (3 / 5 * Complex.I) : ℂ) = 34 / 25 := by
        linear_combination (-(9 / 25) : ℂ) * Complex.I_sq
      rw [h0]; norm_num
    simp only [stackT, stack, seen, parallel, Scatterer.transmission, Nat.add_one_sub_one]
    norm_num
    rw [this]; norm_num [div_pow]
  have e3 : stackT (seen nothing demoI alternating true) (fun _ => 1) 2 = 16 / 25 := by
    simp [stackT, stack, seen, alternating, comp, Scatterer.transmission, nothing, demoI]
    norm_num
  have e4 : stackT (seen nothing demoI alternating false) (fun _ => 1) 2 = 16 / 25 := by
    simp [stackT, stack, seen, alternating, comp, Scatterer.transmission, nothing, demoI]
    norm_num
  have : IsFiniteMeasure (volume.restrict (fermiDisc 1)) := inferInstanceAs (IsFiniteMeasure (disc 1))
  have ho : IsOpen (fermiDisc 1) := isOpen_lt (by fun_prop) continuous_const
  have p1 : volume (fermiDisc 1) ≠ 0 := (ho.measure_pos volume ⟨(0, 0), by simp [fermiDisc]⟩).ne'
  have p2 : volume (fermiDisc 1) ≠ ∞ := by
    have := measure_ne_top (volume.restrict (fermiDisc 1)) Set.univ
    rwa [Measure.restrict_apply_univ] at this
  have p3 : 0 < volume.real (fermiDisc 1) := ENNReal.toReal_pos p1 p2
  have p4 : 0 < (2 * Real.pi) ^ 2 := by positivity
  simp only [conductance3D, Fintype.sum_bool, mul_zero, Complex.ofReal_zero, Complex.exp_zero, e1, e2, e3, e4,
    setIntegral_const, smul_eq_mul]
  rw [← add_div, ← add_div]
  refine div_lt_div_of_pos_right ?_ p4
  nlinarith

end GMR
