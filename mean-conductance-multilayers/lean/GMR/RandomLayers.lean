import GMR.RandomSpacers
import GMR.Transform

/-!
# Theorem 2 for one channel with random layers

The layers of each type are independent copies of a random scatterer, independent of the phases.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace GMR

/-- Law of the resistance after layers with the fixed resistances `rs 0, …, rs n`. -/
def rl (rs : ℕ → ℝ) : ℕ → Measure ℝ
  | 0 => push (Measure.dirac (rs 0)) (Measure.dirac 0)
  | n + 1 => push (Measure.dirac (rs (n + 1))) (rl rs n)

theorem law_rl {rs : ℕ → ℝ} (h : ∀ j, 0 ≤ rs j) (n : ℕ) : Law (rl rs n) := by
  induction n with
  | zero => exact law_push (law_dirac (h 0)) (law_dirac le_rfl)
  | succ n ih => exact law_push (law_dirac (h _)) ih

theorem lawOf_rl {S : ℕ → Scatterer} (hU : ∀ j, (S j).Unitary) (ht : ∀ j, (S j).t ≠ 0) (n : ℕ) :
    (lawOf S hU ht n).1 = rl (fun j => res (S j)) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [lawOf, pushT, rl, ih, fixedT]

theorem rl_congr {rs rs' : ℕ → ℝ} {n : ℕ} (h : ∀ j ≤ n, rs j = rs' j) : rl rs n = rl rs' n := by
  induction n with
  | zero => simp only [rl]; rw [h 0 le_rfl]
  | succ n ih => simp only [rl]; rw [ih fun j hj => h j (by omega), h (n + 1) le_rfl]

theorem integral_rl_succ {rs : ℕ → ℝ} (h : ∀ j, 0 ≤ rs j) (n : ℕ) {F : ℝ → ℝ} (hF : Continuous F)
    {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    ∫ y, F y ∂(rl rs (n + 1)) = ∫ x, mean1 F (rs (n + 1)) x ∂(rl rs n) := by
  simp only [rl]
  rw [integral_push (law_dirac (h _)) (law_rl h n) hF hC]
  simp only [integral_dirac]

theorem integral_rl_zero {rs : ℕ → ℝ} (h : ∀ j, 0 ≤ rs j) {F : ℝ → ℝ} (hF : Continuous F)
    {C : ℝ} (hC : ∀ x, |F x| ≤ C) : ∫ y, F y ∂(rl rs 0) = F (rs 0) := by
  simp only [rl]
  rw [integral_push (law_dirac (h _)) (law_dirac le_rfl) hF hC]
  simp [mean1, step]

/-- The integral over the law depends continuously on the resistances and on parameters. -/
theorem continuous_integral_rl (n : ℕ) : ∀ {Y Z : Type} [TopologicalSpace Y] [FirstCountableTopology Y]
    [LocallyCompactSpace Y]
    [TopologicalSpace Z] {F : Y → ℝ → ℝ} (_ : Continuous (Function.uncurry F)) {C : ℝ}
    (_ : ∀ y x, |F y x| ≤ C) {g : Z → Y} (_ : Continuous g) {rs : Z → ℕ → ℝ}
    (_ : ∀ j, Continuous fun z => rs z j) (_ : ∀ z j, 0 ≤ rs z j),
    Continuous fun z => ∫ x, F (g z) x ∂(rl (rs z) n) := by
  induction n with
  | zero =>
    intro Y Z _ _ _ _ F hF C hC g hg rs hrs h0
    have e : ∀ z, ∫ x, F (g z) x ∂(rl (rs z) 0) = F (g z) (rs z 0) := fun z =>
      integral_rl_zero (h0 z) (hF.comp (Continuous.prodMk_right _)) (hC _)
    simp only [e]
    exact hF.comp (hg.prodMk (hrs 0))
  | succ n ih =>
    intro Y Z _ _ _ _ F hF C hC g hg rs hrs h0
    have e : ∀ z, ∫ x, F (g z) x ∂(rl (rs z) (n + 1)) =
        ∫ x, mean1 (F (g z)) (rs z (n + 1)) x ∂(rl (rs z) n) := fun z =>
      integral_rl_succ (h0 z) n (hF.comp (Continuous.prodMk_right _)) (hC _)
    simp only [e]
    have hF' : Continuous (Function.uncurry fun (p : Y × ℝ) (x : ℝ) => mean1 (F p.1) p.2 x) := by
      have h : Continuous (Function.uncurry fun (q : (Y × ℝ) × ℝ) (θ : UnitAddCircle) =>
          F q.1.1 (step q.1.2 q.2 θ)) := by
        have h1 : Continuous fun q : ((Y × ℝ) × ℝ) × UnitAddCircle => step q.1.1.2 q.1.2 q.2 :=
          continuous_step.comp ((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
        exact hF.comp ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk h1)
      have := continuous_parametric_integral_of_continuous (μ := phase) h (s := Set.univ) isCompact_univ
      simpa [mean1, Function.uncurry_def] using this
    exact ih (Y := Y × ℝ) (F := fun p x => mean1 (F p.1) p.2 x) hF' (C := C)
      (fun p x => abs_mean1_le (hC p.1) _ _) (g := fun z => (g z, rs z (n + 1)))
      (hg.prodMk (hrs (n + 1))) hrs h0

section sample
variable {Ω : Type} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]

/-- The law of a random resistance. -/
def lawT {R : Ω → ℝ} (hR : Measurable R) (h0 : ∀ ω, 0 ≤ R ω) : LawT :=
  ⟨ℙ.map R, (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance, by
    rw [ae_map_iff hR.aemeasurable measurableSet_Ici]; exact Eventually.of_forall h0⟩

/-- `N` independent samples; the layer `j` is the resistance `R j` of the sample `j`. -/
def samp {N : ℕ} (R : ℕ → Ω → ℝ) (ω : Fin N → Ω) (j : ℕ) : ℝ := if h : j < N then R j (ω ⟨j, h⟩) else 0

variable {R : ℕ → Ω → ℝ}

theorem samp_nonneg (h0 : ∀ j ω, 0 ≤ R j ω) {N : ℕ} (ω : Fin N → Ω) (j : ℕ) : 0 ≤ samp R ω j := by
  unfold samp; split_ifs
  · exact h0 _ _
  · exact le_rfl

theorem measurable_samp (hR : ∀ j, Measurable (R j)) {N : ℕ} (j : ℕ) :
    Measurable fun ω : Fin N → Ω => samp R ω j := by
  unfold samp
  by_cases h : j < N
  · simp only [h, dite_true]; exact (hR j).comp (measurable_pi_apply _)
  · simp only [h, dite_false]; exact measurable_const

/-- Law of the resistance of `n + 1` independent random layers. -/
def rlaw (hR : ∀ j, Measurable (R j)) (h0 : ∀ j ω, 0 ≤ R j ω) : ℕ → LawT
  | 0 => pushT (lawT (ℙ := ℙ) (hR 0) (h0 0)) zeroT
  | n + 1 => pushT (lawT (ℙ := ℙ) (hR (n + 1)) (h0 (n + 1))) (rlaw hR h0 n)

/-- The integral over the law as a measurable function of the resistances. -/
theorem measurable_integral_rl {X : Type} [MeasurableSpace X] {n : ℕ} {F : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) {C : ℝ} (hC : ∀ y x, |F y x| ≤ C) {b : X → ℝ}
    (hb : Measurable b) {rs : X → ℕ → ℝ} (hrs : ∀ j, Measurable fun x => rs x j)
    (h0 : ∀ x j, 0 ≤ rs x j) : Measurable fun x => ∫ y, F (b x) y ∂(rl (rs x) n) := by
  let Z := ℝ × (ℕ → ℝ)
  have hc : Continuous fun z : Z => ∫ y, F z.1 y ∂(rl (fun j => |z.2 j|) n) :=
    continuous_integral_rl n hF hC (g := fun z : Z => z.1) continuous_fst
      (rs := fun z j => |z.2 j|) (fun j => ((continuous_apply j).comp continuous_snd).abs)
      fun z j => abs_nonneg _
  have hm : Measurable fun x => ((b x, rs x) : Z) := hb.prodMk (measurable_pi_iff.2 hrs)
  have e : (fun x => ∫ y, F (b x) y ∂(rl (rs x) n)) =
      (fun z : Z => ∫ y, F z.1 y ∂(rl (fun j => |z.2 j|) n)) ∘ fun x => ((b x, rs x) : Z) := by
    funext x
    simp only [Function.comp_def, abs_of_nonneg (h0 x _)]
  rw [e]
  exact hc.measurable.comp hm

theorem integral_samples (hR : ∀ j, Measurable (R j)) (h0 : ∀ j ω, 0 ≤ R j ω) (n : ℕ) {F : ℝ → ℝ}
    (hF : Continuous F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    ∫ ω : Fin (n + 1) → Ω, (∫ y, F y ∂(rl (samp R ω) n)) ∂(Measure.pi fun _ => ℙ) =
      ∫ y, F y ∂(rlaw (ℙ := ℙ) hR h0 n).1 := by
  induction n generalizing F C with
  | zero =>
    have e : ∀ ω : Fin 1 → Ω, ∫ y, F y ∂(rl (samp R ω) 0) = F (R 0 (ω 0)) := fun ω => by
      rw [integral_rl_zero (samp_nonneg h0 ω) hF hC]; simp [samp]
    simp only [e]
    have h1 := (measurePreserving_funUnique ℙ (Fin 1)).integral_comp' (fun ω => F (R 0 ω))
    have h2 : ∫ ω : Fin 1 → Ω, F (R 0 (ω 0)) ∂(Measure.pi fun _ => ℙ) = ∫ ω, F (R 0 ω) ∂ℙ := h1
    rw [h2]
    show _ = ∫ y, F y ∂(push (ℙ.map (R 0)) (Measure.dirac 0))
    have hl : Law (ℙ.map (R 0)) := (lawT (ℙ := ℙ) (hR 0) (h0 0)).2
    rw [integral_push hl (law_dirac le_rfl) hF hC]
    simp only [integral_dirac]
    rw [integral_map (hR 0).aemeasurable]
    · simp [mean1, step]
    · exact ((continuous_mean1 hF).comp (Continuous.prodMk_left 0)).aestronglyMeasurable
  | succ n ih =>
    have hm := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1 + 1) => ℙ) (Fin.last (n + 1))
    have c1 := continuous_mean1 hF
    have b1 := abs_mean1_le hC
    let G : Ω × (Fin (n + 1) → Ω) → ℝ := fun p =>
      ∫ x, mean1 F (R (n + 1) p.1) x ∂(rl (samp R p.2) n)
    have e : ∀ ω : Fin (n + 1 + 1) → Ω, ∫ y, F y ∂(rl (samp R ω) (n + 1)) =
        G (MeasurableEquiv.piFinSuccAbove (fun _ => Ω) (Fin.last (n + 1)) ω) := by
      intro ω
      rw [integral_rl_succ (samp_nonneg h0 ω) n hF hC]
      have hx : MeasurableEquiv.piFinSuccAbove (fun _ => Ω) (Fin.last (n + 1)) ω =
          (ω (Fin.last (n + 1)), fun j => ω ((Fin.last (n + 1)).succAbove j)) := rfl
      have e1 : samp R ω (n + 1) = R (n + 1) (ω (Fin.last (n + 1))) := by
        have hn : n + 1 < n + 1 + 1 := by omega
        simp only [samp, hn, dite_true]; rfl
      have e2 : rl (samp R ω) n = rl (samp R fun j => ω ((Fin.last (n + 1)).succAbove j)) n := by
        refine rl_congr fun j hj => ?_
        have hj1 : j < n + 1 := by omega
        have hj2 : j < n + 1 + 1 := by omega
        simp only [samp, hj1, hj2, dite_true, Fin.succAbove_last]
        rfl
      rw [hx, e1, e2]
    have hG : Measurable G :=
      measurable_integral_rl (X := Ω × (Fin (n + 1) → Ω)) (F := fun b x => mean1 F b x) c1 b1
        ((hR (n + 1)).comp measurable_fst) (rs := fun p => samp R p.2)
        (fun j => (measurable_samp hR j).comp measurable_snd) fun p j => samp_nonneg h0 _ _
    have hGb : ∀ p, |G p| ≤ C := fun p => by
      have := (law_rl (samp_nonneg h0 p.2) n).prob
      exact abs_integral_le_of_prob _ fun x => b1 _ _
    have hGi : Integrable G (ℙ.prod (Measure.pi fun _ : Fin (n + 1) => ℙ)) :=
      Integrable.of_bound hG.aestronglyMeasurable C (Eventually.of_forall fun p => by simpa using hGb p)
    simp only [e]
    rw [hm.integral_comp' G]
    rw [integral_prod _ hGi]
    have e3 : ∀ w : Ω, ∫ ω, G (w, ω) ∂(Measure.pi fun _ : Fin (n + 1) => ℙ) =
        ∫ y, mean1 F (R (n + 1) w) y ∂(rlaw (ℙ := ℙ) hR h0 n).1 := fun w =>
      ih (F := fun x => mean1 F (R (n + 1) w) x) (c1.comp (Continuous.prodMk_right _)) (b1 _)
    simp only [e3]
    have p1 := (rlaw (ℙ := ℙ) hR h0 n).2.prob
    have hl : Law (ℙ.map (R (n + 1))) := (lawT (ℙ := ℙ) (hR (n + 1)) (h0 (n + 1))).2
    have p2 := hl.prob
    show _ = ∫ y, F y ∂(push (ℙ.map (R (n + 1))) (rlaw (ℙ := ℙ) hR h0 n).1)
    rw [integral_push hl (rlaw (ℙ := ℙ) hR h0 n).2 hF hC]
    have p2' : IsProbabilityMeasure (ℙ.map (R (n + 1))) := p2
    rw [integral_integral_swap (f := fun x b => mean1 F b x)
      (integrable_of_bdd (C := C) (c1.comp (continuous_snd.prodMk continuous_fst)) fun p => b1 _ _)]
    rw [integral_map (hR (n + 1)).aemeasurable]
    exact (continuous_integral_param (f := fun b x => mean1 F b x) c1 b1).aestronglyMeasurable

/-- For two types of layers only the numbers of the layers count. -/
theorem rlaw_types {R₁ R₂ : Ω → ℝ} (h₁ : Measurable R₁) (h₂ : Measurable R₂) (n₁ : ∀ ω, 0 ≤ R₁ ω)
    (n₂ : ∀ ω, 0 ≤ R₂ ω) (P : ℕ → Prop) [DecidablePred P]
    (hR : ∀ j, Measurable (if P j then R₁ else R₂)) (h0 : ∀ j ω, 0 ≤ (if P j then R₁ else R₂) ω) (n : ℕ) :
    rlaw (ℙ := ℙ) hR h0 n = two (lawT (ℙ := ℙ) h₁ n₁) (lawT (ℙ := ℙ) h₂ n₂)
      (Nat.count P (n + 1)) (Nat.count (fun j => ¬ P j) (n + 1)) := by
  have key : ∀ j X, pushT (lawT (ℙ := ℙ) (hR j) (h0 j)) X =
      if P j then pushT (lawT (ℙ := ℙ) h₁ n₁) X else pushT (lawT (ℙ := ℙ) h₂ n₂) X := by
    intro j X
    by_cases h : P j
    · simp only [h, if_true]
    · simp only [h, if_false]
  induction n with
  | zero =>
    rw [rlaw, key]
    by_cases h : P 0
    · simp [h, Nat.count_succ, two]
    · simp [h, Nat.count_succ, two]
  | succ n ih =>
    rw [rlaw, key, ih, Nat.count_succ (p := P) (n := n + 1),
      Nat.count_succ (p := fun j => ¬ P j) (n := n + 1)]
    by_cases h : P (n + 1)
    · simp only [h, if_true, not_true, if_false, add_zero]; exact two_push_left _ _ _ _
    · simp only [h, if_false, not_false_iff, if_true, add_zero]; exact two_push_right _ _ _ _

end sample

/-! ### Random scatterers -/

section final
variable {Ω : Type} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
  {A B : Ω → Scatterer}

/-- The sample of a stack: the layer `j` is an independent copy of the random scatterer `A` or `B`,
which an electron of spin `s` meets. -/
def sampleStack {N : ℕ} (A B : Ω → Scatterer) (m : ℕ → Bool) (s : Bool) (ω : Fin N → Ω) (j : ℕ) :
    Scatterer :=
  if h : j < N then seen (A (ω ⟨j, h⟩)) (B (ω ⟨j, h⟩)) m s j else ⟨0, 1, 0, 1⟩

/-- Mean conductance of `N` independent random layers with the magnetisations `m`, spacers with
independent, uniformly distributed phases. -/
def conductanceRandom (ℙ : Measure Ω) (A B : Ω → Scatterer) (m : ℕ → Bool) (N : ℕ) : ℝ :=
  ∑ s : Bool, ∫ ω : Fin N → Ω, meanTIndep (sampleStack A B m s ω) N ∂(Measure.pi fun _ => ℙ)

theorem unit_layer : (⟨0, 1, 0, 1⟩ : Scatterer).Unitary := by
  unfold Scatterer.Unitary
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

theorem measurable_res (h : Measurable fun ω => (A ω).t) : Measurable fun ω => res (A ω) := by
  unfold res Scatterer.transmission
  exact ((measurable_const.div (h.norm.pow_const 2)).sub measurable_const)

theorem conductanceRandom_eq (hA : ∀ ω, (A ω).Unitary) (hB : ∀ ω, (B ω).Unitary)
    (tA : ∀ ω, (A ω).t ≠ 0) (tB : ∀ ω, (B ω).t ≠ 0) (mA : Measurable fun ω => (A ω).t)
    (mB : Measurable fun ω => (B ω).t) (m : ℕ → Bool) {N : ℕ} (hN : 1 ≤ N) :
    let μ := lawT (ℙ := ℙ) (measurable_res mA) fun ω => ((hA ω).good (tA ω)).res_nonneg
    let ν := lawT (ℙ := ℙ) (measurable_res mB) fun ω => ((hB ω).good (tB ω)).res_nonneg
    conductanceRandom ℙ A B m N = wordT μ ν (N - flipped m N) (flipped m N) +
      wordT μ ν (flipped m N) (N - flipped m N) := by
  intro μ ν
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have nA : ∀ ω, 0 ≤ res (A ω) := fun ω => ((hA ω).good (tA ω)).res_nonneg
  have nB : ∀ ω, 0 ≤ res (B ω) := fun ω => ((hB ω).good (tB ω)).res_nonneg
  have main : ∀ s : Bool, ∫ ω : Fin (n + 1) → Ω, meanTIndep (sampleStack A B m s ω) (n + 1)
      ∂(Measure.pi fun _ => ℙ) = wordT μ ν (Nat.count (fun j => s = m j) (n + 1))
        (Nat.count (fun j => ¬ s = m j) (n + 1)) := by
    intro s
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
      · exact nA ω
      · exact nB ω
    have e : ∀ ω : Fin (n + 1) → Ω, meanTIndep (sampleStack A B m s ω) (n + 1) =
        ∫ y, ker y 0 ∂(rl (samp R ω) n) := by
      intro ω
      rw [meanTIndep_eq (hU ω) (ht ω) n]
      simp only [formT, form, zeroT, integral_dirac]
      rw [lawOf_rl, rl_congr fun j hj => ?_]
      have hj' : j < n + 1 := by omega
      simp only [sampleStack, samp, hj', dite_true, R, seen]
      split_ifs <;> rfl
    simp only [e]
    have h3 := integral_samples (ℙ := ℙ) hR h0 n (F := fun y => ker y 0)
      (continuous_ker.comp (Continuous.prodMk_left 0)) (C := 1) fun y => abs_ker_le y 0
    rw [h3]
    have h2 := rlaw_types (ℙ := ℙ) (measurable_res mA) (measurable_res mB) nA nB (fun j => s = m j) hR h0 n
    rw [h2]
    simp only [wordT, formT, form, zeroT, integral_dirac]
    rfl
  have h1 := main true
  have h2 := main false
  rw [count_not, count_true] at h1
  rw [count_not, count_false] at h2
  have hf := flipped_le m (n + 1)
  rw [show n + 1 - (n + 1 - flipped m (n + 1)) = flipped m (n + 1) by omega] at h1
  rw [conductanceRandom, Fintype.sum_bool, h1, h2]

/-- **Theorem 2 for one channel and random layers.**  The layers of each type are independent copies
of a random scatterer, the spacer phases are independent and uniformly distributed, the number `N`
of layers is even and `ℓ` of them are flipped, in any order.  Then with the mean transmissions
`a`, `b` of the two spins in the parallel state and `ϑ = ℓ/N`:
`G ≤ a^(1-ϑ) b^ϑ + a^ϑ b^(1-ϑ) ≤ a + b = G_parallel`. -/
theorem random_layers (hA : ∀ ω, (A ω).Unitary) (hB : ∀ ω, (B ω).Unitary)
    (tA : ∀ ω, (A ω).t ≠ 0) (tB : ∀ ω, (B ω).t ≠ 0) (mA : Measurable fun ω => (A ω).t)
    (mB : Measurable fun ω => (B ω).t) (m : ℕ → Bool) {N : ℕ} (hN : 1 ≤ N) (hev : Even N) :
    let a := conductanceRandom ℙ A A parallel N / 2
    let b := conductanceRandom ℙ B B parallel N / 2
    let ϑ := (flipped m N : ℝ) / N
    conductanceRandom ℙ A B m N ≤ a ^ (1 - ϑ) * b ^ ϑ + a ^ ϑ * b ^ (1 - ϑ) ∧
      a ^ (1 - ϑ) * b ^ ϑ + a ^ ϑ * b ^ (1 - ϑ) ≤ a + b ∧
      conductanceRandom ℙ A B parallel N = a + b := by
  intro a b ϑ
  have eA := conductanceRandom_eq (ℙ := ℙ) hA hA tA tA mA mA parallel hN
  have eB := conductanceRandom_eq (ℙ := ℙ) hB hB tB tB mB mB parallel hN
  have eP := conductanceRandom_eq (ℙ := ℙ) hA hB tA tB mA mB parallel hN
  have eM := conductanceRandom_eq (ℙ := ℙ) hA hB tA tB mA mB m hN
  simp only [flipped_parallel, Nat.sub_zero] at eA eB eP
  simp only at eM
  set μ := lawT (ℙ := ℙ) (measurable_res mA) fun ω => ((hA ω).good (tA ω)).res_nonneg
  set ν := lawT (ℙ := ℙ) (measurable_res mB) fun ω => ((hB ω).good (tB ω)).res_nonneg
  have sA : wordT μ μ 0 N = wordT μ μ N 0 := wordT_swap μ μ 0 N
  have sB : wordT ν ν N 0 = wordT μ ν 0 N := by rw [wordT_swap]; rfl
  have sB' : wordT ν ν 0 N = wordT μ ν 0 N := rfl
  have sA' : wordT μ μ N 0 = wordT μ ν N 0 := rfl
  have ea : a = wordT μ ν N 0 := by simp only [a]; rw [eA, sA, sA']; ring
  have eb : b = wordT μ ν 0 N := by simp only [b]; rw [eB, sB, sB']; ring
  have hf := flipped_le m N
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have a0 : 0 < a := by rw [ea]; exact wordT_pos _ _ _ _
  have b0 : 0 < b := by rw [eb]; exact wordT_pos _ _ _ _
  have t0 : 0 ≤ ϑ := by positivity
  have t1 : 0 ≤ 1 - ϑ := by
    have : ϑ ≤ 1 := by
      simp only [ϑ]; rw [div_le_one hNpos]; exact_mod_cast hf
    linarith
  have esub : ((N - flipped m N : ℕ) : ℝ) / N = 1 - ϑ := by
    rw [Nat.cast_sub hf, sub_div, div_self hNpos.ne']
  have s1 : N - flipped m N + flipped m N = N := by omega
  have s2 : flipped m N + (N - flipped m N) = N := by omega
  refine ⟨?_, two_means a0 b0 t1 t0 (by ring), by rw [eP, ea, eb]⟩
  rw [eM]
  have h1 := rpow_of_log (wordT_pos μ ν (N - flipped m N) (flipped m N)) (wordT_pos μ ν _ 0)
    (wordT_pos μ ν 0 _) (by omega) (log_word μ ν (by rwa [s1]))
  have h2 := rpow_of_log (wordT_pos μ ν (flipped m N) (N - flipped m N)) (wordT_pos μ ν _ 0)
    (wordT_pos μ ν 0 _) (by omega) (log_word μ ν (by rwa [s2]))
  rw [s1, ← ea, ← eb, esub] at h1
  rw [s2, ← ea, ← eb, esub] at h2
  exact add_le_add h1 h2

/-- **Theorem 2 for one channel and random layers, strict inequality:** if the laws of the
transmission of the two types differ and some, but not all layers are flipped, the parallel state
conducts strictly better. -/
theorem random_layers_strict (hA : ∀ ω, (A ω).Unitary) (hB : ∀ ω, (B ω).Unitary)
    (tA : ∀ ω, (A ω).t ≠ 0) (tB : ∀ ω, (B ω).t ≠ 0) (mA : Measurable fun ω => (A ω).t)
    (mB : Measurable fun ω => (B ω).t)
    (hAB : ℙ.map (fun ω => (A ω).transmission) ≠ ℙ.map fun ω => (B ω).transmission)
    (m : ℕ → Bool) {N : ℕ} (hev : Even N) (h0 : 0 < flipped m N) (h1 : flipped m N < N) :
    conductanceRandom ℙ A B m N < conductanceRandom ℙ A B parallel N := by
  have hN : 1 ≤ N := by omega
  have hf := flipped_le m N
  have eP := conductanceRandom_eq (ℙ := ℙ) hA hB tA tB mA mB parallel hN
  have eM := conductanceRandom_eq (ℙ := ℙ) hA hB tA tB mA mB m hN
  simp only [flipped_parallel, Nat.sub_zero] at eP
  simp only at eM
  rw [eP, eM]
  have hne : lawT (ℙ := ℙ) (measurable_res mA) (fun ω => ((hA ω).good (tA ω)).res_nonneg) ≠
      lawT (ℙ := ℙ) (measurable_res mB) (fun ω => ((hB ω).good (tB ω)).res_nonneg) := by
    intro e
    apply hAB
    have e1 : ℙ.map (fun ω => res (A ω)) = ℙ.map fun ω => res (B ω) := congrArg Subtype.val e
    have back : ∀ {C : Ω → Scatterer}, (∀ ω, (C ω).Unitary) → (∀ ω, (C ω).t ≠ 0) →
        (Measurable fun ω => (C ω).t) → ℙ.map (fun ω => (C ω).transmission) =
          (ℙ.map fun ω => res (C ω)).map fun x => ker x 0 := by
      intro C hC tC mC
      have hk : Measurable fun x : ℝ => ker x 0 :=
        (continuous_ker.comp (Continuous.prodMk_left 0)).measurable
      rw [Measure.map_map hk (measurable_res mC)]
      congr 1
      funext ω
      exact ((hC ω).good (tC ω)).transmission_eq
    rw [back hA tA mA, back hB tB mB, e1]
  have h := word_strict_law hne (p := N - flipped m N) (q := flipped m N) (by omega) h0
    (by rwa [show N - flipped m N + flipped m N = N by omega])
  rw [show N - flipped m N + flipped m N = N by omega] at h
  exact h

end final

end GMR
