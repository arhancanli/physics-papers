import GDTrotterSum

/-!
# Continuous time, part 2b: integrability of the limits, permutations of the time variables
-/

open Filter Topology MeasureTheory Finset

noncomputable section

namespace GD

/-! ## Integrability of limits, permutations of the time variables -/

section Cube
variable {β : ℝ}

theorem measurableSet_cube (k : ℕ) : MeasurableSet (cube β k) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem finite_cube (k : ℕ) : IsFiniteMeasure ((volume : Measure (Fin k → ℝ)).restrict (cube β k)) := by
  rw [volume_cube]; infer_instance

/-- The limit function of `riemann` is integrable. -/
theorem riemann_integrable {k : ℕ} (F : ∀ N, (Fin k → Fin (N + 1)) → ℝ) (L : (Fin k → ℝ) → ℝ) (C : ℝ)
    (hC : ∀ᶠ N in atTop, ∀ m, |F N m| ≤ C)
    (hL : ∀ᵐ t ∂(volume.restrict (cube β k)), Tendsto (fun N => F N fun j => cell β N (t j)) atTop (𝓝 (L t))) :
    Integrable L (volume.restrict (cube β k)) := by
  have := finite_cube (β := β) k
  have hm : ∀ N, AEStronglyMeasurable (fun t : Fin k → ℝ => F N fun j => cell β N (t j)) (volume.restrict (cube β k)) := by
    intro N
    have h1 : Measurable fun t : Fin k → ℝ => fun j => cell β N (t j) :=
      Measurable.of_eval fun j => (measurable_cell β N).comp (measurable_pi_apply j)
    exact ((measurable_of_finite (F N)).comp h1).aestronglyMeasurable
  have meas : AEStronglyMeasurable L (volume.restrict (cube β k)) := aestronglyMeasurable_of_tendsto_ae atTop hm hL
  have hb : ∀ᵐ t ∂(volume.restrict (cube β k)), ‖L t‖ ≤ C := by
    filter_upwards [hL] with t ht
    refine le_of_tendsto ht.norm (hC.mono fun N h => ?_)
    rw [Real.norm_eq_abs]; exact h _
  exact Integrable.of_bound meas C hb

theorem perm_preserving {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    ∃ e : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ), (∀ t, e t = t ∘ τ) ∧
      MeasurePreserving e (volume.restrict (cube β k)) (volume.restrict (cube β k)) := by
  refine ⟨MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) τ.symm, fun t => ?_, ?_⟩
  · funext j
    obtain ⟨j', rfl⟩ := τ.symm.surjective j
    simp only [Function.comp, Equiv.apply_symm_apply]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin k => ℝ) τ.symm t j'
  · rw [volume_cube]
    exact measurePreserving_piCongrLeft (fun _ : Fin k => volume.restrict (Set.Ioc 0 β)) τ.symm

/-- Both pairs of letters may be taken in one order: the integral over all times is four times the integral over
`t 1 < t 0`, `t 3 < t 2`, if the integrand does not change when the letters of a pair are exchanged. -/
theorem symmetrize {I : Type} [Fintype I] [DecidableEq I] (Φ : (Fin 4 → I) → (Fin 4 → ℝ) → ℝ)
    (h01 : ∀ i t, Φ (i ∘ Equiv.swap 0 1) (t ∘ Equiv.swap 0 1) = Φ i t)
    (h23 : ∀ i t, Φ (i ∘ Equiv.swap 2 3) (t ∘ Equiv.swap 2 3) = Φ i t)
    (hint : ∀ i, Integrable (fun t => if t 1 < t 0 ∧ t 3 < t 2 then Φ i t else 0) (volume.restrict (cube β 4))) :
    ∑ i, ∫ t in cube β 4, (if t 1 < t 0 ∧ t 3 < t 2 then Φ i t else 0) = (1 / 4 : ℝ) * ∑ i, ∫ t in cube β 4, Φ i t := by
  let R : (Fin 4 → ℝ) → Prop := fun t => t 1 < t 0 ∧ t 3 < t 2
  let Ψ : (Fin 4 → I) → (Fin 4 → ℝ) → ℝ := fun i t => if t 1 < t 0 ∧ t 3 < t 2 then Φ i t else 0
  let T : Fin 4 → Equiv.Perm (Fin 4) := ![1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 2 3]
  have hT : ∀ a i t, Φ (i ∘ T a) (t ∘ T a) = Φ i t := by
    intro a i t
    fin_cases a
    · rfl
    · exact h01 i t
    · exact h23 i t
    · exact (h23 (i ∘ Equiv.swap 0 1) (t ∘ Equiv.swap 0 1)).trans (h01 i t)
  have h1 : ∀ i, ∀ᵐ t ∂(volume.restrict (cube β 4)), Φ i t = ∑ a, Ψ (i ∘ T a) (t ∘ T a) := by
    intro i
    filter_upwards [ae_restrict_of_ae (ae_injective 4)] with t ht
    have n01 : t 0 ≠ t 1 := fun h => absurd (ht h) (by decide)
    have n23 : t 2 ≠ t 3 := fun h => absurd (ht h) (by decide)
    simp only [Ψ, hT]
    have v : ∀ a, (t ∘ T a) 0 = t (T a 0) ∧ (t ∘ T a) 1 = t (T a 1) ∧ (t ∘ T a) 2 = t (T a 2) ∧ (t ∘ T a) 3 = t (T a 3) :=
      fun a => ⟨rfl, rfl, rfl, rfl⟩
    simp only [v]
    rw [Fin.sum_univ_four]
    have w0 : T 0 0 = 0 ∧ T 0 1 = 1 ∧ T 0 2 = 2 ∧ T 0 3 = 3 := by decide
    have w1 : T 1 0 = 1 ∧ T 1 1 = 0 ∧ T 1 2 = 2 ∧ T 1 3 = 3 := by decide
    have w2 : T 2 0 = 0 ∧ T 2 1 = 1 ∧ T 2 2 = 3 ∧ T 2 3 = 2 := by decide
    have w3 : T 3 0 = 1 ∧ T 3 1 = 0 ∧ T 3 2 = 3 ∧ T 3 3 = 2 := by decide
    rw [w0.1, w0.2.1, w0.2.2.1, w0.2.2.2, w1.1, w1.2.1, w1.2.2.1, w1.2.2.2, w2.1, w2.2.1, w2.2.2.1, w2.2.2.2,
      w3.1, w3.2.1, w3.2.2.1, w3.2.2.2]
    rcases lt_or_gt_of_ne n01 with h | h <;> rcases lt_or_gt_of_ne n23 with h' | h' <;> simp [h, h', h.not_gt, h'.not_gt]
  have hi : ∀ a i, Integrable (fun t => Ψ (i ∘ T a) (t ∘ T a)) (volume.restrict (cube β 4)) := by
    intro a i
    obtain ⟨e, he, hm⟩ := perm_preserving (β := β) (T a)
    have := (hm.integrable_comp_emb e.measurableEmbedding).2 (hint (i ∘ T a))
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp only [Function.comp_apply, he]; rfl
  have h2 : ∀ a i, ∫ t in cube β 4, Ψ (i ∘ T a) (t ∘ T a) = ∫ t in cube β 4, Ψ (i ∘ T a) t := by
    intro a i
    obtain ⟨e, he, hm⟩ := perm_preserving (β := β) (T a)
    rw [← hm.integral_comp' (g := fun t => Ψ (i ∘ T a) t)]
    simp only [he]
  have h3 : ∀ a, ∑ i : Fin 4 → I, ∫ t in cube β 4, Ψ (i ∘ T a) t = ∑ i, ∫ t in cube β 4, Ψ i t := fun a =>
    Equiv.sum_comp (Equiv.arrowCongr (T a).symm (Equiv.refl I)) fun i => ∫ t in cube β 4, Ψ i t
  have h4 : ∑ i, ∫ t in cube β 4, Φ i t = 4 * ∑ i, ∫ t in cube β 4, Ψ i t := by
    calc _ = ∑ i, ∑ a, ∫ t in cube β 4, Ψ (i ∘ T a) (t ∘ T a) := sum_congr rfl fun i _ => by
          rw [integral_congr_ae (h1 i), integral_finsetSum _ fun a _ => hi a i]
      _ = ∑ a : Fin 4, ∑ i, ∫ t in cube β 4, Ψ i t := by
          rw [sum_comm]
          exact sum_congr rfl fun a _ => (sum_congr rfl fun i _ => h2 a i).trans (h3 a)
      _ = _ := by simp
  rw [h4]; simp only [Ψ]; ring

end Cube

end GD
