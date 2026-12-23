import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-!
# Continuous time, part 2: sums over slices are integrals of step functions

Time `t ∈ (0, β]` lies in the slice `cell β N t = ⌊(β - t)/β (N+1)⌋` of `N + 1` slices, counted from the left end of the
product (late times).  `riemann`: bounded sums over `k` slices, with convergence at almost every `t`, converge to integrals.
-/

open Filter Topology MeasureTheory Finset

noncomputable section

namespace GD

/-- The cube `(0, β]^k`. -/
def cube (β : ℝ) (k : ℕ) : Set (Fin k → ℝ) := Set.univ.pi fun _ => Set.Ioc 0 β

/-- The slice of the time `t`, counted from late times. -/
def cell (β : ℝ) (N : ℕ) (t : ℝ) : Fin (N + 1) := ⟨min ⌊(β - t) / β * (N + 1)⌋₊ N, by omega⟩

theorem measurable_cell (β : ℝ) (N : ℕ) : Measurable (cell β N) := by
  have h : Measurable fun j : ℕ => (⟨min j N, by omega⟩ : Fin (N + 1)) := measurable_from_top
  exact h.comp (Nat.measurable_floor.comp (by fun_prop))

variable {β : ℝ} (hβ : 0 < β)
include hβ

theorem cell_val (N : ℕ) {t : ℝ} (ht : t ∈ Set.Ioc 0 β) : (cell β N t : ℕ) = ⌊(β - t) / β * (N + 1)⌋₊ := by
  have h0 : 0 ≤ (β - t) / β * (N + 1) := by have := ht.2; have : 0 ≤ β - t := by linarith
                                            positivity
  have h1 : (β - t) / β * (N + 1) < ((N + 1 : ℕ) : ℝ) := by
    have : (β - t) / β < 1 := by rw [div_lt_one hβ]; linarith [ht.1]
    push_cast
    nlinarith [(by positivity : (0 : ℝ) < (N : ℝ) + 1)]
  have h2 := (Nat.floor_lt h0).2 h1
  show min _ N = _
  omega

theorem cell_preimage (N : ℕ) (m : Fin (N + 1)) :
    cell β N ⁻¹' {m} ∩ Set.Ioc 0 β = Set.Ioc (β - (m + 1) * (β / (N + 1))) (β - m * (β / (N + 1))) := by
  have hM : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hm : ((m : ℕ) : ℝ) + 1 ≤ N + 1 := by have := m.2; exact_mod_cast this
  have hd : 0 < β / (N + 1) := by positivity
  have hdM : (N + 1) * (β / (N + 1)) = β := by field_simp
  have key : ∀ t : ℝ, (β - t) / β * (N + 1) = (β - t) / (β / (N + 1)) := fun t => by field_simp
  ext t
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : (cell β N t : ℕ) = m := congrArg Fin.val h1
    rw [cell_val hβ N h2, key, Nat.floor_eq_iff (div_nonneg (by linarith [h2.2]) hd.le), le_div_iff₀ hd, div_lt_iff₀ hd] at h3
    exact ⟨by linarith [h3.2], by linarith [h3.1]⟩
  · rintro ⟨h1, h2⟩
    have h0 : 0 ≤ (m : ℝ) * (β / (N + 1)) := by positivity
    have h4 : ((m : ℝ) + 1) * (β / (N + 1)) ≤ β := by nlinarith
    have ht : t ∈ Set.Ioc 0 β := ⟨by linarith, by linarith⟩
    refine ⟨?_, ht⟩
    apply Fin.ext
    rw [cell_val hβ N ht, key, Nat.floor_eq_iff (div_nonneg (by linarith) hd.le), le_div_iff₀ hd, div_lt_iff₀ hd]
    exact ⟨by linarith, by linarith⟩

theorem cell_volume (N : ℕ) (m : Fin (N + 1)) :
    (volume.restrict (Set.Ioc 0 β)).map (cell β N) {m} = ENNReal.ofReal (β / (N + 1)) := by
  rw [Measure.map_apply (measurable_cell β N) (measurableSet_singleton m),
    Measure.restrict_apply (measurable_cell β N (measurableSet_singleton m)), cell_preimage hβ, Real.volume_Ioc]
  congr 1; ring

omit hβ in
theorem volume_cube (k : ℕ) :
    (volume : Measure (Fin k → ℝ)).restrict (cube β k) = Measure.pi fun _ => volume.restrict (Set.Ioc 0 β) := by
  rw [volume_pi, cube, Measure.restrict_pi_pi]

/-- A sum over `k` slices is the integral of a step function. -/
theorem step_sum (k N : ℕ) (F : (Fin k → Fin (N + 1)) → ℝ) :
    ∫ t in cube β k, F (fun j => cell β N (t j)) = ∑ m, (β / (N + 1)) ^ k * F m := by
  have hc := measurable_cell β N
  have hφ : Measurable fun t : Fin k → ℝ => fun j => cell β N (t j) :=
    Measurable.of_eval fun j => hc.comp (measurable_pi_apply j)
  have hmap : (Measure.pi fun _ : Fin k => volume.restrict (Set.Ioc 0 β)).map (fun t j => cell β N (t j))
      = Measure.pi fun _ : Fin k => (volume.restrict (Set.Ioc 0 β)).map (cell β N) :=
    Measure.pi_map_pi fun _ => hc.aemeasurable
  rw [volume_cube, ← integral_map (φ := fun (t : Fin k → ℝ) j => cell β N (t j)) hφ.aemeasurable
    (measurable_of_finite F).aestronglyMeasurable, hmap, integral_fintype (Integrable.of_finite)]
  refine sum_congr rfl fun m _ => ?_
  rw [Measure.real, Measure.pi_singleton]
  simp only [cell_volume hβ, prod_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]

/-- **Riemann sums over slices converge to integrals** (dominated convergence for step functions). -/
theorem riemann {k : ℕ} (F : ∀ N, (Fin k → Fin (N + 1)) → ℝ) (L : (Fin k → ℝ) → ℝ) (C : ℝ)
    (hC : ∀ᶠ N in atTop, ∀ m, |F N m| ≤ C)
    (hL : ∀ᵐ t ∂(volume.restrict (cube β k)), Tendsto (fun N => F N fun j => cell β N (t j)) atTop (𝓝 (L t))) :
    Tendsto (fun N => ∑ m, (β / (N + 1)) ^ k * F N m) atTop (𝓝 (∫ t in cube β k, L t)) := by
  have : IsFiniteMeasure ((volume : Measure (Fin k → ℝ)).restrict (cube β k)) := by
    rw [volume_cube]; infer_instance
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (cube β k))
    (F := fun N t => F N fun j => cell β N (t j)) (f := L) (l := atTop) (fun _ => C)
    (Eventually.of_forall fun N => ((measurable_of_finite (F N)).comp
      (Measurable.of_eval fun j => (measurable_cell β N).comp (measurable_pi_apply j))).aestronglyMeasurable)
    (hC.mono fun N h => Eventually.of_forall fun t => h _) (integrable_const C) hL
  refine h.congr fun N => step_sum hβ k N (F N)

/-- Number of slices to the left of `t`, times the length of a slice. -/
theorem tendsto_cell {t : ℝ} (ht : t ∈ Set.Ioc 0 β) :
    Tendsto (fun N : ℕ => ((cell β N t : ℕ) : ℝ) * (β / (N + 1))) atTop (𝓝 (β - t)) := by
  have h0 : 0 ≤ (β - t) / β := div_nonneg (by linarith [ht.2]) hβ.le
  have h1 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) h0).comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h2 := h1.mul_const β
  rw [div_mul_cancel₀ _ hβ.ne'] at h2
  refine h2.congr fun N => ?_
  simp only [Function.comp]
  rw [cell_val hβ N ht]; ring

omit hβ

/-- Almost every point of `ℝ^k` has distinct coordinates. -/
theorem ae_injective (k : ℕ) : ∀ᵐ t : Fin k → ℝ, Function.Injective t := by
  have h : ∀ i j : Fin k, ∀ᵐ t : Fin k → ℝ, t i = t j → i = j := by
    intro i j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    · let V : Submodule ℝ (Fin k → ℝ) := LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i
        - LinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j)
      have hV : V ≠ ⊤ := by
        intro h
        have h1 : (Pi.single i 1 : Fin k → ℝ) ∈ V := h ▸ Submodule.mem_top
        simp [V, LinearMap.mem_ker, Ne.symm hij] at h1
      have h0 := Measure.addHaar_submodule (volume : Measure (Fin k → ℝ)) V hV
      rw [ae_iff]
      refine measure_mono_null (fun t ht => ?_) h0
      simp only [Set.mem_ofPred_eq, Classical.not_imp] at ht
      simp [V, LinearMap.mem_ker, ht.1]
  have h' := ae_all_iff.2 fun i => ae_all_iff.2 (h i)
  exact h'.mono fun t ht i j hij => ht i j hij

/-- A property of almost every pair holds for the pair `(t a, t b)`, `a ≠ b`, for almost every `t`. -/
theorem ae_pair {k : ℕ} {a b : Fin k} (hab : a ≠ b) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (h : ∀ᵐ p : ℝ × ℝ, p ∈ s) :
    ∀ᵐ t : Fin k → ℝ, (t a, t b) ∈ s := by
  let L : (Fin k → ℝ) →ₗ[ℝ] ℝ × ℝ := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) a).prod
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) b)
  have hL : Function.Surjective L := by
    rintro ⟨x, y⟩
    refine ⟨fun j => if j = a then x else y, ?_⟩
    simp [L, hab.symm]
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  exact (ae_comp_linearMap_mem_iff L volume volume hL hs).2 h

end GD
