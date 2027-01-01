/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# The lowest eigenvalue of a symmetric operator

`K` is a symmetric operator that maps a finite-dimensional subspace `V ≠ 0` to itself. Its quadratic form `⟨f, K f⟩` has a minimum `e` on the unit
vectors of `V`, and every vector of `V` at which the minimum is attained is an eigenvector for the eigenvalue `e`.
-/

namespace BoseHubbard
open scoped ComplexConjugate InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `K` is symmetric and maps the finite-dimensional subspace `V` to itself. -/
structure Inv (K : Module.End ℂ E) (V : Submodule ℂ E) : Prop where
  sym : ∀ f g, ⟪K f, g⟫_ℂ = ⟪f, K g⟫_ℂ
  inv : ∀ f ∈ V, K f ∈ V
  fin : FiniteDimensional ℂ V

/-- The energy `⟨f, K f⟩`. -/
noncomputable def en (K : Module.End ℂ E) (f : E) : ℝ := (⟪f, K f⟫_ℂ).re

theorem en_add_smul {K : Module.End ℂ E} (sym : ∀ f g, ⟪K f, g⟫_ℂ = ⟪f, K g⟫_ℂ) (f g : E) (t : ℝ) :
    en K (f + (t : ℂ) • g) = en K f + 2 * t * (⟪g, K f⟫_ℂ).re + t ^ 2 * en K g := by
  have h : (⟪f, K g⟫_ℂ).re = (⟪g, K f⟫_ℂ).re := by
    rw [← sym, ← inner_conj_symm, Complex.conj_re]
  simp only [en, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.add_re,
    Complex.conj_ofReal, Complex.re_ofReal_mul, h]
  ring

theorem normsq_add_smul (f g : E) (t : ℝ) :
    ‖f + (t : ℂ) • g‖ ^ 2 = ‖f‖ ^ 2 + 2 * t * (⟪g, f⟫_ℂ).re + t ^ 2 * ‖g‖ ^ 2 := by
  have h := en_add_smul (K := (1 : Module.End ℂ E)) (fun _ _ => rfl) f g t
  have e : ∀ x : E, en (1 : Module.End ℂ E) x = ‖x‖ ^ 2 := fun x => by
    rw [en, Module.End.one_apply, inner_self_eq_norm_sq_to_K]
    norm_cast
  simpa only [e, Module.End.one_apply] using h

theorem en_eig {K : Module.End ℂ E} {e : ℝ} {f : E} (h : K f = (e : ℂ) • f) : en K f = e * ‖f‖ ^ 2 := by
  rw [en, h, inner_smul_right, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]
  norm_cast

variable {K : Module.End ℂ E} {V : Submodule ℂ E}

/-- A minimiser of the energy is an eigenvector. -/
theorem Inv.eig_of_min (h : Inv K V) {e : ℝ} (hpos : ∀ f ∈ V, e * ‖f‖ ^ 2 ≤ en K f) {f : E} (hf : f ∈ V)
    (hm : en K f ≤ e * ‖f‖ ^ 2) : K f = (e : ℂ) • f := by
  set g := K f - (e : ℂ) • f with hg
  have hgV : g ∈ V := V.sub_mem (h.inv f hf) (V.smul_mem _ hf)
  have h1 : (⟪g, K f⟫_ℂ).re - e * (⟪g, f⟫_ℂ).re = ‖g‖ ^ 2 := by
    have : (⟪g, g⟫_ℂ).re = (⟪g, K f⟫_ℂ).re - e * (⟪g, f⟫_ℂ).re := by
      conv_lhs => rw [hg, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul, ← hg]
    rw [← this, inner_self_eq_norm_sq_to_K]; norm_cast
  have h2 : ∀ t : ℝ, 0 ≤ (en K g - e * ‖g‖ ^ 2) * (t * t) + (2 * ‖g‖ ^ 2) * t + 0 := by
    intro t
    have h3 := hpos (f + (t : ℂ) • g) (V.add_mem hf (V.smul_mem _ hgV))
    rw [en_add_smul h.sym, normsq_add_smul] at h3
    linear_combination h3 + hm + 2 * t * h1
  have h4 := discrim_le_zero h2
  rw [discrim] at h4
  have h5 : ‖g‖ ^ 2 = 0 := by nlinarith [sq_nonneg (‖g‖ ^ 2)]
  have h6 : g = 0 := by simpa using h5
  exact sub_eq_zero.mp h6

theorem Inv.exists_min (h : Inv K V) (hV : ∃ f ∈ V, f ≠ 0) :
    ∃ e : ℝ, (∃ f ∈ V, f ≠ 0 ∧ K f = (e : ℂ) • f) ∧ ∀ g ∈ V, e * ‖g‖ ^ 2 ≤ en K g := by
  haveI := h.fin
  let K' : V →ₗ[ℂ] V := K.restrict h.inv
  have hc : Continuous fun x : V => en K (x : E) := by
    have h1 : Continuous K' := K'.continuous_of_finiteDimensional
    exact Complex.continuous_re.comp (Continuous.inner continuous_subtype_val (continuous_subtype_val.comp h1))
  haveI : ProperSpace V := FiniteDimensional.proper ℂ V
  obtain ⟨f0, hf0, hf1⟩ := hV
  have hne : (Metric.sphere (0 : V) 1).Nonempty := by
    refine ⟨((‖f0‖⁻¹ : ℝ) : ℂ) • ⟨f0, hf0⟩, ?_⟩
    have h2 : ‖f0‖ ≠ 0 := norm_ne_zero_iff.mpr hf1
    have h3 : ‖(⟨f0, hf0⟩ : V)‖ = ‖f0‖ := rfl
    rw [mem_sphere_zero_iff_norm, norm_smul, h3]; simp [h2]
  obtain ⟨f, hf, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn hne hc.continuousOn
  have hf' : ‖(f : E)‖ = 1 := by simpa using hf
  have hb : ∀ g ∈ V, en K (f : E) * ‖g‖ ^ 2 ≤ en K g := by
    intro g hg
    by_cases h0 : g = 0
    · subst h0; simp [en]
    · have hn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr h0
      have h1 := hmin (a := ((‖g‖⁻¹ : ℝ) : ℂ) • (⟨g, hg⟩ : V)) (by
        rw [mem_sphere_zero_iff_norm, norm_smul]
        have : ‖(⟨g, hg⟩ : V)‖ = ‖g‖ := rfl
        rw [this]; simp [hn])
      have h2 : en K (((‖g‖⁻¹ : ℝ) : ℂ) • g) = (‖g‖⁻¹) ^ 2 * en K g := by
        have := en_add_smul h.sym 0 g (‖g‖⁻¹)
        simpa [en] using this
      have h3 : en K (f : E) ≤ (‖g‖⁻¹) ^ 2 * en K g := h2 ▸ h1
      calc en K (f : E) * ‖g‖ ^ 2 ≤ (‖g‖⁻¹) ^ 2 * en K g * ‖g‖ ^ 2 := by gcongr
        _ = en K g := by field_simp
  refine ⟨en K (f : E), ⟨f, f.2, fun e => ?_, h.eig_of_min hb f.2 (by rw [hf']; simp)⟩, hb⟩
  rw [e] at hf'; simp at hf'

/-- The lowest eigenvalue of `K` on `V`. -/
noncomputable def low (K : Module.End ℂ E) (V : Submodule ℂ E) : ℝ :=
  sInf {e : ℝ | ∃ f ∈ V, f ≠ 0 ∧ K f = (e : ℂ) • f}

theorem Inv.low_spec (h : Inv K V) (hV : ∃ f ∈ V, f ≠ 0) :
    IsLeast {e : ℝ | ∃ f ∈ V, f ≠ 0 ∧ K f = (e : ℂ) • f} (low K V) ∧ ∀ g ∈ V, low K V * ‖g‖ ^ 2 ≤ en K g := by
  obtain ⟨e, he, hb⟩ := h.exists_min hV
  have hl : IsLeast {e : ℝ | ∃ f ∈ V, f ≠ 0 ∧ K f = (e : ℂ) • f} e := by
    refine ⟨he, fun e' ⟨f, hf, h0, h1⟩ => ?_⟩
    have h2 := hb f hf
    rw [en_eig h1] at h2
    exact le_of_mul_le_mul_right h2 (by positivity)
  rw [low, hl.csInf_eq]; exact ⟨hl, hb⟩

end BoseHubbard
