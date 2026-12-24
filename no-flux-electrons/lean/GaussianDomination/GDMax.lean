import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Basic.Sign.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# the maximum argument

`B` is a finite set of bonds.  A reflection `p` has a set of crossing bonds and two maps `h ↦ h^l`, `h ↦ h^r`.
If `|h^l|^2 + |h^r|^2 = 2 (|h|^2 - |h_cross|^2)`, `q h ≤ (q h^l + q h^r)/2`, and every bond crosses some reflection,
then the quadratic form `q` is nonpositive.
-/

open Finset

namespace GD

/-- The maximum argument for a continuous function that is homogeneous of degree two. -/
theorem max_argument_of_continuous {B P : Type*} [Fintype B] (q : (B → ℝ) → ℝ)
    (hcont : Continuous q) (hhom : ∀ (c : ℝ) (h : B → ℝ), q (c • h) = c ^ 2 * q h)
    (cross : P → Finset B) (hl hr : P → (B → ℝ) → (B → ℝ))
    (hnorm : ∀ p h, ∑ b, hl p h b ^ 2 + ∑ b, hr p h b ^ 2
      = 2 * (∑ b, h b ^ 2 - ∑ b ∈ cross p, h b ^ 2))
    (hrefl : ∀ p h, q h ≤ (q (hl p h) + q (hr p h)) / 2)
    (hcov : ∀ b, ∃ p, b ∈ cross p) (h : B → ℝ) : q h ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have q0 : q 0 = 0 := by simpa using hhom 0 0
  have key : ∀ g : B → ℝ, q g ≠ 0 → 0 < ∑ b, g b ^ 2 := by
    intro g hg
    rcases (sum_nonneg (fun b _ => sq_nonneg (g b)) : 0 ≤ ∑ b, g b ^ 2).lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      apply hg
      have : g = 0 := by
        funext b
        have := (sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg (g b))).1 h1.symm b (mem_univ b)
        simpa using this
      rw [this, q0]
  let S : Set (B → ℝ) := {g | ∑ b, g b ^ 2 = 1}
  have hSc : IsCompact S := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_eq (by fun_prop) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : B → ℝ)) (r := 1)).subset ?_
      intro g hg
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro b
      have h1 : g b ^ 2 ≤ ∑ b, g b ^ 2 :=
        single_le_sum (f := fun b => g b ^ 2) (fun b _ => sq_nonneg (g b)) (mem_univ b)
      have h2 : ∑ b, g b ^ 2 = 1 := hg
      rw [Real.norm_eq_abs]
      exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have scale : ∀ g : B → ℝ, 0 < ∑ b, g b ^ 2 →
      ((√(∑ b, g b ^ 2))⁻¹ • g ∈ S ∧ q ((√(∑ b, g b ^ 2))⁻¹ • g) = q g / ∑ b, g b ^ 2) := by
    intro g hg
    have hs : ((√(∑ b, g b ^ 2))⁻¹) ^ 2 = (∑ b, g b ^ 2)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hg.le]
    constructor
    · show ∑ b, ((√(∑ b, g b ^ 2))⁻¹ • g) b ^ 2 = 1
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
      rw [hs]
      exact inv_mul_cancel₀ hg.ne'
    · rw [hhom, hs]; field_simp
  have hSne : S.Nonempty := ⟨_, (scale h (key h hpos.ne')).1⟩
  obtain ⟨h0, h0S, h0max⟩ := hSc.exists_isMaxOn hSne hcont.continuousOn
  have hm : 0 < q h0 := by
    have h1 := h0max (scale h (key h hpos.ne')).1
    have h2 : q ((√(∑ b, h b ^ 2))⁻¹ • h) ≤ q h0 := h1
    rw [(scale h (key h hpos.ne')).2] at h2
    exact lt_of_lt_of_le (div_pos hpos (key h hpos.ne')) h2
  have bound : ∀ g : B → ℝ, q g ≤ q h0 * ∑ b, g b ^ 2 := by
    intro g
    by_cases hg : q g = 0
    · rw [hg]; exact mul_nonneg hm.le (sum_nonneg (fun b _ => sq_nonneg (g b)))
    · have h1 := h0max (scale g (key g hg)).1
      have h2 : q ((√(∑ b, g b ^ 2))⁻¹ • g) ≤ q h0 := h1
      rw [(scale g (key g hg)).2, div_le_iff₀ (key g hg)] at h2
      exact h2
  have h0one : ∑ b, h0 b ^ 2 = 1 := h0S
  have hz : ∀ b, h0 b = 0 := by
    intro b
    obtain ⟨p, hp⟩ := hcov b
    have h1 := hrefl p h0
    have h2 := bound (hl p h0)
    have h3 := bound (hr p h0)
    have h4 := hnorm p h0
    rw [h0one] at h4
    have h5 : 0 ≤ ∑ b ∈ cross p, h0 b ^ 2 := sum_nonneg (fun b _ => sq_nonneg (h0 b))
    have h6 : q h0 * ∑ b ∈ cross p, h0 b ^ 2 ≤ 0 := by
      have : q h0 * ∑ b, hl p h0 b ^ 2 + q h0 * ∑ b, hr p h0 b ^ 2
          = q h0 * (2 * (1 - ∑ b ∈ cross p, h0 b ^ 2)) := by rw [← h4]; ring
      nlinarith
    have h7 : ∑ b ∈ cross p, h0 b ^ 2 = 0 := by
      apply le_antisymm _ h5
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hm hc]
    have := (sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg (h0 b))).1 h7 b hp
    simpa using this
  simp [hz] at h0one

/-- A quadratic form on a finite-dimensional function space is continuous. -/
theorem quadraticForm_continuous {B : Type*} [Fintype B] (q : QuadraticForm ℝ (B → ℝ)) :
    Continuous q := by
  let A := QuadraticMap.associated (R := ℝ) q
  let A' : (B → ℝ) →ₗ[ℝ] ((B → ℝ) →L[ℝ] ℝ) :=
    (LinearMap.toContinuousLinearMap : ((B → ℝ) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] _).toLinearMap ∘ₗ A
  have h1 : Continuous fun h : B → ℝ => A' h h :=
    A'.continuous_of_finiteDimensional.clm_apply continuous_id
  have h2 : (fun h : B → ℝ => A' h h) = q := by
    funext h
    exact QuadraticMap.associated_eq_self_apply ℝ q h
  rwa [h2] at h1

/-- The maximum argument for a quadratic form. -/
theorem max_argument {B P : Type*} [Fintype B] (q : QuadraticForm ℝ (B → ℝ))
    (cross : P → Finset B) (hl hr : P → (B → ℝ) → (B → ℝ))
    (hnorm : ∀ p h, ∑ b, hl p h b ^ 2 + ∑ b, hr p h b ^ 2
      = 2 * (∑ b, h b ^ 2 - ∑ b ∈ cross p, h b ^ 2))
    (hrefl : ∀ p h, q h ≤ (q (hl p h) + q (hr p h)) / 2)
    (hcov : ∀ b, ∃ p, b ∈ cross p) (h : B → ℝ) : q h ≤ 0 :=
  max_argument_of_continuous q (quadraticForm_continuous q)
    (fun c h => by rw [QuadraticMap.map_smul, smul_eq_mul, sq]) cross hl hr hnorm hrefl hcov h

/-- A reflection of the set of bonds: `side b = -1, 0, 1` for left, crossing, right; `θ` exchanges left and right;
`s b = ±1` is the change of orientation of the bond under the reflection. -/
structure Reflection (B : Type*) where
  side : B → SignType
  θ : B → B
  s : B → ℝ
  invol : ∀ b, θ (θ b) = b
  side_θ : ∀ b, side (θ b) = - side b
  s_sq : ∀ b, s b * s b = 1
  s_θ : ∀ b, s (θ b) = s b

namespace Reflection
variable {B : Type*} (R : Reflection B)

/-- Left half of `h` and its mirror image, zero on the crossing bonds. -/
def hl (h : B → ℝ) (b : B) : ℝ :=
  if R.side b = -1 then h b else if R.side b = 1 then R.s b * h (R.θ b) else 0

/-- Right half of `h` and its mirror image, zero on the crossing bonds. -/
def hr (h : B → ℝ) (b : B) : ℝ :=
  if R.side b = 1 then h b else if R.side b = -1 then R.s b * h (R.θ b) else 0

/-- The crossing bonds. -/
def cross [Fintype B] : Finset B := univ.filter fun b => R.side b = 0

theorem norm_identity [Fintype B] (h : B → ℝ) :
    ∑ b, R.hl h b ^ 2 + ∑ b, R.hr h b ^ 2 = 2 * (∑ b, h b ^ 2 - ∑ b ∈ R.cross, h b ^ 2) := by
  have e : ∀ F : B → ℝ, ∑ b, F (R.θ b) = ∑ b, F b := fun F =>
    Equiv.sum_comp (⟨R.θ, R.θ, R.invol, R.invol⟩ : B ≃ B) F
  have hs : ∀ b, R.s b ^ 2 = 1 := fun b => by rw [sq, R.s_sq]
  have tri : ∀ x : SignType, x = -1 ∨ x = 0 ∨ x = 1 := by decide
  have n1 : (1 : SignType) ≠ -1 := by decide
  have n2 : (-1 : SignType) ≠ 1 := by decide
  have n3 : (0 : SignType) ≠ -1 := by decide
  have n4 : (0 : SignType) ≠ 1 := by decide
  have n5 : (-1 : SignType) ≠ 0 := by decide
  have n6 : (1 : SignType) ≠ 0 := by decide
  have h1 : ∑ b, R.hl h b ^ 2 = ∑ b, (if R.side b = -1 then h b ^ 2 else 0)
      + ∑ b, (if R.side b = -1 then h b ^ 2 else 0) := by
    have hL := e (fun b => if R.side b = -1 then h b ^ 2 else 0)
    conv_rhs => enter [2]; rw [← hL]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    simp only [hl, R.side_θ, R.invol]
    rcases tri (R.side b) with hb | hb | hb <;> simp [hb, mul_pow, hs, n1, n2, n3, n4]
  have h2 : ∑ b, R.hr h b ^ 2 = ∑ b, (if R.side b = 1 then h b ^ 2 else 0)
      + ∑ b, (if R.side b = 1 then h b ^ 2 else 0) := by
    have hL := e (fun b => if R.side b = 1 then h b ^ 2 else 0)
    conv_rhs => enter [2]; rw [← hL]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    simp only [hr, R.side_θ, R.invol]
    rcases tri (R.side b) with hb | hb | hb <;> simp [hb, mul_pow, hs, n1, n2, n3, n4]
  have h3 : ∑ b, h b ^ 2 - ∑ b ∈ R.cross, h b ^ 2 = ∑ b, (if R.side b = -1 then h b ^ 2 else 0)
      + ∑ b, (if R.side b = 1 then h b ^ 2 else 0) := by
    rw [cross, sum_filter, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rcases tri (R.side b) with hb | hb | hb <;> simp [hb, n1, n2, n3, n4, n5, n6]
  rw [h1, h2, h3]; ring

end Reflection

/-- The maximum argument with concrete reflections of the set of bonds. -/
theorem max_argument_reflections {B P : Type*} [Fintype B] (q : QuadraticForm ℝ (B → ℝ))
    (R : P → Reflection B)
    (hrefl : ∀ p h, q h ≤ (q ((R p).hl h) + q ((R p).hr h)) / 2)
    (hcov : ∀ b, ∃ p, (R p).side b = 0) (h : B → ℝ) : q h ≤ 0 :=
  max_argument q (fun p => (R p).cross) (fun p => (R p).hl) (fun p => (R p).hr)
    (fun p => (R p).norm_identity) hrefl
    (fun b => (hcov b).imp fun p hp => by simp [Reflection.cross, hp]) h

end GD
