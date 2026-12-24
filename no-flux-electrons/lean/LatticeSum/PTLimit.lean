/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Two facts of one-variable calculus

* `expfam_deriv`, `expfam_deriv2`: for `Z ζ = ∑ a_s e^{ζ F_s}` with `a_s > 0` the first derivative of `log Z` is the mean of `F`, the second its variance.
* `gap_limit`: this replaces Lemma 2.2 and the choice of subsequences in the paper. Let `p k → P` pointwise, `m k = (p k)'` with values in `[0,1]`,
  `(m k)' = V k * v k`, `V k → ∞`, and `m - (m² + v) ≤ K` for all large `k` and all `ζ`. If `θ` is the right derivative of `P` at `0`, then `θ - θ² ≤ K`.
-/

open Finset Filter Topology

namespace Potts

section expfam
variable {A : Type*} [Fintype A] (a F : A → ℝ)

noncomputable def eZ (ζ : ℝ) : ℝ := ∑ s, a s * Real.exp (ζ * F s)
noncomputable def eM (G : A → ℝ) (ζ : ℝ) : ℝ := (∑ s, a s * Real.exp (ζ * F s) * G s) / eZ a F ζ

theorem eZ_pos [Nonempty A] (ha : ∀ s, 0 < a s) (ζ : ℝ) : 0 < eZ a F ζ :=
  sum_pos (fun s _ => mul_pos (ha s) (Real.exp_pos _)) univ_nonempty

theorem sum_deriv (G : A → ℝ) (ζ : ℝ) :
    HasDerivAt (fun ζ => ∑ s, a s * Real.exp (ζ * F s) * G s) (∑ s, a s * Real.exp (ζ * F s) * (F s * G s)) ζ := by
  refine HasDerivAt.fun_sum fun s _ => ?_
  have h := ((((hasDerivAt_id ζ).mul_const (F s)).exp).const_mul (a s)).mul_const (G s)
  refine h.congr_deriv ?_
  simp only [id]; ring

theorem eZ_deriv (ζ : ℝ) : HasDerivAt (eZ a F) (∑ s, a s * Real.exp (ζ * F s) * F s) ζ := by
  have h := sum_deriv a F (fun _ => 1) ζ
  simp only [mul_one] at h
  exact h

theorem expfam_deriv [Nonempty A] (ha : ∀ s, 0 < a s) (ζ : ℝ) : HasDerivAt (fun ζ => Real.log (eZ a F ζ)) (eM a F F ζ) ζ :=
  (eZ_deriv a F ζ).log (eZ_pos a F ha ζ).ne'

theorem expfam_deriv2 [Nonempty A] (ha : ∀ s, 0 < a s) (ζ : ℝ) :
    HasDerivAt (eM a F F) (eM a F (fun s => F s ^ 2) ζ - eM a F F ζ ^ 2) ζ := by
  have hZ := (eZ_pos a F ha ζ).ne'
  refine ((sum_deriv a F F ζ).div (eZ_deriv a F ζ) hZ).congr_deriv ?_
  simp only [eM, sq]
  field_simp
end expfam

/-- See the head of the file. -/
theorem gap_limit {p m v : ℕ → ℝ → ℝ} {V : ℕ → ℝ} {P : ℝ → ℝ} {θ K : ℝ}
    (hd : ∀ k ζ, HasDerivAt (p k) (m k ζ) ζ) (hm : ∀ k ζ, HasDerivAt (m k) (V k * v k ζ) ζ)
    (h0 : ∀ k ζ, 0 ≤ m k ζ) (h1 : ∀ k ζ, m k ζ ≤ 1) (hv : ∀ k ζ, 0 ≤ v k ζ) (hV0 : ∀ k, 0 < V k) (hV : Tendsto V atTop atTop)
    (hineq : ∀ᶠ k in atTop, ∀ ζ, m k ζ - (m k ζ ^ 2 + v k ζ) ≤ K)
    (hP : ∀ ζ, Tendsto (fun k => p k ζ) atTop (𝓝 (P ζ)))
    (hθ : Tendsto (fun ζ => (P ζ - P 0) / ζ) (𝓝[>] 0) (𝓝 θ)) : θ - θ ^ 2 ≤ K := by
  have mvt : ∀ k {x y : ℝ}, x < y → ∃ c ∈ Set.Ioo x y, m k c = (p k y - p k x) / (y - x) := fun k x y hxy =>
    exists_hasDerivAt_eq_slope (p k) (m k) hxy (fun z _ => (hd k z).continuousAt.continuousWithinAt) fun z _ => hd k z
  have mvt2 : ∀ k {x y : ℝ}, x < y → ∃ c ∈ Set.Ioo x y, V k * v k c = (m k y - m k x) / (y - x) := fun k x y hxy =>
    exists_hasDerivAt_eq_slope (m k) (fun z => V k * v k z) hxy (fun z _ => (hm k z).continuousAt.continuousWithinAt) fun z _ => hm k z
  have mono : ∀ k, Monotone (m k) := fun k =>
    monotone_of_hasDerivAt_nonneg (hm k) fun z => mul_nonneg (hV0 k).le (hv k z)
  have lip : ∀ {x y : ℝ}, x < y → 0 ≤ P y - P x ∧ P y - P x ≤ y - x := by
    intro x y hxy
    have hk : ∀ k, 0 ≤ p k y - p k x ∧ p k y - p k x ≤ y - x := fun k => by
      obtain ⟨c, _, hc⟩ := mvt k hxy
      have hyx : 0 < y - x := sub_pos.2 hxy
      have e : p k y - p k x = m k c * (y - x) := by rw [hc, div_mul_cancel₀ _ hyx.ne']
      rw [e]; exact ⟨mul_nonneg (h0 k c) hyx.le, by nlinarith [h1 k c]⟩
    have ht := (hP y).sub (hP x)
    exact ⟨ge_of_tendsto' ht fun k => (hk k).1, le_of_tendsto' ht fun k => (hk k).2⟩
  have hθ0 : 0 ≤ θ := ge_of_tendsto hθ (by
    filter_upwards [self_mem_nhdsWithin] with ζ hζ using div_nonneg (lip hζ).1 (le_of_lt hζ))
  have hθ1 : θ ≤ 1 := le_of_tendsto hθ (by
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    have hζ' : 0 < ζ := hζ
    rw [div_le_one hζ']; simpa using (lip hζ).2)
  refine le_of_forall_pos_le_add fun ε' hε' => ?_
  obtain ⟨ε, hε, hεε⟩ : ∃ ε > 0, 4 * ε ≤ ε' := ⟨ε' / 4, by linarith, by linarith⟩
  -- all slopes on `(0, r]` are close to `θ`
  have hs : ∀ᶠ ζ in 𝓝[>] (0 : ℝ), θ - ε < (P ζ - P 0) / ζ ∧ (P ζ - P 0) / ζ < θ + ε :=
    (hθ.eventually (lt_mem_nhds (by linarith))).and (hθ.eventually (gt_mem_nhds (by linarith)))
  obtain ⟨r', hr', hball⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hs
  have hr0 : (0 : ℝ) < r' := hr'
  obtain ⟨δ, hδ0, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ ε := ⟨min 1 ε, lt_min one_pos hε, min_le_left _ _, min_le_right _ _⟩
  set b := δ * r' with hb
  have hb0 : 0 < b := mul_pos hδ0 hr0
  have hbr : b ≤ r' := by nlinarith
  set a := b / 2 with ha
  have ha0 : 0 < a := by positivity
  have hab : a < b := by linarith
  have sa := (hball ⟨ha0, by linarith⟩ : θ - ε < (P a - P 0) / a ∧ _).1
  have sr := (hball ⟨hr0, le_refl _⟩ : _ ∧ (P r' - P 0) / r' < θ + ε).2
  have su : (P (b + r') - P b) / r' < θ + 2 * ε := by
    rw [div_lt_iff₀ hr0] at sr ⊢
    have l1 := (lip (show r' < b + r' by linarith)).2
    have l2 := (lip hb0).1
    have : b ≤ ε * r' := by rw [hb]; exact mul_le_mul_of_nonneg_right hδε hr0.le
    nlinarith
  have t1 : Tendsto (fun k => (p k a - p k 0) / a) atTop (𝓝 ((P a - P 0) / a)) := ((hP a).sub (hP 0)).div_const a
  have t2 : Tendsto (fun k => (p k (b + r') - p k b) / r') atTop (𝓝 ((P (b + r') - P b) / r')) := ((hP _).sub (hP _)).div_const _
  have t3 : ∀ᶠ k in atTop, 1 / (ε * (b - a)) ≤ V k := hV.eventually_ge_atTop _
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ :=
    ((t1.eventually (lt_mem_nhds sa)).and ((t2.eventually (gt_mem_nhds su)).and (t3.and hineq))).exists
  obtain ⟨ζ, hζ, hvζ⟩ := mvt2 k hab
  have hba : 0 < b - a := by linarith
  have v1 : v k ζ ≤ ε := by
    have e1 : V k * v k ζ * (b - a) ≤ 1 := by rw [hvζ, div_mul_cancel₀ _ hba.ne']; linarith [h0 k a, h1 k b]
    rw [div_le_iff₀ (by positivity)] at hk3
    by_contra hlt; push Not at hlt
    have : 1 < V k * v k ζ * (b - a) := by
      have := mul_lt_mul_of_pos_left hlt (mul_pos (hV0 k) hba)
      nlinarith
    linarith
  have m1 : θ - ε ≤ m k ζ := by
    obtain ⟨c, hc, hc'⟩ := mvt k ha0
    rw [sub_zero] at hc'
    have := mono k (hc.2.le.trans hζ.1.le)
    linarith
  have m2 : m k ζ ≤ θ + 2 * ε := by
    obtain ⟨c, hc, hc'⟩ := mvt k (show b < b + r' by linarith)
    rw [add_sub_cancel_left] at hc'
    have := mono k (hζ.2.le.trans hc.1.le)
    linarith
  have f := hk4 ζ
  have x0 := h0 k ζ
  have x1 := h1 k ζ
  nlinarith

end Potts
