/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Product
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The link with the spins

The mean of a product of spins in the plane rotator model on a finite graph is the ratio `Z_s / Z_0` of the sums over currents: expand the
exponential and integrate over the angles. -/

set_option linter.unusedSectionVars false

open Finset MeasureTheory
open scoped Classical Nat

namespace RotatorCurrents

noncomputable section

variable {V E₀ : Type*} [Fintype V] [Fintype E₀] (src tgt : E₀ → V) (b : E₀ → ℝ)

/-- The angles, uniform on `(0, 2π]` at each vertex, total mass `(2π)^|V|`. -/
def angles (V : Type*) [Fintype V] : Measure (V → ℝ) := Measure.pi fun _ => volume.restrict (Set.Ioc 0 (2 * Real.pi))

instance : IsFiniteMeasure (angles V) := by unfold angles; infer_instance

/-- The spin integral: weight `exp (∑ b_e cos (θ_src - θ_tgt))`, observable `∏ exp (i s_v θ_v)`. -/
def spinZ (s : V → ℤ) : ℂ :=
  ∫ θ, ((Real.exp (∑ e, b e * Real.cos (θ (src e) - θ (tgt e))) : ℝ) : ℂ) * Complex.exp (Complex.I * ∑ v, (s v : ℂ) * (θ v : ℂ)) ∂(angles V)

variable {src tgt b}

lemma one_angle (k : ℤ) : ∫ t in Set.Ioc 0 (2 * Real.pi), Complex.exp (Complex.I * ((k : ℂ) * (t : ℂ))) = if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    have : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    simp [this]
  · rw [← intervalIntegral.integral_of_le (by positivity)]
    have h1 : ∀ t : ℝ, Complex.I * ((k : ℂ) * (t : ℂ)) = (Complex.I * k) * t := fun t => by ring
    simp only [h1]
    have hc : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hk)
    rw [integral_exp_mul_complex hc]
    have h2 : Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = k * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [h2, Complex.exp_int_mul_two_pi_mul_I]
    simp [hk]

lemma all_angles (k : V → ℤ) :
    ∫ θ, Complex.exp (Complex.I * ∑ v, (k v : ℂ) * (θ v : ℂ)) ∂(angles V) = if k = 0 then ((2 * Real.pi : ℝ) : ℂ) ^ Fintype.card V else 0 := by
  have h1 : ∀ θ : V → ℝ, Complex.exp (Complex.I * ∑ v, (k v : ℂ) * (θ v : ℂ)) = ∏ v, Complex.exp (Complex.I * ((k v : ℂ) * (θ v : ℂ))) := fun θ => by
    rw [mul_sum, Complex.exp_sum]
  simp only [h1, angles]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun v (t : ℝ) => Complex.exp (Complex.I * ((k v : ℂ) * (t : ℂ))))]
  simp only [one_angle]
  by_cases hk : k = 0
  · subst hk; simp
  · obtain ⟨v, hv⟩ := Function.ne_iff.1 hk
    rw [ite_eq_right hk]
    exact prod_eq_zero (mem_univ v) (by simpa using hv)

/-- The divergence as a sum over the edges. -/
lemma angle_sum {n : ℕ} (f : Fin n → E₀) (a : Fin n → Bool) (θ : V → ℝ) :
    ∑ v, (div (posOf src tgt f) a v : ℂ) * (θ v : ℂ) = ∑ i, if a i then ((θ (tgt (f i)) : ℂ) - θ (src (f i))) else (θ (src (f i)) - θ (tgt (f i))) := by
  have h1 : ∀ v, (div (posOf src tgt f) a v : ℂ) * (θ v : ℂ)
      = ∑ h, if posOf src tgt f h = v then (sg a h : ℂ) * (θ (posOf src tgt f h) : ℂ) else 0 := fun v => by
    rw [div, sum_filter, Int.cast_sum, sum_mul]
    refine sum_congr rfl fun h _ => ?_
    split_ifs with H
    · rw [H]
    · simp
  rw [sum_congr rfl fun v _ => h1 v, sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  cases h : a i <;> simp [sg, out, posOf, h] <;> ring

/-- The power of the energy as a sum over multigraphs and orientations. -/
lemma energy_pow (n : ℕ) (θ : V → ℝ) :
    ((∑ e, b e * Real.cos (θ (src e) - θ (tgt e)) : ℝ) : ℂ) ^ n
      = ∑ f : Fin n → E₀, ∑ a : Fin n → Bool, ((∏ i, b (f i) / 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * ∑ v, (div (posOf src tgt f) a v : ℂ) * (θ v : ℂ))) := by
  have h1 : ((∑ e, b e * Real.cos (θ (src e) - θ (tgt e)) : ℝ) : ℂ)
      = ∑ e, ∑ t : Bool, ((b e / 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * if t then ((θ (tgt e) : ℂ) - θ (src e)) else (θ (src e) - θ (tgt e)))) := by
    push_cast
    refine sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_bool, Complex.cos]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [show -(Complex.I * ((θ (tgt e) : ℂ) - θ (src e))) = (θ (src e) - θ (tgt e)) * Complex.I by ring,
      show -(Complex.I * ((θ (src e) : ℂ) - θ (tgt e))) = -(θ (src e) - θ (tgt e)) * Complex.I by ring]
    ring
  rw [h1, Fintype.sum_pow]
  refine sum_congr rfl fun f _ => ?_
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [prod_mul_distrib, ← Complex.exp_sum, angle_sum, mul_sum, sum_neg_distrib]
  push_cast; rfl

/-- **The spin integral is the sum over currents**: `∫ exp(∑ b cos) ∏ exp(i s_v θ_v) dθ = (2π)^|V| Z_s`. -/
theorem spin_integral (s : V → ℤ) : spinZ src tgt b s = ((2 * Real.pi : ℝ) : ℂ) ^ Fintype.card V * (Zc src tgt b s : ℂ) := by
  let X : (V → ℝ) → ℝ := fun θ => ∑ e, b e * Real.cos (θ (src e) - θ (tgt e))
  let u : (V → ℝ) → ℂ := fun θ => Complex.exp (Complex.I * ∑ v, (s v : ℂ) * (θ v : ℂ))
  let F : ℕ → (V → ℝ) → ℂ := fun n θ => (X θ : ℂ) ^ n / (n !) * u θ
  let C : ℕ → ℝ := fun n => (∑ e, |b e|) ^ n / (n !)
  have hu : ∀ θ, ‖u θ‖ = 1 := fun θ => by
    have : Complex.I * ∑ v, (s v : ℂ) * (θ v : ℂ) = ((∑ v, (s v : ℝ) * θ v : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [u]; rw [this, Complex.norm_exp_ofReal_mul_I]
  have hX : ∀ θ, |X θ| ≤ ∑ e, |b e| := fun θ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  have hF : ∀ n θ, ‖F n θ‖ ≤ C n := fun n θ => by
    simp only [F, C]
    rw [norm_mul, hu, mul_one, norm_div, norm_pow, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hX θ) n) (by positivity)
  have cX : Continuous X := by fun_prop
  have cu : Continuous u := by fun_prop
  have hI : ∀ n, Integrable (F n) (angles V) := fun n =>
    Integrable.of_bound (by fun_prop : Continuous (F n)).aestronglyMeasurable (C n) (ae_of_all _ (hF n))
  have hS : Summable fun n => ∫ θ, ‖F n θ‖ ∂(angles V) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun θ => norm_nonneg _) (fun n => ?_)
      ((Real.summable_pow_div_factorial (∑ e, |b e|)).mul_left ((angles V).real Set.univ))
    refine (integral_mono (hI n).norm (integrable_const (C n)) (hF n)).trans (le_of_eq ?_)
    rw [integral_const, smul_eq_mul]
  have h1 := (hasSum_integral_of_summable_integral_norm hI hS).tsum_eq
  have h2 : spinZ src tgt b s = ∫ θ, ∑' n, F n θ ∂(angles V) := by
    unfold spinZ
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp only [F, tsum_mul_right]
    congr 1
    rw [Complex.ofReal_exp, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have h3 : ∀ n, ∫ θ, F n θ ∂(angles V)
      = ((2 * Real.pi : ℝ) : ℂ) ^ Fintype.card V * ((∑ f : Fin n → E₀, wt b f * ((orient (posOf src tgt f) s).card : ℝ) : ℝ) : ℂ) := by
    intro n
    have e1 : ∀ θ, F n θ = ∑ f : Fin n → E₀, ∑ a : Fin n → Bool, ((wt b f : ℝ) : ℂ) *
        Complex.exp (Complex.I * ∑ v, ((s - div (posOf src tgt f) a) v : ℂ) * (θ v : ℂ)) := by
      intro θ
      simp only [F, X, u]
      rw [energy_pow, sum_div, sum_mul]
      refine sum_congr rfl fun f _ => ?_
      rw [Finset.sum_div, sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [wt, mul_div_right_comm, mul_assoc, ← Complex.exp_add]
      push_cast
      congr 2
      simp only [Pi.sub_apply, Int.cast_sub, sub_mul, sum_sub_distrib]
      ring
    have ci : ∀ (k : V → ℤ) (c : ℂ), Integrable (fun θ : V → ℝ => c * Complex.exp (Complex.I * ∑ v, (k v : ℂ) * (θ v : ℂ))) (angles V) := fun k c =>
      Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable ‖c‖ (ae_of_all _ fun θ => by
        have : Complex.I * ∑ v, (k v : ℂ) * (θ v : ℂ) = ((∑ v, (k v : ℝ) * θ v : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [norm_mul, this, Complex.norm_exp_ofReal_mul_I, mul_one])
    simp only [e1]
    rw [integral_finsetSum _ fun f _ => integrable_finsetSum _ fun a _ => ci _ _]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [integral_finsetSum _ fun a _ => ci _ _]
    simp only [integral_const_mul, all_angles]
    have e2 : ∀ a : Fin n → Bool, s - div (posOf src tgt f) a = 0 ↔ div (posOf src tgt f) a = s := fun a => by rw [sub_eq_zero, eq_comm]
    simp only [e2, mul_ite, mul_zero]
    have e3 : ∑ a : Fin n → Bool, (if div (posOf src tgt f) a = s then ((wt b f : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) ^ Fintype.card V else 0)
        = (((wt b f : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) ^ Fintype.card V) * ((orient (posOf src tgt f) s).card : ℂ) := by
      unfold orient; exact sum_ite_card _ _ _ _ _ _
    push_cast at e3 ⊢
    rw [e3]; ring
  rw [h2, ← h1, tsum_congr h3, tsum_mul_left, Zc, total, Complex.ofReal_tsum]

/-- `corr` is the mean of `∏ exp (i s_v θ_v)` in the plane rotator model. -/
theorem corr_eq_mean (s : V → ℤ) : ((corr src tgt b s : ℝ) : ℂ) = spinZ src tgt b s / spinZ src tgt b 0 := by
  rw [spin_integral, spin_integral, corr, Complex.ofReal_div, mul_div_mul_left]
  exact pow_ne_zero _ (by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0))

end

end RotatorCurrents
