/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PT2Walk
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The one-dimensional heat kernel on the ring

`heat`: `∑_k exp(-t (2 - 2 cos(2π k/L))) ≤ 1 + 0.28518 L / √t` for `t ≥ 130` (`1/(2 √π) = 0.2821`). Near `0` the exponent is compared with
`(95/96)² (2π k/L)²` and the sum with the Gaussian integral; the rest is at most `exp(-0.24 t)` for each `k`.
-/

open Finset MeasureTheory

namespace Potts.LS

/-- Comparison with the integral. -/
theorem gauss_sum {s : ℝ} (hs : 0 < s) (N : ℕ) : ∑ m ∈ range N, Real.exp (-s * ((m : ℝ) + 1) ^ 2) ≤ √(Real.pi / s) / 2 := by
  have h1 : AntitoneOn (fun x : ℝ => Real.exp (-s * x ^ 2)) (Set.Icc (0 : ℝ) (0 + N)) := fun x hx y _ hxy =>
    Real.exp_le_exp.2 (by nlinarith [mul_le_mul hxy hxy hx.1 (hx.1.trans hxy), hs])
  have h2 := h1.sum_le_integral
  rw [intervalIntegral.integral_of_le (by simp)] at h2
  have h3 : ∫ x in Set.Ioc (0 : ℝ) (0 + N), Real.exp (-s * x ^ 2) ≤ ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x ^ 2) :=
    setIntegral_mono_set (integrable_exp_neg_mul_sq hs).integrableOn (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)
      (Filter.Eventually.of_forall fun x hx => hx.1)
  rw [integral_gaussian_Ioi] at h3
  refine le_trans (le_of_eq (sum_congr rfl fun m _ => ?_)) (h2.trans h3)
  push_cast; rw [zero_add]

section ring
variable {L : ℕ} [NeZero L]

theorem sum_val (g : ℕ → ℝ) : ∑ k : ZMod L, g k.val = ∑ v ∈ range L, g v :=
  sum_nbij' (fun k => k.val) (fun v => (v : ZMod L)) (fun k _ => mem_range.2 k.val_lt) (fun _ _ => mem_univ _)
    (fun k _ => ZMod.natCast_zmod_val k) (fun v hv => ZMod.val_cast_of_lt (mem_range.1 hv)) fun _ _ => rfl

theorem sum_dz {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) : ∑ k : ZMod L, f (dz k) ≤ f 0 + 2 * ∑ m ∈ range L, f (m + 1) := by
  have h1 : ∑ k : ZMod L, f (dz k) = ∑ v ∈ range L, f (min v (L - v)) := by
    rw [← sum_val fun v => f (min v (L - v))]
    exact sum_congr rfl fun k _ => by rw [dz, ZMod.valMinAbs_natAbs_eq_min]
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
  rw [h1, sum_range_succ', Nat.zero_min, add_comm]
  refine add_le_add_right ?_ _
  have h2 : ∀ v ∈ range l, f (min (v + 1) (l + 1 - (v + 1))) ≤ f (v + 1) + f (l - 1 - v + 1) := fun v hv => by
    have hv' := mem_range.1 hv
    rw [show l - 1 - v + 1 = l + 1 - (v + 1) by omega]
    rcases min_choice (v + 1) (l + 1 - (v + 1)) with h | h <;> rw [h]
    · linarith [hf (l + 1 - (v + 1))]
    · linarith [hf (v + 1)]
  refine (sum_le_sum h2).trans ?_
  rw [sum_add_distrib, sum_range_reflect (fun v => f (v + 1)) l, sum_range_succ]
  linarith [hf (l + 1)]

/-- Two lower bounds of `ε` in one dimension. -/
theorem ep1_low (k : ZMod L) : 4 * (95 / 96) ^ 2 * (Real.pi * dz k / L) ^ 2 ≤ ep1 k ∨ 24 / 100 ≤ ep1 k := by
  have hL : (0 : ℝ) < L := Lpos
  have hp := Real.pi_pos
  have h1 : (2 : ℝ) * dz k ≤ L := by exact_mod_cast rd_le k
  set y := Real.pi * dz k / L with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ Real.pi / 2 := by rw [hy, div_le_iff₀ hL]; nlinarith
  have h4 : ep1 k = 4 * Real.sin y ^ 2 := by
    rw [e1_rd, show 2 * Real.pi * dz k / L = 2 * y by rw [hy]; ring, Real.cos_two_mul, Real.cos_sq']; ring
  rw [h4]
  rcases le_total y (1 / 4) with h | h
  · left
    have h5 := Real.sin_ge_sub_cube hy0
    have h6 : 95 / 96 * y ≤ Real.sin y := by nlinarith [mul_nonneg hy0 (mul_nonneg (sub_nonneg.2 h) (add_nonneg hy0 (by norm_num : (0 : ℝ) ≤ 1 / 4)))]
    have h7 := mul_self_le_mul_self (by positivity) h6
    nlinarith
  · right
    have h5 := Real.sin_ge_sub_cube (x := 1 / 4) (by norm_num)
    have h6 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hy1 h
    have h7 : (95 / 384 : ℝ) ≤ Real.sin y := by linarith
    have h8 := mul_self_le_mul_self (by norm_num) h7
    nlinarith

/-- **The heat kernel on the ring.** -/
theorem heat {t : ℝ} (ht : 130 ≤ t) : ∑ k : ZMod L, Real.exp (-t * ep1 k) ≤ 1 + 28518 / 100000 * (L / √t) := by
  have hL : (0 : ℝ) < L := Lpos
  have hp := Real.pi_pos
  have ht0 : 0 < t := by linarith
  have hst : 0 < √t := Real.sqrt_pos.2 ht0
  have hsq := Real.sq_sqrt ht0.le
  set s := t * (4 * (95 / 96) ^ 2 * (Real.pi / L) ^ 2) with hs
  have hs0 : 0 < s := by positivity
  have h1 : ∀ k : ZMod L, Real.exp (-t * ep1 k) ≤ Real.exp (-s * (dz k : ℝ) ^ 2) + Real.exp (-(24 / 100 * t)) := fun k => by
    rcases ep1_low k with h | h
    · refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      have h2 := mul_le_mul_of_nonneg_left h ht0.le
      have h3 : t * (4 * (95 / 96) ^ 2 * (Real.pi * dz k / L) ^ 2) = s * (dz k : ℝ) ^ 2 := by rw [hs]; ring
      linarith
    · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 ?_)
      have h2 := mul_le_mul_of_nonneg_left h ht0.le
      linarith
  refine (sum_le_sum fun k _ => h1 k).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have h2 := sum_dz (L := L) (f := fun m => Real.exp (-s * (m : ℝ) ^ 2)) fun m => (Real.exp_pos _).le
  have h3 := gauss_sum hs0 L
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero] at h2
  have h4 : √(Real.pi / s) ≤ 28508 / 100000 * (L / √t) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e1 : (28508 / 100000 * ((L : ℝ) / √t)) ^ 2 = (28508 / 100000) ^ 2 * ((L : ℝ) ^ 2 / t) := by rw [mul_pow, div_pow (L : ℝ), hsq]
    rw [e1, hs, div_le_iff₀ (by positivity)]
    have e : (28508 / 100000 : ℝ) ^ 2 * ((L : ℝ) ^ 2 / t) * (t * (4 * (95 / 96) ^ 2 * (Real.pi / L) ^ 2)) = (28508 / 100000) ^ 2 * 4 * (95 / 96) ^ 2 * Real.pi * Real.pi := by
      field_simp
    rw [e]
    have := Real.pi_gt_d4
    nlinarith
  have h5 : Real.exp (-(24 / 100 * t)) ≤ 1 / 10000 * (1 / √t) := by
    have h6 := Real.pow_div_factorial_le_exp (24 / 100 * t) (by positivity) 5
    have h7 : √t ≤ t / 10 := by
      have h10 : 10 ≤ √t := by rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; exact Real.sqrt_le_sqrt (by linarith)
      nlinarith
    have h8 : t / 10 ≤ 1 / 10000 * Real.exp (24 / 100 * t) := by
      have h9 : (130 : ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) ht 4
      have h11 : (24 / 100 * t) ^ 5 / (Nat.factorial 5 : ℝ) = (24 / 100) ^ 5 / 120 * (t ^ 4 * t) := by
        rw [show Nat.factorial 5 = 120 from rfl]; push_cast; ring
      rw [h11] at h6
      have h12 := mul_le_mul_of_nonneg_right h9 ht0.le
      norm_num at h6 h12 ⊢
      linarith
    rw [Real.exp_neg, mul_one_div, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hst]
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5 hL.le
  have h8 : 0 ≤ (L : ℝ) / √t := by positivity
  have h7 : (L : ℝ) * (1 / 10000 * (1 / √t)) = 1 / 10000 * (L / √t) := by ring
  linarith
end ring
end Potts.LS
