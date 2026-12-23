/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# The entropy bound without entropy: Jensen's inequality with a trial density

`trial_sum_le`: a product of conditional weights `K x`, each a function of the colours of `x` and of sites that come before `x`, has total mass at most 1.
`log_sum_le`: `log ∑ P ≤ ⟨log P⟩ - ⟨log Q⟩` for every positive `Q` with total mass at most 1. No entropy, no conditional measure.
-/

open Finset Function

namespace Potts

section trial
variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

/-- Changing one colour and forgetting the old one: every configuration occurs `|A|` times. -/
theorem sum_update_all (m : V) (G : (V → A) → ℝ) : ∑ s, ∑ a, G (update s m a) = Fintype.card A * ∑ s, G s := by
  let e : ((V → A) × A) ≃ ((V → A) × A) :=
    ⟨fun p => (update p.1 m p.2, p.1 m), fun p => (update p.1 m p.2, p.1 m), fun p => by simp, fun p => by simp⟩
  rw [← Fintype.sum_prod_type' (f := fun s a => G (update s m a)), Fintype.sum_equiv e (fun p => G (update p.1 m p.2)) (fun p => G p.1) fun p => rfl,
    Fintype.sum_prod_type]
  simp [mul_sum]

theorem trial_sum_le [Nonempty A] {α : Type*} [LinearOrder α] (rk : V → α) (K : V → (V → A) → ℝ) (h0 : ∀ x s, 0 ≤ K x s)
    (h1 : ∀ x s, ∑ a, K x (update s x a) ≤ 1) (hloc : ∀ x y, rk x ≤ rk y → x ≠ y → ∀ s a, K x (update s y a) = K x s) :
    ∑ s, ∏ x, K x s ≤ 1 := by
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have key : ∀ S : Finset V, (Fintype.card A : ℝ) ^ #S * ∑ s, ∏ x ∈ S, K x s ≤ (Fintype.card A : ℝ) ^ Fintype.card V := by
    intro S
    induction S using Finset.induction_on_max_value rk with
    | empty => simp
    | insert m S hm hmax ih =>
      refine le_trans ?_ ih
      rw [card_insert_of_notMem hm, pow_succ, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← sum_update_all m]
      refine sum_le_sum fun s _ => ?_
      have e : ∀ a, ∏ x ∈ insert m S, K x (update s m a) = K m (update s m a) * ∏ x ∈ S, K x s := fun a => by
        rw [prod_insert hm]
        congr 1
        exact prod_congr rfl fun x hx => hloc x m (hmax x hx) (fun h => hm (h ▸ hx)) s a
      rw [sum_congr rfl fun a _ => e a, ← sum_mul]
      exact mul_le_of_le_one_left (prod_nonneg fun x _ => h0 x s) (h1 m s)
  have h := key univ
  rw [card_univ] at h
  exact le_of_mul_le_mul_left (by simpa using h) (pow_pos hA (Fintype.card V))
end trial

/-- Jensen's inequality (Gibbs' variational bound) for finite sums. -/
theorem log_sum_le {S : Type*} [Fintype S] [Nonempty S] (P Q : S → ℝ) (hP : ∀ s, 0 < P s) (hQ : ∀ s, 0 < Q s) (h1 : ∑ s, Q s ≤ 1) :
    Real.log (∑ s, P s) ≤ (∑ s, P s * Real.log (P s)) / (∑ s, P s) - (∑ s, P s * Real.log (Q s)) / ∑ s, P s := by
  set Z := ∑ s, P s with hZ
  have hZ0 : 0 < Z := sum_pos (fun s _ => hP s) univ_nonempty
  have h : ∀ s, P s * (Real.log (Q s) + Real.log Z - Real.log (P s)) ≤ Q s * Z - P s := fun s => by
    have h2 := Real.log_le_sub_one_of_pos (div_pos (mul_pos (hQ s) hZ0) (hP s))
    rw [Real.log_div (mul_pos (hQ s) hZ0).ne' (hP s).ne', Real.log_mul (hQ s).ne' hZ0.ne'] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (hP s).le
    have h4 : P s * (Q s * Z / P s - 1) = Q s * Z - P s := by field_simp [(hP s).ne']
    linarith
  have h5 := sum_le_sum fun s (_ : s ∈ univ) => h s
  have h6 : ∑ s, P s * (Real.log (Q s) + Real.log Z - Real.log (P s))
      = ∑ s, P s * Real.log (Q s) + Z * Real.log Z - ∑ s, P s * Real.log (P s) := by
    rw [hZ, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun s _ => by ring
  have h7 : ∑ s, (Q s * Z - P s) ≤ 0 := by rw [sum_sub_distrib, ← sum_mul, ← hZ]; nlinarith
  rw [← sub_div, le_div_iff₀ hZ0]
  linarith

end Potts
