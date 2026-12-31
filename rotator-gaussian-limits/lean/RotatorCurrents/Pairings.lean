/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Wick

/-! # (3.5) for distinct points: a mean of 2k spins is at most the sum over all pairings -/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RotatorCurrents

noncomputable section

variable {V E₀ : Type*} [Fintype V] [Fintype E₀] {src tgt : E₀ → V} {b : E₀ → ℝ}

/-- Sum over all ways to pair the points of the list `X` with the points of `Y`, of the products of `G`. -/
def pairings (G : V → V → ℝ) : List V → Finset V → ℝ
  | [], _ => 1
  | x :: X, Y => ∑ y ∈ Y, G x y * pairings G X (Y.erase y)

lemma list_charge (X : List V) (hX : X.Nodup) (v : V) : (X.map pt).sum v = if v ∈ X then (1 : ℤ) else 0 := by
  induction X with
  | nil => simp
  | cons x X ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hX
    rw [List.map_cons, List.sum_cons, Pi.add_apply, ih h2]
    by_cases hv : v = x
    · subst hv; simp [pt, h1]
    · simp [pt, hv]

lemma set_charge (Y : Finset V) (v : V) : (∑ y ∈ Y, pt y) v = if v ∈ Y then (1 : ℤ) else 0 := by
  rw [Finset.sum_apply]; simp only [pt]
  rw [sum_ite_eq]

/-- **(3.5) for distinct points**: `<∏ p_{x_i} ∏ p*_{y_i}> ≤ ∑_σ ∏_i G(x_i, y_σ(i))`. -/
theorem pairing_bound (hb : ∀ e, 0 ≤ b e) : ∀ (X : List V) (Y : Finset V), X.Nodup → (∀ x ∈ X, x ∉ Y) → X.length = Y.card →
    corr src tgt b ((X.map pt).sum - ∑ y ∈ Y, pt y) ≤ pairings (fun x y => corr src tgt b (pt x - pt y)) X Y := by
  intro X
  induction X with
  | nil =>
    intro Y _ _ hc
    have : Y = ∅ := card_eq_zero.1 hc.symm
    subst this
    simp [pairings, corr_zero hb]
  | cons x X ih =>
    intro Y hX hXY hc
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hX
    have hxY : x ∉ Y := hXY x (by simp)
    have val : ∀ v, (((x :: X).map pt).sum - ∑ y ∈ Y, pt y) v = (if v ∈ x :: X then (1 : ℤ) else 0) - if v ∈ Y then 1 else 0 := fun v => by
      rw [Pi.sub_apply, list_charge _ hX, set_charge]
    have neg : ∀ v, (((x :: X).map pt).sum - ∑ y ∈ Y, pt y) v < 0 → v ∈ Y := fun v hv => by
      by_contra K
      rw [val] at hv; simp only [K, ite_false] at hv; split_ifs at hv <;> omega
    have at_Y : ∀ v ∈ Y, (((x :: X).map pt).sum - ∑ y ∈ Y, pt y) v = -1 := fun v hv => by
      have : v ∉ x :: X := fun K => hXY v K hv
      rw [val]; simp only [this, hv, ite_true, ite_false]; norm_num
    have step := pairing_step (src := src) (tgt := tgt) hb (s := ((x :: X).map pt).sum - ∑ y ∈ Y, pt y) (i := x)
      (by rw [val]; simp [hxY]) (fun v hv => at_Y v (neg v hv))
    have fY : (univ.filter fun v => (((x :: X).map pt).sum - ∑ y ∈ Y, pt y) v = -1) = Y := by
      ext v; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun H => neg v (by rw [H]; norm_num), at_Y v⟩
    rw [fY] at step
    refine step.trans (sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ (corr_nonneg hb _))
    have e1 : ((x :: X).map pt).sum - ∑ y ∈ Y, pt y - pt x + pt y = (X.map pt).sum - ∑ z ∈ Y.erase y, pt z := by
      rw [← add_sum_erase Y pt hy, List.map_cons, List.sum_cons]; abel
    rw [e1]
    exact ih (Y.erase y) h2 (fun z hz K => hXY z (by simp [hz]) (mem_of_mem_erase K)) (by rw [card_erase_of_mem hy, ← hc]; simp)

end

end RotatorCurrents
