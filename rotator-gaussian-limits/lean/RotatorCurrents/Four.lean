/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.First

/-! # Four points: the defect of Wick's rule through visits of a common vertex -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open scoped Classical Nat

namespace RotatorCurrents

noncomputable section

variable {V E₀ : Type*} [Fintype V] [Fintype E₀] {src tgt : E₀ → V} {b : E₀ → ℝ}

lemma range_mem_le (hb : ∀ e, 0 ≤ b e) (x y v : V) :
    ∑ A with v ∈ A, rangeLaw src tgt b x y A ≤ prob src tgt b ∅ (pt x - pt y) fun _ pos π => Meets pos π x v := by
  have := sum_prob_le (src := src) (tgt := tgt) (b := b) hb (univ.filter fun B : Finset V => v ∈ B) ({()} : Finset Unit) (U := ∅) (s := pt x - pt y)
    (fun B _ pos π => walkRange pos π x = B) (fun _ _ pos π => Meets pos π x v) fun n f c _ => by
      by_cases h : Meets (posOf src tgt f) c.2 x v
      · simp only [h, filter_true, card_singleton]
        exact one_filter fun A _ B _ h1 h2 => h1.symm.trans h2
      · rw [no_filter fun B hB K => h (mem_walkRange.1 (by rw [K]; exact (of_filter hB).2))]; exact Nat.zero_le _
  rwa [sum_singleton] at this

/-- `G(x,y) P(ω visits v) ≤ V(x,y;v)` for every vertex `v`, the ends included (equality off the ends is Lemma 3.2). -/
lemma visit_le_V (hb : ∀ e, 0 ≤ b e) {x y : V} (hxy : x ≠ y) (v : V) :
    corr src tgt b (pt x - pt y) * prob src tgt b ∅ (pt x - pt y) (fun _ pos π => Meets pos π x v) ≤ corr src tgt b (pt x + pt y - (2 : ℤ) • pt v) := by
  have one := mul_le_of_le_one_right (corr_nonneg (src := src) (tgt := tgt) hb (pt x - pt y)) (prob_mem (src := src) (tgt := tgt) hb ∅ (pt x - pt y) fun _ pos π => Meets pos π x v).2
  by_cases h1 : x = v
  · subst h1
    rw [show (pt x + pt y - (2 : ℤ) • pt x : V → ℤ) = -(pt x - pt y) by rw [two_smul]; abel, corr_neg]; exact one
  by_cases h2 : y = v
  · subst h2
    rw [show (pt x + pt y - (2 : ℤ) • pt y : V → ℤ) = pt x - pt y by rw [two_smul]; abel]; exact one
  · exact (walk_visits hb hxy h1 h2).le

/-- Two walks that meet have a common vertex: `G(x,y) G(z,t) P(meet) ≤ ∑_v V(x,y;v) V(z,t;v)`. -/
theorem meet_visits (hb : ∀ e, 0 ≤ b e) {x y z t : V} (hxy : x ≠ y) (hzt : z ≠ t) :
    corr src tgt b (pt x - pt y) * corr src tgt b (pt z - pt t) * meet src tgt b x y z t
      ≤ ∑ v, corr src tgt b (pt x + pt y - (2 : ℤ) • pt v) * corr src tgt b (pt z + pt t - (2 : ℤ) • pt v) := by
  have r0 : ∀ A, 0 ≤ rangeLaw src tgt b x y A := fun A => rangeLaw_nonneg hb _ _ _
  have r0' : ∀ A, 0 ≤ rangeLaw src tgt b z t A := fun A => rangeLaw_nonneg hb _ _ _
  have h1 : meet src tgt b x y z t ≤ ∑ v, (∑ A with v ∈ A, rangeLaw src tgt b x y A) * ∑ B with v ∈ B, rangeLaw src tgt b z t B := by
    have e : ∀ v, (∑ A with v ∈ A, rangeLaw src tgt b x y A) * ∑ B with v ∈ B, rangeLaw src tgt b z t B
        = ∑ A : Finset V, ∑ B : Finset V, if v ∈ A ∧ v ∈ B then rangeLaw src tgt b x y A * rangeLaw src tgt b z t B else 0 := fun v => by
      rw [sum_filter, sum_filter, sum_mul_sum]
      exact sum_congr rfl fun A _ => sum_congr rfl fun B _ => by by_cases h1 : v ∈ A <;> by_cases h2 : v ∈ B <;> simp [h1, h2]
    rw [sum_congr rfl fun v _ => e v, sum_comm]
    unfold meet
    refine sum_le_sum fun A _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun B _ => ?_
    have t0 : ∀ v, 0 ≤ if v ∈ A ∧ v ∈ B then rangeLaw src tgt b x y A * rangeLaw src tgt b z t B else 0 := fun v => by
      split_ifs <;> [exact mul_nonneg (r0 A) (r0' B); exact le_rfl]
    by_cases d : Disjoint A B
    · rw [ite_eq_left d]; exact sum_nonneg (f := fun v => if v ∈ A ∧ v ∈ B then rangeLaw src tgt b x y A * rangeLaw src tgt b z t B else 0) fun v _ => t0 v
    · rw [ite_eq_right d]
      obtain ⟨v, v1, v2⟩ := not_disjoint_iff.1 d
      calc rangeLaw src tgt b x y A * rangeLaw src tgt b z t B
          = if v ∈ A ∧ v ∈ B then rangeLaw src tgt b x y A * rangeLaw src tgt b z t B else 0 := by simp only [v1, v2, and_self, ite_true]
        _ ≤ ∑ v, if v ∈ A ∧ v ∈ B then rangeLaw src tgt b x y A * rangeLaw src tgt b z t B else 0 :=
          single_le_sum (f := fun v => if v ∈ A ∧ v ∈ B then rangeLaw src tgt b x y A * rangeLaw src tgt b z t B else 0) (fun v _ => t0 v) (mem_univ v)
  refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg (corr_nonneg hb _) (corr_nonneg hb _))).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  have c1 := (mul_le_mul_of_nonneg_left (range_mem_le (src := src) (tgt := tgt) hb x y v) (corr_nonneg hb _)).trans (visit_le_V hb hxy v)
  have c2 := (mul_le_mul_of_nonneg_left (range_mem_le (src := src) (tgt := tgt) hb z t v) (corr_nonneg hb _)).trans (visit_le_V hb hzt v)
  calc _ = (corr src tgt b (pt x - pt y) * ∑ A with v ∈ A, rangeLaw src tgt b x y A) * (corr src tgt b (pt z - pt t) * ∑ B with v ∈ B, rangeLaw src tgt b z t B) := by ring
    _ ≤ _ := mul_le_mul c1 c2 (mul_nonneg (corr_nonneg hb _) (sum_nonneg fun B _ => r0' B)) (corr_nonneg hb _)

/-- **Tree bound for four points, without probabilities**:
`0 ≤ G(x,y) G(z,t) + G(x,t) G(z,y) - <p_x p_z p*_y p*_t> ≤ ∑_v [V(x,y;v) V(z,t;v) + V(x,t;v) V(z,y;v)]`. -/
theorem tree_bound_visits (hb : ∀ e, 0 ≤ b e) {x z y t : V} (hxz : x ≠ z) (hxy : x ≠ y) (hxt : x ≠ t) (hzy : z ≠ y) (hzt : z ≠ t) (hyt : y ≠ t) :
    0 ≤ corr src tgt b (pt x - pt y) * corr src tgt b (pt z - pt t) + corr src tgt b (pt x - pt t) * corr src tgt b (pt z - pt y)
        - corr src tgt b (pt x + pt z - pt y - pt t) ∧
    corr src tgt b (pt x - pt y) * corr src tgt b (pt z - pt t) + corr src tgt b (pt x - pt t) * corr src tgt b (pt z - pt y)
        - corr src tgt b (pt x + pt z - pt y - pt t)
      ≤ ∑ v, (corr src tgt b (pt x + pt y - (2 : ℤ) • pt v) * corr src tgt b (pt z + pt t - (2 : ℤ) • pt v)
        + corr src tgt b (pt x + pt t - (2 : ℤ) • pt v) * corr src tgt b (pt z + pt y - (2 : ℤ) • pt v)) := by
  obtain ⟨h1, h2⟩ := tree_bound (src := src) (tgt := tgt) hb hxz hxy hxt hzy hzt hyt
  refine ⟨h1, h2.trans ?_⟩
  rw [sum_add_distrib, mul_comm (meet src tgt b x y z t), mul_comm (meet src tgt b x t z y)]
  exact add_le_add (meet_visits hb hxy hzt) (meet_visits hb hxt hzy)

end

end RotatorCurrents
