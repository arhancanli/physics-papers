/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.EscapeLeft

/-! # The winding number jumps by one across a curve; all lost cells of the whole walk lie outside

`Curve.jump`: the two common neighbours of an edge `p p'` (`v` on the left, `w` on the right) have winding numbers that differ by the number of times the closed curve runs through this edge.  `LeaveAt.wind_one`: a new plan that leaves the old curve to
the left, at a node the curve passes once, goes to points with the winding number `1`, if the right neighbour can escape.  **`surrounds_walk`**: one lemma for the whole walk; its hypotheses are local (`leave`, `new`); conclusion: the closed circuit `Surrounds` `e_0` and ALL points ever lost lie outside. -/

set_option maxHeartbeats 6400000

namespace KagomeFront

open Finset

/-- `v` is the left, `w` the right common neighbour of the edge from `p` to `p'` (directions 0, 1, 2) -/
def Side (p p' v w : ℤ × ℤ) : Prop :=
  (p' = (p.1 + 1, p.2) ∧ v = (p.1, p.2 + 1) ∧ w = (p.1 + 1, p.2 - 1)) ∨ (p' = (p.1, p.2 + 1) ∧ v = (p.1 - 1, p.2 + 1) ∧ w = (p.1 + 1, p.2)) ∨
    (p' = (p.1 - 1, p.2 + 1) ∧ v = (p.1 - 1, p.2) ∧ w = (p.1, p.2 + 1))

/-- the same for all six directions -/
def Sides (p p' v w : ℤ × ℤ) : Prop := Side p p' v w ∨ Side p' p w v

instance (p p' v w : ℤ × ℤ) : Decidable (Side p p' v w) := by unfold Side; infer_instance
instance (p p' v w : ℤ × ℤ) : Decidable (Sides p p' v w) := by unfold Sides; infer_instance

/-- the step from `a` to `b` runs through the edge from `p` to `p'`: `1`; backwards: `-1` -/
def thru (p p' a b : ℤ × ℤ) : ℤ := (if a = p ∧ b = p' then 1 else 0) - (if a = p' ∧ b = p then 1 else 0)

-- the hexagon round the origin: winding number 1 inside, 0 outside, the sides of its second edge
example : wind (0, 0) (fun i : ℕ => u i) 6 = 1 ∧ wind (1, 1) (fun i : ℕ => u i) 6 = 0 := by decide
example : Sides (u 1) (u 2) (0, 0) (-1, 2) ∧ Sides (u 4) (u 5) (0, 0) (1, -2) ∧ ¬ Sides (u 1) (u 2) (-1, 2) (0, 0) := by decide
example : ∑ i ∈ range 6, thru (u 1) (u 2) (u (i : ℕ)) (u ((i + 1 : ℕ) : ℤ)) = 1 := by decide

theorem thru_swap (p p' a b : ℤ × ℤ) : thru p' p a b = -thru p p' a b := by unfold thru; ring

theorem cross_h (q : ℤ × ℤ) (a1 b1 a2 : ℤ) : cross q (a1, a2) (b1, a2) = 0 := by
  unfold cross
  rw [if_neg (fun h => by have := h.1; have := h.2.1; simp only at *; omega), if_neg (fun h => by have := h.1; have := h.2.1; simp only at *; omega), sub_zero]

theorem cross_u (q : ℤ × ℤ) (a1 b1 a2 : ℤ) : cross q (a1, a2) (b1, a2 + 1) = if a2 = q.2 ∧ q.1 < a1 then 1 else 0 := by
  unfold cross
  simp only
  split_ifs <;> omega

theorem cross_rev (q v w : ℤ × ℤ) : cross q v w = -cross q w v := by unfold cross; ring

theorem thru_rev (p p' a b : ℤ × ℤ) : thru p p' a b = -thru p p' b a := by
  unfold thru
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem pair00 {p1 p2 a1 a2 : ℤ} (h1 : (a1 ≠ p1 ∨ a2 ≠ p2 + 1)) (h2 : (a1 + 1 ≠ p1 ∨ a2 ≠ p2 + 1)) (h3 : (a1 ≠ p1 + 1 ∨ a2 ≠ p2 - 1)) (h4 : (a1 + 1 ≠ p1 + 1 ∨ a2 ≠ p2 - 1)) :
    cross (p1, p2 + 1) (a1, a2) (a1 + 1, a2) - cross (p1 + 1, p2 - 1) (a1, a2) (a1 + 1, a2) = thru (p1, p2) (p1 + 1, p2) (a1, a2) (a1 + 1, a2) + ((if (a2 = p2 + 1 ∨ a2 = p2) ∧ p1 < a1 + 1 then (-1 : ℤ) else 0) - (if (a2 = p2 + 1 ∨ a2 = p2) ∧ p1 < a1 then (-1 : ℤ) else 0)) := by
  rw [cross_h, cross_h]
  simp only [thru, Prod.mk.injEq]
  split_ifs <;> omega

theorem pair01 {p1 p2 a1 a2 : ℤ} (h1 : (a1 ≠ p1 ∨ a2 ≠ p2 + 1)) (h2 : (a1 ≠ p1 ∨ a2 + 1 ≠ p2 + 1)) (h3 : (a1 ≠ p1 + 1 ∨ a2 ≠ p2 - 1)) (h4 : (a1 ≠ p1 + 1 ∨ a2 + 1 ≠ p2 - 1)) :
    cross (p1, p2 + 1) (a1, a2) (a1, a2 + 1) - cross (p1 + 1, p2 - 1) (a1, a2) (a1, a2 + 1) = thru (p1, p2) (p1 + 1, p2) (a1, a2) (a1, a2 + 1) + ((if (a2 + 1 = p2 + 1 ∨ a2 + 1 = p2) ∧ p1 < a1 then (-1 : ℤ) else 0) - (if (a2 = p2 + 1 ∨ a2 = p2) ∧ p1 < a1 then (-1 : ℤ) else 0)) := by
  rw [cross_u, cross_u]
  simp only [thru, Prod.mk.injEq]
  split_ifs <;> omega

theorem pair02 {p1 p2 a1 a2 : ℤ} (h1 : (a1 ≠ p1 ∨ a2 ≠ p2 + 1)) (h2 : (a1 - 1 ≠ p1 ∨ a2 + 1 ≠ p2 + 1)) (h3 : (a1 ≠ p1 + 1 ∨ a2 ≠ p2 - 1)) (h4 : (a1 - 1 ≠ p1 + 1 ∨ a2 + 1 ≠ p2 - 1)) :
    cross (p1, p2 + 1) (a1, a2) (a1 - 1, a2 + 1) - cross (p1 + 1, p2 - 1) (a1, a2) (a1 - 1, a2 + 1) = thru (p1, p2) (p1 + 1, p2) (a1, a2) (a1 - 1, a2 + 1) + ((if (a2 + 1 = p2 + 1 ∨ a2 + 1 = p2) ∧ p1 < a1 - 1 then (-1 : ℤ) else 0) - (if (a2 = p2 + 1 ∨ a2 = p2) ∧ p1 < a1 then (-1 : ℤ) else 0)) := by
  rw [cross_u, cross_u]
  simp only [thru, Prod.mk.injEq]
  split_ifs <;> omega

theorem pair10 {p1 p2 a1 a2 : ℤ} (h1 : (a1 ≠ p1 - 1 ∨ a2 ≠ p2 + 1)) (h2 : (a1 + 1 ≠ p1 - 1 ∨ a2 ≠ p2 + 1)) (h3 : (a1 ≠ p1 + 1 ∨ a2 ≠ p2)) (h4 : (a1 + 1 ≠ p1 + 1 ∨ a2 ≠ p2)) :
    cross (p1 - 1, p2 + 1) (a1, a2) (a1 + 1, a2) - cross (p1 + 1, p2) (a1, a2) (a1 + 1, a2) = thru (p1, p2) (p1, p2 + 1) (a1, a2) (a1 + 1, a2) + ((if a2 = p2 + 1 ∧ p1 - 1 < a1 + 1 then (-1 : ℤ) else 0) - (if a2 = p2 + 1 ∧ p1 - 1 < a1 then (-1 : ℤ) else 0)) := by
  rw [cross_h, cross_h]
  simp only [thru, Prod.mk.injEq]
  split_ifs <;> omega

theorem pair11 {p1 p2 a1 a2 : ℤ} (h1 : (a1 ≠ p1 - 1 ∨ a2 ≠ p2 + 1)) (h2 : (a1 ≠ p1 - 1 ∨ a2 + 1 ≠ p2 + 1)) (h3 : (a1 ≠ p1 + 1 ∨ a2 ≠ p2)) (h4 : (a1 ≠ p1 + 1 ∨ a2 + 1 ≠ p2)) :
    cross (p1 - 1, p2 + 1) (a1, a2) (a1, a2 + 1) - cross (p1 + 1, p2) (a1, a2) (a1, a2 + 1) = thru (p1, p2) (p1, p2 + 1) (a1, a2) (a1, a2 + 1) + ((if a2 + 1 = p2 + 1 ∧ p1 - 1 < a1 then (-1 : ℤ) else 0) - (if a2 = p2 + 1 ∧ p1 - 1 < a1 then (-1 : ℤ) else 0)) := by
  rw [cross_u, cross_u]
  simp only [thru, Prod.mk.injEq]
  split_ifs <;> omega

theorem pair12 {p1 p2 a1 a2 : ℤ} (h1 : (a1 ≠ p1 - 1 ∨ a2 ≠ p2 + 1)) (h2 : (a1 - 1 ≠ p1 - 1 ∨ a2 + 1 ≠ p2 + 1)) (h3 : (a1 ≠ p1 + 1 ∨ a2 ≠ p2)) (h4 : (a1 - 1 ≠ p1 + 1 ∨ a2 + 1 ≠ p2)) :
    cross (p1 - 1, p2 + 1) (a1, a2) (a1 - 1, a2 + 1) - cross (p1 + 1, p2) (a1, a2) (a1 - 1, a2 + 1) = thru (p1, p2) (p1, p2 + 1) (a1, a2) (a1 - 1, a2 + 1) + ((if a2 + 1 = p2 + 1 ∧ p1 - 1 < a1 - 1 then (-1 : ℤ) else 0) - (if a2 = p2 + 1 ∧ p1 - 1 < a1 then (-1 : ℤ) else 0)) := by
  rw [cross_u, cross_u]
  simp only [thru, Prod.mk.injEq]
  split_ifs <;> omega

theorem pair20 {p1 p2 a1 a2 : ℤ} (h1 : (a1 ≠ p1 - 1 ∨ a2 ≠ p2)) (h2 : (a1 + 1 ≠ p1 - 1 ∨ a2 ≠ p2)) (h3 : (a1 ≠ p1 ∨ a2 ≠ p2 + 1)) (h4 : (a1 + 1 ≠ p1 ∨ a2 ≠ p2 + 1)) :
    cross (p1 - 1, p2) (a1, a2) (a1 + 1, a2) - cross (p1, p2 + 1) (a1, a2) (a1 + 1, a2) = thru (p1, p2) (p1 - 1, p2 + 1) (a1, a2) (a1 + 1, a2) + ((if a2 = p2 + 1 ∧ p1 < a1 + 1 then (1 : ℤ) else 0) - (if a2 = p2 + 1 ∧ p1 < a1 then (1 : ℤ) else 0)) := by
  rw [cross_h, cross_h]
  simp only [thru, Prod.mk.injEq]
  split_ifs <;> omega

theorem pair21 {p1 p2 a1 a2 : ℤ} (h1 : (a1 ≠ p1 - 1 ∨ a2 ≠ p2)) (h2 : (a1 ≠ p1 - 1 ∨ a2 + 1 ≠ p2)) (h3 : (a1 ≠ p1 ∨ a2 ≠ p2 + 1)) (h4 : (a1 ≠ p1 ∨ a2 + 1 ≠ p2 + 1)) :
    cross (p1 - 1, p2) (a1, a2) (a1, a2 + 1) - cross (p1, p2 + 1) (a1, a2) (a1, a2 + 1) = thru (p1, p2) (p1 - 1, p2 + 1) (a1, a2) (a1, a2 + 1) + ((if a2 + 1 = p2 + 1 ∧ p1 < a1 then (1 : ℤ) else 0) - (if a2 = p2 + 1 ∧ p1 < a1 then (1 : ℤ) else 0)) := by
  rw [cross_u, cross_u]
  simp only [thru, Prod.mk.injEq]
  split_ifs <;> omega

theorem pair22 {p1 p2 a1 a2 : ℤ} (h1 : (a1 ≠ p1 - 1 ∨ a2 ≠ p2)) (h2 : (a1 - 1 ≠ p1 - 1 ∨ a2 + 1 ≠ p2)) (h3 : (a1 ≠ p1 ∨ a2 ≠ p2 + 1)) (h4 : (a1 - 1 ≠ p1 ∨ a2 + 1 ≠ p2 + 1)) :
    cross (p1 - 1, p2) (a1, a2) (a1 - 1, a2 + 1) - cross (p1, p2 + 1) (a1, a2) (a1 - 1, a2 + 1) = thru (p1, p2) (p1 - 1, p2 + 1) (a1, a2) (a1 - 1, a2 + 1) + ((if a2 + 1 = p2 + 1 ∧ p1 < a1 - 1 then (1 : ℤ) else 0) - (if a2 = p2 + 1 ∧ p1 < a1 then (1 : ℤ) else 0)) := by
  rw [cross_u, cross_u]
  simp only [thru, Prod.mk.injEq]
  split_ifs <;> omega

theorem cross_pair {p p' v w : ℤ × ℤ} (h : Side p p' v w) :
    ∃ Φ : ℤ × ℤ → ℤ, ∀ a b, Nb a b → a ≠ v → b ≠ v → a ≠ w → b ≠ w → cross v a b - cross w a b = thru p p' a b + (Φ b - Φ a) := by
  obtain ⟨p1, p2⟩ := p
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨fun z => (if (z.2 = p2 + 1 ∨ z.2 = p2) ∧ p1 < z.1 then (-1 : ℤ) else 0), fun a b n h1 h2 h3 h4 => ?_⟩
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
    have h1 := ne_pair h1; have h2 := ne_pair h2; have h3 := ne_pair h3; have h4 := ne_pair h4
    have r1 := cross_rev (p1, p2 + 1) (a1, a2) (b1, b2); have r2 := cross_rev (p1 + 1, p2 - 1) (a1, a2) (b1, b2); have r3 := thru_rev (p1, p2) (p1 + 1, p2) (a1, a2) (b1, b2)
    rcases nb_cases n with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp only at e1 e2
    · subst e1 e2; exact pair00 h1 h2 h3 h4
    · subst e1 e2; exact pair01 h1 h2 h3 h4
    · subst e1 e2; exact pair02 h1 h2 h3 h4
    · obtain rfl : a1 = b1 + 1 := by omega
      obtain rfl : a2 = b2 := by omega
      have k := pair00 h2 h1 h4 h3
      simp only at r1 r2 r3 k ⊢
      linarith
    · obtain rfl : a1 = b1 := by omega
      obtain rfl : a2 = b2 + 1 := by omega
      have k := pair01 h2 h1 h4 h3
      simp only at r1 r2 r3 k ⊢
      linarith
    · obtain rfl : a1 = b1 - 1 := by omega
      obtain rfl : a2 = b2 + 1 := by omega
      have k := pair02 h2 h1 h4 h3
      simp only at r1 r2 r3 k ⊢
      linarith
  · refine ⟨fun z => (if z.2 = p2 + 1 ∧ p1 - 1 < z.1 then (-1 : ℤ) else 0), fun a b n h1 h2 h3 h4 => ?_⟩
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
    have h1 := ne_pair h1; have h2 := ne_pair h2; have h3 := ne_pair h3; have h4 := ne_pair h4
    have r1 := cross_rev (p1 - 1, p2 + 1) (a1, a2) (b1, b2); have r2 := cross_rev (p1 + 1, p2) (a1, a2) (b1, b2); have r3 := thru_rev (p1, p2) (p1, p2 + 1) (a1, a2) (b1, b2)
    rcases nb_cases n with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp only at e1 e2
    · subst e1 e2; exact pair10 h1 h2 h3 h4
    · subst e1 e2; exact pair11 h1 h2 h3 h4
    · subst e1 e2; exact pair12 h1 h2 h3 h4
    · obtain rfl : a1 = b1 + 1 := by omega
      obtain rfl : a2 = b2 := by omega
      have k := pair10 h2 h1 h4 h3
      simp only at r1 r2 r3 k ⊢
      linarith
    · obtain rfl : a1 = b1 := by omega
      obtain rfl : a2 = b2 + 1 := by omega
      have k := pair11 h2 h1 h4 h3
      simp only at r1 r2 r3 k ⊢
      linarith
    · obtain rfl : a1 = b1 - 1 := by omega
      obtain rfl : a2 = b2 + 1 := by omega
      have k := pair12 h2 h1 h4 h3
      simp only at r1 r2 r3 k ⊢
      linarith
  · refine ⟨fun z => (if z.2 = p2 + 1 ∧ p1 < z.1 then (1 : ℤ) else 0), fun a b n h1 h2 h3 h4 => ?_⟩
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
    have h1 := ne_pair h1; have h2 := ne_pair h2; have h3 := ne_pair h3; have h4 := ne_pair h4
    have r1 := cross_rev (p1 - 1, p2) (a1, a2) (b1, b2); have r2 := cross_rev (p1, p2 + 1) (a1, a2) (b1, b2); have r3 := thru_rev (p1, p2) (p1 - 1, p2 + 1) (a1, a2) (b1, b2)
    rcases nb_cases n with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp only at e1 e2
    · subst e1 e2; exact pair20 h1 h2 h3 h4
    · subst e1 e2; exact pair21 h1 h2 h3 h4
    · subst e1 e2; exact pair22 h1 h2 h3 h4
    · obtain rfl : a1 = b1 + 1 := by omega
      obtain rfl : a2 = b2 := by omega
      have k := pair20 h2 h1 h4 h3
      simp only at r1 r2 r3 k ⊢
      linarith
    · obtain rfl : a1 = b1 := by omega
      obtain rfl : a2 = b2 + 1 := by omega
      have k := pair21 h2 h1 h4 h3
      simp only at r1 r2 r3 k ⊢
      linarith
    · obtain rfl : a1 = b1 - 1 := by omega
      obtain rfl : a2 = b2 + 1 := by omega
      have k := pair22 h2 h1 h4 h3
      simp only at r1 r2 r3 k ⊢
      linarith

variable {S : Set (ℤ × ℤ)} {n : ℝ} {M : ℕ} {q : ℕ → ℤ × ℤ} {p p' v w : ℤ × ℤ}

theorem Curve.jump_side (C : Curve n M q) (h : Side p p' v w) (hv : ∀ i, i ≤ M → q i ≠ v) (hw : ∀ i, i ≤ M → q i ≠ w) : wind v q M = wind w q M + ∑ i ∈ range M, thru p p' (q i) (q (i + 1)) := by
  obtain ⟨Φ, F⟩ := cross_pair h
  have e : ∑ i ∈ range M, (cross v (q i) (q (i + 1)) - cross w (q i) (q (i + 1))) = ∑ i ∈ range M, (thru p p' (q i) (q (i + 1)) + (Φ (q (i + 1)) - Φ (q i))) :=
    sum_congr rfl fun i hi => by
      have hi := mem_range.1 hi
      exact F _ _ (C.nb i hi) (hv i hi.le) (hv (i + 1) hi) (hw i hi.le) (hw (i + 1) hi)
  rw [sum_sub_distrib, sum_add_distrib, sum_range_sub (fun i => Φ (q i)), C.closed, sub_self, add_zero] at e
  unfold wind
  linarith

/-- **The jump.** -/
theorem Curve.jump (C : Curve n M q) (h : Sides p p' v w) (hv : ∀ i, i ≤ M → q i ≠ v) (hw : ∀ i, i ≤ M → q i ≠ w) : wind v q M = wind w q M + ∑ i ∈ range M, thru p p' (q i) (q (i + 1)) := by
  rcases h with h | h
  · exact C.jump_side h hv hw
  · have a := C.jump_side h hw hv
    have b : ∑ i ∈ range M, thru p' p (q i) (q (i + 1)) = -∑ i ∈ range M, thru p p' (q i) (q (i + 1)) := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => thru_swap _ _ _ _
    linarith

/-- the curve passes the node `q i₀` once and does not come back through the edge behind it -/
theorem pass_one {i₀ : ℕ} (h0 : i₀ < M) (once : ∀ i, i < M → q i = q i₀ → i = i₀) (back : ∀ i, i < M → q i = q (i₀ + 1) → q (i + 1) ≠ q i₀) : ∑ i ∈ range M, thru (q i₀) (q (i₀ + 1)) (q i) (q (i + 1)) = 1 := by
  rw [sum_eq_single i₀]
  · unfold thru
    rw [if_pos ⟨rfl, rfl⟩, if_neg (fun h => back i₀ h0 h.1 h.2)]; norm_num
  · intro i hi ne
    unfold thru
    rw [if_neg (fun h => ne (once i (mem_range.1 hi) h.1)), if_neg (fun h => back i (mem_range.1 hi) h.1 h.2)]; norm_num
  · exact fun h => absurd (mem_range.2 h0) h

/-- **The local condition**: the old curve passes `p` once; the right neighbour `r` of its edge behind `p` is among the lost points; the point `t`, to which the new plan goes from `p`, is joined with the left neighbour by points off the old curve (the fan between them, at most three steps) -/
def LeaveAt (M : ℕ) (q : ℕ → ℤ × ℤ) (lost : Set (ℤ × ℤ)) (p t : ℤ × ℤ) : Prop := ∃ i₀, i₀ < M ∧ q i₀ = p ∧ (∀ i, i < M → q i = p → i = i₀) ∧ (∀ i, i < M → q i = q (i₀ + 1) → q (i + 1) ≠ p) ∧
  ∃ (v r : ℤ × ℤ) (k : ℕ) (s : ℕ → ℤ × ℤ), Sides p (q (i₀ + 1)) v r ∧ r ∈ lost ∧ s 0 = v ∧ s k = t ∧ (∀ i, i < k → Nb (s i) (s (i + 1))) ∧ ∀ i, i ≤ k → ∀ i', i' ≤ M → q i' ≠ s i

theorem LeaveAt.wind_one (C : Curve n M q) {lost : Set (ℤ × ℤ)} (old : ∀ y ∈ lost, Esc S n M q y) {t : ℤ × ℤ} (h : LeaveAt M q lost p t) : wind t q M = 1 := by
  obtain ⟨i₀, h0, rfl, once, back, v, r, k, s, sd, hr, rfl, rfl, nb, off⟩ := h
  obtain ⟨w0, offr⟩ := (old r hr).outside C
  have j := C.jump sd (off 0 (Nat.zero_le k)) offr
  rw [pass_one h0 once back, w0] at j
  rw [← wind_path C.nb C.closed nb off, j]; norm_num

/-- a point that is joined with a point that can escape, by points off the curve and off `K'`, can escape -/
theorem Esc.chain {k : ℕ} {r : ℕ → ℤ × ℤ} (E : Esc S n M q (r k)) (rs : ∀ i, i < k → Nb (r i) (r (i + 1))) (av : ∀ i, i < k → r i ∉ S ∧ ∀ i', i' ≤ M → q i' ≠ r i) : Esc S n M q (r 0) := by
  have h : ∀ m, m ≤ k → Esc S n M q (r (k - m)) := by
    intro m
    induction m with
    | zero => exact fun _ => E
    | succ m ih =>
      intro hm
      have a := ih (by omega)
      have b := rs (k - (m + 1)) (by omega)
      rw [show k - m = k - (m + 1) + 1 by omega] at a
      exact a.cons b (av _ (by omega)).1 (av _ (by omega)).2
  simpa using h k le_rfl

/-- **All lost cells of the whole walk lie outside the circuit.**  `q j`: the closed curve (arm, plan, `K'`) after `j` steps, `lost j`: the points lost so far and the right neighbours of the arm.  `arm`, `stay`: the new curve begins with the old arm and ends along `K'`.
`leave`: where the new plan leaves the old curve it goes to `K'`, along the old curve, or to the left (`LeaveAt`).  `new`: a new point is joined with an older one by points off the new curve and off `K'`. -/
theorem surrounds_walk {M i₁ : ℕ → ℕ} {q : ℕ → ℕ → ℤ × ℤ} {lost : ℕ → Set (ℤ × ℤ)} {N : ℕ} (C : ∀ j, j < N → Curve n (M j) (q j)) (start : ∀ y ∈ lost 0, Esc S n (M 0) (q 0) y)
    (nb' : ∀ j, j < N → ∀ i, i < M (j + 1) → Nb (q (j + 1) i) (q (j + 1) (i + 1))) (arm : ∀ j, j < N → ∀ i, i ≤ i₁ j → ∃ i', i' ≤ M j ∧ q j i' = q (j + 1) i)
    (stay : ∀ j, j < N → ∀ i, i₁ j < i → i < M (j + 1) → q (j + 1) i ∈ S → q (j + 1) (i + 1) ∈ S)
    (leave : ∀ j, j < N → ∀ i, i₁ j ≤ i → i < M (j + 1) → (∃ i', i' ≤ M j ∧ q j i' = q (j + 1) i) →
      q (j + 1) (i + 1) ∈ S ∨ (∃ i', i' ≤ M j ∧ q j i' = q (j + 1) (i + 1)) ∨ LeaveAt (M j) (q j) (lost j) (q (j + 1) i) (q (j + 1) (i + 1)))
    (new : ∀ j, j < N → ∀ y ∈ lost (j + 1), ∃ (k : ℕ) (r : ℕ → ℤ × ℤ), r 0 = y ∧ r k ∈ lost j ∧ (∀ i, i < k → Nb (r i) (r (i + 1))) ∧ ∀ i, i < k → r i ∉ S ∧ ∀ i', i' ≤ M (j + 1) → q (j + 1) i' ≠ r i)
    {cut : ℤ × ℤ → ℤ × ℤ → Prop} (H : Surrounds cut ∅ n (M N) (q N)) : Surrounds cut (lost N) n (M N) (q N) := by
  have E : ∀ j, j ≤ N → ∀ y ∈ lost j, Esc S n (M j) (q j) y := by
    intro j
    induction j with
    | zero => exact fun _ => start
    | succ j ih =>
      intro h y hy
      have hj : j < N := by omega
      have o := ih hj.le
      have L := left_of_leave (C j hj) (nb' j hj) (arm j hj) (stay j hj) fun i a b c => (leave j hj i a b c).imp_right (Or.imp_right fun l => by rw [l.wind_one (C j hj) o]; exact one_ne_zero)
      obtain ⟨k, r, rfl, r1, r2, r3⟩ := new j hj y hy
      exact ((o _ r1).step (C j hj) L).chain r2 r3
  exact H.of_esc (E N le_rfl)

end KagomeFront

#print axioms KagomeFront.Curve.jump
#print axioms KagomeFront.surrounds_walk
