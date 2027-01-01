/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.SeesArmFree

/-! # Crossings on the left of a point

`cl`: one step; **`cnt_nb`**: two neighbours off a path that begins above and ends below them have the same number of crossings on the left. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Finset

/-- a step from the row above `y` down to the row of `y`, on the left of `y`: 1; the same step upwards: -1 -/
def cl (y v w : ℤ × ℤ) : ℤ := (if w.2 = y.2 ∧ v.2 = y.2 + 1 ∧ w.1 < y.1 then 1 else 0) - (if v.2 = y.2 ∧ w.2 = y.2 + 1 ∧ v.1 < y.1 then 1 else 0)

theorem cl_rev (y v w : ℤ × ℤ) : cl y w v = -cl y v w := by unfold cl; ring

theorem cl_zero {y v w : ℤ × ℤ} (a : w.2 = y.2 → y.1 ≤ w.1) (b : v.2 = y.2 → y.1 ≤ v.1) : cl y v w = 0 := by
  unfold cl
  rw [if_neg fun h => by have := a h.1; omega, if_neg fun h => by have := b h.1; omega]; rfl

theorem cl_side {y v w : ℤ × ℤ} (a : v ≠ y) (b : w ≠ y) : cl (y.1 + 1, y.2) v w = cl y v w := by
  have a := ne_pair a
  have b := ne_pair b
  unfold cl; dsimp only; split_ifs <;> omega

theorem cl_up {y v w : ℤ × ℤ} (x : ℤ) (hx : x = y.1 ∨ x = y.1 - 1) (h : Nb v w) (a : v ≠ y) (b : w ≠ y) (a' : v ≠ (x, y.2 + 1)) (b' : w ≠ (x, y.2 + 1)) :
    cl (x, y.2 + 1) v w - cl y v w = (if w.2 = y.2 + 1 ∧ w.1 < x then 1 else 0) - (if v.2 = y.2 + 1 ∧ v.1 < x then 1 else 0) := by
  have a := ne_pair a
  have b := ne_pair b
  have a' := ne_pair a'
  have b' := ne_pair b'
  have q := nb_cases h
  obtain ⟨v1, v2⟩ := v
  obtain ⟨w1, w2⟩ := w
  obtain ⟨y1, y2⟩ := y
  dsimp only at *
  rcases q with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 h2 <;> unfold cl <;> dsimp only <;> split_ifs <;> omega

def cnt (y : ℤ × ℤ) (p : ℕ → ℤ × ℤ) (m : ℕ) : ℤ := ∑ i ∈ range m, cl y (p i) (p (i + 1))

section
variable {y y' : ℤ × ℤ} {p : ℕ → ℤ × ℤ} {m : ℕ}

theorem cnt_side (off : ∀ i, i ≤ m → p i ≠ y) : cnt (y.1 + 1, y.2) p m = cnt y p m := sum_congr rfl fun i hi => cl_side (off _ (mem_range.1 hi).le) (off _ (mem_range.1 hi))

theorem cnt_up (x : ℤ) (hx : x = y.1 ∨ x = y.1 - 1) (st : ∀ i, i < m → Nb (p i) (p (i + 1))) (off : ∀ i, i ≤ m → p i ≠ y) (off' : ∀ i, i ≤ m → p i ≠ (x, y.2 + 1)) (s : y.2 + 1 < (p 0).2) (e : (p m).2 ≤ y.2) :
    cnt (x, y.2 + 1) p m = cnt y p m := by
  have h : cnt (x, y.2 + 1) p m - cnt y p m = (if (p m).2 = y.2 + 1 ∧ (p m).1 < x then 1 else 0) - (if (p 0).2 = y.2 + 1 ∧ (p 0).1 < x then 1 else 0) := by
    unfold cnt
    rw [← sum_sub_distrib, sum_congr rfl fun i hi => cl_up x hx (st i (mem_range.1 hi)) (off _ (mem_range.1 hi).le) (off _ (mem_range.1 hi)) (off' _ (mem_range.1 hi).le) (off' _ (mem_range.1 hi)),
      sum_range_sub (fun i => if (p i).2 = y.2 + 1 ∧ (p i).1 < x then (1 : ℤ) else 0)]
  rw [if_neg (by omega), if_neg (by omega)] at h; linarith

theorem cnt_nb (h : Nb y y') (st : ∀ i, i < m → Nb (p i) (p (i + 1))) (off : ∀ i, i ≤ m → p i ≠ y) (off' : ∀ i, i ≤ m → p i ≠ y') (s : y.2 < (p 0).2) (s' : y'.2 < (p 0).2) (e : (p m).2 ≤ y.2) (e' : (p m).2 ≤ y'.2) : cnt y p m = cnt y' p m := by
  rcases nb_cases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have q : y' = (y.1 + 1, y.2) := Prod.ext h1 h2
    rw [q]; exact (cnt_side off).symm
  · have q : y' = (y.1, y.2 + 1) := Prod.ext h1 h2
    subst q; exact (cnt_up _ (Or.inl rfl) st off off' s' e).symm
  · have q : y' = (y.1 - 1, y.2 + 1) := Prod.ext h1 h2
    subst q; exact (cnt_up _ (Or.inr rfl) st off off' s' e).symm
  · have q : y = (y'.1 + 1, y'.2) := Prod.ext (by dsimp only; omega) h2.symm
    rw [q]; exact cnt_side off'
  · have q : y = (y'.1, y'.2 + 1) := Prod.ext h1.symm (by dsimp only; omega)
    subst q; exact cnt_up _ (Or.inl rfl) st off' off s e'
  · have q : y = (y'.1 - 1, y'.2 + 1) := Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    subst q; exact cnt_up _ (Or.inr rfl) st off' off s e'
end

end KagomeFront
