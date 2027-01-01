/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! # The triangular lattice, directions with winding, and the class of a vector

Points are pairs of integers.  `u d` is the unit vector of direction `d`, an integer: `d` counts full turns, `u (d + 6) = u d`.
`cls x y` is one of twelve classes: `0, 2, ..., 10` are the six rays, `1, 3, ..., 11` the open sectors between them. -/

namespace KagomeFront

/-- first coordinate of the unit vector of direction `d` -/
def ux (d : ℤ) : ℤ :=
  if d % 6 = 0 then 1 else if d % 6 = 1 then 0 else if d % 6 = 2 then -1
  else if d % 6 = 3 then -1 else if d % 6 = 4 then 0 else 1

/-- second coordinate of the unit vector of direction `d` -/
def uy (d : ℤ) : ℤ :=
  if d % 6 = 0 then 0 else if d % 6 = 1 then 1 else if d % 6 = 2 then 1
  else if d % 6 = 3 then 0 else if d % 6 = 4 then -1 else -1

/-- the unit vector of direction `d`: `(1,0), (0,1), (-1,1), (-1,0), (0,-1), (1,-1)` for `d = 0, ..., 5` -/
def u (d : ℤ) : ℤ × ℤ := (ux d, uy d)

/-- advance towards a target line of direction `g + 1`: it is `1` on `u g` and `u (g-1)`, and `0` on `u (g+1)` -/
def adv (g x y : ℤ) : ℤ :=
  if g % 6 = 0 then x else if g % 6 = 1 then x + y else if g % 6 = 2 then y
  else if g % 6 = 3 then -x else if g % 6 = 4 then -x - y else -y

/-- the advance of a point -/
def advance (g : ℤ) (v : ℤ × ℤ) : ℤ := adv g v.1 v.2

/-- the class of the vector `(x, y)`, not zero -/
def cls (x y : ℤ) : ℤ :=
  if y = 0 then (if 0 < x then 0 else 6)
  else if 0 < y then
    (if 0 < x then 1 else if x = 0 then 2 else if 0 < x + y then 3 else if x + y = 0 then 4 else 5)
  else (if x < 0 then 7 else if x = 0 then 8 else if x + y < 0 then 9 else if x + y = 0 then 10 else 11)

theorem u_cases (d : ℤ) :
    (d % 6 = 0 ∧ ux d = 1 ∧ uy d = 0) ∨ (d % 6 = 1 ∧ ux d = 0 ∧ uy d = 1) ∨
    (d % 6 = 2 ∧ ux d = -1 ∧ uy d = 1) ∨ (d % 6 = 3 ∧ ux d = -1 ∧ uy d = 0) ∨
    (d % 6 = 4 ∧ ux d = 0 ∧ uy d = -1) ∨ (d % 6 = 5 ∧ ux d = 1 ∧ uy d = -1) := by
  unfold ux uy
  split_ifs <;> omega

theorem cls_cases (x y : ℤ) (h : ¬(x = 0 ∧ y = 0)) :
    (cls x y = 0 ∧ y = 0 ∧ 0 < x) ∨ (cls x y = 1 ∧ 0 < y ∧ 0 < x) ∨ (cls x y = 2 ∧ 0 < y ∧ x = 0) ∨
    (cls x y = 3 ∧ x < 0 ∧ 0 < x + y) ∨ (cls x y = 4 ∧ 0 < y ∧ x + y = 0) ∨ (cls x y = 5 ∧ 0 < y ∧ x + y < 0) ∨
    (cls x y = 6 ∧ y = 0 ∧ x < 0) ∨ (cls x y = 7 ∧ y < 0 ∧ x < 0) ∨ (cls x y = 8 ∧ y < 0 ∧ x = 0) ∨
    (cls x y = 9 ∧ 0 < x ∧ x + y < 0) ∨ (cls x y = 10 ∧ y < 0 ∧ x + y = 0) ∨ (cls x y = 11 ∧ y < 0 ∧ 0 < x + y) := by
  unfold cls
  split_ifs <;> first
    | (left; omega)
    | (right; left; omega)
    | (right; right; left; omega)
    | (right; right; right; left; omega)
    | (right; right; right; right; left; omega)
    | (right; right; right; right; right; left; omega)
    | (right; right; right; right; right; right; left; omega)
    | (right; right; right; right; right; right; right; left; omega)
    | (right; right; right; right; right; right; right; right; left; omega)
    | (right; right; right; right; right; right; right; right; right; left; omega)
    | (right; right; right; right; right; right; right; right; right; right; left; omega)
    | (right; right; right; right; right; right; right; right; right; right; right; omega)

theorem ux_add_three (d : ℤ) : ux (d + 3) = -ux d := by
  rcases u_cases d with h | h | h | h | h | h <;> rcases u_cases (d + 3) with k | k | k | k | k | k <;> omega

theorem uy_add_three (d : ℤ) : uy (d + 3) = -uy d := by
  rcases u_cases d with h | h | h | h | h | h <;> rcases u_cases (d + 3) with k | k | k | k | k | k <;> omega

/-- One step between two non-zero vectors changes the class by `-2, ..., 2`, modulo `12`. -/
theorem cls_step (x y d : ℤ) (h0 : ¬(x = 0 ∧ y = 0)) (h1 : ¬(x + ux d = 0 ∧ y + uy d = 0)) :
    (cls (x + ux d) (y + uy d) - cls x y + 2) % 12 ≤ 4 := by
  rcases u_cases d with ⟨-, hx, hy⟩ | ⟨-, hx, hy⟩ | ⟨-, hx, hy⟩ | ⟨-, hx, hy⟩ | ⟨-, hx, hy⟩ | ⟨-, hx, hy⟩ <;>
    rw [hx, hy] at h1 ⊢ <;>
    rcases cls_cases x y h0 with h | h | h | h | h | h | h | h | h | h | h | h <;>
    rcases cls_cases _ _ h1 with k | k | k | k | k | k | k | k | k | k | k | k <;> omega

/-- The unit vector of direction `d` has the class `2 d`, modulo `12`. -/
theorem cls_u (d : ℤ) : (2 * d - cls (ux d) (uy d)) % 12 = 0 := by
  have h : ¬(ux d = 0 ∧ uy d = 0) := by rcases u_cases d with h | h | h | h | h | h <;> omega
  rcases u_cases d with k | k | k | k | k | k <;>
    rcases cls_cases _ _ h with h | h | h | h | h | h | h | h | h | h | h | h <;> omega

/-- Vectors that do not go back from the target line have one of seven neighbouring classes. -/
theorem cls_half (g x y : ℤ) (h0 : ¬(x = 0 ∧ y = 0)) (h : 0 ≤ adv g x y) :
    (cls x y - (2 * g - 4)) % 12 ≤ 6 := by
  unfold adv at h
  split_ifs at h <;>
    rcases cls_cases x y h0 with k | k | k | k | k | k | k | k | k | k | k | k <;> omega

theorem adv_add (g x y x' y' : ℤ) : adv g (x + x') (y + y') = adv g x y + adv g x' y' := by
  unfold adv
  split_ifs <;> omega

theorem adv_sub (g x y x' y' : ℤ) : adv g (x - x') (y - y') = adv g x y - adv g x' y' := by
  unfold adv
  split_ifs <;> omega

/-- Only the directions `g` and `g - 1`, modulo `6`, lead towards the target line. -/
theorem adv_u_pos (g d : ℤ) (h : 0 < adv g (ux d) (uy d)) : (d - g) % 6 = 0 ∨ (d - g) % 6 = 5 := by
  unfold adv at h
  rcases u_cases d with k | k | k | k | k | k <;> split_ifs at h <;> omega

theorem adv_u_self (g d : ℤ) (h : d = g) : adv g (ux d) (uy d) = 1 := by
  unfold adv
  rcases u_cases d with k | k | k | k | k | k <;> split_ifs <;> omega

end KagomeFront
