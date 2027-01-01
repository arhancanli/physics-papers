/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.DeadNew
import KagomeFront.WallTri

/-! # The border of the patch: what is checked for `Board.Around`

Frame: the lost edge goes from `(0, 0)` to `(1, 0)`.  `T'` a triangle of the patch, `T` the triangle on the other side of `s`, `q` a corner of the coarse triangle of `T` that is no corner of the one of `T'`.  `fin_around`: `q` is dead in every table, or `s` is one of the
steps that are cut for certain (`CorE`: the two edges at the corner where the present ray begins; `RoofE`; the fence), or `T'` lies on the other side of this corner. -/

namespace KagomeFront

open Win Pic

/-- the three corners as a list -/
abbrev clT (T : Tri) : List (ℤ × ℤ) := [T.1, (T.1.1, T.1.2 + 1), if T.2 = true then (T.1.1 + 1, T.1.2) else (T.1.1 - 1, T.1.2 + 1)]
theorem cl_mem {T : Tri} {v : ℤ × ℤ} (h : v ∈ corners T) : v ∈ clT T := by
  rw [List.mem_cons, List.mem_cons, List.mem_singleton]; exact h

/-- the two triangles at a step -/
abbrev two (s : Win.Step) : List Tri := if s.2 = 0 then [(s.1, true), ((s.1.1 + 1, s.1.2 - 1), false)] else if s.2 = 1 then [(s.1, true), (s.1, false)] else [((s.1.1 - 1, s.1.2), true), (s.1, false)]
theorem two_mem {s : Win.Step} {T : Tri} (h : s ∈ sides T) : T ∈ two s ∧ s.2 < 3 := by
  obtain ⟨⟨x, y⟩, b⟩ := T
  cases b <;> simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at h <;> rcases h with rfl | rfl | rfl <;> simp [two]

abbrev sh (t : ℕ) (T : Tri) : Tri := ((T.1.1 + (t : ℤ), T.1.2), T.2)

instance (T : Tri) : Decidable (Half T) := inferInstanceAs (Decidable (if T.2 = true then 0 ≤ T.1.1 else 1 ≤ T.1.1))
instance (T : Tri) : Decidable (Half2 T) := inferInstanceAs (Decidable (0 ≤ T.1.1 + T.1.2))
instance (a m : ℤ) (q : ℤ × ℤ) : Decidable (Behind a m q) := inferInstanceAs (Decidable (if a = -1 then q.1 + q.2 ≤ -1 - m ∨ q.1 ≤ -2 - m else q.1 ≤ -1 - m ∨ q.1 + q.2 ≤ -2 - m))

/-- the edge that arrives at the corner `(-m, 0)` and the overshoot behind it -/
abbrev CorE (m : ℕ) (a : ℤ) : List Win.Step := fine ((-(m : ℤ), 0) - u a) (dir6 a) ++ fine (-(m : ℤ), 0) (dir6 a)
def SideOK (a : ℤ) (T : Tri) : Prop := if a = -1 then Half2 T else Half T
instance (a : ℤ) (T : Tri) : Decidable (SideOK a T) := inferInstanceAs (Decidable (if a = -1 then Half2 T else Half T))
/-- one of the other two corners has the property `P` -/
def Oth (T : Tri) (q : ℤ × ℤ) (P : ℤ × ℤ → Prop) : Prop := ∀ v ∈ clT (co T), ∀ w ∈ clT (co T), v = q ∨ w = q ∨ v = w ∨ P v ∨ P w
instance (T : Tri) (q : ℤ × ℤ) (P : ℤ × ℤ → Prop) [DecidablePred P] : Decidable (Oth T q P) := inferInstanceAs (Decidable (∀ v ∈ clT (co T), ∀ w ∈ clT (co T), v = q ∨ w = q ∨ v = w ∨ P v ∨ P w))
def RoofE (lo : ℤ) (s : Win.Step) : Prop := ∃ x ∈ [(-2 : ℤ), -1, 0, 1], -lo ≤ x ∧ s ∈ fine (x, 1) 3
instance (lo : ℤ) (s : Win.Step) : Decidable (RoofE lo s) := inferInstanceAs (Decidable (∃ x ∈ [(-2 : ℤ), -1, 0, 1], -lo ≤ x ∧ s ∈ fine (x, 1) 3))
def UpOK (lo : ℤ) (T : Tri) (s : Win.Step) (q : ℤ × ℤ) : Prop := q.2 < 2 ∨ RoofE lo s ∨ Oth T q fun v => 2 ≤ v.2
instance (lo : ℤ) (T : Tri) (s : Win.Step) (q : ℤ × ℤ) : Decidable (UpOK lo T s q) := inferInstanceAs (Decidable (q.2 < 2 ∨ RoofE lo s ∨ Oth T q fun v => 2 ≤ v.2))
def RiOK (T : Tri) (s : Win.Step) (q : ℤ × ℤ) : Prop := q.1 + q.2 < 3 ∨ s ∈ fine (2, 0) 2 ∨ Oth T q fun v => 3 ≤ v.1 + v.2
instance (T : Tri) (s : Win.Step) (q : ℤ × ℤ) : Decidable (RiOK T s q) := inferInstanceAs (Decidable (q.1 + q.2 < 3 ∨ s ∈ fine (2, 0) 2 ∨ Oth T q fun v => 3 ≤ v.1 + v.2))
/-- the corner `(-m, 0)`, `m = r + i / 3`, with the turn `a`: the shield does not reach `q`, or `s` is cut, or `T'` is on the other side -/
def FinR (i : ℕ) (T' T : Tri) (s : Win.Step) (q : ℤ × ℤ) (r : ℕ) (a : ℤ) : Prop := ((a = 1 → Pic.dead r i (q.1 + ((i / 3 : ℕ) : ℤ), q.2) = true) ∧ ¬ Behind a ((r : ℤ) + ((i / 3 : ℕ) : ℤ)) q ∧ UpOK ((min (r + i / 3) 2 : ℕ) : ℤ) T s q) ∨
  s ∈ CorE (r + i / 3) a ∨ (r + i / 3 = 0 ∧ ¬ SideOK a T')
instance (i : ℕ) (T' T : Tri) (s : Win.Step) (q : ℤ × ℤ) (r : ℕ) (a : ℤ) : Decidable (FinR i T' T s q r a) := inferInstanceAs (Decidable (((a = 1 → Pic.dead r i (q.1 + ((i / 3 : ℕ) : ℤ), q.2) = true) ∧ ¬ Behind a ((r : ℤ) + ((i / 3 : ℕ) : ℤ)) q ∧ UpOK ((min (r + i / 3) 2 : ℕ) : ℤ) T s q) ∨
  s ∈ CorE (r + i / 3) a ∨ (r + i / 3 = 0 ∧ ¬ SideOK a T')))
def FinQ (i : ℕ) (T' T : Tri) (s : Win.Step) (q : ℤ × ℤ) : Prop := Pic.dead 3 i (q.1 + ((i / 3 : ℕ) : ℤ), q.2) = true ∧ RiOK T s q ∧ (¬ Behind (-1) 3 q ∧ ¬ Behind 0 3 q ∧ UpOK 2 T s q) ∧ ∀ r < 3, ∀ a ∈ [(1 : ℤ), -1, -2], FinR i T' T s q r a
instance (i : ℕ) (T' T : Tri) (s : Win.Step) (q : ℤ × ℤ) : Decidable (FinQ i T' T s q) := inferInstanceAs (Decidable (Pic.dead 3 i (q.1 + ((i / 3 : ℕ) : ℤ), q.2) = true ∧ RiOK T s q ∧ (¬ Behind (-1) 3 q ∧ ¬ Behind 0 3 q ∧ UpOK 2 T s q) ∧ ∀ r < 3, ∀ a ∈ [(1 : ℤ), -1, -2], FinR i T' T s q r a))

/-- `s` lies on a coarse edge -/
def Crs (s : Win.Step) : Prop := if s.2 = 0 then s.1.2 % 3 = 0 else if s.2 = 1 then s.1.1 % 3 = 0 else (s.1.1 + s.1.2) % 3 = 0
instance (s : Win.Step) : Decidable (Crs s) := inferInstanceAs (Decidable (if s.2 = 0 then s.1.2 % 3 = 0 else if s.2 = 1 then s.1.1 % 3 = 0 else (s.1.1 + s.1.2) % 3 = 0))
theorem crs_of {X : ℤ × ℤ} {d : ℕ} (d3 : d < 3) {s : Win.Step} (h : s ∈ fine X d) : Crs s := by
  obtain ⟨x, y⟩ := X
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl <;> simp only [fine, List.mem_cons, List.not_mem_nil, or_false] at h
  · rcases h with rfl | rfl | rfl <;> (change (3 * y + _ * (0 : ℤ)) % 3 = 0; omega)
  · rcases h with rfl | rfl | rfl <;> (change (3 * x + _ * (0 : ℤ)) % 3 = 0; omega)
  · rcases h with rfl | rfl | rfl <;> (change (3 * x + _ * (-1 : ℤ) + (3 * y + _ * (1 : ℤ))) % 3 = 0; omega)

def FinT (i : ℕ) (T' : Tri) : Prop := ∀ s ∈ sides T', Crs s → ∀ T ∈ two s, T = T' ∨ ∀ q ∈ clT (co T), CornerAt T' q ∨ FinQ i T' T s q
instance (i : ℕ) (T' : Tri) : Decidable (FinT i T') := inferInstanceAs (Decidable (∀ s ∈ sides T', Crs s → ∀ T ∈ two s, T = T' ∨ ∀ q ∈ clT (co T), CornerAt T' q ∨ FinQ i T' T s q))

/-- the 62 triangles of the patch, each once -/
def P0 : List Tri := [((-1, 0), true), ((-2, 0), true), ((-1, -1), true), ((-1, 0), false), ((-1, -1), false), ((0, -1), false), ((0, 0), true), ((0, -1), true), ((0, 0), false), ((1, -1), false), ((1, 0), true), ((1, -1), true), ((1, 0), false), ((2, -1), false), ((2, 0), true), ((2, -1), true), ((2, 0), false), ((3, -1), false), ((-2, 1), true), ((-3, 1), true), ((-2, 1), false), ((-2, 0), false), ((-1, 1), true), ((-1, 1), false), ((0, 1), true), ((0, 1), false), ((1, 1), true), ((1, 1), false), ((2, 1), true), ((2, 1), false), ((3, 0), false), ((-2, 2), true), ((-3, 2), true), ((-2, 2), false), ((-1, 2), true), ((-1, 2), false), ((0, 2), true), ((0, 2), false), ((1, 2), true), ((1, 2), false), ((-2, -1), true), ((-1, -2), true), ((-1, -2), false), ((0, -2), false), ((0, -2), true), ((1, -2), false), ((1, -2), true), ((2, -2), false), ((2, -2), true), ((3, -2), false), ((3, -1), true), ((3, -2), true), ((4, -2), false), ((0, -3), true), ((0, -3), false), ((1, -3), false), ((1, -3), true), ((2, -3), false), ((2, -3), true), ((3, -3), false), ((3, -3), true), ((4, -3), false)]
theorem patch_sub : ∀ P ∈ patch 0, P ∈ P0 := by decide +kernel

def FinI (i : ℕ) : Prop := ∀ P ∈ P0, FinT i (sh (i % 3) P)
instance (i : ℕ) : Decidable (FinI i) := inferInstanceAs (Decidable (∀ P ∈ P0, FinT i (sh (i % 3) P)))

end KagomeFront
