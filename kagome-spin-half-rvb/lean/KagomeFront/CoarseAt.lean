/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.BoardFrame

/-! # The coarse triangle of a window triangle

`CornerAt T v`: the node `v` is a corner of the coarse triangle that contains the fine triangle `T` (`T` lies in the hexagon of three fine steps round `3 v`).  `CornerAt.two`: two corners are equal or neighbours.
**`Near.cover`**: the coarse triangle of every triangle of the patch of a step of the edge `(X, d)` contains an end of this edge.  `at_frame`: corners under the motions of `WindowTurn`.
**`win_half`**: if the line through the begin of the edge is cut for one edge on both sides, the window stays on its side. -/

namespace KagomeFront

open Win

/-- `v` is a corner of the coarse triangle that contains `T` -/
def CornerAt (T : Tri) (v : ℤ × ℤ) : Prop :=
  (if T.2 = true then -3 ≤ T.1.1 - 3 * v.1 ∧ T.1.1 - 3 * v.1 ≤ 2 else -2 ≤ T.1.1 - 3 * v.1 ∧ T.1.1 - 3 * v.1 ≤ 3) ∧ -3 ≤ T.1.2 - 3 * v.2 ∧ T.1.2 - 3 * v.2 ≤ 2 ∧
    -3 ≤ T.1.1 - 3 * v.1 + (T.1.2 - 3 * v.2) ∧ T.1.1 - 3 * v.1 + (T.1.2 - 3 * v.2) ≤ 2

instance (T : Tri) (v : ℤ × ℤ) : Decidable (CornerAt T v) := by delta CornerAt; infer_instance

theorem at_up {x y : ℤ} {v : ℤ × ℤ} : CornerAt ((x, y), true) v ↔ (-3 ≤ x - 3 * v.1 ∧ x - 3 * v.1 ≤ 2) ∧ -3 ≤ y - 3 * v.2 ∧ y - 3 * v.2 ≤ 2 ∧ -3 ≤ x - 3 * v.1 + (y - 3 * v.2) ∧ x - 3 * v.1 + (y - 3 * v.2) ≤ 2 := Iff.rfl
theorem at_down {x y : ℤ} {v : ℤ × ℤ} : CornerAt ((x, y), false) v ↔ (-2 ≤ x - 3 * v.1 ∧ x - 3 * v.1 ≤ 3) ∧ -3 ≤ y - 3 * v.2 ∧ y - 3 * v.2 ≤ 2 ∧ -3 ≤ x - 3 * v.1 + (y - 3 * v.2) ∧ x - 3 * v.1 + (y - 3 * v.2) ≤ 2 := Iff.rfl

/-- two corners are equal or neighbours -/
theorem CornerAt.two {T : Tri} {v w : ℤ × ℤ} (h : CornerAt T v) (k : CornerAt T w) : w = v ∨ ∃ e < 6, w = v + U e := by
  obtain ⟨⟨x, y⟩, b⟩ := T
  obtain ⟨v1, v2⟩ := v
  obtain ⟨w1, w2⟩ := w
  have a : -1 ≤ w1 - v1 ∧ w1 - v1 ≤ 1 ∧ -1 ≤ w2 - v2 ∧ w2 - v2 ≤ 1 ∧ -1 ≤ w1 - v1 + (w2 - v2) ∧ w1 - v1 + (w2 - v2) ≤ 1 := by
    cases b
    · rw [at_down] at h k; dsimp only at h k; omega
    · rw [at_up] at h k; dsimp only at h k; omega
  rcases (show (w1 = v1 ∧ w2 = v2) ∨ (w1 = v1 + 1 ∧ w2 = v2 + 0) ∨ (w1 = v1 + 0 ∧ w2 = v2 + 1) ∨ (w1 = v1 + -1 ∧ w2 = v2 + 1) ∨ (w1 = v1 + -1 ∧ w2 = v2 + 0) ∨ (w1 = v1 + 0 ∧ w2 = v2 + -1) ∨ (w1 = v1 + 1 ∧ w2 = v2 + -1) by omega)
    with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨0, by norm_num, rfl⟩
  · exact Or.inr ⟨1, by norm_num, rfl⟩
  · exact Or.inr ⟨2, by norm_num, rfl⟩
  · exact Or.inr ⟨3, by norm_num, rfl⟩
  · exact Or.inr ⟨4, by norm_num, rfl⟩
  · exact Or.inr ⟨5, by norm_num, rfl⟩

theorem cover0 : ∀ d : ℕ, d < 6 → ∀ r : ℕ, r < 3 → ∀ P ∈ patch d, CornerAt ((P.1.1 + (r : ℤ) * (U d).1, P.1.2 + (r : ℤ) * (U d).2), P.2) (0, 0) ∨ CornerAt ((P.1.1 + (r : ℤ) * (U d).1, P.1.2 + (r : ℤ) * (U d).2), P.2) (U d) := by decide +kernel

/-- **every triangle of the patch lies in a coarse triangle at an end of the edge** -/
theorem Near.cover {X : ℤ × ℤ} {d r : ℕ} (d6 : d < 6) (r3 : r < 3) {T : Tri} (h : Near (org X d r) d T) : CornerAt T X ∨ CornerAt T (X + U d) := by
  have k := cover0 d d6 r r3 _ h
  obtain ⟨⟨x, y⟩, b⟩ := T
  obtain ⟨X1, X2⟩ := X
  have o1 : (org (X1, X2) d r).1 = 3 * X1 + (r : ℤ) * (U d).1 := rfl
  have o2 : (org (X1, X2) d r).2 = 3 * X2 + (r : ℤ) * (U d).2 := rfl
  have o3 : ((X1, X2) + U d).1 = X1 + (U d).1 := rfl
  have o4 : ((X1, X2) + U d).2 = X2 + (U d).2 := rfl
  dsimp only at k
  rw [o1, o2] at k
  generalize (r : ℤ) * (U d).1 = a1 at k
  generalize (r : ℤ) * (U d).2 = a2 at k
  rcases k with k | k
  · left
    cases b
    · rw [at_down] at k ⊢; dsimp only at k ⊢; omega
    · rw [at_up] at k ⊢; dsimp only at k ⊢; omega
  · right
    cases b
    · rw [at_down] at k ⊢; rw [o3, o4]; omega
    · rw [at_up] at k ⊢; rw [o3, o4]; omega

theorem inWin_near {M : Set Win.Step} {p : ℤ × ℤ} {d : ℕ} {T : Tri} (h : InWin M p d T) : Near p d T := by
  cases h <;> assumption

/-! ## Under a motion -/

theorem at_rot {T : Tri} {v : ℤ × ℤ} (h : CornerAt T v) : CornerAt (WinMove.rotT T) (WinMove.rot v) := by
  obtain ⟨⟨x, y⟩, b⟩ := T
  obtain ⟨v1, v2⟩ := v
  cases b
  · rw [at_down] at h; dsimp only at h
    change CornerAt ((-y - 1, x + y), true) (-v2, v1 + v2)
    rw [at_up]; dsimp only; omega
  · rw [at_up] at h; dsimp only at h
    change CornerAt ((-y, x + y), false) (-v2, v1 + v2)
    rw [at_down]; dsimp only; omega

theorem at_shift {T : Tri} {v : ℤ × ℤ} (Z : ℤ × ℤ) (h : CornerAt T v) : CornerAt ((WinMove.shift Z).t T) ((WinMove.shift Z).c v) := by
  obtain ⟨⟨x, y⟩, b⟩ := T
  obtain ⟨v1, v2⟩ := v
  obtain ⟨z1, z2⟩ := Z
  change CornerAt ((x + 3 * z1, y + 3 * z2), b) (v1 + z1, v2 + z2)
  cases b
  · rw [at_down] at h ⊢; dsimp only at h ⊢; omega
  · rw [at_up] at h ⊢; dsimp only at h ⊢; omega

theorem at_turns {T : Tri} {v : ℤ × ℤ} (h : CornerAt T v) : ∀ k, CornerAt ((WinMove.turns k).t T) ((WinMove.turns k).c v)
  | 0 => at_shift _ h
  | k + 1 => at_rot (at_turns h k)

theorem at_frame {T : Tri} {v : ℤ × ℤ} (D : ℤ) (Y : ℤ × ℤ) (h : CornerAt T v) : CornerAt ((WinMove.frame D Y).t T) ((WinMove.frame D Y).c v) := at_turns (at_shift _ h) _

/-! ## A cut line through the begin of the edge -/

/-- `T` lies right of the line through the origin in the direction 1 -/
def Half (T : Tri) : Prop := if T.2 = true then 0 ≤ T.1.1 else 1 ≤ T.1.1
theorem half_up {x y : ℤ} : Half ((x, y), true) ↔ 0 ≤ x := Iff.rfl
theorem half_down {x y : ℤ} : Half ((x, y), false) ↔ 1 ≤ x := Iff.rfl

theorem half_at {T : Tri} {v : ℤ × ℤ} (h : Half T) (k : CornerAt T v) : 0 ≤ v.1 := by
  obtain ⟨⟨x, y⟩, b⟩ := T
  cases b
  · rw [at_down] at k; rw [half_down] at h; omega
  · rw [at_up] at k; rw [half_up] at h; omega

theorem half_pass {T T' : Tri} {s : Win.Step} (h1 : s ∈ sides T) (h2 : s ∈ sides T') (h : Half T) (n : ¬ Half T') : s = ((0, T'.1.2), 1) := by
  obtain ⟨⟨x, y⟩, b⟩ := T
  obtain ⟨⟨x', y'⟩, b'⟩ := T'
  obtain ⟨⟨s1, s2⟩, s3⟩ := s
  cases b <;> cases b' <;> simp only [half_up, half_down] at h n <;> simp only [sides, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1 h2 ⊢ <;> omega

theorem patch_y : ∀ P ∈ patch 0, -3 ≤ P.1.2 ∧ P.1.2 ≤ 2 := by decide +kernel
theorem line_mem : ∀ k : ℕ, k < 6 → (((0 : ℤ), (k : ℤ) - 3), 1) ∈ fine (0, -1) 1 ++ fine (0, 0) 1 := by decide

/-- **the window does not cross the cut line** -/
theorem win_half {M : Set Win.Step} (h1 : ∀ x ∈ fine (0, -1) 1, x ∈ M) (h2 : ∀ x ∈ fine (0, 0) 1, x ∈ M) {p : ℤ × ℤ} (p1 : 0 ≤ p.1) (p2 : p.2 = 0) {T : Tri} (w : InWin M p 0 T) : Half T := by
  induction w with
  | seed T a b =>
    have b : (p, 0) ∈ sides T := b
    obtain ⟨⟨x, y⟩, t⟩ := T
    obtain ⟨q1, q2⟩ := p
    cases t <;> simp only [sides, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at b <;> dsimp only at p1 p2
    · rw [half_down]; omega
    · rw [half_up]; omega
  | pass T T' s _ a b c e ih =>
    by_contra n
    have hs := half_pass a c ih n
    obtain ⟨y1, y2⟩ := patch_y _ e
    dsimp only at y1 y2
    rw [p2] at y1 y2
    have m := line_mem (T'.1.2 + 3).toNat (by omega)
    rw [show (((T'.1.2 + 3).toNat : ℕ) : ℤ) - 3 = T'.1.2 by omega, ← hs] at m
    rcases List.mem_append.1 m with m | m
    · exact b (h1 s m)
    · exact b (h2 s m)

end KagomeFront

#print axioms KagomeFront.Near.cover
#print axioms KagomeFront.win_half
