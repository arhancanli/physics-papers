/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WallOuter

/-! # Corners and sides of coarse triangles -/

namespace KagomeFront

open Win Finset

theorem corner_adv (g : ℤ) {A : Tri} {v w : ℤ × ℤ} (hv : v ∈ corners A) (hw : w ∈ corners A) : advance g v ≤ advance g w + 1 := by
  obtain ⟨⟨a, b⟩, t⟩ := A
  obtain ⟨v1, v2⟩ := v
  obtain ⟨w1, w2⟩ := w
  unfold advance adv
  cases t
  · rw [mem_dn] at hv hw; dsimp only at hv hw ⊢; split_ifs <;> omega
  · rw [mem_up] at hv hw; dsimp only at hv hw ⊢; split_ifs <;> omega

theorem corner_four {A : Tri} {x y v q : ℤ × ℤ} (hx : x ∈ corners A) (hy : y ∈ corners A) (hv : v ∈ corners A) (hq : q ∈ corners A) (xy : x ≠ y) (vx : v ≠ x) (vy : v ≠ y) : q = x ∨ q = y ∨ q = v := by
  obtain ⟨⟨a, b⟩, t⟩ := A
  obtain ⟨v1, v2⟩ := v
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  obtain ⟨q1, q2⟩ := q
  simp only [ne_eq, Prod.mk.injEq] at xy vx vy ⊢
  cases t
  · rw [mem_dn] at hx hy hv hq; dsimp only at hx hy hv hq; omega
  · rw [mem_up] at hx hy hv hq; dsimp only at hx hy hv hq; omega

theorem side_ends {A : Tri} {X : ℤ × ℤ} {d : ℕ} (d3 : d < 3) (h : ((X, d) : Win.Step) ∈ sides A) : X ∈ corners A ∧ X + U d ∈ corners A := by
  obtain ⟨⟨a, b⟩, t⟩ := A
  obtain ⟨x, y⟩ := X
  interval_cases d <;> cases t <;> simp [sides] at h <;> simp [mem_up, mem_dn, U] <;> omega

end KagomeFront
