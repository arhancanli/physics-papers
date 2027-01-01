/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WallUse

/-! # Coarse triangles at a node -/

namespace KagomeFront

open Win Finset

/-- the coarse triangle at `X` between the directions `d` and `d + 1` -/
def tri (X : ℤ × ℤ) : ℕ → Tri
  | 0 => (X, true) | 1 => (X, false) | 2 => ((X.1 - 1, X.2), true) | 3 => ((X.1, X.2 - 1), false) | 4 => ((X.1, X.2 - 1), true) | _ => ((X.1 + 1, X.2 - 1), false)

theorem tri_a (X : ℤ × ℤ) {d : ℕ} (d6 : d < 6) : Win.stp X d ∈ sides (tri X d) := by
  obtain ⟨x, y⟩ := X
  interval_cases d <;> simp [tri, Win.stp, go, U, sides] <;> omega

theorem tri_b (X : ℤ × ℤ) {d : ℕ} (d6 : d < 6) : Win.stp X ((d + 1) % 6) ∈ sides (tri X d) := by
  obtain ⟨x, y⟩ := X
  interval_cases d <;> simp [tri, Win.stp, go, U, sides] <;> omega

theorem tri_ne (X : ℤ × ℤ) {d : ℕ} (d6 : d < 6) : tri X ((d + 1) % 6) ≠ tri X d := by
  obtain ⟨x, y⟩ := X
  interval_cases d <;> simp [tri]

theorem tri_corner (X : ℤ × ℤ) {d : ℕ} (d6 : d < 6) : X + U d ∈ corners (tri X d) := by
  obtain ⟨x, y⟩ := X
  interval_cases d <;> simp [tri, U, mem_up, mem_dn] <;> omega

theorem tri_of {X : ℤ × ℤ} {d : ℕ} (d6 : d < 6) {A : Tri} (h : X ∈ corners A) (h' : X + U d ∈ corners A) : A = tri X d ∨ A = tri X ((d + 5) % 6) := by
  obtain ⟨x, y⟩ := X; obtain ⟨⟨a, b⟩, t⟩ := A
  cases t
  · rw [mem_dn] at h h'
    interval_cases d <;> simp [tri, U] at h h' ⊢ <;> omega
  · rw [mem_up] at h h'
    interval_cases d <;> simp [tri, U] at h h' ⊢ <;> omega

theorem w_uses_stp {X v w : ℤ × ℤ} {d : ℕ} (d6 : d < 6) : Uses (Win.stp X d) v w ↔ (v = X ∧ w = X + U d) ∨ (w = X ∧ v = X + U d) := by
  obtain ⟨x, y⟩ := X; obtain ⟨a, b⟩ := v; obtain ⟨a', b'⟩ := w
  interval_cases d <;> simp [Uses, Win.stp, go, U] <;> omega

theorem dir6_succ (f : ℤ) : dir6 (f + 1) = (dir6 f + 1) % 6 := by unfold dir6; omega

theorem dir6_pred (f : ℤ) : dir6 (f - 1) = (dir6 f + 5) % 6 := by unfold dir6; omega

theorem sides_tri {X : ℤ × ℤ} {d : ℕ} (d6 : d < 6) {x : Win.Step} (h : x ∈ sides (tri X d)) : x = Win.stp X d ∨ x = Win.stp X ((d + 1) % 6) ∨ x = Win.stp (X + U d) ((d + 2) % 6) := by
  obtain ⟨a, b⟩ := X; obtain ⟨⟨p, r⟩, k⟩ := x
  interval_cases d <;> simp [tri, Win.stp, go, U, sides] at h ⊢ <;> omega

theorem tri_mem {X v : ℤ × ℤ} {d : ℕ} (d6 : d < 6) (h : v ∈ corners (tri X d)) : v = X ∨ v = X + U d ∨ v = X + U ((d + 1) % 6) := by
  obtain ⟨a, b⟩ := X; obtain ⟨p, r⟩ := v
  interval_cases d <;> simp [tri, U, mem_up, mem_dn] at h ⊢ <;> omega

theorem same_tri {A C : Tri} {x : Win.Step} (h : x ∈ sides A) (c : x ∈ sides C) (e : A.2 = C.2) : A = C := by
  obtain ⟨⟨a, b⟩, t⟩ := A; obtain ⟨⟨a', b'⟩, t'⟩ := C; obtain ⟨⟨p, r⟩, k⟩ := x
  obtain rfl : t = t' := e
  have q : a = a' ∧ b = b' := by
    rcases sides_cases h with ⟨t1, h1⟩ | ⟨t1, h1⟩ <;> rcases sides_cases c with ⟨t2, h2⟩ | ⟨t2, h2⟩
    · omega
    · exact absurd (t1.symm.trans t2) (by decide)
    · exact absurd (t1.symm.trans t2) (by decide)
    · omega
  rw [q.1, q.2]

/-- an edge has two coarse triangles -/
theorem two_tri {A A' C : Tri} {x : Win.Step} (h : x ∈ sides A) (h' : x ∈ sides A') (c : x ∈ sides C) (ne : A ≠ A') : C = A ∨ C = A' := by
  by_cases k : C.2 = A.2
  · exact .inl (same_tri c h k)
  · refine .inr (same_tri c h' ?_)
    have n : A.2 ≠ A'.2 := fun z => ne (same_tri h h' z)
    revert k n
    cases C.2 <;> cases A.2 <;> cases A'.2 <;> simp

theorem fine_of_stp {p X : ℤ × ℤ} {f : ℤ} {d : ℕ} (d3 : d < 3) (q : ((X, d) : Win.Step) = Win.stp p (dir6 f)) {s : Win.Step} (hs : s ∈ fine X d) : s ∈ fine p (dir6 f) :=
  fine_use d3 (by rw [q, w_uses_stp (dir6_lt _), ← u_dir6]; exact .inl ⟨rfl, rfl⟩) hs

/-- a window that reaches a set of coarse triangles without starting there comes in through a step of an edge between it and the rest -/
theorem entry {M : Set Win.Step} {p : ℤ × ℤ} {d : ℕ} (S : Set Tri) (sd : ∀ T, Near p d T → Win.stp p d ∈ sides T → co T ∉ S) {T : Tri} (h : InWin M p d T) : co T ∈ S →
    ∃ T₁ T₂ s, InWin M p d T₁ ∧ co T₁ ∉ S ∧ co T₂ ∈ S ∧ s ∈ sides T₁ ∧ s ∈ sides T₂ ∧ s ∉ M ∧ ∃ X : ℤ × ℤ, ∃ d' < 3, s ∈ fine X d' ∧ ((X, d') : Win.Step) ∈ sides (co T₁) ∧ ((X, d') : Win.Step) ∈ sides (co T₂) := by
  induction h with
  | seed T a b => exact fun c => absurd c (sd T a b)
  | pass T T' s w h1 h2 h3 nr ih =>
    intro c
    by_cases k : co T ∈ S
    · exact ih k
    · rcases co_pass h1 h3 with q | q
      · exact absurd (q ▸ c) k
      · exact ⟨T, T', s, w, k, c, h1, h3, h2, q⟩

end KagomeFront
#print axioms KagomeFront.entry
#print axioms KagomeFront.fine_use
