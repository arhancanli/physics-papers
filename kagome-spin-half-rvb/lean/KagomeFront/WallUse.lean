/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WallTri

/-! # Steps of an edge, seen from both ends -/

namespace KagomeFront

open Win Finset

theorem fine_use {X v : ℤ × ℤ} {d : ℕ} (d3 : d < 3) {f : ℤ} (h : Uses (X, d) v (v + u f)) {s : Win.Step} (hs : s ∈ fine X d) : s ∈ fine v (dir6 f) := by
  rw [u_dir6] at h
  have f6 := dir6_lt f
  generalize dir6 f = d' at h f6 ⊢
  obtain ⟨x, y⟩ := X; obtain ⟨a, b⟩ := v; obtain ⟨⟨p, r⟩, k⟩ := s
  interval_cases d <;> interval_cases d' <;> simp only [Uses, go, U, Prod.mk.injEq, Prod.mk_add_mk] at h <;> first | (exfalso; omega) | (simp [go, U, fine, Win.stp, org] at hs ⊢; omega)

theorem uses_swap {s : Win.Step} {v w : ℤ × ℤ} (h : Uses s v w) : Uses s w v := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact .inr ⟨a, b⟩
  · exact .inl ⟨a, b⟩

/-- the same edge from its other end -/
theorem w_fine_back {v : ℤ × ℤ} {f : ℤ} {s : Win.Step} (h : s ∈ fine (v + u f) (dir6 (f - 3))) : s ∈ fine v (dir6 f) := by
  rw [u_dir6, show dir6 (f - 3) = (dir6 f + 3) % 6 by unfold dir6; omega] at h
  have f6 := dir6_lt f
  generalize dir6 f = d at h f6 ⊢
  obtain ⟨x, y⟩ := v; obtain ⟨⟨p, r⟩, k⟩ := s
  interval_cases d <;> simp [go, U, fine, Win.stp, org] at h ⊢ <;> omega

end KagomeFront
