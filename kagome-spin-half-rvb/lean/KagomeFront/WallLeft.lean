/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WallTools

/-! # Which nodes the window has as corners; a left corner at the front: see WallTools.lean -/

namespace KagomeFront

open Win Finset

namespace Board

variable {B : Board}

/-- which corner of a window triangle is an end of the lost edge -/
theorem front_node {i : ℕ} (o2 : B.o + 2 < B.n) {T : Tri} (h : T ∈ (B.bare i).win (B.stepAt i)) :
    ∃ v ∈ corners (co T), (∃ k, B.o ≤ k ∧ k ≤ B.o + 2 ∧ v = B.Γ.p k ∧ (k = B.o → i < 3)) ∨ (B.Γ.D (B.o + 1) ≠ B.Γ.D B.o ∧ v = B.Γ.fin B.o) := by
  have s1 := B.Γ.step B.o (by omega)
  have s2 := B.Γ.step (B.o + 1) (by omega)
  by_cases i0 : i / 3 = 0
  · rcases win_front h with c | c
    · rw [if_pos i0, add_zero] at c
      exact ⟨_, c, .inl ⟨B.o, le_rfl, by omega, rfl, fun _ => by omega⟩⟩
    · rw [if_pos i0, add_zero, ← s1] at c
      exact ⟨_, c, .inl ⟨B.o + 1, by omega, by omega, rfl, fun q => by omega⟩⟩
  · rcases win_front h with c | c
    · rw [if_neg i0, ← s1] at c
      exact ⟨_, c, .inl ⟨B.o + 1, by omega, by omega, rfl, fun q => by omega⟩⟩
    · rw [if_neg i0, ← s1] at c
      by_cases z : B.Γ.D (B.o + 1) = B.Γ.D B.o
      · rw [z] at s2
        rw [← s2] at c
        exact ⟨_, c, .inl ⟨B.o + 2, by omega, by omega, rfl, fun q => by omega⟩⟩
      · exact ⟨_, c, .inr ⟨z, rfl⟩⟩

/-- the corners of the window are near the front -/
theorem front_near {i : ℕ} (g : ℤ) {T : Tri} (h : T ∈ (B.bare i).win (B.stepAt i)) {v : ℤ × ℤ} (hv : v ∈ corners (co T)) : advance g (B.Γ.p B.o) - 3 ≤ advance g v ∧ advance g v ≤ advance g (B.Γ.p B.o) + 3 := by
  have n1 := adv_nb g (B.Γ.p B.o) (B.Γ.D B.o)
  have n2 := adv_nb g (B.Γ.p B.o + u (B.Γ.D B.o)) (B.Γ.D B.o)
  rcases win_front h with c | c <;> have q1 := corner_adv g c hv <;> have q2 := corner_adv g hv c <;> by_cases i0 : i / 3 = 0
  all_goals first | rw [if_pos i0, add_zero] at q1 q2 | rw [if_neg i0] at q1 q2
  all_goals omega

/-- **a left corner at the front**: the window of a step of the first edge stays on the left of the line that came in -/
theorem left_half (ao : B.a < B.o) {i : ℕ} (i3 : i < 3) (c1 : B.Γ.D (B.o - 1) < B.Γ.D B.o) (c2 : B.Γ.D B.o ≤ B.Γ.D (B.o - 1) + 2) {T : Tri} (h : T ∈ (B.bare i).win (B.stepAt i)) :
    ∀ v ∈ corners (co T), advance (B.Γ.D (B.o - 1) + 2) (B.Γ.p B.o) ≤ advance (B.Γ.D (B.o - 1) + 2) v := by
  have on := B.o_lt
  have i0 : i / 3 = 0 := by omega
  have o1 : B.o - 1 + 1 = B.o := by omega
  have top : advance (B.Γ.D (B.o - 1) + 2) (B.Γ.p B.o + u (B.Γ.D B.o)) = advance (B.Γ.D (B.o - 1) + 2) (B.Γ.p B.o) + 1 := by
    rw [adv_step, adv_dir]; split_ifs <;> omega
  have h' : InWin (B.bare i).M (B.stepAt i).1 (B.stepAt i).2 T := h
  clear h
  induction h' with
  | seed T nr sd =>
    intro v hv
    have f := mem_fine (X := B.Γ.p B.o + if i / 3 = 0 then 0 else u (B.Γ.D B.o)) (d := dir6 (B.Γ.D B.o)) (Nat.mod_lt i (by omega : 0 < 3))
    obtain ⟨-, c⟩ := at_fine (dir6_lt _) f sd
    rw [if_pos i0, add_zero, ← u_dir6] at c
    have := corner_adv (B.Γ.D (B.o - 1) + 2) (at_co c) hv
    omega
  | pass T T' s w h1 h2 h3 nr ih =>
    intro v hv
    by_contra lt
    rcases co_pass h1 h3 with q | ⟨X, d, d3, fs, a1, a2⟩
    · exact lt (ih v (q ▸ hv))
    obtain ⟨x1, x2⟩ := side_ends d3 a1
    obtain ⟨y1, y2⟩ := side_ends d3 a2
    have l1 := ih _ x1
    have l2 := ih _ x2
    have m1 := corner_adv (B.Γ.D (B.o - 1) + 2) y1 hv
    have m2 := corner_adv (B.Γ.D (B.o - 1) + 2) y2 hv
    have key : ∀ f : ℤ, s ∈ fine (B.Γ.p B.o) (dir6 f) → advance (B.Γ.D (B.o - 1) + 2) (B.Γ.p B.o + u f) = advance (B.Γ.D (B.o - 1) + 2) (B.Γ.p B.o) → False := fun f hf hz => by
      rw [adv_step, adv_dir] at hz
      have hz : (f - (B.Γ.D (B.o - 1) + 2)) % 6 = 1 ∨ (f - (B.Γ.D (B.o - 1) + 2)) % 6 = 4 := by split_ifs at hz <;> omega
      rcases hz with z | z
      · rw [show dir6 f = dir6 (B.Γ.D (B.o - 1) - 3) by unfold dir6; omega] at hf
        exact h2 (cut_back (k := B.o - 1) (by omega) (by omega) (by rw [o1]; exact hf))
      · rw [show dir6 f = dir6 (B.Γ.D (B.o - 1)) by unfold dir6; omega] at hf
        exact h2 (cut_tip (k := B.o - 1) (by omega) (by omega) (by rw [o1]; omega) (by rw [o1]; exact hf))
    have ud : U d = u (d : ℤ) := by rw [u_dir6]; congr 1; unfold dir6; omega
    rcases win_front (InWin.pass T T' s w h1 h2 h3 nr) with c | c
    · rw [if_pos i0, add_zero] at c
      have ne : X ≠ X + U d := fun q => by rw [ud] at q; exact u_zero (left_eq_add.1 q)
      rcases corner_four y1 y2 hv c ne (fun q => by rw [q] at lt; omega) (fun q => by rw [q] at lt; omega) with q | q | q
      · refine key (d : ℤ) (by rw [q, show dir6 (d : ℤ) = d by unfold dir6; omega]; exact fs) ?_
        rw [q, ← ud]; omega
      · have e0 : X = B.Γ.p B.o + u ((d : ℤ) + 3) := by rw [q, ud, (u_base (d : ℤ)).2.2.1]; abel
        refine key ((d : ℤ) + 3) (w_fine_back (by rw [← e0, show (d : ℤ) + 3 - 3 = d by ring, show dir6 (d : ℤ) = d by unfold dir6; omega]; exact fs)) ?_
        rw [← e0, q]; omega
      · rw [q] at lt; exact lt le_rfl
    · rw [if_pos i0, add_zero] at c
      have := corner_adv (B.Γ.D (B.o - 1) + 2) c hv
      omega

end Board

end KagomeFront
#print axioms KagomeFront.Board.front_node
#print axioms KagomeFront.Board.left_half
