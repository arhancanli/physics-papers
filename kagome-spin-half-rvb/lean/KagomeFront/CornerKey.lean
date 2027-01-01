/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.CoarseAt
import KagomeFront.LeftFront

/-! # The window of the lost step, seen on the coarse lattice

`Board.win_cover`: every triangle of the window lies in a coarse triangle at the front of the lost edge or at its end.  `Board.near_dead`: if it lies at the front, the other corners are dead, for every class of the chain.
**`Board.win_key`**: the coarse triangle of every window triangle has a reached corner off the old path, or all its corners are on the old path.  **`Lf.NewPath.win_right`**: so it has a corner on the right side of the new path, or all its corners are on the old path. -/

namespace KagomeFront

open Win

theorem dead_all : ∀ c < 4, ∀ i < 6, (3 ≤ i ∨ 1 ≤ c) → ∀ e < 6, Pic.dead c i ((((i / 3 : ℕ) : ℤ), 0) + U e) = true := by decide +kernel
theorem dead_side : ∀ i < 3, ∀ e < 6, 0 ≤ (U e).1 → Pic.dead 0 i ((((i / 3 : ℕ) : ℤ), 0) + U e) = true := by decide +kernel
theorem dead_end : ∀ c < 4, ∀ i < 6, Pic.dead c i ((((i / 3 : ℕ) : ℤ), 0) + U 0) = true := by decide +kernel

namespace Board

variable {B : Board}

theorem beg_eq {i : ℕ} (i6 : i < 6) : B.beg i = B.Γ.p (B.o + i / 3) := by
  unfold beg
  rcases (show i / 3 = 0 ∨ i / 3 = 1 by omega) with h | h
  · rw [if_pos h, h, add_zero, Nat.add_zero]
  · rw [if_neg (by omega), h, B.Γ.step B.o B.o_lt]

/-- **every window triangle lies in a coarse triangle at an end of the lost edge** -/
theorem win_cover {i : ℕ} (i6 : i < 6) {z : Cell} {T' : Tri} (h : T' ∈ z.win (B.stepAt i)) : CornerAt T' (B.Γ.p (B.o + i / 3)) ∨ CornerAt T' (B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o)) := by
  have k : Near (Win.org (B.beg i) (dir6 (B.Γ.D B.o)) (i % 3)) (dir6 (B.Γ.D B.o)) T' := inWin_near h
  have c := k.cover (dir6_lt _) (Nat.mod_lt _ (by norm_num))
  rwa [← u_dir6, beg_eq i6] at c

/-- a right corner at the front: the line that came in is cut on both sides, and the window does not cross it -/
theorem win_right_corner (ao : B.a < B.o) (c : B.Γ.D (B.o - 1) = B.Γ.D B.o + 1) {i : ℕ} (i3 : i < 3) {T' : Tri} (h : T' ∈ (B.bare i).win (B.stepAt i)) : KagomeFront.Half ((B.move i).t T') := by
  have i6 : i < 6 := by omega
  have o1 : B.o - 1 + 1 = B.o := by omega
  have i0 : i / 3 = 0 := by omega
  have w := (B.move i).inWin (M := (B.bare i).M) (M' := ((B.move i).cell (B.bare i)).M) (WinMove.cell_back _) (dir6_lt (B.Γ.D B.o)) h
  have e1 : (dir6 (B.Γ.D B.o) + (B.move i).κ) % 6 = 0 := by rw [B.move_d, sub_self]; decide
  have c0 : (B.move i).c (B.beg i) = (0, 0) := by
    rw [B.move_c i6, beg_eq i6, i0, Nat.add_zero, sub_self, show turnV (B.Γ.D B.o) 0 = (0, 0) from turnV_zero _]; decide
  have e2 : (B.move i).f (Win.org (B.beg i) (dir6 (B.Γ.D B.o)) (i % 3)) = Win.org (0, 0) 0 (i % 3) := by rw [(B.move i).org _ _ _ (dir6_lt _), c0, e1]
  have w : InWin ((B.move i).cell (B.bare i)).M ((B.move i).f (Win.org (B.beg i) (dir6 (B.Γ.D B.o)) (i % 3))) ((dir6 (B.Γ.D B.o) + (B.move i).κ) % 6) ((B.move i).t T') := w
  rw [e1, e2] at w
  have st := B.Γ.step (B.o - 1) (by have := B.o_lt; omega)
  rw [o1] at st
  have bk : B.Γ.p (B.o - 1) - B.Γ.p B.o = u (B.Γ.D (B.o - 1) + 3) := by
    have : B.Γ.p (B.o - 1) = B.Γ.p B.o + u (B.Γ.D (B.o - 1) + 3) := by rw [st]; exact (u_opp (by omega)).symm
    rw [this, add_sub_cancel_left]
  have d1 : dir6 (B.Γ.D (B.o - 1) - B.Γ.D B.o) = 1 := by rw [c, add_sub_cancel_left]; decide
  have f1 := B.fine_frame i6 (Z := B.Γ.p (B.o - 1)) (δ := B.Γ.D (B.o - 1)) (fun y hy => Or.inl ⟨B.o - 1, by omega, by omega, Or.inl hy⟩)
  have f2 := B.fine_frame i6 (Z := B.Γ.p B.o) (δ := B.Γ.D (B.o - 1)) (fun y hy => Or.inl ⟨B.o - 1, by omega, by omega, Or.inr ⟨by rw [o1]; omega, by rw [o1]; exact hy⟩⟩)
  rw [d1, i0, bk, turnV_u, c, show B.Γ.D B.o + 1 + 3 - B.Γ.D B.o = 4 by ring, show rel 0 (u 4) = (0, -1) by decide] at f1
  rw [d1, i0, sub_self, show turnV (B.Γ.D B.o) 0 = (0, 0) from turnV_zero _, show rel 0 (0, 0) = (0, 0) by decide] at f2
  exact win_half f1 f2 (by change (0 : ℤ) ≤ 3 * 0 + ((i % 3 : ℕ) : ℤ) * 1; omega) (by change 3 * (0 : ℤ) + ((i % 3 : ℕ) : ℤ) * 0 = 0; omega) w

/-- the front of the lost edge in the frame of the unit -/
theorem front_frame {i : ℕ} (i6 : i < 6) (e : ℤ) : turnV (B.Γ.D B.o) (B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o + e) - B.Γ.p B.o) = (((i / 3 : ℕ) : ℤ), 0) + U (dir6 e) := by
  have v0 : turnV (B.Γ.D B.o) (B.Γ.p (B.o + i / 3) - B.Γ.p B.o) = (((i / 3 : ℕ) : ℤ), 0) := by
    rcases (show i / 3 = 0 ∨ i / 3 = 1 by omega) with h | h
    · rw [h]; exact B.turned_front
    · have f := B.frame (B.Γ.p B.o) 0
      rw [add_zero, ← B.Γ.step B.o B.o_lt, show turnV (B.Γ.D B.o) (B.Γ.p B.o - B.Γ.p B.o) = (0, 0) from B.turned_front] at f
      rw [h, f]; decide
  rw [B.frame, v0, u_dir6]

/-- **the corners round the front are dead** -/
theorem near_dead (ao : B.a < B.o) {r T N i : ℕ} (i6 : i < 6) (C : B.Cls r T N) {T' : Tri} (h : T' ∈ (B.bare i).win (B.stepAt i)) {e : ℤ} (k : CornerAt T' (B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o + e))) :
    B.dead T N i (B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o + e)) := by
  have hN : N = min r 3 := by
    rcases C with ⟨-, C⟩ | ⟨-, -, -, C⟩
    exacts [C.N, C]
  have c4 : (if T = 1 then N else 3) < 4 := by split_ifs <;> omega
  unfold Board.dead
  rw [front_frame i6]
  by_cases hr : 3 ≤ i ∨ 1 ≤ (if T = 1 then N else 3)
  · exact dead_all _ c4 i i6 hr _ (dir6_lt _)
  · have i3 : i < 3 := by omega
    have T1 : T = 1 := by by_contra n; rw [if_neg n] at hr; omega
    rw [if_pos T1] at hr ⊢
    have r0 : r = 0 := by omega
    have N0 : N = 0 := by omega
    have c : B.Γ.D (B.o - 1) = B.Γ.D B.o + 1 := by
      rcases C with ⟨-, C⟩ | ⟨C, -⟩
      · have t := C.T
        rw [r0] at t
        have t2 : B.back 0 = 1 := by by_contra n; rw [if_neg n] at t; omega
        have t3 : B.Γ.D (B.o - 1 - 0) - B.Γ.D B.o = 1 := t2
        rw [Nat.sub_zero] at t3; omega
      · omega
    have q := half_at (win_right_corner ao c i3 h) (at_frame (B.Γ.D B.o) (B.beg i) k)
    have m : (WinMove.frame (B.Γ.D B.o) (B.beg i)).c (B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o + e)) = U (dir6 e) := by
      rw [WinMove.frame_c, beg_eq i6, add_sub_cancel_left, turnV_u, add_sub_cancel_left, u_dir6]
    rw [m] at q
    rw [N0]
    exact dead_side i i3 _ (dir6_lt _) q

/-- **The key sentence**: the coarse triangle of a window triangle has a reached corner off the old path, or all its corners are on the old path -/
theorem win_key (F : B.Fine) {r T N i : ℕ} (i6 : i < 6) (on : B.o + 1 < B.n) (C : B.Cls r T N) {T' : Tri} (h : T' ∈ (B.bare i).win (B.stepAt i)) :
    (∃ v, CornerAt T' v ∧ Lf.Reach B.Γ B.g B.a (B.o + i / 3) (B.dead T N i) v ∧ ∀ k, k ≤ B.o + i / 3 → B.Γ.p k ≠ v) ∨ ∀ v, CornerAt T' v → ∃ k, k ≤ B.o + i / 3 ∧ B.Γ.p k = v := by
  rcases win_cover i6 h with h0 | h1
  · by_cases all : ∀ v, CornerAt T' v → ∃ k, k ≤ B.o + i / 3 ∧ B.Γ.p k = v
    · exact Or.inr all
    · push_neg at all
      obtain ⟨v, v1, v2⟩ := all
      refine Or.inl ⟨v, v1, ?_, v2⟩
      rcases h0.two v1 with e | ⟨e, e6, rfl⟩
      · exact absurd e.symm (v2 _ le_rfl)
      · have q : U e = u (B.Γ.D B.o + ((e : ℤ) - B.Γ.D B.o)) := by rw [u_dir6]; congr 1; unfold dir6; omega
        rw [q] at v1 ⊢
        exact Lf.Reach.first _ (near_dead F.a_lt i6 C h v1)
  · have hN : N = min r 3 := by
      rcases C with ⟨-, C⟩ | ⟨-, -, -, C⟩
      exacts [C.N, C]
    have d : B.dead T N i (B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o)) := by
      have f := front_frame (B := B) i6 0
      rw [add_zero] at f
      unfold Board.dead
      rw [f]
      exact dead_end _ (by split_ifs <;> omega) i i6
    refine Or.inl ⟨_, h1, Lf.Reach.first _ d, fun k hk e => ?_⟩
    rcases (show i / 3 = 0 ∨ i / 3 = 1 by omega) with c | c
    · rw [c, Nat.add_zero, ← B.Γ.step B.o B.o_lt] at e
      exact B.Γ.simple k (B.o + 1) (by omega) (by omega) e
    · rw [c] at e
      by_cases s : B.Γ.D (B.o + 1) = B.Γ.D B.o
      · rw [← s, ← B.Γ.step (B.o + 1) on] at e
        exact B.Γ.simple k (B.o + 1 + 1) (by omega) (by omega) e
      · exact F.ends_ B.o F.a_lt.le on s k (by omega) e

end Board

/-- **the window of the lost step lies on the right side of the new path**: the coarse triangle of a window triangle has a corner on the right side of the new path, or all its corners are on the old path -/
theorem Lf.NewPath.win_right {B t : Board} {i σ y r T N : ℕ} (h : Lf.NewPath B t (B.o + i / 3) σ (B.dead T N i) y) (F : B.Fine) (i6 : i < 6) (on : B.o + 1 < B.n) (C : B.Cls r T N) {T' : Tri} (w : T' ∈ (B.bare i).win (B.stepAt i)) :
    (∃ v, CornerAt T' v ∧ ∃ z, 1 ≤ z ∧ z ≤ y ∧ OnRight t.Γ B.g z v) ∨ ∀ v, CornerAt T' v → ∃ k, k ≤ B.o + i / 3 ∧ B.Γ.p k = v := by
  rcases Board.win_key F i6 on C w with ⟨v, v1, v2, v3⟩ | a
  · rcases h.full.reach_right h.lost v2 with ⟨k, k1, k2⟩ | q
    · exact absurd k2 (v3 k k1)
    · exact Or.inl ⟨v, v1, q⟩
  · exact Or.inr a

end KagomeFront

#print axioms KagomeFront.Board.win_cover
#print axioms KagomeFront.Board.near_dead
#print axioms KagomeFront.Board.win_key
#print axioms KagomeFront.Lf.NewPath.win_right
