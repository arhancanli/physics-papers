/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.GeoDead
import KagomeFront.CornerKey

/-! # The field `kept` of `GeoDead`

`Board.NearD`: the dead nodes of `NewPath` contain all neighbours of the end of the lost edge, and the corners of the window at its front.  `win_reach`: then ALL corners of the coarse triangle of a window triangle are reached.
`Board.kept_off`: an edge keeps its steps if none of its ends is an end of the lost edge (both sides of it would contain such an end, but these are neighbours).  **`Bk.NewPath.kept`**: the field `kept`; the flag `back` is used once. -/

namespace KagomeFront

open Win

theorem V0 : Win.U 0 = (1, 0) := rfl
theorem V1 : Win.U 1 = (0, 1) := rfl
theorem V2 : Win.U 2 = (-1, 1) := rfl
theorem V3 : Win.U 3 = (-1, 0) := rfl
theorem V4 : Win.U 4 = (0, -1) := rfl
theorem V5 : Win.U 5 = (1, -1) := rfl

theorem up0 (a b : ℤ) : (((a, b), 0) : Win.Step) ∈ sides ((a, b), true) := by simp [sides]
theorem up1 (a b : ℤ) : (((a, b), 1) : Win.Step) ∈ sides ((a, b), true) := by simp [sides]
theorem up2 (a b : ℤ) : (((a, b), 2) : Win.Step) ∈ sides ((a - 1, b), true) := by simp [sides]
theorem dn1 (a b : ℤ) : (((a, b), 1) : Win.Step) ∈ sides ((a, b), false) := by simp [sides]
theorem dn2 (a b : ℤ) : (((a, b), 2) : Win.Step) ∈ sides ((a, b), false) := by simp [sides]
theorem dn0 (a b : ℤ) : (((a, b), 0) : Win.Step) ∈ sides ((a + 1, b - 1), false) := by simp [sides]

macro "corn" : tactic => `(tactic| (simp only [at_up, at_down, V0, V1, V2, V3, V4, V5, Prod.mk_add_mk, Nat.reduceAdd, Nat.reduceMod]; omega))

set_option maxHeartbeats 1000000 in
/-- a triangle at the step `s` of the edge `(X, d)`, on its left (`c = 1`) or on its right (`c = 5`) -/
theorem side_at {X : ℤ × ℤ} {d : ℕ} (d6 : d < 6) {s : Win.Step} (h : s ∈ fine X d) {c : ℕ} (hc : c = 1 ∨ c = 5) :
    ∃ T, s ∈ sides T ∧ CornerAt T X ∧ CornerAt T (X + Win.U d) ∧ CornerAt T (X + Win.U ((d + c) % 6)) := by
  obtain ⟨x, y⟩ := X
  obtain ⟨⟨a, b⟩, k⟩ := s
  rcases hc with rfl | rfl <;> interval_cases d <;> simp [fine, Win.stp, Win.org, Win.go, V0, V1, V2, V3, V4, V5] at h <;> rcases h with ⟨⟨h1, h2⟩, rfl⟩ | ⟨⟨h1, h2⟩, rfl⟩ | ⟨⟨h1, h2⟩, rfl⟩ <;> first
    | exact ⟨_, up0 a b, by corn, by corn, by corn⟩
    | exact ⟨_, dn0 a b, by corn, by corn, by corn⟩
    | exact ⟨_, up1 a b, by corn, by corn, by corn⟩
    | exact ⟨_, dn1 a b, by corn, by corn, by corn⟩
    | exact ⟨_, up2 a b, by corn, by corn, by corn⟩
    | exact ⟨_, dn2 a b, by corn, by corn, by corn⟩

set_option maxHeartbeats 1000000 in
/-- a triangle has only three corners -/
theorem corner_three {X v : ℤ × ℤ} {d : ℕ} (d6 : d < 6) {c : ℕ} (hc : c = 1 ∨ c = 5) {T : Tri} (h0 : CornerAt T X) (h1 : CornerAt T (X + Win.U d)) (h2 : CornerAt T (X + Win.U ((d + c) % 6))) (k : CornerAt T v) :
    v = X ∨ v = X + Win.U d ∨ v = X + Win.U ((d + c) % 6) := by
  obtain ⟨x, y⟩ := X
  obtain ⟨v1, v2⟩ := v
  obtain ⟨⟨a, b⟩, t⟩ := T
  rcases hc with rfl | rfl <;> interval_cases d <;> cases t <;>
    simp only [at_up, at_down, V0, V1, V2, V3, V4, V5, Prod.mk_add_mk, Nat.reduceAdd, Nat.reduceMod, Prod.mk.injEq] at h0 h1 h2 k ⊢ <;> omega

theorem side_far : ∀ d < 6, Win.U ((d + 1) % 6) ≠ Win.U ((d + 5) % 6) ∧ ∀ e < 6, Win.U ((d + 1) % 6) + Win.U e ≠ Win.U ((d + 5) % 6) ∧ Win.U ((d + 5) % 6) + Win.U e ≠ Win.U ((d + 1) % 6) := by decide

theorem dir6_add (e : ℤ) (c : ℕ) : Win.U ((dir6 e + c) % 6) = u (e + c) := by rw [u_dir6]; congr 1; unfold dir6; omega

theorem u_hex (a : ℤ) : u a + u (a + 2) = u (a + 1) := by
  refine Prod.ext ?_ ?_
  · change ux a + ux (a + 2) = ux (a + 1)
    rcases u_cases a with k | k | k | k | k | k <;> rcases u_cases (a + 1) with l | l | l | l | l | l <;> rcases u_cases (a + 2) with m | m | m | m | m | m <;> omega
  · change uy a + uy (a + 2) = uy (a + 1)
    rcases u_cases a with k | k | k | k | k | k <;> rcases u_cases (a + 1) with l | l | l | l | l | l <;> rcases u_cases (a + 2) with m | m | m | m | m | m <;> omega

namespace Board

variable {B : Board}

theorem one_off (F : B.Fine) {i : ℕ} (i6 : i < 6) (on : B.o + 1 < B.n) : ∀ k, k ≤ B.o + i / 3 → B.Γ.p k ≠ B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o) := fun k hk e => by
  rcases (show i / 3 = 0 ∨ i / 3 = 1 by omega) with c | c
  · rw [c, Nat.add_zero, ← B.Γ.step B.o B.o_lt] at e
    exact B.Γ.simple k (B.o + 1) (by omega) (by omega) e
  · rw [c] at e
    by_cases s : B.Γ.D (B.o + 1) = B.Γ.D B.o
    · rw [← s, ← B.Γ.step (B.o + 1) on] at e
      exact B.Γ.simple k (B.o + 1 + 1) (by omega) (by omega) e
    · exact F.ends_ B.o F.a_lt.le on s k (by omega) e

/-- the end of an older line is not the end of the lost edge -/
theorem fin_one (F : B.Fine) {i k : ℕ} (i6 : i < 6) (on : B.o + 1 < B.n) (k1 : B.a ≤ k) (k2 : k + 1 ≤ B.o) (c : B.Γ.D (k + 1) ≠ B.Γ.D k) : B.Γ.fin k ≠ B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o) := fun e => by
  rcases (show i / 3 = 0 ∨ i / 3 = 1 by omega) with q | q
  · rw [q, Nat.add_zero, ← B.Γ.step B.o B.o_lt] at e
    exact F.ends_ k k1 (by omega) c (B.o + 1) (by omega) e.symm
  · rw [q] at e
    by_cases s : B.Γ.D (B.o + 1) = B.Γ.D B.o
    · rw [← s, ← B.Γ.step (B.o + 1) on] at e
      exact F.ends_ k k1 (by omega) c (B.o + 1 + 1) (by omega) e.symm
    · exact F.ends_ne k B.o k1 (by omega) on c s e

/-- the dead nodes contain the end of the lost edge, all its neighbours, and the corners of the window at the front -/
structure NearD (B : Board) (i : ℕ) (Dead : ℤ × ℤ → Prop) : Prop where
  top : Dead (B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o))
  one : ∀ e : ℤ, Dead (B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o) + u (B.Γ.D B.o + e))
  near : ∀ T' ∈ (B.bare i).win (B.stepAt i), ∀ e : ℤ, CornerAt T' (B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o + e)) → Dead (B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o + e))

theorem dead_one : ∀ c < 4, ∀ i < 6, ∀ e < 6, Pic.dead c i ((((i / 3 : ℕ) : ℤ), 0) + U 0 + U e) = true := by decide +kernel

theorem nearD_dead (F : B.Fine) {r T N i : ℕ} (i6 : i < 6) (C : B.Cls r T N) : B.NearD i (B.dead T N i) := by
  have hN : N = min r 3 := by
    rcases C with ⟨-, C⟩ | ⟨-, -, -, C⟩
    exacts [C.N, C]
  have c4 : (if T = 1 then N else 3) < 4 := by split_ifs <;> omega
  have f := front_frame (B := B) i6 0
  rw [add_zero] at f
  refine ⟨?_, fun e => ?_, fun T' h e k => near_dead F.a_lt i6 C h k⟩
  · unfold Board.dead
    rw [f]
    exact dead_end _ c4 i i6
  · unfold Board.dead
    rw [B.frame, f, u_dir6]
    exact dead_one _ c4 i i6 _ (dir6_lt _)

/-- **all corners of the window are reached (and dead)** -/
theorem win_reach (F : B.Fine) {i : ℕ} {Dead : ℤ × ℤ → Prop} (i6 : i < 6) (on : B.o + 1 < B.n) (N : B.NearD i Dead) {T' : Tri} (h : T' ∈ (B.bare i).win (B.stepAt i)) {v : ℤ × ℤ} (k : CornerAt T' v) :
    Dead v ∧ Lf.Reach B.Γ B.g B.a (B.o + i / 3) Dead v := by
  have r1 : Lf.Reach B.Γ B.g B.a (B.o + i / 3) Dead (B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o)) := Lf.Reach.first _ N.top
  have nb : ∀ e : ℤ, Dead (B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o) + u e) ∧ Lf.Reach B.Γ B.g B.a (B.o + i / 3) Dead (B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o) + u e) := fun e => by
    have d := N.one (e - B.Γ.D B.o)
    rw [add_sub_cancel] at d
    exact ⟨d, Lf.Reach.next _ _ r1 (one_off F i6 on) d⟩
  rcases win_cover i6 h with h0 | h1
  · rcases h0.two k with rfl | ⟨e, e6, rfl⟩
    · have := nb (B.Γ.D B.o + 3)
      rwa [u_opp (by omega)] at this
    · have q : U e = u (B.Γ.D B.o + ((e : ℤ) - B.Γ.D B.o)) := by rw [u_dir6]; congr 1; unfold dir6; omega
      rw [q] at k ⊢
      exact ⟨N.near T' h _ k, Lf.Reach.first _ (N.near T' h _ k)⟩
  · rcases h1.two k with rfl | ⟨e, e6, rfl⟩
    · exact ⟨N.top, r1⟩
    · have q : U e = u (e : ℤ) := by rw [u_dir6]; congr 1; unfold dir6; omega
      rw [q]
      exact nb _

/-- **an edge keeps its steps if none of its ends is an end of the lost edge** -/
theorem kept_off {i : ℕ} (i6 : i < 6) {X : ℤ × ℤ} {d : ℕ} (d6 : d < 6) (a0 : X ≠ B.Γ.p (B.o + i / 3)) (a1 : X ≠ B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o)) (b0 : X + U d ≠ B.Γ.p (B.o + i / 3))
    (b1 : X + U d ≠ B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o)) {s : Win.Step} (hs : s ∈ fine X d) : (B.bare i).Kept (B.stepAt i) s := by
  by_contra n
  have n : ∀ T, s ∈ sides T → T ∈ (B.bare i).win (B.stepAt i) := fun T hT => by
    by_contra q
    exact n ⟨T, hT, q⟩
  obtain ⟨T₁, s1, p1, p2, p3⟩ := side_at d6 hs (Or.inl rfl)
  obtain ⟨T₂, s2, q1, q2, q3⟩ := side_at d6 hs (Or.inr rfl)
  obtain ⟨f0, f1⟩ := side_far d d6
  have e : u (B.Γ.D B.o) = U (dir6 (B.Γ.D B.o)) := u_dir6 _
  have g := f1 _ (dir6_lt (B.Γ.D B.o))
  rw [← e] at g
  have w1 : B.Γ.p (B.o + i / 3) = X + U ((d + 1) % 6) ∨ B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o) = X + U ((d + 1) % 6) := by
    rcases win_cover i6 (n T₁ s1) with c | c
    · rcases corner_three d6 (Or.inl rfl) p1 p2 p3 c with r | r | r
      exacts [absurd r.symm a0, absurd r.symm b0, Or.inl r]
    · rcases corner_three d6 (Or.inl rfl) p1 p2 p3 c with r | r | r
      exacts [absurd r.symm a1, absurd r.symm b1, Or.inr r]
  have w2 : B.Γ.p (B.o + i / 3) = X + U ((d + 5) % 6) ∨ B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o) = X + U ((d + 5) % 6) := by
    rcases win_cover i6 (n T₂ s2) with c | c
    · rcases corner_three d6 (Or.inr rfl) q1 q2 q3 c with r | r | r
      exacts [absurd r.symm a0, absurd r.symm b0, Or.inl r]
    · rcases corner_three d6 (Or.inr rfl) q1 q2 q3 c with r | r | r
      exacts [absurd r.symm a1, absurd r.symm b1, Or.inr r]
  rcases w1 with w1 | w1 <;> rcases w2 with w2 | w2
  · exact f0 (add_left_cancel (w1.symm.trans w2))
  · rw [w1, add_assoc] at w2; exact g.1 (add_left_cancel w2)
  · rw [w2, add_assoc] at w1; exact g.2 (add_left_cancel w1)
  · exact f0 (add_left_cancel (w1.symm.trans w2))

/-- the left side of the line through a right corner at the front is not seen -/
theorem half_out (F : B.Fine) {i : ℕ} (i3 : i < 3) (c : B.Γ.D (B.o - 1) = B.Γ.D B.o + 1) {T' : Tri} (h : T' ∈ (B.bare i).win (B.stepAt i)) {e : ℤ} (k : CornerAt T' (B.Γ.p B.o + u (B.Γ.D B.o + e))) : 0 ≤ (U (dir6 e)).1 := by
  have i6 : i < 6 := by omega
  have q := half_at (win_right_corner F.a_lt c i3 h) (at_frame (B.Γ.D B.o) (B.beg i) k)
  have m : (WinMove.frame (B.Γ.D B.o) (B.beg i)).c (B.Γ.p B.o + u (B.Γ.D B.o + e)) = U (dir6 e) := by
    rw [WinMove.frame_c, beg_eq i6, show i / 3 = 0 by omega, Nat.add_zero, add_sub_cancel_left, turnV_u, add_sub_cancel_left, u_dir6]
  rwa [m] at q

end Board

/-- **the field `kept`** -/
theorem Bk.NewPath.kept {B t : Board} {i σ y : ℕ} {Dead : ℤ × ℤ → Prop} (h : Bk.NewPath B t (B.o + i / 3) σ Dead y) (F : B.Fine) (i6 : i < 6) (on : B.o + 1 < B.n) (N : B.NearD i Dead)
    (yo : y < B.o ∨ y = B.o ∧ B.Γ.D B.o ≠ B.Γ.D (B.o - 1)) : ∀ s ∈ t.chainCut, (B.bare i).Kept (B.stepAt i) s := by
  have R := h.renew
  have al := h.full.toFull.alive
  have S := h.full.toFull.toSt
  have ay := S.a_lt
  have lf := S.left
  have tn := t.o_lt
  have ol := R.o_le
  have r1 : Lf.Reach B.Γ B.g B.a (B.o + i / 3) Dead (B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o)) := Lf.Reach.first _ N.top
  rintro s ⟨k, k1, k2, hs⟩
  rw [R.a] at k1
  have n1 : ∀ j, j ≤ t.o → t.Γ.p j ≠ B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o) := fun j hj => by
    rcases Nat.lt_or_ge y j with q | q
    · exact fun e => al j q (by omega) (e ▸ r1)
    · rw [R.p j q]; exact Board.one_off F i6 on j (by omega)
  have step : t.Γ.p k + U (dir6 (t.Γ.D k)) = t.Γ.p (k + 1) := by rw [← u_dir6, t.Γ.step k (by omega)]
  have tip : k + 1 ≤ y → t.Γ.p (k + 1) + U (dir6 (t.Γ.D k)) = B.Γ.fin k := fun q => by rw [← u_dir6, R.p _ q, R.D k (by omega)]; rfl
  have ky : t.Γ.D (k + 1) ≠ t.Γ.D k → k + 1 ≤ y := fun co => by
    rcases h.start with ⟨o1, -⟩ | ⟨o1, -, e2⟩
    · omega
    · by_contra q
      obtain rfl : k = y := by omega
      exact co e2
  by_cases c : y < B.o + i / 3
  · have n0 : ∀ j, j ≤ t.o → t.Γ.p j ≠ B.Γ.p (B.o + i / 3) := fun j hj => by
      rcases Nat.lt_or_ge y j with q | q
      · exact (S.off _ j le_rfl q (by omega)).symm
      · rw [R.p j q]; exact B.Γ.simple j _ (by omega) (by omega)
    rcases hs with hs | ⟨co, hs⟩
    · exact Board.kept_off i6 (dir6_lt _) (n0 k k2.le) (n1 k k2.le) (by rw [step]; exact n0 _ k2) (by rw [step]; exact n1 _ k2) hs
    · have ky := ky co
      by_cases cB : B.Γ.D (k + 1) = B.Γ.D k
      · obtain rfl : y = k + 1 := by
          by_contra q
          exact co (by rw [R.D (k + 1) (by omega), R.D k (by omega)]; exact cB)
        have fs : B.Γ.fin k = B.Γ.p (k + 1 + 1) := by unfold Walk.fin; rw [B.Γ.step (k + 1) (by omega), cB]
        by_cases e : k + 1 + 1 = B.o + i / 3
        · obtain ⟨T, s1, p1, p2, p3⟩ := side_at (dir6_lt _) hs (Or.inl rfl)
          refine ⟨T, s1, fun w => ?_⟩
          have w1 := (Board.win_reach F i6 on N w p1).1
          have w3 := (Board.win_reach F i6 on N w p3).2
          rw [show ((dir6 (t.Γ.D k) + 1) % 6) = ((dir6 (t.Γ.D k) + (1 : ℕ)) % 6) from rfl, dir6_add, R.p _ le_rfl, R.D k (by omega)] at w3
          rw [R.p _ le_rfl] at w1
          have tu := t.Γ.turn k (by omega)
          have Dk := R.D k (by omega)
          have gt : B.Γ.D k < t.Γ.D (k + 1) := by rw [← cB]; exact lf
          rcases (show t.Γ.D (k + 1) = B.Γ.D k + 1 ∨ t.Γ.D (k + 1) = B.Γ.D k + 2 by omega) with q | q
          · refine al (k + 1 + 1) (by omega) (by omega) ?_
            rw [t.Γ.step (k + 1) (by omega), R.p _ le_rfl, q]
            exact w3
          · refine h.full.back (by rw [Nat.add_sub_cancel]; exact cB) w1 (by rw [cB]; exact w3) (Or.inl e) c (by rw [cB]; exact q)
        · refine Board.kept_off i6 (dir6_lt _) (n0 _ (by omega)) (n1 _ (by omega)) ?_ ?_ hs <;> rw [tip le_rfl, fs]
          · exact B.Γ.simple _ _ (by omega) (by omega)
          · exact Board.one_off F i6 on _ (by omega)
      · refine Board.kept_off i6 (dir6_lt _) (n0 _ (by omega)) (n1 _ (by omega)) ?_ ?_ hs <;> rw [tip ky]
        · exact (F.ends_ k k1 (by omega) cB _ (by omega)).symm
        · exact Board.fin_one F i6 on k1 (by omega) cB
  · obtain ⟨yB, ne⟩ : y = B.o ∧ B.Γ.D B.o ≠ B.Γ.D (B.o - 1) := by rcases yo with q | q <;> [omega; exact q]
    subst yB
    have i0 : i / 3 = 0 := by omega
    have i3 : i < 3 := by omega
    have oo : B.o - 1 + 1 = B.o := by omega
    have tu := t.Γ.turn (B.o - 1) (by have := S.lt; omega)
    rw [oo, R.D (B.o - 1) (by omega)] at tu
    have ft := F.turns (B.o - 1) (by omega) (by omega)
    rw [oo] at ft
    have c0 : B.Γ.D (B.o - 1) = B.Γ.D B.o + 1 := by
      rcases ft with q | q | q | q
      · exact absurd q ne
      · omega
      · exfalso
        have l := h.lost.left_
        rw [i0, Nat.add_zero] at l
        refine al (B.o + 1) (by omega) S.lt ?_
        rw [t.Γ.step B.o S.lt, R.p _ le_rfl, show t.Γ.D B.o = B.Γ.D B.o + 1 by omega, i0, Nat.add_zero]
        exact Lf.Reach.first _ l
      · omega
    have sB := B.Γ.step (B.o - 1) (by omega)
    rw [oo] at sB
    -- the edges at the front: the left side is not seen
    have left : ∀ X d, d < 6 → s ∈ fine X d → ∀ e : ℤ, X + U ((d + 1) % 6) = B.Γ.p B.o + u (B.Γ.D B.o + e) → (U (dir6 e)).1 < 0 → (B.bare i).Kept (B.stepAt i) s := fun X d d6 hs e he neg => by
      obtain ⟨T, s1, p1, p2, p3⟩ := side_at d6 hs (Or.inl rfl)
      refine ⟨T, s1, fun w => ?_⟩
      rw [he] at p3
      exact absurd (Board.half_out F i3 c0 w p3) (not_le.2 neg)
    have n0 : ∀ j, j < B.o → t.Γ.p j ≠ B.Γ.p (B.o + i / 3) := fun j hj => by rw [R.p j hj.le, i0, Nat.add_zero]; exact B.Γ.simple j _ hj (by omega)
    have tipB : ∀ hs : s ∈ fine (B.Γ.p B.o) (dir6 (B.Γ.D (B.o - 1))), (B.bare i).Kept (B.stepAt i) s := fun hs => by
      refine left _ _ (dir6_lt _) hs 2 ?_ (by decide)
      rw [show ((dir6 (B.Γ.D (B.o - 1)) + 1) % 6) = ((dir6 (B.Γ.D (B.o - 1)) + (1 : ℕ)) % 6) from rfl, dir6_add, c0]
      congr 2; push_cast; ring
    rcases hs with hs | ⟨co, hs⟩
    · rcases Nat.lt_trichotomy (k + 1) B.o with q | q | q
      · exact Board.kept_off i6 (dir6_lt _) (n0 k (by omega)) (n1 k k2.le) (by rw [step]; exact n0 _ q) (by rw [step]; exact n1 _ k2) hs
      · obtain rfl : k = B.o - 1 := by omega
        refine left _ _ (dir6_lt _) hs 3 ?_ (by decide)
        rw [show ((dir6 (t.Γ.D (B.o - 1)) + 1) % 6) = ((dir6 (t.Γ.D (B.o - 1)) + (1 : ℕ)) % 6) from rfl, dir6_add, R.p _ (by omega), R.D _ (by omega), sB, add_assoc, c0]
        have := u_hex (B.Γ.D B.o + 1)
        rw [show B.Γ.D B.o + 1 + 2 = B.Γ.D B.o + 3 by ring] at this
        rw [this]; rfl
      · obtain rfl : k = B.o := by omega
        rcases h.start with ⟨o1, -⟩ | ⟨-, e1, -⟩
        · omega
        · rw [R.p _ le_rfl, ← e1] at hs
          exact tipB hs
    · have ky := ky co
      rcases Nat.lt_or_ge (k + 1) B.o with q | q
      · have cB : B.Γ.D (k + 1) ≠ B.Γ.D k := by rwa [R.D (k + 1) q, R.D k (by omega)] at co
        refine Board.kept_off i6 (dir6_lt _) (n0 _ q) (n1 _ (by omega)) ?_ ?_ hs <;> rw [tip ky]
        · exact (F.ends_ k k1 (by omega) cB _ (by omega)).symm
        · exact Board.fin_one F i6 on k1 (by omega) cB
      · obtain rfl : k = B.o - 1 := by omega
        rw [oo, R.p _ le_rfl, R.D _ (by omega)] at hs
        exact tipB hs

end KagomeFront

#print axioms KagomeFront.Board.win_reach
#print axioms KagomeFront.Board.kept_off
#print axioms KagomeFront.Bk.NewPath.kept
