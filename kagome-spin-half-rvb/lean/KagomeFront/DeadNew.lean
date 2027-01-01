/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.DeadKept

/-! # The field `new` of `GeoDead` follows from `other`; the dead nodes behind the first ray

`Board.nearD_deadB`: the premise `NearD` for the second table `deadB`: at a corner at the front the window stays on one side of the line that came in (`win_half`, `win_half2`).
`Board.plan_free`: an edge or an overshoot of the plan has no end on the right side and is no edge of the chain. **`legalisesG_other`**: `LegalisesG ℓ QGeo` from the two fields `other` and `whole`, for every line. -/

namespace KagomeFront

open Win Pic

/-- `T` lies above the line `x + y = 0` -/
def Half2 (T : Tri) : Prop := 0 ≤ T.1.1 + T.1.2
theorem half2_iff {x y : ℤ} {b : Bool} : Half2 ((x, y), b) ↔ 0 ≤ x + y := Iff.rfl

theorem half2_at {T : Tri} {v : ℤ × ℤ} (h : Half2 T) (k : CornerAt T v) : 0 ≤ v.1 + v.2 := by
  obtain ⟨⟨x, y⟩, b⟩ := T
  rw [half2_iff] at h
  cases b
  · rw [at_down] at k; omega
  · rw [at_up] at k; omega

theorem half2_pass {T T' : Tri} {s : Win.Step} (h1 : s ∈ sides T) (h2 : s ∈ sides T') (h : Half2 T) (n : ¬ Half2 T') : ∃ b : ℤ, s = ((-b, b), 2) ∧ T'.1.2 ≤ b ∧ b ≤ T'.1.2 + 1 := by
  obtain ⟨⟨x, y⟩, b⟩ := T
  obtain ⟨⟨x', y'⟩, b'⟩ := T'
  obtain ⟨⟨s1, s2⟩, s3⟩ := s
  refine ⟨s2, ?_⟩
  rw [half2_iff] at h n
  cases b <;> cases b' <;> simp only [sides, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, and_true, true_and] at h1 h2 ⊢ <;> omega

theorem patch_y2 : ∀ P ∈ patch 0, (P.2 = true → -3 ≤ P.1.2) ∧ (P.2 = false → -3 ≤ P.1.2) ∧ P.1.2 ≤ 2 := by decide +kernel
theorem line_mem2 : ∀ k : ℕ, k < 6 → ((-((k : ℤ) - 3), (k : ℤ) - 3), 2) ∈ fine (0, 0) 2 ++ fine (1, -1) 2 := by decide
theorem line_same : (∀ x ∈ fine (0, -1) 1, x ∈ fine (0, 0) 4) ∧ (∀ x ∈ fine (0, 0) 1, x ∈ fine (0, 1) 4) ∧ (∀ x ∈ fine (0, 0) 2, x ∈ fine (-1, 1) 5) ∧ ∀ x ∈ fine (1, -1) 2, x ∈ fine (0, 0) 5 := by decide

theorem win_half2 {M : Set Win.Step} (h1 : ∀ x ∈ fine (0, 0) 2, x ∈ M) (h2 : ∀ x ∈ fine (1, -1) 2, x ∈ M) {p : ℤ × ℤ} (p1 : 0 ≤ p.1) (p2 : p.2 = 0) {T : Tri} (w : InWin M p 0 T) : Half2 T := by
  induction w with
  | seed T a b =>
    have b : (p, 0) ∈ sides T := b
    obtain ⟨⟨x, y⟩, t⟩ := T
    obtain ⟨q1, q2⟩ := p
    rw [half2_iff]
    cases t <;> simp only [sides, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at b <;> dsimp only at p1 p2 <;> omega
  | pass T T' s _ a b c e ih =>
    by_contra n
    obtain ⟨k, hs, k1, k2⟩ := half2_pass a c ih n
    obtain ⟨y1, y2, y3⟩ := patch_y2 _ e
    have yy : -3 ≤ T'.1.2 - p.2 := by rcases Bool.eq_false_or_eq_true T'.2 with q | q <;> [exact y1 q; exact y2 q]
    have y3 : T'.1.2 - p.2 ≤ 2 := y3
    have k3 : k ≤ 2 := by
      by_contra k3
      obtain ⟨⟨x, y⟩, t⟩ := T'
      subst hs
      rw [half2_iff] at n
      cases t <;> simp only [sides, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at c <;> dsimp only at k1 k2 y3 <;> omega
    have m := line_mem2 (k + 3).toNat (by omega)
    rw [show (((k + 3).toNat : ℕ) : ℤ) - 3 = k by omega, ← hs] at m
    rcases List.mem_append.1 m with m | m
    · exact b (h1 s m)
    · exact b (h2 s m)

namespace Board

variable {B : Board}

/-- the window in the frame, for a step of the first edge -/
theorem frame_win {i : ℕ} (i3 : i < 3) {T' : Tri} (h : T' ∈ (B.bare i).win (B.stepAt i)) : InWin ((B.move i).cell (B.bare i)).M (Win.org (0, 0) 0 (i % 3)) 0 ((B.move i).t T') := by
  have i6 : i < 6 := by omega
  have i0 : i / 3 = 0 := by omega
  have w := (B.move i).inWin (M := (B.bare i).M) (M' := ((B.move i).cell (B.bare i)).M) (WinMove.cell_back _) (dir6_lt (B.Γ.D B.o)) h
  have e1 : (dir6 (B.Γ.D B.o) + (B.move i).κ) % 6 = 0 := by rw [B.move_d, sub_self]; decide
  have c0 : (B.move i).c (B.beg i) = (0, 0) := by
    rw [B.move_c i6, beg_eq i6, i0, Nat.add_zero, sub_self, show turnV (B.Γ.D B.o) 0 = (0, 0) from turnV_zero _]; decide
  have e2 : (B.move i).f (Win.org (B.beg i) (dir6 (B.Γ.D B.o)) (i % 3)) = Win.org (0, 0) 0 (i % 3) := by rw [(B.move i).org _ _ _ (dir6_lt _), c0, e1]
  have w : InWin ((B.move i).cell (B.bare i)).M ((B.move i).f (Win.org (B.beg i) (dir6 (B.Γ.D B.o)) (i % 3))) ((dir6 (B.Γ.D B.o) + (B.move i).κ) % 6) ((B.move i).t T') := w
  rwa [e1, e2] at w

/-- the line that came in is cut on both sides of a corner at the front -/
theorem frame_cut (ao : B.a < B.o) {i : ℕ} (i3 : i < 3) {a : ℤ} (a0 : a ≠ 0) (c : B.Γ.D (B.o - 1) = B.Γ.D B.o + a) :
    (∀ x ∈ fine (rel 0 (u (a + 3))) (dir6 a), x ∈ ((B.move i).cell (B.bare i)).M) ∧ ∀ x ∈ fine (rel 0 (0, 0)) (dir6 a), x ∈ ((B.move i).cell (B.bare i)).M := by
  have i6 : i < 6 := by omega
  have o1 : B.o - 1 + 1 = B.o := by omega
  have i0 : i / 3 = 0 := by omega
  have st := B.Γ.step (B.o - 1) (by have := B.o_lt; omega)
  rw [o1] at st
  have bk : B.Γ.p (B.o - 1) - B.Γ.p B.o = u (B.Γ.D (B.o - 1) + 3) := by
    have : B.Γ.p (B.o - 1) = B.Γ.p B.o + u (B.Γ.D (B.o - 1) + 3) := by rw [st]; exact (u_opp (by omega)).symm
    rw [this, add_sub_cancel_left]
  have f1 := B.fine_frame i6 (Z := B.Γ.p (B.o - 1)) (δ := B.Γ.D (B.o - 1)) (fun y hy => Or.inl ⟨B.o - 1, by omega, by omega, Or.inl hy⟩)
  have f2 := B.fine_frame i6 (Z := B.Γ.p B.o) (δ := B.Γ.D (B.o - 1)) (fun y hy => Or.inl ⟨B.o - 1, by omega, by omega, Or.inr ⟨by rw [o1]; omega, by rw [o1]; exact hy⟩⟩)
  rw [i0, bk, turnV_u, c, show B.Γ.D B.o + a - B.Γ.D B.o = a by ring, show B.Γ.D B.o + a + 3 - B.Γ.D B.o = a + 3 by ring] at f1
  rw [i0, sub_self, show turnV (B.Γ.D B.o) 0 = (0, 0) from turnV_zero _, c, show B.Γ.D B.o + a - B.Γ.D B.o = a by ring] at f2
  exact ⟨f1, f2⟩

theorem zone_top : ∀ i < 6, (0 : ℤ) ≤ ((((i / 3 : ℕ) : ℤ), (0 : ℤ)) + U 0).1 ∧ 0 ≤ ((((i / 3 : ℕ) : ℤ), (0 : ℤ)) + U 0).1 + ((((i / 3 : ℕ) : ℤ), (0 : ℤ)) + U 0).2 ∧ ((((i / 3 : ℕ) : ℤ), (0 : ℤ)) + U 0).2 ≤ 1 ∧
    ((((i / 3 : ℕ) : ℤ), (0 : ℤ)) + U 0).1 - ((i / 3 : ℕ) : ℤ) + ((((i / 3 : ℕ) : ℤ), (0 : ℤ)) + U 0).2 ≤ 2 := by decide
theorem zone_one : ∀ i < 6, ∀ e < 6, (0 : ℤ) ≤ ((((i / 3 : ℕ) : ℤ), (0 : ℤ)) + U 0 + U e).1 ∧ 0 ≤ ((((i / 3 : ℕ) : ℤ), (0 : ℤ)) + U 0 + U e).1 + ((((i / 3 : ℕ) : ℤ), (0 : ℤ)) + U 0 + U e).2 ∧
    ((((i / 3 : ℕ) : ℤ), (0 : ℤ)) + U 0 + U e).2 ≤ 1 ∧ ((((i / 3 : ℕ) : ℤ), (0 : ℤ)) + U 0 + U e).1 - ((i / 3 : ℕ) : ℤ) + ((((i / 3 : ℕ) : ℤ), (0 : ℤ)) + U 0 + U e).2 ≤ 2 := by decide
theorem zone_near : ∀ i < 6, ∀ e < 6, (3 ≤ i ∨ e = 0 ∨ e = 1 ∨ e = 5) → (0 : ℤ) ≤ ((((i / 3 : ℕ) : ℤ), (0 : ℤ)) + U e).1 ∧ 0 ≤ ((((i / 3 : ℕ) : ℤ), (0 : ℤ)) + U e).1 + ((((i / 3 : ℕ) : ℤ), (0 : ℤ)) + U e).2 ∧
    ((((i / 3 : ℕ) : ℤ), (0 : ℤ)) + U e).2 ≤ 1 ∧ ((((i / 3 : ℕ) : ℤ), (0 : ℤ)) + U e).1 - ((i / 3 : ℕ) : ℤ) + ((((i / 3 : ℕ) : ℤ), (0 : ℤ)) + U e).2 ≤ 2 := by decide
theorem u_side : ∀ e < 6, (e = 0 ∨ e = 1 ∨ e = 5) ∨ -1 ≤ (U e).1 ∧ -1 ≤ (U e).1 + (U e).2 ∧ (U e).1 + (U e).2 ≤ 0 ∧ (U e).2 ≤ 1 := by decide

/-- **`NearD` for the dead nodes behind the first ray** -/
theorem nearD_deadB (F : B.Fine) {r T N K i : ℕ} (i6 : i < 6) (C : B.Cls r T N) : B.NearD i (B.deadB r K i) := by
  have f := front_frame (B := B) i6 0
  rw [add_zero] at f
  refine ⟨?_, fun e => ?_, fun T' h e k => ?_⟩
  · unfold Board.deadB
    rw [f]
    obtain ⟨z1, z2, z3, z4⟩ := zone_top i i6
    exact deadW_zone (dead_end 3 (by norm_num) i i6) z1 z2 z3 z4
  · unfold Board.deadB
    rw [B.frame, f, u_dir6]
    obtain ⟨z1, z2, z3, z4⟩ := zone_one i i6 _ (dir6_lt e)
    exact deadW_zone (dead_one 3 (by norm_num) i i6 _ (dir6_lt e)) z1 z2 z3 z4
  · unfold Board.deadB
    rw [front_frame i6]
    have d3 := dead_all 3 (by norm_num) i i6 (Or.inr (by norm_num)) _ (dir6_lt e)
    by_cases z : 3 ≤ i ∨ dir6 e = 0 ∨ dir6 e = 1 ∨ dir6 e = 5
    · obtain ⟨z1, z2, z3, z4⟩ := zone_near i i6 _ (dir6_lt e) z
      exact deadW_zone d3 z1 z2 z3 z4
    · push_neg at z
      have i3 : i < 3 := by omega
      have i0 : i / 3 = 0 := by omega
      obtain ⟨b1, b2, b3, b4⟩ := (u_side _ (dir6_lt e)).resolve_left (by omega)
      have m : (WinMove.frame (B.Γ.D B.o) (B.beg i)).c (B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o + e)) = U (dir6 e) := by
        rw [WinMove.frame_c, beg_eq i6, add_sub_cancel_left, turnV_u, add_sub_cancel_left, u_dir6]
      have at' := at_frame (B.Γ.D B.o) (B.beg i) k
      rw [m] at at'
      have p1 : (0 : ℤ) ≤ (Win.org (0, 0) 0 (i % 3)).1 := by change (0 : ℤ) ≤ 3 * 0 + ((i % 3 : ℕ) : ℤ) * 1; omega
      have p2 : (Win.org (0, 0) 0 (i % 3)).2 = 0 := by change 3 * (0 : ℤ) + ((i % 3 : ℕ) : ℤ) * 0 = 0; omega
      have w := frame_win i3 h
      obtain ⟨l1, l2, l3, l4⟩ := line_same
      refine ⟨d3, ?_, fun q => ?_, fun q => ?_⟩
      · rw [i0]
        have e1 : ((((0 : ℕ) : ℤ), (0 : ℤ)) + U (dir6 e)).1 - ((0 : ℕ) : ℤ) = (U (dir6 e)).1 := by rw [Prod.fst_add]; push_cast; ring
        have e2 : ((((0 : ℕ) : ℤ), (0 : ℤ)) + U (dir6 e)).2 = (U (dir6 e)).2 := by rw [Prod.snd_add]; ring
        rw [e1, e2]
        rcases Nat.eq_zero_or_pos r with r0 | r0
        · subst r0
          have bb : B.back 0 = B.Γ.D (B.o - 1) - B.Γ.D B.o := rfl
          have ft := F.turns (B.o - 1) (by have := F.a_lt; omega) (by have := F.a_lt; omega)
          rw [show B.o - 1 + 1 = B.o by have := F.a_lt; omega] at ft
          have ne : B.back 0 ≠ 0 := by
            rcases C with ⟨-, C⟩ | ⟨C, -⟩
            · obtain ⟨-, C2, -, -⟩ := C
              exact C2
            · have := F.a_lt; omega
          rcases (show B.back 0 = 1 ∨ B.back 0 = -1 ∨ B.back 0 = -2 by omega) with a | a | a
          · have q := half_at (win_right_corner F.a_lt (by omega) i3 h) at'
            unfold Behind
            rw [if_neg (by omega)]
            (try dsimp only) <;> omega
          · obtain ⟨f1, f2⟩ := frame_cut F.a_lt i3 (a := -1) (by norm_num) (by omega)
            have q := half2_at (win_half2 (fun x hx => f1 x (l3 x hx)) (fun x hx => f2 x (l4 x hx)) p1 p2 w) at'
            unfold Behind
            rw [if_pos a]
            (try dsimp only) <;> omega
          · obtain ⟨f1, f2⟩ := frame_cut F.a_lt i3 (a := -2) (by norm_num) (by omega)
            have q := half_at (win_half (fun x hx => f2 x (l1 x hx)) (fun x hx => f1 x (l2 x hx)) p1 p2 w) at'
            unfold Behind
            rw [if_neg (by omega)]
            (try dsimp only) <;> omega
        · unfold Behind
          split_ifs <;> (try dsimp only) <;> (try push_cast) <;> omega
      · have := q.1
        rw [Prod.snd_add] at this
        (try dsimp only at this) <;> omega
      · have := q.2.1
        rw [Prod.fst_add, Prod.snd_add, i0] at this
        push_cast at this
        (try dsimp only at this) <;> omega

theorem node_off {t : Board} {j : ℕ} (hj : j ≤ t.n) : ¬ t.Right (t.Γ.p j) := fun ⟨_, _, _, M, _, F⟩ => F.off M F.lt le_rfl j hj F.ends.symm

theorem tip_left {t : Board} {k : ℕ} (k1 : t.o ≤ k) (k2 : k + 1 < t.n) (c : t.Γ.D (k + 1) ≠ t.Γ.D k) : ¬ t.Right (t.Γ.fin k) := by
  rintro ⟨z, z1, z2, r⟩
  have rt := t.right k k1 k2
  exact r.barrier (t.a_pos.trans z1) t.base t.target' (j := k) (z2.trans k1) k2 (ε := t.Γ.D k) rfl (by omega) (by omega)

/-- **an edge or an overshoot of the plan has no end on the right side and is no edge of the chain** -/
theorem plan_free {t : Board} (Ft : t.Fine) {X : ℤ × ℤ} {d : ℕ} (p : t.Plans X d) : d < 6 ∧ ¬ t.Right X ∧ ¬ t.Right (X + U d) ∧ ¬ t.ChainEdge X d := by
  obtain ⟨k, k1, k2, rfl, hX⟩ := p
  have al := Ft.a_lt
  refine ⟨dir6_lt _, ?_⟩
  rcases hX with rfl | ⟨k3, k4, rfl⟩
  · have st : t.Γ.p k + U (dir6 (t.Γ.D k)) = t.Γ.p (k + 1) := by rw [← u_dir6, t.Γ.step k k2]
    refine ⟨node_off k2.le, by rw [st]; exact node_off k2, fun c => ?_⟩
    obtain ⟨j, j1, j2, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := c.ends
    · exact t.Γ.simple j k (by omega) k2.le e1.symm
    · rw [st] at e2; exact t.Γ.simple j (k + 1) (by omega) k2 e2.symm
  · have st : t.Γ.p (k + 1) + U (dir6 (t.Γ.D k)) = t.Γ.fin k := by rw [← u_dir6]; rfl
    refine ⟨node_off k2, by rw [st]; exact tip_left k1 k3 k4, fun c => ?_⟩
    obtain ⟨j, j1, j2, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := c.ends <;> rw [st] at e2
    · exact Ft.ends_ k (by omega) k3 k4 (j + 1) (by omega) e2.symm
    · exact Ft.ends_ k (by omega) k3 k4 j (by omega) e2.symm

end Board

/-- the two fields of `GeoDead` that are left -/
structure GeoLast (B t : Board) (i T N : ℕ) : Prop where
  whole : t.Γ.D t.o = t.Γ.D (t.o - 1) + 2 → (∀ s ∈ Win.fine (t.Γ.p t.o) (dir6 (t.Γ.D t.o - 1)), s ∈ B.chainCut ∧ (B.bare i).Kept (B.stepAt i) s) ∨
    ∀ s ∈ Win.fine (t.Γ.p t.o) (dir6 (t.Γ.D t.o - 1)), s ∉ B.chainCut ∧ ¬ B.Given s ∧ ∀ v ∈ B.steps i, s ≠ Win.stp v.1 v.2
  other : ∀ X d, d < 6 → ¬ t.Right X → ¬ t.Right (X + Win.U d) → ¬ t.ChainEdge X d → B.dead T N i X ∨ B.dead T N i (X + Win.U d) → ∀ j, j < 3 → (B.bare i).Apart (B.stepAt i) (own X d j) (Win.org X d j, d)

/-- **`LegalisesG ℓ QGeo` from `whole` and `other`**, for every line -/
theorem legalisesG_last {ℓ : Pic.Gen.Line} (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) (last : ∃ J : ℕ, ∀ (B : Board) (l : List ℕ) (r T N i x : ℕ), B.Fine → 9 ≤ B.rr → B.GoodL ℓ l r T N J → i < 6 →
    ((x + J : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) → ∀ (t : Board) (l' : List ℕ), t.Fine → Bk.QNew B l N i t l' → GeoLast B t i T N) : LegalisesG ℓ QGeo := by
  obtain ⟨J₁, H⟩ := Bk.legalisesG_new (ℓ := ℓ) Fl Mo
  obtain ⟨J₂, L⟩ := last
  refine ⟨J₁ + J₂ + 26 * ℓ.eta, fun B l r T N i x F room h i6 ch p => ?_⟩
  have c1 : ((x + J₁ : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) := le_trans (by push_cast; omega) ch
  have c2 : ((x + J₂ : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) := le_trans (by push_cast; omega) ch
  obtain ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6, q⟩ := H B l r T N i x F room (h.mono (by omega)) i6 c1 p
  refine ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6, ?_⟩
  have G := L B l r T N i x F room (h.mono (by omega)) i6 c2 t l₁ Ft q
  obtain ⟨r', T', σ, y, C, Dead, hD, n⟩ := q
  have n' := n.old.old
  have fr := n'.front F i6 C hD (n.back F i6 C hD)
  have on : B.o + 1 < B.n := by
    obtain ⟨q1, q2, -, -⟩ := B.plan_num
    omega
  have N₂ : B.NearD i Dead := by
    rcases hD with rfl | rfl
    · exact Board.nearD_dead F i6 C
    · exact Board.nearD_deadB F i6 C
  have G₀ : GeoDead B t i T N := ⟨n.kept F i6 on N₂ (fr y n'.renew), G.whole, fun X d p dd => by
    obtain ⟨d6, p1, p2, p3⟩ := Board.plan_free Ft p
    exact G.other X d d6 p1 p2 p3 dd, G.other⟩
  have G₁ := G₀.four (h.room Fl (by omega)) i6 n.old.left n.old.tips
  exact n'.geo i6 (n'.core ⟨fr, G₁.kept, n'.ends F, G₁.whole, n.old.left, G₁.new, G₁.other⟩)

end KagomeFront

#print axioms KagomeFront.Board.nearD_deadB
#print axioms KagomeFront.Board.plan_free
#print axioms KagomeFront.legalisesG_last
