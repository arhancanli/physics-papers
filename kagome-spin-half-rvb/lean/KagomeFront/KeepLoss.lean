/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.KeepAhead

/-! # The field `keep`, a loss: `InvW` survives

PAPER (l. 411, 422).  `Geo B t i` (from `QLow`) says that every edge of the new chain and of its older lines was one before: `ce_geo`; so no node and no end is new (`ends_geo`: the foot is no end, because the path is simple), and `cutZ` does not grow.  The right side grows: old points hang on.
The new point `lostPt` lies on the edge `p_q p_(q+1)` of the old plan, `q = o + i/3`.  `i < 3`: one end of the edge is on the right now (`geo_new`).  `i ≥ 3`: the first edge of the unit was cut, is not in the chain any more (`tried`) and so was given up to the right; its end `p_(o+1)` is no node of the
new chain, so it lies on the right (`next_right`); this also covers the overshoot, where `lostPt` is on the next edge of the plan.  Both nodes lie within 2 steps of the front, so the point is right of `K'` (phases 0 to 3) or on the left (phases 4, 5). -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

/-- the boards of the law are fine -/
theorem fine_K {c : Params} {K Kf : ℝ} {f : List ℕ → ℕ → ℕ → ℕ} {n : ℝ} {x : ℕ → ℤ} {W : ℤ} (t : State c K Kf (lawK c K Kf (lawF f n) x W)) (ns : ¬ t.start) (p6 : t.ph ≤ 6) : t.B.Fine := by
  obtain ⟨q1, -, q3, -, q5, -, -⟩ := t.legal.1 p6
  obtain ⟨-, -, -, -, l, T, N, So, -⟩ := t.mark.low.legal.2 (fun h => ns (q3.1 h)) (by rw [q1]; exact p6)
  rw [q5] at So
  first | exact So.fine | exact So.1 | exact So.1.1 | exact So.2.1

section
variable {B t : Board} {i : ℕ} {v v' : ℤ × ℤ}

/-- **after a loss every edge of the chain and of the older lines was one before** -/
theorem ce_geo (G : Geo B t i) (c : t.CE v v') : B.CE v v' ∨ B.CE v' v := by
  obtain ⟨k, k1, k2, q⟩ := c
  have on := t.o_lt
  have mk : ∀ (X : ℤ × ℤ) (d : ℤ), X = v → X + u d = v' → (∀ s ∈ fine X (dir6 d), s ∈ t.chainCut) → B.CE v v' ∨ B.CE v' v := by
    intro X d hX hX' h
    subst hX hX'
    have s0 : Win.stp (org X (dir6 d) 0) (dir6 d) ∈ fine X (dir6 d) := fine_iff.2 ⟨0, by norm_num, rfl⟩
    obtain ⟨j, j1, j2, c⟩ := G.chain _ (h _ s0)
    have jn : B.Γ.p (j + 1) = B.Γ.p j + u (B.Γ.D j) := B.Γ.step j (by have := B.o_lt; omega)
    rcases c with c | ⟨ne, c⟩
    · rcases edge_eq (dir6_lt _) (dir6_lt _) s0 c with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact Or.inl ⟨j, j1, j2, Or.inl ⟨a1.symm, by rw [jn, u_dir6 (B.Γ.D j), a2, ← u_dir6]⟩⟩
      · exact Or.inr ⟨j, j1, j2, Or.inl ⟨by rw [u_dir6 d, a1], by rw [jn, u_dir6 (B.Γ.D j), a2]⟩⟩
    · rcases edge_eq (dir6_lt _) (dir6_lt _) s0 c with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact Or.inl ⟨j, j1, j2, Or.inr ⟨ne, a1.symm, by unfold Walk.fin; rw [u_dir6 (B.Γ.D j), a2, ← u_dir6]⟩⟩
      · exact Or.inr ⟨j, j1, j2, Or.inr ⟨ne, by rw [u_dir6 d, a1], by unfold Walk.fin; rw [u_dir6 (B.Γ.D j), a2]⟩⟩
  rcases q with ⟨e1, e2⟩ | ⟨ne, e1, e2⟩
  · exact mk (t.Γ.p k) (t.Γ.D k) e1.symm (by rw [e2]; exact (t.Γ.step k (by omega)).symm) fun s hs => ⟨k, k1, k2, Or.inl hs⟩
  · exact mk (t.Γ.p (k + 1)) (t.Γ.D k) e1.symm (by rw [e2]; rfl) fun s hs => ⟨k, k1, k2, Or.inr ⟨ne, hs⟩⟩

theorem ends_ce (e : t.Ends v) : ∃ v0, t.CE v0 v := by
  rcases e with ⟨k, k1, k2, rfl⟩ | ⟨k, k1, k2, ne, rfl⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact ⟨t.Γ.p j, j, by omega, by omega, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨t.Γ.p (k + 1), k, k1, k2, Or.inr ⟨ne, rfl, rfl⟩⟩

theorem ce_ends (c : B.CE v v') : (v = B.Γ.p B.a ∨ B.Ends v) ∧ B.Ends v' := by
  obtain ⟨k, k1, k2, ⟨rfl, rfl⟩ | ⟨ne, rfl, rfl⟩⟩ := c
  · refine ⟨?_, Or.inl ⟨k + 1, by omega, by omega, rfl⟩⟩
    by_cases e : k = B.a
    · exact Or.inl (by rw [e])
    · exact Or.inr (Or.inl ⟨k, by omega, k2.le, rfl⟩)
  · exact ⟨Or.inr (Or.inl ⟨k + 1, by omega, by omega, rfl⟩), Or.inr ⟨k, k1, k2, ne, rfl⟩⟩

theorem foot_ne (F : B.Fine) (e : B.Ends v) : v ≠ B.Γ.p B.a := by
  have al := B.a_le
  have ol := B.o_lt
  rcases e with ⟨k, k1, k2, rfl⟩ | ⟨k, k1, k2, ne, rfl⟩
  · exact (B.Γ.simple B.a k k1 (by omega)).symm
  · exact (F.ends_ k k1 (by omega) ne B.a (by omega)).symm

/-- **no node of the chain and no end of an older line is new after a loss** -/
theorem ends_geo (G : Geo B t i) (F : t.Fine) (pa : t.Γ.p t.a = B.Γ.p B.a) (e : t.Ends v) : B.Ends v := by
  obtain ⟨v0, c⟩ := ends_ce e
  rcases ce_geo G c with q | q
  · exact (ce_ends q).2
  · rcases (ce_ends q).1 with h | h
    · exact absurd (h.trans pa.symm) (foot_ne F e)
    · exact h

/-- **the first edge of the unit was cut and then given up: its end lies on the right** -/
theorem next_right (G : Geo B t i) (FB : B.Fine) (Ft : t.Fine) (pa : t.Γ.p t.a = B.Γ.p B.a) (i3 : 3 ≤ i) : t.Right (B.Γ.p (B.o + 1)) := by
  have al := B.a_le
  have ol := B.o_lt
  have e : B.Γ.p (B.o + 1) = B.Γ.p B.o + u (B.Γ.D B.o) := B.Γ.step _ ol
  have b0 : B.beg 0 = B.Γ.p B.o := by unfold Board.beg; simp
  have s0 : Win.stp (B.stepAt 0).1 (B.stepAt 0).2 ∈ fine (B.Γ.p B.o) (dir6 (B.Γ.D B.o)) := fine_iff.2 ⟨0, by norm_num, by
    change Win.stp (org (B.beg 0) (dir6 (B.Γ.D B.o)) 0) (dir6 (B.Γ.D B.o)) = _; rw [b0]⟩
  obtain ⟨X, d, d6, hs, on', r⟩ := G.tried (B.stepAt 0) (List.mem_map.2 ⟨0, List.mem_range.2 (by omega), rfl⟩)
  rcases edge_eq (dir6_lt _) d6 s0 hs with ⟨a1, a2⟩ | ⟨a1, a2⟩
  · rw [a2, ← u_dir6, ← e] at r; exact r
  · rw [← u_dir6, ← e] at a1
    rcases on' with h | ⟨j, j1, hj, j2⟩
    · rw [a1] at h; exact h
    · exfalso
      rw [a1] at hj
      have jo : j ≤ t.o := by rcases j2 with h | ⟨h, -⟩ <;> omega
      by_cases c : j = t.a
      · rw [c, pa] at hj; exact B.Γ.simple B.a (B.o + 1) (by omega) (by omega) hj.symm
      · rcases ends_geo G Ft pa (Or.inl ⟨j, by omega, jo, rfl⟩) with ⟨m, m1, m2, hm⟩ | ⟨m, m1, m2, ne, hm⟩
        · rw [← hj] at hm; exact B.Γ.simple m (B.o + 1) (by omega) (by omega) hm.symm
        · rw [← hj] at hm; exact FB.ends_ m m1 (by omega) ne (B.o + 1) (by omega) hm

/-- **the new recorded point hangs on the right side of the new board** -/
theorem lost_hang (G : Geo B t i) (FB : B.Fine) (Ft : t.Fine) (pa : t.Γ.p t.a = B.Γ.p B.a) (i6 : i < 6) (o2 : B.o + 2 ≤ B.n) :
    ∃ (X : ℤ × ℤ) (e : ℤ), t.Right (X + u e) ∧ (lostPt B i = third X (X + u e) 1 ∨ lostPt B i = third X (X + u e) 2) ∧ ∃ j, j ≤ B.n ∧ X = B.Γ.p j := by
  have hq : i / 3 = 0 ∨ i / 3 = 1 := by omega
  have st : B.Γ.p (B.o + i / 3 + 1) = B.Γ.p (B.o + i / 3) + u (B.Γ.D (B.o + i / 3)) := B.Γ.step _ (by omega)
  have R : t.Right (B.Γ.p (B.o + i / 3)) ∨ t.Right (B.Γ.p (B.o + i / 3 + 1)) := by
    rcases hq with h | h
    · have q := geo_new G
      have b0 : B.beg i = B.Γ.p B.o := by unfold Board.beg; rw [if_pos h, add_zero]
      rw [b0, ← u_dir6] at q
      rw [st, h]; exact q
    · rw [h]; exact Or.inl (next_right G FB Ft pa (by omega))
  rcases R with R | R
  · have back : B.Γ.p (B.o + i / 3 + 1) + u (B.Γ.D (B.o + i / 3) + 3) = B.Γ.p (B.o + i / 3) := by rw [st, add_assoc, u_rev, add_zero]
    refine ⟨B.Γ.p (B.o + i / 3 + 1), B.Γ.D (B.o + i / 3) + 3, by rw [back]; exact R, ?_, B.o + i / 3 + 1, by omega, rfl⟩
    rw [back]; unfold lostPt
    split_ifs
    · exact Or.inr (third_rev (B.Γ.p (B.o + i / 3)) (B.Γ.p (B.o + i / 3 + 1)) 1).symm
    · exact Or.inl (third_rev (B.Γ.p (B.o + i / 3)) (B.Γ.p (B.o + i / 3 + 1)) 2).symm
  · refine ⟨B.Γ.p (B.o + i / 3), B.Γ.D (B.o + i / 3), by rw [← st]; exact R, ?_, B.o + i / 3, by omega, rfl⟩
    rw [← st]; unfold lostPt
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

end

section
variable {x : ℕ → ℤ} {w : ℤ}

theorem kf_ceil (k : KLine x w) (m : ℕ) : ∃ b : ℕ, kf x m ≤ 3 * x b ∧ m ≤ 3 * b ∧ 3 * b ≤ m + 2 := by
  obtain ⟨j, q, q3, rfl⟩ : ∃ j q, q < 3 ∧ m = 3 * j + q := ⟨m / 3, m % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  obtain ⟨k0, k1, k2, -⟩ := kf4 x j
  have st := k.step j
  interval_cases q
  · exact ⟨j, by rw [Nat.add_zero, k0], by omega, by omega⟩
  · exact ⟨j + 1, by rw [k1]; omega, by omega, by omega⟩
  · exact ⟨j + 1, by rw [k2]; omega, by omega, by omega⟩

theorem kf_mid (k : KLine x w) (m : ℕ) : (m : ℤ) ≤ 2 * kf x m + 3 * w ∧ 0 ≤ kf x m := by
  obtain ⟨j, q, q3, rfl⟩ : ∃ j q, q < 3 ∧ m = 3 * j + q := ⟨m / 3, m % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  obtain ⟨k0, k1, k2, -⟩ := kf4 x j
  have m1 := (k.mid j).2
  have m2 := (k.mid (j + 1)).2
  have p1 := k.pos j
  have p2 := k.pos (j + 1)
  push_cast at m2
  interval_cases q
  · rw [Nat.add_zero, k0]; push_cast; omega
  · rw [k1]; push_cast; omega
  · rw [k2]; push_cast; omega

/-- phases 0 to 3: the inner points of an edge near the front lie right of `K'` -/
theorem right_pt (k : KLine x w) {f a b : ℤ × ℤ} (F : ∀ v, Nr 5 v f → NodeRight x v) (h1 : Nr 2 a f) (h2 : Nr 2 b f) {r : ℤ} (r1 : r = 1 ∨ r = 2) : PtRight x (third a b r) := by
  intro m hm
  by_contra c
  have c := not_lt.1 c
  obtain ⟨z, z1, z2, z3⟩ := kf_ceil k m
  unfold third at hm c
  dsimp only at hm c
  have q : x z < (3 * a.1 + r * (b.1 - a.1)) / 3 := F ((3 * a.1 + r * (b.1 - a.1)) / 3, -(z : ℤ)) (by
    unfold Nr at h1 h2 ⊢; dsimp only
    rcases r1 with rfl | rfl <;> omega) z rfl
  rcases r1 with rfl | rfl <;> omega

/-- phases 4 and 5: the inner points of an edge near the front lie on the left -/
theorem left_pt (k : KLine x w) {n : ℝ} {ph : ℕ} {f a b : ℤ × ℤ} (F : FrontF x w n ph f) (hn : 30 * 1048576 ≤ n) (p4 : 4 ≤ ph) (p5 : ph ≤ 5) (h1 : Nr 3 a f) (h2 : Nr 3 b f) {r : ℤ} (r1 : r = 1 ∨ r = 2) : PtLeft x (third a b r) := by
  obtain ⟨a1, a4, a5⟩ := F.num hn k p4 p5 h1
  obtain ⟨b1, b4, b5⟩ := F.num hn k p4 p5 h2
  by_cases low : (third a b r).2 ≤ -3
  · refine Or.inl ⟨low, fun m hm => ?_⟩
    obtain ⟨km, k0⟩ := kf_mid k m
    unfold third at hm ⊢
    dsimp only at hm ⊢
    rcases (show ph = 4 ∨ ph = 5 by omega) with e | e
    · have q1 := a4 e; have q2 := b4 e
      rcases r1 with rfl | rfl <;> omega
    · obtain ⟨-, q1, -⟩ := a5 e; obtain ⟨-, q2, -⟩ := b5 e
      rcases r1 with rfl | rfl <;> omega
  · refine Or.inr ⟨by omega, ?_⟩
    unfold third; dsimp only
    rcases r1 with rfl | rfl <;> omega

end

section
variable {ℓ : Gen.Line} {J : ℝ} {J₀ : ℕ} {δ c₂ ps pc n : ℝ} {lam : ℕ} {x : ℕ → ℤ} {w : ℤ}

/-- **the field `keep`, second half: a loss** -/
theorem keep_loss (e1 : (1 : ℝ) ≤ ℓ.eta) (hJ : 2 * (ℓ.eta : ℝ) ≤ J) (hn : 30 * 1048576 ≤ n) (k : KLine x w) (s : WalkF ℓ (cstL ℓ J J₀ δ c₂ lam ps pc n) lam x w (InvW x n))
    (t : State (cstL ℓ J J₀ δ c₂ lam ps pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) (lawK (cstL ℓ J J₀ δ c₂ lam ps pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) n) x (w + 6))) {l l' : List ℕ} {N i : ℕ} (ns : ¬ s.start) (p5 : s.ph ≤ 5) (ty : s.Typical)
    (M : UnitMove s.toL t) (i6 : i < 6) (Q : QLow s.B l N i t.B l') (ep : t.mark.past = s.mark.past) (el : t.mark.lost = s.mark.lost ∪ {lostPt s.B i}) : InvW x n t.ph t.mark.past t.B t.mark.lost := by
  have ph : t.ph = s.ph := M.ph
  have F := front_I e1 hJ hn k s p5 ns ty
  have inv : InvW x n s.ph s.mark.past s.B s.mark.lost := s.legal.2.2.1 ns (by omega)
  obtain ⟨G, tl⟩ := Q inv.low
  have FB : s.B.Fine := fine_K s.toL ns (show s.ph ≤ 6 by omega)
  have Ft : t.B.Fine := fine_K t M.start (by omega)
  have pa : t.B.Γ.p t.B.a = s.B.Γ.p s.B.a := move_base M.path
  have ta : t.B.a = s.B.a := M.a
  have al := s.B.a_le
  have ol := s.B.o_lt
  have o2 : s.B.o + 2 ≤ s.B.n := by
    have a := FB.a_lt
    have f := FB.far (s.B.o - 1) (by omega)
    have g := (s.B.Γ.lip s.B.g (s.B.o - 1) (s.B.n - (s.B.o - 1)) (by omega)).2
    rw [Nat.add_sub_cancel' (by omega : s.B.o - 1 ≤ s.B.n)] at g
    omega
  have bp : ∀ j, j ≤ s.B.a → t.B.Γ.p j = s.B.Γ.p j := fun j hj => by
    rcases M.path with A | ⟨y, V⟩
    · exact A.p j (show j ≤ s.B.n by omega)
    · exact V.p j (hj.trans V.a_le)
  have pn : s.ph = 5 → (t.B.Γ.p t.B.n).2 = (s.B.Γ.p s.B.n).2 := fun h => by
    rcases M.path with A | ⟨y, V⟩
    · have q1 : t.B.n = s.B.n := A.n
      have q2 : t.B.Γ.p s.B.n = s.B.Γ.p s.B.n := A.p s.B.n le_rfl
      have q3 : t.B.Γ.p t.B.n = t.B.Γ.p s.B.n := congrArg t.B.Γ.p q1
      rw [q3, q2]
    · have g5 : s.B.g = 5 := by rw [s.dir_eq, if_pos p5, h]; rfl
      have q : advance s.B.g (t.B.Γ.p t.B.n) = advance s.B.g (s.B.Γ.p s.B.n) := V.goal
      rw [g5, (adv_all _).2.2.1, (adv_all _).2.2.1] at q; omega
  obtain ⟨X, e, r, t3, j, jn, Xj⟩ := lost_hang G FB Ft pa i6 o2
  have near : Nr 2 (s.B.Γ.p (s.B.o + i / 3)) (s.B.Γ.p s.B.o) ∧ Nr 2 (s.B.Γ.p (s.B.o + i / 3 + 1)) (s.B.Γ.p s.B.o) := ⟨(node_nr s.B (i / 3) (by omega)).mono (by omega), (node_nr s.B (i / 3 + 1) (by omega)).mono (by push_cast; omega)⟩
  have r12 : (if i % 3 = 0 then (1 : ℤ) else 2) = 1 ∨ (if i % 3 = 0 then (1 : ℤ) else 2) = 2 := by split_ifs <;> simp
  rw [ph, ep, el]
  refine ⟨tl, inv.mem0, fun p3 v hv => inv.right p3 v (ends_geo G Ft pa hv), fun p1 p3 j hj m em b => ?_, fun p3 y hy => ?_, fun p4 => by rw [pa]; exact inv.col p4, inv.tags, inv.memR, inv.memO, fun p4 i hi v hv => inv.apart p4 i hi v (ends_geo G Ft pa hv), fun p4 y hy => ?_⟩
  · rw [ta] at hj
    rw [bp j hj] at em ⊢
    exact inv.base p1 p3 j hj m em b
  · rcases hy with hy | rfl
    · rcases inv.lostR p3 y hy with q | ⟨q, q' | ⟨q2, q'⟩⟩
      · exact Or.inl q
      · exact Or.inr ⟨q, Or.inl (q'.grow G.grow)⟩
      · exact Or.inr ⟨q, Or.inr ⟨q2, q'.grow G.grow⟩⟩
    · exact Or.inr ⟨right_pt k (F.low p3) near.1 near.2 r12, Or.inl ⟨X, e, r, t3⟩⟩
  · rcases hy with hy | rfl
    · rcases inv.lostL p4 y hy with q | q | ⟨l, ⟨X', e', r', rg, t3'⟩ | q⟩
      · exact Or.inl q
      · exact Or.inr (Or.inl (q.sub fun v v' c => Or.inl (ce_geo G c)))
      · exact Or.inr (Or.inr ⟨l, Or.inl ⟨X', e', G.grow _ r', fun h5 => by rw [pn (by omega), bp 0 (Nat.zero_le _)]; exact rg h5, t3'⟩⟩)
      · omega
    · refine Or.inr (Or.inr ⟨Or.inl (left_pt k F hn p4 p5 (near.1.mono (by norm_num)) (near.2.mono (by norm_num)) r12), Or.inl ⟨X, e, r, fun h5 => ?_, t3⟩⟩)
      have g5 : s.B.g = 5 := by rw [s.dir_eq, if_pos p5, show s.ph = 5 by omega]; rfl
      rw [pn (by omega), bp 0 (Nat.zero_le _), Xj]
      have b1 := s.B.base j jn
      have b2 := s.B.target' j jn
      rw [g5, (adv_all _).2.2.1, (adv_all _).2.2.1] at b1 b2
      omega

/-- **the field `keep`** -/
theorem keep_I (e1 : (1 : ℝ) ≤ ℓ.eta) (hJ : 2 * (ℓ.eta : ℝ) ≤ J) (hn : 30 * 1048576 ≤ n) (k : KLine x w) : KeepU (cstL ℓ J J₀ δ c₂ lam ps pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) n) x (w + 6) (InvW x n) QLow where
  ahead := fun s t ns p5 ty M go ep el => keep_ahead e1 hJ hn k s t ns p5 ty M go ep el
  loss := fun s t _ _ _ _ ns p5 ty M i6 _ Q ep el => keep_loss e1 hJ hn k s t ns p5 ty M i6 Q ep el

end

end KagomeFront

#print axioms KagomeFront.keep_I
