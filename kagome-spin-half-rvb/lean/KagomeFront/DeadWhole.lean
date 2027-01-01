/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.DeadNew

/-! # The field `whole` of `GeoDead`

`edge_eq`: a step lies on one coarse edge only.  **`Bk.NewPath.left_mid`**: a start by 120 degrees at `p y`, old path straight on or to the right there: the node between is not on the right side of the old path.
**`Bk.NewPath.whole`**: the field `whole`.  **`legalisesG_other`**: `LegalisesG ℓ QGeo` from the one field `other`, for every line. -/

namespace KagomeFront

open Win

set_option maxHeartbeats 1000000 in
theorem at_fine {X : ℤ × ℤ} {d : ℕ} (d6 : d < 6) {s : Win.Step} (h : s ∈ fine X d) {T : Tri} (hT : s ∈ sides T) : CornerAt T X ∧ CornerAt T (X + Win.U d) := by
  obtain ⟨x, y⟩ := X
  obtain ⟨⟨p, q⟩, k⟩ := s
  obtain ⟨⟨a, b⟩, t⟩ := T
  interval_cases d <;> simp [fine, Win.stp, Win.org, Win.go, V0, V1, V2, V3, V4, V5] at h <;> rcases h with ⟨⟨h1, h2⟩, rfl⟩ | ⟨⟨h1, h2⟩, rfl⟩ | ⟨⟨h1, h2⟩, rfl⟩ <;> cases t <;>
    simp only [sides, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hT <;> constructor <;> corn

theorem side_ne : ∀ d < 6, Win.U ((d + 1) % 6) ≠ Win.U ((d + 5) % 6) ∧ Win.U d ≠ 0 := by decide

/-- a step lies on one coarse edge only -/
theorem edge_eq {X X' : ℤ × ℤ} {d d' : ℕ} (d6 : d < 6) (d6' : d' < 6) {s : Win.Step} (h : s ∈ fine X d) (h' : s ∈ fine X' d') : (X' = X ∧ X' + U d' = X + U d) ∨ (X' = X + U d ∧ X' + U d' = X) := by
  obtain ⟨T₁, s1, p1, p2, p3⟩ := side_at d6 h (Or.inl rfl)
  obtain ⟨T₂, s2, q1, q2, q3⟩ := side_at d6 h (Or.inr rfl)
  have a1 := at_fine d6' h' s1
  have a2 := at_fine d6' h' s2
  have key : ∀ v, CornerAt T₁ v → CornerAt T₂ v → v = X ∨ v = X + U d := fun v k1 k2 => by
    rcases corner_three d6 (Or.inl rfl) p1 p2 p3 k1 with r | r | r
    · exact Or.inl r
    · exact Or.inr r
    · rcases corner_three d6 (Or.inr rfl) q1 q2 q3 k2 with l | l | l
      · exact Or.inl l
      · exact Or.inr l
      · exact absurd (add_left_cancel (r.symm.trans l)) (side_ne d d6).1
  have no : X' + U d' ≠ X' := fun e => (side_ne d' d6').2 (add_left_cancel (e.trans (add_zero _).symm))
  rcases key _ a1.1 a2.1 with r | r <;> rcases key _ a1.2 a2.2 with l | l
  · exact absurd (l.trans r.symm) no
  · exact Or.inl ⟨r, l⟩
  · exact Or.inr ⟨r, l⟩
  · exact absurd (l.trans r.symm) no

theorem u_ne {a b : ℤ} (h : (a - b) % 6 ≠ 0) : u a ≠ u b := fun e => by
  have e1 : ux a = ux b := congrArg Prod.fst e
  have e2 : uy a = uy b := congrArg Prod.snd e
  rcases u_cases a with k | k | k | k | k | k <;> rcases u_cases b with l | l | l | l | l | l <;> omega

/-- **the node between is not on the old right side** -/
theorem Bk.NewPath.left_mid {B t : Board} {i σ y : ℕ} {Dead : ℤ × ℤ → Prop} (h : Bk.NewPath B t (B.o + i / 3) σ Dead y) (e : t.Γ.D y = B.Γ.D (y - 1) + 2) (c : B.Γ.D y ≤ B.Γ.D (y - 1)) :
    ¬ B.Right (B.Γ.p y + u (B.Γ.D (y - 1) + 1)) := by
  have R := h.renew
  have S := h.full.toFull.toSt
  have ay := S.a_lt
  have yo := S.y_le
  have on' := h.lost.o_lt
  have bo := B.o_lt
  have a0 := B.a_pos
  have base := h.lost.base
  have target := h.lost.target
  rintro ⟨z, z1, z2, r⟩
  obtain ⟨D, hD⟩ : ∃ D, B.Γ.D (y - 1) = D := ⟨_, rfl⟩
  rw [hD] at e c r
  have sQ : t.Γ.p (y + 1) = B.Γ.p y + u (D + 2) := by rw [t.Γ.step y S.lt, R.p y le_rfl, e]
  have XQ : B.Γ.p y + u (D + 1) + u (D + 3) = t.Γ.p (y + 1) := by
    have q := u_hex (D + 1)
    rw [show D + 1 + 2 = D + 3 by ring, show D + 1 + 1 = D + 2 by ring] at q
    rw [sQ, add_assoc, q]
  have QX : B.Γ.p y + u (D + 1) = t.Γ.p (y + 1) + u D := by rw [sQ, add_assoc, add_comm (u (D + 2)) (u D), u_hex D]
  have dp := h.lost.deep y ay.le (by omega)
  have fr := h.lost.far y yo
  have x1 := adv_ge B.g (D + 2)
  have x2 := adv_le_one B.g (D + 2)
  have qa : advance B.g (t.Γ.p (y + 1)) = advance B.g (B.Γ.p y) + adv B.g (ux (D + 2)) (uy (D + 2)) := by rw [sQ, advance_u]
  by_cases hq : ∃ j, j ≤ B.n ∧ B.Γ.p j = t.Γ.p (y + 1)
  · obtain ⟨j, j1, j2⟩ := hq
    have jo : B.o + i / 3 < j := by
      by_contra q
      exact S.off j (y + 1) (by omega) (by omega) S.lt j2
    have jn : j < B.n := by
      rcases j1.lt_or_eq with q | q
      · exact q
      · rw [← j2, q] at qa; omega
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨κ, k1, ⟨k2, k3⟩, k⟩ := hit_numbers (P := B.Γ) (g := B.g) (B.Γ.take y (by omega)) (i := y) (j := j') (by omega) le_rfl (by omega) jn.le base target (fun _ _ => rfl) (fun _ _ => rfl) (fun k a b => by omega)
      (fun k a => base k (by omega)) (fun k a => target k (by omega)) (e := D + 2) (by rw [j2, sQ]; rfl)
    change -2 ≤ D + 2 + κ - B.Γ.D (y - 1) at k2
    change D + 2 + κ - B.Γ.D (y - 1) ≤ 2 at k3
    obtain rfl : κ = 0 := by omega
    rw [if_neg (lt_irrefl y)] at k
    obtain ⟨c1, -, c3⟩ := k (by omega)
    have c1 := c1 (by omega)
    have c3 := c3 jn
    by_cases q : B.Γ.D j' = D + 3
    · have s : B.Γ.p y + u (D + 1) = B.Γ.p j' := by rw [QX, ← j2, B.Γ.step j' (by omega), q]; exact u_opp (by omega)
      rw [s] at r
      exact Board.node_off (by omega) ⟨z, z1, z2, r⟩
    · exact r.barrier (by omega) base target (j := j') (by omega) jn (ε := D + 6) (by rw [QX, j2, u_add D 6 (by norm_num)]) (by omega) (by omega)
  · have q := r.next (by omega) (D + 3) (fun j jj ee => hq ⟨j, jj, ee.trans XQ⟩) (by rw [XQ]; omega) (by rw [XQ]; omega)
    rw [XQ] at q
    exact h.old.left (y + 1) R.o_le S.lt ⟨z, z1, z2, q⟩

/-- **the field `whole`** -/
theorem Bk.NewPath.whole {B t : Board} {i σ y : ℕ} {Dead : ℤ × ℤ → Prop} (h : Bk.NewPath B t (B.o + i / 3) σ Dead y) (F : B.Fine) (i6 : i < 6) (on : B.o + 1 < B.n) (N : B.NearD i Dead)
    (N3 : 3 ≤ i → ∀ e : ℤ, Dead (B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o + e))) (yB : y ≤ B.o) :
    t.Γ.D t.o = t.Γ.D (t.o - 1) + 2 → (∀ s ∈ Win.fine (t.Γ.p t.o) (dir6 (t.Γ.D t.o - 1)), s ∈ B.chainCut ∧ (B.bare i).Kept (B.stepAt i) s) ∨
    ∀ s ∈ Win.fine (t.Γ.p t.o) (dir6 (t.Γ.D t.o - 1)), s ∉ B.chainCut ∧ ¬ B.Given s ∧ ∀ v ∈ B.steps i, s ≠ Win.stp v.1 v.2 := by
  intro e
  have R := h.renew
  have S := h.full.toFull.toSt
  have ay := S.a_lt
  have lf := S.left
  have bo := B.o_lt
  have oy : t.o = y := by
    rcases h.start with ⟨o1, -⟩ | ⟨o1, -, e2⟩
    · exact o1
    · rw [o1, Nat.add_sub_cancel] at e; omega
  rw [oy] at e ⊢
  rw [R.D (y - 1) (by omega)] at e
  have ft := F.turns (y - 1) (by omega) (by omega)
  rw [show y - 1 + 1 = y by omega] at ft
  have sQ : t.Γ.p (y + 1) = B.Γ.p y + u (B.Γ.D (y - 1) + 2) := by rw [t.Γ.step y S.lt, R.p y le_rfl, e]
  rw [R.p y le_rfl, e, show B.Γ.D (y - 1) + 2 - 1 = B.Γ.D (y - 1) + 1 by ring]
  by_cases c : B.Γ.D y = B.Γ.D (y - 1) + 1
  · rcases yB.lt_or_eq with yo | yo
    · left
      intro s hs
      refine ⟨⟨y, ay.le, yo, Or.inl (by rw [c]; exact hs)⟩, ?_⟩
      obtain ⟨T, s1, p1, p2, p3⟩ := side_at (dir6_lt _) hs (Or.inl rfl)
      refine ⟨T, s1, fun w => h.full.toFull.alive (y + 1) (by omega) S.lt ?_⟩
      have q := (Board.win_reach F i6 on N w p3).2
      rw [show ((dir6 (B.Γ.D (y - 1) + 1) + 1) % 6) = ((dir6 (B.Γ.D (y - 1) + 1) + (1 : ℕ)) % 6) from rfl, dir6_add, show B.Γ.D (y - 1) + 1 + ((1 : ℕ) : ℤ) = B.Γ.D (y - 1) + 2 by push_cast; ring] at q
      rw [sQ]; exact q
    · exfalso
      refine h.full.toFull.alive (y + 1) (by omega) S.lt ?_
      rw [sQ, show B.Γ.D (y - 1) + 2 = B.Γ.D y + 1 by omega, yo]
      by_cases i3 : 3 ≤ i
      · have q : B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o + 2) = B.Γ.p B.o + u (B.Γ.D B.o + 1) := by rw [show i / 3 = 1 by omega, B.Γ.step B.o bo, add_assoc, u_hex]
        rw [← q]
        exact Lf.Reach.first _ (N3 i3 2)
      · have l := h.lost.left_
        have r := Lf.Reach.first (P := B.Γ) (g := B.g) (a := B.a) (o := B.o + i / 3) _ l
        have i0 : i / 3 = 0 := by omega
        simpa only [i0, Nat.add_zero] using r
  · right
    intro s hs
    have cc : B.Γ.D y ≤ B.Γ.D (y - 1) := by omega
    have Xe : B.Γ.p y + U (dir6 (B.Γ.D (y - 1) + 1)) = B.Γ.p y + u (B.Γ.D (y - 1) + 1) := by rw [← u_dir6]
    have sy := B.Γ.step (y - 1) (by omega)
    rw [show y - 1 + 1 = y by omega] at sy
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨k, k1, k2, hk | ⟨co, hk⟩⟩
      · have st : B.Γ.p k + U (dir6 (B.Γ.D k)) = B.Γ.p (k + 1) := by rw [← u_dir6, B.Γ.step k (by omega)]
        rcases edge_eq (dir6_lt _) (dir6_lt _) hs hk with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · obtain rfl : k = y := B.Γ.index_eq (by omega) (by omega) a1
          rw [Xe, ← u_dir6] at a2
          exact u_ne (by omega) (add_left_cancel a2)
        · rw [st] at a2
          obtain rfl : k + 1 = y := B.Γ.index_eq (by omega) (by omega) a2
          rw [Xe, Nat.add_sub_cancel, B.Γ.step k (by omega)] at a1
          have q : B.Γ.p k + u (B.Γ.D k) + u (B.Γ.D k + 3) = B.Γ.p k := u_opp (by omega)
          exact u_ne (by omega) (add_left_cancel (q.trans a1))
      · have st : B.Γ.p (k + 1) + U (dir6 (B.Γ.D k)) = B.Γ.fin k := by rw [← u_dir6]; rfl
        rcases edge_eq (dir6_lt _) (dir6_lt _) hs hk with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · obtain rfl : k + 1 = y := B.Γ.index_eq (by omega) (by omega) a1
          rw [Xe, ← u_dir6, Nat.add_sub_cancel] at a2
          exact u_ne (by omega) (add_left_cancel a2)
        · rw [st] at a2
          exact F.ends_ k k1 (by omega) co y (by omega) a2.symm
    · rintro ⟨X', d', d6', hk, r1, r2⟩
      rcases edge_eq (dir6_lt _) d6' hs hk with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rw [a2] at r2
      · rw [Xe] at r2
        exact h.left_mid e cc r2
      · exact Board.node_off (by omega) r2
    · intro v hv ee
      obtain ⟨r, r1, rfl⟩ := List.mem_map.1 hv
      have r1 := List.mem_range.1 r1
      have hk : s ∈ fine (B.Γ.p B.o + if r / 3 = 0 then 0 else u (B.Γ.D B.o)) (dir6 (B.Γ.D B.o)) := by rw [ee]; exact mem_fine (Nat.mod_lt r (by decide))
      have so := B.Γ.step B.o bo
      by_cases r3 : r / 3 = 0
      · rw [if_pos r3, add_zero] at hk
        rcases edge_eq (dir6_lt _) (dir6_lt _) hs hk with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · obtain rfl : B.o = y := B.Γ.index_eq (by omega) (by omega) a1
          rw [Xe, ← u_dir6] at a2
          exact u_ne (by omega) (add_left_cancel a2)
        · rw [← u_dir6, ← so] at a2
          exact B.Γ.simple y (B.o + 1) (by omega) (by omega) a2.symm
      · rw [if_neg r3, ← so] at hk
        rcases edge_eq (dir6_lt _) (dir6_lt _) hs hk with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · exact B.Γ.simple y (B.o + 1) (by omega) (by omega) a1.symm
        · rw [← u_dir6] at a2
          exact Board.one_off F i6 on y (by omega) (by rw [show i / 3 = 1 by omega]; exact a2.symm)

namespace Board

theorem far_dead {B : Board} {r T N i : ℕ} (i6 : i < 6) (i3 : 3 ≤ i) (C : B.Cls r T N) (e : ℤ) : B.dead T N i (B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o + e)) := by
  have hN : N = min r 3 := by
    rcases C with ⟨-, C⟩ | ⟨-, -, -, C⟩
    exacts [C.N, C]
  unfold Board.dead
  rw [front_frame i6]
  exact dead_all _ (by split_ifs <;> omega) i i6 (Or.inl i3) _ (dir6_lt _)

theorem far_deadB {B : Board} {r K i : ℕ} (i6 : i < 6) (i3 : 3 ≤ i) (e : ℤ) : B.deadB r K i (B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o + e)) := by
  unfold Board.deadB
  rw [front_frame i6]
  obtain ⟨z1, z2, z3, z4⟩ := zone_near i i6 _ (dir6_lt e) (Or.inl i3)
  exact deadW_zone (dead_all 3 (by norm_num) i i6 (Or.inl i3) _ (dir6_lt e)) z1 z2 z3 z4

end Board

/-- **`LegalisesG ℓ QGeo` from the one field `other`**, for every line: an edge with a dead end, no end on the new right side and not on the new chain is not touched by the lost cell -/
theorem legalisesG_other {ℓ : Pic.Gen.Line} (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) (other : ∃ J : ℕ, ∀ (B : Board) (l : List ℕ) (r T N i x : ℕ), B.Fine → 9 ≤ B.rr → B.GoodL ℓ l r T N J → i < 6 →
    ((x + J : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) → ∀ (t : Board) (l' : List ℕ), t.Fine → Bk.QNew B l N i t l' →
    ∀ X d, d < 6 → ¬ t.Right X → ¬ t.Right (X + Win.U d) → ¬ t.ChainEdge X d → B.dead T N i X ∨ B.dead T N i (X + Win.U d) → ∀ j, j < 3 → (B.bare i).Apart (B.stepAt i) (own X d j) (Win.org X d j, d)) : LegalisesG ℓ QGeo := by
  obtain ⟨J, L⟩ := other
  refine legalisesG_last Fl Mo ⟨J, fun B l r T N i x F room h i6 ch t l' Ft q => ⟨?_, L B l r T N i x F room h i6 ch t l' Ft q⟩⟩
  obtain ⟨r', T', σ, y, C, Dead, hD, n⟩ := q
  have fr := n.old.old.front F i6 C hD (n.back F i6 C hD) y n.old.old.renew
  have on : B.o + 1 < B.n := by
    obtain ⟨q1, q2, -, -⟩ := B.plan_num
    omega
  have N₂ : B.NearD i Dead := by
    rcases hD with rfl | rfl
    · exact Board.nearD_dead F i6 C
    · exact Board.nearD_deadB F i6 C
  exact n.whole F i6 on N₂ (fun i3 e => by
    rcases hD with rfl | rfl
    · exact Board.far_dead i6 i3 C e
    · exact Board.far_deadB i6 i3 e) (by omega)

end KagomeFront

#print axioms KagomeFront.Bk.NewPath.left_mid
#print axioms KagomeFront.Bk.NewPath.whole
#print axioms KagomeFront.legalisesG_other
