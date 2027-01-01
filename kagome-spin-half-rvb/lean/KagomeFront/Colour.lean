/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LeftSide
import KagomeFront.NoChord
import KagomeFront.Away

/-! # The lost window lies on the right side of the new path

`Board.AtR t m A`: the coarse triangle `A` has the corner `p m` and lies there on the right of the path of `t`.  `atR_right`: so it is if another corner is right of `t`.  `atR_other`: a triangle that is right at one node of the path is right at
the others.  **`Bk.NewPath.win_colour`**: every coarse triangle that the lost window reaches is right of the new path at each of its common corners.  No list of cases. -/

namespace KagomeFront

open Win Finset

theorem co_at {T : Tri} {v : ℤ × ℤ} (h : v ∈ corners (co T)) : CornerAt T v := by
  obtain ⟨⟨x, y⟩, t⟩ := T
  cases t
  · rw [co_dn] at h
    rw [at_down]
    split_ifs at h
    · rw [mem_dn] at h; omega
    · rw [mem_up] at h; omega
    · rw [mem_dn] at h; omega
  · rw [co_up] at h
    rw [at_up]
    split_ifs at h
    · rw [mem_up] at h; omega
    · rw [mem_dn] at h; omega

theorem edge_sym {X : ℤ × ℤ} {d : ℕ} (d6 : d < 6) {s : Win.Step} (h : s ∈ fine X d) : s ∈ fine (X + U d) ((d + 3) % 6) := by
  have e := fine_back (X := X + U d) (d := (d + 3) % 6) (Nat.mod_lt _ (by norm_num)) s
  have e1 : X + U d + U ((d + 3) % 6) = X := by
    obtain ⟨a, b⟩ := X
    interval_cases d <;> simp [U]
  rw [e1, show ((d + 3) % 6 + 3) % 6 = d by omega] at e
  exact e h

theorem tri_mem' {X v : ℤ × ℤ} {f : ℤ} (h : v ∈ corners (tri X (dir6 f))) : v = X ∨ v = X + u f ∨ v = X + u (f + 1) := by
  rw [u_dir6, u_dir6, dir6_succ]; exact tri_mem (dir6_lt _) h

theorem tri_of' {X : ℤ × ℤ} {A : Tri} {h : ℤ} (x : X ∈ corners A) (y : X + u h ∈ corners A) : A = tri X (dir6 h) ∨ A = tri X (dir6 (h - 1)) := by
  rw [u_dir6] at y
  rcases tri_of (dir6_lt h) x y with q | q
  · exact .inl q
  · exact .inr (by rw [q, dir6_pred])

theorem dir6_congr {a b : ℤ} (h : (a - b) % 6 = 0) : dir6 a = dir6 b := by unfold dir6; omega

theorem same_dir {X : ℤ × ℤ} {a b : ℤ} (h : X + u a = X + u b) : (a - b) % 6 = 0 := by
  by_contra z
  exact u_ne z (add_left_cancel h)

/-- two different corners of a coarse triangle are neighbours -/
theorem corner_step {T : Tri} {v w : ℤ × ℤ} (h : v ∈ corners (co T)) (k : w ∈ corners (co T)) (ne : w ≠ v) : ∃ e : ℤ, w = v + u e := by
  rcases (co_at h).two (co_at k) with q | ⟨e, e6, q⟩
  · exact absurd q ne
  · exact ⟨e, by rw [u_dir6, show dir6 (e : ℤ) = e by unfold dir6; omega]; exact q⟩

namespace Board

/-- the triangle `A` lies at its corner `p m` on the right of the path -/
def AtR (t : Board) (m : ℕ) (A : Tri) : Prop := ∃ f : ℤ, t.Γ.D (m - 1) - 3 ≤ f ∧ f + 1 ≤ t.Γ.D m ∧ A = tri (t.Γ.p m) (dir6 f)

variable {B t : Board}

theorem atR_right {m : ℕ} {h : ℤ} {A : Tri} (am : t.a < m) (mn : m + 1 < t.n) (d0 : advance t.g (t.Γ.p 0) + 2 ≤ advance t.g (t.Γ.p m)) (d1 : advance t.g (t.Γ.p m) + 2 ≤ advance t.g (t.Γ.p t.n))
    (r : t.Right (t.Γ.p m + u h)) (c1 : t.Γ.p m ∈ corners A) (c2 : t.Γ.p m + u h ∈ corners A) : t.AtR m A := by
  obtain ⟨h0, a1, a2, a3⟩ : ∃ h0 : ℤ, (h0 - h) % 6 = 0 ∧ t.Γ.D (m - 1) - 3 ≤ h0 ∧ h0 < t.Γ.D (m - 1) + 3 := ⟨t.Γ.D (m - 1) - 3 + (h - (t.Γ.D (m - 1) - 3)) % 6, by omega, by omega, by omega⟩
  rw [← u_congr a1] at r c2
  have b1 : h0 ≤ t.Γ.D m := by
    by_contra z
    exact left_out am.le mn d0 d1 (by omega) a3 r
  have b2 : h0 ≠ t.Γ.D m := fun z => node_off (t := t) (j := m + 1) (by omega) (by rw [t.Γ.step m (by omega), ← z]; exact r)
  have b3 : h0 ≠ t.Γ.D (m - 1) - 3 := fun z => by
    have s := back_step t.Γ (i := m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega] at s
    refine node_off (t := t) (j := m - 1) (by omega) ?_
    rw [← s, ← u_congr (show (h0 - (t.Γ.D (m - 1) + 3)) % 6 = 0 by omega)]; exact r
  rcases tri_of' c1 c2 with q | q
  · exact ⟨h0, by omega, by omega, q⟩
  · exact ⟨h0 - 1, by omega, by omega, q⟩

theorem atR_other {l m : ℕ} {A : Tri} (al : t.a < l) (ln : l + 1 < t.n) (am : t.a < m) (mn : m + 1 < t.n) (ne : l ≠ m) (r : t.AtR l A) (c : t.Γ.p m ∈ corners A) : t.AtR m A := by
  obtain ⟨f, f1, f2, rfl⟩ := r
  have tl := t.Γ.turn (l - 1) (by omega)
  have tm := t.Γ.turn (m - 1) (by omega)
  rw [show l - 1 + 1 = l by omega] at tl
  rw [show m - 1 + 1 = m by omega] at tm
  have key : ∀ h : ℤ, t.Γ.p m = t.Γ.p l + u h → t.Γ.D (l - 1) - 3 ≤ h → h ≤ t.Γ.D l →
      (h + 1 ≤ t.Γ.D l → ∃ k : ℤ, k % 6 = 0 ∧ t.Γ.D (m - 1) - 3 ≤ h + 2 + k ∧ h + 3 + k ≤ t.Γ.D m) ∧
      (t.Γ.D (l - 1) - 2 ≤ h → ∃ k : ℤ, k % 6 = 0 ∧ t.Γ.D (m - 1) - 3 ≤ h + 3 + k ∧ h + 4 + k ≤ t.Γ.D m) := by
    intro h q h1 h2
    have n1 : h = t.Γ.D l → m = l + 1 := fun z => by
      rw [z, ← t.Γ.step l (by omega)] at q
      by_contra w
      rcases lt_or_gt_of_ne w with w | w
      · exact t.Γ.simple m (l + 1) w (by omega) q
      · exact t.Γ.simple (l + 1) m w (by omega) q.symm
    have n2 : h = t.Γ.D (l - 1) - 3 → m = l - 1 := fun z => by
      have s := back_step t.Γ (i := l - 1) (by omega)
      rw [show l - 1 + 1 = l by omega] at s
      rw [u_congr (show (h - (t.Γ.D (l - 1) + 3)) % 6 = 0 by omega), s] at q
      by_contra w
      rcases lt_or_gt_of_ne w with w | w
      · exact t.Γ.simple m (l - 1) w (by omega) q
      · exact t.Γ.simple (l - 1) m w (by omega) q.symm
    rcases lt_trichotomy l m with c1 | c1 | c1
    · rcases Nat.lt_or_ge (l + 1) m with c2 | c2
      · obtain ⟨f', p1, p2, p3, p4, p5, -, p7, p8⟩ := pairW t.base t.target' (by omega) c2 (by omega) q
        obtain rfl : f' = h := by omega
        have p5 := p5 (by omega)
        exact ⟨fun _ => ⟨-6, by norm_num, by omega, by omega⟩, fun _ => ⟨-6, by norm_num, by omega, by omega⟩⟩
      · obtain rfl : m = l + 1 := by omega
        have s := t.Γ.step l (by omega)
        rw [q] at s
        have := same_dir s
        rw [Nat.add_sub_cancel] at tm ⊢
        exact ⟨fun _ => by omega, fun _ => ⟨-6, by norm_num, by omega, by omega⟩⟩
    · exact absurd c1 ne
    · have q' : t.Γ.p l = t.Γ.p m + u (h + 3) := by rw [q]; exact (u_opp (by omega)).symm
      rcases Nat.lt_or_ge (m + 1) l with c2 | c2
      · obtain ⟨f', p1, p2, p3, p4, p5, p6, p7, p8⟩ := pairW t.base t.target' (by omega) c2 (by omega) q'
        have w : f' < t.Γ.D m := by
          by_contra w
          have := p6 (by omega); omega
        have p5 := p5 w
        obtain rfl : f' = h + 3 := by omega
        exact ⟨fun _ => ⟨0, by norm_num, by omega, by omega⟩, fun _ => ⟨0, by norm_num, by omega, by omega⟩⟩
      · obtain rfl : l = m + 1 := by omega
        have s := t.Γ.step m (by omega)
        rw [q'] at s
        have := same_dir s
        rw [Nat.add_sub_cancel] at h1 tl n2 ⊢
        exact ⟨fun _ => ⟨0, by norm_num, by omega, by omega⟩, fun _ => by omega⟩
  rcases tri_mem' c with q | q | q
  · rcases lt_or_gt_of_ne ne with w | w
    · exact (t.Γ.simple l m w (by omega) q.symm).elim
    · exact (t.Γ.simple m l w (by omega) q).elim
  · obtain ⟨k, k0, k1, k2⟩ := (key f q f1 (by omega)).1 f2
    exact ⟨f + 2 + k, k1, by omega, by rw [q, dir6_congr (show (f + 2 + k - (f + 2)) % 6 = 0 by omega), tri_turn]⟩
  · obtain ⟨k, k0, k1, k2⟩ := (key (f + 1) q (by omega) f2).2 (by omega)
    exact ⟨f + 1 + 3 + k, k1, by omega, by rw [q, dir6_congr (show (f + 1 + 3 + k - (f + 4)) % 6 = 0 by omega), tri_turn2]⟩

/-- the steps of the first edge of a unit are cut when the second edge is lost -/
theorem cut_unit {i : ℕ} (i3 : 3 ≤ i) {s : Win.Step} (h : s ∈ fine (B.Γ.p B.o) (dir6 (B.Γ.D B.o))) : s ∈ (B.bare i).M := by
  obtain ⟨r, r3, rfl⟩ := fine_ex.1 h
  refine Or.inr ⟨B.stepAt r, List.mem_map.2 ⟨r, List.mem_range.2 (by omega), rfl⟩, ?_⟩
  unfold stepAt
  rw [if_pos (by omega), add_zero, Nat.mod_eq_of_lt r3]

theorem cut_old {i k : ℕ} (ak : B.a ≤ k) (ko : k < B.o + i / 3) (i6 : i < 6) {s : Win.Step} (h : s ∈ fine (B.Γ.p k) (dir6 (B.Γ.D k))) : s ∈ (B.bare i).M := by
  rcases Nat.lt_or_ge k B.o with c | c
  · exact cut_edge ak c h
  · obtain rfl : k = B.o := by omega
    exact cut_unit (by omega) h

theorem cut_old_back {i k : ℕ} (ak : B.a ≤ k) (ko : k < B.o + i / 3) (kn : k < B.n) (i6 : i < 6) {s : Win.Step} (h : s ∈ fine (B.Γ.p (k + 1)) (dir6 (B.Γ.D k + 3))) : s ∈ (B.bare i).M := by
  refine cut_old ak ko i6 ?_
  rw [B.Γ.step k kn, u_dir6, show dir6 (B.Γ.D k + 3) = (dir6 (B.Γ.D k) + 3) % 6 by unfold dir6; omega] at h
  exact fine_back (dir6_lt _) s h

/-- all corners of the window are reached over dead nodes -/
theorem win_reach' (F : B.Fine) {i : ℕ} {Dead : ℤ × ℤ → Prop} (i6 : i < 6) (on : B.o + 1 < B.n) (N : B.NearD i Dead) {T' : Tri} (h : T' ∈ (B.bare i).win (B.stepAt i)) {v : ℤ × ℤ} (k : CornerAt T' v) :
    Dead v ∧ KagomeFront.Reach B.Γ (B.o + i / 3) Dead v := by
  have r1 : KagomeFront.Reach B.Γ (B.o + i / 3) Dead (B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o)) := .first _ N.top
  have nb : ∀ e : ℤ, Dead (B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o) + u e) ∧ KagomeFront.Reach B.Γ (B.o + i / 3) Dead (B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o) + u e) := fun e => by
    have d := N.one (e - B.Γ.D B.o)
    rw [add_sub_cancel] at d
    exact ⟨d, .next _ _ r1 (one_off F i6 on) d⟩
  rcases win_cover i6 h with h0 | h1
  · rcases h0.two k with rfl | ⟨e, e6, rfl⟩
    · have := nb (B.Γ.D B.o + 3)
      rwa [u_opp (by omega)] at this
    · have q : U e = u (B.Γ.D B.o + ((e : ℤ) - B.Γ.D B.o)) := by rw [u_dir6]; congr 1; unfold dir6; omega
      rw [q] at k ⊢
      exact ⟨N.near T' h _ k, .first _ (N.near T' h _ k)⟩
  · rcases h1.two k with rfl | ⟨e, e6, rfl⟩
    · exact ⟨N.top, r1⟩
    · have q : U e = u (e : ℤ) := by rw [u_dir6]; congr 1; unfold dir6; omega
      rw [q]
      exact nb _

end Board

variable {B t : Board} {i σ y : ℕ} {Dead : ℤ × ℤ → Prop}

/-- **a node reached over dead nodes is a common node or right of the new path** -/
theorem Bk.NewPath.common_or_right (h : Bk.NewPath B t (B.o + i / 3) σ Dead y) {v : ℤ × ℤ} (r : KagomeFront.Reach B.Γ (B.o + i / 3) Dead v) : (∃ m, m ≤ y ∧ t.Γ.p m = v) ∨ t.Right v := by
  have h' := h.old.old
  have R := h.renew
  have ay := h.full.a_lt
  rcases Full.reach_right h'.lost h'.full r with ⟨j, j1, j2⟩ | c
  · rcases Nat.lt_or_ge y j with w | w
    · right; rw [← j2]; exact h'.old_right w j1
    · left; exact ⟨j, w, by rw [R.p j w]; exact j2⟩
  · right; exact ⟨y, by rw [R.a]; omega, R.o_ge, by rw [h.g]; exact c⟩

/-- over an edge at a common node that is not cut and not the first edge of the new plan one stays on the right side -/
theorem Bk.NewPath.turnR (h : Bk.NewPath B t (B.o + i / 3) σ Dead y) (i6 : i < 6) {l : ℕ} (ly : l ≤ y) (a1 : t.a < l) (a2 : l + 1 < t.n) {A A' : Tri} {e : ℤ} {s : Win.Step} (r : t.AtR l A) (b3 : t.Γ.p l ∈ corners A')
    (b2 : t.Γ.p l + u e ∈ corners A) (b4 : t.Γ.p l + u e ∈ corners A') (hs : s ∈ fine (t.Γ.p l) (dir6 e)) (cut : s ∉ (B.bare i).M) : t.AtR l A' ∨ l = y ∧ t.Γ.p l + u e = t.Γ.p (y + 1) := by
  have R := h.renew
  have yo : y ≤ B.o + i / 3 := h.full.y_le
  have ta := R.a
  have on := B.o_lt
  have tl := t.Γ.turn (l - 1) (by omega)
  rw [show l - 1 + 1 = l by omega] at tl
  obtain ⟨f, f1, f2, rfl⟩ := r
  obtain ⟨e', e1, e2, e3⟩ : ∃ e' : ℤ, (e - e') % 6 = 0 ∧ t.Γ.D (l - 1) - 3 ≤ e' ∧ e' ≤ t.Γ.D l := by
    rcases tri_mem' b2 with q | q | q
    · exact (u_zero (add_eq_left.1 q)).elim
    · exact ⟨f, same_dir q, f1, by omega⟩
    · exact ⟨f + 1, same_dir q, by omega, f2⟩
  rw [u_congr e1] at b4 ⊢
  rw [dir6_congr e1] at hs
  by_cases n1 : e' = t.Γ.D l
  · rcases ly.lt_or_eq with g | g
    · rw [n1, R.p l ly, R.D l g] at hs
      exact (cut (Board.cut_old (by omega) (by omega) i6 hs)).elim
    · right; exact ⟨g, by rw [n1, ← t.Γ.step l (by omega), g]⟩
  left
  have n2 : e' ≠ t.Γ.D (l - 1) - 3 := fun z => by
    rw [z, R.p l ly, R.D (l - 1) (by omega), dir6_congr (show (B.Γ.D (l - 1) - 3 - (B.Γ.D (l - 1) + 3)) % 6 = 0 by omega)] at hs
    refine cut (Board.cut_old_back (k := l - 1) (by omega) (by omega) (by omega) i6 ?_)
    rw [show l - 1 + 1 = l by omega]; exact hs
  rcases tri_of' b3 b4 with q | q
  · exact ⟨e', by omega, by omega, q⟩
  · exact ⟨e' - 1, by omega, by omega, q⟩

/-- **the lost window lies on the right side of the new path** -/
theorem Bk.NewPath.win_colour (h : Bk.NewPath B t (B.o + i / 3) σ Dead y) (F : B.Fine) (i6 : i < 6) (on : B.o + 1 < B.n) (N : B.NearD i Dead) (aw : advance B.g (B.Γ.p B.a) + 8 ≤ advance B.g (B.Γ.p B.o)) :
    ∀ T, InWin (B.bare i).M (B.stepAt i).1 (B.stepAt i).2 T → ∀ m, m ≤ y → t.Γ.p m ∈ corners (co T) → t.AtR m (co T) := by
  have R := h.renew
  have ay := h.full.a_lt
  have yo : y ≤ B.o + i / 3 := h.full.y_le
  have yt : y < t.n := lt_of_le_of_lt R.o_ge t.o_lt
  have ta := R.a
  have tg := h.g
  have goal := R.goal
  have ap := B.a_pos
  -- the numbers at a common corner
  have mid : ∀ {T}, InWin (B.bare i).M (B.stepAt i).1 (B.stepAt i).2 T → ∀ m, m ≤ y → t.Γ.p m ∈ corners (co T) →
      t.a < m ∧ m + 1 < t.n ∧ advance t.g (t.Γ.p 0) + 2 ≤ advance t.g (t.Γ.p m) ∧ advance t.g (t.Γ.p m) + 2 ≤ advance t.g (t.Γ.p t.n) := fun {T} hT m my c => by
    have c' := c
    rw [R.p m my] at c'
    have a1 := Board.late aw hT c' (j := m) (by omega)
    have f1 := Board.front_near B.g hT c'
    have f2 := Board.far7 F (le_refl B.o)
    have f3 := B.slit 0 (by omega)
    have p0 := R.p 0 (by omega)
    have pm := R.p m my
    rw [tg, goal, p0, pm]
    refine ⟨by omega, ?_, by omega, by omega⟩
    by_contra z
    have z : m + 1 = t.n := by omega
    have s := t.Γ.step m (by omega)
    have nb := Board.adv_nb B.g (t.Γ.p m) (t.Γ.D m)
    rw [← s, show t.Γ.p (m + 1) = t.Γ.p t.n from congrArg t.Γ.p z, goal, pm] at nb
    omega
  have col : ∀ {T}, InWin (B.bare i).M (B.stepAt i).1 (B.stepAt i).2 T → ∀ {v}, v ∈ corners (co T) → t.Right v → ∀ m, m ≤ y → t.Γ.p m ∈ corners (co T) → t.AtR m (co T) := fun {T} hT {v} hv r m my c => by
    obtain ⟨a1, a2, a3, a4⟩ := mid hT m my c
    obtain ⟨e, he⟩ := corner_step c hv (fun z => Board.node_off (t := t) (j := m) (by omega) (by rw [← z]; exact r))
    rw [he] at r hv
    exact Board.atR_right a1 a2 a3 a4 r c hv
  intro T hT
  induction hT with
  | seed T nr sd =>
    have hw : InWin (B.bare i).M (B.stepAt i).1 (B.stepAt i).2 T := .seed T nr sd
    have r1 : t.Right (B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o)) := by
      rcases h.common_or_right (.first _ N.top) with ⟨m, m1, m2⟩ | r
      · rw [R.p m m1] at m2
        exact (Board.one_off F i6 on m (by omega) m2).elim
      · exact r
    have c := (at_fine (dir6_lt (B.Γ.D B.o)) (mem_fine (X := B.Γ.p B.o + if i / 3 = 0 then 0 else u (B.Γ.D B.o)) (d := dir6 (B.Γ.D B.o)) (Nat.mod_lt i (by norm_num : 0 < 3))) sd).2
    have e1 : B.Γ.p B.o + (if i / 3 = 0 then 0 else u (B.Γ.D B.o)) = B.Γ.p (B.o + i / 3) := by
      rcases (show i / 3 = 0 ∨ i / 3 = 1 by omega) with q | q
      · rw [if_pos q, q, add_zero, Nat.add_zero]
      · rw [if_neg (by omega), q, B.Γ.step B.o (by omega)]
    rw [← u_dir6, e1] at c
    exact col hw (at_co c) r1
  | pass T T' s w h1 h2 h3 nr ih =>
    have hw : InWin (B.bare i).M (B.stepAt i).1 (B.stepAt i).2 T' := .pass T T' s w h1 h2 h3 nr
    intro m my c
    rcases co_pass h1 h3 with q | ⟨X, d, d3, fs, -, -⟩
    · rw [← q] at c ⊢; exact ih m my c
    have d6 : d < 6 := by omega
    obtain ⟨x1, x2⟩ := at_fine d6 fs h1
    obtain ⟨y1, y2⟩ := at_fine d6 fs h3
    replace x1 := at_co x1; replace x2 := at_co x2; replace y1 := at_co y1; replace y2 := at_co y2
    have turn : ∀ (v : ℤ × ℤ) (e : ℤ), s ∈ fine v (dir6 e) → v ∈ corners (co T) → v + u e ∈ corners (co T) → v ∈ corners (co T') → v + u e ∈ corners (co T') → ∀ l, l ≤ y → t.Γ.p l = v → t.AtR l (co T') := by
      intro v e hs b1 b2 b3 b4 l ly hl
      subst hl
      obtain ⟨a1, a2, -, -⟩ := mid hw l ly b3
      rcases h.turnR i6 ly a1 a2 (ih l ly b1) b3 b2 b4 hs h2 with q | ⟨-, q⟩
      · exact q
      · rw [q] at b4
        exact (h.full.alive (y + 1) (by omega) (by omega) (Lf.Reach.of (Board.win_reach' F i6 on N hw (co_at b4)).2)).elim
    have ud : U d = u (d : ℤ) := by rw [u_dir6, show dir6 (d : ℤ) = d by unfold dir6; omega]
    have t1 := turn X d (by rw [show dir6 (d : ℤ) = d by unfold dir6; omega]; exact fs) x1 (by rw [← ud]; exact x2) y1 (by rw [← ud]; exact y2)
    have bk : X + U d + u ((d : ℤ) + 3) = X := by rw [ud]; exact u_opp (by omega)
    have t2 := turn (X + U d) (d + 3) (by rw [show dir6 ((d : ℤ) + 3) = (d + 3) % 6 by unfold dir6; omega]; exact edge_sym d6 fs) x2 (by rw [bk]; exact x1) y2 (by rw [bk]; exact y1)
    by_cases g1 : t.Γ.p m = X
    · exact t1 m my g1
    by_cases g2 : t.Γ.p m = X + U d
    · exact t2 m my g2
    rcases h.common_or_right (Board.win_reach' F i6 on N hw (co_at y1)).2 with ⟨l, ly, hl⟩ | r
    · obtain ⟨a1, a2, -, -⟩ := mid hw m my c
      obtain ⟨b1, b2, -, -⟩ := mid hw l ly (by rw [hl]; exact y1)
      exact Board.atR_other b1 b2 a1 a2 (fun z => g1 (by rw [← z]; exact hl)) (t1 l ly hl) c
    · exact col hw y1 r m my c

end KagomeFront
#print axioms KagomeFront.Board.atR_right
#print axioms KagomeFront.Board.atR_other
#print axioms KagomeFront.Bk.NewPath.win_colour
