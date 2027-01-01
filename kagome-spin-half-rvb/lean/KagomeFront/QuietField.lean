/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.FieldsDone
import KagomeFront.FarFront

/-! # The field `quiet`: a unit cuts and loses nothing in the part that is not yet reached

PAPER (l. 564, 566; WALK_SPEC I9).  A window lies within 8 fine steps of the node `X` where its coarse edge begins (`win_at`), a step within 3.  So a lost window of a unit and the window of an edge at `X` have a common triangle or a common side only if `X` is
at most 5 coarse steps from the beginning `beg i` of the edge of the unit (17 < 18).  `far_field`: no node of the clean part is so near.  Phases 1 to 4: the front is at least 30 from both lines of the sector (`front_reg`).
Phase 0: `beg i` is a node of the plan, six columns to the right of `K'`; the distance from `K'` along a row falls by at most 1 with every step of the lattice, and a clean node is on `K'` or left of it.  Above row 0 the column of `beg i`
is at least 7, and a clean node `(X, -b)` has `X ≤ b`.  Phase 5: the clean part is empty. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

/-- a window lies within 8 fine steps of the node where its edge begins -/
theorem win_at {M : Set Win.Step} {X : ℤ × ℤ} {d t : ℕ} (d6 : d < 6) (t3 : t < 3) {T : Tri} (h : InWin M (org X d t) d T) : hexa 8 (T.1.1 - 3 * X.1, T.1.2 - 3 * X.2) := by
  have n : Near (org X d t) d T := by cases h <;> assumption
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := patch_small d d6 _ n
  obtain ⟨u1, u2, u3, u4⟩ := U_small d d6
  have u5 : -1 ≤ (U d).1 + (U d).2 ∧ (U d).1 + (U d).2 ≤ 1 := by interval_cases d <;> decide
  have o1 : (org X d t).1 = 3 * X.1 + (t : ℤ) * (U d).1 := rfl
  have o2 : (org X d t).2 = 3 * X.2 + (t : ℤ) * (U d).2 := rfl
  simp only at q1 q2 q3 q4 q5 q6
  rw [o1] at q1 q2 q4 q5
  rw [o2] at q2 q3 q5 q6
  generalize U d = e at *
  unfold hexa
  interval_cases t <;> push_cast at * <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- two triangles with a common side -/
theorem sides_near {T T' : Tri} {s : Win.Step} (h : s ∈ sides T) (h' : s ∈ sides T') : hexa 1 (T.1.1 - T'.1.1, T.1.2 - T'.1.2) := by
  obtain ⟨⟨a, b⟩, t⟩ := T; obtain ⟨⟨a', b'⟩, t'⟩ := T'
  cases t <;> cases t' <;> simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at h h' <;> rcases h with rfl | rfl | rfl <;> simp only [Prod.mk.injEq] at h' <;> unfold hexa <;> simp only <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **a unit far from the clean part leaves it clean** -/
theorem quiet_of_far {N : Set (ℤ × ℤ)} {K₀ : Set Win.Step} {B : Board} {u : Cell} (far : ∀ i, ∀ X ∈ N, ¬ hexa 5 (X.1 - (B.beg i).1, X.2 - (B.beg i).2)) (q : Quiet N K₀ u) (len : ℕ) : KeepsQuiet N K₀ B len u := by
  have d6 := dir6_lt (B.Γ.D B.o)
  have M : ∀ i, ∀ X d, d < 6 → X ∈ N → (∀ s ∈ fine X d, s ∉ u.M) → ∀ s ∈ fine X d, s ∉ (u.cuts (B.steps i)).M := by
    intro i X d hd a h s hs hm
    rcases (Cell.mem_cuts _ _).1 hm with h' | ⟨v, hv, e⟩
    · exact h s hs h'
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv
      have a1 := (fine_at hd hs).2
      have a2 := (fine_at d6 (fine_iff.2 ⟨j % 3, Nat.mod_lt _ (by norm_num), e⟩ : s ∈ fine (B.beg j) (dir6 (B.Γ.D B.o)))).2
      refine far j X a ?_
      unfold hexa at a1 a2 ⊢
      simp only at a1 a2 ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have O : ∀ i j, ∀ X d, d < 6 → X ∈ N → u.Open X d → ((u.cuts (B.steps i)).lose (B.stepAt j)).Open X d := by
    intro i j X d hd a op
    refine op.lose (Cell.cuts_U _ _) (fun s hs => (Cell.mem_cuts _ _).2 (Or.inl hs)) fun t ht => ?_
    have key : ∀ T ∈ ((u.cuts (B.steps i)).add (own X d t)).win (org X d t, d), ∀ T' ∈ (u.cuts (B.steps i)).win (B.stepAt j), ¬ hexa 1 (T.1.1 - T'.1.1, T.1.2 - T'.1.2) := by
      intro T hT T' hT' h1
      have a1 := win_at hd ht (show InWin _ (org X d t) d T from hT)
      have a2 := win_at d6 (Nat.mod_lt j (by norm_num : 0 < 3)) (show InWin _ (org (B.beg j) (dir6 (B.Γ.D B.o)) (j % 3)) (dir6 (B.Γ.D B.o)) T' from hT')
      refine far j X a ?_
      unfold hexa at a1 a2 h1 ⊢
      simp only at a1 a2 h1 ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    exact ⟨fun T hT hT' => key T hT T hT' (by unfold hexa; simp), fun T hT T' hT' s s1 s2 => absurd (sides_near s1 s2) (key T hT T' hT')⟩
  refine ⟨fun i _ X d hd a b nk => ?_, fun X d hd a b nk => ?_⟩
  · obtain ⟨q1, q2⟩ := q X d hd a b nk
    exact ⟨fun s hs hm => M i X d hd a q1 s hs hm.1, O i i X d hd a q2⟩
  · obtain ⟨q1, q2⟩ := q X d hd a b nk
    exact ⟨M len X d hd a q1, q2.cuts _⟩

/-- the two edges of a unit begin at the front and at the next node of the plan -/
theorem beg_node (B : Board) (i : ℕ) : ∃ m, B.o ≤ m ∧ m ≤ B.n ∧ B.beg i = B.Γ.p m ∧ |(B.Γ.p m).1 - (B.Γ.p B.o).1| ≤ 1 ∧ |(B.Γ.p m).2 - (B.Γ.p B.o).2| ≤ 1 := by
  have ol := B.o_lt
  by_cases h : i / 3 = 0
  · exact ⟨B.o, le_rfl, ol.le, by unfold Board.beg; rw [if_pos h, add_zero], by simp, by simp⟩
  · have e : B.Γ.p (B.o + 1) = B.Γ.p B.o + u (B.Γ.D B.o) := B.Γ.step _ ol
    refine ⟨B.o + 1, by omega, by omega, by unfold Board.beg; rw [if_neg h, e], ?_⟩
    obtain ⟨u1, u2, u3, u4⟩ := U_small _ (dir6_lt (B.Γ.D B.o))
    rw [e, u_dir6]
    refine ⟨abs_le.2 ?_, abs_le.2 ?_⟩
    · change -1 ≤ (B.Γ.p B.o).1 + (U (dir6 (B.Γ.D B.o))).1 - _ ∧ (B.Γ.p B.o).1 + (U (dir6 (B.Γ.D B.o))).1 - _ ≤ 1; constructor <;> omega
    · change -1 ≤ (B.Γ.p B.o).2 + (U (dir6 (B.Γ.D B.o))).2 - _ ∧ (B.Γ.p B.o).2 + (U (dir6 (B.Γ.D B.o))).2 - _ ≤ 1; constructor <;> omega

/-- **no node of the clean part is near the edges of a unit** -/
theorem far_field {ℓ : Gen.Line} {c : Params} {lam : ℕ} {x : ℕ → ℤ} {w : ℤ} {I : Inv} (k : KLine x w) (s : WalkF ℓ c lam x w I) (p5 : s.ph ≤ 5) (ty : s.Typical) (n30 : 30 ≤ c.n / 524288)
    (c0 : s.ph = 0 → ∀ i, s.B.o ≤ i → i ≤ s.B.n → 7 ≤ (s.B.Γ.p i).1 ∧ ∀ j : ℕ, (s.B.Γ.p i).2 = -(j : ℤ) → x j + 6 ≤ (s.B.Γ.p i).1) {R : ℤ} :
    ∀ i, ∀ X ∈ quietN R x s.ph, ¬ hexa 5 (X.1 - (s.B.beg i).1, X.2 - (s.B.beg i).2) := by
  intro i X hX hh
  obtain ⟨m, m1, m2, e, n1, n2⟩ := beg_node s.B i
  rw [e] at hh
  unfold hexa at hh
  simp only at hh
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hh
  rcases Nat.eq_zero_or_pos s.ph with p0 | p1
  · obtain ⟨c1, c2⟩ := c0 p0 m m1 m2
    obtain ⟨-, ⟨X0, X1⟩, -⟩ := hX
    obtain ⟨b, hb⟩ : ∃ b : ℕ, X.2 = -(b : ℤ) := ⟨(-X.2).toNat, by omega⟩
    have xb : X.1 ≤ x b := by
      rcases X1 with l | ⟨b', e'⟩
      · exact (l b hb).le
      · have e2 : X.2 = -(b' : ℤ) := congrArg Prod.snd e'
        obtain rfl : b' = b := by omega
        exact (congrArg Prod.fst e').le
    rcases lt_or_ge 0 (s.B.Γ.p m).2 with r | r
    · have := k.le_row b; omega
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, (s.B.Γ.p m).2 = -(j : ℤ) := ⟨(-(s.B.Γ.p m).2).toNat, by omega⟩
      have c3 := c2 j hj
      rcases le_total j b with l | l
      · have q := (k.lip j (b - j)).2
        rw [Nat.add_sub_cancel' l] at q; push_cast [Nat.cast_sub l] at q; omega
      · have q := (k.lip b (j - b)).1
        rw [Nat.add_sub_cancel' l] at q; omega
  · by_cases p4 : s.ph ≤ 4
    · have Sec := (ty.2.2 p1).2 p5
      have dd : (ruleOf (Coins.still (WalkF ℓ c lam x w I))).dir s = (s.ph : ℤ) := by
        unfold Rule.dir
        change (if s.ph ≤ 5 then (s.ph : ℤ) else 5) = _
        rw [if_pos p5]
      rw [dd] at Sec
      have A1 : (30 : ℝ) ≤ av ((s.ph : ℤ) - 1) (s.B.Γ.p s.B.o) := n30.trans Sec.1
      have A2 : (30 : ℝ) ≤ av (s.ph : ℤ) (s.B.Γ.p s.B.o) := n30.trans Sec.2
      unfold av at A1 A2
      rw [abs_le] at n1 n2
      exact (front_reg k (R := R) (T := 0) (v' := X) p1 p4 (by exact_mod_cast A1) (by exact_mod_cast A2) (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩)).2 hX
    · rcases hX.2.2 with h | h <;> omega

section
variable {ℓ : Gen.Line} {J : ℝ} {J₀ : ℕ} {δ c₂ ps pc n : ℝ} {lam : ℕ} {x : ℕ → ℤ} {w : ℤ}

/-- phase 0: front and plan are more than 6 columns to the right of `A`, in every row (the computation of `clear0_I`) -/
theorem col0_I (e1 : (1 : ℝ) ≤ ℓ.eta) (hJ : 2 * (ℓ.eta : ℝ) ≤ J) (k : KLine x w) (s : WalkF ℓ (cstL ℓ J J₀ δ c₂ lam ps pc n) lam x w (InvW x n)) (p0 : s.ph = 0) (ns : ¬ s.start) (ty : s.Typical) :
    ∀ i, s.B.o ≤ i → i ≤ s.B.n → 7 ≤ (s.B.Γ.p i).1 := by
  intro i i1 i2
  obtain ⟨b0, dp⟩ := zero_dirs s ns p0
  have inv : InvW x n s.ph s.mark.past s.B s.mark.lost := s.legal.2.2.1 ns (by omega)
  have Fi := (s.legal.1.2.2.1 ns (by omega)).1
  obtain ⟨a, a1, foot⟩ := Fi.foot
  have pa : s.B.Γ.p s.B.a = kn x a := by rw [← Fi.last, inv.mem0 (by omega)]; exact foot
  have g0 : s.B.g = 0 := by rw [s.dir_eq, if_pos (by omega), p0]; rfl
  have al := s.B.a_le; have ol := s.B.o_lt; have ap := s.B.a_pos
  have r := s.B.Γ.row_ge (fun i hi => by have := s.B.base i hi; rwa [g0] at this) (b0 0 s.B.a_pos) dp i i2
  have fl := s.B.Γ.flat 0 s.B.a (by omega) fun i _ h => b0 i (by omega)
  rw [Nat.zero_add, pa] at fl
  have r0 : -(a : ℤ) = (s.B.Γ.p 0).2 := congrArg Prod.snd fl
  have dd : (ruleOf (Coins.still (WalkF ℓ (cstL ℓ J J₀ δ c₂ lam ps pc n) lam x w (InvW x n)))).dir s = 0 := by
    unfold Rule.dir
    change (if s.ph ≤ 5 then (s.ph : ℤ) else 5) = 0
    rw [if_pos (by omega), p0]; rfl
  have sf := ty.1.1
  unfold Rule.depth at sf
  rw [dd] at sf
  change s.V - (ℓ.eta : ℝ) * ((s.B.rr : ℤ) : ℝ) + J + (J + 16 * (ℓ.eta : ℝ)) + (J₀ : ℝ) < (ℓ.eta : ℝ) * (((advance 0 (s.B.Γ.p s.B.n) : ℤ) : ℝ) - ((s.B.rr : ℤ) : ℝ) - ((advance 0 (s.B.Γ.p s.B.a) : ℤ) : ℝ)) at sf
  rw [adv0_fst, adv0_fst, pa] at sf
  change _ < (ℓ.eta : ℝ) * (((s.B.Γ.p s.B.n).1 : ℝ) - ((s.B.rr : ℤ) : ℝ) - ((x a : ℤ) : ℝ)) at sf
  have co : (ℓ.eta : ℝ) * ((s.B.n : ℝ) - s.B.o) ≤ s.V + 14 * (ℓ.eta : ℝ) := s.cost_ge ns (by omega)
  have lp := (s.B.Γ.lip 0 i (s.B.n - i) (by omega)).2
  rw [Nat.add_sub_cancel' i2, adv0_fst, adv0_fst] at lp
  have lp' : (s.B.Γ.p s.B.n).1 ≤ (s.B.Γ.p i).1 + ((s.B.n : ℤ) - s.B.o) := by omega
  have lr : ((s.B.Γ.p s.B.n).1 : ℝ) ≤ ((s.B.Γ.p i).1 : ℝ) + ((s.B.n : ℝ) - s.B.o) := by exact_mod_cast lp'
  have m := mul_le_mul_of_nonneg_left lr (show (0 : ℝ) ≤ ℓ.eta by linarith)
  have j0 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have key : (ℓ.eta : ℝ) * 6 < (ℓ.eta : ℝ) * (((s.B.Γ.p i).1 : ℝ) - ((x a : ℤ) : ℝ)) := by
    rw [mul_add] at m; rw [mul_sub] at sf ⊢; rw [mul_sub] at sf; linarith
  have q := lt_of_mul_lt_mul_left key (show (0 : ℝ) ≤ ℓ.eta by linarith)
  have q' : (6 : ℤ) < (s.B.Γ.p i).1 - x a := by exact_mod_cast q
  have x0 := k.pos a
  omega

/-- the clean part is not near the edges of a unit -/
theorem far_I (e1 : (1 : ℝ) ≤ ℓ.eta) (hJ : 2 * (ℓ.eta : ℝ) ≤ J) (hn : 30 * 1048576 ≤ n) (k : KLine x w) (s : WalkF ℓ (cstL ℓ J J₀ δ c₂ lam ps pc n) lam x w (InvW x n)) (p5 : s.ph ≤ 5) (ns : ¬ s.start) (ty : s.Typical) (R : ℤ) :
    ∀ i, ∀ X ∈ quietN R x s.ph, ¬ hexa 5 (X.1 - (s.B.beg i).1, X.2 - (s.B.beg i).2) :=
  far_field k s p5 ty (by change (30 : ℝ) ≤ n / 524288; rw [le_div_iff₀ (by norm_num)]; linarith) fun p0 i i1 i2 => ⟨col0_I e1 hJ k s p0 ns ty i i1 i2, fun j ej => clear0_I e1 hJ k s p0 ns ty i i1 i2 j ej⟩

/-- **the field `quiet`**, for every length of the unit -/
theorem quiet_I (e1 : (1 : ℝ) ≤ ℓ.eta) (hJ : 2 * (ℓ.eta : ℝ) ≤ J) (hn : 30 * 1048576 ≤ n) (k : KLine x w) (s : WalkF ℓ (cstL ℓ J J₀ δ c₂ lam ps pc n) lam x w (InvW x n)) (p5 : s.ph ≤ 5) (ns : ¬ s.start) (ty : s.Typical)
    {R : ℤ} {K₀ : Set Win.Step} {u : Cell} (q : Quiet (quietN R x s.ph) K₀ u) (len : ℕ) : KeepsQuiet (quietN R x s.ph) K₀ s.B len u := quiet_of_far (far_I e1 hJ hn k s p5 ns ty R) q len

end

end KagomeFront

#print axioms KagomeFront.quiet_I
