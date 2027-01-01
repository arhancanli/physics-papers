/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.UnitBoard
import KagomeFront.LawS

/-! # `At.unit` for line A

The law `lawS n` stands in LawS.lean.  `tag_recent`, `low_of`: the last 34 edges of the chain were cut in this phase or in the one before, because the front lies in the sector of its phase and every node in the sector of its own.
`next_state`: a result of `Board.fall` as a state.  **`unit_state`**: (8.1) with Lemmas 7.2 to 7.4, and the raise over one or two units, for one step of the walk.  Hypothesis: `BeginningsK`. -/

namespace KagomeFront

open Pic Cost Finset

/-! ## A plan that is only a last ray costs hardly more than `η` for every edge -/

theorem H2_le : ∀ T < 2, ∀ n < 4, 2 * H wA 2 T n 4 ≤ 2 * 1232354 + min (3 - n) 2 * 300000 := by decide

theorem ltail_le {T : ℕ} (hT : T < 2) : ∀ (r n : ℕ), 2 * ltail wA T r n ≤ 1232354 * r + (3 - min n 3) * 300000
  | 0, n => by simp [ltail]
  | 1, n => by
    have a := H2_le T hT (min n 3) (by omega)
    rw [H_cap 2 T (n' := n) (k' := 4) (by omega) rfl] at a
    simp only [ltail]; omega
  | r + 2, n => by
    have a := H2_le T hT (min n 3) (by omega)
    rw [H_cap 2 T (n' := n) (k' := 4) (by omega) rfl] at a
    have b := ltail_le hT r (n + 2)
    simp only [ltail]
    omega

theorem last_le {T : ℕ} (hT : T < 2) {L : ℕ} (hL : 1 ≤ L) (N : ℕ) : oldCost ⟨true, [L], 0⟩ T N ≤ 616177 * L + 616177 := by
  rw [Board.old_one]
  split_ifs with h
  · obtain ⟨q, rfl⟩ : ∃ q, L = q + 1 := ⟨L - 1, by omega⟩
    have a := ltail_le hT q 1
    have b : H wA 0 T 0 4 ≤ 500000 := by
      have : ∀ T < 2, H wA 0 T 0 4 ≤ 500000 := by decide
      exact this T hT
    change H wA 0 T 0 4 + ltail wA T (q + 1 - 1) 1 ≤ _
    rw [Nat.add_sub_cancel]; omega
  · have a := ltail_le hT L N; omega

/-- the cost of a plan whose first edge may have another direction -/
theorem Board.Sound.cost_last {B : Board} {l : List ℕ} {T N : ℕ} (S : B.Sound l T N) (h : ∀ k, B.o + 1 ≤ k → k < B.n → B.Γ.D k = B.g) :
    oldCost ⟨true, l, 0⟩ T N ≤ 616177 * (B.n - B.o) + 14 * 616177 := by
  have hT : T < 2 := by have := S.kind.small.1; omega
  have ln := S.rays.1
  rw [dirs_sum] at ln
  have on := B.o_lt
  rcases l with _ | ⟨L, _ | ⟨L', r⟩⟩
  · simp at ln; omega
  · rw [List.sum_cons, List.sum_nil] at ln
    have := last_le hT (S.pos L (by simp)) N
    rw [← ln]; omega
  · have L1 := S.pos L (by simp)
    have L2 := S.pos' L' (by simp)
    rw [List.sum_cons, List.sum_cons] at ln
    -- the direction of the last ray is met at the end of the first ray
    have f := dirs_last (L :: L' :: r) 0 (by simp) S.pos
    rw [S.rays.1] at f
    have e := S.rays.2 (B.n - B.o - 1) (by omega)
    rw [show B.o + (B.n - B.o - 1) = B.n - 1 by omega, B.last (B.n - 1) (by omega), f] at e
    simp only [List.length_cons] at e
    have L1' : L = 1 := by
      by_contra c
      have a := S.rays.2 (L - 1) (by omega)
      rw [h _ (by omega) (by omega)] at a
      have b := dirs_high [L] 0 (L - 1) (by simp; omega)
      have b' : (dirs 0 (L :: L' :: r)).getD (L - 1) 0 = (dirs 0 [L]).getD (L - 1) 0 := by
        rw [show L :: L' :: r = [L] ++ (L' :: r) from rfl, dirs_append, getD_left _ _ (by rw [dirs_sum]; simp; omega)]
      rw [b'] at a
      push_cast at e
      simp only [List.length_singleton] at b
      push_cast at b
      omega
    subst L1'
    have r0 : r = [] := by
      rcases r with _ | ⟨M, r⟩
      · rfl
      · exfalso
        have a := S.rays.2 1 (by omega)
        rw [h _ (by omega) (by omega)] at a
        have b := dirs_high [1, L'] 0 1 (by simp; omega)
        have b' : (dirs 0 (1 :: L' :: M :: r)).getD 1 0 = (dirs 0 [1, L']).getD 1 0 := by
          rw [show 1 :: L' :: M :: r = [1, L'] ++ (M :: r) from rfl, dirs_append, getD_left _ _ (by rw [dirs_sum]; simp; omega)]
        rw [b'] at a
        simp only [List.length_cons, List.length_nil] at b e
        push_cast at b e
        omega
    subst r0
    have a := last_le (T := 1) (by omega) (show 1 ≤ L' by omega) 0
    have b := Board.old_next L' []
    rw [Board.old_more, ← b]
    have q : (if N = 0 then ray wA T 1 else tip wA T N 1) ≤ 2097742 := by
      split_ifs
      · have : ray wA T 1 = H wA 1 T 0 0 := by simp [ray, tail]
        rw [this]; exact H_small _ _ _ _
      · have : tip wA T N 1 = H wA 2 T N 0 := by simp [tip, tail]
        rw [this]; exact H_small _ _ _ _
    simp only [List.sum_nil] at ln
    have e1 : B.n - B.o = 1 + L' := by omega
    rw [e1]; omega

/-! ## The last 34 edges -/

variable {c : Params} {K Kf : ℝ} {Λ : Law} {ι : Type*} [Fintype ι]

/-- near the front there are no nodes of the phases before `ph - 1` -/
theorem tag_recent (Rm : Room c K Kf) (hn : 73 * 1048576 ≤ c.n) {C : Coins (State c K Kf Λ) ι} {s : State c K Kf Λ} (R : Round s) (S : (ruleOf C).Sector c s) (h5 : s.ph ≤ 5) {i : ℕ} (h1 : s.B.a ≤ i) (h2 : i ≤ s.B.o)
    (h3 : s.B.o ≤ i + 36) : s.ph ≤ s.tag i + 1 := by
  by_contra hh
  have two : 4 ≤ s.ph → 2 ≤ s.tag i := fun h4 => (tag_two Rm R le_rfl s.B.a_le (State.above_zero Rm s h4 (by omega))).trans (s.tag_mono _ _ le_rfl h1 h2)
  have q := (S (by change s.ph ≤ 5; exact h5)).2
  rw [Rule.dir_of (w := ruleOf C) (g := s.ph) rfl h5] at q
  change c.n / 524288 ≤ av (s.ph : ℤ) (s.B.Γ.p s.B.o) at q
  obtain ⟨r1, r2⟩ := R i h1 h2 (by omega)
  have nr := abs_le.1 (s.B.Γ.near (s.ph : ℤ) (m := 36) h2 h3 s.B.o_lt.le)
  have op : ∀ v : ℤ × ℤ, av ((s.ph : ℤ) - 3) v = -av (s.ph : ℤ) v := fun v => by
    have := advance_opp3 ((s.ph : ℤ) - 3) v
    rw [show (s.ph : ℤ) - 3 + 3 = s.ph by ring] at this
    unfold av; rw [this]; push_cast; ring
  have key : c.n / 1048576 ≤ av ((s.ph : ℤ) - 3) (s.B.Γ.p i) := by
    rcases (show s.tag i + 2 = s.ph ∨ s.tag i + 3 = s.ph by omega) with e | e
    · rwa [show ((s.tag i : ℕ) : ℤ) - 1 = (s.ph : ℤ) - 3 by omega] at r1
    · rwa [show ((s.tag i : ℕ) : ℤ) = (s.ph : ℤ) - 3 by omega] at r2
  rw [op] at key
  have := nr.2
  push_cast at this
  linarith

/-- the hypothesis `low` of `Board.fall` -/
theorem low_of (Rm : Room c K Kf) (hn : 73 * 1048576 ≤ c.n) {C : Coins (State c K Kf Λ) ι} {s : State c K Kf Λ} (R : 1 ≤ s.ph → Round s ∧ (ruleOf C).Sector c s) (E : s.B.Tagged s.tag) (h5 : s.ph ≤ 5)
    (far : s.B.a + 34 ≤ s.B.o) : ∀ j, j < 34 → s.B.g - 1 ≤ s.B.Γ.D (s.B.o - 1 - j) := by
  intro j hj
  have g := s.dir_eq
  rw [if_pos h5] at g
  have t : s.ph ≤ s.tag (s.B.o - 1 - j + 1) + 1 := by
    rcases Nat.eq_zero_or_pos s.ph with h | h
    · omega
    · exact tag_recent Rm hn (R h).1 (R h).2 h5 (by omega) (by omega) (by omega)
  rcases E (s.B.o - 1 - j) (by omega) (by omega) with e | e <;> omega

/-! ## The next state -/

open Classical in
/-- a result of the unit as a state of the walk -/
theorem next_state (hη : c.η = 616177) (hK : 14 * 616177 ≤ K) (hK₂ : 0 ≤ c.K₂) (s : State c K Kf (lawS c.n)) (h5 : s.ph ≤ 5) (st : ¬ s.start) (front : ∀ j, |av j (s.B.Γ.p s.B.o)| ≤ c.n / 2) (R : s.B.Result) :
    ∃ t : State c K Kf (lawS c.n), UnitMove s t ∧ t.V = (R.cost : ℝ) ∧ t.B = R.t ∧ (s.late → R.t.Ready → t.turn) := by
  obtain ⟨E, Ba, Sm, -, -⟩ := s.legal.2 st (by omega)
  obtain ⟨t, l, T, N, way, hg, S⟩ := R
  obtain ⟨y, M⟩ : ∃ y, (Ahead s.B t ∧ y = s.B.o) ∨ RenewAt s.B t y := by
    rcases way with A | ⟨y, A⟩
    · exact ⟨_, Or.inl ⟨A, rfl⟩⟩
    · exact ⟨y, Or.inr A⟩
  have ta : t.a = s.B.a := by
    rcases M with ⟨A, -⟩ | A
    · exact A.a
    · exact A.a
  have pa := move_base way
  let tag' : ℕ → ℕ := fun i => if i ≤ y ∧ i ≤ s.B.o then s.tag i else s.ph
  have g1 : ∀ i, i ≤ y → i ≤ s.B.o → tag' i = s.tag i := fun i a b => if_pos ⟨a, b⟩
  have g2 : ∀ i, y < i ∨ s.B.o < i → tag' i = s.ph := fun i a => if_neg (by omega)
  have gs : s.B.g = (s.ph : ℤ) := by rw [s.dir_eq, if_pos h5]
  have E' := E.unit (Or.inl gs) hg M g1 g2
  have ln := S.rays.1
  rw [dirs_sum] at ln
  have on := t.o_lt
  have cn : ((t.n - t.o : ℕ) : ℝ) = (t.n : ℝ) - t.o := by rw [Nat.cast_sub on.le]
  let late' : Prop := s.late ∨ 2 * av (t.g - 1) (t.Γ.p t.o) ≤ av t.g (t.Γ.p t.o)
  refine ⟨{ ph := s.ph, clock := s.clock + 1, start := False, late := late', turn := late' ∧ s.ph ≤ 5 ∧ t.Ready, V := ((oldCost ⟨true, l, 0⟩ T N : ℕ) : ℝ), B := t, tag := tag',
            dir_eq := by rw [hg]; exact s.dir_eq, below := fun h => by rw [pa]; exact s.below h, above := fun h h' => by rw [pa]; exact s.above h h',
            cost_ge := fun _ _ => ?_, cost_last := fun _ _ h => ?_, late_of := fun _ _ h => Or.inr h, turn_late := fun h => h.1, tag_le := fun i i1 i2 => ?_, tag_mono := fun i j i1 i2 i3 => ?_,
            mark := (), legal := ⟨fun h j => by rw [pa]; exact s.legal.1 (Or.inr (h.resolve_left id)) j, fun _ _ => ⟨E', Ba.unit way, Sm.unit way front, Iff.rfl, l, T, N, S, rfl⟩⟩, fresh := fun _ _ h => absurd h (Nat.succ_ne_zero _) }, ?_, rfl, rfl, fun h h' => ⟨Or.inl h, h5, h'⟩⟩
  · have a := old_ge ⟨true, l, 0⟩ (T := T) (N := N) S.kind.small.1 S.pos'
    have a : (616177 : ℝ) * (l.sum : ℕ) ≤ (oldCost ⟨true, l, 0⟩ T N : ℕ) + 14 * 616177 := by exact_mod_cast a
    rw [hη, ← cn, ← ln]; linarith
  · have a := S.cost_last h
    have a : ((oldCost ⟨true, l, 0⟩ T N : ℕ) : ℝ) ≤ 616177 * ((t.n - t.o : ℕ) : ℝ) + 14 * 616177 := by exact_mod_cast a
    rw [hη, ← cn]; linarith
  · change tag' i ≤ s.ph
    simp only [tag']
    split_ifs with q
    · exact s.tag_le i (by omega) q.2
    · exact le_rfl
  · change tag' i ≤ tag' j
    simp only [tag']
    split_ifs with q q' q'
    · exact s.tag_mono i j (by omega) i2 q'.2
    · exact s.tag_le i (by omega) q.2
    · omega
    · exact le_rfl
  · refine ⟨by omega, rfl, fun h => h, rfl, way, unit_tag M g1 g2, fun h => ?_, fun h => Or.inl h⟩
    rcases h with h | h
    · exact Or.inl h
    · right
      have h : 2 * av (t.g - 1) (t.Γ.p t.o) ≤ av t.g (t.Γ.p t.o) := h
      rw [hg] at h
      change 2 * av (s.B.g - 1) (t.Γ.p t.o) ≤ av s.B.g (t.Γ.p t.o) + c.K₂
      linarith

/-- after a completed unit the final direction can be raised, or the front is on the last ray behind its first edge -/
theorem Board.go_ready {B : Board} {m : ℕ} (h : B.o + m < B.n) (m1 : 1 ≤ m) (m2 : m ≤ 2) : (B.go m h).Ready ∨ (m = 1 ∧ (B.go m h).Half) := by
  rcases (show m = 2 ∨ m = 1 by omega) with rfl | rfl
  · exact Or.inl (Board.ready_of_two (Board.go_ahead m1 m2 h) rfl rfl)
  · by_cases e : B.Γ.D (B.o + 1) = B.g
    · rcases B.right B.o le_rfl h with r | r
      · exact Or.inr ⟨rfl, e, by change B.Γ.D (B.o + 1 - 1) = B.g; rw [Nat.add_sub_cancel]; omega⟩
      · exact Or.inl (Or.inr (Or.inl (by change B.Γ.D (B.o + 1 - 1) = B.g + 1; rw [Nat.add_sub_cancel]; omega)))
    · exact Or.inl (Or.inl e)

/-- (8.1) and the raise, for one step; the premise `Sector` is new against `At.unit` -/
def UnitS (c : Params) (K Kf : ℝ) : Prop := ∀ (C : Coins (State c K Kf (lawS c.n)) (Fin 7)) (s : State c K Kf (lawS c.n)), s.ph ≤ 5 → ¬ s.start → ¬ s.turn → (ruleOf C).safe c s → (1 ≤ s.ph → Round s ∧ (ruleOf C).Sector c s) →
  ∃ D : Coins (State c K Kf (lawS c.n)) (Fin 7), (ruleOf D).Fall c s ∧ (∀ i, UnitMove s (D.next s i)) ∧ (s.late → (ruleOf D).Two c.p₀ State.turn (fun t => t.B.Half) s)

/-- **`At.unit` for line A.** -/
theorem unit_state (hb : BeginningsK) : ∃ J₀ J₁ : ℕ, ∀ (c : Params) (K Kf : ℝ), Room c K Kf → c.η = 616177 → 14 * 616177 ≤ K → 0 ≤ c.K₂ → (J₀ : ℝ) ≤ c.J + c.K₁ + c.K₃ → (J₁ : ℝ) ≤ c.J → c.p₀ ≤ 1 / 10 ^ 24 → c.q ≤ 800 →
    73 * 1048576 ≤ c.n → UnitS c K Kf := by
  classical
  obtain ⟨J₀, J₁, U⟩ := Board.fall hb
  refine ⟨J₀ + 64 * 616177, J₁, fun c K Kf Rm hη hK hK₂ hJ₀ hJ₁ hp hq hn C s h5 st tu sf RS => ?_⟩
  obtain ⟨E, -, -, -, l, T, N, S, hV⟩ := s.legal.2 st (by omega)
  have rm : 9 ≤ s.B.rr := by
    have h : (9 : ℝ) ≤ ((s.B.rr : ℤ) : ℝ) := sf.2.2 h5
    exact_mod_cast h
  have dg : (ruleOf C).dir s = s.B.g := s.dir_eq.symm
  have cheap : ((oldCost ⟨true, l, 0⟩ T N + (J₀ + 64 * 616177) : ℕ) : ℤ) ≤ 616177 * (advance s.B.g (s.B.Γ.p s.B.n) - advance s.B.g (s.B.Γ.p s.B.a)) := by
    have h := sf.1
    unfold Rule.X Rule.depth at h
    rw [dg, hη] at h
    have h : s.V - 616177 * ((s.B.rr : ℤ) : ℝ) + c.J + c.K₁ + c.K₃ < 616177 * (((advance s.B.g (s.B.Γ.p s.B.n) : ℤ) : ℝ) - ((s.B.rr : ℤ) : ℝ) - ((advance s.B.g (s.B.Γ.p s.B.a) : ℤ) : ℝ)) := h
    rw [hV] at h
    push_cast at hJ₀
    have : (((oldCost ⟨true, l, 0⟩ T N + (J₀ + 64 * 616177) : ℕ) : ℤ) : ℝ) ≤ ((616177 * (advance s.B.g (s.B.Γ.p s.B.n) - advance s.B.g (s.B.Γ.p s.B.a)) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have far : s.B.a + 34 ≤ s.B.o := Board.chain34 S.rays S.pos' S.kind (J := J₀ + 64 * 616177) (by omega) cheap
  obtain ⟨p, R, p0, p1, p2, r1, r2, p6, m, h, m1, m2, R6, two⟩ := U s.B l T N S rm (low_of Rm hn RS E h5 far) (by push_cast at cheap ⊢; omega)
  choose nx n1 n2 n3 n4 using fun i => next_state hη hK hK₂ s h5 st sf.2.1 (R i)
  let D : Coins (State c K Kf (lawS c.n)) (Fin 7) := ⟨fun _ => p, fun _ => nx, fun _ => p0, fun _ => p1⟩
  have one : ∀ P : State c K Kf (lawS c.n) → Prop, P (nx 6) → c.p₀ ≤ (ruleOf D).chance P s := fun P hP => by
    unfold Coins.chance
    have q := Finset.single_le_sum (f := fun i => if P (nx i) then p i else 0) (fun i _ => by split_ifs; exacts [p0 i, le_rfl]) (Finset.mem_univ (6 : Fin 7))
    simp only [if_pos hP] at q
    exact (hp.trans p6).trans q
  have rdy := Board.go_ready h m1 m2
  refine ⟨D, ⟨fun i => ?_, fun i => ?_, ?_⟩, n1, fun lt => ⟨fun hh => ?_, fun _ => ?_⟩⟩
  · rcases p2 i with e | e
    · exact Or.inl e
    · exact Or.inr (hp.trans e)
  · change (nx i).V - s.V ≤ c.J
    rw [n2, hV]
    have : ((R i).cost : ℝ) ≤ (oldCost ⟨true, l, 0⟩ T N : ℕ) + J₁ := by exact_mod_cast r1 i
    linarith
  · change ∑ i, p i * ((nx i).V - s.V) ≤ -c.q
    simp only [n2, hV]
    linarith
  · -- the front is on the last ray: two edges are cut
    have hh : s.B.Γ.D s.B.o = s.B.g ∧ s.B.Γ.D (s.B.o - 1) = s.B.g := hh
    refine one _ (n4 6 lt ?_)
    rw [R6]
    have m2' : m = 2 := two (fun N0 => ?_) ?_
    · rcases rdy with r | ⟨r, -⟩
      · exact r
      · omega
    · rcases S.kind with ⟨r, -, C'⟩ | ⟨-, -, h3⟩
      · have r0 : r = 0 := by have := C'.N; omega
        subst r0
        exact C'.corner (by change s.B.Γ.D (s.B.o - 1 - 0) - s.B.Γ.D s.B.o = 0; rw [Nat.sub_zero, hh.1, hh.2]; ring)
      · have := S.fine.a_lt; omega
    · have f := dirs_last l 0 (by rintro rfl; have a := S.rays.1; rw [dirs_sum, List.sum_nil] at a; have := s.B.o_lt; omega) S.pos
      rw [S.rays.1] at f
      have on := s.B.o_lt
      have e := S.rays.2 (s.B.n - s.B.o - 1) (by omega)
      rw [show s.B.o + (s.B.n - s.B.o - 1) = s.B.n - 1 by omega, s.B.last (s.B.n - 1) (by omega), f, hh.1] at e
      rw [← List.length_eq_zero_iff, List.length_tail]; omega
  · refine one _ ?_
    rcases rdy with r | ⟨-, r⟩
    · exact Or.inl (n4 6 lt (by rw [R6]; exact r))
    · right; change (nx 6).B.Half; rw [n3, R6]; exact r

end KagomeFront
