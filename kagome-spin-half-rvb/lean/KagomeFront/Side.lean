/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Join

/-! # Lemma 7.2, third part: a virtual plan never goes to the right side of `Γ`

For a virtual plan `N` (`VirtualPlan`, with its own last ray): whenever a node of `N` lies on `Γ` and the next nodes differ, `N` leaves `Γ` to the left; and
`N` arrives at `F` together with `F` or straight at a right corner of `F`, that is, from the left. -/

namespace KagomeFront.VirtualPlan

variable {g : ℤ} {n₁ n₂ y o : ℕ} (f : VirtualPlan g n₁ n₂ y o)

/-- `N` has right corners only behind `p y` -/
def RightN : Prop := ∀ k, y ≤ k → k + 1 < n₂ → f.w.D (k + 1) = f.w.D k ∨ f.w.D (k + 1) = f.w.D k - 1

theorem D_ge_g (hN : f.RightN) {j : ℕ} (h1 : y ≤ j) (h2 : j < n₂) : g ≤ f.w.D j := by
  have := f.counted_direction (k := n₂ - 1) (by omega)
  have := f.w.right_antitone hN h1 (by omega : j ≤ n₂ - 1) (by omega)
  omega

/-- A step of `N` that ends or begins at `v.p i` cannot have a direction `d` below the next direction of `F`, by at most two units: the line `d` of `F` would lie strictly left of it. -/
theorem no_lower_direction (hN : f.RightN) {i j : ℕ} (hi : o ≤ i) (hin : i < n₁) (hj : y ≤ j) (hjn : j < n₂)
    (hon : advance (f.w.D j + 2) (f.w.p j) = advance (f.w.D j + 2) (f.v.p i)) (h1 : f.w.D j < f.v.D i) (h2 : f.v.D i ≤ f.w.D j + 2) : False := by
  have hg := f.D_ge_g hN hj hjn
  -- the first step of `F` behind `i` with the direction `d`
  have key : ∀ m, ∀ i, o ≤ i → i < n₁ → n₁ - i ≤ m → f.w.D j < f.v.D i → f.v.D i ≤ f.w.D j + 2 →
      ∃ k, i < k ∧ k < n₁ ∧ f.v.D k = f.w.D j ∧ advance (f.w.D j + 2) (f.v.p i) < advance (f.w.D j + 2) (f.v.p k) := by
    intro m
    induction m with
    | zero => intro i _ h h'; omega
    | succ m ih =>
      intro i a1 a2 a3 a4 a5
      have hlast : i + 1 < n₁ := by
        by_contra h
        have := f.lastF i (by omega)
        omega
      have s := f.v.adv_step (f.w.D j + 2) a2
      have up : adv (f.w.D j + 2) (ux (f.v.D i)) (uy (f.v.D i)) = 1 := by
        unfold adv
        rcases u_cases (f.v.D i) with k | k | k | k | k | k <;> split_ifs <;> omega
      rw [up] at s
      rcases f.rightF i a1 hlast with r | r
      · obtain ⟨k, b1, b2, b3, b4⟩ := ih (i + 1) (by omega) hlast (by omega) (by omega) (by omega)
        exact ⟨k, by omega, b2, b3, by omega⟩
      · rcases Nat.lt_or_ge 0 (f.v.D i - f.w.D j - 1).toNat with h | h
        · obtain ⟨k, b1, b2, b3, b4⟩ := ih (i + 1) (by omega) hlast (by omega) (by omega) (by omega)
          exact ⟨k, by omega, b2, b3, by omega⟩
        · exact ⟨i + 1, by omega, hlast, by omega, by omega⟩
  obtain ⟨k, b1, b2, b3, b4⟩ := key (n₁ - i) i hi hin le_rfl h1 h2
  have be := f.beta j k hj hjn (by omega) b2 b3.symm
  rw [b3] at be
  omega

/-- the state of `N` at a node `w.p j = v.p (I+1)`: it had arrived along the last step of `F`, or straight at a right corner of `F` -/
def Arrived (I j : ℕ) : Prop := f.w.p j = f.v.p (I + 1) ∧ I + 1 ≤ n₁ ∧
  ((j = y ∧ I + 1 = y) ∨ (y < j ∧ o ≤ I ∧ ∀ J, J + 1 = j → f.w.D J = f.v.D I ∨ (f.w.D J = f.v.D I - 1 ∧ (I + 1 < n₁ → f.v.D (I + 1) = f.v.D I - 1))))

theorem next_node {I J : ℕ} (hI : I < n₁) (hJ : J < n₂) (hm : f.w.p J = f.v.p I) (h : f.w.D J = f.v.D I) :
    f.w.p (J + 1) = f.v.p (I + 1) := by
  rw [f.w.step J hJ, f.v.step I hI, hm, h]

/-- from such a node `N` goes on along `F` or to the left -/
theorem goes_on (hN : f.RightN) {I j : ℕ} (hA : f.Arrived I j) (hj : j < n₂) (hI : I + 1 < n₁) :
    f.v.D (I + 1) ≤ f.w.D j ∧ f.w.D j ≤ f.v.D I + 2 ∧ f.v.D I - 2 ≤ f.w.D j := by
  obtain ⟨a1, a2, a3⟩ := hA
  have hyo := f.y_le
  rcases a3 with ⟨rfl, a4⟩ | ⟨a3, a4, a5⟩
  · have t := f.w.turn I (by omega)
    rw [f.same_D I (by omega), a4] at t
    have := f.not_to_the_right
    rw [a4]
    omega
  · obtain ⟨J, rfl⟩ : ∃ J, j = J + 1 := ⟨j - 1, by omega⟩
    have r1 := hN J (by omega) hj
    have r2 := f.rightF I a4 hI
    refine ⟨?_, ?_, ?_⟩
    · by_contra h
      exact f.no_lower_direction hN (i := I + 1) (j := J + 1) (by omega) hI (by omega) hj (by rw [a1])
        (by omega) (by rcases a5 J rfl with h' | ⟨h', h''⟩ <;> omega)
    · rcases a5 J rfl with h' | ⟨h', h''⟩ <;> omega
    · rcases a5 J rfl with h' | ⟨h', h''⟩ <;> omega

/-- the next node of `N` on `Γ` after a departure -/
theorem next_contact (hN : f.RightN) {I j b : ℕ} (hA : f.Arrived I j) (hI : I + 1 < n₁) (hjb : j ≤ b) (hb : b + 1 ≤ n₂) {a : ℕ} (ha : a ≤ n₁)
    (hm : f.w.p (b + 1) = f.v.p a) (free : ∀ k, j < k → k ≤ b → ∀ i, i ≤ n₁ → f.w.p k ≠ f.v.p i)
    (hne : f.w.D j ≠ f.v.D (I + 1)) : ∃ A, a = A + 1 ∧ f.Arrived A (b + 1) := by
  obtain ⟨g1, g2, g3⟩ := f.goes_on hN hA (by omega) hI
  obtain ⟨a1, a2, a3⟩ := hA
  have hyo := f.y_le
  have hpos := f.pos
  have hyj : y ≤ j := by rcases a3 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hao : o < a := by
    by_contra h
    exact f.last_contact a (b + 1) (by omega) (by omega) hb hm.symm
  obtain ⟨A, rfl⟩ : ∃ A, a = A + 1 := ⟨a - 1, by omega⟩
  have hAI : A ≠ I := by
    rintro rfl
    have := f.w.index_eq (by omega) hb (a1.trans hm.symm)
    omega
  have lt : f.v.D (I + 1) < f.w.D j := by omega
  have anti : f.w.D b ≤ f.w.D j := f.w.right_antitone hN hyj hjb (by omega)
  refine ⟨A, rfl, hm, ha, Or.inr ⟨by omega, by omega, ?_⟩⟩
  intro J hJ
  obtain rfl : J = b := by omega
  have t : -2 ≤ f.w.D j + 0 - f.v.D I ∧ f.w.D j + 0 - f.v.D I ≤ 2 := by omega
  have low' : advance g (f.v.p 0) = advance g (f.w.p 0) := by rw [f.same_p 0 (by omega)]
  rcases Nat.lt_or_ge A I with hlt | hge
  · -- an older node of `F`: impossible
    exfalso
    have hIy : ¬ I + 1 = y := by omega
    obtain ⟨b1, b2, b3⟩ : y < j ∧ o ≤ I ∧ ∀ J, J + 1 = j → f.w.D J = f.v.D I ∨ (f.w.D J = f.v.D I - 1 ∧ (I + 1 < n₁ → f.v.D (I + 1) = f.v.D I - 1)) := by
      rcases a3 with ⟨_, h⟩ | h
      · exact absurd h hIy
      · exact h
    have up : f.w.D j ≤ f.v.D I := by
      obtain ⟨J', rfl⟩ : ∃ J', j = J' + 1 := ⟨j - 1, by omega⟩
      have := hN J' (by omega) (by omega)
      rcases b3 J' rfl with h | h <;> omega
    have m1 := f.v.right_antitone f.rightF (by omega : o ≤ A) hlt.le (by omega)
    have key : -4 ≤ 2 * f.w.D J - 6 - 2 * f.v.D A ∧ 2 * f.w.D J - 6 - 2 * f.v.D A ≤ 4 := by
      rcases Nat.eq_or_lt_of_le hjb with h' | h'
      · subst h'
        exact return_single f.v g f.base_v f.target.1 (A := A) (Y := I) (by omega) hI
          (by rw [← a1, ← f.w.step j (by omega), hm]) (by omega) (Or.inl ⟨rfl, lt⟩)
      · have hL : j + (J - j) ≤ n₂ := by omega
        have ap : ∀ i k, i ≤ I → 1 ≤ k → k ≤ J - j → f.v.p i ≠ f.w.p (j + k) :=
          fun i k a1 a2 a3 h => free (j + k) (by omega) (by omega) i (by omega) h.symm
        have pr := splice_p_right f.v f.w I j (J - j) 0 a2 hL (by omega) a1 ap t
        have dr := splice_D_right f.v f.w I j (J - j) 0 a2 hL (by omega) a1 ap t
        let F := spliceFork f.v f.w I j (J - j) 0 a2 hL (by omega) a1 ap t g hI (by omega) f.base_v
          (fun k hk => by rw [low']; exact f.base_w (j + k) (by omega))
        have T : F.Target := by
          refine ⟨f.target.1, fun i hi => ?_⟩
          change advance g ((splice f.v f.w I j (J - j) 0 a2 hL (by omega) a1 ap t).p i) ≤ advance g (f.v.p n₁)
          rcases Nat.lt_or_ge i (I + 1) with h | h
          · rw [splice_p_left f.v f.w I j (J - j) 0 a2 hL (by omega) a1 ap t (by omega : i ≤ I + 1)]
            exact f.target.1 i (by omega)
          · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
            rw [pr]
            exact f.target.2 (j + k) (by omega)
        have dB : F.w.D (I + (J - j)) = f.w.D (J - 1) + 0 := by
          have e1 : I + (J - j) = I + 1 + (J - j - 1) := by omega
          have e2 : j + (J - j - 1) = J - 1 := by omega
          exact (congrArg F.w.D e1).trans ((dr (J - j - 1)).trans (by rw [e2]))
        have d0 : F.w.D (I + 1) = f.w.D j + 0 := dr 0
        have pE : F.w.p (I + 1 + (J - j)) = f.w.p J := by
          have e2 : j + (J - j) = J := by omega
          exact (pr (J - j)).trans (congrArg f.w.p e2)
        have tt := hN (J - 1) (by omega) (by omega)
        rw [show J - 1 + 1 = J by omega] at tt
        refine F.return_side T (A := A) (B := I + (J - j)) (by omega) (by omega) (e := f.w.D J) ?_ ?_ ?_ ?_
        · rw [pE, ← f.w.step J (by omega)]
          exact hm.symm
        · rw [dB]; omega
        · intro i k c1 c2 c3 c4 h
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : I + 1 ≤ k)
          have h : f.v.p i = (splice f.v f.w I j (J - j) 0 a2 hL (by omega) a1 ap t).p (I + 1 + m) := h
          rw [pr] at h
          exact free (j + m) (by omega) (by omega) i c2 h.symm
        · refine Or.inl ⟨rfl, ?_⟩
          rw [d0]
          change f.v.D (I + 1) < _
          omega
    omega
  · -- a newer node: first contact from the left
    have hL : j + (J + 1 - j) ≤ n₂ := by omega
    have ap : ∀ i k, i ≤ I → 1 ≤ k → k ≤ J + 1 - j → f.v.p i ≠ f.w.p (j + k) := by
      intro i k c1 c2 c3 h
      rcases Nat.lt_or_ge J (j + k) with h' | h'
      · rw [show j + k = J + 1 by omega, hm] at h
        have := f.v.index_eq (by omega) (by omega) h
        omega
      · exact free (j + k) (by omega) h' i (by omega) h.symm
    have pr := splice_p_right f.v f.w I j (J + 1 - j) 0 a2 hL (by omega) a1 ap t
    have dr := splice_D_right f.v f.w I j (J + 1 - j) 0 a2 hL (by omega) a1 ap t
    let F := spliceFork f.v f.w I j (J + 1 - j) 0 a2 hL (by omega) a1 ap t g hI (by omega) f.base_v
      (fun k hk => by rw [low']; exact f.base_w (j + k) (by omega))
    have T : F.Target := by
      refine ⟨f.target.1, fun i hi => ?_⟩
      change advance g ((splice f.v f.w I j (J + 1 - j) 0 a2 hL (by omega) a1 ap t).p i) ≤ advance g (f.v.p n₁)
      rcases Nat.lt_or_ge i (I + 1) with h | h
      · rw [splice_p_left f.v f.w I j (J + 1 - j) 0 a2 hL (by omega) a1 ap t (by omega : i ≤ I + 1)]
        exact f.target.1 i (by omega)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [pr]
        exact f.target.2 (j + k) (by omega)
    have dB : F.w.D (I + 1 + (J - j)) = f.w.D J + 0 := by
      have e2 : j + (J - j) = J := by omega
      exact (dr (J - j)).trans (by rw [e2])
    have d0 : F.w.D (I + 1) = f.w.D j + 0 := dr 0
    have pE : F.w.p (I + 1 + (J - j) + 1) = f.v.p (A + 1) := by
      have e1 : I + 1 + (J - j) + 1 = I + 1 + (J + 1 - j) := by omega
      have e2 : j + (J + 1 - j) = J + 1 := by omega
      exact (congrArg F.w.p e1).trans ((pr (J + 1 - j)).trans ((congrArg f.w.p e2).trans hm))
    have lt' : F.v.D (I + 1) < F.w.D (I + 1) := by
      rw [d0]
      change f.v.D (I + 1) < _
      omega
    obtain ⟨c1, _, c3⟩ := F.first_contact T (a := A) (b := I + 1 + (J - j)) (by omega) ha (by omega) (by omega) pE (by
      intro i k c1 c2 c3 c4 h
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : I + 1 ≤ k)
      have h : f.v.p i = (splice f.v f.w I j (J + 1 - j) 0 a2 hL (by omega) a1 ap t).p (I + 1 + m) := h
      rw [pr] at h
      exact free (j + m) (by omega) (by omega) i c2 h.symm) (ne_of_lt lt')
    have c1 := c1 lt'
    rw [dB] at c1 c3
    have c1 : 1 ≤ f.v.D A - (f.w.D J + 0) ∧ f.v.D A - (f.w.D J + 0) ≤ 5 := c1
    have c3 : A + 1 < n₁ → -2 ≤ f.v.D (A + 1) - (f.w.D J + 0) ∧ f.v.D (A + 1) - (f.w.D J + 0) ≤ 2 := c3
    rcases Nat.lt_or_ge (A + 1) n₁ with h | h
    · have c3 := c3 h
      have r := f.rightF A (by omega) h
      have sj := f.w.adv_step (f.w.D J + 2) (by omega : J < n₂)
      rw [(Walk.side_step_three (f.w.D J) _).1 rfl, hm] at sj
      have hh : ¬ f.w.D J < f.v.D (A + 1) := fun h' =>
        f.no_lower_direction hN (i := A + 1) (j := J) (by omega) h (by omega) (by omega) (by omega) h' (by omega)
      right
      omega
    · exfalso
      have hA' : A + 1 = n₁ := by omega
      have hend : J + 1 = n₂ := by
        by_contra h'
        have := f.only_end (J + 1) (by omega)
        rw [hm, hA', f.same_target] at this
        omega
      have := f.lastF A hA'
      have := f.counted_direction hend
      omega

/-- every node of `N` on `Γ` is reached along `F` or from the left -/
theorem arrived (hN : f.RightN) : ∀ m j, y + m = j → j ≤ n₂ → ∀ i, i ≤ n₁ → f.w.p j = f.v.p i → ∃ I, i = I + 1 ∧ f.Arrived I j := by
  classical
  have hyo := f.y_le
  have hon := f.o_lt
  have hpos := f.pos
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro j hj hjn i hi hm
    rcases Nat.eq_or_lt_of_le (by omega : y ≤ j) with h | h
    · subst h
      rw [f.same_p y le_rfl] at hm
      have := f.v.index_eq (by omega) hi hm
      subst this
      exact ⟨y - 1, by omega, by rw [show y - 1 + 1 = y by omega]; exact f.same_p y le_rfl, by omega, Or.inl ⟨rfl, by omega⟩⟩
    · obtain ⟨b, rfl⟩ : ∃ b, j = b + 1 := ⟨j - 1, by omega⟩
      let P : ℕ → Prop := fun k => y ≤ k ∧ ∃ i, i ≤ n₁ ∧ f.w.p k = f.v.p i
      have hP : P (Nat.findGreatest P b) := Nat.findGreatest_spec (P := P) (by omega : y ≤ b) ⟨le_rfl, y, by omega, f.same_p y le_rfl⟩
      have hle : Nat.findGreatest P b ≤ b := Nat.findGreatest_le b
      have hfree : ∀ k, Nat.findGreatest P b < k → k ≤ b → ¬ P k := fun k a1 a2 => Nat.findGreatest_is_greatest a1 a2
      generalize Nat.findGreatest P b = k at hP hle hfree
      obtain ⟨k1, i', k2, k3⟩ := hP
      obtain ⟨I, rfl, hA⟩ := ih (k - y) (by omega) k (by omega) (by omega) i' k2 k3
      have hI : I + 1 < n₁ := by
        by_contra h'
        have h'' : I + 1 = n₁ := by omega
        have := f.only_end k (by omega)
        rw [k3, h'', f.same_target] at this
        omega
      by_cases hs : f.w.D k = f.v.D (I + 1)
      · have e := f.next_node hI (by omega) k3 hs
        rcases Nat.eq_or_lt_of_le hle with h' | h'
        · subst h'
          have := f.v.index_eq hi (by omega) (hm.symm.trans e)
          subst this
          refine ⟨I + 1, rfl, e, by omega, Or.inr ⟨by omega, ?_, fun J hJ => Or.inl ?_⟩⟩
          · by_contra h3
            exact f.last_contact (I + 1 + 1) (k + 1) (by omega) (by omega) hjn e.symm
          · obtain rfl : J = k := by omega
            exact hs
        · exact absurd ⟨by omega, I + 1 + 1, by omega, e⟩ (hfree (k + 1) (by omega) (by omega))
      · obtain ⟨A, h1, h2⟩ := f.next_contact hN hA hI hle hjn hi hm
          (fun k' a1 a2 i a3 h => hfree k' a1 a2 ⟨by omega, i, a3, h⟩) hs
        exact ⟨A, h1, h2⟩

/-- **Lemma 7.2, third part.**  Whenever a node of `N` lies on `Γ` and the next nodes differ, `N` leaves `Γ` to the left. -/
theorem departs_to_the_left (hN : f.RightN) {i j : ℕ} (h1 : y ≤ j) (h2 : j < n₂) (hi : i < n₁) (hm : f.w.p j = f.v.p i)
    (hne : f.w.p (j + 1) ≠ f.v.p (i + 1)) : f.v.D i < f.w.D j := by
  obtain ⟨I, rfl, hA⟩ := f.arrived hN (j - y) j (by omega) h2.le i hi.le hm
  have := (f.goes_on hN hA h2 hi).1
  rcases lt_or_eq_of_le this with h | h
  · exact h
  · exact absurd (f.next_node hi h2 hm h.symm) hne

end KagomeFront.VirtualPlan
