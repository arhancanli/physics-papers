/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Join

/-! # Lemma 8.2, the ends of overshoots

At a right corner behind the step number `k` the old ray is continued by one edge; its end `p (k+1) + u (D k)` is a tip.  If the tips of `F` do not lie on
`Γ`, then no tip of `N` lies on the rest of `F`, and no tip of the rest of `F` lies on `N`. -/

namespace KagomeFront

/-- the first `m` steps of a walk and one more step of direction `e` to a new point -/
def Walk.snoc {n : ℕ} (w : Walk n) (m : ℕ) (hm : m < n) (e : ℤ) (fresh : ∀ i, i ≤ m + 1 → w.p i ≠ w.p (m + 1) + u e)
    (turn : -2 ≤ e - w.D m ∧ e - w.D m ≤ 2) : Walk (m + 2) where
  p i := if i ≤ m + 1 then w.p i else w.p (m + 1) + u e
  D i := if i ≤ m then w.D i else e
  step := by
    intro i hi
    rcases Nat.lt_or_ge i (m + 1) with h | h
    · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]; exact w.step i (by omega)
    · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), show i = m + 1 by omega]
  simple := by
    intro i j hij hj
    rcases Nat.lt_or_ge j (m + 2) with h | h
    · rw [if_pos (by omega), if_pos (by omega)]; exact w.simple i j hij (by omega)
    · rw [if_pos (by omega), if_neg (by omega)]; exact fresh i (by omega)
  turn := by
    intro i hi
    rcases Nat.lt_or_ge i m with h | h
    · rw [if_pos (by omega), if_pos (by omega)]; exact w.turn i (by omega)
    · rw [if_neg (by omega), if_pos (by omega), show i = m by omega]; exact turn

/-- a walk without its first `J` steps -/
def Walk.drop {n : ℕ} (w : Walk n) (J : ℕ) (hJ : J ≤ n) : Walk (n - J) where
  p i := w.p (J + i)
  D i := w.D (J + i)
  step i hi := w.step (J + i) (by omega)
  simple i j hij hj := w.simple _ _ (by omega) (by omega)
  turn i hi := w.turn (J + i) (by omega)

/-- `first_contact` without the side of the arrival: no condition on the target line -/
theorem Fork.order_reversed {g : ℤ} {n₁ n₂ y : ℕ} (f : Fork g n₁ n₂ y) {a b : ℕ} (ha : y ≤ a) (ha' : a + 1 ≤ n₁) (hb : y ≤ b)
    (hb' : b + 1 ≤ n₂) (meet : f.w.p (b + 1) = f.v.p (a + 1))
    (apart : ∀ i j, y ≤ i → i ≤ a + 1 → y + 1 ≤ j → j ≤ b → f.v.p i ≠ f.w.p j) (h : f.v.D y < f.w.D y) :
    1 ≤ f.v.D a - f.w.D b ∧ f.v.D a - f.w.D b ≤ 5 := by
  rcases Nat.lt_or_ge y b with h' | h'
  · exact (f.polygon ha ha' h' hb' meet apart).1 h
  · obtain rfl : b = y := by omega
    have hay : b ≠ a := by
      rintro rfl
      exact f.next_ne (by omega) meet.symm
    refine (f.swap.polygon (a := b) (b := a) le_rfl hb' (by omega) ha' meet.symm ?_).2 h
    intro i j a1 a2 a3 a4 h'
    change f.w.p i = f.v.p j at h'
    rcases Nat.lt_or_ge b i with hi | hi
    · obtain rfl : i = b + 1 := by omega
      rw [meet] at h'
      exact f.v.simple j (a + 1) (by omega) ha' h'.symm
    · obtain rfl : i = b := by omega
      rw [f.same_p i le_rfl] at h'
      exact f.v.simple i j (by omega) (by omega) h'

namespace JoiningPlan

variable {g : ℤ} {n₁ n₂ y o C : ℕ} (f : JoiningPlan g n₁ n₂ y o C)

/-- the history of the node `w.p j` of `N`: `v.p (I+1) = w.p J` is the last node of `Γ` up to there; `N` leaves it along `F` or to the left -/
def Hist (j : ℕ) : Prop := ∃ I J, I + 1 ≤ C ∧ y ≤ J ∧ J ≤ j ∧ f.w.p J = f.v.p (I + 1) ∧
  (∀ j', J < j' → j' ≤ j → ∀ i, i ≤ n₁ → f.w.p j' ≠ f.v.p i) ∧
  f.v.D (I + 1) ≤ f.w.D J - f.δ ∧ f.w.D J - f.δ ≤ f.v.D I + 2 ∧ (∀ J', J' + 1 = J → y ≤ J' → f.w.D J' - f.δ ≤ f.v.D I)

theorem history_aux : ∀ B, y ≤ B → ∀ A, o ≤ A → A ≤ C → B < n₂ → f.w.p (B + 1) = f.v.p (A + 1) → f.w.p B = f.v.p A →
    f.w.D B - f.δ = f.v.D A → ∀ j, y ≤ j → j ≤ B → f.Hist j := by
  have hC := f.C_lt
  have hpos := f.pos
  have hyo := f.y_le
  intro B
  induction B using Nat.strong_induction_on with
  | _ B ih =>
    intro hyB A hoA hAC hBn hm hm0 hE j hj1 hj2
    obtain ⟨A₁, rfl⟩ : ∃ A₁, A = A₁ + 1 := ⟨A - 1, by omega⟩
    have tv := f.v.turn A₁ (by omega)
    rcases Nat.eq_or_lt_of_le hyB with h | hlt
    · obtain rfl : j = B := by omega
      exact ⟨A₁, j, hAC, hj1, le_rfl, hm0, fun j' a b => by omega, by omega, by omega, fun J' a b => by omega⟩
    · have hAo : o < A₁ + 1 := by
        by_contra h
        exact f.avoid (A₁ + 1) B (by omega) hlt (by omega) hm0.symm
      obtain ⟨B₁, rfl⟩ : ∃ B₁, B = B₁ + 1 := ⟨B - 1, by omega⟩
      have r1 := f.rightN B₁ (by omega) (by omega)
      have r2 := f.rightF A₁ (by omega) (by omega)
      have top : f.w.D B₁ - f.δ ≤ f.v.D A₁ → j = B₁ + 1 → f.Hist j := by
        rintro h rfl
        exact ⟨A₁, B₁ + 1, hAC, hj1, le_rfl, hm0, fun j' a b => by omega, by omega, by omega, fun J' a b => by
          obtain rfl : J' = B₁ := by omega
          exact h⟩
      by_cases hs : f.w.D B₁ - f.δ = f.v.D A₁
      · rcases Nat.eq_or_lt_of_le hj2 with h | hj3
        · exact top hs.le h
        · have q := f.common_before (by omega) (by omega) hm0 hs
          exact ih B₁ (by omega) (by omega) A₁ (by omega) (by omega) (by omega) hm0 q hs j hj1 (by omega)
      · rcases lt_or_gt_of_ne hs with h | h
        · rcases Nat.eq_or_lt_of_le hj2 with h' | hj3
          · exact top h.le h'
          obtain ⟨I, J, a1, a2, a3, a4, a5, a6, a7⟩ :=
            f.contact_before (by omega : o ≤ A₁) hAC (by omega : y ≤ B₁) (by omega) hm0 (by omega) (by omega)
          have arrive : ∀ J', J' + 1 = J → y ≤ J' → o ≤ I ∧ f.w.D J' - f.δ = f.v.D I := by
            intro J' b1 b2
            subst b1
            have hoI : o < I + 1 := by
              by_contra h3
              exact f.avoid (I + 1) (J' + 1) (by omega) (by omega) (by omega) a4.symm
            have r3 := f.rightN J' (by omega) (by omega)
            have r4 := f.rightF I (by omega) (by omega)
            refine ⟨by omega, ?_⟩
            by_contra h3
            exact f.not_from_the_right (by omega : o ≤ I) (by omega) b2 (by omega) a4 (by omega) (by omega)
          rcases Nat.lt_or_ge j J with h'' | h''
          · obtain ⟨J₁, rfl⟩ : ∃ J₁, J = J₁ + 1 := ⟨J - 1, by omega⟩
            obtain ⟨b1, b2⟩ := arrive J₁ rfl (by omega)
            have q := f.common_before (by omega) (by omega) a4 b2
            exact ih J₁ (by omega) (by omega) I b1 (by omega) (by omega) a4 q b2 j hj1 (by omega)
          · exact ⟨I, J, by omega, a2, h'', a4, fun j' c1 c2 => a5 j' c1 (by omega), a6.le, a7, fun J' b1 b2 => (arrive J' b1 b2).2.le⟩
        · exfalso
          exact f.not_from_the_right (by omega : o ≤ A₁) (by omega) (by omega : y ≤ B₁) (by omega) hm0 h (by omega)

/-- **The whole history of `N`.** -/
theorem history {j : ℕ} (h1 : y ≤ j) (h2 : j < n₂) : f.Hist j := by
  obtain ⟨B, rfl⟩ : ∃ B, n₂ = B + 1 := ⟨n₂ - 1, by omega⟩
  obtain ⟨j1, j2, j3⟩ := f.join B rfl
  exact f.history_aux B (by omega) C f.o_le le_rfl (by omega) j1 j2 j3 j h1 (by omega)

/-- every assigned direction of `N` is at least that of the ray along which it joins `F` -/
theorem D_ge {j : ℕ} (h1 : y ≤ j) (h2 : j < n₂) : f.v.D C ≤ f.w.D j - f.δ := by
  obtain ⟨B, rfl⟩ : ∃ B, n₂ = B + 1 := ⟨n₂ - 1, by omega⟩
  obtain ⟨_, _, j3⟩ := f.join B rfl
  have := f.w.right_antitone f.rightN h1 (by omega : j ≤ B) (by omega)
  omega

/-- **Lemma 8.2, overshoots of `F'`.**  A tip `t` of the rest of `F` (at the corner `c_j` or later) does not lie on `N`, if it does not lie on `Γ`. -/
theorem tip_of_F_not_on_N {k : ℕ} (hk : C ≤ k) (hk' : k + 1 < n₁) (free : ∀ i, i ≤ n₁ → f.v.p i ≠ f.v.p (k + 1) + u (f.v.D k)) :
    ∀ j, y < j → j ≤ n₂ → f.w.p j ≠ f.v.p (k + 1) + u (f.v.D k) := by
  intro j hj hjn ht
  have hC := f.C_lt
  have hoC := f.o_le
  have hpos := f.pos
  have hyo := f.y_le
  have hj' : j < n₂ := by
    rcases Nat.eq_or_lt_of_le hjn with h | h
    · exfalso
      obtain ⟨B, hB⟩ : ∃ B, B + 1 = n₂ := ⟨n₂ - 1, by omega⟩
      have e : j = B + 1 := by omega
      have : f.w.p j = f.v.p (C + 1) := by rw [e]; exact (f.join B hB).1
      exact free (C + 1) (by omega) (this.symm.trans ht)
    · exact h
  obtain ⟨I, J, a1, a2, a3, a4, a5, a6, a7, _⟩ := f.history hj.le hj'
  have hJj : J < j := by
    rcases Nat.eq_or_lt_of_le a3 with h | h
    · exact absurd (by rw [← a4, h]; exact ht) (free (I + 1) (by omega))
    · exact h
  have tv := f.v.turn I (by omega)
  let v₂ := f.v.snoc k (by omega) (f.v.D k) (fun i hi => free i (by omega)) (by omega)
  have pv : ∀ i, i ≤ k + 1 → v₂.p i = f.v.p i := fun i hi => if_pos hi
  have pt : v₂.p (k + 2) = f.w.p j := by rw [ht]; exact if_neg (by omega)
  have dv : ∀ i, i ≤ k → v₂.D i = f.v.D i := fun i hi => if_pos hi
  have dt : v₂.D (k + 1) = f.v.D k := if_neg (by omega)
  have mt : f.w.p J = v₂.p (I + 1) := by rw [pv _ (by omega)]; exact a4
  have ap : ∀ i j', i ≤ I → 1 ≤ j' → j' ≤ j - J → v₂.p i ≠ f.w.p (J + j') := by
    intro i j' b1 b2 b3 h
    rw [pv i (by omega)] at h
    exact a5 (J + j') (by omega) (by omega) i (by omega) h.symm
  have tu : -2 ≤ f.w.D J + -f.δ - v₂.D I ∧ f.w.D J + -f.δ - v₂.D I ≤ 2 := by rw [dv I (by omega)]; omega
  have hδ : -f.δ % 6 = 0 := by have := f.δ_turns; omega
  have low : ∀ i, i ≤ k + 2 → advance g (v₂.p 0) ≤ advance g (v₂.p i) := by
    intro i hi
    rw [pv 0 (by omega)]
    rcases Nat.lt_or_ge i (k + 2) with h | h
    · rw [pv i (by omega)]; exact f.base_v i (by omega)
    · rw [show i = k + 2 by omega, pt]; exact f.base_w j hj.le hjn
  let F := spliceFork v₂ f.w I J (j - J) (-f.δ) (by omega) (by omega) hδ mt ap tu g (by omega) (by omega) low
    (fun j' h => by rw [pv 0 (by omega)]; exact f.base_w (J + j') (by omega) (by omega))
  have pr := splice_p_right v₂ f.w I J (j - J) (-f.δ) (by omega) (by omega) hδ mt ap tu
  have dr := splice_D_right v₂ f.w I J (j - J) (-f.δ) (by omega) (by omega) hδ mt ap tu
  have d0 : F.w.D (I + 1) = f.w.D J + -f.δ := dr 0
  have dB : F.w.D (I + 1 + (j - J - 1)) = f.w.D (j - 1) + -f.δ := by
    have e2 : J + (j - J - 1) = j - 1 := by omega
    exact (dr (j - J - 1)).trans (by rw [e2])
  have pE : F.w.p (I + 1 + (j - J - 1) + 1) = F.v.p (k + 1 + 1) := by
    have e1 : I + 1 + (j - J - 1) + 1 = I + 1 + (j - J) := by omega
    have e2 : J + (j - J) = j := by omega
    exact (congrArg F.w.p e1).trans ((pr (j - J)).trans ((congrArg f.w.p e2).trans pt.symm))
  have left : F.v.D (I + 1) < F.w.D (I + 1) := by
    rw [d0]
    change v₂.D (I + 1) < _
    rw [dv (I + 1) (by omega)]
    rcases lt_or_ge (f.v.D (I + 1)) (f.w.D J + -f.δ) with h | h
    · exact h
    · exfalso
      have e := f.next_of_same (I := I + 1) (J := J) (by omega) (by omega) a4 (by have := f.δ_turns; omega)
      exact a5 (J + 1) (by omega) (by omega) (I + 1 + 1) (by omega) e
  have r := F.order_reversed (a := k + 1) (b := I + 1 + (j - J - 1)) (by omega) (by omega) (by omega) (by omega) pE (by
    intro i j' b1 b2 b3 b4 h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : I + 1 ≤ j')
    have h : v₂.p i = (splice v₂ f.w I J (j - J) (-f.δ) (by omega) (by omega) hδ mt ap tu).p (I + 1 + m) := h
    rw [pr] at h
    rcases Nat.lt_or_ge i (k + 2) with h' | h'
    · rw [pv i (by omega)] at h
      exact a5 (J + m) (by omega) (by omega) i (by omega) h.symm
    · rw [show i = k + 2 by omega, pt] at h
      have := f.w.index_eq (by omega) (by omega) h
      omega) left
  rw [dB] at r
  have r : 1 ≤ v₂.D (k + 1) - (f.w.D (j - 1) + -f.δ) ∧ v₂.D (k + 1) - (f.w.D (j - 1) + -f.δ) ≤ 5 := r
  rw [dt] at r
  have m1 := f.D_ge (j := j - 1) (by omega) (by omega)
  have m2 := f.v.right_antitone f.rightF f.o_le hk (by omega)
  omega

/-- **Lemma 8.2, overshoots of `N`.**  A tip `t` of `N` at a corner before `c_j` does not lie on the rest of `F`, if the tips of `F` do not lie on `Γ`. -/
theorem tip_of_N_not_behind {j : ℕ} (hj : y ≤ j) (hj' : j + 1 < n₂) (corner : f.w.D (j + 1) = f.w.D j - 1)
    (tips : ∀ k, o ≤ k → k + 1 ≤ C → f.v.D (k + 1) = f.v.D k - 1 → ∀ i, i ≤ n₁ → f.v.p i ≠ f.v.p (k + 1) + u (f.v.D k)) :
    ∀ i, C + 1 < i → i ≤ n₁ → f.v.p i ≠ f.w.p (j + 1) + u (f.w.D j) := by
  intro i hi hin ht
  have hC := f.C_lt
  have hoC := f.o_le
  have hpos := f.pos
  have hyo := f.y_le
  have hδ0 := f.δ_turns
  obtain ⟨I, J, a1, a2, a3, a4, a5, a6, a7, a8⟩ := f.history (by omega : y ≤ j + 1) hj'
  have tv := f.v.turn I (by omega)
  have ge1 := f.D_ge (by omega : y ≤ j + 1) hj'
  rcases Nat.eq_or_lt_of_le a3 with h | hJ
  · -- the corner of `N` lies on `F`: `F` has the same corner there
    subst h
    have h8 := a8 j rfl hj
    have hoI : o < I + 1 := by
      by_contra h3
      exact f.avoid (I + 1) (j + 1) (by omega) (by omega) (by omega) a4.symm
    have r4 := f.rightF I (by omega) (by omega)
    refine tips I (by omega) (by omega) (by omega) i hin ?_
    rw [ht, a4]
    congr 1
    have e := u_add (f.v.D I) (f.w.D j - f.v.D I) (by omega)
    rwa [show f.v.D I + (f.w.D j - f.v.D I) = f.w.D j by omega] at e
  · -- the corner of `N` is free: close the polygon at the tip
    let w₀ := f.w.drop J (by omega)
    let w₂ := w₀.snoc (j - J) (by omega) (f.w.D j) (by
      intro m hm h
      change f.w.p (J + m) = f.w.p (J + (j - J + 1)) + u (f.w.D j) at h
      rw [show J + (j - J + 1) = j + 1 by omega, ← ht] at h
      rcases Nat.eq_or_lt_of_le (Nat.le_add_right J m) with h' | h'
      · rw [← h', a4] at h
        have := f.v.index_eq (by omega) hin h
        omega
      · exact a5 (J + m) h' (by omega) i hin h) (by
      change -2 ≤ f.w.D j - f.w.D (J + (j - J)) ∧ f.w.D j - f.w.D (J + (j - J)) ≤ 2
      rw [show J + (j - J) = j by omega]
      omega)
    have pw : ∀ m, m ≤ j - J + 1 → w₂.p m = f.w.p (J + m) := fun m hm => if_pos hm
    have pt : w₂.p (j - J + 2) = f.v.p i := by
      have : w₂.p (j - J + 2) = f.w.p (J + (j - J + 1)) + u (f.w.D j) := if_neg (by omega)
      rw [this, show J + (j - J + 1) = j + 1 by omega, ht]
    have d0' : w₂.D 0 = f.w.D J := by
      change (if 0 ≤ j - J then f.w.D (J + 0) else f.w.D j) = f.w.D J
      rw [if_pos (Nat.zero_le _), Nat.add_zero]
    have dt : w₂.D (j - J + 1) = f.w.D j := if_neg (by omega)
    have mt : w₂.p 0 = f.v.p (I + 1) := by rw [pw 0 (by omega)]; exact a4
    have ap : ∀ i' j', i' ≤ I → 1 ≤ j' → j' ≤ j - J + 2 → f.v.p i' ≠ w₂.p (0 + j') := by
      intro i' j' b1 b2 b3 h
      rw [Nat.zero_add] at h
      rcases Nat.lt_or_ge j' (j - J + 2) with h' | h'
      · rw [pw j' (by omega)] at h
        exact a5 (J + j') (by omega) (by omega) i' (by omega) h.symm
      · rw [show j' = j - J + 2 by omega, pt] at h
        have := f.v.index_eq (by omega) hin h
        omega
    have tu : -2 ≤ w₂.D 0 + -f.δ - f.v.D I ∧ w₂.D 0 + -f.δ - f.v.D I ≤ 2 := by rw [d0']; omega
    have hδ : -f.δ % 6 = 0 := by omega
    let F := spliceFork f.v w₂ I 0 (j - J + 2) (-f.δ) (by omega) (by omega) hδ mt ap tu g (by omega) (by omega) f.base_v (by
      intro j' h
      rw [Nat.zero_add]
      rcases Nat.lt_or_ge j' (j - J + 2) with h' | h'
      · rw [pw j' (by omega)]; exact f.base_w (J + j') (by omega) (by omega)
      · rw [show j' = j - J + 2 by omega, pt]; exact f.base_v i hin)
    have pr := splice_p_right f.v w₂ I 0 (j - J + 2) (-f.δ) (by omega) (by omega) hδ mt ap tu
    have dr := splice_D_right f.v w₂ I 0 (j - J + 2) (-f.δ) (by omega) (by omega) hδ mt ap tu
    have d0 : F.w.D (I + 1) = f.w.D J + -f.δ := (dr 0).trans (by rw [Nat.zero_add, d0'])
    have dB : F.w.D (I + 1 + (j - J + 1)) = f.w.D j + -f.δ := by
      exact (dr (j - J + 1)).trans (by rw [Nat.zero_add, dt])
    have pE : F.w.p (I + 1 + (j - J + 1) + 1) = F.v.p (i - 1 + 1) := by
      have e1 : i = i - 1 + 1 := by omega
      exact (pr (j - J + 2)).trans ((by rw [Nat.zero_add, pt] : w₂.p (0 + (j - J + 2)) = f.v.p i).trans (congrArg f.v.p e1))
    have left : F.v.D (I + 1) < F.w.D (I + 1) := by
      rw [d0]
      change f.v.D (I + 1) < _
      rcases lt_or_ge (f.v.D (I + 1)) (f.w.D J + -f.δ) with h | h
      · exact h
      · exfalso
        have e := f.next_of_same (I := I + 1) (J := J) (by omega) (by omega) a4 (by omega)
        exact a5 (J + 1) (by omega) (by omega) (I + 1 + 1) (by omega) e
    have r := F.order_reversed (a := i - 1) (b := I + 1 + (j - J + 1)) (by omega) (by omega) (by omega) (by omega) pE (by
      intro i' j' b1 b2 b3 b4 h
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : I + 1 ≤ j')
      have h : f.v.p i' = (splice f.v w₂ I 0 (j - J + 2) (-f.δ) (by omega) (by omega) hδ mt ap tu).p (I + 1 + m) := h
      rw [pr, Nat.zero_add, pw m (by omega)] at h
      exact a5 (J + m) (by omega) (by omega) i' (by omega) h.symm) left
    rw [dB] at r
    have r : 1 ≤ f.v.D (i - 1) - (f.w.D j + -f.δ) ∧ f.v.D (i - 1) - (f.w.D j + -f.δ) ≤ 5 := r
    have m2 := f.v.right_antitone f.rightF f.o_le (by omega : C ≤ i - 1) (by omega)
    omega

end JoiningPlan

end KagomeFront
