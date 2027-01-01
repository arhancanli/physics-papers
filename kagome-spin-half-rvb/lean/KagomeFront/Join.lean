/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Return

/-! # Lemma 8.2: a new plan that joins the old one at a corner never meets what comes behind

`v` is the path `Γ` (base, chain `C` up to `p o`, old plan `F` with right corners only).  The new plan `N` is the piece of `w` from its last node
`w.p y = v.p y` on `C` to the corner `c_j = v.p (C+1)` of `F`, where it arrives along the ray of `F`.  (β) and (γ) are asked with the rays and nodes of `F` up to `c_j` only.
Assigned directions of `N` are `w.D j - δ`, where `δ` is a number of full turns; that `δ` is zero is NOT assumed.
Result: every node of `N` behind `p y` that lies on `Γ` lies on `F` between `p o` and `c_j`; so `N` followed by the rest of `F` is simple.
Proof: go back from `c_j` along `N` from one contact with `Γ` to the one before. -/

namespace KagomeFront

namespace Walk

variable {n : ℕ} (w : Walk n)

theorem right_antitone {o : ℕ} (h : ∀ k, o ≤ k → k + 1 < n → w.D (k + 1) = w.D k ∨ w.D (k + 1) = w.D k - 1)
    {i j : ℕ} (hi : o ≤ i) (hij : i ≤ j) (hj : j < n) : w.D j ≤ w.D i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have := ih (by omega)
    rcases h j (by omega) hj with h | h <;> omega

theorem last_edge_of {o : ℕ} (h : ∀ k, o ≤ k → k + 1 < n → w.D (k + 1) = w.D k ∨ w.D (k + 1) = w.D k - 1)
    {d : ℤ} (h0 : d ≤ w.D o) {a : ℕ} (ha : o ≤ a) : a < n → w.D a < d →
    ∃ k, o ≤ k ∧ k < a ∧ w.D k = d ∧ w.D (k + 1) = d - 1 ∧ ∀ l, k < l → l ≤ a → w.D l < d := by
  induction a, ha using Nat.le_induction with
  | base => intro _ h; omega
  | succ a ha ih =>
    intro h1 h2
    rcases lt_or_ge (w.D a) d with h' | h'
    · obtain ⟨k, k1, k2, k3, k4, k5⟩ := ih (by omega) h'
      refine ⟨k, k1, by omega, k3, k4, fun l a1 a2 => ?_⟩
      rcases Nat.lt_or_ge a l with h'' | h''
      · obtain rfl : l = a + 1 := by omega
        exact h2
      · exact k5 l a1 h''
    · have r := h a ha h1
      refine ⟨a, ha, by omega, by omega, by omega, fun l a1 a2 => ?_⟩
      obtain rfl : l = a + 1 := by omega
      exact h2

theorem side_step_three (d e : ℤ) : (e = d → adv (d + 2) (ux e) (uy e) = 0) ∧
    ((e = d - 1 ∨ e = d - 2) → adv (d + 2) (ux e) (uy e) = -1) ∧ (e = d - 3 → adv (d + 2) (ux e) (uy e) = 0) := by
  unfold adv
  rcases u_cases e with k | k | k | k | k | k <;> split_ifs <;> omega

theorem adv_step (g : ℤ) {i : ℕ} (h : i < n) :
    advance g (w.p (i + 1)) = advance g (w.p i) + adv g (ux (w.D i)) (uy (w.D i)) := by
  unfold advance
  rw [w.step_fst h, w.step_snd h, adv_add]

/-- nodes behind the end of the ray of direction `d`, as long as the direction is at least `d - 3`, are strictly right of its line -/
theorem right_of_line {d : ℤ} {k a : ℕ} (hk : k < a) (ha : a < n) (hd : w.D k = d) (h1 : w.D (k + 1) = d - 1)
    (hl : ∀ l, k < l → l ≤ a → w.D l = d - 1 ∨ w.D l = d - 2 ∨ w.D l = d - 3) :
    advance (d + 2) (w.p (a + 1)) < advance (d + 2) (w.p k) := by
  have s0 := w.adv_step (d + 2) (by omega : k < n)
  rw [(side_step_three d _).1 hd] at s0
  have st : ∀ l, k + 1 ≤ l → l ≤ a → advance (d + 2) (w.p (l + 1)) < advance (d + 2) (w.p k) := by
    intro l h2
    induction l, h2 using Nat.le_induction with
    | base =>
      intro h3
      have s1 := w.adv_step (d + 2) (by omega : k + 1 < n)
      rw [(side_step_three d _).2.1 (Or.inl h1)] at s1
      omega
    | succ l h2 ih =>
      intro h3
      have := ih (by omega)
      have s1 := w.adv_step (d + 2) (by omega : l + 1 < n)
      rcases hl (l + 1) (by omega) h3 with h | h | h
      · rw [(side_step_three d _).2.1 (Or.inl h)] at s1; omega
      · rw [(side_step_three d _).2.1 (Or.inr h)] at s1; omega
      · rw [(side_step_three d _).2.2 h] at s1; omega
  exact st a (by omega) le_rfl

theorem index_eq {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (h : w.p i = w.p j) : i = j := by
  rcases lt_trichotomy i j with h' | h' | h'
  · exact absurd h (w.simple i j h' hj)
  · exact h'
  · exact absurd h.symm (w.simple j i h' hi)

end Walk

/-- the hypotheses of Lemma 8.2 -/
structure JoiningPlan (g : ℤ) (n₁ n₂ y o C : ℕ) where
  /-- the path `Γ` -/
  v : Walk n₁
  /-- its piece from `p y` to `p n₂` is the new plan `N` -/
  w : Walk n₂
  /-- full turns between the counted and the assigned directions of `N` -/
  δ : ℤ
  δ_turns : δ % 6 = 0
  pos : 1 ≤ y
  y_le : y ≤ o
  o_le : o ≤ C
  C_lt : C + 1 < n₁
  y_lt : y < n₂
  rightF : ∀ k, o ≤ k → k + 1 < n₁ → v.D (k + 1) = v.D k ∨ v.D (k + 1) = v.D k - 1
  rightN : ∀ k, y ≤ k → k + 1 < n₂ → w.D (k + 1) = w.D k ∨ w.D (k + 1) = w.D k - 1
  start : w.p y = v.p y
  /-- `p y` is the last node of `N` on the chain -/
  avoid : ∀ i j, i ≤ o → y < j → j ≤ n₂ → v.p i ≠ w.p j
  base_v : ∀ i, i ≤ n₁ → advance g (v.p 0) ≤ advance g (v.p i)
  base_w : ∀ j, y ≤ j → j ≤ n₂ → advance g (v.p 0) ≤ advance g (w.p j)
  target_v : ∀ i, i ≤ n₁ → advance g (v.p i) ≤ advance g (v.p n₁)
  behind : ∀ j, y ≤ j → j ≤ n₂ → advance g (w.p j) < advance g (v.p n₁)
  /-- `N` arrives at `c_j` along the ray of `F` -/
  join : ∀ j, j + 1 = n₂ → w.p (j + 1) = v.p (C + 1) ∧ w.p j = v.p C ∧ w.D j - δ = v.D C
  /-- (β) -/
  beta : ∀ j k, y ≤ j → j < n₂ → o ≤ k → k ≤ C → w.D j - δ = v.D k →
    advance (v.D k + 2) (v.p k) ≤ advance (v.D k + 2) (w.p j)
  /-- (γ) -/
  gamma : ∀ j k, y ≤ j → j < n₂ → o ≤ k → k ≤ C + 1 → v.D o < w.D j - δ → w.p (j + 1) ≠ v.p k

namespace JoiningPlan

variable {g : ℤ} {n₁ n₂ y o C : ℕ} (f : JoiningPlan g n₁ n₂ y o C)

/-- A ray of `N` with an assigned direction `d` that is larger than the direction of `F` on its way into `v.p (I+1)`, by at most `3`, does not end a step at this node. -/
theorem not_from_the_right {I J : ℕ} (hI : o ≤ I) (hIC : I ≤ C) (hJ : y ≤ J) (hJn : J < n₂) (hm : f.w.p (J + 1) = f.v.p (I + 1))
    (h1 : f.v.D I < f.w.D J - f.δ) (h2 : f.w.D J - f.δ ≤ f.v.D I + 3) : False := by
  have hC := f.C_lt
  rcases lt_or_ge (f.v.D o) (f.w.D J - f.δ) with h | h
  · exact f.gamma J (I + 1) hJ hJn (by omega) (by omega) h hm
  · obtain ⟨k, k1, k2, k3, k4, k5⟩ := f.v.last_edge_of f.rightF h hI (by omega) h1
    have sr := f.v.right_of_line k2 (by omega) k3 k4 (fun l a1 a2 => by
      have := k5 l a1 a2
      have := f.v.right_antitone f.rightF (by omega : o ≤ l) a2 (by omega)
      omega)
    have be := f.beta J k hJ hJn k1 (by omega) k3.symm
    have s0 := f.w.adv_step (f.w.D J - f.δ + 2) hJn
    have s1 : adv (f.w.D J - f.δ + 2) (ux (f.w.D J)) (uy (f.w.D J)) = 0 := by
      have e := u_add (f.w.D J) (-f.δ) (by have := f.δ_turns; omega)
      have e1 : ux (f.w.D J) = ux (f.w.D J - f.δ) := (congrArg Prod.fst e).symm
      have e2 : uy (f.w.D J) = uy (f.w.D J - f.δ) := (congrArg Prod.snd e).symm
      rw [e1, e2]
      exact (Walk.side_step_three _ _).1 rfl
    rw [s1, hm] at s0
    rw [k3] at be
    omega

/-- if `N` and `F` arrive at a common node with the same assigned direction, the nodes before it agree -/
theorem common_before {I J : ℕ} (hI : I < n₁) (hJ : J < n₂) (hm : f.w.p (J + 1) = f.v.p (I + 1))
    (h : f.w.D J - f.δ = f.v.D I) : f.w.p J = f.v.p I := by
  rw [f.w.step J hJ, f.v.step I hI, ← h, sub_eq_add_neg, u_add _ _ (by have := f.δ_turns; omega)] at hm
  exact add_right_cancel hm

theorem next_of_same {I J : ℕ} (hI : I < n₁) (hJ : J < n₂) (hm : f.w.p J = f.v.p I) (h : (f.w.D J - f.v.D I) % 6 = 0) :
    f.w.p (J + 1) = f.v.p (I + 1) := by
  rw [f.w.step J hJ, f.v.step I hI, hm]
  have e := u_add (f.v.D I) (f.w.D J - f.v.D I) h
  rw [show f.v.D I + (f.w.D J - f.v.D I) = f.w.D J by omega] at e
  rw [e]

/-- the step of the proof: `N` arrives at `v.p (A₁+1)` straight, where `F` has a right corner; the contact before is older on `F` -/
theorem contact_before {A₁ B₁ : ℕ} (hA : o ≤ A₁) (hAC : A₁ + 1 ≤ C) (hB : y ≤ B₁) (hBn : B₁ + 1 < n₂)
    (hm : f.w.p (B₁ + 1) = f.v.p (A₁ + 1)) (h1 : f.w.D B₁ - f.δ = f.v.D (A₁ + 1)) (h2 : f.v.D A₁ = f.v.D (A₁ + 1) + 1) :
    ∃ I J, I + 1 ≤ A₁ ∧ y ≤ J ∧ J ≤ B₁ ∧ f.w.p J = f.v.p (I + 1) ∧ (∀ j, J < j → j ≤ B₁ → ∀ i, i ≤ n₁ → f.w.p j ≠ f.v.p i) ∧
      f.v.D (I + 1) < f.w.D J - f.δ ∧ f.w.D J - f.δ ≤ f.v.D I + 2 := by
  classical
  have hC := f.C_lt
  have hδ := f.δ_turns
  let P : ℕ → Prop := fun j => y ≤ j ∧ ∃ i, i ≤ n₁ ∧ f.w.p j = f.v.p i
  have hP : P (Nat.findGreatest P B₁) := Nat.findGreatest_spec (P := P) hB ⟨le_rfl, y, by have := f.y_le; have := f.o_le; omega, f.start⟩
  have hle : Nat.findGreatest P B₁ ≤ B₁ := Nat.findGreatest_le B₁
  have hfree : ∀ j, Nat.findGreatest P B₁ < j → j ≤ B₁ → ¬ P j := fun j a1 a2 => Nat.findGreatest_is_greatest a1 a2
  generalize Nat.findGreatest P B₁ = J at hP hle hfree
  obtain ⟨hJy, i₀, hi₀, hmJ⟩ := hP
  have free : ∀ j, J < j → j ≤ B₁ → ∀ i, i ≤ n₁ → f.w.p j ≠ f.v.p i :=
    fun j a1 a2 i a3 h => hfree j a1 a2 ⟨by omega, i, a3, h⟩
  have hi1 : 1 ≤ i₀ := by
    by_contra h
    have h0 : i₀ = 0 := by omega
    rcases Nat.eq_or_lt_of_le hJy with h' | h'
    · rw [← h', f.start] at hmJ
      have := f.v.index_eq (by have := f.y_le; have := f.o_le; omega) hi₀ hmJ
      have := f.pos
      omega
    · exact f.avoid i₀ J (by omega) h' (by omega) hmJ.symm
  have hin : i₀ < n₁ := by
    rcases Nat.eq_or_lt_of_le hi₀ with h | h
    · have := f.behind J hJy (by omega)
      rw [hmJ, h] at this
      omega
    · exact h
  have hiA : i₀ ≠ A₁ + 1 := by
    rintro rfl
    have := f.w.index_eq (by omega) (by omega) (hmJ.trans hm.symm)
    omega
  obtain ⟨I, rfl⟩ : ∃ I, i₀ = I + 1 := ⟨i₀ - 1, by omega⟩
  have anti : f.w.D B₁ ≤ f.w.D J := f.w.right_antitone f.rightN hJy hle (by omega)
  -- the number of full turns that makes the directions of `N` counted along `v`
  have notback : (f.w.D J - f.v.D I) % 6 ≠ 3 := by
    intro h
    have e := u_opp (P := f.v.p I) h
    rw [← f.v.step I (by omega), ← hmJ, ← f.w.step J (by omega)] at e
    rcases Nat.eq_or_lt_of_le hle with h' | h'
    · subst h'
      have := f.v.index_eq (by omega) (by omega) (hm.symm.trans e)
      subst this
      omega
    · exact free (J + 1) (by omega) (by omega) I (by omega) e
  obtain ⟨κ, hκ, t1, t2⟩ := exists_count (f.w.D J) (f.v.D I) notback
  have sides : ∀ i', f.v.p (I + 1 + 1) ≠ f.v.p i' → (J = B₁ → f.w.p (J + 1) = f.v.p i') → f.v.D (I + 1) ≠ f.w.D J + κ := by
    intro i' a1 a2 h
    have e := f.next_of_same hin (by omega) hmJ (by omega)
    rcases Nat.eq_or_lt_of_le hle with h' | h'
    · exact a1 (e.symm.trans (a2 h'))
    · exact free (J + 1) (by omega) (by omega) (I + 1 + 1) (by omega) e
  rcases Nat.lt_or_ge (A₁ + 1) (I + 1) with hlt | hge
  · -- the contact before is newer on `v`: impossible
    exfalso
    have m1 := f.v.right_antitone f.rightF (by omega : o ≤ A₁ + 1) (by omega : A₁ + 1 ≤ I) (by omega)
    have m2 := f.v.right_antitone f.rightF (by omega : o ≤ A₁ + 1) (by omega : A₁ + 1 ≤ I + 1) hin
    have ne := sides (A₁ + 1) (fun h => by have := f.v.index_eq (by omega) (by omega) h; omega) (fun h => by rw [h]; exact hm)
    obtain ⟨s, hs⟩ : ∃ s, (s = 6 ∧ f.v.D (I + 1) < f.w.D J + κ) ∨ (s = -6 ∧ f.w.D J + κ < f.v.D (I + 1)) := by
      rcases lt_or_gt_of_ne ne with h | h
      · exact ⟨6, Or.inl ⟨rfl, h⟩⟩
      · exact ⟨-6, Or.inr ⟨rfl, h⟩⟩
    have key : -4 ≤ 2 * (f.w.D B₁ + κ) - s - 2 * f.v.D A₁ ∧ 2 * (f.w.D B₁ + κ) - s - 2 * f.v.D A₁ ≤ 4 := by
      rcases Nat.eq_or_lt_of_le hle with h' | h'
      · subst h'
        exact return_single f.v g f.base_v f.target_v (A := A₁) (Y := I) (by omega) hin
          (by rw [u_add _ _ hκ, ← hmJ, ← f.w.step J (by omega), hm]) ⟨t1, t2⟩ hs
      · have hL : J + (B₁ - J) ≤ n₂ := by omega
        have ap : ∀ i j, i ≤ I → 1 ≤ j → j ≤ B₁ - J → f.v.p i ≠ f.w.p (J + j) :=
          fun i j a1 a2 a3 h => free (J + j) (by omega) (by omega) i (by omega) h.symm
        have pr := splice_p_right f.v f.w I J (B₁ - J) κ hi₀ hL hκ hmJ ap ⟨t1, t2⟩
        have dr := splice_D_right f.v f.w I J (B₁ - J) κ hi₀ hL hκ hmJ ap ⟨t1, t2⟩
        let F := spliceFork f.v f.w I J (B₁ - J) κ hi₀ hL hκ hmJ ap ⟨t1, t2⟩ g hin (by omega) f.base_v
          (fun j hj => f.base_w (J + j) (by omega) (by omega))
        have T : F.Target := by
          refine ⟨f.target_v, fun i hi => ?_⟩
          change advance g ((splice f.v f.w I J (B₁ - J) κ hi₀ hL hκ hmJ ap ⟨t1, t2⟩).p i) ≤ advance g (f.v.p n₁)
          rcases Nat.lt_or_ge i (I + 1) with h | h
          · rw [splice_p_left f.v f.w I J (B₁ - J) κ hi₀ hL hκ hmJ ap ⟨t1, t2⟩ (by omega : i ≤ I + 1)]
            exact f.target_v i (by omega)
          · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
            rw [pr]
            exact (f.behind (J + j) (by omega) (by omega)).le
        have dB : F.w.D (I + (B₁ - J)) = f.w.D (B₁ - 1) + κ := by
          have e1 : I + (B₁ - J) = I + 1 + (B₁ - J - 1) := by omega
          have e2 : J + (B₁ - J - 1) = B₁ - 1 := by omega
          exact (congrArg F.w.D e1).trans ((dr (B₁ - J - 1)).trans (by rw [e2]))
        have d0 : F.w.D (I + 1) = f.w.D J + κ := dr 0
        have pE : F.w.p (I + 1 + (B₁ - J)) = f.w.p B₁ := by
          have e2 : J + (B₁ - J) = B₁ := by omega
          exact (pr (B₁ - J)).trans (congrArg f.w.p e2)
        have tt := f.rightN (B₁ - 1) (by omega) (by omega)
        rw [show B₁ - 1 + 1 = B₁ by omega] at tt
        refine F.return_side T (A := A₁) (B := I + (B₁ - J)) (by omega) (by omega) (e := f.w.D B₁ + κ) ?_ ?_ ?_ ?_
        · rw [pE, u_add _ _ hκ, ← f.w.step B₁ (by omega)]
          exact hm.symm
        · rw [dB]; omega
        · intro i j a1 a2 a3 a4 h
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : I + 1 ≤ j)
          have h : f.v.p i = (splice f.v f.w I J (B₁ - J) κ hi₀ hL hκ hmJ ap ⟨t1, t2⟩).p (I + 1 + m) := h
          rw [pr] at h
          exact free (J + m) (by omega) (by omega) i a2 h.symm
        · unfold Fork.Side
          rw [d0]
          exact hs
    rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  · -- the contact before is older
    have ne : f.v.D (I + 1) ≠ f.w.D J + κ := by
      intro h
      have e := f.next_of_same hin (by omega) hmJ (by omega)
      rcases Nat.eq_or_lt_of_le hle with h' | h'
      · subst h'
        have := f.v.index_eq (by omega) (by omega) (hm.symm.trans e)
        have hh : A₁ = I + 1 := by omega
        subst hh
        omega
      · exact free (J + 1) (by omega) (by omega) (I + 1 + 1) (by omega) e
    have hL : J + (B₁ + 1 - J) ≤ n₂ := by omega
    have ap : ∀ i j, i ≤ I → 1 ≤ j → j ≤ B₁ + 1 - J → f.v.p i ≠ f.w.p (J + j) := by
      intro i j a1 a2 a3 h
      rcases Nat.lt_or_ge B₁ (J + j) with h' | h'
      · rw [show J + j = B₁ + 1 by omega, hm] at h
        have := f.v.index_eq (by omega) (by omega) h
        omega
      · exact free (J + j) (by omega) h' i (by omega) h.symm
    have pr := splice_p_right f.v f.w I J (B₁ + 1 - J) κ hi₀ hL hκ hmJ ap ⟨t1, t2⟩
    have dr := splice_D_right f.v f.w I J (B₁ + 1 - J) κ hi₀ hL hκ hmJ ap ⟨t1, t2⟩
    let F := spliceFork f.v f.w I J (B₁ + 1 - J) κ hi₀ hL hκ hmJ ap ⟨t1, t2⟩ g hin (by omega) f.base_v
      (fun j hj => f.base_w (J + j) (by omega) (by omega))
    have T : F.Target := by
      refine ⟨f.target_v, fun i hi => ?_⟩
      change advance g ((splice f.v f.w I J (B₁ + 1 - J) κ hi₀ hL hκ hmJ ap ⟨t1, t2⟩).p i) ≤ advance g (f.v.p n₁)
      rcases Nat.lt_or_ge i (I + 1) with h | h
      · rw [splice_p_left f.v f.w I J (B₁ + 1 - J) κ hi₀ hL hκ hmJ ap ⟨t1, t2⟩ (by omega : i ≤ I + 1)]
        exact f.target_v i (by omega)
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [pr]
        exact (f.behind (J + j) (by omega) (by omega)).le
    have dB : F.w.D (I + 1 + (B₁ - J)) = f.w.D B₁ + κ := by
      have e2 : J + (B₁ - J) = B₁ := by omega
      exact (dr (B₁ - J)).trans (by rw [e2])
    have d0 : F.w.D (I + 1) = f.w.D J + κ := dr 0
    have pE : F.w.p (I + 1 + (B₁ - J) + 1) = f.v.p (A₁ + 1) := by
      have e1 : I + 1 + (B₁ - J) + 1 = I + 1 + (B₁ + 1 - J) := by omega
      have e2 : J + (B₁ + 1 - J) = B₁ + 1 := by omega
      exact (congrArg F.w.p e1).trans ((pr (B₁ + 1 - J)).trans ((congrArg f.w.p e2).trans hm))
    obtain ⟨c1, c2, c3⟩ := F.first_contact T (a := A₁) (b := I + 1 + (B₁ - J)) (by omega) (by omega) (by omega) (by omega) pE (by
      intro i j a1 a2 a3 a4 h
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : I + 1 ≤ j)
      have h : f.v.p i = (splice f.v f.w I J (B₁ + 1 - J) κ hi₀ hL hκ hmJ ap ⟨t1, t2⟩).p (I + 1 + m) := h
      rw [pr] at h
      exact free (J + m) (by omega) (by omega) i a2 h.symm) (by rw [d0]; exact ne)
    rw [d0, dB] at c1 c2
    rw [dB] at c3
    have c1 : f.v.D (I + 1) < f.w.D J + κ → 1 ≤ f.v.D A₁ - (f.w.D B₁ + κ) ∧ f.v.D A₁ - (f.w.D B₁ + κ) ≤ 5 := c1
    have c2 : f.w.D J + κ < f.v.D (I + 1) → 1 ≤ f.w.D B₁ + κ - f.v.D A₁ ∧ f.w.D B₁ + κ - f.v.D A₁ ≤ 5 := c2
    have c3 : -2 ≤ f.v.D (A₁ + 1) - (f.w.D B₁ + κ) ∧ f.v.D (A₁ + 1) - (f.w.D B₁ + κ) ≤ 2 := c3 (by omega)
    have left : f.v.D (I + 1) < f.w.D J + κ := by
      rcases lt_or_gt_of_ne ne with h | h
      · exact h
      · have := c2 h
        omega
    have := c1 left
    exact ⟨I, J, by omega, hJy, hle, hmJ, free, by omega, by omega⟩

/-- going back from a common step of `N` and `F` -/
theorem backward : ∀ B, y ≤ B → ∀ A, o ≤ A → A ≤ C → B < n₂ → f.w.p (B + 1) = f.v.p (A + 1) → f.w.p B = f.v.p A →
    f.w.D B - f.δ = f.v.D A → ∀ j, y < j → j ≤ B + 1 → ∀ i, i ≤ n₁ → f.w.p j = f.v.p i → i ≤ A + 1 := by
  have hC := f.C_lt
  intro B
  induction B using Nat.strong_induction_on with
  | _ B ih =>
    intro hyB A hoA hAC hBn hm hm0 hE j hj1 hj2 i hi hji
    rcases Nat.eq_or_lt_of_le hyB with h | hlt
    · obtain rfl : j = B + 1 := by omega
      exact (f.v.index_eq hi (by omega) (hji.symm.trans hm)).le
    · have hAo : o < A := by
        by_contra h
        exact f.avoid A B (by omega) hlt (by omega) hm0.symm
      obtain ⟨B₁, rfl⟩ : ∃ B₁, B = B₁ + 1 := ⟨B - 1, by omega⟩
      obtain ⟨A₁, rfl⟩ : ∃ A₁, A = A₁ + 1 := ⟨A - 1, by omega⟩
      have r1 := f.rightN B₁ (by omega) (by omega)
      have r2 := f.rightF A₁ (by omega) (by omega)
      rcases Nat.eq_or_lt_of_le hj2 with h | hj3
      · rw [h] at hji
        exact (f.v.index_eq hi (by omega) (hji.symm.trans hm)).le
      by_cases hs : f.w.D B₁ - f.δ = f.v.D A₁
      · have q := f.common_before (by omega) (by omega) hm0 hs
        have := ih B₁ (by omega) (by omega) A₁ (by omega) (by omega) (by omega) hm0 q hs j hj1 (by omega) i hi hji
        omega
      · rcases lt_or_gt_of_ne hs with h | h
        · obtain ⟨I, J, a1, a2, a3, a4, a5, a6, a7⟩ :=
            f.contact_before (by omega : o ≤ A₁) hAC (by omega : y ≤ B₁) (by omega) hm0 (by omega) (by omega)
          rcases Nat.eq_or_lt_of_le (by omega : j ≤ B₁ + 1) with h' | h'
          · rw [h'] at hji
            have := f.v.index_eq hi (by omega) (hji.symm.trans hm0)
            omega
          · rcases Nat.lt_or_ge J j with h'' | h''
            · exact absurd hji (a5 j h'' (by omega) i hi)
            · -- `j ≤ J`, so `y < J`, and `N` arrives at `w.p J` together with `F`
              have hoI : o < I + 1 := by
                by_contra h3
                exact f.avoid (I + 1) J (by omega) (by omega) (by omega) a4.symm
              obtain ⟨J₁, rfl⟩ : ∃ J₁, J = J₁ + 1 := ⟨J - 1, by omega⟩
              have r3 := f.rightN J₁ (by omega) (by omega)
              have r4 := f.rightF I (by omega) (by omega)
              have hs' : f.w.D J₁ - f.δ = f.v.D I := by
                by_contra h3
                exact f.not_from_the_right (by omega : o ≤ I) (by omega) (by omega : y ≤ J₁) (by omega) a4 (by omega) (by omega)
              have q := f.common_before (by omega) (by omega) a4 hs'
              have := ih J₁ (by omega) (by omega) I (by omega) (by omega) (by omega) a4 q hs' j hj1 h'' i hi hji
              omega
        · exfalso
          exact f.not_from_the_right (by omega : o ≤ A₁) (by omega) (by omega : y ≤ B₁) (by omega) hm0 h (by omega)

/-- **Lemma 8.2 (nodes).**  Every node of `N` behind its last node on the chain that lies on `Γ` is a node of `F` up to `c_j`: `N` does not meet the rest of `F`. -/
theorem no_meeting_behind : ∀ j, y < j → j ≤ n₂ → ∀ i, i ≤ n₁ → f.w.p j = f.v.p i → o < i ∧ i ≤ C + 1 := by
  intro j h1 h2 i h3 h4
  have hy := f.y_lt
  obtain ⟨B, rfl⟩ : ∃ B, n₂ = B + 1 := ⟨n₂ - 1, by omega⟩
  obtain ⟨j1, j2, j3⟩ := f.join B rfl
  refine ⟨?_, f.backward B (by omega) C f.o_le le_rfl (by omega) j1 j2 j3 j h1 h2 i h3 h4⟩
  by_contra h
  exact f.avoid i j (by omega) h1 h2 h4.symm

end JoiningPlan

end KagomeFront
