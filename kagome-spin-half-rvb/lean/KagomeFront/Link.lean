/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Paths
import KagomeFront.Joined
import KagomeFront.Side

/-! # Every plan that passes the test of the programs satisfies the hypotheses of Lemmas 7.2 and 8.2, for every chain

`Γ` is any path: base path, chain `C` from `p a` to the front `p o = (0,0)`, old plan.  The old plan begins with the known rays `F` and goes on in any way with right corners only.
`N` is a plan that passes the test `Fits` with this `F`.  It starts at a node of the chain, or straight on at a tip.  `N` may meet the chain; `s` is its last contact.
Result: from there on `N` satisfies all hypotheses of Lemma 8.2 (`last = false`) or of Lemma 7.2 (`last = true`), and so their conclusions hold. -/

namespace KagomeFront

/-- base path, chain and old plan -/
structure Setting (n₁ a o : ℕ) (g : ℤ) (F : List ℤ) where
  Γ : Walk n₁
  /-- the base path has at least one step -/
  a_pos : 1 ≤ a
  a_le : a ≤ o
  /-- the front -/
  front : Γ.p o = (0, 0)
  /-- the old plan begins with the rays `F` -/
  known : ∀ t, t < F.length → Γ.D (o + t) = F.getD t 0
  fits_in : o + F.length ≤ n₁
  posF : 0 < F.length
  rightF : ∀ k, o ≤ k → k + 1 < n₁ → Γ.D (k + 1) = Γ.D k ∨ Γ.D (k + 1) = Γ.D k - 1
  base : ∀ i, i ≤ n₁ → advance g (Γ.p 0) ≤ advance g (Γ.p i)
  target : ∀ i, i ≤ n₁ → advance g (Γ.p i) ≤ advance g (Γ.p n₁)

/-- a new plan with the nodes `node Q ds 0, 1, ...` that starts at a node of the chain, and what is asked of it in the setting -/
structure NewPlan {n₁ a o : ℕ} {g : ℤ} {F : List ℤ} (S : Setting n₁ a o g F) (Q : ℤ × ℤ) (ds : List ℤ) : Prop where
  pos : 0 < ds.length
  start : ∃ i, a ≤ i ∧ i ≤ o ∧ S.Γ.p i = Q
  right : ∀ t, t + 1 < ds.length → ds.getD (t + 1) 0 = ds.getD t 0 ∨ ds.getD (t + 1) 0 = ds.getD t 0 - 1
  /-- simple, except that its first nodes may be met again on the chain -/
  simple : ∀ s t, s < t → t ≤ ds.length → node Q ds s = node Q ds t → ∃ i, i ≤ o ∧ S.Γ.p i = node Q ds t
  /-- the base path is not met, and no node is behind its beginning -/
  clear : ∀ t, t ≤ ds.length → (∀ i, i < a → S.Γ.p i ≠ node Q ds t) ∧ advance g (S.Γ.p 0) ≤ advance g (node Q ds t)
  beta : ∀ s t, s < ds.length → t < F.length → ds.getD s 0 = F.getD t 0 →
    advance (F.getD t 0 + 2) (node (0, 0) F t) ≤ advance (F.getD t 0 + 2) (node Q ds s)
  gamma : ∀ s t, s < ds.length → t ≤ F.length → F.getD 0 0 < ds.getD s 0 → node Q ds (s + 1) ≠ node (0, 0) F t

namespace Setting

variable {n₁ a o : ℕ} {g : ℤ} {F : List ℤ} (S : Setting n₁ a o g F)

theorem node_F (t : ℕ) (h : t ≤ F.length) : S.Γ.p (o + t) = node (0, 0) F t := by
  induction t with
  | zero => simpa using S.front
  | succ t ih =>
    have := S.fits_in
    rw [show o + (t + 1) = o + t + 1 by omega, S.Γ.step _ (by omega), ih (by omega), node_succ F _ t (by omega), S.known t (by omega)]

/-- the last contact -/
theorem last_contact {Q : ℤ × ℤ} {ds : List ℤ} (N : NewPlan S Q ds) :
    ∃ s i, s ≤ ds.length ∧ a ≤ i ∧ i ≤ o ∧ S.Γ.p i = node Q ds s ∧ ∀ t, s < t → t ≤ ds.length → ∀ i, i ≤ o → S.Γ.p i ≠ node Q ds t := by
  classical
  let C : ℕ → Prop := fun s => ∃ i, i ≤ o ∧ S.Γ.p i = node Q ds s
  have h0 : C 0 := by
    obtain ⟨i, h1, h2, h3⟩ := N.start
    exact ⟨i, h2, by simpa using h3⟩
  obtain ⟨i, h1, h2⟩ : C (Nat.findGreatest C ds.length) := Nat.findGreatest_spec (Nat.zero_le _) h0
  refine ⟨Nat.findGreatest C ds.length, i, Nat.findGreatest_le _, ?_, h1, h2, fun t h3 h4 i' h5 h6 => Nat.findGreatest_is_greatest h3 h4 ⟨i', h5, h6⟩⟩
  by_contra h
  exact (N.clear _ (Nat.findGreatest_le _)).1 i (by omega) h2

/-- the chain up to the last contact and then the new plan, as one walk with counted directions -/
theorem glue {Q : ℤ × ℤ} {ds : List ℤ} (N : NewPlan S Q ds) {s A : ℕ} (hs : s < ds.length) (hA : A + 1 ≤ o) (meet : S.Γ.p (A + 1) = node Q ds s)
    (apart : ∀ t, s < t → t ≤ ds.length → ∀ i, i ≤ o → S.Γ.p i ≠ node Q ds t) :
    ∃ (w : Walk (A + 1 + (ds.length - s))) (κ : ℤ), κ % 6 = 0 ∧ (∀ i, i ≤ A + 1 → w.p i = S.Γ.p i) ∧ (∀ i, i < A + 1 → w.D i = S.Γ.D i) ∧
      (∀ j, w.p (A + 1 + j) = node Q ds (s + j)) ∧ (∀ j, w.D (A + 1 + j) = ds.getD (s + j) 0 + κ) := by
  have hn := S.fits_in
  let M : Walk (ds.length - s) :=
    { p := fun j => node Q ds (s + j)
      D := fun j => ds.getD (s + j) 0
      step := fun j hj => node_succ ds Q (s + j) (by omega)
      simple := fun i j hij hj h => by
        obtain ⟨k, k1, k2⟩ := N.simple (s + i) (s + j) (by omega) (by omega) h
        exact apart (s + j) (by omega) (by omega) k k1 k2
      turn := fun j hj => by
        have := N.right (s + j) (by omega)
        rw [show s + (j + 1) = s + j + 1 by omega]
        omega }
  have h3 : (ds.getD s 0 - S.Γ.D A) % 6 ≠ 3 := by
    intro h
    have e := u_opp (P := S.Γ.p A) h
    rw [← S.Γ.step A (by omega), meet, ← node_succ ds Q s hs] at e
    exact apart (s + 1) (by omega) (by omega) A (by omega) e.symm
  obtain ⟨κ, k1, k2, k3⟩ := exists_count _ _ h3
  have m0 : M.p 0 = S.Γ.p (A + 1) := by change node Q ds (s + 0) = _; rw [meet]; rfl
  have ap : ∀ i j, i ≤ A → 1 ≤ j → j ≤ ds.length - s → S.Γ.p i ≠ M.p (0 + j) := by
    intro i j h1 h2 h4
    rw [show 0 + j = j by omega]
    exact apart (s + j) (by omega) (by omega) i (by omega)
  have tu : -2 ≤ M.D 0 + κ - S.Γ.D A ∧ M.D 0 + κ - S.Γ.D A ≤ 2 := ⟨k2, k3⟩
  refine ⟨splice S.Γ M A 0 (ds.length - s) κ (by omega) (by omega) k1 m0 ap tu, κ, k1, fun i hi => splice_p_left _ _ _ _ _ _ _ _ _ _ _ _ hi,
    fun i hi => splice_D_left _ _ _ _ _ _ _ _ _ _ _ _ hi, fun j => ?_, fun j => ?_⟩
  · rw [splice_p_right]; change node Q ds (s + (0 + j)) = _; rw [show 0 + j = j by omega]
  · rw [splice_D_right]; change ds.getD (s + (0 + j)) 0 + κ = _; rw [show 0 + j = j by omega]

/-- **Lemma 8.2 for every new plan that joins `F` at the end of its known rays.**  -/
theorem joins {Q : ℤ × ℤ} {ds : List ℤ} (N : NewPlan S Q ds) (more : o + F.length < n₁)
    (arrive : node Q ds ds.length = node (0, 0) F F.length) (same : ds.getD (ds.length - 1) 0 = F.getD (F.length - 1) 0)
    (behind : ∀ t, t ≤ ds.length → advance g (node Q ds t) < advance g (S.Γ.p n₁)) :
    ∃ s A, s < ds.length ∧ a ≤ A + 1 ∧ A + 1 ≤ o ∧ S.Γ.p (A + 1) = node Q ds s ∧
      ∃ f : JoiningPlan g n₁ (A + 1 + (ds.length - s)) (A + 1) o (o + F.length - 1), f.v = S.Γ ∧ f.δ = 0 ∧
        (∀ j, f.w.p (A + 1 + j) = node Q ds (s + j)) ∧ (∀ j, f.w.D (A + 1 + j) = ds.getD (s + j) 0) ∧ (∀ i, i < A + 1 → f.w.D i = S.Γ.D i) := by
  have hF := S.posF
  have hn := S.fits_in
  obtain ⟨s, i, h1, h2, h3, h4, h5⟩ := S.last_contact N
  have ha := S.a_pos
  obtain ⟨A, rfl⟩ : ∃ A, i = A + 1 := ⟨i - 1, by omega⟩
  have hs : s < ds.length := by
    rcases Nat.lt_or_ge s ds.length with h | h
    · exact h
    · obtain rfl : s = ds.length := by omega
      rw [arrive, ← S.node_F _ le_rfl] at h4
      have := S.Γ.index_eq (by omega) (by omega) h4
      omega
  obtain ⟨w, κ, k1, w1, w2, w3, w4⟩ := S.glue N hs h3 h4 h5
  have C1 : o + F.length - 1 + 1 = o + F.length := by omega
  let f : JoiningPlan g n₁ (A + 1 + (ds.length - s)) (A + 1) o (o + F.length - 1) :=
    { v := S.Γ
      w := w
      δ := κ
      δ_turns := k1
      pos := by omega
      y_le := h3
      o_le := by omega
      C_lt := by omega
      y_lt := by omega
      rightF := S.rightF
      rightN := by
        intro k a1 a2
        obtain ⟨j, rfl⟩ : ∃ j, k = A + 1 + j := ⟨k - (A + 1), by omega⟩
        have := N.right (s + j) (by omega)
        rw [show A + 1 + j + 1 = A + 1 + (j + 1) by omega, w4, w4, show s + (j + 1) = s + j + 1 by omega]
        omega
      start := by rw [w1 _ le_rfl]
      avoid := by
        intro i j a1 a2 a3
        obtain ⟨j, rfl⟩ : ∃ j', j = A + 1 + j' := ⟨j - (A + 1), by omega⟩
        rw [w3]
        exact h5 (s + j) (by omega) (by omega) i a1
      base_v := S.base
      base_w := by
        intro j a1 a2
        obtain ⟨j, rfl⟩ : ∃ j', j = A + 1 + j' := ⟨j - (A + 1), by omega⟩
        rw [w3]
        exact (N.clear (s + j) (by omega)).2
      target_v := S.target
      behind := by
        intro j a1 a2
        obtain ⟨j, rfl⟩ : ∃ j', j = A + 1 + j' := ⟨j - (A + 1), by omega⟩
        rw [w3]
        exact behind (s + j) (by omega)
      join := by
        intro j hj
        obtain ⟨j, rfl⟩ : ∃ j', j = A + 1 + j' := ⟨j - (A + 1), by omega⟩
        have e1 : s + j + 1 = ds.length := by omega
        have e2 : S.Γ.p (o + F.length - 1 + 1) = node (0, 0) F F.length := by rw [C1, S.node_F _ le_rfl]
        have e3 : S.Γ.D (o + F.length - 1) = F.getD (F.length - 1) 0 := by
          rw [show o + F.length - 1 = o + (F.length - 1) by omega, S.known _ (by omega)]
        have e4 : ds.getD (s + j) 0 = F.getD (F.length - 1) 0 := by rw [← same]; congr 1; omega
        have e5 : node Q ds (s + j + 1) = S.Γ.p (o + F.length - 1 + 1) := by rw [e1, arrive, e2]
        refine ⟨?_, ?_, ?_⟩
        · rw [show A + 1 + j + 1 = A + 1 + (j + 1) by omega, w3, show s + (j + 1) = s + j + 1 by omega, e5]
        · rw [w3]
          have a1 := node_succ ds Q (s + j) (by omega)
          have a2 := S.Γ.step (o + F.length - 1) (by omega)
          rw [a1, a2, e3, e4] at e5
          exact add_right_cancel e5
        · rw [w4, e4, e3]; omega
      beta := by
        intro j k a1 a2 a3 a4 a5
        obtain ⟨j, rfl⟩ : ∃ j', j = A + 1 + j' := ⟨j - (A + 1), by omega⟩
        obtain ⟨t, rfl⟩ : ∃ t, k = o + t := ⟨k - o, by omega⟩
        rw [w4, S.known t (by omega)] at a5
        rw [S.known t (by omega), S.node_F t (by omega), w3]
        exact N.beta (s + j) t (by omega) (by omega) (by omega)
      gamma := by
        intro j k a1 a2 a3 a4 a5
        obtain ⟨j, rfl⟩ : ∃ j', j = A + 1 + j' := ⟨j - (A + 1), by omega⟩
        obtain ⟨t, rfl⟩ : ∃ t, k = o + t := ⟨k - o, by omega⟩
        have e := S.known 0 hF
        rw [show o + 0 = o by omega] at e
        rw [w4, e] at a5
        rw [show A + 1 + j + 1 = A + 1 + (j + 1) by omega, w3, S.node_F t (by omega), show s + (j + 1) = s + j + 1 by omega]
        exact N.gamma (s + j) t (by omega) (by omega) (by omega) }
  have δ0 : f.δ = 0 := by
    refine f.counted_is_assigned (Y := A) rfl ?_
    have t := w.turn A (by omega)
    rw [w2 A (by omega)] at t
    exact t
  have κ0 : κ = 0 := δ0
  refine ⟨s, A, hs, h2, h3, h4, f, rfl, δ0, w3, fun j => ?_, w2⟩
  have := w4 j
  rw [κ0, add_zero] at this
  exact this

/-- **Lemma 7.2 for every new plan that ends on the target line** at the end of the known rays. -/
theorem ends {Q : ℤ × ℤ} {ds : List ℤ} (N : NewPlan S Q ds) (all : o + F.length = n₁)
    (hg : F.getD (F.length - 1) 0 = g) (same : ds.getD (ds.length - 1) 0 = g)
    (arrive : advance g (node Q ds ds.length) = advance g (node (0, 0) F F.length))
    (only_end : ∀ t, t < ds.length → advance g (node Q ds t) < advance g (node Q ds ds.length))
    (chain_behind : ∀ i, i ≤ o → advance g (S.Γ.p i) < advance g (S.Γ.p n₁)) :
    ∃ s A, s < ds.length ∧ a ≤ A + 1 ∧ A + 1 ≤ o ∧ S.Γ.p (A + 1) = node Q ds s ∧
      ∃ f : VirtualPlan g n₁ (A + 1 + (ds.length - s)) (A + 1) o, f.v = S.Γ ∧ f.RightN ∧
        (∀ j, f.w.p (A + 1 + j) = node Q ds (s + j)) ∧ (∀ j, f.w.D (A + 1 + j) = ds.getD (s + j) 0) := by
  have hF := S.posF
  have hN := N.pos
  obtain ⟨s, i, h1, h2, h3, h4, h5⟩ := S.last_contact N
  have ha := S.a_pos
  obtain ⟨A, rfl⟩ : ∃ A, i = A + 1 := ⟨i - 1, by omega⟩
  have eT : node (0, 0) F F.length = S.Γ.p n₁ := by rw [← S.node_F _ le_rfl, all]
  have hs : s < ds.length := by
    rcases Nat.lt_or_ge s ds.length with h | h
    · exact h
    · obtain rfl : s = ds.length := by omega
      have := chain_behind _ h3
      rw [h4, arrive, eT] at this
      omega
  obtain ⟨w, κ, k1, w1, w2, w3, w4⟩ := S.glue N hs h3 h4 h5
  have wend : w.p (A + 1 + (ds.length - s)) = node Q ds ds.length := by rw [w3]; congr 1; omega
  have low : ∀ i, i ≤ A + 1 + (ds.length - s) → advance g (w.p 0) ≤ advance g (w.p i) := by
    intro i hi
    rw [w1 0 (by omega)]
    rcases Nat.lt_or_ge i (A + 1) with h | h
    · rw [w1 i (by omega)]; exact S.base i (by omega)
    · obtain ⟨j, rfl⟩ : ∃ j', i = A + 1 + j' := ⟨i - (A + 1), by omega⟩
      rw [w3]; exact (N.clear (s + j) (by omega)).2
  have lt : ∀ i, i < A + 1 + (ds.length - s) → advance g (w.p i) < advance g (w.p (A + 1 + (ds.length - s))) := by
    intro i hi
    rw [wend]
    rcases Nat.lt_or_ge i (A + 1) with h | h
    · rw [w1 i (by omega), arrive, eT]; exact chain_behind i (by omega)
    · obtain ⟨j, rfl⟩ : ∃ j', i = A + 1 + j' := ⟨i - (A + 1), by omega⟩
      rw [w3]; exact only_end (s + j) (by omega)
  have κ0 : κ = 0 := by
    have t1 := S.Γ.same_turn g (a := 0) (b := n₁) (by omega) le_rfl (fun i _ h => S.base i (by omega)) (fun i _ h => S.target i (by omega))
    have t2 := w.same_turn g (a := 0) (b := A + 1 + (ds.length - s)) (by omega) le_rfl (fun i _ h => low i (by omega)) (fun i _ h => (lt i (by omega)).le)
    have e1 : S.Γ.D (n₁ - 1) = g := by
      rw [show n₁ - 1 = o + (F.length - 1) by omega]; exact (S.known _ (by omega)).trans hg
    have e2 : w.D (A + 1 + (ds.length - s) - 1) = g + κ := by
      rw [show A + 1 + (ds.length - s) - 1 = A + 1 + (ds.length - s - 1) by omega, w4, ← same]
      congr 2; omega
    rw [e1] at t1
    rw [e2, w2 0 (by omega)] at t2
    omega
  subst κ0
  refine ⟨s, A, hs, h2, h3, h4, ⟨⟨S.Γ, w, by omega, by omega, by omega, w1, w2, S.base, low⟩, h3, by omega, ⟨S.target, fun i hi => ?_⟩, ?_, S.rightF, ?_, ?_, ?_, lt, ?_, ?_⟩,
    rfl, ?_, w3, fun j => by have := w4 j; simpa using this⟩
  · change advance g (w.p i) ≤ advance g (S.Γ.p n₁)
    rw [← eT, ← arrive, ← wend]
    rcases Nat.eq_or_lt_of_le hi with h | h
    · rw [h]
    · exact (lt i h).le
  · change advance g (w.p _) = advance g (S.Γ.p n₁)
    rw [wend, arrive, eT]
  · intro k hk
    change S.Γ.D k = g
    rw [show k = o + (F.length - 1) by omega]; exact (S.known _ (by omega)).trans hg
  · intro k hk
    change (w.D k - g) % 6 = 0
    rw [show k = A + 1 + (ds.length - s - 1) by omega, w4, ← same, show s + (ds.length - s - 1) = ds.length - 1 by omega]
    omega
  · intro i j a1 a2 a3
    change S.Γ.p i ≠ w.p j
    obtain ⟨j, rfl⟩ : ∃ j', j = A + 1 + j' := ⟨j - (A + 1), by omega⟩
    rw [w3]
    exact h5 (s + j) (by omega) (by omega) i a1
  · intro j k a1 a2 a3 a4 a5
    change w.D j = S.Γ.D k at a5
    change advance (S.Γ.D k + 2) (S.Γ.p k) ≤ advance (S.Γ.D k + 2) (w.p j)
    obtain ⟨j, rfl⟩ : ∃ j', j = A + 1 + j' := ⟨j - (A + 1), by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t, k = o + t := ⟨k - o, by omega⟩
    rw [w4, S.known t (by omega)] at a5
    rw [S.known t (by omega), S.node_F t (by omega), w3]
    exact N.beta (s + j) t (by omega) (by omega) (by omega)
  · intro j k a1 a2 a3 a4 a5
    change S.Γ.D o < w.D j at a5
    change w.p (j + 1) ≠ S.Γ.p k
    obtain ⟨j, rfl⟩ : ∃ j', j = A + 1 + j' := ⟨j - (A + 1), by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t, k = o + t := ⟨k - o, by omega⟩
    have e := S.known 0 hF
    rw [show o + 0 = o by omega] at e
    rw [w4, e] at a5
    rw [show A + 1 + j + 1 = A + 1 + (j + 1) by omega, w3, S.node_F t (by omega), show s + (j + 1) = s + j + 1 by omega]
    exact N.gamma (s + j) t (by omega) (by omega) (by omega)
  · intro k a1 a2
    change w.D (k + 1) = w.D k ∨ w.D (k + 1) = w.D k - 1
    obtain ⟨j, rfl⟩ : ∃ j, k = A + 1 + j := ⟨k - (A + 1), by omega⟩
    have := N.right (s + j) (by omega)
    rw [show A + 1 + j + 1 = A + 1 + (j + 1) by omega, w4, w4, show s + (j + 1) = s + j + 1 by omega]
    omega

/-! ## Plans that pass the test -/

/-- a plan that starts at a node of the chain -/
theorem start_left {last : Bool} {P : ℤ × ℤ} {N : List ℤ} (h : Fits last F P N) (start : ∃ i, a ≤ i ∧ i ≤ o ∧ S.Γ.p i = P)
    (clear : ∀ t, t ≤ N.length → (∀ i, i < a → S.Γ.p i ≠ node P N t) ∧ advance g (S.Γ.p 0) ≤ advance g (node P N t)) : NewPlan S P N :=
  ⟨h.posN, start, h.rightN, fun s t a1 a2 a3 => absurd a3 (h.simple s t a1 a2), clear, h.beta, h.gamma⟩

/-- A plan that starts straight on at the tip `Z + u d` of the corner `Z` of the chain; the overshoot is counted as its first edge.  The tip is not on `Γ`. -/
theorem start_tip {last : Bool} {Z : ℤ × ℤ} {d : ℤ} {N : List ℤ} (h : Fits last F (Z + u d) N) (hd : N.getD 0 0 = d)
    (corner : ∃ i, a ≤ i ∧ i ≤ o ∧ S.Γ.p i = Z) (free : ∀ i, i ≤ n₁ → S.Γ.p i ≠ Z + u d)
    (clear : ∀ t, t ≤ N.length → (∀ i, i < a → S.Γ.p i ≠ node (Z + u d) N t) ∧ advance g (S.Γ.p 0) ≤ advance g (node (Z + u d) N t)) :
    NewPlan S Z (d :: N) := by
  have hN := h.posN
  obtain ⟨i₀, i1, i2, i3⟩ := corner
  have hn := S.fits_in
  refine ⟨by simp, ⟨i₀, i1, i2, i3⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | t) ht
    · left; simpa using hd
    · simp only [List.length_cons] at ht
      simpa using h.rightN t (by omega)
  · rintro (_ | s) (_ | t) h1 h2 h3
    · omega
    · exact ⟨i₀, i2, by rw [i3, ← h3]; simp⟩
    · omega
    · simp only [List.length_cons] at h2
      simp only [node] at h3
      exact absurd h3 (h.simple s t (by omega) (by omega))
  · rintro (_ | t) ht
    · rw [node_zero, ← i3]
      exact ⟨fun i hi e => by have := S.Γ.index_eq (by omega) (by omega) e; omega, S.base i₀ (by omega)⟩
    · simp only [List.length_cons] at ht
      simpa [node] using clear t (by omega)
  · rintro (_ | s) t hs ht e
    · have b := h.beta 0 t hN ht (by rw [hd]; simpa using e)
      simp only [List.getD_cons_zero] at e
      rw [node_zero] at b ⊢
      have e2 : advance (F.getD t 0 + 2) (Z + u d) = advance (F.getD t 0 + 2) Z := by
        have := adv_add (F.getD t 0 + 2) Z.1 Z.2 (ux d) (uy d)
        have z : adv (F.getD t 0 + 2) (ux d) (uy d) = 0 := by rw [← e]; exact (Walk.side_step_three d d).1 rfl
        rw [z, add_zero] at this
        exact this
      rwa [e2] at b
    · simp only [List.length_cons] at hs
      simp only [node, List.getD_cons_succ] at e ⊢
      exact h.beta s t (by omega) ht e
  · rintro (_ | s) t hs ht e
    · simp only [node, node_zero]
      rw [← S.node_F t ht]
      exact (free (o + t) (by omega)).symm
    · simp only [List.length_cons] at hs
      simp only [node, List.getD_cons_succ] at e ⊢
      exact h.gamma s t (by omega) ht e

end Setting

end KagomeFront
