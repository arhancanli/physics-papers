/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LegalMotion

/-! # Lemma `left`, part (3): no node of a virtual plan lies on the right side of the old path

`Walk.join`: two walks that meet only at one node, as one walk with counted directions.  **`VirtualPlan.not_right`**: a node of the virtual plan `N` behind its last node on the chain is not on the right side of the old path, from (beta) and (gamma).
Proof in one stroke, without following the contacts one by one: a path `W` on the right side that reaches `N`, prolonged by the rest of `N`, is a simple path that leaves the old path to the RIGHT; its directions are those of `N` (`same_turn`).
Either it does not meet the old path again and ends strictly right of its end, against `end_moves_left`, or its next contact with the plan `F` comes from the right (`first_contact`), against (beta) and (gamma).
`OnRight.barrier_end`: the barrier at the last node.  `OnRight.uncarry`: the right side under a motion. -/

namespace KagomeFront

theorem Flood.take {n y m : ℕ} {P : Walk n} {g : ℤ} {q : ℤ × ℤ} {W : Walk m} (F : Flood P g y q m W) {i : ℕ} (h1 : y < i) (h2 : i ≤ m) : OnRight P g y (W.p i) :=
  ⟨i, W.take i h2, ⟨h1, F.same_p, F.same_D, F.right, rfl, fun k a b => F.off k a (by omega), fun k a => F.low k (by omega), fun k a => F.high k (by omega)⟩⟩

/-- two walks as one; the directions of the second are counted along the first -/
theorem Walk.join {m n₂ b : ℕ} (W : Walk (m + 1)) (N : Walk n₂) (hb : b ≤ n₂) (e : W.p (m + 1) = N.p b) (dis : ∀ i j, i ≤ m → b ≤ j → j ≤ n₂ → W.p i ≠ N.p j) :
    ∃ κ : ℤ, κ % 6 = 0 ∧ ∃ U : Walk (m + 1 + (n₂ - b)), (∀ i, i ≤ m + 1 → U.p i = W.p i) ∧ (∀ i, i < m + 1 → U.D i = W.D i) ∧ (∀ r, r ≤ n₂ - b → U.p (m + 1 + r) = N.p (b + r)) ∧
      ∀ r, r < n₂ - b → U.D (m + 1 + r) = N.D (b + r) + κ := by
  rcases hb.lt_or_eq with hb | hb
  · have hq : N.p (b + 1) = W.p (m + 1) + u (N.D b) := by rw [e]; exact N.step b hb
    obtain ⟨κ, k1, k2, k3⟩ := W.prolong (N.p (b + 1)) (N.D b) hq (fun i hi h => by
      rcases Nat.lt_or_ge m i with h' | h'
      · obtain rfl : i = m + 1 := by omega
        exact N.simple b (b + 1) (by omega) (by omega) (e.symm.trans h)
      · exact dis i (b + 1) h' (by omega) (by omega) h)
    refine ⟨κ, k1, ⟨fun i => if i ≤ m then W.p i else N.p (b + (i - (m + 1))), fun i => if i ≤ m then W.D i else N.D (b + (i - (m + 1))) + κ, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro i hi
      change (if i + 1 ≤ m then W.p (i + 1) else N.p (b + (i + 1 - (m + 1)))) = (if i ≤ m then W.p i else N.p (b + (i - (m + 1)))) + u (if i ≤ m then W.D i else N.D (b + (i - (m + 1))) + κ)
      rcases Nat.lt_trichotomy i m with h | h | h
      · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]; exact W.step i (by omega)
      · subst h
        rw [if_neg (by omega), if_pos le_rfl, if_pos le_rfl, show b + (i + 1 - (i + 1)) = b by omega, ← e]; exact W.step i (by omega)
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show b + (i + 1 - (m + 1)) = b + (i - (m + 1)) + 1 by omega, u_add _ _ k1]
        exact N.step _ (by omega)
    · intro i j hij hj
      change (if i ≤ m then W.p i else N.p (b + (i - (m + 1)))) ≠ (if j ≤ m then W.p j else N.p (b + (j - (m + 1))))
      by_cases hi : i ≤ m <;> by_cases hj' : j ≤ m
      · rw [if_pos hi, if_pos hj']; exact W.simple i j hij (by omega)
      · rw [if_pos hi, if_neg hj']; exact dis i _ hi (by omega) (by omega)
      · omega
      · rw [if_neg hi, if_neg hj']; exact N.simple _ _ (by omega) (by omega)
    · intro i hi
      change -2 ≤ (if i + 1 ≤ m then W.D (i + 1) else N.D (b + (i + 1 - (m + 1))) + κ) - (if i ≤ m then W.D i else N.D (b + (i - (m + 1))) + κ) ∧
        (if i + 1 ≤ m then W.D (i + 1) else N.D (b + (i + 1 - (m + 1))) + κ) - (if i ≤ m then W.D i else N.D (b + (i - (m + 1))) + κ) ≤ 2
      rcases Nat.lt_trichotomy i m with h | h | h
      · rw [if_pos (by omega), if_pos (by omega)]; exact W.turn i (by omega)
      · subst h
        rw [if_neg (by omega), if_pos le_rfl, show b + (i + 1 - (i + 1)) = b by omega]; exact ⟨k2, k3⟩
      · rw [if_neg (by omega), if_neg (by omega), show b + (i + 1 - (m + 1)) = b + (i - (m + 1)) + 1 by omega]
        have := N.turn (b + (i - (m + 1))) (by omega); omega
    · intro i hi
      change (if i ≤ m then W.p i else N.p (b + (i - (m + 1)))) = W.p i
      rcases Nat.lt_or_ge m i with h | h
      · obtain rfl : i = m + 1 := by omega
        rw [if_neg (by omega), show b + (m + 1 - (m + 1)) = b by omega, e]
      · rw [if_pos h]
    · intro i hi
      change (if i ≤ m then W.D i else N.D (b + (i - (m + 1))) + κ) = W.D i
      rw [if_pos (by omega)]
    · intro r hr
      change (if m + 1 + r ≤ m then W.p (m + 1 + r) else N.p (b + (m + 1 + r - (m + 1)))) = _
      rw [if_neg (by omega), show b + (m + 1 + r - (m + 1)) = b + r by omega]
    · intro r hr
      change (if m + 1 + r ≤ m then W.D (m + 1 + r) else N.D (b + (m + 1 + r - (m + 1))) + κ) = _
      rw [if_neg (by omega), show b + (m + 1 + r - (m + 1)) = b + r by omega]
  · refine ⟨0, by norm_num, ⟨W.p, W.D, fun i hi => W.step i (by omega), fun i j h1 h2 => W.simple i j h1 (by omega), fun i hi => W.turn i (by omega)⟩, fun _ _ => rfl, fun _ _ => rfl, fun r hr => ?_, fun r hr => by omega⟩
    obtain rfl : r = 0 := by omega
    exact e

namespace VirtualPlan

variable {g : ℤ} {n₁ n₂ y o : ℕ} (f : VirtualPlan g n₁ n₂ y o)

/-- **Lemma `left`, (3).**  Behind its last node on the chain the virtual plan has no node on the right side of the old path. -/
theorem not_right {z b : ℕ} (z1 : 1 ≤ z) (zn : z < n₁) (dis : ∀ i j, i ≤ z → y < j → j ≤ n₂ → f.v.p i ≠ f.w.p j) (yb : y < b) (bn : b ≤ n₂) : ¬ OnRight f.v g z (f.w.p b) := by
  classical
  rintro ⟨m, W, F⟩
  have ex : ∃ i, z < i ∧ i ≤ m ∧ ∃ j, y < j ∧ j ≤ n₂ ∧ W.p i = f.w.p j := ⟨m, F.lt, le_rfl, b, yb, bn, F.ends⟩
  obtain ⟨i1, i2, b0, b1, b2, eb⟩ := Nat.find_spec ex
  have mn : ∀ i, i < Nat.find ex → z < i → i ≤ m → ∀ j, y < j → j ≤ n₂ → W.p i ≠ f.w.p j := fun i h a1 a2 j a3 a4 e => Nat.find_min ex h ⟨a1, a2, j, a3, a4, e⟩
  obtain ⟨m0, hm0⟩ : ∃ m0, Nat.find ex = m0 + 1 := ⟨Nat.find ex - 1, by omega⟩
  rw [hm0] at i1 i2 eb mn
  have off0 : ∀ i j, i ≤ m0 → b0 ≤ j → j ≤ n₂ → (W.take (m0 + 1) i2).p i ≠ f.w.p j := fun i j h1 h2 h3 => by
    change W.p i ≠ _
    rcases Nat.lt_or_ge z i with h | h
    · exact mn i (by omega) h (by omega) j (by omega) h3
    · rw [F.same_p i h]; exact dis i j h (by omega) h3
  obtain ⟨κ, k0, U, U1, U2, U3, U4⟩ := (W.take (m0 + 1) i2).join f.w b2 eb off0
  have U1' : ∀ i, i ≤ m0 + 1 → U.p i = W.p i := U1
  have U2' : ∀ i, i < m0 + 1 → U.D i = W.D i := U2
  have Uend : U.p (m0 + 1 + (n₂ - b0)) = f.w.p n₂ := by rw [U3 _ le_rfl, show b0 + (n₂ - b0) = n₂ by omega]
  have lev : ∀ k, k ≤ m0 + 1 + (n₂ - b0) → advance g (f.v.p 0) ≤ advance g (U.p k) ∧ advance g (U.p k) ≤ advance g (f.v.p n₁) := fun k hk => by
    rcases Nat.lt_or_ge (m0 + 1) k with h | h
    · have e := U3 (k - (m0 + 1)) (by omega)
      rw [show m0 + 1 + (k - (m0 + 1)) = k by omega] at e
      rw [e, ← f.same_p 0 (Nat.zero_le _)]
      exact ⟨f.base_w _ (by omega), f.target.2 _ (by omega)⟩
    · rw [U1' k h]; exact ⟨F.low k (by omega), F.high k (by omega)⟩
  have e0 : U.p 0 = f.v.p 0 := by rw [U1' 0 (by omega)]; exact F.same_p 0 (by omega)
  let f' : Fork g n₁ (m0 + 1 + (n₂ - b0)) z :=
    { v := f.v, w := U, pos := z1, lt_v := zn, lt_w := by omega
      same_p := fun k hk => by rw [U1' k (by omega)]; exact F.same_p k hk
      same_D := fun k hk => by rw [U2' k (by omega)]; exact F.same_D k hk
      base_v := f.base_v
      base_w := fun k hk => by rw [e0]; exact (lev k hk).1 }
  have T : f'.Target := ⟨f.target.1, fun k hk => (lev k hk).2⟩
  have hr : f'.w.D z < f'.v.D z := by change U.D z < f.v.D z; rw [U2' z (by omega)]; exact F.right
  have κ0 : b0 < n₂ → κ = 0 := fun h => by
    have s1 := f.v.same_turn g (by omega : 0 < n₁) le_rfl (fun i _ h => f.base_v i h) (fun i _ h => f.target.1 i (by omega))
    have s2 := U.same_turn g (by omega : 0 < m0 + 1 + (n₂ - b0)) le_rfl (fun i _ h => by rw [e0]; exact (lev i h).1) (fun i _ h => by rw [Uend, f.same_target]; exact (lev i (by omega)).2)
    have u0 : U.D 0 = f.v.D 0 := by rw [U2' 0 (by omega)]; exact F.same_D 0 (by omega)
    have u1 := U4 (n₂ - b0 - 1) (by omega)
    rw [show m0 + 1 + (n₂ - b0 - 1) = m0 + 1 + (n₂ - b0) - 1 by omega, show b0 + (n₂ - b0 - 1) = n₂ - 1 by omega, f.counted_direction (by omega : n₂ - 1 + 1 = n₂)] at u1
    rw [u0, u1] at s2
    rw [f.lastF (n₁ - 1) (by omega)] at s1
    omega
  by_cases hc : ∃ j, b0 < j ∧ j ≤ n₂ ∧ ∃ i, i ≤ n₁ ∧ f.v.p i = f.w.p j
  · obtain ⟨j1, j2, i, i3, ei⟩ := Nat.find_spec hc
    have mj : ∀ j, j < Nat.find hc → b0 < j → ∀ i, i ≤ n₁ → f.v.p i ≠ f.w.p j := fun j h a1 i a3 e => Nat.find_min hc h ⟨a1, by omega, i, a3, e⟩
    obtain ⟨c, hc0⟩ : ∃ c, Nat.find hc = c + 1 := ⟨Nat.find hc - 1, by omega⟩
    rw [hc0] at j1 j2 ei mj
    have zi : z < i := by
      by_contra h
      exact dis i (c + 1) (by omega) (by omega) j2 ei
    have oi : o < i := by
      by_contra h
      exact f.last_contact i (c + 1) (by omega) (by omega) j2 ei
    obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
    have κ1 := κ0 (by omega)
    have dU : U.D (m0 + 1 + (c - b0)) = f.w.D c := by rw [U4 _ (by omega), κ1, add_zero, show b0 + (c - b0) = c by omega]
    have fc := f'.first_contact T (a := a) (b := m0 + 1 + (c - b0)) (by omega) i3 (by omega) (by omega) (by
        change U.p (m0 + 1 + (c - b0) + 1) = f.v.p (a + 1)
        rw [show m0 + 1 + (c - b0) + 1 = m0 + 1 + (c + 1 - b0) by omega, U3 _ (by omega), show b0 + (c + 1 - b0) = c + 1 by omega]; exact ei.symm)
      (fun i j a1 a2 a3 a4 => by
        change f.v.p i ≠ U.p j
        rcases Nat.lt_or_ge (m0 + 1) j with h | h
        · have e := U3 (j - (m0 + 1)) (by omega)
          rw [show m0 + 1 + (j - (m0 + 1)) = j by omega] at e
          rw [e]; exact mj _ (by omega) (by omega) i a2
        · rw [U1' j h]; exact F.off j (by omega) (by omega) i a2) hr.ne'
    have c2 : 1 ≤ U.D (m0 + 1 + (c - b0)) - f.v.D a ∧ U.D (m0 + 1 + (c - b0)) - f.v.D a ≤ 5 := fc.2.1 hr
    have c3 : a + 1 < n₁ → -2 ≤ f.v.D (a + 1) - U.D (m0 + 1 + (c - b0)) ∧ f.v.D (a + 1) - U.D (m0 + 1 + (c - b0)) ≤ 2 := fc.2.2
    rw [dU] at c2 c3
    rcases i3.lt_or_eq with h | h
    · have c3 := c3 h
      have r1 := f.rightF a (by omega) h
      have gm : f.w.D c ≤ f.v.D o := by
        by_contra h'
        exact f.gamma c (a + 1) (by omega) (by omega) (by omega) i3 (by omega) ei.symm
      obtain ⟨k, e1, e2, e3, e4⟩ := f.last_edge gm (a := a) (by omega) (by omega) (by omega)
      have sr := f.strictly_right e2 (by omega) e3 (fun l l1 l2 => by
        have x1 := e4 l l1 l2; have x2 := f.F_antitone (i := l) (j := a) (by omega) l2 (by omega); omega)
      have bt := f.beta c k (by omega) (by omega) e1 (by omega) e3.symm
      have st := advance_step' f.w (f.w.D c + 2) (i := c) (by omega)
      rw [(side_step (f.w.D c) _).1 rfl, ← ei] at st
      rw [e3] at bt
      omega
    · have hn : c + 1 = n₂ := by
        by_contra h'
        have t := f.only_end (c + 1) (by omega)
        rw [← ei, h, f.same_target] at t
        exact lt_irrefl _ t
      rw [f.counted_direction hn, f.lastF a h] at c2
      omega
  · have es : advance (g + 2) (U.p (m0 + 1 + (n₂ - b0))) < advance (g + 2) (f.v.p n₁) := (f'.ends_on_its_side T (by change advance g (U.p (m0 + 1 + (n₂ - b0))) = advance g (f.v.p n₁); rw [Uend]; exact f.same_target) (fun i j a1 a2 a3 a4 h => by
        change f.v.p i = U.p j at h
        rcases Nat.lt_or_ge (m0 + 1) j with h' | h'
        · have e := U3 (j - (m0 + 1)) (by omega)
          rw [show m0 + 1 + (j - (m0 + 1)) = j by omega] at e
          exact hc ⟨_, by omega, by omega, i, a2, h.trans e⟩
        · rw [U1' j h'] at h; exact F.off j (by omega) (by omega) i a2 h)).2 hr
    have el := f.end_moves_left
    rw [Uend] at es
    omega

end VirtualPlan

variable {n y : ℕ} {P : Walk n} {g : ℤ}

theorem adv_self' (g : ℤ) : adv g (ux g) (uy g) = 1 := by
  unfold adv
  rcases u_cases g with k | k | k | k | k | k <;> split_ifs <;> omega

/-- **The barrier at the last node.** -/
theorem OnRight.barrier_end {q : ℤ × ℤ} (h : OnRight P g y q) (hy : 1 ≤ y) (yn : y < n) (base : ∀ i, i ≤ n → advance g (P.p 0) ≤ advance g (P.p i))
    (only : ∀ i, i < n → advance g (P.p i) < advance g (P.p n)) (last : ∀ k, k + 1 = n → P.D k = g) {ε : ℤ} (hq : q = P.p n + u ε) (lo : g + 1 ≤ ε) (hi : ε ≤ g + 2) : False := by
  obtain ⟨m, W, F⟩ := h
  obtain ⟨Q, q1, q2, q3, q4, q5⟩ := extend base only last
  have top : advance g (Q.p (n + 1)) = advance g (P.p n) + 1 := by rw [Q.step n (by omega), q3, q1 n le_rfl, advance_u, adv_self']
  have R : OnRight Q g y q := by
    refine ⟨m, W, ⟨F.lt, fun i hi => ?_, fun i hi => ?_, ?_, F.ends, fun i a1 a2 j hj e => ?_, fun i hi => ?_, fun i hi => ?_⟩⟩
    · rw [F.same_p i hi, q1 i (by omega)]
    · rw [F.same_D i hi, q2 i (by omega)]
    · rw [q2 y yn]; exact F.right
    · rcases Nat.lt_or_ge n j with h | h
      · have := F.high i a2
        rw [← e, show j = n + 1 by omega, top] at this; omega
      · rw [q1 j h] at e; exact F.off i a1 a2 j h e
    · rw [q1 0 (Nat.zero_le _)]; exact F.low i hi
    · rw [top]; have := F.high i hi; omega
  have dn : Q.D (n - 1) = g := by rw [q2 _ (by omega)]; exact last _ (by omega)
  have en : n - 1 + 1 = n := by omega
  exact R.barrier hy q4 q5 (j := n - 1) (by omega) (by omega) (ε := ε) (by rw [en, q1 n le_rfl]; exact hq) (by rw [en, q3]; exact lo) (by rw [dn]; exact hi)

/-- the right side under a motion -/
theorem OnRight.uncarry {φ : ℤ × ℤ → ℤ × ℤ} {δ : ℤ} (M : Motion φ δ) {P' : Walk n} (H : Carried φ δ P P') {z : ℕ} {q' : ℤ × ℤ} (h : OnRight P' (g + δ) z q') : ∃ q, φ q = q' ∧ OnRight P g z q := by
  classical
  obtain ⟨m, W, F⟩ := h
  choose ψ hψ using M.onto
  have st : ∀ i, i < m → ψ (W.p (i + 1)) = ψ (W.p i) + u (W.D i - δ) := fun i hi => M.inj _ _ (by rw [hψ, M.step, hψ, sub_add_cancel]; exact W.step i hi)
  let V : Walk m := ⟨fun i => ψ (W.p i), fun i => W.D i - δ, st, fun i j a b e => W.simple i j a b (by
      have e : ψ (W.p i) = ψ (W.p j) := e
      have := congrArg φ e; rwa [hψ, hψ] at this), fun i hi => by
      have := W.turn i hi
      change -2 ≤ W.D (i + 1) - δ - (W.D i - δ) ∧ W.D (i + 1) - δ - (W.D i - δ) ≤ 2
      omega⟩
  refine ⟨ψ q', hψ q', m, V, ⟨F.lt, fun i hi => ?_, fun i hi => ?_, ?_, ?_, fun i i1 i2 j hj e => ?_, fun i hi => ?_, fun i hi => ?_⟩⟩
  · exact M.inj _ _ (by change φ (ψ (W.p i)) = _; rw [hψ, F.same_p i hi, H.p])
  · have := F.same_D i hi; rw [H.D] at this; change W.D i - δ = _; omega
  · have := F.right; rw [H.D] at this; change W.D z - δ < _; omega
  · change ψ (W.p m) = ψ q'; rw [F.ends]
  · exact F.off i i1 i2 j hj (by rw [H.p, show P.p j = ψ (W.p i) from e, hψ])
  · have h1 := M.adv g (ψ (W.p i)) (P.p 0); have h2 := F.low i hi
    rw [hψ, ← H.p] at h1; change advance g (P.p 0) ≤ advance g (ψ (W.p i)); omega
  · have h1 := M.adv g (P.p n) (ψ (W.p i)); have h2 := F.high i hi
    rw [hψ, ← H.p] at h1; change advance g (ψ (W.p i)) ≤ advance g (P.p n); omega

end KagomeFront

#print axioms KagomeFront.VirtualPlan.not_right
#print axioms KagomeFront.OnRight.barrier_end
#print axioms KagomeFront.OnRight.uncarry
