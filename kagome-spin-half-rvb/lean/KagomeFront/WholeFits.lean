/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WholeMeet

/-! # The new plan from its last contact on, followed by the rest, fits the whole old plan

`fits_rest`: if `N` fits the beginning `F` of the old plan `F ++ X`, and from its node `v` on it stays clear of the rest `X` (nodes, overshoots, target line), then the edges of `N` behind the node `v`, followed by
`X`, are a plan that ends on the target line and fits `F ++ X`.  So `Setting.done` (Section 7) can be used for whole plans.  Nothing is said about the piece of `N` before the node `v`: it is thrown away. -/

namespace KagomeFront

theorem fits_rest {F X N : List ℤ} {P : ℤ × ℤ} {v : ℕ} {g : ℤ} (h : Fits false F P N) (hv : v < N.length) (hX : 0 < X.length)
    (rF : ∀ t, t + 1 < (F ++ X).length → (F ++ X).getD (t + 1) 0 = (F ++ X).getD t 0 ∨ (F ++ X).getD (t + 1) 0 = (F ++ X).getD t 0 - 1)
    (lastg : (F ++ X).getD ((F ++ X).length - 1) 0 = g)
    (hNX : ∀ s t, s < N.length → t < X.length → X.getD t 0 < N.getD s 0) (hFX : ∀ s t, s < F.length → t < X.length → X.getD t 0 < F.getD s 0)
    (simF : ∀ s t, s < t → t ≤ (F ++ X).length → node (0, 0) (F ++ X) s ≠ node (0, 0) (F ++ X) t)
    (tipF : ∀ s, s + 1 < (F ++ X).length → (F ++ X).getD (s + 1) 0 = (F ++ X).getD s 0 - 1 → ∀ t, t ≤ (F ++ X).length → node (0, 0) (F ++ X) t ≠ node (0, 0) (F ++ X) (s + 1) + u ((F ++ X).getD s 0))
    (off : ∀ s t, v ≤ s → s ≤ N.length → F.length < t → t ≤ (F ++ X).length → node P N s ≠ node (0, 0) (F ++ X) t)
    (tp1 : ∀ t, F.length ≤ t + 1 → t + 1 < (F ++ X).length → (F ++ X).getD (t + 1) 0 = (F ++ X).getD t 0 - 1 → ∀ s, v ≤ s → s ≤ N.length →
      node P N s ≠ node (0, 0) (F ++ X) (t + 1) + u ((F ++ X).getD t 0))
    (tp2 : ∀ s, v ≤ s → s + 1 < N.length → N.getD (s + 1) 0 = N.getD s 0 - 1 → ∀ t, F.length < t → t ≤ (F ++ X).length → node (0, 0) (F ++ X) t ≠ node P N (s + 1) + u (N.getD s 0))
    (tg : ∀ s, v ≤ s → s ≤ N.length → advance g (node P N s) < advance g (node (0, 0) (F ++ X) (F ++ X).length))
    (tgF : ∀ t, t < (F ++ X).length → advance g (node (0, 0) (F ++ X) t) < advance g (node (0, 0) (F ++ X) (F ++ X).length)) :
    Fits true (F ++ X) (node P N v) (N.drop v ++ X) := by
  have hF := h.posF
  have lG : (F ++ X).length = F.length + X.length := List.length_append
  obtain ⟨n', hn'⟩ : ∃ n', n' = N.length - v := ⟨_, rfl⟩
  have lD : (N.drop v).length = n' := by rw [List.length_drop, hn']
  have lM : (N.drop v ++ X).length = n' + X.length := by rw [List.length_append, lD]
  have d1 : ∀ t, t < n' → (N.drop v ++ X).getD t 0 = N.getD (v + t) 0 := fun t ht => by
    rw [List.getD_append _ _ _ _ (by omega)]; simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have d2 : ∀ t, (N.drop v ++ X).getD (n' + t) 0 = X.getD t 0 := fun t => by
    rw [List.getD_append_right _ _ _ _ (by omega), lD, Nat.add_sub_cancel_left]
  have g1 : ∀ t, t < F.length → (F ++ X).getD t 0 = F.getD t 0 := fun t ht => List.getD_append _ _ _ _ ht
  have g2 : ∀ t, (F ++ X).getD (F.length + t) 0 = X.getD t 0 := fun t => by rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  have q1 : ∀ t, t ≤ n' → node (node P N v) (N.drop v ++ X) t = node P N (v + t) := fun t ht => by
    rw [node_append_left _ _ _ _ (by omega)]
    have e := node_append_right (N.take v) (N.drop v) P t
    rw [List.take_append_drop, List.length_take, min_eq_left hv.le] at e
    rw [e]
    congr 1
    have e2 := node_append_left (N.take v) (N.drop v) P v (by rw [List.length_take]; omega)
    rw [List.take_append_drop] at e2; exact e2
  have g3 : ∀ t, t ≤ F.length → node (0, 0) (F ++ X) t = node (0, 0) F t := fun t ht => node_append_left _ _ _ _ ht
  have arr : node P N N.length = node (0, 0) F F.length := h.arrive rfl
  have q2 : ∀ t, node (node P N v) (N.drop v ++ X) (n' + t) = node (0, 0) (F ++ X) (F.length + t) := fun t => by
    have e := node_append_right (N.drop v) X (node P N v) t
    rw [lD] at e
    have e3 := q1 n' le_rfl
    rw [node_append_left _ _ _ _ (by omega), show v + n' = N.length by omega, arr] at e3
    rw [e, e3, node_append_right F X (0, 0) t]
  -- a node of the new path is a node of `N` or of the rest
  have cs : ∀ t, t ≤ n' + X.length → (t ≤ n' ∧ node (node P N v) (N.drop v ++ X) t = node P N (v + t)) ∨
      ∃ t', 1 ≤ t' ∧ t' ≤ X.length ∧ t = n' + t' ∧ node (node P N v) (N.drop v ++ X) t = node (0, 0) (F ++ X) (F.length + t') := fun t ht => by
    rcases le_or_gt t n' with c | c
    · exact Or.inl ⟨c, q1 t c⟩
    · obtain ⟨t', rfl⟩ : ∃ t', t = n' + t' := ⟨t - n', by omega⟩
      exact Or.inr ⟨t', by omega, by omega, rfl, q2 t'⟩
  -- edges on the rest with the same direction lie on one line
  have line : ∀ m t, F.length + t + m < (F ++ X).length → (F ++ X).getD (F.length + t + m) 0 = (F ++ X).getD (F.length + t) 0 →
      advance ((F ++ X).getD (F.length + t) 0 + 2) (node (0, 0) (F ++ X) (F.length + t + m)) = advance ((F ++ X).getD (F.length + t) 0 + 2) (node (0, 0) (F ++ X) (F.length + t)) := by
    have anti : ∀ m t, t + m < (F ++ X).length → (F ++ X).getD (t + m) 0 ≤ (F ++ X).getD t 0 := by
      intro m
      induction m with
      | zero => intro t _; exact le_rfl
      | succ m ih =>
        intro t ht
        have a1 := ih t (by omega)
        have a2 := rF (t + m) (by omega)
        rw [show t + (m + 1) = t + m + 1 by omega]; omega
    intro m
    induction m with
    | zero => intro t _ _; rfl
    | succ m ih =>
      intro t ht e
      have a1 := anti m (F.length + t) (by omega)
      have a2 := anti 1 (F.length + t + m) (by omega)
      rw [show F.length + t + (m + 1) = F.length + t + m + 1 by omega] at e ⊢
      have a3 : (F ++ X).getD (F.length + t + m) 0 = (F ++ X).getD (F.length + t) 0 := by omega
      rw [node_succ _ _ _ (by omega), advance_add, a3, (adv_unit _).2.1, ih t (by omega) a3, add_zero]
  refine ⟨by omega, by omega, rF, ?_, ?_, ?_, fun c => by simp at c, fun _ => ?_, ?_, ?_, ?_⟩
  · -- right corners
    intro t ht
    rw [lM] at ht
    rcases Nat.lt_trichotomy (t + 1) n' with c | c | c
    · rw [d1 _ c, d1 t (by omega)]; exact h.rightN (v + t) (by omega)
    · have a1 := d2 0
      rw [Nat.add_zero, ← c] at a1
      rw [a1, d1 t (by omega), show v + t = N.length - 1 by omega, h.same]
      have a2 := rF (F.length - 1) (by omega)
      rwa [show F.length - 1 + 1 = F.length + 0 by omega, g2 0, g1 _ (by omega)] at a2
    · obtain ⟨t', rfl⟩ : ∃ t', t = n' + t' := ⟨t - n', by omega⟩
      rw [Nat.add_assoc, d2, d2]
      have a2 := rF (F.length + t') (by omega)
      rwa [Nat.add_assoc, g2, g2] at a2
  · -- simple
    intro s t hst ht c
    rw [lM] at ht
    rcases cs s (by omega) with ⟨s1, s2⟩ | ⟨s', s1, s2, s3, s4⟩
    · rcases cs t ht with ⟨t1, t2⟩ | ⟨t', t1, t2, t3, t4⟩
      · rw [s2, t2] at c; exact h.simple (v + s) (v + t) (by omega) (by omega) c
      · rw [s2, t4] at c; exact off (v + s) (F.length + t') (by omega) (by omega) (by omega) (by omega) c
    · rcases cs t ht with ⟨t1, t2⟩ | ⟨t', t1, t2, t3, t4⟩
      · omega
      · rw [s4, t4] at c; exact simF (F.length + s') (F.length + t') (by omega) (by omega) c
  · -- the last direction
    rw [lM, show n' + X.length - 1 = n' + (X.length - 1) by omega, d2, lG, show F.length + X.length - 1 = F.length + (X.length - 1) by omega, g2]
  · -- the target line
    rw [lastg, lM, q2, ← lG]
    refine ⟨rfl, fun s hs => ?_⟩
    rcases cs s (by omega) with ⟨s1, s2⟩ | ⟨s', s1, s2, s3, s4⟩
    · rw [s2]; exact tg (v + s) (by omega) (by omega)
    · rw [s4]; exact tgF _ (by omega)
  · -- (β)
    intro s t hs ht e
    rw [lM] at hs
    rcases Nat.lt_or_ge s n' with c | c
    · rw [d1 s c] at e
      rcases Nat.lt_or_ge t F.length with c' | c'
      · rw [g1 t c'] at e ⊢
        rw [g3 t (by omega), q1 s (by omega)]; exact h.beta (v + s) t (by omega) c' e
      · exfalso
        obtain ⟨t', rfl⟩ : ∃ t', t = F.length + t' := ⟨t - F.length, by omega⟩
        rw [g2] at e
        have := hNX (v + s) t' (by omega) (by omega); omega
    · obtain ⟨s', rfl⟩ : ∃ s', s = n' + s' := ⟨s - n', by omega⟩
      rw [q2]
      rw [d2] at e
      rcases Nat.lt_or_ge t F.length with c' | c'
      · exfalso
        rw [g1 t c'] at e
        have := hFX t s' c' (by omega); omega
      · obtain ⟨t', rfl⟩ : ∃ t', t = F.length + t' := ⟨t - F.length, by omega⟩
        rw [← g2 s'] at e
        rcases le_total s' t' with k | k
        · obtain ⟨m, rfl⟩ : ∃ m, t' = s' + m := ⟨t' - s', by omega⟩
          rw [← Nat.add_assoc] at e ht ⊢
          rw [← e, line m s' ht e.symm]
        · obtain ⟨m, rfl⟩ : ∃ m, s' = t' + m := ⟨s' - t', by omega⟩
          rw [← Nat.add_assoc] at e ⊢
          rw [line m t' (by omega) e]
  · -- (γ)
    intro s t hs ht e c
    rw [lM] at hs
    rw [g1 0 hF] at e
    rcases Nat.lt_or_ge s n' with c1 | c1
    · rw [d1 s c1] at e
      rw [q1 (s + 1) (by omega)] at c
      rcases le_or_gt t F.length with c' | c'
      · rw [g3 t c'] at c; exact h.gamma (v + s) t (by omega) c' e c
      · exact off (v + (s + 1)) t (by omega) (by omega) c' ht c
    · obtain ⟨s', rfl⟩ : ∃ s', s = n' + s' := ⟨s - n', by omega⟩
      rw [d2] at e
      have := hFX 0 s' hF (by omega); omega
  · -- ends of the overshoots
    intro s hs e t ht c
    rw [lM] at hs ht
    rcases Nat.lt_trichotomy (s + 1) n' with c1 | c1 | c1
    · rw [d1 _ c1, d1 s (by omega)] at e
      rw [d1 s (by omega), q1 (s + 1) (by omega)] at c
      rcases cs t ht with ⟨t1, t2⟩ | ⟨t', t1, t2, t3, t4⟩
      · rw [t2] at c; exact h.tips (v + s) (by omega) e (v + t) (by omega) c
      · rw [t4] at c; exact tp2 (v + s) (by omega) (by omega) e (F.length + t') (by omega) (by omega) c
    · have a1 := d2 0
      rw [Nat.add_zero, ← c1] at a1
      have a3 := q2 0
      rw [Nat.add_zero, ← c1] at a3
      have a4 : (N.drop v ++ X).getD s 0 = (F ++ X).getD (F.length - 1) 0 := by rw [d1 s (by omega), show v + s = N.length - 1 by omega, h.same, g1 _ (by omega)]
      have e' : (F ++ X).getD (F.length - 1 + 1) 0 = (F ++ X).getD (F.length - 1) 0 - 1 := by rw [show F.length - 1 + 1 = F.length + 0 by omega, g2, ← a1, ← a4]; exact e
      rw [a3, a4, show F.length + 0 = F.length - 1 + 1 by omega] at c
      rcases cs t ht with ⟨t1, t2⟩ | ⟨t', t1, t2, t3, t4⟩
      · rw [t2] at c; exact tp1 (F.length - 1) (by omega) (by omega) e' (v + t) (by omega) (by omega) c
      · rw [t4] at c; exact tipF (F.length - 1) (by omega) e' (F.length + t') (by omega) c
    · obtain ⟨s', rfl⟩ : ∃ s', s = n' + s' := ⟨s - n', by omega⟩
      rw [Nat.add_assoc] at e c
      rw [d2, d2, ← g2, ← g2, ← Nat.add_assoc] at e
      rw [d2, q2, ← g2, ← Nat.add_assoc] at c
      rcases cs t ht with ⟨t1, t2⟩ | ⟨t', t1, t2, t3, t4⟩
      · rw [t2] at c; exact tp1 (F.length + s') (by omega) (by omega) e (v + t) (by omega) (by omega) c
      · rw [t4] at c; exact tipF (F.length + s') (by omega) e (F.length + t') (by omega) c

open Pic Cost

/-- **The new plan and the usable rest fit the whole old plan.**  `v`: the last contact of the new plan with the chain (`v = 0` if the plan starts at a tip and does not come back to the chain).  From there on
the new plan, followed by the rest of the old one, ends on the target line and fits the old plan. -/
theorem Board.join_fits {B : Board} {l : List ℕ} {r T N J₀ : ℕ} (h : B.Good l r T N J₀) {k m i y kd : ℕ} {P : ℤ × ℤ} {d : ℤ} {R : List ℕ} (k1 : 1 ≤ k) (kl : k < l.length) (hm : m ≤ B.o - B.a)
    (p : Plan ⟨false, l.take k, 0⟩ B.back m T N i y kd P d R)
    (cheap' : ((y + restCost true 0 (l.drop k) + 26 * 616177 : ℕ) : ℤ) ≤ 616177 * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a))) :
    ∃ v, v < (dirs d R).length ∧
      ((∃ A, B.a ≤ A + 1 ∧ A + 1 ≤ B.o ∧ B.turned.p (A + 1) = node P (dirs d R) v ∧
          (node P (dirs d R) (v + 1) ≠ B.turned.p (A + 1 + 1) → B.turned.D (A + 1) < (dirs d R).getD v 0 ∧ (dirs d R).getD v 0 ≤ B.turned.D A + 2)) ∨
        (v = 0 ∧ ∃ A, B.a ≤ A + 1 ∧ A + 1 ≤ B.o ∧ P = B.turned.p (A + 1) + u d ∧ (P ≠ B.turned.p (A + 1 + 1) → B.turned.D (A + 1) < d ∧ d ≤ B.turned.D A + 2))) ∧
      Fits true (dirs 0 l) (node P (dirs d R) v) ((dirs d R).drop v ++ dirs (-k) (l.drop k)) := by
  obtain ⟨S, Q, ds, hS, st, -, s, A, ⟨j1, j2, j3, j4, j5, j6, j7, j8⟩, j9⟩ := Board.join h k1 kl hm p cheap'
  have hl := h.rays
  have hL := h.lengths
  have on := B.o_lt
  have fits : Fits false (dirs 0 (l.take k)) P (dirs d R) := p.fits
  have hN := fits.posN
  have hF := fits.posF
  have ltk : (l.take k).length = k := by rw [List.length_take]; omega
  have app : dirs 0 (l.take k) ++ dirs (-k) (l.drop k) = dirs 0 l := by
    have := dirs_append (l.take k) (l.drop k) 0
    rwa [List.take_append_drop, ltk, zero_sub, eq_comm] at this
  have num := hl.1
  have lA : (dirs 0 (l.take k)).length + (dirs (-k) (l.drop k)).length = (dirs 0 l).length := by rw [← app, List.length_append]
  have hX : 0 < (dirs (-k) (l.drop k)).length := by
    have pos := lengths_pos hL
    obtain ⟨x, z, hz⟩ := List.exists_cons_of_ne_nil (show l.drop k ≠ [] by rw [← List.length_pos_iff, List.length_drop]; omega)
    have := pos.2 x (List.mem_of_mem_drop (i := k) (by rw [hz]; simp))
    rw [dirs_length, hz, List.sum_cons]; omega
  have S₀ := Board.setting hl (List.prefix_refl (dirs 0 l)) (by omega)
  have kn : ∀ t, t < (dirs 0 l).length → (dirs 0 l).getD t 0 = B.turned.D (B.o + t) := fun t ht => ((Board.setting hl (List.prefix_refl (dirs 0 l)) (by omega)).known t ht).symm
  have nF : ∀ t, t ≤ (dirs 0 l).length → node (0, 0) (dirs 0 l) t = B.turned.p (B.o + t) := fun t ht => (Board.plan_node hl ht).symm
  have rt := (Board.setting hl (List.prefix_refl (dirs 0 l)) (by omega)).rightF
  have rt : ∀ j, B.o ≤ j → j + 1 < B.n → B.turned.D (j + 1) = B.turned.D j ∨ B.turned.D (j + 1) = B.turned.D j - 1 := rt
  have tps := Board.turned_tips h.tips
  have tgt : ∀ j, j < B.n → advance B.gt (B.turned.p j) < advance B.gt (B.turned.p B.n) := fun j hj => by
    rw [Board.turned_adv, Board.turned_adv]; have := B.target j hj; omega
  rw [hS] at j4 j5 j6 j7 j8 j9
  -- the numbers in `ds` and in `dirs d R`
  obtain ⟨c, v, vN, sv, len, nn, dd, start⟩ : ∃ c v, v < (dirs d R).length ∧ s ≤ v + c ∧ ds.length = (dirs d R).length + c ∧ (∀ t, node Q ds (t + c) = node P (dirs d R) t) ∧
      (∀ t, ds.getD (t + c) 0 = (dirs d R).getD t 0) ∧ (s = v + c ∨ (v = 0 ∧ s = 0 ∧ c = 1 ∧ P = Q + u d ∧ ds.getD 0 0 = d)) := by
    rcases st with ⟨rfl, rfl, -⟩ | ⟨q1, rfl, -, -⟩
    · exact ⟨0, s, j1, le_rfl, rfl, fun t => rfl, fun t => rfl, Or.inl rfl⟩
    · have nn : ∀ t, node Q (d :: dirs d R) (t + 1) = node P (dirs d R) t := fun t => by rw [q1]; rfl
      rcases Nat.eq_zero_or_pos s with s0 | s0
      · exact ⟨1, 0, hN, by omega, rfl, nn, fun t => rfl, Or.inr ⟨rfl, s0, rfl, q1, rfl⟩⟩
      · exact ⟨1, s - 1, by rw [List.length_cons] at j1; omega, by omega, rfl, nn, fun t => rfl, Or.inl (by omega)⟩
  have low : ∀ t, t < (dirs d R).length → -(k : ℤ) < (dirs d R).getD t 0 := by
    have anti : ∀ m t, t + m < (dirs d R).length → (dirs d R).getD (t + m) 0 ≤ (dirs d R).getD t 0 := by
      intro m
      induction m with
      | zero => intro t _; exact le_rfl
      | succ m ih =>
        intro t ht
        have a1 := ih t (by omega)
        have a2 := fits.rightN (t + m) (by omega)
        rw [show t + (m + 1) = t + m + 1 by omega]; omega
    intro t ht
    have a1 := anti ((dirs d R).length - 1 - t) t (by omega)
    rw [show t + ((dirs d R).length - 1 - t) = (dirs d R).length - 1 by omega, fits.same] at a1
    have a2 := dirs_gt (l.take k) 0 ((dirs 0 (l.take k)).length - 1) (by omega)
    rw [ltk] at a2
    omega
  refine ⟨v, vN, ?_, ?_⟩
  · rcases start with e | ⟨e1, e2, e3, e4, e5⟩
    · left
      refine ⟨A, j2, j3, by rw [j4, e, nn], fun hne => ?_⟩
      rw [e, show v + c + 1 = v + 1 + c by omega, nn, dd] at j6
      exact j6 hne
    · right
      rw [e2] at j4 j6
      rw [node_zero] at j4
      refine ⟨e1, A, j2, j3, by rw [j4]; exact e4, fun hne => ?_⟩
      have n1 := nn 0
      rw [e3, node_zero] at n1
      rw [n1, e5] at j6
      exact j6 hne
  · have key := fits_rest (X := dirs (-k) (l.drop k)) (g := B.gt) fits vN hX
    rw [app] at key
    refine key (fun t ht => ?_) ?_ (fun s' t hs ht => ?_) (fun s' t hs ht => ?_) (fun s' t h1 h2 => ?_) (fun s' h1 h2 t h3 => ?_) (fun s' t h1 h2 h3 h4 => ?_) (fun t h1 h2 h3 s' h4 h5 => ?_)
      (fun s' h1 h2 h3 t h4 h5 => ?_) (fun s' h1 h2 => ?_) (fun t ht => ?_)
    · rw [kn _ ht, kn t (by omega)]; exact rt (B.o + t) (by omega) (by omega)
    · rw [kn _ (by omega)]
      change B.Γ.D _ - B.Γ.D B.o = B.g - B.Γ.D B.o
      rw [B.last _ (by omega)]
    · have a1 := low s' hs
      have a2 := dirs_le (l.drop k) (-k) t ht
      omega
    · have a1 := dirs_gt (l.take k) 0 s' hs
      have a2 := dirs_le (l.drop k) (-k) t ht
      rw [ltk] at a1; omega
    · rw [nF _ (by omega), nF _ h2]; exact B.turned.simple _ _ (by omega) (by omega)
    · rw [kn _ h1, kn s' (by omega)] at h2
      rw [nF t h3, nF _ (by omega), kn s' (by omega)]
      exact tps (B.o + s') (by omega) (by omega) h2 _ (by omega)
    · rw [nF t h4, ← nn s']
      intro z
      rcases Nat.eq_or_lt_of_le (show s ≤ s' + c by omega) with e | e
      · rw [← e, ← j4] at z; exact B.turned.simple (A + 1) (B.o + t) (by omega) (by omega) z
      · have := j5 (s' + c) e (by omega) (B.o + t) (by omega) z; omega
    · rw [kn _ h2, kn t (by omega)] at h3
      rw [nF _ (by omega), kn t (by omega), ← nn s']
      rcases Nat.eq_or_lt_of_le (show s ≤ s' + c by omega) with e | e
      · rw [← e, ← j4]; exact tps (B.o + t) (by omega) (by omega) h3 _ (by omega)
      · exact j7 (B.o + t) (by omega) (by omega) h3 (s' + c) e (by omega)
    · rw [nF t h5, ← nn (s' + 1), ← dd s', show s' + 1 + c = s' + c + 1 by omega]
      exact j8 (s' + c) (by omega) (by omega) (by rw [show s' + c + 1 = s' + 1 + c by omega, dd, dd]; exact h3) (B.o + t) (by omega) (by omega)
    · rw [nF _ le_rfl, ← nn s', show B.o + (dirs 0 l).length = B.n by omega]; exact j9 (s' + c) (by omega) (by omega)
    · rw [nF _ le_rfl, nF t (by omega), show B.o + (dirs 0 l).length = B.n by omega]; exact tgt _ (by omega)

end KagomeFront
