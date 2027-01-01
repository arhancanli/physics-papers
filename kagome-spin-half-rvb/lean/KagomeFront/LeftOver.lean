/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LeftTips

/-! # The procedure with the old right side, part 2: `Done`, the last contact is the end of an overshoot, one step.  Split of LeftSteps:  -/

namespace KagomeFront.Lf

open Cost

variable {n a o σ m y : ℕ} {P : Walk n} {g : ℤ} {w : Walk m} {Dead : ℤ × ℤ → Prop}

/-- another number of edges to spare -/
theorem Full.spare {σ' : ℕ} (F : Full P g a o Dead σ w y) (h : (m : ℤ) - y + advance g (P.p a) + σ' < advance g (P.p n)) : Full P g a o Dead σ' w y :=
  ⟨{ F.toSt with short := h }, F.alive, F.rim, F.stub, F.own⟩

/-- **The end of the procedure**: a plan that keeps the invariant, without contact, its rays, and its cost (first case: left start; second case: straight on at a tip, for every type `z` of the tip). -/
def Done {n : ℕ} (P : Walk n) (g : ℤ) (a o : ℕ) (Dead : ℤ × ℤ → Prop) (σ : ℕ) (wt : List ℕ) (c : ℕ) : Prop :=
  ∃ m', ∃ w' : Walk m', ∃ y', Full P g a o Dead σ w' y' ∧ Clean P a o w' y' ∧
    ((P.D (y' - 1) < w'.D y' ∧ ∃ b t, Strokes w' y' (w'.D y') (b :: t) ∧ (∀ q ∈ t, 2 ≤ q) ∧ plan wt 0 b t ≤ c) ∨
      (P.D (y' - 1) = w'.D y' ∧ ∃ q t, Strokes w' y' (w'.D y') ((q + 1) :: t) ∧ 2 ≤ q ∧ (∀ p ∈ t, 2 ≤ p) ∧ ∀ z : Fin 6, 2 ≤ z.val → plan wt z q t ≤ c))

namespace Full

variable (L : Lost P g a o Dead)
include L

/-- **The last contact is the end of an overshoot.** -/
theorem over_out (F : Full P g a o Dead (σ + 1) w y) {l : List ℕ} (A : Strokes w y (w.D y) l) (big : ∀ q ∈ l.tail, 2 ≤ q) (ex : ℕ) {t : ℕ} (T : OverAt P a o w y t)
    (last : ∀ s, t ≤ s → ¬ TipAt P a o w y s) : Turned P g a o Dead (σ + 1) y ex l := by
  have C := L.toChain; have S := F.toSt
  have on := C.o_lt; have yo := S.y_le; have ay := S.a_lt
  obtain ⟨yt, tm, c1, hT⟩ := T
  obtain ⟨pre, q, l', el, s1, s2, As⟩ := A.at_ t yt.le tm
  -- the ray behind the overshoot begins at `t`
  have st : y + pre.sum = t := by
    by_contra h
    have := As.2.1 (t - 1) (by omega) (by omega)
    omega
  have pn : pre ≠ [] := by
    intro h
    rw [h, List.sum_nil] at st; omega
  rw [st] at As s2
  have q1 := As.1
  have b := As.2.2.sum
  have no : ∀ s, t < s → s ≤ m → ∀ k', a ≤ k' → k' + 1 ≤ o → P.D (k' + 1) = P.D k' - 1 → w.p s ≠ P.fin k' :=
    fun s h1 h2 k' a1 a2 a3 a4 => last s h1.le ⟨by omega, h2, k', a1, a2, a3, a4, fun h => by omega⟩
  have z : w.p t + u (w.D (t - 1)) = w.p (t + 1) + u (w.D t + 2) := by rw [w.step t tm, (u_mid _ _).1, show w.D (t - 1) = w.D t + 1 by omega]
  have go : (∃ r, t ≤ r ∧ r < t + q ∧ ∃ k, k ≤ o ∧ P.p k = w.p (r + 1) + u (w.D t + 2)) → Turned P g a o Dead (σ + 1) y ex l := by
    intro hit
    obtain ⟨m', w', y', l₂, F', y1, lf, -, A', sl⟩ := F.slid L (t₀ := t) As yt.le (by omega) s2 (Or.inl rfl) hit
      (fun y' i h1 h2 _ _ _ h3 r r1 r2 => no r (by omega) r2 (y' - 1) (by omega) (by omega) (by rw [show y' - 1 + 1 = y' by omega]; exact h3))
    exact Or.inl ⟨m', w', y', l₂, F', lf, A', pre, q, l', _, el, fun h => absurd h pn, by omega, Or.inl ⟨y1, sl⟩⟩
  rcases hT with ⟨i, i1, i2⟩ | ⟨k, k1, k2, kc, e⟩
  · exact go ⟨t, le_rfl, s2, i, i1, by rw [i2, z]⟩
  · rw [z] at e
    -- the tip is not on the plan, so it belongs to a corner before `y`
    have off : ∀ j, y ≤ j → j ≤ m → w.p j ≠ P.fin k := fun j j1 j2 h => S.beside_off C (r := t) (d := w.D t) yt.le tm (Or.inl rfl) (fun h => S.right t yt.le h) j1 j2 (h.trans e.symm)
    have old : k + 1 < y := by
      by_contra h
      have hr : P.D k < w.D (k + 1) ∨ y < k + 1 := by
        rcases Nat.lt_or_ge y (k + 1) with h' | h'
        · exact Or.inr h'
        · left
          have yk : y = k + 1 := by omega
          have lf := S.left
          rw [yk] at lf
          by_contra h2
          have h3 : w.D (k + 1) = P.D k := by omega
          refine off (k + 1 + 1) (by omega) (by omega) ?_
          rw [w.step _ (by omega), S.same_p _ (by omega), h3]; rfl
      exact F.fin_beside L (j := t) (ε := w.D t + 2) k1 k2 (by omega) hr (fun j j1 j2 => off j j1.le j2) yt.le tm (fun h => by rcases S.right t yt.le h with h | h <;> omega) le_rfl e.symm
    by_cases hit : ∃ r, t ≤ r ∧ r < t + q ∧ ∃ k, k ≤ o ∧ P.p k = w.p (r + 1) + u (w.D t + 2)
    · exact go hit
    have free : ∀ r, t ≤ r → r < t + q → ∀ k, k ≤ o → P.p k ≠ w.p (r + 1) + u (w.D t + 2) := fun r r1 r2 k k3 k4 => hit ⟨r, r1, r2, k, k3, k4⟩
    have q2 : 2 ≤ q := big q (by
      rw [el]
      cases pre with
      | nil => exact absurd rfl pn
      | cons p pre => simp)
    have R : Ray g w y t (t + q) (w.D t) := As.ray S yt.le (by omega) s2 (Or.inl rfl)
    obtain ⟨w1, F1, p1, D1⟩ := F.push L yt R (by omega) rfl (by omega) free
    have P1 : ∀ r, y ≤ r → r ≤ m + 1 → w1.p r = if r ≤ t then w.p r else if r ≤ t + q then w.p r + u (w.D t + 2) else if t + q < m then w.p (r - 1) else w.p m + u (g + 1) := fun r r1 r2 => by
      have := p1 (r - y) (by omega)
      rwa [show y + (r - y) = r by omega] at this
    have E1 : ∀ r, y ≤ r → r < m + 1 → w1.D r = if r < t then w.D r else if r = t then w.D t + 1 else if r < t + q then w.D t else if r = t + q then (if t + q < m then w.D t - 1 else g) else w.D (r - 1) :=
      fun r r1 r2 => by
      have := D1 (r - y) (by omega)
      rwa [show y + (r - y) = r by omega] at this
    have d1 : w1.D (t + 1) = w.D t := by rw [E1 (t + 1) (by omega) (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have d0 : w1.D t = w.D t + 1 := by rw [E1 t (by omega) (by omega), if_neg (by omega), if_pos rfl]
    have e1 : w1.p (t + 1) = P.fin k := by rw [P1 (t + 1) (by omega) (by omega), if_neg (by omega), if_pos (by omega)]; exact e
    have hit1 : ∃ r, t ≤ r ∧ r < t + 2 ∧ ∃ k, k ≤ o ∧ P.p k = w1.p (r + 1) + u (w.D t + 2) := by
      rcases F1.old_tip L (t := t + 1) (k := k) (by omega) (by omega) k1 old kc e1 with ⟨-, -, o3, -⟩ | ⟨-, o2, -⟩ | ⟨-, o2, -⟩
      · omega
      · rw [d1] at o2; exact ⟨t, le_rfl, by omega, k + 1, by omega, o2⟩
      · rw [d1] at o2; exact ⟨t + 1, by omega, by omega, k + 1, by omega, o2⟩
    -- the new plan does not meet the tip of the corner at which the next one starts
    have later1 : ∀ j, (j = t + q ∧ t + q < m) ∨ (j = m + 1 ∧ t + q = m) → ∀ y' i, a < y' → y' < y → t ≤ i → i < j → P.p y' = w1.p (i + 1) + u (w.D t + 2) → P.D y' = P.D (y' - 1) - 1 →
        ∀ r, j ≤ r → r ≤ y + (m + 1 - y) → w1.p r ≠ P.fin (y' - 1) := by
      intro j hj y' i h1 h2 h3 h4 h5 h6 r r1 r2 h7
      have h6' : P.D (y' - 1 + 1) = P.D (y' - 1) - 1 := by rw [show y' - 1 + 1 = y' by omega]; exact h6
      rcases hj with ⟨rfl, jm⟩ | ⟨rfl, jm⟩
      · rcases Nat.eq_or_lt_of_le r1 with hr | hr
        · have dr : w1.D r = w.D t - 1 := by rw [E1 r (by omega) (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hr.symm, if_pos jm]
          have ra := (w1.ray_adv (g := w.D t) (i + 1) (r - (i + 1)) (by omega) (fun v v1 v2 => by
            rw [E1 v (by omega) (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)])).1
          rw [show i + 1 + (r - (i + 1)) = r by omega] at ra
          have a5 := congrArg (advance (w.D t)) h5
          rw [advance_u, (adv_two _).1] at a5
          have ot := F1.old_tip L (t := r) (k := y' - 1) (by omega) (by omega) (by omega) (by omega) h6' h7
          rw [show y' - 1 + 1 = y' by omega, dr, show w.D t - 1 + 2 = w.D t + 1 by ring] at ot
          rcases ot with ⟨-, -, o3, -⟩ | ⟨-, o2, -⟩ | ⟨-, o2, -⟩
          · omega
          · have := congrArg (advance (w.D t)) o2
            rw [advance_u, (adv_two _).2] at this; omega
          · have s := w1.step r (by omega)
            rw [dr] at s
            have := congrArg (advance (w.D t)) o2
            rw [advance_u, (adv_two _).2, s, advance_u, adv_prev] at this; omega
        · rw [P1 r (by omega) (by omega), if_neg (by omega), if_neg (by omega), if_pos jm] at h7
          exact no (r - 1) (by omega) (by omega) (y' - 1) (by omega) (by omega) h6' h7
      · rw [P1 r (by omega) (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h7
        have bd := (F.fin_bounds L (k := y' - 1) (by omega) (by omega)).2
        have := congrArg (advance g) h7
        rw [advance_u, (adv_two g).2, S.goal] at this; omega
    -- the rays of the pushed plan behind its node number `t + 1`
    obtain ⟨q', l1, A1, q3, sl1, hj⟩ : ∃ q' l1, Strokes w1 (t + 1) (w.D t) (q' :: l1) ∧ 1 ≤ q' ∧ (∀ l₂, Slid (t + 1 + q' - t) l1 l₂ → Slid (q + 1) l' l₂) ∧
        ((t + 1 + q' = t + q ∧ t + q < m) ∨ (t + 1 + q' = m + 1 ∧ t + q = m)) := by
      cases l' with
      | nil =>
        have e0 : t + q = m := As.2.2
        have g1 := As.2.1 (t + q - 1) (by omega) (by omega)
        have g2 := S.last (t + q - 1) (by omega)
        refine ⟨q, [], ⟨q1, fun r r1 r2 => ?_, ?_⟩, q1, fun l₂ h => by rwa [show t + 1 + q - t = q + 1 by omega] at h, Or.inr ⟨by omega, e0⟩⟩
        · rw [E1 r (by omega) (by omega), if_neg (by omega), if_neg (by omega)]
          split_ifs <;> omega
        · change t + 1 + q = y + (m + 1 - y); omega
      | cons q₂ r₀ =>
        have p2 := As.2.2.1
        have B2 := As.2.2.2.2
        have b2 := B2.sum
        have jm : t + q < m := by omega
        refine ⟨q - 1, (q₂ + 1) :: r₀, ⟨by omega, fun r r1 r2 => ?_, by omega, fun r r1 r2 => ?_, B2.move (by omega) (fun κ hκ => ?_)⟩, by omega,
          fun l₂ h => by rw [show t + 1 + (q - 1) - t = q by omega] at h; exact h.add, Or.inl ⟨by omega, jm⟩⟩
        · rw [E1 r (by omega) (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        · rw [E1 r (by omega) (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          by_cases c2 : r = t + q
          · rw [if_pos c2, if_pos jm]
          · rw [if_neg c2]; exact As.2.2.2.1 (r - 1) (by omega) (by omega)
        · rw [E1 _ (by omega) (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), show t + 1 + (q - 1) + (q₂ + 1) + κ - 1 = t + q + q₂ + κ by omega]
    obtain ⟨m', w', y', l₂, F', y2, lf, sz, A', sl⟩ := F1.slid L (t₀ := t) A1 yt.le le_rfl (by omega) (Or.inr d0)
      (by obtain ⟨r, r1, r2, r3⟩ := hit1; exact ⟨r, r1, by omega, r3⟩) (later1 _ hj)
    refine Or.inl ⟨m', w', y', l₂, F'.spare ?_, lf, A', pre, q, l', q + 1, el, fun h => absurd h pn, le_rfl, Or.inl ⟨y2, sl1 l₂ sl⟩⟩
    have := F.short
    push_cast at this ⊢
    omega

/-- **One step of the procedure** -/
theorem step (F : Full P g a o Dead (σ + 1) w y) {l : List ℕ} (A : Strokes w y (w.D y) l) (big : ∀ q ∈ l.tail, 2 ≤ q) {ex : ℕ}
    (hz : ex = 0 ∨ ex = 1 ∧ P.D (y - 1) = w.D y ∧ ∀ k, y ≤ k → k + 1 ≤ o → P.D (k + 1) = P.D k - 1 → w.p (y + 2) ≠ P.fin k) : Clean P a o w y ∨ Turned P g a o Dead (σ + 1) y ex l := by
  classical
  by_cases h : ∃ t, TipAt P a o w y t ∨ OverAt P a o w y t
  · right
    obtain ⟨t₀, h₀⟩ := h
    have bd : ∀ t, (TipAt P a o w y t ∨ OverAt P a o w y t) → t ≤ m := fun t ht => by
      rcases ht with ht | ht
      exacts [ht.2.1, ht.2.1.le]
    obtain ⟨t, z, mx⟩ : ∃ t, (TipAt P a o w y t ∨ OverAt P a o w y t) ∧ ∀ s, t < s → ¬ TipAt P a o w y s ∧ ¬ OverAt P a o w y s :=
      ⟨_, Nat.findGreatest_spec (P := fun t => TipAt P a o w y t ∨ OverAt P a o w y t) (bd t₀ h₀) h₀, fun s hs =>
        not_or.1 fun h' => Nat.findGreatest_is_greatest (P := fun t => TipAt P a o w y t ∨ OverAt P a o w y t) hs (bd s h') h'⟩
    by_cases T : TipAt P a o w y t
    · exact F.tip_out L A hz T mx
    · rcases z with z | z
      · exact absurd z T
      · exact F.over_out L A big ex z (fun s hs => by
          rcases Nat.eq_or_lt_of_le hs with e | e
          · rw [← e]; exact T
          · exact (mx s e).1)
  · exact Or.inl fun t => not_or.1 fun h' => h ⟨t, h'⟩

end Full

end KagomeFront.Lf
