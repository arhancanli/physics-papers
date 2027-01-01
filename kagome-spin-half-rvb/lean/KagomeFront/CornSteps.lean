/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.CornMoves

/-! # No start by 120 degrees at the old front of a straight chain, 2: the step of the procedure, its end, and a motion.  -/

namespace KagomeFront.Bc

open Cost

variable {n a o σ m y : ℕ} {P : Walk n} {g : ℤ} {w : Walk m} {Dead : ℤ × ℤ → Prop}

theorem Full.spare {σ' : ℕ} (F : Full P g a o Dead σ w y) (h : (m : ℤ) - y + advance g (P.p a) + σ' < advance g (P.p n)) : Full P g a o Dead σ' w y := ⟨F.toFull.spare h, F.back⟩

/-- **The end of the procedure**: a plan that keeps the invariant, without contact, its rays, and its cost (first case: left start; second case: straight on at a tip, for every type `z` of the tip). -/
def Done {n : ℕ} (P : Walk n) (g : ℤ) (a o : ℕ) (Dead : ℤ × ℤ → Prop) (σ : ℕ) (wt : List ℕ) (c : ℕ) : Prop :=
  ∃ m', ∃ w' : Walk m', ∃ y', Full P g a o Dead σ w' y' ∧ Clean P a o w' y' ∧
    ((P.D (y' - 1) < w'.D y' ∧ ∃ b t, Strokes w' y' (w'.D y') (b :: t) ∧ (∀ q ∈ t, 2 ≤ q) ∧ plan wt 0 b t ≤ c) ∨
      (P.D (y' - 1) = w'.D y' ∧ ∃ q t, Strokes w' y' (w'.D y') ((q + 1) :: t) ∧ 2 ≤ q ∧ (∀ p ∈ t, 2 ≤ p) ∧ ∀ z : Fin 6, 2 ≤ z.val → plan wt z q t ≤ c))

namespace Full

section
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

end

end Full

/-- a legal plan of cost at most `c`; like `Done`, but the run straight on at a tip may have one edge -/
def Done1 {n : ℕ} (P : Walk n) (g : ℤ) (a o : ℕ) (Dead : ℤ × ℤ → Prop) (σ : ℕ) (wt : List ℕ) (c : ℕ) : Prop :=
  ∃ m', ∃ w' : Walk m', ∃ y', Full P g a o Dead σ w' y' ∧ Clean P a o w' y' ∧
    ((P.D (y' - 1) < w'.D y' ∧ ∃ b t, Strokes w' y' (w'.D y') (b :: t) ∧ (∀ q ∈ t, 2 ≤ q) ∧ plan wt 0 b t ≤ c) ∨
      (P.D (y' - 1) = w'.D y' ∧ ∃ q t, Strokes w' y' (w'.D y') ((q + 1) :: t) ∧ 1 ≤ q ∧ (∀ p ∈ t, 2 ≤ p) ∧ ∀ z : Fin 6, 2 ≤ z.val → plan wt z q t ≤ c))

theorem Done.one {n a o σ c : ℕ} {g : ℤ} {P : Walk n} {Dead : ℤ × ℤ → Prop} {wt : List ℕ} (h : Done P g a o Dead σ wt c) : Done1 P g a o Dead σ wt c := by
  obtain ⟨m, w, y, F, C, h | ⟨e, q, t, A, q2, r⟩⟩ := h
  · exact ⟨m, w, y, F, C, Or.inl h⟩
  · exact ⟨m, w, y, F, C, Or.inr ⟨e, q, t, A, by omega, r⟩⟩

/-- **Along the overshoot**: the plan from the next node of the chain. -/
theorem Full.along (L : Lost P g a o Dead) (F : Full P g a o Dead σ w y) (cl : Clean P a o w y) {c : ℤ} (hc : P.D (y - 1) = c) (hw : w.D y = c) {q : ℕ} {t : List ℕ}
    (A : Strokes w y c (1 :: q :: t)) : 3 ≤ q ∧ ∃ w' : Walk m, Full P g a o Dead σ w' (y + 1) ∧ P.D y < w'.D (y + 1) ∧ Strokes w' (y + 1) (w'.D (y + 1)) (1 :: (q - 1) :: t) := by
  have C := L.toChain; have S := F.toSt
  have on := C.o_lt; have ay := S.a_lt; have yo := S.y_le; have ym := S.lt
  have goal := S.goal
  -- the corner of the chain
  have cy : P.D y = c - 1 := by
    have h := C.turns (y - 1) (by omega) (by omega)
    have := S.left
    rw [show y - 1 + 1 = y by omega] at h; omega
  have co : P.D (y - 1 + 1) = P.D (y - 1) - 1 := by rw [show y - 1 + 1 = y by omega, cy, hc]
  -- no node of the chain, and no dead node next to the front, on the plan
  have off : ∀ i, i ≤ o + 1 → ∀ j, y < j → j ≤ m → P.p i ≠ w.p j := fun i hi j j1 j2 h => by
    rcases Nat.lt_or_ge o i with h' | h'
    · obtain rfl : i = o + 1 := by omega
      have e := P.step o on
      rw [h] at e
      have d : Dead (w.p j) := by rw [e]; exact L.one
      exact F.alive j j1 j2 (by rw [e] at d ⊢; exact Lf.Reach.first _ d)
    · exact S.off i j h' j1 j2 h
  have offl : ∀ j, y < j → j ≤ m → P.p o + u (P.D o + 1) ≠ w.p j := fun j j1 j2 h => F.alive j j1 j2 (by rw [← h]; exact Lf.Reach.first _ L.left_)
  obtain ⟨-, -, q1, A1, A2⟩ := A
  have m2 : y + 1 + q ≤ m := by have := A2.sum; omega
  have w1 : w.p (y + 1) = P.p y + u c := by rw [w.step y ym, S.same_p y le_rfl, hw]
  have w2 : w.p (y + 2) = w.p (y + 1) + u (c - 1) := by rw [w.step (y + 1) (by omega), A1 (y + 1) le_rfl (by omega)]
  have p1 : P.p (y + 1) = P.p y + u (c - 1) := by rw [P.step y (by omega), cy]
  have w2' : w.p (y + 2) = P.p (y + 1) + u c := by rw [w2, w1, p1]; exact add_right_comm _ _ _
  have yo1 : y + 1 ≤ o := by
    by_contra h
    obtain rfl : y = o := by omega
    exact offl (y + 1) (by omega) (by omega) (by rw [w1, cy, sub_add_cancel])
  -- it goes straight on behind the corner
  have cy1 : P.D (y + 1) = c - 1 := by
    have h := C.turns y (by omega) (by omega)
    have h2 := L.two (y - 1) (by omega) (by omega) co
    rw [show y - 1 + 2 = y + 1 by omega, show y - 1 + 1 = y by omega] at h2
    have p2 := P.step (y + 1) (by omega)
    rcases h with h | h | h | h
    · omega
    · exact absurd h h2
    · exact absurd (by rw [p2, h, cy, w2', sub_add_cancel]) (off (y + 2) (by omega) (y + 2) (by omega) (by omega))
    · refine absurd ?_ (off (y + 2) (by omega) (y + 1) (by omega) (by omega))
      have v := (u_mid (P.p y) (c - 1)).1
      rw [show c - 1 + 2 = c + 1 by ring, sub_add_cancel] at v
      rw [p2, h, cy, w1, p1, show c - 1 + 2 = c + 1 by ring]; exact v
  have yo2 : y + 2 ≤ o := by
    by_contra h
    obtain rfl : o = y + 1 := by omega
    exact offl (y + 2) (by omega) (by omega) (by rw [w2', cy1, sub_add_cancel])
  have p2 : P.p (y + 2) = P.p (y + 1) + u (c - 1) := by rw [P.step (y + 1) (by omega), cy1]
  -- the target line is far
  have fa : ∀ i j, i ≤ o → j ≤ m → ∀ s : ℕ, w.p j = P.p i + u c → s ≤ 7 → j + s ≤ m := fun i j hi hj s h hs => by
    have f1 := C.far i hi
    have f2 := advance_u g c (P.p i)
    have f3 := adv_le_one g c
    have f4 := (w.lip g j (m - j) (by omega)).2
    rw [show j + (m - j) = m by omega, goal, h, f2] at f4
    omega
  have m7 := fa (y + 1) (y + 2) yo1 (by omega) 7 w2' le_rfl
  have q3 : 3 ≤ q := by
    by_contra h
    have nx : w.D (y + 1 + q) = c - 2 := by
      cases t with
      | nil => have : y + 1 + q = m := A2; exfalso; omega
      | cons q' t => have h1 := A2.1; rw [A2.2.1 _ le_rfl (by omega)]; ring
    rcases (show q = 1 ∨ q = 2 by omega) with rfl | rfl
    · refine off (y + 2) (by omega) (y + 3) (by omega) (by omega) ?_
      have v := (u_mid (P.p (y + 1)) (c - 2)).2
      rw [show c - 2 + 2 = c by ring, show c - 2 + 1 = c - 1 by ring] at v
      rw [w.step (y + 2) (by omega), show y + 2 = y + 1 + 1 by omega, nx, show y + 1 + 1 = y + 2 by omega, w2', p2]; exact v.symm
    · have w3 : w.p (y + 3) = P.p (y + 2) + u c := by
        rw [w.step (y + 2) (by omega), A1 (y + 2) (by omega) (by omega), w2', p2]; exact add_right_comm _ _ _
      have w4 : w.p (y + 4) = P.p (y + 2) + u (c - 1) := by
        have v := (u_mid (P.p (y + 2)) (c - 2)).2
        rw [show c - 2 + 2 = c by ring, show c - 2 + 1 = c - 1 by ring] at v
        rw [w.step (y + 3) (by omega), show y + 3 = y + 1 + 2 by omega, nx, show y + 1 + 2 = y + 3 by omega, w3]; exact v
      have h := C.turns (y + 1) (by omega) (by omega)
      have p3 := P.step (y + 2) (by omega)
      rw [show y + 1 + 1 = y + 2 by omega, cy1] at h
      rcases h with h | h | h | h
      · exact off (y + 3) (by omega) (y + 4) (by omega) (by omega) (by rw [p3, h, w4])
      · refine (cl (y + 4)).1 ⟨by omega, by omega, y + 1, by omega, by omega, by rw [show y + 1 + 1 = y + 2 by omega, h, cy1], ?_, fun h => by omega⟩
        rw [w4]; unfold Walk.fin; rw [cy1]
      · exact off (y + 3) (by omega) (y + 3) (by omega) (by omega) (by rw [p3, h, sub_add_cancel, w3])
      · refine off (y + 3) (by omega) (y + 2) (by omega) (by omega) ?_
        have v := (u_mid (P.p (y + 1)) (c - 1)).1
        rw [show c - 1 + 2 = c + 1 by ring, sub_add_cancel] at v
        rw [p3, h, w2', p2, show c - 1 + 2 = c + 1 by ring]; exact v
  refine ⟨q3, ?_⟩
  -- the new plan: only the node `y + 1` is another one
  let w' : Walk m :=
    { p := fun i => if i = y + 1 then P.p (y + 1) else w.p i
      D := fun i => if i = y then c - 1 else if i = y + 1 then c else w.D i
      step := fun i hi => by
        rcases Nat.lt_trichotomy i y with h | rfl | h
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact w.step i hi
        · rw [if_pos rfl, if_neg (by omega), if_pos rfl, S.same_p i le_rfl]; exact p1
        · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h'
          · rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos rfl]; exact w2'
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact w.step i hi
      simple := fun i j hij hj => by
        by_cases h1 : i = y + 1
        · rw [if_pos h1, if_neg (by omega)]; exact S.off (y + 1) j yo1 (by omega) hj
        · rw [if_neg h1]
          by_cases h2 : j = y + 1
          · rw [if_pos h2, S.same_p i (by omega)]; exact P.simple i (y + 1) (by omega) (by omega)
          · rw [if_neg h2]; exact w.simple i j hij hj
      turn := fun i hi => by
        have t0 := w.turn i hi
        have t1 := A1 (y + 1 + 1) (by omega) (by omega)
        by_cases h1 : i + 1 = y
        · have e : w.D i = c := by rw [S.same_D i (by omega), ← hc]; congr 1; omega
          rw [if_pos h1, if_neg (by omega), if_neg (by omega), e]; omega
        · by_cases h2 : i = y
          · rw [if_neg h1, if_pos (by omega), if_pos h2]; omega
          · by_cases h3 : i = y + 1
            · rw [if_neg h1, if_neg (by omega), if_neg h2, if_pos h3, h3, t1]; omega
            · rw [if_neg h1, if_neg (by omega), if_neg h2, if_neg h3]; exact t0 }
  have ep : ∀ i, i ≠ y + 1 → w'.p i = w.p i := fun i h => if_neg h
  have ep1 : w'.p (y + 1) = P.p (y + 1) := if_pos rfl
  have eD : ∀ i, i ≠ y → i ≠ y + 1 → w'.D i = w.D i := fun i h h' => (if_neg h).trans (if_neg h')
  have eD0 : w'.D y = c - 1 := if_pos rfl
  have eD1 : w'.D (y + 1) = c := (if_neg (by omega)).trans (if_pos rfl)
  have St' : St P g a o σ w' (y + 1) :=
    { a_lt := by omega
      y_le := yo1
      lt := by omega
      same_p := fun i hi => by
        by_cases h : i = y + 1
        · rw [h, ep1]
        · rw [ep i h]; exact S.same_p i (by omega)
      same_D := fun i hi => by
        by_cases h : i = y
        · rw [h, eD0, cy]
        · rw [eD i h (by omega)]; exact S.same_D i (by omega)
      left := by rw [eD1, cy1]; omega
      off := fun i j h1 h2 h3 => by rw [ep j (by omega)]; exact S.off i j h1 (by omega) h3
      right := fun k k1 k2 => by
        by_cases h : k = y + 1
        · right; rw [h, eD1, eD _ (by omega) (by omega)]; exact A1 _ (by omega) (by omega)
        · rw [eD k (by omega) h, eD (k + 1) (by omega) (by omega)]; exact S.right k (by omega) k2
      last := fun k hk => by rw [eD k (by omega) (by omega)]; exact S.last k hk
      high := fun i hi => by
        rw [ep m (by omega)]
        by_cases h : i = y + 1
        · rw [h, ep1, goal]; have := C.far (y + 1) yo1; omega
        · rw [ep i h]; exact S.high i hi
      goal := by rw [ep m (by omega)]; exact goal
      short := by have := S.short; push_cast; omega
      side := by rw [ep m (by omega)]; exact S.side }
  refine ⟨w', { toFull := { toSt := St', alive := fun j j1 j2 => ?_, rim := fun h => by omega, stub := fun k k1 k2 k3 j j1 j2 => ?_, own := fun _ h => ?_ }, back := fun _ _ _ _ _ e => by rw [eD1, Nat.add_sub_cancel, cy] at e; omega }, by rw [eD1, cy]; omega, ?_⟩
  · rw [ep j (by omega)]; exact F.alive j (by omega) j2
  · rw [ep j (by omega)]; exact F.stub k k1 k2 k3 j (by omega) j2
  · exfalso; rw [Nat.add_sub_cancel, cy1, cy] at h; omega
  · rw [eD1]
    refine ⟨le_rfl, fun r r1 r2 => by rw [show r = y + 1 by omega]; exact eD1, by omega, fun r r1 r2 => ?_, ?_⟩
    · rw [eD r (by omega) (by omega)]; exact A1 r (by omega) (by omega)
    · rw [show y + 1 + 1 + (q - 1) = y + 1 + q by omega]
      exact A2.move rfl (fun κ hκ => eD _ (by omega) (by omega))

section
variable {φ : ℤ × ℤ → ℤ × ℤ} {δ : ℤ} {c : ℕ} {P' : Walk n} {w' : Walk m} {Dead' : ℤ × ℤ → Prop} {wt : List ℕ}

theorem Full.carry (F : Full P g a o Dead σ w y) (M : Motion φ δ) (H : Carried φ δ P P') (K : Carried φ δ w w') (hD : ∀ q, Dead' (φ q) ↔ Dead q) : Full P' (g + δ) a o Dead' σ w' y where
  toFull := F.toFull.carry M H K hD
  back st dy r nb yo e := by
    obtain ⟨q, h3, h4⟩ := r.uncarry M H hD
    have e1 : P'.p y + u (P'.D (y - 1) + 1) = φ (P.p y + u (P.D (y - 1) + 1)) := by rw [M.step, H.p, H.D, show P.D (y - 1) + δ + 1 = P.D (y - 1) + 1 + δ by ring]
    rw [e1] at h3
    rw [M.inj _ _ h3] at h4
    have a1 := H.D y; have a2 := H.D (y - 1); have a3 := K.D y
    exact F.back (st.imp (fun s => by omega) fun s => ⟨by have := s.1; omega, (hD _).1 (by rw [← e1]; exact s.2)⟩) ((hD _).1 (by rw [← H.p]; exact dy)) h4
      (nb.imp_right fun nb j hj h => nb j hj (by rw [H.p, e1, h])) yo (by omega)

/-- **The result of the procedure under a motion.** -/
theorem Done1.carry (h : Done1 P g a o Dead σ wt c) (M : Motion φ δ) (H : Carried φ δ P P') (hD : ∀ q, Dead' (φ q) ↔ Dead q) : Done1 P' (g + δ) a o Dead' σ wt c := by
  obtain ⟨m, w, y, F, C, h⟩ := h
  have K : Carried φ δ w (w.carry M) := ⟨fun _ => rfl, fun _ => rfl⟩
  refine ⟨m, w.carry M, y, F.carry M H K hD, C.carry M H K, ?_⟩
  rcases h with ⟨h1, b, t, A, h2⟩ | ⟨h1, q, t, A, h2⟩
  · exact Or.inl ⟨by rw [H.D, K.D]; omega, b, t, by rw [K.D]; exact A.carry K, h2⟩
  · exact Or.inr ⟨by rw [H.D, K.D, h1], q, t, by rw [K.D]; exact A.carry K, h2⟩

end

end KagomeFront.Bc
