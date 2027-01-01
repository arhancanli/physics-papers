/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.RaiseDef

/-! # A straight plan moved to the left: the way out

`Board.bend`: `t` is a board whose plan is straight (direction `g`) and whose last cut edge has the direction `g` too.  Take ONE edge `g + 1` from the front, then the direction `g`: the nodes are the left neighbours of the nodes of the straight plan.  If they, and the end `p_o + 2 u(g+1)` of the first
ray prolonged, meet neither the older nodes nor the ends of older lines, this is a board again, and it is `Fine`.  The last older line ends at `p_(o+1)` (its edge is cut already: this is why the straight plan is not allowed). -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

/-- along the direction `g` the advance `g - 1` is constant -/
theorem Board.flat (t : Board) (st : ∀ k, t.o ≤ k → k < t.n → t.Γ.D k = t.g) : ∀ m, t.o + m ≤ t.n → advance (t.g - 1) (t.Γ.p (t.o + m)) = advance (t.g - 1) (t.Γ.p t.o)
  | 0, _ => rfl
  | m + 1, h => by
    have e := adv_s0 (t.g - 1)
    rw [show t.g - 1 + 1 = t.g by ring] at e
    rw [show t.o + (m + 1) = t.o + m + 1 by omega, t.Γ.step _ (by omega), advance_add, st _ (by omega) (by omega), e, add_zero]
    exact t.flat st m (by omega)

theorem Board.bend (t : Board) (F : t.Fine) (st : ∀ k, t.o ≤ k → k < t.n → t.Γ.D k = t.g) (la : t.Γ.D (t.o - 1) = t.g)
    (off : ∀ i, i < t.o → ∀ j, t.o ≤ j → j ≤ t.n → t.Γ.p i ≠ t.Γ.p j + u (t.g + 1)) (off2 : ∀ i, i < t.o → t.Γ.p i ≠ t.Γ.p t.o + u (t.g + 1) + u (t.g + 1))
    (tip : ∀ k, t.a ≤ k → k + 1 < t.o → t.Γ.D (k + 1) ≠ t.Γ.D k → (∀ j, t.o ≤ j → j ≤ t.n → t.Γ.fin k ≠ t.Γ.p j + u (t.g + 1)) ∧ t.Γ.fin k ≠ t.Γ.p t.o + u (t.g + 1) + u (t.g + 1)) :
    ∃ t' : Board, t'.g = t.g ∧ t'.n = t.n + 1 ∧ t'.a = t.a ∧ t'.o = t.o ∧ (∀ i, i ≤ t.o → t'.Γ.p i = t.Γ.p i) ∧ (∀ i, i < t.o → t'.Γ.D i = t.Γ.D i) ∧ (∀ j, t.o ≤ j → t'.Γ.p (j + 1) = t.Γ.p j + u (t.g + 1)) ∧
      t'.Γ.D t.o = t.g + 1 ∧ (∀ i, t.o < i → t'.Γ.D i = t.g) ∧ t'.Fine := by
  have on := t.o_lt; have al := F.a_lt; have a0 := t.a_pos
  have e0 := adv_s0 t.g
  have e1 := adv_s2 (t.g - 1)
  rw [show t.g - 1 + 2 = t.g + 1 by ring] at e1
  have A0 : ∀ j, t.o ≤ j → j ≤ t.n → advance (t.g - 1) (t.Γ.p j) = advance (t.g - 1) (t.Γ.p t.o) := fun j j1 j2 => by
    have := t.flat st (j - t.o) (by omega)
    rwa [show t.o + (j - t.o) = j by omega] at this
  obtain ⟨P, D, P1, P2, D1, D2, D3⟩ : ∃ (P : ℕ → ℤ × ℤ) (D : ℕ → ℤ), (∀ i, i ≤ t.o → P i = t.Γ.p i) ∧ (∀ j, t.o ≤ j → P (j + 1) = t.Γ.p j + u (t.g + 1)) ∧ (∀ i, i < t.o → D i = t.Γ.D i) ∧ D t.o = t.g + 1 ∧ ∀ i, t.o < i → D i = t.g :=
    ⟨fun i => if i ≤ t.o then t.Γ.p i else t.Γ.p (i - 1) + u (t.g + 1), fun i => if i < t.o then t.Γ.D i else if i = t.o then t.g + 1 else t.g, fun i hi => if_pos hi, fun j hj => by
      change (if j + 1 ≤ t.o then _ else t.Γ.p (j + 1 - 1) + _) = _
      rw [if_neg (by omega), Nat.add_sub_cancel], fun i hi => if_pos hi, by
      change (if t.o < t.o then _ else if t.o = t.o then _ else _) = _
      rw [if_neg (lt_irrefl _), if_pos rfl], fun i hi => by
      change (if i < t.o then _ else if i = t.o then _ else _) = _
      rw [if_neg (by omega), if_neg (by omega)]⟩
  have la' : ∀ k, k + 1 = t.o → t.Γ.D k = t.g := fun k hk => by rw [show k = t.o - 1 by omega]; exact la
  have step : ∀ i, i < t.n + 1 → P (i + 1) = P i + u (D i) := fun i hi => by
    rcases lt_trichotomy i t.o with c | c | c
    · rw [P1 _ c, P1 _ c.le, D1 _ c]; exact t.Γ.step i (by omega)
    · rw [c, P2 _ le_rfl, P1 _ le_rfl, D2]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [P2 _ (by omega), P2 _ (by omega), D3 _ c, t.Γ.step j (by omega), st j (by omega) (by omega), add_right_comm]
  have simple : ∀ i j, i < j → j ≤ t.n + 1 → P i ≠ P j := fun i j hij hj => by
    rcases Nat.lt_or_ge t.o j with c | c
    swap
    · rw [P1 _ c, P1 _ (by omega)]; exact t.Γ.simple i j hij (by omega)
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [P2 _ (by omega)]
    rcases lt_trichotomy i t.o with q | q | q
    · rw [P1 _ q.le]; exact off i q j' (by omega) (by omega)
    · rw [P1 _ q.le, q]; intro e
      have := congrArg (advance (t.g - 1)) e
      rw [advance_add, A0 j' (by omega) (by omega), e1] at this; omega
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [P2 _ (by omega)]; intro e
      exact t.Γ.simple i' j' (by omega) (by omega) (add_right_cancel e)
  have turn : ∀ i, i + 1 < t.n + 1 → -2 ≤ D (i + 1) - D i ∧ D (i + 1) - D i ≤ 2 := fun i hi => by
    rcases lt_trichotomy i t.o with c | c | c
    · rcases Nat.lt_or_ge (i + 1) t.o with q | q
      · rw [D1 _ q, D1 _ c]; exact t.Γ.turn i (by omega)
      · rw [D1 _ c, la' i (by omega), show i + 1 = t.o by omega, D2]; omega
    · rw [c, D2, D3 _ (by omega)]; omega
    · rw [D3 _ c, D3 _ (by omega)]; omega
  have Pn : P (t.n + 1) = t.Γ.p t.n + u (t.g + 1) := P2 _ on.le
  have An : advance t.g (P (t.n + 1)) = advance t.g (t.Γ.p t.n) := by rw [Pn, advance_add, e0, add_zero]
  have P0 : P 0 = t.Γ.p 0 := P1 0 (Nat.zero_le _)
  let W : Walk (t.n + 1) := ⟨P, D, step, simple, turn⟩
  have fo : ∀ k, k + 1 < t.o → W.fin k = t.Γ.fin k := fun k h => by
    change P (k + 1) + u (D k) = t.Γ.p (k + 1) + u (t.Γ.D k)
    rw [P1 _ h.le, D1 _ (by omega)]
  have fl : ∀ k, k + 1 = t.o → W.fin k = t.Γ.p (t.o + 1) := fun k h => by
    change P (k + 1) + u (D k) = _
    rw [P1 _ h.le, D1 _ (by omega), la' k h, h, t.Γ.step _ on, st _ le_rfl on]
  have fm : W.fin t.o = t.Γ.p t.o + u (t.g + 1) + u (t.g + 1) := by
    change P (t.o + 1) + u (D t.o) = _
    rw [P2 _ le_rfl, D2]
  have A1 : advance (t.g - 1) (t.Γ.p (t.o + 1)) = advance (t.g - 1) (t.Γ.p t.o) := A0 _ (by omega) (by omega)
  refine ⟨⟨t.g, t.n + 1, t.a, t.o, W, a0, t.a_le, by omega, fun k k1 k2 => ?_, fun k hk => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩, rfl, rfl, rfl, rfl, P1, D1, P2, D2, D3, ?_⟩
  · change D (k + 1) = D k ∨ D (k + 1) = D k - 1
    rcases Nat.eq_or_lt_of_le k1 with c | c
    · rw [← c, D2, D3 _ (by omega)]; right; ring
    · rw [D3 _ c, D3 _ (by omega)]; exact Or.inl rfl
  · exact D3 k (by omega)
  · change advance t.g (P i) < advance t.g (P (t.n + 1))
    rw [An]
    rcases Nat.lt_or_ge t.o i with c | c
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [P2 _ (by omega), advance_add, e0, add_zero]; exact t.target j (by omega)
    · rw [P1 _ c]; exact t.target i (by omega)
  · change advance t.g (P 0) ≤ advance t.g (P i)
    rw [P0]
    rcases Nat.lt_or_ge t.o i with c | c
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [P2 _ (by omega), advance_add, e0, add_zero]; exact t.base j (by omega)
    · rw [P1 _ c]; exact t.base i (by omega)
  · change advance t.g (P i) ≤ advance t.g (P t.a)
    rw [P1 _ (by omega), P1 _ al.le]; exact t.slit i hi
  · refine ⟨al, fun i i1 i2 => ?_, fun i hi => ?_, fun k k1 k2 => ?_, fun k k1 k2 e => ?_, fun k k1 k2 tu i hi => ?_, fun k k' k1 k2 k3 tu tu' => ?_⟩
    · change advance t.g (P 0) + 1 ≤ advance t.g (P i)
      change i ≤ t.n + 1 at i2
      rw [P0]
      rcases Nat.lt_or_ge t.o i with c | c
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [P2 _ (by omega), advance_add, e0, add_zero]; exact F.deep j (by omega) (by omega)
      · rw [P1 _ c]; exact F.deep i i1 (by omega)
    · change i < t.o at hi
      change advance t.g (P i) + 8 ≤ advance t.g (P (t.n + 1))
      rw [An, P1 _ hi.le]; exact F.far i hi
    · change t.a ≤ k at k1; change k + 1 ≤ t.o at k2
      change D (k + 1) = D k ∨ D (k + 1) = D k - 1 ∨ D (k + 1) = D k + 1 ∨ D (k + 1) = D k + 2
      rcases Nat.eq_or_lt_of_le k2 with c | c
      · rw [D1 k (by omega), la' k c, c, D2]; exact Or.inr (Or.inr (Or.inl rfl))
      · rw [D1 _ c, D1 _ (by omega)]; exact F.turns k k1 k2
    · change t.a ≤ k at k1; change k + 2 < t.n + 1 at k2
      change D (k + 1) = D k - 1 at e; change D (k + 2) ≠ D (k + 1) - 1
      rcases Nat.lt_or_ge (k + 1) t.o with c | c
      · rcases Nat.lt_or_ge (k + 2) t.o with q | q
        · rw [D1 _ c, D1 _ (by omega)] at e; rw [D1 _ q, D1 _ c]; exact F.two k k1 (by omega) e
        · rw [show k + 2 = t.o by omega, D2, D1 _ c, la' (k + 1) (by omega)]; omega
      · rcases Nat.lt_or_ge k t.o with q | q
        · rw [D1 _ q, la' k (by omega), show k + 1 = t.o by omega, D2] at e; omega
        · rw [D3 (k + 2) (by omega), D3 (k + 1) (by omega)]; omega
    · change t.a ≤ k at k1; change i ≤ t.n + 1 at hi
      change D (k + 1) ≠ D k at tu; change P i ≠ W.fin k
      rcases lt_trichotomy (k + 1) t.o with c | c | c
      · rw [fo k c]
        rw [D1 _ c, D1 _ (by omega)] at tu
        rcases Nat.lt_or_ge t.o i with q | q
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          rw [P2 _ (by omega)]; exact ((tip k k1 c tu).1 j (by omega) (by omega)).symm
        · rw [P1 _ q]; exact F.ends_ k k1 (by omega) tu i (by omega)
      · rw [fl k c]
        rcases Nat.lt_or_ge t.o i with q | q
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          rw [P2 _ (by omega)]; intro e
          have := congrArg (advance (t.g - 1)) e
          rw [advance_add, A0 j (by omega) (by omega), e1, A1] at this; omega
        · rw [P1 _ q]; exact t.Γ.simple i (t.o + 1) (by omega) (by omega)
      · rcases Nat.eq_or_lt_of_le (show t.o ≤ k by omega) with q | q
        · rw [← q, fm]
          rcases Nat.lt_or_ge t.o i with r | r
          · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
            rw [P2 _ (by omega)]; intro e
            have := congrArg (advance (t.g - 1)) e
            rw [advance_add, advance_add, advance_add, A0 j (by omega) (by omega), e1] at this; omega
          · rw [P1 _ r]
            rcases Nat.eq_or_lt_of_le r with v | v
            · rw [v]; intro e
              have := congrArg (advance (t.g - 1)) e
              rw [advance_add, advance_add, e1] at this; omega
            · exact off2 i v
        · exact absurd ((D3 _ (by omega)).trans (D3 _ q).symm) tu
    · change t.a ≤ k at k1
      change D (k + 1) ≠ D k at tu; change D (k' + 1) ≠ D k' at tu'; change W.fin k ≠ W.fin k'
      have k4 : k' ≤ t.o := by
        by_contra q; exact tu' ((D3 _ (by omega)).trans (D3 _ (by omega)).symm)
      have old : k + 1 < t.o → t.Γ.D (k + 1) ≠ t.Γ.D k := fun c => by rwa [D1 _ c, D1 _ (by omega)] at tu
      rcases lt_trichotomy (k' + 1) t.o with c | c | c
      · rw [fo k (by omega), fo k' c]
        rw [D1 _ c, D1 _ (by omega)] at tu'
        exact F.ends_ne k k' k1 k2 (by omega) (old (by omega)) tu'
      · rw [fo k (by omega), fl k' c]
        exact (F.ends_ k k1 (by omega) (old (by omega)) (t.o + 1) (by omega)).symm
      · rw [show k' = t.o by omega, fm]
        rcases Nat.lt_or_ge (k + 1) t.o with q | q
        · rw [fo k q]; exact (tip k k1 q (old q)).2
        · rw [fl k (by omega)]; intro e
          have := congrArg (advance (t.g - 1)) e
          rw [advance_add, advance_add, A1, e1] at this; omega

end KagomeFront

#print axioms KagomeFront.Board.bend
