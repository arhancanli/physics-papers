/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.TurnedFine
import KagomeFront.UnderTips

/-! # The base path in the law

`Board.Base ph`: the directions of the base path in the phase `ph`; a unit keeps it (`UnitMove.base`), so it can stand in the law.  The other half of `Under` (`d1`, `d4`, `small`: chain and base path are far apart) is NOT needed:
the base path is only a device, and when the final direction `g` is raised it is prolonged backwards by `n + 1` edges of direction `g` (`Walk.long`).  The new nodes have a smaller advance `g` than all others, so they meet
nothing, and they bring the first node behind the whole chain in the direction `g + 1` too (`Board.turn_long_fine`). -/

set_option maxHeartbeats 1600000

namespace KagomeFront

/-- **the base path of the rule** in the phase `ph` -/
def Board.Base (ph : ℕ) (B : Board) : Prop := (ph = 0 → ∀ i, i < B.a → B.Γ.D i = 0) ∧ (1 ≤ ph → ph ≤ 3 → ∀ i, i < B.a → B.Γ.D i = 1 ∨ B.Γ.D i = 2) ∧ (4 ≤ ph → ∀ i, i < B.a → B.Γ.D i = 4)

theorem Under.base {c : Params} {K Kf : ℝ} {Λ : Law} {s : State c K Kf Λ} (U : Under s) : s.B.Base s.ph := ⟨U.b0, U.b1, U.b4⟩

theorem Board.Base.same {B B' : Board} {ph : ℕ} (H : B.Base ph) (ha : B'.a = B.a) (hD : ∀ i, i < B.a → B'.Γ.D i = B.Γ.D i) : B'.Base ph := by
  refine ⟨fun p i hi => ?_, fun p q i hi => ?_, fun p i hi => ?_⟩ <;> rw [ha] at hi <;> rw [hD i hi]
  · exact H.1 p i hi
  · exact H.2.1 p q i hi
  · exact H.2.2 p i hi

/-- **A unit keeps the base path.** -/
theorem UnitMove.base {c : Params} {K Kf : ℝ} {Λ : Law} {s t : State c K Kf Λ} (M : UnitMove s t) (H : s.B.Base s.ph) : t.B.Base t.ph := by
  rw [M.ph]
  rcases M.path with A | ⟨y, A⟩
  · exact H.same A.a fun i hi => A.D i (by have := s.B.a_le; have := s.B.o_lt; omega)
  · exact H.same A.a fun i hi => A.D i (lt_of_lt_of_le hi A.a_le)

theorem back_adv (g : ℤ) (P : ℤ × ℤ) (t : ℕ) : advance g (P + ku t (g + 3)) = advance g P - t ∧ advance (g + 1) (P + ku t (g + 3)) = advance (g + 1) P - t := by
  have h1 := (adv_ku_self (g + 3) P t).1
  have h2 := advance_opp3 g P
  have h3 := advance_opp3 g (P + ku t (g + 3))
  have h4 := advance_side (g + 2) P t
  rw [show g + 2 + 1 = g + 3 by ring] at h4
  have h5 := advance_next (g + 1) P
  have h6 := advance_next (g + 1) (P + ku t (g + 3))
  rw [show g + 1 + 1 = g + 2 by ring, show g + 1 - 1 = g by ring] at h5 h6
  constructor <;> omega

/-- the first `A` edges of a path, prolonged backwards by `L` edges of direction `g` -/
def Walk.long {n : ℕ} (w : Walk n) (A : ℕ) (h : A ≤ n) (a1 : 1 ≤ A) (L : ℕ) (g : ℤ) (t : -2 ≤ w.D 0 - g ∧ w.D 0 - g ≤ 2) (low : ∀ i, i ≤ n → advance g (w.p 0) ≤ advance g (w.p i)) : Walk (L + A) where
  p i := if i < L then w.p 0 + ku (L - i) (g + 3) else w.p (i - L)
  D i := if i < L then g else w.D (i - L)
  step i hi := by
    rcases Nat.lt_or_ge i L with q | q
    · have e : w.p 0 + ku (L - i) (g + 3) + u g = w.p 0 + ku (L - (i + 1)) (g + 3) := by
        rw [show L - i = L - (i + 1) + 1 by omega, ← ku_succ]; exact u_opp (by omega)
      rw [if_pos q, if_pos q, e]
      rcases Nat.lt_or_ge (i + 1) L with q' | q'
      · rw [if_pos q']
      · rw [if_neg (by omega), show L - (i + 1) = 0 by omega, ku_zero, show i + 1 - L = 0 by omega]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show i + 1 - L = i - L + 1 by omega]; exact w.step (i - L) (by omega)
  simple i j hij hj := by
    rcases Nat.lt_or_ge j L with q | q
    · rw [if_pos (by omega), if_pos q]; intro e; have := ku_inj e; omega
    · rcases Nat.lt_or_ge i L with q' | q'
      · rw [if_pos q', if_neg (by omega)]; intro e
        have h1 := (back_adv g (w.p 0) (L - i)).1
        rw [e] at h1
        have := low (j - L) (by omega)
        omega
      · rw [if_neg (by omega), if_neg (by omega)]; exact w.simple _ _ (by omega) (by omega)
  turn i hi := by
    rcases Nat.lt_or_ge (i + 1) L with q | q
    · rw [if_pos q, if_pos (by omega)]; omega
    · rcases Nat.lt_or_ge i L with q' | q'
      · rw [if_neg (by omega), if_pos q', show i + 1 - L = 0 by omega]; exact t
      · rw [if_neg (by omega), if_neg (by omega), show i + 1 - L = i - L + 1 by omega]; exact w.turn (i - L) (by omega)

/-- **The base path is prolonged** (1 to 2, 2 to 3, 4 to 5): the new board is there and it is `Fine`, without any hypothesis on distances. -/
theorem Board.turn_long_fine (B : Board) (F : B.Fine) {z : ℕ} (z1 : B.o ≤ z) (z2 : z < B.n) (gz : B.Γ.D z = B.g) (z4 : B.o < z → B.Γ.D (z - 1) = B.g + 1) (b1 : B.g ≤ B.Γ.D (z - 1)) (b2 : B.Γ.D (z - 1) ≤ B.g + 1)
    (rg : 0 ≤ advance (B.g + 1) (u B.g)) (t0 : -2 ≤ B.Γ.D 0 - B.g ∧ B.Γ.D 0 - B.g ≤ 2) (rise : ∀ i, i < B.a → 0 ≤ advance (B.g + 1) (u (B.Γ.D i)))
    (s2 : ∀ i t : ℕ, i < B.a → 1 ≤ t → B.Γ.p i ≠ B.Γ.p z + ku t (B.g + 1)) (s3 : ∀ i t : ℕ, B.a ≤ i → i < z → 1 ≤ t → B.Γ.p i ≠ B.Γ.p z + ku t (B.g + 1))
    (tips : ∀ k t : ℕ, B.a ≤ k → k + 1 < z → B.Γ.D (k + 1) ≠ B.Γ.D k → 1 ≤ t → B.Γ.fin k ≠ B.Γ.p z + ku t (B.g + 1)) {M : ℕ} (hM : B.n + 8 ≤ M) :
    ∃ (A : ℕ) (b : Walk A) (T : B.Turn b B.a (z - B.a) M), T.board.Fine ∧ ∀ i, i < A → b.D i = B.g ∨ ∃ i', i' < B.a ∧ b.D i = B.Γ.D i' := by
  have ao := F.a_lt; have a1 := B.a_pos; have on := B.o_lt
  have ez : B.a + (z - B.a) = z := by omega
  set L := B.n + 1 with hL
  set b := B.Γ.long B.a (by omega) a1 L B.g t0 B.base with hb
  have pn : ∀ i, i < L → b.p i = B.Γ.p 0 + ku (L - i) (B.g + 3) := fun i hi => if_pos hi
  have po : ∀ j, b.p (L + j) = B.Γ.p j := fun j => by
    show (if L + j < L then _ else B.Γ.p (L + j - L)) = _
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
  have Dn : ∀ i, i < L → b.D i = B.g := fun i hi => if_pos hi
  have Do : ∀ j, b.D (L + j) = B.Γ.D j := fun j => by
    show (if L + j < L then _ else B.Γ.D (L + j - L)) = _
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
  have cut : ∀ i, i < L + B.a → i < L ∨ ∃ j, j < B.a ∧ i = L + j := fun i hi => by
    rcases Nat.lt_or_ge i L with q | q
    · exact Or.inl q
    · exact Or.inr ⟨i - L, by omega, by omega⟩
  have low : ∀ i, i < L → advance B.g (b.p i) < advance B.g (B.Γ.p 0) := fun i hi => by
    rw [pn i hi, (back_adv B.g (B.Γ.p 0) (L - i)).1]; omega
  have st : ∀ i, i ≤ B.n → advance (B.g + 1) (b.p 0) + 1 ≤ advance (B.g + 1) (B.Γ.p i) := fun i hi => by
    have l := (B.Γ.lip (B.g + 1) 0 i (by omega)).1
    rw [Nat.zero_add] at l
    rw [pn 0 (by omega), (back_adv B.g (B.Γ.p 0) (L - 0)).2]; omega
  have up : ∀ i, i < L + B.a → 0 ≤ advance (B.g + 1) (u (b.D i)) := fun i hi => by
    rcases cut i hi with q | ⟨j, j1, rfl⟩
    · rw [Dn i q]; exact rg
    · rw [Do]; exact rise j j1
  have T : B.Turn b B.a (z - B.a) M := by
    refine ⟨⟨by omega, by omega, by omega, po B.a, ?_, ?_, ?_, ?_, ?_⟩, ao.le, by omega, by omega, by omega, fun h => ?_, ?_, ?_, ?_, ?_⟩
    · have := B.Γ.turn (B.a - 1) (by omega)
      rw [show B.a - 1 + 1 = B.a by omega] at this
      rw [show L + B.a - 1 = L + (B.a - 1) by omega, Do]; exact this
    · rw [ez]; omega
    · intro i j hi hj
      rcases cut i hi with q | ⟨i', i1, rfl⟩
      · intro e; have l := low i q; rw [e] at l; have := B.base (B.a + j) (by omega); omega
      · rw [po]; exact B.Γ.simple _ _ (by omega) (by omega)
    · intro i t hi ht
      rw [ez]
      rcases cut i hi with q | ⟨i', i1, rfl⟩
      · intro e; have l := low i q; rw [e, advance_side] at l; have := B.base z (by omega); omega
      · rw [po]; exact s2 i' t i1 ht
    · intro j t hj ht; rw [ez]; exact s3 (B.a + j) t (by omega) (by omega) ht
    · rw [ez] at h ⊢; exact z4 h
    · intro i hi
      have := b.rising (j := B.g + 1) up i 0 (by omega)
      rwa [Nat.zero_add] at this
    · intro i hi
      have := b.rising (j := B.g + 1) up (L + B.a - i) i (by omega)
      rwa [show i + (L + B.a - i) = L + B.a by omega] at this
    · intro j hj; have := st (B.a + j) (by omega); omega
    · exact B.far_of z2 (by omega) (by omega) _
  refine ⟨L + B.a, b, T, ?_, fun i hi => ?_⟩
  · refine Board.Turn.fine F T le_rfl ao (by rw [ez]; exact gz) (by rw [ez]; exact b1) (by rw [ez]; exact b2) hM (fun j hj => st _ (by omega)) (fun k t k1 k2 => ?_) (fun i k hi k1 k2 tu => ?_) (fun i hi _ => ?_)
    · rw [ez] at k2 ⊢; exact tips k t k1 k2
    · rcases cut i hi with q | ⟨i', i1, rfl⟩
      · intro e
        have l := low i q
        have q1 : advance B.g (B.Γ.fin k) = advance B.g (B.Γ.p (k + 1)) + adv B.g (ux (B.Γ.D k)) (uy (B.Γ.D k)) := advance_add _ _ _
        have q2 := adv_ge B.g (B.Γ.D k)
        have q3 := F.deep (k + 1) (by omega) (by omega)
        rw [e] at l; omega
      · rw [po]; exact F.ends_ k k1 (by omega) tu i' (by omega)
    · rw [ez]
      rcases cut i hi with q | ⟨i', i1, rfl⟩
      · intro e; have l := low i q; rw [e] at l; have := B.base (z + 1) (by omega); omega
      · rw [po]; exact B.Γ.simple _ _ (by omega) (by omega)
  · rcases cut i hi with q | ⟨i', i1, rfl⟩
    · exact Or.inl (Dn i q)
    · exact Or.inr ⟨i', i1, Do i'⟩

end KagomeFront
