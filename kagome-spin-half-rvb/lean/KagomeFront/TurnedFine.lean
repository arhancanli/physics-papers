/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.TipOff
import KagomeFront.TurnedMove
import KagomeFront.LegalBoard

/-! # Section 9 (b): the new board keeps the invariant `Board.Fine`

`Board.Turn.fine`: the board of `Board.Turn` is `Fine` if the ends of the older lines are neither on the new ray (`tip_off`) nor on the new base path.  `Board.turn_old_fine`: the case of an old base path
(1 to 2, 2 to 3, 4 to 5).  `turned_rear`: the start at the node before the front. -/

namespace KagomeFront

/-- the invariant for the board seen from the node before the front -/
theorem Board.Fine.rearOne {B : Board} (F : B.Fine) (h : B.a < B.o) (e1 : B.Γ.D (B.o - 1) = B.g) (e0 : B.Γ.D B.o = B.g) (h2 : B.a < B.o - 1) : (B.rearOne h e1 e0).Fine where
  a_lt := h2
  deep := F.deep
  far i hi := F.far i (by change i < B.o - 1 at hi; omega)
  turns k k1 k2 := F.turns k k1 (by change k + 1 ≤ B.o - 1 at k2; omega)
  two := F.two
  ends_ := F.ends_
  ends_ne := F.ends_ne

/-- **The new board is `Fine`.** -/
theorem Board.Turn.fine {B : Board} (F : B.Fine) {A a' m M : ℕ} {b : Walk A} (T : B.Turn b a' m M) (aa : B.a ≤ a') (ao : a' < B.o) (gz : B.Γ.D (a' + m) = B.g) (b1 : B.g ≤ B.Γ.D (a' + m - 1))
    (b2 : B.Γ.D (a' + m - 1) ≤ B.g + 1) (M8 : B.n + 8 ≤ M) (strict : ∀ j, j ≤ m → advance (B.g + 1) (b.p 0) + 1 ≤ advance (B.g + 1) (B.Γ.p (a' + j)))
    (tips : ∀ k t, a' ≤ k → k + 1 < a' + m → B.Γ.D (k + 1) ≠ B.Γ.D k → 1 ≤ t → B.Γ.fin k ≠ B.Γ.p (a' + m) + ku t (B.g + 1))
    (under : ∀ i k, i < A → a' ≤ k → k + 1 < a' + m → B.Γ.D (k + 1) ≠ B.Γ.D k → b.p i ≠ B.Γ.fin k) (under' : ∀ i, i < A → B.Γ.D (a' + m - 1) = B.g → b.p i ≠ B.Γ.p (a' + m + 1)) : T.board.Fine := by
  have oc := T.oc; have cn := T.cn; have M1 := T.M1; have m1 := T.sp.m1
  have finM : ∀ j, j < m → (T.sp.walk M).fin (A + j) = B.Γ.fin (a' + j) := fun j hj => by
    show (T.sp.walk M).p (A + (j + 1)) + u ((T.sp.walk M).D (A + j)) = B.Γ.p (a' + (j + 1)) + u (B.Γ.D (a' + j))
    rw [T.mid (show j + 1 ≤ m by omega), T.midD hj]
  have finz : B.Γ.D (a' + m - 1) = B.g → B.Γ.fin (a' + (m - 1)) = B.Γ.p (a' + m + 1) := fun e => by
    rw [B.Γ.step (a' + m) cn, gz]
    show B.Γ.p (a' + (m - 1) + 1) + u (B.Γ.D (a' + (m - 1))) = _
    rw [show a' + (m - 1) + 1 = a' + m by omega, show a' + (m - 1) = a' + m - 1 by omega, e]
  have corner : ∀ k, A ≤ k → k + 1 < A + m + M → (T.sp.walk M).D (k + 1) ≠ (T.sp.walk M).D k →
      ∃ j, k = A + j ∧ ((j + 1 < m ∧ B.Γ.D (a' + j + 1) ≠ B.Γ.D (a' + j)) ∨ (j + 1 = m ∧ B.Γ.D (a' + m - 1) = B.g)) := by
    intro k k1 k2 tu
    obtain ⟨j, rfl⟩ : ∃ j, k = A + j := ⟨k - A, by omega⟩
    refine ⟨j, rfl, ?_⟩
    rcases Nat.lt_or_ge (j + 1) m with h | h
    · left
      refine ⟨h, ?_⟩
      rw [show A + j + 1 = A + (j + 1) by omega, T.midD h, T.midD (show j < m by omega)] at tu
      exact tu
    · rcases Nat.lt_or_ge j m with h' | h'
      · right
        refine ⟨by omega, ?_⟩
        rw [show A + j + 1 = A + m + 0 by omega, T.rayD, T.midD h', show a' + j = a' + m - 1 by omega] at tu
        omega
      · exfalso
        obtain ⟨t, rfl⟩ : ∃ t, j = m + t := ⟨j - m, by omega⟩
        rw [show A + (m + t) + 1 = A + m + (t + 1) by omega, show A + (m + t) = A + m + t by omega, T.rayD, T.rayD] at tu
        exact tu rfl
  have eD : ∀ j, j < m → T.board.Γ.D (A + j) = B.Γ.D (a' + j) := fun j hj => T.midD hj
  have eR : ∀ j, m ≤ j → T.board.Γ.D (A + j) = B.g + 1 := fun j hj => by
    rw [show A + j = A + m + (j - m) by omega]; exact T.rayD _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change A < A + (B.o - a'); omega
  · intro i i1 i2
    change A ≤ i at i1; change i ≤ A + m + M at i2
    change advance (B.g + 1) ((T.sp.walk M).p 0) + 1 ≤ advance (B.g + 1) ((T.sp.walk M).p i)
    rw [T.old (Nat.zero_le _)]
    rcases Nat.lt_or_ge (A + m) i with q | q
    · obtain ⟨t, rfl⟩ : ∃ t, i = A + m + t := ⟨i - (A + m), by omega⟩
      rw [T.ray, (adv_ku_self (B.g + 1) (B.Γ.p (a' + m)) t).1]
      have := strict m le_rfl
      omega
    · obtain ⟨j, rfl⟩ : ∃ j, i = A + j := ⟨i - A, by omega⟩
      rw [T.mid (by omega)]; exact strict j (by omega)
  · intro i hi
    change i < A + (B.o - a') at hi
    change advance (B.g + 1) ((T.sp.walk M).p i) + 8 ≤ advance (B.g + 1) ((T.sp.walk M).p (A + m + M))
    rw [T.ray M, (adv_ku_self (B.g + 1) (B.Γ.p (a' + m)) M).1]
    have ff : ∀ j, j ≤ m → advance (B.g + 1) (B.Γ.p (a' + j)) ≤ advance (B.g + 1) (B.Γ.p (a' + m)) + B.n := fun j hj => by
      have := B.far_of (z := a' + m) (a' := a') (M := B.n + 1) cn (by omega) (by omega) (B.g + 1) j (by omega)
      rw [show a' + (a' + m - a') = a' + m by omega] at this
      push_cast at this
      omega
    rcases Nat.lt_or_ge i A with h | h
    · rw [T.old h.le]
      have h1 := T.slit i h.le
      rw [T.sp.join] at h1
      have h2 := ff 0 (Nat.zero_le _)
      rw [Nat.add_zero] at h2
      omega
    · obtain ⟨j, rfl⟩ : ∃ j, i = A + j := ⟨i - A, by omega⟩
      rw [T.mid (by omega)]
      have := ff j (by omega)
      omega
  · intro k k1 k2
    change A ≤ k at k1; change k + 1 ≤ A + (B.o - a') at k2
    obtain ⟨j, rfl⟩ : ∃ j, k = A + j := ⟨k - A, by omega⟩
    rcases Nat.lt_or_ge (j + 1) m with q | q
    · rw [show A + j + 1 = A + (j + 1) by omega, eD (j + 1) q, eD j (by omega)]; exact F.turns (a' + j) (by omega) (by omega)
    · rw [show A + j + 1 = A + (j + 1) by omega, eR (j + 1) q, eD j (by omega), show a' + j = a' + m - 1 by omega]; omega
  · intro k k1 k2
    change A ≤ k at k1
    obtain ⟨j, rfl⟩ : ∃ j, k = A + j := ⟨k - A, by omega⟩
    rw [show A + j + 1 = A + (j + 1) by omega, show A + j + 2 = A + (j + 2) by omega]
    rcases Nat.lt_or_ge (j + 2) m with q | q
    · rw [eD (j + 1) (by omega), eD j (by omega), eD (j + 2) q]; exact F.two (a' + j) (by omega) (by omega)
    · rw [eR (j + 2) q]
      intro _
      rcases Nat.lt_or_ge (j + 1) m with q' | q'
      · rw [eD (j + 1) q', show a' + (j + 1) = a' + m - 1 by omega]; omega
      · rw [eR (j + 1) q']; omega
  · intro k k1 k2 tu i hi
    change i ≤ A + m + M at hi
    obtain ⟨j, rfl, hc⟩ := corner k k1 k2 tu
    change (T.sp.walk M).p i ≠ (T.sp.walk M).fin (A + j)
    rw [finM j (by omega)]
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases sp_where A m i with h | ⟨j', j1, rfl⟩ | ⟨t, t1, rfl⟩
      · rw [T.old h.le]; exact under i (a' + j) h (by omega) (by omega) h2
      · rw [T.mid j1]; exact F.ends_ (a' + j) (by omega) (by omega) h2 _ (by omega)
      · rw [T.ray t]; exact (tips (a' + j) t (by omega) (by omega) h2 t1).symm
    · rw [show j = m - 1 by omega, finz h2]
      rcases sp_where A m i with h | ⟨j', j1, rfl⟩ | ⟨t, t1, rfl⟩
      · rw [T.old h.le]; exact under' i h h2
      · rw [T.mid j1]; exact B.Γ.simple _ _ (by omega) (by omega)
      · rw [T.ray t]
        intro e
        have q1 := advance_side B.g (B.Γ.p (a' + m)) t
        rw [e, B.Γ.step (a' + m) cn, gz] at q1
        have q2 := (adv_ku_self B.g (B.Γ.p (a' + m)) 1).1
        have q3 := ku_succ 0 B.g (B.Γ.p (a' + m))
        rw [ku_zero] at q3
        rw [q3] at q1
        change advance B.g (B.Γ.p (a' + m) + ku 1 B.g) = _ at q1
        omega
  · intro k k' k1 kk k2 tu tu'
    have k1' : A ≤ k := k1
    have k2' : k' + 1 < A + m + M := k2
    obtain ⟨j, rfl, hc⟩ := corner k k1 (by omega) tu
    obtain ⟨j', rfl, hc'⟩ := corner k' (by omega) k2 tu'
    change (T.sp.walk M).fin (A + j) ≠ (T.sp.walk M).fin (A + j')
    rw [finM j (by omega), finM j' (by omega)]
    obtain ⟨h1, h2⟩ := hc.resolve_right (by omega)
    rcases hc' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact F.ends_ne (a' + j) (a' + j') (by omega) (by omega) (by omega) h2 h4
    · rw [show j' = m - 1 by omega, finz h4]
      exact (F.ends_ (a' + j) (by omega) (by omega) h2 (a' + m + 1) (by omega)).symm

/-- **The old base path stays** (1 to 2, 2 to 3, 4 to 5): the new board is there and it is `Fine`. -/
theorem Board.turn_old_fine (B : Board) (F : B.Fine) {z : ℕ} (z1 : B.o ≤ z) (z2 : z < B.n) (gz : B.Γ.D z = B.g) (z4 : B.o < z → B.Γ.D (z - 1) = B.g + 1) (b1 : B.g ≤ B.Γ.D (z - 1)) (b2 : B.Γ.D (z - 1) ≤ B.g + 1)
    (rise : ∀ i, i < B.a → 0 ≤ advance (B.g + 1) (u (B.Γ.D i))) (strict : ∀ i, B.a ≤ i → i ≤ z → advance (B.g + 1) (B.Γ.p 0) + 1 ≤ advance (B.g + 1) (B.Γ.p i))
    (s2 : ∀ i t : ℕ, i < B.a → 1 ≤ t → B.Γ.p i ≠ B.Γ.p z + ku t (B.g + 1)) (s3 : ∀ i t : ℕ, B.a ≤ i → i < z → 1 ≤ t → B.Γ.p i ≠ B.Γ.p z + ku t (B.g + 1))
    (tips : ∀ k t : ℕ, B.a ≤ k → k + 1 < z → B.Γ.D (k + 1) ≠ B.Γ.D k → 1 ≤ t → B.Γ.fin k ≠ B.Γ.p z + ku t (B.g + 1)) {M : ℕ} (hM : B.n + 8 ≤ M) :
    ∃ T : B.Turn (B.Γ.first B.a (by have := B.a_le; have := B.o_lt; omega)) B.a (z - B.a) M, T.board.Fine := by
  have a1 := F.a_lt
  have ez : B.a + (z - B.a) = z := by omega
  refine ⟨B.turn_old a1 z1 z2 z4 (by omega) b2 rise (fun i i1 i2 => by have := strict i i1 i2; omega) s2 s3 (by omega), ?_⟩
  refine Board.Turn.fine F _ le_rfl a1 (by rw [ez]; exact gz) (by rw [ez]; exact b1) (by rw [ez]; exact b2) hM (fun j hj => strict _ (by omega) (by omega)) (fun k t k1 k2 => ?_) (fun i k hi k1 k2 tu => ?_) (fun i hi _ => ?_)
  · rw [ez] at k2 ⊢; exact tips k t k1 k2
  · exact F.ends_ k k1 (by omega) tu i (by omega)
  · rw [ez]; exact B.Γ.simple _ _ (by omega) (by omega)

variable {c : Params} {K Kf : ℝ} {Λ : Law} {ι : Type*} [Fintype ι] {C : Coins (State c K Kf Λ) ι}

/-- **Step (b), the start at the node before the front**, for `g = 1, 2, 4`: the last two edges of the chain lie on the last ray, or the last one does and the one before has the direction `g + 1`. -/
theorem turned_rear (h : Room c K Kf) (K3 : 0 ≤ c.K₃) (hK : K ≤ c.η * Kf) {s : State c K Kf Λ} (p : s.ph = 1 ∨ s.ph = 2 ∨ s.ph = 4) (ns : ¬ s.start) (sf : (ruleOf C).safe c s) (S : (ruleOf C).Sector c s)
    (R : Round s) (d : Due s) (E : s.B.Tagged s.tag) (U : Under s) (F : s.B.Fine) (ao : s.B.a < s.B.o - 1) (e1 : s.B.Γ.D (s.B.o - 1) = s.B.g) (e0 : s.B.Γ.D s.B.o = s.B.g)
    (e2 : s.B.Γ.D (s.B.o - 2) = s.B.g ∨ s.B.Γ.D (s.B.o - 2) = s.B.g + 1) {M : ℕ} (hM : s.B.n + 8 ≤ M) :
    ∃ T : (s.B.rearOne F.a_lt e1 e0).Turn (s.B.Γ.first s.B.a (by have := s.B.a_le; have := s.B.o_lt; omega)) s.B.a (s.B.o - 1 - s.B.a) M, T.board.Fine := by
  have g := s.dir_eq
  rw [if_pos (by omega)] at g
  have on := s.B.o_lt
  have ray : ∀ k, s.B.o - 1 ≤ k → k < s.B.n → s.B.Γ.D k = s.B.g := by
    intro k k1 k2
    rcases Nat.eq_or_lt_of_le k1 with q | q
    · rw [← q]; exact e1
    · obtain ⟨m, rfl⟩ : ∃ m, k = s.B.o + m := ⟨k - s.B.o, by omega⟩
      clear q k1
      induction m with
      | zero => exact e0
      | succ m ih =>
        have i1 := ih (by omega)
        have r := s.B.right (s.B.o + m) (by omega) (by omega)
        have := s.B.plan_ge (s.B.n - (s.B.o + (m + 1)) - 1) (s.B.o + (m + 1)) (by omega) (by omega)
        rw [show s.B.o + m + 1 = s.B.o + (m + 1) by omega] at r
        omega
  have eo : s.B.o - 1 - 1 = s.B.o - 2 := by omega
  have b1 : s.B.g ≤ s.B.Γ.D (s.B.o - 1 - 1) := by rw [eo]; omega
  have b2 : s.B.Γ.D (s.B.o - 1 - 1) ≤ s.B.g + 1 := by rw [eo]; omega
  have hn := h.n; have hf := h.Kf2
  have rise : ∀ i, i < s.B.a → 0 ≤ advance (s.B.g + 1) (u (s.B.Γ.D i)) := by
    intro i hi
    rcases p with q | q | q
    · rw [g, q]; rcases U.b1 (by omega) (by omega) i hi with f | f <;> rw [f] <;> decide
    · rw [g, q]; rcases U.b1 (by omega) (by omega) i hi with f | f <;> rw [f] <;> decide
    · rw [g, q, U.b4 (by omega) i hi]; decide
  have low : av (s.B.g + 1) (s.B.Γ.p 0) ≤ -(2 * c.n) := by
    rcases p with q | q | q
    · rw [g, q]; exact (U.d1 (by omega) (by omega)).1
    · rw [g, q]; exact (U.d1 (by omega) (by omega)).2
    · rw [g, q]; exact U.d4 (by omega)
  refine (s.B.rearOne F.a_lt e1 e0).turn_old_fine (F.rearOne F.a_lt e1 e0 ao) (z := s.B.o - 1) le_rfl (by change s.B.o - 1 < s.B.n; omega) (ray _ le_rfl (by omega)) (fun q => absurd q (lt_irrefl _)) b1 b2 rise (fun i i1 i2 => ?_)
    (fun i t hi _ => ray_base h K3 ns (by omega) sf (by omega) (by omega) (Nat.le_of_lt hi)) (fun i t i1 i2 ht => ray_chain h hK (by omega) ns S d R E (by omega) (by omega) ray (by omega) b2 i1 i2 ht)
    (fun k t k1 k2 tu ht => tip_off h hK (by omega) ns S d R E (by omega) (by omega) ray b1 b2 k1 k2 tu (fun i hi => F.ends_ k k1 (by omega) tu i hi) ht) hM
  have q := U.small i i1 (by omega) (s.B.g + 1)
  unfold av at q low
  have : ((advance (s.B.g + 1) (s.B.Γ.p 0) : ℤ) : ℝ) + 1 ≤ ((advance (s.B.g + 1) (s.B.Γ.p i) : ℤ) : ℝ) := by linarith
  show advance (s.B.g + 1) (s.B.Γ.p 0) + 1 ≤ advance (s.B.g + 1) (s.B.Γ.p i)
  exact_mod_cast this

end KagomeFront
