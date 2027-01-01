/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.CutModel
import KagomeFront.LineB.Turn
import KagomeFront.TurnedReady

/-! # A raise keeps what is cut, and the complete example

Made by text replacement (1 Jan 2027, not kept as a script) from `Ready.seen`, `ready_board`, `ready_move`, `turned_lawF`, `Past.Fits.turn`, `turned_K` with more in the conclusion, the proofs are the same.  New: if the front is not put back, the plan comes to its last ray from `g + 1`, so a raise makes no corner
whose overshoot is not cut (`chain_turn`); the new memory is the old memory with a piece of the old chain.  `turnCut`: `TurnCut`.  **`leftE_model`**: all hypotheses of `plain_half_E` hold at once, for the lines A, B, C, in a model where chain, memory and circuit are really cut. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Pic Cost Win

/-- the chain after a raise -/
theorem chain_turn {s t : Board} {e y m : ℕ} (o1 : y ≤ s.o) (o2 : s.o ≤ y + 1) (yn : y + e < s.n) (last' : ∀ k, t.o + e ≤ k → k < t.n → t.Γ.D k = t.g) (g' : t.g = s.g + 1) (en : t.o + e < t.n) (dn : ∀ i, i < e → t.Γ.D (t.o + i) = s.Γ.D (y + i)) (last : ∀ k, y + e ≤ k → k < s.n → s.Γ.D k = s.g)
    (he : 0 < e → y = s.o) (f1 : y = s.o → s.Γ.D (y + e - 1) = s.g + 1) (f2 : s.g ≤ s.Γ.D (y + e - 1)) (f3 : s.Γ.D (y + e - 1) ≤ s.g + 1) (m0 : t.o = t.a + m) (m1 : m ≤ y - s.a) (mD : ∀ j, j < m → t.Γ.D (t.o - 1 - j) = s.Γ.D (y - 1 - j)) (ay : s.a ≤ y)
    (nodes : ∀ j, j ≤ m → t.Γ.p (t.o - j) = s.Γ.p (y - j)) : ∀ q ∈ t.chainCut, q ∈ s.chainCut := by
  rintro q ⟨k, k1, k2, hq⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j, j < m ∧ k = t.o - 1 - j := ⟨t.o - 1 - k, by omega, by omega⟩
  have n1 := nodes (j + 1) hj
  have n0 := nodes j hj.le
  rw [show t.o - (j + 1) = t.o - 1 - j by omega, show y - (j + 1) = y - 1 - j by omega] at n1
  rw [show t.o - 1 - j + 1 = t.o - j by omega, n1, n0, mD j hj] at hq
  have key : s.Γ.D (y - j) ≠ s.Γ.D (y - 1 - j) → q ∈ fine (s.Γ.p (y - j)) (dir6 (s.Γ.D (y - 1 - j))) → q ∈ s.chainCut := fun c h => ⟨y - 1 - j, by omega, by omega, Or.inr ⟨by rw [show y - 1 - j + 1 = y - j by omega]; exact c, by rw [show y - 1 - j + 1 = y - j by omega]; exact h⟩⟩
  rcases hq with h | ⟨c, h⟩
  · exact ⟨y - 1 - j, by omega, by omega, Or.inl h⟩
  rcases Nat.eq_zero_or_pos j with rfl | j0
  · simp only [Nat.sub_zero] at c h key
    rcases Nat.eq_zero_or_pos e with rfl | e0
    · rw [last' t.o (by omega) (by omega), g'] at c
      simp only [Nat.add_zero] at f1 f2 f3
      have yo : y ≠ s.o := fun q => c (f1 q).symm
      have d : s.Γ.D (y - 1) = s.Γ.D y := by rw [last y (by omega) (by omega)]; omega
      rw [d] at h
      exact ⟨y, by omega, by omega, Or.inl h⟩
    · have := dn 0 e0
      simp only [Nat.add_zero] at this
      rw [this] at c
      exact key c h
  · have := mD (j - 1) (by omega)
    rw [show t.o - 1 - (j - 1) = t.o - j by omega, show y - 1 - (j - 1) = y - j by omega] at this
    rw [this] at c
    exact key c h

section
variable {B : Board}

theorem Board.Ready.seen2 (rd : B.Ready) (F : B.Fine) (a2 : B.a < B.o - 1) : ∃ (B₁ : Board) (z : ℕ), B₁.Fine ∧ (∀ i, B₁.Γ.p i = B.Γ.p i) ∧ (∀ i, B₁.Γ.D i = B.Γ.D i) ∧ B₁.g = B.g ∧ B₁.a = B.a ∧ B₁.n = B.n ∧
    B₁.o ≤ B.o ∧ B.o ≤ B₁.o + 1 ∧ B₁.o ≤ z ∧ z < B.n ∧ B.o ≤ z + 1 ∧ (∀ k, z ≤ k → k < B.n → B.Γ.D k = B.g) ∧ ((B₁.o < z → B₁.o = B.o) ∧ (B₁.o = B.o → B.Γ.D (z - 1) = B.g + 1)) ∧ (B₁.o < z → B.Γ.D (z - 1) = B.g + 1) ∧
    B.g ≤ B.Γ.D (z - 1) ∧ B.Γ.D (z - 1) ≤ B.g + 1 := by
  obtain ⟨z, c1, c2, c3, c4, c5⟩ := rd.node
  rcases Nat.lt_or_ge z B.o with q | q
  · obtain rfl : z = B.o - 1 := by omega
    have e1 := c3 (B.o - 1) le_rfl c2
    have e0 := c3 B.o (by omega) B.o_lt
    exact ⟨B.rearOne F.a_lt e1 e0, B.o - 1, F.rearOne F.a_lt e1 e0 a2, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, Nat.sub_le _ _, c1, le_rfl, c2, c1, c3, ⟨fun x => absurd x (lt_irrefl _), fun x => absurd (show B.o - 1 = B.o from x) (by omega)⟩, fun x => absurd x (lt_irrefl _),
      by omega, by omega⟩
  · exact ⟨B, z, F, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, le_rfl, Nat.le_succ _, q, c2, c1, c3, ⟨fun _ => rfl, fun _ => c5 q⟩, fun _ => c5 q, by omega, by omega⟩
end

section
variable {c : Params} {K Kf : ℝ} {Λ : Law} {ι : Type*} [Fintype ι] {C : Coins (State c K Kf Λ) ι} (h : Room c K Kf)
include h

theorem ready_board2 (K3 : 0 ≤ c.K₃) (hK : K ≤ c.η * Kf) {s : State c K Kf Λ} (h4 : s.ph ≤ 4) (ns : ¬ s.start) (sf : (ruleOf C).safe c s) (S : (ruleOf C).Sector c s) (R : Round s) (d : Due s)
    (E : s.B.Tagged s.tag) (U : s.B.Base s.ph) (F : s.B.Fine) (rd : s.B.Ready) (N : ℕ) :
    ∃ (B₁ : Board) (z A : ℕ) (b : Walk A) (a' M : ℕ) (T : B₁.Turn b a' (z - a') M), T.board.Fine ∧ (∀ i, B₁.Γ.p i = s.B.Γ.p i) ∧ (∀ i, B₁.Γ.D i = s.B.Γ.D i) ∧ B₁.g = s.B.g ∧ B₁.n = s.B.n ∧
      B₁.o ≤ s.B.o ∧ s.B.o ≤ B₁.o + 1 ∧ B₁.o ≤ z ∧ z < s.B.n ∧ (∀ k, z ≤ k → k < s.B.n → s.B.Γ.D k = s.B.g) ∧ c.η * ((z : ℝ) - B₁.o) ≤ s.V - c.η * ((s.B.rr : ℤ) : ℝ) + K ∧ ((B₁.o < z → B₁.o = s.B.o ∧ s.B.Γ.D (z - 1) = s.B.g + 1) ∧ (B₁.o = s.B.o → s.B.Γ.D (z - 1) = s.B.g + 1) ∧ s.B.g ≤ s.B.Γ.D (z - 1) ∧ s.B.Γ.D (z - 1) ≤ s.B.g + 1) ∧ s.B.a ≤ a' ∧
      a' + 1 < s.B.o ∧ a' < B₁.o ∧ N ≤ M ∧
      (s.ph ≤ 2 → a' = s.B.a) ∧ (3 ≤ s.ph → ∃ i i' : ℕ, s.B.Γ.p a' = (-(i' : ℤ), (i : ℤ) + i')) ∧
      (s.ph ≤ 2 → ∀ i, i < A → b.D i = 1 ∨ b.D i = 2) ∧ (3 ≤ s.ph → ∀ i, i < A → b.D i = 4) := by
  have al := F.a_lt
  have on := s.B.o_lt
  have a2 : s.B.a < s.B.o - 1 := by
    have ga := plan_off' h K3 ns (by omega) sf (k := s.B.o - 1) (by omega) (by omega)
    rcases Nat.eq_or_lt_of_le (show s.B.a ≤ s.B.o - 1 by omega) with e | e
    · rw [← e] at ga; exact absurd ga (lt_irrefl _)
    · exact e
  obtain ⟨B₁, z, F₁, hp, hD, hg, ha, hn', o1, o2, z1, z2, z0, z3, ⟨zo, zf⟩, z4, b1, b2⟩ := rd.seen2 F a2
  have g := s.dir_eq
  rw [if_pos (by omega)] at g
  have sh : c.η * ((z : ℝ) - B₁.o) ≤ s.V - c.η * ((s.B.rr : ℤ) : ℝ) + K := by
    rcases Nat.eq_or_lt_of_le z1 with e | e
    · have := short_before h ns (by omega) le_rfl on (fun q => absurd q (lt_irrefl _))
      rw [sub_self, mul_zero] at this
      rw [← e, sub_self, mul_zero]; exact this
    · rw [zo e]; exact short_before h ns (by omega) (by omega) z2 (fun _ => z4 e)
  have zz : B₁.o < z → B₁.o = s.B.o ∧ s.B.Γ.D (z - 1) = s.B.g + 1 := fun x => ⟨zo x, z4 x⟩
  have a0 := s.B.a_pos
  have chain' : ∀ i t : ℕ, s.B.a ≤ i → i < z → 1 ≤ t → B₁.Γ.p i ≠ B₁.Γ.p z + ku t (B₁.g + 1) := fun i t i1 i2 ht => by
    rw [hp, hp, hg]; exact ray_chain h hK (by omega) ns S d R E z0 z2 z3 (by omega) b2 i1 i2 ht
  have base' : ∀ i t : ℕ, i < B₁.a → 1 ≤ t → B₁.Γ.p i ≠ B₁.Γ.p z + ku t (B₁.g + 1) := fun i t hi _ => by
    rw [hp, hp, hg]; exact ray_base h K3 ns (by omega) sf z0 z2 (by omega)
  have tips' : ∀ k t : ℕ, s.B.a ≤ k → k + 1 < z → B₁.Γ.D (k + 1) ≠ B₁.Γ.D k → 1 ≤ t → B₁.Γ.fin k ≠ B₁.Γ.p z + ku t (B₁.g + 1) := fun k t k1 k2 tu ht => by
    have tu' : s.B.Γ.D (k + 1) ≠ s.B.Γ.D k := fun e => tu (by rw [hD, hD]; exact e)
    have f : B₁.Γ.fin k = s.B.Γ.fin k := by
      show B₁.Γ.p (k + 1) + u (B₁.Γ.D k) = s.B.Γ.p (k + 1) + u (s.B.Γ.D k)
      rw [hp, hD]
    rw [f, hp, hg]
    exact tip_off h hK (by omega) ns S d R E z0 z2 z3 b1 b2 k1 k2 tu' (fun i hi => F.ends_ k k1 (by omega) tu' i hi) ht
  have b1' : B₁.g ≤ B₁.Γ.D (z - 1) := by rw [hg, hD]; exact b1
  have b2' : B₁.Γ.D (z - 1) ≤ B₁.g + 1 := by rw [hg, hD]; exact b2
  have z3' : ∀ k, z ≤ k → k < B₁.n → B₁.Γ.D k = B₁.g := fun k k1 k2 => by rw [hD, hg]; exact z3 k k1 (by omega)
  have z4' : B₁.o < z → B₁.Γ.D (z - 1) = B₁.g + 1 := fun e => by rw [hD, hg]; exact z4 e
  have z2' : z < B₁.n := by omega
  have a1 := F₁.a_lt
  rcases (show s.ph = 0 ∨ (s.ph = 1 ∨ s.ph = 2) ∨ s.ph = 3 ∨ s.ph = 4 by omega) with p | p | p | p
  · have g0 : B₁.g = 0 := by rw [hg, g, p]; rfl
    obtain ⟨T, FT⟩ := B₁.turn_first_fine F₁ g0 (fun i hi => by rw [hD]; exact U.1 p i (by omega)) (fun i i1 i2 => by rw [hD]; have := E i (by omega) (by omega); omega) z1 z2' z3' z4' b1' b2'
      (fun k t k1 k2 => tips' k t (by omega) k2) (r := B₁.n) (q := 1) (M := B₁.n + 8 + N) le_rfl le_rfl (by omega)
    refine ⟨B₁, z, _, _, B₁.a, _, T, FT, hp, hD, hg, hn', o1, o2, z1, z2, z3, sh, ⟨zz, zf, b1, b2⟩, by omega, by omega, a1, by omega, fun _ => ha, fun _ => by omega, fun _ i _ => ?_, fun _ => by omega⟩
    show (if i < B₁.n then (1 : ℤ) else 2) = 1 ∨ (if i < B₁.n then (1 : ℤ) else 2) = 2
    split_ifs <;> simp
  · have D := U.2.1 (by omega) (by omega)
    have g1 : B₁.g = 1 ∨ B₁.g = 2 := by omega
    have d0 := D 0 (by omega)
    obtain ⟨A, b, T, FT, bD⟩ := B₁.turn_long_fine F₁ z1 z2' (z3' z le_rfl z2') z4' b1' b2' (by rcases g1 with e | e <;> rw [e] <;> decide) (by rw [hD]; omega)
      (fun i hi => by rw [hD]; rcases g1 with e | e <;> rcases D i (by omega) with f | f <;> rw [e, f] <;> decide) base' (fun i t i1 => chain' i t (by omega)) (fun k t k1 => tips' k t (by omega)) (M := B₁.n + 8 + N) (by omega)
    refine ⟨B₁, z, A, b, B₁.a, _, T, FT, hp, hD, hg, hn', o1, o2, z1, z2, z3, sh, ⟨zz, zf, b1, b2⟩, by omega, by omega, a1, by omega, fun _ => ha, fun _ => by omega, fun _ i hi => ?_, fun _ => by omega⟩
    rcases bD i hi with f | ⟨i', i1, f⟩
    · rw [f]; exact g1
    · rw [f, hD]; exact D i' (by omega)
  · have g3 : B₁.g = 3 := by rw [hg, g, p]; rfl
    obtain ⟨a', a3, a4, x0, y0, after, e1, e2⟩ := last_cross h hK p ns S d R
    have a5 : a' < s.B.o - 1 := by
      have pp := plan_pos' h hK (by omega) ns S d (k := s.B.o - 1) (by omega) (by omega)
      rw [← hg, g3, (adv_xy _).2.2.2.1] at pp
      rcases Nat.eq_or_lt_of_le (show a' ≤ s.B.o - 1 by omega) with e | e
      · rw [← e, x0] at pp; omega
      · exact e
    have up := after_cross h R E p a3 after
    obtain ⟨T, FT⟩ := B₁.turn_h_fine F₁ g3 (a' := a') (by omega) (by omega) z1 z2' z3' z4' b1' b2' (by rw [hp]; exact x0) (fun i i1 i2 => by rw [hp]; exact after i i1 (by omega)) (by rw [hD]; exact ⟨e1, e2⟩)
      (fun i i1 i2 => by rw [hD]; exact up i i1 (by omega)) (fun i t i1 => chain' i t (by omega)) (fun k t k1 => tips' k t (by omega)) (A := B₁.n) (M := B₁.n + 8 + N) le_rfl (by omega)
    refine ⟨B₁, z, _, _, a', _, T, FT, hp, hD, hg, hn', o1, o2, z1, z2, z3, sh, ⟨zz, zf, b1, b2⟩, a3, by omega, by omega, by omega, fun _ => by omega, fun _ => ⟨(s.B.Γ.p a').2.toNat, 0, ?_⟩, fun _ => by omega, fun _ _ _ => rfl⟩
    apply Prod.ext
    · change (s.B.Γ.p a').1 = -((0 : ℕ) : ℤ); rw [x0]; rfl
    · change (s.B.Γ.p a').2 = (((s.B.Γ.p a').2.toNat : ℕ) : ℤ) + ((0 : ℕ) : ℤ); omega
  · have D := U.2.2 (by omega)
    have g1 : B₁.g = 4 := by omega
    have d0 := D 0 (by omega)
    obtain ⟨A, b, T, FT, bD⟩ := B₁.turn_long_fine F₁ z1 z2' (z3' z le_rfl z2') z4' b1' b2' (by rw [g1]; decide) (by rw [hD]; omega) (fun i hi => by rw [hD, g1, D i (by omega)]; decide) base'
      (fun i t i1 => chain' i t (by omega)) (fun k t k1 => tips' k t (by omega)) (M := B₁.n + 8 + N) (by omega)
    refine ⟨B₁, z, A, b, B₁.a, _, T, FT, hp, hD, hg, hn', o1, o2, z1, z2, z3, sh, ⟨zz, zf, b1, b2⟩, by omega, by omega, a1, by omega, fun _ => by omega, fun _ => ?_, fun _ => by omega, fun _ i hi => ?_⟩
    · rw [ha]; exact s.above (by omega) (by omega)
    · rcases bD i hi with f | ⟨i', i1, f⟩
      · rw [f]; exact g1
      · rw [f, hD]; exact D i' (by omega)

theorem ready_move2 (K3 : 0 ≤ c.K₃) (hK : K ≤ c.η * Kf) {K' : ℝ} (hK' : 0 ≤ K') (hK2 : 2 + K' / c.η + K ≤ c.K₂) {s : State c K Kf Λ} (h4 : s.ph ≤ 4) (tn : s.turn) (ns : ¬ s.start) (sf : (ruleOf C).safe c s)
    (S : (ruleOf C).Sector c s) (R : Round s) (d : Due s) (E : s.B.Tagged s.tag) (U : s.B.Base s.ph) (F : s.B.Fine) (rd : s.B.Ready) :
    ∃ (B' : Board) (tag' : ℕ → ℕ) (e y : ℕ), B'.Fine ∧ B'.g = s.B.g + 1 ∧ B'.o + e < B'.n ∧ (∀ k, B'.o + e ≤ k → k < B'.n → B'.Γ.D k = B'.g) ∧ B'.Tagged tag' ∧ B'.Base (s.ph + 1) ∧
      (y ≤ s.B.o ∧ s.B.o ≤ y + 1 ∧ y + e < s.B.n ∧ (∀ i, i < e → B'.Γ.D (B'.o + i) = s.B.Γ.D (y + i)) ∧ (∀ k, y + e ≤ k → k < s.B.n → s.B.Γ.D k = s.B.g) ∧
        ((0 < e → y = s.B.o ∧ s.B.Γ.D (y + e - 1) = s.B.g + 1) ∧ (y = s.B.o → s.B.Γ.D (y + e - 1) = s.B.g + 1) ∧ s.B.g ≤ s.B.Γ.D (y + e - 1) ∧ s.B.Γ.D (y + e - 1) ≤ s.B.g + 1) ∧ B'.Γ.p B'.o = s.B.Γ.p y ∧ ∃ m, B'.o = B'.a + m ∧ m ≤ y - s.B.a ∧ (0 < e → 2 ≤ m) ∧ ∀ j, j < m → B'.Γ.D (B'.o - 1 - j) = s.B.Γ.D (y - 1 - j)) ∧
      ∀ (V' : ℝ) (late' : Prop) (mk : Λ.Mark), c.η * ((B'.n : ℝ) - B'.o) ≤ V' + K → V' ≤ c.η * ((B'.n : ℝ) - B'.o) + K + K' * e →
        ((∀ k, B'.o + 1 ≤ k → k < B'.n → B'.Γ.D k = B'.g) → V' ≤ c.η * ((B'.n : ℝ) - B'.o) + K) →
        (late' ↔ 2 * av (B'.g - 1) (B'.Γ.p B'.o) ≤ av B'.g (B'.Γ.p B'.o)) → Λ.legal (s.ph + 1) (s.clock + 1) False late' False V' B' tag' mk →
        ∃ t : State c K Kf Λ, TurnMove s t ∧ t.B = B' ∧ t.tag = tag' ∧ t.V = V' := by
  obtain ⟨k, hk⟩ := exists_nat_ge (c.n + |av (s.B.g + 1) (s.B.Γ.p s.B.o)| + |av (s.B.g + 1) (s.B.Γ.p (s.B.o - 1))| + ((s.B.n : ℕ) : ℝ))
  obtain ⟨B₁, z, A, b, a', M, T, FT, hp, hD, hg, hn', o1, o2, z1, z2, z3, sh, ⟨zz, zf⟩, a1, a5, a2, NM, low2, hi3, new2, new3⟩ := ready_board2 h K3 hK h4 ns sf S R d E U F rd k
  have g := s.dir_eq
  rw [if_pos (by omega)] at g
  have hη := h.η; have hn := h.n; have hf := h.Kf2; have k1 := h.K₁; have k0 := h.K0; have kJ := h.J
  have az : a' + (z - a') = z := by omega
  have front : T.board.Γ.p T.board.o = s.B.Γ.p B₁.o := by
    change (T.sp.walk M).p (A + (B₁.o - a')) = _
    rw [T.mid (by omega), show a' + (B₁.o - a') = B₁.o by omega, hp]
  have goal : T.board.Γ.p T.board.n = s.B.Γ.p z + ku M (s.B.g + 1) := by
    change (T.sp.walk M).p (A + (z - a') + M) = _
    rw [T.ray M, az, hp, hg]
  have foot : T.board.Γ.p T.board.a = s.B.Γ.p a' := by
    change (T.sp.walk M).p A = _
    rw [T.old le_rfl, T.sp.join, hp]
  have nodes : ∀ i, i ≤ B₁.o - a' → T.board.Γ.p (T.board.a + i) = s.B.Γ.p (a' + i) := fun i hi => (T.mid (by omega)).trans (hp _)
  have numb : ((T.board.n : ℕ) : ℝ) - ((T.board.o : ℕ) : ℝ) = M + ((z : ℝ) - B₁.o) := by
    have : (T.board.n : ℤ) - T.board.o = M + ((z : ℤ) - B₁.o) := by
      change ((A + (z - a') + M : ℕ) : ℤ) - ((A + (B₁.o - a') : ℕ) : ℤ) = _; omega
    exact_mod_cast this
  have e0 : (((z - B₁.o : ℕ) : ℕ) : ℝ) = (z : ℝ) - B₁.o := by rw [Nat.cast_sub z1]
  have reach : av (s.B.g + 1) (s.B.Γ.p B₁.o) - ((z : ℝ) - B₁.o) + M ≤ av (s.B.g + 1) (T.board.Γ.p T.board.n) := by
    have l := (abs_le.mp (s.B.Γ.near (s.B.g + 1) z1 (show z ≤ B₁.o + (z - B₁.o) by omega) z2.le)).1
    rw [e0] at l
    have q : av (s.B.g + 1) (T.board.Γ.p T.board.n) = av (s.B.g + 1) (s.B.Γ.p z) + M := by
      rw [goal]; unfold av; rw [(adv_ku_self (s.B.g + 1) (s.B.Γ.p z) M).1]; push_cast; ring
    linarith
  have zn : (z : ℝ) ≤ s.B.n := by exact_mod_cast z2.le
  have o0 : (0 : ℝ) ≤ B₁.o := Nat.cast_nonneg _
  have zo : (0 : ℝ) ≤ (z : ℝ) - B₁.o := by have : (B₁.o : ℝ) ≤ z := by exact_mod_cast z1
                                           linarith
  have n1 : -(|av (s.B.g + 1) (s.B.Γ.p s.B.o)| + |av (s.B.g + 1) (s.B.Γ.p (s.B.o - 1))|) ≤ av (s.B.g + 1) (s.B.Γ.p B₁.o) := by
    have q1 := neg_abs_le (av (s.B.g + 1) (s.B.Γ.p s.B.o)); have q2 := neg_abs_le (av (s.B.g + 1) (s.B.Γ.p (s.B.o - 1)))
    have q3 := abs_nonneg (av (s.B.g + 1) (s.B.Γ.p s.B.o)); have q4 := abs_nonneg (av (s.B.g + 1) (s.B.Γ.p (s.B.o - 1)))
    rcases (show B₁.o = s.B.o ∨ B₁.o = s.B.o - 1 by omega) with e | e <;> rw [e] <;> linarith
  have tg : T.board.Tagged (fun i => s.tag (a' + (i - A))) := by
    refine E.part (a' := a') (m := B₁.o - a') a1 rfl (by omega) (fun i hi => (T.midD (by omega)).trans (hD _)) (fun i _ => ?_)
    change s.tag (a' + (A + i - A)) = _
    rw [show A + i - A = i by omega]
  have BB : T.board.Base (s.ph + 1) := by
    refine ⟨fun p => absurd p (Nat.succ_ne_zero _), fun _ p i hi => ?_, fun p i hi => ?_⟩
    · have q := new2 (by omega) i hi
      have e := spD_base B₁.Γ b a' (z - a') (B₁.g + 1) hi
      change spD B₁.Γ b a' (z - a') (B₁.g + 1) i = 1 ∨ spD B₁.Γ b a' (z - a') (B₁.g + 1) i = 2
      rw [e]; exact q
    · have q := new3 (by omega) i hi
      have e := spD_base B₁.Γ b a' (z - a') (B₁.g + 1) hi
      change spD B₁.Γ b a' (z - a') (B₁.g + 1) i = 4
      rw [e]; exact q
  refine ⟨T.board, fun i => s.tag (a' + (i - A)), z - B₁.o, B₁.o, FT, by change B₁.g + 1 = _; rw [hg], ?_, ?_, tg, BB, ⟨o1, o2, by omega, fun i hi => ?_, fun i j1 j2 => z3 i (by omega) j2,
    ⟨fun x => ⟨(zz (by omega)).1, by rw [show B₁.o + (z - B₁.o) - 1 = z - 1 by omega]; exact (zz (by omega)).2⟩, by rw [show B₁.o + (z - B₁.o) - 1 = z - 1 by omega]; exact zf⟩, front, ⟨B₁.o - a', rfl, by omega, fun x => by have := (zz (by omega)).1; omega, fun j hj => ?_⟩⟩, fun V' late' mk v1 v2 v3 hl leg => ?_⟩
  · have := T.M1; change A + (B₁.o - a') + (z - B₁.o) < A + (z - a') + M; omega
  · intro i j1 j2
    change A + (B₁.o - a') + (z - B₁.o) ≤ i at j1
    obtain ⟨t, rfl⟩ : ∃ t, i = A + (z - a') + t := ⟨i - (A + (z - a')), by omega⟩
    exact T.rayD t
  · change (T.sp.walk M).D (A + (B₁.o - a') + i) = _
    rw [show A + (B₁.o - a') + i = A + (B₁.o - a' + i) by omega, T.midD (by omega), hD, show a' + (B₁.o - a' + i) = B₁.o + i by omega]
  · change (T.sp.walk M).D (A + (B₁.o - a') - 1 - j) = _
    rw [show A + (B₁.o - a') - 1 - j = A + (B₁.o - a' - 1 - j) by omega, T.midD (by omega), hD, show a' + (B₁.o - a' - 1 - j) = B₁.o - 1 - j by omega]
  · refine ⟨⟨s.ph + 1, s.clock + 1, False, late', False, V', T.board, fun i => s.tag (a' + (i - A)), ?_, fun p => ?_, fun p _ => ?_, fun _ _ => v1, fun _ _ => v3, fun _ _ => hl.mpr, False.elim,
      fun i j1 j2 => ?_, fun i j j1 j2 j3 => ?_, mk, leg, fun p => by omega⟩, ⟨tn, h4, rfl, fun x => x, ⟨a', B₁.o - a', a1, rfl, by omega, by omega, fun i hi => ⟨nodes i hi, ?_⟩⟩, ?_, ?_, fun x => ?_⟩, rfl, rfl, rfl⟩
    · change B₁.g + 1 = _; rw [if_pos (by omega), hg, g]; push_cast; ring
    · obtain ⟨i, i', e, -⟩ := s.below (by omega)
      rw [foot, low2 (by omega)]; exact ⟨i, i', e, fun p' => by omega⟩
    · rw [foot]; exact hi3 (by omega)
    · change A ≤ i at j1; change i ≤ A + (B₁.o - a') at j2
      have := s.tag_le (a' + (i - A)) (by omega) (by omega); omega
    · change A ≤ i at j1; change j ≤ A + (B₁.o - a') at j3
      exact s.tag_mono _ _ (by omega) (by omega) (by omega)
    · change s.tag (a' + (A + i - A)) = _
      rw [show A + i - A = i by omega]
    · change c.n ≤ av (s.B.g + 1) (T.board.Γ.p T.board.n)
      have : (k : ℝ) ≤ M := by exact_mod_cast NM
      linarith
    · change V' ≤ c.η * (av (s.B.g + 1) (T.board.Γ.p T.board.n) - av (s.B.g + 1) (T.board.Γ.p T.board.o)) + c.K₂ * (1 + (s.V - c.η * ((s.B.rr : ℤ) : ℝ)) + c.K₁)
      rw [front]
      rw [numb, e0] at v2
      have r1 := mul_le_mul_of_nonneg_left reach hη.le
      set X := s.V - c.η * ((s.B.rr : ℤ) : ℝ)
      set y := (z : ℝ) - B₁.o
      have y1 : 0 ≤ c.η * y := mul_nonneg hη.le zo
      have r2 : K' * y = K' / c.η * (c.η * y) := by field_simp
      have r3 : K' / c.η * (c.η * y) ≤ K' / c.η * (X + K) := mul_le_mul_of_nonneg_left sh (div_nonneg hK' hη.le)
      have r4 : (2 + K' / c.η + K) * (1 + X + c.K₁) ≤ c.K₂ * (1 + X + c.K₁) := mul_le_mul_of_nonneg_right hK2 (by linarith)
      have r5 : 0 ≤ K' / c.η * (1 + c.K₁ - K) := mul_nonneg (div_nonneg hK' hη.le) (by linarith)
      have r6 : 0 ≤ K * (X + c.K₁) := mul_nonneg k0 (by linarith)
      nlinarith
    · have := hl.mp x
      change 2 * av (B₁.g + 1 - 1) (T.board.Γ.p T.board.o) ≤ av (B₁.g + 1) (T.board.Γ.p T.board.o) at this
      rw [show B₁.g + 1 - 1 = s.B.g by rw [hg]; ring, show B₁.g + 1 = s.B.g + 1 by rw [hg]] at this
      have := div_nonneg hK' hη.le
      linarith
end

theorem turned_law2 {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ} (P : Fare f η) {c : Params} {K Kf : ℝ} (Rm : Room c K Kf) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (K3 : 0 ≤ c.K₃) (hf : K ≤ c.η * Kf) (h2 : 8 + K ≤ c.K₂) {ι : Type*} [Fintype ι]
    (C : Coins (State c K Kf (lawF f c.n)) ι) {s : State c K Kf (lawF f c.n)} (h4 : s.ph ≤ 4) (ns : ¬ s.start) (tn : s.turn) (sf : (ruleOf C).safe c s) (R : Round s) (S : (ruleOf C).Sector c s) (d : Due s) :
    ∃ t : State c K Kf (lawF f c.n), TurnMove s t ∧ ∀ q ∈ t.B.chainCut, q ∈ s.B.chainCut := by
  obtain ⟨E, U, Sm, tu, l, T, N, So, -⟩ := s.legal.2 ns (by omega)
  have rd := (tu.1 tn).2.2
  have e1 := P.nonneg
  have e0 : (η : ℝ) ≠ 0 := by have := P.pos; exact_mod_cast this.ne'
  obtain ⟨B', tag', e, y, F', g', en, last', tg, BB, ⟨o1, o2, yn, dn, last, ⟨he, hf1, hf2, hf3⟩, fr, m, m0, m1, m2, mD⟩, H⟩ :=
    ready_move2 Rm K3 hf (K' := 6 * (η : ℝ)) (by linarith) (by rw [hη, mul_div_assoc, div_self e0]; linarith) h4 tn ns sf S R d E U So.fine rd
  obtain ⟨l', T', N', a1, a2, a3, a4, a5, a6, a7⟩ := Board.turn_rays So.rays So.pos So.pos' So.kind So.odd g' en last' dn yn last he m0 m1 m2 mD
  have nl : ¬ 2 * av (B'.g - 1) (B'.Γ.p B'.o) ≤ av B'.g (B'.Γ.p B'.o) := by
    rw [fr, g', show s.B.g + 1 - 1 = s.B.g by ring]; exact not_late Rm (by omega) S o1 o2
  have on := B'.o_lt
  have so := s.B.o_lt
  have am := F'.a_lt
  have hT : T' < 2 := by have := a4.small.1; omega
  have ln := a1.1
  rw [dirs_sum] at ln
  have cn : ((B'.n - B'.o : ℕ) : ℝ) = (B'.n : ℝ) - B'.o := by rw [Nat.cast_sub on.le]
  -- the cost
  have up := P.le l' T' N' a4.small.1 a4.small.2
  rw [ln] at up
  have few : l'.length ≤ e + 1 := by
    rcases Nat.eq_zero_or_pos e with e0 | e0
    · rw [a6 e0]; simp
    · obtain ⟨r, L, q, r1, r2, r3⟩ := a7 e0
      have := List.length_le_sum_of_one_le (r ++ [L]) (fun x hx => So.pos x (by rw [r1]; exact List.mem_append_left _ hx))
      rw [List.length_append, List.sum_append, List.length_singleton, List.sum_singleton] at this
      rw [r2, List.length_append, List.length_singleton]; omega
  clear a7
  have up1 : (f l' T' N' : ℕ) ≤ η * (B'.n - B'.o) + 6 * η * (e + 1) := le_trans up (Nat.add_le_add_left (Nat.mul_le_mul_left _ few) _)
  have up1 : ((f l' T' N' : ℕ) : ℝ) ≤ η * ((B'.n - B'.o : ℕ) : ℝ) + 6 * η * ((e : ℝ) + 1) := by exact_mod_cast up1
  -- the chain
  have nodes := Walk.back_nodes (P := s.B.Γ) (P' := B'.Γ) (y := y) (y' := B'.o) (m := m) (by omega) on.le (by omega) (by omega) fr mD
  have Sm' : B'.Small c.n := by
    refine ⟨fun i i1 i2 j => ?_, fun j => ?_⟩
    · have := nodes (B'.o - i) (by omega)
      rw [show B'.o - (B'.o - i) = i by omega] at this
      rw [this]; exact Sm.chain _ (by omega) (by omega) j
    · rw [fr]
      rcases Nat.lt_or_ge y s.B.o with q | q
      · have := Sm.chain y (by omega) q j; linarith
      · rw [show y = s.B.o by omega]; exact Sm.front j
  have v1 : c.η * ((B'.n : ℝ) - B'.o) ≤ ((f l' T' N' : ℕ) : ℝ) + K := by
    have a := P.ge l' T' N' a4.small.1 a3
    have a : (η : ℝ) * (l'.sum : ℕ) ≤ (f l' T' N' : ℕ) + 14 * η := by exact_mod_cast a
    rw [hη, ← cn, ← ln]; linarith
  have v2 : ((f l' T' N' : ℕ) : ℝ) ≤ c.η * ((B'.n : ℝ) - B'.o) + K + 6 * η * e := by rw [hη, ← cn]; linarith
  have v3 : (∀ k, B'.o + 1 ≤ k → k < B'.n → B'.Γ.D k = B'.g) → ((f l' T' N' : ℕ) : ℝ) ≤ c.η * ((B'.n : ℝ) - B'.o) + K := fun h => by
    have two := Board.two_rays a1 a2 h
    have a := le_trans up (Nat.add_le_add_left (Nat.mul_le_mul_left (6 * η) two) _)
    have a : ((f l' T' N' : ℕ) : ℝ) ≤ η * ((B'.n - B'.o : ℕ) : ℝ) + 6 * η * 2 := by exact_mod_cast a
    rw [hη, ← cn]; linarith
  have leg : (lawF f c.n).legal (s.ph + 1) (s.clock + 1) False False False ((f l' T' N' : ℕ) : ℝ) B' tag' () :=
    ⟨fun h => by first | exact h.elim | exact h.elim False.elim (fun h => absurd h (Nat.succ_ne_zero _)), fun _ _ => ⟨tg, BB, Sm', ⟨fun h => h.elim, fun h => h.1⟩, l', T', N', ⟨F', a1, a2, a3, a4, a5⟩, rfl⟩⟩
  obtain ⟨t, M, eB, -⟩ := H _ False () v1 v2 v3 (iff_of_false id nl) leg
  exact ⟨t, M, by rw [eB]; exact chain_turn o1 o2 yn last' g' en dn last (fun p => (he p).1) hf1 hf2 hf3 m0 m1 mD (by omega) fun j hj => nodes j (by omega)⟩

section
variable {c : Params} {K Kf : ℝ} {Λ : Law} {A : Past} {x : ℕ → ℤ} {w : ℤ} {n : ℝ}

theorem Past.Fits.turn2 {s t : State c K Kf Λ} (hn : 1048576 ≤ c.n) (R : Round s) (sz : ∀ i, s.B.a ≤ i → i ≤ s.B.o → ∀ j, av j (s.B.Γ.p i) ≤ n) (F : A.Fits x n s.B s.tag) (M : TurnMove s t) :
    ∃ A' : Past, A'.Fits x n t.B t.tag ∧ (∀ i, i ≤ A.e → A'.p i = A.p i) ∧ ∀ i, i < A'.e → (i < A.e ∧ A'.p i = A.p i ∧ A'.p (i + 1) = A.p (i + 1)) ∨ ∃ k, s.B.a ≤ k ∧ k < s.B.o ∧ A'.p i = s.B.Γ.p k ∧ A'.p (i + 1) = s.B.Γ.p (k + 1) := by
  obtain ⟨a', m, h1, h2, h3, h4, h5⟩ := M.chain
  have on := s.B.o_lt
  have q0 := h5 0 (Nat.zero_le _)
  rw [Nat.add_zero, Nat.add_zero] at q0
  let P : ℕ → ℤ × ℤ := fun i => if i ≤ A.e then A.p i else s.B.Γ.p (s.B.a + (i - A.e))
  let T : ℕ → ℕ := fun i => if i ≤ A.e then A.t i else s.tag (s.B.a + (i - A.e))
  have P1 : ∀ i, i ≤ A.e → P i = A.p i := fun i hi => if_pos hi
  have P2 : ∀ i, A.e ≤ i → P i = s.B.Γ.p (s.B.a + (i - A.e)) := fun i hi => by
    rcases hi.lt_or_eq with c | rfl
    · exact if_neg (by omega)
    · rw [P1 _ le_rfl, F.last, Nat.sub_self, Nat.add_zero]
  have T1 : ∀ i, i ≤ A.e → T i = A.t i := fun i hi => if_pos hi
  have T2 : ∀ i, A.e < i → T i = s.tag (s.B.a + (i - A.e)) := fun i hi => if_neg (by omega)
  refine ⟨⟨A.e + (a' - s.B.a), P, T⟩, ⟨?_, ?_, ?_, ?_, fun i hi => ⟨?_, ?_⟩, fun i hi => ?_, fun i hi j => ?_⟩, P1, fun i hi => ?_⟩
  · obtain ⟨a, a1, a2⟩ := F.foot
    exact ⟨a, a1, by rw [← a2]; exact P1 0 (Nat.zero_le _)⟩
  · exact (T1 0 (Nat.zero_le _)).trans F.zero
  · change P (A.e + (a' - s.B.a)) = _
    rw [P2 _ (by omega), q0.1, show s.B.a + (A.e + (a' - s.B.a) - A.e) = a' by omega]
  · change T (A.e + (a' - s.B.a)) ≤ _
    rw [q0.2]
    rcases h1.lt_or_eq with c | c
    · rw [T2 _ (by omega), show s.B.a + (A.e + (a' - s.B.a) - A.e) = a' by omega]
    · rw [T1 _ (by omega), show A.e + (a' - s.B.a) = A.e by omega, ← c]; exact F.tag
  · change i < A.e + (a' - s.B.a) at hi
    change Nb (P i) (P (i + 1))
    rcases Nat.lt_or_ge i A.e with c | c
    · rw [P1 i c.le, P1 (i + 1) c]; exact (F.step i c).1
    · rw [P2 i c, P2 (i + 1) (by omega), show s.B.a + (i + 1 - A.e) = s.B.a + (i - A.e) + 1 by omega]; exact s.B.Γ.nb (by omega)
  · change i < A.e + (a' - s.B.a) at hi
    change T i ≤ T (i + 1)
    rcases Nat.lt_or_ge i A.e with c | c
    · rw [T1 i c.le, T1 (i + 1) c]; exact (F.step i c).2
    · rw [T2 (i + 1) (by omega)]
      rcases c.lt_or_eq with d | d
      · rw [T2 i d]; exact s.tag_mono _ _ (by omega) (by omega) (by omega)
      · rw [T1 i (by omega), ← d]; exact F.tag.trans (s.tag_mono _ _ le_rfl (by omega) (by omega))
  · change i ≤ A.e + (a' - s.B.a) at hi
    change T i ≤ 4 ∧ InSec (T i) (P i)
    rcases Nat.lt_or_ge A.e i with c | c
    · have l := s.tag_le (s.B.a + (i - A.e)) (by omega) (by omega)
      have := M.low
      rw [T2 i c, P2 i c.le]
      exact ⟨by omega, insec_of_round hn R (by omega) (by omega) (by omega)⟩
    · rw [T1 i c, P1 i c]; exact F.sec i c
  · change i ≤ A.e + (a' - s.B.a) at hi
    change av j (P i) ≤ n
    rcases Nat.lt_or_ge A.e i with c | c
    · rw [P2 i c.le]; exact sz _ (by omega) (by omega) j
    · rw [P1 i c]; exact F.size i c j
  · change i < A.e + (a' - s.B.a) at hi
    rcases Nat.lt_or_ge i A.e with c | c
    · exact Or.inl ⟨c, P1 i c.le, P1 (i + 1) c⟩
    · exact Or.inr ⟨s.B.a + (i - A.e), by omega, by omega, P2 i c, (P2 (i + 1) (by omega)).trans (by rw [show s.B.a + (i + 1 - A.e) = s.B.a + (i - A.e) + 1 by omega])⟩
end

section
variable {c : Params} {K Kf : ℝ} {x : ℕ → ℤ} {w W : ℤ} {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ} {I : Inv}

theorem turned_K2 (Rm : Room c K Kf) (hm : 2 ≤ c.n / 1048576) (hW : (W : ℝ) + 2 ≤ c.n / 1048576) (hW2 : (W : ℝ) ≤ c.K₂) (s : State c K Kf (lawK c K Kf (lawF f c.n) x W)) (h4 : s.ph ≤ 4) (ns : ¬ s.start) (tu : s.turn)
    (R : Round s) {t : State c K Kf (lawF f c.n)} (M : TurnMove s.mark.low t) (L : Set (ℤ × ℤ)) :
    ∃ t' : State c K Kf (lawK c K Kf (lawF f c.n) x W), TurnMove s t' ∧ t'.B = t.B ∧ t'.mark.low = t ∧ t'.mark.lost = L ∧ (∀ i, i ≤ s.mark.past.e → t'.mark.past.p i = s.mark.past.p i) ∧ ∀ i, i < t'.mark.past.e → (i < s.mark.past.e ∧ t'.mark.past.p i = s.mark.past.p i ∧ t'.mark.past.p (i + 1) = s.mark.past.p (i + 1)) ∨ ∃ k, s.B.a ≤ k ∧ k < s.B.o ∧ t'.mark.past.p i = s.B.Γ.p k ∧ t'.mark.past.p (i + 1) = s.B.Γ.p (k + 1) := by
  have H := low_same s (by omega)
  have tp : t.ph = s.ph + 1 := by rw [M.ph, H.ph]
  obtain ⟨L1, L2, L3, L4, L5, L6, L7⟩ := s.legal
  obtain ⟨F, sz⟩ := L3 ns (by omega)
  have n0 : 1048576 ≤ c.n := by rw [le_div_iff₀ (by norm_num)] at hm; linarith
  obtain ⟨A', F', ext, em⟩ := Past.Fits.turn2 (s := s.mark.low) (A := s.mark.past) (x := x) (n := c.n) n0 (H.round R) (by rw [H.B]; exact sz) (by rw [H.B, H.tag]; exact F) M
  rw [H.B] at em
  obtain ⟨-, -, Sm, -⟩ := t.legal.2 M.start (by omega)
  have size := small_le (by linarith) Sm
  have gt : t.B.g = s.B.g + 1 := by rw [t.dir_eq, s.dir_eq, if_pos (by omega), if_pos (by omega), tp]; push_cast; ring
  have far : c.n ≤ av (s.B.g + 1) (t.B.Γ.p t.B.n) := by rw [← H.B]; exact M.far
  have iffs := (L1 (by omega)).2.2.2.2.2.2 (by omega)
  have lateM : t.late → 2 * av s.B.g (t.B.Γ.p t.B.o) ≤ av (s.B.g + 1) (t.B.Γ.p t.B.o) + c.K₂ := by rw [← H.B]; exact M.late
  have costM : t.V ≤ c.η * (av (s.B.g + 1) (t.B.Γ.p t.B.n) - av (s.B.g + 1) (t.B.Γ.p t.B.o)) + c.K₂ * (1 + (s.V - c.η * ((s.B.rr : ℤ) : ℝ)) + c.K₁) := by rw [← H.B, ← H.V]; exact M.cost
  have chainM : ∃ a' m, s.B.a ≤ a' ∧ t.B.o = t.B.a + m ∧ a' + m ≤ s.B.o ∧ s.B.o ≤ a' + m + 1 ∧ ∀ i, i ≤ m → t.B.Γ.p (t.B.a + i) = s.B.Γ.p (a' + i) ∧ t.tag (t.B.a + i) = s.tag (a' + i) := by rw [← H.B, ← H.tag]; exact M.chain
  rcases Nat.lt_or_ge s.ph 4 with p | p
  · exact ⟨State.over t t.late t.turn id t.turn_late ⟨t, A', L⟩ ⟨fun _ => ⟨rfl, rfl, Iff.rfl, rfl, rfl, rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩, fun h => absurd h M.start, fun _ _ => ⟨F', size⟩, fun _ _ => by rw [gt]; exact far, fun _ h => absurd h (by omega),
      fun _ h => absurd h (by omega), fun h => absurd h (by omega)⟩, ⟨tu, h4, tp, M.start, chainM, far, costM, lateM⟩, rfl, rfl, rfl, ext, em⟩
  · have g4 : s.B.g = 4 := by rw [s.dir_eq, if_pos (by omega), show s.ph = 4 by omega]; rfl
    have new : ∀ i, t.B.a ≤ i → i ≤ t.B.o → (t.B.Γ.p i).2 ≤ 0 → W < -2 * (t.B.Γ.p i).1 - (t.B.Γ.p i).2 := by
      intro i h1 h2 y
      obtain ⟨a', m, c1, c2, c3, c4, c5⟩ := chainM
      obtain ⟨i', rfl⟩ : ∃ i', i = t.B.a + i' := ⟨i - t.B.a, by omega⟩
      rw [(c5 i' (by omega)).1] at y ⊢
      have tl := s.tag_le (a' + i') (by omega) (by omega)
      exact old_left Rm hm hW p (by omega) R (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
    have le : (t.late ∨ -2 * (t.B.Γ.p t.B.o).1 - (t.B.Γ.p t.B.o).2 ≤ W) → ((-2 * (t.B.Γ.p t.B.o).1 - (t.B.Γ.p t.B.o).2 : ℤ) : ℝ) ≤ c.K₂ := by
      rintro (l | l)
      · have q := lateM l
        rw [g4, show (4 : ℤ) + 1 = 5 by norm_num] at q; exact lft_two.1 q
      · exact (Int.cast_le.2 l).trans hW2
    have le' : (t.late ∨ -2 * (t.B.Γ.p t.B.o).1 - (t.B.Γ.p t.B.o).2 ≤ W) → 2 * av s.B.g (t.B.Γ.p t.B.o) ≤ av (s.B.g + 1) (t.B.Γ.p t.B.o) + c.K₂ := fun l => by
      rw [g4, show (4 : ℤ) + 1 = 5 by norm_num]; exact lft_two.2 (le l)
    refine ⟨State.over t (t.late ∨ -2 * (t.B.Γ.p t.B.o).1 - (t.B.Γ.p t.B.o).2 ≤ W) (t.late ∨ -2 * (t.B.Γ.p t.B.o).1 - (t.B.Γ.p t.B.o).2 ≤ W) Or.inl id ⟨t, A', L⟩
      ⟨fun _ => ⟨rfl, rfl, Iff.rfl, rfl, rfl, rfl, fun q => absurd (show t.ph = 5 by omega) q⟩, fun h => absurd h M.start, fun _ _ => ⟨F', size⟩, fun _ _ => by rw [gt]; exact far, fun _ _ => ⟨Iff.rfl, Iff.rfl, le, fun i h1 h2 y => ?_⟩,
      fun _ h => absurd h (by omega), fun h => absurd h (by omega)⟩, ⟨tu, h4, tp, M.start, chainM, far, costM, le'⟩, rfl, rfl, rfl, ext, em⟩
    · have := new i h1 h2 y
      exact ⟨by omega, fun _ => by omega⟩

/-- **`TurnCut` for every line** -/
theorem turnCut (P : Fare f η) (Rm : Room c K Kf) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (K3 : 0 ≤ c.K₃) (hf : K ≤ c.η * Kf) (h2 : 8 + K ≤ c.K₂) (hm : 2 ≤ c.n / 1048576) (hW : (W : ℝ) + 2 ≤ c.n / 1048576) (hW2 : (W : ℝ) ≤ c.K₂) (hI : ∀ ph A B L, I ph A B L) :
    TurnCut c K Kf (lawF f c.n) x W I := by
  intro s p4 ns nf tu sf R S d
  have H := sameI s (by omega)
  have iffs := (s.legal.1.1 (by omega)).2.2.2.2.2.2 (by omega)
  obtain ⟨t₀, M₀, ch⟩ := turned_law2 P Rm hη hK K3 hf h2 (Coins.still _) (s := s.mark.low) (by rw [H.ph]; exact p4) (fun h => ns (H.start.1 h)) (iffs.2.2 tu) (H.safe sf) (H.round R) (H.sector S) (H.due d)
  rw [H.B] at ch
  obtain ⟨t, M, e1, -, -, -, em⟩ := turned_K2 Rm hm hW hW2 s.toL p4 ns tu R M₀ s.mark.lost
  have h1 : t.start → Bare t.B := fun h => absurd h M.start
  have h7 : t.ph ≠ 7 := by have q := M.ph; change t.ph = s.ph + 1 at q; omega
  refine ⟨t.toI (I := I) h1 (fun _ _ => hI _ _ _ _) h7, M.toI (I := I) h1 (fun _ _ => hI _ _ _ _) h7, fun q hq => ch q ?_, em⟩
  rw [← e1]; exact hq
end

/-- **THE COMPLETE EXAMPLE, no assumption** -/
theorem leftE_model {ℓ : Gen.Line} (Fl : ℓ.Full) (U : ℓ.Upper) (Ab : ℓ.Above) (Mo : Cost.Mono ℓ.w) (e6 : ℓ.eta ≤ 1000000) {P : Type*} (dep : P → ℝ) : LeftE ℓ dep (fun _ => {1}) 1 := by
  refine leftE_cut Fl U Ab Mo e6 dep fun J J₀ δ c₂ ps pc n lam hJ hl hn => ?_
  have e1 : (1 : ℝ) ≤ ℓ.eta := by exact_mod_cast Fl.pos
  have e6' : (ℓ.eta : ℝ) ≤ 1000000 := by exact_mod_cast e6
  obtain ⟨r1, r2, r3, r4⟩ := relations e1 lam
  obtain ⟨a1, a2, a3, -⟩ := consts e1 e6' hn (by norm_num : (0 : ℤ) ≤ 1) (show (1 : ℤ) + 6 ≤ lam by omega)
  exact turnCut (c := cstL ℓ J J₀ δ c₂ lam ps pc n) (fareG Fl U Ab) (room_cst e1 hJ hn) rfl le_rfl (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀) r1 r2 a1 a2 a3 fun _ _ _ _ => trivial

/-- for the lines A, B, C -/
theorem leftE_model_ABC {P : Type*} (dep : P → ℝ) : LeftE Gen.lA dep (fun _ => {1}) 1 ∧ LeftE Gen.lineB dep (fun _ => {1}) 1 ∧ LeftE Gen.lineC dep (fun _ => {1}) 1 :=
  ⟨leftE_model Gen.fulllA Gen.upperlA aboveA monoA (by rw [numerals.2.2.1]; norm_num) dep, leftE_model Gen.fullB Gen.upperB aboveB monoB (by rw [numerals.2.2.2.1]; norm_num) dep, leftE_model Gen.fullC Gen.upperC aboveC monoC (by rw [numerals.2.2.2.2]; norm_num) dep⟩

end KagomeFront

#print axioms KagomeFront.turnCut
#print axioms KagomeFront.leftE_model_ABC
