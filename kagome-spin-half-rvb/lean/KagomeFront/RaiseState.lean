/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.TurnCut

/-! # A raise to a GIVEN straight board

Made by text replacement from `ready_move2` and `turned_law2` (TurnCut.lean; the program is not kept): the proofs are the same, but the board is an argument and no longer built inside, so that the base path can be chosen freely (RaiseBase.lean).  `board_law`: the state with this board exists, its cost and its law hold. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Pic Cost Win

section
variable {c : Params} {K Kf : ℝ} {Λ : Law} {ι : Type*} [Fintype ι] {C : Coins (State c K Kf Λ) ι} (h : Room c K Kf)
include h

/-- as `ready_move2`, for a given board -/
theorem board_move (K3 : 0 ≤ c.K₃) (hK : K ≤ c.η * Kf) {K' : ℝ} (hK' : 0 ≤ K') (hK2 : 2 + K' / c.η + K ≤ c.K₂) {s : State c K Kf Λ} (h4 : s.ph ≤ 4) (tn : s.turn) (ns : ¬ s.start) (sf : (ruleOf C).safe c s)
    (S : (ruleOf C).Sector c s) (R : Round s) (d : Due s) (E : s.B.Tagged s.tag) (U : s.B.Base s.ph) {k : ℕ} (hk : c.n + |av (s.B.g + 1) (s.B.Γ.p s.B.o)| + |av (s.B.g + 1) (s.B.Γ.p (s.B.o - 1))| + ((s.B.n : ℕ) : ℝ) ≤ k)
    {B₁ : Board} {z A : ℕ} {b : Walk A} {a' M : ℕ} (T : B₁.Turn b a' (z - a') M) (FT : T.board.Fine) (hp : ∀ i, B₁.Γ.p i = s.B.Γ.p i) (hD : ∀ i, B₁.Γ.D i = s.B.Γ.D i) (hg : B₁.g = s.B.g) (hn' : B₁.n = s.B.n)
    (o1 : B₁.o ≤ s.B.o) (o2 : s.B.o ≤ B₁.o + 1) (z1 : B₁.o ≤ z) (z2 : z < s.B.n) (z3 : ∀ k, z ≤ k → k < s.B.n → s.B.Γ.D k = s.B.g) (sh : c.η * ((z : ℝ) - B₁.o) ≤ s.V - c.η * ((s.B.rr : ℤ) : ℝ) + K)
    (zz : B₁.o < z → B₁.o = s.B.o ∧ s.B.Γ.D (z - 1) = s.B.g + 1) (zf : (B₁.o = s.B.o → s.B.Γ.D (z - 1) = s.B.g + 1) ∧ s.B.g ≤ s.B.Γ.D (z - 1) ∧ s.B.Γ.D (z - 1) ≤ s.B.g + 1) (a1 : s.B.a ≤ a') (a5 : a' + 1 < s.B.o) (a2 : a' < B₁.o) (NM : k ≤ M)
    (low2 : s.ph ≤ 2 → a' = s.B.a) (hi3 : 3 ≤ s.ph → ∃ i i' : ℕ, s.B.Γ.p a' = (-(i' : ℤ), (i : ℤ) + i')) (new2 : s.ph ≤ 2 → ∀ i, i < A → b.D i = 1 ∨ b.D i = 2) (new3 : 3 ≤ s.ph → ∀ i, i < A → b.D i = 4) :
    ∃ (B' : Board) (tag' : ℕ → ℕ) (e y : ℕ), B' = T.board ∧ B'.Fine ∧ B'.g = s.B.g + 1 ∧ B'.o + e < B'.n ∧ (∀ k, B'.o + e ≤ k → k < B'.n → B'.Γ.D k = B'.g) ∧ B'.Tagged tag' ∧ B'.Base (s.ph + 1) ∧
      (y ≤ s.B.o ∧ s.B.o ≤ y + 1 ∧ y + e < s.B.n ∧ (∀ i, i < e → B'.Γ.D (B'.o + i) = s.B.Γ.D (y + i)) ∧ (∀ k, y + e ≤ k → k < s.B.n → s.B.Γ.D k = s.B.g) ∧
        ((0 < e → y = s.B.o ∧ s.B.Γ.D (y + e - 1) = s.B.g + 1) ∧ (y = s.B.o → s.B.Γ.D (y + e - 1) = s.B.g + 1) ∧ s.B.g ≤ s.B.Γ.D (y + e - 1) ∧ s.B.Γ.D (y + e - 1) ≤ s.B.g + 1) ∧ B'.Γ.p B'.o = s.B.Γ.p y ∧ ∃ m, B'.o = B'.a + m ∧ m ≤ y - s.B.a ∧ (0 < e → 2 ≤ m) ∧ ∀ j, j < m → B'.Γ.D (B'.o - 1 - j) = s.B.Γ.D (y - 1 - j)) ∧
      ∀ (V' : ℝ) (late' : Prop) (mk : Λ.Mark), c.η * ((B'.n : ℝ) - B'.o) ≤ V' + K → V' ≤ c.η * ((B'.n : ℝ) - B'.o) + K + K' * e →
        ((∀ k, B'.o + 1 ≤ k → k < B'.n → B'.Γ.D k = B'.g) → V' ≤ c.η * ((B'.n : ℝ) - B'.o) + K) →
        (late' ↔ 2 * av (B'.g - 1) (B'.Γ.p B'.o) ≤ av B'.g (B'.Γ.p B'.o)) → Λ.legal (s.ph + 1) (s.clock + 1) False late' False V' B' tag' mk →
        ∃ t : State c K Kf Λ, TurnMove s t ∧ t.B = B' ∧ t.tag = tag' ∧ t.V = V' := by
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
  refine ⟨T.board, fun i => s.tag (a' + (i - A)), z - B₁.o, B₁.o, rfl, FT, by change B₁.g + 1 = _; rw [hg], ?_, ?_, tg, BB, ⟨o1, o2, by omega, fun i hi => ?_, fun i j1 j2 => z3 i (by omega) j2,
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

/-- as `turned_law2`, for a given board -/
theorem board_law {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ} (P : Fare f η) {c : Params} {K Kf : ℝ} (Rm : Room c K Kf) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (K3 : 0 ≤ c.K₃) (hf : K ≤ c.η * Kf) (h2 : 8 + K ≤ c.K₂) {ι : Type*} [Fintype ι]
    (C : Coins (State c K Kf (lawF f c.n)) ι) {s : State c K Kf (lawF f c.n)} (h4 : s.ph ≤ 4) (ns : ¬ s.start) (tn : s.turn) (sf : (ruleOf C).safe c s) (R : Round s) (S : (ruleOf C).Sector c s) (d : Due s) {k₀ : ℕ} (hk : c.n + |av (s.B.g + 1) (s.B.Γ.p s.B.o)| + |av (s.B.g + 1) (s.B.Γ.p (s.B.o - 1))| + ((s.B.n : ℕ) : ℝ) ≤ k₀)
    {B₁ : Board} {z₀ A : ℕ} {b₀ : Walk A} {a' M₀ : ℕ} (T₀ : B₁.Turn b₀ a' (z₀ - a') M₀) (FT : T₀.board.Fine) (hp : ∀ i, B₁.Γ.p i = s.B.Γ.p i) (hD : ∀ i, B₁.Γ.D i = s.B.Γ.D i) (hg : B₁.g = s.B.g) (hn' : B₁.n = s.B.n)
    (o1' : B₁.o ≤ s.B.o) (o2' : s.B.o ≤ B₁.o + 1) (z1 : B₁.o ≤ z₀) (z2 : z₀ < s.B.n) (z3 : ∀ k, z₀ ≤ k → k < s.B.n → s.B.Γ.D k = s.B.g) (sh : c.η * ((z₀ : ℝ) - B₁.o) ≤ s.V - c.η * ((s.B.rr : ℤ) : ℝ) + K)
    (zz : B₁.o < z₀ → B₁.o = s.B.o ∧ s.B.Γ.D (z₀ - 1) = s.B.g + 1) (zf : (B₁.o = s.B.o → s.B.Γ.D (z₀ - 1) = s.B.g + 1) ∧ s.B.g ≤ s.B.Γ.D (z₀ - 1) ∧ s.B.Γ.D (z₀ - 1) ≤ s.B.g + 1) (a1' : s.B.a ≤ a') (a5 : a' + 1 < s.B.o) (a2 : a' < B₁.o) (NM : k₀ ≤ M₀)
    (low2 : s.ph ≤ 2 → a' = s.B.a) (hi3 : 3 ≤ s.ph → ∃ i i' : ℕ, s.B.Γ.p a' = (-(i' : ℤ), (i : ℤ) + i')) (new2 : s.ph ≤ 2 → ∀ i, i < A → b₀.D i = 1 ∨ b₀.D i = 2) (new3 : 3 ≤ s.ph → ∀ i, i < A → b₀.D i = 4) :
    ∃ t : State c K Kf (lawF f c.n), TurnMove s t ∧ t.B = T₀.board ∧ ∀ q ∈ t.B.chainCut, q ∈ s.B.chainCut := by
  obtain ⟨E, U, Sm, tu, l, T, N, So, -⟩ := s.legal.2 ns (by omega)
  have e1 := P.nonneg
  have e0 : (η : ℝ) ≠ 0 := by have := P.pos; exact_mod_cast this.ne'
  obtain ⟨B', tag', e, y, eT, F', g', en, last', tg, BB, ⟨o1, o2, yn, dn, last, ⟨he, hf1, hf2, hf3⟩, fr, m, m0, m1, m2, mD⟩, H⟩ :=
    board_move Rm K3 hf (K' := 6 * (η : ℝ)) (by linarith) (by rw [hη, mul_div_assoc, div_self e0]; linarith) h4 tn ns sf S R d E U hk T₀ FT hp hD hg hn' o1' o2' z1 z2 z3 sh zz zf a1' a5 a2 NM low2 hi3 new2 new3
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
  exact ⟨t, M, eB.trans eT, by rw [eB]; exact chain_turn o1 o2 yn last' g' en dn last (fun p => (he p).1) hf1 hf2 hf3 m0 m1 mD (by omega) fun j hj => nodes j (by omega)⟩

section
variable {c : Params} {K Kf : ℝ} {Λ : Law} {A : Past} {x : ℕ → ℤ} {w : ℤ} {n : ℝ}

/-- as `turn2`; the memory has the same length if the chain keeps its first node -/
theorem Past.Fits.turn3 {s t : State c K Kf Λ} (hn : 1048576 ≤ c.n) (R : Round s) (sz : ∀ i, s.B.a ≤ i → i ≤ s.B.o → ∀ j, av j (s.B.Γ.p i) ≤ n) (F : A.Fits x n s.B s.tag) (M : TurnMove s t) :
    ∃ A' : Past, A'.Fits x n t.B t.tag ∧ (∀ i, i ≤ A.e → A'.p i = A.p i) ∧ ((t.B.Γ.p t.B.a = s.B.Γ.p s.B.a → A'.e = A.e) ∧ ∀ i, i ≤ A.e → A'.t i = A.t i) ∧ ∀ i, i < A'.e → (i < A.e ∧ A'.p i = A.p i ∧ A'.p (i + 1) = A.p (i + 1)) ∨ ∃ k, s.B.a ≤ k ∧ k < s.B.o ∧ A'.p i = s.B.Γ.p k ∧ A'.p (i + 1) = s.B.Γ.p (k + 1) := by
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
  refine ⟨⟨A.e + (a' - s.B.a), P, T⟩, ⟨?_, ?_, ?_, ?_, fun i hi => ⟨?_, ?_⟩, fun i hi => ?_, fun i hi j => ?_⟩, P1, ⟨fun e => by
    change A.e + (a' - s.B.a) = A.e
    rw [q0.1] at e
    by_contra c
    exact s.B.Γ.simple s.B.a a' (by omega) (by omega) e.symm, T1⟩, fun i hi => ?_⟩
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

/-- as `turned_K2`, with the same addition -/
theorem turned_K3 (Rm : Room c K Kf) (hm : 2 ≤ c.n / 1048576) (hW : (W : ℝ) + 2 ≤ c.n / 1048576) (hW2 : (W : ℝ) ≤ c.K₂) (s : State c K Kf (lawK c K Kf (lawF f c.n) x W)) (h4 : s.ph ≤ 4) (ns : ¬ s.start) (tu : s.turn)
    (R : Round s) {t : State c K Kf (lawF f c.n)} (M : TurnMove s.mark.low t) (L : Set (ℤ × ℤ)) :
    ∃ t' : State c K Kf (lawK c K Kf (lawF f c.n) x W), TurnMove s t' ∧ t'.B = t.B ∧ t'.mark.low = t ∧ t'.mark.lost = L ∧ (∀ i, i ≤ s.mark.past.e → t'.mark.past.p i = s.mark.past.p i) ∧ ((t.B.Γ.p t.B.a = s.B.Γ.p s.B.a → t'.mark.past.e = s.mark.past.e) ∧ ∀ i, i ≤ s.mark.past.e → t'.mark.past.t i = s.mark.past.t i) ∧ ∀ i, i < t'.mark.past.e → (i < s.mark.past.e ∧ t'.mark.past.p i = s.mark.past.p i ∧ t'.mark.past.p (i + 1) = s.mark.past.p (i + 1)) ∨ ∃ k, s.B.a ≤ k ∧ k < s.B.o ∧ t'.mark.past.p i = s.B.Γ.p k ∧ t'.mark.past.p (i + 1) = s.B.Γ.p (k + 1) := by
  have H := low_same s (by omega)
  have tp : t.ph = s.ph + 1 := by rw [M.ph, H.ph]
  obtain ⟨L1, L2, L3, L4, L5, L6, L7⟩ := s.legal
  obtain ⟨F, sz⟩ := L3 ns (by omega)
  have n0 : 1048576 ≤ c.n := by rw [le_div_iff₀ (by norm_num)] at hm; linarith
  obtain ⟨A', F', ext, ex, em⟩ := Past.Fits.turn3 (s := s.mark.low) (A := s.mark.past) (x := x) (n := c.n) n0 (H.round R) (by rw [H.B]; exact sz) (by rw [H.B, H.tag]; exact F) M
  rw [H.B] at em ex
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
      fun _ h => absurd h (by omega), fun h => absurd h (by omega)⟩, ⟨tu, h4, tp, M.start, chainM, far, costM, lateM⟩, rfl, rfl, rfl, ext, ex, em⟩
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
      fun _ h => absurd h (by omega), fun h => absurd h (by omega)⟩, ⟨tu, h4, tp, M.start, chainM, far, costM, le'⟩, rfl, rfl, rfl, ext, ex, em⟩
    · have := new i h1 h2 y
      exact ⟨by omega, fun _ => by omega⟩

end

end KagomeFront

#print axioms KagomeFront.board_law
#print axioms KagomeFront.turned_K3
