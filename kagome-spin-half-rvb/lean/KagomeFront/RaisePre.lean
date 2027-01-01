/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.RaiseBase
import KagomeFront.RaiseDef
import KagomeFront.Strand

/-! # The base paths of the raises to 1, 2, 3, 5 -/

set_option maxHeartbeats 3200000

namespace KagomeFront

open Win Pic Cost

/-- the base paths -/
theorem base_choice (B : Board) (ph N M z : ℕ) (F : B.Fine) (p : ph ≤ 4) (p3 : ph ≠ 3) (g : B.g = ph) (U : B.Base ph) (lo : B.Low) (Dp : ph = 0 → ∀ i, B.a ≤ i → i < B.n → 0 ≤ B.Γ.D i) (z1 : B.o ≤ z) (z2 : z < B.n) (gz : B.Γ.D z = B.g)
    (z4 : B.o < z → B.Γ.D (z - 1) = B.g + 1) (b1 : B.g ≤ B.Γ.D (z - 1)) (b2 : B.Γ.D (z - 1) ≤ B.g + 1) (ray : ∀ i t : ℕ, i < z → 1 ≤ t → B.Γ.p i ≠ B.Γ.p z + ku t (B.g + 1))
    (tips : ∀ k t : ℕ, B.a ≤ k → k + 1 < z → B.Γ.D (k + 1) ≠ B.Γ.D k → 1 ≤ t → B.Γ.fin k ≠ B.Γ.p z + ku t (B.g + 1)) (hM : B.n + 8 ≤ M) :
    ∃ (A : ℕ) (b : Walk A) (T : B.Turn b B.a (z - B.a) M), T.board.Fine ∧ advance (B.g + 1) (b.p 0) ≤ -(N : ℤ) ∧ (ph ≤ 2 → ∀ i, i < A → b.D i = 1 ∨ b.D i = 2) ∧ (3 ≤ ph → ∀ i, i < A → b.D i = 4) ∧
      (ph = 0 → (∀ i, i ≤ A → b.p i = ((B.Γ.p B.a).1, (B.Γ.p B.a).2 - ((A : ℤ) - i))) ∧ b.D (A - 1) = 1) ∧
      (1 ≤ ph → (∀ i, i < A → (∃ i', i' < B.a ∧ b.p i = B.Γ.p i') ∨ advance B.g (b.p i) < advance B.g (B.Γ.p 0)) ∧ b.D (A - 1) = B.Γ.D (B.a - 1)) ∧
      (1 ≤ ph → ph ≤ 2 → ∀ i, i < A → (∃ i', i' < B.a ∧ b.p i = B.Γ.p i') ∨ (b.p i).2 < (B.Γ.p 0).2 ∧ ((b.p i).1 = (B.Γ.p 0).1 ∨ (b.p i).2 ≤ (B.Γ.p 0).2 - N)) ∧
      (ph = 4 → (N : ℤ) ≤ (b.p 0).2) := by
  have al := F.a_lt; have a0 := B.a_pos; have on := B.o_lt
  rcases Nat.eq_zero_or_pos ph with rfl | pp
  · have g0 : B.g = 0 := by rw [g]; rfl
    have str : ∀ i, i < B.a → B.Γ.D i = 0 := U.1 rfl
    have Up := B.Γ.upper (d := 0) a0 str (fun i hi => by have := B.base i hi; rwa [g0] at this) (Dp rfl)
    have rows : ∀ j, B.a ≤ j → j ≤ B.n → (B.Γ.p B.a).2 ≤ (B.Γ.p j).2 := fun j j1 j2 => by
      have := Up j j1 j2
      rw [show (0 : ℤ) + 2 = 2 by norm_num, (adv_xy _).2.2.1, (adv_xy _).2.2.1] at this
      exact this
    unfold Board.Low at lo
    have W := Int.toNat_of_nonneg (show 0 ≤ |(B.Γ.p B.a).1| + |(B.Γ.p B.a).2| by positivity)
    obtain ⟨T, FT⟩ := B.turn_col F g0 str rows ⟨Dp rfl _ le_rfl (by omega), by omega⟩ z1 z2 gz z4 b1 b2 (fun i t _ i2 => ray i t i2) tips (r := B.n + 1 + N + (|(B.Γ.p B.a).1| + |(B.Γ.p B.a).2|).toNat) (by omega) hM
    refine ⟨_, _, T, FT, ?_, fun _ _ _ => Or.inl rfl, fun q => absurd q (by norm_num), fun _ => ⟨fun _ _ => rfl, rfl⟩, fun q => absurd q (by norm_num), fun q => absurd q (by norm_num), fun q => absurd q (by norm_num)⟩
    have h1 := advance_abs 1 (B.Γ.p B.a)
    rw [(adv_xy (B.Γ.p B.a)).2.1] at h1
    rw [g0, show (0 : ℤ) + 1 = 1 by norm_num, (adv_xy _).2.1]
    change (B.Γ.p B.a).1 + ((B.Γ.p B.a).2 - (((B.n + 1 + N + (|(B.Γ.p B.a).1| + |(B.Γ.p B.a).2|).toNat : ℕ) : ℤ) - ((0 : ℕ) : ℤ))) ≤ _
    omega
  · -- two runs: `d₂` below, `d₁` next to the old base path
    obtain ⟨d₁, d₂, e1, e2, e3, e4, e5, e6, e7, e8⟩ : ∃ d₁ d₂ : ℤ, advance B.g (u d₁) = 1 ∧ advance B.g (u d₂) = 1 ∧ 0 ≤ advance (B.g + 1) (u d₁) ∧ advance (B.g + 1) (u d₂) = 1 ∧ (-2 ≤ d₁ - d₂ ∧ d₁ - d₂ ≤ 2) ∧ (-2 ≤ B.Γ.D 0 - d₁ ∧ B.Γ.D 0 - d₁ ≤ 2) ∧
        (ph ≤ 2 → d₁ = 1 ∧ (d₂ = 1 ∨ d₂ = 2)) ∧ (3 ≤ ph → d₁ = 4 ∧ d₂ = 4) := by
      rcases (show ph = 1 ∨ ph = 2 ∨ ph = 4 by omega) with rfl | rfl | rfl
      · have D := U.2.1 le_rfl (by norm_num) 0 (by omega)
        refine ⟨1, 1, by rw [g]; decide, by rw [g]; decide, by rw [g]; decide, by rw [g]; decide, by norm_num, by omega, fun _ => ⟨rfl, Or.inl rfl⟩, fun q => absurd q (by norm_num)⟩
      · have D := U.2.1 (by norm_num) (by norm_num) 0 (by omega)
        refine ⟨1, 2, by rw [g]; decide, by rw [g]; decide, by rw [g]; decide, by rw [g]; decide, by norm_num, by omega, fun _ => ⟨rfl, Or.inr rfl⟩, fun q => absurd q (by norm_num)⟩
      · have D := U.2.2 le_rfl 0 (by omega)
        refine ⟨4, 4, by rw [g]; decide, by rw [g]; decide, by rw [g]; decide, by rw [g]; decide, by norm_num, by omega, fun q => absurd q (by norm_num), fun _ => ⟨rfl, rfl⟩⟩
    have W := Int.toNat_of_nonneg (show 0 ≤ |(B.Γ.p 0).1| + |(B.Γ.p 0).2| by positivity)
    obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℕ, L₀ = B.n + 1 + N + (|(B.Γ.p 0).1| + |(B.Γ.p 0).2|).toNat := ⟨_, rfl⟩
    obtain ⟨ee, E2, E1⟩ : ∃ ee : ℕ → ℤ, (∀ i, i < L₀ → ee i = d₂) ∧ ∀ i, L₀ ≤ i → ee i = d₁ := ⟨fun i => if i < L₀ then d₂ else d₁, fun i hi => if_pos hi, fun i hi => if_neg (by omega)⟩
    obtain ⟨q, q1, q2⟩ := exists_pre (B.Γ.p 0) ee (L₀ + (N + 1))
    have E12 : ∀ i, ee i = d₁ ∨ ee i = d₂ := fun i => (Nat.lt_or_ge i L₀).elim (fun h => Or.inr (E2 i h)) fun h => Or.inl (E1 i h)
    have H : PreP B.Γ B.g (L₀ + (N + 1)) q ee := by
      refine ⟨by omega, q2, q1, fun i _ => ?_, fun i _ => ?_, fun i _ => ?_, by rw [E1 _ (by omega)]; exact e6⟩
      · rcases E12 i with h | h <;> rw [h] <;> assumption
      · rcases E12 i with h | h <;> rw [h]
        · exact e3
        · rw [e4]; norm_num
      · rcases E12 i with h | h <;> rcases E12 (i + 1) with h' | h' <;> rw [h, h'] <;> omega
    have far0 : advance (B.g + 1) (q 0) + L₀ ≤ advance (B.g + 1) (B.Γ.p 0) := by
      have a := path_ge q2 (B.g + 1) 1 L₀ 0 (by omega) (fun k _ k2 => by rw [E2 k (by omega), e4])
      have b := path_ge q2 (B.g + 1) 0 (N + 1) L₀ (by omega) (fun k k1 _ => by rw [E1 k k1]; exact e3)
      rw [q1] at b; rw [Nat.zero_add] at a; omega
    obtain ⟨T, FT⟩ := B.turn_pre F z1 z2 gz z4 b1 b2 H (fun i hi => by
        rcases (show ph = 1 ∨ ph = 2 ∨ ph = 4 by omega) with rfl | rfl | rfl
        · rw [g]; rcases U.2.1 le_rfl (by norm_num) i hi with f | f <;> rw [f] <;> decide
        · rw [g]; rcases U.2.1 (by norm_num) (by norm_num) i hi with f | f <;> rw [f] <;> decide
        · rw [g, U.2.2 le_rfl i hi]; decide) (fun i hi => by
        have l := (B.Γ.lip (B.g + 1) 0 i (by omega)).1
        rw [Nat.zero_add] at l; omega) (fun i t i1 => ray i t (by omega)) (fun i t _ i2 => ray i t i2) tips hM
    have cut : ∀ i, i < L₀ + (N + 1) + B.a → i < L₀ + (N + 1) ∨ ∃ j, j < B.a ∧ i = L₀ + (N + 1) + j := fun i hi => by
      rcases Nat.lt_or_ge i (L₀ + (N + 1)) with q | q
      · exact Or.inl q
      · exact Or.inr ⟨i - (L₀ + (N + 1)), by omega, by omega⟩
    have Ba : (B.preW H).D (L₀ + (N + 1) + B.a - 1) = B.Γ.D (B.a - 1) := by rw [show L₀ + (N + 1) + B.a - 1 = L₀ + (N + 1) + (B.a - 1) by omega]; exact (B.preW_hi H _).2
    refine ⟨_, B.preW H, T, FT, ?_, fun p2 i hi => ?_, fun p3 i hi => ?_, fun p0 => absurd p0 (by omega), fun _ => ⟨fun i hi => ?_, Ba⟩, fun p1 p2 i hi => ?_, fun p4 => ?_⟩
    · rw [(B.preW_lo H (show 0 < L₀ + (N + 1) by omega)).1]
      have := advance_abs (B.g + 1) (B.Γ.p 0); omega
    · rcases cut i hi with h | ⟨j, j1, rfl⟩
      · rw [(B.preW_lo H h).2]; obtain ⟨f1, f2⟩ := e7 p2
        rcases E12 i with h | h <;> rw [h]
        · exact Or.inl f1
        · exact f2
      · rw [(B.preW_hi H j).2]; exact U.2.1 (by omega) (by omega) j j1
    · rcases cut i hi with h | ⟨j, j1, rfl⟩
      · rw [(B.preW_lo H h).2]; obtain ⟨f1, f2⟩ := e8 p3
        rcases E12 i with h | h <;> rw [h] <;> assumption
      · rw [(B.preW_hi H j).2]; exact U.2.2 (by omega) j j1
    · rcases cut i hi with h | ⟨j, j1, rfl⟩
      · right; rw [(B.preW_lo H h).1, H.adv (L₀ + (N + 1) - i) i (by omega)]; omega
      · exact Or.inl ⟨j, j1, (B.preW_hi H j).1⟩
    · rcases cut i hi with h | ⟨j, j1, rfl⟩
      · right
        obtain ⟨f1, f2⟩ := e7 p2
        rw [(B.preW_lo H h).1]
        have y2 : ∀ k, advance 2 (u (ee k)) = 1 := fun k => by
          rcases E12 k with h | h <;> rw [h]
          · rw [f1]; decide
          · rcases f2 with f | f <;> rw [f] <;> decide
        have a := path_ge q2 2 1 (L₀ + (N + 1) - i) i (by omega) (fun k _ _ => (y2 k).ge)
        rw [show i + (L₀ + (N + 1) - i) = L₀ + (N + 1) by omega, q1, (adv_xy _).2.2.1, (adv_xy _).2.2.1] at a
        refine ⟨by omega, ?_⟩
        rcases Nat.lt_or_ge i L₀ with c | c
        · right; omega
        · left
          have x1 := path_ge q2 0 0 (L₀ + (N + 1) - i) i (by omega) (fun k k1 _ => by rw [E1 k (by omega), f1]; decide)
          have x2 := path_ge q2 3 0 (L₀ + (N + 1) - i) i (by omega) (fun k k1 _ => by rw [E1 k (by omega), f1]; decide)
          rw [show i + (L₀ + (N + 1) - i) = L₀ + (N + 1) by omega, q1] at x1 x2
          rw [(adv_xy _).1, (adv_xy _).1] at x1
          rw [(adv_xy _).2.2.2.1, (adv_xy _).2.2.2.1] at x2
          omega
      · exact Or.inl ⟨j, j1, (B.preW_hi H j).1⟩
    · subst p4
      rw [(B.preW_lo H (show 0 < L₀ + (N + 1) by omega)).1]
      rw [g, show ((4 : ℕ) : ℤ) + 1 = 5 by norm_num, advFive, advFive] at far0
      have := neg_abs_le (B.Γ.p 0).2; have := abs_nonneg (B.Γ.p 0).1
      omega

end KagomeFront

#print axioms KagomeFront.base_choice
