/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.SideInv

/-! # `Hold6.out` for lost points on the right side

**`side_part`**: as `side_out`, for every arm that is a beginning of chain and plan up to `K'`.  **`side_hold`**: the field `out` of `Hold6` for a new board `t` whose plan reaches `K'` (first at the node `i₀ + 1`), when all recorded points are `SideP` for `t`. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Finset Win

variable {x : ℕ → ℤ} {w : ℤ} {B t : Board} {y : ℤ × ℤ}

theorem side_part (k : KLine x w) (P : SideP x B y) (F : B.Fine) (g5 : B.g = 5) (b4 : ∀ i, i < B.a → B.Γ.D i = 4) (pa : 0 ≤ (B.Γ.p B.a).2) {A : Past} (last : A.p A.e = B.Γ.p B.a) (nb : ∀ i, i < A.e → Nb (A.p i) (A.p (i + 1))) (mo : MemOut x A) {i₀ : ℕ} (i1 : B.o ≤ i₀) (i2 : i₀ < B.n)
    (apart : ∀ i, i ≤ A.e → ∀ j, B.a < j → j ≤ i₀ → A.p i ≠ B.Γ.p j) (left : ∀ j, B.a ≤ j → j ≤ i₀ → LeftK x (B.Γ.p j)) {b : ℕ} (vb : B.Γ.p (i₀ + 1) = kn x b) (d7 : B.Γ.D i₀ ≤ 7)
    {B' : Board} (ea : B'.a = B.a) (ob : B'.o ≤ i₀) (ep : ∀ i, i ≤ B'.o + 1 → B'.Γ.p i = B.Γ.p i) {n : ℝ} {M : ℕ} {q : ℕ → ℤ × ℤ}
    (S : Surrounds (fineCut (cutBy x (A.arm B' (B'.Γ.p (B'.o + 1))) (A.len B'))) ∅ n M q) : wind y q M = 0 ∧ ∀ i, i ≤ M → q i ≠ y := by
  obtain ⟨v, off⟩ := P.zero (Board.hung F g5 b4) g5
  have al := F.a_lt
  have a' := B'.a_le
  have ep' : ∀ i, B.a ≤ i → i ≤ B'.o → B'.Γ.p i = B.Γ.p i := fun i _ h => ep i (by omega)
  have sum := mid_sum k P.1 (a := B.a) (j₀ := i₀ + 1) (by omega) i2 (base_up b4 pa) (by rw [vb]; exact rk_kn x b) (fun i h1 h2 => by
    have a := plan_dir g5 (B.n - i - 1) i (by omega) (by omega)
    have c := plan_fall i1 (i - i₀) (by omega)
    rw [show i₀ + (i - i₀) = i by omega] at c
    exact ⟨a, by omega⟩) v
  have nk : ∀ i, i ≤ i₀ - B.a → ∀ j, B.Γ.p (B.a + i) ≠ kn x j := fun i hi j e => not_left x j (e ▸ left _ (by omega) (by omega))
  refine pot_zero (c := fun i => B.Γ.p (B.a + i)) (δ := fun i => B.Γ.D (B.a + i)) (L := i₀ - B.a) (fun i hi => B.Γ.step (B.a + i) (by omega)) (fun i j ij jL => B.Γ.simple _ _ (by omega) (by omega)) ?_ (fun a b hc => ?_) (fun a b hc => ?_) S
  · rw [show i₀ + 1 - B.a = i₀ - B.a + 1 by omega] at sum; exact sum
  · rcases arm_split last ea ep' hc with ⟨j, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, j1, j2, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine Or.inr ⟨?_, (line_out P.1 j).1, fun i hi => Or.inl ⟨nk i hi _, nk i hi _⟩⟩
      rcases k.step j with s | s
      · exact ⟨1, by unfold kn; rw [s]; ext <;> simp [u, ux, uy]⟩
      · exact ⟨2, by unfold kn; rw [s]; ext <;> simp [u, ux, uy]⟩
    · refine Or.inr ⟨nb i hi, (mem_out k P.1 mo hi (nb i hi)).1, fun j hj => ?_⟩
      rcases Nat.eq_zero_or_pos j with rfl | j0
      · exact Or.inr ⟨rfl, (apart i hi.le (B.a + 1) (by omega) (by omega)).symm, (apart (i + 1) hi (B.a + 1) (by omega) (by omega)).symm⟩
      · exact Or.inl ⟨(apart i hi.le (B.a + j) (by omega) (by omega)).symm, (apart (i + 1) hi (B.a + j) (by omega) (by omega)).symm⟩
    · refine Or.inl ⟨i - B.a, by omega, ?_, ?_⟩
      · rw [show B.a + (i - B.a) = i by omega]
      · rw [show B.a + (i - B.a + 1) = i + 1 by omega]
    · refine Or.inl ⟨B'.o - B.a, by omega, ?_, ?_⟩
      · rw [show B.a + (B'.o - B.a) = B'.o by omega]
      · rw [show B.a + (B'.o - B.a + 1) = B'.o + 1 by omega]; exact ep _ le_rfl
  · rcases arm_split last ea ep' hc with ⟨j, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, j1, j2, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (line_out P.1 j).2
    · exact (mem_out k P.1 mo hi (nb i hi)).2
    · exact off i (by omega)
    · rw [ep _ le_rfl]; exact off _ (by omega)

/-- **the field `out` of `Hold6`** -/
theorem side_hold (k : KLine x w) (F : t.Fine) (g5 : t.g = 5) (b4 : ∀ i, i < t.a → t.Γ.D i = 4) (pa : 0 ≤ (t.Γ.p t.a).2) {A : Past} (last : A.p A.e = t.Γ.p t.a) (nb : ∀ i, i < A.e → Nb (A.p i) (A.p (i + 1))) (mo : MemOut x A) {i₀ : ℕ} (i1 : t.o ≤ i₀) (i2 : i₀ < t.n)
    (apart : ∀ i, i ≤ A.e → ∀ j, t.a < j → j ≤ i₀ → A.p i ≠ t.Γ.p j) (left : ∀ j, t.a ≤ j → j ≤ i₀ → LeftK x (t.Γ.p j)) {b : ℕ} (vb : t.Γ.p (i₀ + 1) = kn x b) (d7 : t.Γ.D i₀ ≤ 7) {L : Set (ℤ × ℤ)} (all : ∀ y ∈ L, SideP x t y) (n : ℝ) :
    ∀ B' : Board, t.a = B'.a → B'.o + 1 ≤ t.o → (∀ i, i ≤ B'.o + 1 → B'.Γ.p i = t.Γ.p i) → OutC x n (A.arm B' (B'.Γ.p (B'.o + 1))) (A.len B') L :=
  fun _ ea ob ep _ _ S y hy => side_part k (all y hy) F g5 b4 pa last nb mo i1 i2 apart left vb d7 ea.symm (by omega) ep S

end KagomeFront

#print axioms KagomeFront.side_part
#print axioms KagomeFront.side_hold
