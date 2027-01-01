/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.RaiseOne
import KagomeFront.Invariant
import KagomeFront.KeepAhead

/-! # `hang` at the raise 0 to 1

PAPER PROOF.  `y` lies right of `K'` and hangs on `v`, right of the old board.  If `v` is not right of the new one, it lies below the row of `A` with `x ≤ x_A` (`Up.first`).  `K'` is not left of `x_A` below the row of `A`, so `y` lies strictly right of the column `x_A`; a point of an edge at `v` does so only if `v` lies on the column `x_A`
and the other end `X` of the edge on the column `x_A + 1`, not higher than `v`: `X` is right of the new board (`Up.col_right`).  For the star of `v` the same with `v + (1,0)` or `v + (1,-1)`. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

/-- below the row of `A = (x_i, -i)` the fine line `K'` is not left of `x_i` -/
theorem KLine.kf_ge {x : ℕ → ℤ} {w : ℤ} (k : KLine x w) {i m : ℕ} (h : 3 * i ≤ m) : 3 * x i ≤ kf x m := by
  have a := (k.lip i (m / 3 - i)).1
  rw [show i + (m / 3 - i) = m / 3 by omega] at a
  have b := (k.lip (m / 3) 1).1
  have c : 0 ≤ ((m % 3 : ℕ) : ℤ) * (x (m / 3 + 1) - x (m / 3)) := mul_nonneg (Int.natCast_nonneg _) (by omega)
  unfold kf; omega

theorem near_far' {n : ℝ} {y : ℤ × ℤ} (far : ¬ PtFar n y) (X : ℤ × ℤ) (e : ℤ) (a : y = third X (X + u e) 1 ∨ y = third X (X + u e) 2) : ∀ j, av j (X + u e) ≤ n + 1 := fun j => by
  have q : av j y ≤ 3 * n := by by_contra c; exact far ⟨j, not_le.1 c⟩
  have h := nr_u X e
  have a' : 3 * advance j (X + u e) ≤ advance j y + 2 := by
    generalize X + u e = v at h a ⊢
    unfold Nr at h
    rcases a with rfl | rfl <;> unfold third advance adv <;> (try dsimp only) <;> split_ifs <;> omega
  unfold av at q ⊢
  have a' : 3 * ((advance j (X + u e) : ℤ) : ℝ) ≤ ((advance j y : ℤ) : ℝ) + 2 := by exact_mod_cast a'
  linarith

theorem near_star {n : ℝ} {X y : ℤ × ℤ} (far : ¬ PtFar n y) (h : ∀ j : ℤ, advance j (y - tr X) ≤ 2) : ∀ j, av j X ≤ n + 1 := fun j => by
  have q : av j y ≤ 3 * n := by by_contra c; exact far ⟨j, not_le.1 c⟩
  have a' : 3 * advance j X ≤ advance j y + 2 := by
    have a0 := h 0; have a1 := h 1; have a2 := h 2; have a3 := h 3; have a4 := h 4; have a5 := h 5
    simp [advance, adv, tr] at a0 a1 a2 a3 a4 a5
    unfold advance adv; (try dsimp only); split_ifs <;> omega
  unfold av at q ⊢
  have a' : 3 * ((advance j X : ℤ) : ℝ) ≤ ((advance j y : ℤ) : ℝ) + 2 := by exact_mod_cast a'
  linarith

/-- **`hang` of `RaisedLow` at the raise 0 to 1** -/
theorem hang_col {x : ℕ → ℤ} {w : ℤ} (k : KLine x w) {n : ℝ} {B t : Board} {i : ℕ} (pa : B.Γ.p B.a = (x i, -(i : ℤ))) (gr : ∀ v, (∀ j, av j v ≤ n + 1) → B.Right v → v ∈ B.colL ∨ t.Right v)
    (col : ∀ v : ℤ × ℤ, v.1 = x i + 1 → v.2 < -(i : ℤ) → (∀ j, av j v ≤ n + 2) → t.Right v) {y : ℤ × ℤ} (far : ¬ PtFar n y) (r : PtRight x y) (h : HangE B y ∨ y.2 < 0 ∧ Hang B y) : HangE t y ∨ y.2 < 0 ∧ Hang t y := by
  have right : y.2 ≤ -(3 * (i : ℤ)) → 3 * x i < y.1 := fun q => by
    have e : y.2 = -(((-y.2).toNat : ℕ) : ℤ) := by rw [Int.toNat_of_nonneg (by omega)]; ring
    have := r _ e
    have := k.kf_ge (i := i) (m := (-y.2).toNat) (by omega)
    omega
  have bd : ∀ (v v' : ℤ × ℤ), Nr 1 v' v → (∀ j, av j v ≤ n + 1) → ∀ j, av j v' ≤ n + 2 := fun v v' h a j => by
    have q : advance j v' ≤ advance j v + 1 := by unfold Nr at h; unfold advance adv; split_ifs <;> omega
    have q : av j v' ≤ av j v + 1 := by unfold av; exact_mod_cast q
    have := a j; linarith
  rcases h with ⟨X, e, rv, a⟩ | ⟨y0, X, rv, a⟩
  · have nf := near_far' far X e a
    rcases gr _ nf rv with ⟨l1, l2⟩ | q
    swap
    · exact Or.inl ⟨X, e, q, a⟩
    rw [pa] at l1 l2
    have nr := nr_u X e
    have back : X + u e + u (e + 3) = X := by rw [add_assoc, u_rev, add_zero]
    have nr' := nr_u (X + u e) (e + 3)
    rw [back] at nr'
    have bX := bd _ _ nr' nf
    generalize X + u e = v at *
    unfold Nr at nr
    dsimp only at l1 l2
    have hX : X.1 = x i + 1 ∧ X.2 < -(i : ℤ) := by
      rcases a with rfl | rfl <;> unfold third at right <;> dsimp only at right <;> have := right (by omega) <;> constructor <;> omega
    refine Or.inl ⟨v, e + 3, by rw [back]; exact col X hX.1 hX.2 bX, ?_⟩
    rw [back]
    rcases a with rfl | rfl
    · exact Or.inr (by unfold third; exact Prod.ext (by dsimp only; ring) (by dsimp only; ring))
    · exact Or.inl (by unfold third; exact Prod.ext (by dsimp only; ring) (by dsimp only; ring))
  · have nf : ∀ j, av j X ≤ n + 1 := near_star far a
    rcases gr _ nf rv with ⟨l1, l2⟩ | q
    swap
    · exact Or.inr ⟨y0, X, q, a⟩
    rw [pa] at l1 l2
    dsimp only at l1 l2
    have a0 := a 0; have a1 := a 1; have a2 := a 2; have a3 := a 3; have a4 := a 4; have a5 := a 5
    simp [advance, adv, tr] at a0 a1 a2 a3 a4 a5
    have y1 := right (by omega)
    rcases le_or_gt (3 * X.1 + 3 * X.2 + 1) (y.1 + y.2) with q | q
    · refine Or.inr ⟨y0, (X.1 + 1, X.2), col _ (by dsimp only; omega) (by dsimp only; omega) (bd X _ (by unfold Nr; dsimp only; omega) nf), fun j => ?_⟩
      unfold advance adv tr; simp only [Prod.fst_sub, Prod.snd_sub]; split_ifs <;> omega
    · refine Or.inr ⟨y0, (X.1 + 1, X.2 - 1), col _ (by dsimp only; omega) (by dsimp only; omega) (bd X _ (by unfold Nr; dsimp only; omega) nf), fun j => ?_⟩
      unfold advance adv tr; simp only [Prod.fst_sub, Prod.snd_sub]; split_ifs <;> omega

end KagomeFront

#print axioms KagomeFront.hang_col
