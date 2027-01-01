/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Remaining

/-! # Lemmas 8.3 and 8.4 for a board: the statement

`BeginningsT` is `Beginnings` of `Remaining` with one more hypothesis, `TipsFree`: no overshoot of the plan ends on the path.  It is part of what is meant by a legal plan, and `joining_plan` asks for it.
Without it the case "a beginning of the plan meets itself or one of its tips" of `all_plans` is not excluded. -/

namespace KagomeFront

open Pic

/-- no overshoot at a corner of the plan ends on a node of the path (base path, chain, plan) -/
def Board.TipsFree (B : Board) : Prop :=
  ∀ k, B.o ≤ k → k + 1 < B.n → B.Γ.D (k + 1) = B.Γ.D k - 1 → ∀ i, i ≤ B.n → B.Γ.p i ≠ B.Γ.p (k + 1) + u (B.Γ.D k)

/-- the class `(T, N)` of the present ray of a board, `r` edges since its first corner.  The second case, `r = o - a`, is a chain without a corner: after a loss the chain can be cut at its only corner and go on
over the tip.  Then `(8.1)` is needed for both types `T` -/
def Board.Cls (B : Board) (r T N : ℕ) : Prop :=
  (r < B.o - B.a ∧ Class B.back r T N) ∨ (r = B.o - B.a ∧ (∀ j, j < r → B.back j = 0) ∧ T ≤ 1 ∧ N = min r 3)

theorem Board.Cls.type {B : Board} {r T N : ℕ} (C : B.Cls r T N) : T = 0 ∨ T = 1 := by
  rcases C with ⟨-, C⟩ | ⟨-, -, c, -⟩
  · rw [C.T]; split_ifs <;> simp
  · omega

theorem Board.Cls.le {B : Board} {r T N : ℕ} (C : B.Cls r T N) : N ≤ 3 := by
  rcases C with ⟨-, C⟩ | ⟨-, -, -, c⟩
  · rw [C.N]; omega
  · omega

/-- **What Lemmas 8.3 and 8.4 give**: (8.1) for a true beginning of the plan, its first `k` rays with their true lengths. -/
def BeginningsT : Prop := ∃ J₀ : ℕ, ∀ (B : Board) (l : List ℕ), B.Rays l → B.TipsFree → Lengths l → B.a + 34 ≤ B.o → (∀ j, j < 34 → Legal ⟨true, l, 0⟩ B.back j) →
  (∀ j, j < B.o - B.a → Far ⟨true, l, 0⟩ B.back j) → ∀ r T N, B.Cls r T N →
    ((oldCost ⟨true, l, 0⟩ T N + J₀ : ℕ) : ℤ) ≤ 616177 * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) →
    ∃ k, 1 ≤ k ∧ k ≤ l.length ∧ ∃ m, m ≤ B.o - B.a ∧ Solved ⟨decide (k = l.length), l.take k, 0⟩ B.back m T N

end KagomeFront
