/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.RaiseOne

/-! # What the later files use of the new board: `Raised`; explained in RaiseMake.lean -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

/-- the last corner `g + 1 -> g` of the old plan is the new front -/
def Board.LastCorner (B : Board) : Prop := B.Γ.D B.o = B.g ∧ (B.Γ.D (B.o - 1) = B.g + 1 ∨ B.Γ.D (B.o - 1) = B.g ∧ B.Γ.D (B.o - 2) = B.g + 1)

structure Raised (N ph : ℕ) (B t : Board) (f z c Z : ℕ) : Prop where
  up : Up B t f z c Z
  strip : ∀ v, Bd N v → advance t.g (t.Γ.p 0) ≤ advance t.g v ∧ advance t.g v ≤ advance t.g (t.Γ.p t.n)
  col : ph = 0 → Col B t
  base : 1 ≤ ph → (∀ i, i < t.a → (∃ i', i' < B.a ∧ t.Γ.p i = B.Γ.p i') ∨ advance B.g (t.Γ.p i) < advance B.g (B.Γ.p 0)) ∧ t.Γ.D (t.a - 1) = B.Γ.D (B.a - 1)
  low : 1 ≤ ph → ph ≤ 2 → ∀ i, i < t.a → (∃ i', i' < B.a ∧ t.Γ.p i = B.Γ.p i') ∨ (t.Γ.p i).2 < (B.Γ.p 0).2 ∧ ((t.Γ.p i).1 = (B.Γ.p 0).1 ∨ (t.Γ.p i).2 ≤ (B.Γ.p 0).2 - N)
  top : ph = 4 → (N : ℤ) ≤ (t.Γ.p 0).2

/-- along edges on which `A_j` grows by at least `δ` -/
theorem path_ge {q : ℕ → ℤ × ℤ} {e : ℕ → ℤ} {L : ℕ} (st : ∀ i, i < L → q (i + 1) = q i + u (e i)) (j δ : ℤ) : ∀ m i, i + m ≤ L → (∀ k, i ≤ k → k < i + m → δ ≤ advance j (u (e k))) → advance j (q i) + m * δ ≤ advance j (q (i + m))
  | 0, i, _, _ => by simp
  | m + 1, i, h, H => by
    have a := path_ge st j δ m i (by omega) (fun k k1 k2 => H k k1 (by omega))
    have b := H (i + m) (by omega) (by omega)
    rw [show i + (m + 1) = i + m + 1 by omega, st (i + m) (by omega), advance_add]
    push_cast; linarith

theorem advance_abs' (j : ℤ) (v : ℤ × ℤ) : -(|v.1| + |v.2|) ≤ advance j v := by
  have := advance_abs (j + 3) v; rw [advance_opp3] at this; omega

theorem Bd.ge {N : ℤ} {v : ℤ × ℤ} (h : Bd N v) (j : ℤ) : -N ≤ advance j v := by have := h (j + 3); rw [advance_opp3] at this; omega

end KagomeFront
