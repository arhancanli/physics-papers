/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Invariant

/-! # `NoCurve` is met: a point beyond a line that has all edges of `cutZ` on its other side; in the example of phase 4 both kinds of lost points at once -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

theorem adv_sum (v : ℤ × ℤ) : advance 1 v = v.1 + v.2 := by simp [advance, adv]

/-- all edges on one side of a line `x + y = const`, the point on the other side -/
theorem NoCurve.of_half {x : ℕ → ℤ} {n : ℝ} {A : Past} {B : Board} {y : ℤ × ℤ} (h : ∀ a b, cutZ x n A B a b → 3 * (a.1 + a.2) < y.1 + y.2 ∧ 3 * (b.1 + b.2) < y.1 + y.2) : NoCurve x n A B y := by
  intro M q M1 cl ed
  have pt : ∀ (a b : ℤ × ℤ) (r : ℤ), cutZ x n A B a b → 0 ≤ r → r ≤ 3 → advance 1 (third a b r) < advance 1 y := fun a b r c r0 r3 => by
    obtain ⟨h1, h2⟩ := h a b c
    rw [adv_sum, adv_sum]; unfold third; dsimp only
    interval_cases r <;> omega
  have lt : ∀ i, i < M → advance 1 (q i) < advance 1 y := fun i hi => by
    rcases (ed i hi).2 with ⟨a, b, r, c, r0, r2, e, -⟩ | ⟨a, b, r, c, r0, r2, -, e⟩
    · rw [e]; exact pt a b r c r0 (by omega)
    · rw [e]; exact pt a b (r + 1) c (by omega) (by omega)
  have all : ∀ i, i ≤ M → advance 1 (q i) < advance 1 y := fun i hi => by
    rcases Nat.lt_or_ge i M with a | a
    · exact lt i a
    · obtain rfl : i = M := by omega
      rw [cl]; exact lt 0 (by omega)
  exact ⟨wind_far (fun i hi => (ed i hi).1) cl all, fun i hi e => by have a := all i hi; rw [e] at a; exact lt_irrefl _ a⟩

theorem late4 (v : ℤ × ℤ) (h : LateZ x4 100 v) : v.1 + v.2 ≤ 1 := by
  rcases h with ⟨-, h⟩ | ⟨-, n1, h⟩
  · have p : (0 : ℝ) < av 4 v := lt_of_lt_of_le (by norm_num) h
    unfold av at p
    have p' : 0 < advance 4 v := by exact_mod_cast p
    have e : advance 4 v = -v.1 - v.2 := by simp [advance, adv]
    omega
  · rcases h with h | ⟨b, rfl⟩
    · have a := h (-v.2).toNat (by omega)
      unfold x4 at a; omega
    · change x4 b + -(b : ℤ) ≤ 1; unfold x4; omega

theorem noCurve4 : NoCurve x4 100 mem4 ex4 ((3 : ℤ), (3 : ℤ)) := by
  refine NoCurve.of_half fun a b c => ?_
  have key : a.1 + a.2 ≤ 1 ∧ b.1 + b.2 ≤ 1 := by
    rcases c with (⟨j, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩) | ⟨k, k1, k2, h⟩ | ⟨-, ha, hb⟩
    · change x4 (j + 1) + -((j + 1 : ℕ) : ℤ) ≤ 1 ∧ x4 j + -(j : ℤ) ≤ 1
      unfold x4; push_cast; omega
    · have hi : i < 2 := hi
      interval_cases i <;> decide
    · have k1 : 1 ≤ k := k1
      have k2 : k < 6 := k2
      rcases h with ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> interval_cases k <;> decide
    · exact ⟨late4 a ha, late4 b hb⟩
  change 3 * (a.1 + a.2) < 3 + 3 ∧ 3 * (b.1 + b.2) < 3 + 3
  omega

/-- phase 4 with a hanging point and a point that no later circuit can go round -/
theorem inv_ex4' : InvW x4 100 4 mem4 ex4 {((-14 : ℤ), (6 : ℤ)), ((3 : ℤ), (3 : ℤ))} := by
  have h := inv_ex4
  refine ⟨h.low, h.mem0, h.right, h.base, fun q => absurd q (by norm_num), h.col, h.tags, h.memR, h.memO, h.apart, fun p y hy => ?_⟩
  rcases hy with rfl | rfl
  · exact h.lostL p _ rfl
  · exact Or.inr (Or.inl noCurve4)

end KagomeFront

#print axioms KagomeFront.inv_ex4'
