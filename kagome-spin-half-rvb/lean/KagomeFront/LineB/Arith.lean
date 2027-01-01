/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LineB.Cheap

/-! # The numbers in WholeNew, WholeHigh, WholePieces, for every line

Only `0 < η` is used. -/

namespace KagomeFront.Pic.Gen

open Cost

variable {ℓ : Line}

/-- a new plan costs at least `η` for every edge, up to a constant (`WholeNew.new_big`) -/
theorem new_big (F : ℓ.Full) (kd : ℕ) (last : Bool) {R : List ℕ} (h : ∀ q ∈ R.tail, 2 ≤ q) : ℓ.eta * R.sum ≤ newCost ℓ kd last 0 R + 14 * ℓ.eta := by
  cases R with
  | nil => simp
  | cons L Ls =>
    have h1 : ∀ b : Bool, ℓ.eta * L ≤ firstCost ℓ kd b L + 7 * ℓ.eta := by
      intro b
      unfold firstCost
      split_ifs
      · have a := per_ge F (f := X ℓ.w b 2) (fun L hL => per F.per b 2 hL) L
        have m := (le_max_left (X ℓ.w b 2 L) (X ℓ.w b 3 L)).trans (le_max_left _ (max (X ℓ.w b 4 L) (X ℓ.w b 5 L)))
        omega
      · have a := per_ge F (f := X ℓ.w b 0) (fun L hL => per F.per b 0 hL) L
        omega
    have h1 := h1 (last && Ls.isEmpty)
    have h2 := restCost_ge F last Ls h
    rw [new_cons, b0, run_false, Nat.zero_sub, List.sum_cons, Nat.mul_add]
    omega

/-- `WholePieces.short_arith` -/
theorem short_arith (F : ℓ.Full) {y rc cost Rs Xs : ℕ} {an aa : ℤ} (c1 : ℓ.eta * Rs ≤ cost + 14 * ℓ.eta) (c2 : cost = y) (c3 : ℓ.eta * Xs ≤ rc + 7 * ℓ.eta)
    (ch : ((y + rc + 26 * ℓ.eta : ℕ) : ℤ) ≤ ℓ.eta * (an - aa)) : (Rs : ℤ) + Xs + 5 ≤ an - aa := by
  have h0 : (0 : ℤ) < ℓ.eta := by exact_mod_cast F.pos
  have f1 : (ℓ.eta : ℤ) * Rs ≤ cost + 14 * ℓ.eta := by exact_mod_cast c1
  have f3 : (ℓ.eta : ℤ) * Xs ≤ rc + 7 * ℓ.eta := by exact_mod_cast c3
  have f2 : (cost : ℤ) = y := by exact_mod_cast c2
  push_cast at ch
  have : (ℓ.eta : ℤ) * (Rs + Xs + 5) ≤ ℓ.eta * (an - aa) := by nlinarith
  exact le_of_mul_le_mul_left this h0

/-- `WholeHigh.high_arith` -/
theorem high_arith (F : ℓ.Full) {y rc cost Rs Xs t : ℕ} {an aa af az : ℤ} (c1 : ℓ.eta * Rs ≤ cost + 14 * ℓ.eta) (c2 : cost = y) (c3 : ℓ.eta * Xs ≤ rc + 7 * ℓ.eta)
    (ch : ((y + rc + 26 * ℓ.eta : ℕ) : ℤ) ≤ ℓ.eta * (an - aa)) (lp : an ≤ af + (Xs : ℤ)) (e : af ≤ az + ((Rs - t : ℕ) : ℤ)) : aa + 5 ≤ az := by
  have := short_arith F c1 c2 c3 ch
  omega

end KagomeFront.Pic.Gen
