/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.ReduceCost

/-! # A new plan costs at least `η` for every edge, up to a constant -/

namespace KagomeFront

open Pic

namespace Pic

open Cost

/-- a new plan costs at least `η` for every edge, up to a constant; here the field `two` of `Plan` is needed -/
theorem new_big (kd : ℕ) (last : Bool) {R : List ℕ} (h : ∀ q ∈ R.tail, 2 ≤ q) : 616177 * R.sum ≤ newCost kd last 0 R + 14 * 616177 := by
  cases R with
  | nil => exact Nat.zero_le _
  | cons L Ls =>
    have e : newCost kd last 0 (L :: Ls) = firstCost kd (last && Ls.isEmpty) L + restCost last 0 Ls := by
      rw [new_cons, b0, run_false, Nat.zero_sub]
    have h1 : 616177 * L ≤ firstCost kd (last && Ls.isEmpty) L + 7 * 616177 := by
      generalize (last && Ls.isEmpty) = b
      unfold firstCost
      split_ifs
      · exact (per_ge (f := X wA b 2) (fun L hL => per perA b 2 hL) L).trans (Nat.add_le_add_right ((le_max_left _ _).trans (le_max_left _ _)) _)
      · exact per_ge (f := X wA b 0) (fun L hL => per perA b 0 hL) L
    have h2 := restCost_ge last Ls h
    rw [e, List.sum_cons, Nat.mul_add]
    clear e
    generalize firstCost kd (last && Ls.isEmpty) L = u at h1 ⊢
    generalize restCost last 0 Ls = v at h2 ⊢
    omega

end Pic

end KagomeFront
