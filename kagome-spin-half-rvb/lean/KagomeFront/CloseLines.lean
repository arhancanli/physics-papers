/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.CloseReal
import KagomeFront.LineTables

/-! # The hypothesis `hT` of `closeR_line` for the lines A, B, C: the numbers of the table are chances -/

namespace KagomeFront

open Pic

/-- the numbers are at most `1`, and every result of a unit has a positive chance -/
def Chances (ℓ : Gen.Line) (k : ℕ) : Prop := (∀ f ∈ Gen.losses ℓ k, f ≤ 10000) ∧ (∀ p ∈ Pic.probs (Gen.losses ℓ k), 0 < p) ∧ 0 < Pic.full (Gen.losses ℓ k)

instance (ℓ : Gen.Line) (k : ℕ) : Decidable (Chances ℓ k) := by unfold Chances; infer_instance

theorem chances_all {ℓ : Gen.Line} (h : ∀ k < 4, Chances ℓ k) (k : ℕ) : Chances ℓ k := by
  rcases Nat.lt_or_ge k 4 with c | c
  · exact h k c
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    exact h 3 (by norm_num)

theorem chances_A : ∀ k, Chances Gen.lA k := chances_all (by decide +kernel)
theorem chances_B : ∀ k, Chances Gen.lineB k := chances_all (by decide +kernel)
theorem chances_C : ∀ k, Chances Gen.lineC k := chances_all (by decide +kernel)

end KagomeFront

#print axioms KagomeFront.chances_A
#print axioms KagomeFront.chances_C
