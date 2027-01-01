/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WholePlan

/-! # What is dead for whole plans is dead for the pictures -/

namespace KagomeFront

open Pic

/-- a node that is dead for whole plans is dead for the pictures of the class `(T, N)` -/
theorem deadW_dead {B : Board} {r T N K M i : ℕ} {q : ℤ × ℤ} (C : B.Cls r T N) (far : B.a + 34 ≤ B.o) (hi : i < 6) (h : DeadW B.back M r K i q) : dead (if T = 1 then N else 3) i q = true := by
  obtain ⟨d, nb, -, -⟩ := h
  by_cases t : T = 1
  · rw [if_pos t]
    rcases C with ⟨-, C⟩ | ⟨c1, -, -, c4⟩
    · have ar : B.back r = 1 := by
        have := C.T
        rw [t] at this
        by_contra c
        rw [if_neg c] at this; omega
      have cN := C.N
      rcases Nat.lt_or_ge r 3 with c | c
      · rw [ar] at nb
        unfold Behind at nb
        rw [if_neg (by norm_num)] at nb
        dsimp only at nb
        rw [show N = r by omega]
        interval_cases r <;> interval_cases i <;> simp [dead] at d nb ⊢ <;> omega
      · rw [show N = 3 by omega]; exact d
    · rw [show N = 3 by omega]; exact d
  · rw [if_neg t]; exact d

end KagomeFront
