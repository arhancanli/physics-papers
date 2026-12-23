/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PT4Energy
import PT4All

/-! Theorem 1.1 of the paper for every `q ≥ 7`: the density and the energy jump at one `β'`. -/

namespace Potts

theorem potts_full_7 {q : ℕ} (hq : 7 ≤ q) : FullJump q (149 / 5000) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  exact (potts_jump_7 hq).full (by omega) (by norm_num)

end Potts

#print axioms Potts.potts_full_7
