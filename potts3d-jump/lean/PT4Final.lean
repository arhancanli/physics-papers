/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PT4Energy
import PT3Main

/-! Both parts of Theorem 1.1 of the paper for `q ≥ 8`: the density and the energy jump at one `β'`. -/

namespace Potts

theorem potts_full_8 {q : ℕ} (hq : 8 ≤ q) : FullJump q (161 / 2500) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  exact (potts_jump_8 hq).full (by omega) (by norm_num)

end Potts

#print axioms Potts.potts_full_8
