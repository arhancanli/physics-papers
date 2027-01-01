/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.TreesAll
import KagomeFront.ReduceBegs

/-! # Lemmas 8.3, 8.4 and 8.5 for line A, without hypotheses -/

namespace KagomeFront.Pic

theorem begs_same : begs = begsR := by kernel_rfl

/-- **`BeginningsT`**: every plan of a board has a true beginning for which (8.1) holds. -/
theorem beginningsK : BeginningsK := by
  refine beginnings_line_A (by rw [← begs_same]; exact begs_cover) (fun b hb => ?_)
  rw [← begs_same, ← begs_eq, List.mem_map] at hb
  obtain ⟨D, h1, rfl⟩ := hb
  exact (trees_ok D h1).decided

theorem beginningsT : BeginningsT := beginningsK.toT

end KagomeFront.Pic

#print axioms KagomeFront.Pic.beginningsK
#print axioms KagomeFront.Pic.beginningsT
