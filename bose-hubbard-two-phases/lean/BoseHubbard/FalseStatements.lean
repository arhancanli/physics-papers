/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.TwoPhases

/-!
# Two false statements, refuted in Lean

If one number in the theorem is changed, the statement becomes false, and Lean proves that it is false: the theorem on the insulator cannot hold from `U ≥ 5` on,
because of the condensate; the theorem on the condensate cannot hold up to `U ≤ 468`, because of the insulator. The file `Control.lean` shows that the compiler
refuses the proofs of the theorems when they are given for such changed statements.
-/

namespace BoseHubbard
open Finset

/-- The theorem on the insulator with `U ≥ 5` in place of `U ≥ 468` is false. -/
theorem insulator_from_five_is_false : ¬ ∀ (L : ℕ) [NeZero L] (U : ℝ), 2 ≤ L → 5 ≤ U → ∀ ψ : Fock (Tor 3 L), IsGround L U (L ^ 3) ψ → gamma0 ψ ≤ 2 := by
  intro h
  haveI : NeZero (30000 : ℕ) := ⟨by norm_num⟩
  obtain ⟨ψ, hψ⟩ := ground_exists (L := 30000) (U := 5) (by norm_num) (30000 ^ 3)
  have h1 := h 30000 5 (by norm_num) le_rfl ψ hψ
  have h2 := condensate (L := 30000) (U := 5) le_rfl (by norm_num) (by norm_num) hψ
  rw [lt_div_iff₀ (by positivity)] at h2
  norm_num at h2
  linarith

/-- The theorem on the condensate with `U ≤ 468` in place of `U ≤ 5.5` is false. -/
theorem condensate_up_to_468_is_false : ¬ ∀ (L : ℕ) [NeZero L] (U : ℝ), 30000 ≤ L → 0 < U → U ≤ 468 → ∀ ψ : Fock (Tor 3 L),
    IsGround L U (L ^ 3) ψ → 30 / 100 < gamma0 ψ / (L : ℝ) ^ 3 := by
  intro h
  haveI : NeZero (30000 : ℕ) := ⟨by norm_num⟩
  obtain ⟨ψ, hψ⟩ := ground_exists (L := 30000) (U := 468) (by norm_num) (30000 ^ 3)
  have h1 := h 30000 468 le_rfl (by norm_num) le_rfl ψ hψ
  have h2 := insulator (L := 30000) (U := 468) (by norm_num) le_rfl hψ
  rw [lt_div_iff₀ (by positivity)] at h1
  norm_num at h1
  linarith

end BoseHubbard
