/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.EarWin
/-! # The finite check in portions of twelve windows (one theorem each, so that the kernel gives its memory back) -/
namespace KagomeFront.Ear
def WSk (k : ℕ) : List (List ℕ × ℕ) := ((BL.drop (4 * k)).take 4).flatMap fun B => [(B, 0), (B, 1), (B, 2)]
theorem BL_mem : ∀ B ∈ [0, 1, 2, 4, 5].sublists, ∃ k, k < 8 ∧ B ∈ (BL.drop (4 * k)).take 4 := by decide +kernel
theorem of_runs {A : List ℕ} {T : List (ℕ × ℕ × ℕ)} {l : ℕ → List ℕ} (h : ∀ k, k < 8 → run A T (WSk k) (l k) = true) {B : List ℕ} (hB : B ∈ [0, 1, 2, 4, 5].sublists) {j : ℕ} (hj : j < 3) {X : List Win.Tri} (hX : IsWide A B j X) :
    ∃ f, f < 1 ∧ WideCert A B j X f := by
  obtain ⟨k, hk, hB⟩ := BL_mem B hB
  obtain ⟨b, e, e', q⟩ := run_sound _ _ (h k hk) (B, j) (List.mem_flatMap.2 ⟨B, hB, by interval_cases j <;> simp⟩)
  exact wide_of hX q
theorem eight {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ k, k < 8 → P k := fun k hk => by
  interval_cases k <;> assumption
/-- CONTROL: wrong data are refused (no ears given) -/
theorem control_none : run [3] [] (WSk 0) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = false := by decide +kernel
end KagomeFront.Ear
#print axioms KagomeFront.Ear.of_runs
