/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Runs

/-! # Waiting for an event that comes after one or two units

`Two p P Q s`: in a state `s` with `Q` the next unit leads to `P` with a chance of at least `p`; in a state without `Q` it leads to `P` or to `Q`.  Section 9 (b): `P` = "the final direction is raised", `Q` = "one unit
of the last ray is cut".  `m` such states in a row without `P` have a probability of at most `2 (1 - p ^ 2 / 2) ^ m`. -/

namespace KagomeFront

open Finset

namespace Coins

variable {S ι : Type*} [Fintype ι] (w : Coins S ι)

/-- `P` is reached by one unit from a state with `Q`, and `P` or `Q` from a state without -/
def Two (p : ℝ) (P Q : S → Prop) (s : S) : Prop := (Q s → p ≤ w.chance P s) ∧ (¬ Q s → p ≤ w.chance (fun t => P t ∨ Q t) s)

open Classical in
/-- **Two units.** -/
theorem tries_two {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (P Q : S → Prop) : ∀ (m N : ℕ), m ≤ N → ∀ s : S,
    w.pr N s (fun f => ∀ j, j < m → w.Two p P Q (f j) ∧ ¬ P (f (j + 1))) ≤ (if Q s then 2 - p else 2) * (1 - p ^ 2 / 2) ^ m := by
  have r0 : 0 ≤ 1 - p ^ 2 / 2 := by nlinarith
  intro m
  induction m with
  | zero =>
    intro N _ s
    refine (w.pr_le_one N s _).trans ?_
    rw [pow_zero, mul_one]; split_ifs <;> linarith
  | succ m ih =>
    intro N hN s
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have z0 := pow_nonneg r0 m
    rw [pow_succ]
    generalize (1 - p ^ 2 / 2) ^ m = z at z0 ih ⊢
    simp only [pr]
    by_cases hs : w.Two p P Q s
    swap
    · calc _ ≤ ∑ i, w.p s i * 0 := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (le_of_eq (w.pr_false _ _ _ (fun f _ h => hs (h 0 (by omega)).1))) (w.p_nonneg s i))
        _ = 0 := by simp only [mul_zero, sum_const_zero]
        _ ≤ _ := by refine mul_nonneg ?_ (mul_nonneg z0 r0); split_ifs <;> linarith
    have rest : ∀ i, w.pr N (w.next s i) (fun f => ∀ j, j < m + 1 → w.Two p P Q (cons s f j) ∧ ¬ P (cons s f (j + 1))) ≤
        if P (w.next s i) then 0 else (if Q (w.next s i) then 2 - p else 2) * z := by
      intro i
      by_cases hP : P (w.next s i)
      · rw [if_pos hP]
        exact le_of_eq (w.pr_false _ _ _ (fun f hf h => (h 0 (by omega)).2 (by rw [cons_succ, hf.1]; exact hP)))
      · rw [if_neg hP]
        exact (w.pr_mono _ _ _ _ (fun f _ hq j hj => hq (j + 1) (by omega))).trans (ih N (by omega) (w.next s i))
    have key : ∀ (W : S → Prop) (x y : ℝ), ∑ i, w.p s i * (if W (w.next s i) then x else y) = y + (x - y) * w.chance W s := by
      intro W x y
      have : ∀ i, w.p s i * (if W (w.next s i) then x else y) = y * w.p s i + (x - y) * (if W (w.next s i) then w.p s i else 0) := fun i => by split_ifs <;> ring
      rw [sum_congr rfl (fun i _ => this i), sum_add_distrib, ← mul_sum, ← mul_sum, w.p_sum, mul_one, chance]
    by_cases hQ : Q s
    · have ch := hs.1 hQ
      rw [if_pos hQ]
      calc _ ≤ ∑ i, w.p s i * (if P (w.next s i) then 0 else 2 * z) := by
            refine sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ((rest i).trans ?_) (w.p_nonneg s i))
            split_ifs
            · exact le_rfl
            · exact mul_le_mul_of_nonneg_right (by linarith) z0
            · exact le_rfl
        _ = 2 * z + (0 - 2 * z) * w.chance P s := key P 0 (2 * z)
        _ ≤ _ := by nlinarith [mul_nonneg z0 (mul_nonneg hp (sub_nonneg.mpr hp1)), mul_nonneg z0 (pow_nonneg hp 3), mul_nonneg z0 (sub_nonneg.mpr ch)]
    · have ch := hs.2 hQ
      rw [if_neg hQ]
      obtain ⟨W, hW⟩ : ∃ W : S → Prop, W = fun t => P t ∨ Q t := ⟨_, rfl⟩
      rw [← hW] at ch
      have hWi : ∀ t, W t ↔ P t ∨ Q t := fun t => by rw [hW]
      calc _ ≤ ∑ i, w.p s i * (if W (w.next s i) then (2 - p) * z else 2 * z) := by
            refine sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ((rest i).trans ?_) (w.p_nonneg s i))
            by_cases hP : P (w.next s i)
            · rw [if_pos hP, if_pos ((hWi _).mpr (Or.inl hP))]; exact mul_nonneg (by linarith) z0
            · rw [if_neg hP]
              by_cases hQ' : Q (w.next s i)
              · rw [if_pos hQ', if_pos ((hWi _).mpr (Or.inr hQ'))]
              · rw [if_neg hQ', if_neg (fun h => ((hWi _).mp h).elim hP hQ')]
        _ = 2 * z + ((2 - p) * z - 2 * z) * w.chance W s := key W _ _
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hp z0) (sub_nonneg.mpr ch)]

end Coins

end KagomeFront
