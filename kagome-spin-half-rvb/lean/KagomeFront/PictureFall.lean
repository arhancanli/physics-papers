/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.PictureSound
import KagomeFront.Rule

/-! # `Solved` in real numbers

`solved_fall`: the inequality in `Solved`, which is one between natural numbers, is (8.1): the cost, in units of the paper, falls on average by at least the probability of success times the number of
coarse edges, if every loss is followed by the new plan with the allowance `E`. -/

namespace KagomeFront.Pic

open Cost

theorem probs_sum (K : ℕ) : (probs (losses K)).sum + full (losses K) = 10000 ^ (losses K).length ∧ 0 < full (losses K) ∧ ∀ p ∈ probs (losses K), 0 < p := by
  rcases K with _ | _ | _ | K
  · decide
  · decide
  · decide
  · change (probs [434, 434, 434]).sum + full [434, 434, 434] = 10000 ^ 3 ∧ 0 < full [434, 434, 434] ∧ ∀ p ∈ probs [434, 434, 434], 0 < p; decide

theorem real_sum (e : ℕ) (Z V : ℝ) : ∀ (ps cs : List ℕ), cs.length = ps.length →
    (List.zipWith (fun p c : ℕ => (p : ℝ) / Z * (((c : ℝ) + e) / 1000 - V)) ps cs).sum = (((List.zipWith (fun p c => p * (c + e)) ps cs).sum : ℕ) : ℝ) / (1000 * Z) - V * ((ps.sum : ℕ) : ℝ) / Z
  | [], cs, _ => by simp
  | p :: ps, [], h => by simp at h
  | p :: ps, c :: cs, h => by
    rw [List.zipWith_cons_cons, List.zipWith_cons_cons, List.sum_cons, List.sum_cons, List.sum_cons, real_sum e Z V ps cs (by simpa using h)]
    push_cast
    by_cases hz : Z = 0
    · subst hz; simp
    · field_simp
      ring

/-- **(8.1) in real numbers.**  `p / Z`: probabilities of the losses, `full / Z`: probability that the unit succeeds; they add up to `1` (`probs_sum`); `cs i / 1000`: cost of the new plan after the loss
of step `i`; `V`: cost of the old plan; `H / 1000`: cost of the unit, by which the plan becomes cheaper after a success. -/
theorem solved_fall {b : Beg} {A : ℕ → ℤ} {m T N : ℕ} (h : Solved b A m T N) (hu : ¬ (unitK b N = 3 ∧ N = 1)) :
    ∃ cs : List ℕ, cs.length = (probs (losses (unitK b N))).length ∧ (∀ i, i < (probs (losses (unitK b N))).length → ∃ kd P d R, Plan b A m T N i (cs.getD i 0) kd P d R) ∧
      (List.zipWith (fun p c : ℕ => (p : ℝ) / (10000 : ℝ) ^ (losses (unitK b N)).length * (((c : ℝ) + allow) / 1000 - (oldCost b T N : ℝ) / 1000)) (probs (losses (unitK b N))) cs).sum +
        (full (losses (unitK b N)) : ℝ) / (10000 : ℝ) ^ (losses (unitK b N)).length * (-((H wA (unitK b N) T N (if b.lone then 4 else b.l.headD 0 - 1) : ℕ) : ℝ) / 1000) ≤
      -((full (losses (unitK b N)) : ℝ) / (10000 : ℝ) ^ (losses (unitK b N)).length * (edgesK (unitK b N) : ℝ)) := by
  unfold Solved at h
  simp only at h
  obtain ⟨cs, l1, l2, l3⟩ := h.resolve_left hu
  refine ⟨cs, l1, l2, ?_⟩
  rw [real_sum _ _ _ _ _ l1]
  have q : (((List.zipWith (fun p c => p * (c + allow)) (probs (losses (unitK b N))) cs).sum : ℕ) : ℝ) + (full (losses (unitK b N)) : ℝ) * (1000 * (edgesK (unitK b N) : ℝ)) ≤
      (oldCost b T N : ℝ) * (((probs (losses (unitK b N))).sum : ℕ) : ℝ) + (full (losses (unitK b N)) : ℝ) * ((H wA (unitK b N) T N (if b.lone then 4 else b.l.headD 0 - 1) : ℕ) : ℝ) := by
    exact_mod_cast l3
  generalize (((List.zipWith (fun p c => p * (c + allow)) (probs (losses (unitK b N))) cs).sum : ℕ) : ℝ) = S at q ⊢
  generalize (((probs (losses (unitK b N))).sum : ℕ) : ℝ) = P at q ⊢
  generalize ((H wA (unitK b N) T N (if b.lone then 4 else b.l.headD 0 - 1) : ℕ) : ℝ) = HH at q ⊢
  generalize (oldCost b T N : ℝ) = V at q ⊢
  generalize (full (losses (unitK b N)) : ℝ) = F at q ⊢
  generalize (edgesK (unitK b N) : ℝ) = E at q ⊢
  have hZ : (0 : ℝ) < (10000 : ℝ) ^ (losses (unitK b N)).length := by positivity
  generalize (10000 : ℝ) ^ (losses (unitK b N)).length = Z at hZ ⊢
  have e : S / (1000 * Z) - V / 1000 * P / Z + F / Z * (-HH / 1000) + F / Z * E = (S + F * (1000 * E) - (V * P + F * HH)) / (1000 * Z) := by
    field_simp
    ring
  have : (S + F * (1000 * E) - (V * P + F * HH)) / (1000 * Z) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

end KagomeFront.Pic
