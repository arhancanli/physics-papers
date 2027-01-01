/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LineB.Costs

/-! # `Solved` in real numbers, for every line. -/

namespace KagomeFront.Pic.Gen

open Cost

variable {ℓ : Line}

/-- **(8.1) in real numbers.**  `p / Z`: probabilities of the losses ℓ, `full / Z`: probability that the unit succeeds; they add up to `1` (`probs_sum`); `cs i / 1000`: cost of the new plan after the loss
of step `i`; `V`: cost of the old plan; `H / 1000`: cost of the unit, by which the plan becomes cheaper after a success. -/
theorem solved_fall {b : Beg} {A : ℕ → ℤ} {m T N : ℕ} (h : Solved ℓ b A m T N) (hu : ¬ (unitK b N = 3 ∧ N = 1)) :
    ∃ cs : List ℕ, cs.length = (probs (losses ℓ (unitK b N))).length ∧ (∀ i, i < (probs (losses ℓ (unitK b N))).length → ∃ kd P d R, Plan ℓ b A m T N i (cs.getD i 0) kd P d R) ∧
      (List.zipWith (fun p c : ℕ => (p : ℝ) / (10000 : ℝ) ^ (losses ℓ (unitK b N)).length * (((c : ℝ) + ℓ.allow) / 1000 - (oldCost ℓ b T N : ℝ) / 1000)) (probs (losses ℓ (unitK b N))) cs).sum +
        (full (losses ℓ (unitK b N)) : ℝ) / (10000 : ℝ) ^ (losses ℓ (unitK b N)).length * (-((H ℓ.w (unitK b N) T N (if b.lone then 4 else b.l.headD 0 - 1) : ℕ) : ℝ) / 1000) ≤
      -((full (losses ℓ (unitK b N)) : ℝ) / (10000 : ℝ) ^ (losses ℓ (unitK b N)).length * (edgesK (unitK b N) : ℝ)) := by
  unfold Solved at h
  simp only at h
  obtain ⟨cs, l1, l2, l3⟩ := h.resolve_left hu
  refine ⟨cs, l1, l2, ?_⟩
  rw [real_sum _ _ _ _ _ l1]
  have q : (((List.zipWith (fun p c => p * (c + ℓ.allow)) (probs (losses ℓ (unitK b N))) cs).sum : ℕ) : ℝ) + (full (losses ℓ (unitK b N)) : ℝ) * (1000 * (edgesK (unitK b N) : ℝ)) ≤
      (oldCost ℓ b T N : ℝ) * (((probs (losses ℓ (unitK b N))).sum : ℕ) : ℝ) + (full (losses ℓ (unitK b N)) : ℝ) * ((H ℓ.w (unitK b N) T N (if b.lone then 4 else b.l.headD 0 - 1) : ℕ) : ℝ) := by
    exact_mod_cast l3
  generalize (((List.zipWith (fun p c => p * (c + ℓ.allow)) (probs (losses ℓ (unitK b N))) cs).sum : ℕ) : ℝ) = S at q ⊢
  generalize (((probs (losses ℓ (unitK b N))).sum : ℕ) : ℝ) = P at q ⊢
  generalize ((H ℓ.w (unitK b N) T N (if b.lone then 4 else b.l.headD 0 - 1) : ℕ) : ℝ) = HH at q ⊢
  generalize (oldCost ℓ b T N : ℝ) = V at q ⊢
  generalize (full (losses ℓ (unitK b N)) : ℝ) = F at q ⊢
  generalize (edgesK (unitK b N) : ℝ) = E at q ⊢
  have hZ : (0 : ℝ) < (10000 : ℝ) ^ (losses ℓ (unitK b N)).length := by positivity
  generalize (10000 : ℝ) ^ (losses ℓ (unitK b N)).length = Z at hZ ⊢
  have e : S / (1000 * Z) - V / 1000 * P / Z + F / Z * (-HH / 1000) + F / Z * E = (S + F * (1000 * E) - (V * P + F * HH)) / (1000 * Z) := by
    field_simp
    ring
  have : (S + F * (1000 * E) - (V * P + F * HH)) / (1000 * Z) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

end KagomeFront.Pic.Gen
