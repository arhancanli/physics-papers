/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PT4Final7

/-!
# The final theorem with every definition written out

Theorem 1.1 of the paper (parts (1) and (2)) for every `q ≥ 7`, with notions of Mathlib only. `p β ζ` is the limit of `L⁻³ log Z` for the `q`-state Potts model on the tori `(ℤ/L)³`,
`L = 2^k`, with weight `e^β` for every bond with equal ends and `e^ζ` for every site of colour `0`; `θ β` is the right derivative of `ζ ↦ p β ζ` at `0`.
At one `β' > 0` both `θ` and the left and right derivatives of `β ↦ p β 0` jump. Not stated: that `β'` is the point where order first appears.
-/

open Filter Topology

theorem potts_three_dimensions_q_ge_7 (q : ℕ) (hq : 7 ≤ q) :
    ∃ (p : ℝ → ℝ → ℝ) (θ : ℝ → ℝ),
      (∀ β ζ : ℝ, Tendsto (fun k : ℕ =>
        Real.log (∑ s : (Fin 3 → ZMod (2 ^ k)) → Fin q,
          Real.exp (β * ((∑ x : Fin 3 → ZMod (2 ^ k), ∑ i : Fin 3, if s x = s (x + Pi.single i 1) then 1 else 0 : ℕ) : ℝ)
            + ζ * ((∑ x : Fin 3 → ZMod (2 ^ k), if (s x : ℕ) = 0 then 1 else 0 : ℕ) : ℝ))) / (((2 ^ k : ℕ) : ℝ)) ^ 3) atTop (𝓝 (p β ζ))) ∧
      (∀ β, 0 < β → Tendsto (fun ζ => (p β ζ - p β 0) / ζ) (𝓝[>] 0) (𝓝 (θ β))) ∧
      (∀ β₁ β₂, 0 < β₁ → β₁ ≤ β₂ → θ β₁ ≤ θ β₂) ∧
      ∃ β' : ℝ, 0 < β' ∧ (∀ β, 0 < β → β < β' → θ β ≤ 1 / 2 - 149 / 5000) ∧ (∀ β, β' ≤ β → 1 / 2 + 149 / 5000 ≤ θ β) ∧
        ∃ eL eR : ℝ, eL < eR ∧ HasDerivWithinAt (fun β => p β 0) eL (Set.Iio β') β' ∧ HasDerivWithinAt (fun β => p β 0) eR (Set.Ioi β') β' := by
  obtain ⟨p, θ, hp, hθ, hmono, β', h0, h1, h2, h3⟩ := Potts.potts_full_7 hq
  exact ⟨p, θ, hp, hθ, fun β₁ β₂ h hle => hmono h (lt_of_lt_of_le h hle) hle, β', h0, h1, h2, h3⟩

#print axioms potts_three_dimensions_q_ge_7
