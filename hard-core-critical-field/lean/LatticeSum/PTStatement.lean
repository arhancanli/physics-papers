/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# The statement: a jump in the three-dimensional Potts model, for the limit of finite tori

Everything is written with notions of Mathlib only. No Gibbs measure of the infinite system occurs: the density of the favoured colour is the
one-sided derivative of the pressure in the field.

* `Z q L β ζ`: the partition function on the torus `(ℤ/L)³` with `q` colours; every bond with equal ends has weight `e^β`, every site of
  colour `0` (called colour 1 in the paper) has weight `e^ζ`;
* `press`: `L⁻³ log Z`;
* `IsPressure q p`: `p β ζ` is the limit of `press` along `L = 2^k`;
* `IsDensity p θ`: `θ β` is the right derivative of `ζ ↦ p β ζ` at `0`. It is the share of colour `0` in the phase that favours it.

`JumpStatement q δ` is part (1) of Theorem 1.1 of the paper for `q` colours, with `δ` half of the jump; it is proved for every `q ≥ 7` in `PT4All.lean`, and both parts of the
theorem together in `PT4Final7.lean` and `PT4Check.lean`. `WeakJumpStatement q δ` does not say that `θ` is monotone.
This file proves nothing about them; it only proves that `p` and `θ` are determined by the two conditions.
-/

open Finset Filter Topology

namespace Potts

/-- The sites of the torus. -/
abbrev Site (L : ℕ) := Fin 3 → ZMod L

/-- Number of bonds `{x, x + e_i}` whose ends have the same colour. -/
noncomputable def equalBonds {q L : ℕ} [NeZero L] (s : Site L → Fin q) : ℕ :=
  ∑ x : Site L, ∑ i : Fin 3, if s x = s (x + Pi.single i 1) then 1 else 0

/-- Number of sites with the favoured colour. -/
noncomputable def favoured {q L : ℕ} [NeZero L] (s : Site L → Fin q) : ℕ :=
  ∑ x : Site L, if (s x : ℕ) = 0 then 1 else 0

/-- The partition function of the `q`-state Potts model on the torus `(ℤ/L)³`. -/
noncomputable def Z (q L : ℕ) [NeZero L] (β ζ : ℝ) : ℝ :=
  ∑ s : Site L → Fin q, Real.exp (β * equalBonds s + ζ * favoured s)

/-- The pressure of the torus. -/
noncomputable def press (q L : ℕ) [NeZero L] (β ζ : ℝ) : ℝ := Real.log (Z q L β ζ) / (L : ℝ) ^ 3

/-- `p` is the pressure of the infinite system. -/
def IsPressure (q : ℕ) (p : ℝ → ℝ → ℝ) : Prop :=
  ∀ β ζ, Tendsto (fun k : ℕ => press q (2 ^ k) β ζ) atTop (𝓝 (p β ζ))

/-- `θ β`, `β > 0`, is the density of the favoured colour: the right derivative of the pressure in the field, at field `0`. -/
def IsDensity (p : ℝ → ℝ → ℝ) (θ : ℝ → ℝ) : Prop :=
  ∀ β, 0 < β → Tendsto (fun ζ => (p β ζ - p β 0) / ζ) (𝓝[>] 0) (𝓝 (θ β))

/-- **Part (1).** The pressure and the density exist, `θ` does not decrease, and there is `β' > 0` where `θ` jumps from at most `1/2 - δ`
to at least `1/2 + δ`. -/
def JumpStatement (q : ℕ) (δ : ℝ) : Prop :=
  ∃ (p : ℝ → ℝ → ℝ) (θ : ℝ → ℝ), IsPressure q p ∧ IsDensity p θ ∧ MonotoneOn θ (Set.Ioi 0) ∧
    ∃ β' : ℝ, 0 < β' ∧ (∀ β, 0 < β → β < β' → θ β ≤ 1 / 2 - δ) ∧ ∀ β, β' ≤ β → 1 / 2 + δ ≤ θ β

/-- **The weak statement.** The pressure and the density exist, and from some `β₀ > 0` on the values `1/2 - δ < θ < 1/2 + δ` do not occur, although
`θ` lies below them at `β₀` and above them at some `β₁ > β₀`. So `θ` has a point of discontinuity between `β₀` and `β₁`. -/
def WeakJumpStatement (q : ℕ) (δ : ℝ) : Prop :=
  ∃ (p : ℝ → ℝ → ℝ) (θ : ℝ → ℝ), IsPressure q p ∧ IsDensity p θ ∧
    ∃ β₀ β₁ : ℝ, 0 < β₀ ∧ β₀ < β₁ ∧ θ β₀ ≤ 1 / 2 - δ ∧ 1 / 2 + δ ≤ θ β₁ ∧ ∀ β, β₀ ≤ β → θ β ≤ 1 / 2 - δ ∨ 1 / 2 + δ ≤ θ β

/-- The pressure is determined by `IsPressure`. -/
theorem IsPressure.unique {q : ℕ} {p p' : ℝ → ℝ → ℝ} (h : IsPressure q p) (h' : IsPressure q p') : p = p' :=
  funext fun β => funext fun ζ => tendsto_nhds_unique (h β ζ) (h' β ζ)

/-- The density is determined by `IsDensity` for `β > 0`. -/
theorem IsDensity.unique {p : ℝ → ℝ → ℝ} {θ θ' : ℝ → ℝ} (h : IsDensity p θ) (h' : IsDensity p θ') {β : ℝ} (hβ : 0 < β) : θ β = θ' β :=
  tendsto_nhds_unique (h β hβ) (h' β hβ)

/-- The weak statement implies that `θ` is not continuous, if `δ > 0`. -/
theorem WeakJumpStatement.discontinuous {q : ℕ} {δ : ℝ} (hδ : 0 < δ) (h : WeakJumpStatement q δ) :
    ∃ (p : ℝ → ℝ → ℝ) (θ : ℝ → ℝ), IsPressure q p ∧ IsDensity p θ ∧ ∃ β > 0, ¬ ContinuousAt θ β := by
  obtain ⟨p, θ, hp, hθ, β₀, β₁, h0, h01, ha, hb, hgap⟩ := h
  refine ⟨p, θ, hp, hθ, ?_⟩
  by_contra hc
  push Not at hc
  have hcont : ContinuousOn θ (Set.Icc β₀ β₁) := fun β hβ => (hc β (h0.trans_le hβ.1)).continuousWithinAt
  obtain ⟨β, hβ, hv⟩ := intermediate_value_Icc h01.le hcont (show (1 / 2 : ℝ) ∈ Set.Icc (θ β₀) (θ β₁) from ⟨by linarith, by linarith⟩)
  rcases hgap β hβ.1 with h | h <;> linarith

end Potts
