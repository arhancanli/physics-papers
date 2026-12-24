/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.TimeOrder

/-!
# Units of the paper: time step `δ`, hopping `lam` between the blocks, word kernel `ρ`

`sliced_gd`: with the weights `g = δ lam` (one hop in a time step) and `w_kl = δ² lam ρ_kl` (word `(lam/2) ∬ ρ a a`), for every number of time steps, every
gauge field and every complex source: `|SS(A,h)| ≤ exp (1/2 (∑_kl δ² ρ_kl²) ∑_b |h_b|²) |SS(0,0)|`; `∑ δ² ρ²` is the Riemann sum of the number `ω` of the paper.
-/

open Matrix Finset GD
open scoped ComplexConjugate

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

theorem Om_scaled {U : Type} [Fintype U] {δ lam : ℝ} (hδ : 0 < δ) (hl : 0 < lam) (ρ : U → U → ℝ) :
    Om (fun _ : U => δ * lam) (fun k l => δ ^ 2 * lam * ρ k l) = ∑ k, ∑ l, δ ^ 2 * ρ k l ^ 2 := by
  unfold Om
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  have h1 := hδ.ne'; have h2 := hl.ne'
  field_simp

theorem sliced_gd {A₀ K J : Type} [Fintype A₀] [LinearOrder A₀] [Fintype K] [LinearOrder K] [Fintype J] {R : Matrix A₀ A₀ ℝ}
    {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)] [Nonempty A₀] (hR : R * Rᵀ = 1) {γ : K → FreeAlgebra ℝ (A₀ × A₀)} (hγ : ∀ n, PHsym R (γ n))
    {v : J → A₀ → ℝ} (hv : ∀ j β, ∑ α, v j α * R α β = v j β) {δ lam : ℝ} (hδ : 0 < δ) (hl : 0 < lam) {ρ : K × J → K × J → ℝ}
    (hρ : ∀ k l, ρ l k = -ρ k l) (𝒜 : Bnd L → ℝ) (h : Bnd L → ℂ) :
    ‖SS st (fun _ => δ * lam) (fun k l => δ ^ 2 * lam * ρ k l) (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) sT (path γ v) (dat 𝒜 h)‖
      ≤ Real.exp ((∑ k, ∑ l, δ ^ 2 * ρ k l ^ 2) / 2 * ∑ β, Complex.normSq (h β))
        * ‖SS st (fun _ => δ * lam) (fun k l => δ ^ 2 * lam * ρ k l) (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) sT (path γ v) (dat 0 0)‖ := by
  have h1 := path_domination hR hγ hv (g := fun _ => δ * lam) (fun _ => mul_pos hδ hl) (w := fun k l => δ ^ 2 * lam * ρ k l)
    (fun k l => by rw [hρ]; ring) 𝒜 h
  rwa [Om_scaled hδ hl] at h1
end EF
