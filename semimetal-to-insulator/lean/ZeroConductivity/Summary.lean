/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroConductivity.Instances

/-!
# Theorem 2 of the paper in one statement

`theorem_two`: parts (a), (b), (c), (d).  The numbers `Δ_κ = Dl U (3 t e^κ)`, `C_κ = Cw U (3 t e^κ)` and `Δ = Dl U (3 t)`, `C = Cw U (3 t)` are those of
(1.3) in the paper.
-/

open Matrix Finset Filter Topology

namespace ZeroConductivity

theorem kappa_iff {t U κ : ℝ} (ht : 0 < t) (hU : 6 * (1 + √2) * t < U) (h : κ < Real.log (U / (6 * (1 + √2) * t))) :
    (1 + √2) * (3 * t * Real.exp κ) < U / 2 := by
  have h0 : 0 < 6 * (1 + √2) * t := by positivity
  have h1 := (Real.lt_log_iff_exp_lt (div_pos (h0.trans hU) h0)).1 h
  rw [lt_div_iff₀ h0] at h1
  linarith

/-- **Theorem 2 of the paper.** -/
theorem theorem_two {t U : ℝ} (e : ℝ) (ht : 0 < t) (hU : 6 * (1 + √2) * t < U) :
    -- (a) the bound on the finite torus
    (∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ β > 0, ∀ p > 0, (∃ j : ℤ, p * β = 2 * Real.pi * j) →
      ∀ κ ≥ 0, κ < Real.log (U / (6 * (1 + √2) * t)) → ∀ l m,
      ‖sigma L e t U β p l m‖ ≤ e ^ 2 / (1 - Real.exp (-Dl U (3 * t * Real.exp κ) * β)) ^ 2
        * (8 * √3 * (t ^ 2 * Cw U (3 * t) ^ 2 / Dl U (3 * t) ^ 3) * p
          + 24 * √3 * (t ^ 2 * Cw U (3 * t * Real.exp κ) ^ 2 / Dl U (3 * t * Real.exp κ)) * (L * Real.exp (-(2 * κ * (L - 1))) / p))) ∧
    -- (b) zero conductivity: first the size, then the inverse temperature, then the frequency
    (∀ l m, Tendsto (fun p : ℝ => limsup (fun β : ℝ => limsup (fun n : ℕ => ‖sigma (n + 1) e t U β p l m‖ₑ) atTop) (atTop ⊓ 𝓟 (Mats p)))
      (𝓝[>] 0) (𝓝 0)) ∧
    -- (c) on the torus: the current leads from a ground state only to energies at least `E₀ + 2Δ`
    (∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ (l : Fin 2) (Ω ψ : Conf (Site L) → ℂ) (E0 E : ℝ), ham L t U *ᵥ Ω = (E0 : ℂ) • Ω →
      (∀ (φ : Conf (Site L) → ℂ) (E' : ℝ), φ ≠ 0 → ham L t U *ᵥ φ = (E' : ℂ) • φ → E0 ≤ E') →
      ham L t U *ᵥ ψ = (E : ℂ) • ψ → star ψ ⬝ᵥ (curJ L e t l *ᵥ Ω) ≠ 0 → E0 + 2 * Dl U (3 * t) ≤ E) ∧
    -- (c) in the infinite system: no weight at the frequencies `|ω| ≤ ε < 2Δ`
    (∀ l, ∀ ε < 2 * Dl U (3 * t), ∀ η > 0, ∃ β0, ∀ β ≥ β0, ∃ L0, ∀ L ≥ L0, ∀ [NeZero L], wgt L e t U β l ε ≤ η) ∧
    -- (d) the weight at positive temperature, for large tori
    (∀ l, ∀ ε, ∀ β > 0, ∀ η > 0, ∃ L0, ∀ L ≥ L0, ∀ [NeZero L], wgt L e t U β l ε ≤ 2 * Real.pi / (3 * √3)
      * (288 * e ^ 2 * t ^ 2 * Cw U (3 * t) ^ 2 * (β * Real.exp (-(β * (Dl U (3 * t) - ε / 2)))) / (1 - Real.exp (-Dl U (3 * t) * β)) ^ 2) + η) :=
  ⟨fun _ _ hL _ hβ _ hp hj _ hκ hκ' l m => sigma_bound hL ht hκ hβ hp hj (kappa_iff ht hU hκ') l m,
    conductivity_zero e ht hU,
    fun _ _ hL l _ _ _ _ h1 h2 h3 h4 => no_absorption hL ht hU l h1 h2 h3 h4,
    fun l _ hε => no_weight ht hU hε l,
    fun l _ _ hβ => weight_volume ht hU hβ l⟩

end ZeroConductivity
