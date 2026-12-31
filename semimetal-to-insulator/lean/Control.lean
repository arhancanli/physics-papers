/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroConductivity.Summary

/-! Red control: a check that accepts everything shows nothing. Two theorems are repeated and must be accepted (`accepted_...`); with the threshold, the order of the limits, one hypothesis or
the conclusion changed they must be refused (`refused_...`). `build.sh` looks for exactly this. A refusal only shows that this proof does not give the changed statement. -/

open Matrix Finset Filter Topology ZeroConductivity

namespace accepted_zero_conductivity
theorem t {t U : ℝ} (e : ℝ) (ht : 0 < t) (hU : 6 * (1 + √2) * t < U) :
    ∀ ε > 0, ∃ p0 > 0, ∀ p, 0 < p → p < p0 → ∃ β0, ∀ β ≥ β0, β ∈ Mats p → ∃ L0, ∀ L ≥ L0, ∀ [NeZero L], ∀ l m, ‖sigma L e t U β p l m‖ ≤ ε :=
  conductivity_eps e ht (by linarith)
end accepted_zero_conductivity

namespace accepted_absorption
theorem t {L : ℕ} [NeZero L] (hL : 2 ≤ L) {e t U : ℝ} (ht : 0 < t) (hU : 6 * (1 + √2) * t < U) (l : Fin 2) {Ω ψ : Conf (Site L) → ℂ} {E0 E : ℝ}
    (hΩ : ham L t U *ᵥ Ω = (E0 : ℂ) • Ω)
    (hmin : ∀ (φ : Conf (Site L) → ℂ) (E' : ℝ), φ ≠ 0 → ham L t U *ᵥ φ = (E' : ℂ) • φ → E0 ≤ E')
    (hψ : ham L t U *ᵥ ψ = (E : ℂ) • ψ) (h : star ψ ⬝ᵥ (curJ L e t l *ᵥ Ω) ≠ 0) : E0 + 2 * Dl U (3 * t) ≤ E :=
  no_absorption hL ht hU l hΩ (by assumption) hψ h
end accepted_absorption

/-! The threshold 4t, near the value 3.8t of the simulations. -/
namespace refused_threshold_four
theorem t {t U : ℝ} (e : ℝ) (ht : 0 < t) (hU : 4 * t < U) :
    ∀ ε > 0, ∃ p0 > 0, ∀ p, 0 < p → p < p0 → ∃ β0, ∀ β ≥ β0, β ∈ Mats p → ∃ L0, ∀ L ≥ L0, ∀ [NeZero L], ∀ l m, ‖sigma L e t U β p l m‖ ≤ ε :=
  conductivity_eps e ht (by linarith)
end refused_threshold_four

/-! The factor √2 dropped: 6 (1 + 1) t = 12 t. -/
namespace refused_without_sqrt_two
theorem t {t U : ℝ} (e : ℝ) (ht : 0 < t) (hU : 6 * (1 + 1) * t < U) :
    ∀ ε > 0, ∃ p0 > 0, ∀ p, 0 < p → p < p0 → ∃ β0, ∀ β ≥ β0, β ∈ Mats p → ∃ L0, ∀ L ≥ L0, ∀ [NeZero L], ∀ l m, ‖sigma L e t U β p l m‖ ≤ ε :=
  conductivity_eps e ht (by linarith)
end refused_without_sqrt_two

/-! The other order of the limits: a size and a temperature that serve all small frequencies. -/
namespace refused_other_order_of_limits
theorem t {t U : ℝ} (e : ℝ) (ht : 0 < t) (hU : 6 * (1 + √2) * t < U) :
    ∀ ε > 0, ∃ L0, ∃ β0, ∃ p0 > 0, ∀ p, 0 < p → p < p0 → ∀ β ≥ β0, β ∈ Mats p → ∀ L ≥ L0, ∀ [NeZero L], ∀ l m, ‖sigma L e t U β p l m‖ ≤ ε :=
  conductivity_eps e ht (by linarith)
end refused_other_order_of_limits

/-! Frequencies that do not belong to the temperature. -/
namespace refused_every_temperature
theorem t {t U : ℝ} (e : ℝ) (ht : 0 < t) (hU : 6 * (1 + √2) * t < U) :
    ∀ ε > 0, ∃ p0 > 0, ∀ p, 0 < p → p < p0 → ∃ β0, ∀ β ≥ β0, ∃ L0, ∀ L ≥ L0, ∀ [NeZero L], ∀ l m, ‖sigma L e t U β p l m‖ ≤ ε :=
  conductivity_eps e ht (by linarith)
end refused_every_temperature

/-! No absorption below 3Δ. -/
namespace refused_three_delta
theorem t {L : ℕ} [NeZero L] (hL : 2 ≤ L) {e t U : ℝ} (ht : 0 < t) (hU : 6 * (1 + √2) * t < U) (l : Fin 2) {Ω ψ : Conf (Site L) → ℂ} {E0 E : ℝ}
    (hΩ : ham L t U *ᵥ Ω = (E0 : ℂ) • Ω)
    (hmin : ∀ (φ : Conf (Site L) → ℂ) (E' : ℝ), φ ≠ 0 → ham L t U *ᵥ φ = (E' : ℂ) • φ → E0 ≤ E')
    (hψ : ham L t U *ᵥ ψ = (E : ℂ) • ψ) (h : star ψ ⬝ᵥ (curJ L e t l *ᵥ Ω) ≠ 0) : E0 + 3 * Dl U (3 * t) ≤ E :=
  no_absorption hL ht hU l hΩ (by assumption) hψ h
end refused_three_delta

/-! An eigenvector that is not a ground state. -/
namespace refused_any_start
theorem t {L : ℕ} [NeZero L] (hL : 2 ≤ L) {e t U : ℝ} (ht : 0 < t) (hU : 6 * (1 + √2) * t < U) (l : Fin 2) {Ω ψ : Conf (Site L) → ℂ} {E0 E : ℝ}
    (hΩ : ham L t U *ᵥ Ω = (E0 : ℂ) • Ω)
    (hψ : ham L t U *ᵥ ψ = (E : ℂ) • ψ) (h : star ψ ⬝ᵥ (curJ L e t l *ᵥ Ω) ≠ 0) : E0 + 2 * Dl U (3 * t) ≤ E :=
  no_absorption hL ht hU l hΩ (by assumption) hψ h
end refused_any_start
