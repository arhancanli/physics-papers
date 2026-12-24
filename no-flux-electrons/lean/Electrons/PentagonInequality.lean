/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.AllSources
import Electrons.Pentagon

/-!
# (op) for the five-orbital block of model A with singlet words: an instance of `op_all`
-/

open Matrix Finset GD MeasureTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF.ModelA

/-- Singlet weight: up and down electrons at the times `t`, `t'` with `± f(|t - t'|)`. -/
def rS (f : ℝ → ℝ) (i j : Bool) (u : ℝ) : ℝ := (if i = j then 0 else if i = true then 1 else -1) * f |u|

theorem modelA_op_all (d : ℕ) (t U : ℝ) {ℓ ρ₀ κ₀ : ℝ} (hℓ : 0 < ℓ) (hρ₀ : 0 ≤ ρ₀) (hκ₀ : 0 < κ₀) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ f : ℝ → ℝ, Continuous f → (∀ u, |f u| ≤ ρ₀) → κ₀ ≤ kap ℓ (rS f) →
      ∀ (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] (𝒜 : Bnd L → ℝ) (h : Bnd L → ℂ),
      ∀ E : ℝ, (E : ℂ) • (1 : Mat (Blk L ×ₗ Orb)) ≤ HA (κA t U) ωA (fun _ => lam) 0 →
      ∑ β, bt (h β) (Dw (HA (κA t U) ωA (fun _ => lam) 𝒜) ℓ lam (rS f) (orb ωA β.1)
          - Complex.exp (Complex.I * 𝒜 β) • Dw (HA (κA t U) ωA (fun _ => lam) 𝒜) ℓ lam (rS f) (orb ωA (shift β.1 β.2)))
        ≤ ((-(ℓ * E) + (kap ℓ (rS f) / 2 + C * lam ^ 2) * ∑ β, Complex.normSq (h β) : ℝ) : ℂ) • (1 : Mat (Blk L ×ₗ Orb)) + (ℓ : ℂ) • HA (κA t U) ωA (fun _ => lam) 𝒜 := by
  obtain ⟨lam₀, h0, C, hC, h1⟩ := op_all (J := Bool) d (κA_herm t U) RA_orth (κA_ph t U) ωA_fix hℓ hρ₀ hκ₀
  refine ⟨lam₀, h0, C, hC, fun lam l0 l1 f hf hb hk L _ 𝒜 h E hE => h1 lam l0 l1 (rS f) (fun i j => continuous_const.mul (hf.comp continuous_abs)) (fun i j u => ?_)
    (fun i j u => by unfold rS; rw [abs_neg]) (fun i j u _ => ?_) hk L 𝒜 h E hE⟩
  · unfold rS; cases i <;> cases j <;> simp
  · unfold rS
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hb _)
    split_ifs <;> simp
end EF.ModelA
