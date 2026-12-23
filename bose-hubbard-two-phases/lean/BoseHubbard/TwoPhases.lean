/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.NeutralGap

/-!
# Two phases in one statement; the gap at fixed particle number on `(ℤ/L)³`

`neutral_gap`: with `L³` particles and `U ≥ 468` every eigenvalue other than the lowest one lies at least `U - 170` above it. The lowest eigenvalue is simple; so every
state orthogonal to the ground state has at least this energy (`ground_unique_phase` and `gap_perp` in the file `Plain`). `two_phases`: there is a positive
fraction that every ground state on every large lattice exceeds if `0 < U ≤ 5.5`, and for `U ≥ 468` the fraction is below any given `ε > 0` on every large lattice.
-/

namespace BoseHubbard
open Finset
open scoped ComplexConjugate InnerProductSpace

variable {L : ℕ} [NeZero L] {U : ℝ}

/-- The energy of a ground state. -/
theorem ground_E (hU0 : 0 ≤ U) {N : ℕ} {f : Fock (Tor 3 L)} (hf : IsGround L U N f) : (⟪f, Hbh L U f⟫_ℂ).re = (torus 3 L U hU0).E N := by
  obtain ⟨φ, hφ⟩ := (torus 3 L U hU0).exists_gs N
  obtain ⟨r, hr, rfl⟩ := ground_gs hf hφ
  have h1 : (torus 3 L U hU0).H (r • φ) = ((torus 3 L U hU0).E N : ℂ) • (r • φ) := by rw [map_smul, hφ.eig, smul_comm]
  have h2 := en_eig h1
  rw [hf.norm] at h2
  rw [Hbh, ← torus_H hU0]
  change en _ _ = _
  rw [h2]; ring

/-- **Gap at fixed particle number**, `d = 3`, one particle per site: every eigenvalue of `Hbh` on the states with `L³` particles, other than the
energy of the ground state, lies at least `U - 170` above it. -/
theorem neutral_gap (hL : 2 ≤ L) (hU : 468 ≤ U) {ψ φ : Fock (Tor 3 L)} (h0 : IsGround L U (L ^ 3) ψ) (hφ : φ ∈ particles (Tor 3 L) (L ^ 3))
    (hφ0 : φ ≠ 0) {e : ℝ} (he : Hbh L U φ = (e : ℂ) • φ) (hne : e ≠ (⟪ψ, Hbh L U ψ⟫_ℂ).re) : (⟪ψ, Hbh L U ψ⟫_ℂ).re + (U - 170) ≤ e := by
  have hU0 : 0 ≤ U := by linarith
  have hk : ((2 * (3 : ℕ) : NNReal) : ℝ) = 6 := by push_cast; norm_num
  rw [ground_E hU0 h0] at hne ⊢
  have a := Mott.gap_fixed (torus_unif (d := 3) hL hU0) (by rw [hk]; linarith) (by linarith) (f := φ) (e := e) (by rw [card_tor]; exact hφ) hφ0
    (by rw [torus_H hU0]; exact he) (by rw [card_tor]; exact hne)
  rw [card_tor, hk] at a
  linarith

/-- **No condensate for large repulsion**: the largest possible fraction of particles with momentum zero tends to zero, uniformly in `U ≥ 468`. -/
theorem no_condensate : ∀ ε > (0 : ℝ), ∃ L₁ : ℕ, ∀ (L : ℕ) [NeZero L], L₁ ≤ L → ∀ U : ℝ, 468 ≤ U →
    (∃ ψ, IsGround L U (L ^ 3) ψ) ∧ ∀ ψ : Fock (Tor 3 L), IsGround L U (L ^ 3) ψ → gamma0 ψ / (L : ℝ) ^ 3 < ε := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
  refine ⟨max 2 n, fun L _ hL U hU => ⟨ground_exists (by linarith) _, fun ψ hψ => ?_⟩⟩
  have h1 := insulator ((le_max_left _ _).trans hL) hU hψ
  have h2 : (n : ℝ) ≤ L := by exact_mod_cast (le_max_right _ _).trans hL
  have h3 : (2 : ℝ) ≤ L := by exact_mod_cast (le_max_left _ _).trans hL
  have h4 : (L : ℝ) ≤ (L : ℝ) ^ 3 := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ L) (by nlinarith : (0 : ℝ) ≤ (L : ℝ) ^ 2 - 1)]
  rw [div_lt_iff₀ (by linarith)]
  rw [div_lt_iff₀ hε] at hn
  nlinarith [mul_le_mul_of_nonneg_right (h2.trans h4) hε.le]

/-- **Two phases of one Hamiltonian at one density** (one particle per site, `d = 3`): there is a positive fraction `s` that every ground state on every large
lattice exceeds if `0 < U ≤ 5.5`; and for `U ≥ 468` the fraction is below any given `ε > 0` on every large lattice. -/
theorem two_phases :
    (∃ s > (0 : ℝ), ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ U : ℝ, 0 < U → U ≤ 11 / 2 →
      (∃ ψ, IsGround L U (L ^ 3) ψ) ∧ ∀ ψ : Fock (Tor 3 L), IsGround L U (L ^ 3) ψ → s < gamma0 ψ / (L : ℝ) ^ 3)
    ∧ ∀ ε > (0 : ℝ), ∃ L₁ : ℕ, ∀ (L : ℕ) [NeZero L], L₁ ≤ L → ∀ U : ℝ, 468 ≤ U →
      (∃ ψ, IsGround L U (L ^ 3) ψ) ∧ ∀ ψ : Fock (Tor 3 L), IsGround L U (L ^ 3) ψ → gamma0 ψ / (L : ℝ) ^ 3 < ε :=
  ⟨condensate', no_condensate⟩
end BoseHubbard
