/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Flux.Bridge
import XYLocal.Three

/-!
# No magnetic flux below an explicit field: charged hard-core bosons on the cubic torus, ground state, no hypothesis left

`XYT.local_bound_three` (`XYLocal/Three.lean`) proves the interface with `a = 1/3000`, `C = 4` for even `L ≥ 10¹⁰`.
-/

open scoped Real ComplexOrder

namespace QFlux
open XYT (Bond tip)

/-- The interface holds: `E(A) - E(0) ≥ (1/3000) ∑ W - 4` for all gauge fields and all `0 ≤ W ≤ Δ_A`. -/
theorem localBound_holds {L : ℕ} [NeZero L] (hL : Even L) (h10 : 10000000000 ≤ L) : LocalBound L (1 / 3000) 4 :=
  fun A _ hW => XYT.local_bound_three hL h10 (groundEnergy_spec 0) A (groundEnergy_spec A) hW.1 (posSemidef_of_weight hW)

/-- The explicit field below which no flux enters: `1/H₁ = 1/π + 3000 π/g²`. -/
noncomputable def H₁ (g : ℝ) : ℝ := 1 / (1 / π + 3000 * π / g ^ 2)

lemma H₁_eq (g : ℝ) : H₀ g (1 / 3000) = H₁ g := by
  unfold H₀ H₁
  rw [show π / (g ^ 2 * (1 / 3000)) = 3000 * π / g ^ 2 by rw [mul_one_div, div_div_eq_mul_div, mul_comm]]

lemma L₀_eq (g h : ℝ) : L₀ g (1 / 3000) 4 h = 2 * g ^ 2 / (π * (H₁ g - |h|)) := by
  unfold L₀
  rw [H₁_eq, show (4 : ℝ) * g ^ 2 = 2 * (2 * g ^ 2) by ring, show 2 * π * (H₁ g - |h|) = 2 * (π * (H₁ g - |h|)) by ring,
    mul_div_mul_left _ _ two_ne_zero]

variable {L : ℕ} [NeZero L]

/-- **The cost of flux.**  Flux `2πk` through the planes orthogonal to direction 3 costs at least `(2π/g²)(H₁ - |h|)|k| L - 4`. -/
theorem flux_costs (hL : Even L) (h10 : 10000000000 ≤ L) {g : ℝ} (hg : 0 < g) (h : ℝ) {A : Bond 3 L → ℝ} {B : Plaq L → ℝ}
    (hB : IsField3 A B) {k : ℤ} (hk : ∀ z, flux B z = 2 * π * k) :
    2 * π / g ^ 2 * (H₁ g - |h|) * |(k : ℝ)| * L - 4
      ≤ total g h A B - total g h (0 : Bond 3 L → ℝ) (0 : Plaq L → ℝ) := by
  have := flux_cost hg (by norm_num : (0 : ℝ) < 1 / 3000) (localBound_holds hL h10) h hB hk
  rwa [H₁_eq] at this

/-- **No flux below `H₁`.**  Hard-core bosons with a classical static gauge field on the torus `(ℤ/L)³`, `L` even,
`L ≥ 10¹⁰`, `L > 2 g²/(π (H₁ - |h|))`, applied field `|h| < H₁`, `1/H₁ = 1/π + 3000 π/g²`, ground state.
The state without field is a minimiser, and every minimiser has `B = 0` on every plaquette and the matter energy `E(0)`. -/
theorem no_flux (hL : Even L) (h10 : 10000000000 ≤ L) {g h : ℝ} (hg : 0 < g) (hh : |h| < H₁ g)
    (hLL : 2 * g ^ 2 / (π * (H₁ g - |h|)) < L) :
    IsMinimiser g h (0 : Bond 3 L → ℝ) (0 : Plaq L → ℝ) ∧
    ∀ (A : Bond 3 L → ℝ) (B : Plaq L → ℝ), IsMinimiser g h A B →
      (∀ p, B p = 0) ∧ groundEnergy A = groundEnergy (0 : Bond 3 L → ℝ) :=
  expulsion hL hg (by norm_num) (localBound_holds hL h10) (by rwa [H₁_eq]) (by rwa [L₀_eq])

/-- The same without the names `groundEnergy`, `total`, `IsMinimiser`, `H₁`: `E A` is any function giving the lowest eigenvalue of
`H A`.  Every field `(A, B)` has at least the energy of the state without field, and equality only if `B = 0` on every plaquette. -/
theorem no_flux_plain (hL : Even L) (h10 : 10000000000 ≤ L) (E : (Bond 3 L → ℝ) → ℝ) (hE : ∀ A, XYT.IsLowest (XYT.H A) (E A))
    {g h : ℝ} (hg : 0 < g) (hh : |h| < 1 / (1 / π + 3000 * π / g ^ 2))
    (hLL : 2 * g ^ 2 / (π * (1 / (1 / π + 3000 * π / g ^ 2) - |h|)) < L)
    (A : Bond 3 L → ℝ) (B : Plaq L → ℝ) (hAB : ∀ p, ∃ n : ℤ, B p = curl3 A p + 2 * π * n)
    (hdiv : ∀ x, ∑ ρ : Fin 3, (B (tip (x, ρ), ρ) - B (x, ρ)) = 0) :
    let G := fun (A : Bond 3 L → ℝ) (B : Plaq L → ℝ) =>
      E A + 1 / (2 * g ^ 2) * ∑ p : Plaq L, (B p - if p.2 = 2 then h else 0) ^ 2
    G 0 0 ≤ G A B ∧ (G A B = G 0 0 → (∀ p, B p = 0) ∧ E A = E 0) := by
  have hEg : E = groundEnergy := funext fun A => groundEnergy_unique (hE A)
  subst hEg
  obtain ⟨h1, h2⟩ := no_flux hL h10 hg hh hLL
  have hF : IsField3 A B := ⟨hAB, hdiv⟩
  refine ⟨h1.2 A B hF, fun heq => h2 A B ⟨hF, fun A' B' hF' => ?_⟩⟩
  exact (le_of_eq heq).trans (h1.2 A' B' hF')

/-- For every coupling `g > 0` and every applied field `|h| < H₁` there is a size from which on, for all even `L`,
every minimiser has `B = 0` on every plaquette. -/
theorem no_flux_large {g h : ℝ} (hg : 0 < g) (hh : |h| < H₁ g) : ∃ L₁ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₁ ≤ L →
    ∀ (A : Bond 3 L → ℝ) (B : Plaq L → ℝ), IsMinimiser g h A B → ∀ p, B p = 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * g ^ 2 / (π * (H₁ g - |h|)))
  refine ⟨max 10000000000 n, fun L _ hL hLn A B hm => ?_⟩
  have h1 : (n : ℝ) ≤ L := by exact_mod_cast (le_max_right _ _).trans hLn
  exact ((no_flux hL ((le_max_left _ _).trans hLn) hg hh (hn.trans_le h1)).2 A B hm).1

/-- `0 < H₁ < π`: the theorem has content for every `g > 0`, and `flux_enters` (`|h| > π`) does not contradict it. -/
theorem H₁_range {g : ℝ} (hg : 0 < g) : 0 < H₁ g ∧ H₁ g < π := by
  rw [← H₁_eq]; exact ⟨H₀_pos hg (by norm_num), H₀_lt_pi hg (by norm_num)⟩

end QFlux

#print axioms QFlux.localBound_holds
#print axioms QFlux.flux_costs
#print axioms QFlux.no_flux
#print axioms QFlux.no_flux_plain
#print axioms QFlux.no_flux_large
#print axioms QFlux.H₁_range
#print axioms QFlux.flux_enters
