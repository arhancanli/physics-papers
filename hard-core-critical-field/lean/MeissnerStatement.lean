/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# No magnetic flux below an explicit applied field in the ground state of hard-core bosons on a cubic torus: the statement

This file needs only Mathlib and contains every definition.  The proofs are in `Meissner.lean`.

Matter: hard-core bosons (= spin 1/2, XY model) on the torus `(ℤ/L)³`, hopping amplitude 1, chemical potential 0, ground state.
The particle number is not fixed: `E(A)` is the lowest energy over all particle numbers together.
Field: a classical static gauge field `A` (a real phase on every bond) and its magnetic field `B` (a real number on every plaquette).
Energy: `G(A, B) = E(A) + (1/2g²) ∑_p (B_p - H_p)²`; the applied field `H` is `h` in direction 3 and `0` in directions 1, 2.
-/

open scoped Real Matrix

namespace Meissner

/-! ### The lattice -/
/-- The sites of the torus of side `L`. -/
abbrev Site (L : ℕ) := Fin 3 → ZMod L
/-- The bond `(x, μ)` goes from the site `x` to the site `x + e_μ`. -/
abbrev Bond (L : ℕ) := Site L × Fin 3
/-- The end `x + e_μ` of the bond `(x, μ)`. -/
def tip {L : ℕ} (b : Bond L) : Site L := b.1 + Pi.single b.2 1
/-- The plaquette `(x, ρ)` has the corner `x` and is orthogonal to the direction `ρ`; its sides point in the directions
`ρ + 1` and `ρ + 2` (mod 3).  The directions 1, 2, 3 are `ρ = 0, 1, 2`. -/
abbrev Plaq (L : ℕ) := Site L × Fin 3

variable {L : ℕ} [NeZero L]

/-! ### The matter -/
/-- The matrix that removes a boson at the site `x`, in the basis of the occupation numbers `n : Site L → {false, true}`. -/
def S (x : Site L) : Matrix (Site L → Bool) (Site L → Bool) ℂ :=
  Matrix.of fun m n => if n x = true ∧ m = Function.update n x false then 1 else 0
/-- The Hamiltonian `H_A = - ∑_b ( e^{iA_b} S⁺_x S⁻_y + e^{-iA_b} S⁺_y S⁻_x )`, `b` from `x` to `y`. -/
noncomputable def H (A : Bond L → ℝ) : Matrix (Site L → Bool) (Site L → Bool) ℂ :=
  -∑ b : Bond L, (Complex.exp (Complex.I * A b) • ((S b.1)ᴴ * S (tip b))
    + Complex.exp (-(Complex.I * A b)) • ((S (tip b))ᴴ * S b.1))
/-- The lowest eigenvalue of `H_A` (`E_isLeast` in `Meissner.lean`: it is attained). -/
noncomputable def E (A : Bond L → ℝ) : ℝ := sInf {e : ℝ | ∃ v : (Site L → Bool) → ℂ, v ≠ 0 ∧ H A *ᵥ v = (e : ℂ) • v}

/-! ### The field -/
/-- The sum of the phases around a plaquette. -/
def curl (A : Bond L → ℝ) (p : Plaq L) : ℝ :=
  A (p.1, p.2 + 1) + A (tip (p.1, p.2 + 1), p.2 + 2) - A (tip (p.1, p.2 + 2), p.2 + 1) - A (p.1, p.2 + 2)
/-- `B` is a magnetic field of `A`: `B = curl A` modulo `2π` on every plaquette, and no monopoles: the flux out of every
unit cube vanishes.  Net flux through the torus is allowed. -/
def IsField (A : Bond L → ℝ) (B : Plaq L → ℝ) : Prop :=
  (∀ p, ∃ n : ℤ, B p = curl A p + 2 * π * n) ∧ ∀ x, ∑ ρ : Fin 3, (B (tip (x, ρ), ρ) - B (x, ρ)) = 0
/-- The flux of `B` through the plane of height `z` orthogonal to direction 3. -/
def flux (B : Plaq L → ℝ) (z : ZMod L) : ℝ := ∑ i : ZMod L, ∑ j : ZMod L, B (![i, j, z], 2)

/-! ### The energy -/
/-- The energy of matter and field in the applied field `h`; `g` is the charge. -/
noncomputable def G (g h : ℝ) (A : Bond L → ℝ) (B : Plaq L → ℝ) : ℝ :=
  E A + 1 / (2 * g ^ 2) * ∑ p : Plaq L, (B p - if p.2 = 2 then h else 0) ^ 2
/-- `(A, B)` has the least energy among all gauge fields with their magnetic fields. -/
def IsMinimiser (g h : ℝ) (A : Bond L → ℝ) (B : Plaq L → ℝ) : Prop :=
  IsField A B ∧ ∀ (A' : Bond L → ℝ) (B' : Plaq L → ℝ), IsField A' B' → G g h A B ≤ G g h A' B'
/-- The explicit field `H₀`: `1/H₀ = 1/π + 3000 π/g²`. -/
noncomputable def H₀ (g : ℝ) : ℝ := 1 / (1 / π + 3000 * π / g ^ 2)

/-! ### The theorems (proved in `Meissner.lean`) -/
/-- **No flux below `H₀`.**  For even `L ≥ 10¹⁰`, `L > 2g²/(π(H₀ - |h|))`, and `|h| < H₀`, the state without field
is a minimiser, and every minimiser has `B = 0` on every plaquette (and the matter energy `E(0)`). -/
def NoFluxBelow : Prop := ∀ (L : ℕ) [NeZero L] (g h : ℝ), Even L → 10 ^ 10 ≤ L → 0 < g → |h| < H₀ g →
  2 * g ^ 2 / (π * (H₀ g - |h|)) < L →
  IsMinimiser g h (0 : Bond L → ℝ) (0 : Plaq L → ℝ) ∧
  ∀ (A : Bond L → ℝ) (B : Plaq L → ℝ), IsMinimiser g h A B → (∀ p, B p = 0) ∧ E A = E (0 : Bond L → ℝ)

/-- **The price of flux.**  The flux through all planes orthogonal to direction 3 is the same number `2πk`, `k` an integer, and
the energy above the state without field is at least `(2π/g²)(H₀ - |h|)|k| L - 4`.  (For `k = 0` or `|h| ≥ H₀` this is true but
says nothing.) -/
def FluxCosts : Prop := ∀ (L : ℕ) [NeZero L] (g h : ℝ), Even L → 10 ^ 10 ≤ L → 0 < g →
  ∀ (A : Bond L → ℝ) (B : Plaq L → ℝ), IsField A B → ∃ k : ℤ, (∀ z, flux B z = 2 * π * k) ∧
    2 * π / g ^ 2 * (H₀ g - |h|) * |(k : ℝ)| * L - 4 ≤ G g h A B - G g h (0 : Bond L → ℝ) (0 : Plaq L → ℝ)

/-- **A field above `π`.**  For `|h| > π`, every even `L` and every `g > 0`, every minimiser has `B ≠ 0` on some plaquette. -/
def FluxAbove : Prop := ∀ (L : ℕ) [NeZero L] (g h : ℝ), Even L → 0 < g → π < |h| →
  ∀ (A : Bond L → ℝ) (B : Plaq L → ℝ), IsMinimiser g h A B → ∃ p, B p ≠ 0

end Meissner
