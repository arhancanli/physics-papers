/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# No magnetic flux below an explicit applied field, for ANY matter energy with a local inequality: the statement

This file needs only Mathlib and contains every definition; the proofs are in `Field/Expel.lean`.

Lattice: the torus `(ℤ/L)³`.  Field: a classical static gauge field `A` (a real phase on every bond) and its magnetic field `B` (a real number on every
plaquette).  Matter: ANY real function `E(A)` of the gauge field (for example the lowest energy of electrons in the field `A`).  Two hypotheses on `E`:
`E(A) ≥ E(0)`, and the local inequality `E(A) - E(0) ≥ a M(A) - C`, where `M(A) = max { ∑_x W_x : 0 ≤ W ≤ Δ_A }` and `Δ_A` is the covariant Laplacian.
Total energy: `G(A, B) = E(A) + (1/2g²) ∑_p (B_p - H_p)²`; the applied field `H` is `h` in direction 3 and `0` in directions 1, 2.
-/

open scoped Real

namespace NoFlux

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

/-- The sum of the phases around a plaquette. -/
def curl (A : Bond L → ℝ) (p : Plaq L) : ℝ :=
  A (p.1, p.2 + 1) + A (tip (p.1, p.2 + 1), p.2 + 2) - A (tip (p.1, p.2 + 2), p.2 + 1) - A (p.1, p.2 + 2)
/-- `B` is a magnetic field of `A`: `B = curl A` modulo `2πq` on every plaquette, and the flux out of every unit cube vanishes.  Net flux through
the torus is allowed.  `q = 1`: particles that see the phase `A` (pairs, bosons).  `q = 2`: particles that see the phase `A/2` (electrons, when `A` is the
phase of a pair). -/
def IsField (q : ℕ) (A : Bond L → ℝ) (B : Plaq L → ℝ) : Prop :=
  (∀ p, ∃ n : ℤ, B p = curl A p + 2 * π * q * n) ∧ ∀ x, ∑ ρ : Fin 3, (B (tip (x, ρ), ρ) - B (x, ρ)) = 0
/-- The flux of `B` through the plane of height `z` orthogonal to direction 3. -/
def flux (B : Plaq L → ℝ) (z : ZMod L) : ℝ := ∑ i : ZMod L, ∑ j : ZMod L, B (![i, j, z], 2)

/-- `0 ≤ W ≤ Δ_A` for the multiplication operator `W`; `⟨f, Δ_A f⟩ = ∑_b |f_x - e^{iA_b} f_y|²`, `b` from `x` to `y`. -/
def Admissible (A : Bond L → ℝ) (W : Site L → ℝ) : Prop :=
  (∀ x, 0 ≤ W x) ∧ ∀ f : Site L → ℂ, ∑ x, W x * ‖f x‖ ^ 2 ≤ ∑ b : Bond L, ‖f b.1 - Complex.exp (Complex.I * A b) * f (tip b)‖ ^ 2
/-- `M(A)`: the largest `∑_x W_x` with `0 ≤ W ≤ Δ_A`.  It measures the field locally; `M(0) = 0`. -/
noncomputable def M (A : Bond L → ℝ) : ℝ := sSup {m : ℝ | ∃ W, Admissible A W ∧ m = ∑ x, W x}

/-- The energy of matter and field in the applied field `h`; `g` is the charge; `E` is the energy of the matter as a function of the gauge field. -/
noncomputable def G (E : (Bond L → ℝ) → ℝ) (g h : ℝ) (A : Bond L → ℝ) (B : Plaq L → ℝ) : ℝ :=
  E A + 1 / (2 * g ^ 2) * ∑ p : Plaq L, (B p - if p.2 = 2 then h else 0) ^ 2
/-- `(A, B)` has the least energy among all gauge fields with their magnetic fields. -/
def IsMinimiser (q : ℕ) (E : (Bond L → ℝ) → ℝ) (g h : ℝ) (A : Bond L → ℝ) (B : Plaq L → ℝ) : Prop :=
  IsField q A B ∧ ∀ (A' : Bond L → ℝ) (B' : Plaq L → ℝ), IsField q A' B' → G E g h A B ≤ G E g h A' B'
/-- The two hypotheses on the matter: no gauge field lowers its energy, and the local inequality with the constants `a` and `C`. -/
def LocalMatter (E : (Bond L → ℝ) → ℝ) (a C : ℝ) : Prop := (∀ A, E 0 ≤ E A) ∧ ∀ A, a * M A - C ≤ E A - E 0
/-- The explicit field `H₁`: `1/H₁ = 1/π + π/(g² a)`. -/
noncomputable def H₁ (g a : ℝ) : ℝ := 1 / (1 / π + π / (g ^ 2 * a))

/-! ### The theorems (proved in `Field/Expel.lean`) -/
/-- **No flux below `H₁`.**  If `|h| < H₁` and `L > C g²/(2π(H₁ - |h|))`, the state without field is a minimiser, and every minimiser has `B = 0` on every
plaquette and the matter energy `E(0)`. -/
def NoFluxBelow : Prop := ∀ (q L : ℕ) [NeZero L] (E : (Bond L → ℝ) → ℝ) (a C g h : ℝ), 0 < a → 0 < g → LocalMatter E a C → |h| < H₁ g a →
  C * g ^ 2 / (2 * π * (H₁ g a - |h|)) < L →
  IsMinimiser q E g h 0 0 ∧ ∀ (A : Bond L → ℝ) (B : Plaq L → ℝ), IsMinimiser q E g h A B → (∀ p, B p = 0) ∧ E A = E 0
/-- The same for a family of energies on all even tori: one size `L₀` from which on no minimiser has a field. -/
def NoFluxLarge : Prop := ∀ (q : ℕ) (E : ∀ L : ℕ, (Bond L → ℝ) → ℝ) (a C g h : ℝ) (L₁ : ℕ), 0 < a → 0 < g →
  (∀ (L : ℕ) [NeZero L], Even L → L₁ ≤ L → LocalMatter (E L) a C) → |h| < H₁ g a →
  ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L → IsMinimiser q (E L) g h 0 0 ∧
    ∀ (A : Bond L → ℝ) (B : Plaq L → ℝ), IsMinimiser q (E L) g h A B → ∀ p, B p = 0
/-- **The price of flux.**  The flux through all planes orthogonal to direction 3 is the same number `2πqm`, `m` an integer, and the energy above the state
without field is at least `(2π/g²)(H₁ - |h|) |qm| L - C`. -/
def FluxCosts : Prop := ∀ (q L : ℕ) [NeZero L] (E : (Bond L → ℝ) → ℝ) (a C g h : ℝ), 0 < a → 0 < g → LocalMatter E a C →
  ∀ (A : Bond L → ℝ) (B : Plaq L → ℝ), IsField q A B → ∃ m : ℤ, (∀ z, flux B z = 2 * π * (q * m)) ∧
    2 * π / g ^ 2 * (H₁ g a - |h|) * |(q * m : ℝ)| * L - C ≤ G E g h A B - G E g h 0 0
/-- **A field above `πq`.**  For `|h| > πq`, `q ≥ 1`, every minimiser has `B ≠ 0` on some plaquette (only `E(A) ≥ E(0)` is used). -/
def FluxAbove : Prop := ∀ (q L : ℕ) [NeZero L] (E : (Bond L → ℝ) → ℝ) (g h : ℝ), 1 ≤ q → 0 < g → (∀ A, E 0 ≤ E A) → π * q < |h| →
  ∀ (A : Bond L → ℝ) (B : Plaq L → ℝ), IsMinimiser q E g h A B → ∃ p, B p ≠ 0

end NoFlux
