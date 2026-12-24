/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Lattice electrons with the same repulsion on every site, and with site energies: no magnetic flux in the state of least energy below a positive applied field

This page needs only Mathlib and contains every definition of the theorem.  The proof is in `RepulsiveElectrons.lean`.

**Units.**  The repulsion on every site is `40`, the largest hopping inside a cluster `11`; `lam`, `E` are measured in the same unit.  `A` is the phase of a PAIR on a bond, an electron has the phase `A/2`; so `B = 2π` on a square is one
flux quantum `h/2e`.  `g` is the charge: the field energy is `(1/2g²) ∑ (B - H)²`.
-/

open scoped Matrix Real

noncomputable section

namespace RepulsiveElectrons
variable {n : ℕ} [NeZero n]

/-! ### Lattice and field -/
/-- The points of the periodic cubic lattice of side `2n`.  At every point stands a cluster of five sites `0, ..., 4`. -/
abbrev Point (n : ℕ) := Fin 3 → ZMod (2 * n)
/-- `(x, μ)` is the bond from `x` to `x + e_μ`, and also the unit square with the corner `x` that is orthogonal to the direction `μ`. -/
abbrev Bond (n : ℕ) := Point n × Fin 3
/-- The point `x + e_μ`. -/
def next (x : Point n) (μ : Fin 3) : Point n := x + Pi.single μ 1
/-- `B` is a magnetic field of `A`: on every square the sum of the phases, modulo `4π` (an electron sees `A/2`), and no flux out of any cube.  Net flux through the torus is allowed. -/
def IsField (A B : Bond n → ℝ) : Prop :=
  (∀ x ρ, ∃ k : ℤ, B (x, ρ) = A (x, ρ + 1) + A (next x (ρ + 1), ρ + 2) - A (next x (ρ + 2), ρ + 1) - A (x, ρ + 2) + 4 * π * k) ∧
    ∀ x, ∑ ρ, (B (next x ρ, ρ) - B (x, ρ)) = 0

/-! ### Electrons -/
/-- Some enumeration of the points; it only fixes the signs in `ann`. -/
instance : LinearOrder (Point n) := LinearOrder.lift' (Fintype.equivFin (Point n)) (Fintype.equivFin (Point n)).injective
/-- One electron: its point, its site `0, ..., 4` in the cluster, its spin (`true`: up). -/
def Mode (n : ℕ) : Type := Point n ×ₗ (Fin 5 ×ₗ Bool)
instance : Fintype (Mode n) := inferInstanceAs (Fintype (Point n ×ₗ (Fin 5 ×ₗ Bool)))
instance : LinearOrder (Mode n) := inferInstanceAs (LinearOrder (Point n ×ₗ (Fin 5 ×ₗ Bool)))
/-- The states of all electrons: complex functions of the set `ξ` of occupied modes. -/
abbrev State (n : ℕ) := Finset (Mode n) → ℂ
abbrev Op (n : ℕ) := Matrix (Finset (Mode n)) (Finset (Mode n)) ℂ
/-- Removes an electron: `(c x i s ψ)(ξ) = ± ψ(ξ ∪ {p})` if `p = (x, i, s) ∉ ξ`, and `0` otherwise; minus if the number of modes before `p` in `ξ` is odd (`car`: anticommutation relations). -/
def c (x : Point n) (i : Fin 5) (s : Bool) : Op n := Matrix.of fun ξ η =>
  let p : Mode n := toLex (x, toLex (i, s)); if p ∉ ξ ∧ η = insert p ξ then (-1) ^ (ξ.filter (· < p)).card else 0
/-- Off the diagonal: the hopping inside the cluster; on the diagonal: the site energies. -/
def t : Fin 5 → Fin 5 → ℤ := ![![0, 6, -6, 11, -11], ![6, -22, 0, -4, 1], ![-6, 0, 22, -1, 4], ![11, -4, -1, 8, 0], ![-11, 1, 4, 0, -8]]
/-- **The cluster**: hopping and site energies `t`; the SAME REPULSION `40` on every site: `+ 40 ∑ (n_up - 1/2)(n_down - 1/2)`, `n = c* c`.  No term is an attraction between electrons; the site energies `-22, 22` are larger than half the repulsion. -/
def cluster (x : Point n) : Op n := ∑ s, ∑ i, ∑ j, (t i j : ℂ) • ((c x i s)ᴴ * c x j s)
  + (40 : ℂ) • ∑ i, ((c x i true)ᴴ * c x i true - (1 / 2 : ℂ) • 1) * ((c x i false)ᴴ * c x i false - (1 / 2 : ℂ) • 1)
/-- The orbital through which electrons hop to the neighbouring clusters.  The amplitude between the sites `0` of neighbouring clusters is `900 lam`. -/
def a (x : Point n) (s : Bool) : Op n := (30 : ℂ) • c x 0 s - (5 : ℂ) • (c x 1 s + c x 2 s) - (6 : ℂ) • (c x 3 s + c x 4 s)
/-- The signs of the crystal: `(-1)^(x_1 + ... + x_(μ-1))`, times `(-1)^(n-1)` on the bonds with `x_μ = 2n - 1`.  Their product around every unit square is `-1`. -/
def sgn (b : Bond n) : ℝ := (∏ ν ∈ Finset.univ.filter (· < b.2), (-1) ^ (b.1 ν).val) * if b.1 b.2 = -1 then (-1) ^ (n - 1) else 1
/-- **The Hamiltonian**: `H_A = ∑_x cluster_x - lam ∑_b sgn_b ∑_s (e^(iA_b/2) a*_(x,s) a_(y,s) + e^(-iA_b/2) a*_(y,s) a_(x,s))`, the bond `b` from `x` to `y`. -/
def H (lam : ℝ) (A : Bond n → ℝ) : Op n := ∑ x, cluster x - (lam : ℂ) • ∑ b : Bond n, (sgn b : ℂ) • ∑ s,
  (Complex.exp (Complex.I * (A b / 2)) • ((a b.1 s)ᴴ * a (next b.1 b.2) s) + Complex.exp (-(Complex.I * (A b / 2))) • ((a (next b.1 b.2) s)ᴴ * a b.1 s))
/-- The lowest eigenvalue of `H_A`, all numbers of electrons together. -/
def E (n : ℕ) [NeZero n] (lam : ℝ) (A : Bond n → ℝ) : ℝ := sInf {e : ℝ | ∃ ψ : State n, ψ ≠ 0 ∧ H lam A *ᵥ ψ = (e : ℂ) • ψ}
/-- The lowest eigenvalue among the states with exactly `5 (2n)³` electrons: half filling, one electron per site. -/
def Ehalf (n : ℕ) [NeZero n] (lam : ℝ) (A : Bond n → ℝ) : ℝ :=
  sInf {e : ℝ | ∃ ψ : State n, ψ ≠ 0 ∧ (∀ ξ, ψ ξ ≠ 0 → ξ.card = 5 * (2 * n) ^ 3) ∧ H lam A *ᵥ ψ = (e : ℂ) • ψ}

/-! ### Electrons and field together -/
/-- The energy of electrons and field.  The applied field is `h` in direction 3 (the index `2`). -/
def G (W : (Bond n → ℝ) → ℝ) (g h : ℝ) (A B : Bond n → ℝ) : ℝ := W A + 1 / (2 * g ^ 2) * ∑ p : Bond n, (B p - if p.2 = 2 then h else 0) ^ 2
/-- `(A, B)` has the least energy among ALL gauge fields with ALL their magnetic fields. -/
def IsMinimiser (W : (Bond n → ℝ) → ℝ) (g h : ℝ) (A B : Bond n → ℝ) : Prop := IsField A B ∧ ∀ A' B', IsField A' B' → G W g h A B ≤ G W g h A' B'

/-- **No magnetic flux below `H₁`**, `1/H₁ = 1/π + 10⁵ π/(g² lam²)`, for the matter energy `W`: for every small hopping `lam > 0`, every charge `g > 0`, every applied field `|h| < H₁` and every
large lattice the state without field is a minimiser, and every minimiser has `B = 0` on EVERY square.  `lam₀` and `n₀` exist; they are not computed. -/
def NoFluxBelow (W : ∀ (n : ℕ) [NeZero n], ℝ → (Bond n → ℝ) → ℝ) : Prop := ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam g h : ℝ, 0 < lam → lam ≤ lam₀ → 0 < g → |h| < 1 / (1 / π + 10 ^ 5 * π / (g ^ 2 * lam ^ 2)) →
  ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n → IsMinimiser (W n lam) g h 0 0 ∧ ∀ A B, IsMinimiser (W n lam) g h A B → ∀ p, B p = 0
/-- The theorem for all numbers of electrons together, and at exactly half filling. -/
def Statement : Prop := NoFluxBelow E ∧ NoFluxBelow Ehalf
/-- For comparison: above `2π` every minimiser has flux; and WITHOUT hopping between the clusters (`lam = 0`) flux enters in every field `h ≠ 0`, if the lattice is large. -/
def Comparison : Prop := (∀ (n : ℕ) [NeZero n] (lam g h : ℝ), 0 ≤ lam → 0 < g → 2 * π < |h| → ∀ A B, IsMinimiser (E n lam) g h A B → ∃ p, B p ≠ 0) ∧
  ∀ h : ℝ, h ≠ 0 → ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n → ∀ g : ℝ, 0 < g → ¬ IsMinimiser (E n 0) g h 0 0

end RepulsiveElectrons
