/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Net magnetic flux on a lattice torus costs energy: definitions

Sites are the points of `(ZMod L)²`.  A gauge field gives a real phase to every bond, the
magnetic field a real number to every plaquette.  A plaquette is named by its lower left corner.
The bonds are listed as pairs (site, direction), so for `L ≥ 3` every nearest neighbour bond occurs once.
-/

open scoped Real

namespace QFlux

/-- Sites of the `L × L` torus. -/
abbrev Site (L : ℕ) := ZMod L × ZMod L

variable {L : ℕ}

/-- The right neighbour of a site. -/
def right (x : Site L) : Site L := x + (1, 0)

/-- The upper neighbour of a site. -/
def up (x : Site L) : Site L := x + (0, 1)

/-- A lattice gauge field: `A.h x` is the phase of the bond from `x` to `right x`,
`A.v x` the phase of the bond from `x` to `up x`. -/
structure Gauge (L : ℕ) where
  h : Site L → ℝ
  v : Site L → ℝ

/-- The lattice curl: the sum of the phases around the plaquette with corners
`x`, `right x`, `up (right x)`, `up x`, counterclockwise. -/
def curl (A : Gauge L) (x : Site L) : ℝ := A.h x + A.v (right x) - A.h (up x) - A.v x

/-- `B` is a magnetic field of `A`: on every plaquette `B = curl A` modulo `2π`. -/
def IsField (A : Gauge L) (B : Site L → ℝ) : Prop :=
  ∀ x, ∃ n : ℤ, B x = curl A x + 2 * π * n

/-- The covariant gradient energy
`∑_x ( ‖ψ x - e^{i A.h x} ψ (right x)‖² + ‖ψ x - e^{i A.v x} ψ (up x)‖² )`.
For complex numbers `ψ x` this is the quadratic form `⟨ψ, Δ_A ψ⟩` of the covariant Laplacian. -/
noncomputable def energy [NeZero L] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : Gauge L) (ψ : Site L → E) : ℝ :=
  ∑ x, (‖ψ x - Complex.exp (A.h x * Complex.I) • ψ (right x)‖ ^ 2
      + ‖ψ x - Complex.exp (A.v x * Complex.I) • ψ (up x)‖ ^ 2)

/-- `W` is a multiplication operator with `0 ≤ W ≤ Δ_A` (inequality of quadratic forms). -/
def IsLocalWeight [NeZero L] (A : Gauge L) (W : Site L → ℝ) : Prop :=
  (∀ x, 0 ≤ W x) ∧ ∀ v : Site L → ℂ, ∑ x, W x * ‖v x‖ ^ 2 ≤ energy A v

end QFlux
