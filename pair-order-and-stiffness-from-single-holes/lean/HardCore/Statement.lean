/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Condensation of hard-core bosons at every density: definitions and statement

Only Mathlib is used. `V` is a finite set of sites; every site is empty or occupied by one boson. A state is a function `f : Finset V → ℂ`: `f s` is
the amplitude of the configuration in which exactly the sites in `s` are occupied. Different configurations are orthogonal unit vectors.

* `ip f g = ∑ s, conj (f s) * g s`: the inner product.
* `ann x`, `cre x`: the operators `a_x` and `a*_x` of a hard-core boson; `cre x` gives `0` on a configuration with `x` occupied.
* `Site L`: the torus `(ℤ/L)³`; `Nbr x y`: `x` and `y` are nearest neighbours.
* `Ham`: the Hamiltonian `- ∑ (a*_x a_y + a*_y a_x)`, summed over all pairs `{x, y}` of nearest neighbours, that is `- ∑ a*_x a_y` over ordered pairs.
* `Has N f`: `f` is a state of `N` bosons.  `IsGround N ψ`: `ψ` is a normalised state of `N` bosons with the least energy.
* `cond ψ = V⁻² ∑ x, ∑ y, ⟨ψ, a*_x a_y ψ⟩` with `V = L³`: the density of the condensate.

With `S⁺_x = a*_x`, `S⁻_x = a_x` this is the quantum XY model with spin 1/2, `H = - ∑_{{x,y}} (S⁺_x S⁻_y + S⁻_x S⁺_y)`, at fixed magnetisation
`N/V - 1/2` per site.
-/

open Finset
open scoped ComplexConjugate

namespace HardCore

section General
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The inner product `⟨f, g⟩`. -/
noncomputable def ip (f g : Finset V → ℂ) : ℂ := ∑ s, conj (f s) * g s

/-- `a_x`: the amplitude of `s` in `a_x f` is the amplitude of `s ∪ {x}` in `f`, and `0` if `x ∈ s`. -/
def ann (x : V) (f : Finset V → ℂ) : Finset V → ℂ := fun s => if x ∈ s then 0 else f (insert x s)

/-- `a*_x`: the amplitude of `s` in `a*_x f` is the amplitude of `s \ {x}` in `f`, and `0` if `x ∉ s`. -/
def cre (x : V) (f : Finset V → ℂ) : Finset V → ℂ := fun s => if x ∈ s then f (s.erase x) else 0

/-- `f` is a state of `N` bosons. -/
def Has (N : ℕ) (f : Finset V → ℂ) : Prop := ∀ s, f s ≠ 0 → #s = N
end General

/-- The sites of the cube with side `L` and periodic boundary conditions. -/
abbrev Site (L : ℕ) := Fin 3 → ZMod L

variable {L : ℕ}

/-- `x` and `y` are nearest neighbours: they differ by one step along one of the three axes. -/
def Nbr (x y : Site L) : Prop := ∃ j : Fin 3, y = x + Pi.single j 1 ∨ x = y + Pi.single j 1

variable [NeZero L]

open Classical in
/-- The Hamiltonian `H f = - ∑ a*_x a_y f`, summed over all ordered pairs of nearest neighbours. -/
noncomputable def Ham (f : Finset (Site L) → ℂ) : Finset (Site L) → ℂ :=
  fun s => -∑ x : Site L, ∑ y : Site L, if Nbr x y then cre x (ann y f) s else 0

/-- `ψ` is a normalised state of `N` bosons, and no such state has a smaller energy. -/
structure IsGround (N : ℕ) (ψ : Finset (Site L) → ℂ) : Prop where
  has : Has N ψ
  norm : ip ψ ψ = 1
  least : ∀ f : Finset (Site L) → ℂ, Has N f → ip f f = 1 → (ip ψ (Ham ψ)).re ≤ (ip f (Ham f)).re

/-- The density of the condensate, `V⁻² ∑ x, ∑ y, ⟨a*_x a_y⟩`. -/
noncomputable def cond (ψ : Finset (Site L) → ℂ) : ℝ := (∑ x, ∑ y, ip ψ (cre x (ann y ψ))).re / ((L : ℝ) ^ 3) ^ 2

/-- **Condensation at every density.** For every `δ > 0` and every sufficiently large `L`: if the density `ρ = N / L³` satisfies
`ρ (1 - ρ) ≥ δ`, then every ground state of `N` hard-core bosons has a condensate of density at least `c ρ (1 - ρ)`. The constant `c` does not depend
on `δ`, `L` or `N`. -/
def EveryDensity (c : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ N : ℕ,
    δ ≤ (N / (L : ℝ) ^ 3) * (1 - N / (L : ℝ) ^ 3) →
    ∀ ψ : Finset (Site L) → ℂ, IsGround N ψ → c * ((N / (L : ℝ) ^ 3) * (1 - N / (L : ℝ) ^ 3)) ≤ cond ψ

end HardCore
