import Mathlib

/-!
# The Bose-Hubbard model on a finite set of sites: definitions

Only Mathlib is used. The sites are the elements of a finite type `V`. A configuration of `N` bosons is a function
`n : V → ℕ` with `∑ x, n x = N`; the vectors `|n⟩` are the usual orthonormal basis of the `N`-particle space.

* `t x y`: hopping amplitude from `y` to `x` (only the values with `x ≠ y` matter),
* `μ x`: energy of a particle on the site `x`,
* `U x`: repulsion energy of a pair of particles on the site `x`.

    H = - ∑_{x ≠ y} t x y a*_x a_y + ∑_x (μ x n_x + U x n_x (n_x - 1) / 2).
-/

open Finset

namespace BoseHubbard

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The configurations of `N` bosons on the sites `V`: occupation numbers with sum `N`. -/
abbrev Conf (V : Type*) [Fintype V] (N : ℕ) : Type _ := {n : V → ℕ // ∑ x, n x = N}

/-- There are finitely many configurations. -/
noncomputable instance (N : ℕ) : Fintype (Conf V N) :=
  Fintype.subtype (piAntidiag univ N) (by simp)

/-- The matrix of the Hamiltonian in the basis of the configurations of `N` bosons.

Diagonal entry: `∑ x, (μ x * n x + U x * n x * (n x - 1) / 2)`.
Off-diagonal entry: if `n` arises from `m` when one particle goes from `y` to `x ≠ y`, then `-t x y * √(m y * (m x + 1))`. -/
noncomputable def ham (t : V → V → ℝ) (μ U : V → ℝ) (N : ℕ) : Matrix (Conf V N) (Conf V N) ℝ :=
  fun n m =>
    (if n = m then ∑ x, (μ x * n.1 x + U x * n.1 x * (n.1 x - 1) / 2) else 0)
      - ∑ x, ∑ y, if x ≠ y ∧ n.1 + Pi.single y 1 = m.1 + Pi.single x 1
          then t x y * √(m.1 y * (m.1 x + 1)) else 0

/-- The ground-state energy of `N` bosons: the infimum of `⟨ψ, H ψ⟩` over the real vectors `ψ` of norm one. (`H` is a real symmetric matrix, so
this is its smallest eigenvalue: `BoseHubbard.energy_isLeast` in `Sanity.lean`.) -/
noncomputable def energy (t : V → V → ℝ) (μ U : V → ℝ) (N : ℕ) : ℝ :=
  ⨅ ψ : {ψ : Conf V N → ℝ // ∑ n, ψ n ^ 2 = 1}, ∑ n, ∑ m, ψ.1 n * ham t μ U N n m * ψ.1 m

/-- The statement that is proved in `Final.lean`: on every finite nonempty set of sites, for symmetric nonnegative hopping amplitudes, arbitrary
real site energies and nonnegative on-site repulsions, the ground-state energy is a convex function of the number of particles.
The graph of the hopping amplitudes need not be connected. -/
def EnergyConvex : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (t : V → V → ℝ) (μ U : V → ℝ),
    (∀ x y, t x y = t y x) → (∀ x y, 0 ≤ t x y) → (∀ x, 0 ≤ U x) →
    ∀ N : ℕ, 1 ≤ N → 2 * energy t μ U N ≤ energy t μ U (N + 1) + energy t μ U (N - 1)

end BoseHubbard
