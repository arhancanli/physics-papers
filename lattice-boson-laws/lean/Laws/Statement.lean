import Mathlib

/-!
# Laws for the ground state of the Bose-Hubbard model on a finite connected graph: definitions and statements

Only Mathlib is used. `V` is the finite set of sites. A state is a polynomial `f` over `ℂ` in the variables `X x`, one for each site `x`; the
monomial `∏ x, X x ^ m x` is the state with `m x` bosons at the site `x`, for all `x`. Different monomials are orthogonal, and this one has the
squared norm `∏ x, (m x)!`. In this picture `a_x = ∂/∂X_x` and `a*_x =` multiplication by `X x`; they are adjoint to each other.

* `IP f g`: the inner product, `∑ m, conj (f_m) g_m ∏ x, (m x)!`.
* `Ham t μ U`: the Hamiltonian `- ∑ x, ∑ y, t x y a*_x a_y + ∑ x, μ x a*_x a_x + ∑ x, (U x / 2) a*_x a*_x a_x a_x`.
* `Has N f`: only monomials of degree `N` occur in `f`; `f` is a state of `N` bosons.
* `Eigen t μ U N`: the set of the eigenvalues of the Hamiltonian on the states of `N` bosons.
* `num x ψ = ⟨n_x⟩`, `num2 x y ψ = ⟨n_x n_y⟩`, `gam x y ψ = ⟨a*_x a_y⟩`, `gam4 x x' y y' ψ = ⟨a*_x a*_x' a_y a_y'⟩`.
-/

open Finset MvPolynomial
open scoped ComplexConjugate

namespace Laws

variable {V : Type*} [Fintype V]

/-- The inner product `⟨f, g⟩`. -/
noncomputable def IP (f g : MvPolynomial V ℂ) : ℂ :=
  ∑ m ∈ f.support, conj (f.coeff m) * g.coeff m * ((∏ x, (m x).factorial : ℕ) : ℂ)

/-- The Hamiltonian. The sums run over all ordered pairs of sites and over all sites. -/
noncomputable def Ham (t : V → V → ℝ) (μ U : V → ℝ) (f : MvPolynomial V ℂ) : MvPolynomial V ℂ :=
  -(∑ x, ∑ y, C (t x y : ℂ) * (X x * pderiv y f)) + ∑ x, C (μ x : ℂ) * (X x * pderiv x f)
    + ∑ x, C ((U x / 2 : ℝ) : ℂ) * (X x * (X x * pderiv x (pderiv x f)))

/-- `f` is a state of `N` bosons. -/
def Has (N : ℕ) (f : MvPolynomial V ℂ) : Prop := ∀ m, f.coeff m ≠ 0 → ∑ x, m x = N

/-- The eigenvalues of the Hamiltonian for `N` bosons. -/
def Eigen (t : V → V → ℝ) (μ U : V → ℝ) (N : ℕ) : Set ℝ :=
  {e | ∃ f : MvPolynomial V ℂ, f ≠ 0 ∧ Has N f ∧ Ham t μ U f = C (e : ℂ) * f}

/-- `⟨n_x⟩ = ⟨ψ, a*_x a_x ψ⟩`. -/
noncomputable def num (x : V) (ψ : MvPolynomial V ℂ) : ℝ := (IP ψ (X x * pderiv x ψ)).re

/-- `⟨n_x n_y⟩ = ⟨ψ, a*_x a_x a*_y a_y ψ⟩`. -/
noncomputable def num2 (x y : V) (ψ : MvPolynomial V ℂ) : ℝ := (IP ψ (X x * pderiv x (X y * pderiv y ψ))).re

/-- `⟨a*_x a_y⟩ = ⟨ψ, a*_x a_y ψ⟩`. -/
noncomputable def gam (x y : V) (ψ : MvPolynomial V ℂ) : ℂ := IP ψ (X x * pderiv y ψ)

/-- `⟨a*_x a*_x' a_y a_y'⟩`. -/
noncomputable def gam4 (x x' y y' : V) (ψ : MvPolynomial V ℂ) : ℂ := IP ψ (X x * (X x' * pderiv y (pderiv y' ψ)))

/-- The assumptions on the model: symmetric nonnegative hopping amplitudes on a connected graph and repulsion `U x ≥ 0` at every site. There is no
assumption on the site energies `μ x`. -/
structure Model (t : V → V → ℝ) (U : V → ℝ) : Prop where
  symm : ∀ x y, t x y = t y x
  nonneg : ∀ x y, 0 ≤ t x y
  connected : ∀ x y, Relation.ReflTransGen (fun a b => 0 < t a b) x y
  repulsive : ∀ x, 0 ≤ U x

/-- **Law 1.** In the ground state `ψ` of `N` bosons the correlation of the particle numbers at two different sites is at most the square of the
modulus of `⟨a*_x a_y⟩`. -/
def Law1 : Prop :=
  ∀ (V : Type) [Fintype V] (t : V → V → ℝ) (μ U : V → ℝ), Model t U →
    ∀ (N : ℕ) (E : ℝ), IsLeast (Eigen t μ U N) E →
    ∀ ψ : MvPolynomial V ℂ, Has N ψ → IP ψ ψ = 1 → Ham t μ U ψ = C (E : ℂ) * ψ →
    ∀ x y : V, x ≠ y → |num2 x y ψ - num x ψ * num y ψ| ≤ ‖gam x y ψ‖ ^ 2

/-- **Law 2.** Let `E₋, E, E₊` be the lowest eigenvalues for `N - 1`, `N`, `N + 1` bosons. Every other eigenvalue `e` for `N` bosons lies above
`E` by at least `E₊ + E₋ - 2 E`, and by more if `U x > 0` at one site at least: excitations at a fixed number of particles cost at least the
charge gap. -/
def Law2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (t : V → V → ℝ) (μ U : V → ℝ), Model t U →
    ∀ N : ℕ, 1 ≤ N → ∀ Em E Ep : ℝ, IsLeast (Eigen t μ U (N - 1)) Em → IsLeast (Eigen t μ U N) E → IsLeast (Eigen t μ U (N + 1)) Ep →
    ∀ e ∈ Eigen t μ U N, e ≠ E → Ep + Em - 2 * E ≤ e - E ∧ ((∃ x, 0 < U x) → Ep + Em - 2 * E < e - E)

/-- **Between the determinant and the permanent.** In the ground state of `N` bosons the numbers `γ_xy = ⟨a*_x a_y⟩` and
`⟨a*_x a*_x' a_y a_y'⟩` are real, `γ_xy ≥ 0`, and for all sites `x, x', y, y'` (they may coincide)
`|γ_xy γ_x'y' - γ_xy' γ_x'y| ≤ ⟨a*_x a*_x' a_y a_y'⟩ ≤ γ_xy γ_x'y' + γ_xy' γ_x'y`. -/
def FourPoint : Prop :=
  ∀ (V : Type) [Fintype V] (t : V → V → ℝ) (μ U : V → ℝ), Model t U →
    ∀ (N : ℕ) (E : ℝ), IsLeast (Eigen t μ U N) E →
    ∀ ψ : MvPolynomial V ℂ, Has N ψ → IP ψ ψ = 1 → Ham t μ U ψ = C (E : ℂ) * ψ →
    ∀ x x' y y' : V,
      ((gam x y ψ).im = 0 ∧ 0 ≤ (gam x y ψ).re ∧ (gam4 x x' y y' ψ).im = 0) ∧
      |(gam x y ψ).re * (gam x' y' ψ).re - (gam x y' ψ).re * (gam x' y ψ).re| ≤ (gam4 x x' y y' ψ).re ∧
      (gam4 x x' y y' ψ).re ≤ (gam x y ψ).re * (gam x' y' ψ).re + (gam x y' ψ).re * (gam x' y ψ).re

end Laws
