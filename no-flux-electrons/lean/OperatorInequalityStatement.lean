/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# An inequality between operators for lattice electrons in a gauge field: the statement

This file needs only Mathlib and contains every definition.  The proofs are in `OperatorInequality.lean`.

At every point of a torus with even sides stands a small cluster of `n` sites, a block.  Electrons with spin move inside the blocks, repel or
attract each other on the same site, and hop between neighbouring blocks with the amplitude `lam`, the crystal signs `sgn` and the phases of a
gauge field `A` (a real number on every bond; `A` is the phase of a pair, an electron has the phase `A/2`).
-/

open scoped Matrix ComplexConjugate

namespace OpIneq

/-! ### The lattice -/
variable {d n : ℕ}
/-- The points of the torus of dimension `d` with the even sides `2 L_1, ..., 2 L_d`. -/
def Point (L : Fin d → ℕ) : Type := ∀ μ, ZMod (2 * L μ)
variable {L : Fin d → ℕ}
/-- The bond `(x, μ)` goes from the point `x` to the point `x + e_μ`. -/
abbrev Bond (L : Fin d → ℕ) := Point L × Fin d
/-- The end `x + e_μ` of the bond `(x, μ)`. -/
def tip (b : Bond L) : Point L := Function.update (β := fun μ => ZMod (2 * L μ)) b.1 b.2 (b.1 b.2 + 1)
/-- The sign of the crystal on the bond `(x, μ)`: `(-1)^(x_1 + ... + x_(μ-1))`, times `(-1)^(L_μ - 1)` if `x_μ = 2 L_μ - 1 = -1`. -/
def sgn (b : Bond L) : ℝ :=
  (∏ ν ∈ Finset.univ.filter (· < b.2), (-1) ^ (b.1 ν).val) * if b.1 b.2 = -1 then (-1) ^ (L b.2 - 1) else 1

variable [∀ μ, NeZero (L μ)]
instance : Fintype (Point L) := inferInstanceAs (Fintype (∀ μ, ZMod (2 * L μ)))
/-- Some enumeration of the points.  It only serves to fix the signs in `ann`. -/
noncomputable instance : LinearOrder (Point L) := LinearOrder.lift' (Fintype.equivFin (Point L)) (Fintype.equivFin (Point L)).injective

/-! ### The electrons -/
/-- The matrix that removes an electron from the mode `p`.  The basis vectors are the sets of occupied modes: `(ann p ψ)(ξ)` is `0` if `p ∈ ξ` and else
`± ψ(ξ ∪ {p})`, with a minus sign if the number of modes before `p` in `ξ` is odd.  These matrices satisfy the canonical anticommutation relations (`car`). -/
def ann {I : Type} [Fintype I] [LinearOrder I] (p : I) : Matrix (Finset I) (Finset I) ℂ :=
  Matrix.of fun ξ η => if p ∉ ξ ∧ η = insert p ξ then (-1) ^ (ξ.filter (· < p)).card else 0
/-- The modes: a point, a site `0, ..., n-1` of its block, a spin (`true`: up), in lexicographic order. -/
def Mode (L : Fin d → ℕ) (n : ℕ) : Type := Point L ×ₗ (Fin n ×ₗ Bool)
instance : Fintype (Mode L n) := inferInstanceAs (Fintype (Point L ×ₗ (Fin n ×ₗ Bool)))
noncomputable instance : LinearOrder (Mode L n) := inferInstanceAs (LinearOrder (Point L ×ₗ (Fin n ×ₗ Bool)))
/-- The operators on the Fock space of all electrons. -/
abbrev Op (L : Fin d → ℕ) (n : ℕ) := Matrix (Finset (Mode L n)) (Finset (Mode L n)) ℂ
/-- `c x i s` removes an electron with spin `s` from the site `i` of the block at `x`; its adjoint `(c x i s)ᴴ` creates one. -/
noncomputable def c (x : Point L) (i : Fin n) (s : Bool) : Op L n := ann (I := Mode L n) (toLex (x, toLex (i, s)))

/-! ### The Hamiltonian -/
/-- A block of `n` sites: the hopping `t i j`, `i ≠ j`; the energy `t i i` of the site `i`; the interaction `u` on every site, repulsion or attraction; the
contact orbital `v`, through which the electrons hop to the neighbouring blocks. -/
structure Block (n : ℕ) where
  t : Fin n → Fin n → ℝ
  u : ℝ
  v : Fin n → ℝ
/-- The hypothesis on the block (property (P1) of the paper): a permutation `π` of the sites, together with signs `ϑ`, reverses the sign of every hopping
and of every site energy and does not change the contact orbital. -/
def Block.Mirror (B : Block n) : Prop := (∀ i j, B.t j i = B.t i j) ∧ ∃ (π : Equiv.Perm (Fin n)) (ϑ : Fin n → ℝ),
  (∀ i, ϑ i = 1 ∨ ϑ i = -1) ∧ (∀ i j, ϑ i * ϑ j * B.t (π i) (π j) = -B.t i j) ∧ ∀ i, ϑ i * B.v (π i) = B.v i
/-- The energy of the block at `x`: `∑ t_ij c*_i c_j + u ∑ (n_up - 1/2)(n_down - 1/2)`, `n = c* c`. -/
noncomputable def blockH (B : Block n) (x : Point L) : Op L n := ∑ s, ∑ i, ∑ j, (B.t i j : ℂ) • ((c x i s)ᴴ * c x j s)
  + (B.u : ℂ) • ∑ i, ((c x i true)ᴴ * c x i true - (1 / 2 : ℂ) • 1) * ((c x i false)ᴴ * c x i false - (1 / 2 : ℂ) • 1)
/-- The contact orbital `a_(x,s) = ∑ v_i c_(x,i,s)`. -/
noncomputable def a (B : Block n) (x : Point L) (s : Bool) : Op L n := ∑ i, (B.v i : ℂ) • c x i s
/-- **The Hamiltonian** `H_A = ∑_x blockH_x - lam ∑_b sgn_b ∑_s (e^(iA_b/2) a*_(x,s) a_(y,s) + e^(-iA_b/2) a*_(y,s) a_(x,s))`, `b` from `x` to `y`. -/
noncomputable def H (B : Block n) (lam : ℝ) (A : Bond L → ℝ) : Op L n := ∑ x, blockH B x - (lam : ℂ) • ∑ b : Bond L, (sgn b : ℂ) • ∑ s,
  (Complex.exp (Complex.I * (A b / 2)) • ((a B b.1 s)ᴴ * a B (tip b) s) + Complex.exp (-(Complex.I * (A b / 2))) • ((a B (tip b) s)ᴴ * a B b.1 s))
/-- `E(A)`: the lowest eigenvalue of `H_A`, for all numbers of electrons together (`E_isLeast`: it is attained). -/
noncomputable def E (B : Block n) (lam : ℝ) (A : Bond L → ℝ) : ℝ := sInf {e : ℝ | ∃ ψ : Finset (Mode L n) → ℂ, ψ ≠ 0 ∧ H B lam A *ᵥ ψ = (e : ℂ) • ψ}

/-! ### The pair operator -/
/-- `Y(t) = e^(tH) Y e^(-tH)`, `t` real. -/
noncomputable def evolve (H : Op L n) (t : ℝ) (Y : Op L n) : Op L n := NormedSpace.exp ((t : ℂ) • H) * Y * NormedSpace.exp ((-t : ℂ) • H)
/-- **The pair operator** `D_x = lam ∑_(s,s') ∬ r_(s,s')(t - t') a_(x,s)(t) a_(x,s')(t') dt' dt` over `-l/2 < t' < t < l/2`; it removes two electrons near `x`.
The integral is taken in every matrix element. -/
noncomputable def D (B : Block n) (lam : ℝ) (A : Bond L → ℝ) (l : ℝ) (r : Bool → Bool → ℝ → ℝ) (x : Point L) : Op L n := Matrix.of fun ξ η =>
  (lam : ℂ) * ∑ s, ∑ s', ∫ p in {p : ℝ × ℝ | -(l / 2) < p.2 ∧ p.2 < p.1 ∧ p.1 < l / 2},
    (r s s' (p.1 - p.2) : ℂ) * (evolve (H B lam A) p.1 (a B x s) * evolve (H B lam A) p.2 (a B x s')) ξ η
/-- The weights allowed in `D`: real, continuous, antisymmetric in the two spins, even in the time, at most `ρ₀` on `[-l, l]`; otherwise ARBITRARY. -/
structure IsWeight (l ρ₀ : ℝ) (r : Bool → Bool → ℝ → ℝ) : Prop where
  continuous : ∀ s s', Continuous (r s s')
  antisymm : ∀ s s' u, r s' s u = -r s s' u
  even : ∀ s s' u, r s s' (-u) = r s s' u
  bound : ∀ s s', ∀ u ∈ Set.Icc (-l) l, |r s s' u| ≤ ρ₀
/-- `κ = ∑_(s,s') ∬ r_(s,s')(t - t')² dt dt'` over the square `-l/2 < t, t' < l/2`. -/
noncomputable def kap (l : ℝ) (r : Bool → Bool → ℝ → ℝ) : ℝ :=
  ∑ s, ∑ s', ∫ p in Set.Ioo (-(l / 2)) (l / 2) ×ˢ Set.Ioo (-(l / 2)) (l / 2), r s s' (p.1 - p.2) ^ 2
/-- The mean `⟨ψ, X ψ⟩`. -/
def mean (ψ : Finset (Mode L n) → ℂ) (X : Op L n) : ℂ := star ψ ⬝ᵥ (X *ᵥ ψ)

/-! ### The theorems (proved in `OperatorInequality.lean`) -/
/-- **The operator inequality** `l (H_A - E(0)) ≥ ∑_b [ 2 Re h̄_b (D_x - e^(iA_b) D_y) - (κ'/2) |h_b|² ]`, `κ' = κ (1 + C lam²)`, `b` from `x` to `y`, written
as an inequality between means in every normalised state `ψ`.  The bound `lam₀ > 0` for the hopping and the constant `C` depend on the block, the dimension, `l`, `ρ₀`
and `κ₀`, but not on the size of the torus, the gauge field `A`, the complex numbers `h`, the weight `r` or the state.  Their values are NOT computed. -/
def Inequality : Prop := ∀ {n : ℕ} (B : Block n), 0 < n → B.Mirror → ∀ (d : ℕ) (l ρ₀ κ₀ : ℝ), 0 < l → 0 ≤ ρ₀ → 0 < κ₀ →
  ∃ lam₀ C : ℝ, 0 < lam₀ ∧ 0 ≤ C ∧ ∀ lam, 0 < lam → lam ≤ lam₀ → ∀ r, IsWeight l ρ₀ r → κ₀ ≤ kap l r →
  ∀ (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] (A : Bond L → ℝ) (h : Bond L → ℂ) (ψ : Finset (Mode L n) → ℂ), mean ψ 1 = 1 →
  ∑ b, (2 * (conj (h b) * mean ψ (D B lam A l r b.1 - Complex.exp (Complex.I * A b) • D B lam A l r (tip b))).re - kap l r * (1 + C * lam ^ 2) / 2 * ‖h b‖ ^ 2)
    ≤ l * ((mean ψ (H B lam A)).re - E B lam (0 : Bond L → ℝ))

/-- **No gauge field lowers the lowest energy**, for every hopping `lam ≥ 0`. -/
def NoFieldLowers : Prop := ∀ {n : ℕ} (B : Block n), B.Mirror → ∀ {d : ℕ} (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] (lam : ℝ), 0 ≤ lam →
  ∀ A : Bond L → ℝ, E B lam (0 : Bond L → ℝ) ≤ E B lam A

/-! ### The blocks of the paper -/
/-- Block (I): repulsion `6/5` on every site, two triangles `0,1,3` and `0,2,4` with a common site. -/
noncomputable def blockI : Block 5 where
  t := ![![0, -1, 1, -1, 1], ![-1, 0, 0, -(73 / 200), 0], ![1, 0, 0, 0, 73 / 200], ![-1, -(73 / 200), 0, 0, 0], ![1, 0, 73 / 200, 0, 0]]
  u := 6 / 5
  v := ![1, 1 / 2, 1 / 2, 1 / 2, 1 / 2]
/-- Block (II): three sites, attraction `U`. -/
def blockII (t U : ℝ) : Block 3 where
  t := ![![0, -t, t], ![-t, 0, 0], ![t, 0, 0]]
  u := -U
  v := ![2, 1, 1]
/-- Block (III): a pentagon with the hopping `-t` on the sides and `t` on the diagonals, attraction `U`. -/
def blockIII (t U : ℝ) : Block 5 where
  t i j := if i = j then 0 else if j = i + 1 ∨ i = j + 1 then -t else t
  u := -U
  v _ := 1
/-- Block (IV): seven sites with site energies, repulsion; all numbers in units of `1/64`. -/
noncomputable def blockIV : Block 7 where
  t i j := (![![0, -64, 27, -49, 64, -27, 49], ![-64, 22, -63, 10, 0, 1, 35], ![27, -63, -59, -54, -1, 0, 0], ![-49, 10, -54, -127, -35, 0, 0],
    ![64, 0, -1, -35, -22, 63, -10], ![-27, 1, 0, 0, 63, 59, 54], ![49, 35, 0, 0, -10, 54, 127]] i j : ℤ) / 64
  u := 265 / 64
  v i := (![64, -56, 44, -32, -56, 44, -32] i : ℤ) / 64
/-- The blocks of the paper satisfy the hypothesis; `t` and `U` are arbitrary real numbers. -/
def PaperBlocks : Prop := blockI.Mirror ∧ (∀ t U, (blockII t U).Mirror) ∧ (∀ t U, (blockIII t U).Mirror) ∧ blockIV.Mirror

end OpIneq
