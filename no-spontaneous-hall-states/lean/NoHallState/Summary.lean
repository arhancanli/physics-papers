/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoHallState.Graphene
import NoHallState.Check

/-!
# Summary: Theorem 1 of the paper in one statement, with the current as an operator

`LState.current M x y` is the mean of the operator `i t_xy ∑_s (c*_{xs} c_{ys} - c*_{ys} c_{xs})` of the charge current on the bond `{x, y}`.
-/

open Matrix Finset
open scoped ComplexConjugate

namespace NoHallState

variable {d n : ℕ}

/-- The operator of the charge current on the bond `{x, y}`, on the Fock space of `V`. -/
noncomputable def currentV (M : LatticeModel d n) (V : Finset (Site d n)) (x y : Site d n) : Matrix (Conf V) (Conf V) ℂ :=
  (Complex.I * M.t x y) • ∑ s, ((cV V x s)ᴴ * cV V y s - (cV V y s)ᴴ * cV V x s)

/-- The mean current on the bond `{x, y}`. -/
noncomputable def LState.current (ω : LState d n) (M : LatticeModel d n) (x y : Site d n) : ℂ := trace (ω.ρ {x, y} * currentV M {x, y} x y)

theorem LState.current_eq (ω : LState d n) (M : LatticeModel d n) (x y : Site d n) : ω.current M x y = ((-2 * M.t x y * (ω.bond x y).im : ℝ) : ℂ) := by
  have h : ∀ a b : Site d n, a ∈ ({x, y} : Finset (Site d n)) → b ∈ ({x, y} : Finset (Site d n)) → ∀ s,
      trace (ω.ρ {x, y} * ((cV {x, y} a s)ᴴ * cV {x, y} b s)) = ω.mean [(a, s, true), (b, s, false)] := by
    intro a b ha hb s
    rw [← ω.mean_eq [(a, s, true), (b, s, false)] (V := {x, y}) (by simpa using ⟨by simpa using ha, by simpa using hb⟩)]
    simp [wordV]
  have e : trace (ω.ρ {x, y} * ∑ s, ((cV {x, y} x s)ᴴ * cV {x, y} y s - (cV {x, y} y s)ᴴ * cV {x, y} x s)) = ω.bond x y - ω.bond y x := by
    rw [Matrix.mul_sum, trace_sum, LState.bond, LState.bond, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [Matrix.mul_sub, trace_sub, h x y (by simp) (by simp), h y x (by simp) (by simp)]
  rw [LState.current, currentV, Matrix.mul_smul, trace_smul, e, ω.bond_symm x y, smul_eq_mul, Complex.sub_conj]
  push_cast
  linear_combination (2 * (M.t x y : ℂ) * ((ω.bond x y).im : ℂ)) * Complex.I_mul_I

/-- **No spontaneous Hall state in one and two dimensions** (Theorem 1 of the paper).

Electrons with spin on a periodic lattice of dimension one or two, real hopping amplitudes `t_xy` of finite range, interaction `W_xy` between the charges.
Let `ω` be a periodic equilibrium state of the infinite lattice at the inverse temperature `β`, `0 < β < ∞`.  There may be several.
* (a) Repulsion at half filling, `H = ∑ t_xy c*_{xs} c_{ys} + ½ ∑ W_xy (n_x - 1)(n_y - 1)`, on a bipartite lattice, with `W ≥ 0` as a quadratic form:
  `∑_s ω(c*_{xs} c_{ys}) = δ_xy` for `x`, `y` in the same sublattice.  Every site has mean charge one, and the Haldane mass is zero.
* (b) Attraction at any filling, `H = ∑ t_xy c*_{xs} c_{ys} + ½ ∑ W_xy n_x n_y - ∑ μ_x n_x`, on any lattice, with `W ≤ 0` as a quadratic form:
  `∑_s ω(c*_{xs} c_{ys})` is real for all `x`, `y`.
* (c) The Hubbard model at half filling on a bipartite lattice, `W_xy = U δ_xy`, with `U` of either sign: the conclusion of (b) holds as well.

So in (b) and (c) no charge current flows between any two sites (`no_current`). -/
theorem no_spontaneous_hall_state (hd : d ≤ 2) (M : LatticeModel d n) {β : ℝ} (hβ : 0 < β) {ω : LState d n} (hω : ω.Periodic) :
    (∀ sub : Site d n → Bool, (∀ k x, sub (shift k x) = sub x) → (∀ x y, sub x = sub y → M.t x y = 0) → FormNonneg M.W →
      IsEquilibrium M.HR β ω → ∀ x y, sub x = sub y → ω.bond x y = if x = y then 1 else 0) ∧
    (∀ μ : Site d n → ℝ, (FormNonneg fun x y => -M.W x y) → IsEquilibrium (M.HA μ) β ω → ∀ x y, (ω.bond x y).im = 0) ∧
    (∀ sub : Site d n → Bool, (∀ k x, sub (shift k x) = sub x) → (∀ x y, sub x = sub y → M.t x y = 0) →
      ∀ U : ℝ, (∀ x y, M.W x y = if x = y then U else 0) → IsEquilibrium M.HR β ω → ∀ x y, (ω.bond x y).im = 0) :=
  ⟨fun sub h1 h2 h3 h4 x y h5 => no_haldane_mass hd M sub h1 h2 h3 hβ hω h4 x y h5,
    fun μ h1 h2 x y => no_current_attraction hd M μ h1 hβ hω h2 x y,
    fun sub h1 h2 U h3 h4 x y => no_current_hubbard hd M sub h1 h2 U h3 hβ hω h4 x y⟩

/-- If `∑_s ω(c*_{xs} c_{ys})` is real, the mean current on the bond `{x, y}` is zero, whatever the hopping amplitudes are. -/
theorem no_current {ω : LState d n} {x y : Site d n} (h : (ω.bond x y).im = 0) (M : LatticeModel d n) : ω.current M x y = 0 := by
  rw [ω.current_eq, h, mul_zero, Complex.ofReal_zero]

end NoHallState
