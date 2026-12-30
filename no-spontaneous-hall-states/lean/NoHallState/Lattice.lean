/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoHallState.Rotation
import NoHallState.Profile

/-!
# Electrons on an infinite lattice: models, states, equilibrium

A site is a cell `z ∈ ℤ^d` and one of the `n` places in the cell.  `cV V x s` annihilates an electron with spin `s` at `x`; it is a matrix on
the Fock space of the finite set `V`.  `HR` and `HA` are the Hamiltonians of the paper in a finite set of sites, `LState` are the states of
the infinite lattice, `IsEquilibrium` is the variational principle of Gibbs.
-/

open Matrix Finset Filter Topology
open NormedSpace (exp)
open scoped ComplexConjugate ComplexOrder Kronecker

namespace NoHallState

/-- A site of a lattice of dimension `d` with `n` sites in each cell. -/
@[ext] structure Site (d n : ℕ) where
  /-- the cell -/
  cell : Fin d → ℤ
  /-- the place in the cell -/
  orb : Fin n

variable {d n : ℕ}

/-- Sites as pairs. -/
def siteEquiv (d n : ℕ) : Site d n ≃ (Fin d → ℤ) × Fin n where
  toFun x := (x.cell, x.orb)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Countable (Site d n) := (siteEquiv d n).countable_iff.2 inferInstance

/-- Some linear order of the sites.  It only fixes the signs of the Fock matrices; no statement depends on it. -/
noncomputable instance : LinearOrder (Site d n) :=
  LinearOrder.lift' (Classical.choose (exists_injective_nat (Site d n))) (Classical.choose_spec (exists_injective_nat (Site d n)))

/-- One decision procedure for the equality of the sites of `V` everywhere (that of the linear order). -/
noncomputable instance (priority := 2000) decEqSites (V : Finset (Site d n)) : DecidableEq V := LinearOrder.toDecidableEq

/-- Translation by the lattice vector `k`. -/
def shift (k : Fin d → ℤ) (x : Site d n) : Site d n := ⟨x.cell + k, x.orb⟩

theorem shift_inj (k : Fin d → ℤ) : Function.Injective (shift (n := n) k) := fun x y h => by
  have h1 := congrArg Site.cell h; have h2 := congrArg Site.orb h
  exact Site.ext (add_right_cancel h1) h2

/-- **The model**: hopping amplitudes `t` and interaction `W`, both real, symmetric and periodic; the hopping has a finite range and the
interaction is summable. -/
structure LatticeModel (d n : ℕ) where
  /-- the hopping amplitude between two sites -/
  t : Site d n → Site d n → ℝ
  /-- the interaction of the charges at two sites -/
  W : Site d n → Site d n → ℝ
  /-- the range of the hopping -/
  range : ℕ
  t_symm : ∀ x y, t x y = t y x
  t_periodic : ∀ k x y, t (shift k x) (shift k y) = t x y
  t_range : ∀ x y, range < nm (y.cell - x.cell) → t x y = 0
  W_symm : ∀ x y, W x y = W y x
  W_periodic : ∀ k x y, W (shift k x) (shift k y) = W x y
  W_summable : ∀ x, Summable fun y => |W x y|

/-- `W ≥ 0` as a quadratic form: `∑ W_xy v_x v_y ≥ 0` for every real `v` on every finite set of sites. -/
def FormNonneg (W : Site d n → Site d n → ℝ) : Prop :=
  ∀ (V : Finset (Site d n)) (v : Site d n → ℝ), 0 ≤ ∑ x ∈ V, ∑ y ∈ V, W x y * v x * v y

/-- `c_{xs}` as a matrix on the Fock space of the finite set `V` (`0` if `x` is not in `V`). -/
noncomputable def cV (V : Finset (Site d n)) (x : Site d n) (s : Spin) : Matrix (Conf V) (Conf V) ℂ :=
  if h : x ∈ V then cE (⟨x, h⟩ : V) s else 0

/-- `n_x = ∑_s c*_{xs} c_{xs}`: the number of electrons at `x`. -/
noncomputable def numV (V : Finset (Site d n)) (x : Site d n) : Matrix (Conf V) (Conf V) ℂ := ∑ s, (cV V x s)ᴴ * cV V x s

/-- The kinetic energy `∑ t_xy c*_{xs} c_{ys}` in `V`. -/
noncomputable def LatticeModel.kinetic (M : LatticeModel d n) (V : Finset (Site d n)) : Matrix (Conf V) (Conf V) ℂ :=
  ∑ x ∈ V, ∑ y ∈ V, (M.t x y : ℂ) • ∑ s, (cV V x s)ᴴ * cV V y s

/-- **Repulsion at half filling**: `H^R = ∑ t_xy c*_{xs} c_{ys} + ½ ∑ W_xy (n_x - 1)(n_y - 1)`. -/
noncomputable def LatticeModel.HR (M : LatticeModel d n) (V : Finset (Site d n)) : Matrix (Conf V) (Conf V) ℂ :=
  M.kinetic V + (1 / 2 : ℂ) • ∑ x ∈ V, ∑ y ∈ V, (M.W x y : ℂ) • ((numV V x - 1) * (numV V y - 1))

/-- **Attraction at any filling**: `H^A = ∑ t_xy c*_{xs} c_{ys} + ½ ∑ W_xy n_x n_y - ∑ μ_x n_x`. -/
noncomputable def LatticeModel.HA (M : LatticeModel d n) (μ : Site d n → ℝ) (V : Finset (Site d n)) : Matrix (Conf V) (Conf V) ℂ :=
  M.kinetic V + (1 / 2 : ℂ) • ∑ x ∈ V, ∑ y ∈ V, (M.W x y : ℂ) • (numV V x * numV V y) - ∑ x ∈ V, (μ x : ℂ) • numV V x

/-- One operator `c*_{xs}` (`true`) or `c_{xs}` (`false`). -/
abbrev Letter (d n : ℕ) := Site d n × Spin × Bool

/-- A product of creation and annihilation operators, as a matrix on the Fock space of `V`. -/
noncomputable def wordV (V : Finset (Site d n)) (w : List (Letter d n)) : Matrix (Conf V) (Conf V) ℂ :=
  (w.map fun l => if l.2.2 then (cV V l.1 l.2.1)ᴴ else cV V l.1 l.2.1).prod

/-- **A state of the electrons on the infinite lattice**: a density matrix for every finite set of sites, such that the mean of a product of
creation and annihilation operators does not depend on the finite set in which it is computed. -/
structure LState (d n : ℕ) where
  /-- the density matrix of the finite set `V` -/
  ρ : ∀ V : Finset (Site d n), Matrix (Conf V) (Conf V) ℂ
  pos : ∀ V, (ρ V).PosSemidef
  tr : ∀ V, trace (ρ V) = 1
  cons : ∀ V V' : Finset (Site d n), V ⊆ V' → ∀ w : List (Letter d n), (∀ l ∈ w, l.1 ∈ V) →
    trace (ρ V * wordV V w) = trace (ρ V' * wordV V' w)

/-- The sites of a word. -/
noncomputable def supp (w : List (Letter d n)) : Finset (Site d n) := (w.map Prod.fst).toFinset

/-- The mean of a product of creation and annihilation operators. -/
noncomputable def LState.mean (ω : LState d n) (w : List (Letter d n)) : ℂ := trace (ω.ρ (supp w) * wordV (supp w) w)

theorem LState.mean_eq (ω : LState d n) (w : List (Letter d n)) {V : Finset (Site d n)} (h : ∀ l ∈ w, l.1 ∈ V) :
    trace (ω.ρ V * wordV V w) = ω.mean w := by
  have h1 : supp w ⊆ V := fun x hx => by
    rw [supp, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨l, hl, rfl⟩ := hx; exact h l hl
  exact (ω.cons _ _ h1 w fun l hl => by rw [supp, List.mem_toFinset]; exact List.mem_map_of_mem hl).symm

/-- The translate of a word. -/
def shiftWord (k : Fin d → ℤ) (w : List (Letter d n)) : List (Letter d n) := w.map fun l => (shift k l.1, l.2)

/-- **A periodic state**: it is invariant under the translations by `p ℤ^d` for some `p ≥ 1` (every lattice of translations of rank `d` in `ℤ^d`
contains one of these). -/
def LState.Periodic (ω : LState d n) : Prop := ∃ p : ℕ, 0 < p ∧ ∀ (k : Fin d → ℤ) (w : List (Letter d n)), ω.mean (shiftWord ((p : ℤ) • k) w) = ω.mean w

/-- `∑_s ⟨c*_{xs} c_{ys}⟩`. -/
noncomputable def LState.bond (ω : LState d n) (x y : Site d n) : ℂ := ∑ s, ω.mean [(x, s, true), (y, s, false)]

/-- The sites in the cells of the cube `{-L, …, L}^d`. -/
def box (d n L : ℕ) : Finset (Site d n) := (cube d L ×ˢ (univ : Finset (Fin n))).map (siteEquiv d n).symm.toEmbedding

theorem mem_box {x : Site d n} {L : ℕ} : x ∈ box d n L ↔ nm x.cell ≤ L := by
  rw [box, mem_map_equiv, Equiv.symm_symm, mem_product, siteEquiv]; simp [mem_cube]

theorem card_box (d n L : ℕ) : (box d n L).card = (2 * L + 1) ^ d * n := by
  rw [box, card_map, card_product, card_cube, Finset.card_univ, Fintype.card_fin]

/-- **An equilibrium state** at the inverse temperature `β` for the Hamiltonians `H V`: `β` energy minus entropy, per site, is equal to the
thermodynamic value `- log Tr e^{-βH} / |V|` in the limit of large cubes (Gibbs' variational principle; the difference is the relative entropy
of `ω` and the Gibbs state of the cube, per site). -/
def IsEquilibrium (H : ∀ V : Finset (Site d n), Matrix (Conf V) (Conf V) ℂ) (β : ℝ) (ω : LState d n) : Prop :=
  Tendsto (fun L : ℕ => (β * (trace (ω.ρ (box d n L) * H (box d n L))).re - entropy (ω.pos (box d n L)).1
    + Real.log (Zp (-((β : ℂ) • H (box d n L))))) / (box d n L).card) atTop (𝓝 0)

/-! ### The operators of a finite set in the notation of the finite lemmas -/

theorem cV_coe {V : Finset (Site d n)} (x : V) (s : Spin) : cV V (x : Site d n) s = cE x s := by rw [cV, dif_pos x.2]

/-- `∑_s c*_{xs} c_{ys}`. -/
theorem bond_coe {V : Finset (Site d n)} (x y : V) : ∑ s, (cV V (x : Site d n) s)ᴴ * cV V (y : Site d n) s = bil x y 1 := by
  simp only [cV_coe, bil, sum_spin]; simp

theorem numV_coe {V : Finset (Site d n)} (x : V) : numV V (x : Site d n) = bil x x 1 := bond_coe x x

/-- The matrix of a function of two sites in `V`. -/
def res (V : Finset (Site d n)) (f : Site d n → Site d n → ℂ) : Matrix V V ℂ := of fun x y => f x y

theorem Q_res (V : Finset (Site d n)) (f : Site d n → Site d n → ℂ) :
    Q (res V f ⊗ₖ (1 : Matrix Spin Spin ℂ)) = ∑ x ∈ V, ∑ y ∈ V, f x y • ∑ s, (cV V x s)ᴴ * cV V y s := by
  rw [Q_kron, ← sum_coe_sort V]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_coe_sort V]
  exact sum_congr rfl fun y _ => by rw [bond_coe]; rfl

/-- The mean of `∑ f(x,y) c*_{xs} c_{ys}`. -/
theorem LState.mean_Q (ω : LState d n) (V : Finset (Site d n)) (f : Site d n → Site d n → ℂ) :
    trace (ω.ρ V * Q (res V f ⊗ₖ (1 : Matrix Spin Spin ℂ))) = ∑ x ∈ V, ∑ y ∈ V, f x y * ω.bond x y := by
  rw [Q_res, Matrix.mul_sum, trace_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [Matrix.mul_sum, trace_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.mul_sum, trace_sum, LState.bond]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [← ω.mean_eq [(x, s, true), (y, s, false)] (V := V) (by simp [hx, hy])]
  simp [wordV]

theorem LState.bond_symm (ω : LState d n) (x y : Site d n) : ω.bond y x = conj (ω.bond x y) := by
  have h : ∀ s, ω.mean [(y, s, true), (x, s, false)] = conj (ω.mean [(x, s, true), (y, s, false)]) := by
    intro s
    rw [← ω.mean_eq [(y, s, true), (x, s, false)] (V := {x, y}) (by simp), ← ω.mean_eq [(x, s, true), (y, s, false)] (V := {x, y}) (by simp),
      ← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, (ω.pos _).1.eq, trace_mul_comm]
    simp [wordV, conjTranspose_mul]
  rw [LState.bond, LState.bond, map_sum]; exact sum_congr rfl fun s _ => h s

theorem LState.bond_shift (ω : LState d n) {k : Fin d → ℤ} (h : ∀ w, ω.mean (shiftWord k w) = ω.mean w) (x y : Site d n) :
    ω.bond (shift k x) (shift k y) = ω.bond x y := sum_congr rfl fun s _ => h [(x, s, true), (y, s, false)]

end NoHallState
