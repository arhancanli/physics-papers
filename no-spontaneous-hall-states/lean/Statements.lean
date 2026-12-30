/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoHallState.Summary
import NoHallState.Existence

/-! Theorem 1.1 of the paper in the words of the paper, then all definitions, the other statements and the axioms.
The output of this file must be the file `axioms.txt`. -/

open Finset NoHallState

/-- **Theorem 1.1 of the paper**, all three parts.  In (b) and (c) the number `∑_s ω(c*_{xs} c_{ys})` is real for ALL pairs of sites, also for pairs
without hopping, as in the paper.  (`no_spontaneous_hall_state` in `NoHallState/Summary.lean` is the same statement; here `FormNonneg` is written out.) -/
theorem theorem_one {d n : ℕ} (hd : d ≤ 2) (M : LatticeModel d n) (β : ℝ) (hβ : 0 < β) (ω : LState d n) (hω : ω.Periodic) :
    -- (a) repulsion at half filling: `sub` tells the sublattice
    (∀ sub : Site d n → Bool, (∀ k x, sub (shift k x) = sub x) → (∀ x y, M.t x y ≠ 0 → sub x ≠ sub y) →
      (∀ (V : Finset (Site d n)) (v : Site d n → ℝ), 0 ≤ ∑ x ∈ V, ∑ y ∈ V, M.W x y * v x * v y) →
      IsEquilibrium M.HR β ω → ∀ x y, sub x = sub y → ω.bond x y = if x = y then 1 else 0) ∧
    -- (b) attraction, any lattice, any filling
    (∀ μ : Site d n → ℝ, (∀ (V : Finset (Site d n)) (v : Site d n → ℝ), 0 ≤ ∑ x ∈ V, ∑ y ∈ V, -M.W x y * v x * v y) →
      IsEquilibrium (M.HA μ) β ω → ∀ x y, (ω.bond x y).im = 0) ∧
    -- (c) the Hubbard model at half filling, U of either sign
    (∀ sub : Site d n → Bool, (∀ k x, sub (shift k x) = sub x) → (∀ x y, M.t x y ≠ 0 → sub x ≠ sub y) →
      ∀ U : ℝ, (∀ x y, M.W x y = if x = y then U else 0) → IsEquilibrium M.HR β ω → ∀ x y, (ω.bond x y).im = 0) := by
  have hb : ∀ sub : Site d n → Bool, (∀ x y, M.t x y ≠ 0 → sub x ≠ sub y) → ∀ x y, sub x = sub y → M.t x y = 0 :=
    fun sub h x y hxy => by by_contra h1; exact h x y h1 hxy
  exact ⟨fun sub h1 h2 h3 h4 x y h5 => no_haldane_mass hd M sub h1 (hb sub h2) h3 hβ hω h4 x y h5,
    fun μ h1 h2 x y => no_current_attraction hd M μ h1 hβ hω h2 x y,
    fun sub h1 h2 U h3 h4 x y => no_current_hubbard hd M sub h1 (hb sub h2) U h3 hβ hω h4 x y⟩

/-- **The states of Theorem 1.1 exist**: for every model there is a periodic equilibrium state, in every dimension and at every positive temperature, for `H^R` and,
if `μ` is periodic, for `H^A`. -/
theorem states_exist {d n : ℕ} (M : LatticeModel d n) (β : ℝ) (hβ : 0 < β) :
    (∃ ω : LState d n, ω.Periodic ∧ IsEquilibrium M.HR β ω) ∧
    ∀ μ : Site d n → ℝ, (∀ k x, μ (shift k x) = μ x) → ∃ ω : LState d n, ω.Periodic ∧ IsEquilibrium (M.HA μ) β ω :=
  ⟨equilibrium_exists_R M hβ, fun μ hμ => equilibrium_exists_A M μ hμ hβ⟩

/-- **The honeycomb lattice, `U ≥ 3V ≥ 0`**: the Haldane mass `i (∑_s ω(c*_{xs} c_{ys}) - ∑_s ω(c*_{ys} c_{xs}))` of two sites of the same kind is zero. -/
theorem honeycomb_haldane_mass {t U V β : ℝ} (hV : 0 ≤ V) (hU : 3 * V ≤ U) (hβ : 0 < β) (ω : LState 2 2) (hω : ω.Periodic)
    (he : IsEquilibrium (graphene t U V).HR β ω) (x y : Site 2 2) (h : x.orb = y.orb) : Complex.I * (ω.bond x y - ω.bond y x) = 0 := by
  rw [graphene_no_haldane_mass hV hU hβ hω he x y h, graphene_no_haldane_mass hV hU hβ hω he y x h.symm]
  by_cases hxy : x = y
  · simp [hxy]
  · simp [hxy, Ne.symm hxy]

#check @theorem_one
#check @states_exist
#check @honeycomb_haldane_mass

#print Site
#print shift
#print LatticeModel
#print Spin
#print Conf
#print sg
#print fa
#print par
#print cE
#print cV
#print numV
#print LatticeModel.kinetic
#print LatticeModel.HR
#print LatticeModel.HA
#print FormNonneg
#print Letter
#print wordV
#print LState
#print supp
#print LState.mean
#print shiftWord
#print LState.Periodic
#print LState.bond
#print nm
#print cube
#print box
#print entropy
#print Zp
#print IsEquilibrium
#print currentV
#print LState.current
#print nbCells
#print Nb
#print graT
#print graW
#print graphene
#print Orb
#print src
#print JV

#check @car
#check @no_spontaneous_hall_state
#check @no_haldane_mass
#check @no_current_attraction
#check @no_current_hubbard
#check @uniform_bound_a
#check @uniform_bound_b
#check @uniform_bound_c
#check @graphene_no_haldane_mass
#check @graphene_no_current
#check @no_current
#check @equilibrium_exists_R
#check @equilibrium_exists_A
#check @atomic_equilibrium
#check @atomic_periodic
#check @atomic_charge
#check @variant_without_bipartite_false
#check @variant_charge_one_false

#print axioms theorem_one
#print axioms states_exist
#print axioms honeycomb_haldane_mass
#print axioms no_spontaneous_hall_state
#print axioms no_haldane_mass
#print axioms no_current_attraction
#print axioms no_current_hubbard
#print axioms uniform_bound_a
#print axioms uniform_bound_b
#print axioms uniform_bound_c
#print axioms graphene_no_haldane_mass
#print axioms graphene_no_current
#print axioms car
#print axioms no_current
#print axioms equilibrium_exists_R
#print axioms equilibrium_exists_A
#print axioms atomic_equilibrium
#print axioms atomic_periodic
#print axioms atomic_charge
#print axioms variant_without_bipartite_false
#print axioms variant_charge_one_false
