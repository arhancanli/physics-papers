/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoHallState.ProductState
import NoHallState.Main

/-!
# The product state is an equilibrium state

`atomic_equilibrium`: for electrons that do not hop and do not interact, with the energy `ε` for each electron, `atomic d n (e^{-βε})` is an equilibrium
state in the sense of `IsEquilibrium`.
-/

open Matrix Finset Filter Topology
open NormedSpace (exp)
open scoped ComplexConjugate ComplexOrder Kronecker

namespace NoHallState

variable {d n : ℕ}

/-! ### The entropy of a diagonal density matrix -/

theorem entropy_diagonal {κ : Type} [Fintype κ] [DecidableEq κ] {ρ : Matrix κ κ ℂ} (h : ρ.IsHermitian) (p : κ → ℝ) (hp : ρ = diagonal fun i => (p i : ℂ)) :
    entropy h = ∑ i, Real.negMulLog (p i) := by
  have h1 := h.roots_charpoly_eq_eigenvalues
  have h2 : ρ.charpoly = ∏ i, (Polynomial.X - Polynomial.C ((p i : ℂ))) := by rw [hp, Matrix.charpoly_diagonal]
  have h5 : ∏ i, (Polynomial.X - Polynomial.C ((p i : ℂ))) = ((univ.val.map fun i => (p i : ℂ)).map fun a => Polynomial.X - Polynomial.C a).prod := by
    rw [Multiset.map_map]; rfl
  rw [h2, h5, Polynomial.roots_multiset_prod_X_sub_C] at h1
  have h3 : Multiset.map p univ.val = Multiset.map h.eigenvalues univ.val := by
    apply Multiset.map_injective Complex.ofReal_injective
    rw [Multiset.map_map, Multiset.map_map]; exact h1
  have h4 := congrArg (fun s => (Multiset.map Real.negMulLog s).sum) h3
  simp only [Multiset.map_map] at h4
  exact h4.symm

/-! ### The product state is an equilibrium state -/

section Atomic
variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

theorem nn_diag (x : Λ) : nn x = diagonal fun S : Finset Λ => if x ∈ S then (1 : ℂ) else 0 := by
  ext S T
  rw [nn, fc_mul, fa_entry, diagonal_apply]
  by_cases h : x ∈ S
  · rw [if_pos h, if_neg (by simp), sg_erase h, if_neg (lt_irrefl x), insert_erase h, dl, one_apply, ← mul_assoc, sg_sq, one_mul]
    split_ifs <;> rfl
  · rw [if_neg h, if_neg h]; simp

theorem sum_num : ∑ x : Λ, num x = diagonal fun C : Conf Λ => ((C.1.card + C.2.card : ℕ) : ℂ) := by
  have h : ∀ x : Λ, num x = diagonal fun C : Conf Λ => (if x ∈ C.1 then (1 : ℂ) else 0) + if x ∈ C.2 then 1 else 0 := by
    intro x
    rw [num_eq, nn_diag, ← diagonal_one, diagonal_kronecker_diagonal, diagonal_kronecker_diagonal, diagonal_add]
    congr 1; ext C; simp
  ext C C'
  simp only [h, Matrix.sum_apply, diagonal_apply]
  split_ifs with hc
  · rw [sum_add_distrib, sum_boole, sum_boole]; simp
  · simp

/-- The variational expression is zero in every finite set. -/
theorem atomic_exact (β ε : ℝ) (h : (rhoA (Λ := Λ) (Real.exp (-(β * ε)))).IsHermitian) :
    β * (trace (rhoA (Λ := Λ) (Real.exp (-(β * ε))) * ((ε : ℂ) • ∑ x : Λ, num x))).re - entropy h
      + Real.log (Zp (-((β : ℂ) • ((ε : ℂ) • ∑ x : Λ, num x)))) = 0 := by
  set q := Real.exp (-(β * ε)) with hq
  set Z := (1 + q) ^ (2 * Fintype.card Λ) with hZ
  have hq0 : 0 < q := Real.exp_pos _
  have hZ0 : 0 < Z := by positivity
  have e1 : Zp (-((β : ℂ) • ((ε : ℂ) • ∑ x : Λ, num x))) = Z := by
    have : -((β : ℂ) • ((ε : ℂ) • ∑ x : Λ, num x)) = diagonal fun C : Conf Λ => ((-(β * ε) * ((C.1.card + C.2.card : ℕ) : ℝ) : ℝ) : ℂ) := by
      rw [sum_num]; ext C C'
      simp only [Matrix.neg_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
      split_ifs <;> push_cast <;> ring
    have dg : Diag (-((β : ℂ) • ((ε : ℂ) • ∑ x : Λ, num x))) 1 (fun C : Conf Λ => -(β * ε) * ((C.1.card + C.2.card : ℕ) : ℝ)) :=
      ⟨by simp, by simp, by rw [this]; simp⟩
    rw [dg.Zp_eq, hZ, ← sum_conf]
    refine sum_congr rfl fun C _ => ?_
    rw [hq, ← Real.exp_nat_mul]; congr 1; ring
  have e2 : entropy h = ∑ C : Conf Λ, Real.negMulLog (Z⁻¹ * q ^ (C.1.card + C.2.card)) := entropy_diagonal h _ (rhoA_diag q)
  have e3 : (trace (rhoA (Λ := Λ) q * ((ε : ℂ) • ∑ x : Λ, num x))).re = ∑ C : Conf Λ, Z⁻¹ * q ^ (C.1.card + C.2.card) * (ε * ((C.1.card + C.2.card : ℕ) : ℝ)) := by
    rw [rhoA_diag, sum_num]
    have : (ε : ℂ) • (diagonal fun C : Conf Λ => ((C.1.card + C.2.card : ℕ) : ℂ)) = diagonal fun C : Conf Λ => ((ε * ((C.1.card + C.2.card : ℕ) : ℝ) : ℝ) : ℂ) := by
      ext C C'; simp only [Matrix.smul_apply, diagonal_apply, smul_eq_mul]; split_ifs <;> push_cast <;> ring
    rw [this, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
    exact sum_congr rfl fun C _ => by rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have e4 : ∀ C : Conf Λ, Real.negMulLog (Z⁻¹ * q ^ (C.1.card + C.2.card))
      = β * (Z⁻¹ * q ^ (C.1.card + C.2.card) * (ε * ((C.1.card + C.2.card : ℕ) : ℝ))) + Z⁻¹ * q ^ (C.1.card + C.2.card) * Real.log Z := by
    intro C
    have h6 : Real.log (q ^ (C.1.card + C.2.card)) = ((C.1.card + C.2.card : ℕ) : ℝ) * -(β * ε) := by rw [Real.log_pow, hq, Real.log_exp]
    rw [Real.negMulLog, Real.log_mul (by positivity) (by positivity), Real.log_inv, h6]; ring
  have e5 : ∑ C : Conf Λ, Z⁻¹ * q ^ (C.1.card + C.2.card) = 1 := by rw [← mul_sum, sum_conf, inv_mul_cancel₀ hZ0.ne']
  rw [e1, e2, e3]
  simp only [e4]
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, e5]; ring

end Atomic

/-- Electrons that do not move and do not interact, with the energy `ε` for each electron written as a diagonal hopping amplitude. -/
noncomputable def atomicModel (d n : ℕ) (ε : ℝ) : LatticeModel d n where
  t x y := if x = y then ε else 0
  W _ _ := 0
  range := 0
  t_symm x y := if_congr eq_comm rfl rfl
  t_periodic k x y := if_congr (shift_inj k).eq_iff rfl rfl
  t_range x y h := by
    rw [if_neg]; rintro rfl; rw [sub_self] at h; simp [nm] at h
  W_symm _ _ := rfl
  W_periodic _ _ _ := rfl
  W_summable _ := by simp

theorem atomic_HR (ε : ℝ) (V : Finset (Site d n)) : (atomicModel d n ε).HR V = (ε : ℂ) • ∑ x : V, num x := by
  have h1 : (atomicModel d n ε).tV V = diagonal fun _ : V => (ε : ℂ) := by
    ext x y
    simp only [LatticeModel.tV, res, of_apply, atomicModel, diagonal_apply, Subtype.ext_iff]
    split_ifs <;> simp
  rw [HR_eq, h1, Q_diag, ← smul_sum]
  have : FR ((atomicModel d n ε).WV V) = 0 := by simp [FR, quad, LatticeModel.WV, atomicModel]
  rw [this, add_zero]

theorem atomic_HA (ε : ℝ) (V : Finset (Site d n)) : (atomicModel d n 0).HA (fun _ => -ε) V = (ε : ℂ) • ∑ x : V, num x := by
  have h1 : (atomicModel d n 0).tV V = 0 := by
    ext x y; simp [LatticeModel.tV, res, atomicModel]
  have h2 : Q ((0 : Matrix V V ℂ) ⊗ₖ (1 : Matrix Spin Spin ℂ)) = 0 := by simp [Q, dG]
  rw [HA_eq, h1, h2, zero_add, FA]
  have : quad ((atomicModel d n 0).WV V) num = 0 := by simp [quad, LatticeModel.WV, atomicModel]
  rw [this, zero_sub, ← sum_neg_distrib, smul_sum]
  exact sum_congr rfl fun x _ => by push_cast; rw [neg_smul, neg_neg]

/-- **Equilibrium states in the sense of the definition exist.** -/
theorem atomic_equilibrium (β ε : ℝ) :
    IsEquilibrium (atomicModel d n ε).HR β (atomic d n (Real.exp (-(β * ε))) (Real.exp_pos _)) ∧
    IsEquilibrium ((atomicModel d n 0).HA fun _ => -ε) β (atomic d n (Real.exp (-(β * ε))) (Real.exp_pos _)) := by
  constructor
  · refine tendsto_const_nhds.congr fun L => ?_
    rw [atomic_HR, eq_comm, div_eq_zero_iff]
    exact Or.inl (atomic_exact (Λ := box d n L) β ε ((atomic d n _ (Real.exp_pos _)).pos (box d n L)).1)
  · refine tendsto_const_nhds.congr fun L => ?_
    rw [atomic_HA, eq_comm, div_eq_zero_iff]
    exact Or.inl (atomic_exact (Λ := box d n L) β ε ((atomic d n _ (Real.exp_pos _)).pos (box d n L)).1)

end NoHallState
