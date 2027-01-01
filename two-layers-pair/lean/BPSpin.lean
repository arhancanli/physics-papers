/-
Copyright (c) 2027 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BPEigen

/-!
# The cost of a difference in charge and of a total spin

For every state `ψ` with `N₁` and `N₂` electrons (not only the ground state), all `J_x > 0` and all `W_x < 0` (`state_bound`):
`E(N₁,N₁) + E(N₂,N₂) + (N₁-N₂)² / ∑ 1/|W_x| + ∑_a <S^a>² / ∑ 1/J_x ≤ 2 <ψ, H ψ>`, `S` = total spin of both layers.
`ground_state_spin`: the expectation of the total spin vanishes in every ground state with equal electron numbers.
-/

open Matrix Finset
open scoped ComplexConjugate Kronecker

namespace Bilayer
open NoChargedOrder

variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

/-- The component `a` of the total spin of both layers. -/
noncomputable def spinTot (a : Fin 3) : Matrix (Conf Λ × Conf Λ) (Conf Λ × Conf Λ) ℂ :=
  ∑ x, (spin (bil (cc .one)) a x + spin (bil (cc .two)) a x)

theorem spinTot_eq (a : Fin 3) : (spinTot a : Matrix (Conf Λ × Conf Λ) _ ℂ)
    = (∑ x, spin (bil cE) a x) ⊗ₖ 1 + 1 ⊗ₖ ∑ x, spin (bil cE) a x := by
  rw [spinTot, bil_one, bil_two, sum_add_distrib, ← kl_apply, ← kr_apply, map_sum, map_sum]; simp only [spin_map]

/-- The difference of an operator between the two absolute values of `M`. -/
noncomputable def dif (M : Matrix (Conf Λ) (Conf Λ) ℂ) (i : Λ × Option (Fin 3)) : ℝ :=
  rtr (cOp i * (M * Mᴴ)) - rtr (cOp i * (Mᴴ * M))

theorem quad_spinTot (a : Fin 3) (M : Matrix (Conf Λ) (Conf Λ) ℂ) :
    quad (spinTot a) (phi Theta M) = ∑ x, dif M (x, some a) := by
  have h : tw Theta (∑ x : Λ, spin (bil cE) a x) = -∑ x, spin (bil cE) a x := by
    rw [tw_sum]; simp only [tw_spin, sum_neg_distrib]
  have r : ∑ x, dif M (x, some a) = rtr ((∑ x, spin (bil cE) a x) * (M * Mᴴ)) - rtr ((∑ x, spin (bil cE) a x) * (Mᴴ * M)) := by
    simp only [dif, cOp, sum_sub_distrib, sum_mul, rtr_sum]
  rw [r, spinTot_eq, quad_add, quad_kron, quad_kron, tw_one Theta_unit, h, mul_one, mul_one, mul_neg, rtr_neg, ← sub_eq_add_neg]
  congr 1
  · rw [mul_assoc, rtr_comm, mul_assoc]
  · exact rtr_comm _ _

omit [LinearOrder Λ] in
theorem cs_div (d w : Λ → ℝ) (hw : ∀ x, 0 < w x) : (∑ x, d x) ^ 2 / ∑ x, 1 / w x ≤ ∑ x, w x * d x ^ 2 := by
  have p1 : ∀ x ∈ (univ : Finset Λ), 0 ≤ 1 / w x := fun x _ => (one_div_pos.mpr (hw x)).le
  have p2 : ∀ x ∈ (univ : Finset Λ), 0 ≤ w x * d x ^ 2 := fun x _ => mul_nonneg (hw x).le (sq_nonneg _)
  refine div_le_of_le_mul₀ (sum_nonneg p1) (sum_nonneg p2) ?_
  rw [mul_comm]
  refine sum_sq_le_sum_mul_sum_of_sq_eq_mul univ p1 p2 fun x _ => ?_
  have := (hw x).ne'
  field_simp

omit [LinearOrder Λ] in
theorem remainder_split (p : Params Λ) (D : Λ × Option (Fin 3) → ℝ) :
    ∑ i, -(cConst p i * cEps i) * D i ^ 2 = ∑ x, -p.W x * D (x, none) ^ 2 + ∑ a, ∑ x, p.J x * D (x, some a) ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_option, cConst, cEps, mul_one, mul_neg, neg_neg, sum_add_distrib]
  congr 1; exact sum_comm

/-- The comparison for one state, two equal systems with a time reversal `Θ`. -/
theorem lowest_state {m ι κ : Type} [Fintype m] [DecidableEq m] [Fintype ι] {Θ : Matrix m m ℂ} (hΘ : Θᴴ * Θ = 1)
    {h : Matrix m m ℂ} (hh : tw Θ h = h) (g ε : ι → ℝ) {O : ι → Matrix m m ℂ} (hε : ∀ i, tw Θ (O i) = (ε i : ℂ) • O i)
    (hO : ∀ i, (O i)ᴴ = O i) (hg : ∀ i, g i * ε i ≤ 0) {X Y : κ → Matrix m m ℂ} (tX : ∀ k, tw Θ (X k) = X k)
    (tY : ∀ k, tw Θ (Y k) = Y k) (hX : ∀ k, (X k)ᴴ = X k) (hY : ∀ k, (Y k)ᴴ = Y k) {ψ : m × m → ℂ} (hψ : ψ ∈ VSec X Y) :
    ∃ M ∈ Sec X Y, ψ = phi Θ M ∧ lowest (H2 h g O) (VSec X X) + lowest (H2 h g O) (VSec Y Y)
      + ∑ i, -(g i * ε i) * (rtr (O i * (M * Mᴴ)) - rtr (O i * (Mᴴ * M))) ^ 2 ≤ 2 * quad (H2 h g O) ψ := by
  obtain ⟨M, rfl⟩ : ∃ M, ψ = phi Θ M := ⟨of (fun i j => ψ (i, j)) * Θ, by
    rw [phi, mul_assoc, mul_eq_one_comm.mp hΘ, mul_one]; rfl⟩
  have hM := (phi_mem hΘ tY M).mp hψ
  refine ⟨M, hM, rfl, ?_⟩
  simp only [lowest, image_eq hΘ hh g ε hε tX, image_eq hΘ hh g ε hε tY]
  rw [quad_H2 hΘ hh g ε hε]
  have a := Emin_le (h := h) (c := fun i => -(g i * ε i)) (O := O) (left_mem hX hM)
  have b := Emin_le (h := h) (c := fun i => -(g i * ε i)) (O := O) (right_mem hY hM)
  have c := en_ineq h (fun i => -(g i * ε i)) O hO (fun i => by linarith [hg i]) M hM.2.2
  simp only [Emin] at a b
  linarith

/-- The comparison for one state of the two layers, before the remainder is estimated. -/
theorem state_core {p : Params Λ} (hp : p.Good) {N₁ N₂ : ℕ} {ψ : Conf Λ × Conf Λ → ℂ} (hψ : ψ ∈ Sector Λ N₁ N₂) :
    ∃ M ∈ Sec (con N₁) (con N₂), ψ = phi Theta M ∧
      energy p N₁ N₁ + energy p N₂ N₂ + (∑ x, -p.W x * dif M (x, none) ^ 2 + ∑ a, ∑ x, p.J x * dif M (x, some a) ^ 2)
        ≤ 2 * quad (Ham p) ψ := by
  rw [Sector_eq] at hψ
  obtain ⟨M, hM, e, h⟩ := lowest_state Theta_unit (tw_layerHam hp) (cConst p) cEps tw_cOp cOp_star (cConst_cEps hp)
    (X := con N₁) (Y := con N₂) (fun _ => num_con_tw N₁) (fun _ => num_con_tw N₂) (fun _ => num_con_star N₁)
    (fun _ => num_con_star N₂) hψ
  refine ⟨M, hM, e, ?_⟩
  rw [← remainder_split, energy, energy, Ham_eq, Sector_eq, Sector_eq]
  exact h

theorem charge_part {p : Params Λ} (hp : p.Good) (hW : ∀ x, p.W x < 0) {N₁ N₂ : ℕ} {M : Matrix (Conf Λ) (Conf Λ) ℂ}
    (hM : M ∈ Sec (con N₁) (con N₂)) : ((N₁ : ℝ) - N₂) ^ 2 / ∑ x, 1 / |p.W x| ≤ ∑ x, -p.W x * dif M (x, none) ^ 2 := by
  have hp' : ({ p with J := fun _ => 0 } : Params Λ).Good := ⟨hp.A_symm, hp.K_symm, hp.V_symm, fun _ => le_rfl, hp.W_nonpos⟩
  have h := charge_gap hp' hW (hM.1 ()) (hM.2.1 ()) hM.2.2
  have e := remainder_split ({ p with J := fun _ => 0 } : Params Λ) (dif M)
  simp only [dif] at e ⊢
  rw [e] at h
  simpa using h

theorem spin_part {p : Params Λ} (hJ : ∀ x, 0 < p.J x) (M : Matrix (Conf Λ) (Conf Λ) ℂ) :
    (∑ a, quad (spinTot a) (phi Theta M) ^ 2) / ∑ x, 1 / p.J x ≤ ∑ a, ∑ x, p.J x * dif M (x, some a) ^ 2 := by
  rw [sum_div]
  exact sum_le_sum fun a _ => by rw [quad_spinTot]; exact cs_div _ _ hJ

/-- **Every state with `N₁` and `N₂` electrons** pays for the charge difference and for the total spin. -/
theorem state_bound {p : Params Λ} (hp : p.Good) (hJ : ∀ x, 0 < p.J x) (hW : ∀ x, p.W x < 0) {N₁ N₂ : ℕ}
    {ψ : Conf Λ × Conf Λ → ℂ} (hψ : ψ ∈ Sector Λ N₁ N₂) :
    energy p N₁ N₁ + energy p N₂ N₂ + ((N₁ : ℝ) - N₂) ^ 2 / ∑ x, 1 / |p.W x| + (∑ a, quad (spinTot a) ψ ^ 2) / ∑ x, 1 / p.J x
      ≤ 2 * quad (Ham p) ψ := by
  obtain ⟨M, hM, rfl, h⟩ := state_core hp hψ
  linarith [charge_part hp hW hM, spin_part hJ M]

/-- The same for `W_x ≤ 0`, without the charge term. -/
theorem state_bound_spin {p : Params Λ} (hp : p.Good) (hJ : ∀ x, 0 < p.J x) {N₁ N₂ : ℕ}
    {ψ : Conf Λ × Conf Λ → ℂ} (hψ : ψ ∈ Sector Λ N₁ N₂) :
    energy p N₁ N₁ + energy p N₂ N₂ + (∑ a, quad (spinTot a) ψ ^ 2) / ∑ x, 1 / p.J x ≤ 2 * quad (Ham p) ψ := by
  obtain ⟨M, hM, rfl, h⟩ := state_core hp hψ
  have : 0 ≤ ∑ x, -p.W x * dif M (x, none) ^ 2 := sum_nonneg fun x _ => mul_nonneg (by linarith [hp.W_nonpos x]) (sq_nonneg _)
  linarith [spin_part hJ M]

/-- **States with `S^z = m`** cost at least `m² / ∑ 1/J_x` more (a multiplet of total spin `S` contains a state with `S^z = S`). -/
theorem spin_gap {p : Params Λ} (hp : p.Good) (hJ : ∀ x, 0 < p.J x) {N₁ N₂ : ℕ} {ψ : Conf Λ × Conf Λ → ℂ}
    (hψ : ψ ∈ Sector Λ N₁ N₂) {m : ℝ} (hm : spinTot 2 *ᵥ ψ = (m : ℂ) • ψ) :
    energy p N₁ N₁ + energy p N₂ N₂ + m ^ 2 / ∑ x, 1 / p.J x ≤ 2 * quad (Ham p) ψ := by
  have h := state_bound_spin hp hJ hψ
  have e : quad (spinTot 2) ψ = m := by
    rw [quad, hm, dotProduct_smul, hψ.2.2, smul_eq_mul, mul_one, Complex.ofReal_re]
  have a : m ^ 2 ≤ ∑ a, quad (spinTot a) ψ ^ 2 := by
    rw [← e]; exact single_le_sum (f := fun a => quad (spinTot a) ψ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ 2)
  have b := div_le_div_of_nonneg_right a (sum_nonneg fun x (_ : x ∈ (univ : Finset Λ)) => (one_div_pos.mpr (hJ x)).le)
  linarith

/-- **In every ground state with equal electron numbers the expectation of the total spin is zero.** -/
theorem ground_state_spin [Nonempty Λ] {p : Params Λ} (hp : p.Good) (hJ : ∀ x, 0 < p.J x) {N : ℕ} {ψ : Conf Λ × Conf Λ → ℂ}
    (hψ : ψ ∈ Sector Λ N N) (h0 : quad (Ham p) ψ = energy p N N) (a : Fin 3) : quad (spinTot a) ψ = 0 := by
  have h := state_bound_spin hp hJ hψ
  have s : 0 < ∑ x, 1 / p.J x := sum_pos (fun x _ => one_div_pos.mpr (hJ x)) univ_nonempty
  have h1 : (∑ a, quad (spinTot a) ψ ^ 2) / ∑ x, 1 / p.J x ≤ 0 := by rw [h0] at h; linarith
  have h2 : ∑ a, quad (spinTot a) ψ ^ 2 ≤ 0 := by
    by_contra c; exact absurd h1 (not_le.mpr (div_pos (not_le.mp c) s))
  have h3 := (single_le_sum (f := fun a => quad (spinTot a) ψ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)).trans h2
  exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h3 (sq_nonneg _))

/-- **The same bound for every state without double occupancy** (`t-J` layers). -/
theorem state_boundTJ {p : Params Λ} (hp : p.Good) (hJ : ∀ x, 0 < p.J x) (hW : ∀ x, p.W x < 0) {N₁ N₂ : ℕ}
    {ψ : Conf Λ × Conf Λ → ℂ} (hψ : ψ ∈ SectorTJ Λ N₁ N₂) :
    energyTJ p N₁ N₁ + energyTJ p N₂ N₂ + ((N₁ : ℝ) - N₂) ^ 2 / ∑ x, 1 / |p.W x|
      + (∑ a, quad (spinTot a) ψ ^ 2) / ∑ x, 1 / p.J x ≤ 2 * quad (Ham p) ψ := by
  rw [SectorTJ_eq] at hψ
  obtain ⟨M, hM, rfl, h⟩ := lowest_state Theta_unit (tw_layerHam hp) (cConst p) cEps tw_cOp cOp_star (cConst_cEps hp)
    (X := conTJ N₁) (Y := conTJ N₂) (conTJ_tw N₁) (conTJ_tw N₂) (conTJ_star N₁) (conTJ_star N₂) hψ
  have hM' : M ∈ Sec (con N₁) (con N₂) := ⟨fun _ => hM.1 none, fun _ => hM.2.1 none, hM.2.2⟩
  have h' : energyTJ p N₁ N₁ + energyTJ p N₂ N₂
      + (∑ x, -p.W x * dif M (x, none) ^ 2 + ∑ a, ∑ x, p.J x * dif M (x, some a) ^ 2) ≤ 2 * quad (Ham p) (phi Theta M) := by
    rw [← remainder_split, energyTJ, energyTJ, Ham_eq, SectorTJ_eq, SectorTJ_eq]
    exact h
  linarith [charge_part hp hW hM', spin_part hJ M]

end Bilayer

#print axioms Bilayer.state_bound
#print axioms Bilayer.state_bound_spin
#print axioms Bilayer.spin_gap
#print axioms Bilayer.state_boundTJ
#print axioms Bilayer.ground_state_spin
