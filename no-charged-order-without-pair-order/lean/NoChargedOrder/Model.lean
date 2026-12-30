/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoChargedOrder.Mirror
import NoChargedOrder.Gate
import NoChargedOrder.Trotter

/-!
# The attractive Hubbard model and its equilibrium state

`Ham A U J` is the Hamiltonian on the whole Fock space.  `rho_limit`: the Boltzmann operator is a limit of products of hopping
factors and gates `1 + κ b*_x b_y`.  Consequences: `rho_mp` (positivity under the exchange of the spins), `trace_rho_pos`,
`trace_unbalanced` (conservation of the number of up electrons).
-/

open Matrix Finset NormedSpace Filter Topology
open scoped ComplexConjugate Kronecker ComplexOrder Matrix.Norms.Operator

namespace NoChargedOrder

variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

/-- `b_x = c_{x↓} c_{x↑}`: the on-site pair at `x` is annihilated. -/
def b (x : Λ) : Matrix (Conf Λ) (Conf Λ) ℂ := cE x .dn * cE x .up

/-- `n_{xσ} = c*_{xσ} c_{xσ}`: the number of electrons with spin `σ` at `x`. -/
def num (x : Λ) (s : Spin) : Matrix (Conf Λ) (Conf Λ) ℂ := (cE x s)ᴴ * cE x s

/-- **The Hamiltonian** `∑_{x,y} (A_xy c*_{x↑} c_{y↑} + conj A_xy c*_{x↓} c_{y↓}) - ∑_x U_x n_{x↑} n_{x↓} - ∑_{x≠y} J_xy b*_x b_y`.
The off-diagonal part of `A` is the hopping; the diagonal contains the chemical potential and any site energies. -/
def Ham (A : Matrix Λ Λ ℂ) (U : Λ → ℝ) (J : Λ → Λ → ℝ) : Matrix (Conf Λ) (Conf Λ) ℂ :=
  ∑ x, ∑ y, (A x y • ((cE x .up)ᴴ * cE y .up) + conj (A x y) • ((cE x .dn)ᴴ * cE y .dn))
    - ∑ x, (U x : ℂ) • (num x .up * num x .dn) - ∑ x, ∑ y, if x = y then 0 else (J x y : ℂ) • ((b x)ᴴ * b y)

/-- `exp (-β H)`. -/
noncomputable def rho (β : ℝ) (A : Matrix Λ Λ ℂ) (U : Λ → ℝ) (J : Λ → Λ → ℝ) : Matrix (Conf Λ) (Conf Λ) ℂ :=
  exp (-((β : ℂ) • Ham A U J))

/-- The assumptions on the couplings: `A` Hermitian, attraction `U_x ≥ 0`, pair hopping `J_xy = J_yx ≥ 0`. -/
structure Attractive (A : Matrix Λ Λ ℂ) (U : Λ → ℝ) (J : Λ → Λ → ℝ) : Prop where
  herm : A.IsHermitian
  U_nonneg : ∀ x, 0 ≤ U x
  J_nonneg : ∀ x y, 0 ≤ J x y
  J_symm : ∀ x y, J x y = J y x

omit [LinearOrder Λ] [Fintype Λ] in
theorem coe_smul_mat {m : Type} (t : ℝ) (M : Matrix m m ℂ) : (t : ℂ) • M = t • M := by ext i j; simp

omit [Fintype Λ] in
theorem pc_dE [Fintype Λ] (x : Λ) : pc dE x = (b x)ᴴ := by rw [pc, dE, dE, b, conjTranspose_mul]

theorem pa_cE (x : Λ) : pa cE x = b x := rfl

/-- The strength of the gate for `(x, y)`. -/
def cpl (U : Λ → ℝ) (J : Λ → Λ → ℝ) (p : Λ × Λ) : ℝ := if p.1 = p.2 then U p.1 else J p.1 p.2

theorem num_num (x : Λ) : num x .up * num x .dn = (b x)ᴴ * b x := by
  have h1 : cE x .up * dE x .dn = -(dE x .dn * cE x .up) := by
    have := car.cd x .up x .dn; rw [if_neg (by simp)] at this; exact eq_neg_of_add_eq_zero_left this
  have h2 : cE x .up * cE x .dn = -(cE x .dn * cE x .up) := eq_neg_of_add_eq_zero_left (car.cc x .up x .dn)
  rw [← pc_dE, pc, b, num, num, ← dE, ← dE]
  calc dE x .up * cE x .up * (dE x .dn * cE x .dn) = dE x .up * (cE x .up * dE x .dn) * cE x .dn := by simp only [mul_assoc]
    _ = -(dE x .up * dE x .dn * (cE x .up * cE x .dn)) := by rw [h1]; simp only [mul_neg, neg_mul, mul_assoc]
    _ = _ := by rw [h2]; simp only [mul_neg, neg_neg, mul_assoc]

theorem Ham_eq (A : Matrix Λ Λ ℂ) (U : Λ → ℝ) (J : Λ → Λ → ℝ) :
    Ham A U J = kin cE dE A - ∑ p : Λ × Λ, (cpl U J p : ℂ) • (pc dE p.1 * pa cE p.2) := by
  rw [Ham, sub_sub, Fintype.sum_prod_type]
  congr 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [num_num, ← add_sum_erase _ _ (mem_univ x), ← add_sum_erase _ _ (mem_univ x), if_pos rfl, zero_add]
  congr 1
  · simp [cpl, pc_dE, pa_cE]
  · refine sum_congr rfl fun y hy => ?_
    have : x ≠ y := (ne_of_mem_erase hy).symm
    simp [cpl, pc_dE, pa_cE, this]

/-! ### The hopping factor -/

/-- The hopping of one kind of fermions. -/
def K1 (A : Matrix Λ Λ ℂ) : Matrix (Finset Λ) (Finset Λ) ℂ := ∑ x, ∑ y, A x y • (fc x * fa y)

theorem K1_conj (A : Matrix Λ Λ ℂ) : (K1 A).map conj = ∑ x, ∑ y, conj (A x y) • (fc x * fa y) := by
  have h : ∀ x y : Λ, (fc x * fa y).map conj = fc x * fa y := fun x y => by rw [Matrix.map_mul, fc_real, fa_real]
  ext i j
  simp only [K1, map_apply, Matrix.sum_apply, Matrix.smul_apply, map_sum, smul_eq_mul, map_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  congr 1
  exact congrFun (congrFun (h x y) i) j

theorem kin_kron (A : Matrix Λ Λ ℂ) : kin cE dE A = K1 A ⊗ₖ 1 + 1 ⊗ₖ (K1 A).map conj := by
  rw [K1_conj, K1, kin]
  have e1 : ∀ x y : Λ, dE x .up * cE y .up = (fc x * fa y) ⊗ₖ (1 : Matrix (Finset Λ) (Finset Λ) ℂ) := fun x y => by
    rw [dE_up, cE, ← mul_kronecker_mul, one_mul]
  have e2 : ∀ x y : Λ, dE x .dn * cE y .dn = (1 : Matrix (Finset Λ) (Finset Λ) ℂ) ⊗ₖ (fc x * fa y) := fun x y => by
    rw [dE_dn, cE, ← mul_kronecker_mul, par_sq]
  simp only [e1, e2, sum_add_distrib]
  congr 1
  · ext i j; simp [kroneckerMap_apply, Matrix.sum_apply, sum_mul, mul_assoc]
  · ext i j; simp [kroneckerMap_apply, Matrix.sum_apply, mul_sum, mul_left_comm]

section Kron
variable {m : Type} [Fintype m] [DecidableEq m]

/-- `X ↦ X ⊗ 1`. -/
def kl : Matrix m m ℂ →ₐ[ℂ] Matrix (m × m) (m × m) ℂ :=
  AlgHom.ofLinearMap { toFun := fun X => X ⊗ₖ 1, map_add' := fun X Y => add_kronecker X Y 1, map_smul' := fun r X => smul_kronecker r X 1 }
    one_kronecker_one (fun X Y => by simp [← mul_kronecker_mul])

/-- `X ↦ 1 ⊗ X`. -/
def kr : Matrix m m ℂ →ₐ[ℂ] Matrix (m × m) (m × m) ℂ :=
  AlgHom.ofLinearMap { toFun := fun X => 1 ⊗ₖ X, map_add' := fun X Y => kronecker_add 1 X Y, map_smul' := fun r X => kronecker_smul r 1 X }
    one_kronecker_one (fun X Y => by simp [← mul_kronecker_mul])

theorem exp_kl (X : Matrix m m ℂ) : exp (X ⊗ₖ (1 : Matrix m m ℂ)) = exp X ⊗ₖ 1 :=
  (map_exp (kl (m := m)) (kl (m := m)).toLinearMap.continuous_of_finiteDimensional X).symm

theorem exp_kr (X : Matrix m m ℂ) : exp ((1 : Matrix m m ℂ) ⊗ₖ X) = 1 ⊗ₖ exp X :=
  (map_exp (kr (m := m)) (kr (m := m)).toLinearMap.continuous_of_finiteDimensional X).symm

theorem exp_conj (X : Matrix m m ℂ) : exp (X.map conj) = (exp X).map conj := by
  have e : ∀ Y : Matrix m m ℂ, Y.map conj = Yᴴᵀ := fun Y => by ext; simp [conjTranspose_apply]
  rw [e, e, Matrix.exp_transpose, Matrix.exp_conjTranspose]

end Kron

theorem kin_mir (A : Matrix Λ Λ ℂ) (t : ℝ) : Mir (exp (-((t : ℂ) • kin cE dE A))) := by
  have e : -((t : ℂ) • kin cE dE A) = (-((t : ℂ) • K1 A)) ⊗ₖ 1 + 1 ⊗ₖ (-((t : ℂ) • K1 A)).map conj := by
    rw [kin_kron]
    ext i j
    simp [kroneckerMap_apply]
    ring
  have hc : Commute ((-((t : ℂ) • K1 A)) ⊗ₖ (1 : Matrix (Finset Λ) (Finset Λ) ℂ)) (1 ⊗ₖ (-((t : ℂ) • K1 A)).map conj) := by
    change _ * _ = _ * _
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]; simp
  rw [e, Matrix.exp_add_of_commute _ _ hc, exp_kl, exp_kr, ← mul_kronecker_mul, one_mul, mul_one, exp_conj]
  exact Mir.single _

/-! ### The limit -/

/-- All pairs of sites, in some order. -/
noncomputable def allPairs (Λ : Type) [Fintype Λ] : List (Λ × Λ) := (univ : Finset (Λ × Λ)).toList

/-- One slice of imaginary time, with sources of strength `e` in the gates. -/
noncomputable def slice (A : Matrix Λ Λ ℂ) (U : Λ → ℝ) (J : Λ → Λ → ℝ) (e t : ℝ) : Matrix (Conf Λ) (Conf Λ) ℂ :=
  exp (-((t : ℂ) • kin cE dE A)) *
    ((allPairs Λ).map fun p => gate cE dE (fun _ => (e : ℂ)) (fun _ => (e : ℂ)) (t * cpl U J p) p.1 p.2).prod

theorem gate_zero (κ : ℝ) (x y : Λ) : gate cE dE (fun _ => ((0 : ℝ) : ℂ)) (fun _ => ((0 : ℝ) : ℂ)) κ x y
    = 1 + (κ : ℂ) • (pc dE x * pa cE y) := by
  have h1 : cre (dE : Λ → _) (fun _ => ((0 : ℝ) : ℂ)) = 0 := by simp [cre, lin_apply]
  have h2 : ann (cE : Λ → _) (fun _ => ((0 : ℝ) : ℂ)) = 0 := by simp [ann, lin_apply]
  rw [gate, h1, h2, exp_zero, one_mul, mul_one]

theorem slice_curve (A : Matrix Λ Λ ℂ) (U : Λ → ℝ) (J : Λ → Λ → ℝ) : Curve (slice A U J 0) (-Ham A U J) := by
  have h1 : Curve (fun t : ℝ => exp (-((t : ℂ) • kin cE dE A))) (-kin (Λ := Λ) cE dE A) := by
    have e : (fun t : ℝ => exp (-((t : ℂ) • kin (Λ := Λ) cE dE A))) = fun t : ℝ => exp (t • (-kin (Λ := Λ) cE dE A)) := by
      funext t; rw [coe_smul_mat, smul_neg]
    rw [e]
    exact ⟨by simp, hasDerivAt_exp_smul_zero _⟩
  have h2 := Curve.list (allPairs Λ) (fun p (t : ℝ) => gate cE dE (fun _ => ((0 : ℝ) : ℂ)) (fun _ => ((0 : ℝ) : ℂ)) (t * cpl U J p) p.1 p.2)
    (fun p => (cpl U J p : ℂ) • (pc dE p.1 * pa cE p.2)) (fun p => by
      have := Curve.linear ((cpl U J p : ℂ) • (pc (Λ := Λ) dE p.1 * pa cE p.2))
      convert this using 2 with t
      rw [gate_zero, ← coe_smul_mat, smul_smul, Complex.ofReal_mul])
  have h3 := h1.mul h2
  have e : -Ham A U J = -kin cE dE A + ((allPairs Λ).map fun p => (cpl U J p : ℂ) • (pc dE p.1 * pa cE p.2)).sum := by
    rw [Ham_eq, neg_sub, sub_eq_add_neg, add_comm, allPairs, ← List.sum_toFinset _ (nodup_toList _), toList_toFinset]
  rw [e]
  exact h3

theorem rho_limit (β : ℝ) (hβ : 0 < β) (A : Matrix Λ Λ ℂ) (U : Λ → ℝ) (J : Λ → Λ → ℝ) :
    Tendsto (fun N : ℕ => slice A U J 0 (β / ((N : ℝ) + 1)) ^ (N + 1)) atTop (𝓝 (rho β A U J)) := by
  have hδ : Tendsto (fun N : ℕ => β / ((N : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul β
    rw [mul_zero] at this
    exact this.congr fun N => by rw [mul_one_div]
  have h := chernoff (slice_curve A U J).1 (slice_curve A U J).2 (δ := fun N : ℕ => β / ((N : ℝ) + 1)) (fun N => by positivity) hδ
    (a := fun N => N + 1) (s := β) (by
      refine tendsto_const_nhds.congr fun N => ?_
      have : ((N : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp)
  rw [rho, coe_smul_mat, ← smul_neg]
  exact h

section State
variable {A : Matrix Λ Λ ℂ} {U : Λ → ℝ} {J : Λ → Λ → ℝ} (h : Attractive A U J) {β : ℝ} (hβ : 0 < β)

include h in
theorem cpl_nonneg (p : Λ × Λ) : 0 ≤ cpl U J p := by
  unfold cpl; split_ifs
  · exact h.U_nonneg _
  · exact h.J_nonneg _ _

theorem pcpa_eq (x y : Λ) : pc dE x * pa cE y = (fc x * fa y) ⊗ₖ (fc x * fa y) := by
  have := word_eq [(x, true), (y, false)] rfl
  simpa [w1, w2] using this

include h in
theorem slice_mir (t : ℝ) (ht : 0 ≤ t) : Mir (slice A U J 0 t) := by
  refine (kin_mir A t).mul (Mir.list _ _ fun p => ?_)
  rw [gate_zero, pcpa_eq]
  exact Mir.gate _ (by rw [Matrix.map_mul, fc_real, fa_real]) _ (mul_nonneg ht (cpl_nonneg h p))

include h hβ in
theorem rho_mp : MP (rho β A U J) :=
  MP.lim (Eventually.of_forall fun N => ((slice_mir h _ (by positivity)).pow _).mp) (rho_limit β hβ A U J)

include h in
theorem Ham_herm : (Ham A U J).IsHermitian := by
  have hA := h.herm
  rw [IsHermitian, Ham_eq, conjTranspose_sub]
  congr 1
  · rw [kin, conjTranspose_sum]
    simp only [conjTranspose_sum, conjTranspose_add, conjTranspose_smul, conjTranspose_mul, dE, conjTranspose_conjTranspose]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have h1 : star (A y x) = A x y := by have := congrFun (congrFun hA x) y; simpa [conjTranspose_apply] using this
    have h2 : conj (A x y) = A y x := by rw [← h1]; simp
    have h3 : star (conj (A y x)) = conj (A x y) := by rw [h2]; simp
    rw [h1, h3]
  · rw [conjTranspose_sum, Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [conjTranspose_smul, conjTranspose_mul, pc_dE, pa_cE, conjTranspose_conjTranspose]
    have : cpl U J (y, x) = cpl U J (x, y) := by
      unfold cpl
      by_cases hxy : x = y
      · subst hxy; rfl
      · simp [hxy, Ne.symm hxy, h.J_symm]
    rw [this]; simp

include h hβ in
theorem trace_rho_pos : 0 < trace (rho β A U J) := by
  have h0 := (rho_mp h hβ 1 1 (Matrix.map_one _ (map_zero _) (map_one _)) (Matrix.map_one _ (map_zero _) (map_one _))).1
  rw [one_kronecker_one, mul_one] at h0
  refine lt_of_le_of_ne h0 fun h1 => ?_
  set E := exp (-(((β / 2 : ℝ) : ℂ) • Ham A U J)) with hE
  have hEh : Eᴴ = E := by
    rw [hE, ← Matrix.exp_conjTranspose, conjTranspose_neg, conjTranspose_smul, Ham_herm h]; simp
  have e : rho β A U J = Eᴴ * E := by
    rw [hEh, hE, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), rho, ← neg_add, ← add_smul]
    congr 3; push_cast; ring
  rw [e] at h1
  have h2 : E = 0 := trace_conjTranspose_mul_self_eq_zero_iff.1 h1.symm
  have h3 := exp_mul_exp_neg (-(((β / 2 : ℝ) : ℂ) • Ham A U J))
  rw [← hE, h2, zero_mul] at h3
  exact zero_ne_one h3

/-! ### Conservation of the number of up electrons -/

/-- `2^(number of up electrons)`. -/
def Gn : Matrix (Conf Λ) (Conf Λ) ℂ := diagonal fun S => 2 ^ S.1.card

theorem Gn_kron : (Gn : Matrix (Conf Λ) (Conf Λ) ℂ) = (diagonal fun S : Finset Λ => (2 : ℂ) ^ S.card) ⊗ₖ 1 := by
  rw [Gn, ← diagonal_one, diagonal_kronecker_diagonal]; simp

theorem Gn_fa (x : Λ) : (2 : ℂ) • ((diagonal fun S : Finset Λ => (2 : ℂ) ^ S.card) * fa x) = fa x * diagonal fun S : Finset Λ => (2 : ℂ) ^ S.card := by
  ext S T
  rw [Matrix.smul_apply, diagonal_mul, mul_diagonal, fa, of_apply]
  split_ifs with h
  · obtain ⟨h1, rfl⟩ := h
    rw [← card_erase_add_one h1, pow_succ, smul_eq_mul]; ring
  · simp

theorem Gn_fc (x : Λ) : (diagonal fun S : Finset Λ => (2 : ℂ) ^ S.card) * fc x = (2 : ℂ) • (fc x * diagonal fun S : Finset Λ => (2 : ℂ) ^ S.card) := by
  ext S T
  rw [Matrix.smul_apply, diagonal_mul, mul_diagonal, fc, of_apply]
  split_ifs with h
  · obtain ⟨h1, rfl⟩ := h
    rw [card_insert_of_notMem h1, pow_succ, smul_eq_mul]; ring
  · simp

theorem Gn_pa (x : Λ) : Gn * pa cE x = (2⁻¹ : ℂ) • (pa cE x * Gn) := by
  have h := Gn_fa x
  have hp : (diagonal fun S : Finset Λ => (2 : ℂ) ^ S.card) * par = par * diagonal fun S : Finset Λ => (2 : ℂ) ^ S.card := by
    rw [par, diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; ext; ring
  rw [Gn_kron, pa_eq, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_assoc, hp, mul_assoc, mul_assoc, ← h, mul_smul_comm, smul_kronecker,
    smul_smul, one_mul, mul_one]
  norm_num

theorem Gn_pc (x : Λ) : Gn * pc dE x = (2 : ℂ) • (pc dE x * Gn) := by
  have h := Gn_fc x
  have hp : (diagonal fun S : Finset Λ => (2 : ℂ) ^ S.card) * par = par * diagonal fun S : Finset Λ => (2 : ℂ) ^ S.card := by
    rw [par, diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; ext; ring
  rw [Gn_kron, pc_eq, mul_neg, neg_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_assoc, hp, mul_assoc, mul_assoc, h, mul_smul_comm,
    smul_kronecker, one_mul, mul_one, smul_neg]

theorem Gn_kin (A : Matrix Λ Λ ℂ) : Commute Gn (kin cE dE A) := by
  have h1 : ∀ x y : Λ, (diagonal fun S : Finset Λ => (2 : ℂ) ^ S.card) * (fc x * fa y) = (fc x * fa y) * diagonal fun S : Finset Λ => (2 : ℂ) ^ S.card := by
    intro x y
    rw [← mul_assoc, Gn_fc, smul_mul_assoc, mul_assoc, ← mul_smul_comm, Gn_fa, mul_assoc]
  have h2 : (diagonal fun S : Finset Λ => (2 : ℂ) ^ S.card) * K1 A = K1 A * diagonal fun S : Finset Λ => (2 : ℂ) ^ S.card := by
    simp only [K1, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, h1]
  change _ * _ = _ * _
  rw [Gn_kron, kin_kron, mul_add, add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, h2]
  simp

theorem Gn_rho (β : ℝ) (A : Matrix Λ Λ ℂ) (U : Λ → ℝ) (J : Λ → Λ → ℝ) : Commute Gn (rho β A U J) := by
  have h1 : Commute Gn (Ham A U J) := by
    rw [Ham_eq]
    refine (Gn_kin A).sub_right (Commute.sum_right _ _ _ fun p _ => Commute.smul_right ?_ _)
    change _ * _ = _ * _
    rw [← mul_assoc, Gn_pc, smul_mul_assoc, mul_assoc, Gn_pa, mul_smul_comm, smul_smul, mul_assoc]
    norm_num
  exact ((h1.smul_right _).neg_right).exp_right

theorem Gn_word (l : Word Λ) : Gn * w2 l = ((2 : ℂ) ^ nc l * (2⁻¹ : ℂ) ^ na l) • (w2 l * Gn) := by
  induction l with
  | nil => simp [w2, nc, na]
  | cons p l ih =>
    have h1 : nc (p :: l) = (if p.2 then 1 else 0) + nc l := by simp [nc]
    have h2 : na (p :: l) = (if p.2 then 0 else 1) + na l := by simp [na]
    rw [w2, List.map_cons, List.prod_cons, ← w2, ← mul_assoc, h1, h2]
    split_ifs
    · rw [Gn_pc, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul, mul_assoc]; congr 1; ring
    · rw [Gn_pa, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul, mul_assoc]; congr 1; ring

/-- An operator that multiplies `2^(N↑)` by a factor other than one has expectation zero. -/
theorem trace_scale {ρ : Matrix (Conf Λ) (Conf Λ) ℂ} (hc : Commute Gn ρ) (Z : Matrix (Conf Λ) (Conf Λ) ℂ) (r : ℂ) (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    (hZ : Gn * Z = r • (Z * Gn)) : trace (ρ * Z) = 0 := by
  have hG : (Gn : Matrix (Conf Λ) (Conf Λ) ℂ) * diagonal (fun S => (2⁻¹ : ℂ) ^ S.1.card) = 1 := by
    rw [Gn, diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext S; rw [← mul_pow]; norm_num
  set G' : Matrix (Conf Λ) (Conf Λ) ℂ := diagonal (fun S => (2⁻¹ : ℂ) ^ S.1.card)
  have e : trace (ρ * Z) = r⁻¹ * trace (ρ * Z) := by
    calc trace (ρ * Z) = trace (ρ * Z * (Gn * G')) := by rw [hG, mul_one]
      _ = trace (G' * (ρ * Z * Gn)) := by rw [← mul_assoc, trace_mul_comm]
      _ = r⁻¹ * trace (G' * (Gn * (ρ * Z))) := by
          have h1 : Z * Gn = r⁻¹ • (Gn * Z) := by rw [hZ, smul_smul, inv_mul_cancel₀ hr0, one_smul]
          rw [mul_assoc (ρ), h1, mul_smul_comm, mul_smul_comm, trace_smul, smul_eq_mul, ← mul_assoc (ρ), ← hc.eq,
            mul_assoc]
      _ = r⁻¹ * trace (ρ * Z) := by rw [← mul_assoc, mul_eq_one_comm.1 hG, one_mul]
  have hr2 : r⁻¹ ≠ 1 := fun h1 => hr1 (by rw [← inv_inv r, h1, inv_one])
  have h4 : (1 - r⁻¹) * trace (ρ * Z) = 0 := by rw [sub_mul, one_mul, ← e, sub_self]
  exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 (Ne.symm hr2))

theorem two_pow_ne (a c : ℕ) (h : a ≠ c) : (2 : ℂ) ^ a * (2⁻¹ : ℂ) ^ c ≠ 1 := by
  intro h2
  have h3 : (2 : ℂ) ^ a = (2 : ℂ) ^ c := by rw [inv_pow, mul_inv_eq_one₀ (by positivity)] at h2; exact h2
  exact h (Nat.pow_right_injective le_rfl (by exact_mod_cast h3))

/-- The state conserves the number of electrons. -/
theorem trace_unbalanced {ρ : Matrix (Conf Λ) (Conf Λ) ℂ} (hc : Commute Gn ρ) (l : Word Λ) (hl : nc l ≠ na l) :
    trace (ρ * w2 l) = 0 :=
  trace_scale hc _ _ (by positivity) (two_pow_ne _ _ hl) (Gn_word l)

end State

end NoChargedOrder
