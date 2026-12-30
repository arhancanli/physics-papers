/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoHallState.Fock

/-!
# Slow rotations of the spin (the argument of Mermin and Wagner for a finite system)

`H = ∑ t_xy c*_x c_y + F + ∑ m_xy c*_x σ³ c_y`, where `F` commutes with every operator `∑ ψ_x c*_x σ² c_x`.
`rotation_bound`: if `ψ_u = ψ_v = 1`, then
`|⟨c*_u σ³ c_v⟩|² ≤ 2 β (∑ |t_xy| (ψ_x - ψ_y)² + ∑ |m_xy| (ψ_x + ψ_y)²)`.
(The paper compares entropies; here Bogoliubov's inequality is used instead: shorter, with the same dependence on the profile `ψ`.)
`source_bound`: the source `m` raises `log Tr e^(-βH)` by at most `β ∑ |m_uv| √(2 β δ)`.
-/

open Matrix Finset
open NormedSpace (exp)
open scoped ComplexConjugate ComplexOrder Kronecker Matrix.Norms.L2Operator

namespace NoHallState

/-- Pauli's matrices. -/
def σ1 : Matrix Spin Spin ℂ := of fun s t => match s, t with | .up, .dn => 1 | .dn, .up => 1 | _, _ => 0
def σ2 : Matrix Spin Spin ℂ := of fun s t => match s, t with | .up, .dn => -Complex.I | .dn, .up => Complex.I | _, _ => 0
def σ3 : Matrix Spin Spin ℂ := of fun s t => match s, t with | .up, .up => 1 | .dn, .dn => -1 | _, _ => 0

theorem mul_spin (A B : Matrix Spin Spin ℂ) (s t : Spin) : (A * B) s t = A s .up * B .up t + A s .dn * B .dn t := by
  rw [Matrix.mul_apply, sum_spin]

theorem σ22 : σ2 * σ2 = 1 := by ext s t; rw [mul_spin]; cases s <;> cases t <;> simp [σ2]
theorem σ21 : σ2 * σ1 = (-Complex.I) • σ3 := by ext s t; rw [mul_spin]; cases s <;> cases t <;> simp [σ1, σ2, σ3]
theorem σ12 : σ1 * σ2 = Complex.I • σ3 := by ext s t; rw [mul_spin]; cases s <;> cases t <;> simp [σ1, σ2, σ3]
theorem σ32 : σ3 * σ2 = (-Complex.I) • σ1 := by ext s t; rw [mul_spin]; cases s <;> cases t <;> simp [σ1, σ2, σ3]
theorem σ23 : σ2 * σ3 = Complex.I • σ1 := by ext s t; rw [mul_spin]; cases s <;> cases t <;> simp [σ1, σ2, σ3]
theorem σ1h : σ1ᴴ = σ1 := by ext s t; cases s <;> cases t <;> simp [σ1, conjTranspose_apply]
theorem σ2h : σ2ᴴ = σ2 := by ext s t; cases s <;> cases t <;> simp [σ2, conjTranspose_apply]
theorem σ3h : σ3ᴴ = σ3 := by ext s t; cases s <;> cases t <;> simp [σ3, conjTranspose_apply]

variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

/-- `∑ M_{xs,yt} c*_{xs} c_{yt}` for the electrons. -/
def Q (M : Matrix (Λ × Spin) (Λ × Spin) ℂ) : Matrix (Conf Λ) (Conf Λ) ℂ := dG (fun i : Λ × Spin => cE i.1 i.2) M

theorem Q_add (M N : Matrix (Λ × Spin) (Λ × Spin) ℂ) : Q (M + N) = Q M + Q N := dG_add _ _ _
theorem Q_smul (r : ℂ) (M : Matrix (Λ × Spin) (Λ × Spin) ℂ) : Q (r • M) = r • Q M := dG_smul _ _ _
theorem Q_comm (M N : Matrix (Λ × Spin) (Λ × Spin) ℂ) : Q M * Q N - Q N * Q M = Q (M * N - N * M) := dG_comm car M N
theorem Q_herm {M : Matrix (Λ × Spin) (Λ × Spin) ℂ} (h : M.IsHermitian) : (Q M).IsHermitian := dG_herm _ h
theorem norm_Q_le (M : Matrix (Λ × Spin) (Λ × Spin) ℂ) : ‖Q M‖ ≤ ∑ i, ∑ j, ‖M i j‖ := norm_dG_le car M

omit [LinearOrder Λ] [Fintype Λ] in
theorem kron_herm {t : Matrix Λ Λ ℂ} {s : Matrix Spin Spin ℂ} (ht : t.IsHermitian) (hs : sᴴ = s) : (t ⊗ₖ s).IsHermitian := by
  rw [IsHermitian, conjTranspose_kronecker, ht.eq, hs]

omit [LinearOrder Λ] in
theorem norm_kron_sum (t : Matrix Λ Λ ℂ) (s : Matrix Spin Spin ℂ) :
    ∑ i, ∑ j, ‖(t ⊗ₖ s) i j‖ = (∑ x, ∑ y, ‖t x y‖) * (∑ a, ∑ b, ‖s a b‖) := by
  simp only [Fintype.sum_prod_type, kroneckerMap_apply, norm_mul, sum_mul_sum]

theorem norm_Q_one (t : Matrix Λ Λ ℂ) : ‖Q (t ⊗ₖ (1 : Matrix Spin Spin ℂ))‖ ≤ 2 * ∑ x, ∑ y, ‖t x y‖ := by
  refine (norm_Q_le _).trans (le_of_eq ?_)
  rw [norm_kron_sum, mul_comm]; congr 1; simp [sum_spin]; norm_num

theorem norm_Q_σ1 (t : Matrix Λ Λ ℂ) : ‖Q (t ⊗ₖ σ1)‖ ≤ 2 * ∑ x, ∑ y, ‖t x y‖ := by
  refine (norm_Q_le _).trans (le_of_eq ?_)
  rw [norm_kron_sum, mul_comm]; congr 1; simp [sum_spin, σ1]; norm_num

theorem norm_Q_σ3 (t : Matrix Λ Λ ℂ) : ‖Q (t ⊗ₖ σ3)‖ ≤ 2 * ∑ x, ∑ y, ‖t x y‖ := by
  refine (norm_Q_le _).trans (le_of_eq ?_)
  rw [norm_kron_sum, mul_comm]; congr 1; simp [sum_spin, σ3]; norm_num

/-- The generator of the slow rotation. -/
def rot (ψ : Λ → ℝ) : Matrix (Conf Λ) (Conf Λ) ℂ := Q (diagonal (fun x => (ψ x : ℂ)) ⊗ₖ σ2)

theorem rot_herm (ψ : Λ → ℝ) : (rot ψ)ᴴ = rot ψ := by
  refine (Q_herm (kron_herm ?_ σ2h)).eq
  rw [IsHermitian, diagonal_conjTranspose]; congr 1; ext x; simp

/-- `∑ s_ab c*_{xa} c_{yb}`. -/
def bil (x y : Λ) (s : Matrix Spin Spin ℂ) : Matrix (Conf Λ) (Conf Λ) ℂ := ∑ a, ∑ b, s a b • ((cE x a)ᴴ * cE y b)

theorem Q_kron (m : Matrix Λ Λ ℂ) (s : Matrix Spin Spin ℂ) : Q (m ⊗ₖ s) = ∑ x, ∑ y, m x y • bil x y s := by
  simp only [Q, dG, bil, Fintype.sum_prod_type, kroneckerMap_apply, smul_sum, smul_smul]
  exact sum_congr rfl fun x _ => sum_comm

theorem Q_single (u v : Λ) (s : Matrix Spin Spin ℂ) : Q (single u v (1 : ℂ) ⊗ₖ s) = bil u v s := by
  rw [Q_kron, sum_eq_single u, sum_eq_single v]
  · simp
  · intro y _ hy; rw [single_apply_of_ne _ _ _ _ _ (by tauto), zero_smul]
  · simp
  · intro x _ hx; exact sum_eq_zero fun y _ => by rw [single_apply_of_ne _ _ _ _ _ (by tauto), zero_smul]
  · simp

omit [LinearOrder Λ] in
theorem kron_diag [DecidableEq Λ] (t : Matrix Λ Λ ℂ) (d : Λ → ℂ) (s r : Matrix Spin Spin ℂ) :
    (t ⊗ₖ s) * (diagonal d ⊗ₖ r) = (of fun x y => t x y * d y) ⊗ₖ (s * r) := by
  rw [← mul_kronecker_mul]; congr 1; ext x y; rw [mul_diagonal, of_apply]

omit [LinearOrder Λ] in
theorem diag_kron [DecidableEq Λ] (t : Matrix Λ Λ ℂ) (d : Λ → ℂ) (s r : Matrix Spin Spin ℂ) :
    (diagonal d ⊗ₖ r) * (t ⊗ₖ s) = (of fun x y => d x * t x y) ⊗ₖ (r * s) := by
  rw [← mul_kronecker_mul]; congr 1; ext x y; rw [diagonal_mul, of_apply]

/-- The double commutator with the hopping. -/
theorem comm_hop (t : Matrix Λ Λ ℂ) (ψ : Λ → ℝ) :
    (Q (t ⊗ₖ 1) * rot ψ - rot ψ * Q (t ⊗ₖ 1)) * rot ψ - rot ψ * (Q (t ⊗ₖ 1) * rot ψ - rot ψ * Q (t ⊗ₖ 1))
      = Q ((of fun x y => t x y * ((ψ x - ψ y) ^ 2 : ℝ)) ⊗ₖ (1 : Matrix Spin Spin ℂ)) := by
  rw [rot, Q_comm, Q_comm]
  congr 1
  rw [kron_diag, diag_kron, Matrix.sub_mul, Matrix.mul_sub, kron_diag, kron_diag, diag_kron, diag_kron, Matrix.mul_one, Matrix.one_mul, σ22]
  ext ⟨x, a⟩ ⟨y, b⟩
  simp only [Matrix.sub_apply, kroneckerMap_apply, of_apply]; push_cast; ring

/-- The double commutator with the source. -/
theorem comm_src (m : Matrix Λ Λ ℂ) (ψ : Λ → ℝ) :
    (Q (m ⊗ₖ σ3) * rot ψ - rot ψ * Q (m ⊗ₖ σ3)) * rot ψ - rot ψ * (Q (m ⊗ₖ σ3) * rot ψ - rot ψ * Q (m ⊗ₖ σ3))
      = Q ((of fun x y => m x y * ((ψ x + ψ y) ^ 2 : ℝ)) ⊗ₖ σ3) := by
  rw [rot, Q_comm, Q_comm]
  congr 1
  have e1 : σ3 * σ2 * σ2 = σ3 := by rw [Matrix.mul_assoc, σ22, Matrix.mul_one]
  have e2 : σ2 * σ3 * σ2 = -σ3 := by rw [σ23, Matrix.smul_mul, σ12, smul_smul, Complex.I_mul_I, neg_one_smul]
  have e3 : σ2 * (σ3 * σ2) = -σ3 := by rw [← Matrix.mul_assoc, e2]
  have e4 : σ2 * (σ2 * σ3) = σ3 := by rw [← Matrix.mul_assoc, σ22, Matrix.one_mul]
  rw [kron_diag, diag_kron, Matrix.sub_mul, Matrix.mul_sub, kron_diag, kron_diag, diag_kron, diag_kron, e1, e2, e3, e4]
  ext ⟨x, a⟩ ⟨y, b⟩
  simp only [Matrix.sub_apply, kroneckerMap_apply, of_apply, Matrix.neg_apply]; push_cast; ring

/-- The rotation turns `c*_u σ¹ c_v` into `c*_u σ³ c_v` if `ψ_u = ψ_v = 1`. -/
theorem comm_obs (ψ : Λ → ℝ) (u v : Λ) (hu : ψ u = 1) (hv : ψ v = 1) :
    rot ψ * bil u v σ1 - bil u v σ1 * rot ψ = (-2 * Complex.I) • bil u v σ3 := by
  rw [← Q_single, ← Q_single, rot, Q_comm, ← Q_smul]
  congr 1
  rw [kron_diag, diag_kron, σ21, σ12]
  ext ⟨x, a⟩ ⟨y, b⟩
  simp only [Matrix.sub_apply, kroneckerMap_apply, of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : u = x ∧ v = y
  · obtain ⟨rfl, rfl⟩ := h
    rw [single_apply_same, hu, hv]; push_cast; ring
  · rw [single_apply_of_ne _ _ _ _ _ h]; ring

theorem norm_bil_σ1 (u v : Λ) : ‖bil u v σ1‖ ≤ 2 := by
  rw [← Q_single]
  refine (norm_Q_σ1 _).trans (le_of_eq ?_)
  rw [sum_eq_single u, sum_eq_single v]
  · simp
  · intro y _ hy; rw [single_apply_of_ne _ _ _ _ _ (by tauto), norm_zero]
  · simp
  · intro x _ hx; exact sum_eq_zero fun y _ => by rw [single_apply_of_ne _ _ _ _ _ (by tauto), norm_zero]
  · simp

/-- The cost of the rotation `ψ`. -/
noncomputable def cost (t m : Matrix Λ Λ ℂ) (ψ : Λ → ℝ) : ℝ :=
  ∑ x, ∑ y, ‖t x y‖ * (ψ x - ψ y) ^ 2 + ∑ x, ∑ y, ‖m x y‖ * (ψ x + ψ y) ^ 2

/-- **The rotation bound.** -/
theorem rotation_bound {t m : Matrix Λ Λ ℂ} (ht : t.IsHermitian) (hm : m.IsHermitian) {F : Matrix (Conf Λ) (Conf Λ) ℂ}
    (hF : F.IsHermitian) {β : ℝ} (hβ : 0 ≤ β) {ψ : Λ → ℝ} (hc : F * rot ψ = rot ψ * F) {u v : Λ} (hu : ψ u = 1) (hv : ψ v = 1)
    {K : Matrix (Conf Λ) (Conf Λ) ℂ} (hK : K = -((β : ℂ) • (Q (t ⊗ₖ 1) + F + Q (m ⊗ₖ σ3)))) :
    ‖trace (exp K * bil u v σ3)‖ ^ 2 ≤ 2 * β * cost t m ψ * Zp K ^ 2 := by
  have h1 : (1 : Matrix Spin Spin ℂ)ᴴ = 1 := conjTranspose_one
  have hKh : K.IsHermitian := by
    rw [hK]
    refine IsHermitian.neg (IsHermitian.smul (((Q_herm (kron_herm ht h1)).add hF).add (Q_herm (kron_herm hm σ3h))) ?_)
    exact Complex.conj_ofReal β
  have hZ := Zp_pos hKh
  have hb := bogoliubov hKh (rot ψ) (bil u v σ1)
  rw [comm_obs ψ u v hu hv, rot_herm] at hb
  have e : (K * rot ψ - rot ψ * K) * rot ψ - rot ψ * (K * rot ψ - rot ψ * K)
      = -((β : ℂ) • (Q ((of fun x y => t x y * ((ψ x - ψ y) ^ 2 : ℝ)) ⊗ₖ (1 : Matrix Spin Spin ℂ))
        + Q ((of fun x y => m x y * ((ψ x + ψ y) ^ 2 : ℝ)) ⊗ₖ σ3))) := by
    rw [← comm_hop, ← comm_src, hK]
    have e0 : ∀ X : Matrix (Conf Λ) (Conf Λ) ℂ, -((β : ℂ) • X) * rot ψ - rot ψ * -((β : ℂ) • X) = -((β : ℂ) • (X * rot ψ - rot ψ * X)) := by
      intro X; rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, smul_sub]; abel
    rw [e0, e0]
    congr 2
    have e1 : (Q (t ⊗ₖ 1) + F + Q (m ⊗ₖ σ3)) * rot ψ - rot ψ * (Q (t ⊗ₖ 1) + F + Q (m ⊗ₖ σ3))
        = (Q (t ⊗ₖ 1) * rot ψ - rot ψ * Q (t ⊗ₖ 1)) + (Q (m ⊗ₖ σ3) * rot ψ - rot ψ * Q (m ⊗ₖ σ3)) := by
      simp only [Matrix.add_mul, Matrix.mul_add, hc]; abel
    rw [e1]
    generalize Q (t ⊗ₖ 1) * rot ψ - rot ψ * Q (t ⊗ₖ 1) = X
    generalize Q (m ⊗ₖ σ3) * rot ψ - rot ψ * Q (m ⊗ₖ σ3) = Y
    simp only [Matrix.add_mul, Matrix.mul_add]; abel
  rw [e] at hb
  have b1 : (trace (exp K * -((β : ℂ) • (Q ((of fun x y => t x y * ((ψ x - ψ y) ^ 2 : ℝ)) ⊗ₖ (1 : Matrix Spin Spin ℂ))
        + Q ((of fun x y => m x y * ((ψ x + ψ y) ^ 2 : ℝ)) ⊗ₖ σ3))))).re ≤ 2 * β * cost t m ψ * Zp K := by
    refine (Complex.re_le_norm _).trans ((norm_trace_exp_mul_le hKh _).trans (mul_le_mul_of_nonneg_right ?_ hZ.le))
    rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hβ]
    have n1 := norm_Q_one (of fun x y => t x y * ((ψ x - ψ y) ^ 2 : ℝ))
    have n2 := norm_Q_σ3 (of fun x y => m x y * ((ψ x + ψ y) ^ 2 : ℝ))
    simp only [of_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at n1 n2
    have n3 := (norm_add_le _ _).trans (add_le_add n1 n2)
    calc _ ≤ β * _ := mul_le_mul_of_nonneg_left n3 hβ
      _ = _ := by rw [cost]; ring
  have b2 : (trace (exp K * ((1 / 2 : ℂ) • (bil u v σ1 * (bil u v σ1)ᴴ + (bil u v σ1)ᴴ * bil u v σ1)))).re ≤ 4 * Zp K := by
    refine (Complex.re_le_norm _).trans ((norm_trace_exp_mul_le hKh _).trans (mul_le_mul_of_nonneg_right ?_ hZ.le))
    have n1 := norm_bil_σ1 u v
    have n2 : ‖(bil u v σ1)ᴴ‖ ≤ 2 := by rw [l2_opNorm_conjTranspose]; exact n1
    have n3 : ‖bil u v σ1 * (bil u v σ1)ᴴ‖ ≤ 2 * 2 := (norm_mul_le _ _).trans (mul_le_mul n1 n2 (norm_nonneg _) (by norm_num))
    have n4 : ‖(bil u v σ1)ᴴ * bil u v σ1‖ ≤ 2 * 2 := (norm_mul_le _ _).trans (mul_le_mul n2 n1 (norm_nonneg _) (by norm_num))
    rw [norm_smul]
    have n5 := (norm_add_le (bil u v σ1 * (bil u v σ1)ᴴ) ((bil u v σ1)ᴴ * bil u v σ1)).trans (add_le_add n3 n4)
    have n6 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    rw [n6]; linarith
  have h0 : 0 ≤ cost t m ψ := by unfold cost; positivity
  have L : ‖trace (exp K * ((-2 * Complex.I) • bil u v σ3))‖ ^ 2 = 4 * ‖trace (exp K * bil u v σ3)‖ ^ 2 := by
    rw [Matrix.mul_smul, trace_smul, norm_smul, mul_pow]; congr 1; simp; norm_num
  rw [L] at hb
  suffices hb2 : 0 ≤ (trace (exp K * ((1 / 2 : ℂ) • (bil u v σ1 * (bil u v σ1)ᴴ + (bil u v σ1)ᴴ * bil u v σ1)))).re by
    have b3 := hb.trans (mul_le_mul_of_nonneg_right b1 hb2)
    have b4 := b3.trans (mul_le_mul_of_nonneg_left b2 (by positivity))
    nlinarith
  · rw [Matrix.mul_smul, trace_smul, Matrix.mul_add, trace_add]
    have p : ∀ X : Matrix (Conf Λ) (Conf Λ) ℂ, 0 ≤ (trace (exp K * (X * Xᴴ))).re := by
      intro X
      have hp : (Xᴴ * exp K * X).PosSemidef := by
        have := (diag_of_herm hKh).expd
        have hpos : (exp K).PosSemidef := by
          rw [this.eq]
          refine PosSemidef.mul_mul_conjTranspose_same (PosSemidef.diagonal fun i => ?_) _
          exact Complex.zero_le_real.2 (Real.exp_pos _).le
        exact hpos.conjTranspose_mul_mul_same X
      have := hp.trace_nonneg
      rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc] at this
      exact (Complex.le_def.1 this).1
    have p1 := p (bil u v σ1)
    have p2 := p (bil u v σ1)ᴴ
    rw [conjTranspose_conjTranspose] at p2
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, smul_eq_mul, Complex.re_ofReal_mul, Complex.add_re]
    positivity

/-- **A source for the third component of a bond spin raises the pressure little**, if every bond of the source has a cheap rotation. -/
theorem source_bound {t m : Matrix Λ Λ ℂ} (ht : t.IsHermitian) (hm : m.IsHermitian) {F : Matrix (Conf Λ) (Conf Λ) ℂ}
    (hF : F.IsHermitian) {β : ℝ} (hβ : 0 ≤ β) (hc : ∀ ψ : Λ → ℝ, F * rot ψ = rot ψ * F) {δ : ℝ}
    (hψ : ∀ u v, m u v ≠ 0 → ∃ ψ : Λ → ℝ, ψ u = 1 ∧ ψ v = 1 ∧ cost t m ψ ≤ δ) :
    Real.log (Zp (-((β : ℂ) • (Q (t ⊗ₖ 1) + F + Q (m ⊗ₖ σ3))))) ≤ Real.log (Zp (-((β : ℂ) • (Q (t ⊗ₖ 1) + F))))
      + β * (∑ u, ∑ v, ‖m u v‖) * Real.sqrt (2 * β * δ) := by
  have h1 : (1 : Matrix Spin Spin ℂ)ᴴ = 1 := conjTranspose_one
  set M3 := Q (m ⊗ₖ σ3) with hM3
  have hMh : M3.IsHermitian := Q_herm (kron_herm hm σ3h)
  have hβc : IsSelfAdjoint (β : ℂ) := Complex.conj_ofReal β
  set K := -((β : ℂ) • (Q (t ⊗ₖ 1) + F + M3)) with hK
  have hKh : K.IsHermitian := IsHermitian.neg (IsHermitian.smul (((Q_herm (kron_herm ht h1)).add hF).add hMh) hβc)
  have hZ := Zp_pos hKh
  have pb := peierls_bogoliubov hKh (IsHermitian.smul hMh hβc)
  have e : K + (β : ℂ) • M3 = -((β : ℂ) • (Q (t ⊗ₖ 1) + F)) := by rw [hK, smul_add (β : ℂ) (Q (t ⊗ₖ 1) + F)]; abel
  rw [e] at pb
  have b : ‖trace (exp K * M3)‖ ≤ (∑ u, ∑ v, ‖m u v‖) * Real.sqrt (2 * β * δ) * Zp K := by
    rw [hM3, Q_kron, Matrix.mul_sum, trace_sum, sum_mul, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
    rw [Matrix.mul_sum, trace_sum, sum_mul, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_)
    rw [Matrix.mul_smul, trace_smul, norm_smul, mul_assoc]
    by_cases h : m u v = 0
    · rw [h, norm_zero, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      obtain ⟨ψ, hu, hv, hcost⟩ := hψ u v h
      have r := rotation_bound ht hm hF hβ (hc ψ) hu hv hK
      have r2 : ‖trace (exp K * bil u v σ3)‖ ^ 2 ≤ (2 * β * δ) * Zp K ^ 2 :=
        r.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost (by positivity)) (sq_nonneg _))
      have hδ : 0 ≤ δ := le_trans (by unfold cost; positivity) hcost
      calc _ ≤ Real.sqrt ((2 * β * δ) * Zp K ^ 2) := Real.le_sqrt_of_sq_le r2
        _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hZ.le]
  have b2 : -((∑ u, ∑ v, ‖m u v‖) * Real.sqrt (2 * β * δ) * β) ≤ (trace (exp K * ((β : ℂ) • M3))).re / Zp K := by
    rw [le_div_iff₀ hZ, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have b3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans b)).1
    nlinarith [mul_le_mul_of_nonneg_left b3 hβ]
  linarith

end NoHallState
