/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VZero.Fock
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basic

/-! Creation `dV v` and annihilation `cV v` along a direction `v` of `ℝ^ι`, and the affine substitutions
`X_x ↦ ∑_y A x y X_y + b x`: composition, adjoint, chain rule.  Everything later is built from these three. -/

namespace VZero
open Finset Matrix
open scoped ComplexConjugate InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multiplication by `∑ v_x X_x`. -/
noncomputable def dV (v : ι → ℝ) : Module.End ℂ (Fock ι) := ∑ x, (v x : ℂ) • dF x
/-- Derivative in the direction `v`. -/
noncomputable def cV (v : ι → ℝ) : Module.End ℂ (Fock ι) := ∑ x, (v x : ℂ) • cF x

theorem dV_apply (v : ι → ℝ) (f : Fock ι) : dV v f = ∑ x, (v x : ℂ) • dF x f := by
  simp [dV, LinearMap.sum_apply]
theorem cV_apply (v : ι → ℝ) (f : Fock ι) : cV v f = ∑ x, (v x : ℂ) • cF x f := by
  simp [cV, LinearMap.sum_apply]

theorem dV_adj (v : ι → ℝ) (f g : Fock ι) : ⟪dV v f, g⟫_ℂ = ⟪f, cV v g⟫_ℂ := by
  rw [dV_apply, cV_apply, sum_inner, inner_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, adj_d]
theorem cV_adj (v : ι → ℝ) (f g : Fock ι) : ⟪cV v f, g⟫_ℂ = ⟪f, dV v g⟫_ℂ := by
  rw [← inner_conj_symm, ← dV_adj, inner_conj_symm]

theorem cV_vac (v : ι → ℝ) : cV v (vac : Fock ι) = 0 := by
  rw [cV_apply]; exact sum_eq_zero fun x _ => by rw [cF_vac, smul_zero]

theorem cF_dF (x y : ι) (f : Fock ι) : cF x (dF y f) = dF y (cF x f) + if x = y then f else 0 :=
  pderiv_X_mul x y f

theorem cV_dF (v : ι → ℝ) (y : ι) (f : Fock ι) : cV v (dF y f) = dF y (cV v f) + (v y : ℂ) • f := by
  rw [cV_apply, cV_apply, map_sum]
  have : ∀ x, (v x : ℂ) • cF x (dF y f) = dF y ((v x : ℂ) • cF x f) + if x = y then (v y : ℂ) • f else 0 := fun x => by
    rw [cF_dF, smul_add, map_smul]
    split_ifs with h
    · rw [h]
    · rw [smul_zero]
  simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, if_true]

theorem cV_dV (v w : ι → ℝ) (f : Fock ι) : cV v (dV w f) = dV w (cV v f) + ((v ⬝ᵥ w : ℝ) : ℂ) • f := by
  rw [dV_apply, dV_apply, map_sum]
  have : ∀ y, cV v ((w y : ℂ) • dF y f) = (w y : ℂ) • dF y (cV v f) + ((v y * w y : ℝ) : ℂ) • f := fun y => by
    rw [map_smul, cV_dF, smul_add, smul_smul]; push_cast; rw [mul_comm (w y : ℂ)]
  simp only [this, sum_add_distrib, ← sum_smul]
  rw [dotProduct]; push_cast; rfl

theorem dF_comm (x y : ι) (f : Fock ι) : dF x (dF y f) = dF y (dF x f) := LinearMap.congr_fun (fock_ccr.dd x y) f
theorem cF_comm (x y : ι) (f : Fock ι) : cF x (cF y f) = cF y (cF x f) := LinearMap.congr_fun (fock_ccr.cc x y) f

theorem dV_comm (v w : ι → ℝ) (f : Fock ι) : dV v (dV w f) = dV w (dV v f) := by
  simp only [dV_apply, map_sum, map_smul, smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [dF_comm, smul_comm]
theorem cV_comm (v w : ι → ℝ) (f : Fock ι) : cV v (cV w f) = cV w (cV v f) := by
  simp only [cV_apply, map_sum, map_smul, smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [cF_comm, smul_comm]

/-! ### Affine substitutions -/

/-- The linear form `∑ v_x X_x`. -/
noncomputable def lf (v : ι → ℝ) : MvPolynomial ι ℂ := ∑ y, (v y : ℂ) • MvPolynomial.X y

omit [DecidableEq ι] in
theorem lf_mul (v : ι → ℝ) (f : MvPolynomial ι ℂ) : lf v * f = ∑ y, (v y : ℂ) • (MvPolynomial.X y * f) := by
  rw [lf, sum_mul]; simp only [smul_mul_assoc]

theorem dV_eq (v : ι → ℝ) (f : MvPolynomial ι ℂ) : (dV v : Fock ι → Fock ι) f = (lf v * f : MvPolynomial ι ℂ) :=
  (dV_apply v f).trans (lf_mul v f).symm

/-- The substitution `X_x ↦ ∑_y A x y X_y + b x`, that is, `f ↦ f(A z + b)`, as a homomorphism of algebras. -/
noncomputable def sbH (A : Matrix ι ι ℝ) (b : ι → ℂ) : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
  MvPolynomial.aeval fun x => lf (A x) + MvPolynomial.C (b x)

/-- The same as an operator on the Fischer space. -/
noncomputable def Sb (A : Matrix ι ι ℝ) (b : ι → ℂ) : Module.End ℂ (Fock ι) := (sbH A b).toLinearMap

theorem Sb_vac (A : Matrix ι ι ℝ) (b : ι → ℂ) : Sb A b (vac : Fock ι) = vac := by
  show sbH A b (MvPolynomial.C 1) = MvPolynomial.C 1
  rw [MvPolynomial.C_1, map_one]

omit [DecidableEq ι] in
theorem sbH_X_mul (A : Matrix ι ι ℝ) (b : ι → ℂ) (x : ι) (f : MvPolynomial ι ℂ) :
    sbH A b (MvPolynomial.X x * f) = lf (A x) * sbH A b f + b x • sbH A b f := by
  rw [map_mul, sbH, MvPolynomial.aeval_X, add_mul, MvPolynomial.smul_eq_C_mul]

theorem Sb_dF (A : Matrix ι ι ℝ) (b : ι → ℂ) (x : ι) (f : Fock ι) :
    Sb A b (dF x f) = dV (A x) (Sb A b f) + b x • Sb A b f := by
  have h1 := sbH_X_mul A b x f
  have h2 := dV_eq (A x) (sbH A b f)
  exact h1.trans (congrArg (fun t : Fock ι => t + b x • Sb A b f) h2.symm)

/-- Two maps that agree on the vacuum and act in the same way on creation operators are equal. -/
theorem ext_d {κ : Type*} [Fintype κ] {T T' : Fock ι →ₗ[ℂ] Fock κ} (op : ι → Fock κ → Fock κ) (h0 : T vac = T' vac)
    (h : ∀ x f, T (dF x f) = op x (T f)) (h' : ∀ x f, T' (dF x f) = op x (T' f)) (f : Fock ι) : T f = T' f := by
  induction f using fock_induction with
  | h0 => exact h0
  | hs r f hf => rw [map_smul, map_smul, hf]
  | ha f g hf hg => rw [map_add, map_add, hf, hg]
  | hd x f hf => rw [h, h', hf]

theorem Sb_dV (A : Matrix ι ι ℝ) (b : ι → ℂ) (v : ι → ℝ) (f : Fock ι) :
    Sb A b (dV v f) = dV (v ᵥ* A) (Sb A b f) + (∑ x, (v x : ℂ) * b x) • Sb A b f := by
  rw [dV_apply, map_sum]
  have : ∀ x, Sb A b ((v x : ℂ) • dF x f) = (v x : ℂ) • dV (A x) (Sb A b f) + ((v x : ℂ) * b x) • Sb A b f := fun x => by
    rw [map_smul, Sb_dF, smul_add, smul_smul]
  simp only [this, sum_add_distrib, ← sum_smul]
  congr 1
  simp only [dV_apply, smul_sum, smul_smul, vecMul, dotProduct]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_smul]; push_cast; rfl

/-- Composition of substitutions. -/
theorem Sb_Sb (A B : Matrix ι ι ℝ) (a b : ι → ℂ) (f : Fock ι) :
    Sb A a (Sb B b f) = Sb (B * A) (fun x => ∑ y, (B x y : ℂ) * a y + b x) f := by
  refine ext_d (T := Sb A a * Sb B b) (T' := Sb (B * A) _)
    (fun x g => dV ((B * A) x) g + (∑ y, (B x y : ℂ) * a y + b x) • g) ?_ (fun x g => ?_) (fun x g => ?_) f
  · rw [Module.End.mul_apply, Sb_vac, Sb_vac, Sb_vac]
  · rw [Module.End.mul_apply, Module.End.mul_apply, Sb_dF, map_add, map_smul, Sb_dV, add_smul, add_assoc]
    rfl
  · exact Sb_dF _ _ _ _

theorem Sb_one (f : Fock ι) : Sb 1 0 f = f := by
  refine ext_d (T := Sb 1 0) (T' := LinearMap.id) (fun x g => dF x g) ?_ (fun x g => ?_) (fun x g => rfl) f
  · rw [Sb_vac]; rfl
  · rw [Sb_dF, dV_apply]
    simp [Matrix.one_apply, ite_smul]

/-- Chain rule. -/
theorem cV_Sb (A : Matrix ι ι ℝ) (b : ι → ℂ) (v : ι → ℝ) (f : Fock ι) : cV v (Sb A b f) = Sb A b (cV (A *ᵥ v) f) := by
  induction f using fock_induction with
  | h0 => rw [Sb_vac, cV_vac, cV_vac, map_zero]
  | hs r f hf => simp only [map_smul, hf]
  | ha f g hf hg => simp only [map_add, hf, hg]
  | hd x f hf =>
    have e : v ⬝ᵥ A x = (A *ᵥ v) x := dotProduct_comm _ _
    rw [Sb_dF, map_add, map_smul, cV_dV, hf, cV_dF, map_add, map_smul, Sb_dF, e]
    module

theorem inner_vac_Sb (A : Matrix ι ι ℝ) (f : Fock ι) : ⟪(vac : Fock ι), Sb A 0 f⟫_ℂ = ⟪(vac : Fock ι), f⟫_ℂ := by
  induction f using fock_induction with
  | h0 => rw [Sb_vac]
  | hs r f hf => rw [map_smul, inner_smul_right, inner_smul_right, hf]
  | ha f g hf hg => rw [map_add, inner_add_right, inner_add_right, hf, hg]
  | hd x f _ =>
    rw [Sb_dF, Pi.zero_apply, zero_smul, add_zero, ← cV_adj, cV_vac, inner_zero_left, ← adj_c, cF_vac, inner_zero_left]

theorem cV_single (x : ι) (f : Fock ι) : cV (Pi.single x 1) f = cF x f := by
  rw [cV_apply, sum_eq_single x (fun y _ h => by rw [Pi.single_eq_of_ne h, Complex.ofReal_zero, zero_smul])
    (fun h => absurd (mem_univ x) h), Pi.single_eq_same, Complex.ofReal_one, one_smul]

/-- The adjoint of a linear substitution is the substitution by the transposed matrix. -/
theorem Sb_adj (A : Matrix ι ι ℝ) (f g : Fock ι) : ⟪Sb A 0 f, g⟫_ℂ = ⟪f, Sb Aᵀ 0 g⟫_ℂ := by
  induction f using fock_induction generalizing g with
  | h0 => rw [Sb_vac, inner_vac_Sb]
  | hs r f hf => rw [map_smul, inner_smul_left, inner_smul_left, hf]
  | ha f g hf hg => rw [map_add, inner_add_left, inner_add_left, hf, hg]
  | hd x f hf =>
    have e : Aᵀ *ᵥ Pi.single x 1 = A x := by
      ext y; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [Sb_dF, Pi.zero_apply, zero_smul, add_zero, dV_adj, hf, adj_d, ← cV_single, cV_Sb, e]

/-- A symmetric matrix gives a symmetric operator; a symmetric projection a projection: `<f, S f> = |S f|^2`. -/
theorem Sb_proj {A : Matrix ι ι ℝ} (h1 : Aᵀ = A) (h2 : A * A = A) (f g : Fock ι) : ⟪Sb A 0 f, Sb A 0 g⟫_ℂ = ⟪f, Sb A 0 g⟫_ℂ := by
  have e : (fun x => ∑ y, (A x y : ℂ) * (0 : ι → ℂ) y + (0 : ι → ℂ) x) = 0 := by funext x; simp
  rw [Sb_adj, h1, Sb_Sb, h2, e]

end VZero
