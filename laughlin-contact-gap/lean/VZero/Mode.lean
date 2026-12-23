/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VZero.Pair
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Sum

/-! One mode: a direction `v` of `ℝ^ι` with `γ = |v|²`, `c = cV v`, `d = dV v`, `[c, d] = γ`, and `P0 v`, the substitution that sets the
`v`-component of `z` to 0.  Taylor's formula in the direction `v`, orthogonality of the terms, and scaling in the direction `v`. -/

namespace VZero
open Finset Matrix
open scoped ComplexConjugate InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem cV_dV_pow (v w : ι → ℝ) (k : ℕ) (f : Fock ι) :
    cV v ((dV w ^ (k + 1)) f) = (dV w ^ (k + 1)) (cV v f) + (((k + 1) * (v ⬝ᵥ w) : ℝ) : ℂ) • (dV w ^ k) f := by
  induction k with
  | zero => simp [cV_dV]
  | succ k ih =>
    have e : ∀ m g, (dV w ^ (m + 1)) g = dV w ((dV w ^ m) g) := fun m g => by rw [pow_succ', Module.End.mul_apply]
    rw [e (k + 1), cV_dV, ih, map_add, map_smul, ← e k f, ← e (k + 1) (cV v f), add_assoc, ← add_smul]
    congr 2
    push_cast; ring

theorem pow_adj (v : ι → ℝ) (k : ℕ) (f g : Fock ι) : ⟪(dV v ^ k) f, g⟫_ℂ = ⟪f, (cV v ^ k) g⟫_ℂ := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => rw [pow_succ', Module.End.mul_apply, dV_adj, ih, pow_succ, Module.End.mul_apply]

/-- The matrix that multiplies the component along `v` by `q`: `1 - (1-q) v vᵀ/|v|²`. -/
noncomputable def scM (v : ι → ℝ) (q : ℝ) : Matrix ι ι ℝ := 1 - ((1 - q) / (v ⬝ᵥ v)) • vecMulVec v v
/-- `z ↦ z` with the component along `v` multiplied by `q`. -/
noncomputable def Sc (v : ι → ℝ) (q : ℝ) : Module.End ℂ (Fock ι) := Sb (scM v q) 0
/-- The component along `v` set to 0. -/
noncomputable def P0 (v : ι → ℝ) : Module.End ℂ (Fock ι) := Sc v 0

theorem scM_symm (v : ι → ℝ) (q : ℝ) : (scM v q)ᵀ = scM v q := by
  ext x y; simp [scM, vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm (v x)]

theorem scM_mulVec {v : ι → ℝ} (hv : v ⬝ᵥ v ≠ 0) (q : ℝ) (w : ι → ℝ) :
    scM v q *ᵥ w = w - ((1 - q) * (v ⬝ᵥ w) / (v ⬝ᵥ v)) • v := by
  ext x
  rw [scM, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  ring

theorem scM_self {v : ι → ℝ} (hv : v ⬝ᵥ v ≠ 0) (q : ℝ) : scM v q *ᵥ v = q • v := by
  rw [scM_mulVec hv]; ext x
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring

theorem scM_orth {v w : ι → ℝ} (hv : v ⬝ᵥ v ≠ 0) (h : v ⬝ᵥ w = 0) (q : ℝ) : scM v q *ᵥ w = w := by
  rw [scM_mulVec hv, h]; simp

theorem vecMul_scM (v : ι → ℝ) (q : ℝ) (w : ι → ℝ) : w ᵥ* scM v q = scM v q *ᵥ w := by
  conv_rhs => rw [← scM_symm, mulVec_transpose]

/-- `Sc` on creation operators. -/
theorem Sc_dV (v w : ι → ℝ) (q : ℝ) (f : Fock ι) : Sc v q (dV w f) = dV (scM v q *ᵥ w) (Sc v q f) := by
  rw [Sc, Sb_dV, vecMul_scM]; simp
theorem cV_Sc (v w : ι → ℝ) (q : ℝ) (f : Fock ι) : cV w (Sc v q f) = Sc v q (cV (scM v q *ᵥ w) f) := cV_Sb _ _ _ _

theorem dV_zero (f : Fock ι) : dV (0 : ι → ℝ) f = 0 := by simp [dV_apply]
theorem cV_zero (f : Fock ι) : cV (0 : ι → ℝ) f = 0 := by simp [cV_apply]
theorem dV_smul (r : ℝ) (v : ι → ℝ) (f : Fock ι) : dV (r • v) f = (r : ℂ) • dV v f := by
  simp only [dV_apply, smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]; push_cast; rfl
theorem cV_smul (r : ℝ) (v : ι → ℝ) (f : Fock ι) : cV (r • v) f = (r : ℂ) • cV v f := by
  simp only [cV_apply, smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]; push_cast; rfl
theorem dV_add (v w : ι → ℝ) (f : Fock ι) : dV (v + w) f = dV v f + dV w f := by
  simp only [dV_apply, Pi.add_apply]; push_cast; simp only [add_smul, sum_add_distrib]

section mode
variable {v : ι → ℝ} (hv : v ⬝ᵥ v ≠ 0)
include hv

theorem P0_dV (f : Fock ι) : P0 v (dV v f) = 0 := by rw [P0, Sc_dV, scM_self hv, zero_smul, dV_zero]
theorem cV_P0 (f : Fock ι) : cV v (P0 v f) = 0 := by rw [P0, cV_Sc, scM_self hv, zero_smul, cV_zero, map_zero]
theorem P0_dV_orth {w : ι → ℝ} (h : v ⬝ᵥ w = 0) (f : Fock ι) : P0 v (dV w f) = dV w (P0 v f) := by rw [P0, Sc_dV, scM_orth hv h]
theorem cV_P0_orth {w : ι → ℝ} (h : v ⬝ᵥ w = 0) (f : Fock ι) : cV w (P0 v f) = P0 v (cV w f) := by rw [P0, cV_Sc, scM_orth hv h]
omit hv in
theorem P0_adj (f g : Fock ι) : ⟪P0 v f, g⟫_ℂ = ⟪f, P0 v g⟫_ℂ := by rw [P0, Sc, Sb_adj, scM_symm]

/-- Partial sums of the scaled Taylor formula. -/
noncomputable def tay (v : ι → ℝ) (q : ℝ) (n : ℕ) : Module.End ℂ (Fock ι) :=
  ∑ k ∈ range n, (((q / (v ⬝ᵥ v)) ^ k / k.factorial : ℝ) : ℂ) • (dV v ^ k * P0 v * cV v ^ k)

omit hv in
theorem tay_apply (q : ℝ) (n : ℕ) (f : Fock ι) :
    tay v q n f = ∑ k ∈ range n, (((q / (v ⬝ᵥ v)) ^ k / k.factorial : ℝ) : ℂ) • (dV v ^ k) (P0 v ((cV v ^ k) f)) := by
  rw [tay, LinearMap.sum_apply]; rfl

end mode

theorem dV_single (x : ι) (f : Fock ι) : dV (Pi.single x 1) f = dF x f := by
  rw [dV_apply, sum_eq_single x (fun y _ h => by rw [Pi.single_eq_of_ne h, Complex.ofReal_zero, zero_smul])
    (fun h => absurd (mem_univ x) h), Pi.single_eq_same, Complex.ofReal_one, one_smul]

theorem cV_pow_dV (v w : ι → ℝ) (m : ℕ) (f : Fock ι) :
    (cV v ^ (m + 1)) (dV w f) = dV w ((cV v ^ (m + 1)) f) + (((m + 1) * (v ⬝ᵥ w) : ℝ) : ℂ) • (cV v ^ m) f := by
  induction m with
  | zero => simp [cV_dV]
  | succ m ih =>
    have e : ∀ m g, (cV v ^ (m + 1)) g = cV v ((cV v ^ m) g) := fun m g => by rw [pow_succ', Module.End.mul_apply]
    rw [e (m + 1), ih, map_add, map_smul, cV_dV, ← e (m + 1) f, ← e m f, add_assoc, ← add_smul]
    congr 2
    push_cast; ring

theorem dV_pow_comm (v w : ι → ℝ) (k : ℕ) (f : Fock ι) : dV w ((dV v ^ k) f) = (dV v ^ k) (dV w f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, dV_comm, ih]

theorem cV_pow_vac (v : ι → ℝ) (k : ℕ) : (cV v ^ (k + 1)) (vac : Fock ι) = 0 := by
  rw [pow_succ, Module.End.mul_apply, cV_vac, map_zero]

section mode
variable {v : ι → ℝ} (hv : v ⬝ᵥ v ≠ 0)
include hv

/-- The partial sums on creation operators. -/
theorem tay_dV (q : ℝ) (n : ℕ) (w : ι → ℝ) (f : Fock ι) :
    tay v q (n + 1) (dV w f) = dV (scM v 0 *ᵥ w) (tay v q (n + 1) f)
      + ((q * (v ⬝ᵥ w) / (v ⬝ᵥ v) : ℝ) : ℂ) • dV v (tay v q n f) := by
  have h0 : (dV v ^ 0) (P0 v ((cV v ^ 0) (dV w f))) = dV (scM v 0 *ᵥ w) ((dV v ^ 0) (P0 v ((cV v ^ 0) f))) := by
    simp only [pow_zero, Module.End.one_apply]; exact Sc_dV _ _ _ _
  have h1 : ∀ k : ℕ, (dV v ^ (k + 1)) (P0 v ((cV v ^ (k + 1)) (dV w f)))
      = dV (scM v 0 *ᵥ w) ((dV v ^ (k + 1)) (P0 v ((cV v ^ (k + 1)) f)))
        + (((k + 1) * (v ⬝ᵥ w) : ℝ) : ℂ) • dV v ((dV v ^ k) (P0 v ((cV v ^ k) f))) := fun k => by
    rw [cV_pow_dV, map_add, map_smul, map_add, map_smul, dV_pow_comm, ← Module.End.mul_apply (dV v), ← pow_succ']
    congr 2
    exact Sc_dV _ _ _ _
  rw [tay_apply, tay_apply, tay_apply, sum_range_succ', sum_range_succ', map_add, map_smul, h0, map_sum, map_sum, smul_sum,
    add_right_comm, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [h1, smul_add, map_smul, map_smul, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 3
  have h2 : (((k + 1).factorial : ℕ) : ℝ) = (k + 1) * (k.factorial : ℝ) := by rw [Nat.factorial_succ]; push_cast; ring
  have h3 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h4 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [h2, pow_succ]; field_simp

/-- **Taylor's formula with scaling:** `f(z)` with the component along `v` multiplied by `q` is
`∑_k (q/|v|²)^k/k! d^k P0 c^k f`. -/
theorem taylor (q : ℝ) (f : Fock ι) : ∃ n₀, ∀ n, n₀ ≤ n → tay v q n f = Sc v q f := by
  induction f using fock_induction with
  | h0 =>
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [tay_apply, sum_range_succ', sum_eq_zero fun i _ => by rw [cV_pow_vac, map_zero, map_zero, smul_zero]]
    simp [P0, Sc, Sb_vac]
  | hs r f hf => obtain ⟨n, h⟩ := hf; exact ⟨n, fun m hm => by rw [map_smul, map_smul, h m hm]⟩
  | ha f g hf hg =>
    obtain ⟨n, h⟩ := hf; obtain ⟨k, h'⟩ := hg
    exact ⟨max n k, fun m hm => by rw [map_add, map_add, h m (le_of_max_le_left hm), h' m (le_of_max_le_right hm)]⟩
  | hd x f hf =>
    obtain ⟨n, h⟩ := hf
    refine ⟨n + 1, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [← dV_single, ← add_assoc, tay_dV hv, h _ (by omega), h _ (by omega), Sc_dV, ← dV_smul, ← dV_add]
    congr 2
    rw [scM_mulVec hv, scM_mulVec hv, sub_add, ← sub_smul]
    congr 2; ring

theorem P0_idem (f : Fock ι) : P0 v (P0 v f) = P0 v f := by
  have e : scM v 0 * scM v 0 = scM v 0 := by
    refine Matrix.mulVec_injective (funext fun w => ?_)
    rw [← mulVec_mulVec]
    refine scM_orth hv ?_ 0
    rw [scM_mulVec hv, dotProduct_sub, dotProduct_smul, smul_eq_mul]; field_simp; ring
  have e2 : (fun x => ∑ y, (scM v 0 x y : ℂ) * (0 : ι → ℂ) y + (0 : ι → ℂ) x) = 0 := by funext x; simp
  rw [P0, Sc, Sb_Sb, e, e2]

theorem P0_norm (f : Fock ι) : ⟪f, P0 v f⟫_ℂ = ((‖P0 v f‖ ^ 2 : ℝ) : ℂ) := by
  have e : ⟪f, P0 v f⟫_ℂ = ⟪P0 v f, P0 v f⟫_ℂ := by rw [P0_adj, P0_idem hv]
  rw [e, inner_self_eq_norm_sq_to_K]; norm_cast

/-- **The form of a scaling:** `<f, Sc_q f> = ∑_k (q/|v|²)^k/k! |P0 c^k f|²`; `q = 1` is the norm of `f`. -/
theorem Sc_form (q : ℝ) (f : Fock ι) : ∃ n₀, ∀ n, n₀ ≤ n →
    ⟪f, Sc v q f⟫_ℂ = ((∑ k ∈ range n, (q / (v ⬝ᵥ v)) ^ k / k.factorial * ‖P0 v ((cV v ^ k) f)‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨n₀, h⟩ := taylor hv q f
  refine ⟨n₀, fun n hn => ?_⟩
  rw [← h n hn, tay_apply, inner_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun k _ => ?_
  have e : ⟪f, (dV v ^ k) (P0 v ((cV v ^ k) f))⟫_ℂ = ⟪(cV v ^ k) f, P0 v ((cV v ^ k) f)⟫_ℂ := by
    rw [← inner_conj_symm, pow_adj, inner_conj_symm]
  rw [inner_smul_right, e, P0_norm hv, Complex.ofReal_mul]

omit hv in
theorem Sc_one (f : Fock ι) : Sc v 1 f = f := by
  have : scM v 1 = 1 := by simp [scM]
  rw [Sc, this, Sb_one]

/-- Taylor's formula without scaling gives the norm. -/
theorem norm_form (f : Fock ι) : ∃ n₀, ∀ n, n₀ ≤ n →
    ‖f‖ ^ 2 = ∑ k ∈ range n, (1 / (v ⬝ᵥ v)) ^ k / k.factorial * ‖P0 v ((cV v ^ k) f)‖ ^ 2 := by
  obtain ⟨n₀, h⟩ := Sc_form hv 1 f
  refine ⟨n₀, fun n hn => ?_⟩
  have e : ⟪f, f⟫_ℂ = ((‖f‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have := h n hn
  rw [Sc_one, e] at this
  exact Complex.ofReal_injective this
end mode
end VZero
