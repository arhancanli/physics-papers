/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pairs.Definitions
import Electrons.SmallSources

/-!
# The operators of one block that binds a pair

For `B : PB κ ω`: `p` is an even projection with `k p = 0` (`p_sq, p_H, k_p, Ev_p`); an odd operator has no part inside the kernel (`p_odd_p`);
`decay`: `‖e^{-uk}(1 - p)‖ ≤ e^{-gu}`; `rho_op`: `p a_i e^{-uk} a_j p = rho_ij(u) S⁻` (number conservation); `mup_op`: `p a_i* e^{-uk} a_j p` is diagonal in `f_±`;
`rho` is continuous, even in `u`, antisymmetric in the orbitals and bounded by `q² e^{-g|u|}`.
-/

open Matrix Finset GD MeasureTheory
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

/-! ### Matrices of rank one -/
section kbs
variable {n : Type} [Fintype n] [DecidableEq n]
omit [Fintype n] [DecidableEq n] in
theorem kb_H (v w : n → ℂ) : (kb v w)ᴴ = kb w v := by
  ext i j; simp [kb, vecMulVec_apply, mul_comm]
omit [DecidableEq n] in
theorem mul_kb (M : Matrix n n ℂ) (v w : n → ℂ) : M * kb v w = kb (M *ᵥ v) w := by
  ext i j; simp only [kb, mul_apply, vecMulVec_apply, mulVec, dotProduct, sum_mul, mul_assoc]
omit [DecidableEq n] in
theorem kb_mul (v w : n → ℂ) (M : Matrix n n ℂ) : kb v w * M = kb v (Mᴴ *ᵥ w) := by
  have h := congrArg conjTranspose (mul_kb Mᴴ w v)
  rwa [conjTranspose_mul, conjTranspose_conjTranspose, kb_H, kb_H] at h
omit [DecidableEq n] in
theorem kb_kb (v w v' w' : n → ℂ) : kb v w * kb v' w' = (star w ⬝ᵥ v') • kb v w' := by
  ext i j; simp only [kb, mul_apply, vecMulVec_apply, Matrix.smul_apply, dotProduct, smul_eq_mul, sum_mul]
  exact sum_congr rfl fun k _ => by ring
omit [DecidableEq n] in
theorem kb_vec (v w u : n → ℂ) : kb v w *ᵥ u = (star w ⬝ᵥ u) • v := by
  ext i; simp only [kb, mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul, sum_mul]
  exact sum_congr rfl fun k _ => by ring
omit [DecidableEq n] in
theorem kb_sand (v w v' w' : n → ℂ) (M : Matrix n n ℂ) : kb v w * M * kb v' w' = (star w ⬝ᵥ (M *ᵥ v')) • kb v w' := by
  rw [mul_assoc, mul_kb, kb_kb]
omit [DecidableEq n] in
theorem dot_H (M : Matrix n n ℂ) (v w : n → ℂ) : star v ⬝ᵥ (M *ᵥ w) = star (Mᴴ *ᵥ v) ⬝ᵥ w := by
  rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]

/-- `e^{tX} q = e^{tY} q` if `X q = Y q` and `Y` commutes with `q`. -/
theorem ee_congr {X Y q : Matrix n n ℂ} (h : X * q = Y * q) (hc : Y * q = q * Y) (t : ℝ) : ee X t * q = ee Y t * q := by
  have h1 : ∀ k : ℕ, X ^ k * q = Y ^ k * q := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, mul_assoc, h, hc, ← mul_assoc, ih, mul_assoc, ← hc, ← mul_assoc, ← pow_succ]
  have h2 : HasSum _ (ee X t * q) := (hasSum_exp ((t : ℂ) • X)).mul_right q
  have h3 : HasSum _ (ee Y t * q) := (hasSum_exp ((t : ℂ) • Y)).mul_right q
  have e : (fun k : ℕ => (((k.factorial : ℂ)⁻¹) • ((t : ℂ) • X) ^ k) * q) = fun k : ℕ => (((k.factorial : ℂ)⁻¹) • ((t : ℂ) • Y) ^ k) * q := funext fun k => by
    rw [smul_pow, smul_pow, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, h1]
  rw [e] at h2
  exact h2.unique h3
theorem ee_zeroH (t : ℝ) : ee (0 : Matrix n n ℂ) t = 1 := by unfold ee; rw [smul_zero, NormedSpace.exp_zero]
theorem ee_ker {X q : Matrix n n ℂ} (h : X * q = 0) (t : ℝ) : ee X t * q = q := by
  rw [ee_congr (Y := 0) (by rw [h, zero_mul]) (by rw [zero_mul, mul_zero]), ee_zeroH, one_mul]
theorem ee_ker_vec {X : Matrix n n ℂ} {v : n → ℂ} (h : X *ᵥ v = 0) (hv : star v ⬝ᵥ v = 1) (t : ℝ) : ee X t *ᵥ v = v := by
  have h1 : X * kb v v = 0 := by rw [mul_kb, h]; ext i j; simp [kb, vecMulVec_apply]
  have h2 := congrArg (· *ᵥ v) (ee_ker h1 t)
  simp only [mul_kb, kb_vec, hv, one_smul] at h2
  exact h2

theorem proj_norm {q : Matrix n n ℂ} (h : q * q = q) (hH : qᴴ = q) : ‖q‖ ≤ 1 := by
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self q
  rw [hH, h] at h1
  by_contra hc
  nlinarith [norm_nonneg q]

/-- **Decay above a gap.** -/
theorem decay_gen {K q : Matrix n n ℂ} (hK : Kᴴ = K) (hqH : qᴴ = q) (hqq : q * q = q) (hc : K * q = K) {g : ℝ} (h : (g : ℂ) • q ≤ K) {u : ℝ} (hu : 0 ≤ u) :
    ‖ee K (-u) * q‖ ≤ Real.exp (-(g * u)) := by
  rcases hu.eq_or_lt with rfl | hu
  · rw [neg_zero, ee_zero, one_mul, mul_zero, neg_zero, Real.exp_zero]; exact proj_norm hqq hqH
  have hc' : q * K = K := by have := congrArg conjTranspose hc; rwa [conjTranspose_mul, hK, hqH] at this
  set Y : Matrix n n ℂ := K - (g : ℂ) • q + (g : ℂ) • 1 with hY
  have e1 : K * q = Y * q := by rw [hY, add_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, hqq, one_mul]; abel
  have e2 : Y * q = q * Y := by
    rw [← e1, hc, hY, mul_add, mul_sub, mul_smul_comm, mul_smul_comm, hqq, mul_one, hc']; abel
  have hYH : Y.IsHermitian := by
    unfold IsHermitian
    rw [hY, conjTranspose_add, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, hK, hqH, conjTranspose_one, RCLike.star_def, Complex.conj_ofReal]
  have hE : (g : ℂ) • (1 : Matrix n n ℂ) ≤ Y := by
    have := add_le_add_left (sub_nonneg.2 h) ((g : ℂ) • (1 : Matrix n n ℂ))
    rwa [zero_add] at this
  rw [ee_congr e1 e2]
  calc _ ≤ ‖ee Y (-u)‖ * ‖q‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ Real.exp (-(u * g)) * 1 := mul_le_mul (exp_low hYH hu hE) (proj_norm hqq hqH) (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [mul_one, mul_comm u g]
end kbs

/-! ### Numbers of electrons, reality -/
section grade
variable {I : Type} [Fintype I] [LinearOrder I]

theorem P_vec (ψ : Finset I → ℂ) (S : Finset I) : (P *ᵥ ψ) S = (-1) ^ S.card * ψ S := by
  have h : ∀ i j : Finset I, (PM : Matrix (Finset I) (Finset I) ℝ) i j = (-1) ^ i.card * (if i = j then 1 else 0) := fun i j => by
    unfold PM toM
    rw [LinearMap.toMatrixAlgEquiv'_apply]
    show (-1) ^ i.card * (Pi.single j (1 : ℝ) : Finset I → ℝ) i = _
    rw [Pi.single_apply]
  simp only [mulVec, dotProduct]
  rw [sum_eq_single S (fun T _ hT => by unfold P; rw [cx_apply, h, if_neg (Ne.symm hT)]; simp) (fun hS => absurd (mem_univ _) hS)]
  unfold P; rw [cx_apply, h, if_pos rfl]; simp

/-- The number of electrons. -/
def Nd : Mat I := diagonal fun S => (S.card : ℂ)
/-- `X` changes the number of electrons by `r`. -/
def Num (r : ℝ) (X : Mat I) : Prop := Nd * X = X * Nd + (r : ℂ) • X

theorem Nd_H : (Nd : Mat I)ᴴ = Nd := by
  unfold Nd; rw [diagonal_conjTranspose]; congr 1; funext S; simp
theorem Num.mul {r s : ℝ} {X Y : Mat I} (h : Num r X) (k : Num s Y) : Num (r + s) (X * Y) := by
  unfold Num at *; rw [← mul_assoc, h, add_mul, mul_assoc, k, mul_add, smul_mul_assoc, mul_smul_comm, Complex.ofReal_add, add_smul, mul_assoc, add_assoc, add_comm ((s : ℂ) • _)]
theorem Num.add {r : ℝ} {X Y : Mat I} (h : Num r X) (k : Num r Y) : Num r (X + Y) := by
  unfold Num at *; rw [mul_add, h, k, add_mul, smul_add]; abel
theorem Num.smul {r : ℝ} {X : Mat I} (c : ℂ) (h : Num r X) : Num r (c • X) := by
  unfold Num at *; rw [mul_smul_comm, h, smul_add, smul_mul_assoc, smul_comm c]
theorem Num.zero (r : ℝ) : Num r (0 : Mat I) := by unfold Num; simp
theorem Num.one : Num 0 (1 : Mat I) := by unfold Num; simp
theorem Num.sum {ι : Type} (s : Finset ι) {r : ℝ} {X : ι → Mat I} (h : ∀ i, Num r (X i)) : Num r (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Num.zero r
  | insert i s hi ih => rw [sum_insert hi]; exact (h i).add ih
theorem Num.H {r : ℝ} {X : Mat I} (h : Num r X) : Num (-r) Xᴴ := by
  have h1 := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_add, conjTranspose_mul, conjTranspose_smul, Nd_H, RCLike.star_def, Complex.conj_ofReal] at h1
  unfold Num; rw [h1, Complex.ofReal_neg, neg_smul]; abel
theorem Num_a (i : I) : Num (-1) (a i) := by
  ext S T
  unfold Nd
  rw [diagonal_mul, Matrix.add_apply, mul_diagonal, Matrix.smul_apply, a_ens]
  by_cases h : i ∈ S
  · simp [h]
  · by_cases h2 : insert i S = T
    · subst h2; rw [card_insert_of_notMem h]; simp [h]; ring
    · simp [h, h2]
theorem Num_blk (κ : FreeAlgebra ℝ (I × I)) : Num 0 (blk a κ : Mat I) := by
  induction κ using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, coe_smul']; exact Num.one.smul _
  | grade1 p =>
    unfold blk; rw [FreeAlgebra.lift_ι_apply]
    have := (Num_a p.1).H.mul (Num_a p.2); rwa [neg_neg, add_neg_cancel] at this
  | mul X Y hX hY => rw [map_mul]; have := hX.mul hY; rwa [add_zero] at this
  | add X Y hX hY => rw [map_add]; exact hX.add hY
theorem Num.ee {X : Mat I} (h : Num 0 X) (t : ℝ) : Num 0 (EF.ee X t) := by
  have h1 : Commute Nd X := by unfold Num at h; rwa [Complex.ofReal_zero, zero_smul, add_zero] at h
  have h2 : Commute Nd (EF.ee X t) := (h1.smul_right (t : ℂ)).exp_right
  unfold Num; rw [Complex.ofReal_zero, zero_smul, add_zero]; exact h2
theorem Nd_vec {f : Finset I → ℂ} {n : ℕ} (h : ∀ S, f S ≠ 0 → S.card = n) : Nd *ᵥ f = (n : ℂ) • f := by
  ext S; unfold Nd; rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hS : f S = 0
  · rw [hS, mul_zero, mul_zero]
  · rw [h S hS]
/-- Matrix elements between numbers that do not fit vanish. -/
theorem num_zero {r : ℝ} {X : Mat I} (h : Num r X) {f f' : Finset I → ℂ} {n n' : ℕ} (hf : ∀ S, f S ≠ 0 → S.card = n) (hf' : ∀ S, f' S ≠ 0 → S.card = n')
    (hn : (n : ℝ) ≠ n' + r) : star f ⬝ᵥ (X *ᵥ f') = 0 := by
  have h1 : star f ⬝ᵥ ((Nd * X) *ᵥ f') = (n : ℂ) * (star f ⬝ᵥ (X *ᵥ f')) := by
    rw [← mulVec_mulVec, dot_H, Nd_H, Nd_vec hf, star_smul, smul_dotProduct, smul_eq_mul]; simp
  have h2 : star f ⬝ᵥ ((Nd * X) *ᵥ f') = ((n' : ℂ) + r) * (star f ⬝ᵥ (X *ᵥ f')) := by
    rw [h, add_mulVec, ← mulVec_mulVec, Nd_vec hf', mulVec_smul, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have h3 : ((n : ℂ) - (n' + r)) * (star f ⬝ᵥ (X *ᵥ f')) = 0 := by rw [sub_mul, ← h1, ← h2, sub_self]
  refine (mul_eq_zero.1 h3).resolve_left fun h4 => hn ?_
  have := sub_eq_zero.1 h4; exact_mod_cast this

theorem Ev_blk (κ : FreeAlgebra ℝ (I × I)) : Ez (blk a κ : Mat I) := by
  induction κ using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]; unfold Ez; rw [mul_smul_comm, smul_mul_assoc, mul_one, P_sq]
  | grade1 p => unfold blk; rw [FreeAlgebra.lift_ι_apply]; exact (Od_a _).H.mul (Od_a _)
  | mul X Y hX hY => rw [map_mul]; exact hX.mul hY
  | add X Y hX hY => rw [map_add]; unfold Ez at *; rw [mul_add, add_mul, hX, hY]
theorem Ez.ee {X : Mat I} (h : Ez X) (t : ℝ) : Ez (EF.ee X t) := by
  have h1 : Commute (EF.ee X t) P := ((h.comm.symm.smul_right (t : ℂ)).exp_right).symm
  unfold Ez; rw [← h1.eq, mul_assoc, P_sq, mul_one]

/-- Real matrices. -/
def Rl {n : Type} (X : Matrix n n ℂ) : Prop := Xᴴ = Xᵀ
theorem Rl.mul {n : Type} [Fintype n] {X Y : Matrix n n ℂ} (h : Rl X) (k : Rl Y) : Rl (X * Y) := by unfold Rl at *; rw [conjTranspose_mul, transpose_mul, h, k]
theorem Rl.add {n : Type} {X Y : Matrix n n ℂ} (h : Rl X) (k : Rl Y) : Rl (X + Y) := by unfold Rl at *; rw [conjTranspose_add, transpose_add, h, k]
theorem Rl.smul {n : Type} {X : Matrix n n ℂ} (c : ℝ) (h : Rl X) : Rl ((c : ℂ) • X) := by
  unfold Rl at *; rw [conjTranspose_smul, transpose_smul, h, RCLike.star_def, Complex.conj_ofReal]
theorem Rl.sum {n ι : Type} (s : Finset ι) {X : ι → Matrix n n ℂ} (h : ∀ i, Rl (X i)) : Rl (∑ i ∈ s, X i) := by
  unfold Rl at *; rw [conjTranspose_sum, transpose_sum]; exact sum_congr rfl fun i _ => h i
theorem Rl.H {n : Type} {X : Matrix n n ℂ} (h : Rl X) : Rl Xᴴ := by
  unfold Rl at *; rw [conjTranspose_conjTranspose, h, transpose_transpose]
theorem Rl.ee {n : Type} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ} (h : Rl X) (t : ℝ) : Rl (EF.ee X t) := by
  have h1 : ((t : ℂ) • X)ᴴ = ((t : ℂ) • X)ᵀ := h.smul t
  unfold Rl EF.ee; rw [← Matrix.exp_conjTranspose, ← Matrix.exp_transpose, h1]
theorem Rl_a (i : I) : Rl (a i : Mat I) := by unfold Rl a; rw [cx_H]; ext S T; rfl
theorem Rl_blk (κ : FreeAlgebra ℝ (I × I)) : Rl (blk a κ : Mat I) := by
  induction κ using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, coe_smul']; exact Rl.smul r (by unfold Rl; simp)
  | grade1 p => unfold blk; rw [FreeAlgebra.lift_ι_apply]; exact (Rl_a _).H.mul (Rl_a _)
  | mul X Y hX hY => rw [map_mul]; exact hX.mul hY
  | add X Y hX hY => rw [map_add]; exact hX.add hY
theorem Rl.dot {n : Type} [Fintype n] {X : Matrix n n ℂ} (h : Rl X) {v w : n → ℂ} (hv : ∀ i, conj (v i) = v i) (hw : ∀ i, conj (w i) = w i) :
    ((star v ⬝ᵥ (X *ᵥ w)).re : ℂ) = star v ⬝ᵥ (X *ᵥ w) := by
  refine Complex.conj_eq_iff_re.1 ?_
  have hX : ∀ i j, conj (X i j) = X i j := fun i j => congrFun (congrFun h j) i
  simp only [dotProduct, mulVec, map_sum, map_mul, Pi.star_apply, RCLike.star_def, Complex.conj_conj, hX, hv, hw]
end grade

/-! ### One block -/
namespace PB
variable {A J : Type} [Fintype A] [LinearOrder A] [Fintype J] {κ : FreeAlgebra ℝ (A × A)} {ω : J → A → ℝ} (B : PB κ ω)

theorem mp : star B.fm ⬝ᵥ B.fp = 0 := by
  have := num_zero (Num.one (I := A)) B.num_m B.num_p (by push_cast; linarith)
  rwa [one_mulVec] at this
theorem pm : star B.fp ⬝ᵥ B.fm = 0 := by
  have := num_zero (Num.one (I := A)) B.num_p B.num_m (by push_cast; linarith)
  rwa [one_mulVec] at this
theorem p_H : B.pᴴ = B.p := by unfold p; rw [conjTranspose_add, kb_H, kb_H]
theorem p_sq : B.p * B.p = B.p := by
  unfold p; rw [add_mul, mul_add, mul_add, kb_kb, kb_kb, kb_kb, kb_kb, B.unit_m, B.unit_p, B.mp, B.pm]; simp
theorem q_sq : (1 - B.p) * (1 - B.p) = 1 - B.p := by rw [sub_mul, one_mul, mul_sub, mul_one, B.p_sq, sub_self, sub_zero]
theorem q_H : (1 - B.p)ᴴ = 1 - B.p := by rw [conjTranspose_sub, conjTranspose_one, B.p_H]
theorem pq : B.p * (1 - B.p) = 0 := by rw [mul_sub, mul_one, B.p_sq, sub_self]
theorem p_norm : ‖B.p‖ ≤ 1 := proj_norm B.p_sq B.p_H
theorem q_norm : ‖1 - B.p‖ ≤ 1 := proj_norm B.q_sq B.q_H
theorem k_H (B : PB κ ω) : (kk κ)ᴴ = kk κ := B.herm _ _ car_a
theorem k_p : kk κ * B.p = 0 := by
  unfold p; rw [mul_add, mul_kb, mul_kb, B.ker_m, B.ker_p]; ext i j; simp [kb, vecMulVec_apply]
theorem p_k : B.p * kk κ = 0 := by have := congrArg conjTranspose B.k_p; rwa [conjTranspose_mul, B.p_H, B.k_H, conjTranspose_zero] at this
theorem ee_p (t : ℝ) : ee (kk κ) t * B.p = B.p := ee_ker B.k_p t
theorem p_ee (t : ℝ) : B.p * ee (kk κ) t = B.p := by
  have := congrArg conjTranspose (B.ee_p t); rwa [conjTranspose_mul, B.p_H, ee_H B.k_H] at this
theorem P_fm : P *ᵥ B.fm = B.fm := by
  ext S; rw [P_vec]; by_cases h : B.fm S = 0
  · rw [h, mul_zero]
  · rw [B.num_m S h, B.n₀_even.neg_one_pow, one_mul]
theorem P_fp : P *ᵥ B.fp = B.fp := by
  ext S; rw [P_vec]; by_cases h : B.fp S = 0
  · rw [h, mul_zero]
  · rw [B.num_p S h, (B.n₀_even.add even_two).neg_one_pow, one_mul]
theorem P_p : P * B.p = B.p := by unfold p; rw [mul_add, mul_kb, mul_kb, B.P_fm, B.P_fp]
theorem p_P : B.p * P = B.p := by have := congrArg conjTranspose B.P_p; rwa [conjTranspose_mul, B.p_H, P_H] at this
theorem Ev_p : Ez B.p := by unfold Ez; rw [B.P_p, B.p_P]
theorem Ev_q : Ez (1 - B.p) := by unfold Ez; rw [mul_sub, sub_mul, mul_one, P_sq, B.P_p, B.p_P]
/-- An odd operator has no matrix elements inside the kernel. -/
theorem p_odd_p {X : Mat A} (h : Oz X) : B.p * X * B.p = 0 := by
  have h1 : B.p * X * B.p = -(B.p * X * B.p) := by
    calc B.p * X * B.p = B.p * (P * X * P) * B.p := by rw [← mul_assoc, ← mul_assoc, B.p_P, mul_assoc _ P B.p, B.P_p]
      _ = _ := by rw [h, mul_neg, neg_mul]
  exact neg_self0 h1
theorem q_odd_p {X : Mat A} (h : Oz X) : (1 - B.p) * (X * B.p) = X * B.p := by
  rw [sub_mul, one_mul, ← mul_assoc, B.p_odd_p h, sub_zero]
theorem Od_oo (ω : J → A → ℝ) (j : J) : Oz (oo ω j) := Oz.sum _ fun α => (Od_a α).smul _
theorem Num_oo (ω : J → A → ℝ) (j : J) : Num (-1) (oo ω j) := Num.sum _ fun α => (Num_a α).smul _
theorem Rl_oo (ω : J → A → ℝ) (j : J) : Rl (oo ω j) := Rl.sum _ fun α => (Rl_a α).smul _
theorem Sm_eq : B.p * B.Sm * B.p = B.Sm := by
  unfold p Sm; simp only [add_mul, mul_add, kb_kb, smul_mul_assoc, B.unit_m, B.unit_p, B.mp, B.pm]; simp
theorem Sm_H : B.Smᴴ = B.Sp := kb_H _ _
theorem Sp_H : B.Spᴴ = B.Sm := kb_H _ _

/-- **Decay above the gap of the block.** -/
theorem decay {u : ℝ} (hu : 0 ≤ u) : ‖ee (kk κ) (-u) * (1 - B.p)‖ ≤ Real.exp (-(B.g * u)) :=
  decay_gen B.k_H B.q_H B.q_sq (by rw [mul_sub, mul_one, B.k_p, sub_zero]) B.gap hu

/-- What an operator does between the kernel and the kernel. -/
theorem sand (X : Mat A) : B.p * X * B.p = (star B.fm ⬝ᵥ (X *ᵥ B.fm)) • kb B.fm B.fm + (star B.fm ⬝ᵥ (X *ᵥ B.fp)) • B.Sm
    + (star B.fp ⬝ᵥ (X *ᵥ B.fm)) • B.Sp + (star B.fp ⬝ᵥ (X *ᵥ B.fp)) • kb B.fp B.fp := by
  unfold p Sm Sp; rw [add_mul, add_mul, mul_add, mul_add, kb_sand, kb_sand, kb_sand, kb_sand]; abel

/-- The time evolution inside a pair correlation. -/
theorem num_word (ω : J → A → ℝ) (i j : J) (t : ℝ) : Num (-2) (oo ω i * ee (kk κ) t * oo ω j) := by
  have := ((Num_oo ω i).mul ((Num_blk κ).ee t)).mul (Num_oo ω j)
  rwa [show (-1 : ℝ) + 0 + -1 = -2 by norm_num] at this

/-- **`p a_i e^{-|u|k} a_j p = rho_ij(u) S⁻`.** -/
theorem rho_op (i j : J) (u : ℝ) : B.p * (oo ω i * ee (kk κ) (-|u|) * oo ω j) * B.p = (B.rho i j u : ℂ) • B.Sm := by
  have hN := num_word (κ := κ) ω i j (-|u|)
  rw [B.sand, num_zero hN B.num_m B.num_m (by linarith), num_zero hN B.num_p B.num_m (by push_cast; linarith),
    num_zero hN B.num_p B.num_p (by push_cast; linarith), zero_smul, zero_smul, zero_smul, zero_add, add_zero, add_zero]
  congr 1
  exact (Rl.dot (((Rl_oo ω i).mul ((Rl_blk κ).ee _)).mul (Rl_oo ω j)) B.real_m B.real_p).symm

/-- `p a_i* e^{-|u|k} a_j p` is diagonal. -/
theorem mup_op (i j : J) (u : ℝ) : B.p * ((oo ω i)ᴴ * ee (kk κ) (-|u|) * oo ω j) * B.p = (B.mum i j u : ℂ) • kb B.fm B.fm + (B.mup i j u : ℂ) • kb B.fp B.fp := by
  have hN : Num 0 ((oo ω i)ᴴ * ee (kk κ) (-|u|) * oo ω j) := by
    have := ((Num_oo ω i).H.mul ((Num_blk κ).ee (-|u|))).mul (Num_oo ω j)
    rwa [show -(-1 : ℝ) + 0 + -1 = 0 by norm_num] at this
  have hR : Rl ((oo ω i)ᴴ * ee (kk κ) (-|u|) * oo ω j) := ((Rl_oo ω i).H.mul ((Rl_blk κ).ee _)).mul (Rl_oo ω j)
  rw [B.sand, num_zero hN B.num_m B.num_p (by push_cast; linarith), num_zero hN B.num_p B.num_m (by push_cast; linarith), zero_smul, zero_smul, add_zero, add_zero]
  congr 2
  · exact (Rl.dot hR B.real_m B.real_m).symm
  · exact (Rl.dot hR B.real_p B.real_p).symm

/-! ### The correlation function -/
theorem rho_neg (i j : J) (u : ℝ) : B.rho i j (-u) = B.rho i j u := by unfold rho; rw [abs_neg]
theorem rho_anti (i j : J) (u : ℝ) : B.rho j i u = -B.rho i j u := by
  unfold rho; rw [B.anti i j |u| (abs_nonneg u), Complex.neg_re]
theorem dot_cont (X Y : Mat A) (v w : Finset A → ℂ) : Continuous fun u : ℝ => (star v ⬝ᵥ ((X * ee (kk κ) (-|u|) * Y) *ᵥ w)).re := by
  have h1 : Continuous fun u : ℝ => X * ee (kk κ) (-|u|) * Y := (continuous_const.mul ((ee_cont _).comp continuous_abs.neg)).mul continuous_const
  refine Complex.continuous_re.comp ?_
  exact Continuous.dotProduct continuous_const (h1.matrix_mulVec continuous_const)
theorem rho_cont (i j : J) : Continuous (B.rho i j) := dot_cont _ _ _ _
theorem xi_cont (i j : J) : Continuous (B.xi i j) := ((dot_cont (κ := κ) _ _ _ _).sub (dot_cont _ _ _ _)).div_const 2

theorem a_norm1 {I : Type} [Fintype I] [LinearOrder I] (i : I) : ‖(a i : Mat I)‖ ≤ 1 := by
  rw [← emB_norm (Λ := Fin 1) 0 (a i), emB_a]; exact a_norm _
/-- The size of the contact orbitals. -/
def qq (ω : J → A → ℝ) : ℝ := ∑ j, ∑ α, |ω j α|
theorem qq_nonneg (ω : J → A → ℝ) : 0 ≤ qq ω := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
theorem oo_norm (ω : J → A → ℝ) (j : J) : ‖oo ω j‖ ≤ qq ω := by
  refine le_trans ?_ (single_le_sum (f := fun j => ∑ α, |ω j α|) (fun j _ => sum_nonneg fun α _ => abs_nonneg _) (mem_univ j))
  unfold oo
  refine (norm_sum_le _ _).trans (sum_le_sum fun α _ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (a_norm1 _)

/-- One odd operator, the evolution, one odd operator, between states of the kernel. -/
theorem word_norm {X Y : Mat A} (hY : Oz Y) {c c' : ℝ} (hX : ‖X‖ ≤ c) (hYc : ‖Y‖ ≤ c') {u : ℝ} (hu : 0 ≤ u) :
    ‖B.p * (X * ee (kk κ) (-u) * Y) * B.p‖ ≤ c * c' * Real.exp (-(B.g * u)) := by
  have c0 : 0 ≤ c := (norm_nonneg _).trans hX
  have c0' : 0 ≤ c' := (norm_nonneg _).trans hYc
  have e : B.p * (X * ee (kk κ) (-u) * Y) * B.p = B.p * X * (ee (kk κ) (-u) * (1 - B.p)) * (Y * B.p) := by
    have h1 := B.q_odd_p hY
    calc _ = B.p * X * ee (kk κ) (-u) * (Y * B.p) := by simp only [mul_assoc]
      _ = B.p * X * ee (kk κ) (-u) * ((1 - B.p) * (Y * B.p)) := by rw [h1]
      _ = _ := by simp only [mul_assoc]
  rw [e]
  have n1 : ‖B.p * X‖ ≤ c := (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul B.p_norm hX (norm_nonneg _) zero_le_one).trans (one_mul c).le)
  have n2 : ‖Y * B.p‖ ≤ c' := (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hYc B.p_norm (norm_nonneg _) c0').trans (mul_one c').le)
  calc _ ≤ ‖B.p * X * (ee (kk κ) (-u) * (1 - B.p))‖ * ‖Y * B.p‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (c * Real.exp (-(B.g * u))) * c' := mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul n1 (B.decay hu) (norm_nonneg _) c0)) n2 (norm_nonneg _)
        (mul_nonneg c0 (Real.exp_pos _).le)
    _ = _ := by ring
/-- Matrix elements with unit vectors are bounded by the norm. -/
theorem dot_le {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) {v w : n → ℂ} (hv : star v ⬝ᵥ v = 1) (hw : star w ⬝ᵥ w = 1) : ‖star v ⬝ᵥ (X *ᵥ w)‖ ≤ ‖X‖ := by
  have h1 : kb v v * X * kb w w = (star v ⬝ᵥ (X *ᵥ w)) • kb v w := kb_sand _ _ _ _ _
  have hvv : ∀ {v : n → ℂ}, star v ⬝ᵥ v = 1 → ‖kb v v‖ ≤ 1 := fun hv => proj_norm (by rw [kb_kb, hv, one_smul]) (kb_H _ _)
  have h2 : ‖kb v w‖ = 1 := by
    have h3 : ‖(kb v w)ᴴ * kb v w‖ = ‖kb v w‖ * ‖kb v w‖ := Matrix.l2_opNorm_conjTranspose_mul_self _
    rw [kb_H, kb_kb, hv, one_smul] at h3
    have h4 : ‖kb w w‖ = ‖kb w w‖ * ‖kb w w‖ := by
      have := Matrix.l2_opNorm_conjTranspose_mul_self (kb w w); rwa [kb_H, kb_kb, hw, one_smul] at this
    have h5 : ‖kb w w‖ ≠ 0 := fun h0 => by
      have h6 := congrArg (fun M => star w ⬝ᵥ (M *ᵥ w)) (norm_eq_zero.1 h0)
      simp only [kb_vec, hw, one_smul, zero_mulVec, dotProduct_zero] at h6
      exact one_ne_zero h6
    have h7 : ‖kb w w‖ = 1 := by
      have := mul_left_cancel₀ h5 (h4.symm.trans (mul_one _).symm); exact this
    rw [h7] at h3; nlinarith [norm_nonneg (kb v w)]
  have h3 := congrArg norm h1
  rw [norm_smul, h2, mul_one] at h3
  rw [← h3]
  calc _ ≤ ‖kb v v * X‖ * ‖kb w w‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * ‖X‖) * 1 := mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (hvv hv) (norm_nonneg _))) (hvv hw) (norm_nonneg _) (by positivity)
    _ = _ := by ring
theorem dot_p {X : Mat A} {v w : Finset A → ℂ} (hv : B.p *ᵥ v = v) (hw : B.p *ᵥ w = w) : star v ⬝ᵥ ((B.p * X * B.p) *ᵥ w) = star v ⬝ᵥ (X *ᵥ w) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, hw, dot_H, B.p_H, hv]
theorem p_fm : B.p *ᵥ B.fm = B.fm := by unfold p; rw [add_mulVec, kb_vec, kb_vec, B.unit_m, B.pm]; simp
theorem p_fp : B.p *ᵥ B.fp = B.fp := by unfold p; rw [add_mulVec, kb_vec, kb_vec, B.unit_p, B.mp]; simp
theorem word_dot {X Y : Mat A} (hY : Oz Y) {c c' : ℝ} (hX : ‖X‖ ≤ c) (hYc : ‖Y‖ ≤ c') (u : ℝ) {v w : Finset A → ℂ} (hv : B.p *ᵥ v = v) (hw : B.p *ᵥ w = w)
    (hv1 : star v ⬝ᵥ v = 1) (hw1 : star w ⬝ᵥ w = 1) : |(star v ⬝ᵥ ((X * ee (kk κ) (-|u|) * Y) *ᵥ w)).re| ≤ c * c' * Real.exp (-(B.g * |u|)) := by
  rw [← B.dot_p hv hw]
  exact ((Complex.abs_re_le_norm _).trans (dot_le _ hv1 hw1)).trans (B.word_norm hY hX hYc (abs_nonneg u))
theorem rho_le (i j : J) (u : ℝ) : |B.rho i j u| ≤ qq ω ^ 2 * Real.exp (-(B.g * |u|)) := by
  rw [sq]; exact B.word_dot (Od_oo ω j) (oo_norm ω i) (oo_norm ω j) u B.p_fm B.p_fp B.unit_m B.unit_p
theorem xi_le (i j : J) (u : ℝ) : |B.xi i j u| ≤ qq ω ^ 2 * Real.exp (-(B.g * |u|)) := by
  have hi : ‖(oo ω i)ᴴ‖ ≤ qq ω := by rw [Matrix.l2_opNorm_conjTranspose]; exact oo_norm ω i
  have h1 := B.word_dot (Od_oo ω j) hi (oo_norm ω j) u B.p_fp B.p_fp B.unit_p B.unit_p
  have h2 := B.word_dot (Od_oo ω j) hi (oo_norm ω j) u B.p_fm B.p_fm B.unit_m B.unit_m
  unfold xi mup mum; rw [sq, abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
end PB
end EF

#print axioms EF.PB.rho_op
#print axioms EF.PB.decay
#print axioms EF.PB.xi_le
