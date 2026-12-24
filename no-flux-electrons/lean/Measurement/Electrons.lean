/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Dressing.Bridge
import Pairs.Magnet
import Pairs.OperatorInequality
import Field.Electrons
import Measurement.Feedback
import Measurement.Rate

/-!
# Electrons: the hypotheses of the measurement argument

Torus `(ℤ/2n)³`.  `Se B x = emB x S⁻`, `Pe B x = emB x p`: `spin_el`: they are spins 1/2 on the kernels of the blocks.
`bE`: the bonds in the two notations.  `V2_far`: bonds that do not meet; `V2_norm`: the norm of the second order.  `mag_el`: the magnet in the notation of `Measurement/Rate.lean`.
-/

open Matrix Finset GD
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EM
open EF
open XYT (Bond Site tip)

variable {A J : Type} [Fintype A] [LinearOrder A] [Fintype J] [LinearOrder J] {κ : FreeAlgebra ℝ (A × A)} {ω : J → A → ℝ} (B : PB κ ω) {n : ℕ} [NeZero n]

/-- The blocks of the torus with all sides `2n`. -/
abbrev Bl (n : ℕ) : Type := Blk (fun _ : Fin 3 => n)
/-- A site as a block. -/
def st (x : Site 3 (2 * n)) : Bl n := x
def Se (x : Site 3 (2 * n)) : Mat (Bl n ×ₗ A) := emB (st x) B.Sm
def Pe (x : Site 3 (2 * n)) : Mat (Bl n ×ₗ A) := emB (st x) B.p

/-- The bonds in the two notations. -/
def bE : Bond 3 (2 * n) ≃ Bnd (fun _ : Fin 3 => n) where
  toFun b := ⟨b.1, b.2⟩
  invFun β := (β.1, β.2)
  left_inv _ := rfl
  right_inv _ := rfl
theorem bE_nx (b : Bond 3 (2 * n)) : nx (bE b) = st (tip b) := (tip_shift (bE b)).symm
theorem bE_fst (b : Bond 3 (2 * n)) : (bE b).1 = st b.1 := rfl

theorem Ez_Sm : Ez B.Sm := B.ker_ev B.Sm_eq
theorem Sm_anti : B.Sm * B.Smᴴ + B.Smᴴ * B.Sm = B.p := by
  rw [B.Sm_H]; unfold PB.Sm PB.Sp PB.p; rw [kb_kb, kb_kb, B.unit_m, B.unit_p, one_smul, one_smul]
theorem Sm_sq : B.Sm * B.Sm = 0 := by unfold PB.Sm; rw [kb_kb, B.pm, zero_smul]
theorem p_Sm : B.p * B.Sm = B.Sm := by rw [← B.Sm_eq, ← mul_assoc, ← mul_assoc, B.p_sq]
theorem Sm_p : B.Sm * B.p = B.Sm := by rw [← B.Sm_eq, mul_assoc, B.p_sq]
theorem Ez_SmH : Ez B.Smᴴ := by have := Ez_Sm B; unfold Ez at *; have h := congrArg conjTranspose this; rwa [conjTranspose_mul, conjTranspose_mul, P_H, ← mul_assoc] at h

/-- **The lowering operators of the pairs are spins 1/2 on the kernels.** -/
theorem spin_el : Spin (Se B : Site 3 (2 * n) → Mat (Bl n ×ₗ A)) (Pe B) where
  anti x := by unfold Se Pe; rw [← emB_H, ← map_mul, ← map_mul, ← map_add, Sm_anti]
  sq x := by unfold Se; rw [← map_mul, Sm_sq, map_zero]
  Pl x := by unfold Se Pe; rw [← map_mul, p_Sm]
  Pr x := by unfold Se Pe; rw [← map_mul, Sm_p]
  comm x y h := emB_comm (x := st x) (y := st y) h (Ez_Sm B) _
  commH x y h := by unfold Se; rw [← emB_H]; exact emB_comm (x := st x) (y := st y) h (Ez_Sm B) _

/-- What is local for the electrons is local for the spins. -/
theorem lc_of_loc {Z : Finset (Bl n)} {X : Mat (Bl n ×ₗ A)} (h : Loc Z X) {x : Site 3 (2 * n)} (hx : st x ∉ Z) : Commute X (Se B x) ∧ Commute X (Se B x)ᴴ := by
  have hd : Disjoint Z {st x} := disjoint_singleton_right.2 hx
  refine ⟨Loc_comm hd h (emB_loc _ (Ez_Sm B)), ?_⟩
  unfold Se; rw [← emB_H]; exact Loc_comm hd h (emB_loc _ (Ez_SmH B))

theorem kk_comm (x : Site 3 (2 * n)) : Commute (∑ z : Bl n, emB z (kk κ) : Mat (Bl n ×ₗ A)) (Se B x) ∧ Commute (∑ z : Bl n, emB z (kk κ) : Mat (Bl n ×ₗ A)) (Se B x)ᴴ := by
  have k1 : kk κ * B.Sm = 0 := by rw [← p_Sm B, ← mul_assoc, B.k_p, zero_mul]
  have k2 : B.Sm * kk κ = 0 := by rw [← Sm_p B, mul_assoc, B.p_k, mul_zero]
  have k3 : kk κ * B.Smᴴ = 0 := by have := congrArg conjTranspose k2; rwa [conjTranspose_mul, B.k_H, conjTranspose_zero] at this
  have k4 : B.Smᴴ * kk κ = 0 := by have := congrArg conjTranspose k1; rwa [conjTranspose_mul, B.k_H, conjTranspose_zero] at this
  refine ⟨Commute.sum_left _ _ _ fun z _ => ?_, Commute.sum_left _ _ _ fun z _ => ?_⟩
  · by_cases h : z = st x
    · unfold Se; rw [h]; show _ * _ = _ * _; rw [← map_mul, ← map_mul, k1, k2]
    · exact emB_comm h (Ev_blk κ) _
  · unfold Se; rw [← emB_H]
    by_cases h : z = st x
    · rw [h]; show _ * _ = _ * _; rw [← map_mul, ← map_mul, k3, k4]
    · exact emB_comm h (Ev_blk κ) _

section second
variable (𝒜 : Bnd (fun _ : Fin 3 => n) → ℝ)
/-- Two bonds that do not meet have no common term of second order. -/
theorem V2_far {β β' : Bnd (fun _ : Fin 3 => n)} (h : Disjoint ({β.1, nx β} : Finset (Bl n)) {β'.1, nx β'}) : V2 B 𝒜 β β' = 0 := by
  have c : Commute (Tb ω 𝒜 β + Gj B 𝒜 β) (yb B 𝒜 β' - (yb B 𝒜 β')ᴴ) :=
    Loc_comm h ((Tb_loc ω 𝒜 β).add (Gb_loc B 𝒜 β)) ((yb_loc B 𝒜 β').sub (yb_loc B 𝒜 β').H)
  unfold V2; rw [c.eq, sub_self, smul_zero]

theorem Pj_norm (β : Bnd (fun _ : Fin 3 => n)) : ‖1 - Pj B β‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖(1 : Mat (Bl n ×ₗ A))‖ ≤ 1 := norm_le_of_ev zero_le_one fun φ => by rw [one_mulVec, one_pow, one_mul]
  have h2 : ‖Pj B β‖ ≤ 1 := by
    unfold Pj; refine (norm_mul_le _ _).trans ?_
    rw [emB_norm, emB_norm]; exact mul_le_one₀ B.p_norm (norm_nonneg _) B.p_norm
  linarith
/-- The norm of the second order. -/
def Nv : ℝ := 10 * NT ω * Cy B
theorem V2_norm (β β' : Bnd (fun _ : Fin 3 => n)) : ‖V2 B 𝒜 β β'‖ ≤ Nv B := by
  have t0 := NT_nonneg ω
  have c0 := Cy_nonneg B
  have tn := Tb_norm ω 𝒜 β
  have gn : ‖Gj B 𝒜 β‖ ≤ 4 * NT ω := by
    unfold Gj
    calc _ ≤ 2 * NT ω * 2 := (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul (Pj_norm B β) tn (norm_nonneg _) (by norm_num))) (Pj_norm B β) (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have x1 : ‖Tb ω 𝒜 β + Gj B 𝒜 β‖ ≤ 5 * NT ω := (norm_add_le _ _).trans (by linarith)
  have x2 : ‖yb B 𝒜 β' - (yb B 𝒜 β')ᴴ‖ ≤ 2 * Cy B := (norm_sub_le _ _).trans (by rw [Matrix.l2_opNorm_conjTranspose]; linarith [yb_norm B 𝒜 β'])
  have a1 := (norm_mul_le (Tb ω 𝒜 β + Gj B 𝒜 β) (yb B 𝒜 β' - (yb B 𝒜 β')ᴴ)).trans (mul_le_mul x1 x2 (norm_nonneg _) (by positivity))
  have a2 := (norm_mul_le (yb B 𝒜 β' - (yb B 𝒜 β')ᴴ) (Tb ω 𝒜 β + Gj B 𝒜 β)).trans (mul_le_mul x2 x1 (norm_nonneg _) (by positivity))
  unfold V2 Nv
  rw [norm_smul]
  have h : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h]
  have := norm_sub_le ((Tb ω 𝒜 β + Gj B 𝒜 β) * (yb B 𝒜 β' - (yb B 𝒜 β')ᴴ)) ((yb B 𝒜 β' - (yb B 𝒜 β')ᴴ) * (Tb ω 𝒜 β + Gj B 𝒜 β))
  linarith
end second

theorem s3_el (x : Site 3 (2 * n)) : s3 (Se B) x = emB (st x) B.S3 := by
  unfold s3 Se
  rw [← emB_H, ← map_mul, ← map_mul, ← map_sub, ← map_smul]; congr 2
  rw [B.Sm_H]; unfold PB.Sm PB.Sp; rw [kb_kb, kb_kb, B.unit_m, B.unit_p, one_smul, one_smul]

theorem PP2_el (b : Bond 3 (2 * n)) : PP2 (Pe B) b = Pj B (bE b) := by unfold PP2 Pj Pe; rw [bE_nx, bE_fst]

/-- **The magnet of the pairs.** -/
theorem mag_el (hJ : B.J0 ≠ 0) (𝒜 : Bond 3 (2 * n) → ℝ) (b : Bond 3 (2 * n)) :
    PP2 (Pe B) b * V2 B (fun β => 𝒜 (bE.symm β)) (bE b) (bE b) * PP2 (Pe B) b
      = ((-(B.J0 / 2) : ℝ) : ℂ) • (Complex.exp (Complex.I * 𝒜 b) • ((Se B b.1)ᴴ * Se B (tip b)) + conj (Complex.exp (Complex.I * 𝒜 b)) • ((Se B (tip b))ᴴ * Se B b.1))
      + ((B.J0 * B.an : ℝ) : ℂ) • (s3 (Se B) b.1 * s3 (Se B) (tip b)) + (B.c0 : ℂ) • PP2 (Pe B) b := by
  rw [PP2_el, Pb_V2 B _ _ hJ]
  congr 1
  have e : conj (Complex.exp (Complex.I * 𝒜 b)) = Complex.exp (-(Complex.I * 𝒜 b)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have e2 : (Se B (tip b))ᴴ * Se B b.1 = emB (st b.1) B.Sm * emB (st (tip b)) B.Sp := by
    have hne : st b.1 ≠ st (tip b) := by rw [← bE_nx, ← bE_fst]; exact nx_ne (bE b)
    unfold Se; rw [← emB_H, B.Sm_H]
    exact (emB_comm hne (Ez_Sm B) _).eq.symm
  unfold hb
  rw [bE_nx, bE_fst, s3_el, s3_el, e, e2]
  simp only [Equiv.symm_apply_apply]
  congr 1
  unfold Se; rw [← emB_H, B.Sm_H]; push_cast; rfl
end EM
