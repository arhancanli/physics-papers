/-
Copyright (c) 2027 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Matrix.Order

/-!
# The trace inequality behind the pairing inequality

For a square matrix `M` with `tr M*M = 1`, its two absolute values `L = (M M*)^(1/2)`, `R = (M* M)^(1/2)` and a Hermitian `O`
(`key`):  `(tr O M M* - tr O M* M)^2 ≤ tr L O L O + tr R O R O - 2 Re tr M* O M O`.
Proof: the block matrix `[[L, M], [M*, R]]` is positive semidefinite (`blockPos`), and for a positive matrix `B` and a Hermitian `O'`
the Cauchy-Schwarz inequality gives `(tr O' B^2)^2 ≤ tr B^2 * tr B O' B O'` (`weighted`).
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder ComplexConjugate

namespace Bilayer

section trace
variable {m : Type*} [Fintype m]

/-- The real part of the trace. -/
def rtr (A : Matrix m m ℂ) : ℝ := (trace A).re

theorem rtr_add (A B : Matrix m m ℂ) : rtr (A + B) = rtr A + rtr B := by simp [rtr]
theorem rtr_sub (A B : Matrix m m ℂ) : rtr (A - B) = rtr A - rtr B := by simp [rtr]
theorem rtr_neg (A : Matrix m m ℂ) : rtr (-A) = - rtr A := by simp [rtr]
theorem rtr_smul (t : ℝ) (A : Matrix m m ℂ) : rtr ((t : ℂ) • A) = t * rtr A := by simp [rtr]
theorem rtr_comm (A B : Matrix m m ℂ) : rtr (A * B) = rtr (B * A) := by rw [rtr, trace_mul_comm, rtr]
theorem rtr_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix m m ℂ) : rtr (∑ i ∈ s, f i) = ∑ i ∈ s, rtr (f i) := by
  simp [rtr, trace_sum]

theorem trace_self (M : Matrix m m ℂ) : trace (Mᴴ * M) = ((∑ j, ∑ i, ‖M i j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [trace, diag_apply, mul_apply, conjTranspose_apply, Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

theorem rtr_self (M : Matrix m m ℂ) : rtr (Mᴴ * M) = ∑ j, ∑ i, ‖M i j‖ ^ 2 := by
  rw [rtr, trace_self, Complex.ofReal_re]

theorem rtr_self_nonneg (M : Matrix m m ℂ) : 0 ≤ rtr (Mᴴ * M) := by rw [rtr_self]; positivity

theorem trace_eq_rtr (M : Matrix m m ℂ) : trace (Mᴴ * M) = (rtr (Mᴴ * M) : ℂ) := by rw [rtr_self, trace_self]

/-- Cauchy-Schwarz for Hermitian matrices. -/
theorem rtr_cs {X Y : Matrix m m ℂ} (hX : Xᴴ = X) (hY : Yᴴ = Y) : rtr (X * Y) ^ 2 ≤ rtr (Y * Y) * rtr (X * X) := by
  have h : ∀ t : ℝ, 0 ≤ rtr (Y * Y) * (t * t) + (-2 * rtr (X * Y)) * t + rtr (X * X) := by
    intro t
    have h0 := rtr_self_nonneg (X - (t : ℂ) • Y)
    have e : (X - (t : ℂ) • Y)ᴴ * (X - (t : ℂ) • Y)
        = X * X - (t : ℂ) • (X * Y) - (t : ℂ) • (Y * X) + (t : ℂ) • ((t : ℂ) • (Y * Y)) := by
      rw [conjTranspose_sub, conjTranspose_smul, hX, hY, Complex.star_def, Complex.conj_ofReal]
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub]
      abel
    rw [e, rtr_add, rtr_sub, rtr_sub, rtr_smul, rtr_smul, rtr_smul, rtr_smul, rtr_comm Y X] at h0
    linarith
  have := discrim_le_zero h
  rw [discrim] at this
  nlinarith

theorem rtr_fromBlocks (A B C D : Matrix m m ℂ) : rtr (fromBlocks A B C D) = rtr A + rtr D := by
  simp [rtr, trace, Fintype.sum_sum_type]

end trace

section roots
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The positive square root. -/
noncomputable def psqrt (A : Matrix m m ℂ) : Matrix m m ℂ := CFC.sqrt A

theorem psqrt_psd (A : Matrix m m ℂ) : (psqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
theorem psqrt_star (A : Matrix m m ℂ) : (psqrt A)ᴴ = psqrt A := (psqrt_psd A).1
theorem psqrt_mul {A : Matrix m m ℂ} (h : A.PosSemidef) : psqrt A * psqrt A = A :=
  CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr h)

theorem weighted {B O : Matrix m m ℂ} (hB : B.PosSemidef) (hO : Oᴴ = O) :
    rtr (O * (B * B)) ^ 2 ≤ rtr (B * B) * rtr (B * O * (B * O)) := by
  obtain ⟨S, hs, hS⟩ : ∃ S : Matrix m m ℂ, Sᴴ = S ∧ S * S = B := ⟨psqrt B, psqrt_star B, psqrt_mul hB⟩
  have hZ : (S * O * S)ᴴ = S * O * S := by rw [conjTranspose_mul, conjTranspose_mul, hs, hO, mul_assoc]
  have h := rtr_cs hZ hB.1
  have e1 : rtr (S * O * S * B) = rtr (O * (B * B)) := by
    rw [← hS, mul_assoc S O S, mul_assoc S, rtr_comm]; simp only [mul_assoc]
  have e2 : rtr (S * O * S * (S * O * S)) = rtr (B * O * (B * O)) := by
    rw [← hS, mul_assoc S O S, mul_assoc S, rtr_comm]
    have : O * S * (S * (O * S)) * S = O * (S * (S * (O * (S * S)))) := by simp only [mul_assoc]
    rw [this, rtr_comm]; simp only [mul_assoc]
  rwa [e1, e2] at h

/-- `[[ |M*|, M ], [ M*, |M| ]]` is positive semidefinite. -/
theorem blockPos (M : Matrix m m ℂ) : (fromBlocks (psqrt (M * Mᴴ)) M Mᴴ (psqrt (Mᴴ * M))).PosSemidef := by
  have hLL := psqrt_mul (posSemidef_self_mul_conjTranspose M)
  have hRR := psqrt_mul (posSemidef_conjTranspose_mul_self M)
  have hL := psqrt_psd (M * Mᴴ)
  have hR := psqrt_psd (Mᴴ * M)
  generalize psqrt (M * Mᴴ) = L at *
  generalize psqrt (Mᴴ * M) = R at *
  have hX : IsSelfAdjoint (fromBlocks 0 M Mᴴ 0 : Matrix (m ⊕ m) (m ⊕ m) ℂ) := by
    change (fromBlocks 0 M Mᴴ 0 : Matrix (m ⊕ m) (m ⊕ m) ℂ)ᴴ = _
    rw [fromBlocks_conjTranspose]; simp
  obtain ⟨P, Q, hP, hQ, hs, h1, h2⟩ : ∃ P Q : Matrix (m ⊕ m) (m ⊕ m) ℂ,
      0 ≤ P ∧ 0 ≤ Q ∧ P - Q = fromBlocks 0 M Mᴴ 0 ∧ P * Q = 0 ∧ Q * P = 0 :=
    ⟨_, _, CFC.posPart_nonneg _, CFC.negPart_nonneg _, CFC.posPart_sub_negPart _ hX, CFC.posPart_mul_negPart _,
      CFC.negPart_mul_posPart _⟩
  have hA : (fromBlocks L 0 0 R : Matrix (m ⊕ m) (m ⊕ m) ℂ).PosSemidef := by
    have e : (fromBlocks L 0 0 R : Matrix (m ⊕ m) (m ⊕ m) ℂ)
        = (fromBlocks (psqrt L) 0 0 (psqrt R))ᴴ * fromBlocks (psqrt L) 0 0 (psqrt R) := by
      rw [fromBlocks_conjTranspose, fromBlocks_multiply, psqrt_star, psqrt_star, psqrt_mul hL, psqrt_mul hR]; simp
    rw [e]; exact posSemidef_conjTranspose_mul_self _
  have sq : (fromBlocks L 0 0 R : Matrix (m ⊕ m) (m ⊕ m) ℂ) * fromBlocks L 0 0 R = (P + Q) * (P + Q) := by
    have a : (P + Q) * (P + Q) = (P - Q) * (P - Q) := by
      simp only [add_mul, mul_add, sub_mul, mul_sub, h1, h2]; abel
    rw [a, hs, fromBlocks_multiply, fromBlocks_multiply]; simp [hLL, hRR]
  have hE := (CFC.mul_self_eq_mul_self_iff _ _ (Matrix.nonneg_iff_posSemidef.mpr hA) (add_nonneg hP hQ)).mp sq
  have hB : (fromBlocks L M Mᴴ R : Matrix (m ⊕ m) (m ⊕ m) ℂ) = P + P := by
    have : (fromBlocks L M Mᴴ R : Matrix (m ⊕ m) (m ⊕ m) ℂ) = fromBlocks L 0 0 R + fromBlocks 0 M Mᴴ 0 := by
      rw [fromBlocks_add]; simp
    rw [this, hE, ← hs]; abel
  rw [hB]; exact Matrix.nonneg_iff_posSemidef.mp (add_nonneg hP hP)

/-- **The decisive inequality**, with its remainder. -/
theorem key (M O : Matrix m m ℂ) (hO : Oᴴ = O) (h1 : rtr (Mᴴ * M) = 1) :
    (rtr (O * (M * Mᴴ)) - rtr (O * (Mᴴ * M))) ^ 2 ≤
      rtr (psqrt (M * Mᴴ) * O * (psqrt (M * Mᴴ) * O)) + rtr (psqrt (Mᴴ * M) * O * (psqrt (Mᴴ * M) * O))
        - 2 * rtr (Mᴴ * O * M * O) := by
  have hLL := psqrt_mul (posSemidef_self_mul_conjTranspose M)
  have hRR := psqrt_mul (posSemidef_conjTranspose_mul_self M)
  have hB := blockPos M
  generalize psqrt (M * Mᴴ) = L at *
  generalize psqrt (Mᴴ * M) = R at *
  have hO' : (fromBlocks O 0 0 (-O))ᴴ = fromBlocks O 0 0 (-O) := by rw [fromBlocks_conjTranspose]; simp [hO]
  have h := weighted hB hO'
  have e1 : rtr (fromBlocks O 0 0 (-O) * (fromBlocks L M Mᴴ R * fromBlocks L M Mᴴ R))
      = 2 * (rtr (O * (M * Mᴴ)) - rtr (O * (Mᴴ * M))) := by
    simp only [fromBlocks_multiply, rtr_fromBlocks, hLL, hRR, zero_mul, add_zero, zero_add, neg_mul, mul_add, rtr_add, rtr_neg]
    ring
  have e2 : rtr (fromBlocks L M Mᴴ R * fromBlocks L M Mᴴ R) = 4 := by
    simp only [fromBlocks_multiply, rtr_fromBlocks, hLL, hRR, rtr_add]
    rw [rtr_comm M Mᴴ, h1]; norm_num
  have e3 : rtr (fromBlocks L M Mᴴ R * fromBlocks O 0 0 (-O) * (fromBlocks L M Mᴴ R * fromBlocks O 0 0 (-O)))
      = rtr (L * O * (L * O)) + rtr (R * O * (R * O)) - 2 * rtr (Mᴴ * O * M * O) := by
    simp only [fromBlocks_multiply, rtr_fromBlocks, mul_zero, zero_add, add_zero, mul_neg, neg_mul, neg_neg, rtr_add, rtr_neg]
    rw [rtr_comm (M * O) (Mᴴ * O), ← mul_assoc (Mᴴ * O) M O]; ring
  rw [e1, e2, e3] at h
  nlinarith

end roots
end Bilayer
