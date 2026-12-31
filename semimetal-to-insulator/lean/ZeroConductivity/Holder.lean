/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Hölder's inequality for the trace of a product of `2^(m+1)` matrices

`Sm m Y = Tr (Y* Y)^(2^m)`.  `holder`: `|Tr (Y_0 ⋯ Y_{N-1})|^N ≤ ∏ Sm m (Y_i)` with `N = 2^(m+1)`.  The proof puts neighbours together and
uses `|Tr (AB)^(2^m)|² ≤ Tr A^(2^(m+1)) Tr B^(2^(m+1))` for Hermitian `A`, `B`.  `trace_mono`: `0 ≤ A ≤ B` gives
`Tr A^(2^(m+1)) ≤ Tr B^(2^(m+1))`.
-/

open Matrix Finset
open scoped ComplexOrder

namespace ZeroConductivity

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The product `Y 0 * Y 1 * ⋯ * Y (k-1)`. -/
def PN (Y : ℕ → Matrix n n ℂ) : ℕ → Matrix n n ℂ
  | 0 => 1
  | k + 1 => PN Y k * Y k

/-- `Tr (Y* Y)^(2^m)`. -/
def Sm (m : ℕ) (Y : Matrix n n ℂ) : ℝ := (trace ((Yᴴ * Y) ^ 2 ^ m)).re

theorem PN_pair (Y : ℕ → Matrix n n ℂ) (k : ℕ) : PN Y (2 * k) = PN (fun i => Y (2 * i) * Y (2 * i + 1)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, PN, PN, ih, PN, mul_assoc]

theorem PN_const (X : Matrix n n ℂ) (k : ℕ) : PN (fun _ => X) k = X ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [PN, ih, pow_succ]

theorem prod_pair (f : ℕ → ℝ) (k : ℕ) : ∏ i ∈ range (2 * k), f i = ∏ i ∈ range k, f (2 * i) * f (2 * i + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, prod_range_succ, prod_range_succ, ih, prod_range_succ, mul_assoc]

/-- `Tr (XY)^k = Tr (YX)^k`. -/
theorem trace_pow_comm (X Y : Matrix n n ℂ) (k : ℕ) : trace ((X * Y) ^ k) = trace ((Y * X) ^ k) := by
  cases k with
  | zero => rw [pow_zero, pow_zero]
  | succ k =>
    have h : ∀ k, (X * Y) ^ (k + 1) = X * ((Y * X) ^ k * Y) := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, pow_succ (Y * X) k]; simp only [mul_assoc]
    rw [h, trace_mul_comm, pow_succ, mul_assoc]

theorem trace_sq (X : Matrix n n ℂ) : (trace (Xᴴ * X)).re = ∑ p : n × n, ‖X p.2 p.1‖ ^ 2 := by
  rw [trace, Complex.re_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [diag_apply, mul_apply, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The Cauchy-Schwarz inequality for the trace. -/
theorem trace_cs (X Y : Matrix n n ℂ) : ‖trace (Xᴴ * Y)‖ ^ 2 ≤ (trace (Xᴴ * X)).re * (trace (Yᴴ * Y)).re := by
  have h : ‖trace (Xᴴ * Y)‖ ≤ ∑ p : n × n, ‖X p.2 p.1‖ * ‖Y p.2 p.1‖ := by
    rw [trace, Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [diag_apply, mul_apply]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [conjTranspose_apply, norm_mul, norm_star]
  rw [trace_sq, trace_sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (sum_mul_sq_le_sq_mul_sq _ _ _)

theorem Sm_nonneg (m : ℕ) (Y : Matrix n n ℂ) : 0 ≤ Sm m Y :=
  (Complex.le_def.1 ((posSemidef_conjTranspose_mul_self Y).pow (2 ^ m)).trace_nonneg).1

theorem Sm_star (m : ℕ) (Y : Matrix n n ℂ) : Sm m Yᴴ = Sm m Y := by
  rw [Sm, Sm, conjTranspose_conjTranspose, trace_pow_comm]

theorem Sm_herm (m : ℕ) {A : Matrix n n ℂ} (h : A.IsHermitian) : Sm m A = (trace (A ^ 2 ^ (m + 1))).re := by
  rw [Sm, h.eq, ← pow_two, ← pow_mul, pow_succ' 2 m]

/-- The inequality for two Hermitian matrices, and the inequality for `2^(m+1)` matrices, together by induction. -/
theorem holder_aux (m : ℕ) :
    (∀ A B : Matrix n n ℂ, A.IsHermitian → B.IsHermitian →
      ‖trace ((A * B) ^ 2 ^ m)‖ ^ 2 ≤ (trace (A ^ 2 ^ (m + 1))).re * (trace (B ^ 2 ^ (m + 1))).re) ∧
    (∀ Y : ℕ → Matrix n n ℂ, ‖trace (PN Y (2 ^ (m + 1)))‖ ^ 2 ^ (m + 1) ≤ ∏ i ∈ range (2 ^ (m + 1)), Sm m (Y i)) := by
  have two : ∀ m, (∀ A B : Matrix n n ℂ, A.IsHermitian → B.IsHermitian →
      ‖trace ((A * B) ^ 2 ^ m)‖ ^ 2 ≤ (trace (A ^ 2 ^ (m + 1))).re * (trace (B ^ 2 ^ (m + 1))).re) →
      ∀ X Y : Matrix n n ℂ, Sm m (X * Y) ^ 2 ≤ Sm (m + 1) X * Sm (m + 1) Y := by
    intro m hL X Y
    have h := hL (Xᴴ * X) (Y * Yᴴ) (isHermitian_conjTranspose_mul_self X) (isHermitian_mul_conjTranspose_self Y)
    rw [trace_pow_comm Y Yᴴ] at h
    refine le_trans (pow_le_pow_left₀ (Sm_nonneg _ _) ?_ 2) h
    rw [Sm, conjTranspose_mul, show Yᴴ * Xᴴ * (X * Y) = Yᴴ * (Xᴴ * X * Y) by simp only [mul_assoc], trace_pow_comm, mul_assoc (Xᴴ * X)]
    exact (Complex.re_le_norm _)
  induction m with
  | zero =>
    constructor
    · intro A B hA hB
      have h := trace_cs A B
      rw [hA.eq, hB.eq] at h
      simpa [pow_two] using h
    · intro Y
      have h := trace_cs (Y 0)ᴴ (Y 1)
      rw [conjTranspose_conjTranspose, trace_mul_comm (Y 0) (Y 0)ᴴ] at h
      simpa [PN, prod_range_succ, Sm] using h
  | succ m ih =>
    obtain ⟨hL, hP⟩ := ih
    have hL' : ∀ A B : Matrix n n ℂ, A.IsHermitian → B.IsHermitian →
        ‖trace ((A * B) ^ 2 ^ (m + 1))‖ ^ 2 ≤ (trace (A ^ 2 ^ (m + 1 + 1))).re * (trace (B ^ 2 ^ (m + 1 + 1))).re := by
      intro A B hA hB
      have h1 := hP fun _ => A * B
      rw [PN_const, prod_const, card_range] at h1
      have h2 : ‖trace ((A * B) ^ 2 ^ (m + 1))‖ ≤ Sm m (A * B) := le_of_pow_le_pow_left₀ (by positivity) (Sm_nonneg _ _) h1
      have h3 : Sm m (A * B) ≤ ‖trace ((A ^ 2 * B ^ 2) ^ 2 ^ m)‖ := by
        rw [Sm, conjTranspose_mul, hA.eq, hB.eq, show B * A * (A * B) = B * (A ^ 2 * B) by rw [pow_two]; simp only [mul_assoc],
          trace_pow_comm, mul_assoc, ← pow_two]
        exact Complex.re_le_norm _
      have h4 := hL (A ^ 2) (B ^ 2) (hA.pow 2) (hB.pow 2)
      rw [← pow_mul, ← pow_mul, ← pow_succ' 2 (m + 1)] at h4
      exact (pow_le_pow_left₀ (norm_nonneg _) (h2.trans h3) 2).trans h4
    refine ⟨hL', fun Y => ?_⟩
    rw [pow_succ' 2 (m + 1), PN_pair, prod_pair, mul_comm 2, pow_mul]
    refine (pow_le_pow_left₀ (by positivity) (hP _) 2).trans ?_
    rw [← prod_pow]
    exact prod_le_prod₀ (fun i _ => sq_nonneg _) fun i _ => two m hL _ _

/-- **Hölder's inequality.** -/
theorem holder (m : ℕ) (Y : ℕ → Matrix n n ℂ) :
    ‖trace (PN Y (2 ^ (m + 1)))‖ ^ 2 ^ (m + 1) ≤ ∏ i ∈ range (2 ^ (m + 1)), Sm m (Y i) := (holder_aux m).2 Y

/-- `Tr PQ ≥ 0` for positive `P`, `Q`. -/
theorem trace_mul_psd {P Q : Matrix n n ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ (trace (P * Q)).re := by
  have h := hQ.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  set V := (hQ.1.eigenvectorUnitary : Matrix n n ℂ)
  have hX := hP.conjTranspose_mul_mul_same V
  have e : trace (P * Q) = ∑ i, (Vᴴ * P * V) i i * ((hQ.1.eigenvalues i : ℝ) : ℂ) := by
    refine (congrArg (fun M => trace (P * M)) h).trans ?_
    rw [← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, star_eq_conjTranspose, trace]
    refine sum_congr rfl fun i _ => ?_
    rw [diag_apply, mul_diagonal]; rfl
  rw [e, Complex.re_sum]
  refine sum_nonneg fun i _ => ?_
  rw [mul_comm, Complex.re_ofReal_mul]
  exact mul_nonneg (hQ.eigenvalues_nonneg i) (Complex.le_def.1 (hX.diag_nonneg (i := i))).1

/-- `0 ≤ A ≤ B` gives `Tr A^N ≤ Tr B^N`, `N = 2^(m+1)`. -/
theorem trace_mono (m : ℕ) {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.IsHermitian) (hAB : (B - A).PosSemidef) :
    (trace (A ^ 2 ^ (m + 1))).re ≤ (trace (B ^ 2 ^ (m + 1))).re := by
  obtain ⟨N, hN⟩ : ∃ N, 2 ^ (m + 1) = N + 1 := ⟨2 ^ (m + 1) - 1, (Nat.succ_pred_eq_of_pos (by positivity)).symm⟩
  have h := holder m fun i => if i < N then A else B
  have e1 : ∀ k ≤ N, PN (fun i => if i < N then A else B) k = A ^ k := fun k => by
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; rw [PN, ih (by omega), if_pos (by omega), pow_succ]
  rw [hN, PN, e1 N le_rfl, if_neg (lt_irrefl N), prod_range_succ, if_neg (lt_irrefl N),
    prod_congr rfl (fun i hi => by rw [if_pos (mem_range.1 hi)]), prod_const, card_range, Sm_herm m hA.1, Sm_herm m hB, hN] at h
  have hB0 : 0 ≤ (trace (B ^ (N + 1))).re := by rw [← hN, ← Sm_herm m hB]; exact Sm_nonneg _ _
  have hA0 : 0 ≤ (trace (A ^ (N + 1))).re := by rw [← hN, ← Sm_herm m hA.1]; exact Sm_nonneg _ _
  have h2 : (trace (A ^ (N + 1))).re ≤ ‖trace (A ^ N * B)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    have h3 := trace_mul_psd (hA.pow N) hAB
    rw [mul_sub, trace_sub, Complex.sub_re, ← pow_succ] at h3
    linarith
  rw [hN]
  rcases hA0.eq_or_lt with h0 | h0
  · rw [← h0]; exact hB0
  · have h4 := (pow_le_pow_left₀ hA0 h2 (N + 1)).trans h
    rw [pow_succ] at h4
    exact le_of_mul_le_mul_left h4 (by positivity)

/-- A contraction on the left does not increase `Sm`. -/
theorem Sm_contr_left (m : ℕ) {X : Matrix n n ℂ} (hX : (1 - Xᴴ * X).PosSemidef) (Y : Matrix n n ℂ) :
    Sm (m + 1) (X * Y) ≤ Sm (m + 1) Y := by
  rw [Sm, Sm]
  refine trace_mono m (posSemidef_conjTranspose_mul_self _) (isHermitian_conjTranspose_mul_self Y) ?_
  have h := hX.conjTranspose_mul_mul_same Y
  rwa [mul_sub, sub_mul, mul_one, show Yᴴ * (Xᴴ * X) * Y = (X * Y)ᴴ * (X * Y) by rw [conjTranspose_mul]; simp only [mul_assoc]] at h

theorem Sm_contr_right (m : ℕ) {X : Matrix n n ℂ} (hX : (1 - X * Xᴴ).PosSemidef) (Y : Matrix n n ℂ) :
    Sm (m + 1) (Y * X) ≤ Sm (m + 1) Y := by
  rw [← Sm_star, conjTranspose_mul, ← Sm_star (m + 1) Y]
  exact Sm_contr_left m (by rwa [conjTranspose_conjTranspose]) _

/-- `Sm` of a matrix with `Y* Y ≤ C`. -/
theorem Sm_le_card (m : ℕ) {Y : Matrix n n ℂ} {C : ℝ} (hY : ((C : ℂ) • (1 : Matrix n n ℂ) - Yᴴ * Y).PosSemidef) :
    Sm (m + 1) Y ≤ C ^ 2 ^ (m + 1) * Fintype.card n := by
  have hh : ((C : ℂ) • (1 : Matrix n n ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  refine (trace_mono m (posSemidef_conjTranspose_mul_self _) hh hY).trans (le_of_eq ?_)
  rw [smul_pow, one_pow, trace_smul, trace_one, smul_eq_mul, ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.ofReal_re]

end ZeroConductivity
