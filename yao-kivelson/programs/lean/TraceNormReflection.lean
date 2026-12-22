/-
Trace-norm reflection inequality.

For Hermitian `X Y` and positive semidefinite `K` (complex matrices over a finite index type),
  tn [[X, K], [K, Y]] ≤ (1/2) tn [[X, K], [K, -X]] + (1/2) tn [[-Y, K], [K, Y]],
where `tn M` is the sum of the absolute values of the eigenvalues of the Hermitian matrix `M`.

Main statements: `trace_norm_reflection`, `majorana_reflection`, `majorana_reflection_diagonal`.
Red control: `reflection_false_for_hermitian_K`.
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic

open Matrix
open scoped ComplexOrder MatrixOrder

namespace TraceNormReflection

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Trace norm of a Hermitian matrix: the sum of the absolute values of its eigenvalues. -/
noncomputable def tn (M : Matrix m m ℂ) (hM : M.IsHermitian) : ℝ :=
  ∑ i, |hM.eigenvalues i|

omit [Fintype m] [DecidableEq m] in
lemma isHermitian_iff_star {M : Matrix m m ℂ} : M.IsHermitian ↔ star M = M := Iff.rfl

omit [Fintype m] [DecidableEq m] in
lemma eq_zero_of_eq_neg {A : Matrix m m ℂ} (h : A = -A) : A = 0 := by
  ext i j
  have h1 : A i j = -A i j := congrFun (congrFun h i) j
  exact self_eq_neg.1 h1

omit [DecidableEq n] in
lemma trace_blocks (A B C D : Matrix n n ℂ) :
    trace (fromBlocks A B C D) = trace A + trace D := by
  simp [trace, Fintype.sum_sum_type]

/-- Unitary diagonalisation in plain matrix form. -/
lemma exists_diag (M : Matrix m m ℂ) (hM : M.IsHermitian) :
    ∃ U : Matrix m m ℂ, star U * U = 1 ∧ U * star U = 1 ∧
      M = U * diagonal (fun i => (hM.eigenvalues i : ℂ)) * star U := by
  refine ⟨hM.eigenvectorUnitary, Unitary.coe_star_mul_self _, Unitary.coe_mul_star_self _, ?_⟩
  have h := hM.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

/-- Step (a), upper bound: `Re Tr (M W) ≤ tn M` for unitary `W`. -/
lemma re_trace_mul_le (M : Matrix m m ℂ) (hM : M.IsHermitian) (W : Matrix m m ℂ)
    (hW : W ∈ unitaryGroup m ℂ) : (trace (M * W)).re ≤ tn M hM := by
  obtain ⟨U, h1, h2, h3⟩ := exists_diag M hM
  have hU : U ∈ unitaryGroup m ℂ := mem_unitaryGroup_iff.2 h2
  have hVu : star U * W * U ∈ unitaryGroup m ℂ := mul_mem (mul_mem (Unitary.star_mem hU) hW) hU
  have ht : trace (M * W)
      = trace (diagonal (fun i => (hM.eigenvalues i : ℂ)) * (star U * W * U)) := by
    conv_lhs => rw [h3]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [ht, trace, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hb := entry_norm_bound_of_unitary hVu i i
  rw [diag_apply, diagonal_mul, Complex.re_ofReal_mul]
  calc hM.eigenvalues i * ((star U * W * U) i i).re
      ≤ |hM.eigenvalues i * ((star U * W * U) i i).re| := le_abs_self _
    _ = |hM.eigenvalues i| * |((star U * W * U) i i).re| := abs_mul _ _
    _ ≤ |hM.eigenvalues i| * 1 := by
        gcongr
        exact (Complex.abs_re_le_norm _).trans hb
    _ = |hM.eigenvalues i| := mul_one _

/-- Step (a), attainment: a Hermitian `W` with `W * W = 1` and `Tr (M W) = tn M`. -/
lemma exists_sign (M : Matrix m m ℂ) (hM : M.IsHermitian) :
    ∃ W : Matrix m m ℂ, W.IsHermitian ∧ W * W = 1 ∧ (trace (M * W)).re = tn M hM := by
  obtain ⟨U, h1, h2, h3⟩ := exists_diag M hM
  let s : m → ℂ := fun i => if 0 ≤ hM.eigenvalues i then 1 else -1
  have hs : star s = s := by
    ext i
    by_cases h : 0 ≤ hM.eigenvalues i <;> simp [s, h]
  have hss : diagonal s * diagonal s = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    by_cases h : 0 ≤ hM.eigenvalues i <;> simp [s, h]
  refine ⟨U * diagonal s * star U, ?_, ?_, ?_⟩
  · rw [isHermitian_iff_star, star_mul, star_mul, star_star, star_eq_conjTranspose (diagonal s),
      diagonal_conjTranspose, hs, Matrix.mul_assoc]
  · have : U * diagonal s * star U * (U * diagonal s * star U)
        = U * (diagonal s * (star U * U) * diagonal s) * star U := by
      simp only [Matrix.mul_assoc]
    rw [this, h1, Matrix.mul_one, hss, Matrix.mul_one, h2]
  · have ht : trace (M * (U * diagonal s * star U))
        = trace (diagonal (fun i => (hM.eigenvalues i : ℂ)) * diagonal s) := by
      have e : M * (U * diagonal s * star U)
          = U * (diagonal (fun i => (hM.eigenvalues i : ℂ)) * (star U * U) * diagonal s
              * star U) := by
        conv_lhs => rw [h3]
        simp only [Matrix.mul_assoc]
      rw [e, h1, Matrix.mul_one, Matrix.trace_mul_comm, Matrix.mul_assoc, h1, Matrix.mul_one]
    rw [ht, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : 0 ≤ hM.eigenvalues i
    · simp [s, h, abs_of_nonneg h]
    · simp [s, h, abs_of_neg (not_le.1 h)]

/-- `tn` agrees with the trace of the functional-calculus absolute value `|M| = (M* M)^(1/2)`. -/
theorem tn_eq_trace_abs (M : Matrix m m ℂ) (hM : M.IsHermitian) :
    ((tn M hM : ℝ) : ℂ) = trace (CFC.abs M) := by
  have hc : CFC.abs M = hM.cfc (fun x => ‖x‖) := by
    rw [CFC.abs_eq_cfc_norm M hM.isSelfAdjoint, hM.cfc_eq]
  rw [hc, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal, tn]
  simp

/-- The trace of a product of two positive semidefinite matrices is nonnegative. -/
lemma re_trace_mul_nonneg {K N : Matrix m m ℂ} (hK : K.PosSemidef) (hN : N.PosSemidef) :
    0 ≤ (trace (K * N)).re := by
  have hK0 : 0 ≤ K := nonneg_iff_posSemidef.2 hK
  have hs : (CFC.sqrt K).IsHermitian :=
    (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg K)).isHermitian
  have h := (hN.mul_mul_conjTranspose_same (CFC.sqrt K)).trace_nonneg
  rw [hs.eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self K hK0] at h
  exact (Complex.le_def.1 h).1

/-- Steps (c) and (f): square roots `S`, `S'` of `Q Q*` and `Q* Q`, their commutation with
everything commuting with `Q Q*`, `Q* Q`, and positivity of `S + S' - Q - Q*`. -/
lemma exists_sqrt_blocks (Q : Matrix n n ℂ) :
    ∃ S S' : Matrix n n ℂ, S.IsHermitian ∧ S'.IsHermitian ∧ S * S = Q * Qᴴ ∧ S' * S' = Qᴴ * Q ∧
      (∀ P R : Matrix n n ℂ, P * (Q * Qᴴ) = (Q * Qᴴ) * P → R * (Qᴴ * Q) = (Qᴴ * Q) * R →
        S * P = P * S ∧ S' * R = R * S') ∧
      (S + S' - Q - Qᴴ).PosSemidef := by
  set T : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks 0 Q Qᴴ 0 with hT
  have hTh : T.IsHermitian := by
    rw [hT, IsHermitian, fromBlocks_conjTranspose]; simp
  have hTT : star T * T = fromBlocks (Q * Qᴴ) 0 0 (Qᴴ * Q) := by
    rw [isHermitian_iff_star.1 hTh, hT, fromBlocks_multiply]; simp
  set A := CFC.abs T with hA
  have hAA : A * A = fromBlocks (Q * Qᴴ) 0 0 (Qᴴ * Q) := by rw [hA, CFC.abs_mul_abs, hTT]
  have hAc : ∀ B, Commute (star T * T) B → Commute A B := fun B h => h.cfcₙ_nnreal _
  have hAh : A.IsHermitian := (nonneg_iff_posSemidef.1 (CFC.abs_nonneg T)).isHermitian
  have hAT : (A - T).PosSemidef := by
    rw [← nonneg_iff_posSemidef, hA, CFC.abs_sub_self T hTh.isSelfAdjoint]
    exact smul_nonneg (by norm_num) (CFC.negPart_nonneg T)
  have hAb : A = fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂ :=
    (fromBlocks_toBlocks A).symm
  have hJ : Commute A (fromBlocks 1 0 0 (-1)) := by
    apply hAc
    rw [hTT, Commute, SemiconjBy, fromBlocks_multiply, fromBlocks_multiply]; simp
  have h12 : A.toBlocks₁₂ = 0 ∧ A.toBlocks₂₁ = 0 := by
    have h := hJ.eq
    rw [hAb, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h
    simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.one_mul, Matrix.zero_mul, zero_add, add_zero] at h
    exact ⟨eq_zero_of_eq_neg h.2.1.symm, eq_zero_of_eq_neg h.2.2.1⟩
  set S := A.toBlocks₁₁ with hS
  set S' := A.toBlocks₂₂ with hS'
  have hAd : A = fromBlocks S 0 0 S' := by rw [hAb, h12.1, h12.2]
  have hh := hAh
  rw [hAd, IsHermitian, fromBlocks_conjTranspose, fromBlocks_inj] at hh
  have hsq := hAA
  rw [hAd, fromBlocks_multiply, fromBlocks_inj] at hsq
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero] at hsq
  refine ⟨S, S', hh.1, hh.2.2.2, hsq.1, hsq.2.2.2, ?_, ?_⟩
  · intro P R hP hR
    have hD : Commute A (fromBlocks P 0 0 R) := by
      apply hAc
      rw [hTT, Commute, SemiconjBy, fromBlocks_multiply, fromBlocks_multiply]
      simp [hP, hR]
    have h := hD.eq
    rw [hAd, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h
    simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero] at h
    exact ⟨h.1, h.2.2.2⟩
  · have h := hAT.mul_mul_conjTranspose_same (fromCols (1 : Matrix n n ℂ) (1 : Matrix n n ℂ))
    have e : fromCols (1 : Matrix n n ℂ) (1 : Matrix n n ℂ) * (A - T)
        * (fromCols (1 : Matrix n n ℂ) (1 : Matrix n n ℂ))ᴴ = S + S' - Q - Qᴴ := by
      rw [hAd, hT, conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.mul_sub,
        fromCols_mul_fromBlocks, fromCols_mul_fromBlocks, Matrix.sub_mul,
        fromCols_mul_fromRows, fromCols_mul_fromRows]
      simp only [Matrix.one_mul, Matrix.mul_zero, conjTranspose_one, Matrix.mul_one, zero_add,
        add_zero]
      abel
    rwa [e] at h

/-- Trace-norm reflection inequality, in terms of `tn`. -/
theorem tn_reflection (X Y K : Matrix n n ℂ) (hK : K.PosSemidef)
    (h : (fromBlocks X K K Y).IsHermitian) (hX : (fromBlocks X K K (-X)).IsHermitian)
    (hY : (fromBlocks (-Y) K K Y).IsHermitian) :
    tn _ h ≤ (1 / 2) * tn _ hX + (1 / 2) * tn _ hY := by
  -- step (b)
  obtain ⟨W, hWh, hWW, hWt⟩ := exists_sign _ h
  obtain ⟨P, Q, Q', R, rfl⟩ : ∃ P Q Q' R, W = fromBlocks P Q Q' R :=
    ⟨_, _, _, _, (fromBlocks_toBlocks W).symm⟩
  rw [IsHermitian, fromBlocks_conjTranspose, fromBlocks_inj] at hWh
  obtain ⟨hPh, -, hQ', hRh⟩ := hWh
  subst hQ'
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at hWW
  obtain ⟨e11, -, -, e22⟩ := hWW
  -- step (c)
  obtain ⟨S, S', hSh, hSh', hSS, hSS', hcomm, hN⟩ := exists_sqrt_blocks Q
  have hQQ : Q * Qᴴ = 1 - P * P := eq_sub_of_add_eq' e11
  have hQQ' : Qᴴ * Q = 1 - R * R := eq_sub_of_add_eq e22
  obtain ⟨hSP, hSR⟩ := hcomm P R
    (by rw [hQQ]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.mul_assoc])
    (by rw [hQQ']; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.mul_assoc])
  have u1 : fromBlocks P S S (-P) ∈ unitaryGroup (n ⊕ n) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, fromBlocks_conjTranspose, conjTranspose_neg,
      hPh, hSh.eq, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
    refine ⟨by rw [hSS, hQQ]; abel, by rw [Matrix.mul_neg, hSP]; abel,
      by rw [Matrix.neg_mul, hSP]; abel, by rw [hSS, hQQ, Matrix.neg_mul, Matrix.mul_neg]; abel⟩
  have u2 : fromBlocks (-R) S' S' R ∈ unitaryGroup (n ⊕ n) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, fromBlocks_conjTranspose, conjTranspose_neg,
      hRh, hSh'.eq, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
    refine ⟨by rw [hSS', hQQ', Matrix.neg_mul, Matrix.mul_neg]; abel,
      by rw [Matrix.neg_mul, hSR]; abel,
      by rw [Matrix.mul_neg, hSR]; abel, by rw [hSS', hQQ']; abel⟩
  -- step (d)
  have d1 := re_trace_mul_le _ hX _ u1
  have d2 := re_trace_mul_le _ hY _ u2
  -- step (f)
  have f := re_trace_mul_nonneg hK hN
  -- step (e) and conclusion
  rw [← hWt]
  rw [fromBlocks_multiply, trace_blocks] at d1 d2 ⊢
  simp only [Matrix.mul_add, Matrix.mul_sub, trace_add, trace_sub, Matrix.neg_mul, Matrix.mul_neg,
    neg_neg, Complex.add_re, Complex.sub_re] at d1 d2 f ⊢
  linarith

/-- **Trace-norm reflection inequality**, with the trace norms written out as sums of absolute
values of eigenvalues. -/
theorem trace_norm_reflection (X Y K : Matrix n n ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hK : K.PosSemidef) :
    ∑ i, |(IsHermitian.fromBlocks hX hK.isHermitian hY :
        (fromBlocks X K K Y).IsHermitian).eigenvalues i|
      ≤ (1 / 2) * ∑ i, |(IsHermitian.fromBlocks hX hK.isHermitian hX.neg :
          (fromBlocks X K K (-X)).IsHermitian).eigenvalues i|
        + (1 / 2) * ∑ i, |(IsHermitian.fromBlocks hY.neg hK.isHermitian hY :
          (fromBlocks (-Y) K K Y).IsHermitian).eigenvalues i| :=
  tn_reflection X Y K hK _ _ _

/-! ### Unitary invariance and the real antisymmetric (Majorana) form -/

lemma tn_le_conj (M N U : Matrix m m ℂ) (hM : M.IsHermitian) (hN : N.IsHermitian)
    (hU : U ∈ unitaryGroup m ℂ) (h : N = U * M * star U) : tn M hM ≤ tn N hN := by
  obtain ⟨W, hWh, hWW, hWt⟩ := exists_sign M hM
  have hW : W ∈ unitaryGroup m ℂ := by
    rw [mem_unitaryGroup_iff, isHermitian_iff_star.1 hWh, hWW]
  have h1 : star U * U = 1 := mem_unitaryGroup_iff'.1 hU
  have hb := re_trace_mul_le N hN (U * W * star U) (mul_mem (mul_mem hU hW) (Unitary.star_mem hU))
  have e : N * (U * W * star U) = U * (M * (star U * U) * W * star U) := by
    rw [h]; simp only [Matrix.mul_assoc]
  rw [e, h1, Matrix.mul_one, Matrix.trace_mul_comm, Matrix.mul_assoc, h1, Matrix.mul_one,
    hWt] at hb
  exact hb

/-- `tn` is invariant under unitary conjugation. -/
lemma tn_conj (M N U : Matrix m m ℂ) (hM : M.IsHermitian) (hN : N.IsHermitian)
    (hU : U ∈ unitaryGroup m ℂ) (h : N = U * M * star U) : tn M hM = tn N hN := by
  refine le_antisymm (tn_le_conj M N U hM hN hU h) (tn_le_conj N M (star U) hN hM (Unitary.star_mem hU) ?_)
  have h1 : star U * U = 1 := mem_unitaryGroup_iff'.1 hU
  rw [h, star_star]
  calc M = (star U * U) * M * (star U * U) := by rw [h1, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

lemma tn_congr {M N : Matrix m m ℂ} (h : M = N) (hM : M.IsHermitian) (hN : N.IsHermitian) :
    tn M hM = tn N hN := by subst h; rfl

/-- Conjugation by `diag (1, i)` removes the factor `i` from the off-diagonal blocks. -/
lemma tn_I_blocks (X Y K : Matrix n n ℂ)
    (h : (fromBlocks X (Complex.I • K) (-(Complex.I • K)) Y).IsHermitian)
    (h' : (fromBlocks X K K Y).IsHermitian) : tn _ h = tn _ h' := by
  refine tn_conj _ _ (fromBlocks 1 0 0 (Complex.I • 1)) h h' ?_ ?_
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose, fromBlocks_conjTranspose,
      fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
    simp [smul_smul]
  · rw [star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply,
      fromBlocks_inj]
    simp [smul_smul]

/-- Conjugation by `diag (1, -1)` flips the sign of the off-diagonal blocks. -/
lemma tn_neg_blocks (X Y K : Matrix n n ℂ) (h : (fromBlocks X (-K) (-K) Y).IsHermitian)
    (h' : (fromBlocks X K K Y).IsHermitian) : tn _ h = tn _ h' := by
  refine tn_conj _ _ (fromBlocks 1 0 0 (-1)) h h' ?_ ?_
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose, fromBlocks_conjTranspose,
      fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
    simp
  · rw [star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply,
      fromBlocks_inj]
    simp

omit [Fintype n] [DecidableEq n] in
lemma I_smul_map_fromBlocks (A B K : Matrix n n ℝ) :
    Complex.I • (fromBlocks A K (-K) B).map Complex.ofReal
      = fromBlocks (Complex.I • A.map Complex.ofReal) (Complex.I • K.map Complex.ofReal)
        (-(Complex.I • K.map Complex.ofReal)) (Complex.I • B.map Complex.ofReal) := by
  ext (i | i) (j | j) <;> simp

omit [Fintype m] [DecidableEq m] in
/-- `i A` is Hermitian for real antisymmetric `A`. -/
lemma isHermitian_I_smul {A : Matrix m m ℝ} (hA : Aᵀ = -A) :
    (Complex.I • A.map Complex.ofReal).IsHermitian := by
  ext i j
  have h : A j i = -A i j := by simpa using congrFun (congrFun hA i) j
  simp [h]

omit [Fintype n] [DecidableEq n] in
/-- `[[A, K], [-Kᵀ, B]]` is antisymmetric when `A` and `B` are. -/
lemma antisymm_blocks {A B : Matrix n n ℝ} (hA : Aᵀ = -A) (hB : Bᵀ = -B) (K : Matrix n n ℝ) :
    (fromBlocks A K (-Kᵀ) B)ᵀ = -fromBlocks A K (-Kᵀ) B := by
  rw [fromBlocks_transpose, fromBlocks_neg, transpose_neg, hA, hB, transpose_transpose, neg_neg]

omit [Fintype n] [DecidableEq n] in
lemma antisymm_neg {A : Matrix n n ℝ} (hA : Aᵀ = -A) : (-A)ᵀ = -(-A) := by
  rw [transpose_neg, hA]

lemma posSemidef_map {K : Matrix n n ℝ} (hK : K.PosSemidef) :
    (K.map Complex.ofReal).PosSemidef := by
  have hK0 : 0 ≤ K := nonneg_iff_posSemidef.2 hK
  have hs : (CFC.sqrt K).IsHermitian :=
    (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg K)).isHermitian
  have e : K.map Complex.ofReal
      = ((CFC.sqrt K).map Complex.ofReal)ᴴ * (CFC.sqrt K).map Complex.ofReal := by
    have hh : ((CFC.sqrt K).map Complex.ofReal)ᴴ = (CFC.sqrt K).map Complex.ofReal := by
      ext i j
      have := congrFun (congrFun hs.eq i) j
      simp only [conjTranspose_apply, star_trivial] at this
      simp [this]
    rw [hh]
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self K hK0]
    ext i j
    simp [Matrix.mul_apply]
  rw [e]
  exact posSemidef_conjTranspose_mul_self _

/-- Auxiliary form of `majorana_reflection`, for arbitrary Hermiticity proofs. -/
theorem majorana_reflection_aux (AL AR K : Matrix n n ℝ) (hL : ALᵀ = -AL) (hR : ARᵀ = -AR)
    (hK : K.PosSemidef)
    (h : (Complex.I • (fromBlocks AL K (-K) AR).map Complex.ofReal).IsHermitian)
    (h1 : (Complex.I • (fromBlocks AL K (-K) (-AL)).map Complex.ofReal).IsHermitian)
    (h2 : (Complex.I • (fromBlocks (-AR) K (-K) AR).map Complex.ofReal).IsHermitian) :
    ∑ i, |h.eigenvalues i|
      ≤ (1 / 2) * ∑ i, |h1.eigenvalues i| + (1 / 2) * ∑ i, |h2.eigenvalues i| := by
  have hKc := posSemidef_map hK
  have hXL := isHermitian_I_smul hL
  have hXR := isHermitian_I_smul hR
  have key := tn_reflection _ _ _ hKc (IsHermitian.fromBlocks hXL hKc.isHermitian hXR)
    (IsHermitian.fromBlocks hXL hKc.isHermitian hXL.neg)
    (IsHermitian.fromBlocks hXR.neg hKc.isHermitian hXR)
  have nmap : ∀ A : Matrix n n ℝ, Complex.I • (-A).map Complex.ofReal
      = -(Complex.I • A.map Complex.ofReal) := by
    intro A; ext i j; simp
  have g : ∀ (A B : Matrix n n ℝ) (X Y : Matrix n n ℂ)
      (_ : Complex.I • A.map Complex.ofReal = X) (_ : Complex.I • B.map Complex.ofReal = Y)
      (hh : (Complex.I • (fromBlocks A K (-K) B).map Complex.ofReal).IsHermitian)
      (h' : (fromBlocks X (K.map Complex.ofReal) (K.map Complex.ofReal) Y).IsHermitian),
      tn _ hh = tn _ h' := by
    intro A B X Y hX hY hh h'
    subst hX hY
    have hc := hh
    rw [I_smul_map_fromBlocks] at hc
    rw [tn_congr (I_smul_map_fromBlocks A B K) hh hc, tn_I_blocks _ _ _ hc h']
  rw [← g AL AR _ _ rfl rfl h, ← g AL (-AL) _ _ rfl (nmap AL) h1,
    ← g (-AR) AR _ _ (nmap AR) rfl h2] at key
  exact key

/-- Corollary for real antisymmetric matrices `A = [[A_L, K], [-Kᵀ, A_R]]` with `K` real positive
semidefinite; `∑ |eigenvalues (i A)|` is the trace norm of `A`. -/
theorem majorana_reflection (AL AR K : Matrix n n ℝ) (hL : ALᵀ = -AL) (hR : ARᵀ = -AR)
    (hK : K.PosSemidef) :
    ∑ i, |(isHermitian_I_smul (antisymm_blocks hL hR K)).eigenvalues i|
      ≤ (1 / 2) * ∑ i, |(isHermitian_I_smul
            (antisymm_blocks hL (antisymm_neg hL) K)).eigenvalues i|
        + (1 / 2) * ∑ i, |(isHermitian_I_smul
            (antisymm_blocks (antisymm_neg hR) hR K)).eigenvalues i| := by
  have ht : Kᵀ = K := by
    have := hK.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have h := isHermitian_I_smul (antisymm_blocks hL hR K)
  have h1 := isHermitian_I_smul (antisymm_blocks hL (antisymm_neg hL) K)
  have h2 := isHermitian_I_smul (antisymm_blocks (antisymm_neg hR) hR K)
  suffices H : ∀ (K' : Matrix n n ℝ) (_ : K' = K)
      (h : (Complex.I • (fromBlocks AL K (-K') AR).map Complex.ofReal).IsHermitian)
      (h1 : (Complex.I • (fromBlocks AL K (-K') (-AL)).map Complex.ofReal).IsHermitian)
      (h2 : (Complex.I • (fromBlocks (-AR) K (-K') AR).map Complex.ofReal).IsHermitian),
      ∑ i, |h.eigenvalues i|
        ≤ (1 / 2) * ∑ i, |h1.eigenvalues i| + (1 / 2) * ∑ i, |h2.eigenvalues i| from
    H Kᵀ ht h h1 h2
  rintro K' rfl h h1 h2
  exact majorana_reflection_aux AL AR _ hL hR hK h h1 h2

/-- The case `K = diag d` with `d ≥ 0` (nonnegative couplings across the reflection plane). -/
theorem majorana_reflection_diagonal (AL AR : Matrix n n ℝ) (d : n → ℝ) (hL : ALᵀ = -AL)
    (hR : ARᵀ = -AR) (hd : ∀ i, 0 ≤ d i) :
    ∑ i, |(isHermitian_I_smul (antisymm_blocks hL hR (diagonal d))).eigenvalues i|
      ≤ (1 / 2) * ∑ i, |(isHermitian_I_smul
            (antisymm_blocks hL (antisymm_neg hL) (diagonal d))).eigenvalues i|
        + (1 / 2) * ∑ i, |(isHermitian_I_smul
            (antisymm_blocks (antisymm_neg hR) hR (diagonal d))).eigenvalues i| :=
  majorana_reflection AL AR _ hL hR (PosSemidef.diagonal hd)

/-! ### Red control: positivity of `K` cannot be dropped -/

/-- If `M³ = c² M` with `c > 0` then `tn M = Tr (M²) / c`. -/
lemma tn_of_cube (M : Matrix m m ℂ) (hM : M.IsHermitian) (c : ℝ) (hc : 0 < c)
    (h : M * M * M = ((c ^ 2 : ℝ) : ℂ) • M) : tn M hM = (trace (M * M)).re / c := by
  obtain ⟨U, h1, h2, h3⟩ := exists_diag M hM
  set D : Matrix m m ℂ := diagonal (fun i => (hM.eigenvalues i : ℂ)) with hD
  have hDM : D = star U * M * U := by
    calc D = (star U * U) * D * (star U * U) := by rw [h1, Matrix.one_mul, Matrix.mul_one]
      _ = star U * (U * D * star U) * U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← h3]
  have hDD : D * D = star U * (M * M) * U := by
    calc D * D = star U * M * (U * star U) * M * U := by rw [hDM]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h2, Matrix.mul_one, Matrix.mul_assoc (star U)]
  have hD3 : D * D * D = ((c ^ 2 : ℝ) : ℂ) • D := by
    calc D * D * D = star U * (M * M) * (U * star U) * M * U := by
          rw [hDD, hDM]; simp only [Matrix.mul_assoc]
      _ = star U * (M * M * M) * U := by rw [h2, Matrix.mul_one, Matrix.mul_assoc (star U)]
      _ = _ := by rw [h, hDM, Matrix.mul_smul, Matrix.smul_mul]
  have htr : (trace (M * M)).re = ∑ i, hM.eigenvalues i ^ 2 := by
    have : trace (M * M) = trace (D * D) := by
      rw [hDD, Matrix.trace_mul_comm (star U * (M * M)) U, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, h2, Matrix.one_mul]
    rw [this, hD, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]
  have hpt : ∀ i, hM.eigenvalues i ^ 2 = c * |hM.eigenvalues i| := by
    intro i
    have e := congrFun (congrFun hD3 i) i
    rw [hD, diagonal_mul_diagonal, diagonal_mul_diagonal, Matrix.smul_apply, diagonal_apply_eq,
      diagonal_apply_eq, smul_eq_mul] at e
    have e' : hM.eigenvalues i * hM.eigenvalues i * hM.eigenvalues i
        = c ^ 2 * hM.eigenvalues i := by exact_mod_cast e
    rcases eq_or_ne (hM.eigenvalues i) 0 with h0 | h0
    · simp [h0]
    · have h5 : hM.eigenvalues i ^ 2 = c ^ 2 := by
        apply mul_right_cancel₀ h0; rw [← e']; ring
      have h6 : |hM.eigenvalues i| = c := by
        rw [← abs_of_pos hc]; exact (sq_eq_sq_iff_abs_eq_abs _ _).1 h5
      rw [h6, h5, sq]
  rw [htr, tn, eq_div_iff hc.ne', Finset.sum_congr rfl fun i _ => hpt i, ← Finset.mul_sum, mul_comm]

/-- **Red control.** For `K` only Hermitian the inequality is false:
`X = Y = [[0,1],[1,0]]`, `K = diag (1,-1)` gives `4 √2` on the left and `4` on the right. -/
theorem reflection_false_for_hermitian_K :
    ∃ (X K : Matrix (Fin 2) (Fin 2) ℂ) (_ : X.IsHermitian) (_ : K.IsHermitian)
      (h : (fromBlocks X K K X).IsHermitian) (h1 : (fromBlocks X K K (-X)).IsHermitian)
      (h2 : (fromBlocks (-X) K K X).IsHermitian),
      tn _ h = 4 * √2 ∧ tn _ h1 = 4 ∧ tn _ h2 = 4 ∧
      (1 / 2) * tn _ h1 + (1 / 2) * tn _ h2 < tn _ h := by
  have hX : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hK : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h := IsHermitian.fromBlocks hX hK hX
  have h1 := IsHermitian.fromBlocks hX hK hX.neg
  have h2 := IsHermitian.fromBlocks hX.neg hK hX
  have hs : (0 : ℝ) < √2 := by positivity
  have t0 : tn _ h = 4 * √2 := by
    rw [tn_of_cube _ h (√2) hs]
    · rw [fromBlocks_multiply, trace_blocks, div_eq_iff hs.ne', mul_assoc,
        Real.mul_self_sqrt (by norm_num)]
      simp [trace_fin_two]; norm_num
    · rw [Real.sq_sqrt (by norm_num), fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul]
      congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have t1 : tn _ h1 = 4 := by
    rw [tn_of_cube _ h1 2 (by norm_num)]
    · rw [fromBlocks_multiply, trace_blocks]
      simp [trace_fin_two]; norm_num
    · rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul]
      congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have t2 : tn _ h2 = 4 := by
    rw [tn_of_cube _ h2 2 (by norm_num)]
    · rw [fromBlocks_multiply, trace_blocks]
      simp [trace_fin_two]; norm_num
    · rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul]
      congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  refine ⟨_, _, hX, hK, h, h1, h2, t0, t1, t2, ?_⟩
  rw [t0, t1, t2]
  have : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- `trace_norm_reflection` with `K.PosSemidef` weakened to `K.IsHermitian` is false. -/
theorem not_trace_norm_reflection_of_isHermitian :
    ¬ ∀ (X Y K : Matrix (Fin 2) (Fin 2) ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian)
      (hK : K.IsHermitian),
      ∑ i, |(IsHermitian.fromBlocks hX hK hY : (fromBlocks X K K Y).IsHermitian).eigenvalues i|
        ≤ (1 / 2) * ∑ i, |(IsHermitian.fromBlocks hX hK hX.neg :
            (fromBlocks X K K (-X)).IsHermitian).eigenvalues i|
          + (1 / 2) * ∑ i, |(IsHermitian.fromBlocks hY.neg hK hY :
            (fromBlocks (-Y) K K Y).IsHermitian).eigenvalues i| := by
  intro H
  obtain ⟨X, K, hX, hK, h, h1, h2, -, -, -, hlt⟩ := reflection_false_for_hermitian_K
  exact absurd (H X X K hX hX hK) (not_le.2 hlt)

/-- The inequality also holds when `-K` is positive semidefinite (conjugate by `diag (1,-1)`). -/
theorem tn_reflection_of_neg (X Y K : Matrix n n ℂ) (hK : (-K).PosSemidef)
    (h : (fromBlocks X K K Y).IsHermitian) (hX : (fromBlocks X K K (-X)).IsHermitian)
    (hY : (fromBlocks (-Y) K K Y).IsHermitian) :
    tn _ h ≤ (1 / 2) * tn _ hX + (1 / 2) * tn _ hY := by
  have flip : ∀ A B : Matrix n n ℂ, (fromBlocks A K K B).IsHermitian →
      (fromBlocks A (-K) (-K) B).IsHermitian := by
    intro A B hh
    rw [IsHermitian, fromBlocks_conjTranspose, fromBlocks_inj] at hh ⊢
    exact ⟨hh.1, by rw [conjTranspose_neg, hh.2.1], by rw [conjTranspose_neg, hh.2.2.1], hh.2.2.2⟩
  have key := tn_reflection X Y (-K) hK (flip _ _ h) (flip _ _ hX) (flip _ _ hY)
  rwa [tn_neg_blocks _ _ _ _ h, tn_neg_blocks _ _ _ _ hX, tn_neg_blocks _ _ _ _ hY] at key

/-- So there is no `1 × 1` counterexample: for `1 × 1` blocks the inequality holds for every
Hermitian `K`. -/
theorem tn_reflection_one (X Y K : Matrix (Fin 1) (Fin 1) ℂ) (hKh : K.IsHermitian)
    (h : (fromBlocks X K K Y).IsHermitian) (hX : (fromBlocks X K K (-X)).IsHermitian)
    (hY : (fromBlocks (-Y) K K Y).IsHermitian) :
    tn _ h ≤ (1 / 2) * tn _ hX + (1 / 2) * tn _ hY := by
  have hre : ((K 0 0).re : ℂ) = K 0 0 :=
    Complex.conj_eq_iff_re.1 (congrFun (congrFun hKh.eq 0) 0)
  have hdiag : K = diagonal (fun _ => ((K 0 0).re : ℂ)) := by
    ext i j; fin_cases i; fin_cases j; simp [hre]
  rcases le_total 0 (K 0 0).re with h0 | h0
  · refine tn_reflection X Y K ?_ h hX hY
    rw [hdiag]
    exact PosSemidef.diagonal fun _ => Complex.zero_le_real.2 h0
  · refine tn_reflection_of_neg X Y K ?_ h hX hY
    rw [hdiag, diagonal_neg]
    refine PosSemidef.diagonal fun _ => ?_
    have h1 : (0 : ℝ) ≤ -(K 0 0).re := by linarith
    have h2 : (0 : ℂ) ≤ ((-(K 0 0).re : ℝ) : ℂ) := Complex.zero_le_real.2 h1
    rwa [Complex.ofReal_neg] at h2

end TraceNormReflection

#print axioms TraceNormReflection.trace_norm_reflection
#print axioms TraceNormReflection.tn_eq_trace_abs
#print axioms TraceNormReflection.majorana_reflection
#print axioms TraceNormReflection.majorana_reflection_diagonal
#print axioms TraceNormReflection.reflection_false_for_hermitian_K
#print axioms TraceNormReflection.not_trace_norm_reflection_of_isHermitian
#print axioms TraceNormReflection.tn_reflection_one
