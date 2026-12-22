import Mathlib.Analysis.Matrix.PosDef

/-!
# The trace norm of a product (first step in the proof of Lemma 3.1 of the paper)

`traceNorm M` is the sum of the singular values of `M`: the square roots of the eigenvalues of `Mᴴ * M`.
`hsSq M` is the sum of `‖M i j‖ ^ 2`, that is `Tr (Mᴴ * M)`.
-/

open Matrix Finset
open scoped ComplexOrder

noncomputable section

namespace PLC1

variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n] [DecidableEq l] [DecidableEq m] [DecidableEq n]

/-- Trace norm: the sum of the square roots of the eigenvalues of `Mᴴ * M`. -/
def traceNorm (M : Matrix m n ℂ) : ℝ := ∑ i, √((isHermitian_conjTranspose_mul_self M).eigenvalues i)

/-- Sum of the squared absolute values of the entries. -/
def hsSq (M : Matrix m n ℂ) : ℝ := ∑ i, ∑ j, ‖M i j‖ ^ 2

omit [DecidableEq m] in
lemma bessel {ι : Type*} [Fintype ι] {u : ι → EuclideanSpace ℂ m} (hu : Orthonormal ℂ u) (x : m → ℂ) :
    ∑ i, ‖∑ a, x a * u i a‖ ^ 2 ≤ ∑ a, ‖x a‖ ^ 2 := by
  have h := hu.sum_inner_products_le (WithLp.toLp 2 (star x)) (s := univ)
  rw [EuclideanSpace.norm_sq_eq] at h
  simp only [Pi.star_apply, norm_star] at h
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) h
  congr 1
  rw [norm_inner_symm, PiLp.inner_apply]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  simp [mul_comm]

/-- The trace norm of `A * B` is at most the mean of the two sums of squares (Cauchy-Schwarz). -/
theorem traceNorm_mul_le (A : Matrix m l ℂ) (B : Matrix l n ℂ) :
    traceNorm (A * B) ≤ (hsSq A + hsSq B) / 2 := by
  classical
  set M := A * B with hM
  have hH : (Mᴴ * M).IsHermitian := isHermitian_conjTranspose_mul_self M
  let v := hH.eigenvectorBasis
  let lam := hH.eigenvalues
  have hlam : ∀ i, 0 ≤ lam i := (posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg
  have hev : ∀ j, (Mᴴ * M) *ᵥ ⇑(v j) = lam j • ⇑(v j) := hH.mulVec_eigenvectorBasis
  let f : n → m → ℂ := fun i => M *ᵥ ⇑(v i)
  have hvv : ∀ i j, star (⇑(v i) : n → ℂ) ⬝ᵥ ⇑(v j) = if i = j then (1 : ℂ) else 0 := by
    intro i j
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact orthonormal_iff_ite.mp v.orthonormal i j
  have hff : ∀ i j, star (f i) ⬝ᵥ f j = if i = j then (lam j : ℂ) else 0 := by
    intro i j
    have : star (f i) ⬝ᵥ f j = star (⇑(v i) : n → ℂ) ⬝ᵥ ((Mᴴ * M) *ᵥ ⇑(v j)) := by
      simp only [f]
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
    rw [this, hev, dotProduct_smul, hvv]
    split <;> simp
  let u : {i // lam i ≠ 0} → EuclideanSpace ℂ m :=
    fun i => WithLp.toLp 2 (fun a => (((√(lam i))⁻¹ : ℝ) : ℂ) * f i a)
  have hsq : ∀ i, ((√(lam i) : ℝ) : ℂ) * (√(lam i) : ℝ) = (lam i : ℂ) := by
    intro i; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam i)]
  have hne : ∀ i : {i // lam i ≠ 0}, ((√(lam i) : ℝ) : ℂ) ≠ 0 := by
    intro i
    exact_mod_cast (Real.sqrt_pos.mpr (lt_of_le_of_ne (hlam i) (Ne.symm i.2))).ne'
  have hu : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro i j
    have h1 : inner ℂ (u i) (u j) = (((√(lam i))⁻¹ : ℝ) : ℂ) * (((√(lam j))⁻¹ : ℝ) : ℂ) * (star (f i) ⬝ᵥ f j) := by
      rw [PiLp.inner_apply, dotProduct, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      simp only [u, RCLike.inner_apply, map_mul, Complex.conj_ofReal, Pi.star_apply, RCLike.star_def]
      ring
    rw [h1, hff]
    by_cases hij : i = j
    · subst hij
      have := hne i
      simp only [if_true, Complex.ofReal_inv, ← hsq]
      field_simp
    · have : (i : n) ≠ j := fun h => hij (Subtype.ext h)
      simp [hij, this]
  have hv' : Orthonormal ℂ (fun i : {i // lam i ≠ 0} => v i) := v.orthonormal.comp _ Subtype.val_injective
  let p : {i // lam i ≠ 0} → l → ℂ := fun i k => ∑ a, star (A a k) * u i a
  let q : {i // lam i ≠ 0} → l → ℂ := fun i k => ∑ j, B k j * v i j
  have hpq : ∀ i : {i // lam i ≠ 0}, ((√(lam i) : ℝ) : ℂ) = ∑ k, star (p i k) * q i k := by
    intro i
    have h1 : ∑ k, star (p i k) * q i k = ∑ a, star (u i a) * f i a := by
      have h2 : ∀ a, f i a = ∑ k, A a k * q i k := by
        intro a
        simp only [f, q, hM, ← mulVec_mulVec]
        rfl
      simp only [h2, p, star_sum, star_mul', star_star, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun k _ => ?_
      ring
    have h3 : ∑ a, star (u i a) * f i a = (((√(lam i))⁻¹ : ℝ) : ℂ) * (star (f i) ⬝ᵥ f i) := by
      rw [dotProduct, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      simp only [u, star_mul', RCLike.star_def, Complex.conj_ofReal, Pi.star_apply]
      ring
    rw [h1, h3, hff, if_pos rfl, ← hsq, Complex.ofReal_inv]
    have := hne i
    field_simp
  have hle : ∀ i : {i // lam i ≠ 0}, √(lam i) ≤ ∑ k, (‖p i k‖ ^ 2 + ‖q i k‖ ^ 2) / 2 := by
    intro i
    calc √(lam i) = ‖((√(lam i) : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ ∑ k, ‖star (p i k) * q i k‖ := by rw [hpq i]; exact norm_sum_le _ _
      _ ≤ _ := by
          refine sum_le_sum fun k _ => ?_
          rw [norm_mul, norm_star]
          nlinarith [sq_nonneg (‖p i k‖ - ‖q i k‖)]
  have hP : ∑ i, ∑ k, ‖p i k‖ ^ 2 ≤ hsSq A := by
    have hA : hsSq A = ∑ k, ∑ a, ‖A a k‖ ^ 2 := sum_comm
    rw [sum_comm, hA]
    refine sum_le_sum fun k _ => ?_
    have h := bessel hu (fun a => star (A a k))
    simp only [norm_star] at h
    exact h
  have hQ : ∑ i, ∑ k, ‖q i k‖ ^ 2 ≤ hsSq B := by
    rw [sum_comm, hsSq]
    exact sum_le_sum fun k _ => bessel hv' (fun j => B k j)
  calc traceNorm M = ∑ i : {i // lam i ≠ 0}, √(lam i) := by
        have h1 : ∑ i, √(lam i) = ∑ i ∈ univ.filter (fun i => lam i ≠ 0), √(lam i) := by
          rw [sum_filter_of_ne]
          intro i _ h h0
          exact h (by rw [h0, Real.sqrt_zero])
        exact h1.trans (sum_subtype _ (by simp) _)
    _ ≤ ∑ i, ∑ k, (‖p i k‖ ^ 2 + ‖q i k‖ ^ 2) / 2 := sum_le_sum fun i _ => hle i
    _ = ((∑ i, ∑ k, ‖p i k‖ ^ 2) + ∑ i, ∑ k, ‖q i k‖ ^ 2) / 2 := by
        simp only [← sum_div, sum_add_distrib]
    _ ≤ _ := by linarith

omit [DecidableEq n] in
lemma roots_aux (d : n → ℂ) : (∏ i, (Polynomial.X - Polynomial.C (d i))).roots = Multiset.map d univ.val := by
  rw [Polynomial.roots_prod]
  · simp
  · simp [prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

/-- The definition agrees with `Tr |M|`: if `P ≥ 0` and `P * P = Mᴴ * M`, the trace norm of `M` is the trace of `P`. -/
theorem traceNorm_eq_trace (M : Matrix m n ℂ) (P : Matrix n n ℂ) (hP : P.PosSemidef) (h : P * P = Mᴴ * M) :
    (traceNorm M : ℂ) = P.trace := by
  have hH := isHermitian_conjTranspose_mul_self M
  have hc : (Mᴴ * M).charpoly = ∏ i, (Polynomial.X - Polynomial.C ((hP.1.eigenvalues i ^ 2 : ℝ) : ℂ)) := by
    rw [← h]
    conv_lhs => rw [hP.1.spectral_theorem, ← map_mul, diagonal_mul_diagonal, Unitary.conjStarAlgAut_apply,
      charpoly_mul_comm, ← mul_assoc]
    simp [charpoly_diagonal, sq]
  have hr : (Mᴴ * M).charpoly.roots = Multiset.map (fun i => ((hP.1.eigenvalues i ^ 2 : ℝ) : ℂ)) univ.val := by
    rw [hc]
    exact roots_aux _
  rw [hH.roots_charpoly_eq_eigenvalues] at hr
  have h2 := congrArg (fun s => (Multiset.map (fun z : ℂ => √z.re) s).sum) hr
  simp only [Multiset.map_map, Function.comp_def] at h2
  have h3 : traceNorm M = ∑ i, hP.1.eigenvalues i := by
    refine Eq.trans ?_ (h2.trans ?_)
    · simp [traceNorm]
    · refine sum_congr rfl fun i _ => ?_
      rw [Complex.ofReal_re, Real.sqrt_sq (hP.eigenvalues_nonneg i)]
  rw [h3, hP.1.trace_eq_sum_eigenvalues]
  simp

omit [DecidableEq m] [DecidableEq n] in
lemma hsSq_eq_trace (M : Matrix m n ℂ) : (hsSq M : ℂ) = (Mᴴ * M).trace := by
  simp only [hsSq, trace, diag_apply, mul_apply, conjTranspose_apply, Complex.ofReal_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_pow, ← Complex.conj_mul', RCLike.star_def]

/-- **Inequality.** `Tr |R R| ≤ ∑ |R i j|^2` for every complex square matrix. -/
theorem traceNorm_sq_le (R : Matrix n n ℂ) : traceNorm (R * R) ≤ ∑ i, ∑ j, ‖R i j‖ ^ 2 := by
  have := traceNorm_mul_le R R
  rw [hsSq] at this
  linarith

/-- **Equality.** `Tr |R R| = ∑ |R i j|^2` when `R` is normal. -/
theorem traceNorm_sq_eq (R : Matrix n n ℂ) (hR : R * Rᴴ = Rᴴ * R) :
    traceNorm (R * R) = ∑ i, ∑ j, ‖R i j‖ ^ 2 := by
  have h : (Rᴴ * R) * (Rᴴ * R) = (R * R)ᴴ * (R * R) := by
    rw [conjTranspose_mul]
    calc Rᴴ * R * (Rᴴ * R) = Rᴴ * (R * Rᴴ) * R := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hR]; simp only [Matrix.mul_assoc]
  have h1 := traceNorm_eq_trace (R * R) (Rᴴ * R) (posSemidef_conjTranspose_mul_self R) h
  rw [← hsSq_eq_trace] at h1
  exact_mod_cast h1

end PLC1

#print axioms PLC1.traceNorm_mul_le
#print axioms PLC1.traceNorm_eq_trace
#print axioms PLC1.traceNorm_sq_le
#print axioms PLC1.traceNorm_sq_eq
