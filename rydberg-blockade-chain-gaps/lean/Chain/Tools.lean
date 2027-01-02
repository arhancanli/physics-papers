import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Tools for the limit of Trotter matrices: powers and exponentials of symmetric matrices, the product formula in
a Banach algebra, the trace of a power as a sum over closed paths. -/

namespace Chain

open Matrix Filter Topology Finset

section spectrum
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem exists_diag {A : Matrix n n ℝ} (hA : A.IsHermitian) : ∃ W : Matrix n n ℝ,
    W * Wᵀ = 1 ∧ Wᵀ * W = 1 ∧ A = W * diagonal hA.eigenvalues * Wᵀ := by
  have hs : star (hA.eigenvectorUnitary : Matrix n n ℝ) = (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  refine ⟨(hA.eigenvectorUnitary : Matrix n n ℝ), ?_, ?_, ?_⟩
  · rw [← hs]; exact Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  · rw [← hs]; exact Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  · have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    rw [← hs]
    convert h using 3
    rfl

theorem conj_pow {W : Matrix n n ℝ} (h : Wᵀ * W = 1) (h' : W * Wᵀ = 1) (d : n → ℝ) (k : ℕ) :
    (W * diagonal d * Wᵀ) ^ k = W * diagonal (fun i => d i ^ k) * Wᵀ := by
  induction k with
  | zero => simp [h']
  | succ k ih =>
    rw [pow_succ, ih]
    calc W * diagonal (fun i => d i ^ k) * Wᵀ * (W * diagonal d * Wᵀ)
        = W * diagonal (fun i => d i ^ k) * (Wᵀ * W) * diagonal d * Wᵀ := by simp only [Matrix.mul_assoc]
      _ = W * (diagonal (fun i => d i ^ k) * diagonal d) * Wᵀ := by rw [h, Matrix.mul_one, Matrix.mul_assoc W]
      _ = _ := by rw [diagonal_mul_diagonal]; simp only [pow_succ]

theorem trace_conj {W : Matrix n n ℝ} (h : Wᵀ * W = 1) (d : n → ℝ) : trace (W * diagonal d * Wᵀ) = ∑ i, d i := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul, trace_diagonal]

theorem trace_pow_eq {A : Matrix n n ℝ} (hA : A.IsHermitian) (k : ℕ) :
    trace (A ^ k) = ∑ i, hA.eigenvalues i ^ k := by
  obtain ⟨W, h1, h2, h3⟩ := exists_diag hA
  conv_lhs => rw [h3]
  rw [conj_pow h2 h1, trace_conj h2]

theorem trace_exp_eq {A : Matrix n n ℝ} (hA : A.IsHermitian) (b : ℝ) :
    trace (NormedSpace.exp ((-b) • A)) = ∑ i, Real.exp (-b * hA.eigenvalues i) := by
  obtain ⟨W, h1, h2, h3⟩ := exists_diag hA
  have hinv : W⁻¹ = Wᵀ := Matrix.inv_eq_right_inv h1
  have hU : IsUnit W := ⟨⟨W, Wᵀ, h1, h2⟩, rfl⟩
  have e1 : (-b) • A = W * diagonal (fun i => -b * hA.eigenvalues i) * W⁻¹ := by
    conv_lhs => rw [h3]
    rw [hinv, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]; rfl
  rw [e1, Matrix.exp_conj _ _ hU, Matrix.exp_diagonal, hinv, trace_conj h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]

end spectrum

section product
variable {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸]

theorem norm_pow_sub_pow_le {x y : 𝔸} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (n : ℕ) :
    ‖x ^ (n + 1) - y ^ (n + 1)‖ ≤ (n + 1) * r ^ n * ‖x - y‖ := by
  have hr : 0 ≤ r := (norm_nonneg x).trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1 + 1) - y ^ (n + 1 + 1) = (x ^ (n + 1) - y ^ (n + 1)) * x + y ^ (n + 1) * (x - y) := by
      rw [pow_succ x, pow_succ y (n + 1)]; noncomm_ring
    have hy' : ‖y ^ (n + 1)‖ ≤ r ^ (n + 1) := (norm_pow_le y _).trans (pow_le_pow_left₀ (norm_nonneg _) hy _)
    rw [e]
    calc _ ≤ ‖(x ^ (n + 1) - y ^ (n + 1)) * x‖ + ‖y ^ (n + 1) * (x - y)‖ := norm_add_le _ _
      _ ≤ ‖x ^ (n + 1) - y ^ (n + 1)‖ * ‖x‖ + ‖y ^ (n + 1)‖ * ‖x - y‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ((n + 1) * r ^ n * ‖x - y‖) * r + r ^ (n + 1) * ‖x - y‖ :=
          add_le_add (mul_le_mul ih hx (norm_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_right hy' (norm_nonneg _))
      _ = _ := by push_cast; ring

variable [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- Product formula: if `F 0 = 1` and `F' 0 = A`, then `F(1/(m+1))^(m+1) → exp A`. -/
theorem tendsto_pow_exp {F : ℝ → 𝔸} {A : 𝔸} (hF : HasDerivAt F A 0) (h0 : F 0 = 1) :
    Tendsto (fun m : ℕ => F (1 / ((m : ℝ) + 1)) ^ (m + 1)) atTop (𝓝 (NormedSpace.exp A)) := by
  have hG : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A)) A 0 := by
    have := hasDerivAt_exp_smul_const (𝕂 := ℝ) A (0 : ℝ)
    simpa using this
  have hu : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have bound : ∀ (f : ℝ → 𝔸), HasDerivAt f A 0 → f 0 = 1 →
      ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t → ‖f t‖ ≤ Real.exp ((‖A‖ + 1) * t) := fun f hf hf0 => by
    have h := (hasDerivAt_iff_isLittleO.1 hf).def (c := 1) one_pos
    filter_upwards [h] with t ht ht0
    rw [hf0, sub_zero, one_mul, Real.norm_of_nonneg ht0] at ht
    have h1 : ‖f t‖ ≤ ‖f t - 1 - t • A‖ + ‖(1 : 𝔸)‖ + ‖t • A‖ := by
      have : f t = (f t - 1 - t • A) + 1 + t • A := by abel
      conv_lhs => rw [this]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_one, norm_smul, Real.norm_of_nonneg ht0] at h1
    have := Real.add_one_le_exp ((‖A‖ + 1) * t); linarith
  have hb1 := hu.eventually (bound F hF h0)
  have hb2 := hu.eventually (bound _ hG (by simp))
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
  intro δ hδ
  set c := δ / (2 * Real.exp (‖A‖ + 1)) with hc
  have hc0 : 0 < c := by positivity
  have hdiff : HasDerivAt (F - fun t : ℝ => NormedSpace.exp (t • A)) (A - A) 0 := HasDerivAt.sub hF hG
  have h3 := hu.eventually ((hasDerivAt_iff_isLittleO.1 hdiff).def hc0)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hb1.and (hb2.and h3))
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨k1, k2, k3⟩ := hM m hm
  have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have ht0 : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
  specialize k1 ht0
  specialize k2 ht0
  simp only [Pi.sub_apply, h0, zero_smul, NormedSpace.exp_zero, sub_self, sub_zero, smul_zero] at k3
  rw [Real.norm_of_nonneg ht0] at k3
  have hexp : NormedSpace.exp A = NormedSpace.exp ((1 / ((m : ℝ) + 1)) • A) ^ (m + 1) := by
    letI : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1; push_cast; rw [mul_one_div_cancel hm0.ne', one_smul]
  have h4 := norm_pow_sub_pow_le k1 k2 m
  rw [← hexp] at h4
  have h5 : Real.exp ((‖A‖ + 1) * (1 / ((m : ℝ) + 1))) ^ m ≤ Real.exp (‖A‖ + 1) := by
    rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.2 ?_
    have : (m : ℝ) * ((‖A‖ + 1) * (1 / ((m : ℝ) + 1))) = (‖A‖ + 1) * (m / (m + 1)) := by ring
    rw [this]
    refine mul_le_of_le_one_right (by positivity) ((div_le_one hm0).2 (by linarith))
  rw [dist_zero_right, norm_norm]
  calc _ ≤ _ := h4
    _ ≤ ((m : ℝ) + 1) * Real.exp (‖A‖ + 1) * (c * (1 / ((m : ℝ) + 1))) := by gcongr
    _ = Real.exp (‖A‖ + 1) * c := by field_simp
    _ = δ / 2 := by rw [hc]; field_simp
    _ < δ := by linarith

end product

section paths
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_paths (A : Matrix ι ι ℝ) (n : ℕ) : ∀ g : ι → ι → ℝ,
    ∑ s : Fin (n + 1) → ι, (∏ t : Fin n, A (s t.castSucc) (s t.succ)) * g (s 0) (s (Fin.last n)) =
      ∑ i, ∑ j, (A ^ n) i j * g i j := by
  induction n with
  | zero =>
    intro g
    rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    simp [Matrix.one_apply]
  | succ n ih =>
    intro g
    rw [← (Fin.consEquiv fun _ : Fin (n + 2) => ι).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := ih fun j k => A i j * g i k
    have e1 : ∀ s : Fin (n + 1) → ι, (∏ t : Fin (n + 1), A ((Fin.consEquiv fun _ : Fin (n + 2) => ι) (i, s) t.castSucc)
        ((Fin.consEquiv fun _ : Fin (n + 2) => ι) (i, s) t.succ)) *
        g ((Fin.consEquiv fun _ : Fin (n + 2) => ι) (i, s) 0)
          ((Fin.consEquiv fun _ : Fin (n + 2) => ι) (i, s) (Fin.last (n + 1))) =
        (∏ t : Fin n, A (s t.castSucc) (s t.succ)) * (A i (s 0) * g i (s (Fin.last n))) := fun s => by
      simp only [Fin.consEquiv, Equiv.coe_fn_mk]
      rw [Fin.prod_univ_succ]
      simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc, ← Fin.succ_last]
      ring
    rw [Finset.sum_congr rfl fun s _ => e1 s, h, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ', Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem prod_cycle (n : ℕ) (f : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∏ t : Fin (n + 1), f t (t + 1) = (∏ t : Fin n, f t.castSucc t.succ) * f (Fin.last n) 0 := by
  rw [Fin.prod_univ_castSucc, Fin.last_add_one]
  simp only [Fin.coeSucc_eq_succ]

/-- The trace of a power is a sum over closed paths. -/
theorem trace_pow_cycle (A : Matrix ι ι ℝ) (n : ℕ) :
    trace (A ^ (n + 1)) = ∑ s : Fin (n + 1) → ι, ∏ t, A (s t) (s (t + 1)) := by
  have h := sum_paths A n fun i j => A j i
  rw [Finset.sum_congr rfl fun s _ => prod_cycle n fun t t' => A (s t) (s t'), h, pow_succ]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]

end paths

end Chain
