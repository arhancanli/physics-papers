import Heat.Tangent
import Heat.Thermal
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Traces in an eigenbasis

For a Hermitian matrix `A` with eigenvalues `a` and a family `X` of Hermitian matrices, the thermal traces are sums over pairs of eigenvalues, `JJ k x y = ∑_q k_q v_xq v_yq`
with real vectors `v`. `double_integral`: the double time integral has the kernel `∫₀^β e^{(β-w) a_m + w a_n} dw`. `kT_le`, `kT_ge`: this kernel against
the kernels of the correlation at equal times and of the double commutator, with a tangent of `tanh s / s`. `pair_nonneg`: products of two such forms.
`pb_upper`, `pb_lower`: the inequality of Peierls and Bogoliubov in the two forms that are used.
-/

open Finset Matrix

namespace Heat

/-! ### Forms with nonnegative kernels -/
section Forms
variable {ι Q : Type} [Fintype ι] [Fintype Q]

/-- `∑_q k_q v_xq v_yq`. -/
def JJ (v : ι → Q → ℝ) (k : Q → ℝ) (x y : ι) : ℝ := ∑ q, k q * (v x q * v y q)

theorem pair_nonneg (v : ι → Q → ℝ) {k k' : Q → ℝ} (hk : ∀ q, 0 ≤ k q) (hk' : ∀ q, 0 ≤ k' q) : 0 ≤ ∑ x, ∑ y, JJ v k x y * JJ v k' x y := by
  have e : ∑ x, ∑ y, JJ v k x y * JJ v k' x y = ∑ q, ∑ q', k q * k' q' * (∑ x, v x q * v x q') ^ 2 := by
    unfold JJ
    simp only [sum_mul_sum, sq]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]; refine sum_congr rfl fun q _ => ?_
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]; refine sum_congr rfl fun q' _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
  rw [e]; exact sum_nonneg fun q _ => sum_nonneg fun q' _ => mul_nonneg (mul_nonneg (hk q) (hk' q')) (sq_nonneg _)

theorem JJ_self_nonneg (v : ι → Q → ℝ) {k : Q → ℝ} (hk : ∀ q, 0 ≤ k q) (x : ι) : 0 ≤ JJ v k x x := sum_nonneg fun q _ => mul_nonneg (hk q) (mul_self_nonneg _)
theorem JJ_abs (v : ι → Q → ℝ) {k : Q → ℝ} (hk : ∀ q, 0 ≤ k q) (x y : ι) : |JJ v k x y| ≤ (JJ v k x x + JJ v k y y) / 2 := by
  unfold JJ; rw [← sum_add_distrib, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
  rw [abs_mul, abs_of_nonneg (hk q)]
  have h : |v x q * v y q| ≤ (v x q * v x q + v y q * v y q) / 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (v x q - v y q), sq_nonneg (v x q + v y q)]
  nlinarith [hk q, mul_le_mul_of_nonneg_left h (hk q)]
theorem JJ_mono (v : ι → Q → ℝ) {k k' : Q → ℝ} (h : ∀ q, k q ≤ k' q) (x : ι) : JJ v k x x ≤ JJ v k' x x :=
  sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (h q) (mul_self_nonneg _)

/-- If `0 ≤ k ≤ r k'` then the squares of the entries compare. -/
theorem sq_le (v : ι → Q → ℝ) {k k' : Q → ℝ} {r : ℝ} (hk : ∀ q, 0 ≤ k q) (h : ∀ q, k q ≤ r * k' q) : ∑ x, ∑ y, JJ v k x y ^ 2 ≤ r ^ 2 * ∑ x, ∑ y, JJ v k' x y ^ 2 := by
  have h1 := pair_nonneg v hk (k' := fun q => r * k' q - k q) fun q => by have := h q; linarith
  have h2 := pair_nonneg v (k := fun q => r * k' q) (k' := fun q => r * k' q - k q) (fun q => (hk q).trans (h q)) fun q => by have := h q; linarith
  have e1 : ∀ x y, JJ v (fun q => r * k' q - k q) x y = r * JJ v k' x y - JJ v k x y := fun x y => by
    unfold JJ; rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun q _ => by ring
  have e2 : ∀ x y, JJ v (fun q => r * k' q) x y = r * JJ v k' x y := fun x y => by unfold JJ; rw [mul_sum]; exact sum_congr rfl fun q _ => by ring
  simp only [e1, e2] at h1 h2
  have e3 : r ^ 2 * ∑ x, ∑ y, JJ v k' x y ^ 2 - ∑ x, ∑ y, JJ v k x y ^ 2
      = ∑ x, ∑ y, JJ v k x y * (r * JJ v k' x y - JJ v k x y) + ∑ x, ∑ y, r * JJ v k' x y * (r * JJ v k' x y - JJ v k x y) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun y _ => by ring
  linarith
end Forms

/-! ### The kernel in time -/
section Kernel
/-- `∫₀^β e^{(β - w) a + w b} dw`. -/
noncomputable def kT (β a b : ℝ) : ℝ := ∫ w in (0 : ℝ)..β, Real.exp ((β - w) * a + w * b)
/-- The kernel of the correlation at equal times. -/
noncomputable def kA (β a b : ℝ) : ℝ := (Real.exp (β * a) + Real.exp (β * b)) / 2
/-- The kernel of the double commutator. -/
noncomputable def kD (β a b : ℝ) : ℝ := (a - b) * (Real.exp (β * a) - Real.exp (β * b))

theorem kT_eq (β a b : ℝ) : (b - a) * kT β a b = Real.exp (β * b) - Real.exp (β * a) := by
  unfold kT; rw [← intervalIntegral.integral_const_mul]
  have h : ∀ w ∈ Set.uIcc 0 β, HasDerivAt (fun w => Real.exp ((β - w) * a + w * b)) ((b - a) * Real.exp ((β - w) * a + w * b)) w := fun w _ => by
    have h1 : HasDerivAt (fun w : ℝ => (β - w) * a + w * b) (b - a) w := by
      have := (((hasDerivAt_id w).const_sub β).mul_const a).add ((hasDerivAt_id w).mul_const b)
      refine this.congr_deriv ?_; ring
    have := h1.exp; rw [mul_comm] at this; exact this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h ((by fun_prop : Continuous fun w : ℝ => (b - a) * Real.exp ((β - w) * a + w * b)).intervalIntegrable _ _)]
  simp

theorem kT_nonneg {β : ℝ} (hβ : 0 ≤ β) (a b : ℝ) : 0 ≤ kT β a b := intervalIntegral.integral_nonneg hβ fun _ _ => (Real.exp_pos _).le

theorem kT_self (β a : ℝ) : kT β a a = β * Real.exp (β * a) := by
  unfold kT; rw [show (fun w => Real.exp ((β - w) * a + w * a)) = fun _ => Real.exp (β * a) from by funext w; congr 1; ring]; simp

/-- The kernel in the variable `s = β (a - b) / 2`. -/
theorem kT_sinh {β a b : ℝ} (hβ : 0 < β) (hab : a ≠ b) : ∃ s c : ℝ, 0 < s ∧ 0 < c ∧ kT β a b = β * c * (Real.sinh s / s) ∧ kA β a b = c * Real.cosh s
    ∧ β / 4 * kD β a b = c * (s * Real.sinh s) := by
  set s := β * (a - b) / 2 with hs
  set c := Real.exp (β * (a + b) / 2) with hc
  have hc0 : 0 < c := Real.exp_pos _
  have e1 : Real.exp (β * a) = c * Real.exp s := by rw [hc, hs, ← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (β * b) = c * Real.exp (-s) := by rw [hc, hs, ← Real.exp_add]; congr 1; ring
  have hs0 : s ≠ 0 := by rw [hs]; have := sub_ne_zero.2 hab; positivity
  have h1 : kT β a b = β * c * (Real.sinh s / s) := by
    have h := kT_eq β a b
    rw [e1, e2] at h
    have hba : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
    have : kT β a b = (c * Real.exp (-s) - c * Real.exp s) / (b - a) := by rw [← h]; field_simp
    rw [this, Real.sinh_eq, hs]; field_simp; ring
  have h2 : kA β a b = c * Real.cosh s := by unfold kA; rw [e1, e2, Real.cosh_eq]; ring
  have h3 : β / 4 * kD β a b = c * (s * Real.sinh s) := by unfold kD; rw [e1, e2, Real.sinh_eq, hs]; ring
  rcases lt_or_gt_of_ne hs0 with h | h
  · refine ⟨-s, c, by linarith, hc0, ?_, ?_, ?_⟩
    · rw [h1, Real.sinh_neg, neg_div_neg_eq]
    · rw [h2, Real.cosh_neg]
    · rw [h3, Real.sinh_neg]; ring
  · exact ⟨s, c, h, hc0, h1, h2, h3⟩

theorem kT_le {β : ℝ} (hβ : 0 < β) (a b : ℝ) : kT β a b ≤ β * kA β a b := by
  by_cases hab : a = b
  · subst hab; rw [kT_self]; unfold kA; rw [add_self_div_two]
  · obtain ⟨s, c, hs, hc, h1, h2, -⟩ := kT_sinh hβ hab
    rw [h1, h2]
    have : Real.sinh s / s ≤ Real.cosh s := by rw [div_le_iff₀ hs]; have := step1 hs.le; linarith
    have := mul_le_mul_of_nonneg_left this (mul_pos hβ hc).le
    linarith

/-- The lower bound by a tangent. -/
theorem kT_ge {β al ka : ℝ} (hβ : 0 < β) (h1 : al ≤ 1) (ht : ∀ s, 0 ≤ s → al * s - ka * (s ^ 2 * Real.tanh s) ≤ Real.tanh s) (a b : ℝ) :
    β * (al * kA β a b - ka * (β / 4 * kD β a b)) ≤ kT β a b := by
  by_cases hab : a = b
  · subst hab; rw [kT_self]; unfold kA kD; rw [add_self_div_two, sub_self, zero_mul, mul_zero, mul_zero, sub_zero]
    have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (β * a)).le
    rw [one_mul] at this; exact mul_le_mul_of_nonneg_left this hβ.le
  · obtain ⟨s, c, hs, hc, e1, e2, e3⟩ := kT_sinh hβ hab
    rw [e1, e2, e3]
    have hch := Real.cosh_pos s
    have key : al * Real.cosh s - ka * (s * Real.sinh s) ≤ Real.sinh s / s := by
      rw [le_div_iff₀ hs]
      have := mul_le_mul_of_nonneg_right (ht s hs.le) hch.le
      have e : Real.tanh s * Real.cosh s = Real.sinh s := by rw [Real.tanh_eq_sinh_div_cosh]; field_simp
      have e' : (al * s - ka * (s ^ 2 * Real.tanh s)) * Real.cosh s = (al * Real.cosh s) * s - ka * (s ^ 2 * (Real.tanh s * Real.cosh s)) := by ring
      rw [e', e] at this; nlinarith
    have := mul_le_mul_of_nonneg_left key (mul_pos hβ hc).le
    nlinarith

theorem kA_pos (β a b : ℝ) : 0 ≤ kA β a b := by unfold kA; positivity
end Kernel

/-! ### The eigenbasis -/
section Basis
variable {m : Type} [Fintype m] [DecidableEq m]

/-- A matrix `A = U diag(a) Uᴴ` with a unitary `U`. -/
structure Eig (A U : Matrix m m ℂ) (a : m → ℝ) : Prop where
  left : U.conjTranspose * U = 1
  right : U * U.conjTranspose = 1
  eq : A = U * diagonal (fun i => (a i : ℂ)) * U.conjTranspose

theorem exists_eig {A : Matrix m m ℂ} (hA : A.IsHermitian) : ∃ U a, Eig A U a := by
  refine ⟨(hA.eigenvectorUnitary : Matrix m m ℂ), hA.eigenvalues, ?_, ?_, ?_⟩
  · exact Matrix.mem_unitaryGroup_iff'.1 hA.eigenvectorUnitary.2
  · exact Matrix.mem_unitaryGroup_iff.1 hA.eigenvectorUnitary.2
  · conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]; rfl

variable {A U : Matrix m m ℂ} {a : m → ℝ} (he : Eig A U a)
include he

theorem Eig.exp (u : ℝ) : NormedSpace.exp (((u : ℝ) : ℂ) • A) = U * diagonal (fun i => ((Real.exp (u * a i) : ℝ) : ℂ)) * U.conjTranspose := by
  have hU : IsUnit U := ⟨⟨U, U.conjTranspose, he.right, he.left⟩, rfl⟩
  have hinv : U⁻¹ = U.conjTranspose := Matrix.inv_eq_left_inv he.left
  have e : ((u : ℝ) : ℂ) • A = U * diagonal (fun i => ((u * a i : ℝ) : ℂ)) * U⁻¹ := by
    rw [hinv, he.eq, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]; congr 3; funext i; simp
  rw [e, Matrix.exp_conj U _ hU, exp_diag, hinv]

omit he in
/-- A matrix in the eigenbasis. -/
def hat (U X : Matrix m m ℂ) : Matrix m m ℂ := U.conjTranspose * X * U

theorem Eig.trace3 (X Y : Matrix m m ℂ) (u v w : ℝ) : (NormedSpace.exp (((u : ℝ) : ℂ) • A) * X * NormedSpace.exp (((v : ℝ) : ℂ) • A) * Y * NormedSpace.exp (((w : ℝ) : ℂ) • A)).trace
    = ∑ i, ∑ j, ((Real.exp ((u + w) * a i + v * a j) : ℝ) : ℂ) * (hat U X i j * hat U Y j i) := by
  rw [he.exp, he.exp, he.exp]
  set Du := diagonal fun i => ((Real.exp (u * a i) : ℝ) : ℂ)
  set Dv := diagonal fun i => ((Real.exp (v * a i) : ℝ) : ℂ)
  set Dw := diagonal fun i => ((Real.exp (w * a i) : ℝ) : ℂ)
  have e : (U * Du * U.conjTranspose * X * (U * Dv * U.conjTranspose) * Y * (U * Dw * U.conjTranspose)).trace = (Du * hat U X * Dv * hat U Y * Dw).trace := by
    have : U * Du * U.conjTranspose * X * (U * Dv * U.conjTranspose) * Y * (U * Dw * U.conjTranspose) = U * (Du * hat U X * Dv * hat U Y * Dw * U.conjTranspose) := by
      unfold hat; simp only [mul_assoc]
    rw [this, trace_mul_comm, mul_assoc, he.left, Matrix.mul_one]
  rw [e]; unfold Matrix.trace; refine sum_congr rfl fun i _ => ?_
  rw [diag_apply, mul_diagonal, Matrix.mul_apply, sum_mul]; refine sum_congr rfl fun j _ => ?_
  rw [mul_diagonal, diagonal_mul, add_mul, Real.exp_add, Real.exp_add]; push_cast; ring

theorem Eig.trace_exp (u : ℝ) : (NormedSpace.exp (((u : ℝ) : ℂ) • A)).trace = ((∑ i, Real.exp (u * a i) : ℝ) : ℂ) := by
  rw [he.exp, mul_assoc, trace_mul_comm, mul_assoc, he.left, Matrix.mul_one]; unfold Matrix.trace; push_cast
  exact sum_congr rfl fun i _ => by rw [diag_apply, diagonal_apply_eq]

omit he in
theorem hat_herm {X : Matrix m m ℂ} (hX : X.IsHermitian) (i j : m) : hat U X j i = starRingEnd ℂ (hat U X i j) := by
  have : (hat U X).conjTranspose = hat U X := by unfold hat; rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hX.eq, mul_assoc]
  exact (congrFun (congrFun this j) i).symm

/-! ### The family of observables -/
variable {ι : Type} [Fintype ι] (X : ι → Matrix m m ℂ) (hX : ∀ x, (X x).IsHermitian)

omit he [Fintype ι] in
/-- Real and imaginary parts of the matrix elements. -/
noncomputable def vv (U : Matrix m m ℂ) (X : ι → Matrix m m ℂ) (x : ι) (q : (m × m) × Bool) : ℝ := if q.2 = true then (hat U (X x) q.1.1 q.1.2).re else (hat U (X x) q.1.1 q.1.2).im
omit he in
/-- A kernel on pairs of eigenvalues. -/
def kq (a : m → ℝ) (k : ℝ → ℝ → ℝ) (q : (m × m) × Bool) : ℝ := k (a q.1.1) (a q.1.2)

omit he [Fintype ι] in
include hX in
theorem JJ_eq (k : ℝ → ℝ → ℝ) (x y : ι) : ∑ i, ∑ j, k (a i) (a j) * (hat U (X x) i j * hat U (X y) j i).re = JJ (vv U X) (kq a k) x y := by
  unfold JJ vv kq; rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool, hat_herm (hX y) i j, Complex.mul_re, Complex.conj_re, Complex.conj_im]; simp; ring

variable {β : ℝ}

include hX in
/-- Equal times. -/
theorem Eig.equal (x y : ι) : ((X x * X y * NormedSpace.exp (((β : ℝ) : ℂ) • A)).trace.re + (X y * X x * NormedSpace.exp (((β : ℝ) : ℂ) • A)).trace.re) / 2 = JJ (vv U X) (kq a (kA β)) x y := by
  have h : ∀ x y, (X x * X y * NormedSpace.exp (((β : ℝ) : ℂ) • A)).trace.re = ∑ i, ∑ j, Real.exp (β * a i) * (hat U (X x) i j * hat U (X y) j i).re := by
    intro x y
    have := he.trace3 (X x) (X y) 0 0 β
    simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one, zero_add, zero_mul, add_zero] at this
    rw [this, Complex.re_sum]; refine sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]; exact sum_congr rfl fun j _ => Complex.re_ofReal_mul _ _
  rw [h, h y x, sum_comm (f := fun i j => Real.exp (β * a i) * (hat U (X y) i j * hat U (X x) j i).re), ← JJ_eq X hX, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, sum_div]; refine sum_congr rfl fun j _ => ?_
  rw [mul_comm (hat U (X y) j i)]; unfold kA; ring

include hX in
/-- The double commutator. -/
theorem Eig.double (x : ι) : 2 * ((X x * X x * (A * NormedSpace.exp (((β : ℝ) : ℂ) • A))).trace.re - (X x * A * X x * NormedSpace.exp (((β : ℝ) : ℂ) • A)).trace.re)
    = JJ (vv U X) (kq a (kD β)) x x := by
  set D := diagonal fun i => ((a i : ℝ) : ℂ) with hD
  set E := diagonal fun i => ((Real.exp (β * a i) : ℝ) : ℂ) with hE
  set Y := hat U (X x) with hY
  have h1 : (X x * X x * (A * NormedSpace.exp (((β : ℝ) : ℂ) • A))).trace = (Y * Y * (D * E)).trace := by
    rw [he.exp, he.eq]
    have : X x * X x * (U * D * U.conjTranspose * (U * E * U.conjTranspose)) = (X x * (U * U.conjTranspose) * X x * (U * D * (U.conjTranspose * U) * E)) * U.conjTranspose := by
      rw [he.right, Matrix.mul_one]; simp only [mul_assoc]
    rw [this, trace_mul_comm, he.left, Matrix.mul_one, hY]; unfold hat; simp only [mul_assoc]
  have h2 : (X x * A * X x * NormedSpace.exp (((β : ℝ) : ℂ) • A)).trace = (Y * D * Y * E).trace := by
    rw [he.exp, he.eq]
    have : X x * (U * D * U.conjTranspose) * X x * (U * E * U.conjTranspose) = (X x * U * D * (U.conjTranspose * X x * U) * E) * U.conjTranspose := by simp only [mul_assoc]
    rw [this, trace_mul_comm, hY]; unfold hat; simp only [mul_assoc]
  have g1 : (Y * Y * (D * E)).trace.re = ∑ i, ∑ j, a i * Real.exp (β * a i) * (Y i j * Y j i).re := by
    unfold Matrix.trace; rw [Complex.re_sum]; refine sum_congr rfl fun i _ => ?_
    rw [hD, hE, diagonal_mul_diagonal, diag_apply, mul_diagonal, Matrix.mul_apply, sum_mul, Complex.re_sum]; refine sum_congr rfl fun j _ => ?_
    rw [← Complex.ofReal_mul, mul_comm, Complex.re_ofReal_mul]
  have g2 : (Y * D * Y * E).trace.re = ∑ i, ∑ j, a j * Real.exp (β * a i) * (Y i j * Y j i).re := by
    unfold Matrix.trace; rw [Complex.re_sum]; refine sum_congr rfl fun i _ => ?_
    rw [hE, diag_apply, mul_diagonal, Matrix.mul_apply, sum_mul, Complex.re_sum]; refine sum_congr rfl fun j _ => ?_
    rw [hD, mul_diagonal]
    have : Y i j * ((a j : ℝ) : ℂ) * Y j i * ((Real.exp (β * a i) : ℝ) : ℂ) = ((a j * Real.exp (β * a i) : ℝ) : ℂ) * (Y i j * Y j i) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]
  rw [h1, h2, g1, g2, ← JJ_eq X hX, ← sum_sub_distrib]
  simp only [← sum_sub_distrib]
  set p : m → m → ℝ := fun i j => (Y i j * Y j i).re with hp
  have ps : ∀ i j, p i j = p j i := fun i j => by simp only [hp, mul_comm]
  have e : ∑ i, ∑ j, (a i * Real.exp (β * a i) * p i j - a j * Real.exp (β * a i) * p i j) = ∑ i, ∑ j, (a j * Real.exp (β * a j) * p i j - a i * Real.exp (β * a j) * p i j) := by
    rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [ps j i]
  change 2 * ∑ i, ∑ j, (a i * Real.exp (β * a i) * p i j - a j * Real.exp (β * a i) * p i j) = ∑ i, ∑ j, kD β (a i) (a j) * p i j
  rw [two_mul]; conv_lhs => rw [add_comm]; lhs; rw [e]
  rw [← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_
  unfold kD; ring

omit he [Fintype ι] in
/-- The time-ordered trace. -/
noncomputable def tO (A : Matrix m m ℂ) (X : ι → Matrix m m ℂ) (β : ℝ) (x y : ι) (u v : ℝ) : ℝ :=
  if u ≤ v then (NormedSpace.exp (((u : ℝ) : ℂ) • A) * X x * NormedSpace.exp (((v - u : ℝ) : ℂ) • A) * X y * NormedSpace.exp (((β - v : ℝ) : ℂ) • A)).trace.re
  else (NormedSpace.exp (((v : ℝ) : ℂ) • A) * X y * NormedSpace.exp (((u - v : ℝ) : ℂ) • A) * X x * NormedSpace.exp (((β - u : ℝ) : ℂ) • A)).trace.re

include hX in
/-- The inner integral does not depend on the first time. -/
theorem Eig.inner (x y : ι) {u : ℝ} (hu : u ∈ Set.Icc 0 β) : ∫ v in (0 : ℝ)..β, tO A X β x y u v = JJ (vv U X) (kq a (kT β)) x y := by
  set p : m → m → ℝ := fun i j => (hat U (X x) i j * hat U (X y) j i).re with hp
  let ka : m → m → ℝ → ℝ := fun i j w => Real.exp ((β - w) * a i + w * a j)
  have kc : ∀ i j, Continuous (ka i j) := fun i j => by simp only [ka]; fun_prop
  have h1 : ∀ v, u ≤ v → tO A X β x y u v = ∑ i, ∑ j, ka i j (v - u) * p i j := by
    intro v huv; unfold tO; rw [if_pos huv, he.trace3, Complex.re_sum]; refine sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]; refine sum_congr rfl fun j _ => ?_
    rw [Complex.re_ofReal_mul]; congr 2; ring
  have h2 : ∀ v, v < u → tO A X β x y u v = ∑ i, ∑ j, ka i j (v - u + β) * p i j := by
    intro v huv; unfold tO; rw [if_neg (not_le.2 huv), he.trace3, Complex.re_sum]
    have : ∀ i, (∑ j, ((Real.exp ((v + (β - u)) * a i + (u - v) * a j) : ℝ) : ℂ) * (hat U (X y) i j * hat U (X x) j i)).re
        = ∑ j, Real.exp ((v + (β - u)) * a i + (u - v) * a j) * p j i := by
      intro i; rw [Complex.re_sum]; refine sum_congr rfl fun j _ => ?_
      rw [Complex.re_ofReal_mul]; simp only [hp]; rw [mul_comm (hat U (X y) i j)]
    rw [sum_congr rfl fun i _ => this i, sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [ka]; congr 2; ring
  have c1 : Continuous fun v => ∑ i, ∑ j, ka i j (v - u) * p i j := by fun_prop
  have c2 : Continuous fun v => ∑ i, ∑ j, ka i j (v - u + β) * p i j := by fun_prop
  have i2 : ∫ v in (0 : ℝ)..u, tO A X β x y u v = ∫ v in (0 : ℝ)..u, ∑ i, ∑ j, ka i j (v - u + β) * p i j := by
    refine intervalIntegral.integral_congr_ae ?_
    have : ∀ᵐ v ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), v ≠ u := by simp [MeasureTheory.ae_iff]
    filter_upwards [this] with v hv hv2
    rw [Set.uIoc_of_le hu.1] at hv2; exact h2 v (lt_of_le_of_ne hv2.2 hv)
  have i1 : ∫ v in u..β, tO A X β x y u v = ∫ v in u..β, ∑ i, ∑ j, ka i j (v - u) * p i j :=
    intervalIntegral.integral_congr fun v hv => by rw [Set.uIcc_of_le hu.2] at hv; exact h1 v hv.1
  have n2 : IntervalIntegrable (tO A X β x y u) MeasureTheory.volume 0 u := by
    refine (c2.intervalIntegrable 0 u).congr_ae ?_
    have : ∀ᵐ v ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), v ≠ u := by simp [MeasureTheory.ae_iff]
    refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).2 ?_
    filter_upwards [this] with v hv hv2
    rw [Set.uIoc_of_le hu.1] at hv2; exact (h2 v (lt_of_le_of_ne hv2.2 hv)).symm
  have n1 : IntervalIntegrable (tO A X β x y u) MeasureTheory.volume u β := by
    refine (c1.intervalIntegrable u β).congr_ae ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall fun v hv => ?_)
    rw [Set.uIoc_of_le hu.2] at hv; exact (h1 v hv.1.le).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals n2 n1, i1, i2]
  have e1 : ∫ v in (0 : ℝ)..u, ∑ i, ∑ j, ka i j (v - u + β) * p i j = ∫ w in (β - u)..β, ∑ i, ∑ j, ka i j w * p i j := by
    have := intervalIntegral.integral_comp_add_right (a := 0) (b := u) (fun w => ∑ i, ∑ j, ka i j w * p i j) (β - u)
    rw [zero_add, show u + (β - u) = β by ring] at this; rw [← this]
    refine intervalIntegral.integral_congr fun v _ => ?_
    simp only [show v - u + β = v + (β - u) by ring]
  have e2 : ∫ v in u..β, ∑ i, ∑ j, ka i j (v - u) * p i j = ∫ w in (0 : ℝ)..(β - u), ∑ i, ∑ j, ka i j w * p i j := by
    have := intervalIntegral.integral_comp_sub_right (a := u) (b := β) (fun w => ∑ i, ∑ j, ka i j w * p i j) u
    rw [sub_self] at this; exact this
  have c0 : Continuous fun w => ∑ i, ∑ j, ka i j w * p i j := by fun_prop
  rw [e1, e2, add_comm, intervalIntegral.integral_add_adjacent_intervals (c0.intervalIntegrable _ _) (c0.intervalIntegrable _ _), ← JJ_eq X hX]
  rw [intervalIntegral.integral_finset_sum fun i _ => (by fun_prop : Continuous fun w => ∑ j, ka i j w * p i j).intervalIntegrable _ _]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finset_sum fun j _ => (by fun_prop : Continuous fun w => ka i j w * p i j).intervalIntegrable _ _]
  exact sum_congr rfl fun j _ => intervalIntegral.integral_mul_const _ _

include hX in
/-- **The double time integral.** -/
theorem Eig.double_integral (hβ : 0 ≤ β) (r : ℝ) (x y : ι) : ∫ u in (0 : ℝ)..β, ∫ v in (0 : ℝ)..β, r * tO A X β x y u v = r * (β * JJ (vv U X) (kq a (kT β)) x y) := by
  have : ∫ u in (0 : ℝ)..β, ∫ v in (0 : ℝ)..β, r * tO A X β x y u v = ∫ _ in (0 : ℝ)..β, r * JJ (vv U X) (kq a (kT β)) x y := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hβ] at hu
    try simp only
    rw [intervalIntegral.integral_const_mul, he.inner X hX x y hu]
  rw [this, intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring

/-! ### Peierls and Bogoliubov -/

/-- `Tr e^A ≤ (dim) e^{⟨A⟩}`. -/
theorem Eig.pb_upper [Nonempty m] : (NormedSpace.exp A).trace.re * Real.exp (-((A * NormedSpace.exp A).trace.re / (NormedSpace.exp A).trace.re)) ≤ Fintype.card m := by
  have h1 : (NormedSpace.exp A).trace = ((∑ i, Real.exp (a i) : ℝ) : ℂ) := by have := he.trace_exp 1; simpa using this
  have h2 : (A * NormedSpace.exp A).trace.re = ∑ i, a i * Real.exp (a i) := by
    have e := he.exp 1
    simp only [Complex.ofReal_one, one_smul, one_mul] at e
    rw [e]; conv_lhs => rw [he.eq]
    have : U * diagonal (fun i => ((a i : ℝ) : ℂ)) * U.conjTranspose * (U * diagonal (fun i => ((Real.exp (a i) : ℝ) : ℂ)) * U.conjTranspose)
        = (U * diagonal (fun i => ((a i : ℝ) : ℂ)) * (U.conjTranspose * U) * diagonal (fun i => ((Real.exp (a i) : ℝ) : ℂ))) * U.conjTranspose := by simp only [mul_assoc]
    rw [this, he.left, Matrix.mul_one, trace_mul_comm, mul_assoc, ← mul_assoc, he.left, Matrix.one_mul, diagonal_mul_diagonal]
    unfold Matrix.trace; rw [Complex.re_sum]; refine sum_congr rfl fun i _ => ?_
    rw [diag_apply, diagonal_apply_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [h1, Complex.ofReal_re, h2]
  set Z := ∑ i, Real.exp (a i)
  have hZ : 0 < Z := sum_pos (fun i _ => Real.exp_pos _) univ_nonempty
  set μ := (∑ i, a i * Real.exp (a i)) / Z with hμ
  have : ∀ i, Real.exp (a i) * (Real.exp (-μ) * (1 - a i + μ)) ≤ 1 := by
    intro i
    have h := Real.add_one_le_exp (μ - a i)
    have h3 : Real.exp (-μ) * (1 - a i + μ) ≤ Real.exp (-μ) * Real.exp (μ - a i) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    rw [← Real.exp_add, show -μ + (μ - a i) = -a i by ring] at h3
    calc _ ≤ Real.exp (a i) * Real.exp (-a i) := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hs := sum_le_sum fun i (_ : i ∈ univ) => this i
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one] at hs
  refine le_trans (le_of_eq ?_) hs
  have e : ∀ i, Real.exp (a i) * (Real.exp (-μ) * (1 - a i + μ)) = Real.exp (-μ) * ((1 + μ) * Real.exp (a i) - a i * Real.exp (a i)) := fun i => by ring
  simp only [e, ← mul_sum, sum_sub_distrib]
  have hm : ∑ i, a i * Real.exp (a i) = μ * Z := by rw [hμ]; field_simp
  rw [hm]; ring

/-- `Tr e^A ≥ e^{⟨ψ, A ψ⟩}` for real vectors, not normalised. -/
theorem Eig.pb_lower (ψ : m → ℝ) {N : ℝ} (hN : 0 < N) (h1 : ∑ i, ψ i ^ 2 = N) : Real.exp ((∑ i, ∑ j, ψ i * (A i j).re * ψ j) / N) ≤ (NormedSpace.exp A).trace.re := by
  have hZ : (NormedSpace.exp A).trace = ((∑ i, Real.exp (a i) : ℝ) : ℂ) := by have := he.trace_exp 1; simpa using this
  rw [hZ, Complex.ofReal_re]
  set f : m → ℂ := fun n => ∑ i, starRingEnd ℂ (U i n) * ψ i with hf
  set w : m → ℝ := fun n => Complex.normSq (f n) with hw
  have quad : ∀ D : m → ℝ, ∑ i, ∑ j, (ψ i : ℂ) * (U * diagonal (fun n => ((D n : ℝ) : ℂ)) * U.conjTranspose) i j * ψ j = ((∑ n, D n * w n : ℝ) : ℂ) := by
    intro D
    have e : ∀ i j, (ψ i : ℂ) * (U * diagonal (fun n => ((D n : ℝ) : ℂ)) * U.conjTranspose) i j * ψ j = ∑ n, ((D n : ℝ) : ℂ) * ((ψ i * U i n) * (starRingEnd ℂ (U j n) * ψ j)) := by
      intro i j; rw [Matrix.mul_apply, mul_sum, sum_mul]; refine sum_congr rfl fun n _ => ?_
      rw [mul_diagonal, conjTranspose_apply]; change _ * (_ * starRingEnd ℂ (U j n)) * _ = _; ring
    simp only [e]; rw [sum_congr rfl fun i _ => sum_comm, sum_comm]; push_cast
    refine sum_congr rfl fun n _ => ?_
    have h2 : ((w n : ℝ) : ℂ) = (∑ i, ψ i * U i n) * ∑ j, starRingEnd ℂ (U j n) * ψ j := by
      rw [hw]; simp only; rw [Complex.normSq_eq_conj_mul_self, hf]; simp only
      rw [map_sum]; congr 1; refine sum_congr rfl fun i _ => ?_
      rw [map_mul, Complex.conj_conj, Complex.conj_ofReal, mul_comm]
    rw [h2, sum_mul_sum, mul_sum]; exact sum_congr rfl fun i _ => by rw [mul_sum]
  have w0 : ∀ n, 0 ≤ w n := fun n => Complex.normSq_nonneg _
  have hw1 : ∑ n, w n = N := by
    have h := quad fun _ => 1
    have o : U * diagonal (fun _ : m => ((1 : ℝ) : ℂ)) * U.conjTranspose = 1 := by
      rw [show (diagonal fun _ : m => ((1 : ℝ) : ℂ)) = (1 : Matrix m m ℂ) from by rw [Complex.ofReal_one]; exact diagonal_one, Matrix.mul_one, he.right]
    rw [o] at h
    have h3 : ∑ i, ∑ j, (ψ i : ℂ) * (1 : Matrix m m ℂ) i j * ψ j = ((∑ i, ψ i ^ 2 : ℝ) : ℂ) := by
      push_cast; refine sum_congr rfl fun i _ => ?_
      rw [sum_eq_single i (fun j _ hj => by rw [Matrix.one_apply_ne (Ne.symm hj)]; ring) (by simp), Matrix.one_apply_eq]; ring
    rw [h3, h1] at h; have := Complex.ofReal_injective h; simpa using this.symm
  have hμ : ∑ i, ∑ j, ψ i * (A i j).re * ψ j = ∑ n, a n * w n := by
    have h := congrArg Complex.re (quad a)
    rw [← he.eq, Complex.ofReal_re, Complex.re_sum] at h; rw [← h]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]; refine sum_congr rfl fun j _ => ?_
    have e : (ψ i : ℂ) * A i j * ψ j = ((ψ i * ψ j : ℝ) : ℂ) * A i j := by push_cast; ring
    rw [e, Complex.re_ofReal_mul]; ring
  rw [hμ]; set μ := (∑ n, a n * w n) / N with hmu
  have wN : ∀ n, w n ≤ N := fun n => by rw [← hw1]; exact single_le_sum (fun n _ => w0 n) (mem_univ n)
  have t : ∀ n, Real.exp μ * (1 + a n - μ) * (w n / N) ≤ Real.exp (a n) := by
    intro n
    have h := Real.add_one_le_exp (a n - μ)
    have h3 : Real.exp μ * (1 + a n - μ) ≤ Real.exp (a n) := by
      calc _ ≤ Real.exp μ * Real.exp (a n - μ) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have q0 : 0 ≤ w n / N := div_nonneg (w0 n) hN.le
    have q1 : w n / N ≤ 1 := (div_le_one hN).2 (wN n)
    calc _ ≤ Real.exp (a n) * (w n / N) := mul_le_mul_of_nonneg_right h3 q0
      _ ≤ _ := mul_le_of_le_one_right (Real.exp_pos _).le q1
  refine le_trans (le_of_eq ?_) (sum_le_sum fun n (_ : n ∈ univ) => t n)
  have e : ∀ n, Real.exp μ * (1 + a n - μ) * (w n / N) = Real.exp μ / N * ((1 - μ) * w n + a n * w n) := fun n => by ring
  simp only [e, ← mul_sum, sum_add_distrib]; rw [hw1]
  have : ∑ n, a n * w n = μ * N := by rw [hmu]; field_simp
  rw [this]; field_simp; ring

end Basis
end Heat
