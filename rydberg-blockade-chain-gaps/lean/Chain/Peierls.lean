import Chain.Tight
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen

/-! Bounds of `Tr exp(-bA)` from above and below by diagonal matrices, and for the ring of atoms. -/

namespace Chain

open Matrix Finset Filter Topology

section general
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem row_one {W : Matrix n n ℝ} (h : W * Wᵀ = 1) (s : n) : ∑ i, W s i ^ 2 = 1 := by
  have := congrFun (congrFun h s) s
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
  rw [← this]; exact sum_congr rfl fun i _ => by rw [transpose_apply, sq]

theorem col_one {W : Matrix n n ℝ} (h : Wᵀ * W = 1) (i : n) : ∑ s, W s i ^ 2 = 1 := by
  have := congrFun (congrFun h i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
  rw [← this]; exact sum_congr rfl fun s _ => by rw [transpose_apply, sq]

theorem jensen (w y : n → ℝ) (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) :
    Real.exp (∑ i, w i * y i) ≤ ∑ i, w i * Real.exp (y i) := by
  have := convexOn_exp.map_sum_le (t := univ) (w := w) (p := y) (fun i _ => h0 i) h1 fun i _ => Set.mem_univ _
  simpa only [smul_eq_mul] using this

/-- `∑ exp(-b A_ss) ≤ Tr exp(-bA)`. -/
theorem peierls_lower {A : Matrix n n ℝ} (hA : A.IsHermitian) (b : ℝ) :
    ∑ s, Real.exp (-b * A s s) ≤ ∑ i, Real.exp (-b * hA.eigenvalues i) := by
  obtain ⟨W, h1, h2, h3⟩ := exists_diag hA
  have e : ∀ s, A s s = ∑ i, W s i ^ 2 * hA.eigenvalues i := fun s => by
    conv_lhs => rw [h3]
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, transpose_apply]; ring
  calc _ ≤ ∑ s, ∑ i, W s i ^ 2 * Real.exp (-b * hA.eigenvalues i) := by
        refine sum_le_sum fun s _ => ?_
        have := jensen (fun i => W s i ^ 2) (fun i => -b * hA.eigenvalues i) (fun i => sq_nonneg _) (row_one h1 s)
        refine le_trans (le_of_eq ?_) this
        rw [e, mul_sum]; congr 1; exact sum_congr rfl fun i _ => by ring
    _ = _ := by
        rw [sum_comm]; exact sum_congr rfl fun i _ => by rw [← sum_mul, col_one h2, one_mul]

/-- If `A ≥ diag B` as quadratic forms, then `Tr exp(-bA) ≤ ∑ exp(-b B_s)`. -/
theorem peierls_upper {A : Matrix n n ℝ} (hA : A.IsHermitian) {b : ℝ} (hb : 0 ≤ b) (B : n → ℝ)
    (hB : ∀ x : n → ℝ, ∑ s, B s * x s ^ 2 ≤ ∑ s, ∑ s', x s * A s s' * x s') :
    ∑ i, Real.exp (-b * hA.eigenvalues i) ≤ ∑ s, Real.exp (-b * B s) := by
  obtain ⟨W, h1, h2, h3⟩ := exists_diag hA
  have hdiag : Wᵀ * A * W = diagonal hA.eigenvalues := by
    conv_lhs => rw [h3]
    calc Wᵀ * (W * diagonal hA.eigenvalues * Wᵀ) * W = (Wᵀ * W) * diagonal hA.eigenvalues * (Wᵀ * W) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h2, Matrix.one_mul, Matrix.mul_one]
  have e : ∀ i, ∑ s, ∑ s', W s i * A s s' * W s' i = hA.eigenvalues i := fun i => by
    have := congrFun (congrFun hdiag i) i
    rw [diagonal_apply_eq] at this
    rw [← this, Matrix.mul_apply, sum_comm]
    refine sum_congr rfl fun s' _ => ?_
    rw [Matrix.mul_apply, sum_mul]; exact sum_congr rfl fun s _ => by rw [transpose_apply]
  calc _ ≤ ∑ i, ∑ s, W s i ^ 2 * Real.exp (-b * B s) := by
        refine sum_le_sum fun i _ => ?_
        have j := jensen (fun s => W s i ^ 2) (fun s => -b * B s) (fun s => sq_nonneg _) (col_one h2 i)
        refine le_trans (Real.exp_le_exp.2 ?_) j
        have h : ∑ s, B s * W s i ^ 2 ≤ hA.eigenvalues i := (hB fun s => W s i).trans (le_of_eq (e i))
        have h' : ∑ s, W s i ^ 2 * (-b * B s) = -b * ∑ s, B s * W s i ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
        rw [h']; linarith [mul_le_mul_of_nonneg_left h hb]
    _ = _ := by
        rw [sum_comm]; exact sum_congr rfl fun s _ => by rw [← sum_mul, row_one h1, one_mul]

end general

/-! ### No blockade: `Z_N(b) ≤ ζ^N` with the partition function `ζ` of one free atom -/

theorem trace_ker_le (n m : ℕ) {c h t : ℝ} (h0 : 0 ≤ h) (t0 : 0 ≤ t) :
    trace (ker m c h t ^ (n + 1)) ≤ trace (step1 c h t ^ (m + 1)) ^ (n + 1) := by
  have e1 : trace (step1 c h t ^ (m + 1)) = ∑ p, wt m c h t p := trace_pow_cycle _ m
  rw [e1, trace_pow_cycle, Fintype.sum_pow]
  refine sum_le_sum fun p _ => ?_
  have e2 : ∏ x, √(wt m c h t (p (x + 1))) = ∏ x, √(wt m c h t (p x)) :=
    Equiv.prod_comp (Equiv.addRight (1 : Fin (n + 1))) fun x => √(wt m c h t (p x))
  calc ∏ x, ker m c h t (p x) (p (x + 1)) ≤ ∏ x, √(wt m c h t (p x)) * √(wt m c h t (p (x + 1))) := by
        refine Finset.prod_le_prod₀ (fun x _ => ker_nonneg _ _) fun x _ => ?_
        unfold ker; split_ifs
        · rw [mul_one]
        · rw [mul_zero, zero_mul]; positivity
    _ = ∏ x, wt m c h t (p x) := by
        rw [prod_mul_distrib, e2, ← prod_mul_distrib]
        exact prod_congr rfl fun x _ => Real.mul_self_sqrt (wt_nonneg h0 t0 _)

/-- `-` the generator of one free atom: `0`, `a` on the diagonal, `-h` beside it. -/
noncomputable def atom (a h : ℝ) : Matrix Bool Bool ℝ := fun p q => if p = q then (if p = true then a else 0) else -h

theorem atom_symm (a h : ℝ) : (atom a h).IsHermitian := by
  ext p q; cases p <;> cases q <;> simp [atom]

section limit
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem trace_step_tendsto (a h : ℝ) :
    Tendsto (fun m : ℕ => trace (step1 (-a) h (1 / ((m : ℝ) + 1)) ^ (m + 1))) atTop
      (𝓝 (∑ i, Real.exp (-1 * (atom_symm a h).eigenvalues i))) := by
  have entry : ∀ p q : Bool, HasDerivAt (fun t => step1 (-a) h t p q) (((-1 : ℝ) • atom a h) p q) 0 := fun p q => by
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (t * -a)) (-a) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (-a)).exp
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ => t * h) h 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const h
    have h3 : HasDerivAt ((fun t : ℝ => Real.exp (t * -a)) * fun t : ℝ => t * h)
        (-a * (0 * h) + Real.exp (0 * -a) * h) 0 := HasDerivAt.mul h1 h2
    cases p <;> cases q
    · refine HasDerivAt.congr_deriv (f := fun _ : ℝ => (1 : ℝ) * 1) (hasDerivAt_const _ _) ?_
      simp [atom]
    · refine HasDerivAt.congr_deriv (f := fun t : ℝ => 1 * (t * h)) (HasDerivAt.const_mul 1 h2) ?_
      simp [atom]
    · refine HasDerivAt.congr_deriv (f := fun t : ℝ => Real.exp (t * -a) * (t * h)) h3 ?_
      simp [atom]
    · refine HasDerivAt.congr_deriv (f := fun t : ℝ => Real.exp (t * -a) * 1) (HasDerivAt.mul_const h1 1) ?_
      simp [atom]
  have e : step1 (-a) h = fun t => ∑ p, ∑ q, step1 (-a) h t p q • Matrix.single p q (1 : ℝ) := by
    funext t
    conv_lhs => rw [Matrix.matrix_eq_sum_single (step1 (-a) h t)]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  have e' : (-1 : ℝ) • atom a h = ∑ p, ∑ q, ((-1 : ℝ) • atom a h) p q • Matrix.single p q (1 : ℝ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single ((-1 : ℝ) • atom a h)]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  have hd : HasDerivAt (step1 (-a) h) ((-1 : ℝ) • atom a h) 0 := by
    rw [e, e']
    exact HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ => (entry p q).smul_const _
  have hz : step1 (-a) h 0 = 1 := by
    ext p q; cases p <;> cases q <;> simp [step1, tau, Matrix.one_apply]
  have h1 := tendsto_pow_exp hd hz
  have h2 : Continuous (Matrix.traceLinearMap Bool ℝ ℝ) := LinearMap.continuous_of_finiteDimensional _
  rw [← trace_exp_eq (atom_symm a h) 1]
  exact (h2.tendsto _).comp h1

end limit

/-- One free atom: the eigenvalues `x ≤ y` satisfy `x + y = a`, `x y = -h²`. -/
theorem atom_sum_le {a h : ℝ} (ha : 0 < a) :
    ∑ i, Real.exp (-1 * (atom_symm a h).eigenvalues i) ≤ Real.exp (h ^ 2 / a) + Real.exp (-a) := by
  have t1 := trace_pow_eq (atom_symm a h) 1
  have t2 := trace_pow_eq (atom_symm a h) 2
  rw [pow_one] at t1
  rw [pow_two] at t2
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_bool, atom, pow_one] at t1 t2
  norm_num at t1 t2
  rw [Fintype.sum_bool]
  generalize (atom_symm a h).eigenvalues true = x at *
  generalize (atom_symm a h).eigenvalues false = y at *
  have hxy : x * y = -h ^ 2 := by
    have : (x + y) ^ 2 = a ^ 2 := by rw [← t1]
    linarith
  have key : ∀ x y : ℝ, x + y = a → x * y = -h ^ 2 → x ≤ y →
      Real.exp (-1 * x) + Real.exp (-1 * y) ≤ Real.exp (h ^ 2 / a) + Real.exp (-a) := fun x y h1 h2 h3 => by
    have hx : x ≤ 0 := by
      by_contra hc; push Not at hc
      linarith [mul_pos hc (hc.trans_le h3), sq_nonneg h]
    refine add_le_add (Real.exp_le_exp.2 ?_) (Real.exp_le_exp.2 (by linarith))
    rw [le_div_iff₀ ha]
    have : x * (a - x) = -h ^ 2 := by rw [← h2]; congr 1; linarith
    linarith [sq_nonneg x]
  rcases le_total x y with h3 | h3
  · exact key x y t1.symm hxy h3
  · rw [add_comm (Real.exp (-1 * x))]
    exact key y x (by linarith) (by linarith) h3

/-- `Z_N(b) ≤ ζ^N`, `ζ = exp(b²/(4a)) + exp(-a)`, `a = -bΔ > 0`. -/
theorem free_bound (n : ℕ) {Δ b : ℝ} (hb : 0 < b) (hΔ : Δ < 0) :
    ∑ i, Real.exp (-b * (ham_symm n Δ 1).eigenvalues i) ≤
      (Real.exp ((b / 2) ^ 2 / (b * -Δ)) + Real.exp (-(b * -Δ))) ^ (n + 1) := by
  have ha : 0 < b * -Δ := mul_pos hb (by linarith)
  have l1 := trace_ker_tendsto n Δ hb
  have l2 := (trace_step_tendsto (b * -Δ) (b / 2)).pow (n + 1)
  have e : -(b * -Δ) = b * Δ := by ring
  rw [e] at l2
  have h := le_of_tendsto_of_tendsto' l1 l2 fun m => trace_ker_le n m (by positivity) (by positivity)
  refine h.trans (pow_le_pow_left₀ (sum_nonneg fun i _ => (Real.exp_pos _).le) (atom_sum_le ha) _)

end Chain
