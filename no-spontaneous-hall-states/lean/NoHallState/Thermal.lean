/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoHallState.Base

/-!
# Inequalities for thermal states of finite systems

`Zp K = Tr e^K` (with `K = -β H`: the partition function).  For Hermitian `K`:
* `gibbs_variational`: `Tr (ρ K) + S(ρ) ≤ log Tr e^K` for every density matrix `ρ`;
* `peierls_bogoliubov`: `log Tr e^K + ⟨B⟩ ≤ log Tr e^(K+B)`;
* `bogoliubov`: `|⟨[C,A]⟩|² ≤ ⟨[[K,C],C*]⟩ ⟨(A A* + A* A)/2⟩`;
* `norm_trace_exp_mul_le`: `|⟨X⟩| ≤ ‖X‖`.
-/

open Matrix Finset
open NormedSpace (exp)
open scoped ComplexConjugate ComplexOrder

namespace NoHallState

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The partition function `Tr e^K`, `K = -β H`. -/
noncomputable def Zp (K : Matrix n n ℂ) : ℝ := (trace (exp K)).re

/-- The entropy `-∑ p_i log p_i` of a density matrix with the eigenvalues `p_i`. -/
noncomputable def entropy {ρ : Matrix n n ℂ} (h : ρ.IsHermitian) : ℝ := ∑ i, Real.negMulLog (h.eigenvalues i)

/-- `K = U diag(k) U*` with a unitary `U`. -/
structure Diag (K U : Matrix n n ℂ) (k : n → ℝ) : Prop where
  l : Uᴴ * U = 1
  r : U * Uᴴ = 1
  eq : K = U * diagonal (fun i => (k i : ℂ)) * Uᴴ

theorem diag_of_herm {K : Matrix n n ℂ} (hK : K.IsHermitian) :
    Diag K (hK.eigenvectorUnitary : Matrix n n ℂ) hK.eigenvalues where
  l := by rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  r := by rw [← star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _
  eq := by
    have h := hK.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h

namespace Diag
variable {K U : Matrix n n ℂ} {k : n → ℝ}

theorem expd (h : Diag K U k) : Diag (exp K) U (fun i => Real.exp (k i)) := by
  refine ⟨h.l, h.r, ?_⟩
  have hu : U⁻¹ = Uᴴ := inv_eq_right_inv h.r
  have h1 := Matrix.exp_conj U (diagonal fun i => (k i : ℂ)) ⟨⟨U, Uᴴ, h.r, h.l⟩, rfl⟩
  rw [hu, ← h.eq] at h1
  rw [h1, Matrix.exp_diagonal]
  congr 3
  funext i
  rw [Pi.coe_exp, Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]

theorem trace_mul (h : Diag K U k) (X : Matrix n n ℂ) : trace (K * X) = ∑ i, (k i : ℂ) * (Uᴴ * X * U) i i := by
  rw [h.eq, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  simp only [trace, diag_apply, diagonal_mul]

theorem trace_eq (h : Diag K U k) : trace K = ((∑ i, k i : ℝ) : ℂ) := by
  have := h.trace_mul 1
  rw [Matrix.mul_one] at this
  rw [this, Matrix.mul_one, h.l]; simp

theorem Zp_eq (h : Diag K U k) : Zp K = ∑ i, Real.exp (k i) := by rw [Zp, h.expd.trace_eq, Complex.ofReal_re]

theorem add_const (h : Diag K U k) (c : ℝ) : Diag (K + (c : ℂ) • 1) U (fun i => k i + c) := by
  refine ⟨h.l, h.r, ?_⟩
  have : (diagonal fun i => ((k i + c : ℝ) : ℂ)) = diagonal (fun i => (k i : ℂ)) + (c : ℂ) • (1 : Matrix n n ℂ) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [this, Matrix.mul_add, Matrix.add_mul, ← h.eq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h.r]

end Diag

theorem Zp_pos [Nonempty n] {K : Matrix n n ℂ} (hK : K.IsHermitian) : 0 < Zp K := by
  rw [(diag_of_herm hK).Zp_eq]; positivity

theorem trace_exp_eq {K : Matrix n n ℂ} (hK : K.IsHermitian) : trace (exp K) = (Zp K : ℂ) := by
  rw [(diag_of_herm hK).expd.trace_eq, (diag_of_herm hK).Zp_eq]

theorem Zp_add_const {K : Matrix n n ℂ} (hK : K.IsHermitian) (c : ℝ) : Zp (K + (c : ℂ) • 1) = Real.exp c * Zp K := by
  rw [((diag_of_herm hK).add_const c).Zp_eq, (diag_of_herm hK).Zp_eq, mul_sum]
  exact sum_congr rfl fun i _ => by rw [Real.exp_add, mul_comm]

/-- The trace of the exponential does not change under a unitary transformation. -/
theorem Zp_conj {V : Matrix n n ℂ} (l : Vᴴ * V = 1) (r : V * Vᴴ = 1) (K : Matrix n n ℂ) : Zp (V * K * Vᴴ) = Zp K := by
  have hu : V⁻¹ = Vᴴ := inv_eq_right_inv r
  have h1 := Matrix.exp_conj V K ⟨⟨V, Vᴴ, r, l⟩, rfl⟩
  rw [hu] at h1
  rw [Zp, h1, trace_mul_comm, ← Matrix.mul_assoc, l, Matrix.one_mul, Zp]

/-! ### Peierls' inequality and the variational principle -/

theorem quad_diag (W : Matrix n n ℂ) (k : n → ℝ) (i : n) :
    (Wᴴ * diagonal (fun j => (k j : ℂ)) * W) i i = ((∑ j, ‖W j i‖ ^ 2 * k j : ℝ) : ℂ) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [diagonal_mul, conjTranspose_apply, mul_left_comm, Complex.star_def, Complex.conj_mul', mul_comm]
  push_cast; ring

theorem col_sum {W : Matrix n n ℂ} (l : Wᴴ * W = 1) (i : n) : ∑ j, ‖W j i‖ ^ 2 = 1 := by
  have h := quad_diag W (fun _ => 1) i
  have h1 : (diagonal fun _ : n => ((1 : ℝ) : ℂ)) = 1 := by rw [Complex.ofReal_one]; exact diagonal_one
  rw [h1, Matrix.mul_one, l, one_apply_eq] at h
  have h2 := Complex.ofReal_injective (h.symm.trans Complex.ofReal_one.symm)
  simpa using h2

theorem row_sum {W : Matrix n n ℂ} (r : W * Wᴴ = 1) (j : n) : ∑ i, ‖W j i‖ ^ 2 = 1 := by
  have h := col_sum (W := Wᴴ) (by rw [conjTranspose_conjTranspose]; exact r) j
  simpa [conjTranspose_apply] using h

/-- **Peierls' inequality.** -/
theorem peierls {K V : Matrix n n ℂ} (hK : K.IsHermitian) (l : Vᴴ * V = 1) (r : V * Vᴴ = 1) :
    ∑ i, Real.exp ((Vᴴ * K * V) i i).re ≤ Zp K := by
  have h := diag_of_herm hK
  set U : Matrix n n ℂ := (hK.eigenvectorUnitary : Matrix n n ℂ)
  set k := hK.eigenvalues
  have l' : (Uᴴ * V)ᴴ * (Uᴴ * V) = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U, h.r, Matrix.one_mul, l]
  have r' : (Uᴴ * V) * (Uᴴ * V)ᴴ = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc V, r, Matrix.one_mul, h.l]
  have e : Vᴴ * K * V = (Uᴴ * V)ᴴ * diagonal (fun i => (k i : ℂ)) * (Uᴴ * V) := by
    conv_lhs => rw [h.eq]
    rw [conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
  rw [h.Zp_eq]
  calc ∑ i, Real.exp ((Vᴴ * K * V) i i).re ≤ ∑ i, ∑ j, ‖(Uᴴ * V) j i‖ ^ 2 * Real.exp (k j) := by
        refine sum_le_sum fun i _ => ?_
        rw [e, quad_diag, Complex.ofReal_re]
        have := convexOn_exp.map_sum_le (t := univ) (w := fun j => ‖(Uᴴ * V) j i‖ ^ 2) (p := k) (fun j _ => sq_nonneg _)
          (col_sum l' i) (fun _ _ => Set.mem_univ _)
        simpa only [smul_eq_mul] using this
    _ = ∑ j, Real.exp (k j) := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [← sum_mul, row_sum r' j, one_mul]

/-- Gibbs' inequality for numbers. -/
theorem gibbs_numbers (p x : n → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) :
    ∑ i, p i * x i + ∑ i, Real.negMulLog (p i) ≤ Real.log (∑ i, Real.exp (x i)) := by
  have hne : Nonempty n := by
    by_contra h; rw [not_nonempty_iff] at h; simp at h1
  set S := ∑ i, Real.exp (x i) with hS
  have hSp : 0 < S := by positivity
  have key : ∀ i, p i * x i + Real.negMulLog (p i) - p i * Real.log S ≤ Real.exp (x i) / S - p i := by
    intro i
    rcases (hp i).eq_or_lt with h0 | h0
    · rw [← h0]; simp; positivity
    · have h2 := Real.log_le_sub_one_of_pos (x := Real.exp (x i) / (S * p i)) (by positivity)
      rw [Real.log_div (by positivity) (by positivity), Real.log_exp, Real.log_mul hSp.ne' h0.ne'] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 h0.le
      have h4 : p i * (Real.exp (x i) / (S * p i) - 1) = Real.exp (x i) / S - p i := by field_simp
      rw [h4] at h3
      rw [Real.negMulLog]
      nlinarith
  have h5 := sum_le_sum fun i (_ : i ∈ univ) => key i
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← sum_mul, h1, ← sum_div, ← hS, div_self hSp.ne'] at h5
  linarith

/-- **Gibbs' variational principle**: `Tr ρK + S(ρ) ≤ log Tr e^K`. -/
theorem gibbs_variational {ρ K : Matrix n n ℂ} (hρ : ρ.PosSemidef) (h1 : trace ρ = 1) (hK : K.IsHermitian) :
    (trace (ρ * K)).re + entropy hρ.1 ≤ Real.log (Zp K) := by
  have h := diag_of_herm hρ.1
  have hs : ∑ i, hρ.1.eigenvalues i = 1 := by
    have := h.trace_eq; rw [h1] at this
    exact Complex.ofReal_injective (this.symm.trans Complex.ofReal_one.symm)
  have hne : Nonempty n := by
    by_contra h; rw [not_nonempty_iff] at h; simp at hs
  have h2 := gibbs_numbers _ (fun i => (((hρ.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ * K * hρ.1.eigenvectorUnitary) i i).re)
    (fun i => hρ.eigenvalues_nonneg i) hs
  have h3 : (trace (ρ * K)).re = ∑ i, hρ.1.eigenvalues i *
      (((hρ.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ * K * hρ.1.eigenvectorUnitary) i i).re := by
    rw [h.trace_mul, Complex.re_sum]; exact sum_congr rfl fun i _ => by rw [Complex.re_ofReal_mul]
  rw [h3, entropy]
  exact h2.trans (Real.log_le_log (by positivity) (peierls hK h.l h.r))

/-- **The inequality of Peierls and Bogoliubov**: `log Tr e^K + ⟨B⟩_K ≤ log Tr e^(K+B)`. -/
theorem peierls_bogoliubov [Nonempty n] {K B : Matrix n n ℂ} (hK : K.IsHermitian) (hB : B.IsHermitian) :
    Real.log (Zp K) + (trace (exp K * B)).re / Zp K ≤ Real.log (Zp (K + B)) := by
  have h := diag_of_herm hK
  set U : Matrix n n ℂ := (hK.eigenvectorUnitary : Matrix n n ℂ)
  set k := hK.eigenvalues
  have hZ := Zp_pos hK
  have h2 := gibbs_numbers (fun i => Real.exp (k i) / Zp K) (fun i => ((Uᴴ * (K + B) * U) i i).re)
    (fun i => by positivity) (by rw [← sum_div, ← h.Zp_eq, div_self hZ.ne'])
  have h3 := h2.trans (Real.log_le_log (by positivity) (peierls (hK.add hB) h.l h.r))
  have e1 : ∀ i, ((Uᴴ * (K + B) * U) i i).re = k i + ((Uᴴ * B * U) i i).re := by
    intro i
    have : Uᴴ * K * U = diagonal (fun i => (k i : ℂ)) := by
      conv_lhs => rw [h.eq]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, h.l, Matrix.mul_one, ← Matrix.mul_assoc, h.l, Matrix.one_mul]
    rw [Matrix.mul_add, Matrix.add_mul, this]; simp
  have e2 : (trace (exp K * B)).re = ∑ i, Real.exp (k i) * ((Uᴴ * B * U) i i).re := by
    rw [h.expd.trace_mul, Complex.re_sum]; exact sum_congr rfl fun i _ => by rw [Complex.re_ofReal_mul]
  have e3 : ∑ i, Real.exp (k i) / Zp K * ((Uᴴ * (K + B) * U) i i).re + ∑ i, Real.negMulLog (Real.exp (k i) / Zp K)
      = Real.log (Zp K) + (trace (exp K * B)).re / Zp K := by
    rw [e2, sum_div, ← sum_add_distrib]
    have : Real.log (Zp K) = ∑ i, Real.exp (k i) / Zp K * Real.log (Zp K) := by
      rw [← sum_mul, ← sum_div, ← h.Zp_eq, div_self hZ.ne', one_mul]
    rw [this, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [e1, Real.negMulLog, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]; ring
  rw [e3] at h3; exact h3

/-! ### Bogoliubov's inequality -/

/-- `(e^a - e^b)² ≤ (e^a - e^b)(a - b)(e^a + e^b)/2`, that is `tanh u ≤ u`. -/
theorem exp_sub_sq (a b : ℝ) :
    (Real.exp a - Real.exp b) ^ 2 ≤ ((Real.exp a - Real.exp b) * (a - b)) * ((Real.exp a + Real.exp b) / 2) := by
  wlog hab : b ≤ a generalizing a b
  · have := this b a (le_of_not_ge hab); linarith
  have hu : 0 ≤ (a - b) / 2 := by linarith
  have h0 : 0 ≤ Real.exp a - Real.exp b := by linarith [Real.exp_le_exp.2 hab]
  have h1 : Real.sinh ((a - b) / 2) ≤ (a - b) / 2 * Real.cosh ((a - b) / 2) := by
    have hm : MonotoneOn (fun u => u * Real.cosh u - Real.sinh u) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun u hu => ?_
      rw [interior_Ici, Set.mem_Ioi] at hu
      have : deriv (fun u => u * Real.cosh u - Real.sinh u) u = u * Real.sinh u := by
        have h := ((hasDerivAt_id u).mul (Real.hasDerivAt_cosh u)).sub (Real.hasDerivAt_sinh u)
        have h' := h.deriv
        simp only [id] at h'
        have e : (fun u => u * Real.cosh u - Real.sinh u) = (id * Real.cosh - Real.sinh) := by ext; simp
        rw [e, h']; ring
      rw [this]; exact mul_nonneg hu.le (Real.sinh_nonneg_iff.2 hu.le)
    have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hu) hu
    simp only [zero_mul, Real.sinh_zero, sub_zero] at this
    linarith
  have e1 : Real.exp a - Real.exp b = 2 * Real.exp ((a + b) / 2) * Real.sinh ((a - b) / 2) := by
    rw [Real.sinh_eq, show 2 * Real.exp ((a + b) / 2) * ((Real.exp ((a - b) / 2) - Real.exp (-((a - b) / 2))) / 2)
      = Real.exp ((a + b) / 2) * Real.exp ((a - b) / 2) - Real.exp ((a + b) / 2) * Real.exp (-((a - b) / 2)) by ring,
      ← Real.exp_add, ← Real.exp_add]
    congr 2 <;> ring
  have e2 : Real.exp a + Real.exp b = 2 * Real.exp ((a + b) / 2) * Real.cosh ((a - b) / 2) := by
    rw [Real.cosh_eq, show 2 * Real.exp ((a + b) / 2) * ((Real.exp ((a - b) / 2) + Real.exp (-((a - b) / 2))) / 2)
      = Real.exp ((a + b) / 2) * Real.exp ((a - b) / 2) + Real.exp ((a + b) / 2) * Real.exp (-((a - b) / 2)) by ring,
      ← Real.exp_add, ← Real.exp_add]
    congr 2 <;> ring
  have h2 : Real.exp a - Real.exp b ≤ (a - b) * ((Real.exp a + Real.exp b) / 2) := by
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 2 * Real.exp ((a + b) / 2))
    linarith
  calc _ = (Real.exp a - Real.exp b) * (Real.exp a - Real.exp b) := sq _
    _ ≤ (Real.exp a - Real.exp b) * ((a - b) * ((Real.exp a + Real.exp b) / 2)) := mul_le_mul_of_nonneg_left h2 h0
    _ = _ := by ring

/-- **Bogoliubov's inequality** `|⟨[C,A]⟩|² ≤ ⟨[[K,C],C*]⟩ ⟨(A A* + A* A)/2⟩`, all averages multiplied by `Tr e^K`. -/
theorem bogoliubov {K : Matrix n n ℂ} (hK : K.IsHermitian) (C A : Matrix n n ℂ) :
    ‖trace (exp K * (C * A - A * C))‖ ^ 2 ≤ (trace (exp K * ((K * C - C * K) * Cᴴ - Cᴴ * (K * C - C * K)))).re
      * (trace (exp K * ((1 / 2 : ℂ) • (A * Aᴴ + Aᴴ * A)))).re := by
  have h := diag_of_herm hK
  set U : Matrix n n ℂ := (hK.eigenvectorUnitary : Matrix n n ℂ)
  set k := hK.eigenvalues
  set w : n → ℝ := fun i => Real.exp (k i) with hw
  set c := Uᴴ * C * U with hc
  set a := Uᴴ * A * U with ha
  have tr2 : ∀ X Y : Matrix n n ℂ, trace (exp K * (X * Y)) = ∑ i, ∑ j, (w i : ℂ) * ((Uᴴ * X * U) i j * (Uᴴ * Y * U) j i) := by
    intro X Y
    rw [h.expd.trace_mul]
    refine sum_congr rfl fun i _ => ?_
    have : Uᴴ * (X * Y) * U = (Uᴴ * X * U) * (Uᴴ * Y * U) := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U Uᴴ, h.r, Matrix.one_mul]
    rw [this, Matrix.mul_apply, mul_sum]
  have hd : Uᴴ * (K * C - C * K) * U = of fun i j => ((k i - k j : ℝ) : ℂ) * c i j := by
    have e : Uᴴ * (K * C - C * K) * U = diagonal (fun i => (k i : ℂ)) * c - c * diagonal (fun i => (k i : ℂ)) := by
      conv_lhs => rw [h.eq]
      rw [Matrix.mul_sub, Matrix.sub_mul, hc]
      simp only [Matrix.mul_assoc]
      rw [h.l, Matrix.mul_one, ← Matrix.mul_assoc Uᴴ U, h.l, Matrix.one_mul]
    rw [e]; ext i j
    rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, of_apply]; push_cast; ring
  have hstar : ∀ X : Matrix n n ℂ, ∀ i j, (Uᴴ * Xᴴ * U) i j = conj ((Uᴴ * X * U) j i) := by
    intro X i j
    have : Uᴴ * Xᴴ * U = (Uᴴ * X * U)ᴴ := by simp [conjTranspose_mul, Matrix.mul_assoc]
    rw [this, conjTranspose_apply]; rfl
  have L : trace (exp K * (C * A - A * C)) = ∑ i, ∑ j, ((w i - w j : ℝ) : ℂ) * (c i j * a j i) := by
    rw [Matrix.mul_sub, trace_sub, tr2, tr2, sum_comm (f := fun i j => (w i : ℂ) * ((Uᴴ * A * U) i j * (Uᴴ * C * U) j i)),
      ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by push_cast; ring
  have R1 : (trace (exp K * ((K * C - C * K) * Cᴴ - Cᴴ * (K * C - C * K)))).re
      = ∑ i, ∑ j, ((w i - w j) * (k i - k j)) * ‖c i j‖ ^ 2 := by
    rw [Matrix.mul_sub, trace_sub, tr2, tr2, sum_comm (f := fun i j => (w i : ℂ) * ((Uᴴ * Cᴴ * U) i j * (Uᴴ * (K * C - C * K) * U) j i)),
      ← sum_sub_distrib, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib, Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [hd]; simp only [hstar, of_apply, ← hc]
    have : c i j * conj (c i j) = ((‖c i j‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [show (w i : ℂ) * (((k i - k j : ℝ) : ℂ) * c i j * conj (c i j)) - (w j : ℂ) * (conj (c i j) * (((k i - k j : ℝ) : ℂ) * c i j))
      = (((w i - w j) * (k i - k j) : ℝ) : ℂ) * (c i j * conj (c i j)) by push_cast; ring, this, ← Complex.ofReal_mul, Complex.ofReal_re]
  have R2 : (trace (exp K * ((1 / 2 : ℂ) • (A * Aᴴ + Aᴴ * A)))).re = ∑ i, ∑ j, ((w i + w j) / 2) * ‖a j i‖ ^ 2 := by
    rw [Matrix.mul_smul, Matrix.mul_add, trace_smul, trace_add, tr2, tr2,
      sum_comm (f := fun i j => (w i : ℂ) * ((Uᴴ * A * U) i j * (Uᴴ * Aᴴ * U) j i)), ← sum_add_distrib, smul_sum, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, smul_sum, Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [hstar, ← ha]
    have : a j i * conj (a j i) = ((‖a j i‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [show (1 / 2 : ℂ) • ((w j : ℂ) * (a j i * conj (a j i)) + (w i : ℂ) * (conj (a j i) * a j i))
      = (((w i + w j) / 2 : ℝ) : ℂ) * (a j i * conj (a j i)) by rw [smul_eq_mul]; push_cast; ring, this, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  rw [L, R1, R2, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  have hD : ∀ i j, 0 ≤ (w i - w j) * (k i - k j) := by
    intro i j
    rcases le_total (k i) (k j) with h1 | h1
    · exact mul_nonneg_of_nonpos_of_nonpos (by simpa [hw] using h1) (by linarith)
    · exact mul_nonneg (by simpa [hw] using h1) (by linarith)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun p _ => mul_nonneg (hD _ _) (sq_nonneg _))
    (fun p _ => mul_nonneg (by positivity) (sq_nonneg _)) fun p _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_real, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
  have := exp_sub_sq (k p.1) (k p.2)
  calc _ ≤ ((w p.1 - w p.2) * (k p.1 - k p.2)) * ((w p.1 + w p.2) / 2) * (‖c p.1 p.2‖ ^ 2 * ‖a p.2 p.1‖ ^ 2) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := by ring

/-! ### Averages of bounded operators -/

section Norm
open scoped Matrix.Norms.L2Operator

theorem entry_le_norm (X : Matrix n n ℂ) (i j : n) : ‖X i j‖ ≤ ‖X‖ := by
  have h := l2_opNorm_mulVec X (EuclideanSpace.single j (1 : ℂ))
  rw [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans (le_of_eq ?_) ((PiLp.norm_apply_le _ i).trans h)
  simp

theorem norm_one_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp

theorem norm_unitary_le {U : Matrix n n ℂ} (l : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self U
  rw [l] at h
  have := norm_one_le (n := n)
  nlinarith [norm_nonneg U]

/-- `|⟨X⟩| ≤ ‖X‖`. -/
theorem norm_trace_exp_mul_le {K : Matrix n n ℂ} (hK : K.IsHermitian) (X : Matrix n n ℂ) :
    ‖trace (exp K * X)‖ ≤ ‖X‖ * Zp K := by
  have h := diag_of_herm hK
  rw [h.expd.trace_mul, h.Zp_eq, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, mul_comm]
  refine mul_le_mul_of_nonneg_right ((entry_le_norm _ i i).trans ?_) (Real.exp_pos _).le
  have h1 := norm_unitary_le h.l
  have h2 : ‖(hK.eigenvectorUnitary : Matrix n n ℂ)ᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact h1
  calc _ ≤ ‖(hK.eigenvectorUnitary : Matrix n n ℂ)ᴴ‖ * ‖X‖ * ‖(hK.eigenvectorUnitary : Matrix n n ℂ)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖X‖ * 1 := by gcongr
    _ = ‖X‖ := by ring

end Norm

end NoHallState
