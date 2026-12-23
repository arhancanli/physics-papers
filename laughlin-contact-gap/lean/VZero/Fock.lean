/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-! Polynomials in the variables `ι` with the inner product `<x^m, x^m'> = δ m!` (the lowest Landau level in the plane, one variable per
particle).  The same construction is used in `bose-hubbard-two-phases/lean` of this repository. -/

namespace VZero
open Finset MvPolynomial
open scoped ComplexConjugate InnerProductSpace

/-- Canonical commutation relations for bosonic modes `ι` in an algebra `A`. -/
structure CCR {ι A : Type*} [DecidableEq ι] [Ring A] (c d : ι → A) : Prop where
  cc : ∀ i j, c i * c j = c j * c i
  dd : ∀ i j, d i * d j = d j * d i
  cd : ∀ i j, c i * d j = d j * c i + if i = j then 1 else 0

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `∏ m_i!`, the square norm of the monomial `x^m`. -/
def wt (m : ι →₀ ℕ) : ℝ := ∏ i, ((m i).factorial : ℝ)

omit [DecidableEq ι] in
theorem wt_pos (m : ι →₀ ℕ) : 0 < wt m := prod_pos fun i _ => by positivity

theorem wt_single_add (j : ι) (m : ι →₀ ℕ) : wt (Finsupp.single j 1 + m) = (m j + 1) * wt m := by
  have : ∀ i, ((((Finsupp.single j 1 + m : ι →₀ ℕ)) i).factorial : ℝ)
      = (if j = i then ((m i : ℝ) + 1) else 1) * ((m i).factorial : ℝ) := by
    intro i
    by_cases h : j = i
    · subst h
      simp [Finsupp.single_apply, add_comm 1 (m j), Nat.factorial_succ]
    · simp [Finsupp.single_apply, h]
  simp only [wt, this, prod_mul_distrib, prod_ite_eq, mem_univ, if_true]

/-- Inner product of two polynomials, linear in the second argument. -/
noncomputable def ip (f g : MvPolynomial ι ℂ) : ℂ := ∑ m ∈ f.support, conj (f.coeff m) * g.coeff m * (wt m : ℂ)

omit [DecidableEq ι] in
theorem ip_eq (f g : MvPolynomial ι ℂ) {s : Finset (ι →₀ ℕ)} (hs : f.support ⊆ s) :
    ip f g = ∑ m ∈ s, conj (f.coeff m) * g.coeff m * (wt m : ℂ) := by
  refine sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.mp hm]; simp

theorem ip_X_mul (j : ι) (f g : MvPolynomial ι ℂ) : ip (X j * f) g = ip f (pderiv j g) := by
  rw [ip, support_X_mul, sum_map, ip]
  refine sum_congr rfl fun m _ => ?_
  rw [addLeftEmbedding_apply, coeff_X_mul, coeff_pderiv, wt_single_add, add_comm (Finsupp.single j 1) m]
  push_cast; ring

/-- The bosonic Fock space over the modes `ι`. -/
def Fock (ι : Type*) := MvPolynomial ι ℂ

noncomputable instance : AddCommGroup (Fock ι) := inferInstanceAs (AddCommGroup (MvPolynomial ι ℂ))
noncomputable instance : Module ℂ (Fock ι) := inferInstanceAs (Module ℂ (MvPolynomial ι ℂ))

/-- The inner product axioms. -/
noncomputable def fockCore (ι : Type*) [Fintype ι] : InnerProductSpace.Core ℂ (Fock ι) where
  inner f g := ip (ι := ι) f g
  conj_inner_symm f g := by
    classical
    let f' : MvPolynomial ι ℂ := f
    let g' : MvPolynomial ι ℂ := g
    show conj (ip g' f') = ip f' g'
    rw [ip_eq g' f' (subset_union_right (s₁ := f'.support)), ip_eq f' g' (subset_union_left (s₂ := g'.support)), map_sum]
    refine sum_congr rfl fun m _ => ?_
    simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]; ring
  re_inner_nonneg f := by
    let f' : MvPolynomial ι ℂ := f
    show 0 ≤ (ip f' f').re
    rw [ip, Complex.re_sum]
    refine sum_nonneg fun m _ => ?_
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (Complex.normSq_nonneg _) (wt_pos m).le
  add_left f g h := by
    classical
    let f' : MvPolynomial ι ℂ := f
    let g' : MvPolynomial ι ℂ := g
    let h' : MvPolynomial ι ℂ := h
    show ip (f' + g') h' = ip f' h' + ip g' h'
    rw [ip_eq (f' + g') h' (support_add), ip_eq f' h' (subset_union_left (s₂ := g'.support)),
      ip_eq g' h' (subset_union_right (s₁ := f'.support)), ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]; ring
  smul_left f g r := by
    let f' : MvPolynomial ι ℂ := f
    let g' : MvPolynomial ι ℂ := g
    show ip (r • f') g' = conj r * ip f' g'
    rw [ip_eq (r • f') g' support_smul, ip, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [coeff_smul, smul_eq_mul, map_mul]; ring
  definite f hf := by
    let f' : MvPolynomial ι ℂ := f
    show f' = 0
    have h1 : (ip f' f').re = 0 := by
      have : ip f' f' = 0 := hf
      rw [this]; simp
    rw [ip, Complex.re_sum] at h1
    have h2 : ∀ m ∈ f'.support, 0 ≤ (conj (f'.coeff m) * f'.coeff m * (wt m : ℂ)).re := by
      intro m _
      rw [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_nonneg (Complex.normSq_nonneg _) (wt_pos m).le
    ext m
    by_contra hm
    have hm' : m ∈ f'.support := mem_support_iff.mpr (by simpa using hm)
    have h3 := (sum_eq_zero_iff_of_nonneg h2).mp h1 m hm'
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re] at h3
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact hm (by simpa using Complex.normSq_eq_zero.mp h4)
    · exact (wt_pos m).ne' h4

noncomputable instance : NormedAddCommGroup (Fock ι) := (fockCore ι).toNormedAddCommGroup
noncomputable instance : InnerProductSpace ℂ (Fock ι) := InnerProductSpace.ofCore (fockCore ι).toCore

/-- Annihilation of a boson in mode `i`: `∂/∂x_i`. -/
noncomputable def cF (i : ι) : Module.End ℂ (Fock ι) := (pderiv i : Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ)).toLinearMap
/-- Creation of a boson in mode `i`: multiplication by `x_i`. -/
noncomputable def dF (i : ι) : Module.End ℂ (Fock ι) := LinearMap.mulLeft ℂ (X i : MvPolynomial ι ℂ)

theorem fock_adj (i : ι) (x y : Fock ι) : ⟪dF i x, y⟫_ℂ = ⟪x, cF i y⟫_ℂ := ip_X_mul i x y

omit [Fintype ι] in
theorem pderiv_X_mul (i j : ι) (f : MvPolynomial ι ℂ) :
    pderiv i (X j * f) = X j * pderiv i f + if i = j then f else 0 := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  by_cases h : i = j
  · subst h; rw [pderiv_X_self, if_pos rfl, mul_one]
  · rw [pderiv_X_of_ne (Ne.symm h), if_neg h, mul_zero]

omit [Fintype ι] in
/-- The canonical commutation relations hold in the Fock space of polynomials. -/
theorem fock_ccr : CCR (cF (ι := ι)) dF where
  cc i j := by
    refine LinearMap.ext fun f => ?_
    let f' : MvPolynomial ι ℂ := f
    show pderiv i (pderiv j f') = pderiv j (pderiv i f')
    ext m
    simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply]
    rw [add_right_comm]
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h]; ring
  dd i j := by
    refine LinearMap.ext fun f => ?_
    let f' : MvPolynomial ι ℂ := f
    show X i * (X j * f') = X j * (X i * f')
    ring
  cd i j := by
    refine LinearMap.ext fun f => ?_
    have h1 : ((if i = j then 1 else 0 : Module.End ℂ (Fock ι)) f) = if i = j then f else 0 := by
      split_ifs
      · exact Module.End.one_apply f
      · exact LinearMap.zero_apply f
    rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, h1]
    exact pderiv_X_mul i j f

/-! ### Coefficients -/

/-- The amplitude of the occupation numbers `m` (in the basis of monomials). -/
def co (m : ι →₀ ℕ) : Fock ι →ₗ[ℂ] ℂ where
  toFun f := (show MvPolynomial ι ℂ from f).coeff m
  map_add' f g := by
    show ((show MvPolynomial ι ℂ from f) + (show MvPolynomial ι ℂ from g)).coeff m = _
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  map_smul' r f := MvPolynomial.coeff_smul m r (show MvPolynomial ι ℂ from f)

/-- The finite set of occupation numbers that occur in `f`. -/
def sup (f : Fock ι) : Finset (ι →₀ ℕ) := MvPolynomial.support (f : MvPolynomial ι ℂ)

omit [Fintype ι] [DecidableEq ι] in
theorem ext_co {f g : Fock ι} (h : ∀ m, co m f = co m g) : f = g :=
  MvPolynomial.ext (show MvPolynomial ι ℂ from f) (show MvPolynomial ι ℂ from g) h

omit [Fintype ι] [DecidableEq ι] in
theorem notMem_sup {f : Fock ι} {m} : m ∉ sup f ↔ co m f = 0 :=
  MvPolynomial.notMem_support_iff (p := (show MvPolynomial ι ℂ from f))

theorem co_c (i : ι) (m) (f : Fock ι) : co m (cF i f) = ((m i : ℂ) + 1) * co (m + Finsupp.single i 1) f :=
  (MvPolynomial.coeff_pderiv (i := i) (show MvPolynomial ι ℂ from f) m).trans (mul_comm _ _)

theorem co_d (i : ι) (m) (f : Fock ι) :
    co m (dF i f) = if m i = 0 then 0 else co (m - Finsupp.single i 1) f := by
  refine (MvPolynomial.coeff_X_mul' m i (show MvPolynomial ι ℂ from f)).trans ?_
  by_cases h : m i = 0
  · rw [if_neg (by simpa using h), if_pos h]
  · rw [if_pos (by simpa using h), if_neg h]; rfl

theorem co_d_add (i : ι) (m) (f : Fock ι) : co (m + Finsupp.single i 1) (dF i f) = co m f := by
  rw [co_d]; simp

theorem co_n (i : ι) (m) (f : Fock ι) : co m (dF i (cF i f)) = (m i : ℂ) * co m f := by
  rw [co_d]
  split_ifs with h
  · simp [h]
  · have h1 : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h))
    rw [co_c, h1]
    congr 1
    have : (m - Finsupp.single i 1 : ι →₀ ℕ) i = m i - 1 := by simp
    rw [this, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h)]; simp

omit [DecidableEq ι] in
theorem inner_eq (f g : Fock ι) {s : Finset (ι →₀ ℕ)} (hs : ∀ m ∉ s, co m f = 0) :
    ⟪f, g⟫_ℂ = ∑ m ∈ s, conj (co m f) * co m g * (wt m : ℂ) := by
  refine ip_eq (show MvPolynomial ι ℂ from f) (show MvPolynomial ι ℂ from g) fun m hm => ?_
  by_contra h
  exact (MvPolynomial.mem_support_iff.mp hm) (hs m h)

omit [DecidableEq ι] in
theorem normsq_eq (f : Fock ι) {s : Finset (ι →₀ ℕ)} (hs : ∀ m ∉ s, co m f = 0) :
    ‖f‖ ^ 2 = ∑ m ∈ s, ‖co m f‖ ^ 2 * wt m := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f
  rw [inner_eq f f hs] at h
  have h2 : ((‖f‖ ^ 2 : ℝ) : ℂ) = ((∑ m ∈ s, ‖co m f‖ ^ 2 * wt m : ℝ) : ℂ) := by
    push_cast
    refine h.symm.trans (sum_congr rfl fun m _ => ?_)
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; ring
  exact_mod_cast h2

theorem adj_d (i : ι) (x y : Fock ι) : ⟪dF i x, y⟫_ℂ = ⟪x, cF i y⟫_ℂ := fock_adj i x y
theorem adj_c (i : ι) (x y : Fock ι) : ⟪cF i x, y⟫_ℂ = ⟪x, dF i y⟫_ℂ := by
  rw [← inner_conj_symm, ← fock_adj, inner_conj_symm]

/-! ### Vacuum and induction -/
omit [Fintype ι] [DecidableEq ι] in
theorem fock_eq_mv : Fock ι = MvPolynomial ι ℂ := rfl

/-- The vacuum. -/
noncomputable def vac : Fock ι := (MvPolynomial.C 1 : MvPolynomial ι ℂ)

omit [Fintype ι] in
theorem cF_vac (i : ι) : cF i (vac : Fock ι) = 0 := MvPolynomial.pderiv_C (i := i) (a := (1 : ℂ))

theorem inner_vac : ⟪(vac : Fock ι), vac⟫_ℂ = 1 := by
  have h : ∀ m, co m (vac : Fock ι) = if m = 0 then 1 else 0 := fun m => by
    refine (MvPolynomial.coeff_C m (1 : ℂ)).trans ?_
    simp only [eq_comm]
  rw [inner_eq _ _ (s := {0}) fun m hm => by rw [h, if_neg (by simpa using hm)]]
  simp [h, wt]

omit [Fintype ι] in
/-- Every state is made from the vacuum by creation operators. -/
theorem fock_induction {p : Fock ι → Prop} (h0 : p vac) (hs : ∀ (r : ℂ) f, p f → p (r • f)) (ha : ∀ f g, p f → p g → p (f + g))
    (hd : ∀ i f, p f → p (dF i f)) (f : Fock ι) : p f := by
  refine MvPolynomial.induction_on (motive := fun q => p q) (show MvPolynomial ι ℂ from f) (fun a => ?_) (fun q r hq hr => ha q r hq hr)
    fun q i hq => ?_
  · have : (MvPolynomial.C a : MvPolynomial ι ℂ) = a • (MvPolynomial.C 1 : MvPolynomial ι ℂ) := by
      rw [MvPolynomial.smul_eq_C_mul, ← MvPolynomial.C_mul, mul_one]
    show p (MvPolynomial.C a : MvPolynomial ι ℂ)
    rw [this]; exact hs a vac h0
  · have := hd i q hq
    have e : (q * MvPolynomial.X i : MvPolynomial ι ℂ) = MvPolynomial.X i * q := mul_comm _ _
    show p (q * MvPolynomial.X i : MvPolynomial ι ℂ)
    rw [e]; exact this

end VZero
