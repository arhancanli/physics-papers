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

/-!
# The Fock space of bosons in finitely many modes

A state is a polynomial with complex coefficients in variables `x_i`, one for each mode `i`. The monomial `∏ x_i^(m_i)` is the state with `m_i`
bosons in mode `i`; different monomials are orthogonal, and this one has squared norm `∏ m_i!`. The annihilation operator `a_i` is `∂/∂x_i` (`cF i`),
the creation operator `a_i^*` is multiplication by `x_i` (`dF i`). There is no bound on the occupation numbers.

Proved here: the canonical commutation relations (`fock_ccr`) and that `a_i^*` is the adjoint of `a_i` (`fock_adj`).
Defined here: the amplitude `co m f` of the occupation numbers `m` in the state `f`; the space `sec S` of the states in which only occupation
numbers from the set `S` occur; the space `particles ι N` of the states with exactly `N` bosons; operators that raise a charge `∑ m_i s_i` by a
fixed amount, and the projections onto the states of a given charge.
-/

namespace BoseHubbard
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

/-! ### Sectors -/

/-- States in which only occupation numbers from `S` occur. -/
def sec (S : Set (ι →₀ ℕ)) : Submodule ℂ (Fock ι) where
  carrier := {f | ∀ m, m ∉ S → co m f = 0}
  add_mem' hf hg m hm := by rw [map_add, hf m hm, hg m hm, add_zero]
  zero_mem' m _ := map_zero _
  smul_mem' r f hf m hm := by rw [map_smul, hf m hm, smul_zero]

/-- The space of `N` bosons. -/
def particles (ι : Type*) [Fintype ι] (N : ℕ) : Submodule ℂ (Fock ι) := sec {m | ∑ i, m i = N}

omit [Fintype ι] [DecidableEq ι] in
theorem sec_fin {S : Set (ι →₀ ℕ)} (hS : S.Finite) : FiniteDimensional ℂ (sec S) := by
  haveI := hS.to_subtype
  let L : sec S →ₗ[ℂ] (S → ℂ) := LinearMap.pi fun m => (co (m : ι →₀ ℕ)).comp (sec S).subtype
  refine FiniteDimensional.of_injective L fun f g h => Subtype.ext (ext_co fun m => ?_)
  by_cases hm : m ∈ S
  · exact congrFun h ⟨m, hm⟩
  · rw [f.2 m hm, g.2 m hm]

omit [DecidableEq ι] in
theorem finite_total (N : ℕ) : {m : ι →₀ ℕ | ∑ i, m i = N}.Finite := by
  classical
  refine (Finset.finite_toSet (finsuppAntidiag (univ : Finset ι) N)).subset fun m hm => ?_
  simpa using hm

/-! ### Charges -/

/-- The charge `∑ m_i s_i`. -/
def ch {R : Type*} [CommRing R] (s : ι → R) : (ι →₀ ℕ) →+ R where
  toFun m := ∑ i, (m i : R) * s i
  map_zero' := by simp
  map_add' a b := by simp [add_mul, sum_add_distrib]

theorem ch_single {R : Type*} [CommRing R] (s : ι → R) (i : ι) : ch s (Finsupp.single i 1) = s i := by
  show ∑ j, ((Finsupp.single i 1 : ι →₀ ℕ) j : R) * s j = s i
  rw [sum_eq_single i]
  · simp
  · intro j _ hj; simp [Finsupp.single_apply, Ne.symm hj]
  · simp

/-- `A` raises the charge `h` by `g`. -/
def Sh {G : Type*} [AddCommGroup G] (h : (ι →₀ ℕ) →+ G) (g : G) (A : Module.End ℂ (Fock ι)) : Prop :=
  ∀ f m, (∀ m', h m' + g = h m → co m' f = 0) → co m (A f) = 0

section Sh
variable {G : Type*} [AddCommGroup G] {h : (ι →₀ ℕ) →+ G} {g g' : G} {A B : Module.End ℂ (Fock ι)}

omit [Fintype ι] [DecidableEq ι] in
theorem Sh.mul (hA : Sh h g A) (hB : Sh h g' B) : Sh h (g' + g) (A * B) := fun f m H =>
  hA (B f) m fun m' hm' => hB f m' fun m'' hm'' => H m'' (by rw [← add_assoc, hm'', hm'])
omit [Fintype ι] [DecidableEq ι] in
theorem Sh.add (hA : Sh h g A) (hB : Sh h g B) : Sh h g (A + B) := fun f m H => by
  rw [LinearMap.add_apply, map_add, hA f m H, hB f m H, add_zero]
omit [Fintype ι] [DecidableEq ι] in
theorem Sh.sub (hA : Sh h g A) (hB : Sh h g B) : Sh h g (A - B) := fun f m H => by
  rw [LinearMap.sub_apply, map_sub, hA f m H, hB f m H, sub_zero]
omit [Fintype ι] [DecidableEq ι] in
theorem Sh.neg (hA : Sh h g A) : Sh h g (-A) := fun f m H => by
  rw [LinearMap.neg_apply, map_neg, hA f m H, neg_zero]
omit [Fintype ι] [DecidableEq ι] in
theorem Sh.smul (r : ℂ) (hA : Sh h g A) : Sh h g (r • A) := fun f m H => by
  rw [LinearMap.smul_apply, map_smul, hA f m H, smul_zero]
omit [Fintype ι] [DecidableEq ι] in
theorem Sh.sum {κ : Type*} {s : Finset κ} {A : κ → Module.End ℂ (Fock ι)} (hA : ∀ k ∈ s, Sh h g (A k)) :
    Sh h g (∑ k ∈ s, A k) := fun f m H => by
  rw [LinearMap.sum_apply, map_sum]; exact sum_eq_zero fun k hk => hA k hk f m H
omit [Fintype ι] [DecidableEq ι] in
theorem Sh.congr (hA : Sh h g A) (e : g = g') : Sh h g' A := e ▸ hA

theorem sh_d (i : ι) : Sh h (h (Finsupp.single i 1)) (dF i) := fun f m H => by
  rw [co_d]
  split_ifs with hm
  · rfl
  · refine H _ ?_
    rw [← map_add, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hm))]

theorem sh_c (i : ι) : Sh h (-h (Finsupp.single i 1)) (cF i) := fun f m H => by
  rw [co_c, H, mul_zero]; rw [map_add]; abel

omit [Fintype ι] [DecidableEq ι] in
theorem Sh.mem (hA : Sh h g A) {j : G} {f : Fock ι} (hf : f ∈ sec {m | h m = j}) : A f ∈ sec {m | h m = j + g} :=
  fun m hm => hA f m fun m' hm' => hf m' fun (e : h m' = j) => hm (by rw [Set.mem_setOf_eq, ← hm', e])

omit [Fintype ι] [DecidableEq ι] in
theorem Sh.mem0 (hA : Sh h 0 A) {j : G} {f : Fock ι} (hf : f ∈ sec {m | h m = j}) : A f ∈ sec {m | h m = j} := by
  simpa using hA.mem hf
end Sh

/-- The operator with eigenvalue `∑ m_i s_i` on `x^m`. -/
noncomputable def Num (s : ι → ℤ) : Module.End ℂ (Fock ι) := ∑ i, (s i : ℂ) • (dF i * cF i)

theorem co_Num (s : ι → ℤ) (m) (f : Fock ι) : co m (Num s f) = ((ch s m : ℤ) : ℂ) * co m f := by
  have h : ((ch s m : ℤ) : ℂ) = ∑ i, (m i : ℂ) * (s i : ℂ) := by
    show ((∑ i, (m i : ℤ) * s i : ℤ) : ℂ) = _
    push_cast; rfl
  rw [Num, LinearMap.sum_apply, map_sum, h, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, Module.End.mul_apply, map_smul, co_n, smul_eq_mul]; ring

theorem Num_comm {s : ι → ℤ} {A : Module.End ℂ (Fock ι)} (hA : Sh (ch s) 0 A) (f : Fock ι) :
    A (Num s f) = Num s (A f) := by
  refine ext_co fun m => ?_
  have h := hA (Num s f - ((ch s m : ℤ) : ℂ) • f) m fun m' hm' => by
    rw [map_sub, co_Num, map_smul, smul_eq_mul, ← hm', add_zero, sub_self]
  rw [map_sub, map_sub, map_smul, map_smul, sub_eq_zero] at h
  rw [h, co_Num, smul_eq_mul]

theorem Num_sym (s : ι → ℤ) (f g : Fock ι) : ⟪Num s f, g⟫_ℂ = ⟪f, Num s g⟫_ℂ := by
  simp only [Num, LinearMap.sum_apply, sum_inner, inner_sum, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
    Module.End.mul_apply, adj_d, adj_c]
  simp

/-- The basis state `x^m`. -/
noncomputable def mon (m : ι →₀ ℕ) : Fock ι := (MvPolynomial.monomial m 1 : MvPolynomial ι ℂ)

omit [Fintype ι] in
theorem co_mon (m k : ι →₀ ℕ) : co m (mon k) = if k = m then 1 else 0 := MvPolynomial.coeff_monomial m k 1

/-- The part of `f` with charge `j`. -/
noncomputable def pr {G : Type*} [AddCommGroup G] [DecidableEq G] (h : (ι →₀ ℕ) →+ G) (j : G) (f : Fock ι) : Fock ι :=
  ∑ m ∈ (sup f).filter (fun m => h m = j), co m f • mon m

omit [Fintype ι] in
theorem co_pr {G : Type*} [AddCommGroup G] [DecidableEq G] (h : (ι →₀ ℕ) →+ G) (j : G) (f : Fock ι) (m) :
    co m (pr h j f) = if h m = j then co m f else 0 := by
  have h1 : co m (pr h j f) = ∑ k ∈ (sup f).filter (fun m => h m = j), if k = m then co k f else 0 := by
    rw [pr, map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_smul, co_mon, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [h1, sum_ite_eq']
  by_cases h2 : h m = j <;> by_cases h3 : m ∈ sup f <;> simp [h2, h3]
  exact (notMem_sup.mp h3).symm

omit [Fintype ι] in
theorem pr_comm {G : Type*} [AddCommGroup G] [DecidableEq G] {h : (ι →₀ ℕ) →+ G} {A : Module.End ℂ (Fock ι)}
    (hA : Sh h 0 A) (j : G) (f : Fock ι) : pr h j (A f) = A (pr h j f) := by
  refine ext_co fun m => ?_
  rw [co_pr]
  split_ifs with hm
  · have := hA (f - pr h j f) m fun m' hm' => by
      rw [add_zero] at hm'; rw [map_sub, co_pr, if_pos (hm'.trans hm), sub_self]
    rwa [map_sub, map_sub, sub_eq_zero] at this
  · refine (hA (pr h j f) m fun m' hm' => ?_).symm
    rw [add_zero] at hm'; rw [co_pr, if_neg fun e => hm (hm'.symm.trans e)]

end BoseHubbard
