/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VZero.Sub
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-! The Hamiltonian: `P_ij` replaces `z_i` and `z_j` by `(z_i+z_j)/2`; this is the projector on relative angular momentum 0 of the pair.
Statement `Gap Δ` of the uniform gap in the plane, the consequence for eigenvalues, the reduction to one pair, and the
expansion of `<P_ij ψ, H ψ>` into terms with two, one and no common particles. -/

namespace VZero
open Finset Matrix
open scoped ComplexConjugate InnerProductSpace
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `z_i, z_j ↦ (z_i + z_j)/2`, the other variables are fixed. -/
noncomputable def prH (i j : ι) : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ := MvPolynomial.aeval fun x =>
  if x = i ∨ x = j then MvPolynomial.C (1/2 : ℂ) * (MvPolynomial.X i + MvPolynomial.X j) else MvPolynomial.X x
/-- The projector of the pair `i, j` on relative angular momentum 0. -/
noncomputable def Pr (i j : ι) : Module.End ℂ (Fock ι) := (prH i j).toLinearMap

/-- The matrix of `P_ij`. -/
noncomputable def prM (i j : ι) : Matrix ι ι ℝ := fun x y =>
  if x = i ∨ x = j then (if i = y then 1/2 else 0) + (if j = y then 1/2 else 0) else if x = y then 1 else 0

theorem Pr_eq (i j : ι) : Pr i j = Sb (prM i j) 0 := by
  have : prH i j = sbH (prM i j) 0 := by
    refine MvPolynomial.algHom_ext fun x => ?_
    rw [prH, sbH, MvPolynomial.aeval_X, MvPolynomial.aeval_X, lf]
    by_cases h : x = i ∨ x = j
    · have e : ∀ y, ((prM i j x y : ℝ) : ℂ) • (MvPolynomial.X y : MvPolynomial ι ℂ)
          = (if i = y then MvPolynomial.C (1/2 : ℂ) * MvPolynomial.X y else 0)
            + (if j = y then MvPolynomial.C (1/2 : ℂ) * MvPolynomial.X y else 0) := fun y => by
        rw [prM, if_pos h, Complex.ofReal_add, add_smul]
        congr 1 <;> split_ifs <;> simp [MvPolynomial.smul_eq_C_mul]
      rw [if_pos h, sum_congr rfl fun y _ => e y, sum_add_distrib, sum_ite_eq, sum_ite_eq, if_pos (mem_univ i), if_pos (mem_univ j),
        Pi.zero_apply, MvPolynomial.C_0, add_zero, mul_add]
    · simp [prM, h, ite_smul]
  rw [Pr, this, Sb]

theorem prM_symm {i j : ι} (h : i ≠ j) : (prM i j)ᵀ = prM i j := by
  ext x y
  simp only [transpose_apply, prM]
  by_cases h1 : x = i <;> by_cases h2 : x = j <;> by_cases h3 : y = i <;> by_cases h4 : y = j <;> by_cases h5 : x = y <;>
    subst_vars <;> simp_all [eq_comm]

omit [Fintype ι] in
theorem prH_idem (i j : ι) (f : MvPolynomial ι ℂ) : prH i j (prH i j f) = prH i j f := by
  have h2 : (MvPolynomial.C (1/2 : ℂ) + MvPolynomial.C (1/2 : ℂ) : MvPolynomial ι ℂ) = 1 := by
    rw [← MvPolynomial.C_add, ← MvPolynomial.C_1]; norm_num
  have : (prH i j).comp (prH i j) = prH i j := by
    refine MvPolynomial.algHom_ext fun x => ?_
    rw [AlgHom.comp_apply, prH, MvPolynomial.aeval_X]
    by_cases h : x = i ∨ x = j
    · rw [if_pos h, map_mul, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.algHom_C, if_pos (Or.inl rfl),
        if_pos (Or.inr rfl)]
      show MvPolynomial.C (1/2 : ℂ) * _ = _
      linear_combination (MvPolynomial.C (1/2 : ℂ) * (MvPolynomial.X i + MvPolynomial.X j)) * h2
    · rw [if_neg h, MvPolynomial.aeval_X, if_neg h]
  exact congrArg (fun T : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ => T f) this

theorem Pr_sym {i j : ι} (h : i ≠ j) (f g : Fock ι) : ⟪Pr i j f, g⟫_ℂ = ⟪f, Pr i j g⟫_ℂ := by
  rw [Pr_eq, Sb_adj, prM_symm h]
theorem Pr_idem (i j : ι) (f : Fock ι) : Pr i j (Pr i j f) = Pr i j f := prH_idem i j f
theorem Pr_proj {i j : ι} (h : i ≠ j) (f : Fock ι) : ⟪f, Pr i j f⟫_ℂ = ((‖Pr i j f‖ ^ 2 : ℝ) : ℂ) := by
  have e : ⟪f, Pr i j f⟫_ℂ = ⟪Pr i j f, Pr i j f⟫_ℂ := by rw [Pr_sym h, Pr_idem]
  rw [e, inner_self_eq_norm_sq_to_K]; norm_cast

omit [Fintype ι] in
theorem Pr_swap (i j : ι) : (Pr i j : Module.End ℂ (Fock ι)) = Pr j i := by
  have : (prH i j : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ) = prH j i := by
    refine MvPolynomial.algHom_ext fun x => ?_
    rw [prH, prH, MvPolynomial.aeval_X, MvPolynomial.aeval_X, add_comm (MvPolynomial.X i)]
    simp only [or_comm]
  rw [Pr, this, Pr]

omit [Fintype ι] in
/-- Disjoint pairs commute. -/
theorem Pr_comm {i j k l : ι} (h1 : i ≠ k) (h2 : i ≠ l) (h3 : j ≠ k) (h4 : j ≠ l) (f : Fock ι) :
    Pr i j (Pr k l f) = Pr k l (Pr i j f) := by
  have : (prH i j).comp (prH k l) = (prH k l).comp (prH i j) := by
    refine MvPolynomial.algHom_ext fun x => ?_
    simp only [AlgHom.comp_apply, prH, MvPolynomial.aeval_X]
    by_cases a : x = i ∨ x = j
    · have b : ¬(x = k ∨ x = l) := by rcases a with rfl | rfl <;> simp [*]
      rw [if_neg b, if_pos a, MvPolynomial.aeval_X, if_pos a, map_mul, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
        MvPolynomial.algHom_C, if_neg (by simp [h1, h2]), if_neg (by simp [h3, h4])]; rfl
    · by_cases b : x = k ∨ x = l
      · rw [if_neg a, if_pos b, MvPolynomial.aeval_X, if_pos b, map_mul, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
          MvPolynomial.algHom_C, if_neg (by simp [h1.symm, h3.symm]), if_neg (by simp [h2.symm, h4.symm])]; rfl
      · rw [if_neg a, if_neg b, MvPolynomial.aeval_X, MvPolynomial.aeval_X, if_neg a, if_neg b]
  exact congrArg (fun T : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ => T f) this

omit [Fintype ι] in
/-- Permuting the particles: `σ P_ij = P_(σi)(σj) σ`. -/
theorem rename_prH (σ : Equiv.Perm ι) (i j : ι) (f : MvPolynomial ι ℂ) :
    MvPolynomial.rename σ (prH i j f) = prH (σ i) (σ j) (MvPolynomial.rename σ f) := by
  have : (MvPolynomial.rename σ).comp (prH i j) = (prH (σ i) (σ j)).comp (MvPolynomial.rename (R := ℂ) σ) := by
    refine MvPolynomial.algHom_ext fun x => ?_
    simp only [AlgHom.comp_apply, prH, MvPolynomial.aeval_X, MvPolynomial.rename_X, EmbeddingLike.apply_eq_iff_eq]
    split_ifs
    · simp [MvPolynomial.rename_X]
    · rw [MvPolynomial.rename_X]
  exact congrArg (fun T : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ => T f) this

/-- The particles outside the pair `i, j`. -/
def rest (i j : ι) : Finset ι := (univ.erase i).erase j
theorem mem_rest {i j k : ι} : k ∈ rest i j ↔ k ≠ j ∧ k ≠ i := by simp [rest]

theorem sum_rest {i j : ι} (h : i ≠ j) (f : ι → ℝ) : ∑ a, f a = f i + f j + ∑ a ∈ rest i j, f a := by
  rw [← add_sum_erase univ f (mem_univ i), ← add_sum_erase (univ.erase i) f (mem_erase.2 ⟨h.symm, mem_univ j⟩), add_assoc]; rfl

/-- A symmetric function of pairs, summed over ordered pairs: two, one or no common elements with `{i, j}`. -/
theorem sum_split {i j : ι} (h : i ≠ j) (T : ι → ι → ℝ) (hT : ∀ a b, T a b = T b a) :
    ∑ a, ∑ b, (if a = b then 0 else T a b) = 2 * T i j + 2 * ∑ k ∈ rest i j, (T i k + T j k)
      + ∑ k ∈ rest i j, ∑ l ∈ (rest i j).erase k, T k l := by
  have e1 : ∀ k ∈ rest i j, ∑ b, (if k = b then 0 else T k b) = T i k + T j k + ∑ l ∈ (rest i j).erase k, T k l := fun k hk => by
    obtain ⟨h1, h2⟩ := mem_rest.1 hk
    rw [sum_rest h, if_neg h2, if_neg h1, hT k i, hT k j, ← add_sum_erase (rest i j) _ hk, if_pos rfl, zero_add]
    congr 1
    exact sum_congr rfl fun l hl => if_neg (mem_erase.1 hl).1.symm
  have e2 : ∀ a ∈ ({i, j} : Finset ι), ∑ k ∈ rest i j, (if a = k then 0 else T a k) = ∑ k ∈ rest i j, T a k := fun a ha =>
    sum_congr rfl fun k hk => if_neg (by
      obtain ⟨h1, h2⟩ := mem_rest.1 hk
      rcases mem_insert.1 ha with rfl | h3
      · exact h2.symm
      · rw [mem_singleton.1 h3]; exact h1.symm)
  rw [sum_rest h, sum_rest h, sum_rest h (fun b => if j = b then 0 else T j b), e2 i (by simp), e2 j (by simp),
    sum_congr rfl e1, if_pos rfl, if_neg h, if_neg h.symm, if_pos rfl, hT j i, sum_add_distrib, sum_add_distrib]
  ring
end

/-! ### The Hamiltonian of `N` particles -/
variable {N : ℕ}

/-- `H = ∑_{i<j} P_ij`: one unit of energy for each pair with relative angular momentum 0. -/
noncomputable def Ham (N : ℕ) : Module.End ℂ (Fock (Fin N)) := ∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2), Pr p.1 p.2

/-- A state of `N` bosons: a symmetric polynomial. -/
def Boson (ψ : Fock (Fin N)) : Prop := MvPolynomial.IsSymmetric (show MvPolynomial (Fin N) ℂ from ψ)

/-- **The statement.** `H^2 ≥ Δ H` on `N` bosons in the plane, for every `N`. -/
def Gap (Δ : ℝ) : Prop := ∀ (N : ℕ) (ψ : Fock (Fin N)), Boson ψ → Δ * (⟪ψ, Ham N ψ⟫_ℂ).re ≤ ‖Ham N ψ‖ ^ 2

theorem Ham_apply (ψ : Fock (Fin N)) : Ham N ψ = ∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2), Pr p.1 p.2 ψ := by
  rw [Ham, LinearMap.sum_apply]

theorem re_Ham (φ ψ : Fock (Fin N)) :
    (⟪φ, Ham N ψ⟫_ℂ).re = ∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2), (⟪φ, Pr p.1 p.2 ψ⟫_ℂ).re := by
  rw [Ham_apply, inner_sum, Complex.re_sum]

theorem energy_eq (ψ : Fock (Fin N)) :
    (⟪ψ, Ham N ψ⟫_ℂ).re = ∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2), ‖Pr p.1 p.2 ψ‖ ^ 2 := by
  rw [re_Ham]
  refine sum_congr rfl fun p hp => ?_
  rw [Pr_proj (ne_of_lt (mem_filter.1 hp).2), Complex.ofReal_re]

/-- It is enough to bound `<P_ij ψ, H ψ>` for each pair. -/
theorem gap_of_pair {Δ : ℝ} (h : ∀ (N : ℕ) (ψ : Fock (Fin N)), Boson ψ → ∀ i j, i ≠ j →
    Δ * ‖Pr i j ψ‖ ^ 2 ≤ (⟪Pr i j ψ, Ham N ψ⟫_ℂ).re) : Gap Δ := fun N ψ hψ => by
  have e : ‖Ham N ψ‖ ^ 2 = ∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2), (⟪Pr p.1 p.2 ψ, Ham N ψ⟫_ℂ).re := by
    have := inner_self_eq_norm_sq (𝕜 := ℂ) (Ham N ψ)
    rw [← this]
    conv_lhs => rw [Ham_apply]
    rw [sum_inner, map_sum]
    exact sum_congr rfl fun p _ => by rw [← Ham_apply]; rfl
  rw [e, energy_eq, mul_sum]
  exact sum_le_sum fun p hp => h N ψ hψ _ _ (ne_of_lt (mem_filter.1 hp).2)

/-- No eigenvalue strictly between 0 and `Δ`. -/
theorem Gap.eigenvalue {Δ : ℝ} (h : Gap Δ) {ψ : Fock (Fin N)} (hψ : Boson ψ) (h0 : ψ ≠ 0) {E : ℝ} (hE : Ham N ψ = (E : ℂ) • ψ) :
    E = 0 ∨ Δ ≤ E := by
  have h1 := h N ψ hψ
  have h2 : 0 ≤ (⟪ψ, Ham N ψ⟫_ℂ).re := by rw [energy_eq]; exact sum_nonneg fun p _ => by positivity
  have h3 : 0 < ‖ψ‖ ^ 2 := by have := norm_pos_iff.2 h0; positivity
  have h4 : (⟪ψ, Ham N ψ⟫_ℂ).re = E * ‖ψ‖ ^ 2 := by
    rw [hE, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]; norm_cast
  have h5 : ‖Ham N ψ‖ ^ 2 = E ^ 2 * ‖ψ‖ ^ 2 := by
    rw [hE, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h4, h5] at h1
  rw [h4] at h2
  have h6 : 0 ≤ E := nonneg_of_mul_nonneg_left h2 h3
  rcases h6.eq_or_lt with h7 | h7
  · exact Or.inl h7.symm
  · right
    have : Δ * E ≤ E * E := by nlinarith [mul_pos h3 h7]
    exact le_of_mul_le_mul_right this h7

/-- **Expansion of `H^2`** seen from one pair (`Φ = P_ij ψ`): the same pair, pairs with one common particle, disjoint pairs. -/
theorem pair_form {i j : Fin N} (h : i ≠ j) (ψ : Fock (Fin N)) :
    (⟪Pr i j ψ, Ham N ψ⟫_ℂ).re = ‖Pr i j ψ‖ ^ 2
      + ∑ k ∈ rest i j, ((⟪Pr i j ψ, Pr i k ψ⟫_ℂ).re + (⟪Pr i j ψ, Pr j k ψ⟫_ℂ).re)
      + (1/2) * ∑ k ∈ rest i j, ∑ l ∈ (rest i j).erase k, ‖Pr k l (Pr i j ψ)‖ ^ 2 := by
  set T : Fin N → Fin N → ℝ := fun a b => (⟪Pr i j ψ, Pr a b ψ⟫_ℂ).re with hTd
  have hT : ∀ a b, T a b = T b a := fun a b => by simp only [hTd, Pr_swap a b]
  have e1 : ∑ a, ∑ b, (if a = b then 0 else T a b) = 2 * (⟪Pr i j ψ, Ham N ψ⟫_ℂ).re := by
    have a1 : (⟪Pr i j ψ, Ham N ψ⟫_ℂ).re = ∑ a, ∑ b, (if a < b then T a b else 0) := by
      rw [re_Ham, sum_filter, ← univ_product_univ, sum_product]
    have a2 : ∑ a, ∑ b, (if a < b then T a b else 0) = ∑ a, ∑ b, (if b < a then T a b else 0) := by
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [hT]
    rw [two_mul]
    nth_rewrite 2 [a1]
    rw [a2, a1, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rcases lt_trichotomy a b with h1 | h1 | h1
    · simp [h1, h1.ne, h1.not_gt]
    · simp [h1]
    · simp [h1, h1.ne', h1.not_gt]
  have e2 : T i j = ‖Pr i j ψ‖ ^ 2 := by
    have := inner_self_eq_norm_sq (𝕜 := ℂ) (Pr i j ψ)
    exact this
  have e3 : ∀ k ∈ rest i j, ∀ l ∈ (rest i j).erase k, T k l = ‖Pr k l (Pr i j ψ)‖ ^ 2 := fun k hk l hl => by
    obtain ⟨h1, h2⟩ := mem_rest.1 hk
    obtain ⟨h3, h4⟩ := mem_erase.1 hl
    obtain ⟨h5, h6⟩ := mem_rest.1 h4
    have a1 : ⟪Pr i j ψ, Pr k l ψ⟫_ℂ = ⟪Pr i j ψ, Pr k l (Pr i j ψ)⟫_ℂ := by
      nth_rewrite 1 [← Pr_idem i j ψ]
      rw [Pr_sym h, Pr_comm h2.symm h6.symm h1.symm h5.symm]
    show (⟪Pr i j ψ, Pr k l ψ⟫_ℂ).re = _
    rw [a1, Pr_proj h3.symm, Complex.ofReal_re]
  have key := sum_split h T hT
  rw [e1, e2, sum_congr rfl fun k hk => sum_congr rfl (e3 k hk)] at key
  linarith
end VZero
