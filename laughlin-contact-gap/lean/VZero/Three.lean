/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VZero.Mode

/-! One common particle.  For `Φ = P_ij ψ`, `ψ` symmetric, and a third particle `k`, with `R = e_i + e_j - 2 e_k` (`|R|² = 6`):
`<Φ, P_ik ψ> = <Φ, Sc_R(-1/2) Φ>`, that is, `∑_D (-1/2)^D` times the weight of relative degree `D`; and relative degree 1 is absent. -/

namespace VZero
open Finset Matrix
open scoped ComplexConjugate InnerProductSpace
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem lf_add (v w : ι → ℝ) : lf (v + w) = lf v + lf w := by
  simp only [lf, Pi.add_apply]; push_cast; simp only [add_smul, sum_add_distrib]
omit [DecidableEq ι] in
theorem lf_smul (r : ℝ) (v : ι → ℝ) : lf (r • v) = MvPolynomial.C (r : ℂ) * lf v := by
  simp only [lf, Pi.smul_apply, smul_eq_mul, mul_sum, MvPolynomial.smul_eq_C_mul]; push_cast
  simp only [MvPolynomial.C_mul, mul_assoc]
theorem lf_single (x : ι) : lf (Pi.single x 1 : ι → ℝ) = MvPolynomial.X x := by
  rw [lf, sum_eq_single x (fun y _ h => by rw [Pi.single_eq_of_ne h, Complex.ofReal_zero, zero_smul])
    (fun h => absurd (mem_univ x) h), Pi.single_eq_same, Complex.ofReal_one, one_smul]

/-- A row of the scaling matrix as a linear form. -/
theorem lf_scM (v : ι → ℝ) (q : ℝ) (x : ι) :
    lf (scM v q x) = MvPolynomial.X x - MvPolynomial.C ((((1 - q) / (v ⬝ᵥ v)) * v x : ℝ) : ℂ) * lf v := by
  have e : scM v q x = Pi.single x 1 + (-(((1 - q) / (v ⬝ᵥ v)) * v x)) • v := by
    ext y
    simp only [scM, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Matrix.one_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, @eq_comm _ y x]
    ring
  rw [e, lf_add, lf_smul, lf_single]; push_cast; rw [map_neg]; ring

theorem sbH_X (A : Matrix ι ι ℝ) (x : ι) : sbH A 0 (MvPolynomial.X x) = lf (A x) := by
  rw [sbH, MvPolynomial.aeval_X, Pi.zero_apply, MvPolynomial.C_0, add_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem C_neg2 : (MvPolynomial.C ((-2 : ℝ) : ℂ) : MvPolynomial ι ℂ) = -2 := by push_cast; rw [map_neg]; rfl

/-- The relative direction of the pair `i, j` and the particle `k`. -/
def Rv (i j k : ι) : ι → ℝ := Pi.single i 1 + Pi.single j 1 + (-2 : ℝ) • Pi.single k 1

omit [Fintype ι] in
theorem Rv_comm (i j k : ι) : Rv i j k = Rv j i k := by rw [Rv, Rv, add_comm (Pi.single i 1)]
theorem lf_Rv (i j k : ι) : lf (Rv i j k) = MvPolynomial.X i + MvPolynomial.X j - 2 * MvPolynomial.X k := by
  rw [Rv, lf_add, lf_add, lf_smul, lf_single, lf_single, lf_single]
  rw [C_neg2]; ring

variable {i j k : ι} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
include hij hki hkj

omit [Fintype ι] in
theorem Rv_vals : Rv i j k i = 1 ∧ Rv i j k j = 1 ∧ Rv i j k k = -2 ∧ ∀ x, x ≠ i → x ≠ j → x ≠ k → Rv i j k x = 0 := by
  refine ⟨?_, ?_, ?_, fun x h1 h2 h3 => ?_⟩ <;> simp [Rv, Pi.single_apply, *, hij.symm, hki.symm, hkj.symm]

theorem Rv_sq : Rv i j k ⬝ᵥ Rv i j k = 6 := by
  obtain ⟨h1, h2, h3, -⟩ := Rv_vals hij hki hkj
  conv_lhs => arg 1; rw [Rv]
  rw [add_dotProduct, add_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct, single_dotProduct, h1, h2, h3]
  norm_num

/-- `P_ij σ_jk P_ij = Sc_R(-1/2) P_ij`. -/
theorem three_hom (f : MvPolynomial ι ℂ) : prH i j (MvPolynomial.rename (Equiv.swap j k) (prH i j f))
    = sbH (scM (Rv i j k) (-1/2)) 0 (prH i j f) := by
  obtain ⟨h1, h2, h3, h4⟩ := Rv_vals hij hki hkj
  have c4 : (MvPolynomial.C (1/4 : ℂ) : MvPolynomial ι ℂ) * 4 = 1 := by
    rw [show (4 : MvPolynomial ι ℂ) = MvPolynomial.C 4 from rfl, ← MvPolynomial.C_mul, ← MvPolynomial.C_1]; norm_num
  have c2 : (MvPolynomial.C (1/2 : ℂ) : MvPolynomial ι ℂ) = 2 * MvPolynomial.C (1/4 : ℂ) := by
    rw [show (2 : MvPolynomial ι ℂ) = MvPolynomial.C 2 from rfl, ← MvPolynomial.C_mul]; norm_num
  have X' : ∀ x, sbH (scM (Rv i j k) (-1/2)) 0 (MvPolynomial.X x)
      = MvPolynomial.X x - MvPolynomial.C (1/4 : ℂ) * MvPolynomial.C ((Rv i j k x : ℝ) : ℂ) * lf (Rv i j k) := fun x => by
    rw [sbH_X, lf_scM, Rv_sq hij hki hkj, ← MvPolynomial.C_mul]; congr 3; push_cast; norm_num
  have P : ∀ x, prH i j (MvPolynomial.X x : MvPolynomial ι ℂ)
      = if x = i ∨ x = j then MvPolynomial.C (1/2 : ℂ) * (MvPolynomial.X i + MvPolynomial.X j) else MvPolynomial.X x := fun x => by
    rw [prH, MvPolynomial.aeval_X]
  have : ((prH i j).comp (MvPolynomial.rename (Equiv.swap j k))).comp (prH i j)
      = (sbH (scM (Rv i j k) (-1/2)) 0).comp (prH i j) := by
    refine MvPolynomial.algHom_ext fun x => ?_
    simp only [AlgHom.comp_apply]
    rw [P]
    by_cases a : x = i ∨ x = j
    · rw [if_pos a]
      simp only [map_mul, map_add, MvPolynomial.algHom_C, MvPolynomial.rename_X, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hij hki.symm, P, X', h1, h2, lf_Rv, MvPolynomial.algebraMap_eq]
      rw [if_pos (Or.inl trivial), if_neg (by simp [hki, hkj]), Complex.ofReal_one, MvPolynomial.C_1, c2]
      linear_combination (2 * MvPolynomial.C (1/4 : ℂ) * (MvPolynomial.X i + MvPolynomial.X j - MvPolynomial.X k) : MvPolynomial ι ℂ) * c4
    · rw [if_neg a]
      by_cases b : x = k
      · subst b
        simp only [MvPolynomial.rename_X, Equiv.swap_apply_right, P, X', h3, lf_Rv]
        rw [if_pos (Or.inr trivial), c2, C_neg2]
        linear_combination (MvPolynomial.X x : MvPolynomial ι ℂ) * c4
      · obtain ⟨a1, a2⟩ := not_or.1 a
        rw [MvPolynomial.rename_X, Equiv.swap_apply_of_ne_of_ne a2 b, P, if_neg a, X', h4 x a1 a2 b]
        simp
  exact congrArg (fun T : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ => T f) this

/-- Setting the three coordinates `i, j, k` to their mean forgets a permutation of them. -/
theorem mean_hom {a : ι} (ha : a = i ∨ a = j) (f : MvPolynomial ι ℂ) :
    sbH (scM (Rv i j k) 0) 0 (prH i j (MvPolynomial.rename (Equiv.swap a k) f)) = sbH (scM (Rv i j k) 0) 0 (prH i j f) := by
  obtain ⟨h1, h2, h3, h4⟩ := Rv_vals hij hki hkj
  have c6 : (MvPolynomial.C (1/6 : ℂ) : MvPolynomial ι ℂ) * 6 = 1 := by
    rw [show (6 : MvPolynomial ι ℂ) = MvPolynomial.C 6 from rfl, ← MvPolynomial.C_mul, ← MvPolynomial.C_1]; norm_num
  have c2 : (MvPolynomial.C (1/2 : ℂ) : MvPolynomial ι ℂ) = 3 * MvPolynomial.C (1/6 : ℂ) := by
    rw [show (3 : MvPolynomial ι ℂ) = MvPolynomial.C 3 from rfl, ← MvPolynomial.C_mul]; norm_num
  have X' : ∀ x, sbH (scM (Rv i j k) 0) 0 (MvPolynomial.X x)
      = MvPolynomial.X x - MvPolynomial.C (1/6 : ℂ) * MvPolynomial.C ((Rv i j k x : ℝ) : ℂ) * lf (Rv i j k) := fun x => by
    rw [sbH_X, lf_scM, Rv_sq hij hki hkj, ← MvPolynomial.C_mul]; congr 3; push_cast; norm_num
  set T := (sbH (scM (Rv i j k) 0) 0).comp (prH i j) with hT
  have Ti : ∀ x, x = i ∨ x = j → T (MvPolynomial.X x)
      = MvPolynomial.C (1/6 : ℂ) * 2 * (MvPolynomial.X i + MvPolynomial.X j + MvPolynomial.X k) := fun x hx => by
    rw [hT, AlgHom.comp_apply, prH, MvPolynomial.aeval_X, if_pos hx, map_mul, map_add, MvPolynomial.algHom_C, X', X', h1, h2, lf_Rv,
      Complex.ofReal_one, MvPolynomial.C_1]
    show MvPolynomial.C (1/2 : ℂ) * _ = _
    rw [c2]
    linear_combination (-(MvPolynomial.C (1/6 : ℂ) * (MvPolynomial.X i + MvPolynomial.X j - 2 * MvPolynomial.X k)) : MvPolynomial ι ℂ) * c6
  have Tk : T (MvPolynomial.X k) = MvPolynomial.C (1/6 : ℂ) * 2 * (MvPolynomial.X i + MvPolynomial.X j + MvPolynomial.X k) := by
    rw [hT, AlgHom.comp_apply, prH, MvPolynomial.aeval_X, if_neg (by simp [hki, hkj]), X', h3, lf_Rv,
      C_neg2]
    linear_combination (-(MvPolynomial.X k) : MvPolynomial ι ℂ) * c6
  have : T.comp (MvPolynomial.rename (Equiv.swap a k)) = T := by
    refine MvPolynomial.algHom_ext fun x => ?_
    rw [AlgHom.comp_apply, MvPolynomial.rename_X]
    by_cases b1 : x = a
    · rw [b1, Equiv.swap_apply_left, Tk, Ti a ha]
    · by_cases b2 : x = k
      · rw [b2, Equiv.swap_apply_right, Tk, Ti a ha]
      · rw [Equiv.swap_apply_of_ne_of_ne b1 b2]
  exact congrArg (fun S : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ => S f) this

theorem prM_Rv : prM i j *ᵥ Rv i j k = Rv i j k := by
  obtain ⟨h1, h2, h3, h4⟩ := Rv_vals hij hki hkj
  ext x
  by_cases a : x = i ∨ x = j
  · have : ∀ y, prM i j x y * Rv i j k y = (if i = y then 1/2 * Rv i j k y else 0) + (if j = y then 1/2 * Rv i j k y else 0) := fun y => by
      rw [prM, if_pos a, add_mul, ite_mul, ite_mul, zero_mul]
    simp only [mulVec, dotProduct, this, sum_add_distrib, sum_ite_eq, mem_univ, if_true, h1, h2]
    rcases a with rfl | rfl
    · rw [h1]; norm_num
    · rw [h2]; norm_num
  · have : ∀ y, prM i j x y * Rv i j k y = if x = y then Rv i j k y else 0 := fun y => by
      rw [prM, if_neg a, ite_mul, one_mul, zero_mul]
    simp only [mulVec, dotProduct, this, sum_ite_eq, mem_univ, if_true]
end

variable {N : ℕ} {i j k : Fin N} {ψ : Fock (Fin N)}

/-- Permuting the particles in a pair term. -/
theorem Boson.pair (hψ : Boson ψ) (hij : i ≠ j) (hki : k ≠ i) :
    Pr i k ψ = MvPolynomial.rename (Equiv.swap j k) (show MvPolynomial (Fin N) ℂ from Pr i j ψ) := by
  have h := rename_prH (Equiv.swap j k) i j (show MvPolynomial (Fin N) ℂ from ψ)
  rw [Equiv.swap_apply_of_ne_of_ne hij hki.symm, Equiv.swap_apply_left, hψ (Equiv.swap j k)] at h
  exact h.symm

/-- **One common particle:** `<P_ij ψ, P_ik ψ> = <Φ, Sc_R(-1/2) Φ>`. -/
theorem Boson.three (hψ : Boson ψ) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    ⟪Pr i j ψ, Pr i k ψ⟫_ℂ = ⟪Pr i j ψ, Sc (Rv i j k) (-1/2) (Pr i j ψ)⟫_ℂ := by
  have h : Pr i j (Pr i k ψ) = Sc (Rv i j k) (-1/2) (Pr i j ψ) := by
    rw [hψ.pair hij hki]; exact three_hom hij hki hkj _
  rw [← h, ← Pr_sym hij, Pr_idem]

/-- `<Φ, H ψ>` for `Φ = P_ij ψ`, in terms of `Φ` alone. -/
theorem Boson.form (hψ : Boson ψ) (hij : i ≠ j) :
    (⟪Pr i j ψ, Ham N ψ⟫_ℂ).re = ‖Pr i j ψ‖ ^ 2 + 2 * ∑ k ∈ rest i j, (⟪Pr i j ψ, Sc (Rv i j k) (-1/2) (Pr i j ψ)⟫_ℂ).re
      + (1/2) * ∑ k ∈ rest i j, ∑ l ∈ (rest i j).erase k, ‖Pr k l (Pr i j ψ)‖ ^ 2 := by
  have key : ∑ k ∈ rest i j, ((⟪Pr i j ψ, Pr i k ψ⟫_ℂ).re + (⟪Pr i j ψ, Pr j k ψ⟫_ℂ).re)
      = 2 * ∑ k ∈ rest i j, (⟪Pr i j ψ, Sc (Rv i j k) (-1/2) (Pr i j ψ)⟫_ℂ).re := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨h1, h2⟩ := mem_rest.1 hk
    have a := hψ.three hij.symm h1 h2
    rw [Pr_swap j i, Rv_comm j i] at a
    rw [hψ.three hij h2 h1, a]; ring
  rw [pair_form hij, key]

/-- **Relative degree 1 is absent.** -/
theorem Boson.one (hψ : Boson ψ) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    P0 (Rv i j k) (cV (Rv i j k) (Pr i j ψ)) = 0 := by
  have h1 : ∀ a, a = i ∨ a = j → P0 (Rv i j k) (Pr i j (cF a ψ)) = P0 (Rv i j k) (Pr i j (cF k ψ)) := fun a ha => by
    have e : cF a ψ = MvPolynomial.rename (Equiv.swap a k) (show MvPolynomial (Fin N) ℂ from cF k ψ) := by
      have := MvPolynomial.pderiv_rename (Equiv.swap a k).injective k (show MvPolynomial (Fin N) ℂ from ψ)
      rw [Equiv.swap_apply_right, hψ (Equiv.swap a k)] at this
      exact this
    rw [e]; exact mean_hom hij hki hkj ha _
  have h2 : cV (Rv i j k) ψ = cF i ψ + cF j ψ + (-2 : ℂ) • cF k ψ := by
    rw [← cV_single i, ← cV_single j, ← cV_single k]
    simp only [Rv, cV_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_sum, smul_smul]
    push_cast
    simp only [add_smul, sum_add_distrib]
  rw [Pr_eq, cV_Sb, prM_Rv hij hki hkj, ← Pr_eq, h2, map_add, map_add, map_add, map_add, map_smul, map_smul, h1 i (Or.inl rfl),
    h1 j (Or.inr rfl)]
  module
end VZero
