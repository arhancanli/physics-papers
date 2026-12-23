/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VZero.Final
import Mathlib.Algebra.MvPolynomial.Funext
/-! The theorem once more, in the notions of Mathlib only (`MvPolynomial`), without the definitions `Fock`, `Pr`, `Ham`, `Boson`, `Gap` of this
project, derived from `VZero.gap_third`. -/
namespace Plain
open VZero Finset
open scoped ComplexConjugate InnerProductSpace
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem eval_prH (i j : ι) (f : MvPolynomial ι ℂ) (z : ι → ℂ) :
    MvPolynomial.eval z (prH i j f) = MvPolynomial.eval (fun x => if x = i ∨ x = j then (z i + z j) / 2 else z x) f := by
  have h : ((MvPolynomial.aeval z : MvPolynomial ι ℂ →ₐ[ℂ] ℂ).comp (prH i j))
      = (MvPolynomial.aeval (fun x => if x = i ∨ x = j then (z i + z j) / 2 else z x) : MvPolynomial ι ℂ →ₐ[ℂ] ℂ) := by
    refine MvPolynomial.algHom_ext fun x => ?_
    rw [AlgHom.comp_apply, prH, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    split_ifs with h
    · rw [map_mul, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.algHom_C]
      show (1 / 2 : ℂ) * _ = _
      ring
    · rw [MvPolynomial.aeval_X]
  have := congrArg (fun T : MvPolynomial ι ℂ →ₐ[ℂ] ℂ => T f) h
  simpa [MvPolynomial.aeval_eq_eval] using this
end

/-- `H f` at a point, written out. -/
theorem eval_Ham (N : ℕ) (f : MvPolynomial (Fin N) ℂ) (z : Fin N → ℂ) :
    MvPolynomial.eval z (show MvPolynomial (Fin N) ℂ from Ham N (show Fock (Fin N) from f)) = ∑ i, ∑ j, if i < j then
      MvPolynomial.eval (fun x => if x = i ∨ x = j then (z i + z j) / 2 else z x) f else 0 := by
  have h : (show MvPolynomial (Fin N) ℂ from Ham N (show Fock (Fin N) from f))
      = ∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2), prH p.1 p.2 f := Ham_apply (show Fock (Fin N) from f)
  rw [h, map_sum, sum_filter, ← univ_product_univ, sum_product]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs <;> simp [eval_prH]

/-- **The theorem in the notions of Mathlib.**  `f` symmetric in `N` variables; `Hf` the polynomial whose value at `z` is the sum over
`i < j` of `f` at the point where `z_i, z_j` are both replaced by `(z_i+z_j)/2`; weights `∏ m_i!`. -/
theorem bare (N : ℕ) (f Hf : MvPolynomial (Fin N) ℂ) (hs : ∀ σ : Equiv.Perm (Fin N), MvPolynomial.rename σ f = f)
    (hH : ∀ z : Fin N → ℂ, MvPolynomial.eval z Hf = ∑ i, ∑ j, if i < j then
      MvPolynomial.eval (fun x => if x = i ∨ x = j then (z i + z j) / 2 else z x) f else 0) :
    (1 / 3 : ℝ) * ∑ m ∈ f.support, (conj (f.coeff m) * Hf.coeff m).re * ∏ i, ((m i).factorial : ℝ)
      ≤ ∑ m ∈ Hf.support, ‖Hf.coeff m‖ ^ 2 * ∏ i, ((m i).factorial : ℝ) := by
  have e : Hf = (show MvPolynomial (Fin N) ℂ from Ham N (show Fock (Fin N) from f)) :=
    MvPolynomial.funext fun z => by rw [hH, eval_Ham]
  have g := gap_third N (show Fock (Fin N) from f) hs
  rw [show Ham N (show Fock (Fin N) from f) = (show Fock (Fin N) from Hf) from e.symm] at g
  rw [inner_eq (show Fock (Fin N) from f) (show Fock (Fin N) from Hf) (s := f.support) (fun m hm => MvPolynomial.notMem_support_iff.1 hm),
    normsq_eq (show Fock (Fin N) from Hf) (s := Hf.support) (fun m hm => MvPolynomial.notMem_support_iff.1 hm), Complex.re_sum] at g
  refine le_of_eq_of_le ?_ g
  congr 1
  refine sum_congr rfl fun m _ => ?_
  rw [Complex.re_mul_ofReal]; rfl

/-- The eigenvalue statement in the notions of Mathlib, with a complex eigenvalue `E`. -/
theorem bare_eigenvalue (N : ℕ) (f : MvPolynomial (Fin N) ℂ) (hs : ∀ σ : Equiv.Perm (Fin N), MvPolynomial.rename σ f = f) (h0 : f ≠ 0) (E : ℂ)
    (hE : ∀ z : Fin N → ℂ, (∑ i, ∑ j, if i < j then
      MvPolynomial.eval (fun x => if x = i ∨ x = j then (z i + z j) / 2 else z x) f else 0) = E * MvPolynomial.eval z f) :
    E = 0 ∨ (E.im = 0 ∧ 1 / 3 ≤ E.re) := by
  set ψ : Fock (Fin N) := f with hψ
  have h1 : Ham N ψ = E • ψ := by
    have : (show MvPolynomial (Fin N) ℂ from Ham N ψ) = E • f := MvPolynomial.funext fun z => by
      rw [eval_Ham, hE, MvPolynomial.smul_eval]
    exact this
  have h2 : ψ ≠ 0 := h0
  have h3 : (⟪ψ, Ham N ψ⟫_ℂ).im = 0 := by
    rw [Ham_apply, inner_sum, Complex.im_sum]
    exact sum_eq_zero fun p hp => by rw [Pr_proj (ne_of_lt (mem_filter.1 hp).2), Complex.ofReal_im]
  have h4 : E.im = 0 := by
    rw [h1, inner_smul_right, inner_self_eq_norm_sq_to_K] at h3
    have h5 : (0 : ℝ) < ‖ψ‖ ^ 2 := by have := norm_pos_iff.2 h2; positivity
    have h6 : (E * ((‖ψ‖ : ℂ)) ^ 2).im = E.im * ‖ψ‖ ^ 2 := by rw [← Complex.ofReal_pow, Complex.im_mul_ofReal]
    exact (mul_eq_zero.1 (h6.symm.trans h3)).resolve_right h5.ne'
  have h7 : E = ((E.re : ℝ) : ℂ) := Complex.ext rfl (by simp [h4])
  rw [h7] at h1
  rcases no_eigenvalue (show Boson ψ from hs) h2 h1 with h | h
  · left; rw [h7, h]; simp
  · exact Or.inr ⟨h4, h⟩
end Plain
