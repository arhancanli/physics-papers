/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoHallState.Thermal
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Restriction of a Gibbs state to a part of the system

`Zp_split`: if `Y` commutes with the image of a unital homomorphism `ι` of matrix algebras, `Tr e^{ι K + Y} · n = Tr e^K · Tr e^Y`.
`local_ineq`: let `-βH = ι K₀ + Y + I`.  Then the restriction `ρ` of the Gibbs state satisfies, for every Hermitian `K`,
`Tr ρK - log Tr e^K ≤ Tr ρK₀ - log Tr e^{K₀} + 2 ‖I‖`.  This inequality is linear in `ρ`, so it holds for mixtures and limits of such states.
`entropy_dual`: such an inequality for all `K` bounds the entropy of `ρ` from below.
-/

open Matrix Finset
open NormedSpace (exp)
open scoped ComplexConjugate ComplexOrder

namespace NoHallState

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

section Exp
open scoped Matrix.Norms.Operator

theorem map_exp_mat (ι : Matrix n n ℂ →ₐ[ℂ] Matrix m m ℂ) (K : Matrix n n ℂ) : ι (exp K) = exp (ι K) :=
  NormedSpace.map_exp ι ι.toLinearMap.continuous_of_finiteDimensional K

theorem commute_exp {A Y : Matrix m m ℂ} (h : Commute A Y) : Commute A (exp Y) := h.exp_right

end Exp

open scoped Matrix.Norms.L2Operator

/-- A trace on all matrices is a multiple of the trace. -/
theorem trace_split (ι : Matrix n n ℂ →ₐ[ℂ] Matrix m m ℂ) {Y : Matrix m m ℂ} (hY : ∀ A, Commute (ι A) Y) (A : Matrix n n ℂ) :
    trace (ι A * Y) * Fintype.card n = trace A * trace Y := by
  have cyc : ∀ A B, trace (ι (A * B) * Y) = trace (ι (B * A) * Y) := by
    intro A B
    rw [map_mul, map_mul, Matrix.mul_assoc, (hY B).eq, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  have off : ∀ i j : n, i ≠ j → trace (ι (single i j (1 : ℂ)) * Y) = 0 := by
    intro i j h
    have e : single i j (1 : ℂ) = single i i 1 * single i j 1 := by rw [single_mul_single_same, one_mul]
    rw [e, cyc, single_mul_single_of_ne _ _ _ _ h.symm, map_zero, Matrix.zero_mul, trace_zero]
  have dg : ∀ i j : n, trace (ι (single i i (1 : ℂ)) * Y) = trace (ι (single j j (1 : ℂ)) * Y) := by
    intro i j
    have e1 : single i i (1 : ℂ) = single i j 1 * single j i 1 := by rw [single_mul_single_same, one_mul]
    have e2 : single j j (1 : ℂ) = single j i 1 * single i j 1 := by rw [single_mul_single_same, one_mul]
    rw [e1, e2, cyc]
  have ex : ∀ A : Matrix n n ℂ, trace (ι A * Y) = ∑ i, A i i * trace (ι (single i i (1 : ℂ)) * Y) := by
    intro A
    conv_lhs => rw [matrix_eq_sum_single A]
    simp only [map_sum, Matrix.sum_mul, trace_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single i]
    · rw [show single i i (A i i) = A i i • single i i (1 : ℂ) by rw [smul_single, smul_eq_mul, mul_one], map_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
    · intro j _ hj
      rw [show single i j (A i j) = A i j • single i j (1 : ℂ) by rw [smul_single, smul_eq_mul, mul_one], map_smul, Matrix.smul_mul, trace_smul, off i j hj.symm, smul_zero]
    · simp
  rcases isEmpty_or_nonempty n with h | ⟨⟨i₀⟩⟩
  · rw [ex]; simp [trace]
  · have ex' : ∀ A : Matrix n n ℂ, trace (ι A * Y) = trace A * trace (ι (single i₀ i₀ (1 : ℂ)) * Y) := by
      intro A
      rw [ex, trace, sum_mul]
      exact sum_congr rfl fun i _ => by rw [dg i i₀]; rfl
    have h1 := ex' 1
    rw [map_one, Matrix.one_mul, trace_one] at h1
    rw [ex' A, h1]; ring

theorem Zp_split [Nonempty n] (ι : Matrix n n ℂ →ₐ[ℂ] Matrix m m ℂ) {Y : Matrix m m ℂ} (hY : ∀ A, Commute (ι A) Y) (hYh : Y.IsHermitian)
    {K : Matrix n n ℂ} (hK : K.IsHermitian) : Zp (ι K + Y) * Fintype.card n = Zp K * Zp Y := by
  have h1 : exp (ι K + Y) = ι (exp K) * exp Y := by rw [map_exp_mat, Matrix.exp_add_of_commute _ _ (hY K)]
  have h2 := trace_split ι (Y := exp Y) (fun A => commute_exp (hY A)) (exp K)
  rw [← h1, trace_exp_eq hK, trace_exp_eq hYh] at h2
  have h3 := congrArg Complex.re h2
  rw [← Complex.ofReal_mul, Complex.ofReal_re] at h3
  rw [← h3, Zp]; simp

/-- A small change of the exponent. -/
theorem log_Zp_add_le [Nonempty m] {A I : Matrix m m ℂ} (hA : A.IsHermitian) (hI : I.IsHermitian) : Real.log (Zp (A + I)) ≤ Real.log (Zp A) + ‖I‖ := by
  have h := peierls_bogoliubov (hA.add hI) hI.neg
  rw [add_neg_cancel_right] at h
  have hZ := Zp_pos (hA.add hI)
  have h1 := norm_trace_exp_mul_le (hA.add hI) (-I)
  rw [norm_neg] at h1
  have h2 : -‖I‖ ≤ (trace (exp (A + I) * -I)).re / Zp (A + I) := by
    rw [le_div_iff₀ hZ]
    have := (abs_le.1 ((Complex.abs_re_le_norm _).trans h1)).1
    linarith
  linarith

theorem Zp_pos_of_split [Nonempty n] [Nonempty m] {Y : Matrix m m ℂ} (hY : Y.IsHermitian) : 0 < Zp Y := Zp_pos hY

/-- **The local inequality for the restriction of a Gibbs state.** -/
theorem local_ineq [Nonempty n] [Nonempty m] (ι : Matrix n n ℂ →ₐ[ℂ] Matrix m m ℂ) (hs : ∀ A, ι Aᴴ = (ι A)ᴴ) {Y I : Matrix m m ℂ}
    (hY : ∀ A, Commute (ι A) Y) (hYh : Y.IsHermitian) (hI : I.IsHermitian) {K₀ K : Matrix n n ℂ} (hK₀ : K₀.IsHermitian) (hK : K.IsHermitian)
    {G : Matrix m m ℂ} (hG : G = ι K₀ + Y + I) :
    (trace (exp G * ι K)).re / Zp G - Real.log (Zp K) ≤ (trace (exp G * ι K₀)).re / Zp G - Real.log (Zp K₀) + 2 * ‖I‖ := by
  have herm : ∀ {A : Matrix n n ℂ}, A.IsHermitian → (ι A).IsHermitian := fun h => by rw [IsHermitian, ← hs, h.eq]
  have hGh : G.IsHermitian := by rw [hG]; exact ((herm hK₀).add hYh).add hI
  have hc : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have lg : ∀ {A : Matrix n n ℂ}, A.IsHermitian → Real.log (Zp (ι A + Y)) = Real.log (Zp A) + Real.log (Zp Y) - Real.log (Fintype.card n) := by
    intro A hA
    have h1 := Zp_split ι hY hYh hA
    have p1 := Zp_pos ((herm hA).add hYh)
    rw [← Real.log_mul (Zp_pos hA).ne' (Zp_pos hYh).ne', ← h1, Real.log_mul p1.ne' hc.ne']; ring
  have pb := peierls_bogoliubov hGh ((herm hK).sub (herm hK₀))
  have e : G + (ι K - ι K₀) = (ι K + Y) + I := by rw [hG]; abel
  rw [e] at pb
  have a1 := log_Zp_add_le ((herm hK).add hYh) hI
  have a2 := log_Zp_add_le hGh hI.neg
  rw [norm_neg, show G + -I = ι K₀ + Y by rw [hG]; abel] at a2
  rw [lg hK] at a1; rw [lg hK₀] at a2
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re, sub_div] at pb
  linarith

/-- **The entropy as a supremum**: if `Tr ρK - log Tr e^K ≤ c` for every Hermitian `K`, then `-S(ρ) ≤ c`. -/
theorem entropy_dual {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (h1 : trace ρ = 1) {c : ℝ}
    (h : ∀ K : Matrix n n ℂ, K.IsHermitian → (trace (ρ * K)).re - Real.log (Zp K) ≤ c) : -entropy hρ.1 ≤ c := by
  have d := diag_of_herm hρ.1
  set U : Matrix n n ℂ := (hρ.1.eigenvectorUnitary : Matrix n n ℂ)
  set p := hρ.1.eigenvalues
  have hp : ∀ i, 0 ≤ p i := hρ.eigenvalues_nonneg
  have hs : ∑ i, p i = 1 := by
    have := d.trace_eq; rw [h1] at this
    exact Complex.ofReal_injective (this.symm.trans Complex.ofReal_one.symm)
  have key : ∀ ε : ℝ, 0 < ε → -entropy hρ.1 ≤ c + Fintype.card n * ε := by
    intro ε hε
    set k : n → ℝ := fun i => Real.log (p i + ε)
    have hd : Diag (U * diagonal (fun i => (k i : ℂ)) * Uᴴ) U k := ⟨d.l, d.r, rfl⟩
    have hK : (U * diagonal (fun i => (k i : ℂ)) * Uᴴ).IsHermitian := by
      rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, Matrix.mul_assoc]
      congr 3; ext i; simp
    have h2 := h _ hK
    have e1 : (trace (ρ * (U * diagonal (fun i => (k i : ℂ)) * Uᴴ))).re = ∑ i, p i * k i := by
      rw [d.trace_mul, Complex.re_sum]
      refine sum_congr rfl fun i _ => ?_
      have : Uᴴ * (U * diagonal (fun i => (k i : ℂ)) * Uᴴ) * U = diagonal (fun i => (k i : ℂ)) := by
        rw [show Uᴴ * (U * diagonal (fun i => (k i : ℂ)) * Uᴴ) * U = (Uᴴ * U) * diagonal (fun i => (k i : ℂ)) * (Uᴴ * U) by simp only [Matrix.mul_assoc], d.l,
          Matrix.one_mul, Matrix.mul_one]
      rw [this, diagonal_apply_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
    have e2 : Zp (U * diagonal (fun i => (k i : ℂ)) * Uᴴ) = 1 + Fintype.card n * ε := by
      rw [hd.Zp_eq, sum_congr rfl fun i _ => Real.exp_log (by linarith [hp i] : 0 < p i + ε), sum_add_distrib, hs, sum_const, card_univ, nsmul_eq_mul]
    have hn : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
    have e3 : Real.log (1 + Fintype.card n * ε) ≤ Fintype.card n * ε := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Fintype.card n * ε); linarith
    have e4 : -entropy hρ.1 ≤ ∑ i, p i * k i := by
      rw [entropy, ← sum_neg_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [Real.negMulLog]
      rcases (hp i).eq_or_lt with h0 | h0
      · have h0' : hρ.1.eigenvalues i = 0 := h0.symm
        rw [h0', ← h0]; simp
      · have := Real.log_le_log h0 (by linarith : p i ≤ p i + ε)
        have := mul_le_mul_of_nonneg_left this h0.le
        change - (-(p i) * Real.log (p i)) ≤ p i * Real.log (p i + ε); linarith
    rw [e1, e2] at h2; linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hn : (0 : ℝ) < Fintype.card n + 1 := by positivity
  have := key (ε / (Fintype.card n + 1)) (by positivity)
  have h3 : (Fintype.card n : ℝ) * (ε / (Fintype.card n + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ hn]; nlinarith
  linarith

/-- A homomorphism with `ι(A*) = ι(A)*` does not increase the norm. -/
theorem norm_hom_le (ι : Matrix n n ℂ →ₐ[ℂ] Matrix m m ℂ) (hs : ∀ A, ι Aᴴ = (ι A)ᴴ) (A : Matrix n n ℂ) : ‖ι A‖ ≤ ‖A‖ := by
  let f : Matrix n n ℂ →⋆ₐ[ℂ] Matrix m m ℂ := { ι with map_star' := hs }
  exact NonUnitalStarAlgHom.norm_apply_le f A

/-- The average of a square is nonnegative. -/
theorem trace_exp_sq_nonneg {G : Matrix m m ℂ} (hG : G.IsHermitian) (X : Matrix m m ℂ) : 0 ≤ trace (exp G * (X * Xᴴ)) := by
  have hpos : (exp G).PosSemidef := by
    rw [(diag_of_herm hG).expd.eq]
    refine PosSemidef.mul_mul_conjTranspose_same (PosSemidef.diagonal fun i => ?_) _
    exact Complex.zero_le_real.2 (Real.exp_pos _).le
  have := (hpos.conjTranspose_mul_mul_same X).trace_nonneg
  rwa [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc] at this

theorem trace_exp_star {G : Matrix m m ℂ} (hG : G.IsHermitian) (X : Matrix m m ℂ) : trace (exp G * Xᴴ) = conj (trace (exp G * X)) := by
  rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, hG.exp.eq, trace_mul_comm]

end NoHallState
