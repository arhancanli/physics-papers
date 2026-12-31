/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroConductivity.Main

/-!
# No absorption below `2Δ` (Theorem 2 (c), finite torus)

The structure `Diag` and its lemmas are taken from the Lean files of our paper `no-spontaneous-hall-states` (file `Thermal`).
-/

open Matrix Finset Filter Topology
open NormedSpace (exp)
open scoped ComplexConjugate ComplexOrder

namespace ZeroConductivity

section Spectral
variable {n : Type} [Fintype n] [DecidableEq n]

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

end Diag

end Spectral

variable {L : ℕ} [NeZero L]

theorem curJ_star (e t : ℝ) (l : Fin 2) : (curJ L e t l)ᴴ = curJ L e t l := by
  simp only [curJ, conjTranspose_smul, conjTranspose_sum, conjTranspose_sub, hop_star, star_mul', Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal]
  rw [show -Complex.I * (e : ℂ) * t = -(Complex.I * e * t) by ring, neg_smul, ← smul_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun k _ => by rw [← smul_neg, neg_sub]

/-- `Tr (A J B J) = ∑ a_i b_j |J_ij|²` in a basis of eigenvectors. -/
theorem trace_pairs {A B J U : Op L} {a b : Conf (Site L) → ℝ} (hA : Diag A U a) (hB : Diag B U b) (hJ : Jᴴ = J) :
    trace (A * J * B * J) = ((∑ i, ∑ j, a i * b j * ‖(Uᴴ * J * U) i j‖ ^ 2 : ℝ) : ℂ) := by
  have hs : ∀ i j, (Uᴴ * J * U) j i = star ((Uᴴ * J * U) i j) := fun i j => by
    rw [← conjTranspose_apply, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hJ, mul_assoc]
  have e1 : Uᴴ * (J * B * J) * U = (Uᴴ * J * U) * (diagonal fun i => ((b i : ℝ) : ℂ)) * (Uᴴ * J * U) := by
    rw [hB.eq]; simp only [mul_assoc]
  rw [show A * J * B * J = A * (J * B * J) by simp only [mul_assoc], hA.trace_mul, e1, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_apply, mul_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_diagonal, hs i j, Complex.star_def, mul_right_comm, Complex.mul_conj']
  push_cast; ring

/-- The eigenvalues of the Hamiltonian on the space of all particle numbers, with their multiplicity. -/
noncomputable def en (L : ℕ) [NeZero L] (t U : ℝ) : Conf (Site L) → ℝ := (ham_herm (L := L) t U).eigenvalues

/-- The unitary matrix whose columns are the eigenvectors that belong to `en`. -/
noncomputable def vec (L : ℕ) [NeZero L] (t U : ℝ) : Op L :=
  ((ham_herm (L := L) t U).eigenvectorUnitary : Matrix (Conf (Site L)) (Conf (Site L)) ℂ)

theorem ham_diag (t U : ℝ) : Diag (ham L t U) (vec L t U) (en L t U) := diag_of_herm (ham_herm t U)

theorem exp_diag (t U s : ℝ) : Diag (exp (s • -ham L t U)) (vec L t U) fun k => Real.exp (-(s * en L t U k)) := by
  have hD := ham_diag (L := L) t U
  have h1 : Diag (s • -ham L t U) (vec L t U) fun k => -(s * en L t U k) := by
    refine ⟨hD.l, hD.r, ?_⟩
    have h2 : (diagonal fun k => ((-(s * en L t U k) : ℝ) : ℂ)) = (-(s : ℂ)) • diagonal fun k => ((en L t U k : ℝ) : ℂ) := by
      rw [← diagonal_smul]; congr 1; ext k; simp
    rw [h2, mul_smul_comm, smul_mul_assoc, ← hD.eq, smul_neg, neg_smul]
    congr 1
  exact h1.expd

/-- **Theorem 2 (c) on the torus.**  Let `Ω` be a ground state (an eigenvector to the lowest eigenvalue `E₀` on the space of all particle
numbers) and `ψ` an eigenvector with the energy `E`.  If the current leads from `Ω` to `ψ`, then `E ≥ E₀ + 2Δ`. -/
theorem no_absorption (hL : 2 ≤ L) {e t U : ℝ} (ht : 0 < t) (hU : 6 * (1 + √2) * t < U) (l : Fin 2) {Ω ψ : Conf (Site L) → ℂ} {E0 E : ℝ}
    (hΩ : ham L t U *ᵥ Ω = (E0 : ℂ) • Ω) (hmin : ∀ (φ : Conf (Site L) → ℂ) (E' : ℝ), φ ≠ 0 → ham L t U *ᵥ φ = (E' : ℂ) • φ → E0 ≤ E')
    (hψ : ham L t U *ᵥ ψ = (E : ℂ) • ψ) (h : star ψ ⬝ᵥ (curJ L e t l *ᵥ Ω) ≠ 0) : E0 + 2 * Dl U (3 * t) ≤ E := by
  have hU0 : (1 + √2) * (3 * t) < U / 2 := by linarith
  obtain ⟨d0, _⟩ := Dl_facts (by positivity : 0 < 3 * t) hU0
  set d := Dl U (3 * t)
  set H := ham L t U with hH
  set J := curJ L e t l with hJd
  have hJ : Jᴴ = J := curJ_star e t l
  have hexp : ∀ s : ℝ, Diag (exp (s • -H)) (vec L t U) fun k => Real.exp (-(s * en L t U k)) := exp_diag t U
  have hD : Diag H (vec L t U) (en L t U) := ham_diag t U
  generalize vec L t U = V at hD hexp
  generalize en L t U = ev at hD hexp
  -- coefficients of an eigenvector
  have coef : ∀ (φ : Conf (Site L) → ℂ) (E' : ℝ), H *ᵥ φ = (E' : ℂ) • φ → ∀ i, (Vᴴ *ᵥ φ) i ≠ 0 → ev i = E' := by
    intro φ E' hφ i hi
    have h1 : (diagonal fun i => ((ev i : ℝ) : ℂ)) *ᵥ (Vᴴ *ᵥ φ) = (E' : ℂ) • (Vᴴ *ᵥ φ) := by
      rw [← mulVec_smul, ← hφ, mulVec_mulVec, mulVec_mulVec]
      congr 1
      conv_rhs => rw [hD.eq]
      rw [← mul_assoc, ← mul_assoc, hD.l, one_mul]
    have h2 := congrFun h1 i
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h2
    exact_mod_cast mul_right_cancel₀ hi h2
  -- one matrix element is not zero
  obtain ⟨i, j, hi, hj, hij⟩ : ∃ i j, ev i = E ∧ ev j = E0 ∧ (Vᴴ * J * V) i j ≠ 0 := by
    have h1 : star ψ ⬝ᵥ (J *ᵥ Ω) = star (Vᴴ *ᵥ ψ) ⬝ᵥ ((Vᴴ * J * V) *ᵥ (Vᴴ *ᵥ Ω)) := by
      rw [← ip_adj, mulVec_mulVec, mulVec_mulVec]
      congr 2
      rw [show V * (Vᴴ * J * V) * Vᴴ = (V * Vᴴ) * J * (V * Vᴴ) by simp only [mul_assoc], hD.r, one_mul, mul_one]
    rw [h1, dotProduct] at h
    obtain ⟨i, _, h2⟩ := exists_ne_zero_of_sum_ne_zero h
    have h3 := right_ne_zero_of_mul h2
    rw [mulVec, dotProduct] at h3
    obtain ⟨j, _, h4⟩ := exists_ne_zero_of_sum_ne_zero h3
    refine ⟨i, j, coef ψ E hψ i fun e0 => left_ne_zero_of_mul h2 (by rw [Pi.star_apply, e0, star_zero]), coef Ω E0 hΩ j (right_ne_zero_of_mul h4),
      left_ne_zero_of_mul h4⟩
  -- all energies are at least `E₀`
  have low : ∀ k, E0 ≤ ev k := fun k => by
    refine hmin (V *ᵥ Pi.single k 1) (ev k) (fun e0 => ?_) ?_
    · have h1 := congrArg (Vᴴ *ᵥ ·) e0
      simp only [mulVec_mulVec, hD.l, one_mulVec, mulVec_zero] at h1
      have h2 : (1 : ℂ) = 0 := by simpa using congrFun h1 k
      exact one_ne_zero h2
    · conv_lhs => rw [hD.eq]
      rw [mulVec_mulVec, mul_assoc, hD.l, mul_one, ← mulVec_mulVec, ← mulVec_smul]
      congr 1
      ext m
      rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hm : m = k
      · subst hm; simp
      · simp [Pi.single_eq_of_ne hm]
  set K := (Fintype.card (Conf (Site L)) : ℝ) * (24 * e ^ 2 * t ^ 2 * L ^ 2 * Cw U (3 * t) ^ 2) with hK
  set v := ‖(Vᴴ * J * V) i j‖ ^ 2 with hv
  have v0 : 0 < v := pow_pos (norm_pos_iff.2 hij) 2
  -- the correlation is at least one term of the sum
  have main : ∀ τ > 0, ∀ β > τ, Real.exp (-(τ * (E - E0))) * v ≤ K * gw d β τ ^ 2 := by
    intro τ hτ β hβ
    have hβ0 : 0 < β := lt_trans hτ hβ
    have b1 := corr_bound (e := e) hL ht hβ0 ⟨(sub_pos.2 hβ).le, by linarith⟩ hU0 l l
    have t1 : trace (exp ((β - (β - τ)) • -H) * J * exp ((β - τ) • -H) * J)
        = ((∑ i, ∑ j, Real.exp (-((β - (β - τ)) * ev i)) * Real.exp (-((β - τ) * ev j)) * ‖(Vᴴ * J * V) i j‖ ^ 2 : ℝ) : ℂ) :=
      trace_pairs (hexp _) (hexp _) hJ
    have t2 := (hexp β).trace_eq
    have b2 : corr H β (β - τ) J J = ((∑ i, ∑ j, Real.exp (-((β - (β - τ)) * ev i)) * Real.exp (-((β - τ) * ev j))
        * ‖(Vᴴ * J * V) i j‖ ^ 2 : ℝ) : ℂ) / ((∑ k, Real.exp (-(β * ev k)) : ℝ) : ℂ) := by rw [corr, t1, t2]
    rw [b2, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs] at b1
    have Z0 : 0 < ∑ k, Real.exp (-(β * ev k)) := sum_pos (fun _ _ => Real.exp_pos _) ⟨i, mem_univ i⟩
    have b3 := (le_abs_self _).trans b1
    rw [div_le_iff₀ Z0] at b3
    have b4 : Real.exp (-((β - (β - τ)) * ev i)) * Real.exp (-((β - τ) * ev j)) * v
        ≤ ∑ i, ∑ j, Real.exp (-((β - (β - τ)) * ev i)) * Real.exp (-((β - τ) * ev j)) * ‖(Vᴴ * J * V) i j‖ ^ 2 :=
      (single_le_sum (f := fun j => Real.exp (-((β - (β - τ)) * ev i)) * Real.exp (-((β - τ) * ev j)) * ‖(Vᴴ * J * V) i j‖ ^ 2)
        (fun _ _ => by positivity) (mem_univ j)).trans
      (single_le_sum (f := fun i => ∑ j, Real.exp (-((β - (β - τ)) * ev i)) * Real.exp (-((β - τ) * ev j)) * ‖(Vᴴ * J * V) i j‖ ^ 2)
        (fun _ _ => sum_nonneg fun _ _ => by positivity) (mem_univ i))
    have b5 : ∑ k, Real.exp (-(β * ev k)) ≤ Fintype.card (Conf (Site L)) * Real.exp (-(β * E0)) := by
      calc _ ≤ ∑ _k : Conf (Site L), Real.exp (-(β * E0)) := sum_le_sum fun k _ => Real.exp_le_exp.2 (by nlinarith [low k])
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
    have g0 : gw d β (β - τ) = gw d β τ := by unfold gw; rw [sub_sub_cancel, add_comm]
    rw [g0] at b3
    have b6 := b4.trans (b3.trans (mul_le_mul_of_nonneg_left b5 (by positivity)))
    rw [hi, hj, ← Real.exp_add, show -((β - (β - τ)) * E) + -((β - τ) * E0) = -(τ * (E - E0)) + -(β * E0) by ring, Real.exp_add] at b6
    refine le_of_mul_le_mul_right (a := Real.exp (-(β * E0))) ?_ (Real.exp_pos _)
    calc _ = Real.exp (-(τ * (E - E0))) * Real.exp (-(β * E0)) * v := by ring
      _ ≤ _ := b6
      _ = _ := by rw [hK]; ring
  -- `β → ∞`
  have lim1 : ∀ τ > 0, Real.exp (-(τ * (E - E0))) * v ≤ K * Real.exp (-d * τ) ^ 2 := by
    intro τ hτ
    have ex : ∀ c : ℝ, Tendsto (fun β : ℝ => Real.exp (-d * (β - c))) atTop (𝓝 0) := fun c => by
      refine Real.tendsto_exp_atBot.comp ?_
      exact (tendsto_atTop_add_const_right _ (-c) tendsto_id).const_mul_atTop_of_neg (neg_lt_zero.2 d0)
    have g : Tendsto (fun β => gw d β τ) atTop (𝓝 (Real.exp (-d * τ))) := by
      have h1 := (ex τ).const_add (Real.exp (-d * τ))
      have h2 := (ex 0).const_sub 1
      have h3 := h1.div h2 (by norm_num)
      simp only [sub_zero, add_zero, div_one] at h3
      exact h3
    refine ge_of_tendsto ((g.pow 2).const_mul K) ?_
    filter_upwards [eventually_gt_atTop τ] with β hβ using main τ hτ β hβ
  -- `τ → ∞`
  by_contra hc
  push Not at hc
  have c0 : 0 < 2 * d - (E - E0) := by linarith
  have lim2 : ∀ τ > 0, v ≤ K * Real.exp (-(2 * d - (E - E0)) * τ) := by
    intro τ hτ
    have h1 := mul_le_mul_of_nonneg_left (lim1 τ hτ) (Real.exp_pos (τ * (E - E0))).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h1
    refine h1.trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
    congr 2; push_cast; ring
  have ex : Tendsto (fun τ : ℝ => K * Real.exp (-(2 * d - (E - E0)) * τ)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 c0))).const_mul K
    simpa using this
  have : v ≤ 0 := ge_of_tendsto ex (by filter_upwards [eventually_gt_atTop 0] with τ hτ using lim2 τ hτ)
  linarith

end ZeroConductivity
