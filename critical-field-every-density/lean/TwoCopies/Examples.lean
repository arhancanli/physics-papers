/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TwoCopies.Torus

/-!
# Examples and controls

* `U = 1`: equality, `E(K(1)) = 2 E(H(0))`, on every graph.
* One bond, no potential: `E(H(0)) = -1`, `E(K(1)) = -2`; without hops (`U = 0`) `E(K(0)) = 0 > -2`: the inequality is strict.
* The assumption on `U` is needed: with `|U v| ≤ 2|v|` in the place of `|U v| ≤ |v|` both inequalities are false on one bond.
-/

open Matrix Finset Function
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace TwoCopies

section general
variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B]

/-- A ground state. -/
theorem exists_ground {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    ∃ ρ : Matrix n n ℂ, IsState ρ ∧ val ρ M = E M := by
  obtain ⟨v, hv, h⟩ := (E_isLeast hM).1
  have h2 : 0 < star v ⬝ᵥ v := dotProduct_star_self_pos_iff.2 hv
  obtain ⟨r, hr⟩ : ∃ r : ℝ, star v ⬝ᵥ v = r := ⟨(star v ⬝ᵥ v).re, Complex.ext rfl (by simpa using (Complex.lt_def.1 h2).2.symm)⟩
  have hr0 : 0 < r := by rw [hr] at h2; exact_mod_cast h2
  have hs : ((√r)⁻¹ : ℝ) * (√r)⁻¹ * r = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hr0.le]; exact inv_mul_cancel₀ hr0.ne'
  have h3 : star ((((√r)⁻¹ : ℝ) : ℂ) • v) ⬝ᵥ ((((√r)⁻¹ : ℝ) : ℂ) • v) = 1 := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, hr, Complex.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    exact_mod_cast hs
  refine ⟨_, pure_state h3, ?_⟩
  rw [val_pure, mulVec_smul, h, smul_comm, dotProduct_smul, h3, smul_eq_mul, mul_one]

/-- `U = 1`: equality. -/
theorem E_K_one (s t : B → V) (μ : V → ℝ) : E (K s t μ fun _ => 1) = 2 * E (H s t μ 0) := by
  refine le_antisymm ?_ (two_E_le s t μ)
  obtain ⟨ρ, hρ, h⟩ := exists_ground (H_herm s t μ 0)
  have h1 := E_le_val (tens_state hρ hρ) (K_herm s t μ fun _ => 1)
  have e : val (tens ρ ρ) (K s t μ fun _ => 1) = ((E (H s t μ 0) + E (H s t μ 0) : ℝ) : ℂ) := by
    rw [K_one, map_add, left_apply, right_apply, val_tens, val_tens, val_one hρ, h]; push_cast; ring
  rw [e, Complex.ofReal_re] at h1
  linarith

theorem K_smul (s t : B → V) (c : ℝ) : K s t (fun _ => 0) (fun _ => (c : ℂ) • 1) = (c : ℂ) • K s t (fun _ => 0) fun _ => 1 := by
  simp only [K, Complex.ofReal_zero, zero_smul, sum_const_zero, sub_zero, smul_neg, smul_sum, smul_add, smul_smul, Matrix.smul_apply,
    smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
end general

/-! ### One bond -/
/-- The bond joins the sites `0`, `1`. -/
def s₁ : Unit → Fin 2 := fun _ => 0
/-- The bond joins the sites `0`, `1`. -/
def t₁ : Unit → Fin 2 := fun _ => 1

theorem E_bond : E (H s₁ t₁ (fun _ => 0) 0) = -1 := by
  have e : H s₁ t₁ (fun _ => 0) 0 = -((S (0 : Fin 2))ᴴ * S 1 + (S 1)ᴴ * S (0 : Fin 2)) := by simp [H, s₁, t₁]
  have hh := H_herm s₁ t₁ (fun _ => 0) 0
  refine le_antisymm ?_ ?_
  · -- the vector `|10⟩ + |01⟩`
    let v : (Fin 2 → Bool) → ℂ := fun σ => if σ 0 = σ 1 then 0 else 1
    refine (E_isLeast hh).2 ⟨v, fun h => ?_, ?_⟩
    · have := congrFun h ![true, false]; simp [v] at this
    · rw [e, neg_mulVec, add_mulVec]
      funext σ
      rw [Pi.neg_apply, Pi.add_apply, SHS_act (by decide), SHS_act (by decide)]
      rcases h0 : σ 0 <;> rcases h1 : σ 1 <;> simp [v, h0, h1]
  · obtain ⟨ρ, hρ, h⟩ := exists_ground hh
    have h1 := hop_le_one hρ (x := (0 : Fin 2)) (y := 1) (by decide) (e := 1) (by simp)
    rw [star_one, one_smul, one_smul] at h1
    have h2 := congrArg Complex.re h
    rw [e, map_neg, Complex.neg_re, ← e, Complex.ofReal_re] at h2
    linarith

theorem E_two_bond : E (K s₁ t₁ (fun _ => 0) fun _ => 1) = -2 := by rw [E_K_one, E_bond]; norm_num

/-- Without hops the energy is `0`: the inequality is strict there. -/
theorem E_no_hops : E (K s₁ t₁ (fun _ => 0) fun _ => 0) = 0 := by
  have e : K s₁ t₁ (fun _ => 0) (fun _ => 0) = 0 := by simp [K]
  obtain ⟨ρ, hρ, h⟩ := exists_ground (K_herm s₁ t₁ (fun _ => 0) fun _ => 0)
  rw [e, map_zero] at h
  rw [e]; exact_mod_cast h.symm

/-- **Control.**  `|U v| ≤ 2 |v|` is not enough. -/
theorem energy_false_for_two : ¬ ∀ (V B : Type) [Fintype V] [DecidableEq V] [Fintype B] (s t : B → V) (μ : V → ℝ)
    (U : B → Matrix (Fin 2) (Fin 2) ℂ), (∀ b, s b ≠ t b) → (∀ b (v : Fin 2 → ℂ), ∑ a, ‖(U b *ᵥ v) a‖ ^ 2 ≤ 2 ^ 2 * ∑ a, ‖v a‖ ^ 2) →
    2 * E (H s t μ 0) ≤ E (K s t μ U) := by
  intro h
  have h1 := h (Fin 2) Unit s₁ t₁ (fun _ => 0) (fun _ => ((2 : ℝ) : ℂ) • 1) (fun _ => by simp [s₁, t₁]) fun _ v => by
    rw [smul_mulVec, one_mulVec, mul_sum]
    refine le_of_eq (sum_congr rfl fun a _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  rw [E_bond, K_smul] at h1
  obtain ⟨ρ, hρ, h2⟩ := exists_ground (K_herm s₁ t₁ (fun _ => 0) fun _ => 1)
  have h3 := K_herm s₁ t₁ (fun _ => 0) (fun _ => ((2 : ℝ) : ℂ) • 1)
  rw [K_smul] at h3
  have h4 := E_le_val hρ h3
  rw [map_smul, h2, E_two_bond, smul_eq_mul, Complex.re_ofReal_mul, Complex.ofReal_re] at h4
  linarith

/-- The trace inequality implies the energy inequality, so it is false too for `|U v| ≤ 2 |v|`: on one bond with `U = 2`,
`Tr e^{-βK(U)} = ∑ e^{-2βλ_i}` is larger than `Tr e^{-βK(1)} = ∑ e^{-βλ_i}` for a large `β`. -/
theorem trace_false_for_two : ∃ β : ℝ, 0 < β ∧
    (Matrix.trace (NormedSpace.exp (-(β : ℂ) • K s₁ t₁ (fun _ => 0) fun _ => 1))).re <
      (Matrix.trace (NormedSpace.exp (-(β : ℂ) • K s₁ t₁ (fun _ => 0) fun _ => ((2 : ℝ) : ℂ) • 1))).re := by
  have h1 := K_herm s₁ t₁ (fun _ => 0) (fun _ => 1)
  have hE := E_isLeast h1
  rw [eig_set h1] at hE
  obtain ⟨i, hi⟩ := hE.1
  set D : ℝ := ((Fintype.card (Fin 2 × Fin 2 → Bool) : ℕ) : ℝ)
  have hD : 0 < D := by positivity
  refine ⟨D, hD, ?_⟩
  have e : -(D : ℂ) • K s₁ t₁ (fun _ => 0) (fun _ => ((2 : ℝ) : ℂ) • 1) = -((D * 2 : ℝ) : ℂ) • K s₁ t₁ (fun _ => 0) fun _ => 1 := by
    rw [K_smul, smul_smul]; push_cast; ring_nf
  rw [e, trace_exp h1, trace_exp h1, Complex.ofReal_re, Complex.ofReal_re]
  rw [E_two_bond] at hi hE
  calc ∑ j, Real.exp (-(D * h1.eigenvalues j)) ≤ ∑ _j : Fin 2 × Fin 2 → Bool, Real.exp (D * 2) := sum_le_sum fun j _ =>
        Real.exp_le_exp.2 (by nlinarith [hE.2 ⟨j, rfl⟩])
    _ = D * Real.exp (D * 2) := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ < Real.exp (D * 2) * Real.exp (D * 2) := by
        refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
        linarith [Real.add_one_le_exp (D * 2)]
    _ = Real.exp (-(D * 2 * h1.eigenvalues i)) := by rw [hi, ← Real.exp_add]; ring_nf
    _ ≤ _ := single_le_sum (f := fun j => Real.exp (-(D * 2 * h1.eigenvalues j))) (fun _ _ => (Real.exp_pos _).le) (mem_univ i)
end TwoCopies
