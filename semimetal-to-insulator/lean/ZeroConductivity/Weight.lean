/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroConductivity.Absorb

/-!
# The real part of the conductivity at real frequency (Theorem 2 (c), infinite system, and (d))

On a finite torus the real part of the conductivity at real frequency `ω` is a finite sum of atoms: one at `ω = 0` with the weight
`-(2π/(3√3)) S_{ll}` (`stat`) and one for each pair of eigenvectors `ψ_i, ψ_j` at `ω = E_j - E_i` with the weight
`(2π/(3√3)) ((1 - e^{-βω})/ω) e^{-βE_i} |⟨ψ_i, J_l ψ_j⟩|² / (L² Z)`.  `reSig F` is the sum of `F` over these atoms, `wgt ε` the sum of the
absolute values of the weights with `|ω| ≤ ε`.  `kubo_real` says that this is the right object: the conductivity of the main theorem is
`(1/π) ∫ p/(ω² + p²) A(dω)`.
-/

open Matrix Finset Filter Topology MeasureTheory
open NormedSpace (exp)
open scoped ComplexConjugate ComplexOrder

namespace ZeroConductivity

variable {L : ℕ} [NeZero L]

/-- `(1 - e^{-βω}) / ω`, with the value `β` at `ω = 0`. -/
noncomputable def quo (β ω : ℝ) : ℝ := if ω = 0 then β else (1 - Real.exp (-(β * ω))) / ω

/-- `|⟨ψ_i, J_l ψ_j⟩|²`. -/
noncomputable def amp (L : ℕ) [NeZero L] (e t U : ℝ) (l : Fin 2) (i j : Conf (Site L)) : ℝ :=
  ‖((vec L t U)ᴴ * curJ L e t l * vec L t U) i j‖ ^ 2

/-- `Z = Tr e^{-βH}`. -/
noncomputable def Zs (L : ℕ) [NeZero L] (t U β : ℝ) : ℝ := ∑ k, Real.exp (-(β * en L t U k))

/-- `e^{-βE_i} |⟨ψ_i, J_l ψ_j⟩|² / (L² Z)`. -/
noncomputable def muw (L : ℕ) [NeZero L] (e t U β : ℝ) (l : Fin 2) (i j : Conf (Site L)) : ℝ :=
  Real.exp (-(β * en L t U i)) * amp L e t U l i j / ((L : ℝ) ^ 2 * Zs L t U β)

/-- The static response `S_{ll}`: the bracket of the formula of Kubo at the frequency zero. -/
noncomputable def stat (L : ℕ) [NeZero L] (e t U β : ℝ) (l : Fin 2) : ℂ :=
  kub L e t U β 0 l l - (e ^ 2 * t : ℂ) / (L : ℂ) ^ 2 * ∑ q : ZMod L × ZMod L, ∑ k, ((del k l * del k l : ℝ) : ℂ)
    * mean (ham L t U) β (bondD cE dE (aS q) (nb q k))

/-- **The real part of the conductivity at real frequency**, applied to a function `F` of the frequency. -/
noncomputable def reSig (L : ℕ) [NeZero L] (e t U β : ℝ) (l : Fin 2) (F : ℝ → ℂ) : ℂ :=
  ((2 * Real.pi / (3 * √3) : ℝ) : ℂ) * (-stat L e t U β l * F 0
    + ∑ i, ∑ j, ((quo β (en L t U j - en L t U i) * muw L e t U β l i j : ℝ) : ℂ) * F (en L t U j - en L t U i))

/-- **The weight of the frequencies `|ω| ≤ ε`.** -/
noncomputable def wgt (L : ℕ) [NeZero L] (e t U β : ℝ) (l : Fin 2) (ε : ℝ) : ℝ :=
  2 * Real.pi / (3 * √3) * (‖stat L e t U β l‖
    + ∑ i, ∑ j, if |en L t U j - en L t U i| ≤ ε then quo β (en L t U j - en L t U i) * muw L e t U β l i j else 0)

/-! ### Elementary facts -/

theorem quo_mul (β ω : ℝ) : quo β ω * ω = 1 - Real.exp (-(β * ω)) := by
  unfold quo; split_ifs with h
  · simp [h]
  · exact div_mul_cancel₀ _ h

theorem quo_symm (β a b : ℝ) : Real.exp (-(β * a)) * quo β (b - a) = Real.exp (-(β * b)) * quo β (a - b) := by
  by_cases h : a = b
  · subst h; rfl
  have h1 : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have h2 : a - b ≠ 0 := sub_ne_zero.2 h
  have k1 : Real.exp (-(β * a)) * Real.exp (-(β * (b - a))) = Real.exp (-(β * b)) := by rw [← Real.exp_add]; congr 1; ring
  have k2 : Real.exp (-(β * b)) * Real.exp (-(β * (a - b))) = Real.exp (-(β * a)) := by rw [← Real.exp_add]; congr 1; ring
  rw [quo, quo, if_neg h1, if_neg h2, mul_div_assoc', mul_div_assoc', div_eq_div_iff h1 h2]
  linear_combination (-(a - b)) * k1 + (-(a - b)) * k2

theorem quo_nonneg {β : ℝ} (hβ : 0 ≤ β) (ω : ℝ) : 0 ≤ quo β ω := by
  unfold quo; split_ifs with h
  · exact hβ
  · rcases lt_or_gt_of_ne h with h0 | h0
    · exact div_nonneg_of_nonpos (by have := Real.one_le_exp (x := -(β * ω)) (by nlinarith); linarith) h0.le
    · exact div_nonneg (by have := Real.exp_le_one_iff.2 (show -(β * ω) ≤ 0 by nlinarith); linarith) h0.le

/-- For `|ω| ≤ ε` the quotient is at most `β e^{βε/2} e^{-βω/2}`. -/
theorem quo_le {β ω ε : ℝ} (hβ : 0 ≤ β) (h : |ω| ≤ ε) : quo β ω ≤ β * Real.exp (β * ε / 2) * Real.exp (-(β / 2 * ω)) := by
  have key : quo β ω ≤ β * Real.exp (β * (|ω| - ω) / 2) := by
    unfold quo; split_ifs with h0
    · simp [h0]
    · rcases lt_or_gt_of_ne h0 with h1 | h1
      · rw [abs_of_neg h1, show β * (-ω - ω) / 2 = -(β * ω) by ring, div_le_iff_of_neg h1]
        have h2 := Real.add_one_le_exp (β * ω)
        have h3 : Real.exp (β * ω) * Real.exp (-(β * ω)) = 1 := by rw [← Real.exp_add]; simp
        have h4 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(β * ω))).le
        rw [h3] at h4; linarith
      · rw [abs_of_pos h1, sub_self, mul_zero, zero_div, Real.exp_zero, mul_one, div_le_iff₀ h1]
        have := Real.add_one_le_exp (-(β * ω)); linarith
  refine key.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ
  have := mul_le_mul_of_nonneg_left h hβ; linarith

theorem int_cexp {β p ω : ℝ} (hp0 : 0 < p) (hp : ∃ j : ℤ, p * β = 2 * Real.pi * j) :
    ∫ τ in (0 : ℝ)..β, Complex.exp (Complex.I * p * τ) * ((Real.exp (-(τ * ω)) : ℝ) : ℂ)
      = (quo β ω : ℂ) * (((ω : ℂ) ^ 2 + Complex.I * p * ω) / ((ω : ℂ) ^ 2 + (p : ℂ) ^ 2)) := by
  obtain ⟨j, hj⟩ := hp
  have hc : Complex.I * p - ω ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; exact hp0.ne' this
  have hn : (ω : ℂ) ^ 2 + (p : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : ω ^ 2 + p ^ 2 ≠ 0)
  have e1 : ∀ τ : ℝ, Complex.exp (Complex.I * p * τ) * ((Real.exp (-(τ * ω)) : ℝ) : ℂ) = Complex.exp ((Complex.I * p - ω) * τ) := fun τ => by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  simp only [e1]
  rw [integral_exp_mul_complex hc]
  have e2 : Complex.exp ((Complex.I * p - ω) * (β : ℝ)) = ((Real.exp (-(β * ω)) : ℝ) : ℂ) := by
    have h4 : (Complex.I * p - ω) * (β : ℝ) = -((β * ω : ℝ) : ℂ) + j * (2 * Real.pi * Complex.I) := by
      have h5 : (p : ℂ) * β = 2 * Real.pi * j := by exact_mod_cast hj
      push_cast; linear_combination Complex.I * h5
    rw [h4, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.ofReal_exp, Complex.ofReal_neg]
  have h : (quo β ω : ℂ) * ω = 1 - ((Real.exp (-(β * ω)) : ℝ) : ℂ) := by exact_mod_cast quo_mul β ω
  rw [e2, Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_eq_iff hc, mul_div_assoc', div_mul_eq_mul_div, eq_div_iff hn]
  linear_combination ((ω : ℂ) ^ 2 + (p : ℂ) ^ 2) * h - (quo β ω : ℂ) * ω * (p : ℂ) ^ 2 * Complex.I_sq

theorem int_exp0 (β ω : ℝ) : ∫ τ in (0 : ℝ)..β, ((Real.exp (-(τ * ω)) : ℝ) : ℂ) = (quo β ω : ℂ) := by
  rw [intervalIntegral.integral_ofReal]
  congr 1
  unfold quo; split_ifs with h
  · simp [h]
  · have e1 : ∀ τ : ℝ, Real.exp (-(τ * ω)) = Real.exp (-ω * τ) := fun τ => by congr 1; ring
    simp only [e1]
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) (neg_ne_zero.2 h), integral_exp, smul_eq_mul]
    rw [mul_zero, Real.exp_zero, show -ω * β = -(β * ω) by ring]
    ring

/-! ### The formula of Kubo in the basis of eigenvectors -/

theorem amp_symm (e t U : ℝ) (l : Fin 2) (i j : Conf (Site L)) : amp L e t U l i j = amp L e t U l j i := by
  have h : ((vec L t U)ᴴ * curJ L e t l * vec L t U) i j = star (((vec L t U)ᴴ * curJ L e t l * vec L t U) j i) := by
    rw [← conjTranspose_apply, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, curJ_star, mul_assoc]
  rw [amp, amp, h, norm_star]

theorem Zs_pos (t U β : ℝ) : 0 < Zs L t U β := sum_pos (fun _ _ => Real.exp_pos _) ⟨(∅, ∅), mem_univ _⟩

theorem muw_nonneg (e t U β : ℝ) (l : Fin 2) (i j : Conf (Site L)) : 0 ≤ muw L e t U β l i j := by
  have := Zs_pos (L := L) t U β
  unfold muw amp; positivity

theorem corr_spectral (e t U β τ : ℝ) (l : Fin 2) : 1 / (L : ℂ) ^ 2 * corr (ham L t U) β τ (curJ L e t l) (curJ L e t l)
    = ∑ i, ∑ j, (muw L e t U β l i j : ℂ) * ((Real.exp (-(τ * (en L t U j - en L t U i))) : ℝ) : ℂ) := by
  have hZ : trace (exp (β • -ham L t U)) = (Zs L t U β : ℂ) := (exp_diag t U β).trace_eq
  rw [corr, trace_pairs (exp_diag t U (β - τ)) (exp_diag t U τ) (curJ_star e t l), hZ]
  push_cast
  rw [sum_div, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have e1 : Real.exp (-((β - τ) * en L t U i)) * Real.exp (-(τ * en L t U j))
      = Real.exp (-(β * en L t U i)) * Real.exp (-(τ * (en L t U j - en L t U i))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have e2 : (Real.exp (-((β - τ) * en L t U i)) : ℂ) * (Real.exp (-(τ * en L t U j)) : ℂ)
      = (Real.exp (-(β * en L t U i)) : ℂ) * (Real.exp (-(τ * (en L t U j - en L t U i))) : ℂ) := by exact_mod_cast e1
  rw [muw, amp]
  push_cast at e2 ⊢
  rw [e2]; ring

theorem int_corr (e t U β : ℝ) (l : Fin 2) {u : ℝ → ℂ} (hu : Continuous u) :
    1 / (L : ℂ) ^ 2 * ∫ τ in (0 : ℝ)..β, u τ * corr (ham L t U) β τ (curJ L e t l) (curJ L e t l)
      = ∑ i, ∑ j, (muw L e t U β l i j : ℂ) * ∫ τ in (0 : ℝ)..β, u τ * ((Real.exp (-(τ * (en L t U j - en L t U i))) : ℝ) : ℂ) := by
  have h : ∀ τ : ℝ, 1 / (L : ℂ) ^ 2 * (u τ * corr (ham L t U) β τ (curJ L e t l) (curJ L e t l))
      = ∑ i, ∑ j, (muw L e t U β l i j : ℂ) * (u τ * ((Real.exp (-(τ * (en L t U j - en L t U i))) : ℝ) : ℂ)) := fun τ => by
    rw [mul_left_comm, corr_spectral, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _
  have c : ∀ i j : Conf (Site L), Continuous fun τ : ℝ => (muw L e t U β l i j : ℂ)
      * (u τ * ((Real.exp (-(τ * (en L t U j - en L t U i))) : ℝ) : ℂ)) := fun i j =>
    continuous_const.mul (hu.mul (by fun_prop))
  rw [← intervalIntegral.integral_const_mul]
  simp only [h]
  rw [intervalIntegral.integral_finset_sum fun i _ => (continuous_finset_sum _ fun j _ => c i j).intervalIntegrable _ _]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finset_sum fun j _ => (c i j).intervalIntegrable _ _]
  exact sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _

theorem kub_zero (e t U β : ℝ) (l : Fin 2) :
    kub L e t U β 0 l l = ∑ i, ∑ j, (muw L e t U β l i j : ℂ) * (quo β (en L t U j - en L t U i) : ℂ) := by
  have h := int_corr (L := L) e t U β l (u := fun _ => 1) continuous_const
  simp only [one_mul, int_exp0] at h
  rw [← h, kub]
  simp

theorem kub_freq (e t U : ℝ) {β p : ℝ} (l : Fin 2) (hp0 : 0 < p) (hp : ∃ j : ℤ, p * β = 2 * Real.pi * j) :
    kub L e t U β p l l = ∑ i, ∑ j, (muw L e t U β l i j : ℂ) * ((quo β (en L t U j - en L t U i) : ℂ)
      * ((((en L t U j - en L t U i : ℝ) : ℂ) ^ 2 + Complex.I * p * ((en L t U j - en L t U i : ℝ) : ℂ))
        / (((en L t U j - en L t U i : ℝ) : ℂ) ^ 2 + (p : ℂ) ^ 2))) := by
  have h := int_corr (L := L) e t U β l (u := fun τ => Complex.exp (Complex.I * p * τ)) (by fun_prop)
  simp only [int_cexp hp0 hp] at h
  rw [kub]
  exact h

/-- A sum that changes its sign with the frequency is zero. -/
theorem odd_zero (e t U β : ℝ) (l : Fin 2) (f : ℝ → ℂ) (hf : ∀ x, f (-x) = -f x) :
    ∑ i, ∑ j, ((quo β (en L t U j - en L t U i) * muw L e t U β l i j : ℝ) : ℂ) * f (en L t U j - en L t U i) = 0 := by
  have h : ∀ i j : Conf (Site L), quo β (en L t U j - en L t U i) * muw L e t U β l i j
      = quo β (en L t U i - en L t U j) * muw L e t U β l j i := fun i j => by
    have h1 := quo_symm β (en L t U i) (en L t U j)
    unfold muw
    rw [amp_symm e t U l j i]
    linear_combination (amp L e t U l i j / ((L : ℝ) ^ 2 * Zs L t U β)) * h1
  have h2 : ∑ i, ∑ j, ((quo β (en L t U j - en L t U i) * muw L e t U β l i j : ℝ) : ℂ) * f (en L t U j - en L t U i)
      = -∑ i, ∑ j, ((quo β (en L t U j - en L t U i) * muw L e t U β l i j : ℝ) : ℂ) * f (en L t U j - en L t U i) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [h j i, show en L t U i - en L t U j = -(en L t U j - en L t U i) by ring, hf]; ring
  exact self_eq_neg.1 h2

/-- **The weights are the real part of the conductivity**: `σ_{ll}(p) = (1/π) ∫ p/(ω² + p²) A(dω)`. -/
theorem kubo_real (e t U : ℝ) {β p : ℝ} (l : Fin 2) (hp0 : 0 < p) (hp : ∃ j : ℤ, p * β = 2 * Real.pi * j) :
    sigma L e t U β p l l = 1 / (Real.pi : ℂ) * reSig L e t U β l fun ω => ((p / (ω ^ 2 + p ^ 2) : ℝ) : ℂ) := by
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set T := ∑ i, ∑ j, ((quo β (en L t U j - en L t U i) * muw L e t U β l i j : ℝ) : ℂ)
    * (((p / ((en L t U j - en L t U i) ^ 2 + p ^ 2) : ℝ)) : ℂ) with hT
  have h0 : ∑ i, ∑ j, ((quo β (en L t U j - en L t U i) * muw L e t U β l i j : ℝ) : ℂ)
      * ((((en L t U j - en L t U i) / ((en L t U j - en L t U i) ^ 2 + p ^ 2) : ℝ)) : ℂ) = 0 :=
    odd_zero (L := L) e t U β l (fun ω => ((ω / (ω ^ 2 + p ^ 2) : ℝ) : ℂ)) (fun x => by rw [neg_sq, neg_div, Complex.ofReal_neg])
  have h1 : kub L e t U β p l l - kub L e t U β 0 l l = -(p : ℂ) * T := by
    have h2 : kub L e t U β p l l - kub L e t U β 0 l l = -(p : ℂ) * T
        + Complex.I * p * ∑ i, ∑ j, ((quo β (en L t U j - en L t U i) * muw L e t U β l i j : ℝ) : ℂ)
          * ((((en L t U j - en L t U i) / ((en L t U j - en L t U i) ^ 2 + p ^ 2) : ℝ)) : ℂ) := by
      rw [kub_freq e t U l hp0 hp, kub_zero, hT, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      generalize en L t U j - en L t U i = ω
      generalize muw L e t U β l i j = m
      generalize quo β ω = q
      have hn : (ω : ℂ) ^ 2 + (p : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : ω ^ 2 + p ^ 2 ≠ 0)
      have hv := mul_inv_cancel₀ hn
      push_cast
      simp only [div_eq_mul_inv]
      linear_combination ((m : ℂ) * q) * hv
    rw [h2, h0, mul_zero, add_zero]
  have h3 : sigma L e t U β p l l = -((2 / (3 * √3) : ℝ) : ℂ) * (1 / p) * ((kub L e t U β p l l - kub L e t U β 0 l l) + stat L e t U β l) := by
    rw [sigma, stat]; ring
  have h6 : reSig L e t U β l (fun ω => ((p / (ω ^ 2 + p ^ 2) : ℝ) : ℂ))
      = ((2 * Real.pi / (3 * √3) : ℝ) : ℂ) * (-stat L e t U β l * ((p / ((0 : ℝ) ^ 2 + p ^ 2) : ℝ) : ℂ) + T) := rfl
  have h4 : ((p / ((0 : ℝ) ^ 2 + p ^ 2) : ℝ) : ℂ) = (p : ℂ)⁻¹ := by
    rw [show (0 : ℝ) ^ 2 + p ^ 2 = p * p by ring, div_mul_cancel_left₀ hp0.ne', Complex.ofReal_inv]
  have h5 : ((2 * Real.pi / (3 * √3) : ℝ) : ℂ) = Real.pi * ((2 / (3 * √3) : ℝ) : ℂ) := by push_cast; ring
  rw [h3, h1, h6, h4, h5]
  generalize ((2 / (3 * √3) : ℝ) : ℂ) = a
  generalize stat L e t U β l = S
  have k1 := inv_mul_cancel₀ hpc
  have k2 := inv_mul_cancel₀ hπ
  simp only [one_div]
  linear_combination a * T * k1 - a * (T - S * (p : ℂ)⁻¹) * k2

/-! ### The bound for the weight -/

theorem stat_bound (hL : 2 ≤ L) {e t U κ β : ℝ} (ht : 0 < t) (hκ : 0 ≤ κ) (hβ : 0 < β) (hU : (1 + √2) * (3 * t * Real.exp κ) < U / 2)
    (l : Fin 2) : ‖stat L e t U β l‖ ≤ 108 * e ^ 2 * t ^ 2 * Cw U (3 * t * Real.exp κ) ^ 2 * (L * Real.exp (-(2 * κ * (L - 1))))
      / (Dl U (3 * t * Real.exp κ) * (1 - Real.exp (-Dl U (3 * t * Real.exp κ) * β)) ^ 2) := by
  obtain ⟨d0, _⟩ := Dl_facts (by positivity : 0 < 3 * t * Real.exp κ) hU
  have L0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have h1 : stat L e t U β l = -(1 / (L : ℂ) ^ 2 * ((e : ℂ) ^ 2 * Q (L := L) t U β (fun b => ((del b.2 l : ℝ) : ℂ)) (fun b => ((del b.2 l : ℝ) : ℂ)))) := by
    have h2 : kub L e t U β 0 l l = 1 / (L : ℂ) ^ 2 * ∫ τ in (0 : ℝ)..β, corr (ham L t U) β τ (curJ L e t l) (curJ L e t l) := by
      rw [kub]; simp
    rw [stat, h2, static_eq]; ring
  have h2 := static_bound hL ht hκ hβ hU l l
  rw [h1, norm_neg, norm_mul, norm_mul, norm_div, norm_one, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (sq_nonneg e)) (by positivity)).trans ?_
  have X0 := Real.exp_pos (-(2 * κ * ((L : ℝ) - 1)))
  generalize Real.exp (-(2 * κ * ((L : ℝ) - 1))) = X at *
  have k1 : Real.exp (-Dl U (3 * t * Real.exp κ) * β) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have nk0 : 0 < (1 - Real.exp (-Dl U (3 * t * Real.exp κ) * β)) ^ 2 := pow_pos (by linarith) 2
  generalize (1 - Real.exp (-Dl U (3 * t * Real.exp κ) * β)) ^ 2 = nk at *
  generalize Dl U (3 * t * Real.exp κ) = d at *
  generalize Cw U (3 * t * Real.exp κ) = C at *
  have e1 : 1 / (L : ℝ) ^ 2 * (e ^ 2 * (60 * t ^ 2 * (L : ℝ) ^ 3 * X * C ^ 2 / (d * nk))) = 60 * e ^ 2 * t ^ 2 * C ^ 2 * (L * X) / (d * nk) := by
    have k := inv_mul_cancel₀ (pow_ne_zero 2 L0.ne')
    simp only [one_div, div_eq_mul_inv]
    linear_combination (60 * e ^ 2 * t ^ 2 * C ^ 2 * (L * X) * (d * nk)⁻¹) * k
  rw [e1]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have : 0 ≤ e ^ 2 * t ^ 2 * C ^ 2 * (L * X) := by positivity
  linarith

/-- The atoms with `|ω| ≤ ε`. -/
theorem atoms_bound (hL : 2 ≤ L) {e t U β ε : ℝ} (ht : 0 < t) (hβ : 0 < β) (hU : (1 + √2) * (3 * t) < U / 2) (l : Fin 2) :
    (∑ i, ∑ j, if |en L t U j - en L t U i| ≤ ε then quo β (en L t U j - en L t U i) * muw L e t U β l i j else 0)
      ≤ 96 * e ^ 2 * t ^ 2 * Cw U (3 * t) ^ 2 * (β * Real.exp (-(β * (Dl U (3 * t) - ε / 2)))) / (1 - Real.exp (-Dl U (3 * t) * β)) ^ 2 := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set M := ∑ i, ∑ j, muw L e t U β l i j * Real.exp (-(β / 2 * (en L t U j - en L t U i))) with hM
  have h1 : (∑ i, ∑ j, if |en L t U j - en L t U i| ≤ ε then quo β (en L t U j - en L t U i) * muw L e t U β l i j else 0)
      ≤ β * Real.exp (β * ε / 2) * M := by
    rw [hM, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have m0 := muw_nonneg (L := L) e t U β l i j
    split_ifs with h
    · refine (mul_le_mul_of_nonneg_right (quo_le hβ.le h) m0).trans (le_of_eq (by ring))
    · positivity
  have h2 : ((M : ℝ) : ℂ) = 1 / (L : ℂ) ^ 2 * corr (ham L t U) β (β / 2) (curJ L e t l) (curJ L e t l) := by
    rw [corr_spectral, hM]; simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  have h3 : M ≤ 1 / (L : ℝ) ^ 2 * (24 * e ^ 2 * t ^ 2 * L ^ 2 * (Cw U (3 * t) * gw (Dl U (3 * t)) β (β / 2)) ^ 2) := by
    have h4 : ‖((M : ℝ) : ℂ)‖ = 1 / (L : ℝ) ^ 2 * ‖corr (ham L t U) β (β / 2) (curJ L e t l) (curJ L e t l)‖ := by
      rw [h2, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
    rw [Complex.norm_real, Real.norm_eq_abs] at h4
    refine (le_abs_self M).trans (h4.le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    exact corr_bound hL ht hβ ⟨by positivity, by linarith⟩ hU l l
  refine h1.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_))
  have g : gw (Dl U (3 * t)) β (β / 2) ^ 2 = 4 * Real.exp (-(β * Dl U (3 * t))) / (1 - Real.exp (-Dl U (3 * t) * β)) ^ 2 := by
    rw [gw, show β - β / 2 = β / 2 by ring, div_pow, ← two_mul, mul_pow, ← Real.exp_nat_mul]
    congr 2
    · norm_num
    · congr 1; push_cast; ring
  have x : Real.exp (-(β * (Dl U (3 * t) - ε / 2))) = Real.exp (β * ε / 2) * Real.exp (-(β * Dl U (3 * t))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [mul_pow, g, x]
  generalize Real.exp (β * ε / 2) = E1
  generalize Real.exp (-(β * Dl U (3 * t))) = E2
  generalize (1 - Real.exp (-Dl U (3 * t) * β)) ^ 2 = N
  generalize Cw U (3 * t) = C
  have k := inv_mul_cancel₀ (pow_ne_zero 2 L0.ne')
  simp only [one_div, div_eq_mul_inv]
  linear_combination (96 * e ^ 2 * t ^ 2 * C ^ 2 * (β * (E1 * E2)) * N⁻¹) * k

/-- **Theorem 2 (d)**, inequality (5.2) of the paper, on the finite torus. -/
theorem weight_bound (hL : 2 ≤ L) {e t U κ β ε : ℝ} (ht : 0 < t) (hκ : 0 ≤ κ) (hβ : 0 < β) (hU : (1 + √2) * (3 * t * Real.exp κ) < U / 2)
    (l : Fin 2) : wgt L e t U β l ε ≤ 2 * Real.pi / (3 * √3)
      * (108 * e ^ 2 * t ^ 2 * Cw U (3 * t * Real.exp κ) ^ 2 * (L * Real.exp (-(2 * κ * (L - 1))))
          / (Dl U (3 * t * Real.exp κ) * (1 - Real.exp (-Dl U (3 * t * Real.exp κ) * β)) ^ 2)
        + 288 * e ^ 2 * t ^ 2 * Cw U (3 * t) ^ 2 * (β * Real.exp (-(β * (Dl U (3 * t) - ε / 2)))) / (1 - Real.exp (-Dl U (3 * t) * β)) ^ 2) := by
  have hU0 : (1 + √2) * (3 * t) < U / 2 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp hκ)) (by positivity)) hU
  unfold wgt
  refine mul_le_mul_of_nonneg_left (add_le_add (stat_bound hL ht hκ hβ hU l) ((atoms_bound hL ht hβ hU0 l).trans ?_)) (by positivity)
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have : 0 ≤ e ^ 2 * t ^ 2 * Cw U (3 * t) ^ 2 * (β * Real.exp (-(β * (Dl U (3 * t) - ε / 2)))) := by positivity
  linarith

/-- **Theorem 2 (d) for large tori**: at most a constant times `β e^{-β(Δ - ε/2)}`. -/
theorem weight_volume {e t U β ε : ℝ} (ht : 0 < t) (hU : 6 * (1 + √2) * t < U) (hβ : 0 < β) (l : Fin 2) :
    ∀ η > 0, ∃ L0, ∀ L ≥ L0, ∀ [NeZero L], wgt L e t U β l ε ≤ 2 * Real.pi / (3 * √3)
      * (288 * e ^ 2 * t ^ 2 * Cw U (3 * t) ^ 2 * (β * Real.exp (-(β * (Dl U (3 * t) - ε / 2)))) / (1 - Real.exp (-Dl U (3 * t) * β)) ^ 2) + η := by
  intro η hη
  obtain ⟨κ, hκ, hUκ⟩ := exists_kappa hU
  obtain ⟨c, hc⟩ : ∃ c : ℝ, 2 * Real.pi / (3 * √3) = c := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, 108 * e ^ 2 * t ^ 2 * Cw U (3 * t * Real.exp κ) ^ 2
    / (Dl U (3 * t * Real.exp κ) * (1 - Real.exp (-Dl U (3 * t * Real.exp κ) * β)) ^ 2) = b := ⟨_, rfl⟩
  have lim : Tendsto (fun L : ℕ => c * b * Real.exp (2 * κ) * (1 / (2 * κ)) * ((2 * κ * (L : ℝ)) ^ 1 * Real.exp (-(2 * κ * (L : ℝ))))) atTop (𝓝 0) := by
    have := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
      (by positivity : 0 < 2 * κ))).const_mul (c * b * Real.exp (2 * κ) * (1 / (2 * κ)))
    rw [mul_zero] at this
    exact this
  obtain ⟨L0, h0⟩ := eventually_atTop.1 (lim.eventually (ge_mem_nhds hη))
  refine ⟨max L0 2, fun L hL _ => ?_⟩
  have h1 : c * b * Real.exp (2 * κ) * (1 / (2 * κ)) * ((2 * κ * (L : ℝ)) ^ 1 * Real.exp (-(2 * κ * (L : ℝ)))) ≤ η :=
    h0 L ((le_max_left _ _).trans hL)
  have h2 := weight_bound (e := e) (ε := ε) ((le_max_right _ _).trans hL) ht hκ.le hβ hUκ l
  have e1 : c * (108 * e ^ 2 * t ^ 2 * Cw U (3 * t * Real.exp κ) ^ 2 * (L * Real.exp (-(2 * κ * (L - 1))))
      / (Dl U (3 * t * Real.exp κ) * (1 - Real.exp (-Dl U (3 * t * Real.exp κ) * β)) ^ 2))
      = c * b * Real.exp (2 * κ) * (1 / (2 * κ)) * ((2 * κ * (L : ℝ)) ^ 1 * Real.exp (-(2 * κ * (L : ℝ)))) := by
    rw [show -(2 * κ * ((L : ℝ) - 1)) = 2 * κ + -(2 * κ * L) by ring, Real.exp_add, ← hb]
    have hk : κ ≠ 0 := hκ.ne'
    generalize Real.exp (2 * κ) = z1
    generalize Real.exp (-(2 * κ * (L : ℝ))) = z2
    generalize Dl U (3 * t * Real.exp κ) * (1 - Real.exp (-Dl U (3 * t * Real.exp κ) * β)) ^ 2 = z3
    have : 1 / (2 * κ) * (2 * κ * (L : ℝ)) = L := by field_simp
    linear_combination (-(c * (108 * e ^ 2 * t ^ 2 * Cw U (3 * t * Real.exp κ) ^ 2 / z3) * z1 * z2)) * this
  rw [hc, mul_add, e1] at h2
  rw [hc]
  linarith

/-- **Theorem 2 (c) for the infinite system**: the frequencies `|ω| ≤ ε < 2Δ`, a Drude peak at `ω = 0` included, have no weight if first the
torus and then the inverse temperature goes to infinity. -/
theorem no_weight {e t U ε : ℝ} (ht : 0 < t) (hU : 6 * (1 + √2) * t < U) (hε : ε < 2 * Dl U (3 * t)) (l : Fin 2) :
    ∀ η > 0, ∃ β0, ∀ β ≥ β0, ∃ L0, ∀ L ≥ L0, ∀ [NeZero L], wgt L e t U β l ε ≤ η := by
  intro η hη
  obtain ⟨d0, _⟩ := Dl_facts (by positivity : 0 < 3 * t) (show (1 + √2) * (3 * t) < U / 2 by linarith)
  have c0 : 0 < Dl U (3 * t) - ε / 2 := by linarith
  have l1 : Tendsto (fun β : ℝ => β * Real.exp (-(β * (Dl U (3 * t) - ε / 2)))) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.atTop_mul_const c0)).const_mul (1 / (Dl U (3 * t) - ε / 2))
    rw [mul_zero] at h
    refine h.congr fun β => ?_
    simp only [Function.comp, id, pow_one]
    linear_combination (β * Real.exp (-(β * (Dl U (3 * t) - ε / 2)))) * one_div_mul_cancel c0.ne'
  have l2 : Tendsto (fun β : ℝ => (1 - Real.exp (-Dl U (3 * t) * β)) ^ 2) atTop (𝓝 1) := by
    have h := ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 d0))).const_sub 1).pow 2
    simpa using h
  have l3 := ((l1.const_mul (288 * e ^ 2 * t ^ 2 * Cw U (3 * t) ^ 2)).div l2 one_ne_zero).const_mul (2 * Real.pi / (3 * √3))
  rw [mul_zero, zero_div, mul_zero] at l3
  obtain ⟨β0, h0⟩ := eventually_atTop.1 (l3.eventually (ge_mem_nhds (half_pos hη)))
  refine ⟨max β0 1, fun β hβ => ?_⟩
  obtain ⟨L0, h1⟩ := weight_volume (e := e) (ε := ε) ht hU (lt_of_lt_of_le one_pos ((le_max_right β0 1).trans hβ)) l (η / 2) (half_pos hη)
  refine ⟨L0, fun L hL _ => (h1 L hL).trans ?_⟩
  have h2 : 2 * Real.pi / (3 * √3) * (288 * e ^ 2 * t ^ 2 * Cw U (3 * t) ^ 2 * (β * Real.exp (-(β * (Dl U (3 * t) - ε / 2))))
      / (1 - Real.exp (-Dl U (3 * t) * β)) ^ 2) ≤ η / 2 := h0 β ((le_max_left _ _).trans hβ)
  linarith

end ZeroConductivity
