/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoChargedOrder.GroundState
import NoChargedOrder.Pure

/-!
# Complements

* `groups_gen`, `ground_vanish`: Theorem 2.1 with the number `r` that takes the number `m` of pairs of a ground state into account;
* `groups_zeros`: the zeros of `∑_k m_k s^k / (k!)²` are real and negative;
* `decay`: exponential decay of the pair correlation implies exponential decay of all correlations that carry charge or flip spins (Corollary 2.5);
* `form_factor`: the inequality for pairs with a form factor, with its constant (equation (2.2) of the paper).
-/

open Matrix Finset Filter Topology
open scoped ComplexConjugate ComplexOrder Nat Matrix.Norms.L2Operator

namespace NoChargedOrder

variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

section
variable {ρ : Matrix (Conf Λ) (Conf Λ) ℂ} (h : PairState ρ)
include h

/-- Theorem 2.1 for every `r` such that at most `r` pairs can be moved. -/
theorem groups_gen (f g : Λ → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (r : ℕ) (hr0 : 0 < r) (hcard : r ≤ Fintype.card Λ)
    (hv : ∀ k, r < k → avg ρ (Cr g ^ k * An f ^ k) = 0) (k : ℕ) :
    (avg ρ (Cr g ^ k * An f ^ k)).re ≤ k ! * (∏ j ∈ range k, (1 - (j : ℝ) / r)) * (avg ρ (Cr g * An f)).re ^ k := by
  have z : ∀ x, (0 : ℝ) ≤ (0 : Λ → ℝ) x := fun _ => le_rfl
  rcases Nat.lt_or_ge r k with hk | hk
  · have h1 : ∏ j ∈ range k, (1 - (j : ℝ) / r) = 0 := prod_eq_zero (mem_range.2 hk) (by rw [div_self (by positivity), sub_self])
    rw [hv k hk, h1]; simp
  · have hn : ∀ i j i' j', r < j + j' → i + i' = j + j' → avg ρ (four g 0 0 f i j i' j') = 0 := by
      intro i j i' j' h1 h2
      rw [four, An_zero, Cr_zero]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rcases Nat.eq_zero_or_pos i' with rfl | hi'
        · have : i = j' := by omega
          subst this
          simp only [pow_zero, mul_one]
          exact hv i (by omega)
        · rw [zero_pow hi'.ne', mul_zero, zero_mul, avg_zero]
      · rw [zero_pow hj.ne', mul_zero, zero_mul, zero_mul, avg_zero]
    have h1 := coeff_bound h g 0 0 f hg z z hf r hn k
    have h2 := tm_le h g 0 0 f hg z z hf k 0 0 k (by omega) (by omega) (by omega) (by omega)
    rw [zero_add] at h2
    have h3 : (R ρ g 0 0 f).coeff 1 = (avg ρ (Cr g * An f)).re := by
      rw [R_one h.cons, An_zero, Cr_zero]; simp [avg_zero]
    rw [h3] at h1
    have h4 : tm ρ g 0 0 f k 0 0 k = (k ! : ℝ)⁻¹ * (k ! : ℝ)⁻¹ * (avg ρ (Cr g ^ k * An f ^ k)).re := by simp [tm, four]
    rw [h4] at h2
    have h5 := h2.trans h1
    set m := (avg ρ (Cr g ^ k * An f ^ k)).re
    set m1 := (avg ρ (Cr g * An f)).re
    have hk0 : (0 : ℝ) < k ! := by positivity
    have hrr : (0 : ℝ) < r := by positivity
    calc m = (k ! : ℝ) * k ! * ((k ! : ℝ)⁻¹ * (k ! : ℝ)⁻¹ * m) := by field_simp
      _ ≤ (k ! : ℝ) * k ! * ((r.choose k : ℝ) * (m1 / r) ^ k) := by gcongr
      _ = (k ! : ℝ) * ((r.choose k : ℝ) * k !) * (m1 / r) ^ k := by ring
      _ = _ := by rw [choose_prod r k hr0 hk, div_pow]; field_simp

/-- All zeros of `∑_k m_k s^k / (k!)²`, `m_k = ⟨(Q*)^k P^k⟩`, are real and negative. -/
theorem groups_zeros (f g : Λ → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (s : ℂ)
    (hs : ∑ k ∈ range (Fintype.card Λ + 2), avg ρ (Cr g ^ k * An f ^ k) * s ^ k / ((k ! : ℂ) ^ 2) = 0) : s.im = 0 ∧ s.re < 0 := by
  have z : ∀ x, (0 : ℝ) ≤ (0 : Λ → ℝ) x := fun _ => le_rfl
  have e : Polynomial.aeval s (R ρ g 0 0 f) = ∑ k ∈ range (Fintype.card Λ + 2), avg ρ (Cr g ^ k * An f ^ k) * s ^ k / ((k ! : ℂ) ^ 2) := by
    simp only [R, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    refine sum_congr rfl fun i hi => ?_
    have t0 : ∀ j i' j', (j ≠ 0 ∨ i' ≠ 0 ∨ i ≠ j') → tm ρ g 0 0 f i j i' j' = 0 := by
      intro j i' j' h1
      by_cases hj : j = 0
      · by_cases hi' : i' = 0
        · exact tm_unbalanced h.cons g 0 0 f i j i' j' (by subst hj hi'; simpa using h1)
        · rw [tm, four, Cr_zero, zero_pow hi', mul_zero, zero_mul, avg_zero]; simp
      · rw [tm, four, An_zero, zero_pow hj, mul_zero, zero_mul, zero_mul, avg_zero]; simp
    rw [sum_eq_single 0, sum_eq_single 0, sum_eq_single i]
    · have e2 := (((NN.Cr g hg).pow i).mul ((NN.An f hf).pow i)).ofReal h
      have e3 : four g 0 0 f i 0 0 i = Cr g ^ i * An f ^ i := by simp [four]
      rw [tm, e3]
      conv_rhs => rw [e2]
      simp only [Complex.coe_algebraMap, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one,
        zero_add]
      have : (i ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
      field_simp
      try ring
    · intro j' _ hj'; rw [t0 0 0 j' (Or.inr (Or.inr (Ne.symm hj')))]; simp
    · intro hi2; exact absurd hi hi2
    · intro i' _ hi'; exact sum_eq_zero fun j' _ => by rw [t0 0 i' j' (Or.inr (Or.inl hi'))]; simp
    · intro h2; simp at h2
    · intro j _ hj; exact sum_eq_zero fun i' _ => sum_eq_zero fun j' _ => by rw [t0 j i' j' (Or.inl hj)]; simp
    · intro h2; simp at h2
  have h1 : s ∉ Complex.slitPlane := fun h2 => R_ne h g 0 0 f hg z z hf s h2 (by rw [e, hs])
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h1
  refine ⟨h1.2, lt_of_le_of_ne h1.1 fun h2 => ?_⟩
  have h3 : s = 0 := Complex.ext h2 h1.2
  rw [h3] at e hs
  rw [hs, ← map_zero (algebraMap ℝ ℂ), Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval, ← Polynomial.coeff_zero_eq_eval_zero, R_zero h, map_one] at e
  exact one_ne_zero e

/-- **Corollary 2.5**, decay: let `d` be any function of two sites (a distance), `G(y,x) ≤ a e^{-d(x,y)/ξ}`, and let the sites of the two regions have `d ≥ D`.  Then the correlation of operators that remove
`p` up and `q` down electrons is at most a constant times `e^{-((|p|+|q|)/2) D/ξ}`. -/
theorem decay (d : Λ → Λ → ℝ) (a ξ : ℝ) (ha : 0 ≤ a) (hξ : 0 < ξ) (hG : ∀ x y, G ρ y x ≤ a * Real.exp (-(d x y / ξ))) (r : ℕ) (R₁ R₂ : Finset Λ)
    (hR : Disjoint R₁ R₂) (r₁ : R₁.card ≤ r) (r₂ : R₂.card ≤ r) (D : ℝ) (hD : ∀ x ∈ R₁, ∀ y ∈ R₂, D ≤ d x y) (p q : ℤ) (O₁ O₂ : Matrix (Conf Λ) (Conf Λ) ℂ)
    (h₁ : O₁ ∈ LocalAlg R₁) (h₂ : O₂ ∈ LocalAlg R₂) (t₁ : HasType O₁ p q) (t₂ : HasType O₂ p q) :
    ‖avg ρ (O₂ᴴ * O₁)‖ ≤ Cst r * ‖O₁‖ * ‖O₂‖ * (Real.sqrt a ^ (p.natAbs + q.natAbs) * Real.exp (-(((p.natAbs + q.natAbs : ℕ) : ℝ) / 2 * (D / ξ)))) := by
  have h3 := local_operators h r R₁ R₂ hR r₁ r₂ p q O₁ O₂ h₁ h₂ t₁ t₂ (a * Real.exp (-(D / ξ))) (by positivity) (fun x hx y hy => (hG x y).trans (by
    have := hD x hx y hy
    gcongr))
  refine h3.trans (le_of_eq ?_)
  have e : Real.sqrt (Real.exp (-(D / ξ))) = Real.exp (-(D / ξ) / 2) := by
    rw [← Real.exp_half]
  rw [Real.sqrt_mul ha, mul_pow, e, ← Real.exp_nat_mul]
  congr 3
  ring

/-- **Pairs with a form factor** (equation (2.2)): for `O_x = ∑_δ shape(δ) c_{s_δ(x)↓} c_{x↑}` with injective maps `s_δ` (translations of a periodic lattice)
`∑_{x,y} |⟨O_y* O_x⟩| ≤ (∑_δ |shape(δ)|)² ∑_{x,y} G(y,x)`. -/
theorem form_factor (ι : Type) [Fintype ι] (shape : ι → ℂ) (s : ι → Λ → Λ) (hs : ∀ i, Function.Injective (s i)) :
    ∑ x, ∑ y, ‖avg ρ ((∑ i, shape i • (cE (s i y) .dn * cE y .up))ᴴ * ∑ i, shape i • (cE (s i x) .dn * cE x .up))‖
      ≤ (∑ i, ‖shape i‖) ^ 2 * ∑ x, ∑ y, G ρ y x := by
  have g0 := G_nonneg h
  have one : ∀ x y, ‖avg ρ ((∑ i, shape i • (cE (s i y) .dn * cE y .up))ᴴ * ∑ i, shape i • (cE (s i x) .dn * cE x .up))‖
      ≤ ∑ i, ∑ j, ‖shape i‖ * ‖shape j‖ * ((G ρ y x + G ρ (s i y) (s j x)) / 2) := by
    intro x y
    rw [conjTranspose_sum, sum_mul_sum, avg_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [avg_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [conjTranspose_smul, smul_mul_smul_comm, avg_smul, norm_mul, norm_mul, norm_star]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := electron_pair h y (s i y) (s j x) x
    have e : (cE (s i y) .dn * cE y .up)ᴴ * (cE (s j x) .dn * cE x .up) = (cE y .up)ᴴ * (cE (s i y) .dn)ᴴ * cE (s j x) .dn * cE x .up := by
      rw [conjTranspose_mul]; simp only [mul_assoc]
    rw [e]
    have a := g0 y x
    have c := g0 (s i y) (s j x)
    refine le_of_sq_le_sq (h1.trans ?_) (by positivity)
    nlinarith [sq_nonneg (G ρ y x - G ρ (s i y) (s j x))]
  have sh : ∀ i j, ∑ x, ∑ y, G ρ (s i y) (s j x) = ∑ x, ∑ y, G ρ y x := fun i j => by
    have b1 := Finite.injective_iff_bijective.1 (hs i)
    have b2 := Finite.injective_iff_bijective.1 (hs j)
    rw [← b2.sum_comp fun x => ∑ y, G ρ y x]
    exact sum_congr rfl fun x _ => b1.sum_comp fun y => G ρ y (s j x)
  calc _ ≤ ∑ x, ∑ y, ∑ i, ∑ j, ‖shape i‖ * ‖shape j‖ * ((G ρ y x + G ρ (s i y) (s j x)) / 2) := sum_le_sum fun x _ => sum_le_sum fun y _ => one x y
    _ = ∑ i, ∑ j, ‖shape i‖ * ‖shape j‖ * ∑ x, ∑ y, ((G ρ y x + G ρ (s i y) (s j x)) / 2) := by
        simp only [mul_sum]
        have c1 : ∀ x, ∑ y, ∑ i, ∑ j, ‖shape i‖ * ‖shape j‖ * ((G ρ y x + G ρ (s i y) (s j x)) / 2)
            = ∑ i, ∑ j, ∑ y, ‖shape i‖ * ‖shape j‖ * ((G ρ y x + G ρ (s i y) (s j x)) / 2) := fun x => by
          rw [sum_comm]; exact sum_congr rfl fun i _ => sum_comm
        simp only [c1]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_comm
    _ = ∑ i, ∑ j, ‖shape i‖ * ‖shape j‖ * ∑ x, ∑ y, G ρ y x := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        congr 1
        simp only [← sum_div, sum_add_distrib, sh]
        ring
    _ = _ := by rw [sq, sum_mul_sum, sum_mul]; exact sum_congr rfl fun i _ => by rw [sum_mul]

end

/-! ### At most `m` pairs can be removed from a state with `m` pairs -/

theorem An_type (f : Λ → ℝ) (k : ℕ) : Nop .up * An f ^ k = An f ^ k * Nop .up - (k : ℂ) • An f ^ k := by
  have h1 : Nop .up * An f = An f * Nop .up - An f := by
    have h2 : HasType (An f) 1 1 := by rw [An_eq]; exact HasType.sum _ _ fun x => (type_b x).smul _
    have := h2.1
    rw [sub_eq_iff_eq_add] at this
    rw [this]; simp only [Int.cast_one, neg_smul, one_smul]; abel
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, sub_mul, mul_assoc, h1, smul_mul_assoc, mul_sub, ← mul_assoc]
    push_cast
    rw [add_smul, one_smul]; abel

theorem An_kills (f : Λ → ℝ) (m k : ℕ) (hk : m < k) (Ω : Conf Λ → ℂ) (hΩ : Nop .up *ᵥ Ω = (m : ℂ) • Ω) : An f ^ k *ᵥ Ω = 0 := by
  have h1 : Nop .up *ᵥ (An f ^ k *ᵥ Ω) = ((m : ℂ) - k) • (An f ^ k *ᵥ Ω) := by
    rw [mulVec_mulVec, An_type, sub_mulVec, ← mulVec_mulVec, hΩ, mulVec_smul, smul_mulVec, sub_smul]
  ext S
  have h2 := congrFun h1 S
  rw [Nop_eq, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h2
  have h3 : ((S.1.card : ℂ) - ((m : ℂ) - k)) * (An f ^ k *ᵥ Ω) S = 0 := by rw [sub_mul]; exact sub_eq_zero.2 h2
  refine (mul_eq_zero.1 h3).resolve_left fun h4 => ?_
  have h5 : ((S.1.card + k : ℕ) : ℂ) = (m : ℂ) := by push_cast; linear_combination h4
  have : S.1.card + k = m := by exact_mod_cast h5
  omega

theorem ground_vanish {A : Matrix Λ Λ ℂ} {U : Λ → ℝ} {J : Λ → Λ → ℝ} (h : Attractive A U J) (m : ℕ) (hm : m ≤ Fintype.card Λ) (ρ : Matrix (Conf Λ) (Conf Λ) ℂ)
    (hρ : Tendsto (fun T => gsN T m A U J) atTop (𝓝 ρ)) (f : Λ → ℝ) (Z : Matrix (Conf Λ) (Conf Λ) ℂ) (k : ℕ) (hk : m < k) : avg ρ (Z * An f ^ k) = 0 := by
  obtain ⟨Ω, E, _, _, hN, _, hl, _⟩ := ground_state h m hm
  have e : ρ = vecMulVec Ω (star Ω) := tendsto_nhds_unique hρ hl
  rw [avg, e, trace_mul_comm, mul_assoc, mul_vecMulVec, An_kills f m k hk Ω hN, zero_vecMulVec, mul_zero, trace_zero, zero_div]

end NoChargedOrder
