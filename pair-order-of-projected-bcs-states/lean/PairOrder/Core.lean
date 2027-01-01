import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Long-range pair order: the operator core

`T` is any bounded operator (the creator of one pair, summed over the lattice), `v` any vector (the vacuum).
`pairState T v k = T ^ k v / k!` is the state with `k` pairs, `weight T v k` its squared norm.
No orthogonality and no sign condition is used anywhere in this file.
-/

open Finset

namespace PairOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The state with `k` pairs, `T ^ k v / k!`. -/
noncomputable def pairState (T : H →L[ℂ] H) (v : H) (k : ℕ) : H :=
  ((k.factorial : ℝ)⁻¹) • (T ^ k) v

/-- The squared norm of the state with `k` pairs. -/
noncomputable def weight (T : H →L[ℂ] H) (v : H) (k : ℕ) : ℝ := ‖pairState T v k‖ ^ 2

/-- The expectation value of the operator `A` in the (not normalised) state `ψ`. -/
noncomputable def mean (A : H →L[ℂ] H) (ψ : H) : ℝ := (inner ℂ ψ (A ψ)).re / ‖ψ‖ ^ 2

/-- The number `k ^ 2 W_k / W_(k-1)`. -/
noncomputable def gain (T : H →L[ℂ] H) (v : H) (k : ℕ) : ℝ :=
  (k : ℝ) ^ 2 * (weight T v k / weight T v (k - 1))

theorem pairState_zero (T : H →L[ℂ] H) (v : H) : pairState T v 0 = v := by
  simp [pairState]

theorem apply_pairState (T : H →L[ℂ] H) (v : H) (k : ℕ) :
    T (pairState T v k) = ((k : ℝ) + 1) • pairState T v (k + 1) := by
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h1 : T (pairState T v k) = ((k.factorial : ℝ)⁻¹) • (T ^ (k + 1)) v := by
    unfold pairState
    rw [pow_succ', ContinuousLinearMap.mul_apply]
    exact (T.restrictScalars ℝ).map_smul _ _
  rw [h1, pairState, smul_smul]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp

theorem weight_nonneg (T : H →L[ℂ] H) (v : H) (k : ℕ) : 0 ≤ weight T v k := by
  unfold weight; positivity

theorem weight_pos_iff (T : H →L[ℂ] H) (v : H) (k : ℕ) :
    0 < weight T v k ↔ pairState T v k ≠ 0 := by
  unfold weight
  constructor
  · intro h h0; simp [h0] at h
  · intro h; have := norm_pos_iff.mpr h; positivity

/-- If the state with `k + 1` pairs does not vanish, neither does the state with `k` pairs. -/
theorem weight_pos_of_succ {T : H →L[ℂ] H} {v : H} {k : ℕ} (h : 0 < weight T v (k + 1)) :
    0 < weight T v k := by
  rw [weight_pos_iff] at h ⊢
  intro h0
  have h1 := apply_pairState T v k
  rw [h0, map_zero] at h1
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  exact h ((smul_eq_zero.mp h1.symm).resolve_left hk)

theorem weight_pos_of_le {T : H →L[ℂ] H} {v : H} {j k : ℕ} (hjk : j ≤ k)
    (h : 0 < weight T v k) : 0 < weight T v j := by
  induction k, hjk using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih (weight_pos_of_succ h)

theorem normSq_apply (T : H →L[ℂ] H) (v : H) (k : ℕ) :
    ‖T (pairState T v k)‖ ^ 2 = ((k : ℝ) + 1) ^ 2 * weight T v (k + 1) := by
  rw [apply_pairState, norm_smul, mul_pow, weight, Real.norm_eq_abs, sq_abs]

section Lower

variable [CompleteSpace H]

theorem re_inner_mul_star (T : H →L[ℂ] H) (ψ : H) :
    (inner ℂ ψ ((T * star T) ψ)).re = ‖star T ψ‖ ^ 2 := by
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
    ← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem re_inner_star_mul (T : H →L[ℂ] H) (ψ : H) :
    (inner ℂ ψ ((star T * T) ψ)).re = ‖T ψ‖ ^ 2 := by
  have := re_inner_mul_star (star T) ψ
  rwa [star_star] at this

/-- **The pair order is at least the gain**: `k ^ 2 W_k / W_(k-1) ≤ ⟨T T⋆⟩_k`. -/
theorem gain_le_mean (T : H →L[ℂ] H) (v : H) (k : ℕ) :
    gain T v k ≤ mean (T * star T) (pairState T v k) := by
  unfold mean
  rw [re_inner_mul_star]
  rcases k with _ | k
  · simp only [gain, Nat.cast_zero]
    rw [zero_pow two_ne_zero, zero_mul]; positivity
  by_cases h : 0 < weight T v (k + 1)
  · have h0 := weight_pos_of_succ h
    have e1 : ((k : ℝ) + 1) * weight T v (k + 1)
        = (inner ℂ (star T (pairState T v (k + 1))) (pairState T v k)).re := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
        apply_pairState, ← Complex.coe_smul, inner_smul_right, Complex.re_ofReal_mul, weight]
      congr 1
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    have e2 : ((k : ℝ) + 1) * weight T v (k + 1)
        ≤ ‖star T (pairState T v (k + 1))‖ * ‖pairState T v k‖ := by
      rw [e1]
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have e3 : (((k : ℝ) + 1) * weight T v (k + 1)) ^ 2
        ≤ ‖star T (pairState T v (k + 1))‖ ^ 2 * weight T v k := by
      rw [weight.eq_def T v k, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) e2 2
    simp only [gain, Nat.add_sub_cancel]
    change _ ≤ _ / weight T v (k + 1)
    rw [le_div_iff₀ h, mul_assoc, div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ h0]
    push_cast
    nlinarith [e3]
  · have h0 : weight T v (k + 1) = 0 := le_antisymm (not_lt.mp h) (weight_nonneg _ _ _)
    simp only [gain, h0, zero_div, mul_zero]
    positivity

/-- The gain at `k + 1` is the pair order at `k` plus the mean of the commutator. -/
theorem gain_succ (T : H →L[ℂ] H) (v : H) (k : ℕ) :
    gain T v (k + 1) = mean (T * star T) (pairState T v k)
      + mean (star T * T - T * star T) (pairState T v k) := by
  have : gain T v (k + 1) = ‖T (pairState T v k)‖ ^ 2 / ‖pairState T v k‖ ^ 2 := by
    rw [normSq_apply]
    simp only [gain, Nat.add_sub_cancel, weight]
    push_cast
    ring
  rw [this, mean, mean, ← add_div, ContinuousLinearMap.sub_apply, inner_sub_right, Complex.sub_re,
    re_inner_star_mul]
  congr 1
  ring

theorem neg_le_mean {A : H →L[ℂ] H} {C : ℝ} (hA : ‖A‖ ≤ C) {ψ : H} (hψ : ψ ≠ 0) :
    -C ≤ mean A ψ := by
  have hp : 0 < ‖ψ‖ ^ 2 := by have := norm_pos_iff.mpr hψ; positivity
  unfold mean
  rw [le_div_iff₀ hp]
  have h1 : |(inner ℂ ψ (A ψ)).re| ≤ ‖ψ‖ * (C * ‖ψ‖) :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((A.le_opNorm ψ).trans
        (mul_le_mul_of_nonneg_right hA (norm_nonneg _))) (norm_nonneg _)))
  nlinarith [(abs_le.mp h1).1]

/-- **The gain cannot drop suddenly** when the commutator of the pair operators is bounded. -/
theorem gain_step {T : H →L[ℂ] H} {C : ℝ} (hC : ‖star T * T - T * star T‖ ≤ C) {v : H} {k : ℕ}
    (hk : 0 < weight T v k) : gain T v k - C ≤ gain T v (k + 1) := by
  rw [gain_succ]
  linarith [gain_le_mean T v k, neg_le_mean hC ((weight_pos_iff T v k).mp hk)]

theorem gain_steps {T : H →L[ℂ] H} {C : ℝ} (hC : ‖star T * T - T * star T‖ ≤ C) {v : H} {j : ℕ}
    (i : ℕ) (hk : 0 < weight T v (j + i)) : gain T v j - C * i ≤ gain T v (j + i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := weight_pos_of_succ (T := T) (v := v) (k := j + i) hk
    have h2 := gain_step hC h1
    have h3 := ih h1
    push_cast
    rw [← add_assoc]
    linarith

/-- In a window of `m` steps one ratio of weights is at least the geometric mean. -/
theorem exists_ratio {W : ℕ → ℝ} {p m : ℕ} (hm : 0 < m) (hW : ∀ i ≤ m, 0 < W (p + i)) :
    ∃ i < m, (W (p + m) / W p) ^ ((1 : ℝ) / m) ≤ W (p + i + 1) / W (p + i) := by
  by_contra hcon
  push Not at hcon
  set ρ := (W (p + m) / W p) ^ ((1 : ℝ) / m) with hρ
  have hp : 0 < W p := hW 0 (Nat.zero_le _)
  have hq : 0 < W (p + m) / W p := div_pos (hW m le_rfl) hp
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hq _
  have key : ∀ i ≤ m, 0 < i → W (p + i) < ρ ^ i * W p := by
    intro i
    induction i with
    | zero => intro _ h; exact absurd h (lt_irrefl _)
    | succ i ih =>
      intro him _
      have hi := hW i (by omega)
      have h1 : W (p + i + 1) < ρ * W (p + i) := (div_lt_iff₀ hi).mp (hcon i (by omega))
      have h2 : W (p + i) ≤ ρ ^ i * W p := by
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · subst h0; simp
        · exact (ih (by omega) h0).le
      calc W (p + (i + 1)) < ρ * W (p + i) := h1
        _ ≤ ρ * (ρ ^ i * W p) := mul_le_mul_of_nonneg_left h2 hρ0.le
        _ = ρ ^ (i + 1) * W p := by ring
  have h1 := key m le_rfl hm
  have h2 : ρ ^ m = W (p + m) / W p := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hq.le, one_div,
      inv_mul_cancel₀ (by positivity), Real.rpow_one]
  rw [h2, div_mul_cancel₀ _ hp.ne'] at h1
  exact lt_irrefl _ h1

/-- **The finite inequality.** If the commutator of the pair operators has norm at most `C`, the pair order
in the state with `k` pairs is bounded below by the growth of the weights over any window of `m` pairs. -/
theorem order_of_weights {T : H →L[ℂ] H} {C : ℝ} (hC : ‖star T * T - T * star T‖ ≤ C) {v : H}
    {k m : ℕ} (hm : 0 < m) (hmk : m ≤ k) (hk : pairState T v k ≠ 0) :
    ((k : ℝ) - m) ^ 2 * (weight T v k / weight T v (k - m)) ^ ((1 : ℝ) / m) - C * m
      ≤ mean (T * star T) (pairState T v k) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hmk
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
  have hW := (weight_pos_iff T v (p + m)).mpr hk
  obtain ⟨i, him, hi⟩ := exists_ratio (W := weight T v) (p := p) hm
    (fun i hi => weight_pos_of_le (by omega) hW)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt him
  have h1 := gain_steps hC (v := v) (j := p + i + 1) q
    (by rw [show p + i + 1 + q = p + (i + q + 1) by ring]; exact hW)
  rw [show p + i + 1 + q = p + (i + q + 1) by ring] at h1
  refine le_trans ?_ (h1.trans (gain_le_mean T v _))
  have h2 : (p : ℝ) ^ 2 * (weight T v (p + (i + q + 1)) / weight T v p) ^
      ((1 : ℝ) / ((i + q + 1 : ℕ) : ℝ)) ≤ gain T v (p + i + 1) := by
    simp only [gain, Nat.add_sub_cancel]
    refine mul_le_mul ?_ hi (Real.rpow_nonneg (div_nonneg (weight_nonneg _ _ _) (weight_nonneg _ _ _)) _)
      (by positivity)
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    push_cast
    linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have h3 : C * (q : ℝ) ≤ C * ((i + q + 1 : ℕ) : ℝ) := by
    refine mul_le_mul_of_nonneg_left ?_ hC0
    push_cast
    linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have h4 : (((p + (i + q + 1) : ℕ) : ℝ) - ((i + q + 1 : ℕ) : ℝ)) = p := by push_cast; ring
  rw [h4, Nat.add_sub_cancel]
  linarith

end Lower

section Cutting

/-- The sum of the weights with the factors `exp (h k)`, up to `N` pairs. -/
noncomputable def partition (h : ℕ → ℝ) (N : ℕ) (T : H →L[ℂ] H) (v : H) : ℝ :=
  ∑ k ∈ range (N + 1), Real.exp (h k) * weight T v k

theorem partition_pos (h : ℕ → ℝ) (N : ℕ) (T : H →L[ℂ] H) {v : H} (hv : v ≠ 0) :
    0 < partition h N T v := by
  unfold partition
  refine sum_pos' (fun k _ => mul_nonneg (Real.exp_pos _).le (weight_nonneg _ _ _)) ⟨0, by simp, ?_⟩
  refine mul_pos (Real.exp_pos _) ((weight_pos_iff _ _ _).mpr ?_)
  rwa [pairState_zero]

/-- Derivative of the state when the second pair operator is switched on. -/
theorem hasDerivAt_pairState {B X : H →L[ℂ] H} (hBX : Commute B X) (v : H) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => pairState (B + s • X) v (k + 1)) (X (pairState (B + t • X) v k)) t := by
  have hX : ∀ s : ℝ, Commute (B + s • X) X := fun s => hBX.add_left ((Commute.refl X).smul_left s)
  have step : ∀ (n : ℕ) (s : ℝ), pairState (B + s • X) v (n + 1) = ((n : ℝ) + 1)⁻¹ •
      (B (pairState (B + s • X) v n) + s • X (pairState (B + s • X) v n)) := by
    intro n s
    have h1 := apply_pairState (B + s • X) v n
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply] at h1
    rw [h1, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have main : ∀ (n : ℕ) (d : H), HasDerivAt (fun s : ℝ => pairState (B + s • X) v n) d t →
      HasDerivAt (fun s : ℝ => pairState (B + s • X) v (n + 1))
        (((n : ℝ) + 1)⁻¹ • ((B + t • X) d + X (pairState (B + t • X) v n))) t := by
    intro n d hd
    have e : (fun s : ℝ => pairState (B + s • X) v (n + 1)) = fun s : ℝ => ((n : ℝ) + 1)⁻¹ •
      (B (pairState (B + s • X) v n) + s • X (pairState (B + s • X) v n)) := funext (step n)
    rw [e]
    have h1 : HasDerivAt (fun s : ℝ => B (pairState (B + s • X) v n)) (B d) t :=
      (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd
    have h2 : HasDerivAt (fun s : ℝ => X (pairState (B + s • X) v n)) (X d) t :=
      (X.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd
    have h3 := (h1.add ((hasDerivAt_id t).smul h2)).const_smul ((n : ℝ) + 1)⁻¹
    refine h3.congr_deriv ?_
    simp only [id, one_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    congr 1
    abel
  induction k with
  | zero =>
    have h0 : HasDerivAt (fun s : ℝ => pairState (B + s • X) v 0) 0 t := by
      simp only [pairState_zero]; exact hasDerivAt_const t v
    refine (main 0 0 h0).congr_deriv ?_
    simp
  | succ k ih =>
    refine (main (k + 1) _ ih).congr_deriv ?_
    have hk : (((k + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have h1 : (B + t • X) (X (pairState (B + t • X) v k))
        = ((k : ℝ) + 1) • X (pairState (B + t • X) v (k + 1)) := by
      rw [← ContinuousLinearMap.mul_apply, (hX t).eq, ContinuousLinearMap.mul_apply, apply_pairState]
      exact (X.restrictScalars ℝ).map_smul _ _
    rw [h1, show ((k : ℝ) + 1) • X (pairState (B + t • X) v (k + 1)) + X (pairState (B + t • X) v (k + 1))
      = (((k + 1 : ℕ) : ℝ) + 1) • X (pairState (B + t • X) v (k + 1)) by
        push_cast; module, smul_smul, inv_mul_cancel₀ hk, one_smul]

/-- **Cutting pairs costs little.** For commuting pair operators and factors `exp (h k)` whose exponent grows by at
most `K` per pair, adding `X` changes the logarithm of the weighted sum by at most `2 exp (K / 2) ‖X‖`. -/
theorem abs_log_partition_sub_le {B X : H →L[ℂ] H} (hBX : Commute B X) {h : ℕ → ℝ} {K : ℝ}
    (hh : ∀ k, h (k + 1) ≤ h k + K) (N : ℕ) {v : H} (hv : v ≠ 0) :
    |Real.log (partition h N (B + X) v) - Real.log (partition h N B v)|
      ≤ 2 * Real.exp (K / 2) * ‖X‖ := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  set Z : ℝ → ℝ := fun t => partition h N (B + t • X) v with hZ
  set D : ℝ → ℝ := fun t => ∑ k ∈ range N, Real.exp (h (k + 1)) *
    (2 * inner ℝ (pairState (B + t • X) v (k + 1)) (X (pairState (B + t • X) v k))) with hD
  have hZpos : ∀ t, 0 < Z t := fun t => partition_pos h N _ hv
  have hder : ∀ t, HasDerivAt Z (D t) t := by
    intro t
    have e : Z = fun s => ∑ k ∈ range N, Real.exp (h (k + 1)) * ‖pairState (B + s • X) v (k + 1)‖ ^ 2
        + Real.exp (h 0) * ‖v‖ ^ 2 := by
      funext s
      simp only [hZ, partition, weight]
      rw [sum_range_succ', pairState_zero]
    rw [e]
    refine HasDerivAt.add_const _ (HasDerivAt.fun_sum fun k _ => ?_)
    exact ((hasDerivAt_pairState hBX v k t).norm_sq).const_mul _
  have hbound : ∀ t, |D t| ≤ 2 * Real.exp (K / 2) * ‖X‖ * Z t := by
    intro t
    set p : ℕ → ℝ := fun k => Real.exp (h k) * weight (B + t • X) v k with hp
    have hp0 : ∀ k, 0 ≤ p k := fun k => mul_nonneg (Real.exp_pos _).le (weight_nonneg _ _ _)
    have term : ∀ k, |Real.exp (h (k + 1)) *
        (2 * inner ℝ (pairState (B + t • X) v (k + 1)) (X (pairState (B + t • X) v k)))|
        ≤ Real.exp (K / 2) * ‖X‖ * (p (k + 1) + p k) := by
      intro k
      set a := ‖pairState (B + t • X) v (k + 1)‖
      set b := ‖pairState (B + t • X) v k‖
      have ha : 0 ≤ a := norm_nonneg _
      have hb : 0 ≤ b := norm_nonneg _
      have h1 : |inner ℝ (pairState (B + t • X) v (k + 1)) (X (pairState (B + t • X) v k))|
          ≤ a * (‖X‖ * b) := (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (X.le_opNorm _) ha)
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_two]
      have e1 : Real.exp (h (k + 1)) = Real.exp (h (k + 1) / 2) * Real.exp (h (k + 1) / 2) := by
        rw [← Real.exp_add]; ring_nf
      have e0 : Real.exp (h k) = Real.exp (h k / 2) * Real.exp (h k / 2) := by
        rw [← Real.exp_add]; ring_nf
      have e2 : Real.exp (h (k + 1) / 2) ≤ Real.exp (K / 2) * Real.exp (h k / 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hh k])
      set r := Real.exp (h (k + 1) / 2)
      set s := Real.exp (h k / 2)
      set κ := Real.exp (K / 2)
      have hr : 0 < r := Real.exp_pos _
      have hs : 0 < s := Real.exp_pos _
      have hκ : 0 < κ := Real.exp_pos _
      have hpk1 : p (k + 1) = (r * a) ^ 2 := by simp only [hp, weight]; rw [e1]; ring
      have hpk : p k = (s * b) ^ 2 := by simp only [hp, weight]; rw [e0]; ring
      rw [e1, hpk1, hpk]
      calc r * r * (2 * |inner ℝ (pairState (B + t • X) v (k + 1)) (X (pairState (B + t • X) v k))|)
          ≤ r * r * (2 * (a * (‖X‖ * b))) := by gcongr
        _ = 2 * ‖X‖ * (r * a) * (r * b) := by ring
        _ ≤ 2 * ‖X‖ * (r * a) * (κ * s * b) := by gcongr
        _ = κ * ‖X‖ * (2 * (r * a) * (s * b)) := by ring
        _ ≤ κ * ‖X‖ * ((r * a) ^ 2 + (s * b) ^ 2) := by
          gcongr; exact two_mul_le_add_sq _ _
    have hs1 : ∑ k ∈ range N, p (k + 1) ≤ Z t := by
      change _ ≤ ∑ k ∈ range (N + 1), p k
      rw [sum_range_succ']; linarith [hp0 0]
    have hs0 : ∑ k ∈ range N, p k ≤ Z t := by
      change _ ≤ ∑ k ∈ range (N + 1), p k
      rw [sum_range_succ]; linarith [hp0 N]
    calc |D t| ≤ ∑ k ∈ range N, Real.exp (K / 2) * ‖X‖ * (p (k + 1) + p k) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => term k)
      _ = Real.exp (K / 2) * ‖X‖ * (∑ k ∈ range N, p (k + 1) + ∑ k ∈ range N, p k) := by
          rw [← mul_sum, sum_add_distrib]
      _ ≤ Real.exp (K / 2) * ‖X‖ * (Z t + Z t) := by gcongr
      _ = 2 * Real.exp (K / 2) * ‖X‖ * Z t := by ring
  have hlog : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => Real.log (Z s)) (D t / Z t)
      (Set.Icc 0 1) t := fun t _ => ((hder t).log (hZpos t).ne').hasDerivWithinAt
  have hmain := norm_image_sub_le_of_norm_deriv_le_segment_01' hlog
    (C := 2 * Real.exp (K / 2) * ‖X‖) (fun t _ => by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hZpos t), div_le_iff₀ (hZpos t)]; exact hbound t)
  have z1 : Z 1 = partition h N (B + X) v := by simp [hZ]
  have z0 : Z 0 = partition h N B v := by simp [hZ]
  rw [Real.norm_eq_abs] at hmain
  simpa only [z1, z0] using hmain

end Cutting

end PairOrder
