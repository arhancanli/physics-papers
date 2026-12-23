import Mathlib
import BoseConvex.Final

/-!
# The inequality at every imaginary time

`d N b = ⟨χ_N, exp (-b H_N) χ_N⟩`, where `χ_N` has the components `1 / √(∏ x, (n x)!)`. Then `N (d N b)² ≥ (N + 1) d (N - 1) b * d (N + 1) b` for all
`b ≥ 0` and `N ≥ 1` (`BoseHubbard.finite_time`). On the way: `(1 + X_k / k) ^ k → exp X` in a Banach algebra when `X_k → X` (`pow_tendsto_exp`).
-/

open MvPolynomial Filter Topology BoseHubbard

namespace BoseConvex

/-! ### Newton's inequality with the factor `(N + 1) / N` -/

/-- `n! a_n` is nonnegative and log-concave without inner zeros. -/
def UC (a : ℕ → ℝ) : Prop := LC fun n => (n.factorial : ℝ) * a n

lemma UC.mul_linear (p : Polynomial ℝ) (hp : UC p.coeff) (r : ℝ) (hr : 0 ≤ r) : UC ((Polynomial.X + Polynomial.C r) * p).coeff := by
  obtain ⟨h0, h1⟩ := hp
  set q : ℕ → ℝ := fun n => (n.factorial : ℝ) * p.coeff n with hq
  have h0 : ∀ n, 0 ≤ q n := h0
  have h1 : ∀ i j, i ≤ j → q i * q (j + 2) ≤ q (i + 1) * q (j + 1) := h1
  have c0 : ((0 : ℕ).factorial : ℝ) * ((Polynomial.X + Polynomial.C r) * p).coeff 0 = r * q 0 := by simp [hq, add_mul]
  have cs : ∀ n : ℕ, ((n + 1).factorial : ℝ) * ((Polynomial.X + Polynomial.C r) * p).coeff (n + 1) = ((n : ℝ) + 1) * q n + r * q (n + 1) := by
    intro n
    simp only [hq, add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, Nat.factorial_succ]
    push_cast; ring
  constructor
  · rintro (_ | n)
    · change 0 ≤ ((0 : ℕ).factorial : ℝ) * _
      rw [c0]; exact mul_nonneg hr (h0 0)
    · change 0 ≤ ((n + 1).factorial : ℝ) * _
      rw [cs]; exact add_nonneg (mul_nonneg (by positivity) (h0 n)) (mul_nonneg hr (h0 _))
  · rintro (_ | i) j hij
    · change ((0 : ℕ).factorial : ℝ) * _ * (((j + 1 + 1).factorial : ℝ) * _) ≤ ((0 + 1).factorial : ℝ) * _ * (((j + 1).factorial : ℝ) * _)
      rw [c0, cs, cs, cs]
      have e2 := mul_le_mul_of_nonneg_left (h1 0 j (Nat.zero_le j)) (mul_nonneg hr hr)
      have e3 : q 0 * q (j + 1) * j ≤ q 1 * q j * j := by
        rcases j with _ | j
        · simp
        · exact mul_le_mul_of_nonneg_right (h1 0 j (Nat.zero_le j)) (Nat.cast_nonneg _)
      have e3' : j * (q 1 * q j - q 0 * q (j + 1)) + (q 1 * q j - q 0 * q (j + 1)) ≥ 0 := by
        rcases j with _ | j
        · simp [mul_comm]
        · have := h1 0 j (Nat.zero_le j)
          have h5 : 0 ≤ q 1 * q (j + 1) - q 0 * q (j + 1 + 1) := sub_nonneg.mpr this
          positivity
      have e4 := mul_nonneg hr e3'
      have e5 : 0 ≤ ((j : ℝ) + 1) * (q 0 * q j) := mul_nonneg (by positivity) (mul_nonneg (h0 0) (h0 j))
      push_cast
      simp only [zero_add] at *
      nlinarith [e2, e4, e5]
    · obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have hij' : i ≤ j := by omega
      change ((i + 1).factorial : ℝ) * _ * (((j + 2 + 1).factorial : ℝ) * _) ≤ ((i + 1 + 1).factorial : ℝ) * _ * (((j + 1 + 1).factorial : ℝ) * _)
      rw [cs, cs, cs, cs]
      have hc : (i : ℝ) ≤ j := by exact_mod_cast hij'
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      have e1 := h1 i j hij'
      have e1' := mul_nonneg (h0 (i + 1)) (h0 (j + 1))
      have e2 := mul_le_mul_of_nonneg_left (h1 (i + 1) (j + 1) hij) (mul_nonneg hr hr)
      have k1 := h1 i (j + 1) (by omega)
      have k2 : q (i + 1) * q (j + 2) ≤ q (i + 2) * q (j + 1) := by
        rcases Nat.lt_or_ge i j with hlt | hge
        · exact h1 (i + 1) j hlt
        · have : i = j := le_antisymm hij' hge
          subst this
          exact le_of_eq (mul_comm _ _)
      -- order 0 in r
      have f0 : ((i : ℝ) + 1) * (j + 3) * (q i * q (j + 2)) ≤ ((i : ℝ) + 2) * (j + 2) * (q (i + 1) * q (j + 1)) := by
        have g1 : ((i : ℝ) + 1) * (j + 3) * (q i * q (j + 2)) ≤ ((i : ℝ) + 1) * (j + 3) * (q (i + 1) * q (j + 1)) :=
          mul_le_mul_of_nonneg_left e1 (by positivity)
        have g2 : ((i : ℝ) + 1) * (j + 3) ≤ ((i : ℝ) + 2) * (j + 2) := by nlinarith
        exact g1.trans (mul_le_mul_of_nonneg_right g2 e1')
      -- order 1 in r
      have f1 : ((i : ℝ) + 1) * (q i * q (j + 3)) + (j + 3) * (q (i + 1) * q (j + 2))
          ≤ ((i : ℝ) + 2) * (q (i + 1) * q (j + 2)) + (j + 2) * (q (i + 2) * q (j + 1)) := by
        have g1 : ((i : ℝ) + 1) * (q i * q (j + 3)) ≤ ((i : ℝ) + 1) * (q (i + 1) * q (j + 2)) :=
          mul_le_mul_of_nonneg_left k1 (by positivity)
        have g2 : ((j : ℝ) + 2) * (q (i + 1) * q (j + 2)) ≤ ((j : ℝ) + 2) * (q (i + 2) * q (j + 1)) :=
          mul_le_mul_of_nonneg_left k2 (by positivity)
        nlinarith [g1, g2]
      have f1' := mul_le_mul_of_nonneg_left f1 hr
      push_cast
      simp only [add_assoc, Nat.reduceAdd] at *
      nlinarith [f0, f1', e2]

lemma UC.prod (s : Multiset ℝ) (hs : ∀ r ∈ s, r ≤ 0) (l : ℝ) (hl : 0 ≤ l) :
    UC (Polynomial.C l * (s.map fun r => Polynomial.X - Polynomial.C r).prod).coeff := by
  induction s using Multiset.induction_on with
  | empty =>
    have h : ∀ n : ℕ, 0 < n → (Polynomial.C l : Polynomial ℝ).coeff n = 0 := fun n hn => by rw [Polynomial.coeff_C, if_neg hn.ne']
    constructor
    · intro n
      simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, Polynomial.coeff_C]
      split_ifs
      · exact mul_nonneg (Nat.cast_nonneg _) hl
      · simp
    · intro i j _
      simp only [Multiset.map_zero, Multiset.prod_zero, mul_one]
      rw [h (j + 2) (by omega), h (i + 1) (by omega)]
      simp
  | cons r s ih =>
    have := UC.mul_linear _ (ih fun q hq => hs q (Multiset.mem_cons_of_mem hq)) (-r) (by linarith [hs r (Multiset.mem_cons_self r s)])
    convert this using 2
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.C_neg]
    ring

/-- A real polynomial with nonnegative coefficients and no zero in the upper half plane is `l ∏ (X - r)` with `r ≤ 0`. -/
lemma splits_nonpos (p : Polynomial ℝ) (h0 : ∀ n, 0 ≤ p.coeff n) (hp : ∀ z : ℂ, 0 < z.im → Polynomial.aeval z p ≠ 0) :
    p.Splits ∧ ∀ r ∈ p.roots, r ≤ 0 := by
  have hne : p ≠ 0 := by
    rintro rfl
    exact hp Complex.I (by simp) (by simp)
  have hroot : ∀ a ∈ (p.map (algebraMap ℝ ℂ)).roots, a ∈ (algebraMap ℝ ℂ).range := by
    intro a ha
    have ha0 : Polynomial.aeval a p = 0 := by
      have := (Polynomial.mem_roots'.mp ha).2
      rwa [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at this
    refine ⟨a.re, ?_⟩
    have him : a.im = 0 := by
      rcases lt_trichotomy a.im 0 with h | h | h
      · exfalso
        refine hp ((starRingEnd ℂ) a) (by simpa using h) ?_
        have := congrArg (starRingEnd ℂ) ha0
        rwa [Polynomial.aeval_conj, map_zero] at *
      · exact h
      · exact absurd ha0 (hp a h)
    apply Complex.ext <;> simp [him]
  refine ⟨Polynomial.Splits.of_splits_map (algebraMap ℝ ℂ) (IsAlgClosed.splits _) hroot, ?_⟩
  intro r hr
  by_contra hc
  have hc : 0 < r := not_le.mp hc
  have hr0 : p.eval r = 0 := (Polynomial.mem_roots hne).mp hr
  rw [Polynomial.eval_eq_sum_range] at hr0
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (h0 i) (pow_nonneg hc.le i))).mp hr0 p.natDegree (by simp)
  have h2 : p.coeff p.natDegree = 0 := by
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h (pow_pos hc _).ne'
  exact hne (Polynomial.leadingCoeff_eq_zero.mp h2)

/-- `(N + 2) c_N c_{N+2} ≤ (N + 1) c_{N+1}²`. -/
theorem newton2 (p : Polynomial ℝ) (h0 : ∀ n, 0 ≤ p.coeff n) (hp : ∀ z : ℂ, 0 < z.im → Polynomial.aeval z p ≠ 0) (N : ℕ) :
    ((N : ℝ) + 2) * (p.coeff N * p.coeff (N + 2)) ≤ (N + 1) * p.coeff (N + 1) ^ 2 := by
  obtain ⟨hsp, hle⟩ := splits_nonpos p h0 hp
  have hlc := UC.prod p.roots hle p.leadingCoeff (h0 _)
  rw [← hsp.eq_prod_roots] at hlc
  have h1 : (N.factorial : ℝ) * p.coeff N * (((N + 2).factorial : ℝ) * p.coeff (N + 2))
      ≤ ((N + 1).factorial : ℝ) * p.coeff (N + 1) * (((N + 1).factorial : ℝ) * p.coeff (N + 1)) := hlc.2 N N le_rfl
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [show N + 2 = (N + 1) + 1 from rfl, Nat.factorial_succ (N + 1), Nat.factorial_succ N] at h1
  push_cast at h1
  refine le_of_mul_le_mul_left ?_ (mul_pos (mul_pos hf hf) hN)
  simp only [show N + 1 + 1 = N + 2 from rfl] at *
  nlinarith [h1]

/-! ### Powers and the exponential -/

section Exp
variable {R : Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℝ R]

omit [NormedAlgebra ℝ R] in
lemma norm_pow_sub_pow (a b : R) (M : ℝ) (hM : 1 ≤ M) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (k : ℕ) :
    ‖a ^ k - b ^ k‖ ≤ k * ‖a - b‖ * M ^ k := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a ^ (k + 1) - b ^ (k + 1) = a ^ k * (a - b) + (a ^ k - b ^ k) * b := by rw [pow_succ, pow_succ]; noncomm_ring
    have h1 : ‖a ^ k * (a - b)‖ ≤ M ^ k * ‖a - b‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_pow_le a k).trans (pow_le_pow_left₀ (norm_nonneg _) ha k)) (norm_nonneg _))
    have h2 : ‖(a ^ k - b ^ k) * b‖ ≤ (k * ‖a - b‖ * M ^ k) * M := (norm_mul_le _ _).trans (mul_le_mul ih hb (norm_nonneg _) (by positivity))
    have h3 : M ^ k * ‖a - b‖ ≤ M ^ k * M * ‖a - b‖ := by
      have : M ^ k ≤ M ^ k * M := le_mul_of_one_le_right (pow_nonneg hM0 k) hM
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    rw [e]
    refine (norm_add_le _ _).trans ?_
    push_cast
    rw [pow_succ]
    nlinarith [h1, h2, h3]

lemma pow_sub_tendsto {a b : ℕ → R} {X : R} (ha : Tendsto (fun k : ℕ => (k : ℝ) • (a k - 1)) atTop (𝓝 X))
    (hb : Tendsto (fun k : ℕ => (k : ℝ) • (b k - 1)) atTop (𝓝 X)) : Tendsto (fun k => a k ^ k - b k ^ k) atTop (𝓝 0) := by
  set K := ‖X‖ + 1 with hK
  have hK0 : 0 ≤ K := by positivity
  have bd : ∀ c : ℕ → R, Tendsto (fun k : ℕ => (k : ℝ) • (c k - 1)) atTop (𝓝 X) → ∀ᶠ k : ℕ in atTop, ‖c k‖ ≤ 1 + K / k := by
    intro c hc
    filter_upwards [hc.norm.eventually_le_const (show ‖X‖ < K by linarith), eventually_gt_atTop 0] with k h1 h2
    have hk : (0 : ℝ) < k := by exact_mod_cast h2
    rw [norm_smul, Real.norm_of_nonneg hk.le] at h1
    have h3 : ‖c k - 1‖ ≤ K / k := by rw [le_div_iff₀ hk]; linarith
    calc ‖c k‖ = ‖1 + (c k - 1)‖ := by congr 1; abel
      _ ≤ ‖(1 : R)‖ + ‖c k - 1‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_one]; linarith
  have h1 : Tendsto (fun k : ℕ => ‖(k : ℝ) • (a k - 1) - (k : ℝ) • (b k - 1)‖ * Real.exp K) atTop (𝓝 0) := by
    have := ((ha.sub hb).norm).mul_const (Real.exp K)
    simpa using this
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [bd a ha, bd b hb, eventually_gt_atTop 0] with k h2 h3 h4
  have hk : (0 : ℝ) < k := by exact_mod_cast h4
  have h0 : 0 ≤ K / k := by positivity
  refine (norm_pow_sub_pow (a k) (b k) (1 + K / k) (by linarith) h2 h3 k).trans ?_
  have h5 : ‖(k : ℝ) • (a k - 1) - (k : ℝ) • (b k - 1)‖ = k * ‖a k - b k‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hk.le]; congr 2; abel
  have h6 : (1 + K / k) ^ k ≤ Real.exp K := by
    have h7 : 1 + K / k ≤ Real.exp (K / k) := by linarith [Real.add_one_le_exp (K / k)]
    calc (1 + K / k) ^ k ≤ Real.exp (K / k) ^ k := pow_le_pow_left₀ (by positivity) h7 k
      _ = Real.exp K := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  rw [h5]
  exact mul_le_mul_of_nonneg_left h6 (by positivity)

/-- `(1 + X_k / k) ^ k → exp X` if `X_k → X`. -/
theorem pow_tendsto_exp [CompleteSpace R] {a : ℕ → R} {X : R} (ha : Tendsto (fun k : ℕ => (k : ℝ) • (a k - 1)) atTop (𝓝 X)) :
    Tendsto (fun k => a k ^ k) atTop (𝓝 (NormedSpace.exp X)) := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  have hinv : Tendsto (fun k : ℕ => ((k : ℝ))⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact inv_pos.mpr (show (0 : ℝ) < k by exact_mod_cast hk)
  have hd : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • X)) X 0 := by
    have := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
    simpa using this
  have hb : Tendsto (fun k : ℕ => (k : ℝ) • (NormedSpace.exp ((k : ℝ)⁻¹ • X) - 1)) atTop (𝓝 X) := by
    have := hd.tendsto_slope_zero_right.comp hinv
    refine this.congr fun k => ?_
    simp
  have h := pow_sub_tendsto ha hb
  have h2 : ∀ᶠ k : ℕ in atTop, NormedSpace.exp ((k : ℝ)⁻¹ • X) ^ k = NormedSpace.exp X := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hk, one_smul]
  have h3 := h.add_const (NormedSpace.exp X)
  rw [zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [h2] with k hk
  rw [hk]; abel
end Exp

end BoseConvex
