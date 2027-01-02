import Handover.Statement

/-! The inequality between numbers behind Theorem 2: two Cauchy-Schwarz bounds for each step of the ladder, weighted
with `s k = sin(π(k+1)/(n+2))`. -/

noncomputable section

namespace Handover

lemma angle_pos (n : ℕ) : 0 < Real.pi / ((n : ℝ) + 2) := by positivity

lemma angle_le (n : ℕ) : Real.pi / ((n : ℝ) + 2) ≤ Real.pi / 2 :=
  div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

lemma c_nonneg (n : ℕ) : 0 ≤ c n :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [angle_pos n, Real.pi_pos], angle_le n⟩

lemma c_pos {n : ℕ} (hn : 1 ≤ n) : 0 < c n := by
  refine Real.cos_pos_of_mem_Ioo ⟨by linarith [angle_pos n, Real.pi_pos], ?_⟩
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)

lemma c_lt_one (n : ℕ) : c n < 1 := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ)) (by linarith [angle_le n, Real.pi_pos]) (angle_pos n)
  simpa [c] using h

lemma c_zero : c 0 = 0 := by simp [c]

lemma s_last (n : ℕ) : s n (n + 1) = 0 := by
  have : Real.pi * (((n + 1 : ℕ) : ℝ) + 1) / (n + 2) = Real.pi := by
    push_cast; field_simp; ring
  rw [s, this, Real.sin_pi]

lemma s_pos {n k : ℕ} (h : k ≤ n) : 0 < s n k := by
  have h' : (k : ℝ) ≤ n := by exact_mod_cast h
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (by linarith) Real.pi_pos

lemma s_rec (n k : ℕ) : s n k + s n (k + 2) = 2 * c n * s n (k + 1) := by
  have e1 : Real.pi * ((k : ℝ) + 1) / (n + 2) = Real.pi * (((k + 1 : ℕ) : ℝ) + 1) / (n + 2) - Real.pi / (n + 2) := by
    push_cast; ring
  have e2 : Real.pi * (((k + 2 : ℕ) : ℝ) + 1) / (n + 2)
      = Real.pi * (((k + 1 : ℕ) : ℝ) + 1) / (n + 2) + Real.pi / (n + 2) := by push_cast; ring
  rw [s, s, s, c, e1, e2, Real.sin_sub, Real.sin_add]; ring

lemma s_one (n : ℕ) : s n 1 = 2 * c n * s n 0 := by
  have e : Real.pi * (((1 : ℕ) : ℝ) + 1) / (n + 2) = 2 * (Real.pi * (((0 : ℕ) : ℝ) + 1) / (n + 2)) := by
    push_cast; ring
  have e0 : Real.pi * (((0 : ℕ) : ℝ) + 1) / (n + 2) = Real.pi / (n + 2) := by push_cast; ring
  rw [s, s, c, e, Real.sin_two_mul, e0]; ring

/-- Every level gets the factor `(s (k-1) + s (k+1)) / s k = 2c`. -/
lemma tel (n : ℕ) (f : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, s n (k + 1) / s n k * f k.castSucc + ∑ k : Fin n, s n k / s n (k + 1) * f k.succ
      = 2 * c n * ∑ k, f k := by
  have h1 : ∑ k : Fin (n + 1), s n (k + 1) / s n k * f k = ∑ k : Fin n, s n (k + 1) / s n k * f k.castSucc := by
    rw [Fin.sum_univ_castSucc]; simp [s_last]
  have h2 : ∑ k : Fin (n + 1), (2 * c n * s n k - s n (k + 1)) / s n k * f k
      = ∑ k : Fin n, s n k / s n (k + 1) * f k.succ := by
    rw [Fin.sum_univ_succ]
    have : 2 * c n * s n ((0 : Fin (n + 1)) : ℕ) - s n (((0 : Fin (n + 1)) : ℕ) + 1) = 0 := by
      simp [s_one]
    rw [this, zero_div, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := s_rec n k
    simp only [Fin.val_succ]
    rw [show 2 * c n * s n (k + 1) - s n (k + 1 + 1) = s n k by linarith [this]]
  rw [← h1, ← h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := (s_pos (Nat.lt_succ_iff.mp k.2) : 0 < s n k).ne'
  field_simp; ring

/-- The number `r` as a function of the weights of the levels. -/
def rr (n : ℕ) (q : Fin (n + 1) → ℝ) : ℝ := (∑ k : Fin n, q k.succ * s n k / s n (k + 1)) / (2 * c n)

lemma two_c_rr (n : ℕ) (q : Fin (n + 1) → ℝ) :
    2 * c n * rr n q = ∑ k : Fin n, s n k / s n (k + 1) * q k.succ := by
  have e : ∑ k : Fin n, q k.succ * s n k / s n (k + 1) = ∑ k : Fin n, s n k / s n (k + 1) * q k.succ :=
    Finset.sum_congr rfl fun k _ => by ring
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [rr]
  · rw [rr, e, mul_div_cancel₀]; exact (mul_pos two_pos (c_pos hn)).ne'

lemma ratio_nonneg {n : ℕ} (k : Fin n) : 0 ≤ s n k / s n (k + 1) :=
  div_nonneg (s_pos k.2.le).le (s_pos k.2).le

lemma rr_nonneg (n : ℕ) (q : Fin (n + 1) → ℝ) (hq : ∀ k, 0 ≤ q k) : 0 ≤ rr n q := by
  refine div_nonneg (Finset.sum_nonneg fun k _ => ?_) (mul_nonneg two_pos.le (c_nonneg n))
  exact div_nonneg (mul_nonneg (hq _) (s_pos k.2.le).le) (s_pos k.2).le

lemma rr_le (n : ℕ) (q : Fin (n + 1) → ℝ) (hq : ∀ k, 0 ≤ q k) : rr n q ≤ ∑ k, q k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [rr] using hq 0
  · refine le_of_mul_le_mul_left ?_ (mul_pos two_pos (c_pos hn))
    rw [two_c_rr, ← tel n q]
    refine le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => mul_nonneg ?_ (hq _))
    exact div_nonneg (s_pos k.2).le (s_pos k.2.le).le

lemma amgm {x p q u : ℝ} (hu : 0 < u) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : x ^ 2 ≤ p * q) :
    x ≤ (u * p + q / u) / 2 := by
  refine (le_abs_self x).trans (abs_le_of_sq_le_sq ?_ (by positivity))
  have : ((u * p + q / u) / 2) ^ 2 - p * q = ((u * p - q / u) / 2) ^ 2 := by field_simp; ring
  nlinarith [sq_nonneg ((u * p - q / u) / 2)]

/-- **The inequality between numbers.** -/
theorem numbers (n : ℕ) (α β q : Fin (n + 1) → ℝ) (X : Fin n → ℝ) (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k)
    (hq : ∀ k, 0 ≤ q k) (h1 : ∀ k, X k ^ 2 ≤ α k.castSucc * β k.succ)
    (h2 : ∀ k, X k ^ 2 ≤ (α k.succ + q k.succ) * (β k.castSucc + q k.castSucc)) {t : ℝ} (ht : 0 < t) :
    ∑ k, X k ≤ c n / 2 * (t * (∑ k, α k + rr n q) + (∑ k, β k + ∑ k, q k - rr n q) / t) := by
  have step : ∀ k : Fin n, X k ≤ 1 / 4 * (t * (s n (k + 1) / s n k * α k.castSucc + s n k / s n (k + 1) * α k.succ
      + s n k / s n (k + 1) * q k.succ) + (s n k / s n (k + 1) * β k.succ + s n (k + 1) / s n k * β k.castSucc
      + s n (k + 1) / s n k * q k.castSucc) / t) := by
    intro k
    have a := s_pos k.2
    have b := s_pos k.2.le
    have i1 := amgm (u := t * (s n (k + 1) / s n k)) (by positivity) (hα _) (hβ _) (h1 k)
    have i2 := amgm (u := t * (s n k / s n (k + 1))) (by positivity) (add_nonneg (hα _) (hq _))
      (add_nonneg (hβ _) (hq _)) (h2 k)
    have e1 : β k.succ / (t * (s n (k + 1) / s n k)) = s n k / s n (k + 1) * β k.succ / t := by field_simp
    have e2 : (β k.castSucc + q k.castSucc) / (t * (s n k / s n (k + 1)))
        = (s n (k + 1) / s n k * β k.castSucc + s n (k + 1) / s n k * q k.castSucc) / t := by field_simp
    rw [e1] at i1; rw [e2] at i2
    have avg := div_le_div_of_nonneg_right (add_le_add i1 i2) (zero_le_two (α := ℝ))
    rw [add_self_div_two] at avg
    refine avg.trans (le_of_eq ?_); ring
  refine (Finset.sum_le_sum fun k _ => step k).trans (le_of_eq ?_)
  have tα := tel n α
  have tβ := tel n β
  have tq := tel n q
  have tr := two_c_rr n q
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  simp only [Finset.sum_add_distrib]
  rw [tα, ← tr, show ∑ k : Fin n, s n k / s n (k + 1) * β k.succ + ∑ k : Fin n, s n (k + 1) / s n k * β k.castSucc
      + ∑ k : Fin n, s n (k + 1) / s n k * q k.castSucc
      = 2 * c n * (∑ k, β k + ∑ k, q k - rr n q) by linarith]
  ring

/-- The best `t`: if `x ≤ (c/2)(t U + V/t)` for all `t > 0` then `x ≤ c √(U V)`. -/
lemma best_t {x c U V : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (h : ∀ t > 0, x ≤ c / 2 * (t * U + V / t)) : x ≤ c * √(U * V) := by
  have key : ∀ t : ℝ, 0 ≤ (c * U) * (t * t) + (-(2 * x)) * t + c * V := by
    intro t
    rcases lt_or_ge 0 t with ht | ht
    · have := mul_le_mul_of_nonneg_right (h t ht) ht.le
      have e : c / 2 * (t * U + V / t) * t = (c * U * (t * t) + c * V) / 2 := by field_simp
      rw [e] at this; linarith
    · have h1 : 0 ≤ c * U * (t * t) := mul_nonneg (mul_nonneg hc hU) (mul_self_nonneg t)
      have h2 : 0 ≤ c * V := mul_nonneg hc hV
      nlinarith
  have d := discrim_le_zero key
  rw [discrim] at d
  have : x ^ 2 ≤ c ^ 2 * (U * V) := by nlinarith
  calc x ≤ √(c ^ 2 * (U * V)) := Real.le_sqrt_of_sq_le this
    _ = c * √(U * V) := by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

end Handover
