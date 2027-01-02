import Handover.Device
import Handover.Stationary

/-! The constant is the best one; `n = 1` exactly; the control with one more quantum. -/

noncomputable section

namespace Handover

lemma c_one : c 1 = 1 / 2 := by
  rw [c, ← Real.cos_pi_div_three]; norm_num

lemma c_lt_succ (n : ℕ) : c n < c (n + 1) := by
  refine Real.cos_lt_cos_of_nonneg_of_le_pi (angle_pos (n + 1)).le (by linarith [angle_le n, Real.pi_pos]) ?_
  exact div_lt_div_of_pos_left Real.pi_pos (by positivity) (by push_cast; linarith)

theorem large_stores : LargeStores := by
  refine ⟨strictMono_nat_of_lt_succ c_lt_succ, ?_⟩
  have h : Filter.Tendsto (fun n : ℕ => Real.pi / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds
      (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have k := (Real.continuous_cos.tendsto 0).comp h
  rw [Real.cos_zero] at k; exact k

lemma dev_reaches (n m : ℕ) : Reaches n (m + n / 2) (m + n / 2) (devState n m).coh :=
  ⟨Space n, inferInstance, inferInstance, inferInstance, devCut n m, Unit, devState n m, dev_NA n m, dev_NB n m, rfl⟩

/-- A simpler lower bound: the root is at least `1 - (n-1)/(2N+1)`. -/
lemma dev_simple (n m : ℕ) (hn : 1 ≤ n) :
    c n * ((m + n / 2 : ℝ) + 1 / 2) * (1 - (n - 1) / (2 * (m + n / 2 : ℝ) + 1)) ≤ ‖(devState n m).coh‖ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (c_nonneg n) (by positivity))) (dev_bound n m hn)
  set z := ((n : ℝ) - 1) / (2 * (m + n / 2 : ℝ) + 1) with hz
  have z0 : 0 ≤ z := div_nonneg (by linarith) (by positivity)
  have z1 : z ≤ 1 := by rw [hz, div_le_one (by positivity)]; linarith
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith

/-- For large `m` the correction is small. -/
lemma small (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ ((n : ℝ) - 1) / (2 * (m + n / 2 : ℝ) + 1) < ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((n : ℝ) / ε)
  refine ⟨m + 1, by omega, ?_⟩
  rw [div_lt_iff₀ hε] at hm
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [div_lt_iff₀ (by positivity)]
  push_cast
  nlinarith [mul_nonneg hε.le h0, mul_nonneg hε.le h1]

theorem best_constant : BestConstant := by
  intro n hn ε hε
  obtain ⟨m, hm, hz⟩ := small n hε
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have p : (0 : ℝ) < m + n / 2 := by positivity
  refine ⟨m + n / 2, p, _, dev_reaches n m, ?_⟩
  rw [lt_div_iff₀ p]
  refine lt_of_lt_of_le ?_ (dev_simple n m hn)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set z := ((n : ℝ) - 1) / (2 * (m + n / 2 : ℝ) + 1) with hzz
  have z0 : 0 ≤ z := div_nonneg (by linarith) (by positivity)
  have z1 : z ≤ 1 := by rw [hzz, div_le_one (by positivity)]; linarith
  have c0 := c_pos hn
  have c1 := c_lt_one n
  have a : c n - ε < c n * (1 - z) := by nlinarith
  calc (c n - ε) * (m + n / 2 : ℝ) < c n * (1 - z) * (m + n / 2) := mul_lt_mul_of_pos_right a p
    _ ≤ c n * ((m + n / 2 : ℝ) + 1 / 2) * (1 - z) := by nlinarith [mul_nonneg c0.le (sub_nonneg.mpr z1)]

theorem control : Control := by
  intro n
  have d : 0 < c (n + 1) - c n := sub_pos.mpr (c_lt_succ n)
  obtain ⟨m, hm, hz⟩ := small (n + 1) d
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have p : (0 : ℝ) < m + ((n + 1 : ℕ) : ℝ) / 2 := by positivity
  refine ⟨m + ((n + 1 : ℕ) : ℝ) / 2, p, _, dev_reaches (n + 1) m, ?_⟩
  refine lt_of_lt_of_le ?_ (dev_simple (n + 1) m (by omega))
  set z := (((n + 1 : ℕ) : ℝ) - 1) / (2 * (m + ((n + 1 : ℕ) : ℝ) / 2) + 1) with hzz
  have z0 : 0 ≤ z := div_nonneg (by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by positivity)
  have c1 := c_lt_one (n + 1)
  have c0 := c_nonneg (n + 1)
  have a : c n < c (n + 1) * (1 - z) := by nlinarith
  have q : (0 : ℝ) < m + ((n + 1 : ℕ) : ℝ) / 2 + 1 / 2 := by positivity
  nlinarith [mul_lt_mul_of_pos_right a q]

theorem one_quantum : OneQuantum := by
  refine ⟨c_one, fun m => ⟨(devState 1 m).coh, ?_, ?_⟩⟩
  · simpa using dev_reaches 1 m
  · have h1 := dev_bound 1 m le_rfl
    have h2 := reaches_le (dev_reaches 1 m)
    simp only [Nat.cast_one, sub_self, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      Real.sqrt_one, mul_one, c_one] at h1 h2
    exact le_antisymm (by linarith) h1

end Handover
