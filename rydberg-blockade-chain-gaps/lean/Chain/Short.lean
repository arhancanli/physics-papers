import TwoLevel.Main

/-! The data of the rule for two levels at any even `L ≥ 2`, from bounds of the partition functions. -/

namespace TwoLevel

variable {S : RingSystem} {L : ℕ} {b : ℝ}

/-- `‖κ‖₄ ≤ ‖κ‖₃`: the ring of 3 sites bounds the ring of 4 sites. -/
theorem four_le_three (hb : 0 < b) : S.Z b 4 ^ 3 ≤ (∑' a, |S.κ b a| ^ 3) ^ 4 := by
  have s3 := S.summable_abs_pow hb (show 2 ≤ 3 by norm_num)
  have s4 := S.summable_abs_pow hb (show 2 ≤ 4 by norm_num)
  have hα := S.top_pos b hb
  have h1 : S.κ b 0 ^ 3 ≤ ∑' a, |S.κ b a| ^ 3 := by
    have := s3.le_tsum 0 fun a _ => by positivity
    rwa [S.abs_zero hb] at this
  have h2 : S.Z b 4 ≤ S.κ b 0 * ∑' a, |S.κ b a| ^ 3 := by
    rw [S.Z_even hb (by norm_num) (by decide), ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun a => ?_) s4 (s3.mul_left _)
    rw [show |S.κ b a| ^ 4 = |S.κ b a| * |S.κ b a| ^ 3 by ring]
    exact mul_le_mul_of_nonneg_right (S.abs_le_top hb a) (by positivity)
  have h0 : 0 ≤ ∑' a, |S.κ b a| ^ 3 := (pow_pos hα 3).le.trans h1
  calc S.Z b 4 ^ 3 ≤ (S.κ b 0 * ∑' a, |S.κ b a| ^ 3) ^ 3 := pow_le_pow_left₀ (S.Z_nonneg _ _) h2 3
    _ = S.κ b 0 ^ 3 * (∑' a, |S.κ b a| ^ 3) ^ 3 := mul_pow _ _ _
    _ ≤ (∑' a, |S.κ b a| ^ 3) * (∑' a, |S.κ b a| ^ 3) ^ 3 := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

theorem two_data_of {u d e₁ e₂ v η W π : ℝ} (hb : 0 < b) (hL2 : 2 ≤ L) (he : Even L) (hd0 : 0 ≤ d) (eta0 : 0 ≤ η)
    (eta1 : η < 1) (W_eq : W = (1 + η) / 2) (π0 : 0 < π) (h1 : S.Z b (L + 1) ≤ η * ∑' a, |S.κ b a| ^ (L + 1))
    (hπZ : π * S.Z b L ^ 2 ≤ S.Z b (2 * L)) (rest_pi : 1 - π - 2 * π * (1 - π) ≤ u * π * (1 - π))
    (rest_W : 1 - π - 2 * W * (1 - W) ≤ u * π * (1 - W)) (second : (1 - d) * (W * (1 - W)) ≤ π - W ^ 2)
    (sign : W < 1 - u) (upper : 2 * S.Z (2 * b) L ≤ (1 + e₁) * S.Z b L ^ 2)
    (upper' : 2 * S.Z (4 * b) L ≤ (1 + e₂) * S.Z (2 * b) L ^ 2)
    (lower : (1 - v) * S.Z b (2 * L) ^ 2 ≤ 2 * S.Z (2 * b) (2 * L)) : TwoData S L b u d e₁ e₂ v := by
  have hα := S.top_pos b hb
  have hZ := S.Z_pos hb hL2 he
  have hZ2 : 0 < S.Z b L ^ 2 := by positivity
  have hL1 : 2 ≤ L + 1 := by omega
  obtain ⟨R, hZ1, hR⟩ := S.Z_signed hb hL1 hα
  have hS : ∑' a, |S.κ b a| ^ (L + 1) = S.κ b 0 ^ (L + 1) * (1 + (|S.κ b 1| / S.κ b 0) ^ (L + 1) +
      rest 0 1 (fun a => (|S.κ b a| / S.κ b 0) ^ (L + 1))) := by
    have := tsum_split (S.summable_ratio hb hL1 (S.κ b 0)) (show (0 : ℕ) ≠ 1 by decide)
    rw [S.ratio_zero hb, one_pow] at this
    rw [← this, ← tsum_mul_left]; congr 1; funext a; rw [div_pow]; field_simp
  rw [div_self hα.ne', one_pow] at hZ1
  have hαL1 := pow_pos hα (L + 1)
  -- the largest weight
  have hW : S.κ b 0 ^ L ≤ W * S.Z b L := by
    have a1 : |(S.κ b 1 / S.κ b 0) ^ (L + 1)| = (|S.κ b 1| / S.κ b 0) ^ (L + 1) := by
      rw [abs_pow, abs_div, abs_of_pos hα]
    have c1 : 2 * S.κ b 0 ^ (L + 1) ≤ S.Z b (L + 1) + ∑' a, |S.κ b a| ^ (L + 1) := by
      rw [hZ1, hS, ← mul_add]
      have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ 1 + (S.κ b 1 / S.κ b 0) ^ (L + 1) + R +
        (1 + (|S.κ b 1| / S.κ b 0) ^ (L + 1) + rest 0 1 (fun a => (|S.κ b a| / S.κ b 0) ^ (L + 1))) by
          linarith [neg_abs_le ((S.κ b 1 / S.κ b 0) ^ (L + 1)), neg_abs_le R]) hαL1.le
      linarith
    have c2 : ∑' a, |S.κ b a| ^ (L + 1) ≤ S.κ b 0 * S.Z b L := by
      rw [S.Z_even hb hL2 he, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun a => ?_) (S.summable_abs_pow hb hL1) ((S.summable_abs_pow hb hL2).mul_left _)
      rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_right (S.abs_le_top hb a) (by positivity)
    have c3 : 2 * S.κ b 0 ^ (L + 1) ≤ (1 + η) * (S.κ b 0 * S.Z b L) :=
      c1.trans (by linarith [mul_le_mul_of_nonneg_left c2 (show 0 ≤ 1 + η by linarith)])
    refine le_of_mul_le_mul_left ?_ hα
    rw [pow_succ] at c3; rw [W_eq]; linarith
  have hW1 : W < 1 := by rw [W_eq]; linarith
  obtain ⟨w₀, w₁, r, R₂, q0, q1, q2, q3, p0, p1, p2, p3, p4, p5, p6⟩ := S.weights hb hL2 he
  rw [q0] at hW
  have hwW := le_of_mul_le_mul_right hW hZ
  have hπ : π ≤ w₀ ^ 2 + w₁ ^ 2 + R₂ := by
    refine le_of_mul_le_mul_right ?_ hZ2
    rw [← q3]; exact hπZ
  have hP : w₀ ^ 2 + w₁ ^ 2 + R₂ ≤ w₀ ^ 2 + w₁ * (1 - w₀) := by
    have : 1 - w₀ = w₁ + r := by linarith
    rw [this]; linarith
  have hw1 : 0 < 1 - w₀ := by linarith
  have hπw : π ≤ w₀ := by
    have := mul_le_mul_of_nonneg_right p2 hw1.le; linarith
  have conv : 1 - π - 2 * w₀ * (1 - w₀) ≤ u * π * (1 - w₀) := by
    rcases (hπw.trans hwW).eq_or_lt with h | h
    · have : w₀ = π := by linarith
      rw [this]; exact rest_pi
    · have k1 := mul_le_mul_of_nonneg_left rest_pi (show 0 ≤ W - w₀ by linarith)
      have k2 := mul_le_mul_of_nonneg_left rest_W (show 0 ≤ w₀ - π by linarith)
      have k3 := mul_nonneg (mul_nonneg (show 0 ≤ W - w₀ by linarith) (show 0 ≤ w₀ - π by linarith))
        (show 0 ≤ W - π by linarith)
      refine le_of_mul_le_mul_left ?_ (show 0 < W - π by linarith)
      linarith
  have hr : r ≤ u * π := by
    refine le_of_mul_le_mul_right ?_ hw1
    have : r = 1 - w₀ - w₁ := by linarith
    rw [this]; linarith
  have hu0 : 0 ≤ u := nonneg_of_mul_nonneg_left (p3.trans hr) π0
  have hru : r ≤ u * w₀ := hr.trans (mul_le_mul_of_nonneg_left hπw hu0)
  have hsec : (1 - d) * w₀ ≤ w₁ := by
    by_cases hd1 : d ≤ 1
    · refine le_of_mul_le_mul_right ?_ hw1
      have k1 := mul_nonneg (show 0 ≤ W - w₀ by linarith)
        (add_nonneg (show 0 ≤ 1 - d by linarith) (mul_nonneg hd0 (show 0 ≤ W + w₀ by linarith)))
      linarith
    · push Not at hd1
      exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) p0.le).trans p1
  have hαL := pow_pos hα L
  have hrest : rest 0 1 (fun a => (|S.κ b a| / S.κ b 0) ^ L) ≤ u := by
    have : (fun a => (|S.κ b a| / S.κ b 0) ^ L) = fun a => (S.κ b 0 ^ L)⁻¹ * |S.κ b a| ^ L := by
      funext a; rw [div_pow, div_eq_inv_mul]
    rw [this, rest_mul, inv_mul_le_iff₀ hαL, q0, q2]
    linarith [mul_le_mul_of_nonneg_right hru hZ.le]
  refine ⟨?_, ?_, ?_, upper, upper', lower⟩
  · by_contra hc; push Not at hc
    have c1 : rest 0 1 (fun a => (|S.κ b a| / S.κ b 0) ^ (L + 1)) ≤ u :=
      (rest_mono (S.summable_ratio hb hL1 _) (S.summable_ratio hb hL2 _) fun a _ _ =>
        pow_le_pow_of_le_one (by positivity) (S.ratio_le_one hb a) (by omega)).trans hrest
    rw [hS, hZ1, abs_of_nonneg hc] at h1
    have h2 : 1 + (S.κ b 1 / S.κ b 0) ^ (L + 1) + R ≤ η * (1 + (S.κ b 1 / S.κ b 0) ^ (L + 1) +
        rest 0 1 (fun a => (|S.κ b a| / S.κ b 0) ^ (L + 1))) := by
      refine le_of_mul_le_mul_left ?_ hαL1; linarith
    have c2 : 0 ≤ (S.κ b 1 / S.κ b 0) ^ (L + 1) := by positivity
    have c3 : 0 ≤ rest 0 1 (fun a => (|S.κ b a| / S.κ b 0) ^ (L + 1)) := rest_nonneg fun a _ _ => by positivity
    have c4 := (abs_le.1 hR).1
    rw [W_eq] at sign
    have c6 : 0 < 1 - η := by linarith
    linarith [mul_nonneg c6.le c2, mul_nonneg c6.le c3]
  · rw [div_pow, le_div_iff₀ hαL, q0, q1]
    linarith [mul_le_mul_of_nonneg_right hsec hZ.le]
  · rw [← rest_nat (S.summable_ratio hb hL2 _)]; exact hrest

end TwoLevel
