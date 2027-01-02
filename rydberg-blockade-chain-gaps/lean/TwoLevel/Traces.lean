import TwoLevel.OneRule
import TwoLevel.Step

/-! (F1) and Section 6 of the paper: the data of both rules from traces on the rings `L - 2`, `L`, `L + 1`. -/

namespace TwoLevel

namespace RingSystem
variable (S : RingSystem) {L : ℕ} {b : ℝ}

/-- (F1): `Z_L^(L/2+1) ≤ Z_{2L} Z_{L-2}^(L/2)`; here `L = 2n`. -/
theorem double_lower (hb : 0 < b) {n : ℕ} (hn : 2 ≤ n) :
    S.Z b (2 * n) ^ (n + 1) ≤ S.Z b (2 * (2 * n)) * S.Z b (2 * n - 2) ^ n := by
  have h2 : 2 ≤ 2 * n - 2 := by omega
  have e2 : Even (2 * n - 2) := ⟨n - 1, by omega⟩
  have hA := S.Z_pos hb h2 e2
  have hB := S.Z_pos hb (show 2 ≤ 2 * n by omega) (even_two_mul n)
  set t := S.Z b (2 * n) / S.Z b (2 * n - 2) with ht
  have t0 : 0 < t := div_pos hB hA
  have htA : t * S.Z b (2 * n - 2) = S.Z b (2 * n) := div_mul_cancel₀ _ hA.ne'
  have key : ∀ y : ℝ, 0 ≤ y → t ^ (n + 1) + (n + 1) * t ^ n * (y - t) ≤ y ^ (n + 1) := fun y hy => by
    have h0 : (0 : ℝ) ≤ y / t := by positivity
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ y / t - 1 by linarith) (n + 1)
    rw [show 1 + (y / t - 1) = y / t by ring, div_pow, le_div_iff₀ (by positivity)] at h
    refine le_trans (le_of_eq ?_) h
    push_cast; field_simp; ring
  have s1 := S.summable_abs_pow hb h2
  have s2 := S.summable_abs_pow hb (show 2 ≤ 2 * n by omega)
  have s4 := S.summable_abs_pow hb (show 2 ≤ 2 * (2 * n) by omega)
  have main : (t ^ (n + 1) - (n + 1) * t ^ n * t) * S.Z b (2 * n - 2) + (n + 1) * t ^ n * S.Z b (2 * n) ≤
      S.Z b (2 * (2 * n)) := by
    rw [S.Z_even hb h2 e2, S.Z_even hb (show 2 ≤ 2 * n by omega) (even_two_mul n),
      S.Z_even hb (show 2 ≤ 2 * (2 * n) by omega) (even_two_mul _), ← tsum_mul_left, ← tsum_mul_left,
      ← Summable.tsum_add (s1.mul_left _) (s2.mul_left _)]
    refine Summable.tsum_le_tsum (fun a => ?_) ((s1.mul_left _).add (s2.mul_left _)) s4
    have k := mul_le_mul_of_nonneg_left (key (|S.κ b a| ^ 2) (by positivity))
      (show 0 ≤ |S.κ b a| ^ (2 * n - 2) by positivity)
    have q1 : |S.κ b a| ^ (2 * n) = |S.κ b a| ^ (2 * n - 2) * |S.κ b a| ^ 2 := by rw [← pow_add]; congr 1; omega
    have q2 : |S.κ b a| ^ (2 * (2 * n)) = |S.κ b a| ^ (2 * n - 2) * (|S.κ b a| ^ 2) ^ (n + 1) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [q1, q2]; linarith
  have e3 : (t ^ (n + 1) - (n + 1) * t ^ n * t) * S.Z b (2 * n - 2) + (n + 1) * t ^ n * S.Z b (2 * n) =
      t ^ n * S.Z b (2 * n) := by rw [← htA]; ring
  rw [e3] at main
  have hAn := pow_pos hA n
  calc S.Z b (2 * n) ^ (n + 1) = t ^ n * S.Z b (2 * n) * S.Z b (2 * n - 2) ^ n := by
        rw [pow_succ]; nth_rewrite 1 [← htA]; rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right main hAn.le

/-- (F1) with the odd length: `Z_L³ ≤ (∑ |κ|^(L+1))² Z_{L-2}`. -/
theorem odd_lower (hb : 0 < b) (hL : 4 ≤ L) (he : Even L) :
    S.Z b L ^ 3 ≤ (∑' a, |S.κ b a| ^ (L + 1)) ^ 2 * S.Z b (L - 2) := by
  have e2 : Even (L - 2) := by obtain ⟨k, hk⟩ := he; exact ⟨k - 1, by omega⟩
  have hB := S.Z_pos hb (show 2 ≤ L by omega) he
  have s1 := S.summable_abs_pow hb (show 2 ≤ L - 2 by omega)
  have s2 := S.summable_abs_pow hb (show 2 ≤ L by omega)
  have s3 := S.summable_abs_pow hb (show 2 ≤ L + 1 by omega)
  set T := ∑' a, |S.κ b a| ^ (L + 1) with hT
  have T0 : 0 < T := by
    have h1 := s3.le_tsum 0 fun a _ => by positivity
    have h2 : 0 < |S.κ b 0| ^ (L + 1) := by have := S.top_pos b hb; positivity
    exact h2.trans_le h1
  set t := T / S.Z b L with ht
  have t0 : 0 < t := div_pos T0 hB
  have main : S.Z b L ≤ 2 / (3 * t) * T + t ^ 2 / 3 * S.Z b (L - 2) := by
    rw [S.Z_even hb (show 2 ≤ L - 2 by omega) e2, hT, ← tsum_mul_left, ← tsum_mul_left,
      ← Summable.tsum_add (s3.mul_left _) (s1.mul_left _), S.Z_even hb (show 2 ≤ L by omega) he]
    refine Summable.tsum_le_tsum (fun a => ?_) s2 ((s3.mul_left _).add (s1.mul_left _))
    have hk : 0 ≤ |S.κ b a| := abs_nonneg _
    generalize |S.κ b a| = k at *
    have q1 : k ^ L = k ^ (L - 2) * k ^ 2 := by rw [← pow_add]; congr 1; omega
    have q2 : k ^ (L + 1) = k ^ (L - 2) * k ^ 3 := by rw [← pow_add]; congr 1; omega
    rw [q1, q2]
    have hp : 0 ≤ k ^ (L - 2) := by positivity
    have c : k ^ 2 ≤ 2 / (3 * t) * k ^ 3 + t ^ 2 / 3 := by
      rw [← sub_nonneg]
      have : 2 / (3 * t) * k ^ 3 + t ^ 2 / 3 - k ^ 2 = (k - t) ^ 2 * (2 * k + t) / (3 * t) := by
        field_simp; ring
      rw [this]; positivity
    linarith [mul_le_mul_of_nonneg_left c hp]
  have q3 : 2 / (3 * t) * T = 2 / 3 * S.Z b L := by rw [ht]; field_simp
  rw [q3] at main
  have main' : S.Z b L ≤ t ^ 2 * S.Z b (L - 2) := by linarith
  have hB2 : 0 < S.Z b L ^ 2 := by positivity
  calc S.Z b L ^ 3 = S.Z b L ^ 2 * S.Z b L := by ring
    _ ≤ S.Z b L ^ 2 * (t ^ 2 * S.Z b (L - 2)) := mul_le_mul_of_nonneg_left main' hB2.le
    _ = T ^ 2 * S.Z b (L - 2) := by rw [ht]; field_simp

theorem eta_bound (hb : 0 < b) (hL : 4 ≤ L) (he : Even L) {η : ℝ} (h0 : 0 ≤ η)
    (h : S.Z b (L + 1) ^ 2 * S.Z b (L - 2) ≤ η ^ 2 * S.Z b L ^ 3) :
    S.Z b (L + 1) ≤ η * ∑' a, |S.κ b a| ^ (L + 1) := by
  have e2 : Even (L - 2) := by obtain ⟨k, hk⟩ := he; exact ⟨k - 1, by omega⟩
  have hA := S.Z_pos hb (show 2 ≤ L - 2 by omega) e2
  have T0 : 0 ≤ ∑' a, |S.κ b a| ^ (L + 1) := tsum_nonneg fun a => by positivity
  have h1 := h.trans (mul_le_mul_of_nonneg_left (S.odd_lower hb hL he) (sq_nonneg η))
  have h2 : S.Z b (L + 1) ^ 2 ≤ (η * ∑' a, |S.κ b a| ^ (L + 1)) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hA
    rw [mul_pow]; linarith
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq h2 (mul_nonneg h0 T0))

/-- The largest weight: `κ₀^L ≤ W Z_L`. -/
theorem top_weight (hb : 0 < b) (hL : 4 ≤ L) (he : Even L) {η : ℝ} (h0 : 0 ≤ η)
    (h : S.Z b (L + 1) ^ 2 * S.Z b (L - 2) ≤ η ^ 2 * S.Z b L ^ 3) :
    S.κ b 0 ^ L ≤ (1 + η) / 2 * S.Z b L := by
  have hα := S.top_pos b hb
  have h1 := S.eta_bound hb hL he h0 h
  have hL1 : 2 ≤ L + 1 := by omega
  obtain ⟨R, hZ, hR⟩ := S.Z_signed hb hL1 hα
  have s3 := S.summable_abs_pow hb hL1
  have hS : ∑' a, |S.κ b a| ^ (L + 1) = S.κ b 0 ^ (L + 1) * (1 + (|S.κ b 1| / S.κ b 0) ^ (L + 1) +
      rest 0 1 (fun a => (|S.κ b a| / S.κ b 0) ^ (L + 1))) := by
    have := tsum_split (S.summable_ratio hb hL1 (S.κ b 0)) (show (0 : ℕ) ≠ 1 by decide)
    rw [S.ratio_zero hb, one_pow] at this
    rw [← this, ← tsum_mul_left]; congr 1; funext a; rw [div_pow]; field_simp
  rw [div_self hα.ne', one_pow] at hZ
  have a1 : |(S.κ b 1 / S.κ b 0) ^ (L + 1)| = (|S.κ b 1| / S.κ b 0) ^ (L + 1) := by
    rw [abs_pow, abs_div, abs_of_pos hα]
  have hαL := pow_pos hα (L + 1)
  have c1 : 2 * S.κ b 0 ^ (L + 1) ≤ S.Z b (L + 1) + ∑' a, |S.κ b a| ^ (L + 1) := by
    rw [hZ, hS, ← mul_add]
    have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ 1 + (S.κ b 1 / S.κ b 0) ^ (L + 1) + R +
      (1 + (|S.κ b 1| / S.κ b 0) ^ (L + 1) + rest 0 1 (fun a => (|S.κ b a| / S.κ b 0) ^ (L + 1))) by
        linarith [neg_abs_le ((S.κ b 1 / S.κ b 0) ^ (L + 1)), neg_abs_le R]) hαL.le
    linarith
  have c2 : ∑' a, |S.κ b a| ^ (L + 1) ≤ S.κ b 0 * S.Z b L := by
    rw [S.Z_even hb (show 2 ≤ L by omega) he, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun a => ?_) s3 ((S.summable_abs_pow hb (by omega)).mul_left _)
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_right (S.abs_le_top hb a) (by positivity)
  have c3 : 2 * S.κ b 0 ^ (L + 1) ≤ (1 + η) * (S.κ b 0 * S.Z b L) :=
    c1.trans (by linarith [mul_le_mul_of_nonneg_left c2 (show 0 ≤ 1 + η by linarith)])
  refine le_of_mul_le_mul_left ?_ hα
  rw [pow_succ] at c3; linarith

/-- The weights `|κ_a|^L / Z_L`: first, second, rest and the sum of the squares. -/
theorem weights (hb : 0 < b) (hL : 2 ≤ L) (he : Even L) : ∃ w₀ w₁ r R₂ : ℝ,
    S.κ b 0 ^ L = w₀ * S.Z b L ∧ |S.κ b 1| ^ L = w₁ * S.Z b L ∧
    rest 0 1 (fun a => |S.κ b a| ^ L) = r * S.Z b L ∧ S.Z b (2 * L) = (w₀ ^ 2 + w₁ ^ 2 + R₂) * S.Z b L ^ 2 ∧
    0 < w₀ ∧ 0 ≤ w₁ ∧ w₁ ≤ w₀ ∧ 0 ≤ r ∧ w₀ + w₁ + r = 1 ∧ R₂ ≤ w₁ * r ∧ 0 ≤ R₂ := by
  have hZ := S.Z_pos hb hL he
  have hα := S.top_pos b hb
  have s1 := S.summable_abs_pow hb hL
  have hT : TopTwo (fun a => |S.κ b a| ^ L / S.Z b L) 0 1 := by
    have := ((S.topTwo hb one_pos).pow L)
    exact ⟨this.ne, fun a => by positivity,
      div_le_div_of_nonneg_right (by simpa using this.le) hZ.le,
      fun a h0 h1 => div_le_div_of_nonneg_right (by simpa using this.others a h0 h1) hZ.le⟩
  have s1' : Summable fun a => |S.κ b a| ^ L / S.Z b L := s1.div_const _
  have s2' := summable_pow hT.nonneg s1' (k := 2) (by norm_num)
  have e1 := tsum_split s1' hT.ne
  have e2 := tsum_split s2' hT.ne
  have hsum : ∑' a, |S.κ b a| ^ L / S.Z b L = 1 := by
    rw [tsum_div_const, ← S.Z_even hb hL he]; exact div_self hZ.ne'
  have hsq : ∑' a, (|S.κ b a| ^ L / S.Z b L) ^ 2 = S.Z b (2 * L) / S.Z b L ^ 2 := by
    simp only [div_pow, ← pow_mul]
    rw [tsum_div_const, mul_comm L 2, ← S.Z_even hb (by omega) (even_two_mul L)]
  rw [hsum] at e1
  rw [hsq, div_eq_iff (by positivity)] at e2
  have hr : rest 0 1 (fun a => |S.κ b a| ^ L / S.Z b L) = rest 0 1 (fun a => |S.κ b a| ^ L) / S.Z b L := by
    have := rest_mul (i₀ := 0) (i₁ := 1) (f := fun a => |S.κ b a| ^ L) (S.Z b L)⁻¹
    rw [div_eq_inv_mul, ← this]; congr 1; funext a; rw [div_eq_inv_mul]
  refine ⟨_, _, _, _, ?_, ?_, ?_, e2, ?_, hT.nonneg 1, hT.le, rest_nonneg fun a _ _ => hT.nonneg a, e1.symm,
    hT.rest_sq_le s1', rest_nonneg fun a _ _ => sq_nonneg _⟩
  · rw [S.abs_zero hb, div_mul_cancel₀ _ hZ.ne']
  · rw [div_mul_cancel₀ _ hZ.ne']
  · rw [hr, div_mul_cancel₀ _ hZ.ne']
  · rw [S.abs_zero hb]; positivity

/-- `Z_{2L} ≤ (1+η²)/2 Z_L²` if the largest weight is at most `(1+η)/2`. -/
theorem double_upper (hb : 0 < b) (hL : 2 ≤ L) (he : Even L) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (h : S.κ b 0 ^ L ≤ (1 + η) / 2 * S.Z b L) : S.Z b (2 * L) ≤ (1 + η ^ 2) / 2 * S.Z b L ^ 2 := by
  have hZ := S.Z_pos hb hL he
  obtain ⟨w₀, w₁, r, R₂, a1, -, -, a4, p0, p1, p2, p3, p4, p5, p6⟩ := S.weights hb hL he
  rw [a4]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [a1] at h
  have hW := le_of_mul_le_mul_right h hZ
  have h3 : w₀ ^ 2 + w₁ ^ 2 + R₂ ≤ w₀ ^ 2 + w₁ * (1 - w₀) := by
    have : 1 - w₀ = w₁ + r := by linarith
    rw [this]; linarith
  refine h3.trans ?_
  by_cases hc : 1 / 2 ≤ w₀
  · have h4 : w₁ * (1 - w₀) ≤ (1 - w₀) * (1 - w₀) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ (1 + η) / 2 - w₀ by linarith) (show 0 ≤ (1 + η) / 2 + w₀ - 1 by linarith)]
  · push Not at hc
    have h4 : w₁ * (1 - w₀) ≤ w₀ * (1 - w₀) := mul_le_mul_of_nonneg_right p2 (by linarith)
    nlinarith [sq_nonneg η]

end RingSystem

variable {S : RingSystem} {L : ℕ} {b : ℝ}

theorem short_double (hb : 0 < b) (hL : 4 ≤ L) (he : Even L) :
    S.Z b L ^ (L / 2 + 1) ≤ S.Z b (2 * L) * S.Z b (L - 2) ^ (L / 2) ∧ 0 < S.Z b (L - 2) ^ (L / 2) ∧
      S.Z b L ^ (L / 2 + 1) = S.Z b L ^ (L / 2 - 1) * S.Z b L ^ 2 := by
  obtain ⟨n, hn⟩ := he
  have h1 : L = 2 * n := by omega
  subst h1
  have h2 : 2 * n / 2 = n := by omega
  rw [h2]
  refine ⟨S.double_lower hb (by omega), pow_pos (S.Z_pos hb (by omega) ⟨n - 1, by omega⟩) _, ?_⟩
  rw [← pow_add]; congr 1; omega

/-- The data of the rule for one level from three ring lengths. -/
theorem OneTraces.data {p q η : ℝ} (hb : 0 < b) (hL : 4 ≤ L) (he : Even L) (T : OneTraces S L b p q η) :
    OneData S L b p q := by
  have h2b : 0 < 2 * b := by linarith
  have hL2 : 2 ≤ L := by omega
  obtain ⟨a1, a2, a3⟩ := short_double (S := S) hb hL he
  obtain ⟨b1, b2, -⟩ := short_double (S := S) h2b hL he
  have hU : S.Z b (2 * L) ≤ (1 + η ^ 2) / 2 * S.Z b L ^ 2 := by
    refine S.double_upper hb hL2 he T.eta_nonneg T.eta_le ?_
    rcases T.odd with h | h
    · rw [h]; have := S.top_pow_le hb hL2 he; linarith
    · exact S.top_weight hb hL he T.eta_nonneg h
  constructor
  · refine le_of_mul_le_mul_right ?_ a2
    refine le_trans ?_ a1
    rw [a3]
    linarith [mul_le_mul_of_nonneg_right T.length (sq_nonneg (S.Z b L))]
  · have c1 := T.temperature.trans b1
    have c2 : (1 - q) * ((1 + η ^ 2) / 2) ^ 2 * S.Z b L ^ 4 ≤ S.Z (2 * b) (2 * L) := le_of_mul_le_mul_right c1 b2
    by_cases hq : 0 ≤ 1 - q
    · have c3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (S.Z_nonneg _ _) hU 2) hq
      refine c3.trans (le_trans (le_of_eq ?_) c2)
      ring
    · push Not at hq
      exact (mul_nonpos_of_nonpos_of_nonneg hq.le (sq_nonneg _)).trans (S.Z_nonneg _ _)

/-- The data of the rule for two levels from three ring lengths. -/
theorem TwoTraces.data {u d e₁ e₂ v η W π : ℝ} (hb : 0 < b) (hL : 4 ≤ L) (he : Even L) (hd0 : 0 ≤ d)
    (T : TwoTraces S L b u d e₁ e₂ v η W π) : TwoData S L b u d e₁ e₂ v := by
  have h2b : 0 < 2 * b := by linarith
  have hL2 : 2 ≤ L := by omega
  have hα := S.top_pos b hb
  have hZ := S.Z_pos hb hL2 he
  have hZ2 : 0 < S.Z b L ^ 2 := by positivity
  obtain ⟨a1, a2, a3⟩ := short_double (S := S) hb hL he
  obtain ⟨b1, b2, -⟩ := short_double (S := S) h2b hL he
  have hW := S.top_weight hb hL he T.eta_nonneg T.odd
  have hU := S.double_upper hb hL2 he T.eta_nonneg T.eta_lt.le hW
  rw [← T.W_eq] at hW
  have hW1 : W < 1 := by rw [T.W_eq]; linarith [T.eta_lt]
  obtain ⟨w₀, w₁, r, R₂, q0, q1, q2, q3, p0, p1, p2, p3, p4, p5, p6⟩ := S.weights hb hL2 he
  rw [q0] at hW
  have hwW := le_of_mul_le_mul_right hW hZ
  have hπ : π ≤ w₀ ^ 2 + w₁ ^ 2 + R₂ := by
    refine le_of_mul_le_mul_right ?_ hZ2
    rw [← q3]
    refine le_of_mul_le_mul_right ?_ a2
    refine le_trans ?_ a1
    rw [a3]; linarith [mul_le_mul_of_nonneg_right T.length (sq_nonneg (S.Z b L))]
  have hP : w₀ ^ 2 + w₁ ^ 2 + R₂ ≤ w₀ ^ 2 + w₁ * (1 - w₀) := by
    have : 1 - w₀ = w₁ + r := by linarith
    rw [this]; linarith
  have hw1 : 0 < 1 - w₀ := by linarith
  have hπw : π ≤ w₀ := by
    have := mul_le_mul_of_nonneg_right p2 hw1.le; linarith
  have π0 := T.pi_pos
  -- the rest
  have conv : 1 - π - 2 * w₀ * (1 - w₀) ≤ u * π * (1 - w₀) := by
    rcases (hπw.trans hwW).eq_or_lt with h | h
    · have : w₀ = π := by linarith
      rw [this]; exact T.rest_pi
    · have k1 := mul_le_mul_of_nonneg_left T.rest_pi (show 0 ≤ W - w₀ by linarith)
      have k2 := mul_le_mul_of_nonneg_left T.rest_W (show 0 ≤ w₀ - π by linarith)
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
  -- the second weight
  have hsec : (1 - d) * w₀ ≤ w₁ := by
    by_cases hd1 : d ≤ 1
    · refine le_of_mul_le_mul_right ?_ hw1
      have k1 := mul_nonneg (show 0 ≤ W - w₀ by linarith)
        (add_nonneg (show 0 ≤ 1 - d by linarith) (mul_nonneg hd0 (show 0 ≤ W + w₀ by linarith)))
      linarith [T.second]
    · push Not at hd1
      exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) p0.le).trans p1
  have hαL := pow_pos hα L
  have hrest : rest 0 1 (fun a => (|S.κ b a| / S.κ b 0) ^ L) ≤ u := by
    have : (fun a => (|S.κ b a| / S.κ b 0) ^ L) = fun a => (S.κ b 0 ^ L)⁻¹ * |S.κ b a| ^ L := by
      funext a; rw [div_pow, div_eq_inv_mul]
    rw [this, rest_mul, inv_mul_le_iff₀ hαL, q0, q2]
    linarith [mul_le_mul_of_nonneg_right hru hZ.le]
  refine ⟨?_, ?_, ?_, T.upper, T.upper', ?_⟩
  · -- the sign
    by_contra hc; push Not at hc
    have hL1 : 2 ≤ L + 1 := by omega
    have h1 := S.eta_bound hb hL he T.eta_nonneg T.odd
    obtain ⟨R, hZ1, hR⟩ := S.Z_signed hb hL1 hα
    have hS : ∑' a, |S.κ b a| ^ (L + 1) = S.κ b 0 ^ (L + 1) * (1 + (|S.κ b 1| / S.κ b 0) ^ (L + 1) +
        rest 0 1 (fun a => (|S.κ b a| / S.κ b 0) ^ (L + 1))) := by
      have := tsum_split (S.summable_ratio hb hL1 (S.κ b 0)) (show (0 : ℕ) ≠ 1 by decide)
      rw [S.ratio_zero hb, one_pow] at this
      rw [← this, ← tsum_mul_left]; congr 1; funext a; rw [div_pow]; field_simp
    have c1 : rest 0 1 (fun a => (|S.κ b a| / S.κ b 0) ^ (L + 1)) ≤ u :=
      (rest_mono (S.summable_ratio hb hL1 _) (S.summable_ratio hb hL2 _) fun a _ _ =>
        pow_le_pow_of_le_one (by positivity) (S.ratio_le_one hb a) (by omega)).trans hrest
    rw [div_self hα.ne', one_pow] at hZ1
    rw [hS, hZ1, abs_of_nonneg hc] at h1
    have hαL1 := pow_pos hα (L + 1)
    have h2 : 1 + (S.κ b 1 / S.κ b 0) ^ (L + 1) + R ≤ η * (1 + (S.κ b 1 / S.κ b 0) ^ (L + 1) +
        rest 0 1 (fun a => (|S.κ b a| / S.κ b 0) ^ (L + 1))) := by
      refine le_of_mul_le_mul_left ?_ hαL1; linarith
    have c2 : 0 ≤ (S.κ b 1 / S.κ b 0) ^ (L + 1) := by positivity
    have c3 : 0 ≤ rest 0 1 (fun a => (|S.κ b a| / S.κ b 0) ^ (L + 1)) := rest_nonneg fun a _ _ => by positivity
    have c4 := (abs_le.1 hR).1
    have c5 := T.sign
    rw [T.W_eq] at c5
    have c6 : 0 < 1 - η := by linarith [T.eta_lt]
    nlinarith [mul_nonneg c6.le c2, mul_nonneg c6.le c3]
  · rw [div_pow, le_div_iff₀ hαL, q0, q1]
    linarith [mul_le_mul_of_nonneg_right hsec hZ.le]
  · rw [← rest_nat (S.summable_ratio hb hL2 _)]; exact hrest
  · have c1 : (1 - v) * (1 + η ^ 2) ^ 2 * S.Z b L ^ 4 ≤ 8 * S.Z (2 * b) (2 * L) := by
      refine le_of_mul_le_mul_right ?_ b2
      refine T.temperature.trans ?_; linarith
    by_cases hv : 0 ≤ 1 - v
    · have c3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (S.Z_nonneg _ _) hU 2) hv
      refine c3.trans ?_
      have : (1 - v) * ((1 + η ^ 2) / 2 * S.Z b L ^ 2) ^ 2 = (1 - v) * (1 + η ^ 2) ^ 2 * S.Z b L ^ 4 / 4 := by ring
      rw [this]; linarith
    · push Not at hv
      have := mul_nonpos_of_nonpos_of_nonneg hv.le (sq_nonneg (S.Z b (2 * L)))
      linarith [S.Z_nonneg (2 * b) (2 * L)]

end TwoLevel
