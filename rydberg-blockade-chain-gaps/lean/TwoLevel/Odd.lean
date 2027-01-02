import TwoLevel.Point

/-! Point 2 of Theorem 2: the odd ring of `2L + 1` sites shows that `κ₁(2b)` is negative. -/

namespace TwoLevel

variable {S : RingSystem} {L : ℕ} {b u d σ s u₂ d₂ : ℝ}

theorem RingSystem.summable_signed (S : RingSystem) (hb : 0 < b) {N : ℕ} (hN : 2 ≤ N) (c : ℝ) (hc : 0 < c) :
    Summable fun a => (S.κ b a / c) ^ N := by
  refine Summable.of_norm ?_
  refine (S.summable_ratio hb hN c).congr fun a => ?_
  rw [Real.norm_eq_abs, abs_pow, abs_div, abs_of_pos hc]

theorem RingSystem.Z_signed (S : RingSystem) (hb : 0 < b) {N : ℕ} (hN : 2 ≤ N) {c : ℝ} (hc : 0 < c) :
    ∃ R, S.Z b N = c ^ N * ((S.κ b 0 / c) ^ N + (S.κ b 1 / c) ^ N + R) ∧
      |R| ≤ rest 0 1 (fun a => (|S.κ b a| / c) ^ N) := by
  have hs := S.summable_signed hb hN c hc
  have ha := S.summable_ratio hb hN c
  have hle : ∀ a, |(S.κ b a / c) ^ N| = (|S.κ b a| / c) ^ N := fun a => by
    rw [abs_pow, abs_div, abs_of_pos hc]
  refine ⟨rest 0 1 (fun a => (S.κ b a / c) ^ N), ?_, abs_le.2 ⟨?_, ?_⟩⟩
  · rw [← tsum_split hs (by decide), S.Z_eq hb hN, ← tsum_mul_left]; congr 1; funext a
    rw [div_pow]; field_simp
  · have := rest_mono (i₀ := 0) (i₁ := 1) (ha.mul_left (-1)) hs fun a _ _ => by
      have := neg_abs_le ((S.κ b a / c) ^ N); rw [hle] at this; linarith
    rw [rest_mul] at this; linarith
  · exact rest_mono hs ha fun a _ _ => by rw [← hle]; exact le_abs_self _

theorem odd_step (hb : 0 < b) (hL : 2 ≤ L) (hneg : S.κ b 1 < 0) (h : Pair S L b u d σ s)
    {A B C U V x : ℝ} (n : OddNum L u d σ s A B C U V x u₂ d₂) :
    S.κ (2 * b) 1 < 0 ∧ 1 - d₂ ≤ (|S.κ (2 * b) 1| / S.κ (2 * b) 0) ^ L ∧
      rest 0 1 (fun a => (|S.κ (2 * b) a| / S.κ (2 * b) 0) ^ L) ≤ u₂ := by
  have h2b : 0 < 2 * b := by linarith
  have hα := S.top_pos b hb
  have hα2 := pow_pos hα 2
  have hβ := S.top_pos _ h2b
  have hL1 : 1 ≤ L := by omega
  have hM2 : 2 ≤ 2 * L + 1 := by omega
  have hMo : Odd (2 * L + 1) := ⟨L, rfl⟩
  have hX10 : ((|S.κ (2 * b) 1| / S.κ b 0 ^ 2) ^ L) ^ 2 ≤ ((|S.κ (2 * b) 0| / S.κ b 0 ^ 2) ^ L) ^ 2 :=
    (((S.topTwo h2b hα2).pow L).pow 2).le
  have k1 : A ≤ (|S.κ b 1| / S.κ b 0) ^ (2 * L + 1) :=
    le_pow_of_pow_le (m := 1) hL1 n.A0 (by positivity) (z := 1 - d) (by linarith [h.d1])
      (by simpa using n.hA) (by simpa using h.hd) le_rfl
  have y0 : B ≤ (|S.κ (2 * b) 0| / S.κ b 0 ^ 2) ^ (2 * L + 1) :=
    le_pow_of_pow_le (m := 2) hL1 n.B0.le (by positivity) (z := σ / 2) (by linarith [h.σ0]) n.hB
      (by linarith [h.hσ]) (by norm_num)
  have y1 : C ≤ (|S.κ (2 * b) 1| / S.κ b 0 ^ 2) ^ (2 * L + 1) :=
    le_pow_of_pow_le (m := 2) hL1 n.C0 (by positivity) (z := σ - 1) (by linarith [n.σ1]) n.hC
      h.hσ1 (by norm_num)
  have kr := rest_odd_le (fun a => by positivity) (S.ratio_le_one hb) hL1 (S.summable_ratio hb hL _) h.hu n.U0 n.hU
  have yr := rest_odd_le (fun a => by positivity) (S.ratio_two_le_one hb) hL1 (S.summable_ratio h2b hL _)
    h.hs n.V0 n.hV
  obtain ⟨R, hZ, hR⟩ := S.Z_signed hb hM2 hα
  obtain ⟨R', hZ', hR'⟩ := S.Z_signed h2b hM2 hα2
  have hF2 := S.Z_two_le hb hM2
  have hZ0 := S.Z_nonneg b (2 * L + 1)
  have s0 : (S.κ b 0 / S.κ b 0) ^ (2 * L + 1) = 1 := by rw [div_self hα.ne', one_pow]
  have s1 : (S.κ b 1 / S.κ b 0) ^ (2 * L + 1) = -(|S.κ b 1| / S.κ b 0) ^ (2 * L + 1) := by
    rw [abs_of_neg hneg, neg_div, hMo.neg_pow, neg_neg]
  have s2 : (S.κ (2 * b) 0 / S.κ b 0 ^ 2) ^ (2 * L + 1) = (|S.κ (2 * b) 0| / S.κ b 0 ^ 2) ^ (2 * L + 1) := by
    rw [S.abs_zero h2b]
  rw [s0, s1] at hZ
  rw [s2] at hZ'
  have hp : 0 < S.κ b 0 ^ (2 * L + 1) := by positivity
  have hp2 : 0 < (S.κ b 0 ^ 2) ^ (2 * L + 1) := by positivity
  have z0 : 0 ≤ 1 + -(|S.κ b 1| / S.κ b 0) ^ (2 * L + 1) + R := by
    rw [hZ] at hZ0; exact nonneg_of_mul_nonneg_right hZ0 hp
  have z1 : 1 + -(|S.κ b 1| / S.κ b 0) ^ (2 * L + 1) + R ≤ 1 - A + U := by
    linarith [le_abs_self R]
  have z2 := pow_le_pow_left₀ z0 z1 2
  have z3 : (|S.κ (2 * b) 0| / S.κ b 0 ^ 2) ^ (2 * L + 1) + (S.κ (2 * b) 1 / S.κ b 0 ^ 2) ^ (2 * L + 1) + R' ≤
      (1 - A + U) ^ 2 := by
    refine le_trans ?_ z2
    refine le_of_mul_le_mul_left ?_ hp2
    rw [← hZ']; refine hF2.trans (le_of_eq ?_)
    rw [hZ, mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 * L + 1) 2]
  have hR'' := (abs_le.1 (hR'.trans yr)).1
  have neg2 : S.κ (2 * b) 1 < 0 := by
    by_contra hc; push Not at hc
    have : (S.κ (2 * b) 1 / S.κ b 0 ^ 2) ^ (2 * L + 1) = (|S.κ (2 * b) 1| / S.κ b 0 ^ 2) ^ (2 * L + 1) := by
      rw [abs_of_nonneg hc]
    rw [this] at z3; linarith [n.star]
  have s3 : (S.κ (2 * b) 1 / S.κ b 0 ^ 2) ^ (2 * L + 1) = -(|S.κ (2 * b) 1| / S.κ b 0 ^ 2) ^ (2 * L + 1) := by
    rw [abs_of_neg neg2, neg_div, hMo.neg_pow, neg_neg]
  rw [s3] at z3
  have q1 : |S.κ (2 * b) 1| / S.κ b 0 ^ 2 = |S.κ (2 * b) 1| / S.κ (2 * b) 0 * (|S.κ (2 * b) 0| / S.κ b 0 ^ 2) := by
    rw [S.abs_zero h2b]; field_simp
  have hϱ : 0 ≤ |S.κ (2 * b) 1| / S.κ (2 * b) 0 := by positivity
  have hY : 0 < |S.κ (2 * b) 0| / S.κ b 0 ^ 2 := by rw [S.abs_zero h2b]; positivity
  refine ⟨neg2, ?_, ?_⟩
  · rw [q1, mul_pow] at z3
    have hY' := pow_pos hY (2 * L + 1)
    have x1 : 0 ≤ 1 - x := by
      by_contra hc; push Not at hc
      linarith [mul_pos (neg_pos.2 hc) n.B0, n.hx, n.V0, sq_nonneg (1 - A + U)]
    have x2 : x ≤ (|S.κ (2 * b) 1| / S.κ (2 * b) 0) ^ (2 * L + 1) := by
      refine le_of_mul_le_mul_right ?_ hY'
      linarith [mul_le_mul_of_nonneg_left y0 x1, n.hx]
    refine (pow_le_pow_iff_left₀ (by linarith [n.d₂1]) (by positivity) (show 2 * L + 1 ≠ 0 by omega)).1 ?_
    calc (1 - d₂) ^ (2 * L + 1) ≤ x ^ L := n.hd₂
      _ ≤ ((|S.κ (2 * b) 1| / S.κ (2 * b) 0) ^ (2 * L + 1)) ^ L := pow_le_pow_left₀ n.x0 x2 L
      _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm L (2 * L + 1)]
  · have q2 : (fun a => (|S.κ (2 * b) a| / S.κ (2 * b) 0) ^ L) =
        fun a => ((|S.κ (2 * b) 0| / S.κ b 0 ^ 2) ^ L)⁻¹ * (|S.κ (2 * b) a| / S.κ b 0 ^ 2) ^ L := by
      funext a
      have : |S.κ (2 * b) a| / S.κ (2 * b) 0 = (|S.κ (2 * b) 0| / S.κ b 0 ^ 2)⁻¹ * (|S.κ (2 * b) a| / S.κ b 0 ^ 2) := by
        rw [S.abs_zero h2b]; field_simp
      rw [this, mul_pow, inv_pow]
    have hX0 := pow_pos hY L
    rw [q2, rest_mul, inv_mul_le_iff₀ hX0]
    refine h.hs.trans ?_
    have c1 : s ^ 2 ≤ ((|S.κ (2 * b) 0| / S.κ b 0 ^ 2) ^ L * u₂) ^ 2 := by
      have c2 : σ / 2 ≤ ((|S.κ (2 * b) 0| / S.κ b 0 ^ 2) ^ L) ^ 2 := by linarith [h.hσ]
      have c3 := mul_le_mul_of_nonneg_left c2 (sq_nonneg u₂)
      rw [mul_pow]; linarith [n.hu₂]
    exact (le_abs_self s).trans (abs_le_of_sq_le_sq c1 (mul_nonneg hX0.le n.u₂0))

/-! ### Numbers that do not contain `L` -/

theorem free_pow {a z : ℝ} (hL : 2 ≤ L) (a0 : 0 ≤ a) (z0 : 0 ≤ z) (z1 : z ≤ 1) (h : a ^ 2 ≤ z ^ 5) :
    a ^ L ≤ z ^ (2 * L + 1) := by
  refine (pow_le_pow_iff_left₀ (pow_nonneg a0 _) (pow_nonneg z0 _) (two_ne_zero)).1 ?_
  calc (a ^ L) ^ 2 = (a ^ 2) ^ L := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (z ^ 5) ^ L := pow_le_pow_left₀ (sq_nonneg a) h L
    _ = z ^ (5 * L) := by rw [← pow_mul]
    _ ≤ z ^ ((2 * L + 1) * 2) := pow_le_pow_of_le_one z0 z1 (by omega)
    _ = (z ^ (2 * L + 1)) ^ 2 := by rw [← pow_mul]

theorem free_rest {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) : u ^ (2 * L + 1) ≤ (u ^ 2) ^ L := by
  rw [← pow_mul]; exact pow_le_pow_of_le_one u0 u1 (by omega)

/-- The exponent `2 + 1/L` replaced by `5/2` where a power is bounded from below and by `2` elsewhere. -/
structure FreeNum (u d σ s A B C x u₂ d₂ : ℝ) : Prop where
  A0 : 0 ≤ A
  hA : A ^ 2 ≤ (1 - d) ^ 5
  d0 : 0 ≤ d
  d1 : d ≤ 1
  B0 : 0 < B
  hB : B ^ 4 ≤ (σ / 2) ^ 5
  C0 : 0 ≤ C
  hC : C ^ 4 ≤ (σ - 1) ^ 5
  σ1 : 1 ≤ σ
  σ2 : σ ≤ 2
  u0 : 0 ≤ u
  u1 : u ≤ 1
  s0 : 0 ≤ s
  s1 : s ≤ 1
  star : (1 - A + u ^ 2) ^ 2 < B + C - s ^ 2
  hx : x * B ≤ B - s ^ 2 - (1 - A + u ^ 2) ^ 2
  hd₂ : (1 - d₂) ^ 2 ≤ x
  d₂0 : 0 ≤ d₂
  d₂1 : d₂ ≤ 1
  u₂0 : 0 ≤ u₂
  hu₂ : 2 * s ^ 2 ≤ u₂ ^ 2 * σ

theorem FreeNum.odd {A B C x : ℝ} (n : FreeNum u d σ s A B C x u₂ d₂) (hL : 2 ≤ L) :
    OddNum L u d σ s A B C (u ^ 2) (s ^ 2) x u₂ d₂ where
  A0 := n.A0
  hA := free_pow hL n.A0 (by linarith [n.d1]) (by linarith [n.d0]) n.hA
  B0 := n.B0
  hB := by
    rw [pow_mul]
    exact free_pow hL (sq_nonneg B) (by linarith [n.σ1]) (by linarith [n.σ2]) (by rw [← pow_mul]; exact n.hB)
  C0 := n.C0
  hC := by
    rw [pow_mul]
    exact free_pow hL (sq_nonneg C) (by linarith [n.σ1]) (by linarith [n.σ2]) (by rw [← pow_mul]; exact n.hC)
  σ1 := n.σ1
  U0 := sq_nonneg u
  hU := free_rest n.u0 n.u1
  V0 := sq_nonneg s
  hV := free_rest n.s0 n.s1
  star := n.star
  x0 := (sq_nonneg _).trans n.hd₂
  hx := n.hx
  hd₂ := (free_rest (by linarith [n.d₂1]) (by linarith [n.d₂0])).trans (pow_le_pow_left₀ (sq_nonneg _) n.hd₂ L)
  d₂1 := n.d₂1
  u₂0 := n.u₂0
  hu₂ := n.hu₂

end TwoLevel
