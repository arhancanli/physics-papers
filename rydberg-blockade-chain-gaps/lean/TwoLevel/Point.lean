import TwoLevel.Spectra

/-! Points 1 and 2 of Theorem 2: from the data at `(L, b)` to the operator at `2b`. -/

namespace TwoLevel

/-- Numbers of point 1: `S` bounds `∑ X²` from below, `G` bounds `∑ X(1-X)` from above, `s` bounds the rest. -/
structure PointNum (u d e v G Sq s : ℝ) : Prop where
  d1 : d ≤ 1
  e1 : 0 ≤ 1 + e
  v1 : 0 ≤ 1 - v
  hS : 2 * Sq ≤ (1 - v) * (1 + (1 - d) ^ 2) ^ 2
  hG : (1 + e) * (2 + u) ^ 2 - (1 - v) * (1 + (1 - d) ^ 2) ^ 2 ≤ 2 * G ∨
    ((1 + e) * (2 + u) ≤ 2 * (1 - v) * ((1 - d) * (1 + (1 - d) ^ 2)) ∧
      (1 + e) * (2 - d + u) ^ 2 - (1 - v) * (1 + (1 - d) ^ 2) ^ 2 ≤ 2 * G)
  G4 : G < 1 / 4
  S1 : (1 + e) * (2 + u) ^ 2 < 6 - 4 * G
  hs : G ≤ s * (1 - 2 * G)

theorem PointNum.bounds {u d e v G Sq s A r : ℝ} (n : PointNum u d e v G Sq s) (h1 : 1 - d ≤ A) (h2 : A ≤ 1)
    (r0 : 0 ≤ r) (hr : r ≤ u) :
    (1 + e) * (1 + A + r) ^ 2 ≤ (1 + e) * (2 + u) ^ 2 ∧ 2 * Sq ≤ (1 - v) * (1 + A ^ 2) ^ 2 ∧
      (1 + e) * (1 + A + r) ^ 2 - (1 - v) * (1 + A ^ 2) ^ 2 ≤ 2 * G := by
  obtain ⟨d1, e1, v1, hS, hG, -, -, -⟩ := n
  have a0 : 0 ≤ 1 - d := by linarith
  have a1 : (1 + A + r) ^ 2 ≤ (2 + u) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have a2 : (1 - d) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ a0 h1 2
  have a3 : (1 + (1 - d) ^ 2) ^ 2 ≤ (1 + A ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have b1 := mul_le_mul_of_nonneg_left a1 e1
  have b2 := mul_le_mul_of_nonneg_left a3 v1
  refine ⟨b1, by linarith, ?_⟩
  rcases hG with hG | ⟨hc, hG⟩
  · linarith
  · refine le_trans ?_ hG
    have a4 : (1 + A + r) ^ 2 ≤ (1 + A + u) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have b3 := mul_le_mul_of_nonneg_left a4 e1
    -- g(d) - g(δ) = (d-δ) { ... } with δ = 1 - A
    have c1 : (1 + e) * (3 + A - d + 2 * u) ≤ (1 + e) * (2 * (2 + u)) :=
      mul_le_mul_of_nonneg_left (by linarith) e1
    have c2 : 2 * (1 - d) * (2 * (1 + (1 - d) ^ 2)) ≤ (1 + A - d) * (2 + A ^ 2 + (1 - d) ^ 2) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    have c3 := mul_le_mul_of_nonneg_left c2 v1
    have c4 : 0 ≤ (A - (1 - d)) * ((1 - v) * ((1 + A - d) * (2 + A ^ 2 + (1 - d) ^ 2)) -
        (1 + e) * (3 + A - d + 2 * u)) := mul_nonneg (by linarith) (by linarith)
    linarith

variable {S : RingSystem} {L : ℕ} {b u d e v G Sq s σ u₂ d₂ : ℝ}

/-- Point 1 of Theorem 2. -/
theorem point (hb : 0 < b) (hL : 2 ≤ L) (he : Even L)
    (hu : rest 0 1 (fun a => (|S.κ b a| / S.κ b 0) ^ L) ≤ u) (hd : 1 - d ≤ (|S.κ b 1| / S.κ b 0) ^ L)
    (h1 : 2 * S.Z (2 * b) L ≤ (1 + e) * S.Z b L ^ 2)
    (h2 : (1 - v) * S.Z b (2 * L) ^ 2 ≤ 2 * S.Z (2 * b) (2 * L)) (n : PointNum u d e v G Sq s)
    (hσ0 : 0 ≤ σ) (hσ : σ + s ^ 2 ≤ Sq) : Pair S L b u d σ s := by
  have h2b : 0 < 2 * b := by linarith
  have hα := S.top_pos b hb
  have hα2 := pow_pos hα 2
  have hL2 : 2 ≤ 2 * L := by omega
  have he2 : Even (2 * L) := even_two_mul L
  have sA := S.summable_ratio hb hL (S.κ b 0)
  have sA2 := S.summable_ratio hb hL2 (S.κ b 0)
  have sX := S.summable_ratio h2b hL (S.κ b 0 ^ 2)
  have sX2 := S.summable_ratio h2b hL2 (S.κ b 0 ^ 2)
  have hX : TopTwo (fun a => (|S.κ (2 * b) a| / S.κ b 0 ^ 2) ^ L) 0 1 := (S.topTwo h2b hα2).pow L
  rw [S.Z_ratio hb hL he hα, S.Z_ratio h2b hL he hα2, tsum_split sA (show (0 : ℕ) ≠ 1 by decide),
    S.ratio_zero hb, one_pow] at h1
  rw [S.Z_ratio hb hL2 he2 hα, S.Z_ratio h2b hL2 he2 hα2, tsum_split sA2 (show (0 : ℕ) ≠ 1 by decide),
    S.ratio_zero hb, one_pow] at h2
  have r0 : 0 ≤ rest 0 1 (fun a => (|S.κ b a| / S.κ b 0) ^ L) := rest_nonneg fun a _ _ => by positivity
  have r0' : 0 ≤ rest 0 1 (fun a => (|S.κ b a| / S.κ b 0) ^ (2 * L)) := rest_nonneg fun a _ _ => by positivity
  have hA1 : (|S.κ b 1| / S.κ b 0) ^ L ≤ 1 := pow_le_one₀ (by positivity) (S.ratio_le_one hb 1)
  obtain ⟨n1, n2, n3⟩ := n.bounds hd hA1 r0 hu
  have q : (|S.κ b 1| / S.κ b 0) ^ (2 * L) = ((|S.κ b 1| / S.κ b 0) ^ L) ^ 2 := by rw [← pow_mul, mul_comm]
  have qX : ∑' a, (|S.κ (2 * b) a| / S.κ b 0 ^ 2) ^ (2 * L) =
      ∑' a, ((|S.κ (2 * b) a| / S.κ b 0 ^ 2) ^ L) ^ 2 := by
    congr 1; funext a; rw [← pow_mul, mul_comm L 2]
  rw [q, qX] at h2
  have hp1 : 0 < (S.κ b 0 ^ 2) ^ L := by positivity
  have hp2 : 0 < (S.κ b 0 ^ 2) ^ (2 * L) := by positivity
  have k1 : 2 * ∑' a, (|S.κ (2 * b) a| / S.κ b 0 ^ 2) ^ L ≤
      (1 + e) * (1 + (|S.κ b 1| / S.κ b 0) ^ L + rest 0 1 (fun a => (|S.κ b a| / S.κ b 0) ^ L)) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hp1
    have q1 : (S.κ b 0 ^ 2) ^ L = (S.κ b 0 ^ L) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
    calc _ = 2 * ((S.κ b 0 ^ 2) ^ L * ∑' a, (|S.κ (2 * b) a| / S.κ b 0 ^ 2) ^ L) := by ring
      _ ≤ _ := h1
      _ = _ := by rw [q1]; ring
  have k2 : (1 - v) * (1 + ((|S.κ b 1| / S.κ b 0) ^ L) ^ 2) ^ 2 ≤
      2 * ∑' a, ((|S.κ (2 * b) a| / S.κ b 0 ^ 2) ^ L) ^ 2 := by
    have j0 : (1 + ((|S.κ b 1| / S.κ b 0) ^ L) ^ 2) ^ 2 ≤
        (1 + ((|S.κ b 1| / S.κ b 0) ^ L) ^ 2 + rest 0 1 (fun a => (|S.κ b a| / S.κ b 0) ^ (2 * L))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    refine (mul_le_mul_of_nonneg_left j0 n.v1).trans ?_
    refine le_of_mul_le_mul_right ?_ hp2
    have q1 : (S.κ b 0 ^ 2) ^ (2 * L) = (S.κ b 0 ^ (2 * L)) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
    calc _ = (1 - v) * (S.κ b 0 ^ (2 * L) * (1 + ((|S.κ b 1| / S.κ b 0) ^ L) ^ 2 +
          rest 0 1 (fun a => (|S.κ b a| / S.κ b 0) ^ (2 * L)))) ^ 2 := by rw [q1]; ring
      _ ≤ _ := h2
      _ = _ := by ring
  have h := lemma_sq hX sX (pow_le_one₀ (by positivity) (S.ratio_two_le_one hb 0))
    (S₁ := (1 + e) * (2 + u) ^ 2 / 2) (S₂ := Sq) (G := G) (s := s)
    (by linarith) (by linarith) (by linarith) n.G4 (by linarith [n.S1]) n.hs
  exact ⟨hu, hd, n.d1, h.1, by linarith [h.2.1], by linarith [h.2.2], hσ0⟩

/-- Numbers of point 2, with the powers `2 + 1/L` written as integer powers: `A`, `B`, `C` bound
`(1-d)^(2+1/L)`, `(σ/2)^(1+1/(2L))`, `(σ-1)^(1+1/(2L))` from below, `U`, `V` bound `u^(2+1/L)`, `s^(2+1/L)`. -/
structure OddNum (L : ℕ) (u d σ s A B C U V x u₂ d₂ : ℝ) : Prop where
  A0 : 0 ≤ A
  hA : A ^ L ≤ (1 - d) ^ (2 * L + 1)
  B0 : 0 < B
  hB : B ^ (2 * L) ≤ (σ / 2) ^ (2 * L + 1)
  C0 : 0 ≤ C
  hC : C ^ (2 * L) ≤ (σ - 1) ^ (2 * L + 1)
  σ1 : 1 ≤ σ
  U0 : 0 ≤ U
  hU : u ^ (2 * L + 1) ≤ U ^ L
  V0 : 0 ≤ V
  hV : s ^ (2 * L + 1) ≤ V ^ L
  star : (1 - A + U) ^ 2 < B + C - V
  x0 : 0 ≤ x
  hx : x * B ≤ B - V - (1 - A + U) ^ 2
  hd₂ : (1 - d₂) ^ (2 * L + 1) ≤ x ^ L
  d₂1 : d₂ ≤ 1
  u₂0 : 0 ≤ u₂
  hu₂ : 2 * s ^ 2 ≤ u₂ ^ 2 * σ

theorem rest_odd_le {y : ℕ → ℝ} (h0 : ∀ i, 0 ≤ y i) (h1 : ∀ i, y i ≤ 1) (hL : 1 ≤ L)
    (hs : Summable fun i => y i ^ L) (ht : rest 0 1 (fun i => y i ^ L) ≤ s) {V : ℝ} (V0 : 0 ≤ V)
    (hV : s ^ (2 * L + 1) ≤ V ^ L) : rest 0 1 (fun i => y i ^ (2 * L + 1)) ≤ V := by
  have hp : ∀ i, 0 ≤ y i ^ L := fun i => pow_nonneg (h0 i) _
  have hs0 : 0 ≤ s := (rest_nonneg fun i _ _ => hp i).trans ht
  have hsM := summable_pow_ge h0 h1 (show L ≤ 2 * L + 1 by omega) hs
  rcases hs0.eq_or_lt with h | h
  · refine le_trans (le_of_eq ?_) V0
    have hz : ∀ i, i ≠ 0 → i ≠ 1 → y i ^ L ≤ 0 := fun i hi0 hi1 => by
      have := le_rest hs (i₀ := 0) (i₁ := 1) (fun i _ _ => hp i) hi0 hi1; linarith
    refine le_antisymm ?_ (rest_nonneg fun i _ _ => pow_nonneg (h0 i) _)
    have := rest_mono hsM (summable_zero) (i₀ := 0) (i₁ := 1) (g := fun _ => (0 : ℝ)) fun i hi0 hi1 => by
      have e : y i ^ (2 * L + 1) = y i ^ L * y i ^ (L + 1) := by rw [← pow_add]; congr 1; omega
      rw [e]; exact mul_nonpos_of_nonpos_of_nonneg (hz i hi0 hi1) (pow_nonneg (h0 i) _)
    refine this.trans (le_of_eq ?_)
    unfold rest; simp
  · have hc : ∀ i, i ≠ 0 → i ≠ 1 → y i ^ (L + 1) ≤ V / s := fun i hi0 hi1 => by
      have c1 := (le_rest hs (i₀ := 0) (i₁ := 1) (fun i _ _ => hp i) hi0 hi1).trans ht
      refine (pow_le_pow_iff_left₀ (pow_nonneg (h0 i) _) (by positivity) (show L ≠ 0 by omega)).1 ?_
      rw [div_pow, le_div_iff₀ (by positivity)]
      calc (y i ^ (L + 1)) ^ L * s ^ L = (y i ^ L) ^ (L + 1) * s ^ L := by rw [← pow_mul, ← pow_mul, mul_comm L]
        _ ≤ s ^ (L + 1) * s ^ L := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hp i) c1 _) (by positivity)
        _ = s ^ (2 * L + 1) := by rw [← pow_add]; congr 1; omega
        _ ≤ V ^ L := hV
    calc rest 0 1 (fun i => y i ^ (2 * L + 1)) ≤ rest 0 1 (fun i => V / s * y i ^ L) := by
          refine rest_mono hsM (hs.mul_left _) fun i hi0 hi1 => ?_
          have e : y i ^ (2 * L + 1) = y i ^ (L + 1) * y i ^ L := by rw [← pow_add]; congr 1; omega
          rw [e]; exact mul_le_mul_of_nonneg_right (hc i hi0 hi1) (hp i)
      _ = V / s * rest 0 1 (fun i => y i ^ L) := rest_mul _
      _ ≤ V / s * s := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = V := by field_simp

theorem le_pow_of_pow_le {A k : ℝ} (hL : 1 ≤ L) {m M : ℕ} (A0 : 0 ≤ A) (k0 : 0 ≤ k) {z : ℝ} (z0 : 0 ≤ z)
    (h : A ^ (m * L) ≤ z ^ M) (hz : z ≤ (k ^ L) ^ m) (hm : 1 ≤ m) : A ≤ k ^ M := by
  refine (pow_le_pow_iff_left₀ A0 (pow_nonneg k0 _) (show m * L ≠ 0 by positivity)).1 ?_
  calc A ^ (m * L) ≤ z ^ M := h
    _ ≤ ((k ^ L) ^ m) ^ M := pow_le_pow_left₀ z0 hz M
    _ = (k ^ M) ^ (m * L) := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring

end TwoLevel
