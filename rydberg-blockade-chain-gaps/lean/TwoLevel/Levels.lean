import TwoLevel.Spectra
import TwoLevel.OutR

/-! The energy levels of one ring, from its partition function at `b`, `2b`, `4b` (and `8b`). -/

namespace TwoLevel

/-- Numbers under which Lemma 4 applies; `R` bounds the weight outside two levels at `b`, `ρ` the one at `2b`. -/
structure OutNum (v t e R ρ : ℝ) : Prop where
  t_lt : t < 11 / 20
  v0 : 0 ≤ v
  v_le : v ≤ 1 / 25
  e0 : 0 ≤ e
  out : OutBound v e t R
  hρ : 2 * R ^ 2 ≤ ρ * (1 - v)
  ρ1 : ρ < 1

namespace RingSystem
variable (S : RingSystem) {b : ℝ} {N : ℕ}

/-- The normalised weights of the levels. -/
noncomputable def w (b : ℝ) (N : ℕ) (i : S.Λ N) : ℝ := Real.exp (-b * S.E N i) / S.Z b N

theorem summable_w (hb : 0 < b) (hN : 2 ≤ N) : Summable (S.w b N) := (S.summable_exp b hb N hN).div_const _

theorem w_pos (hZ : 0 < S.Z b N) (i : S.Λ N) : 0 < S.w b N i := div_pos (Real.exp_pos _) hZ

theorem tsum_w (hZ : 0 < S.Z b N) : ∑' i, S.w b N i = 1 := by
  unfold w; rw [tsum_div_const]; exact div_self hZ.ne'

theorem Z_mul (hZ : 0 < S.Z b N) (m : ℕ) : S.Z (m * b) N = S.Z b N ^ m * ∑' i, S.w b N i ^ m := by
  rw [← tsum_mul_left]
  have : ∀ i, S.Z b N ^ m * S.w b N i ^ m = Real.exp (-(m * b) * S.E N i) := fun i => by
    unfold w; rw [div_pow, mul_div_cancel₀ _ (pow_pos hZ m).ne', ← Real.exp_nat_mul]; congr 1; ring
  simp only [this]; rfl

theorem Z_2 (hZ : 0 < S.Z b N) : S.Z (2 * b) N = S.Z b N ^ 2 * ∑' i, S.w b N i ^ 2 := by
  have := S.Z_mul hZ 2; push_cast at this; exact this
theorem Z_4 (hZ : 0 < S.Z b N) : S.Z (4 * b) N = S.Z b N ^ 4 * ∑' i, S.w b N i ^ 4 := by
  have := S.Z_mul hZ 4; push_cast at this; exact this
theorem Z_8 (hZ : 0 < S.Z b N) : S.Z (8 * b) N = S.Z b N ^ 8 * ∑' i, S.w b N i ^ 8 := by
  have := S.Z_mul hZ 8; push_cast at this; exact this

theorem summable_w_pow (hb : 0 < b) (hN : 2 ≤ N) (hZ : 0 < S.Z b N) {k : ℕ} (hk : 1 ≤ k) :
    Summable fun i => S.w b N i ^ k :=
  summable_pow (fun i => (S.w_pos hZ i).le) (S.summable_w hb hN) hk

/-- Hölder between the temperatures: `Z(2b)³ ≤ Z(4b) Z(b)²`, in the form `T(N,2b) ≥ T(N,b)`. -/
theorem lower_two (hb : 0 < b) (hN : 2 ≤ N) (hZ : 0 < S.Z b N) {v : ℝ}
    (h : (1 - v) * S.Z b N ^ 2 ≤ 2 * S.Z (2 * b) N) : (1 - v) * S.Z (2 * b) N ^ 2 ≤ 2 * S.Z (4 * b) N := by
  have s1 := S.summable_w hb hN
  have s2 := S.summable_w_pow hb hN hZ (k := 2) (by norm_num)
  have s4 := S.summable_w_pow hb hN hZ (k := 4) (by norm_num)
  rw [S.Z_2 hZ] at h ⊢
  rw [S.Z_4 hZ]
  have h1 := S.tsum_w hZ
  have hZ2 : 0 < S.Z b N ^ 2 := by positivity
  have hZ4 : 0 < S.Z b N ^ 4 := by positivity
  set p := ∑' i, S.w b N i ^ 2 with hp
  have hp0 : 0 ≤ p := tsum_nonneg fun i => sq_nonneg _
  have key : 3 * p ^ 2 * p - 2 * p ^ 3 * 1 ≤ ∑' i, S.w b N i ^ 4 := by
    rw [← h1]
    nth_rewrite 2 [hp]
    rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_sub (s2.mul_left _) (s1.mul_left _)]
    refine Summable.tsum_le_tsum (fun i => ?_) ((s2.mul_left _).sub (s1.mul_left _)) s4
    have hw := (S.w_pos hZ i).le
    nlinarith [mul_nonneg (mul_nonneg hw (sq_nonneg (S.w b N i - p))) (show 0 ≤ S.w b N i + 2 * p by linarith)]
  have h2 : 1 - v ≤ 2 * p := by
    have : (1 - v) * S.Z b N ^ 2 ≤ 2 * p * S.Z b N ^ 2 := by linarith
    exact le_of_mul_le_mul_right this hZ2
  have h3 : (1 - v) * p ^ 2 ≤ 2 * ∑' i, S.w b N i ^ 4 := by
    linarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg p)]
  have h4 := mul_le_mul_of_nonneg_left h3 hZ4.le
  linarith

end RingSystem

variable {S : RingSystem} {b : ℝ} {N : ℕ} {v t e R ρ : ℝ}

theorem exists_weights (hb : 0 < b) (hN : 2 ≤ N) (hZ : 0 < S.Z b N) (n : OutNum v t e R ρ)
    (h1 : (1 - v) * S.Z b N ^ 2 ≤ 2 * S.Z (2 * b) N) (h2 : S.Z (2 * b) N ≤ t * S.Z b N ^ 2)
    (h3 : 2 * S.Z (4 * b) N ≤ (1 + e) * S.Z (2 * b) N ^ 2) :
    ∃ i₀ i₁, TopTwo (S.w b N) i₀ i₁ ∧
      Weights (S.w b N i₀) (S.w b N i₁) (rest i₀ i₁ (S.w b N)) (rest i₀ i₁ fun i => S.w b N i ^ 2)
        (rest i₀ i₁ fun i => S.w b N i ^ 4) (∑' i, S.w b N i ^ 2) v e t := by
  have hpos := S.w_pos hZ
  have s1 := S.summable_w hb hN
  have s2 := S.summable_w_pow hb hN hZ (k := 2) (by norm_num)
  have s4 := S.summable_w_pow hb hN hZ (k := 4) (by norm_num)
  have hsum := S.tsum_w hZ
  have hZ2 : 0 < S.Z b N ^ 2 := by positivity
  have hZ4 : 0 < S.Z b N ^ 4 := by positivity
  rw [S.Z_2 hZ] at h1 h2 h3
  rw [S.Z_4 hZ] at h3
  have a1 : 1 - v ≤ 2 * ∑' i, S.w b N i ^ 2 :=
    le_of_mul_le_mul_right (by linarith : (1 - v) * S.Z b N ^ 2 ≤ (2 * ∑' i, S.w b N i ^ 2) * S.Z b N ^ 2) hZ2
  have a2 : ∑' i, S.w b N i ^ 2 ≤ t :=
    le_of_mul_le_mul_right (by linarith : (∑' i, S.w b N i ^ 2) * S.Z b N ^ 2 ≤ t * S.Z b N ^ 2) hZ2
  have a3 : 2 * ∑' i, S.w b N i ^ 4 ≤ (1 + e) * (∑' i, S.w b N i ^ 2) ^ 2 := by
    refine le_of_mul_le_mul_right (a := S.Z b N ^ 4) ?_ hZ4
    calc _ = 2 * (S.Z b N ^ 4 * ∑' i, S.w b N i ^ 4) := by ring
      _ ≤ _ := h3
      _ = _ := by ring
  have hne : ∃ i j : S.Λ N, i ≠ j := by
    by_contra hc
    push Not at hc
    have hn : Nonempty (S.Λ N) := by
      by_contra hn
      rw [not_nonempty_iff] at hn
      rw [tsum_empty] at hsum; exact zero_ne_one hsum
    obtain ⟨i⟩ := hn
    have c1 : ∑' j, S.w b N j = S.w b N i := tsum_eq_single i fun j hj => absurd (hc j i) hj
    have c2 : ∑' j, S.w b N j ^ 2 = S.w b N i ^ 2 := tsum_eq_single i fun j hj => absurd (hc j i) hj
    rw [hsum] at c1
    rw [c2, ← c1] at a2
    have := n.t_lt
    norm_num at a2; linarith
  obtain ⟨i₀, i₁, hT⟩ := exists_topTwo hpos s1 hne
  refine ⟨i₀, i₁, hT, ?_⟩
  have e1 := tsum_split s1 hT.ne
  have e2 := tsum_split s2 hT.ne
  have e4 := tsum_split s4 hT.ne
  rw [hsum] at e1
  exact ⟨hT.nonneg _, hT.le, rest_nonneg fun i _ _ => hT.nonneg i, e1.symm,
    rest_nonneg fun i _ _ => sq_nonneg _, hT.rest_sq_le s1, rest_pow_le hT.nonneg s1 (by norm_num),
    rest_nonneg fun i _ _ => by positivity, e2, a1, a2, n.t_lt, n.v0, n.v_le, n.e0, by rw [← e4]; exact a3⟩

/-- Point 3: `T(N,2b) ≥ (1-ρ)²/2`. -/
theorem ring_improve (hb : 0 < b) (hN : 2 ≤ N) (hZ : 0 < S.Z b N) (n : OutNum v t e R ρ)
    (h1 : (1 - v) * S.Z b N ^ 2 ≤ 2 * S.Z (2 * b) N) (h2 : S.Z (2 * b) N ≤ t * S.Z b N ^ 2)
    (h3 : 2 * S.Z (4 * b) N ≤ (1 + e) * S.Z (2 * b) N ^ 2) :
    (1 - ρ) ^ 2 * S.Z (2 * b) N ^ 2 ≤ 2 * S.Z (4 * b) N := by
  obtain ⟨i₀, i₁, hT, hW⟩ := exists_weights hb hN hZ n h1 h2 h3
  have s4 := S.summable_w_pow hb hN hZ (k := 4) (by norm_num)
  have h := (hW.squares (hW.le_of_outBound n.out) n.hρ n.ρ1).2.2.2.1
  rw [← tsum_split s4 hT.ne] at h
  rw [S.Z_2 hZ, S.Z_4 hZ]
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ S.Z b N ^ 4 by positivity)
  linarith

/-- Point 4: `T(N,4b) ≤ (1+e')/2`. -/
theorem ring_eight (hb : 0 < b) (hN : 2 ≤ N) (hZ : 0 < S.Z b N) (n : OutNum v t e R ρ)
    (h1 : (1 - v) * S.Z b N ^ 2 ≤ 2 * S.Z (2 * b) N) (h2 : S.Z (2 * b) N ≤ t * S.Z b N ^ 2)
    (h3 : 2 * S.Z (4 * b) N ≤ (1 + e) * S.Z (2 * b) N ^ 2) {e' : ℝ}
    (he : 4 * (e + 1 - (1 - ρ) ^ 2) * (1 - ρ) ^ 2 + 8 * ρ ^ 4 ≤ e' * (1 - ρ) ^ 4) :
    2 * S.Z (8 * b) N ≤ (1 + e') * S.Z (4 * b) N ^ 2 := by
  obtain ⟨i₀, i₁, hT, hW⟩ := exists_weights hb hN hZ n h1 h2 h3
  have s2 := S.summable_w_pow hb hN hZ (k := 2) (by norm_num)
  have s4 := S.summable_w_pow hb hN hZ (k := 4) (by norm_num)
  have s8 := S.summable_w_pow hb hN hZ (k := 8) (by norm_num)
  have h8 : rest i₀ i₁ (fun i => S.w b N i ^ 8) ≤ rest i₀ i₁ (fun i => S.w b N i ^ 2) ^ 4 := by
    have := rest_pow_le (i₀ := i₀) (i₁ := i₁) (fun i => sq_nonneg (S.w b N i)) s2 (k := 4) (by norm_num)
    simpa only [← pow_mul] using this
  have h := hW.eight (hW.le_of_outBound n.out) n.hρ n.ρ1 h8 he
  rw [← tsum_split s4 hT.ne, ← tsum_split s8 hT.ne] at h
  rw [S.Z_4 hZ, S.Z_8 hZ]
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ S.Z b N ^ 8 by positivity)
  linarith

/-- The two low levels and the third one.  `g²` bounds `e + 1 - (1-ρ)²`. -/
theorem ring_levels (hb : 0 < b) (hN : 2 ≤ N) (hZ : 0 < S.Z b N) (n : OutNum v t e R ρ)
    (h1 : (1 - v) * S.Z b N ^ 2 ≤ 2 * S.Z (2 * b) N) (h2 : S.Z (2 * b) N ≤ t * S.Z b N ^ 2)
    (h3 : 2 * S.Z (4 * b) N ≤ (1 + e) * S.Z (2 * b) N ^ 2) {g δ γ Γ : ℝ}
    (g0 : 0 ≤ g) (hg : e + 1 - (1 - ρ) ^ 2 ≤ g ^ 2) (g1 : g < 1 - ρ) (hδ : g ≤ δ * (1 - ρ - g))
    (hΓ : Real.exp γ ≤ Γ) (hγ : 2 * R * Γ * (1 - ρ + g) ≤ (1 - ρ - g) * (1 - v)) :
    TwoLevels S N (γ / b) (δ / b) := by
  obtain ⟨i₀, i₁, hT, hW⟩ := exists_weights hb hN hZ n h1 h2 h3
  have s1 := S.summable_w hb hN
  have hR := hW.le_of_outBound n.out
  obtain ⟨-, -, q3, -, q5⟩ := hW.squares hR n.hρ n.ρ1
  have hpos := S.w_pos hZ
  have hp1 : 1 - v ≤ 2 * ∑' i, S.w b N i ^ 2 := hW.low
  have hp2 : ∑' i, S.w b N i ^ 2 ≤ S.w b N i₀ := by
    have := tsum_sq_le_mul hT.nonneg s1 hT.le_top
    rwa [S.tsum_w hZ, mul_one] at this
  have hp0 : 0 < ∑' i, S.w b N i ^ 2 := by have := n.v_le; linarith
  have hθ : 0 < 1 - ρ := by linarith
  have hθg : 0 < 1 - ρ - g := by linarith
  have w0 := hpos i₀
  have w1 := hpos i₁
  have r1 : (1 - ρ - g) * S.w b N i₀ ^ 2 ≤ (1 - ρ + g) * S.w b N i₁ ^ 2 := by
    have c1 : (S.w b N i₀ ^ 2 - S.w b N i₁ ^ 2) ^ 2 ≤ (g * ∑' i, S.w b N i ^ 2) ^ 2 := by
      rw [mul_pow]; exact q5.trans (mul_le_mul_of_nonneg_right hg (sq_nonneg _))
    have c2 := abs_le_of_sq_le_sq c1 (mul_nonneg g0 hp0.le)
    have c3 := (abs_le.1 c2).2
    have c4 := mul_le_mul_of_nonneg_left c3 hθ.le
    have c5 := mul_le_mul_of_nonneg_left q3 g0
    linarith
  have hE : ∀ i j, S.w b N j = S.w b N i * Real.exp (b * (S.E N i - S.E N j)) := fun i j => by
    unfold RingSystem.w; rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
  refine ⟨i₀, i₁, hT.ne, ?_, ?_, ?_⟩
  · by_contra hc; push Not at hc
    have h := hT.le
    rw [hE i₀ i₁] at h
    have : 1 < Real.exp (b * (S.E N i₀ - S.E N i₁)) := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (mul_pos hb (by linarith))
    linarith [mul_lt_mul_of_pos_left this w0]
  · have hx := Real.add_one_le_exp (2 * (b * (S.E N i₁ - S.E N i₀)))
    have h0 := hE i₁ i₀
    have h02 : S.w b N i₀ ^ 2 = S.w b N i₁ ^ 2 * Real.exp (2 * (b * (S.E N i₁ - S.E N i₀))) := by
      rw [h0, mul_pow, ← Real.exp_nat_mul]; push_cast; rfl
    rw [h02] at r1
    have hw2 : 0 < S.w b N i₁ ^ 2 := by positivity
    have c1 : (1 - ρ - g) * Real.exp (2 * (b * (S.E N i₁ - S.E N i₀))) ≤ 1 - ρ + g := by
      refine le_of_mul_le_mul_right ?_ hw2; linarith
    have c2 := mul_le_mul_of_nonneg_left hx hθg.le
    have c3 : b * (S.E N i₁ - S.E N i₀) ≤ δ := by
      refine le_of_mul_le_mul_right ?_ hθg; linarith
    have : S.E N i₁ - S.E N i₀ ≤ δ / b := by rw [le_div_iff₀ hb]; linarith
    linarith
  · intro i hi0 hi1
    have c0 : S.w b N i ≤ R := (le_rest s1 (fun i _ _ => hT.nonneg i) hi0 hi1).trans hR
    have hR0 : 0 < R := (hpos i).trans_le c0
    have hΓ0 : 0 < Γ := (Real.exp_pos _).trans_le hΓ
    have c1 : (1 - ρ - g) * S.w b N i₀ ≤ (1 - ρ + g) * S.w b N i₁ := by
      refine le_of_mul_le_mul_right ?_ w0
      have := mul_le_mul_of_nonneg_left hT.le (mul_nonneg (show 0 ≤ 1 - ρ + g by linarith) w1.le)
      linarith
    have c2 : (1 - ρ - g) * (1 - v) ≤ 2 * ((1 - ρ + g) * S.w b N i₁) := by
      have := mul_le_mul_of_nonneg_left (hp1.trans (mul_le_mul_of_nonneg_left hp2 (by norm_num : (0:ℝ) ≤ 2))) hθg.le
      linarith
    have c3 : R * Γ ≤ S.w b N i₁ := by
      refine le_of_mul_le_mul_left ?_ (show 0 < 1 - ρ + g by linarith)
      linarith
    have c4 : S.w b N i * Real.exp γ ≤ S.w b N i₁ :=
      (mul_le_mul c0 hΓ (Real.exp_pos _).le hR0.le).trans c3
    rw [hE i i₁] at c4
    have c5 := Real.exp_le_exp.1 (le_of_mul_le_mul_left c4 (hpos i))
    have : γ / b ≤ S.E N i - S.E N i₁ := by rw [div_le_iff₀ hb]; linarith
    linarith

end TwoLevel
