import TwoLevel.OneRule

/-! The box `p, q ≤ 1/10` of the rule for one level, and its closing step. -/

namespace TwoLevel

set_option maxHeartbeats 1000000 in
/-- Closing: from `p = q = m ≤ 10⁻³` to `5 m²`. -/
noncomputable def oneClose (m Γ : ℝ) (h0 : 0 < m) (h1 : m ≤ 1 / 1000) (hΓ : Γ * (5 * m) ≤ 1) :
    OneRow m m (5 * m ^ 2) (5 * m ^ 2) Γ := by
  have q : ∀ k, 0 ≤ m ^ (k + 1) ∧ m ^ (k + 2) ≤ m ^ (k + 1) * (1 / 1000) := fun k =>
    ⟨by positivity, by rw [pow_succ m (k + 1)]; exact mul_le_mul_of_nonneg_left h1 (by positivity)⟩
  have p1 := q 0; have p2 := q 1; have p3 := q 2; have p4 := q 3; have p5 := q 4; have p6 := q 5
  have p7 := q 6; have p8 := q 7
  norm_num only at p1 p2 p3 p4 p5 p6 p7 p8
  obtain ⟨a1, b1⟩ := p1; obtain ⟨a2, b2⟩ := p2; obtain ⟨a3, b3⟩ := p3; obtain ⟨a4, b4⟩ := p4
  obtain ⟨a5, b5⟩ := p5; obtain ⟨a6, b6⟩ := p6; obtain ⟨a7, b7⟩ := p7; obtain ⟨a8, b8⟩ := p8
  clear q
  exact
  { r₁ := 151 / 100 * m, r₂ := 101 / 100 * m, ra := 51 / 100 * m, ka := 52 / 100 * m, rb := 26 / 10 * m ^ 2
    kb := 27 / 10 * m ^ 2, h := 1 - 101 / 100 * m, τ := 1 - 203 / 100 * m, r := 102 / 100 * m
    p0 := by linarith
    q0 := by linarith
    p0' := by linarith
    hr₁ := by linarith
    r₁2 := by linarith
    hp' := by linarith
    hr₂ := by linarith
    r₂2 := by linarith
    hq' := by linarith
    hra := by linarith
    ra2 := by linarith
    hka := by linarith
    hrb := by linarith
    rb2 := by linarith
    hkb := by linarith
    kb1 := by linarith
    h0 := by linarith
    hh := by linarith
    hτ := by linarith
    hr := by linarith
    r2 := by linarith
    hΓ := by linarith }

theorem one_upto (n : ℕ) : ∀ (m Γ : ℝ), 0 < m → m ≤ 1 / 1000 → Γ * (5 * m) ≤ 1 →
    ∀ (S : RingSystem) (L : ℕ) (b g : ℝ), Even L → 2 ≤ L → 0 < b → Real.exp g ≤ Γ → OneData S L b m m →
      ∀ N, 2 * L ≤ N → N ≤ 2 ^ (n + 1) * L → OneLevel S N (g / b) := by
  induction n with
  | zero =>
    intro m Γ h0 h1 hΓ S L b g he hL hb hg D N hN1 hN2
    exact (one_step hb hL he D (oneClose m Γ h0 h1 hΓ)).2 g hg N hN1 (by omega)
  | succ n ih =>
    intro m Γ h0 h1 hΓ S L b g he hL hb hg D N hN1 hN2
    have hΓ0 := (Real.exp_pos g).le.trans hg
    obtain ⟨r1, r2⟩ := one_step hb hL he D (oneClose m Γ h0 h1 hΓ)
    rcases le_total N (4 * L) with h3 | h3
    · exact r2 g hg N hN1 h3
    · have := ih (5 * m ^ 2) (Γ ^ 2) (by positivity) (by nlinarith) (by
          have := pow_le_pow_left₀ (mul_nonneg hΓ0 (by linarith)) hΓ 2
          calc Γ ^ 2 * (5 * (5 * m ^ 2)) = (Γ * (5 * m)) ^ 2 := by ring
            _ ≤ 1 ^ 2 := this
            _ = 1 := one_pow 2) S (2 * L) (2 * b) (2 * g) (even_two_mul L) (by omega) (by linarith)
          (exp_double hg) r1 N (by omega) (by
            calc N ≤ 2 ^ (n + 1 + 1) * L := hN2
              _ = 2 ^ (n + 1) * (2 * L) := by ring)
      rwa [mul_div_mul_left _ _ two_ne_zero] at this

theorem one_good_close {m Γ : ℝ} (h0 : 0 < m) (h1 : m ≤ 1 / 1000) (hΓ : Γ * (5 * m) ≤ 1) : OneGood m m Γ := by
  intro S L b g he hL hb hg D N hN
  refine one_upto N m Γ h0 h1 hΓ S L b g he hL hb hg D N hN ?_
  calc N ≤ 2 ^ (N + 1) := (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self N))).le
    _ ≤ 2 ^ (N + 1) * L := Nat.le_mul_of_pos_right _ (by omega)

theorem OneGood.mono {p q P Q Γ : ℝ} (h : OneGood P Q Γ) (h1 : p ≤ P) (h2 : q ≤ Q) : OneGood p q Γ :=
  fun S L b g he hL hb hg D => h S L b g he hL hb hg (D.mono h1 h2)

noncomputable def o0 : OneRow (1 / 10) (1 / 10) (70389 / 1000000) (2729 / 50000) (183607 / 100000) where
  r₁ := 16163 / 100000; r₂ := 2887 / 20000; ra := 52787 / 1000000; ka := 55729 / 1000000; rb := 36529 / 1000000; kb := 18957 / 500000; h := 10839 / 12500; τ := 71891 / 100000; r := 16917 / 100000
  p0 := by norm_num
  q0 := by norm_num
  p0' := by norm_num
  hr₁ := by norm_num
  r₁2 := by norm_num
  hp' := by norm_num
  hr₂ := by norm_num
  r₂2 := by norm_num
  hq' := by norm_num
  hra := by norm_num
  ra2 := by norm_num
  hka := by norm_num
  hrb := by norm_num
  rb2 := by norm_num
  hkb := by norm_num
  kb1 := by norm_num
  h0 := by norm_num
  hh := by norm_num
  hτ := by norm_num
  hr := by norm_num
  r2 := by norm_num
  hΓ := by norm_num

noncomputable def o1 : OneRow (70389 / 1000000) (2729 / 50000) (789 / 31250) (10949 / 1000000) (84279 / 25000) where
  r₁ := 2547 / 25000; r₂ := 69157 / 1000000; ra := 36529 / 1000000; ka := 18957 / 500000; rb := 3197 / 250000; kb := 6477 / 500000; h := 23333 / 25000; τ := 85733 / 100000; r := 77313 / 1000000
  p0 := by norm_num
  q0 := by norm_num
  p0' := by norm_num
  hr₁ := by norm_num
  r₁2 := by norm_num
  hp' := by norm_num
  hr₂ := by norm_num
  r₂2 := by norm_num
  hq' := by norm_num
  hra := by norm_num
  ra2 := by norm_num
  hka := by norm_num
  hrb := by norm_num
  rb2 := by norm_num
  hkb := by norm_num
  kb1 := by norm_num
  h0 := by norm_num
  hh := by norm_num
  hτ := by norm_num
  hr := by norm_num
  r2 := by norm_num
  hΓ := by norm_num

noncomputable def o2 : OneRow (789 / 31250) (10949 / 1000000) (5143 / 2500000) (14851 / 50000000) (7103 / 625) where
  r₁ := 15549 / 500000; r₂ := 12041 / 1000000; ra := 3197 / 250000; ka := 6477 / 500000; rb := 10297 / 10000000; kb := 2577 / 2500000; h := 98803 / 100000; τ := 48743 / 50000; r := 12733 / 1000000
  p0 := by norm_num
  q0 := by norm_num
  p0' := by norm_num
  hr₁ := by norm_num
  r₁2 := by norm_num
  hp' := by norm_num
  hr₂ := by norm_num
  r₂2 := by norm_num
  hq' := by norm_num
  hra := by norm_num
  ra2 := by norm_num
  hka := by norm_num
  hrb := by norm_num
  rb2 := by norm_num
  hkb := by norm_num
  kb1 := by norm_num
  h0 := by norm_num
  hh := by norm_num
  hτ := by norm_num
  hr := by norm_num
  r2 := by norm_num
  hΓ := by norm_num

noncomputable def o3 : OneRow (5143 / 2500000) (14851 / 50000000) (12241 / 1250000000) (18249 / 100000000000) (129159 / 1000) where
  r₁ := 22079 / 10000000; r₂ := 30197 / 100000000; ra := 10297 / 10000000; ka := 2577 / 2500000; rb := 9793 / 2000000000; kb := 24483 / 5000000000; h := 99969 / 100000; τ := 99937 / 100000; r := 3151 / 10000000
  p0 := by norm_num
  q0 := by norm_num
  p0' := by norm_num
  hr₁ := by norm_num
  r₁2 := by norm_num
  hp' := by norm_num
  hr₂ := by norm_num
  r₂2 := by norm_num
  hq' := by norm_num
  hra := by norm_num
  ra2 := by norm_num
  hka := by norm_num
  hrb := by norm_num
  rb2 := by norm_num
  hkb := by norm_num
  kb1 := by norm_num
  h0 := by norm_num
  hh := by norm_num
  hτ := by norm_num
  hr := by norm_num
  r2 := by norm_num
  hΓ := by norm_num

theorem one_good_4 : OneGood (12241 / 1250000000) (18249 / 100000000000) (166821 / 10) :=
  (one_good_close (m := 49 / 5000000) (by norm_num) (by norm_num) (by norm_num)).mono (by norm_num) (by norm_num)

theorem one_good_3 : OneGood (5143 / 2500000) (14851 / 50000000) (129159 / 1000) :=
  o3.good (by norm_num) one_good_4

theorem one_good_2 : OneGood (789 / 31250) (10949 / 1000000) (7103 / 625) :=
  o2.good (by norm_num) one_good_3

theorem one_good_1 : OneGood (70389 / 1000000) (2729 / 50000) (84279 / 25000) :=
  o1.good (by norm_num) one_good_2

theorem one_good_0 : OneGood (1 / 10) (1 / 10) (183607 / 100000) :=
  o0.good (by norm_num) one_good_1

end TwoLevel
