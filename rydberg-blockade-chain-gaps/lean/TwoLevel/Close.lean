import TwoLevel.Row

/-! Lemma 5 (closing): if all five numbers are `≤ m ≤ 10⁻⁴`, the next ones are `≤ 1700 m²`. -/

namespace TwoLevel

set_option maxHeartbeats 4000000 in
/-- The numbers of a step that starts from five times `m`. -/
noncomputable def closeRow (m Γ c : ℝ) (h0 : 0 < m) (h1 : m ≤ 1 / 10000) (hΓ0 : 0 ≤ Γ) (hΓ : Γ * (1700 * m) ≤ 1)
    (hc : 1 / 8 ≤ c) :
    Row m m m m m (1023 / 10 * m ^ 2) (1086 / 10 * m ^ 2) (407 * m ^ 2) (1700 * m ^ 2) (602 * m ^ 2) Γ c := by
  have q : ∀ k, 0 ≤ m ^ (k + 1) ∧ m ^ (k + 2) ≤ m ^ (k + 1) * (1 / 10000) := fun k =>
    ⟨by positivity, by rw [pow_succ m (k + 1)]; exact mul_le_mul_of_nonneg_left h1 (by positivity)⟩
  have p1 := q 0; have p2 := q 1; have p3 := q 2; have p4 := q 3; have p5 := q 4; have p6 := q 5
  have p7 := q 6; have p8 := q 7; have p9 := q 8; have p10 := q 9; have p11 := q 10; have p12 := q 11
  have p13 := q 12; have p14 := q 13; have p15 := q 14; have p16 := q 15; have p17 := q 16
  norm_num only at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17
  obtain ⟨a1, b1⟩ := p1; obtain ⟨a2, b2⟩ := p2; obtain ⟨a3, b3⟩ := p3; obtain ⟨a4, b4⟩ := p4
  obtain ⟨a5, b5⟩ := p5; obtain ⟨a6, b6⟩ := p6; obtain ⟨a7, b7⟩ := p7; obtain ⟨a8, b8⟩ := p8
  obtain ⟨a9, b9⟩ := p9; obtain ⟨a10, b10⟩ := p10; obtain ⟨a11, b11⟩ := p11; obtain ⟨a12, b12⟩ := p12
  obtain ⟨a13, b13⟩ := p13; obtain ⟨a14, b14⟩ := p14; obtain ⟨a15, b15⟩ := p15; obtain ⟨a16, b16⟩ := p16
  obtain ⟨a17, b17⟩ := p17
  have a18 : 0 ≤ m ^ 18 := by positivity
  clear q
  have hP2 : PointNum (1011 / 100 * m) (543 / 10 * m ^ 2) m m (2426 / 100 * m) (19 / 10) (244 / 10 * m) :=
    ⟨by linarith, by linarith, by linarith, by linarith, Or.inl (by linarith), by linarith, by linarith, by linarith⟩
  have hO2 : OutNum m (5002 / 10000) (407 * m ^ 2) (204 / 100 * m) (84 / 10 * m ^ 2) :=
    ⟨by norm_num, by linarith, by linarith, by linarith,
      .one (62 / 10 * m) _ (.one (2 / 5) _ .start (by linarith) (by linarith)) (by linarith) (by linarith),
      by linarith, by linarith⟩
  have h12 : 2 * (2 + (244 / 10 * m) ^ 2) ≤ (1 + 407 * m ^ 2) * (1 + (1 - 543 / 10 * m ^ 2) ^ 2) ^ 2 := by linarith
  have y0 : 0 ≤ Γ * m := mul_nonneg hΓ0 h0.le
  exact
  { G := 1001 / 100 * m, Sq := 2 - 6 * m, s := 101 / 10 * m, σ := 2 - 602 / 100 * m
    A := 1 - 5 / 2 * m, B := 1 - 377 / 100 * m, C := 1 - 753 / 100 * m, x := 1 - 1084 / 10 * m ^ 2
    u₂ := 1011 / 100 * m, d₂ := 543 / 10 * m ^ 2
    G₂ := 2426 / 100 * m, Sq₂ := 19 / 10, s₂ := 244 / 10 * m, t := 5002 / 10000
    ea := 407 * m ^ 2, Ra := 204 / 100 * m, ρa := 84 / 10 * m ^ 2, v₂ := m
    G₃ := 2426 / 100 * m, Sq₃ := 19 / 10, s₃ := 244 / 10 * m, Rb := 204 / 100 * m, ρb := 84 / 10 * m ^ 2
    v₄ := 603 / 100 * m, t₄ := 5003 / 10000, e₄ := 218 * m ^ 2, Rc := 1225 / 100 * m, ρc := 301 * m ^ 2
    v₅ := 603 / 100 * m, t₅ := 5003 / 10000, e₅ := 516 * m ^ 2, R := 123 / 10 * m, ρ := 303 * m ^ 2
    g := 335 / 10 * m, δ := 337 / 10 * m
    P1 := ⟨by linarith, by linarith, by linarith, by linarith, Or.inl (by linarith), by linarith, by linarith,
      by linarith⟩
    hσ := by linarith
    O := ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith⟩
    P2 := hP2
    hs₂ := by linarith
    ht := by linarith
    ha := h12
    Oa := hO2
    hv₂ := by linarith
    P3 := hP2
    hs₃ := by linarith
    h1 := h12
    Ob := hO2
    h2 := by linarith
    hv₄ := by linarith
    ht₄ := by linarith
    he₄ := by linarith
    Oc := ⟨by norm_num, by linarith, by linarith, by linarith,
      .one (365 / 10 * m) _ (.one (2 / 5) _ .start (by linarith) (by linarith)) (by linarith) (by linarith),
      by linarith, by linarith⟩
    hv' := by linarith
    hu' := by linarith
    hd' := by linarith
    hv₅ := by linarith
    ht₅ := by linarith
    he₅ := by linarith
    Od := ⟨by norm_num, by linarith, by linarith, by linarith,
      .one (366 / 10 * m) _ (.one (2 / 5) _ .start (by linarith) (by linarith)) (by linarith) (by linarith),
      by linarith, by linarith⟩
    g0 := by linarith
    hg := by linarith
    g1 := by linarith
    hδ := by linarith
    hγ := by
      have z1 : 1 - 303 * m ^ 2 + 335 / 10 * m ≤ 2 := by linarith
      have z2 : 2 * (123 / 10 * m) * Γ ≤ 1 / 10 := by linarith
      have z3 := mul_le_mul z2 z1 (by linarith) (by norm_num)
      refine z3.trans ?_
      linarith
    δ0 := by linarith
    hc := by linarith }

/-- All rings up to `2^(n+1) L`. -/
theorem close_upto (n : ℕ) : ∀ (m Γ c : ℝ), 0 < m → m ≤ 1 / 10000 → Γ * (1700 * m) ≤ 1 → 1 / 8 ≤ c →
    ∀ (S : RingSystem) (L : ℕ) (b g : ℝ), Even L → 2 ≤ L → 0 < b → 0 ≤ g → Real.exp g ≤ Γ →
      TwoData S L b m m m m m → ∀ N, Even N → 2 * L ≤ N → N ≤ 2 ^ (n + 1) * L →
        TwoLevels S N (g / b) (c * Real.exp (-(g * N / (4 * L))) / b) := by
  induction n with
  | zero =>
    intro m Γ c h0 h1 hΓ hc S L b g he hL hb g0 hg D N hN hN1 hN2
    exact ((closeRow m Γ c h0 h1 ((Real.exp_pos g).le.trans hg) hΓ hc).levels he hL hb g0 hg D).2 N hN hN1
      (by omega)
  | succ n ih =>
    intro m Γ c h0 h1 hΓ hc S L b g he hL hb g0 hg D N hN hN1 hN2
    have hΓ0 := (Real.exp_pos g).le.trans hg
    obtain ⟨r1, r2⟩ := (closeRow m Γ c h0 h1 hΓ0 hΓ hc).levels he hL hb g0 hg D
    have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
    have D' : TwoData S (2 * L) (2 * b) (1700 * m ^ 2) (1700 * m ^ 2) (1700 * m ^ 2) (1700 * m ^ 2) (1700 * m ^ 2) :=
      r1.mono (by linarith) (by linarith) (by linarith) le_rfl (by linarith)
    refine tail_of_double hL (M := N) (fun N' a1 a2 a3 => ?_) r2 N hN hN1 le_rfl
    refine ih (1700 * m ^ 2) (Γ ^ 2) (2 * c) (by positivity) (by nlinarith) ?_ (by linarith) S (2 * L) (2 * b) (2 * g)
      (even_two_mul L) (by omega) (by linarith) (by linarith) (exp_two_mul_le hg) D' N' a1 a2 ?_
    · have := pow_le_pow_left₀ (mul_nonneg hΓ0 (by linarith)) hΓ 2
      calc Γ ^ 2 * (1700 * (1700 * m ^ 2)) = (Γ * (1700 * m)) ^ 2 := by ring
        _ ≤ 1 ^ 2 := this
        _ = 1 := one_pow 2
    · calc N' ≤ N := a3
        _ ≤ 2 ^ (n + 1 + 1) * L := hN2
        _ = 2 ^ (n + 1) * (2 * L) := by ring

/-- Lemma 5 and the last part of Lemma 7: five numbers `≤ m ≤ 10⁻⁴` are enough for every even ring. -/
theorem good_close {m Γ c : ℝ} (h0 : 0 < m) (h1 : m ≤ 1 / 10000) (hΓ : Γ * (1700 * m) ≤ 1) (hc : 1 / 8 ≤ c) :
    Good m m m m m Γ c := by
  intro S L b g he hL hb g0 hg D N hN hN1
  refine close_upto N m Γ c h0 h1 hΓ hc S L b g he hL hb g0 hg D N hN hN1 ?_
  calc N ≤ 2 ^ (N + 1) := (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self N))).le
    _ ≤ 2 ^ (N + 1) * L := Nat.le_mul_of_pos_right _ (by omega)

end TwoLevel
