/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Closing

/-! # The order of the constants in Section 9, and Proposition 9.3 from the properties of one unit

`circuit`: the constants of the weights `q, J, p₀, η, K₁, K₃, K₀` are given; then `δ, c₂`; then `lam`; then `ps, K₂, pc` (which may depend on `lam`); then `C, κ`; then the depth `n` and the walk.
For every walk with the properties `Lawful` the probability that no circuit closes is at most `C exp (-κ n)`.  Inside the proof the order is `θ`; `δ, c₂`; `lam`; the constants of the six
phases; `c₇, c₉` (step (f)); `ε`; `n₀`. -/

namespace KagomeFront

open Finset

/-- step (a): `c₂` and `δ`, then `lam` -/
theorem try_constants {q J p₀ η K₁ K₃ K₀ θ : ℝ} (hq : 0 < q) (hJ : 0 ≤ J) (hη : 0 < η) (hK₁ : 0 ≤ K₁) (hK₃ : 0 ≤ K₃) (hθ : 0 < θ) :
    ∃ δ c₂ B : ℝ, 0 < δ ∧ 0 < c₂ ∧ 0 < B ∧ ∃ lam₀ : ℕ, ∀ lam, lam₀ ≤ lam → ∀ ps K₂ pc n, Rule.TryConst ⟨q, J, p₀, η, K₁, K₃, K₀, δ, c₂, lam, ps, K₂, pc, n⟩ θ B := by
  set c₂ : ℝ := min (1 / 4) (q / (4 * η)) with hc
  have c0 : 0 < c₂ := lt_min (by norm_num) (by positivity)
  set δ : ℝ := η * c₂ / 2 with hδ
  have d0 : 0 < δ := by positivity
  set u : ℝ := Real.exp (-(θ * (δ / 2))) with hu
  have u0 : 0 < u := Real.exp_pos _
  have u1 : u < 1 := by
    have : 0 < θ * (δ / 2) := by positivity
    rw [hu, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have u2 : 0 < 1 - u := by linarith
  set B : ℝ := u * Real.exp (θ * K₁) / (1 - u) with hB
  have B0 : 0 < B := by positivity
  have T1 : 0 ≤ (J + K₁ + K₃) / δ := by positivity
  have T2 : 0 ≤ 4 * K₁ / η := by positivity
  have T3 : 0 ≤ 8 * (2 * Real.exp (θ * K₀) + B) / (θ * δ) := by positivity
  refine ⟨δ, c₂, B, d0, c0, B0, ⌈(J + K₁ + K₃) / δ + 4 * K₁ / η + 8 * (2 * Real.exp (θ * K₀) + B) / (θ * δ)⌉₊ + 1, fun lam hl ps K₂ pc n => ?_⟩
  have L : (J + K₁ + K₃) / δ + 4 * K₁ / η + 8 * (2 * Real.exp (θ * K₀) + B) / (θ * δ) < lam := by
    have h1 := Nat.le_ceil ((J + K₁ + K₃) / δ + 4 * K₁ / η + 8 * (2 * Real.exp (θ * K₀) + B) / (θ * δ))
    have h2 : ((⌈(J + K₁ + K₃) / δ + 4 * K₁ / η + 8 * (2 * Real.exp (θ * K₀) + B) / (θ * δ)⌉₊ : ℕ) : ℝ) + 1 ≤ lam := by exact_mod_cast hl
    linarith
  refine ⟨hθ, c0, min_le_left _ _, ?_, ?_, B0, ?_, ?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left (min_le_right (1 / 4 : ℝ) (q / (4 * η))) hη.le
    have e : η * (q / (4 * η)) = q / 4 := by field_simp
    rw [e] at h; exact h
  · change 2 * δ = η * c₂; rw [hδ]; ring
  · change u * (Real.exp (θ * K₁) + B) ≤ B
    have : B * (1 - u) = u * Real.exp (θ * K₁) := by rw [hB]; field_simp
    linarith
  · change J + K₁ + K₃ < δ * lam
    have : (J + K₁ + K₃) / δ < lam := by linarith
    rw [div_lt_iff₀ d0] at this; linarith
  · change 4 * K₁ ≤ η * lam
    have : 4 * K₁ / η ≤ lam := by linarith
    rw [div_le_iff₀ hη] at this; linarith
  · change 8 * (2 * Real.exp (θ * K₀) + B) ≤ θ * (δ * lam)
    have : 8 * (2 * Real.exp (θ * K₀) + B) / (θ * δ) ≤ lam := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith

theorem pow_le_exp {p : ℝ} (hp : p ≤ 1) (m : ℕ) {z : ℝ} (hz : z ≤ p * m) : (1 - p) ^ m ≤ Real.exp (-z) := by
  have h1 := Real.one_sub_le_exp_neg p
  calc (1 - p) ^ m ≤ Real.exp (-p) ^ m := pow_le_pow_left₀ (by linarith) h1 m
    _ = Real.exp (m * -p) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-z) := Real.exp_le_exp.mpr (by linarith)

theorem square_le_exp {k n : ℝ} (hk : 0 < k) (hn : 0 ≤ n) : n ^ 2 * Real.exp (-(k * n)) ≤ 8 / k ^ 2 * Real.exp (-(k / 2 * n)) := by
  have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ k / 2 * n by positivity)
  have e : Real.exp (-(k * n)) = Real.exp (-(k / 2 * n)) * Real.exp (-(k / 2 * n)) := by rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (k / 2 * n) * Real.exp (-(k / 2 * n)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h0 := Real.exp_pos (-(k / 2 * n))
  have h1 : n ^ 2 ≤ 8 / k ^ 2 * Real.exp (k / 2 * n) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have : 0 ≤ k / 2 * n := by positivity
    nlinarith
  rw [e]
  calc n ^ 2 * (Real.exp (-(k / 2 * n)) * Real.exp (-(k / 2 * n))) ≤ 8 / k ^ 2 * Real.exp (k / 2 * n) * (Real.exp (-(k / 2 * n)) * Real.exp (-(k / 2 * n))) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 8 / k ^ 2 * Real.exp (-(k / 2 * n)) * (Real.exp (k / 2 * n) * Real.exp (-(k / 2 * n))) := by ring
    _ = 8 / k ^ 2 * Real.exp (-(k / 2 * n)) := by rw [e2, mul_one]

universe v

set_option maxHeartbeats 2000000 in
/-- **Proposition 9.3 from the properties of single units.** -/
theorem circuit {ι : Type*} [Fintype ι] {q J p₀ η K₁ K₃ K₀ : ℝ} (hq : 0 < q) (hJ : 0 ≤ J) (hp : 0 < p₀) (hp1 : p₀ ≤ 1) (hη : 0 < η) (hK₁ : 0 ≤ K₁) (hK₃ : 0 ≤ K₃) (hK₀ : 0 ≤ K₀) :
    ∃ δ c₂ : ℝ, 0 < δ ∧ 0 < c₂ ∧ ∃ lam₀ : ℕ, ∀ lam, lam₀ ≤ lam → ∀ ps K₂ pc : ℝ, 0 < ps → 0 ≤ K₂ → 0 < pc → pc ≤ 1 →
      ∃ C κ : ℝ, 0 < κ ∧ ∀ n : ℝ, 0 ≤ n → ∀ (S : Type v) (w : Rule S ι), w.Lawful ⟨q, J, p₀, η, K₁, K₃, K₀, δ, c₂, lam, ps, K₂, pc, n⟩ →
        ∀ s, w.start s → n / 1024 ≤ av 0 (w.base s) → av 0 (w.base s) ≤ n / 440 →
          ∃ N, w.pr N s (fun f => ∀ j, j ≤ N → w.ph (f j) ≠ 7) ≤ C * Real.exp (-(κ * n)) := by
  obtain ⟨θ, hθ, -, mgf⟩ := exp_moment' (ι := ι) hq hJ hp hp1
  obtain ⟨δ, c₂, B, hδ, hc₂, hB, lam₀, tcAll⟩ := try_constants (p₀ := p₀) (K₀ := K₀) hq hJ hη hK₁ hK₃ hθ
  refine ⟨δ, c₂, hδ, hc₂, lam₀, fun lam hlam ps K₂ pc hps hK₂ hpc hpc1 => ?_⟩
  have tc := tcAll lam hlam ps K₂ pc
  clear tcAll
  -- the phases
  obtain ⟨y, hy⟩ : ∃ y, y = 30 + 4 * K₂ := ⟨_, rfl⟩
  have y1 : 1 ≤ y := by linarith
  obtain ⟨κ₀, hκ₀⟩ : ∃ z, z = 1 + J + K₁ + K₃ + K₀ + K₂ + 8 * η + 6 * (η * K₂) + 6 * η := ⟨_, rfl⟩
  have ηK : 0 ≤ η * K₂ := by positivity
  have κ1 : 1 ≤ κ₀ := by linarith
  obtain ⟨κ₅, hκ₅⟩ : ∃ z, z = y ^ 5 * κ₀ := ⟨_, rfl⟩
  have y5 : 1 ≤ y ^ 5 := one_le_pow₀ y1
  have κ5 : κ₀ ≤ κ₅ := by rw [hκ₅]; exact le_mul_of_one_le_left (by linarith) y5
  obtain ⟨D, hD⟩ : ∃ z, z = 4 * K₂ + 2 := ⟨_, rfl⟩
  have D1 : 1 ≤ D := by linarith
  have Dκ : 0 < D * κ₅ := mul_pos (by linarith) (by linarith)
  -- the tries
  obtain ⟨σ, hσ⟩ : ∃ z, z = min (θ * (δ / 2)) (min (3 / 4 * ps) (1 / 2)) := ⟨_, rfl⟩
  have σ0 : 0 < σ := by rw [hσ]; exact lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have σ1 : σ ≤ θ * (δ / 2) := by rw [hσ]; exact min_le_left _ _
  have σ2 : σ ≤ 3 / 4 * ps := by rw [hσ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have σ3 : σ ≤ 1 / 2 := by rw [hσ]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨c₅, hc₅⟩ : ∃ z, z = 1 / (4096 * (K₂ + 1)) := ⟨_, rfl⟩
  have c50 : 0 < c₅ := by rw [hc₅]; positivity
  have c51 : 4096 * (K₂ + 1) * c₅ = 1 := by rw [hc₅]; field_simp
  -- step (f)
  obtain ⟨c₇, hc₇⟩ : ∃ z, z = min (η / (16777216 * (J + 1))) (1 / (12 * (K₂ + 1))) := ⟨_, rfl⟩
  have c70 : 0 < c₇ := by rw [hc₇]; exact lt_min (by positivity) (by positivity)
  have c71 : c₇ * (16777216 * (J + 1)) ≤ η := by rw [← le_div_iff₀ (by positivity), hc₇]; exact min_le_left _ _
  have c72 : c₇ * (12 * (K₂ + 1)) ≤ 1 := by rw [← le_div_iff₀ (by positivity), hc₇]; exact min_le_right _ _
  obtain ⟨c₉, hc₉⟩ : ∃ z, z = q * c₇ / (8 * (J + q)) := ⟨_, rfl⟩
  have c90 : 0 < c₉ := by rw [hc₉]; positivity
  have c91 : c₉ * (8 * (J + q)) = q * c₇ := by rw [hc₉]; field_simp
  -- the fluctuations
  obtain ⟨ε, hε⟩ : ∃ z, z = min (η / (4194304 * (D * κ₅))) (min (q * c₇ / (16 * (D * κ₅))) (σ * c₅ / (4 * (θ * κ₀)))) := ⟨_, rfl⟩
  have θκ : 0 < θ * κ₀ := mul_pos hθ (by linarith)
  have ε0 : 0 < ε := by rw [hε]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have ε1 : ε * (4194304 * (D * κ₅)) ≤ η := by rw [← le_div_iff₀ (by positivity), hε]; exact min_le_left _ _
  have ε2 : ε * (16 * (D * κ₅)) ≤ q * c₇ := by rw [← le_div_iff₀ (by positivity), hε]; exact (min_le_right _ _).trans (min_le_left _ _)
  have ε3 : ε * (4 * (θ * κ₀)) ≤ σ * c₅ := by rw [← le_div_iff₀ (by positivity), hε]; exact (min_le_right _ _).trans (min_le_right _ _)
  -- the rate
  obtain ⟨c₀, hc₀⟩ : ∃ z, z = min (θ * ε) (min (p₀ ^ 2 / 2 * ε) (min (pc * c₉) (σ * c₅ / 2))) := ⟨_, rfl⟩
  have c00 : 0 < c₀ := by rw [hc₀]; exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have c01 : c₀ ≤ θ * ε := by rw [hc₀]; exact min_le_left _ _
  have c02 : c₀ ≤ p₀ ^ 2 / 2 * ε := by rw [hc₀]; exact (min_le_right _ _).trans (min_le_left _ _)
  have c03 : c₀ ≤ pc * c₉ := by rw [hc₀]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have c04 : c₀ ≤ σ * c₅ / 2 := by rw [hc₀]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hh, hhh⟩ : ∃ z, z = 2 * η / q := ⟨_, rfl⟩
  have hh0 : 0 < hh := by rw [hhh]; positivity
  have hh1 : q / 2 * hh = η := by rw [hhh]; field_simp
  obtain ⟨KN, hKN⟩ : ∃ z, z = c₅ + 6 * hh + 6 * ε + c₇ + 20 := ⟨_, rfl⟩
  have KN0 : 0 < KN := by rw [hKN]; positivity
  obtain ⟨C₁, hC₁⟩ : ∃ z, z = 2 * Real.exp σ + Real.exp (σ + θ * (δ * (lam + 1))) / B := ⟨_, rfl⟩
  have C10 : 0 < C₁ := by rw [hC₁]; positivity
  obtain ⟨n₀, hn₀⟩ : ∃ z, z = 1 + 1 / ε + 16777216 * J / η + 12 * K₂ + 8 * (J + q) / (q * c₇) := ⟨_, rfl⟩
  refine ⟨Real.exp (c₀ / 2 * n₀) + (C₁ + 4 * KN ^ 2 * (8 / c₀ ^ 2)), c₀ / 2, by positivity, fun n hn S w hw s st h1 h2 => ?_⟩
  have E0 := Real.exp_pos (-(c₀ / 2 * n))
  rcases le_total n n₀ with small | large
  · refine ⟨0, (w.pr_le_one 0 s _).trans ?_⟩
    have : 1 ≤ Real.exp (c₀ / 2 * n₀) * Real.exp (-(c₀ / 2 * n)) := by
      rw [← Real.exp_add]; apply Real.one_le_exp
      have := mul_le_mul_of_nonneg_left small (show 0 ≤ c₀ / 2 by positivity)
      linarith
    have : 0 ≤ (C₁ + 4 * KN ^ 2 * (8 / c₀ ^ 2)) * Real.exp (-(c₀ / 2 * n)) := by positivity
    linarith
  -- `n` is large
  have t1 : 0 ≤ 1 / ε := by positivity
  have t2 : 0 ≤ 16777216 * J / η := by positivity
  have t3 : 0 ≤ 8 * (J + q) / (q * c₇) := by positivity
  have n1 : 1 ≤ n := by linarith
  have n2 : 1 ≤ ε * n := by have : 1 / ε ≤ n := by linarith
                            rw [div_le_iff₀ ε0] at this; linarith
  have n3 : 16777216 * J ≤ η * n := by have : 16777216 * J / η ≤ n := by linarith
                                       rw [div_le_iff₀ hη] at this; linarith
  have n4 : 12 * K₂ ≤ n := by linarith
  have n5 : 8 * (J + q) ≤ q * c₇ * n := by have : 8 * (J + q) / (q * c₇) ≤ n := by linarith
                                           rw [div_le_iff₀ (by positivity)] at this; linarith
  obtain ⟨a, ha⟩ : ∃ z, z = ε * n := ⟨_, rfl⟩
  rw [← ha] at n2
  obtain ⟨x, hx⟩ : ∃ z, z = κ₀ * a := ⟨_, rfl⟩
  have big : ∀ z, z ≤ κ₀ → z * a ≤ x := fun z hz => by rw [hx]; exact mul_le_mul_of_nonneg_right hz (by linarith)
  have big1 : κ₀ ≤ x := by rw [hx]; exact le_mul_of_one_le_right (by linarith) n2
  have x5 : y ^ 5 * x = κ₅ * a := by rw [hx, hκ₅]; ring
  have Dx : D * (y ^ 5 * x) = ε * (D * κ₅) * n := by rw [x5, ha]; ring
  have Dx1 : D * (y ^ 5 * x) * 4194304 ≤ η * n := by rw [Dx]; have := mul_le_mul_of_nonneg_right ε1 hn; linarith
  have Dx2 : D * (y ^ 5 * x) * 16 ≤ q * c₇ * n := by rw [Dx]; have := mul_le_mul_of_nonneg_right ε2 hn; linarith
  have x0 : 0 < x := by linarith
  have x50 : 0 < y ^ 5 * x := by positivity
  -- the integers
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈a⌉₊ := ⟨_, rfl⟩
  have ma : a ≤ m := by rw [hm]; exact Nat.le_ceil a
  have mb : (m : ℝ) < a + 1 := by rw [hm]; exact Nat.ceil_lt_add_one (by linarith)
  obtain ⟨M, hM⟩ : ∃ M, M = ⌊c₅ * n⌋₊ := ⟨_, rfl⟩
  have Ma : (M : ℝ) ≤ c₅ * n := by rw [hM]; exact Nat.floor_le (by positivity)
  have Mb : c₅ * n < M + 1 := by rw [hM]; exact Nat.lt_floor_add_one _
  obtain ⟨H, hH⟩ : ∃ H, H = ⌈hh * n⌉₊ := ⟨_, rfl⟩
  have Ha : hh * n ≤ H := by rw [hH]; exact Nat.le_ceil _
  have Hb : (H : ℝ) < hh * n + 1 := by rw [hH]; exact Nat.ceil_lt_add_one (by positivity)
  obtain ⟨H₂, hH₂⟩ : ∃ H, H = ⌈c₇ * n⌉₊ := ⟨_, rfl⟩
  have H2a : c₇ * n ≤ H₂ := by rw [hH₂]; exact Nat.le_ceil _
  have H2b : (H₂ : ℝ) < c₇ * n + 1 := by rw [hH₂]; exact Nat.ceil_lt_add_one (by positivity)
  obtain ⟨m', hm'⟩ : ∃ m, m = ⌈c₉ * n⌉₊ := ⟨_, rfl⟩
  have m'a : c₉ * n ≤ m' := by rw [hm']; exact Nat.le_ceil _
  have m'b : (m' : ℝ) < c₉ * n + 1 := by rw [hm']; exact Nat.ceil_lt_add_one (by positivity)
  obtain ⟨m₀, hm₀⟩ : ∃ m, m = ⌈2 * x / δ⌉₊ := ⟨_, rfl⟩
  have m0a : 2 * x ≤ δ * m₀ := by
    have : 2 * x / δ ≤ m₀ := by rw [hm₀]; exact Nat.le_ceil _
    rw [div_le_iff₀ hδ] at this; linarith
  have m0b : δ * m₀ ≤ 2 * x + δ := by
    have h : (m₀ : ℝ) < 2 * x / δ + 1 := by rw [hm₀]; exact Nat.ceil_lt_add_one (by positivity)
    have h' := mul_le_mul_of_nonneg_left h.le hδ.le
    have e : δ * (2 * x / δ + 1) = 2 * x + δ := by field_simp
    linarith
  obtain ⟨b, hb⟩ : ∃ z, z = min (1 / 2) (B * Real.exp (-(θ * (δ * (lam + m₀))))) := ⟨_, rfl⟩
  have b0 : 0 < b := by rw [hb]; exact lt_min (by norm_num) (by positivity)
  have ex := Real.add_one_le_exp (-σ)
  have pos : Params.Pos ⟨q, J, p₀, η, K₁, K₃, K₀, δ, c₂, lam, ps, K₂, pc, n⟩ := ⟨hq, hJ, hp, hp1, hη, hK₁, hK₃, hK₀, hK₂⟩
  have scale : ∀ g, g ≤ 5 → Params.Scale ⟨q, J, p₀, η, K₁, K₃, K₀, δ, c₂, lam, ps, K₂, pc, n⟩ a m ((30 + 4 * K₂) ^ g * x) := by
    intro g hg
    rw [← hy]
    have g1 : 1 ≤ y ^ g := one_le_pow₀ y1
    have g2 : y ^ g ≤ y ^ 5 := pow_le_pow_right₀ y1 hg
    have g3 : x ≤ y ^ g * x := le_mul_of_one_le_left x0.le g1
    have g4 : y ^ g * x ≤ y ^ 5 * x := mul_le_mul_of_nonneg_right g2 x0.le
    have g5 : y ^ 5 * x ≤ D * (y ^ 5 * x) := le_mul_of_one_le_left x50.le D1
    have a3 : (m : ℝ) + 1 ≤ 3 * a := by linarith
    refine ⟨by linarith, by linarith, (big 1 κ1).trans' (by linarith) |>.trans g3, ?_, ?_, ?_, ?_, ?_⟩
    · change J + K₁ + K₃ + K₀ + K₂ ≤ _; linarith
    · change η * K₂ * (m + 1) ≤ _
      have h1 := mul_le_mul_of_nonneg_left a3 ηK
      have h2 := big (6 * (η * K₂)) (by linarith)
      have h3 : 0 ≤ η * K₂ * a := mul_nonneg ηK (by linarith)
      linarith
    · change 2 * η * (m + 1) ≤ _
      have h1 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ 2 * η by linarith)
      have h2 := big (6 * η) (by linarith)
      linarith
    · change 8 * η ≤ _; linarith
    · change 4194304 * (y ^ g * x) ≤ η * n; linarith
  have bound := Rule.circuit_bound (w := w) (θ := θ) (B := B) hw (tc n) pos hps.le hpc.le hpc1 mgf (ρ := Real.exp (-σ)) (b := b) (by linarith) (by change 1 - 3 / 4 * ps ≤ _; linarith)
    (by change Real.exp (-(θ * (δ / 2))) ≤ _; exact Real.exp_le_exp.mpr (by linarith)) (m₀ := m₀) b0 (by rw [hb]; exact min_le_left _ _) (by rw [hb]; exact min_le_right _ _)
    (a := a) (m := m) (m' := m') (M := M) (N := M + 6 * (H + m + 1) + H₂) (H := H) (H₂ := H₂) st (x := x) (by change 4 * (η * K₂) ≤ x; linarith) scale (by change 2 * x ≤ δ * m₀; exact m0a) h1 h2
    (by
      change 2 * K₂ * M ≤ n / 2048
      have := mul_le_mul_of_nonneg_left Ma (show 0 ≤ 2 * K₂ by linarith)
      have e : K₂ * c₅ * n ≤ n / 4096 := by
        have : K₂ * c₅ ≤ 1 / 4096 := by linarith
        have := mul_le_mul_of_nonneg_right this hn
        linarith
      linarith)
    (by
      change η * n ≤ q / 2 * H
      have := mul_le_mul_of_nonneg_left Ha (show 0 ≤ q / 2 by linarith)
      rw [← mul_assoc, hh1] at this
      exact this)
    le_rfl
    (by
      change 4 * K₂ * ((30 + 4 * K₂) ^ 5 * x) + 2 * ((30 + 4 * K₂) ^ 5 * x) + J * H₂ < η * n / 2097152
      rw [← hy]
      have e : 4 * K₂ * (y ^ 5 * x) + 2 * (y ^ 5 * x) = D * (y ^ 5 * x) := by rw [hD]; ring
      rw [e]
      have q1 := mul_le_mul_of_nonneg_left H2b.le hJ
      have q2 := mul_le_mul_of_nonneg_right c71 hn
      have q3 : 0 < c₇ * n := by positivity
      have q4 : 0 < η * n := by positivity
      linarith)
    (by
      change K₂ * H₂ ≤ n / 6
      have q1 := mul_le_mul_of_nonneg_left H2b.le hK₂
      have q2 := mul_le_mul_of_nonneg_right c72 hn
      have q3 : 0 < c₇ * n := by positivity
      linarith)
    (by
      change 4 * K₂ * ((30 + 4 * K₂) ^ 5 * x) + 2 * ((30 + 4 * K₂) ^ 5 * x) + (J + q / 2) * m' < q / 2 * H₂
      rw [← hy]
      have e : 4 * K₂ * (y ^ 5 * x) + 2 * (y ^ 5 * x) = D * (y ^ 5 * x) := by rw [hD]; ring
      rw [e]
      have q1 : (J + q / 2) * m' ≤ (J + q) * (c₉ * n + 1) := mul_le_mul (by linarith) m'b.le (Nat.cast_nonneg _) (by linarith)
      have q2 : (J + q) * (c₉ * n) = q * c₇ * n / 8 := by rw [← c91]; ring
      have q3 := mul_le_mul_of_nonneg_left H2a (show 0 ≤ q / 2 by linarith)
      have q4 : 0 < q * c₇ * n := by positivity
      linarith)
  refine ⟨M + 6 * (H + m + 1) + H₂, bound.trans ?_⟩
  clear bound scale
  -- the four probabilities
  obtain ⟨E, hE⟩ : ∃ z, z = Real.exp (-(c₀ * n)) := ⟨_, rfl⟩
  have Epos : 0 < E := by rw [hE]; exact Real.exp_pos _
  have ρM : Real.exp (-σ) ^ M ≤ Real.exp (σ - σ * c₅ * n) := by
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left Mb.le σ0.le
    linarith
  have half : c₀ * n ≤ σ * c₅ * n / 2 := by have := mul_le_mul_of_nonneg_right c04 hn; linarith
  have σn : 0 ≤ σ * c₅ * n := by positivity
  have P1 : Real.exp (-σ) ^ M / b ≤ C₁ * E := by
    have p1 : Real.exp (-σ) ^ M / (1 / 2) ≤ 2 * Real.exp σ * E := by
      have : Real.exp (σ - σ * c₅ * n) ≤ Real.exp σ * E := by rw [hE, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      rw [div_div_eq_mul_div, div_one]
      linarith
    have p2 : Real.exp (-σ) ^ M / (B * Real.exp (-(θ * (δ * (lam + m₀))))) ≤ Real.exp (σ + θ * (δ * (lam + 1))) / B * E := by
      obtain ⟨A, hA⟩ : ∃ A, A = σ + θ * (δ * (lam + 1)) := ⟨_, rfl⟩
      obtain ⟨Z, hZ⟩ : ∃ Z, Z = θ * (δ * (lam + m₀)) := ⟨_, rfl⟩
      rw [← hA, ← hZ, div_le_iff₀ (by positivity)]
      have e : Real.exp A / B * E * (B * Real.exp (-Z)) = Real.exp (A + -(c₀ * n) + -Z) := by
        rw [Real.exp_add, Real.exp_add, ← hE]; field_simp
      rw [e]
      refine ρM.trans (Real.exp_le_exp.mpr ?_)
      have q1 := mul_le_mul_of_nonneg_left m0b hθ.le
      have q2 := mul_le_mul_of_nonneg_right ε3 hn
      have q3 : θ * x = ε * (θ * κ₀) * n := by rw [hx, ha]; ring
      rw [hA, hZ]
      linarith
    have q1 : 0 < 2 * Real.exp σ * E := by positivity
    have q2 : 0 < Real.exp (σ + θ * (δ * (lam + 1))) / B * E := by positivity
    rw [hC₁, add_mul]
    rcases min_choice (1 / 2 : ℝ) (B * Real.exp (-(θ * (δ * (lam + m₀))))) with h | h
    · rw [hb, h]; linarith
    · rw [hb, h]; linarith
  have P2 : Real.exp (-(θ * a)) ≤ E := by
    rw [hE, ha]; apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right c01 hn
    linarith
  have P3 : (1 - p₀ ^ 2 / 2) ^ m ≤ E := by
    rw [hE]; refine pow_le_exp (by nlinarith) m ?_
    have q1 := mul_le_mul_of_nonneg_right c02 hn
    have q2 := mul_le_mul_of_nonneg_left ma (show 0 ≤ p₀ ^ 2 / 2 by positivity)
    rw [ha] at q2
    linarith
  have P4 : (1 - pc) ^ m' ≤ E := by
    rw [hE]; refine pow_le_exp hpc1 m' ?_
    have q1 := mul_le_mul_of_nonneg_right c03 hn
    have q2 := mul_le_mul_of_nonneg_left m'a hpc.le
    linarith
  obtain ⟨N', hN'⟩ : ∃ z : ℝ, z = ((M + 6 * (H + m + 1) + H₂ : ℕ) : ℝ) + 1 := ⟨_, rfl⟩
  have N0 : 0 ≤ N' := by rw [hN']; positivity
  have N1 : N' ≤ KN * n := by
    rw [hN', hKN]; push_cast
    rw [ha] at mb
    linarith
  change Real.exp (-σ) ^ M / b + ((((M + 6 * (H + m + 1) + H₂ : ℕ) : ℝ) + 1) * ((((M + 6 * (H + m + 1) + H₂ : ℕ) : ℝ) + 1) * Real.exp (-(θ * a))) +
    ((((M + 6 * (H + m + 1) + H₂ : ℕ) : ℝ) + 1) * ((((M + 6 * (H + m + 1) + H₂ : ℕ) : ℝ) + 1) * (2 * (1 - p₀ ^ 2 / 2) ^ m)) +
    (((M + 6 * (H + m + 1) + H₂ : ℕ) : ℝ) + 1) * ((((M + 6 * (H + m + 1) + H₂ : ℕ) : ℝ) + 1) * (1 - pc) ^ m'))) ≤ _
  rw [← hN']
  have sq : ∀ z, z ≤ E → N' * (N' * z) ≤ KN ^ 2 * (n ^ 2 * E) := by
    intro z hz
    calc N' * (N' * z) ≤ N' * (N' * E) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz N0) N0
      _ = N' * N' * E := by ring
      _ ≤ (KN * n) * (KN * n) * E := mul_le_mul_of_nonneg_right (mul_le_mul N1 N1 N0 (by positivity)) Epos.le
      _ = KN ^ 2 * (n ^ 2 * E) := by ring
  have s2 := sq _ P2
  have s3 := sq _ P3
  have s4 := sq _ P4
  have q := square_le_exp c00 hn
  rw [← hE] at q
  have q' := mul_le_mul_of_nonneg_left q (show 0 ≤ 4 * KN ^ 2 by positivity)
  have E1 : C₁ * E ≤ C₁ * Real.exp (-(c₀ / 2 * n)) := by
    refine mul_le_mul_of_nonneg_left ?_ C10.le
    rw [hE]; apply Real.exp_le_exp.mpr
    have : 0 ≤ c₀ * n := by positivity
    linarith
  have last : 0 ≤ Real.exp (c₀ / 2 * n₀) * Real.exp (-(c₀ / 2 * n)) := by positivity
  linarith

end KagomeFront
