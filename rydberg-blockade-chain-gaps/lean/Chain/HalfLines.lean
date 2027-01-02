import Chain.Form
import Chain.Short
import Chain.Ring
import Chain.MainStatement
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Proof of `OneVacuum` and `TwoVacua` (see MainStatement.lean), without any computed data. -/

namespace Chain

open Matrix Finset TwoLevel

theorem rydberg_sum (Δ b : ℝ) (n : ℕ) :
    (rydberg Δ).Z b (n + 1) = ∑ i, Real.exp (-b * (ham_symm n Δ 1).eigenvalues i) := by
  rw [rydberg_Z, trace_exp_eq (ham_symm n Δ 1)]

theorem ring_two (Δ b : ℝ) : (rydberg Δ).Z b 2 = ∑ i, Real.exp (-b * (ham_symm 1 Δ 1).eigenvalues i) := rydberg_sum Δ b 1
theorem ring_three (Δ b : ℝ) : (rydberg Δ).Z b 3 = ∑ i, Real.exp (-b * (ham_symm 2 Δ 1).eigenvalues i) := rydberg_sum Δ b 2
theorem ring_four (Δ b : ℝ) : (rydberg Δ).Z b 4 = ∑ i, Real.exp (-b * (ham_symm 3 Δ 1).eigenvalues i) := rydberg_sum Δ b 3

theorem exp_neg_six : Real.exp (-6) ≤ 1 / 400 := by
  have h : Real.exp (-6) = Real.exp (-1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_neg_one_lt_d9.le 6).trans (by norm_num)

theorem exp_neg_eight : Real.exp (-8) ≤ 33547 / 100000000 := by
  have h : Real.exp (-8) = Real.exp (-1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_neg_one_lt_d9.le 8).trans (by norm_num)

theorem exp_small {y M : ℝ} (hM : 1 < M) (h : y ≤ 1 / M) : Real.exp y ≤ M / (M - 1) := by
  have h1 := Real.add_one_le_exp (-(1 / M))
  have hM0 : 0 < M := by linarith
  have h2 : Real.exp (1 / M) * Real.exp (-(1 / M)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine (Real.exp_le_exp.2 h).trans ?_
  rw [le_div_iff₀ (by linarith)]
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / M)).le
  rw [h2] at h3
  have h4 : Real.exp (1 / M) * (-(1 / M) + 1) * M = Real.exp (1 / M) * (M - 1) := by
    have : (-(1 / M) + 1) * M = M - 1 := by rw [add_mul, neg_mul, div_mul_cancel₀ _ hM0.ne']; ring
    rw [mul_assoc, this]
  rw [← h4]; exact (mul_le_mul_of_nonneg_right h3 hM0.le).trans (by rw [one_mul])

/-- The disordered region: one lowest state for every number of atoms. -/
theorem oneVacuum : OneVacuum := by
  intro Δ hΔ n hn
  have hD : 0 < -Δ := by linarith
  set b := 6 / -Δ with hb'
  have hb : 0 < b := by positivity
  have h2b : 0 < 2 * b := by positivity
  have hbD : b * -Δ = 6 := by rw [hb', div_mul_cancel₀ _ hD.ne']
  have hx : (b / 2) ^ 2 / (b * -Δ) ≤ 1 / 96 := by
    have hb2 : b ≤ 1 / 2 := by rw [hb', div_le_iff₀ hD]; linarith
    rw [hbD]
    have : (b / 2) ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith
  set ζ := Real.exp ((b / 2) ^ 2 / (b * -Δ)) + Real.exp (-(b * -Δ)) with hζ
  have ζ0 : 0 ≤ ζ := by positivity
  have ζ1 : ζ ≤ 10131 / 10000 := by
    have a1 := exp_small (by norm_num) hx
    have a2 : Real.exp (-(b * -Δ)) ≤ 1 / 400 := by rw [hbD]; exact exp_neg_six
    rw [hζ]
    exact (add_le_add a1 a2).trans (by norm_num)
  have Z2 : (rydberg Δ).Z b 2 ≤ ζ ^ 2 := by rw [ring_two]; exact free_bound 1 hb (by linarith)
  have Z4 : (rydberg Δ).Z b 4 ≤ ζ ^ 4 := by rw [ring_four]; exact free_bound 3 hb (by linarith)
  have Y4 : 1 ≤ (rydberg Δ).Z b 4 := by rw [ring_four]; exact Z_one_le 3 Δ b
  have Y4' : 1 ≤ (rydberg Δ).Z (2 * b) 4 := by rw [ring_four]; exact Z_one_le 3 Δ _
  have ζ8 : ζ ^ 8 ≤ 10 / 9 := (pow_le_pow_left₀ ζ0 ζ1 8).trans (by norm_num)
  have ζ4 : ζ ^ 4 ≤ 10 / 9 := (pow_le_pow_left₀ ζ0 ζ1 4).trans (by norm_num)
  have D : OneData (rydberg Δ) 2 b (1 / 10) (1 / 10) := by
    constructor
    · have h := pow_le_pow_left₀ ((rydberg Δ).Z_nonneg b 2) Z2 2
      rw [← pow_mul] at h
      show (1 - 1 / 10) * (rydberg Δ).Z b 2 ^ 2 ≤ (rydberg Δ).Z b 4
      norm_num at h ⊢; linarith
    · have h := pow_le_pow_left₀ ((rydberg Δ).Z_nonneg b 4) Z4 2
      rw [← pow_mul] at h
      show (1 - 1 / 10) * (rydberg Δ).Z b 4 ^ 2 ≤ (rydberg Δ).Z (2 * b) 4
      norm_num at h ⊢; linarith
  obtain ⟨i₀, hi⟩ := oneLevelRule (rydberg Δ) 2 b _ _ even_two le_rfl hb le_rfl le_rfl D (n + 1) (by omega)
  have hg : 3 / 5 / b = |Δ| / 10 := by
    rw [abs_of_neg (by linarith : Δ < 0), hb', div_div_eq_mul_div]; ring
  rw [hg] at hi
  exact ⟨i₀, hi⟩

/-! ### The ordered region -/

section ordered
variable {Δ : ℝ}

/-- `t = bΔ`; the three short rings, `E = exp(t/4)`, `Y = exp(2t/Δ²)`. -/
theorem short_rings (hΔ : 0 < Δ) {t : ℝ} (ht : 0 ≤ t) :
    (2 * Real.exp t ≤ (rydberg Δ).Z (t / Δ) 2 ∧
      (rydberg Δ).Z (t / Δ) 2 ≤ Real.exp t * (2 * Real.exp (2 * t / Δ ^ 2) + Real.exp (-(3 * t / 4)))) ∧
    (rydberg Δ).Z (t / Δ) 3 ≤ Real.exp (3 * t / 2) *
      (3 * (Real.exp (-(3 * t / 8)) * Real.exp (2 * t / Δ ^ 2)) + Real.exp (-(3 * t / 8)) ^ 3) ∧
    (2 * Real.exp t ^ 2 ≤ (rydberg Δ).Z (t / Δ) 4 ∧
      (rydberg Δ).Z (t / Δ) 4 ≤ Real.exp t ^ 2 * (2 * Real.exp (2 * t / Δ ^ 2) ^ 2 +
        4 * (Real.exp (-(3 * t / 4)) * Real.exp (2 * t / Δ ^ 2)) + Real.exp (-(3 * t / 4)) ^ 2)) := by
  have hb : 0 ≤ t / Δ := by positivity
  have e1 : t / Δ * Δ = t := div_mul_cancel₀ _ hΔ.ne'
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [ring_two]
    refine le_trans ?_ (Z_lower ups_two Δ (t / Δ))
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton, Nat.cast_zero, Nat.cast_one, mul_one, mul_zero, Real.exp_zero, e1]
    linarith
  · rw [ring_two]
    refine (Z_upper degrees_two ups_two hΔ hb).trans (le_of_eq ?_)
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton, Nat.cast_zero, Nat.cast_one]
    have a0 : t / Δ * (Δ * 0 + Δ / 8 * ((1 : ℝ) + 1 - 2 * 0) + 2 * 0 / Δ) = t + -(3 * t / 4) := by field_simp; ring
    have a1 : t / Δ * (Δ * 1 + Δ / 8 * ((1 : ℝ) + 1 - 2 * 1) + 2 * 1 / Δ) = t + 2 * t / Δ ^ 2 := by field_simp; ring
    rw [a0, a1, Real.exp_add, Real.exp_add]; ring
  · rw [ring_three]
    refine (Z_upper degrees_three ups_three hΔ hb).trans (le_of_eq ?_)
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    have a0 : t / Δ * (Δ * 0 + Δ / 8 * ((2 : ℝ) + 1 - 2 * 0) + 2 * 0 / Δ) = 3 * t / 2 + (3 : ℕ) * -(3 * t / 8) := by
      push_cast; field_simp; ring
    have a1 : t / Δ * (Δ * 1 + Δ / 8 * ((2 : ℝ) + 1 - 2 * 1) + 2 * 1 / Δ) =
        3 * t / 2 + (-(3 * t / 8) + 2 * t / Δ ^ 2) := by field_simp; ring
    rw [a0, a1, Real.exp_add, Real.exp_add (3 * t / 2), Real.exp_add, Real.exp_nat_mul]; ring
  · rw [ring_four]
    refine le_trans ?_ (Z_lower ups_four Δ (t / Δ))
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_one, mul_zero, Real.exp_zero, e1]
    have a2 : t / Δ * (Δ * 2) = t + t := by field_simp; ring
    rw [a2, Real.exp_add]
    linarith [Real.exp_pos t]
  · rw [ring_four]
    refine (Z_upper degrees_four ups_four hΔ hb).trans (le_of_eq ?_)
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    have a0 : t / Δ * (Δ * 0 + Δ / 8 * ((3 : ℝ) + 1 - 2 * 0) + 2 * 0 / Δ) =
        (t + t) + (2 : ℕ) * -(3 * t / 4) := by push_cast; field_simp; ring
    have a1 : t / Δ * (Δ * 1 + Δ / 8 * ((3 : ℝ) + 1 - 2 * 1) + 2 * 1 / Δ) =
        (t + t) + (-(3 * t / 4) + 2 * t / Δ ^ 2) := by field_simp; ring
    have a2 : t / Δ * (Δ * 2 + Δ / 8 * ((3 : ℝ) + 1 - 2 * 2) + 2 * 2 / Δ) =
        (t + t) + (2 : ℕ) * (2 * t / Δ ^ 2) := by push_cast; field_simp; ring
    rw [a0, a1, a2, Real.exp_add (t + t), Real.exp_add (t + t), Real.exp_add (t + t), Real.exp_add t, Real.exp_add,
      Real.exp_nat_mul, Real.exp_nat_mul]; ring

/-- The five numbers on the half-line `Δ ≥ 400`, at `L = 2` and `b = 64/(3Δ)`. -/
theorem ordered_data (hΔ : 400 ≤ Δ) : TwoData (rydberg Δ) 2 (64 / 3 / Δ)
    (11 / 10000) (23 / 10000) (6 / 10000) (11 / 10000) (11 / 10000) := by
  have hΔ0 : 0 < Δ := by linarith
  have hb : 0 < 64 / 3 / Δ := by positivity
  obtain ⟨⟨l2, u2⟩, u3, l4, u4⟩ := short_rings hΔ0 (t := 64 / 3) (by norm_num)
  obtain ⟨⟨l2', u2'⟩, -, l4', -⟩ := short_rings hΔ0 (t := 2 * (64 / 3)) (by norm_num)
  obtain ⟨⟨-, u2''⟩, -, -, -⟩ := short_rings hΔ0 (t := 4 * (64 / 3)) (by norm_num)
  have b2 : 2 * (64 / 3) / Δ = 2 * (64 / 3 / Δ) := by ring
  have b4 : 4 * (64 / 3) / Δ = 4 * (64 / 3 / Δ) := by ring
  rw [b2] at l2' u2' l4'
  rw [b4] at u2''
  -- the numbers
  set q := Real.exp (64 / 3) with hq
  set r := Real.exp (3 * (64 / 3) / 2) with hr
  set Y := Real.exp (2 * (64 / 3) / Δ ^ 2) with hY
  have q0 : 0 < q := Real.exp_pos _
  have r0 : 0 < r := Real.exp_pos _
  have Y0 : 0 < Y := Real.exp_pos _
  have hr2 : r ^ 2 = q ^ 3 := by
    rw [hr, hq, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
  have x1 : Real.exp (2 * (64 / 3)) = q ^ 2 := by rw [hq, ← Real.exp_nat_mul]; norm_num
  have x2 : Real.exp (4 * (64 / 3)) = q ^ 4 := by rw [hq, ← Real.exp_nat_mul]; norm_num
  have x3 : Real.exp (2 * (2 * (64 / 3)) / Δ ^ 2) = Y ^ 2 := by
    rw [hY, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have x4 : Real.exp (2 * (4 * (64 / 3)) / Δ ^ 2) = Y ^ 4 := by
    rw [hY, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have x5 : Real.exp (-(3 * (64 / 3) / 8)) = Real.exp (-8) := by norm_num
  have x6 : Real.exp (-(3 * (64 / 3) / 4)) = Real.exp (-8) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have x7 : Real.exp (-(3 * (2 * (64 / 3)) / 4)) = Real.exp (-8) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have x8 : Real.exp (-(3 * (4 * (64 / 3)) / 4)) = Real.exp (-8) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
  rw [x6] at u2 u4
  rw [x5] at u3
  rw [x1, x3, x7] at u2'
  rw [x1] at l2' l4'
  rw [x2, x4, x8] at u2''
  have hδ := exp_neg_eight
  have hδ0 := Real.exp_pos (-8)
  generalize Real.exp (-8) = δ at *
  have hY1 : Y ≤ 3750 / 3749 := by
    have h : 2 * (64 / 3) / Δ ^ 2 ≤ 1 / 3750 := by
      rw [div_le_iff₀ (by positivity)]
      have := pow_le_pow_left₀ (by norm_num) hΔ 2
      linarith
    exact (exp_small (by norm_num) h).trans (by norm_num)
  clear_value q r Y
  have d2 : δ ^ 2 ≤ 12 / 100000000 := (pow_le_pow_left₀ hδ0.le hδ 2).trans (by norm_num)
  have d3 : δ ^ 3 ≤ 1 / 10000000000 := (pow_le_pow_left₀ hδ0.le hδ 3).trans (by norm_num)
  have d4 : δ ^ 4 ≤ 1 / 10000000000 := (pow_le_pow_left₀ hδ0.le hδ 4).trans (by norm_num)
  have d8 : δ ^ 8 ≤ 1 / 10000000000 := (pow_le_pow_left₀ hδ0.le hδ 8).trans (by norm_num)
  have Y2 : Y ^ 2 ≤ (3750 / 3749) ^ 2 := pow_le_pow_left₀ Y0.le hY1 2
  have Y4 : Y ^ 4 ≤ (3750 / 3749) ^ 4 := pow_le_pow_left₀ Y0.le hY1 4
  have dY : δ * Y ≤ 33547 / 100000000 * (3750 / 3749) := mul_le_mul hδ hY1 Y0.le (by norm_num)
  have dY2 : δ ^ 2 * Y ≤ 12 / 100000000 * (3750 / 3749) := mul_le_mul d2 hY1 Y0.le (by norm_num)
  have n2 := (rydberg Δ).Z_nonneg (64 / 3 / Δ) 2
  have n3 := (rydberg Δ).Z_nonneg (64 / 3 / Δ) 3
  have n4 := (rydberg Δ).Z_nonneg (64 / 3 / Δ) 4
  have A2 : (rydberg Δ).Z (64 / 3 / Δ) 2 ≤ q * (20005337 / 10000000) :=
    u2.trans (mul_le_mul_of_nonneg_left (by linarith) q0.le)
  have A3 : (rydberg Δ).Z (64 / 3 / Δ) 3 ≤ r * (100668 / 100000000) :=
    u3.trans (mul_le_mul_of_nonneg_left (by linarith) r0.le)
  have A4 : (rydberg Δ).Z (64 / 3 / Δ) 4 ≤ q ^ 2 * (2001068 / 1000000) :=
    u4.trans (mul_le_mul_of_nonneg_left (by linarith [show (δ ^ 2) ^ 2 = δ ^ 4 by ring]) (by positivity))
  have A2' : (rydberg Δ).Z (2 * (64 / 3 / Δ)) 2 ≤ q ^ 2 * (2001068 / 1000000) :=
    u2'.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have A2'' : (rydberg Δ).Z (4 * (64 / 3 / Δ)) 2 ≤ q ^ 4 * (200214 / 100000) :=
    u2''.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  generalize hz2 : (rydberg Δ).Z (64 / 3 / Δ) 2 = z2 at *
  generalize hz4 : (rydberg Δ).Z (64 / 3 / Δ) 4 = z4 at *
  have B2 := pow_le_pow_left₀ n2 A2 2
  have B2l := pow_le_pow_left₀ (by positivity) l2 2
  have B2l' := pow_le_pow_left₀ (by positivity) l2' 2
  have B4 := pow_le_pow_left₀ n4 A4 2
  have q2 : 0 < q ^ 2 := by positivity
  have q4 : 0 < q ^ 4 := by positivity
  refine two_data_of (η := 6 / 10000) (W := 10006 / 20000) (π := 49973 / 100000) hb le_rfl even_two (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_
  · -- the ring of three atoms
    have h43 := four_le_three (S := rydberg Δ) hb
    rw [hz4] at h43
    have T0 : 0 ≤ ∑' a, |(rydberg Δ).κ (64 / 3 / Δ) a| ^ (2 + 1) := tsum_nonneg fun a => by positivity
    show (rydberg Δ).Z (64 / 3 / Δ) 3 ≤ _
    refine (pow_le_pow_iff_left₀ n3 (mul_nonneg (by norm_num) T0) (show 4 ≠ 0 by norm_num)).1 ?_
    have c1 := pow_le_pow_left₀ n3 A3 4
    have c2 := pow_le_pow_left₀ (by positivity) l4 3
    have c3 : r ^ 4 = q ^ 6 := by
      calc r ^ 4 = (r ^ 2) ^ 2 := by ring
        _ = q ^ 6 := by rw [hr2]; ring
    have q6 : 0 < q ^ 6 := by positivity
    calc _ ≤ (r * (100668 / 100000000)) ^ 4 := c1
      _ = q ^ 6 * (100668 / 100000000) ^ 4 := by rw [mul_pow, c3]
      _ ≤ q ^ 6 * ((6 / 10000) ^ 4 * 8) := mul_le_mul_of_nonneg_left (by norm_num) q6.le
      _ = (6 / 10000) ^ 4 * (2 * q ^ 2) ^ 3 := by ring
      _ ≤ (6 / 10000) ^ 4 * (∑' a, |(rydberg Δ).κ (64 / 3 / Δ) a| ^ (2 + 1)) ^ 4 :=
          mul_le_mul_of_nonneg_left (c2.trans h43) (by norm_num)
      _ = _ := by rw [mul_pow]
  · show 49973 / 100000 * (rydberg Δ).Z (64 / 3 / Δ) 2 ^ 2 ≤ (rydberg Δ).Z (64 / 3 / Δ) 4
    rw [hz2, hz4]
    rw [mul_pow] at B2; linarith
  · rw [hz2]; rw [mul_pow] at B2l; linarith
  · rw [mul_pow] at B2l'
    have : (q ^ 2) ^ 2 = q ^ 4 := by ring
    rw [this] at B2l'; linarith
  · show (1 - 11 / 10000) * (rydberg Δ).Z (64 / 3 / Δ) 4 ^ 2 ≤ 2 * (rydberg Δ).Z (2 * (64 / 3 / Δ)) 4
    rw [hz4]; rw [mul_pow] at B4
    have : (q ^ 2) ^ 2 = q ^ 4 := by ring
    rw [this] at B4 l4'; linarith

end ordered

/-- The ordered region: two lowest states for every even number of atoms. -/
theorem twoVacua : TwoVacua := by
  intro Δ hΔ n hn he
  have hΔ0 : 0 < Δ := by linarith
  have hb : 0 < 64 / 3 / Δ := by positivity
  obtain ⟨i₀, i₁, h0, h1, h2, h3⟩ := twoLevelRule_small (rydberg Δ) 2 (64 / 3 / Δ) _ _ _ _ _ even_two le_rfl hb
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (ordered_data hΔ) (n + 1) he (by omega)
  refine ⟨i₀, i₁, h0, h1, h2.trans (le_of_eq ?_), fun i hi0 hi1 => ?_⟩
  · have e1 : -(2 / 5 * ((n + 1 : ℕ) : ℝ) / (4 * ((2 : ℕ) : ℝ))) = -((n + 1 : ℕ) : ℝ) / 20 := by push_cast; ring
    rw [e1]
    have e2 : Real.exp (-((n + 1 : ℕ) : ℝ) / 20) / (8 * (64 / 3 / Δ)) =
        3 * Δ / 512 * Real.exp (-((n + 1 : ℕ) : ℝ) / 20) := by field_simp; ring
    rw [e2]; rfl
  · have e3 : 2 / 5 / (64 / 3 / Δ) = 3 * Δ / 160 := by field_simp; ring
    have := h3 i hi0 hi1
    rw [e3] at this; exact this

end Chain
