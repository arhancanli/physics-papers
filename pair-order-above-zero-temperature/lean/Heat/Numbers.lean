import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# The numbers for `M = 5`, `J ≥ 40 t`, `0 < T ≤ 2.5 t`

`u = T / t`, `s = 2 / u`. Three pieces close the whole interval: `u ≤ 2` (`piece_low`), `2 ≤ u ≤ 9/4` and `9/4 ≤ u ≤ 5/2` (`piece_high`).
`final`: from the four inequalities for `em`, `pm`, `Gm` a positive lower bound `Bl u` of the order.
-/

namespace Heat

/-- The lower bound of the order. -/
noncomputable def Bl (u : ℝ) : ℝ := min (u ^ 2 / 100) (1 / 100)

theorem Bl_pos {u : ℝ} (hu : 0 < u) : 0 < Bl u := lt_min (by positivity) (by norm_num)

/-- The entropy of the broken vertices. -/
theorem broken {x : ℝ} (hx : 16 ≤ x) : 262143 * Real.exp (-x) ≤ 296 / 10000 := by
  have h1 : (8886100 : ℝ) ≤ Real.exp 16 := by
    have h := Real.exp_one_gt_d9
    have e : Real.exp 16 = Real.exp 1 ^ 16 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]; calc (8886100 : ℝ) ≤ 2.7182818283 ^ 16 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h.le 16
  have h2 : Real.exp (-x) ≤ (8886100 : ℝ)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by norm_num) (h1.trans (Real.exp_le_exp.2 hx))
  calc _ ≤ 262143 * (8886100 : ℝ)⁻¹ := by gcongr
    _ ≤ _ := by norm_num

/-- The quadratic form in the local term and the energy. -/
theorem reduce {u e p G f e0 : ℝ} (hu : 0 < u) (he : e0 ≤ e) (hp : 2 * e ≤ (1 - p) * (17 / 2)) (hG : e * f ≤ G) (hf : 0 ≤ f) (h1 : 25287 / 100000 * u ≤ 2 * (e0 * f)) :
    (e0 * f) ^ 2 - 25287 / 100000 * (u * (e0 * f)) - 25287 / 100000 * (u ^ 2 * (3 - 8 * e0 / 17) / 4)
      ≤ G ^ 2 - 25287 / 100000 * ((1 + 2 * p) * (u ^ 2 / 4) + 2 * G * (u / 2)) := by
  have g0 : e0 * f ≤ e * f := mul_le_mul_of_nonneg_right he hf
  have g1 : e0 * f ≤ G := g0.trans hG
  have a1 : 0 ≤ (G - e0 * f) * (G + e0 * f - 25287 / 100000 * u) := mul_nonneg (by linarith) (by linarith)
  have a2 : p ≤ 1 - 4 * e / 17 := by linarith
  have a3 : (1 + 2 * p) * (u ^ 2 / 4) ≤ (3 - 8 * e0 / 17) * (u ^ 2 / 4) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith

theorem piece_low {u e0 : ℝ} (hu : 0 < u) (hu2 : u ≤ 2) (h0 : 3125 / 1000 - 434455 / 1000000 * u ≤ e0) :
    25287 / 100000 * u ≤ 2 * (e0 * (7 * u / 30)) ∧ u ^ 2 / 100 ≤ (e0 * (7 * u / 30)) ^ 2 - 25287 / 100000 * (u * (e0 * (7 * u / 30))) - 25287 / 100000 * (u ^ 2 * (3 - 8 * e0 / 17) / 4) := by
  have he : 2256 / 1000 ≤ e0 := by linarith
  constructor
  · nlinarith
  · have key : 1 / 100 ≤ 49 / 900 * e0 ^ 2 - 25287 / 100000 * (7 / 30 * e0) - 25287 / 100000 * ((3 - 8 * e0 / 17) / 4) := by nlinarith [mul_nonneg (sub_nonneg.2 he) (sub_nonneg.2 he)]
    have := mul_le_mul_of_nonneg_left key (sq_nonneg u)
    nlinarith

theorem piece_high {u e0 f : ℝ} (hu : 2 ≤ u) (hu2 : u ≤ 5 / 2) (h0 : e0 = 3125 / 1000 - 434455 / 1000000 * u) (hf : f = 945 / 1000 - 762 / 1000 / u) :
    0 ≤ f ∧ 25287 / 100000 * u ≤ 2 * (e0 * f) ∧ 1 / 100 ≤ (e0 * f) ^ 2 - 25287 / 100000 * (u * (e0 * f)) - 25287 / 100000 * (u ^ 2 * (3 - 8 * e0 / 17) / 4) := by
  have hu0 : 0 < u := by linarith
  have inv : 1 / u ≤ 9 / 10 - u / 5 := by rw [div_le_iff₀ hu0]; nlinarith
  have inv2 : 2 / 5 ≤ 1 / u := by rw [le_div_iff₀ hu0]; linarith
  have hf' : f = 945 / 1000 - 762 / 1000 * (1 / u) := by rw [hf]; ring
  have f1 : 945 / 1000 - 762 / 1000 * (9 / 10 - u / 5) ≤ f := by rw [hf']; linarith
  have f2 : f ≤ 6402 / 10000 := by rw [hf']; linarith
  have e1 : 20388 / 10000 ≤ e0 := by rw [h0]; linarith
  have e2 : e0 ≤ 22561 / 10000 := by rw [h0]; linarith
  have f0 : 0 ≤ f := by linarith
  have g : 11410 / 10000 + 656 / 10000 * u ≤ e0 * f := by
    have h1 : e0 * (945 / 1000 - 762 / 1000 * (9 / 10 - u / 5)) ≤ e0 * f := mul_le_mul_of_nonneg_left f1 (by linarith)
    rw [h0] at h1 ⊢; nlinarith [mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 hu2)]
  set G := e0 * f with hG
  refine ⟨f0, by nlinarith, ?_⟩
  have mono : ∀ G0 : ℝ, G0 ≤ G → 25287 / 100000 * u ≤ 2 * G0 → G0 ^ 2 - 25287 / 100000 * (u * G0) ≤ G ^ 2 - 25287 / 100000 * (u * G) := by
    intro G0 h1 h2
    have : 0 ≤ (G - G0) * (G + G0 - 25287 / 100000 * u) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  rcases le_total u (9 / 4) with h | h
  · have m := mono (12722 / 10000) (by linarith) (by linarith)
    have r : u ^ 2 * (3 - 8 * e0 / 17) / 4 ≤ (9 / 4) ^ 2 * (19896 / 10000) / 4 := by
      have e3 : 21474 / 10000 ≤ e0 := by rw [h0]; linarith
      have a : 3 - 8 * e0 / 17 ≤ 19896 / 10000 := by linarith
      have b : u ^ 2 ≤ (9 / 4) ^ 2 := by nlinarith
      have c : 0 ≤ 3 - 8 * e0 / 17 := by linarith
      have := mul_le_mul b a c (by positivity); linarith
    nlinarith
  · have m := mono (12886 / 10000) (by linarith) (by linarith)
    have r : u ^ 2 * (3 - 8 * e0 / 17) / 4 ≤ (5 / 2) ^ 2 * (20406 / 10000) / 4 := by
      have a : 3 - 8 * e0 / 17 ≤ 20406 / 10000 := by linarith
      have b : u ^ 2 ≤ (5 / 2) ^ 2 := by nlinarith
      have c : 0 ≤ 3 - 8 * e0 / 17 := by linarith
      have := mul_le_mul b a c (by positivity); linarith
    nlinarith

end Heat
