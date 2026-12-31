/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# The numbers `Δ`, `C` and `ρ` and the inequalities `(E1)`, `(E2)` for short time steps
-/

open Filter Topology Real

namespace ZeroConductivity

/-- `Δ = √((U/2 - w)² - 2w²)`. -/
noncomputable def Dl (U w : ℝ) : ℝ := √((U / 2 - w) ^ 2 - 2 * w ^ 2)

/-- `C = (U/2 + (√2 - 1) w) / Δ`. -/
noncomputable def Cw (U w : ℝ) : ℝ := (U / 2 + (√2 - 1) * w) / Dl U w

/-- `ρ = (U/2 - w - Δ) / (√2 w)`. -/
noncomputable def rr (U w : ℝ) : ℝ := (U / 2 - w - Dl U w) / (√2 * w)

theorem Dl_facts {U w : ℝ} (hw : 0 < w) (h : (1 + √2) * w < U / 2) :
    0 < Dl U w ∧ Dl U w ^ 2 = (U / 2 - w) ^ 2 - 2 * w ^ 2 ∧ 0 < rr U w ∧ rr U w < 1 ∧
    -(U / 2) + w + Dl U w + √2 * w * rr U w = 0 ∧ rr U w * (-(U / 2) + w - Dl U w) + √2 * w = 0 ∧
    (1 + rr U w) / (1 - rr U w) = Cw U w := by
  have s0 : 0 < √2 := by positivity
  have s2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hb : 0 < √2 * w := by positivity
  have hab : √2 * w < U / 2 - w := by linarith
  have e2 : (√2 * w) ^ 2 = 2 * w ^ 2 := by rw [mul_pow, s2]
  have hpos : 0 < (U / 2 - w) ^ 2 - 2 * w ^ 2 := by
    have := pow_lt_pow_left₀ hab hb.le two_ne_zero
    rw [e2] at this; linarith
  have d0 : 0 < Dl U w := sqrt_pos.2 hpos
  have d2 : Dl U w ^ 2 = (U / 2 - w) ^ 2 - 2 * w ^ 2 := sq_sqrt hpos.le
  set d := Dl U w with hd
  have d3 : d < U / 2 - w := by
    refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
    rw [d2]; have := pow_pos hw 2; linarith
  have d4 : U / 2 - w - √2 * w < d := by
    refine lt_of_pow_lt_pow_left₀ 2 d0.le ?_
    rw [d2, ← e2]
    nlinarith [mul_pos hb (sub_pos.2 hab)]
  have hr : rr U w * (√2 * w) = U / 2 - w - d := by rw [rr, ← hd]; field_simp
  have r0 : 0 < rr U w := by rw [rr, ← hd]; exact div_pos (by linarith) hb
  have r1 : rr U w < 1 := by rw [rr, ← hd, div_lt_one hb]; linarith
  refine ⟨d0, d2, r0, r1, by linarith, ?_, ?_⟩
  · have : (√2 * w) * (rr U w * (-(U / 2) + w - d) + √2 * w) = 0 := by
      calc _ = rr U w * (√2 * w) * (-(U / 2) + w - d) + √2 ^ 2 * w ^ 2 := by ring
        _ = 0 := by rw [hr, s2]; linarith [show (U / 2 - w - d) * (-(U / 2) + w - d) = d ^ 2 - (U / 2 - w) ^ 2 by ring]
    exact (mul_eq_zero.1 this).resolve_left hb.ne'
  · rw [Cw, ← hd, div_eq_div_iff (by linarith) d0.ne']
    have h1 : (√2 * w) * ((1 + rr U w) * d - (U / 2 + (√2 - 1) * w) * (1 - rr U w)) = 0 := by
      calc _ = (√2 * w + rr U w * (√2 * w)) * d - (U / 2 - w + √2 * w) * (√2 * w - rr U w * (√2 * w)) := by ring
        _ = 0 := by rw [hr]; linarith [show (√2 * w + (U / 2 - w - d)) * d - (U / 2 - w + √2 * w) * (√2 * w - (U / 2 - w - d))
              = (U / 2 - w) ^ 2 - √2 ^ 2 * w ^ 2 - d ^ 2 by ring, show √2 ^ 2 * w ^ 2 = 2 * w ^ 2 by rw [s2]]
    linarith [(mul_eq_zero.1 h1).resolve_left hb.ne']

/-- A function with negative derivative at `0` is smaller just after `0`. -/
theorem ev_lt {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d 0) (hd : d < 0) : ∀ᶠ x in 𝓝[>] (0 : ℝ), f x < f 0 := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 h).eventually (gt_mem_nhds hd)
  have h2 : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun x hx => ne_of_gt hx
  filter_upwards [h2 h1, self_mem_nhdsWithin] with x hx hx0
  rw [slope_def_field, sub_zero] at hx
  have hx0' : (0 : ℝ) < x := hx0
  have := (div_neg_iff.1 hx).resolve_left (fun h => absurd h.2 (not_lt.2 hx0'.le))
  linarith [this.1]

/-- **The two inequalities hold for short time steps** when the hopping `w₁` is smaller than the number `w₂` in `Δ` and `ρ`. -/
theorem ev_super {U w1 w2 : ℝ} (h1 : 0 < w1) (h12 : w1 < w2) (h2 : (1 + √2) * w2 < U / 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      exp (-(U / 4) * ε) ^ 2 * (1 + ε * w1) / exp (-(Dl U w2) * ε)
          + exp (-(U / 4) * ε) ^ 2 * √2 * (ε * w1) * rr U w2 * exp (-(Dl U w2) * ε) ≤ 1 ∧
      exp (-(U / 4) * ε) ^ 2 * (1 + ε * w1) * rr U w2 * exp (-(Dl U w2) * ε)
          + exp (-(U / 4) * ε) ^ 2 * √2 * (ε * w1) / exp (-(Dl U w2) * ε) ≤ rr U w2 ∧
      exp (-(U / 4) * ε) ^ 2 * rr U w2 * exp (-(Dl U w2) * ε) * (1 + ε * w1 + √2 * (ε * w1)) < 1 := by
  have s0 : 0 < √2 := by positivity
  obtain ⟨d0, _, r0, r1, q1, q2, _⟩ := Dl_facts (h1.trans h12) h2
  set d := Dl U w2
  set r := rr U w2
  have hE : ∀ c : ℝ, HasDerivAt (fun ε : ℝ => exp (c * ε)) c 0 := fun c => by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).exp
  have hL : ∀ c : ℝ, HasDerivAt (fun ε : ℝ => 1 + ε * c) c 0 := fun c => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add 1
  have hM : ∀ c : ℝ, HasDerivAt (fun ε : ℝ => ε * c) c 0 := fun c => by simpa using (hasDerivAt_id (0 : ℝ)).mul_const c
  have e1 : ∀ ε : ℝ, exp (-(U / 4) * ε) ^ 2 = exp (-(U / 2) * ε) := fun ε => by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have e2 : ∀ ε : ℝ, (exp (-d * ε))⁻¹ = exp (d * ε) := fun ε => by rw [← exp_neg]; congr 1; ring
  -- the three functions
  have f1 : HasDerivAt (fun ε : ℝ => exp (-(U / 2) * ε) * (1 + ε * w1) * exp (d * ε) + ε * (√2 * w1 * r) * (exp (-(U / 2) * ε) * exp (-d * ε)))
      (-(U / 2) + w1 + d + √2 * w1 * r) 0 := by
    have := (((hE (-(U / 2))).fun_mul (hL w1)).fun_mul (hE d)).fun_add ((hM (√2 * w1 * r)).fun_mul ((hE (-(U / 2))).fun_mul (hE (-d))))
    convert this using 1; simp
  have f2 : HasDerivAt (fun ε : ℝ => exp (-(U / 2) * ε) * (1 + ε * w1) * exp (-d * ε) * r + ε * (√2 * w1) * (exp (-(U / 2) * ε) * exp (d * ε)))
      (r * (-(U / 2) + w1 - d) + √2 * w1) 0 := by
    have := ((((hE (-(U / 2))).fun_mul (hL w1)).fun_mul (hE (-d))).mul_const r).fun_add
      ((hM (√2 * w1)).fun_mul ((hE (-(U / 2))).fun_mul (hE d)))
    convert this using 1; simp; ring
  have f3 : ContinuousAt (fun ε : ℝ => exp (-(U / 2) * ε) * r * exp (-d * ε) * (1 + ε * w1 + √2 * (ε * w1))) 0 := by fun_prop
  have n1 : -(U / 2) + w1 + d + √2 * w1 * r < 0 := by
    have : √2 * w1 * r < √2 * w2 * r := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h12 s0) r0
    linarith
  have n2 : r * (-(U / 2) + w1 - d) + √2 * w1 < 0 := by
    have a : √2 * w1 < √2 * w2 := mul_lt_mul_of_pos_left h12 s0
    have b : r * (-(U / 2) + w1 - d) < r * (-(U / 2) + w2 - d) := mul_lt_mul_of_pos_left (by linarith) r0
    linarith
  have g3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), exp (-(U / 2) * ε) * r * exp (-d * ε) * (1 + ε * w1 + √2 * (ε * w1)) < 1 := by
    refine (f3.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds ?_)
    simpa using r1
  filter_upwards [ev_lt f1 n1, ev_lt f2 n2, g3] with ε a b c
  simp only [mul_zero, exp_zero, zero_mul, add_zero, mul_one, one_mul] at a b
  have e3 : ∀ y ε : ℝ, y / exp (-d * ε) = y * exp (d * ε) := fun y ε => by rw [div_eq_mul_inv, e2]
  simp only [e1, e3]
  refine ⟨?_, ?_, c⟩
  · refine le_trans (le_of_eq ?_) a.le; ring
  · refine le_trans (le_of_eq ?_) b.le; ring

/-- `g(τ) = (e^{-Δτ} + e^{-Δ(β-τ)}) / (1 - e^{-Δβ})`. -/
noncomputable def gw (D β τ : ℝ) : ℝ := (exp (-D * τ) + exp (-D * (β - τ))) / (1 - exp (-D * β))

theorem Dl_tendsto {U w : ℝ} : Tendsto (fun x => Dl U x) (𝓝 w) (𝓝 (Dl U w)) := by
  have : Continuous fun x => Dl U x := by unfold Dl; fun_prop
  exact this.tendsto w

/-- The bound depends continuously on the hopping. -/
theorem Cg_tendsto {U w β τ : ℝ} (hw : 0 < w) (h : (1 + √2) * w < U / 2) (hβ : 0 < β) :
    Tendsto (fun x => Cw U x * gw (Dl U x) β τ) (𝓝 w) (𝓝 (Cw U w * gw (Dl U w) β τ)) := by
  obtain ⟨d0, _⟩ := Dl_facts hw h
  have hd := Dl_tendsto (U := U) (w := w)
  have he : ∀ s : ℝ, Tendsto (fun x => exp (-(Dl U x) * s)) (𝓝 w) (𝓝 (exp (-(Dl U w) * s))) := fun s =>
    (continuous_exp.tendsto _).comp ((hd.neg).mul_const s)
  refine Tendsto.mul ?_ ?_
  · exact Tendsto.div ((tendsto_const_nhds).add (tendsto_id.const_mul _)) hd d0.ne'
  · refine Tendsto.div ((he τ).add (he (β - τ))) (tendsto_const_nhds.sub (he β)) ?_
    have : exp (-(Dl U w) * β) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    linarith

end ZeroConductivity
