import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Lower bounds of `tanh s / s` by tangents in the variable `s tanh s`

`tanh_ge`: `tanh s ≥ s (105 + 10 s²) / (105 + 45 s² + s⁴)` for `s ≥ 0` (a convergent of the continued fraction).
`tangent_low`, `tangent_high`: `tanh s / s ≥ 0.945 - 0.254 s tanh s`, and `tanh s / s ≥ 0.7 (2 y - y² s tanh s)` for `0 ≤ y ≤ 2/3`. With them the local term of the
pair field is bounded for every temperature, with two pieces: `T ≥ 2 t` and `T ≤ 2 t`.
-/

open Real

namespace Heat

/-- A function with a nonnegative derivative that vanishes at `0` is nonnegative on `[0, ∞)`. -/
theorem nonneg_of_deriv {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0) (hp : ∀ x, 0 ≤ x → 0 ≤ f' x) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ f s := by
  have hm : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (h x).continuousAt.continuousWithinAt) (fun x _ => (h x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(h x).deriv]; rw [interior_Ici] at hx; exact hp x (le_of_lt hx)
  have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hs) hs
  rwa [h0] at this

theorem step1 {s : ℝ} (hs : 0 ≤ s) : 0 ≤ s * cosh s - sinh s := by
  refine nonneg_of_deriv (f := fun s => s * cosh s - sinh s) (f' := fun s => s * sinh s) (fun x => ?_) (by simp) (fun x hx => mul_nonneg hx (sinh_nonneg_iff.2 hx)) hs
  have := ((hasDerivAt_id x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)
  refine this.congr_deriv ?_; simp
theorem step2 {s : ℝ} (hs : 0 ≤ s) : 0 ≤ sinh s * (3 + s ^ 2) - 3 * s * cosh s := by
  refine nonneg_of_deriv (f := fun s => sinh s * (3 + s ^ 2) - 3 * s * cosh s) (f' := fun s => s * (s * cosh s - sinh s)) (fun x => ?_) (by simp)
    (fun x hx => mul_nonneg hx (step1 hx)) hs
  have := ((hasDerivAt_sinh x).mul (((hasDerivAt_id x).pow 2).const_add 3)).sub (((hasDerivAt_id x).const_mul 3).mul (hasDerivAt_cosh x))
  refine this.congr_deriv ?_; simp; ring
theorem step3 {s : ℝ} (hs : 0 ≤ s) : 0 ≤ cosh s * (15 * s + s ^ 3) - sinh s * (15 + 6 * s ^ 2) := by
  refine nonneg_of_deriv (f := fun s => cosh s * (15 * s + s ^ 3) - sinh s * (15 + 6 * s ^ 2)) (f' := fun s => s * (sinh s * (3 + s ^ 2) - 3 * s * cosh s)) (fun x => ?_)
    (by simp) (fun x hx => mul_nonneg hx (step2 hx)) hs
  have := ((hasDerivAt_cosh x).mul (((hasDerivAt_id x).const_mul 15).add ((hasDerivAt_id x).pow 3))).sub
    ((hasDerivAt_sinh x).mul ((((hasDerivAt_id x).pow 2).const_mul 6).const_add 15))
  refine this.congr_deriv ?_; simp; ring
theorem step4 {s : ℝ} (hs : 0 ≤ s) : 0 ≤ sinh s * (105 + 45 * s ^ 2 + s ^ 4) - cosh s * (105 * s + 10 * s ^ 3) := by
  refine nonneg_of_deriv (f := fun s => sinh s * (105 + 45 * s ^ 2 + s ^ 4) - cosh s * (105 * s + 10 * s ^ 3))
    (f' := fun s => s * (cosh s * (15 * s + s ^ 3) - sinh s * (15 + 6 * s ^ 2))) (fun x => ?_) (by simp) (fun x hx => mul_nonneg hx (step3 hx)) hs
  have := ((hasDerivAt_sinh x).mul (((((hasDerivAt_id x).pow 2).const_mul 45).const_add 105).add ((hasDerivAt_id x).pow 4))).sub
    ((hasDerivAt_cosh x).mul (((hasDerivAt_id x).const_mul 105).add (((hasDerivAt_id x).pow 3).const_mul 10)))
  refine this.congr_deriv ?_; simp; ring

theorem tanh_ge {s : ℝ} (hs : 0 ≤ s) : s * (105 + 10 * s ^ 2) / (105 + 45 * s ^ 2 + s ^ 4) ≤ tanh s := by
  rw [tanh_eq_sinh_div_cosh, div_le_div_iff₀ (by positivity) (cosh_pos s)]
  have := step4 hs; nlinarith

/-- The tangent used for `T ≥ 2 t`. -/
theorem tangent_low {s : ℝ} (hs : 0 ≤ s) : 945 / 1000 * s - 254 / 1000 * (s ^ 2 * tanh s) ≤ tanh s := by
  have h := tanh_ge hs
  have hD : 0 < 105 + 45 * s ^ 2 + s ^ 4 := by positivity
  have h2 : 945 / 1000 * s ≤ (1 + 254 / 1000 * s ^ 2) * (s * (105 + 10 * s ^ 2) / (105 + 45 * s ^ 2 + s ^ 4)) := by
    rw [mul_div_assoc', le_div_iff₀ hD]
    have key : 0 ≤ s * ((105 + 10 * s ^ 2) * (1 + 254 / 1000 * s ^ 2) - 945 / 1000 * (105 + 45 * s ^ 2 + s ^ 4)) := by
      refine mul_nonneg hs ?_; nlinarith [sq_nonneg (s ^ 2 - 1835 / 1000)]
    linarith
  have h3 : (1 + 254 / 1000 * s ^ 2) * (s * (105 + 10 * s ^ 2) / (105 + 45 * s ^ 2 + s ^ 4)) ≤ (1 + 254 / 1000 * s ^ 2) * tanh s :=
    mul_le_mul_of_nonneg_left h (by positivity)
  linarith

theorem tanh_lt_one' (s : ℝ) : tanh s < 1 := by
  rw [tanh_eq_sinh_div_cosh, div_lt_one (cosh_pos s)]; exact sinh_lt_cosh s

theorem tanh_mono {s s' : ℝ} (h : s ≤ s') : tanh s ≤ tanh s' := by
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, div_le_div_iff₀ (cosh_pos _) (cosh_pos _)]
  have h1 : 0 ≤ sinh (s' - s) := sinh_nonneg_iff.2 (by linarith)
  rw [sinh_sub] at h1; linarith

/-- The family of tangents used for `T ≤ 2 t`, with `y = T / (3 t)`. -/
theorem tangent_high {s y : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ y) (hy2 : y ≤ 2 / 3) : 7 / 10 * (2 * y * s - y ^ 2 * (s ^ 2 * tanh s)) ≤ tanh s := by
  by_cases h1 : s ^ 2 ≤ 3 / 2
  · have h := tanh_ge hs
    have hD : 0 < 105 + 45 * s ^ 2 + s ^ 4 := by positivity
    have h2 : 7 / 10 * (2 * y * s) ≤ (1 + 7 / 10 * y ^ 2 * s ^ 2) * (s * (105 + 10 * s ^ 2) / (105 + 45 * s ^ 2 + s ^ 4)) := by
      rw [mul_div_assoc', le_div_iff₀ hD]
      have key : 0 ≤ s * ((105 + 10 * s ^ 2) * (1 + 7 / 10 * y ^ 2 * s ^ 2) - 14 / 10 * y * (105 + 45 * s ^ 2 + s ^ 4)) := by
        refine mul_nonneg hs ?_
        set x := s ^ 2 with hx
        have hx0 : 0 ≤ x := sq_nonneg s
        have e4 : s ^ 4 = x ^ 2 := by rw [hx]; ring
        rw [e4]
        have hz : 0 ≤ 2 / 3 - y := by linarith
        have a1 : 0 ≤ (105 + 42.6 * x + 3.1 * x ^ 2) - 14 / 15 * (105 + 45 * x + x ^ 2) := by nlinarith
        have a2 : 7 / 10 * x * (105 + 10 * x) * (4 / 3) ≤ 14 / 10 * (105 + 45 * x + x ^ 2) := by nlinarith
        have a3 : 0 ≤ (2 / 3 - y) * (14 / 10 * (105 + 45 * x + x ^ 2) - 7 / 10 * x * (105 + 10 * x) * (2 / 3 + y)) := by
          refine mul_nonneg hz ?_
          have : 7 / 10 * x * (105 + 10 * x) * (2 / 3 + y) ≤ 7 / 10 * x * (105 + 10 * x) * (4 / 3) := by
            refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
        nlinarith
      linarith
    have h3 : (1 + 7 / 10 * y ^ 2 * s ^ 2) * (s * (105 + 10 * s ^ 2) / (105 + 45 * s ^ 2 + s ^ 4)) ≤ (1 + 7 / 10 * y ^ 2 * s ^ 2) * tanh s :=
      mul_le_mul_of_nonneg_left h (by positivity)
    linarith
  · push Not at h1
    have hs0 : 0 < s := by rcases hs.lt_or_eq with h | h; exacts [h, by rw [← h] at h1; norm_num at h1]
    have hs1 : 1224 / 1000 ≤ s := by nlinarith
    have t1 : 839 / 1000 ≤ tanh s := by
      refine le_trans ?_ (tanh_mono hs1)
      refine le_trans ?_ (tanh_ge (by norm_num)); norm_num
    have t0 : 0 < tanh s := by linarith
    have : 0 ≤ (y * s * tanh s - 1) ^ 2 := sq_nonneg _
    have t2 : 7 / 10 ≤ tanh s ^ 2 := by nlinarith
    have h4 : 7 / 10 * (2 * y * s - y ^ 2 * (s ^ 2 * tanh s)) * tanh s ≤ 7 / 10 := by nlinarith
    have h5 : 7 / 10 * (2 * y * s - y ^ 2 * (s ^ 2 * tanh s)) * tanh s ≤ tanh s * tanh s := by nlinarith
    exact le_of_mul_le_mul_right h5 t0

end Heat
