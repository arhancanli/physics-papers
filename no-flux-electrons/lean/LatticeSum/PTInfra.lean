/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PTSpin

/-!
# The infrared bound for one colour, before the Fourier transform

`Exp2 f a b c`: `f ε = a + b ε + c ε² + o(ε²)` for `ε → 0`. Finite products and sums of such functions have the expected expansions. Gaussian domination
says that `Ztw (ε h) ≤ Ztw 0` for all `ε`, so the second coefficient is at most `0`. This is

  `⟨(∑_e (h_x - h_y)(f_x - f_y))²⟩ ≤ ∑_e (h_x - h_y)² ⟨Ψ(s_x, s_y)⟩`   (`infrared_form`),

the first half of the proof of Proposition 3.3 of the paper.
-/

open Finset Filter Topology Asymptotics

namespace Potts

/-- `f ε = a + b ε + c ε² + o(ε²)`. -/
def Exp2 (f : ℝ → ℝ) (a b c : ℝ) : Prop := (fun ε => f ε - (a + b * ε + c * ε ^ 2)) =o[𝓝 0] fun ε : ℝ => ε ^ 2

theorem Exp2.const (a : ℝ) : Exp2 (fun _ => a) a 0 0 := by simp [Exp2]

theorem Exp2.add {f g : ℝ → ℝ} {a b c a' b' c' : ℝ} (hf : Exp2 f a b c) (hg : Exp2 g a' b' c') :
    Exp2 (fun ε => f ε + g ε) (a + a') (b + b') (c + c') := by
  refine (IsLittleO.add hf hg).congr_left fun ε => ?_
  ring

theorem Exp2.const_mul {f : ℝ → ℝ} {a b c : ℝ} (k : ℝ) (hf : Exp2 f a b c) : Exp2 (fun ε => k * f ε) (k * a) (k * b) (k * c) := by
  refine (IsLittleO.const_mul_left hf k).congr_left fun ε => ?_
  ring

theorem Exp2.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b c : ι → ℝ} (h : ∀ i ∈ s, Exp2 (f i) (a i) (b i) (c i)) :
    Exp2 (fun ε => ∑ i ∈ s, f i ε) (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Exp2.const 0
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Exp2.mul {f g : ℝ → ℝ} {a b c a' b' c' : ℝ} (hf : Exp2 f a b c) (hg : Exp2 g a' b' c') :
    Exp2 (fun ε => f ε * g ε) (a * a') (a * b' + b * a') (a * c' + b * b' + c * a') := by
  have hP : ∀ a b c : ℝ, (fun ε : ℝ => a + b * ε + c * ε ^ 2) =O[𝓝 0] fun _ => (1 : ℝ) := fun a b c => by
    have : ContinuousAt (fun ε : ℝ => a + b * ε + c * ε ^ 2) 0 := by fun_prop
    exact this.tendsto.isBigO_one ℝ
  have h2 : (fun ε : ℝ => ε ^ 2) =O[𝓝 0] fun _ => (1 : ℝ) := by
    have : ContinuousAt (fun ε : ℝ => ε ^ 2) 0 := by fun_prop
    exact this.tendsto.isBigO_one ℝ
  have hgO : g =O[𝓝 0] fun _ => (1 : ℝ) := by
    have := (hg.isBigO.trans h2).add (hP a' b' c')
    exact this.congr_left fun ε => by ring
  have h1 : (fun ε => (f ε - (a + b * ε + c * ε ^ 2)) * g ε) =o[𝓝 0] fun ε : ℝ => ε ^ 2 := by
    simpa using IsLittleO.mul_isBigO hf hgO
  have h3 : (fun ε => (a + b * ε + c * ε ^ 2) * (g ε - (a' + b' * ε + c' * ε ^ 2))) =o[𝓝 0] fun ε : ℝ => ε ^ 2 := by
    simpa using IsBigO.mul_isLittleO (hP a b c) hg
  have h4 : (fun ε : ℝ => ε ^ 3) =o[𝓝 0] fun ε : ℝ => ε ^ 2 := isLittleO_pow_pow (by norm_num)
  have h5 : (fun ε : ℝ => ((b * c' + c * b') + (c * c') * ε + 0 * ε ^ 2) * ε ^ 3) =o[𝓝 0] fun ε : ℝ => ε ^ 2 := by
    simpa using IsBigO.mul_isLittleO (hP (b * c' + c * b') (c * c') 0) h4
  refine ((h1.add h3).add h5).congr_left fun ε => ?_
  ring

/-- The expansion of a finite product. -/
theorem Exp2.prod {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {g k : ι → ℝ} (h : ∀ i ∈ s, Exp2 (f i) 1 (g i) (k i)) :
    Exp2 (fun ε => ∏ i ∈ s, f i ε) 1 (∑ i ∈ s, g i) (∑ i ∈ s, k i + ((∑ i ∈ s, g i) ^ 2 - ∑ i ∈ s, g i ^ 2) / 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Exp2.const 1
  | insert i s hi ih =>
    simp only [prod_insert hi, sum_insert hi]
    have := (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))
    convert this using 1 <;> ring

/-- If `f ε ≤ f 0` for all `ε`, then the second coefficient is not positive. -/
theorem Exp2.nonpos {f : ℝ → ℝ} {a b c : ℝ} (hf : Exp2 f a b c) (hmax : ∀ ε, f ε ≤ a) : c ≤ 0 := by
  by_contra hc
  push Not at hc
  have h1 := hf.def (c := c / 2) (by linarith)
  have h2 : ∀ᶠ ε : ℝ in 𝓝 0, ‖f (-ε) - (a + b * (-ε) + c * (-ε) ^ 2)‖ ≤ c / 2 * ‖(-ε) ^ 2‖ :=
    (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually h1
  have h3 := h1.and h2
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h3
  obtain ⟨e1, e2⟩ := hball (show dist (δ / 2) 0 < δ by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (δ / 2))] at e1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (-(δ / 2)))] at e2
  have a1 := (abs_le.1 e1).1
  have a2 := (abs_le.1 e2).1
  have m1 := hmax (δ / 2)
  have m2 := hmax (-(δ / 2))
  have hp : 0 < c * (δ / 2) ^ 2 := by positivity
  nlinarith

theorem exp2_cos (t : ℝ) : Exp2 (fun ε => Real.cos (t * ε)) 1 0 (-t ^ 2 / 2) := by
  have h : (fun ε : ℝ => Real.cos (t * ε) - (1 + 0 * ε + -t ^ 2 / 2 * ε ^ 2)) =O[𝓝 0] fun ε : ℝ => ε ^ 4 := by
    refine IsBigO.of_bound (|t| ^ 4) ?_
    have hc : ContinuousAt (fun ε : ℝ => |t * ε|) 0 := by fun_prop
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), |t * ε| < 1 := hc.eventually_lt continuousAt_const (by simp)
    filter_upwards [h1] with ε hε
    have h2 := Real.cos_bound hε.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    have h3 : Real.cos (t * ε) - (1 + 0 * ε + -t ^ 2 / 2 * ε ^ 2) = Real.cos (t * ε) - (1 - (t * ε) ^ 2 / 2) := by ring
    rw [h3]
    refine h2.trans ?_
    rw [abs_mul, mul_pow]
    have : 0 ≤ |t| ^ 4 * |ε| ^ 4 := by positivity
    nlinarith
  exact h.trans_isLittleO (isLittleO_pow_pow (by norm_num))

theorem exp2_sin (t : ℝ) : Exp2 (fun ε => Real.sin (t * ε)) 0 t 0 := by
  have h : (fun ε : ℝ => Real.sin (t * ε) - (0 + t * ε + 0 * ε ^ 2)) =O[𝓝 0] fun ε : ℝ => ε ^ 3 := by
    refine IsBigO.of_bound (|t| ^ 3) ?_
    have hc : ContinuousAt (fun ε : ℝ => |t * ε|) 0 := by fun_prop
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), |t * ε| < 1 := hc.eventually_lt continuousAt_const (by simp)
    filter_upwards [h1] with ε hε
    have h2 := Real.sin_bound hε.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    have h3 : Real.sin (t * ε) - (0 + t * ε + 0 * ε ^ 2) = (Real.sin (t * ε) - (t * ε - (t * ε) ^ 3 / 6)) + -((t * ε) ^ 3 / 6) := by ring
    have h4 : |-((t * ε) ^ 3 / 6)| = |t * ε| ^ 3 / 6 := by rw [abs_neg, abs_div, abs_pow]; norm_num
    rw [h3, ← mul_pow, ← abs_mul]
    refine (abs_add_le _ _).trans ?_
    rw [h4]
    have h5 : 0 ≤ |t * ε| ^ 3 := by positivity
    have h6 : |t * ε| ^ 5 ≤ |t * ε| ^ 3 := pow_le_pow_of_le_one (abs_nonneg _) hε.le (by norm_num)
    nlinarith
  exact h.trans_isLittleO (isLittleO_pow_pow (by norm_num))

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- `Ψ` of Lemma 3.2 of the paper: `W_u / Q = 1 + u g + u²/2 (g² - Ψ) + o(u²)`, `g = f a - f b`. -/
noncomputable def Psi (w : ℝ) (a b : Option T) : ℝ := (fav a - fav b) ^ 2 + cw T w * Pq w a b / Wq w a b

theorem Wq_pos {w : ℝ} (hw : 0 < w) (a b : Option T) : 0 < Wq w a b := by unfold Wq; split_ifs <;> linarith

/-- Lemma 3.2 of the paper, the expansion. -/
theorem exp2_W [Nonempty T] {w : ℝ} (hw : 0 < w) (u : ℝ) (a b : Option T) :
    Exp2 (fun ε => W w (ε * u) a b / Wq w a b) 1 (u * (fav a - fav b)) (u ^ 2 * ((fav a - fav b) ^ 2 - Psi w a b) / 2) := by
  have hQ := (Wq_pos hw a b).ne'
  have hc := cw_pos (T := T) hw
  have hs : √(cw T w) ≠ 0 := (Real.sqrt_pos.2 hc).ne'
  have hs2 : √(cw T w) ^ 2 = cw T w := Real.sq_sqrt hc.le
  have h1 := (((exp2_cos (√(cw T w) * u)).const_mul (Pq w a b / Wq w a b)).add (Exp2.const (1 - Pq w a b / Wq w a b))).add
    ((exp2_sin (√(cw T w) * u)).const_mul ((fav a - fav b) / (√(cw T w) * Wq w a b)))
  have hg : (fav a - fav b) / Wq w a b = fav a - fav b := by
    rcases a with _ | a <;> rcases b with _ | b <;> simp [fav, Wq]
  have e : (fun ε => W w (ε * u) a b / Wq w a b) = fun ε => Pq w a b / Wq w a b * Real.cos (√(cw T w) * u * ε) + (1 - Pq w a b / Wq w a b)
      + (fav a - fav b) / (√(cw T w) * Wq w a b) * Real.sin (√(cw T w) * u * ε) := by
    funext ε
    rw [W, show √(cw T w) * (ε * u) = √(cw T w) * u * ε by ring]
    field_simp; ring
  rw [e]
  convert h1 using 1
  · ring
  · nth_rewrite 1 [← hg]; field_simp; ring
  · rw [Psi, mul_pow, hs2]; ring

variable {d n : ℕ} [NeZero n]

/-- The Gibbs weight of a configuration. -/
noncomputable def gw (w ζ : ℝ) (s : Tor d n → Option T) : ℝ :=
  (∏ x, Real.exp (ζ * fav (s x))) * ∏ e : Tor d n × Fin d, Wq w (s (bs e)) (s (bt e))

theorem gw_pos {w : ℝ} (hw : 0 < w) (ζ : ℝ) (s : Tor d n → Option T) : 0 < gw w ζ s :=
  mul_pos (prod_pos fun _ _ => Real.exp_pos _) (prod_pos fun _ _ => Wq_pos hw _ _)

/-- **The infrared bound as a quadratic form.** Both sides are sums over configurations with the Gibbs weight; division by the partition function
gives the inequality for the expectations. -/
theorem infrared_form [Nonempty T] {w : ℝ} (hw : 0 < w) (ζ : ℝ) (h : Tor d n → ℝ) :
    ∑ s : Tor d n → Option T, gw w ζ s * (∑ e : Tor d n × Fin d, (h (bs e) - h (bt e)) * (fav (s (bs e)) - fav (s (bt e)))) ^ 2
      ≤ ∑ s : Tor d n → Option T, gw w ζ s * ∑ e : Tor d n × Fin d, (h (bs e) - h (bt e)) ^ 2 * Psi w (s (bs e)) (s (bt e)) := by
  have h1 : ∀ s : Tor d n → Option T, Exp2 (fun ε => gw w ζ s * ∏ e : Tor d n × Fin d,
      (W w (ε * (h (bs e) - h (bt e))) (s (bs e)) (s (bt e)) / Wq w (s (bs e)) (s (bt e)))) _ _ _ :=
    fun s => (Exp2.prod univ fun e _ => exp2_W hw (h (bs e) - h (bt e)) (s (bs e)) (s (bt e))).const_mul (gw w ζ s)
  have h2 := Exp2.sum univ fun s (_ : s ∈ (univ : Finset (Tor d n → Option T))) => h1 s
  have h3 : ∀ ε, ∑ s : Tor d n → Option T, gw w ζ s * ∏ e : Tor d n × Fin d,
      (W w (ε * (h (bs e) - h (bt e))) (s (bs e)) (s (bt e)) / Wq w (s (bs e)) (s (bt e))) = Ztw (T := T) w ζ (fun x => ε * h x) := by
    intro ε
    refine sum_congr rfl fun s _ => ?_
    have hP : ∏ e : Tor d n × Fin d, Wq w (s (bs e)) (s (bt e)) ≠ 0 := (prod_pos fun _ _ => Wq_pos hw _ _).ne'
    rw [prod_div_distrib, gw, mul_assoc, mul_div_cancel₀ _ hP]
    simp only [mul_sub]
  have h4 := h2.nonpos fun ε => by
    simp only [h3, mul_one]
    exact (le_abs_self _).trans (potts_gaussian_domination hw ζ _)
  rw [← sub_nonpos, ← sum_sub_distrib]
  have h5 : ∀ x y : ℝ, y = 1 / 2 * x → y ≤ 0 → x ≤ 0 := fun x y hxy hy => by linarith
  refine h5 _ _ ?_ h4
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have h6 : ∑ e : Tor d n × Fin d, (h (bs e) - h (bt e)) ^ 2 * ((fav (s (bs e)) - fav (s (bt e))) ^ 2 - Psi w (s (bs e)) (s (bt e))) / 2
      = 1 / 2 * (∑ e : Tor d n × Fin d, ((h (bs e) - h (bt e)) * (fav (s (bs e)) - fav (s (bt e)))) ^ 2
        - ∑ e : Tor d n × Fin d, (h (bs e) - h (bt e)) ^ 2 * Psi w (s (bs e)) (s (bt e))) := by
    rw [← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun e _ => by ring
  rw [h6]; ring

end Potts
