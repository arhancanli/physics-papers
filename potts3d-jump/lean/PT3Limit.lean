/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PTLimit
import PTGap
import PT3Cube

/-!
# The entropy bound in the limit

`limit_points`: arbitrarily large tori and arbitrarily small fields where the density is close to `θ` and its fluctuation is small (the argument of `gap_limit`).
`pressure_le`: a bound `p_k(ζ) ≤ M - a ⟨f⟩ + l ⟨M²⟩ + ζ + r_k` for all large tori gives `p(0) ≤ M - a θ + l θ²`.
-/

open Finset Filter Topology Function

namespace Potts

theorem limit_points {p m v : ℕ → ℝ → ℝ} {V : ℕ → ℝ} {P : ℝ → ℝ} {θ : ℝ}
    (hd : ∀ k ζ, HasDerivAt (p k) (m k ζ) ζ) (hm : ∀ k ζ, HasDerivAt (m k) (V k * v k ζ) ζ)
    (h0 : ∀ k ζ, 0 ≤ m k ζ) (h1 : ∀ k ζ, m k ζ ≤ 1) (hv : ∀ k ζ, 0 ≤ v k ζ) (hV0 : ∀ k, 0 < V k) (hV : Tendsto V atTop atTop)
    (hP : ∀ ζ, Tendsto (fun k => p k ζ) atTop (𝓝 (P ζ)))
    (hθ : Tendsto (fun ζ => (P ζ - P 0) / ζ) (𝓝[>] 0) (𝓝 θ)) {Good : ℕ → Prop} (hineq : ∀ᶠ k in atTop, Good k) {ε : ℝ} (hε : 0 < ε) :
    ∃ k ζ, Good k ∧ 0 < ζ ∧ ζ ≤ ε ∧ v k ζ ≤ ε ∧ θ - ε ≤ m k ζ ∧ m k ζ ≤ θ + 2 * ε ∧ p k 0 ≤ p k ζ ∧ 0 ≤ θ := by
  have mvt : ∀ k {x y : ℝ}, x < y → ∃ c ∈ Set.Ioo x y, m k c = (p k y - p k x) / (y - x) := fun k x y hxy =>
    exists_hasDerivAt_eq_slope (p k) (m k) hxy (fun z _ => (hd k z).continuousAt.continuousWithinAt) fun z _ => hd k z
  have mvt2 : ∀ k {x y : ℝ}, x < y → ∃ c ∈ Set.Ioo x y, V k * v k c = (m k y - m k x) / (y - x) := fun k x y hxy =>
    exists_hasDerivAt_eq_slope (m k) (fun z => V k * v k z) hxy (fun z _ => (hm k z).continuousAt.continuousWithinAt) fun z _ => hm k z
  have mono : ∀ k, Monotone (m k) := fun k =>
    monotone_of_hasDerivAt_nonneg (hm k) fun z => mul_nonneg (hV0 k).le (hv k z)
  have lip : ∀ {x y : ℝ}, x < y → 0 ≤ P y - P x ∧ P y - P x ≤ y - x := by
    intro x y hxy
    have hk : ∀ k, 0 ≤ p k y - p k x ∧ p k y - p k x ≤ y - x := fun k => by
      obtain ⟨c, _, hc⟩ := mvt k hxy
      have hyx : 0 < y - x := sub_pos.2 hxy
      have e : p k y - p k x = m k c * (y - x) := by rw [hc, div_mul_cancel₀ _ hyx.ne']
      rw [e]; exact ⟨mul_nonneg (h0 k c) hyx.le, by nlinarith [h1 k c]⟩
    have ht := (hP y).sub (hP x)
    exact ⟨ge_of_tendsto' ht fun k => (hk k).1, le_of_tendsto' ht fun k => (hk k).2⟩
  have hθ0 : 0 ≤ θ := ge_of_tendsto hθ (by
    filter_upwards [self_mem_nhdsWithin] with ζ hζ using div_nonneg (lip hζ).1 (le_of_lt hζ))
  have hθ1 : θ ≤ 1 := le_of_tendsto hθ (by
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    have hζ' : 0 < ζ := hζ
    rw [div_le_one hζ']; simpa using (lip hζ).2)
  -- all slopes on `(0, r]` are close to `θ`
  have hs : ∀ᶠ ζ in 𝓝[>] (0 : ℝ), θ - ε < (P ζ - P 0) / ζ ∧ (P ζ - P 0) / ζ < θ + ε :=
    (hθ.eventually (lt_mem_nhds (by linarith))).and (hθ.eventually (gt_mem_nhds (by linarith)))
  obtain ⟨r', hr', hball⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hs
  have hr0 : (0 : ℝ) < r' := hr'
  obtain ⟨δ, hδ0, hδ1, hδε, hδr⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ ε ∧ δ * r' ≤ ε :=
    ⟨min 1 (min ε (ε / r')), lt_min one_pos (lt_min hε (div_pos hε hr0)), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hr0.le).trans (div_mul_cancel₀ _ hr0.ne').le⟩
  set b := δ * r' with hb
  have hb0 : 0 < b := mul_pos hδ0 hr0
  have hbr : b ≤ r' := by nlinarith
  set a := b / 2 with ha
  have ha0 : 0 < a := by positivity
  have hab : a < b := by linarith
  have sa := (hball ⟨ha0, by linarith⟩ : θ - ε < (P a - P 0) / a ∧ _).1
  have sr := (hball ⟨hr0, le_refl _⟩ : _ ∧ (P r' - P 0) / r' < θ + ε).2
  have su : (P (b + r') - P b) / r' < θ + 2 * ε := by
    rw [div_lt_iff₀ hr0] at sr ⊢
    have l1 := (lip (show r' < b + r' by linarith)).2
    have l2 := (lip hb0).1
    have : b ≤ ε * r' := by rw [hb]; exact mul_le_mul_of_nonneg_right hδε hr0.le
    nlinarith
  have t1 : Tendsto (fun k => (p k a - p k 0) / a) atTop (𝓝 ((P a - P 0) / a)) := ((hP a).sub (hP 0)).div_const a
  have t2 : Tendsto (fun k => (p k (b + r') - p k b) / r') atTop (𝓝 ((P (b + r') - P b) / r')) := ((hP _).sub (hP _)).div_const _
  have t3 : ∀ᶠ k in atTop, 1 / (ε * (b - a)) ≤ V k := hV.eventually_ge_atTop _
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ :=
    ((t1.eventually (lt_mem_nhds sa)).and ((t2.eventually (gt_mem_nhds su)).and (t3.and hineq))).exists
  obtain ⟨ζ, hζ, hvζ⟩ := mvt2 k hab
  have hba : 0 < b - a := by linarith
  have v1 : v k ζ ≤ ε := by
    have e1 : V k * v k ζ * (b - a) ≤ 1 := by rw [hvζ, div_mul_cancel₀ _ hba.ne']; linarith [h0 k a, h1 k b]
    rw [div_le_iff₀ (by positivity)] at hk3
    by_contra hlt; push Not at hlt
    have : 1 < V k * v k ζ * (b - a) := by
      have := mul_lt_mul_of_pos_left hlt (mul_pos (hV0 k) hba)
      nlinarith
    linarith
  have m1 : θ - ε ≤ m k ζ := by
    obtain ⟨c, hc, hc'⟩ := mvt k ha0
    rw [sub_zero] at hc'
    have := mono k (hc.2.le.trans hζ.1.le)
    linarith
  have m2 : m k ζ ≤ θ + 2 * ε := by
    obtain ⟨c, hc, hc'⟩ := mvt k (show b < b + r' by linarith)
    rw [add_sub_cancel_left] at hc'
    have := mono k (hζ.2.le.trans hc.1.le)
    linarith
  refine ⟨k, ζ, hk4, ha0.trans hζ.1, hζ.2.le.trans hδr, v1, m1, m2, ?_, hθ0⟩
  obtain ⟨c, _, hc'⟩ := mvt k (ha0.trans hζ.1)
  have h3 := h0 k c
  rw [hc', sub_zero, le_div_iff₀ (ha0.trans hζ.1)] at h3
  linarith

theorem limit_le {p m v : ℕ → ℝ → ℝ} {V : ℕ → ℝ} {P : ℝ → ℝ} {θ : ℝ}
    (hd : ∀ k ζ, HasDerivAt (p k) (m k ζ) ζ) (hm : ∀ k ζ, HasDerivAt (m k) (V k * v k ζ) ζ)
    (h0 : ∀ k ζ, 0 ≤ m k ζ) (h1 : ∀ k ζ, m k ζ ≤ 1) (hv : ∀ k ζ, 0 ≤ v k ζ) (hV0 : ∀ k, 0 < V k) (hV : Tendsto V atTop atTop)
    (hP : ∀ ζ, Tendsto (fun k => p k ζ) atTop (𝓝 (P ζ)))
    (hθ : Tendsto (fun ζ => (P ζ - P 0) / ζ) (𝓝[>] 0) (𝓝 θ)) {M a l : ℝ} (hl : 0 ≤ l) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hineq : ∀ᶠ k in atTop, ∀ ζ, 0 < ζ → p k ζ ≤ M - a * m k ζ + l * (m k ζ ^ 2 + v k ζ) + ζ + r k) : P 0 ≤ M - a * θ + l * θ ^ 2 := by
  refine le_of_forall_pos_le_add fun ε' hε' => ?_
  have hD : 0 < 3 + 2 * |a| + 7 * l := by positivity
  obtain ⟨ε, hε, hε1, hεε⟩ : ∃ ε > 0, ε ≤ 1 ∧ (3 + 2 * |a| + 7 * l) * ε ≤ ε' :=
    ⟨min 1 (ε' / (3 + 2 * |a| + 7 * l)), lt_min one_pos (div_pos hε' hD), min_le_left _ _,
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hD.le).trans (mul_div_cancel₀ _ hD.ne').le⟩
  obtain ⟨k, ζ, ⟨g1, g2, g3⟩, hζ, hζε, v1, m1, m2, hmon, hθ0⟩ := limit_points hd hm h0 h1 hv hV0 hV hP hθ
    (hineq.and ((hr.eventually (gt_mem_nhds hε)).and ((hP 0).eventually (lt_mem_nhds (by linarith : P 0 - ε < P 0))))) hε
  have h2 := g1 ζ hζ
  have x0 := h0 k ζ
  have x1 := h1 k ζ
  set x := m k ζ
  have h3 : -(a * x) ≤ -(a * θ) + 2 * |a| * ε := by
    have h4 : |a * (θ - x)| ≤ |a| * (2 * ε) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg a)
    have := (le_abs_self _).trans h4
    nlinarith
  have h5 : x ^ 2 ≤ θ ^ 2 + 6 * ε := by nlinarith
  have h6 : l * (x ^ 2 + v k ζ) ≤ l * (θ ^ 2 + 7 * ε) := mul_le_mul_of_nonneg_left (by linarith) hl
  nlinarith

variable {T : Type*} [Fintype T] [DecidableEq T] {n : ℕ} [NeZero n]

/-- The infrared bound at one point with the mean `C` of `Ψ` kept. -/
theorem fv_bound_C [Nonempty T] {w : ℝ} (hw : 0 < w) (ζ : ℝ) :
    av w ζ (fun s : Tor 3 n → Option T => fav (s 0)) - av w ζ (fun s : Tor 3 n → Option T => share s ^ 2)
      ≤ green n * av w ζ fun s : Tor 3 n → Option T => Psi w (s (bs ((0, 0) : Tor 3 n × Fin 3))) (s (bt ((0, 0) : Tor 3 n × Fin 3))) := by
  have hV := (Vo_pos (d := 3) (n := n)).ne'
  let e0 : Tor 3 n × Fin 3 := (0, 0)
  have h1 := infrared_av (T := T) hw ζ (Gr (d := 3) (n := n)) e0
  have h2 : ∀ g : Tor 3 n → ℝ, ∑ x, lap Gr x * g x = g 0 - (Vo 3 n)⁻¹ * ∑ x, g x := fun g => by
    simp only [lap_Gr, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, ← mul_sum]
  rw [h2, sum_Gr, mul_zero, sub_zero] at h1
  simp only [h2] at h1
  have h4 : av w ζ (fun s : Tor 3 n → Option T => fav (s 0) * share s) = av w ζ fun s : Tor 3 n → Option T => share s ^ 2 := by
    have e1 : ∀ x : Tor 3 n, av w ζ (fun s : Tor 3 n → Option T => fav (s x) * share s) = av w ζ fun s : Tor 3 n → Option T => fav (s 0) * share s := by
      intro x
      rw [← av_shift w ζ x fun s : Tor 3 n → Option T => fav (s 0) * share s]
      have : ∀ s : Tor 3 n → Option T, share (fun y => s (y + x)) = share s := fun s => by
        unfold share; congr 1; exact Equiv.sum_comp (Equiv.addRight x) fun y => fav (s y)
      simp only [this, zero_add]
    have e2 : ∀ s : Tor 3 n → Option T, share s ^ 2 = (Vo 3 n)⁻¹ * ∑ x, fav (s x) * share s := fun s => by
      rw [← sum_mul, ← mul_assoc, sq]; rfl
    simp only [e2]
    rw [av_const_mul, av_sum, sum_congr rfl fun x _ => e1 x, sum_const, card_univ, nsmul_eq_mul]
    exact (inv_mul_cancel_left₀ hV _).symm
  have h5 : av w ζ (fun s : Tor 3 n → Option T => (fav (s 0) - (Vo 3 n)⁻¹ * ∑ x, fav (s x)) ^ 2)
      = av w ζ (fun s : Tor 3 n → Option T => fav (s 0)) - av w ζ fun s : Tor 3 n → Option T => share s ^ 2 := by
    have e3 : ∀ s : Tor 3 n → Option T, (fav (s 0) - (Vo 3 n)⁻¹ * ∑ x, fav (s x)) ^ 2 = fav (s 0) + -2 * (fav (s 0) * share s) + share s ^ 2 := by
      intro s
      have : fav (s 0) ^ 2 = fav (s 0) := by rcases s 0 with _ | a <;> simp [fav]
      show (fav (s 0) - share s) ^ 2 = _
      linear_combination this
    simp only [e3]
    rw [av_add, av_add, av_const_mul, h4]; ring
  rw [h5] at h1
  rw [green, ← Gr_zero]
  exact h1

/-- The limit for the Potts model. -/
theorem pressure_le {m : ℕ} (hm : 1 ≤ m) {p : ℝ → ℝ → ℝ} {θ : ℝ → ℝ} (hp : IsPressure (m + 1) p) (hθ : IsDensity p θ) {β : ℝ} (hβ : 0 < β)
    {M a l : ℝ} (hl : 0 ≤ l) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ᶠ k : ℕ in atTop, ∀ ζ, 0 < ζ → (Vo 3 (2 ^ k))⁻¹ * Real.log (Zp (Fin m) 3 (2 ^ k) (Real.exp β - 1) ζ)
      ≤ M - a * av (Real.exp β - 1) ζ (fun s : Tor 3 (2 ^ k) → Option (Fin m) => fav (s 0))
        + l * av (Real.exp β - 1) ζ (fun s : Tor 3 (2 ^ k) → Option (Fin m) => share s ^ 2) + ζ + r k) : p β 0 ≤ M - a * θ β + l * θ β ^ 2 := by
  have hT : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set w := Real.exp β - 1 with hwdef
  have hw : 0 < w := by have := Real.add_one_lt_exp hβ.ne'; linarith
  refine limit_le (p := fun k ζ => (Vo 3 (2 ^ k))⁻¹ * Real.log (Zp (Fin m) 3 (2 ^ k) w ζ))
    (m := fun k ζ => av w ζ fun s : Tor 3 (2 ^ k) → Option (Fin m) => share s)
    (v := fun k ζ => av w ζ (fun s : Tor 3 (2 ^ k) → Option (Fin m) => share s ^ 2) - av w ζ (fun s : Tor 3 (2 ^ k) → Option (Fin m) => share s) ^ 2)
    (V := fun k => Vo 3 (2 ^ k)) (P := p β) (θ := θ β)
    (fun k ζ => deriv_one hw ζ) (fun k ζ => deriv_two hw ζ)
    (fun k ζ => by
      show 0 ≤ av w ζ _
      rw [av_share, ← av_const (T := Fin m) (d := 3) (n := 2 ^ k) hw ζ 0]
      exact av_mono hw ζ fun s => fav_nonneg _)
    (fun k ζ => by
      show av w ζ _ ≤ 1
      rw [av_share, ← av_const (T := Fin m) (d := 3) (n := 2 ^ k) hw ζ 1]
      exact av_mono hw ζ fun s => fav_le_one _)
    (fun k ζ => var_nonneg hw ζ) (fun k => Vo_pos)
    (by
      have h1 : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      refine tendsto_atTop_mono (fun k => ?_) h1
      rw [Vo_three]; push_cast
      have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have h3 : (2 : ℝ) ^ k ≤ 2 * 2 ^ k := by linarith
      exact h3.trans (le_self_pow₀ (by linarith) (by norm_num)))
    (fun ζ => by
      refine ((tendsto_add_atTop_iff_nat 1).2 (hp β ζ)).congr fun k => ?_
      exact press_eq m (2 ^ (k + 1)) (2 ^ k) (pow_succ' 2 k) β ζ)
    (hθ β hβ) hl hr ?_
  filter_upwards [h] with k hk ζ hζ
  have h1 := hk ζ hζ
  rw [← av_share] at h1
  linarith

end Potts
