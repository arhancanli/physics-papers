/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PT4Tail
import PT2Mono

/-!
# The energy jumps where the density jumps

`energy_not_diff`: if `p` is the pressure, `θ` the density, `q ≥ 3`, and `θ` jumps at `β'` from at most `1/2 - Δ` to at least `1/2 + Δ`, then `β ↦ p β 0` is not
differentiable at `β'`. `JumpStatement.full`: then the left derivative is smaller than the right derivative (part (2) of Theorem 1.1 of the paper).
Limits in this order: the torus, the field, the distance `δ` from `β'`, the length `2M` of the walks. No measure of the infinite system occurs.
-/

open Finset Filter Topology Function

namespace Potts

section finite
variable {T : Type*} [Fintype T] [DecidableEq T] {n : ℕ} [NeZero n]

theorem dens_ge {w ζ : ℝ} (hw : 0 < w) (hζ : 0 ≤ ζ) : 1 / ((Fintype.card T : ℝ) + 1) ≤ av w ζ fun s : Tor 3 n → Option T => fav (s 0) := by
  have hZ := Zp_pos (T := T) (d := 3) (n := n) hw ζ
  have h1 := av_S (T := T) (n := n) hw ζ fun s => fav (s 0)
  rw [fav_I (T := T) (0 : Tor 3 n), FK.S_I] at h1
  have hq : (0 : ℝ) < (Fintype.card T : ℝ) + 1 := by positivity
  have h2 : 1 / ((Fintype.card T : ℝ) + 1) * Zp T 3 n w ζ ≤ av w ζ (fun s : Tor 3 n → Option T => fav (s 0)) * Zp T 3 n w ζ := by
    rw [fav_I (T := T) (0 : Tor 3 n), ← h1, Zp_S, FK.S_one, mul_sum]
    refine sum_le_sum fun A _ => ?_
    refine (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left ?_ (FK.mu_nonneg _ _ _ (jj_nonneg hw hζ) A))
    have hc := FK.Hc_cl (V := Tor 3 n) (none : Option T) (es (n := n)) et A
    by_cases h : FK.Aw none (FK.Hc (V := Tor 3 n) (none : Option T) es et A) (some 0) none
    · rw [FK.ra_one hc h, div_le_one hq]; linarith [(Nat.cast_nonneg (Fintype.card T) : (0 : ℝ) ≤ _)]
    · rw [FK.ra_q hc h, Fintype.card_option]; push_cast; exact le_rfl
  exact le_of_mul_le_mul_right h2 hZ

theorem Nb_av (w ζ : ℝ) : av w ζ (Nb (T := T) (n := n)) = 3 * Vo 3 n * av w ζ (eqc (T := T) (bs ((0, 0) : Tor 3 n × Fin 3)) (bt ((0, 0) : Tor 3 n × Fin 3))) := by
  have e2 : av w ζ (Nb (T := T) (n := n)) = ∑ e : Tor 3 n × Fin 3, av w ζ (eqc (T := T) (bs e) (bt e)) := by rw [← av_sum]; rfl
  rw [e2]
  refine (sum_congr rfl fun e _ => av_bond w ζ (fun a b : Option T => if a = b then (1 : ℝ) else 0) e (0, 0)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin]
  push_cast
  rw [Vo, mul_comm (Fintype.card (Tor 3 n) : ℝ) 3]; rfl

theorem eM_var {A : Type*} [Fintype A] [Nonempty A] {a F : A → ℝ} (ha : ∀ s, 0 < a s) (ζ : ℝ) :
    0 ≤ eM a F (fun s => F s * F s) ζ - eM a F F ζ * eM a F F ζ := by
  have hZ := eZ_pos a F ha ζ
  set c := eM a F F ζ with hc
  have h1 : 0 ≤ ∑ s, a s * Real.exp (ζ * F s) * (F s - c) ^ 2 := sum_nonneg fun s _ => mul_nonneg (mul_pos (ha s) (Real.exp_pos _)).le (sq_nonneg _)
  have h2 : ∑ s, a s * Real.exp (ζ * F s) * (F s - c) ^ 2
      = ∑ s, a s * Real.exp (ζ * F s) * (F s * F s) - 2 * c * ∑ s, a s * Real.exp (ζ * F s) * F s + c * c * eZ a F ζ := by
    rw [eZ, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun s _ => by ring
  have h3 : ∑ s, a s * Real.exp (ζ * F s) * F s = c * eZ a F ζ := by rw [hc, eM, div_mul_cancel₀ _ hZ.ne']
  rw [h2, h3] at h1
  rw [eM, sub_nonneg, le_div_iff₀ hZ]; linarith

theorem Eb_mono (ζ : ℝ) : Monotone fun β => Eb T n β ζ := by
  have h : Monotone fun β => av (Real.exp β - 1) ζ (Nb (T := T) (n := n)) :=
    monotone_of_hasDerivAt_nonneg (fun β => av_deriv β ζ Nb) fun β => by simp only [av_beta]; exact eM_var (fw_pos ζ) β
  intro b b' hb
  have h1 := h hb
  simp only [Nb_av] at h1
  exact le_of_mul_le_mul_left h1 (mul_pos three_pos Vo_pos)
end finite

section limit
variable {m : ℕ}

/-- The pressure of the torus of side `2^(k+1)`. -/
noncomputable def pk (m k : ℕ) (β ζ : ℝ) : ℝ := (Vo 3 (2 ^ k))⁻¹ * Real.log (Zp (Fin m) 3 (2 ^ k) (Real.exp β - 1) ζ)
/-- Its density. -/
noncomputable def dk (m k : ℕ) (β ζ : ℝ) : ℝ := av (Real.exp β - 1) ζ fun s : Tor 3 (2 ^ k) → Option (Fin m) => fav (s 0)

theorem pk_lim {p : ℝ → ℝ → ℝ} (hp : IsPressure (m + 1) p) (β ζ : ℝ) : Tendsto (fun k => pk m k β ζ) atTop (𝓝 (p β ζ)) :=
  ((tendsto_add_atTop_iff_nat 1).2 (hp β ζ)).congr fun k => press_eq m (2 ^ (k + 1)) (2 ^ k) (pow_succ' 2 k) β ζ

theorem pk_deriv (k : ℕ) (β ζ : ℝ) : HasDerivAt (fun β => pk m k β ζ) (3 * Eb (Fin m) (2 ^ k) β ζ) β := by
  have h := (expfam_deriv (fw (T := Fin m) (n := 2 ^ k) ζ) Nb (fw_pos ζ) β).const_mul (Vo 3 (2 ^ k))⁻¹
  simp only [← Zp_beta, ← av_beta] at h
  refine h.congr_deriv ?_
  rw [Nb_av, Eb, mul_comm (3 : ℝ) (Vo 3 (2 ^ k)), mul_assoc, inv_mul_cancel_left₀ Vo_pos.ne']

theorem slope_up (k : ℕ) (β ζ : ℝ) {δ : ℝ} (hδ : 0 < δ) : 3 * Eb (Fin m) (2 ^ k) β ζ * δ ≤ pk m k (β + δ) ζ - pk m k β ζ := by
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope (fun β => pk m k β ζ) (fun β => 3 * Eb (Fin m) (2 ^ k) β ζ) (show β < β + δ by linarith)
    (fun z _ => (pk_deriv k z ζ).continuousAt.continuousWithinAt) fun z _ => pk_deriv k z ζ
  rw [add_sub_cancel_left, eq_div_iff hδ.ne'] at h
  have := Eb_mono (T := Fin m) (n := 2 ^ k) ζ hc.1.le
  simp only at this
  rw [← h]; nlinarith

theorem slope_lo (k : ℕ) (β ζ : ℝ) {δ : ℝ} (hδ : 0 < δ) : pk m k β ζ - pk m k (β - δ) ζ ≤ 3 * Eb (Fin m) (2 ^ k) β ζ * δ := by
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope (fun β => pk m k β ζ) (fun β => 3 * Eb (Fin m) (2 ^ k) β ζ) (show β - δ < β by linarith)
    (fun z _ => (pk_deriv k z ζ).continuousAt.continuousWithinAt) fun z _ => pk_deriv k z ζ
  rw [sub_sub_cancel, eq_div_iff hδ.ne'] at h
  have := Eb_mono (T := Fin m) (n := 2 ^ k) ζ hc.2.le
  simp only at this
  rw [← h]; nlinarith

variable {β : ℝ} (hβ : 0 < β)
include hβ

theorem dk_nonneg (k : ℕ) (ζ : ℝ) : 0 ≤ dk m k β ζ :=
  (av_const (T := Fin m) (d := 3) (n := 2 ^ k) (exp_sub_pos hβ) ζ 0).ge.trans (av_mono (exp_sub_pos hβ) ζ fun _ => fav_nonneg _)
theorem dk_le_one (k : ℕ) (ζ : ℝ) : dk m k β ζ ≤ 1 :=
  (av_mono (exp_sub_pos hβ) ζ fun _ => fav_le_one _).trans (av_const (T := Fin m) (d := 3) (n := 2 ^ k) (exp_sub_pos hβ) ζ 1).le

theorem pk_field (k : ℕ) (ζ : ℝ) : HasDerivAt (pk m k β) (dk m k β ζ) ζ := by
  have h := deriv_one (T := Fin m) (n := 2 ^ k) (exp_sub_pos hβ) ζ
  rw [av_share] at h; exact h

theorem dk_deriv (k : ℕ) (ζ : ℝ) : HasDerivAt (dk m k β)
    (Vo 3 (2 ^ k) * (av (Real.exp β - 1) ζ (fun s : Tor 3 (2 ^ k) → Option (Fin m) => share s ^ 2) - dk m k β ζ ^ 2)) ζ := by
  have h := deriv_two (T := Fin m) (n := 2 ^ k) (exp_sub_pos hβ) ζ
  simp only [av_share] at h; exact h

theorem dk_mono (k : ℕ) : Monotone (dk m k β) := monotone_of_hasDerivAt_nonneg (dk_deriv hβ k) fun ζ => by
  have h := var_nonneg (T := Fin m) (n := 2 ^ k) (exp_sub_pos hβ) ζ
  rw [av_share] at h; exact mul_nonneg Vo_pos.le h

theorem dk_slope (k : ℕ) {x y : ℝ} (hxy : x < y) : dk m k β x * (y - x) ≤ pk m k β y - pk m k β x ∧ pk m k β y - pk m k β x ≤ dk m k β y * (y - x) := by
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope (pk m k β) (dk m k β) hxy
    (fun z _ => (pk_field hβ k z).continuousAt.continuousWithinAt) fun z _ => pk_field hβ k z
  have hd : 0 < y - x := sub_pos.2 hxy
  rw [eq_div_iff hd.ne'] at h
  rw [← h]
  exact ⟨mul_le_mul_of_nonneg_right (dk_mono hβ k hc.1.le) hd.le, mul_le_mul_of_nonneg_right (dk_mono hβ k hc.2.le) hd.le⟩

theorem pk_lip (k : ℕ) {ζ : ℝ} (hζ : 0 < ζ) : pk m k β 0 ≤ pk m k β ζ ∧ pk m k β ζ ≤ pk m k β 0 + ζ := by
  obtain ⟨h1, h2⟩ := dk_slope (m := m) hβ k hζ
  rw [sub_zero] at h1 h2
  have h3 := mul_nonneg (dk_nonneg (m := m) hβ k 0) hζ.le
  have h4 := mul_le_mul_of_nonneg_right (dk_le_one (m := m) hβ k ζ) hζ.le
  exact ⟨by linarith, by linarith⟩

theorem quiet (k : ℕ) {z : ℝ} (hz : 0 < z) : ∃ ξ, z < ξ ∧ ξ < 2 * z ∧
    av (Real.exp β - 1) ξ (fun s : Tor 3 (2 ^ k) → Option (Fin m) => share s ^ 2) - dk m k β ξ ^ 2 ≤ (Vo 3 (2 ^ k))⁻¹ * (1 / z) := by
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope (dk m k β) _ (show z < 2 * z by linarith)
    (fun x _ => (dk_deriv hβ k x).continuousAt.continuousWithinAt) fun x _ => dk_deriv hβ k x
  refine ⟨c, hc.1, hc.2, ?_⟩
  have hV := Vo_pos (d := 3) (n := 2 ^ k)
  rw [show 2 * z - z = z by ring] at h
  rw [← mul_le_mul_iff_right₀ hV, mul_inv_cancel_left₀ hV.ne', h]
  exact div_le_div_of_nonneg_right (by linarith [dk_le_one (m := m) hβ k (2 * z), dk_nonneg (m := m) hβ k z]) hz.le
omit hβ

theorem cw_le {w w₁ : ℝ} (h1 : 0 < w₁) (hw : w₁ ≤ w) : cw (Fin m) w ≤ 1 / w₁ := by
  have hw0 := h1.trans_le hw
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  rw [cw, Fintype.card_fin, div_le_div_iff₀ (by positivity) h1]
  nlinarith [mul_nonneg hm (sub_nonneg.2 hw), mul_pos hw0 hw0]

theorem tq_eq (p x : ℝ) : p * tq p x = p * p + p / (1 - p) * (x - p) ^ 2 := by rw [tq]; ring

/-- One torus, one field `z`. -/
theorem fin_two (hm : 1 ≤ m) {β₁ β β' δ z K p r : ℝ} (hp : p = 1 / ((m : ℝ) + 1)) (h1 : 0 < β₁) (hβ : β₁ ≤ β) (hβ' : β ≤ β') (hδ : 0 < δ) (hδβ : δ < β) (hz : 0 < z)
    (hK : Real.exp β₁ - 1 + (m + 1) ≤ K * (Real.exp β₁ - 1)) (hK0 : 0 ≤ K) (M k : ℕ) (hr : rg (2 ^ k) M ≤ r) (hA : p ≤ (pk m k β' z - pk m k β' 0) / z) :
    p / (1 - p) * ((pk m k β' z - pk m k β' 0) / z - p) ^ 2
      ≤ p / (1 - p) * ((pk m k β (3 * z) - pk m k β (2 * z)) / z - p) ^ 2 + (Vo 3 (2 ^ k))⁻¹ * (1 / z) + r * (3 / 2 * (1 / (Real.exp β₁ - 1)))
        + p * Dn K (2 * M) / 3 * ((pk m k (β' + δ) 0 - pk m k β' 0 - pk m k β 0 + pk m k (β - δ) 0 + 4 * z) / δ) := by
  have hT : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hb := h1.trans_le hβ
  have hb' := hb.trans_le hβ'
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp0 : 0 < p := by rw [hp]; positivity
  have hp1 : 0 < 1 - p := by
    have : p ≤ 1 / 2 := by rw [hp]; exact one_div_le_one_div_of_le two_pos (by linarith)
    linarith
  obtain ⟨ξ, x1, x2, hv⟩ := quiet (m := m) hb k hz
  have hξ : 0 < ξ := hz.trans x1
  have f := fin_ineq (T := Fin m) (n := 2 ^ k) (p := p) (by rw [Fintype.card_fin]; exact hp) h1 hβ hβ' hξ.le (by rw [Fintype.card_fin]; exact hK) hK0 M
  change p * tq p (dk m k β' ξ) ≤ p * tq p (dk m k β ξ) + (_ - dk m k β ξ ^ 2) + _ + _ at f
  rw [tq_eq, tq_eq] at f
  -- the densities
  have d1 : (pk m k β' z - pk m k β' 0) / z ≤ dk m k β' ξ := by
    have h := (dk_slope (m := m) hb' k hz).2
    rw [sub_zero] at h
    rw [div_le_iff₀ hz]
    exact h.trans (mul_le_mul_of_nonneg_right (dk_mono hb' k x1.le) hz.le)
  have d2 : dk m k β ξ ≤ (pk m k β (3 * z) - pk m k β (2 * z)) / z := by
    have h := (dk_slope (m := m) hb k (show 2 * z < 3 * z by linarith)).1
    rw [show 3 * z - 2 * z = z by ring] at h
    rw [le_div_iff₀ hz]
    exact (mul_le_mul_of_nonneg_right (dk_mono hb k x2.le) hz.le).trans h
  have d3 : p ≤ dk m k β ξ := by
    have h := dens_ge (T := Fin m) (n := 2 ^ k) (exp_sub_pos hb) hξ.le
    rw [Fintype.card_fin, ← hp] at h; exact h
  have hκ : 0 ≤ p / (1 - p) := div_nonneg hp0.le hp1.le
  have g1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.2 hA) (sub_le_sub_right d1 p) 2) hκ
  have g2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.2 d3) (sub_le_sub_right d2 p) 2) hκ
  -- the infrared term
  have hw1 := exp_sub_pos h1
  have c1 : cw (Fin m) (Real.exp β - 1) ≤ 1 / (Real.exp β₁ - 1) := cw_le hw1 (by linarith [Real.exp_le_exp.2 hβ])
  have c0 : 0 ≤ cw (Fin m) (Real.exp β - 1) := (cw_pos (exp_sub_pos hb)).le
  have g3 : rg (2 ^ k) M * (3 / 2 * cw (Fin m) (Real.exp β - 1)) ≤ r * (3 / 2 * (1 / (Real.exp β₁ - 1))) :=
    mul_le_mul hr (by linarith) (by linarith) ((rg_nonneg M).trans hr)
  -- the energy
  have e1 := slope_up (m := m) k β' ξ hδ
  have e2 := slope_lo (m := m) k β ξ hδ
  have l1 := pk_lip (m := m) (show 0 < β' + δ by linarith) k hξ
  have l2 := pk_lip (m := m) hb' k hξ
  have l3 := pk_lip (m := m) hb k hξ
  have l4 := pk_lip (m := m) (show 0 < β - δ by linarith) k hξ
  have e3 : Eb (Fin m) (2 ^ k) β' ξ - Eb (Fin m) (2 ^ k) β ξ
      ≤ 1 / 3 * ((pk m k (β' + δ) 0 - pk m k β' 0 - pk m k β 0 + pk m k (β - δ) 0 + 4 * z) / δ) := by
    rw [mul_div_assoc', le_div_iff₀ hδ]; linarith
  have g4 := mul_le_mul_of_nonneg_left e3 (mul_nonneg hp0.le (Dn_nonneg hK0 (2 * M)))
  linarith

variable {p : ℝ → ℝ → ℝ} {θ : ℝ → ℝ}

/-- The limit of large tori, then of small fields. -/
theorem lim_two (hm : 1 ≤ m) (hp : IsPressure (m + 1) p) (hθ : IsDensity p θ) {β₁ β β' δ K a r t : ℝ} (ha : a = 1 / ((m : ℝ) + 1)) (h1 : 0 < β₁) (hβ : β₁ ≤ β)
    (hβ' : β ≤ β') (hδ : 0 < δ) (hδβ : δ < β) (hK : Real.exp β₁ - 1 + (m + 1) ≤ K * (Real.exp β₁ - 1)) (hK0 : 0 ≤ K) (M : ℕ)
    (hr : ∀ᶠ k : ℕ in atTop, rg (2 ^ k) M ≤ r) (ht : a < t) (htθ : t ≤ θ β') :
    a / (1 - a) * (t - a) ^ 2 ≤ a / (1 - a) * (θ β - a) ^ 2 + r * (3 / 2 * (1 / (Real.exp β₁ - 1)))
        + a * Dn K (2 * M) / 3 * ((p (β' + δ) 0 - p β' 0 - p β 0 + p (β - δ) 0) / δ) := by
  have hb := h1.trans_le hβ
  have hb' := hb.trans_le hβ'
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hκ : 0 ≤ a / (1 - a) := by
    have : a ≤ 1 / 2 := by rw [ha]; exact one_div_le_one_div_of_le two_pos (by linarith)
    exact div_nonneg (by rw [ha]; positivity) (by linarith)
  have step : ∀ z : ℝ, 0 < z → a / (1 - a) * (t - a) ^ 2 ≤ a / (1 - a) * ((p β (3 * z) - p β (2 * z)) / z - a) ^ 2 + 0 * (1 / z)
      + r * (3 / 2 * (1 / (Real.exp β₁ - 1))) + a * Dn K (2 * M) / 3 * ((p (β' + δ) 0 - p β' 0 - p β 0 + p (β - δ) 0 + 4 * z) / δ) := by
    intro z hz
    have hA := htθ.trans (theta_le_slope hp hθ hb' hz)
    have tA : Tendsto (fun k => (pk m k β' z - pk m k β' 0) / z) atTop (𝓝 ((p β' z - p β' 0) / z)) := ((pk_lim hp _ _).sub (pk_lim hp _ _)).div_const z
    have tB : Tendsto (fun k => (pk m k β (3 * z) - pk m k β (2 * z)) / z) atTop (𝓝 ((p β (3 * z) - p β (2 * z)) / z)) :=
      ((pk_lim hp _ _).sub (pk_lim hp _ _)).div_const z
    have tE : Tendsto (fun k => (pk m k (β' + δ) 0 - pk m k β' 0 - pk m k β 0 + pk m k (β - δ) 0 + 4 * z) / δ) atTop
        (𝓝 ((p (β' + δ) 0 - p β' 0 - p β 0 + p (β - δ) 0 + 4 * z) / δ)) :=
      (((((pk_lim hp _ _).sub (pk_lim hp _ _)).sub (pk_lim hp _ _)).add (pk_lim hp _ _)).add_const _).div_const δ
    have tV : Tendsto (fun k : ℕ => (Vo 3 (2 ^ k))⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun k => ?_) h1)
      rw [Vo_three]; push_cast
      have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have h3 : (2 : ℝ) ^ k ≤ 2 * 2 ^ k := by linarith
      exact h3.trans (le_self_pow₀ (by linarith) (by norm_num))
    have low : a / (1 - a) * (t - a) ^ 2 ≤ a / (1 - a) * ((p β' z - p β' 0) / z - a) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) hκ
    refine low.trans (le_of_tendsto_of_tendsto (((tA.sub_const a).pow 2).const_mul _)
      (((((tB.sub_const a).pow 2).const_mul _).add (tV.mul_const _)).add_const _ |>.add (tE.const_mul _)) ?_)
    filter_upwards [hr, tA.eventually (lt_mem_nhds (ht.trans_le hA))] with k k1 k2
    exact fin_two hm ha h1 hβ hβ' hδ hδβ hz hK hK0 M k k1 k2.le
  -- small fields
  have sc : ∀ c : ℝ, 0 < c → Tendsto (fun z : ℝ => c * z) (𝓝[>] 0) (𝓝[>] 0) := fun c hc =>
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with z hz using mul_pos hc hz⟩
  have tB : Tendsto (fun z => (p β (3 * z) - p β (2 * z)) / z) (𝓝[>] 0) (𝓝 (θ β)) := by
    have h2 := (((hθ β hb).comp (sc 3 (by norm_num))).const_mul 3).sub (((hθ β hb).comp (sc 2 (by norm_num))).const_mul 2)
    rw [show 3 * θ β - 2 * θ β = θ β by ring] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z ≠ 0 := (show (0 : ℝ) < z from hz).ne'
    simp only [Function.comp]
    field_simp; ring
  have tz : Tendsto (fun z : ℝ => (p (β' + δ) 0 - p β' 0 - p β 0 + p (β - δ) 0 + 4 * z) / δ) (𝓝[>] 0)
      (𝓝 ((p (β' + δ) 0 - p β' 0 - p β 0 + p (β - δ) 0) / δ)) := by
    have h2 : Tendsto (fun z : ℝ => (p (β' + δ) 0 - p β' 0 - p β 0 + p (β - δ) 0 + 4 * z) / δ) (𝓝 0) (𝓝 ((p (β' + δ) 0 - p β' 0 - p β 0 + p (β - δ) 0 + 4 * 0) / δ)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).div_const δ).tendsto 0
    rw [mul_zero, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ((((tB.sub_const a).pow 2).const_mul _).add_const _ |>.add (tz.const_mul _)) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have := step z hz
  rw [zero_mul, add_zero] at this
  exact this

theorem theta_ge (hp : IsPressure (m + 1) p) (hθ : IsDensity p θ) {β : ℝ} (hβ : 0 < β) : 1 / ((m : ℝ) + 1) ≤ θ β := by
  obtain ⟨θ', hθ', hlow⟩ := exists_density hp
  rw [hθ.unique hθ' hβ]
  have := hlow β hβ
  push_cast at this; exact this

/-- **The pressure is not differentiable where the density jumps over `1/2`.** -/
theorem energy_not_diff (hm : 2 ≤ m) (hp : IsPressure (m + 1) p) (hθ : IsDensity p θ) {β' Δ : ℝ} (hβ' : 0 < β') (hΔ : 0 < Δ)
    (hlt : ∀ β, 0 < β → β < β' → θ β ≤ 1 / 2 - Δ) (hge : 1 / 2 + Δ ≤ θ β') : ¬ DifferentiableAt ℝ (fun β => p β 0) β' := by
  intro hdiff
  set P : ℝ → ℝ := fun β => p β 0 with hP
  have hD := hdiff.hasDerivAt
  set D0 := deriv P β'
  have hm1 : 1 ≤ m := by omega
  have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set a : ℝ := 1 / ((m : ℝ) + 1) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hκ : 0 < a / (1 - a) := div_pos ha0 (by linarith)
  set β₁ := β' / 2 with hβ₁
  have h1 : 0 < β₁ := by positivity
  have hw1 := exp_sub_pos h1
  set w₁ := Real.exp β₁ - 1 with hw₁
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ w₁ + (m + 1) ≤ K * w₁ := ⟨(w₁ + (m + 1)) / w₁, by positivity, by rw [div_mul_cancel₀ _ hw1.ne']⟩
  set gain := a / (1 - a) * (4 * (1 / 2 - a) * Δ) with hgain
  have hg0 : 0 < gain := mul_pos hκ (mul_pos (by linarith) hΔ)
  obtain ⟨M, hM⟩ := rg_small (ε := gain * w₁ / 3) (by positivity)
  have key : ∀ δ : ℝ, 0 < δ → δ < β' / 4 → gain ≤ gain / 2 + a * Dn K (2 * M) / 3 * ((P (β' + δ) - P β' - P (β' - δ) + P (β' - δ - δ)) / δ) := by
    intro δ hδ hδ4
    have hb : 0 < β' - δ := by linarith
    have l := lim_two hm1 hp hθ ha h1 (show β₁ ≤ β' - δ by linarith) (show β' - δ ≤ β' by linarith) hδ (show δ < β' - δ by linarith) hK hK0 M hM
      (show a < 1 / 2 + Δ by linarith) hge
    have l1 := theta_ge hp hθ hb
    have l2 := hlt _ hb (by linarith)
    have l3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.2 l1) (sub_le_sub_right l2 a) 2) hκ.le
    have l4 : gain * w₁ / 3 * (3 / 2 * (1 / w₁)) = gain / 2 := by linear_combination gain / 2 * mul_one_div_cancel hw1.ne'
    change _ ≤ _ + _ + a * Dn K (2 * M) / 3 * ((P (β' + δ) - P β' - P (β' - δ) + P (β' - δ - δ)) / δ) at l
    rw [← hw₁, l4] at l
    have l5 : gain = a / (1 - a) * (1 / 2 + Δ - a) ^ 2 - a / (1 - a) * (1 / 2 - Δ - a) ^ 2 := by rw [hgain]; ring
    linarith
  -- the second difference vanishes
  have ts : Tendsto (fun t => t⁻¹ • (P (β' + t) - P β')) (𝓝[≠] 0) (𝓝 D0) := hD.tendsto_slope_zero
  have sc : ∀ c : ℝ, c ≠ 0 → Tendsto (fun z : ℝ => c * z) (𝓝[>] 0) (𝓝[≠] 0) := fun c hc =>
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with z hz using mul_ne_zero hc (show (0 : ℝ) < z from hz).ne'⟩
  have t0 : Tendsto (fun δ => (P (β' + δ) - P β' - P (β' - δ) + P (β' - δ - δ)) / δ) (𝓝[>] 0) (𝓝 0) := by
    have h2 := ((ts.comp (sc 1 one_ne_zero)).add (ts.comp (sc (-1) (by norm_num)))).sub ((ts.comp (sc (-2) (by norm_num))).const_mul 2)
    rw [show D0 + D0 - 2 * D0 = 0 by ring] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ' : δ ≠ 0 := (show (0 : ℝ) < δ from hδ).ne'
    simp only [Function.comp, smul_eq_mul]
    rw [show β' + 1 * δ = β' + δ by ring, show β' + -1 * δ = β' - δ by ring, show β' + -2 * δ = β' - δ - δ by ring]
    field_simp; ring
  have fin := ge_of_tendsto ((t0.const_mul (a * Dn K (2 * M) / 3)).const_add (gain / 2)) (by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < β' / 4 by positivity)] with δ hδ using key δ hδ.1 hδ.2)
  rw [mul_zero, add_zero] at fin
  linarith

/-- The pressure is convex in `β`. -/
theorem p_convex_beta (hp : IsPressure (m + 1) p) : ConvexOn ℝ Set.univ fun β => p β 0 := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  have hk : ∀ k, ConvexOn ℝ Set.univ fun β => pk m k β 0 := fun k => by
    refine Monotone.convexOn_univ_of_deriv (fun β => (pk_deriv k β 0).differentiableAt) ?_
    rw [show deriv (fun β => pk m k β 0) = fun β => 3 * Eb (Fin m) (2 ^ k) β 0 from funext fun β => (pk_deriv k β 0).deriv]
    exact fun b b' h => mul_le_mul_of_nonneg_left (Eb_mono 0 h) three_pos.le
  exact le_of_tendsto_of_tendsto' (pk_lim hp _ _) (((pk_lim hp x 0).const_mul s).add ((pk_lim hp y 0).const_mul t)) fun k =>
    (hk k).2 (Set.mem_univ x) (Set.mem_univ y) hs ht hst

/-- **Both jumps** (Theorem 1.1 of the paper, parts (1) and (2)): at one `β' > 0` the density of the favoured colour jumps from at most `1/2 - δ` to at least
`1/2 + δ`, and the left derivative of the pressure in `β` (three times the energy per bond) is smaller than the right derivative. -/
def FullJump (q : ℕ) (δ : ℝ) : Prop :=
  ∃ (p : ℝ → ℝ → ℝ) (θ : ℝ → ℝ), IsPressure q p ∧ IsDensity p θ ∧ MonotoneOn θ (Set.Ioi 0) ∧
    ∃ β' : ℝ, 0 < β' ∧ (∀ β, 0 < β → β < β' → θ β ≤ 1 / 2 - δ) ∧ (∀ β, β' ≤ β → 1 / 2 + δ ≤ θ β) ∧
      ∃ eL eR : ℝ, eL < eR ∧ HasDerivWithinAt (fun β => p β 0) eL (Set.Iio β') β' ∧ HasDerivWithinAt (fun β => p β 0) eR (Set.Ioi β') β'

theorem JumpStatement.full (hm : 2 ≤ m) {δ : ℝ} (hδ : 0 < δ) (h : JumpStatement (m + 1) δ) : FullJump (m + 1) δ := by
  obtain ⟨p, θ, hp, hθ, hmono, β', hβ', hlt, hge⟩ := h
  have hc := p_convex_beta hp
  have hin : β' ∈ interior (Set.univ : Set ℝ) := by rw [interior_univ]; exact Set.mem_univ _
  have hl := hc.hasDerivWithinAt_leftDeriv_of_mem_interior hin
  have hr := hc.hasDerivWithinAt_rightDeriv_of_mem_interior hin
  refine ⟨p, θ, hp, hθ, hmono, β', hβ', hlt, hge, _, _, lt_of_le_of_ne (hc.leftDeriv_le_rightDeriv_of_mem_interior hin) fun heq => ?_, hl, hr⟩
  refine energy_not_diff hm hp hθ hβ' hδ hlt (hge β' le_rfl) ?_
  rw [heq] at hl
  have hu := hl.Iic_of_Iio.union hr.Ici_of_Ioi
  rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu
  exact hu.differentiableAt
end limit

end Potts

#print axioms Potts.JumpStatement.full
