/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PT3Limit
import PT2Main

/-!
# A certificate at one temperature

`pressure_le_cert`: if a function `φ` of the eight colours of the cube has nonnegative mean on every torus and
`∑_c exp (En + φ)(u with colour c at the last corner) ≤ B` for all `u`, then `p(β, 0) ≤ log B - a θ + l θ²`.
`weak_jump_of_cert`: with the lower bound `p ≥ log (q (1 + w/q)³)`, two comparisons of numbers at one `w₀` give the weak statement.
-/

open Finset Function Filter Topology

namespace Potts
section torus
variable {T : Type*} [Fintype T] [DecidableEq T] {n : ℕ} [NeZero n]

theorem Psi_comm (w : ℝ) (a b : Option T) : Psi w a b = Psi w b a := by
  rcases a with _ | a <;> rcases b with _ | b <;> simp [Psi, Pq, Wq, fav, eq_comm]

/-- The three bonds at the last corner are equivalent to the bond at the origin. -/
theorem cv_bond (w ζ : ℝ) (F : Option T → Option T → ℝ) {i : Fin 8} (hi : i = 1 ∨ i = 2 ∨ i = 4) :
    cv w ζ n (fun u : Fin 8 → Option T => F (u 0) (u i))
      = av w ζ fun s : Tor 3 n → Option T => F (s (bt ((0, 0) : Tor 3 n × Fin 3))) (s (bs ((0, 0) : Tor 3 n × Fin 3))) := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, bt ((off i, j) : Tor 3 n × Fin 3) = 0 + off 0 := by
    rcases hi with rfl | rfl | rfl
    · exact ⟨0, by funext j; fin_cases j <;> simp [bt, off] <;>
        first | exact fun h => absurd h (by decide) | (rw [if_pos (by decide)]; simp)⟩
    · exact ⟨1, by funext j; fin_cases j <;> simp [bt, off] <;>
        first | exact fun h => absurd h (by decide) | (rw [if_pos (by decide)]; simp)⟩
    · exact ⟨2, by funext j; fin_cases j <;> simp [bt, off] <;>
        first | exact fun h => absurd h (by decide) | (rw [if_pos (by decide)]; simp)⟩
  rw [← av_bond w ζ (fun a b => F b a) (off i, j) (0, 0), cv]
  refine congrArg _ (funext fun s => ?_)
  simp only [cub, hj, bs, zero_add]

theorem cv_site (w ζ : ℝ) (F : Option T → ℝ) (i : Fin 8) :
    cv w ζ n (fun u : Fin 8 → Option T => F (u i)) = av w ζ fun s : Tor 3 n → Option T => F (s 0) := by
  rw [← av_site w ζ F (0 + off i)]; rfl

/-- The exponent of a certificate: energy, density, infrared bound. -/
noncomputable def En (w a l J : ℝ) (u : Fin 8 → Option T) : ℝ :=
  Real.log (1 + w) * ((if u 0 = u 1 then 1 else 0) + (if u 0 = u 2 then 1 else 0) + if u 0 = u 4 then 1 else 0) + a * fav (u 0)
    + l * (J / 3 * (Psi w (u 0) (u 1) + Psi w (u 0) (u 2) + Psi w (u 0) (u 4)) - fav (u 0))

theorem finite_cert [Nonempty T] {w : ℝ} (hw : 0 < w) {ζ : ℝ} (hζ : 0 ≤ ζ) {a l J B : ℝ} (hl : 0 ≤ l) (hB : 0 < B) (hJ : green n ≤ J)
    (φ : (Fin 8 → Option T) → ℝ) (hφ : 0 ≤ cv w ζ n φ)
    (hpt : ∀ u, ∑ c, Real.exp (En w a l J (update u 0 c) + φ (update u 0 c)) ≤ B) :
    (Vo 3 n)⁻¹ * Real.log (Zp T 3 n w ζ) ≤ Real.log B - a * av w ζ (fun s : Tor 3 n → Option T => fav (s 0))
      + l * av w ζ (fun s : Tor 3 n → Option T => share s ^ 2) + ζ + 3 / (2 * n) * Real.log (Fintype.card (Option T)) := by
  classical
  obtain ⟨H, hH⟩ : ∃ H : (Fin 8 → Option T) → ℝ, H = fun u => En w a l J u + φ u := ⟨_, rfl⟩
  have hpt' : ∀ u, ∑ c, Real.exp (H (update u 0 c)) ≤ B := by rw [hH]; exact hpt
  let S : (Fin 8 → Option T) → ℝ := fun u => ∑ c, Real.exp (H (update u 0 c))
  have hS : ∀ u, 0 < S u := fun u => sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have hS1 : ∀ u c, S (update u 0 c) = S u := fun u c => by simp only [S, update_idem]
  have h1 := press_le_cube (n := n) hw ζ (fun u : Fin 8 → Option T => Real.exp (H u) / S u) (fun u => div_pos (Real.exp_pos _) (hS u))
    (fun u => by simp only [hS1]; rw [← sum_div]; exact (div_self (hS u).ne').le)
  have h2 : cv w ζ n H - Real.log B ≤ cv w ζ n fun u : Fin 8 → Option T => Real.log (Real.exp (H u) / S u) := by
    have e : cv w ζ n H - Real.log B = cv w ζ n fun u : Fin 8 → Option T => H u + -Real.log B := by
      show cv w ζ n H - Real.log B = av w ζ fun s : Tor 3 n → Option T => H (cub s 0) + -Real.log B
      rw [av_add, av_const hw, cv]; ring
    rw [e]
    refine av_mono hw ζ fun s => ?_
    show H (cub s 0) + -Real.log B ≤ Real.log (Real.exp (H (cub s 0)) / S (cub s 0))
    rw [Real.log_div (Real.exp_pos _).ne' (hS _).ne', Real.log_exp]
    have := Real.log_le_log (hS (cub s 0)) (hpt' (cub s 0))
    linarith
  set C := av w ζ fun s : Tor 3 n → Option T => Psi w (s (bs ((0, 0) : Tor 3 n × Fin 3))) (s (bt ((0, 0) : Tor 3 n × Fin 3))) with hC
  set f := av w ζ (fun s : Tor 3 n → Option T => fav (s 0)) with hf
  set E := cv w ζ n fun u : Fin 8 → Option T => if u 0 = u 1 then (1 : ℝ) else 0 with hE
  have b1 : ∀ i : Fin 8, i = 1 ∨ i = 2 ∨ i = 4 → cv w ζ n (fun u : Fin 8 → Option T => Psi w (u 0) (u i)) = C := fun i hi => by
    rw [cv_bond w ζ (Psi w) hi, hC]; exact congrArg _ (funext fun s => Psi_comm w _ _)
  have b2 : ∀ i : Fin 8, i = 1 ∨ i = 2 ∨ i = 4 → cv w ζ n (fun u : Fin 8 → Option T => if u 0 = u i then (1 : ℝ) else 0) = E := fun i hi => by
    rw [hE, cv_bond w ζ (fun a b => if a = b then (1 : ℝ) else 0) hi, cv_bond w ζ (fun a b => if a = b then (1 : ℝ) else 0) (Or.inl rfl)]
  have b3 : cv w ζ n (fun u : Fin 8 → Option T => fav (u 0)) = f := cv_site w ζ fav 0
  have h3 : cv w ζ n H = Real.log (1 + w) * (3 * E) + a * f + l * (J * C - f) + cv w ζ n φ := by
    have e : H = fun u : Fin 8 → Option T => ((((Real.log (1 + w) * (if u 0 = u 1 then (1 : ℝ) else 0) + Real.log (1 + w) * (if u 0 = u 2 then (1 : ℝ) else 0))
        + Real.log (1 + w) * (if u 0 = u 4 then (1 : ℝ) else 0)) + (a - l) * fav (u 0)) + ((l * J / 3 * Psi w (u 0) (u 1) + l * J / 3 * Psi w (u 0) (u 2))
        + l * J / 3 * Psi w (u 0) (u 4))) + φ u := by funext u; rw [hH]; simp only [En]; ring
    have c1 := b1 1 (by simp); have c2 := b1 2 (by simp); have c4 := b1 4 (by simp)
    have d1 := b2 1 (by simp); have d2 := b2 2 (by simp); have d4 := b2 4 (by simp)
    unfold cv at c1 c2 c4 d1 d2 d4 b3 ⊢
    rw [e]
    simp only [av_add, av_const_mul, c1, c2, c4, d1, d2, d4, b3]
    ring
  have h4 := fv_bound_C (T := T) (n := n) hw ζ
  have hC0 : 0 ≤ C := by rw [← av_const (T := T) (d := 3) (n := n) hw ζ 0]; exact av_mono hw ζ fun s => Psi_nonneg hw _ _
  have h5 := h4.trans (mul_le_mul_of_nonneg_right hJ hC0)
  have h6 := mul_le_mul_of_nonneg_left h5 hl
  have hf1 : f ≤ 1 := by rw [hf, ← av_const (T := T) (d := 3) (n := n) hw ζ 1]; exact av_mono hw ζ fun s => fav_le_one _
  have h7 := mul_le_mul_of_nonneg_left hf1 hζ
  rw [b3] at h1
  rw [h3] at h2
  linarith
end torus

theorem pressure_le_cert {m : ℕ} (hm : 1 ≤ m) {p : ℝ → ℝ → ℝ} {θ : ℝ → ℝ} (hp : IsPressure (m + 1) p) (hθ : IsDensity p θ) {β : ℝ} (hβ : 0 < β)
    {a l J B : ℝ} (hl : 0 ≤ l) (hB : 0 < B) (hJ : ∀ᶠ k : ℕ in atTop, green (2 ^ k) ≤ J) (φ : (Fin 8 → Option (Fin m)) → ℝ)
    (hφ : ∀ k ζ, 0 ≤ cv (Real.exp β - 1) ζ (2 ^ k) φ)
    (hpt : ∀ u, ∑ c, Real.exp (En (Real.exp β - 1) a l J (update u 0 c) + φ (update u 0 c)) ≤ B) : p β 0 ≤ Real.log B - a * θ β + l * θ β ^ 2 := by
  have hT : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hw : 0 < Real.exp β - 1 := by have := Real.add_one_lt_exp hβ.ne'; linarith
  refine pressure_le hm hp hθ hβ hl (r := fun k => 3 / (2 * ((2 ^ k : ℕ) : ℝ)) * Real.log (Fintype.card (Option (Fin m)))) ?_ ?_
  · have h1 : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have h2 := (h1.const_mul_atTop (show (0 : ℝ) < 2 by norm_num)).const_div_atTop (3 : ℝ)
    simpa using h2.mul_const (Real.log (Fintype.card (Option (Fin m))))
  · filter_upwards [hJ] with k hk ζ hζ
    exact finite_cert hw hζ.le hl hB hk φ (hφ k ζ) hpt

theorem pressure_ge {m : ℕ} {p : ℝ → ℝ → ℝ} (hp : IsPressure (m + 1) p) {β : ℝ} (hβ : 0 < β) :
    Real.log (((m + 1 : ℕ) : ℝ) * (1 + (Real.exp β - 1) / (m + 1 : ℕ)) ^ 3) ≤ p β 0 := by
  have hw : 0 < Real.exp β - 1 := by have := Real.add_one_lt_exp hβ.ne'; linarith
  have ht : Tendsto (fun k : ℕ => (Vo 3 (2 ^ k))⁻¹ * Real.log (Zp (Fin m) 3 (2 ^ k) (Real.exp β - 1) 0)) atTop (𝓝 (p β 0)) := by
    refine ((tendsto_add_atTop_iff_nat 1).2 (hp β 0)).congr fun k => ?_
    exact press_eq m (2 ^ (k + 1)) (2 ^ k) (pow_succ' 2 k) β 0
  refine ge_of_tendsto' ht fun k => ?_
  have h1 := Zp_ge (T := Fin m) (n := 2 ^ k) hw (le_refl 0)
  rw [Fintype.card_fin] at h1
  have h0 : 0 < ((m + 1 : ℕ) : ℝ) * (1 + (Real.exp β - 1) / (m + 1 : ℕ)) ^ 3 := by positivity
  have h2 := Real.log_le_log (pow_pos h0 _) h1
  rw [Real.log_pow] at h2
  rw [le_inv_mul_iff₀ Vo_pos]
  exact h2

/-- The bound of the Green function in the limit. -/
theorem green_ev : ∀ᶠ k : ℕ in atTop, green (2 ^ k) ≤ 25287 / 100000 := by
  filter_upwards [eventually_ge_atTop 33] with k hk
  exact green_bound_sharp (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk))

/-- **One certificate at one `w₀` gives the jump.** `log B - a t + l t² < log (q (1 + w₀/q)³)` is needed at the two ends `t = 1/2 + δ` and `t = Tb` only. -/
theorem weak_jump_of_cert {m : ℕ} (hm : 1 ≤ m) {w₀ δ Tb a l B : ℝ} (hw0 : 0 < w₀) (hδ : 0 ≤ δ)
    (hK : 3 / 2 * (25287 / 100000) * (m : ℝ) ≤ (1 / 4 - δ ^ 2) * (w₀ * (w₀ + m + 1))) (hT : Tq (m + 1 : ℕ) w₀ ≤ Tb) (hl : 0 ≤ l) (hB : 0 < B)
    (φ : (Fin 8 → Option (Fin m)) → ℝ) (hφ : ∀ k ζ, 0 ≤ cv w₀ ζ (2 ^ k) φ)
    (hpt : ∀ u, ∑ c, Real.exp (En w₀ a l (25287 / 100000) (update u 0 c) + φ (update u 0 c)) ≤ B)
    (e1 : Real.log B - a * (1 / 2 + δ) + l * (1 / 2 + δ) ^ 2 < Real.log (((m + 1 : ℕ) : ℝ) * (1 + w₀ / (m + 1 : ℕ)) ^ 3))
    (e2 : Real.log B - a * Tb + l * Tb ^ 2 < Real.log (((m + 1 : ℕ) : ℝ) * (1 + w₀ / (m + 1 : ℕ)) ^ 3)) : WeakJumpStatement (m + 1) δ := by
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨p, hp⟩ := exists_pressure (q := m + 1) (by omega)
  obtain ⟨θ, hθ, hlow⟩ := exists_density hp
  have gap : ∀ β, 0 < β → θ β * (1 - θ β) ≤ 3 / 2 * ((m : ℝ) / ((Real.exp β - 1) * (Real.exp β - 1 + m + 1))) * (25287 / 100000) :=
    fun β hβ => theta_gap hm hp hθ green_ev hβ
  have hexp : ∀ w : ℝ, 0 < w → Real.exp (Real.log (1 + w)) - 1 = w := fun w hw => by rw [Real.exp_log (by linarith)]; ring
  have hlog : ∀ w : ℝ, 0 < w → 0 < Real.log (1 + w) := fun w hw => Real.log_pos (by linarith)
  have dich : ∀ β, Real.log (1 + w₀) ≤ β → θ β ≤ 1 / 2 - δ ∨ 1 / 2 + δ ≤ θ β := by
    intro β hβ
    have hβ0 : 0 < β := (hlog w₀ hw0).trans_le hβ
    have hw : w₀ ≤ Real.exp β - 1 := by rw [← hexp w₀ hw0]; linarith [Real.exp_le_exp.2 hβ]
    have h1 := gap β hβ0
    set w := Real.exp β - 1
    have hwp : 0 < w := hw0.trans_le hw
    have hpos : 0 < 1 / 4 - δ ^ 2 := by
      by_contra hcon; push Not at hcon
      have : (1 / 4 - δ ^ 2) * (w₀ * (w₀ + m + 1)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcon (by positivity)
      linarith
    have h2 : 3 / 2 * ((m : ℝ) / (w * (w + m + 1))) * (25287 / 100000) ≤ 1 / 4 - δ ^ 2 := by
      have h3 : w₀ * (w₀ + m + 1) ≤ w * (w + m + 1) := mul_le_mul hw (by linarith) (by positivity) hwp.le
      have h4 : 3 / 2 * ((m : ℝ) / (w * (w + m + 1))) * (25287 / 100000) = 3 / 2 * (25287 / 100000) * (m : ℝ) / (w * (w + m + 1)) := by ring
      rw [h4, div_le_iff₀ (by positivity)]
      exact hK.trans (mul_le_mul_of_nonneg_left h3 hpos.le)
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos (sub_pos.2 hcon.1) (sub_pos.2 hcon.2)]
  refine ⟨p, θ, hp, hθ, Real.log (1 + w₀), Real.log (1 + (w₀ + 10 * (m + 1))), hlog w₀ hw0,
    Real.log_lt_log (by linarith) (by linarith), ?_, ?_, dich⟩
  · have hβ := hlog w₀ hw0
    have h1 := theta_le_T hm hp hθ hβ
    have h2 := pressure_le_cert (a := a) (l := l) (B := B) hm hp hθ hβ hl hB green_ev φ (by rw [hexp w₀ hw0]; exact hφ) (by rw [hexp w₀ hw0]; exact hpt)
    have h3 := pressure_ge hp hβ
    rw [hexp w₀ hw0] at h1 h3
    rcases dich _ le_rfl with h | h
    · exact h
    · exfalso
      set t := θ (Real.log (1 + w₀))
      have ht : t ≤ Tb := h1.trans hT
      have h4 : (t - (1 / 2 + δ)) * (Tb - t) ≥ 0 := mul_nonneg (by linarith) (by linarith)
      rcases h.eq_or_lt with h5 | h5
      · rw [← h5] at h2; linarith
      · -- `t` between the ends: the parabola lies below its chord
        have h6 : 0 < Tb - (1 / 2 + δ) := by linarith
        have h7 : (Real.log B - a * t + l * t ^ 2) * (Tb - (1 / 2 + δ))
            = (Real.log B - a * (1 / 2 + δ) + l * (1 / 2 + δ) ^ 2) * (Tb - t) + (Real.log B - a * Tb + l * Tb ^ 2) * (t - (1 / 2 + δ))
              - l * (Tb - (1 / 2 + δ)) * ((t - (1 / 2 + δ)) * (Tb - t)) := by ring
        have h8 := mul_nonneg (mul_nonneg hl h6.le) h4
        set R := Real.log (((m + 1 : ℕ) : ℝ) * (1 + w₀ / (m + 1 : ℕ)) ^ 3)
        have h9 := mul_le_mul_of_nonneg_right e1.le (by linarith : 0 ≤ Tb - t)
        have h10 := mul_lt_mul_of_pos_right e2 (by linarith : 0 < t - (1 / 2 + δ))
        have h11 : R * (Tb - (1 / 2 + δ)) ≤ (Real.log B - a * t + l * t ^ 2) * (Tb - (1 / 2 + δ)) :=
          mul_le_mul_of_nonneg_right (h3.trans h2) h6.le
        nlinarith
  · have hw1 : 0 < w₀ + 10 * ((m : ℝ) + 1) := by linarith
    have hβ1 := hlog _ hw1
    have h1 := gap _ hβ1
    rw [hexp _ hw1] at h1
    have h2 := hlow _ hβ1
    set t := θ (Real.log (1 + (w₀ + 10 * ((m : ℝ) + 1)))) with ht
    rcases dich _ (Real.log_le_log (by linarith) (by linarith : 1 + w₀ ≤ 1 + (w₀ + 10 * ((m : ℝ) + 1)))) with h | h
    · exfalso
      rw [← ht] at h
      push_cast at h2
      have h4 : (m : ℝ) / ((w₀ + 10 * ((m : ℝ) + 1)) * (w₀ + 10 * ((m : ℝ) + 1) + m + 1)) ≤ 1 / ((m : ℝ) + 1) * (1 / 10) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg hw0.le hw0.le, mul_nonneg hw0.le (show (0 : ℝ) ≤ m by linarith)]
      have h5 : 0 < 1 / ((m : ℝ) + 1) := by positivity
      have h6 : 1 / 2 * (1 / ((m : ℝ) + 1)) ≤ t * (1 - t) := by nlinarith
      nlinarith
    · exact h

end Potts
