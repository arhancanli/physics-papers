/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PTGreen
import PTLimit
import PTStatement

/-!
# The forbidden interval for the density

* `Z_eq`: the partition function of `PTStatement` for `m + 1` colours is the one of the colours `Option (Fin m)`;
* `theta_gap` (Proposition 3.5 of the paper): if `p` is the pressure and `θ` the density, then `θ(β) (1 - θ(β)) ≤ (3/2) c(w) J` for every `β > 0`,
  `w = e^β - 1`, and every `J` that bounds the lattice Green functions `G(0)` of the tori of side `2^(k+1)` for all large `k`.
-/

open Finset Filter Topology

namespace Potts

theorem Wq_exp {T : Type*} [DecidableEq T] (β : ℝ) (a b : Option T) :
    Wq (Real.exp β - 1) a b = Real.exp (β * if a = b then 1 else 0) := by
  unfold Wq; split_ifs <;> simp

theorem Z_eq (m n : ℕ) [NeZero n] (β ζ : ℝ) : Z (m + 1) (2 * n) β ζ = Zp (Fin m) 3 n (Real.exp β - 1) ζ := by
  unfold Z Zp
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Site (2 * n))) (finSuccEquiv m)) _ _ fun s => ?_
  have hs : ∀ x, (Equiv.arrowCongr (Equiv.refl (Site (2 * n))) (finSuccEquiv m)) s x = finSuccEquiv m (s x) := fun x => rfl
  have hf : ∀ a : Fin (m + 1), fav (finSuccEquiv m a) = if (a : ℕ) = 0 then 1 else 0 := by
    intro a
    rcases Fin.eq_zero_or_eq_succ a with h | ⟨j, h⟩ <;> subst h <;> simp [fav]
  rw [Real.exp_add, mul_comm, gw]
  congr 1
  · rw [← Real.exp_sum, ← mul_sum]
    congr 2
    rw [favoured]; push_cast
    exact sum_congr rfl fun x _ => by rw [hs, hf]
  · simp only [Wq_exp]
    rw [← Real.exp_sum, ← mul_sum, Fintype.sum_prod_type]
    congr 2
    rw [equalBonds]; push_cast
    refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
    simp only [hs, bs, bt, EmbeddingLike.apply_eq_iff_eq]

theorem Vo_three (n : ℕ) [NeZero n] : Vo 3 n = ((2 * n : ℕ) : ℝ) ^ 3 := by simp [Vo, Tor, ZMod.card]

theorem press_eq (m L n : ℕ) [NeZero L] [NeZero n] (h : L = 2 * n) (β ζ : ℝ) :
    press (m + 1) L β ζ = (Vo 3 n)⁻¹ * Real.log (Zp (Fin m) 3 n (Real.exp β - 1) ζ) := by
  subst h
  rw [press, Z_eq, Vo_three, div_eq_inv_mul]

section family
variable {T : Type*} [Fintype T] [DecidableEq T] {n : ℕ} [NeZero n]

/-- Number of sites with the favoured colour. -/
noncomputable def fsum (s : Tor 3 n → Option T) : ℝ := ∑ x, fav (s x)

theorem gw_field (w ζ : ℝ) (s : Tor 3 n → Option T) : gw w ζ s = gw w 0 s * Real.exp (ζ * fsum s) := by
  simp only [gw, zero_mul, Real.exp_zero, prod_const_one, one_mul, fsum, mul_sum, Real.exp_sum]; ring

theorem Zp_eq (w ζ : ℝ) : Zp T 3 n w ζ = eZ (gw (T := T) (d := 3) (n := n) w 0) fsum ζ :=
  sum_congr rfl fun s _ => gw_field w ζ s

theorem av_eq (w ζ : ℝ) (G : (Tor 3 n → Option T) → ℝ) : av w ζ G = eM (gw w 0) fsum G ζ := by
  rw [av, eM, Zp_eq]; congr 1; exact sum_congr rfl fun s _ => by rw [gw_field w ζ s]

theorem fsum_eq (s : Tor 3 n → Option T) : fsum s = Vo 3 n * share s := by
  rw [share, mul_inv_cancel_left₀ Vo_pos.ne']; rfl

theorem fav_nonneg (a : Option T) : 0 ≤ fav a := by rcases a with _ | a <;> simp [fav]
theorem fav_le_one (a : Option T) : fav a ≤ 1 := by rcases a with _ | a <;> simp [fav]

theorem av_share (w ζ : ℝ) : av w ζ (fun s : Tor 3 n → Option T => share s) = av w ζ fun s : Tor 3 n → Option T => fav (s 0) := by
  simp only [share]
  rw [av_const_mul, av_sum, sum_congr rfl fun x _ => av_site w ζ fav x, sum_const, card_univ, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ Vo_pos.ne' _

theorem deriv_one {w : ℝ} (hw : 0 < w) (ζ : ℝ) :
    HasDerivAt (fun ζ => (Vo 3 n)⁻¹ * Real.log (Zp T 3 n w ζ)) (av w ζ fun s : Tor 3 n → Option T => share s) ζ := by
  have h := (expfam_deriv (gw (T := T) (d := 3) (n := n) w 0) fsum (fun s => gw_pos hw 0 s) ζ).const_mul (Vo 3 n)⁻¹
  simp only [← Zp_eq, ← av_eq] at h
  refine h.congr_deriv ?_
  rw [← av_const_mul]; simp only [fsum_eq, inv_mul_cancel_left₀ (Vo_pos (d := 3) (n := n)).ne']

theorem deriv_two {w : ℝ} (hw : 0 < w) (ζ : ℝ) :
    HasDerivAt (fun ζ => av w ζ fun s : Tor 3 n → Option T => share s)
      (Vo 3 n * (av w ζ (fun s : Tor 3 n → Option T => share s ^ 2) - av w ζ (fun s : Tor 3 n → Option T => share s) ^ 2)) ζ := by
  have h := (expfam_deriv2 (gw (T := T) (d := 3) (n := n) w 0) fsum (fun s => gw_pos hw 0 s) ζ).const_mul (Vo 3 n)⁻¹
  have hV := (Vo_pos (d := 3) (n := n)).ne'
  have e1 : ∀ ζ, av w ζ (fun s : Tor 3 n → Option T => fsum s) = Vo 3 n * av w ζ fun s : Tor 3 n → Option T => share s := fun ζ => by
    rw [← av_const_mul]; simp only [fsum_eq]
  have e2 : av w ζ (fun s : Tor 3 n → Option T => fsum s ^ 2) = Vo 3 n ^ 2 * av w ζ fun s : Tor 3 n → Option T => share s ^ 2 := by
    rw [← av_const_mul]; simp only [fsum_eq, mul_pow]
  have e3 : (fun ζ => (Vo 3 n)⁻¹ * eM (gw (T := T) (d := 3) (n := n) w 0) fsum fsum ζ) = fun ζ => av w ζ fun s : Tor 3 n → Option T => share s := by
    funext ζ; rw [← av_eq]; exact (congrArg _ (e1 ζ)).trans (inv_mul_cancel_left₀ hV _)
  rw [e3, ← av_eq, ← av_eq] at h
  refine h.congr_deriv ?_
  rw [e2, show av w ζ (fsum (T := T) (n := n)) = _ from e1 ζ]
  field_simp

theorem var_nonneg {w : ℝ} (hw : 0 < w) (ζ : ℝ) :
    0 ≤ av w ζ (fun s : Tor 3 n → Option T => share s ^ 2) - av w ζ (fun s : Tor 3 n → Option T => share s) ^ 2 := by
  set μ := av w ζ (fun s : Tor 3 n → Option T => share s) with hμ
  have h : 0 ≤ av w ζ fun s : Tor 3 n → Option T => share s ^ 2 + -2 * μ * share s + μ ^ 2 := by
    rw [← av_const (T := T) (d := 3) (n := n) hw ζ 0]
    exact av_mono hw ζ fun s => by nlinarith [sq_nonneg (share s - μ)]
  rw [av_add, av_add, av_const hw, av_const_mul, ← hμ] at h
  linarith
end family

/-- The lattice Green function at `0` on the torus of side `2 n`. -/
noncomputable def green (n : ℕ) [NeZero n] : ℝ := (Vo 3 n)⁻¹ * ∑ q ∈ univ.erase (0 : Tor 3 n), 1 / eps q

/-- **The forbidden interval** (Proposition 3.5 of the paper). -/
theorem theta_gap {m : ℕ} (hm : 1 ≤ m) {p : ℝ → ℝ → ℝ} {θ : ℝ → ℝ} (hp : IsPressure (m + 1) p) (hθ : IsDensity p θ) {J : ℝ}
    (hJ : ∀ᶠ k : ℕ in atTop, green (2 ^ k) ≤ J) {β : ℝ} (hβ : 0 < β) :
    θ β * (1 - θ β) ≤ 3 / 2 * ((m : ℝ) / ((Real.exp β - 1) * (Real.exp β - 1 + m + 1))) * J := by
  have hT : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set w := Real.exp β - 1 with hwdef
  have hw : 0 < w := by have := Real.add_one_lt_exp hβ.ne'; linarith
  have hc : cw (Fin m) w = (m : ℝ) / (w * (w + m + 1)) := by rw [cw, Fintype.card_fin]
  have hc0 := cw_pos (T := Fin m) hw
  rw [← hc]
  have key := gap_limit (p := fun k ζ => (Vo 3 (2 ^ k))⁻¹ * Real.log (Zp (Fin m) 3 (2 ^ k) w ζ))
    (m := fun k ζ => av w ζ fun s : Tor 3 (2 ^ k) → Option (Fin m) => share s)
    (v := fun k ζ => av w ζ (fun s : Tor 3 (2 ^ k) → Option (Fin m) => share s ^ 2) - av w ζ (fun s : Tor 3 (2 ^ k) → Option (Fin m) => share s) ^ 2)
    (V := fun k => Vo 3 (2 ^ k)) (P := p β) (θ := θ β) (K := 3 / 2 * cw (Fin m) w * J)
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
    (by
      filter_upwards [hJ] with k hk ζ
      have h1 := finite_volume_bound (T := Fin m) (n := 2 ^ k) hw ζ
      rw [← av_share] at h1
      have h2 : 3 / 2 * cw (Fin m) w * green (2 ^ k) ≤ 3 / 2 * cw (Fin m) w * J := mul_le_mul_of_nonneg_left hk (by positivity)
      have h3 := h1.trans h2
      linarith)
    (fun ζ => by
      refine ((tendsto_add_atTop_iff_nat 1).2 (hp β ζ)).congr fun k => ?_
      exact press_eq m (2 ^ (k + 1)) (2 ^ k) (pow_succ' 2 k) β ζ)
    (hθ β hβ)
  linarith

end Potts
