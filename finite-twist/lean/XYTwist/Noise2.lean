/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYTwist.Sum2
import XYTwist.Plane2
import XYTwist.Line

/-!
# Two dimensions: the noise of the measurement

`lph θ i j` = eigenvalue of the covariant Laplacian of the twist, `ab l = (1 - 5l/32)²/l`, `rho = T_K(yt) (1 - (72/125)(1 - yt))` = spectral weight of the measurement.
`noise_sum`: `∑ ab (lph)/rho ≤ 0.2365 L² + 1/(L l₁)` for `L ≥ 10⁸`.  `rho_sum`: `∑ rho ≤ 0.9123 L²`.
-/

open Finset

namespace XYT
open Potts.LS (c1 ep1 dz)
variable {h : ℕ} [NeZero h]

theorem cl_c1 (k : ZMod (2 * h)) : cl 0 k = c1 k := by unfold cl c1; rw [zero_add]
noncomputable def lph (θ : ℝ) (i j : ZMod (2 * h)) : ℝ := (2 - cl θ i) + (2 - cl 0 j)
noncomputable def ab (l : ℝ) : ℝ := (1 - 5 / 32 * l) ^ 2 / l
noncomputable def rho (i j : ZMod (2 * h)) : ℝ := TT ((2 * h) ^ 2) (yt i j) * (1 - 72 / 125 * (1 - yt i j))

theorem ab_eq {l : ℝ} (hl : l ≠ 0) : ab l = 1 / l - 5 / 16 + 25 / 1024 * l := by unfold ab; field_simp; ring

theorem cl_diff (θ : ℝ) (i : ZMod (2 * h)) : |cl θ i - cl 0 i| ≤ 2 * |θ| * √(ep1 i) + θ ^ 2 := by
  set κ : ℝ := 2 * Real.pi * i.val / ((2 * h : ℕ) : ℝ) with hκ
  have e : cl θ i - cl 0 i = 2 * Real.cos κ * (Real.cos θ - 1) - 2 * Real.sin θ * Real.sin κ := by
    unfold cl; rw [zero_add, ← hκ, Real.cos_add]; ring
  have a1 : |Real.sin κ| ≤ √(ep1 i) := by
    refine Real.abs_le_sqrt ?_
    have : ep1 i = 2 - 2 * Real.cos κ := rfl
    rw [this]; nlinarith [Real.sin_sq_add_cos_sq κ, sq_nonneg (1 - Real.cos κ)]
  have a2 : |Real.sin θ| ≤ |θ| := sq_le_sq.1 Real.sin_sq_le_sq
  have a3 := Real.one_sub_sq_div_two_le_cos (x := θ)
  have a4 := Real.cos_le_one θ
  have a5 : |2 * Real.cos κ * (Real.cos θ - 1)| ≤ θ ^ 2 := by
    rw [abs_mul, abs_mul, abs_two, abs_of_nonpos (by linarith : Real.cos θ - 1 ≤ 0)]
    have := Real.abs_cos_le_one κ
    nlinarith [abs_nonneg (Real.cos κ)]
  have a6 : |2 * Real.sin θ * Real.sin κ| ≤ 2 * |θ| * √(ep1 i) := by
    rw [abs_mul, abs_mul, abs_two]
    exact mul_le_mul (by linarith) a1 (abs_nonneg _) (by positivity)
  rw [e]; exact (abs_sub _ _).trans (by linarith)

theorem l_low {φ : ℝ} (hφ : |φ| ≤ Real.pi) {i j : ZMod (2 * h)} (hij : ¬(i = 0 ∧ j = 0)) :
    4 / ((2 * h : ℕ) : ℝ) ^ 2 ≤ lph (φ / ((2 * h : ℕ) : ℝ)) i j := by
  have hL : (0 : ℝ) < ((2 * h : ℕ) : ℝ) := Potts.LS.Lpos
  set L : ℝ := ((2 * h : ℕ) : ℝ) with hLd
  have hp := Real.pi_pos
  have b0 := (abs_le.1 (cl_le (φ / L) i)).2
  have b1 := (abs_le.1 (cl_le 0 j)).2
  unfold lph
  by_cases hi : i = 0
  · have hj : j ≠ 0 := fun e => hij ⟨hi, e⟩
    have a1 := Potts.LS.e1_ge j
    have a2 : 1 ≤ dz j := Nat.one_le_iff_ne_zero.2 fun e => hj (by unfold dz at e; rwa [Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero] at e)
    have a3 : (1 : ℝ) ≤ (dz j : ℝ) ^ 2 := by have : (1 : ℝ) ≤ dz j := by exact_mod_cast a2
                                             nlinarith
    have a4 : 4 / L ^ 2 ≤ 16 * (dz j : ℝ) ^ 2 / L ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    have a5 : 2 - cl 0 j = ep1 j := by rw [cl_c1]; rfl
    rw [a5]; linarith
  · have hk0 : (1 : ℝ) ≤ i.val := by exact_mod_cast Nat.pos_of_ne_zero fun e => hi ((ZMod.val_eq_zero i).1 e)
    have hk : (i.val : ℝ) + 1 ≤ L := by rw [hLd]; exact_mod_cast ZMod.val_lt i
    obtain ⟨h1, h2⟩ := abs_le.1 hφ
    have e : φ / L + 2 * Real.pi * i.val / L = (φ + 2 * Real.pi * i.val) / L := by ring
    have g0 : 0 ≤ Real.pi / L := by positivity
    have g1 : Real.pi / L ≤ (φ + 2 * Real.pi * i.val) / L := div_le_div_of_nonneg_right (by nlinarith) hL.le
    have g2 : (φ + 2 * Real.pi * i.val) / L ≤ 2 * Real.pi - Real.pi / L := by
      rw [div_le_iff₀ hL, sub_mul, div_mul_cancel₀ _ hL.ne']; nlinarith
    have c1' : Real.cos (φ / L + 2 * Real.pi * i.val / L) ≤ Real.cos (Real.pi / L) := by
      rw [e]
      by_cases hc : (φ + 2 * Real.pi * i.val) / L ≤ Real.pi
      · exact Real.cos_le_cos_of_nonneg_of_le_pi g0 hc g1
      · rw [← Real.cos_two_pi_sub]
        exact Real.cos_le_cos_of_nonneg_of_le_pi g0 (by linarith) (by linarith)
    have hL1 : (1 : ℝ) ≤ L := by linarith
    have c2 := Real.cos_le_one_sub_mul_cos_sq (x := Real.pi / L) (by rw [abs_of_nonneg g0]; exact div_le_self hp.le hL1)
    have c3 : 2 / Real.pi ^ 2 * (Real.pi / L) ^ 2 = 2 / L ^ 2 := by field_simp
    rw [c3] at c2
    have c4 : cl (φ / L) i = 2 * Real.cos (φ / L + 2 * Real.pi * i.val / L) := rfl
    have c5 : 4 / L ^ 2 = 2 * (2 / L ^ 2) := by ring
    rw [c4, c5]; linarith

theorem key_u {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 5) : 1 ≤ (1 + 1 / 2000 + 8000 * u ^ 2) * (1 - 2 * u - u ^ 2) := by
  have a0 : u ^ 2 ≤ 1 / 5 * u := by rw [pow_two]; exact mul_le_mul_of_nonneg_right h1 h0
  have a1 : (2 * u + u ^ 2) * (8000 * u ^ 2) ≤ 11 / 25 * (8000 * u ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have a2 := sq_nonneg (4480 * u - 11 / 10)
  have e : (1 + 1 / 2000 + 8000 * u ^ 2) * (1 - 2 * u - u ^ 2) = 1 + 1 / 2000 + 8000 * u ^ 2 - (1 + 1 / 2000) * (2 * u + u ^ 2) - (2 * u + u ^ 2) * (8000 * u ^ 2) := by ring
  rw [e]; nlinarith

theorem ab_pair {a : ℝ} (h1 : a ≠ 0) (h2 : 8 - a ≠ 0) :
    1 / a - 5 / 16 + 25 / 1024 * a + (1 / (8 - a) - 5 / 16 + 25 / 1024 * (8 - a)) = (1 / 2 - 55 / 128 * (a * (8 - a) / 16)) / (a * (8 - a) / 16) := by
  field_simp; ring

theorem dv {r p s T : ℝ} (hp : p ≠ 0) (hs : s ≠ 0) (hT : T ≠ 0) : r * p / (s * (T * p)) = r * (1 / (s * T)) := by field_simp

set_option maxHeartbeats 800000 in
theorem inv_l {φ : ℝ} (hφ : |φ| ≤ Real.pi) (hL4 : (100 : ℝ) ≤ ((2 * h : ℕ) : ℝ)) {i j : ZMod (2 * h)} (hij : ¬(i = 0 ∧ j = 0)) :
    0 < ee i j ∧ 1 / lph (φ / ((2 * h : ℕ) : ℝ)) i j ≤ (1 + 1 / 2000) / ee i j + 8000 * (Real.pi / ((2 * h : ℕ) : ℝ)) ^ 2 / ee i j ^ 2
      ∧ lph (φ / ((2 * h : ℕ) : ℝ)) i j ≤ ee i j + 7 * (Real.pi / ((2 * h : ℕ) : ℝ)) := by
  have hL : (0 : ℝ) < ((2 * h : ℕ) : ℝ) := Potts.LS.Lpos
  have hlow := l_low hφ hij
  have he0 : 0 < ee i j := lt_of_lt_of_le (by
    have mi : (0 : ℝ) < mm i := by unfold mm; positivity
    have mj : (0 : ℝ) < mm j := by unfold mm; positivity
    positivity) (ee_low hij)
  set L : ℝ := ((2 * h : ℕ) : ℝ) with hLd
  set θ₀ : ℝ := Real.pi / L with hθ₀
  have hp := Real.pi_pos
  have h4 := Real.pi_le_four
  have hθp : 0 < θ₀ := by positivity
  have hθ1 : θ₀ ≤ 1 / 25 := by rw [hθ₀, div_le_iff₀ hL]; linarith
  have hθ : |φ / L| ≤ θ₀ := by rw [abs_div, abs_of_pos hL]; exact div_le_div_of_nonneg_right hφ hL.le
  have hE : ep1 i ≤ ee i j := by unfold ee; have := Potts.LS.e1_ge j; have h2 : (0 : ℝ) ≤ 16 * (dz j : ℝ) ^ 2 / ((2 * h : ℕ) : ℝ) ^ 2 := by positivity
                                 linarith
  set e : ℝ := ee i j with hed
  set t : ℝ := √e with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 he0
  have hte : t ^ 2 = e := Real.sq_sqrt he0.le
  have h1 := cl_diff (φ / L) i
  have h2 : 2 * |φ / L| * √(ep1 i) + (φ / L) ^ 2 ≤ 2 * θ₀ * t + θ₀ ^ 2 := by
    have a1 : |φ / L| * √(ep1 i) ≤ θ₀ * t := mul_le_mul hθ (Real.sqrt_le_sqrt hE) (Real.sqrt_nonneg _) hθp.le
    have a2 : (φ / L) ^ 2 ≤ θ₀ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hθ 2
    linarith
  obtain ⟨h3, h3'⟩ := abs_le.1 (h1.trans h2)
  have hl : lph (φ / L) i j = e - (cl (φ / L) i - cl 0 i) := by
    unfold lph; rw [hed, ee_c1, cl_c1, cl_c1]; ring
  have ht8 : t ≤ 3 := by
    rw [ht]; exact Real.sqrt_le_iff.2 ⟨by norm_num, by have := (ee_range i j).2; linarith⟩
  refine ⟨he0, ?_, ?_⟩
  · rcases le_total (5 * θ₀) t with hc | hc
    · set u : ℝ := θ₀ / t with hu
      have hu0 : 0 < u := by positivity
      have hu1 : u ≤ 1 / 5 := by rw [hu, div_le_iff₀ ht0]; linarith
      have hθu : θ₀ = u * t := by rw [hu]; field_simp
      have hlo : e * (1 - 2 * u - u ^ 2) ≤ lph (φ / L) i j := by
        have e0 : e * (1 - 2 * u - u ^ 2) = e - (2 * θ₀ * t + θ₀ ^ 2) := by rw [← hte, hθu]; ring
        rw [hl, e0]; linarith
      have hu2 : u ^ 2 ≤ 1 / 5 * u := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hu1 hu0.le
      have hf : 0 < 1 - 2 * u - u ^ 2 := by linarith
      have e1 : (1 + 1 / 2000) / e + 8000 * θ₀ ^ 2 / e ^ 2 = (1 + 1 / 2000 + 8000 * u ^ 2) / e := by
        rw [hθu, mul_pow, hte]; field_simp
      rw [e1]
      refine (one_div_le_one_div_of_le (mul_pos he0 hf) hlo).trans ?_
      rw [div_le_div_iff₀ (mul_pos he0 hf) he0, one_mul]
      have key := mul_le_mul_of_nonneg_left (key_u hu0.le hu1) he0.le
      linarith
    · have a1 : 1 / lph (φ / L) i j ≤ 1 / (4 / L ^ 2) := one_div_le_one_div_of_le (by positivity) hlow
      have a2 : e ≤ 25 * θ₀ ^ 2 := by have := pow_le_pow_left₀ ht0.le hc 2; rw [← hte]; linarith
      have a3 : 8000 * θ₀ ^ 2 / (25 * θ₀ ^ 2) ^ 2 ≤ 8000 * θ₀ ^ 2 / e ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ he0.le a2 2)
      have a4 : 1 / (4 / L ^ 2) ≤ 8000 * θ₀ ^ 2 / (25 * θ₀ ^ 2) ^ 2 := by
        have e1 : 8000 * θ₀ ^ 2 / (25 * θ₀ ^ 2) ^ 2 = 64 / 5 * L ^ 2 / Real.pi ^ 2 := by rw [hθ₀]; field_simp; norm_num
        have e2 : 1 / (4 / L ^ 2) = L ^ 2 / 4 := by field_simp
        rw [e1, e2, div_le_div_iff₀ (by norm_num) (by positivity)]
        have h16 : Real.pi ^ 2 ≤ 16 := by nlinarith
        have := mul_le_mul_of_nonneg_left h16 (sq_nonneg L)
        linarith [sq_nonneg L]
      have a5 : 0 ≤ (1 + 1 / 2000) / e := by positivity
      linarith
  · have b1 := mul_le_mul_of_nonneg_left ht8 hθp.le
    have b2 := mul_le_mul_of_nonneg_left hθ1 hθp.le
    rw [hl]; linarith

theorem rho_pos (hh : 400 ≤ h) (i j : ZMod (2 * h)) : 53 / 125 * TT ((2 * h) ^ 2) (yt i j) ≤ rho i j ∧ 1 ≤ TT ((2 * h) ^ 2) (yt i j) := by
  have h1 := TT_one_le (K := (2 * h) ^ 2) (by nlinarith) (yt_nonneg i j)
  refine ⟨?_, h1⟩
  unfold rho
  have := yt_nonneg i j; nlinarith

/-- The two special momenta. -/
def spc (i j : ZMod (2 * h)) : Prop := (i = 0 ∧ j = 0) ∨ (i = (h : ZMod (2 * h)) ∧ j = (h : ZMod (2 * h)))
instance (i j : ZMod (2 * h)) : Decidable (spc i j) := by unfold spc; infer_instance

omit [NeZero h] in
theorem hh0 : (h : ZMod (2 * h)) + h = 0 := by rw [← two_mul]; exact_mod_cast ZMod.natCast_self (2 * h)
omit [NeZero h] in
theorem sh0 (i : ZMod (2 * h)) : i + (h : ZMod (2 * h)) = 0 ↔ i = h := by
  rw [← hh0 (h := h)]; exact add_left_inj _
omit [NeZero h] in
theorem shh (i : ZMod (2 * h)) : i + (h : ZMod (2 * h)) = h ↔ i = 0 := add_eq_right
omit [NeZero h] in
theorem spc_shift (i j : ZMod (2 * h)) : spc (i + (h : ZMod (2 * h))) (j + (h : ZMod (2 * h))) ↔ spc i j := by
  unfold spc; rw [sh0, sh0, shh, shh]; exact or_comm

theorem s_low (hL1 : (100 : ℝ) ≤ ((2 * h : ℕ) : ℝ)) {i j : ZMod (2 * h)} (hs : ¬ spc i j) : 4 / ((2 * h : ℕ) : ℝ) ^ 2 ≤ 1 - yt i j ∧ 0 < ee i j ∧ 0 < 8 - ee i j := by
  have hL : (0 : ℝ) < ((2 * h : ℕ) : ℝ) := Potts.LS.Lpos
  have hs1 : ¬(i = 0 ∧ j = 0) := fun e => hs (Or.inl e)
  have hs2 : ¬(i + (h : ZMod (2 * h)) = 0 ∧ j + (h : ZMod (2 * h)) = 0) := fun e => hs (Or.inr ⟨(sh0 i).1 e.1, (sh0 j).1 e.2⟩)
  have low : ∀ {i j : ZMod (2 * h)}, ¬(i = 0 ∧ j = 0) → 16 / ((2 * h : ℕ) : ℝ) ^ 2 ≤ ee i j := fun {i j} hij => by
    refine le_trans ?_ (ee_low hij)
    have mi : (1 : ℝ) ≤ mm i := by unfold mm; exact_mod_cast le_max_left 1 _
    have mj : (1 : ℝ) ≤ mm j := by unfold mm; exact_mod_cast le_max_left 1 _
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have a1 := low hs1
  have a2 := low hs2
  rw [ee_shift] at a2
  set g : ℝ := 16 / ((2 * h : ℕ) : ℝ) ^ 2 with hg
  have hg0 : 0 < g := by positivity
  have e4 : 4 / ((2 * h : ℕ) : ℝ) ^ 2 = g / 4 := by rw [hg]; ring
  rw [e4, one_sub_yt]
  refine ⟨?_, by linarith, by linarith⟩
  rcases le_total (ee i j) 4 with hc | hc <;> nlinarith

theorem z_half (hL1 : (100 : ℝ) ≤ ((2 * h : ℕ) : ℝ)) {i j : ZMod (2 * h)} (hs : ¬ spc i j) : yt i j ^ ((2 * h) ^ 2) ≤ 1 / 2 := by
  have hL : (0 : ℝ) < ((2 * h : ℕ) : ℝ) := Potts.LS.Lpos
  have h1 := (s_low hL1 hs).1
  have h2 : yt i j ≤ Real.exp (-(4 / ((2 * h : ℕ) : ℝ) ^ 2)) := by have := Real.one_sub_le_exp_neg (4 / ((2 * h : ℕ) : ℝ) ^ 2); linarith
  refine (pow_le_pow_left₀ (yt_nonneg i j) h2 _).trans ?_
  rw [← Real.exp_nat_mul]
  have e : (((2 * h) ^ 2 : ℕ) : ℝ) * -(4 / ((2 * h : ℕ) : ℝ) ^ 2) = -4 := by rw [Nat.cast_pow]; field_simp
  rw [e]
  have h3 := Real.add_one_le_exp (4 : ℝ)
  rw [Real.exp_neg]
  exact (inv_anti₀ (by norm_num) (show (2 : ℝ) ≤ Real.exp 4 by linarith)).trans (by norm_num)

/-- The main part: the momentum and its partner. -/
theorem pair_pt (hh : 400 ≤ h) {i j : ZMod (2 * h)} (hs : ¬ spc i j) : (ab (ee i j) + ab (8 - ee i j)) / rho i j
    ≤ TT ((2 * h) ^ 2) (yt i j) * (1 / 2 - 141 / 1000 * (1 - yt i j) - 467 / 2500 * (1 - yt i j) ^ 3) + yt i j ^ ((2 * h) ^ 2) * TT ((2 * h) ^ 2) (yt i j) := by
  have hL1 : (100 : ℝ) ≤ ((2 * h : ℕ) : ℝ) := by exact_mod_cast (show 100 ≤ 2 * h by omega)
  obtain ⟨a1, a2, a3⟩ := s_low hL1 hs
  have hz := z_half hL1 hs
  obtain ⟨r1, hT⟩ := rho_pos hh i j
  have hy0 := yt_nonneg i j
  have hs0 : 0 < 1 - yt i j := by rw [one_sub_yt]; positivity
  have hI := inv_T (K := (2 * h) ^ 2) (by nlinarith) hy0 (by linarith) hz
  have hz0 : 0 ≤ yt i j ^ ((2 * h) ^ 2) := pow_nonneg hy0 _
  have hP := poly hs0.le (by linarith : 1 - yt i j ≤ 1)
  have e1 : ab (ee i j) + ab (8 - ee i j) = (1 / 2 - 55 / 128 * (1 - yt i j)) / (1 - yt i j) := by
    rw [ab_eq a2.ne', ab_eq a3.ne', one_sub_yt]; exact ab_pair a2.ne' a3.ne'
  have hrho : rho i j = TT ((2 * h) ^ 2) (yt i j) * (1 - 72 / 125 * (1 - yt i j)) := rfl
  set T : ℝ := TT ((2 * h) ^ 2) (yt i j)
  set z : ℝ := yt i j ^ ((2 * h) ^ 2)
  set s : ℝ := 1 - yt i j
  have hs1 : s ≤ 1 := by show 1 - yt i j ≤ 1; linarith
  have hp : 0 < 1 - 72 / 125 * s := by linarith
  have hr0 : 0 ≤ 1 / 2 - 141 / 1000 * s - 467 / 2500 * s ^ 3 := by nlinarith [pow_le_one₀ (n := 3) hs0.le hs1]
  have hr1 : 1 / 2 - 141 / 1000 * s - 467 / 2500 * s ^ 3 ≤ 1 / 2 := by have := pow_nonneg hs0.le 3; nlinarith
  rw [e1, hrho, div_div]
  calc (1 / 2 - 55 / 128 * s) / (s * (T * (1 - 72 / 125 * s))) ≤ (1 / 2 - 141 / 1000 * s - 467 / 2500 * s ^ 3) * (1 - 72 / 125 * s) / (s * (T * (1 - 72 / 125 * s))) :=
        div_le_div_of_nonneg_right hP (by positivity)
    _ = (1 / 2 - 141 / 1000 * s - 467 / 2500 * s ^ 3) * (1 / (s * T)) := dv hp.ne' hs0.ne' (by linarith)
    _ ≤ (1 / 2 - 141 / 1000 * s - 467 / 2500 * s ^ 3) * (T * (1 + 2 * z)) := mul_le_mul_of_nonneg_left hI hr0
    _ ≤ _ := by have := mul_nonneg (show (0 : ℝ) ≤ T by linarith) hz0; nlinarith

/-- The rest. -/
theorem rest_pt (hh : 400 ≤ h) {i j : ZMod (2 * h)} (hs : ¬ spc i j) {c a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) :
    (1 / 2000 / ee i j + c / ee i j ^ 2 + a) / rho i j ≤ 1 / 2000 * (12 / 5) * TT ((2 * h) ^ 2) (yt i j) + 12 / 5 * c * sg i j + 12 / 5 * a := by
  have hL1 : (100 : ℝ) ≤ ((2 * h : ℕ) : ℝ) := by exact_mod_cast (show 100 ≤ 2 * h by omega)
  obtain ⟨a1, a2, a3⟩ := s_low hL1 hs
  have hz := z_half hL1 hs
  obtain ⟨r1, hT⟩ := rho_pos hh i j
  have hy0 := yt_nonneg i j
  have hs0 : 0 < 1 - yt i j := by rw [one_sub_yt]; positivity
  have hI := inv_T (K := (2 * h) ^ 2) (by nlinarith) hy0 (by linarith) hz
  have hz0 : 0 ≤ yt i j ^ ((2 * h) ^ 2) := pow_nonneg hy0 _
  have hq := T_sq' ((2 * h) ^ 2) hy0 (yt_le i j)
  have hse : 1 - yt i j ≤ ee i j / 2 := by rw [one_sub_yt]; nlinarith
  have hsg : sg i j = 1 / (ee i j * √(ee i j)) := by unfold sg; rw [if_neg fun e => hs (Or.inl e)]
  rw [hsg]
  set T : ℝ := TT ((2 * h) ^ 2) (yt i j)
  set z : ℝ := yt i j ^ ((2 * h) ^ 2)
  set s : ℝ := 1 - yt i j
  set e : ℝ := ee i j
  have hT0 : 0 < T := by linarith
  have hte := Real.sq_sqrt a2.le
  have ht0 := Real.sqrt_pos.2 a2
  set t : ℝ := √e
  have hr : 0 < rho i j := by nlinarith
  have hir : 1 / rho i j ≤ 12 / 5 * (1 / T) := by
    refine (one_div_le_one_div_of_le (by positivity) r1).trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hT0]; nlinarith
  have hiT : 1 / T ≤ 1 := by rw [div_le_one hT0]; exact hT
  have hTt : 1 / T ≤ t := by
    rw [div_le_iff₀ hT0]
    have h1 : 1 ≤ (t * T) ^ 2 := by rw [mul_pow, hte]; nlinarith [sq_nonneg T]
    nlinarith [mul_pos ht0 hT0]
  have b1 : 1 / e * (1 / T) ≤ T := by
    have h1 : 1 / e ≤ 1 / (2 * s) := one_div_le_one_div_of_le (by linarith) (by linarith)
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 / T by positivity)
    have h3 : 1 / (2 * s) * (1 / T) = 1 / 2 * (1 / (s * T)) := by field_simp
    rw [h3] at h2
    nlinarith
  have b2 : 1 / e ^ 2 * (1 / T) ≤ 1 / (e * t) := by
    refine (mul_le_mul_of_nonneg_left hTt (by positivity)).trans (le_of_eq ?_)
    rw [← hte]; field_simp
  have hn : 0 ≤ 1 / 2000 / e + c / e ^ 2 + a := by positivity
  calc (1 / 2000 / e + c / e ^ 2 + a) / rho i j = (1 / 2000 / e + c / e ^ 2 + a) * (1 / rho i j) := by rw [mul_one_div]
    _ ≤ (1 / 2000 / e + c / e ^ 2 + a) * (12 / 5 * (1 / T)) := mul_le_mul_of_nonneg_left hir hn
    _ = 1 / 2000 * (12 / 5) * (1 / e * (1 / T)) + 12 / 5 * c * (1 / e ^ 2 * (1 / T)) + 12 / 5 * a * (1 / T) := by ring
    _ ≤ _ := by
      have k1 := mul_le_mul_of_nonneg_left b1 (show (0 : ℝ) ≤ 1 / 2000 * (12 / 5) by norm_num)
      have k2 := mul_le_mul_of_nonneg_left b2 (show (0 : ℝ) ≤ 12 / 5 * c by positivity)
      have k3 := mul_le_mul_of_nonneg_left hiT (show (0 : ℝ) ≤ 12 / 5 * a by positivity)
      linarith
end XYT
