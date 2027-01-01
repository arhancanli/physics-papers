/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import HardCore.Blocks

/-!
# Lattice sums, third part: the two bounds

`Fw η p = A √(A/w)` with `A = η - 1 + (cos p_1 + cos p_2 + cos p_3)/3` and `w = sin² p_1 + sin² p_2 + sin² p_3`. Sums over the momenta with `A > 0`, `w > 0`:
`low_sum`: at most `0.035 s⁵ L³` for `η = (2/3) s²`, `s ≤ 1`, `L s ≥ 10⁵`; `high_sum`: at most `0.092 L³` for `η = 9/10`, `L ≥ 10⁵`.
-/

namespace BoseHubbard
open Finset

variable {L : ℕ} [NeZero L]

noncomputable def Fw (η : ℝ) (p : Tor 3 L) : ℝ := Aw η p * Real.sqrt (Aw η p / wt2 p)

theorem wt2_dbl (p : Tor 3 L) : wt2 p = eps (p + p) / 4 := ws_dbl p

theorem dbl_pos {p : Tor 3 L} (hw : 0 < wt2 p) : 1 ≤ mxd (p + p) := mx_pos fun h => by
  rw [wt2_dbl, h, eps_eq] at hw
  simp [chr_zero] at hw

/-- One momentum near a zero of `w`. -/
theorem near {η a r : ℝ} {p : Tor 3 L} (hw : 0 < wt2 p) (hA : 0 < Aw η p) (ha : Aw η p ≤ a) (hr : 0 ≤ r) (har : a ≤ r ^ 2) :
    Fw η p ≤ a * r * L / 2 * (1 / (mxd (p + p) : ℝ)) := by
  have hm : (1 : ℝ) ≤ mxd (p + p) := by exact_mod_cast dbl_pos hw
  have hL : (0 : ℝ) < L := Lpos
  have h1 := eps_mx (p + p)
  have h2 : 4 * (mxd (p + p) : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤ wt2 p := by
    rw [wt2_dbl, show 4 * (mxd (p + p) : ℝ) ^ 2 / (L : ℝ) ^ 2 = 16 * (mxd (p + p) : ℝ) ^ 2 / (L : ℝ) ^ 2 / 4 by ring]; linarith
  have h3 : Real.sqrt (Aw η p / wt2 p) ≤ r * L / (2 * mxd (p + p)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hw]
    have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (r * L / (2 * mxd (p + p))))
    have h5 : (r * L / (2 * (mxd (p + p) : ℝ))) ^ 2 * (4 * (mxd (p + p) : ℝ) ^ 2 / (L : ℝ) ^ 2) = r ^ 2 := by field_simp; ring
    rw [h5] at h4; linarith
  refine (mul_le_mul ha h3 (Real.sqrt_nonneg _) (hA.le.trans ha)).trans (le_of_eq ?_)
  field_simp

theorem Aw_le' (η : ℝ) (p : Tor 3 L) : Aw η p ≤ η := by
  rw [Aw, Fin.sum_univ_three]; have := re_le p (ev 0); have := re_le p (ev 1); have := re_le p (ev 2); linarith

theorem sum_re_le (p : Tor 3 L) (j : Fin 3) : (∑ i, (chr p (ev i)).re) ≤ (chr p (ev j)).re + 2 := by
  have := re_le p (ev 0); have := re_le p (ev 1); have := re_le p (ev 2)
  rw [Fin.sum_univ_three]
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

theorem tw_zero : ∀ i : Fin 48, tw i = 0 → i = 0 ∨ i = 47 := by decide +kernel
theorem tt_47 : tt 47 = 39922 := by decide +kernel

theorem sum_zero {R : ℝ} (hR : 0 < R) (hRL : R ≤ L) :
    ∑ p ∈ univ.filter (fun p : Tor 3 L => ∀ j, 96 * (dz (p j) : ℝ) ≤ R), 1 / (mxd (p + p) : ℝ) ≤ 13 / 2 * (R / 96) * (R / 96 + 1) := by
  have hn : (⌊R / 96⌋₊ : ℝ) ≤ R / 96 := Nat.floor_le (by positivity)
  have hL0 : (0 : ℝ) < L := Lpos
  have h1 : 2 * ⌊R / 96⌋₊ + 1 ≤ L := by
    have h2 : (⌊R / 96⌋₊ : ℝ) ≤ L / 96 := hn.trans (by linarith)
    have h3 : 96 * ⌊R / 96⌋₊ ≤ L := by
      have : (96 : ℝ) * ⌊R / 96⌋₊ ≤ L := by linarith
      exact_mod_cast this
    have := NeZero.pos L
    omega
  have h4 := shell1 h1
  have h5 : ∑ p ∈ univ.filter (fun p : Tor 3 L => ∀ j, 96 * (dz (p j) : ℝ) ≤ R), 1 / (mxd (p + p) : ℝ)
      ≤ ∑ p ∈ univ.filter (fun p : Tor 3 L => mxd p ≤ ⌊R / 96⌋₊), 1 / 2 * (1 / (mxd p : ℝ)) := by
    have e : ∀ p ∈ univ.filter (fun p : Tor 3 L => ∀ j, 96 * (dz (p j) : ℝ) ≤ R), 1 / (mxd (p + p) : ℝ) = 1 / 2 * (1 / (mxd p : ℝ)) := fun p hp => by
      have h6 := (mem_filter.mp hp).2
      have h7 : ∀ j, dz ((p + p) j) = 2 * dz (p j) := fun j => dz_dbl (by
        have := h6 j
        have h8 : (4 : ℝ) * dz (p j) ≤ L := by have := (Nat.cast_nonneg (dz (p j)) : (0 : ℝ) ≤ _); linarith
        exact_mod_cast h8)
      have h8 : mxd (p + p) = 2 * mxd p := by rw [mxd, mxd, h7, h7, h7]; omega
      rw [h8]; push_cast; rw [one_div, one_div, one_div, mul_inv]
    rw [sum_congr rfl e]
    refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => by positivity
    refine mem_filter.mpr ⟨mem_univ _, (mx_le p _).mpr fun j => Nat.le_floor ?_⟩
    have := (mem_filter.mp hp).2 j; linarith
  rw [← mul_sum] at h5
  have h0 : (0 : ℝ) ≤ (⌊R / 96⌋₊ : ℝ) := Nat.cast_nonneg _
  have h6 : (⌊R / 96⌋₊ : ℝ) * (⌊R / 96⌋₊ + 1) ≤ R / 96 * (R / 96 + 1) := mul_le_mul hn (by linarith) (by positivity) (by positivity)
  linarith

/-- The block sum and the shell near `0`. -/
theorem num {R S C : ℝ} (hR : 100000 ≤ R) (hS : 0 ≤ S) (hC : 0 ≤ C) :
    (2 * (R / 96 + 1)) ^ 3 * S + C * R * (13 / 2 * (R / 96) * (R / 96 + 1)) ≤ (90700 / 10 ^ 10 * S + 70600 / 10 ^ 8 * C) * R ^ 3 := by
  have h1 : 2 * (R / 96 + 1) ≤ 20854 / 10 ^ 6 * R := by linarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 3
  have h3 : (2 * (R / 96 + 1)) ^ 3 ≤ 90700 / 10 ^ 10 * R ^ 3 := h2.trans (by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have h4 : 13 / 2 * (R / 96) * (R / 96 + 1) ≤ 70600 / 10 ^ 8 * R ^ 2 := by
    have : R / 96 * (R / 96 + 1) ≤ R / 96 * (10427 / 10 ^ 6 * R) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith [sq_nonneg R]
  have h5 := mul_le_mul_of_nonneg_right h3 hS
  have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ C * R)
  have : (90700 / 10 ^ 10 * S + 70600 / 10 ^ 8 * C) * R ^ 3 = 90700 / 10 ^ 10 * R ^ 3 * S + C * R * (70600 / 10 ^ 8 * R ^ 2) := by ring
  rw [this]; exact add_le_add h5 h6

theorem far {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {p : Tor 3 L} (hA : 0 < Aw (s ^ 2 * ((40000 : ℕ) / 60000)) p) (j : Fin 3) :
    2 * (dz (p j) : ℝ) ≤ L * s := by
  by_contra hc
  push Not at hc
  have hL : (0 : ℝ) < L := Lpos
  have hpi := Real.pi_pos
  have h1 : (2 : ℝ) * dz (p j) ≤ L := by exact_mod_cast rd_le (p j)
  have h2 : s * Real.pi ≤ 2 * Real.pi * dz (p j) / L := by rw [le_div_iff₀ hL]; nlinarith
  have h3 : 2 * Real.pi * dz (p j) / L ≤ Real.pi := by rw [div_le_iff₀ hL]; nlinarith
  have h4 := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h3 h2
  have h5 := cos_scale hs.le hs1 hpi.le le_rfl
  rw [Real.cos_pi] at h5
  rw [← re_dz] at h4
  have h6 := sum_re_le p j
  rw [Aw] at hA; push_cast at hA; linarith

/-- In a block at a corner of the zone `A ≤ w`. -/
theorem corner_low {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {p : Tor 3 L} (hA : 0 < Aw (s ^ 2 * ((40000 : ℕ) / 60000)) p) {j : Fin 3}
    (hj : bk (L * s) (p j) = 47) : Aw (s ^ 2 * ((40000 : ℕ) / 60000)) p ≤ wt2 p := by
  have hL : (0 : ℝ) < L := Lpos
  have hpi := Real.pi_pos
  have hR : (0 : ℝ) < L * s := mul_pos hL hs
  have hp := far hs hs1 hA j
  have h1 := (bk_spec hR hp).1
  rw [hj, show (((47 : Fin 48) : ℕ) : ℝ) = 47 by norm_num] at h1
  set y := 2 * Real.pi * dz (p j) / (L * s) with hy
  have a1 : Real.pi / 2 ≤ y := by rw [hy, le_div_iff₀ hR]; nlinarith
  have a2 : y ≤ Real.pi := by rw [hy, div_le_iff₀ hR]; nlinarith
  have c1 : Real.cos y ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le a1 (by linarith)
  have c2 := Real.neg_one_le_cos y
  have h2 := cos_scale hs.le hs1 (by linarith) a2
  have h3 := pow_le_pow_left₀ (mul_nonneg hs.le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) a2)) (sin_scale hs.le hs1 (by linarith) a2) 2
  rw [mul_pow, Real.sin_sq] at h3
  have e1 := re_dz p j
  have e2 := im_dz p j
  rw [ang p hs j, ← hy] at e1 e2
  rw [← e1] at h2
  rw [← e2] at h3
  have h6 := sum_re_le p j
  have h7 : (chr p (ev j)).im ^ 2 ≤ wt2 p := single_le_sum (f := fun i => (chr p (ev i)).im ^ 2) (fun i _ => sq_nonneg _) (mem_univ j)
  have h8 : s ^ 2 * ((1 + Real.cos y) / 3) ≤ s ^ 2 * (1 - Real.cos y ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg s)
  rw [Aw]; push_cast
  nlinarith

theorem low_pt {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {p : Tor 3 L} (hA : 0 < Aw (s ^ 2 * ((40000 : ℕ) / 60000)) p) (hw : 0 < wt2 p) :
    Fw (s ^ 2 * ((40000 : ℕ) / 60000)) p ≤ s ^ 2 * ((gb 40000 fun j => bk (L * s) (p j) : ℕ) : ℝ) / 600000000
      + if ∀ j, 96 * (dz (p j) : ℝ) ≤ L * s then s ^ 2 * ((40000 : ℕ) / 60000) * (s * (8165 / 10000)) * L / 2 * (1 / (mxd (p + p) : ℝ)) else 0 := by
  have hR : (0 : ℝ) < L * s := mul_pos Lpos hs
  have hp := far hs hs1 hA
  have z1 : (0 : ℝ) ≤ if ∀ j, 96 * (dz (p j) : ℝ) ≤ L * s then s ^ 2 * ((40000 : ℕ) / 60000) * (s * (8165 / 10000)) * L / 2 * (1 / (mxd (p + p) : ℝ)) else 0 := by
    split_ifs <;> positivity
  by_cases hW : tw (bk (L * s) (p 0)) + tw (bk (L * s) (p 1)) + tw (bk (L * s) (p 2)) = 0
  · by_cases hz : ∀ j, bk (L * s) (p j) = 0
    · have h1 : ∀ j, 96 * (dz (p j) : ℝ) ≤ L * s := fun j => by
        have := (bk_spec hR (hp j)).2; rw [hz j] at this; simpa using this
      rw [if_pos h1]
      have h2 := near hw hA (Aw_le' _ p) (r := s * (8165 / 10000)) (by positivity) (by rw [mul_pow]; push_cast; nlinarith [sq_nonneg s])
      have h3 : (0 : ℝ) ≤ s ^ 2 * ((gb 40000 fun j => bk (L * s) (p j) : ℕ) : ℝ) / 600000000 := by positivity
      linarith
    · push Not at hz
      obtain ⟨j, hj⟩ := hz
      have h0 : tw (bk (L * s) (p j)) = 0 := by fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
      have h1 := corner_low hs hs1 hA ((tw_zero _ h0).resolve_left hj)
      have h2 : Real.sqrt (Aw (s ^ 2 * ((40000 : ℕ) / 60000)) p / wt2 p) ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hw).mpr h1)
      have h3 := (Aw_le hs hs1 hp 40000 hA).1
      have h4 : Fw (s ^ 2 * ((40000 : ℕ) / 60000)) p ≤ Aw (s ^ 2 * ((40000 : ℕ) / 60000)) p := mul_le_of_le_one_right hA.le h2
      refine (h4.trans h3).trans ((le_of_eq ?_).trans (le_add_of_nonneg_right z1))
      rw [gb, gN, if_pos hW]; push_cast; ring
  · exact (pt hs hs1 hp 40000 hA hW).trans (le_add_of_nonneg_right z1)

/-- **The first lattice sum**, for every scale `s ≤ 1`. -/
theorem low_sum {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hR : 100000 ≤ L * s) :
    ∑ p ∈ univ.filter (fun p : Tor 3 L => 0 < Aw (2 / 3 * s ^ 2) p ∧ 0 < wt2 p), Fw (2 / 3 * s ^ 2) p ≤ 35 / 1000 * s ^ 5 * (L : ℝ) ^ 3 := by
  have e : (2 / 3 * s ^ 2 : ℝ) = s ^ 2 * ((40000 : ℕ) / 60000) := by push_cast; ring
  rw [e]
  have hL : (0 : ℝ) < L := Lpos
  have hR0 : (0 : ℝ) < L * s := mul_pos hL hs
  have h1 : ∑ p ∈ univ.filter (fun p : Tor 3 L => 0 < Aw (s ^ 2 * ((40000 : ℕ) / 60000)) p ∧ 0 < wt2 p), Fw (s ^ 2 * ((40000 : ℕ) / 60000)) p
      ≤ ∑ p ∈ univ.filter (fun p : Tor 3 L => ∀ j, 2 * (dz (p j) : ℝ) ≤ L * s), (s ^ 2 * ((gb 40000 fun j => bk (L * s) (p j) : ℕ) : ℝ) / 600000000
      + if ∀ j, 96 * (dz (p j) : ℝ) ≤ L * s then s ^ 2 * ((40000 : ℕ) / 60000) * (s * (8165 / 10000)) * L / 2 * (1 / (mxd (p + p) : ℝ)) else 0) := by
    refine (sum_le_sum fun p hp => low_pt hs hs1 (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2).trans ?_
    refine sum_le_sum_of_subset_of_nonneg (fun p hp => mem_filter.mpr ⟨mem_univ _, far hs hs1 (mem_filter.mp hp).2.1⟩) fun p _ _ => ?_
    split_ifs <;> positivity
  have h2 := sum_blk (L := L) hR0 40000
  have h3 : ((∑ b, gb 40000 b : ℕ) : ℝ) ≤ 2280284235052 := by exact_mod_cast (sum_gb 40000).le.trans cert_low
  have h4 := sum_zero (L := L) hR0 (by nlinarith)
  have h5 : ∑ p ∈ univ.filter (fun p : Tor 3 L => ∀ j, 2 * (dz (p j) : ℝ) ≤ L * s),
      (if ∀ j, 96 * (dz (p j) : ℝ) ≤ L * s then s ^ 2 * ((40000 : ℕ) / 60000) * (s * (8165 / 10000)) * L / 2 * (1 / (mxd (p + p) : ℝ)) else 0)
      ≤ s ^ 2 * ((40000 : ℕ) / 60000) * (s * (8165 / 10000)) * L / 2 * ∑ p ∈ univ.filter (fun p : Tor 3 L => ∀ j, 96 * (dz (p j) : ℝ) ≤ L * s), 1 / (mxd (p + p) : ℝ) := by
    rw [mul_sum, ← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun p hp => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩) fun p _ _ => by positivity
  rw [sum_add_distrib] at h1
  have h6 : ∑ p ∈ univ.filter (fun p : Tor 3 L => ∀ j, 2 * (dz (p j) : ℝ) ≤ L * s), s ^ 2 * ((gb 40000 fun j => bk (L * s) (p j) : ℕ) : ℝ) / 600000000
      = s ^ 2 / 600000000 * ∑ p ∈ univ.filter (fun p : Tor 3 L => ∀ j, 2 * (dz (p j) : ℝ) ≤ L * s), ((gb 40000 fun j => bk (L * s) (p j) : ℕ) : ℝ) := by
    rw [mul_sum]; exact sum_congr rfl fun p _ => by ring
  rw [h6] at h1
  have h7 := num (R := L * s) (S := 2280284235052 / 600000000) (C := 8165 / 30000) hR (by norm_num) (by norm_num)
  have h8 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) (by positivity : 0 ≤ s ^ 2 / 600000000)
  have h9 := h5.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  have h10 := mul_le_mul_of_nonneg_left h7 (sq_nonneg s)
  have hR3 : 0 ≤ (L * s) ^ 3 := by positivity
  push_cast at h9
  calc _ ≤ _ := h1
    _ ≤ s ^ 2 / 600000000 * ((2 * (L * s / 96 + 1)) ^ 3 * 2280284235052)
        + s ^ 2 * (40000 / 60000) * (s * (8165 / 10000)) * L / 2 * (13 / 2 * (L * s / 96) * (L * s / 96 + 1)) := by push_cast; exact add_le_add h8 h9
    _ = s ^ 2 * ((2 * (L * s / 96 + 1)) ^ 3 * (2280284235052 / 600000000) + 8165 / 30000 * (L * s) * (13 / 2 * (L * s / 96) * (L * s / 96 + 1))) := by ring
    _ ≤ _ := h10
    _ ≤ s ^ 2 * (35 / 1000 * (L * s) ^ 3) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by norm_num) hR3) (sq_nonneg s)
    _ = _ := by ring

/-! ### The second sum -/

/-- The neighbourhood of a corner. -/
def Cn (j : Fin 3) (p : Tor 3 L) : Prop := 47 * L ≤ 96 * dz (p j) ∧ ∀ i, i ≠ j → 96 * dz (p i) ≤ L
instance (j : Fin 3) : DecidablePred (Cn (L := L) j) := fun p => by unfold Cn; infer_instance

theorem sum_corner (hL : 100000 ≤ L) (j : Fin 3) : ∑ p ∈ univ.filter (Cn (L := L) j), 1 / (mxd (p + p) : ℝ) ≤ 13 * (L / 48 : ℝ) * (L / 48 + 1) := by
  have h1 : ∀ p ∈ univ.filter (Cn (L := L) j), mxd (p + p) ≤ L / 48 := fun p hp => by
    obtain ⟨h2, h3⟩ := (mem_filter.mp hp).2
    refine (mx_le _ _).mpr fun i => ?_
    rw [Nat.le_div_iff_mul_le (by norm_num), mul_comm]
    by_cases hi : i = j
    · subst hi; exact dz_dbl' h2
    · have h4 := h3 i hi
      rw [Pi.add_apply, dz_dbl (by omega)]; omega
  have h2 : Set.InjOn (fun p : Tor 3 L => p + p) (univ.filter (Cn (L := L) j) : Finset (Tor 3 L)) := fun p hp q hq e => by
    obtain ⟨a1, a2⟩ := (mem_filter.mp (mem_coe.mp hp)).2
    obtain ⟨b1, b2⟩ := (mem_filter.mp (mem_coe.mp hq)).2
    funext i
    refine dbl_inj ?_ (congrFun e i)
    by_cases hi : i = j
    · subst hi; exact Or.inr ⟨a1, b1⟩
    · exact Or.inl ⟨a2 i hi, b2 i hi⟩
  have h3 := shell1 (L := L) (n := L / 48) (by omega)
  have h4 : ∑ p ∈ univ.filter (Cn (L := L) j), 1 / (mxd (p + p) : ℝ) ≤ ∑ q ∈ univ.filter (fun p : Tor 3 L => mxd p ≤ L / 48), 1 / (mxd q : ℝ) := by
    rw [← sum_image (f := fun q : Tor 3 L => 1 / (mxd q : ℝ)) h2]
    refine sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun q _ _ => by positivity
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact mem_filter.mpr ⟨mem_univ _, h1 p hp⟩
  have h5 : ((L / 48 : ℕ) : ℝ) ≤ L / 48 := by have := Nat.cast_div_le (α := ℝ) (m := L) (n := 48); simpa using this
  have h0 : (0 : ℝ) ≤ ((L / 48 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h6 : ((L / 48 : ℕ) : ℝ) * (((L / 48 : ℕ) : ℝ) + 1) ≤ L / 48 * (L / 48 + 1) := mul_le_mul h5 (by linarith) (by positivity) (by positivity)
  linarith

theorem high_pt {p : Tor 3 L} (hA : 0 < Aw (1 ^ 2 * ((54000 : ℕ) / 60000)) p) (hw : 0 < wt2 p) :
    Fw (1 ^ 2 * ((54000 : ℕ) / 60000)) p ≤ 1 ^ 2 * ((gb 54000 fun j => bk (L * 1) (p j) : ℕ) : ℝ) / 600000000
      + (if ∀ j, 96 * (dz (p j) : ℝ) ≤ L * 1 then 9 / 10 * (9487 / 10000) * L / 2 * (1 / (mxd (p + p) : ℝ)) else 0)
      + ∑ j, if Cn j p then 2347 / 10000 * (4845 / 10000) * L / 2 * (1 / (mxd (p + p) : ℝ)) else 0 := by
  have hR : (0 : ℝ) < L * 1 := mul_pos Lpos one_pos
  have hp : ∀ j, 2 * (dz (p j) : ℝ) ≤ L * 1 := fun j => by rw [mul_one]; exact_mod_cast rd_le (p j)
  have z1 : (0 : ℝ) ≤ if ∀ j, 96 * (dz (p j) : ℝ) ≤ L * 1 then 9 / 10 * (9487 / 10000) * L / 2 * (1 / (mxd (p + p) : ℝ)) else 0 := by
    split_ifs <;> positivity
  have z2 : ∀ j, (0 : ℝ) ≤ if Cn j p then 2347 / 10000 * (4845 / 10000) * L / 2 * (1 / (mxd (p + p) : ℝ)) else 0 := fun j => by
    split_ifs <;> positivity
  have z3 := sum_nonneg fun j (_ : j ∈ (univ : Finset (Fin 3))) => z2 j
  have z4 : (0 : ℝ) ≤ 1 ^ 2 * ((gb 54000 fun j => bk (L * 1) (p j) : ℕ) : ℝ) / 600000000 := by positivity
  by_cases hW : tw (bk (L * 1) (p 0)) + tw (bk (L * 1) (p 1)) + tw (bk (L * 1) (p 2)) = 0
  · by_cases hz : ∀ j, bk (L * 1) (p j) = 0
    · have h1 : ∀ j, 96 * (dz (p j) : ℝ) ≤ L * 1 := fun j => by
        have := (bk_spec hR (hp j)).2; rw [hz j] at this; simpa using this
      rw [if_pos h1]
      have h2 := near hw hA ((Aw_le' _ p).trans (by push_cast; norm_num : _ ≤ (9 / 10 : ℝ))) (r := 9487 / 10000) (by positivity) (by norm_num)
      linarith
    · push Not at hz
      obtain ⟨j, hj⟩ := hz
      have h0 : ∀ i, tw (bk (L * 1) (p i)) = 0 := fun i => by fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
      have hj' := (tw_zero _ (h0 j)).resolve_left hj
      obtain ⟨h3, h4⟩ := Aw_le one_pos le_rfl hp 54000 hA
      have t0 : ∀ i, i ≠ j → bk (L * 1) (p i) = 0 := fun i hi => by
        refine (tw_zero _ (h0 i)).resolve_right fun h47 => ?_
        have a1 : tt (bk (L * 1) (p i)) = 39922 := by rw [h47, tt_47]
        have a2 : tt (bk (L * 1) (p j)) = 39922 := by rw [hj', tt_47]
        fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at a1 a2 hi <;> first | omega | exact hi rfl
      have t1 : 39922 ≤ tt (bk (L * 1) (p 0)) + tt (bk (L * 1) (p 1)) + tt (bk (L * 1) (p 2)) := by
        have a2 : tt (bk (L * 1) (p j)) = 39922 := by rw [hj', tt_47]
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at a2 <;> omega
      have t2 : ((54000 - (tt (bk (L * 1) (p 0)) + tt (bk (L * 1) (p 1)) + tt (bk (L * 1) (p 2))) : ℕ) : ℝ) ≤ 14078 :=
        ((Nat.cast_le (α := ℝ)).mpr (by omega : 54000 - (tt (bk (L * 1) (p 0)) + tt (bk (L * 1) (p 1)) + tt (bk (L * 1) (p 2))) ≤ 14078)).trans_eq (by norm_num)
      have hC : Cn j p := by
        refine ⟨?_, fun i hi => ?_⟩
        · have := (bk_spec hR (hp j)).1
          rw [hj', mul_one, show (((47 : Fin 48) : ℕ) : ℝ) = 47 by norm_num] at this
          exact_mod_cast this
        · have := (bk_spec hR (hp i)).2
          rw [t0 i hi, mul_one] at this
          have h5 : 96 * (dz (p i) : ℝ) ≤ L := by simpa using this
          exact_mod_cast h5
      have h2 := near hw hA (h3.trans (by linarith : _ ≤ (2347 / 10000 : ℝ))) (r := 4845 / 10000) (by positivity) (by norm_num)
      have h6 := single_le_sum (fun j (_ : j ∈ (univ : Finset (Fin 3))) => z2 j) (mem_univ j)
      rw [if_pos hC] at h6
      linarith
  · have := pt one_pos le_rfl hp 54000 hA hW
    rw [Fw]; linarith

/-- **The second lattice sum.** -/
theorem high_sum (hL : 100000 ≤ L) :
    ∑ p ∈ univ.filter (fun p : Tor 3 L => 0 < Aw (9 / 10) p ∧ 0 < wt2 p), Fw (9 / 10) p ≤ 92 / 1000 * (L : ℝ) ^ 3 := by
  have e : (9 / 10 : ℝ) = 1 ^ 2 * ((54000 : ℕ) / 60000) := by push_cast; norm_num
  rw [e]
  have hR : (100000 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hR0 : (0 : ℝ) < L * 1 := by linarith
  have h1 : ∑ p ∈ univ.filter (fun p : Tor 3 L => 0 < Aw (1 ^ 2 * ((54000 : ℕ) / 60000)) p ∧ 0 < wt2 p), Fw (1 ^ 2 * ((54000 : ℕ) / 60000)) p
      ≤ ∑ p : Tor 3 L, (1 ^ 2 * ((gb 54000 fun j => bk (L * 1) (p j) : ℕ) : ℝ) / 600000000
      + (if ∀ j, 96 * (dz (p j) : ℝ) ≤ L * 1 then 9 / 10 * (9487 / 10000) * L / 2 * (1 / (mxd (p + p) : ℝ)) else 0)
      + ∑ j, if Cn j p then 2347 / 10000 * (4845 / 10000) * L / 2 * (1 / (mxd (p + p) : ℝ)) else 0) := by
    refine (sum_le_sum fun p hp => high_pt (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2).trans ?_
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => ?_
    refine add_nonneg (add_nonneg (by positivity) ?_) (sum_nonneg fun j _ => ?_) <;> split_ifs <;> positivity
  have hall : (univ.filter fun p : Tor 3 L => ∀ j, 2 * (dz (p j) : ℝ) ≤ L * 1) = univ :=
    filter_true_of_mem fun p _ j => by rw [mul_one]; exact_mod_cast rd_le (p j)
  have h2 := sum_blk (L := L) hR0 54000
  rw [hall] at h2
  have h3 : ((∑ b, gb 54000 b : ℕ) : ℝ) ≤ 5977839332397 := by exact_mod_cast (sum_gb 54000).le.trans cert_high
  have h4 := sum_zero (L := L) hR0 (by linarith)
  have h5 : ∑ p : Tor 3 L, (∑ j, if Cn j p then 2347 / 10000 * (4845 / 10000) * (L : ℝ) / 2 * (1 / (mxd (p + p) : ℝ)) else 0)
      ≤ 3 * (2347 / 10000 * (4845 / 10000) * (L : ℝ) / 2 * (13 * (L / 48) * (L / 48 + 1))) := by
    rw [sum_comm]
    have : ∀ j : Fin 3, ∑ p : Tor 3 L, (if Cn j p then 2347 / 10000 * (4845 / 10000) * (L : ℝ) / 2 * (1 / (mxd (p + p) : ℝ)) else 0)
        ≤ 2347 / 10000 * (4845 / 10000) * (L : ℝ) / 2 * (13 * (L / 48) * (L / 48 + 1)) := fun j => by
      rw [← sum_filter, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_corner hL j) (by positivity)
    refine (sum_le_sum fun j _ => this j).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← mul_sum] at h1
  have h6 : ∑ p : Tor 3 L, 1 ^ 2 * ((gb 54000 fun j => bk (L * 1) (p j) : ℕ) : ℝ) / 600000000
      = 1 / 600000000 * ∑ p : Tor 3 L, ((gb 54000 fun j => bk (L * 1) (p j) : ℕ) : ℝ) := by
    rw [mul_sum]; exact sum_congr rfl fun p _ => by ring
  rw [h6] at h1
  have h7 := num (R := L * 1) (S := 5977839332397 / 600000000) (C := 9 * 9487 / 200000) (by linarith) (by norm_num) (by norm_num)
  have h8 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) (by norm_num : (0 : ℝ) ≤ 1 / 600000000)
  have h9 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 9 / 10 * (9487 / 10000) * L / 2)
  have h11 : 13 * ((L : ℝ) / 48) * (L / 48 + 1) ≤ 57 / 10000 * (L : ℝ) ^ 2 := by nlinarith
  have h12 := mul_le_mul_of_nonneg_left h11 (by positivity : (0 : ℝ) ≤ 2347 / 10000 * (4845 / 10000) * (L : ℝ) / 2)
  have hL3 : 0 ≤ (L : ℝ) ^ 3 := by positivity
  rw [mul_one] at h7 h8 h9
  rw [mul_one] at h1
  nlinarith
end BoseHubbard
