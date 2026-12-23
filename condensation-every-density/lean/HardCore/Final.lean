/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import HardCore.Twist
import HardCore.Sums

/-!
# The bound for densities at most 1/2

`dual`: the sum rules, the weighted sum of the cubes and one lattice sum give a lower bound for `ga 0`. `poly_*`: the inequalities in one or two real
variables. `low_bound` (`ρ ≤ 2/5`) and `high_bound` (`2/5 ≤ ρ ≤ 1/2`): `V⁻¹ ga 0 ≥ (1/100) ρ (1 - ρ)`.
-/

namespace BoseHubbard
open Finset

variable {L : ℕ} [NeZero L] {hL : 3 ≤ L} {N : ℕ} (hN : N ≤ Fintype.card (Tor 3 L)) {ψ : Hc (Tor 3 L)} (h : (xy hL).GS N ψ)

/-- The tangent inequality for one mode. -/
theorem mode_le {A w a μ : ℝ} (hA : 0 < A) (hw : 0 < w) (ha : 0 ≤ a) (hμ : 0 < μ) :
    A * a ≤ 1 / (3 * μ ^ 2) * (w * a ^ 3) + 2 / 3 * μ * (A * Real.sqrt (A / w)) := by
  have hr := Real.sqrt_nonneg (A / w)
  have h1 : A = w * Real.sqrt (A / w) ^ 2 := by rw [Real.sq_sqrt (by positivity)]; field_simp
  generalize Real.sqrt (A / w) = r at *
  subst h1
  have h2 : 0 ≤ w * ((a - μ * r) ^ 2 * (a + 2 * (μ * r))) := by positivity
  have h3 : 1 / (3 * μ ^ 2) * (w * a ^ 3) + 2 / 3 * μ * (w * r ^ 2 * r) - w * r ^ 2 * a
      = 1 / (3 * μ ^ 2) * (w * ((a - μ * r) ^ 2 * (a + 2 * (μ * r)))) := by field_simp; ring
  have h4 : 0 ≤ 1 / (3 * μ ^ 2) * (w * ((a - μ * r) ^ 2 * (a + 2 * (μ * r)))) := by positivity
  linarith

theorem Aw_Cs (η : ℝ) (p : Tor 3 L) : Aw η p = η - 1 + Cs p / 3 := rfl
theorem wt2_ws (p : Tor 3 L) : wt2 p = ws p := rfl

/-! ### The zeros of `w` -/
theorem wt2_zero {p : Tor 3 L} (hw : ¬ 0 < wt2 p) (j : Fin 3) : p j + p j = 0 := by
  have h0 : wt2 p = 0 := le_antisymm (not_lt.mp hw) (sum_nonneg fun _ _ => sq_nonneg _)
  rw [wt2_dbl] at h0
  by_contra hj
  have := eps_pos (q := p + p) fun h => hj (congrFun h j)
  linarith
theorem Aw_corner {η : ℝ} {p : Tor 3 L} (hw : ¬ 0 < wt2 p) (hp : p ≠ 0) : Aw η p ≤ η - 2 / 3 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hp
  have h1 := wt2_zero hw j
  have h2 : chr p (ev j) * chr p (ev j) = 1 := by
    rw [chr_ev, ← AddChar.map_add_eq_mul, h1, AddChar.map_zero_eq_one]
  have h3 : chr p (ev j) ≠ 1 := fun h3 => by
    rw [chr_ev, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := L))] at h3
    exact hj (ZMod.injective_stdAddChar h3)
  have h4 : chr p (ev j) = -1 := (mul_self_eq_one_iff.mp h2).resolve_left h3
  have h6 := sum_re_le p j
  rw [h4] at h6
  rw [Aw]; norm_num at h6; linarith
theorem card_zeros : #(univ.filter fun p : Tor 3 L => ¬ 0 < wt2 p) ≤ 8 := by
  have h1 : #(univ.filter fun k : ZMod L => k + k = 0) ≤ 2 := by
    refine (card_le_card_of_injOn ZMod.val (t := {0, L / 2}) (fun k hk => ?_) (ZMod.val_injective L).injOn).trans card_le_two
    have h2 := congrArg ZMod.val (mem_filter.mp (mem_coe.mp hk)).2
    have hk' := k.val_lt
    rw [val_dbl, ZMod.val_zero] at h2
    rw [mem_coe, mem_insert, mem_singleton]
    split_ifs at h2 <;> omega
  have h2 : (univ.filter fun p : Tor 3 L => ¬ 0 < wt2 p) ⊆ Fintype.piFinset fun _ : Fin 3 => univ.filter fun k : ZMod L => k + k = 0 := fun p hp => by
    rw [Fintype.mem_piFinset]; exact fun j => mem_filter.mpr ⟨mem_univ _, wt2_zero (mem_filter.mp hp).2 j⟩
  refine (card_le_card h2).trans ?_
  rw [Fintype.card_piFinset_const]
  exact Nat.pow_le_pow_left h1 3

include hN h in
/-- **The dual inequality.** -/
theorem dual (h1 : 1 ≤ N) (h2 : 2 * N ≤ Fintype.card (Tor 3 L)) {η μ Mb Jb κ : ℝ} (hμ : 0 < μ) (hM : 0 < Mb)
    (hJ : ∑ p ∈ univ.filter (fun p : Tor 3 L => 0 < Aw η p ∧ 0 < wt2 p), Fw η p ≤ Jb * Vol 3 L)
    (hS : ∀ p : Tor 3 L, 0 < Aw η p → 0 ≤ Cs p ∧ 12 * Gb ψ - 2 * Cs p * ((1 - 2 * (N / Vol 3 L)) ^ 2 - 4 * Gb ψ ^ 2)
      + 6 * (1 - 2 * (N / Vol 3 L)) * (Gb ψ / (N / Vol 3 L)) ≤ Mb)
    (hκ : ∑ p ∈ univ.filter (fun p : Tor 3 L => 0 < Aw η p ∧ ¬ 0 < wt2 p), Aw η p ≤ κ) :
    (η - 1) * (N / Vol 3 L) + Gb ψ ≤ κ * (ga ψ 0 / Vol 3 L) + (Gb ψ * Mb / (4 * μ ^ 2) + 2 / 3 * μ * Jb) := by
  have hV := Vol_pos (d := 3) (L := L)
  have m := master hN h h1 h2 (univ.filter fun p : Tor 3 L => 0 < Aw η p ∧ 0 < wt2 p) hM fun p hp => hS p (mem_filter.mp hp).2.1
  have e1 : ∑ p, Aw η p * ga ψ p = (η - 1) * N + Vol 3 L * Gb ψ := by
    have : ∀ p, Aw η p * ga ψ p = (η - 1) * ga ψ p + 1 / 3 * (ga ψ p * Cs p) := fun p => by rw [Aw_Cs]; ring
    simp only [this]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_ga hN h, sum_ga_Cs hN h]; ring
  have e2 : ∑ p, Aw η p * ga ψ p ≤ ∑ p ∈ univ.filter (fun p : Tor 3 L => 0 < Aw η p), Aw η p * ga ψ p := by
    rw [← sum_filter_add_sum_filter_not univ fun p : Tor 3 L => 0 < Aw η p]
    have : ∑ p ∈ univ.filter (fun p : Tor 3 L => ¬ 0 < Aw η p), Aw η p * ga ψ p ≤ 0 :=
      sum_nonpos fun p hp => mul_nonpos_of_nonpos_of_nonneg (not_lt.mp (mem_filter.mp hp).2) (ga_nonneg p)
    linarith
  have e3 : ∑ p ∈ univ.filter (fun p : Tor 3 L => 0 < Aw η p), Aw η p * ga ψ p
      = ∑ p ∈ univ.filter (fun p : Tor 3 L => 0 < Aw η p ∧ 0 < wt2 p), Aw η p * ga ψ p
        + ∑ p ∈ univ.filter (fun p : Tor 3 L => 0 < Aw η p ∧ ¬ 0 < wt2 p), Aw η p * ga ψ p := by
    rw [← sum_filter_add_sum_filter_not (univ.filter fun p : Tor 3 L => 0 < Aw η p) fun p => 0 < wt2 p, filter_filter, filter_filter]
  have e4 : ∑ p ∈ univ.filter (fun p : Tor 3 L => 0 < Aw η p ∧ ¬ 0 < wt2 p), Aw η p * ga ψ p ≤ κ * ga ψ 0 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hκ (ga_nonneg 0))
    rw [sum_mul]
    exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (ga_le hN h p) (mem_filter.mp hp).2.1.le
  have e5 : ∑ p ∈ univ.filter (fun p : Tor 3 L => 0 < Aw η p ∧ 0 < wt2 p), Aw η p * ga ψ p
      ≤ 1 / (3 * μ ^ 2) * (3 / 4 * Mb * (Vol 3 L * Gb ψ)) + 2 / 3 * μ * (Jb * Vol 3 L) := by
    refine (sum_le_sum fun p hp => mode_le (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2 (ga_nonneg (ψ := ψ) p) hμ).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left m (by positivity)) (mul_le_mul_of_nonneg_left hJ (by positivity))
  have e6 : (η - 1) * N + Vol 3 L * Gb ψ ≤ κ * ga ψ 0 + (1 / (3 * μ ^ 2) * (3 / 4 * Mb * (Vol 3 L * Gb ψ)) + 2 / 3 * μ * (Jb * Vol 3 L)) := by
    rw [← e1]; linarith
  have e7 := div_le_div_of_nonneg_right e6 hV.le
  have e8 : ((η - 1) * N + Vol 3 L * Gb ψ) / Vol 3 L = (η - 1) * (N / Vol 3 L) + Gb ψ := by field_simp
  have e9 : (κ * ga ψ 0 + (1 / (3 * μ ^ 2) * (3 / 4 * Mb * (Vol 3 L * Gb ψ)) + 2 / 3 * μ * (Jb * Vol 3 L))) / Vol 3 L
      = κ * (ga ψ 0 / Vol 3 L) + (Gb ψ * Mb / (4 * μ ^ 2) + 2 / 3 * μ * Jb) := by field_simp
  rwa [e8, e9] at e7

/-! ### Inequalities in real variables
`r = ρ`, `g = G/ρ ∈ [1 - ρ, 1]`. -/

theorem poly_A {r g : ℝ} (h1 : 2 / 7 ≤ r) (h2 : r ≤ 2 / 5) (h3 : 1 - r ≤ g) (h4 : g ≤ 1) :
    1 / 150 * (r * (1 - r)) + (g * r * (12 * (g * r) + 24 * (g * r) ^ 2 - 2 * (1 - 2 * r) ^ 2 + 6 * (1 - 2 * r) * g) / 36 + 7 / 100)
      ≤ -(1 / 3) * r + g * r := by
  have a1 : 0 ≤ r * (g - (1 - r)) := mul_nonneg (by linarith) (by linarith)
  have a2 : 12 * r * (g + (1 - r)) + 24 * r ^ 2 * (g ^ 2 + g * (1 - r) + (1 - r) ^ 2) + 6 * (1 - 2 * r) * (g + (1 - r)) - 2 * (1 - 2 * r) ^ 2 ≤ 36 := by
    have b1 : g ^ 2 + g * (1 - r) + (1 - r) ^ 2 ≤ 3 := by nlinarith
    have b2 : r ^ 2 ≤ 4 / 25 := by nlinarith
    have b3 : 24 * r ^ 2 * (g ^ 2 + g * (1 - r) + (1 - r) ^ 2) ≤ 24 * r ^ 2 * 3 := mul_le_mul_of_nonneg_left b1 (by positivity)
    have b4 : 12 * r * (g + (1 - r)) ≤ 12 * r * 2 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have b5 : 6 * (1 - 2 * r) * (g + (1 - r)) ≤ 6 * (1 - 2 * r) * 2 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith [sq_nonneg (1 - 2 * r)]
  have a3 := mul_le_mul_of_nonneg_left a2 a1
  have q : 1 / 150 * (r * (1 - r)) + ((1 - r) * r * (12 * ((1 - r) * r) + 24 * ((1 - r) * r) ^ 2 - 2 * (1 - 2 * r) ^ 2 + 6 * (1 - 2 * r) * (1 - r)) / 36 + 7 / 100)
      ≤ -(1 / 3) * r + (1 - r) * r := by
    obtain ⟨u, rfl⟩ : ∃ u, r = 2 / 5 - u := ⟨2 / 5 - r, by ring⟩
    have u0 : 0 ≤ u := by linarith
    have u1 : u ≤ 4 / 35 := by linarith
    have c1 : 0 ≤ 1479 / 10000 - 7218 / 10000 * u - 109 / 1000 * u ^ 2 - 623 / 1000 * u ^ 3 := by nlinarith [mul_nonneg u0 u0, mul_nonneg (mul_nonneg u0 u0) u0]
    have c2 := mul_nonneg u0 c1
    have c3 : 0 ≤ u ^ 5 := by positivity
    have c4 : 0 ≤ u ^ 6 := by positivity
    have c5 : 0 ≤ u ^ 2 := by positivity
    have c6 : 0 ≤ u ^ 3 := by positivity
    have c7 : 0 ≤ u ^ 4 := by positivity
    nlinarith
  linarith

theorem poly_B {r g s : ℝ} (h0 : 0 < s) (hs : s ≤ 1) (h1 : r = 2 / 7 * s ^ 2) (h3 : 1 - r ≤ g) (h4 : g ≤ 1) :
    7 / 300 * (r * (r * (1 - r))) + (g * r * (12 * (g * r) + 24 * (g * r) ^ 2 - 6 * (1 - 2 / 3 * s ^ 2) * (1 - 2 * r) ^ 2 + 6 * (1 - 2 * r) * g) / 36 + 7 / 100 * s ^ 5)
      ≤ (2 / 3 * s ^ 2 - 1) * r + g * r := by
  have hr : 0 < r := by rw [h1]; positivity
  have h2 : r ≤ 2 / 7 := by rw [h1]; nlinarith
  have e1 : s ^ 2 = 7 / 2 * r := by rw [h1]; ring
  have e2 : s ^ 5 = 49 / 4 * r ^ 2 * s := by rw [show s ^ 5 = (s ^ 2) ^ 2 * s by ring, e1]; ring
  rw [e2, e1]
  have a1 : 0 ≤ r * (g - (1 - r)) := mul_nonneg hr.le (by linarith)
  have hz : (1 - 2 * r) ^ 2 ≤ 1 := by nlinarith
  have a2 : 12 * r * (g + (1 - r)) + 24 * r ^ 2 * (g ^ 2 + g * (1 - r) + (1 - r) ^ 2) + 6 * (1 - 2 * r) * (g + (1 - r))
      - 6 * (1 - 2 / 3 * (7 / 2 * r)) * (1 - 2 * r) ^ 2 ≤ 36 := by
    have b1 : g ^ 2 + g * (1 - r) + (1 - r) ^ 2 ≤ 3 := by nlinarith
    have b2 : r ^ 2 ≤ 4 / 49 := by nlinarith
    have b3 : 24 * r ^ 2 * (g ^ 2 + g * (1 - r) + (1 - r) ^ 2) ≤ 24 * r ^ 2 * 3 := mul_le_mul_of_nonneg_left b1 (by positivity)
    have b4 : 12 * r * (g + (1 - r)) ≤ 12 * r * 2 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have b5 : 6 * (1 - 2 * r) * (g + (1 - r)) ≤ 6 * (1 - 2 * r) * 2 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have b6 : 0 ≤ 6 * (1 - 2 / 3 * (7 / 2 * r)) * (1 - 2 * r) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    nlinarith
  have a3 := mul_le_mul_of_nonneg_left a2 a1
  have q : 0 ≤ 4 / 3 - (12 * (1 - r) ^ 2 + 24 * (1 - r) ^ 3 * r + 6 * (1 - 2 * r) * (1 - r) + 14 * (1 - 2 * r) ^ 2 * (1 - r)) / 36
      - 7 / 100 * (49 / 4) * s - 7 / 300 * (1 - r) := by
    have b1 : 12 * (1 - r) ^ 2 + 24 * (1 - r) ^ 3 * r + 6 * (1 - 2 * r) * (1 - r) + 14 * (1 - 2 * r) ^ 2 * (1 - r) ≤ 32 - 68 * r := by
      have c1 : 0 ≤ r * (20 - 64 * r - 16 * r ^ 2) := mul_nonneg hr.le (by nlinarith)
      have c2 : 0 ≤ r ^ 4 := by positivity
      nlinarith
    have b2 : r = 2 / 7 * s ^ 2 := h1
    nlinarith [sq_nonneg (s - 79 / 100)]
  have q2 := mul_nonneg (mul_nonneg hr.le hr.le) q
  nlinarith

theorem poly_C {r g : ℝ} (h1 : 2 / 5 ≤ r) (h2 : r ≤ 1 / 2) (h3 : 1 - r ≤ g) (h5 : g * r ≤ 3 / 10) :
    38 / 1500 * (r * (1 - r)) + (g * r * (12 * (g * r) + 24 * (g * r) ^ 2 - 6 * (1 - 2 * r) ^ 2 + 6 * (1 - 2 * r) * g) / (4 * (21 / 10) ^ 2)
      + 2 / 3 * (21 / 10) * (92 / 1000)) ≤ (9 / 10 - 1) * r + g * r := by
  have g1 : g ≤ 3 / 4 := by nlinarith
  have a1 : 0 ≤ r * (g - (1 - r)) := mul_nonneg (by linarith) (by linarith)
  have a2 : 12 * r * (g + (1 - r)) + 24 * r ^ 2 * (g ^ 2 + g * (1 - r) + (1 - r) ^ 2) + 6 * (1 - 2 * r) * (g + (1 - r)) - 6 * (1 - 2 * r) ^ 2
      ≤ 4 * (21 / 10) ^ 2 := by
    have b0 : r * (1 - r) ≤ 1 / 4 := by nlinarith [sq_nonneg (r - 1 / 2)]
    have b7 : 0 ≤ r * (1 - r) := mul_nonneg (by linarith) (by linarith)
    have b8 : 0 ≤ g * r := mul_nonneg (by linarith) (by linarith)
    have b1 : (g * r) ^ 2 + (g * r) * (r * (1 - r)) + (r * (1 - r)) ^ 2 ≤ 23 / 100 := by nlinarith
    have b5 : (1 - 2 * r) * (g + (1 - r)) ≤ (1 - 2 * r) * (27 / 20) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith [sq_nonneg (1 - 2 * r)]
  have a3 := mul_le_mul_of_nonneg_left a2 a1
  have q : 38 / 1500 * (r * (1 - r)) + ((1 - r) * r * (12 * ((1 - r) * r) + 24 * ((1 - r) * r) ^ 2 - 6 * (1 - 2 * r) ^ 2 + 6 * (1 - 2 * r) * (1 - r)) / (4 * (21 / 10) ^ 2)
      + 2 / 3 * (21 / 10) * (92 / 1000)) ≤ (9 / 10 - 1) * r + (1 - r) * r := by
    obtain ⟨u, rfl⟩ : ∃ u, r = 2 / 5 + u := ⟨r - 2 / 5, by ring⟩
    have u0 : 0 ≤ u := by linarith
    have u1 : u ≤ 1 / 10 := by linarith
    have c1 : 0 ≤ u * (2614 / 100000 - 2482 / 10000 * u) := mul_nonneg u0 (by linarith)
    have c2 : 0 ≤ u ^ 3 * (585 / 1000 - 2178 / 1000 * u - 817 / 1000 * u ^ 2) := mul_nonneg (by positivity) (by nlinarith)
    have c4 : 0 ≤ u ^ 6 := by positivity
    have c5 : 0 ≤ u ^ 2 := by positivity
    have c6 : 0 ≤ u ^ 3 := by positivity
    have c7 : 0 ≤ u ^ 4 := by positivity
    have c8 : 0 ≤ u ^ 5 := by positivity
    norm_num
    nlinarith
  norm_num at a3 q ⊢
  linarith

theorem poly_D {r g : ℝ} (h1 : 2 / 5 ≤ r) (h2 : r ≤ 1 / 2) (h3 : 1 - r ≤ g) (h4 : g ≤ 1) (h5 : 3 / 10 ≤ g * r) :
    38 / 1500 * (r * (1 - r)) + (g * r * (12 * (g * r) + 24 * (g * r) ^ 2 - 6 * (1 - 2 * r) ^ 2 + 6 * (1 - 2 * r) * g) / (4 * 3 ^ 2)
      + 2 / 3 * 3 * (92 / 1000)) ≤ (9 / 10 - 1) * r + g * r := by
  have b0 : r * (1 - r) ≤ 1 / 4 := by nlinarith [sq_nonneg (r - 1 / 2)]
  have b1 : (1 - 2 * r) * g - (1 - 2 * r) ^ 2 ≤ 4 / 25 := by nlinarith
  have hx : g * r ≤ 1 / 2 := by nlinarith
  generalize hG : g * r = G at *
  have b2 := mul_le_mul_of_nonneg_left b1 (by linarith : 0 ≤ 6 * G)
  have b3 : 0 ≤ (G - 3 / 10) * (1 / 2 - G) := mul_nonneg (by linarith) (by linarith)
  have b4 := mul_nonneg b3 (by linarith : 0 ≤ G)
  nlinarith

/-! ### The two regions -/
include hN h in
theorem low_bound (h1 : 1 ≤ N) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hR : 100000 ≤ L * s)
    (hr : N / Vol 3 L = 2 / 7 * s ^ 2 ∨ s = 1 ∧ 2 / 7 ≤ N / Vol 3 L ∧ N / Vol 3 L ≤ 2 / 5) :
    1 / 100 * (N / Vol 3 L * (1 - N / Vol 3 L)) ≤ ga ψ 0 / Vol 3 L := by
  have hV := Vol_pos (d := 3) (L := L)
  have hρ : 0 < N / Vol 3 L := div_pos (by exact_mod_cast h1) hV
  have hρ2 : N / Vol 3 L ≤ 2 / 5 := by
    rcases hr with e | e
    · rw [e]; nlinarith
    · exact e.2.2
  have hN2 : 2 * N ≤ Fintype.card (Tor 3 L) := by
    have : 2 * (N : ℝ) ≤ Vol 3 L := by rw [div_le_iff₀ hV] at hρ2; linarith
    rw [Vol] at this; exact_mod_cast this
  have hG1 := G_ge hN h h1 (by omega)
  have hG2 : Gb ψ ≤ N / Vol 3 L := by
    have e1 := sum_ga_Cs hN h
    have e2 : ∑ p, ga ψ p * Cs p ≤ ∑ p, ga ψ p * 3 := sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (by
      rw [Cs, Fin.sum_univ_three]; linarith [re_le p (ev 0), re_le p (ev 1), re_le p (ev 2)]) (ga_nonneg p)
    rw [← sum_mul, sum_ga hN h, e1] at e2
    rw [le_div_iff₀ hV]; linarith
  set ρ := (N : ℝ) / Vol 3 L with hρd
  obtain ⟨g, hg⟩ : ∃ g, Gb ψ = g * ρ := ⟨Gb ψ / ρ, by field_simp⟩
  have g1 : 1 - ρ ≤ g := by rw [hg, mul_comm] at hG1; exact le_of_mul_le_mul_right hG1 hρ
  have g2 : g ≤ 1 := by rw [hg] at hG2; nlinarith
  have hG0 : 0 < Gb ψ := by rw [hg]; exact mul_pos (by linarith) hρ
  have hη : (2 / 3 * s ^ 2 : ℝ) ≤ 2 / 3 := by nlinarith
  have hzz : 0 ≤ 1 - 2 * ρ := by linarith
  have hz1 : (1 - 2 * ρ) ^ 2 ≤ g * (1 - 2 * ρ) := by nlinarith
  have hMpos : 0 < 12 * Gb ψ + 24 * Gb ψ ^ 2 - 6 * (1 - 2 / 3 * s ^ 2) * (1 - 2 * ρ) ^ 2 + 6 * (1 - 2 * ρ) * g := by
    have : (1 - 2 / 3 * s ^ 2) * (1 - 2 * ρ) ^ 2 ≤ 1 * (1 - 2 * ρ) ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg s]) (sq_nonneg _)
    nlinarith [sq_nonneg (Gb ψ)]
  have d := dual hN h h1 hN2 (η := 2 / 3 * s ^ 2) (μ := 3) (Jb := 35 / 1000 * s ^ 5) (κ := 2 / 3 * s ^ 2) (by norm_num) hMpos
    (by rw [Vol_eq]; exact low_sum hs hs1 hR) (fun p hp => by
      rw [Aw_Cs] at hp
      have c1 : 3 * (1 - 2 / 3 * s ^ 2) ≤ Cs p := by linarith
      have c2 : Cs p ≤ 3 := by rw [Cs, Fin.sum_univ_three]; linarith [re_le p (ev 0), re_le p (ev 1), re_le p (ev 2)]
      refine ⟨by linarith, ?_⟩
      rw [← hρd, hg, mul_div_cancel_right₀ _ hρ.ne', ← hg]
      have c3 := mul_le_mul_of_nonneg_right c1 (sq_nonneg (1 - 2 * ρ))
      have c4 := mul_le_mul_of_nonneg_right c2 (sq_nonneg (Gb ψ))
      linarith) (by
      have : (univ.filter fun p : Tor 3 L => 0 < Aw (2 / 3 * s ^ 2) p ∧ ¬ 0 < wt2 p) ⊆ {0} := fun p hp => by
        obtain ⟨a1, a2⟩ := (mem_filter.mp hp).2
        by_contra hne
        have := Aw_corner (η := 2 / 3 * s ^ 2) a2 (by simpa using hne)
        linarith
      have e0 : Aw (2 / 3 * s ^ 2) (0 : Tor 3 L) = 2 / 3 * s ^ 2 := by rw [Aw]; simp [chr_zero]
      refine (sum_le_sum_of_subset_of_nonneg this fun p hp _ => ?_).trans (le_of_eq ?_)
      · rw [mem_singleton.mp hp, e0]; positivity
      · rw [sum_singleton, e0])
  rw [← hρd, hg] at d
  have hη0 : 0 < 2 / 3 * s ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hη0
  rcases hr with e | ⟨rfl, e, -⟩
  · have := poly_B hs hs1 e g1 g2
    have e3 : 2 / 3 * s ^ 2 * (1 / 100 * (ρ * (1 - ρ))) = 7 / 300 * (ρ * (ρ * (1 - ρ))) := by rw [show s ^ 2 = 7 / 2 * ρ by rw [e]; ring]; ring
    rw [e3]; norm_num at d this ⊢; linarith
  · have := poly_A e hρ2 g1 g2
    norm_num at d this ⊢; linarith

theorem Aw_zero (η : ℝ) : Aw η (0 : Tor 3 L) = η := by rw [Aw]; simp [chr_zero]

include hN h in
theorem high_bound (h1 : 1 ≤ N) (hL1 : 100000 ≤ L) (hr1 : 2 / 5 ≤ N / Vol 3 L) (hr2 : N / Vol 3 L ≤ 1 / 2) :
    1 / 100 * (N / Vol 3 L * (1 - N / Vol 3 L)) ≤ ga ψ 0 / Vol 3 L := by
  have hV := Vol_pos (d := 3) (L := L)
  have hN2 : 2 * N ≤ Fintype.card (Tor 3 L) := by
    have : 2 * (N : ℝ) ≤ Vol 3 L := by rw [div_le_iff₀ hV] at hr2; linarith
    rw [Vol] at this; exact_mod_cast this
  have hG1 := G_ge hN h h1 (by omega)
  have hG2 : Gb ψ ≤ N / Vol 3 L := by
    have e1 := sum_ga_Cs hN h
    have e2 : ∑ p, ga ψ p * Cs p ≤ ∑ p, ga ψ p * 3 := sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (by
      rw [Cs, Fin.sum_univ_three]; linarith [re_le p (ev 0), re_le p (ev 1), re_le p (ev 2)]) (ga_nonneg p)
    rw [← sum_mul, sum_ga hN h, e1] at e2
    rw [le_div_iff₀ hV]; linarith
  set ρ := (N : ℝ) / Vol 3 L with hρd
  have hρ : 0 < ρ := by linarith
  obtain ⟨g, hg⟩ : ∃ g, Gb ψ = g * ρ := ⟨Gb ψ / ρ, by field_simp⟩
  have g1 : 1 - ρ ≤ g := by rw [hg, mul_comm] at hG1; exact le_of_mul_le_mul_right hG1 hρ
  have g2 : g ≤ 1 := by rw [hg] at hG2; nlinarith
  have hG3 : 6 / 25 ≤ Gb ψ := by nlinarith
  have hzz : 0 ≤ 1 - 2 * ρ := by linarith
  have hz2 : (1 - 2 * ρ) ^ 2 ≤ 1 / 25 := by nlinarith
  have hz1 : (1 - 2 * ρ) ^ 2 ≤ (1 - 2 * ρ) * g := by nlinarith
  have hMpos : 0 < 12 * Gb ψ + 24 * Gb ψ ^ 2 - 6 * (1 - 2 * ρ) ^ 2 + 6 * (1 - 2 * ρ) * g := by nlinarith [sq_nonneg (Gb ψ)]
  have hκ : ∑ p ∈ univ.filter (fun p : Tor 3 L => 0 < Aw (9 / 10) p ∧ ¬ 0 < wt2 p), Aw (9 / 10) p ≤ 38 / 15 := by
    have a1 : ∑ p ∈ univ.filter (fun p : Tor 3 L => 0 < Aw (9 / 10) p ∧ ¬ 0 < wt2 p), Aw (9 / 10) p
        ≤ ∑ p ∈ univ.filter (fun p : Tor 3 L => ¬ 0 < wt2 p), (7 / 30 + if p = 0 then (2 / 3 : ℝ) else 0) := by
      refine (sum_le_sum fun p hp => ?_).trans (sum_le_sum_of_subset_of_nonneg (fun p hp => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.2⟩) fun p _ _ => ?_)
      · by_cases h0 : p = 0
        · rw [if_pos h0, h0, Aw_zero]; norm_num
        · rw [if_neg h0]; have := Aw_corner (η := 9 / 10) (mem_filter.mp hp).2.2 h0; linarith
      · split_ifs <;> norm_num
    have a2 : ∑ p ∈ univ.filter (fun p : Tor 3 L => ¬ 0 < wt2 p), (if p = 0 then (2 / 3 : ℝ) else 0) ≤ 2 / 3 := by
      rw [sum_ite_eq']; split_ifs <;> norm_num
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at a1
    have a3 : ((#(univ.filter fun p : Tor 3 L => ¬ 0 < wt2 p) : ℕ) : ℝ) ≤ 8 := by exact_mod_cast card_zeros
    linarith
  have hS : ∀ p : Tor 3 L, 0 < Aw (9 / 10) p → 0 ≤ Cs p ∧ 12 * Gb ψ - 2 * Cs p * ((1 - 2 * ρ) ^ 2 - 4 * Gb ψ ^ 2)
      + 6 * (1 - 2 * ρ) * (Gb ψ / ρ) ≤ 12 * Gb ψ + 24 * Gb ψ ^ 2 - 6 * (1 - 2 * ρ) ^ 2 + 6 * (1 - 2 * ρ) * g := fun p hp => by
    rw [Aw_Cs] at hp
    have c2 : Cs p ≤ 3 := by rw [Cs, Fin.sum_univ_three]; linarith [re_le p (ev 0), re_le p (ev 1), re_le p (ev 2)]
    refine ⟨by linarith, ?_⟩
    rw [hg, mul_div_cancel_right₀ _ hρ.ne', ← hg]
    have c3 : 0 ≤ (3 - Cs p) * (4 * Gb ψ ^ 2 - (1 - 2 * ρ) ^ 2) := mul_nonneg (by linarith) (by nlinarith)
    linarith
  have hJ : ∑ p ∈ univ.filter (fun p : Tor 3 L => 0 < Aw (9 / 10) p ∧ 0 < wt2 p), Fw (9 / 10) p ≤ 92 / 1000 * Vol 3 L := by
    rw [Vol_eq]; exact high_sum hL1
  rcases le_total (g * ρ) (3 / 10) with hG | hG
  · have d := dual hN h h1 hN2 (μ := 21 / 10) (by norm_num) hMpos hJ hS hκ
    have := poly_C hr1 hr2 g1 hG
    rw [← hρd, hg] at d
    norm_num at d this ⊢; linarith
  · have d := dual hN h h1 hN2 (μ := 3) (by norm_num) hMpos hJ hS hκ
    have := poly_D hr1 hr2 g1 g2 hG
    rw [← hρd, hg] at d
    norm_num at d this ⊢; linarith

include hN h in
/-- **Densities at most 1/2.** -/
theorem half_bound (h1 : 1 ≤ N) (hr : N / Vol 3 L ≤ 1 / 2) (hR : 10 ^ 10 ≤ (L : ℝ) ^ 2 * (N / Vol 3 L)) :
    1 / 100 * (N / Vol 3 L * (1 - N / Vol 3 L)) ≤ ga ψ 0 / Vol 3 L := by
  have hV := Vol_pos (d := 3) (L := L)
  have hρ : 0 < N / Vol 3 L := div_pos (by exact_mod_cast h1) hV
  have hL0 : (0 : ℝ) < L := Lpos
  have hL1 : (100000 : ℝ) ≤ L := by
    by_contra hc
    push Not at hc
    have : (L : ℝ) ^ 2 < 100000 ^ 2 := pow_lt_pow_left₀ hc hL0.le (by norm_num)
    nlinarith
  rcases le_total (N / Vol 3 L) (2 / 5) with h2 | h2
  · rcases le_total (N / Vol 3 L) (2 / 7) with h3 | h3
    · have e1 : Real.sqrt (7 / 2 * (N / Vol 3 L)) ^ 2 = 7 / 2 * (N / Vol 3 L) := Real.sq_sqrt (by positivity)
      have e0 : 0 < Real.sqrt (7 / 2 * (N / Vol 3 L)) := Real.sqrt_pos.mpr (by positivity)
      refine low_bound hN h h1 e0 (Real.sqrt_le_one.mpr (by linarith)) ?_ (Or.inl (by rw [e1]; ring))
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, e1]; nlinarith
    · exact low_bound hN h h1 one_pos le_rfl (by linarith) (Or.inr ⟨rfl, h3, h2⟩)
  · exact high_bound hN h h1 (by exact_mod_cast hL1) h2 hr
end BoseHubbard
