/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYTwist.Series

/-!
# Lattice sums on the two-dimensional torus of side `L = 2h`

`yt i j = ((cos + cos)/2)²`, `ee i j` = the eigenvalue `4 - 2cos - 2cos` of the Laplacian, `1 - yt = ee (8 - ee)/16`.
`momy`: `∑ ytⁿ = L² b_n²` for `n < h` (closed walks).  `sumT`: `∑ T_K(yt) ≤ 1.3941 L² + 1200 L`, `K = L²`.  `sum_s1`, `sum_s3`: lower bounds of `∑ s T`, `∑ s³ T`.
`sum_z`: `∑ yt^K T ≤ 5 L`.  `sum_sing`: `∑ ee^{-3/2} ≤ (49/64) L³` without the momentum `0`.
-/

open Finset

namespace XYT
open Potts.LS (c1 ep1 dz)

variable {h : ℕ} [NeZero h]

noncomputable def yt (i j : ZMod (2 * h)) : ℝ := ((c1 i + c1 j) / 4) ^ 2
noncomputable def ee (i j : ZMod (2 * h)) : ℝ := ep1 i + ep1 j

theorem c1_abs (k : ZMod (2 * h)) : |c1 k| ≤ 2 := by
  unfold c1; rw [abs_mul, abs_two]; linarith [Real.abs_cos_le_one (2 * Real.pi * k.val / ((2 * h : ℕ) : ℝ))]
theorem yt_nonneg (i j : ZMod (2 * h)) : 0 ≤ yt i j := sq_nonneg _
theorem yt_le (i j : ZMod (2 * h)) : yt i j ≤ 1 := by
  obtain ⟨a, b⟩ := abs_le.1 (c1_abs i); obtain ⟨c, d⟩ := abs_le.1 (c1_abs j)
  unfold yt; nlinarith
theorem ee_c1 (i j : ZMod (2 * h)) : ee i j = 4 - (c1 i + c1 j) := by unfold ee; rw [Potts.LS.ep1_c1, Potts.LS.ep1_c1]; ring
theorem one_sub_yt (i j : ZMod (2 * h)) : 1 - yt i j = ee i j * (8 - ee i j) / 16 := by rw [ee_c1, yt]; ring
theorem ee_range (i j : ZMod (2 * h)) : 0 ≤ ee i j ∧ ee i j ≤ 8 := by
  obtain ⟨a, b⟩ := abs_le.1 (c1_abs i); obtain ⟨c, d⟩ := abs_le.1 (c1_abs j)
  rw [ee_c1]; constructor <;> linarith
theorem yt_shift (i j : ZMod (2 * h)) : yt (i + (h : ZMod (2 * h))) (j + (h : ZMod (2 * h))) = yt i j := by
  unfold yt; rw [Potts.LS.c1_half, Potts.LS.c1_half]; ring
theorem ee_shift (i j : ZMod (2 * h)) : ee (i + (h : ZMod (2 * h))) (j + (h : ZMod (2 * h))) = 8 - ee i j := by
  rw [ee_c1, ee_c1, Potts.LS.c1_half, Potts.LS.c1_half]; ring
theorem shift_sum (F : ZMod (2 * h) → ZMod (2 * h) → ℝ) : ∑ i, ∑ j, F (i + (h : ZMod (2 * h))) (j + (h : ZMod (2 * h))) = ∑ i, ∑ j, F i j := by
  rw [← Equiv.sum_comp (Equiv.addRight (h : ZMod (2 * h))) fun i => ∑ j, F i j]
  exact sum_congr rfl fun i _ => Equiv.sum_comp (Equiv.addRight (h : ZMod (2 * h))) fun j => F (i + (h : ZMod (2 * h))) j
theorem swap3 (s : Finset ℕ) (F : ZMod (2 * h) → ZMod (2 * h) → ℕ → ℝ) : ∑ i, ∑ j, ∑ n ∈ s, F i j n = ∑ n ∈ s, ∑ i, ∑ j, F i j n :=
  (sum_congr rfl fun _ _ => sum_comm).trans sum_comm

theorem momy {n : ℕ} (hn : n < h) : ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), yt i j ^ n = ((2 * h : ℕ) : ℝ) ^ 2 * bb n ^ 2 := by
  have h1 := Potts.LS.mom2 (L := 2 * h) (j := 2 * n) (by omega)
  rw [Potts.LS.wm_two] at h1
  have e : ∀ i j : ZMod (2 * h), yt i j ^ n = (c1 i + c1 j) ^ (2 * n) / 16 ^ n := fun i j => by
    unfold yt; rw [← pow_mul, div_pow, pow_mul 4 2 n]; norm_num
  simp only [e, ← sum_div]
  rw [h1, bb, div_pow, ← pow_mul, mul_comm n 2, pow_mul 4 2 n, mul_div_assoc]; norm_num

theorem latery {n : ℕ} (hn : 260 ≤ n) : ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), yt i j ^ n ≤ 2 * (1 + 40331 / 100000 * (((2 * h : ℕ) : ℝ) / √(n : ℝ))) ^ 2 := by
  have hnr : (260 : ℝ) ≤ n := by exact_mod_cast hn
  set t : ℝ := (n : ℝ) / 2 with ht
  have key : ∀ x : ℝ, 0 ≤ 1 - x / 4 → ((1 - x / 4) ^ 2) ^ n ≤ Real.exp (-t * x) := fun x hx => by
    have h2 : 1 - x / 4 ≤ Real.exp (-(x / 4)) := Real.one_sub_le_exp_neg _
    rw [← pow_mul]
    refine (pow_le_pow_left₀ hx h2 _).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]; congr 1; rw [ht]; push_cast; ring
  have h1 : ∀ i j : ZMod (2 * h), yt i j ^ n ≤ Real.exp (-t * ee i j) + Real.exp (-t * (8 - ee i j)) := fun i j => by
    have hy : yt i j = (1 - ee i j / 4) ^ 2 := by rw [ee_c1, yt]; ring
    rcases le_total 0 (1 - ee i j / 4) with hx | hx
    · rw [hy]; exact (key _ hx).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · have hy' : yt i j = (1 - (8 - ee i j) / 4) ^ 2 := by rw [hy]; ring
      rw [hy']; exact (key _ (by linarith)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h1 i j).trans ?_
  simp only [sum_add_distrib]
  have h2 : ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), Real.exp (-t * (8 - ee i j)) = ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), Real.exp (-t * ee i j) := by
    rw [← shift_sum fun i j => Real.exp (-t * ee i j)]; simp only [ee_shift]
  have h3 : ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), Real.exp (-t * ee i j) = (∑ k : ZMod (2 * h), Real.exp (-t * ep1 k)) ^ 2 := by
    rw [pow_two, sum_mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [← Real.exp_add]; congr 1; unfold ee; ring
  have h4 := Potts.LS.heat (L := 2 * h) (t := t) (by rw [ht]; linarith)
  have h5 : 28518 / 100000 * (((2 * h : ℕ) : ℝ) / √t) ≤ 40331 / 100000 * (((2 * h : ℕ) : ℝ) / √(n : ℝ)) := by
    have hs2 : √(2 : ℝ) ≤ 141422 / 100000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have e : ((2 * h : ℕ) : ℝ) / √t = √2 * (((2 * h : ℕ) : ℝ) / √(n : ℝ)) := by
      rw [ht, Real.sqrt_div (by linarith), div_div_eq_mul_div]; ring
    rw [e]
    have h6 : 0 ≤ ((2 * h : ℕ) : ℝ) / √(n : ℝ) := by positivity
    have h7 := mul_le_mul_of_nonneg_right hs2 h6
    linarith
  have h6 : 0 ≤ ∑ k : ZMod (2 * h), Real.exp (-t * ep1 k) := sum_nonneg fun _ _ => (Real.exp_pos _).le
  have h7 := pow_le_pow_left₀ h6 (h4.trans (add_le_add_right h5 1)) 2
  rw [h2, h3]; linarith

theorem sumT (hh : 400 ≤ h) : ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), TT ((2 * h) ^ 2) (yt i j) ≤ 13941 / 10000 * ((2 * h : ℕ) : ℝ) ^ 2 + 1200 * ((2 * h : ℕ) : ℝ) := by
  set L : ℝ := ((2 * h : ℕ) : ℝ) with hLdef
  have hL : (800 : ℝ) ≤ L := by rw [hLdef]; exact_mod_cast (show 800 ≤ 2 * h by omega)
  set K : ℕ := (2 * h) ^ 2 with hK
  have hK400 : 400 ≤ K := by rw [hK]; nlinarith
  have hKr : (K : ℝ) = L ^ 2 := by rw [hK, hLdef]; push_cast; ring
  have e1 : ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), TT K (yt i j) = ∑ n ∈ range K, bb n * ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), yt i j ^ n := by
    unfold TT
    rw [swap3]; exact sum_congr rfl fun n _ => by simp only [mul_sum]
  rw [e1, range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le 400) hK400, ← range_eq_Ico]
  have a1 : ∑ n ∈ range 400, bb n * ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), yt i j ^ n ≤ L ^ 2 * (13752396074 / 10000000000) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left b3_sum (by positivity))
    rw [mul_sum]
    exact sum_congr rfl fun n hn => by rw [momy (by have := mem_range.1 hn; omega)]; ring
  have a2 : ∑ n ∈ Ico 400 K, bb n * ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), yt i j ^ n
      ≤ 57736 / 100000 * (326 / 1000) * L ^ 2 * (2 / (19974 / 1000)) + 57736 / 100000 * 1003 * (2 * L) := by
    have b1 : ∀ n ∈ Ico 400 K, bb n * ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), yt i j ^ n
        ≤ 57736 / 100000 * (326 / 1000) * L ^ 2 * (1 / ((n : ℝ) * √(n : ℝ))) + 57736 / 100000 * 1003 * (1 / √(n : ℝ)) := fun n hn => by
      have hn' := (mem_Ico.1 hn).1
      have hnr : (400 : ℝ) ≤ n := by exact_mod_cast hn'
      have hn0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
      have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ n by linarith)
      have c1' := latery (h := h) (n := n) (by omega)
      rw [← hLdef] at c1'
      set v := L / √(n : ℝ) with hv
      have hv0 : 0 ≤ v := by positivity
      have c2 : 2 * (1 + 40331 / 100000 * v) ^ 2 ≤ 326 / 1000 * v ^ 2 + 1003 := by nlinarith [sq_nonneg (v - 1180)]
      have c3 : 0 ≤ ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), yt i j ^ n := sum_nonneg fun i _ => sum_nonneg fun j _ => pow_nonneg (yt_nonneg i j) n
      have c4 := mul_le_mul (bb_le (show 1 ≤ n by omega)) (c1'.trans c2) c3 (by positivity)
      refine c4.trans (le_of_eq ?_)
      have e2 : 1 / √(n : ℝ) * v ^ 2 = L ^ 2 * (1 / ((n : ℝ) * √(n : ℝ))) := by rw [hv, div_pow, hsq]; field_simp
      linear_combination (57736 / 100000 * (326 / 1000)) * e2
    refine (sum_le_sum b1).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    obtain ⟨d1, d2⟩ := Potts.LS.sum_steps (M := 400) (N := K) (by norm_num) hK400
    have hs : (19974 / 1000 : ℝ) ≤ √(((400 : ℕ) : ℝ) - 1) := Real.le_sqrt_of_sq_le (by norm_num)
    have d3 : ∑ n ∈ Ico 400 K, 1 / ((n : ℝ) * √(n : ℝ)) ≤ 2 / (19974 / 1000) := by
      refine d2.trans ((sub_le_self _ (by positivity)).trans ?_)
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs
    have d4 : ∑ n ∈ Ico 400 K, 1 / √(n : ℝ) ≤ 2 * L := by
      refine d1.trans ((sub_le_self _ (by positivity)).trans ?_)
      have : √((K : ℝ) - 1) ≤ √((K : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      rw [hKr, Real.sqrt_sq (by linarith)] at this
      rw [hKr]; linarith
    exact add_le_add (mul_le_mul_of_nonneg_left d3 (by positivity)) (mul_le_mul_of_nonneg_left d4 (by positivity))
  refine (add_le_add a1 a2).trans ?_
  have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
  norm_num
  linarith

/-! ### Lower bounds of `∑ s T` and `∑ s³ T` -/
noncomputable def c0f (n : ℕ) : ℝ := if n < 8 then bb n else 0
noncomputable def dff (c : ℕ → ℝ) (n : ℕ) : ℝ := c n - (if n = 0 then 0 else c (n - 1))

theorem sum_poly (c : ℕ → ℝ) (hh : 400 ≤ h) : ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), ∑ n ∈ range 12, c n * yt i j ^ n
    = ((2 * h : ℕ) : ℝ) ^ 2 * ∑ n ∈ range 12, c n * bb n ^ 2 := by
  rw [swap3, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  simp only [← mul_sum]
  rw [momy (by have := mem_range.1 hn; omega)]; ring

theorem p1 (y : ℝ) : (1 - y) * TT 8 y = ∑ n ∈ range 12, dff c0f n * y ^ n := by
  simp [TT, dff, c0f, sum_range_succ]; ring
theorem p3 (y : ℝ) : (1 - y) ^ 3 * TT 8 y = ∑ n ∈ range 12, dff (dff (dff c0f)) n * y ^ n := by
  simp [TT, dff, c0f, sum_range_succ]; ring

theorem w1_val : 8365 / 10000 ≤ ∑ n ∈ range 12, dff c0f n * bb n ^ 2 := by
  norm_num [dff, c0f, sum_range_succ, bb, Nat.centralBinom, Nat.choose]
theorem w3_val : 6037 / 10000 ≤ ∑ n ∈ range 12, dff (dff (dff c0f)) n * bb n ^ 2 := by
  norm_num [dff, c0f, sum_range_succ, bb, Nat.centralBinom, Nat.choose]

theorem K8 (hh : 400 ≤ h) : 8 ≤ (2 * h) ^ 2 := by nlinarith

theorem sum_s1 (hh : 400 ≤ h) : 8365 / 10000 * ((2 * h : ℕ) : ℝ) ^ 2 ≤ ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), (1 - yt i j) * TT ((2 * h) ^ 2) (yt i j) := by
  have a1 := mul_le_mul_of_nonneg_left w1_val (sq_nonneg ((2 * h : ℕ) : ℝ))
  rw [← sum_poly (h := h) _ hh] at a1
  simp only [← p1] at a1
  have a2 : ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), (1 - yt i j) * TT 8 (yt i j) ≤ ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), (1 - yt i j) * TT ((2 * h) ^ 2) (yt i j) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (TT_mono (K8 hh) (yt_nonneg i j)) (sub_nonneg.2 (yt_le i j))
  linarith
theorem sum_s3 (hh : 400 ≤ h) : 6037 / 10000 * ((2 * h : ℕ) : ℝ) ^ 2 ≤ ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), (1 - yt i j) ^ 3 * TT ((2 * h) ^ 2) (yt i j) := by
  have a1 := mul_le_mul_of_nonneg_left w3_val (sq_nonneg ((2 * h : ℕ) : ℝ))
  rw [← sum_poly (h := h) _ hh] at a1
  simp only [← p3] at a1
  have a2 : ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), (1 - yt i j) ^ 3 * TT 8 (yt i j) ≤ ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), (1 - yt i j) ^ 3 * TT ((2 * h) ^ 2) (yt i j) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (TT_mono (K8 hh) (yt_nonneg i j)) (pow_nonneg (sub_nonneg.2 (yt_le i j)) 3)
  linarith

theorem sum_z (hh : 400 ≤ h) : ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), yt i j ^ ((2 * h) ^ 2) * TT ((2 * h) ^ 2) (yt i j) ≤ 5 * ((2 * h : ℕ) : ℝ) := by
  set L : ℝ := ((2 * h : ℕ) : ℝ) with hLdef
  have hL : (800 : ℝ) ≤ L := by rw [hLdef]; exact_mod_cast (show 800 ≤ 2 * h by omega)
  set K : ℕ := (2 * h) ^ 2 with hK
  have hK400 : 400 ≤ K := by rw [hK]; nlinarith
  have hKr : (K : ℝ) = L ^ 2 := by rw [hK, hLdef]; push_cast; ring
  have a1 : ∀ i j : ZMod (2 * h), TT K (yt i j) ≤ 116 / 100 * L + 2 := by
    intro i j
    have b1 : TT K (yt i j) ≤ ∑ n ∈ range K, bb n := sum_le_sum fun n _ => by
      have := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := n) (yt_nonneg i j) (yt_le i j)) (bb_pos n).le; linarith
    have b2 : ∑ n ∈ range K, bb n = ∑ n ∈ range 2, bb n + ∑ n ∈ Ico 2 K, bb n := by
      rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le 2) (show 2 ≤ K by omega), ← range_eq_Ico]
    have b3 : ∑ n ∈ range 2, bb n ≤ 2 := by rw [sum_range_succ, sum_range_one]; linarith [bb_le_one 0, bb_le_one 1]
    have b4 : ∑ n ∈ Ico 2 K, bb n ≤ 57736 / 100000 * (2 * L) := by
      refine (sum_le_sum fun n hn => bb_le (by have := (mem_Ico.1 hn).1; omega)).trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      obtain ⟨d1, _⟩ := Potts.LS.sum_steps (M := 2) (N := K) (by norm_num) (by omega)
      refine d1.trans ((sub_le_self _ (by positivity)).trans ?_)
      have : √((K : ℝ) - 1) ≤ √((K : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      rw [hKr, Real.sqrt_sq (by linarith)] at this
      rw [hKr]; linarith
    linarith
  have a2 := latery (h := h) (n := K) (by omega)
  rw [hKr, Real.sqrt_sq (by linarith), ← hLdef, div_self (by linarith)] at a2
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (a1 i j) (pow_nonneg (yt_nonneg i j) K)).trans ?_
  simp only [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right a2 (by linarith)).trans ?_
  norm_num; linarith

/-! ### The singular sum -/
noncomputable def mm (k : ZMod (2 * h)) : ℕ := max 1 (dz k)
noncomputable def gf (k : ZMod (2 * h)) : ℝ := 1 / ((mm k : ℝ) * √(mm k : ℝ))

theorem sum_gf : ∑ k : ZMod (2 * h), gf k ≤ 7 := by
  have a1 := Potts.LS.sum_dz (L := 2 * h) (f := fun m => 1 / (((max 1 m : ℕ) : ℝ) * √((max 1 m : ℕ) : ℝ))) fun m => by positivity
  refine a1.trans ?_
  have a2 : ∑ m ∈ range (2 * h), 1 / (((max 1 (m + 1) : ℕ) : ℝ) * √((max 1 (m + 1) : ℕ) : ℝ)) ≤ 3 := by
    have e : ∑ m ∈ range (2 * h), 1 / (((max 1 (m + 1) : ℕ) : ℝ) * √((max 1 (m + 1) : ℕ) : ℝ)) = ∑ n ∈ Ico 1 (2 * h + 1), 1 / ((n : ℝ) * √(n : ℝ)) := by
      rw [sum_Ico_eq_sum_range, show 2 * h + 1 - 1 = 2 * h by omega]
      exact sum_congr rfl fun m _ => by rw [show max 1 (m + 1) = 1 + m by omega]
    have hh := NeZero.pos h
    rw [e, ← sum_Ico_consecutive _ (show 1 ≤ 2 by norm_num) (show 2 ≤ 2 * h + 1 by omega)]
    obtain ⟨_, d2⟩ := Potts.LS.sum_steps (M := 2) (N := 2 * h + 1) (by norm_num) (by omega)
    have d3 : ∑ n ∈ Ico (1 : ℕ) 2, 1 / ((n : ℝ) * √(n : ℝ)) = 1 := by simp
    have d4 : (0 : ℝ) ≤ 2 / √(((2 * h + 1 : ℕ) : ℝ) - 1) := by positivity
    have d5 : (2 : ℝ) / √(((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
    rw [d5] at d2; rw [d3]; linarith
  norm_num at a2 ⊢; linarith

theorem ee_low {i j : ZMod (2 * h)} (hij : ¬(i = 0 ∧ j = 0)) : 16 * ((mm i : ℝ) * mm j) / ((2 * h : ℕ) : ℝ) ^ 2 ≤ ee i j := by
  have hL : (0 : ℝ) < ((2 * h : ℕ) : ℝ) := Potts.LS.Lpos
  have a1 := Potts.LS.e1_ge i
  have a2 := Potts.LS.e1_ge j
  have dz0 : ∀ k : ZMod (2 * h), dz k = 0 → k = 0 := fun k hk => by
    unfold dz at hk; rwa [Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero] at hk
  have a3 : mm i * mm j ≤ dz i ^ 2 + dz j ^ 2 := by
    unfold mm
    rcases Nat.eq_zero_or_pos (dz i) with hi | hi <;> rcases Nat.eq_zero_or_pos (dz j) with hj | hj
    · exact absurd ⟨dz0 i hi, dz0 j hj⟩ hij
    · rw [hi, max_eq_left (Nat.zero_le 1), max_eq_right hj]; nlinarith
    · rw [hj, max_eq_left (Nat.zero_le 1), max_eq_right hi]; nlinarith
    · rw [max_eq_right hi, max_eq_right hj]; nlinarith [sq_nonneg ((dz i : ℤ) - dz j), Nat.mul_le_mul hi hj, two_mul_le_add_sq (dz i) (dz j)]
  have a4 : ((mm i : ℝ) * mm j) ≤ (dz i : ℝ) ^ 2 + (dz j : ℝ) ^ 2 := by exact_mod_cast a3
  unfold ee
  refine le_trans ?_ (add_le_add a1 a2)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem sing_pt {i j : ZMod (2 * h)} (hij : ¬(i = 0 ∧ j = 0)) : 1 / (ee i j * √(ee i j)) ≤ ((2 * h : ℕ) : ℝ) ^ 3 / 64 * (gf i * gf j) := by
  have hL : (0 : ℝ) < ((2 * h : ℕ) : ℝ) := Potts.LS.Lpos
  set L : ℝ := ((2 * h : ℕ) : ℝ)
  have a1 := ee_low hij
  have mi : (0 : ℝ) < mm i := by unfold mm; positivity
  have mj : (0 : ℝ) < mm j := by unfold mm; positivity
  have a2 : 0 < 16 * ((mm i : ℝ) * mm j) / L ^ 2 := by positivity
  have a3 : √(16 * ((mm i : ℝ) * mm j) / L ^ 2) = 4 / L * (√(mm i : ℝ) * √(mm j : ℝ)) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hL.le, Real.sqrt_mul (by norm_num), Real.sqrt_mul mi.le, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
  have a4 : 16 * ((mm i : ℝ) * mm j) / L ^ 2 * √(16 * ((mm i : ℝ) * mm j) / L ^ 2) ≤ ee i j * √(ee i j) :=
    mul_le_mul a1 (Real.sqrt_le_sqrt a1) (Real.sqrt_nonneg _) (a2.le.trans a1)
  rw [a3] at a4
  have hi := Real.sqrt_pos.2 mi
  have hj := Real.sqrt_pos.2 mj
  refine (one_div_le_one_div_of_le (by positivity) a4).trans (le_of_eq ?_)
  unfold gf; field_simp; norm_num

/-- `ee^{-3/2}` without the momentum `0`. -/
noncomputable def sg (i j : ZMod (2 * h)) : ℝ := if i = 0 ∧ j = 0 then 0 else 1 / (ee i j * √(ee i j))
theorem sum_sing : ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), sg i j ≤ 49 / 64 * ((2 * h : ℕ) : ℝ) ^ 3 := by
  have hg : ∀ k : ZMod (2 * h), 0 ≤ gf k := fun k => by unfold gf; positivity
  have a1 : ∀ i j : ZMod (2 * h), sg i j ≤ ((2 * h : ℕ) : ℝ) ^ 3 / 64 * (gf i * gf j) := fun i j => by
    unfold sg; split_ifs with hij
    · exact mul_nonneg (by positivity) (mul_nonneg (hg i) (hg j))
    · exact sing_pt hij
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => a1 i j).trans ?_
  simp only [← mul_sum]
  rw [← Finset.sum_mul]
  have a2 := mul_le_mul (sum_gf (h := h)) (sum_gf (h := h)) (sum_nonneg fun k _ => hg k) (by norm_num : (0 : ℝ) ≤ 7)
  have a3 := mul_le_mul_of_nonneg_left a2 (show (0 : ℝ) ≤ ((2 * h : ℕ) : ℝ) ^ 3 / 64 by positivity)
  linarith
end XYT
