/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYTwist.Twist
import PT2Number

/-!
# The lattice sum of the twist, and the final theorem

`line`: for `a > 0` the sum of `1/(a + 2 - 2 cos (s + 2πk/L))` over `k` is largest for `s = 0` (all moments are).
`line0`: `∑_k 1/(2 - 2 cos ((φ + 2πk)/L)) = L² / (2 - 2 cos φ)` (Parseval for a geometric vector).
`lattice_sum`: with `Potts.LS.green_le_sharp` (`∑_{q ≠ 0} 1/ε_q ≤ 0.25287 L³` for even `L ≥ 10¹⁰`, file `LatticeSum/PT2Number.lean`).
`twist_cost`: **a twist `|φ| ≤ π` costs at least `φ² L / 500 - 5/2` for all even `L ≥ 10¹⁰`, `d = 3`, `T = 0`.**
-/

open Matrix Finset
open scoped ComplexConjugate

namespace XYT
section line
variable {L : ℕ} [NeZero L]

noncomputable def cl (s : ℝ) (k : ZMod L) : ℝ := 2 * Real.cos (s + 2 * Real.pi * k.val / L)

theorem phase (s : ℝ) (k : ZMod L) :
    Complex.exp (Complex.I * s) * ZMod.stdAddChar k = Complex.exp (((s + 2 * Real.pi * k.val / L : ℝ) : ℂ) * Complex.I) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, ← Complex.exp_add]; congr 1; push_cast; ring

theorem cl_eq (s : ℝ) (k : ZMod L) : ((cl s k : ℝ) : ℂ)
    = Complex.exp (Complex.I * s) * ZMod.stdAddChar k + conj (Complex.exp (Complex.I * s)) * ZMod.stdAddChar (-k) := by
  rw [AddChar.map_neg_eq_conj, ← map_mul, Complex.add_conj, phase, Complex.exp_ofReal_mul_I_re, cl]

theorem char_sum (b : ZMod L) : ∑ k : ZMod L, (ZMod.stdAddChar (k * b) : ℂ) = if b = 0 then (L : ℂ) else 0 := by
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar L), ZMod.card]; split_ifs <;> simp

/-- The weights of the moments. -/
noncomputable def cw (L n j : ℕ) : ℝ := (n.choose j : ℝ) * (if ((j : ZMod L) - ((n - j : ℕ) : ZMod L)) = 0 then (L : ℝ) else 0)

theorem cw_nonneg (L n j : ℕ) : 0 ≤ cw L n j := mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> positivity)

theorem moment (s : ℝ) (n : ℕ) : ∑ k : ZMod L, cl s k ^ n
    = ∑ j ∈ range (n + 1), (Complex.exp (Complex.I * s) ^ j * conj (Complex.exp (Complex.I * s)) ^ (n - j)).re * cw L n j := by
  have h : ((∑ k : ZMod L, cl s k ^ n : ℝ) : ℂ)
      = ∑ j ∈ range (n + 1), (Complex.exp (Complex.I * s) ^ j * conj (Complex.exp (Complex.I * s)) ^ (n - j)) * ((cw L n j : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_pow, cl_eq, add_pow]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have h1 : ∀ k : ZMod L, (Complex.exp (Complex.I * s) * ZMod.stdAddChar k) ^ j * (conj (Complex.exp (Complex.I * s)) * ZMod.stdAddChar (-k)) ^ (n - j) * (n.choose j : ℂ)
        = (Complex.exp (Complex.I * s) ^ j * conj (Complex.exp (Complex.I * s)) ^ (n - j)) * (n.choose j : ℂ)
          * ZMod.stdAddChar (k * ((j : ZMod L) - ((n - j : ℕ) : ZMod L))) := by
      intro k
      have h2 : (ZMod.stdAddChar (k * ((j : ZMod L) - ((n - j : ℕ) : ZMod L))) : ℂ) = ZMod.stdAddChar k ^ j * ZMod.stdAddChar (-k) ^ (n - j) := by
        rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul]
        congr 1; rw [nsmul_eq_mul, nsmul_eq_mul]; ring
      rw [h2, mul_pow, mul_pow]; ring
    simp only [h1]
    rw [← mul_sum, char_sum, cw]
    push_cast; split_ifs <;> simp [mul_assoc]
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.re_sum] at h2
  rw [h2]; exact sum_congr rfl fun j _ => by rw [Complex.re_mul_ofReal]

theorem moment_le (s : ℝ) (n : ℕ) : ∑ k : ZMod L, cl s k ^ n ≤ ∑ k : ZMod L, cl 0 k ^ n := by
  rw [moment, moment]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (cw_nonneg _ _ _)
  refine (Complex.re_le_norm _).trans ?_
  have h : ‖Complex.exp (Complex.I * s)‖ = 1 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, norm_pow, norm_pow, RCLike.norm_conj, h]
  simp

theorem cl_le (s : ℝ) (k : ZMod L) : |cl s k| ≤ 2 := by
  unfold cl; rw [abs_mul, abs_two]; linarith [Real.abs_cos_le_one (s + 2 * Real.pi * k.val / L)]

theorem line {a : ℝ} (ha : 0 < a) (s : ℝ) : ∑ k : ZMod L, 1 / (a + 2 - cl s k) ≤ ∑ k : ZMod L, 1 / (a + 2 - cl 0 k) := by
  have hA : 0 < a + 2 := by linarith
  have hs : ∀ s, HasSum (fun n : ℕ => (∑ k : ZMod L, cl s k ^ n) * ((a + 2)⁻¹ ^ n * (a + 2)⁻¹)) (∑ k : ZMod L, 1 / (a + 2 - cl s k)) := by
    intro s
    have h1 : ∀ k ∈ (univ : Finset (ZMod L)), HasSum (fun n : ℕ => (cl s k * (a + 2)⁻¹) ^ n * (a + 2)⁻¹) (1 / (a + 2 - cl s k)) := by
      intro k _
      have h2 := cl_le s k
      have h3 : |cl s k * (a + 2)⁻¹| < 1 := by
        rw [abs_mul, abs_of_pos (inv_pos.2 hA), ← div_eq_mul_inv, div_lt_one hA]; linarith
      have h4 := (hasSum_geometric_of_abs_lt_one h3).mul_right (a + 2)⁻¹
      have h5 : a + 2 - cl s k ≠ 0 := by have := (abs_le.1 h2).2; linarith
      convert h4 using 1
      field_simp
    refine (hasSum_sum h1).congr_fun ?_ |> fun h => h
    intro n
    rw [sum_mul]; exact sum_congr rfl fun k _ => by rw [mul_pow]; ring
  refine hasSum_le (fun n => ?_) (hs s) (hs 0)
  exact mul_le_mul_of_nonneg_right (moment_le s n) (by positivity)

theorem sum_val (g : ℕ → ℂ) : ∑ x : ZMod L, g x.val = ∑ i ∈ range L, g i :=
  sum_nbij' (fun x : ZMod L => x.val) (fun i => (i : ZMod L)) (fun x _ => mem_range.2 (ZMod.val_lt x)) (fun _ _ => mem_univ _)
    (fun x _ => ZMod.natCast_zmod_val x) (fun i hi => ZMod.val_natCast_of_lt (mem_range.1 hi)) (fun _ _ => rfl)

theorem line0 {φ : ℝ} (h0 : Complex.exp (Complex.I * φ) ≠ 1) :
    ∑ k : ZMod L, 1 / (2 - 2 * Real.cos (φ / L + 2 * Real.pi * k.val / L)) = (L : ℝ) ^ 2 / (2 - 2 * Real.cos φ) := by
  have hL : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  set w : ℂ := Complex.exp (Complex.I * ((φ / L : ℝ) : ℂ)) with hw
  have hwL : w ^ L = Complex.exp (Complex.I * φ) := by
    rw [hw, ← Complex.exp_nat_mul]; congr 1; push_cast; field_simp
  have hwn : conj w * w = 1 := by rw [← Complex.normSq_eq_conj_mul_self, hw, exp_unit]; simp
  let F : ZMod L → ℂ := fun k => ∑ x : ZMod L, ZMod.stdAddChar (k * x) * w ^ x.val
  have hF : ∀ k, F k * (1 - w * ZMod.stdAddChar k) = 1 - Complex.exp (Complex.I * φ) := by
    intro k
    have h1 : F k = ∑ i ∈ range L, (w * ZMod.stdAddChar k) ^ i := by
      rw [← sum_val fun i => (w * ZMod.stdAddChar k) ^ i]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm x k]; ring
    have h2 : (ZMod.stdAddChar k : ℂ) ^ L = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]
    rw [h1, geom_sum_mul_neg, mul_pow, hwL, h2, mul_one]
  have hP : ∑ k, Complex.normSq (F k) = (L : ℝ) ^ 2 := by
    have h : ((∑ k, Complex.normSq (F k) : ℝ) : ℂ) = (L : ℂ) ^ 2 := by
      rw [Complex.ofReal_sum]
      calc _ = ∑ k : ZMod L, ∑ x : ZMod L, ∑ y : ZMod L, (conj w ^ x.val * w ^ y.val) * ZMod.stdAddChar (k * (y - x)) :=
            sum_congr rfl fun k _ => by
              rw [Complex.normSq_eq_conj_mul_self]
              simp only [F, map_sum, sum_mul_sum]
              refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
              rw [map_mul, map_pow, ← AddChar.map_neg_eq_conj, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]; ring
        _ = ∑ x : ZMod L, ∑ y : ZMod L, (conj w ^ x.val * w ^ y.val) * (if y - x = 0 then (L : ℂ) else 0) := by
              rw [sum_comm]
              refine sum_congr rfl fun x _ => ?_
              rw [sum_comm]
              exact sum_congr rfl fun y _ => by rw [← mul_sum, char_sum]
        _ = ∑ x : ZMod L, (L : ℂ) := sum_congr rfl fun x _ => by
              rw [sum_eq_single x (fun y _ hy => by rw [if_neg (sub_ne_zero.2 hy), mul_zero]) (by simp), if_pos (sub_self _), ← mul_pow, hwn, one_pow, one_mul]
        _ = _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]; ring
    exact_mod_cast h
  have hφ : Complex.normSq (1 - Complex.exp (Complex.I * φ)) = 2 - 2 * Real.cos φ := by
    have := normSq_phase (L := L) φ 0
    simpa using this
  have hφ0 : 2 - 2 * Real.cos φ ≠ 0 := by rw [← hφ]; exact (Complex.normSq_pos.2 (sub_ne_zero.2 (Ne.symm h0))).ne'
  rw [← hP, sum_div]
  refine sum_congr rfl fun k _ => ?_
  have h3 := congrArg Complex.normSq (hF k)
  rw [Complex.normSq_mul, hw, normSq_phase, hφ] at h3
  have h4 : 2 - 2 * Real.cos (φ / L + 2 * Real.pi * k.val / L) ≠ 0 := fun e => by rw [e, mul_zero] at h3; exact hφ0 h3.symm
  rw [div_eq_div_iff h4 hφ0, one_mul, h3]

theorem cl_zero : cl 0 (0 : ZMod L) = 2 := by simp [cl]
theorem cl_lt {k : ZMod L} (hk : k ≠ 0) : cl 0 k < 2 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hp := Real.pi_pos
  have h1 : (0 : ℝ) < k.val := by exact_mod_cast Nat.pos_of_ne_zero fun e => hk ((ZMod.val_eq_zero k).1 e)
  have h2 : (k.val : ℝ) < L := by exact_mod_cast ZMod.val_lt k
  have h3 : 0 < 2 * Real.pi * k.val / L := by positivity
  have h4 : 2 * Real.pi * k.val / L < 2 * Real.pi := by rw [div_lt_iff₀ hL]; nlinarith
  have h5 : Real.cos (2 * Real.pi * k.val / L) ≠ 1 := fun e => h3.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) h4).1 e)
  have h6 := lt_of_le_of_ne (Real.cos_le_one _) h5
  unfold cl; rw [zero_add]; linarith
end line

theorem lattice_sum : LatticeSum (5 / 2) 10000000000 := by
  intro L _ hL hL0 φ h0 hφ
  obtain ⟨n, rfl⟩ : ∃ n, L = 2 * n := by obtain ⟨n, hn⟩ := hL; exact ⟨n, by omega⟩
  haveI : NeZero n := ⟨by rintro rfl; omega⟩
  have hsharp := Potts.LS.green_le_sharp (h := n) (by omega)
  set L : ℕ := 2 * n with hLn
  have hLp : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hp := Real.pi_pos
  -- the smallest eigenvalue
  have hc1 := Real.one_sub_sq_div_two_le_cos (x := φ / L)
  have hc2 := Real.cos_le_one_sub_mul_cos_sq hφ
  have hφ2 : 0 < φ ^ 2 := by positivity
  have hpi : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_gt_three]
  have hD : 2 / 5 * φ ^ 2 ≤ 2 - 2 * Real.cos φ := by
    have h1 : 2 / 10 * φ ^ 2 ≤ 2 / Real.pi ^ 2 * φ ^ 2 := by gcongr
    linarith
  have hD0 : 0 < 2 - 2 * Real.cos φ := by linarith [mul_pos (show (0 : ℝ) < 2 / 5 by norm_num) hφ2]
  have hx : |φ / L| ≤ Real.pi := by
    rw [abs_div, abs_of_pos hLp, div_le_iff₀ hLp]
    have : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
    nlinarith
  have hl1 : 0 < 2 - 2 * Real.cos (φ / L) := by
    have h2 := Real.cos_le_one_sub_mul_cos_sq hx
    have h3 : 0 < 2 / Real.pi ^ 2 * (φ / L) ^ 2 := by have := div_ne_zero h0 hLp.ne'; positivity
    linarith
  have hline0 : (L : ℝ) ^ 2 / (2 - 2 * Real.cos φ) ≤ 5 / 2 / (2 - 2 * Real.cos (φ / L)) := by
    rw [div_le_div_iff₀ hD0 hl1]
    have h4 : (L : ℝ) ^ 2 * (2 - 2 * Real.cos (φ / L)) ≤ φ ^ 2 := by
      have h5 : (L : ℝ) ^ 2 * (φ / L) ^ 2 = φ ^ 2 := by field_simp
      nlinarith [sq_nonneg (L : ℝ)]
    linarith
  have hexp : Complex.exp (Complex.I * φ) ≠ 1 := by
    intro e
    have h1 := normSq_phase (L := L) φ 0
    rw [e] at h1
    simp at h1
    linarith
  -- the sum as a triple sum
  let f : ℝ → ZMod L → ZMod L → ZMod L → ℝ := fun s i j k => 1 / ((2 - cl 0 j) + (2 - cl 0 k) + 2 - cl s i)
  have e1 : ∑ q : Site 3 L, 1 / lq L φ q = ∑ i, ∑ j, ∑ k, f (φ / L) i j k := by
    refine Eq.trans (sum_congr rfl fun q _ => ?_) (Potts.LS.sum_tr (f (φ / L)))
    simp only [lq, Fin.sum_univ_three, f, cl]
    congr 1; norm_num; ring
  have e2 : ∑ q ∈ univ.erase (0 : Site 3 L), 1 / Potts.LS.eps q = ∑ i, ∑ j, ∑ k, f 0 i j k := by
    refine Eq.trans (sum_erase _ ?_) (Eq.trans (sum_congr rfl fun q _ => ?_) (Potts.LS.sum_tr (f 0)))
    · simp [Potts.LS.eps]
    · simp only [Potts.LS.eps, Fin.sum_univ_three, f, cl]
      congr 1; simp only [zero_add]; ring
  have sw : ∀ g : ZMod L → ZMod L → ZMod L → ℝ, ∑ i, ∑ j, ∑ k, g i j k = ∑ j, ∑ k, ∑ i, g i j k := fun g =>
    sum_comm.trans (sum_congr rfl fun j _ => sum_comm)
  change ∑ q ∈ univ.erase (0 : Site 3 L), 1 / Potts.LS.eps q ≤ 25287 / 100000 * (L : ℝ) ^ 3 at hsharp
  rw [e2, sw] at hsharp
  rw [e1, sw]
  have hjk : ∀ j k : ZMod L, ∑ i, f (φ / L) i j k ≤ ∑ i, f 0 i j k
      + (if j = 0 then (if k = 0 then 5 / 2 / (2 - 2 * Real.cos (φ / L)) else 0) else 0) := by
    intro j k
    have cj := (abs_le.1 (cl_le 0 j)).2
    have ck := (abs_le.1 (cl_le 0 k)).2
    by_cases hj : j = 0
    · by_cases hk : k = 0
      · subst hj; subst hk
        rw [if_pos rfl, if_pos rfl]
        have h1 : ∑ i, f (φ / L) i 0 0 = (L : ℝ) ^ 2 / (2 - 2 * Real.cos φ) := by
          rw [← line0 hexp]
          exact sum_congr rfl fun i _ => by simp only [f, cl_zero]; simp only [cl]; congr 1; ring
        have h2 : 0 ≤ ∑ i, f 0 i 0 0 := sum_nonneg fun i _ => by
          have := (abs_le.1 (cl_le 0 i)).2
          simp only [f, cl_zero]; exact div_nonneg zero_le_one (by linarith)
        rw [h1]; linarith
      · rw [if_pos hj, if_neg hk, add_zero]
        exact line (by have := cl_lt hk; linarith) _
    · rw [if_neg hj, add_zero]
      exact line (by have := cl_lt hj; linarith) _
  refine (sum_le_sum fun j _ => sum_le_sum fun k _ => hjk j k).trans ?_
  simp only [sum_add_distrib]
  have h3 : ∑ j : ZMod L, ∑ k : ZMod L, (if j = 0 then (if k = 0 then 5 / 2 / (2 - 2 * Real.cos (φ / L)) else 0) else 0)
      = 5 / 2 / (2 - 2 * Real.cos (φ / L)) := by
    rw [sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp)]; simp
  rw [h3]
  have h4 : (0 : ℝ) ≤ (L : ℝ) ^ 3 := by positivity
  linarith

/-- **A fixed twist costs an energy of order `φ² L`** (hard-core bosons without chemical potential, `d = 3`, `T = 0`): for every even `L ≥ 10¹⁰` and every twist `|φ| ≤ π`
`E(φ) ≥ E(0) + φ² L / 500 - 5/2`. -/
theorem twist_cost : TwistCost (1 / 500) (5 / 2) 10000000000 := by
  have h := twist_of_sum (by norm_num) lattice_sum
  rwa [max_eq_left (by norm_num)] at h
end XYT
