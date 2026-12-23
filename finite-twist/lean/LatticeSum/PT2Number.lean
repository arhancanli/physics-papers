/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PT2Heat

/-!
# The number `0.25287`

`green n ≤ 0.25287` for tori of side `2 n ≥ 10¹⁰` (`green_bound_sharp`); the limit is about `0.252731`. With `P = 1 - ε/6` the momenta `p` and
`p + (π, π, π)` have opposite `P`, so `∑ 1/ε = (1/6) ∑ 1/(1 - P²)` without the two momenta where `P² = 1`. The first `400` terms of the geometric series are
closed walks (`PT2Walk`), the terms from `400` to `L²` are bounded by the heat kernel of the ring (`PT2Heat`), the rest is small.
-/

open Finset

namespace Potts.LS

section sums
/-- The step of both telescoping sums. -/
theorem step_aux {x : ℝ} (hx : 1 < x) : 1 / √x ≤ 2 * √x - 2 * √(x - 1) ∧ 1 / (x * √x) ≤ 2 / √(x - 1) - 2 / √x := by
  have hr : 0 < √(x - 1) := Real.sqrt_pos.2 (by linarith)
  have hs : 0 < √x := Real.sqrt_pos.2 (by linarith)
  have h1 := Real.sq_sqrt (show 0 ≤ x - 1 by linarith)
  have h2 := Real.sq_sqrt (show 0 ≤ x by linarith)
  have hle : √(x - 1) ≤ √x := Real.sqrt_le_sqrt (by linarith)
  set r := √(x - 1)
  set s := √x
  have h3 : 1 ≤ 2 * s * (s - r) := by nlinarith
  constructor
  · rw [div_le_iff₀ hs]; nlinarith
  · rw [div_sub_div _ _ hr.ne' hs.ne', div_le_div_iff₀ (by positivity) (by positivity), ← h2]
    have h4 : r ≤ 2 * s * (s - r) * s := by nlinarith
    have h5 := mul_le_mul_of_nonneg_right h4 hs.le
    nlinarith

theorem sum_steps {M N : ℕ} (hM : 2 ≤ M) (hN : M ≤ N) :
    ∑ n ∈ Ico M N, 1 / √(n : ℝ) ≤ 2 * √((N : ℝ) - 1) - 2 * √((M : ℝ) - 1)
      ∧ ∑ n ∈ Ico M N, 1 / ((n : ℝ) * √(n : ℝ)) ≤ 2 / √((M : ℝ) - 1) - 2 / √((N : ℝ) - 1) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have h := step_aux (x := (N : ℝ)) (by exact_mod_cast (show 1 < N by omega))
    rw [sum_Ico_succ_top hN, sum_Ico_succ_top hN]
    push_cast
    rw [add_sub_cancel_right]
    exact ⟨by linarith [ih.1, h.1], by linarith [ih.2, h.2]⟩

theorem pow_exp {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 12) (n : ℕ) :
    ((1 - x / 6) ^ 2) ^ n ≤ Real.exp (-((n : ℝ) / 3) * x) + Real.exp (-((n : ℝ) / 3) * (12 - x)) := by
  have key : ∀ y : ℝ, 0 ≤ 1 - y / 6 → ((1 - y / 6) ^ 2) ^ n ≤ Real.exp (-((n : ℝ) / 3) * y) := fun y hy => by
    have h2 : 1 - y / 6 ≤ Real.exp (-(y / 6)) := Real.one_sub_le_exp_neg _
    rw [← pow_mul]
    refine (pow_le_pow_left₀ hy h2 _).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rcases le_total x 6 with h | h
  · exact (key x (by linarith)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · have h3 := key (12 - x) (by linarith)
    rw [show (1 - (12 - x) / 6) ^ 2 = (1 - x / 6) ^ 2 by ring] at h3
    exact h3.trans (le_add_of_nonneg_left (Real.exp_pos _).le)
end sums

section torus
variable {h : ℕ} [NeZero h]

theorem c1_half (k : ZMod (2 * h)) : c1 (k + (h : ZMod (2 * h))) = -c1 k := by
  have h1 : ZMod.stdAddChar (h : ZMod (2 * h)) = (-1 : ℂ) := by
    have h0 : ((h : ℕ) : ZMod (2 * h)) = (((h : ℕ) : ℤ) : ZMod (2 * h)) := by push_cast; rfl
    have hh : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne h)
    rw [h0, ZMod.stdAddChar_coe, ← Complex.exp_pi_mul_I]
    congr 1; push_cast; field_simp
  have h2 : -(h : ZMod (2 * h)) = h := by
    rw [neg_eq_iff_add_eq_zero, ← two_mul]; exact_mod_cast ZMod.natCast_self (2 * h)
  apply Complex.ofReal_injective
  rw [c1_chr, neg_add, h2, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, h1, Complex.ofReal_neg, c1_chr]; ring

/-- The momentum `(π, π, π)`. -/
def pip (h : ℕ) : Tr (2 * h) := fun _ => (h : ZMod (2 * h))
theorem pip_two : pip h + pip h = 0 := funext fun _ => by
  show (h : ZMod (2 * h)) + h = 0
  rw [← two_mul]; exact_mod_cast ZMod.natCast_self (2 * h)
theorem pip_ne : pip h ≠ 0 := fun e => by
  have h1 : (h : ZMod (2 * h)) = 0 := congrFun e 0
  rw [ZMod.natCast_eq_zero_iff] at h1
  have := Nat.le_of_dvd (NeZero.pos h) h1
  have := NeZero.pos h
  omega

theorem eps_c1 (p : Tr (2 * h)) : eps p = 6 - (c1 (p 0) + c1 (p 1) + c1 (p 2)) := by rw [eps_e1]; simp only [ep1_c1]; ring
theorem eps_shift (p : Tr (2 * h)) : eps (p + pip h) = 12 - eps p := by
  rw [eps_c1, eps_c1]
  show 6 - (c1 (p 0 + (h : ZMod (2 * h))) + c1 (p 1 + (h : ZMod (2 * h))) + c1 (p 2 + (h : ZMod (2 * h)))) = _
  rw [c1_half, c1_half, c1_half]; ring
theorem eps_zero : eps (0 : Tr (2 * h)) = 0 := by rw [eps_e1]; simp [ep1]

/-- All momenta but `0` and `(π, π, π)`. -/
def Am (h : ℕ) [NeZero h] : Finset (Tr (2 * h)) := univ.filter fun p => p ≠ 0 ∧ p ≠ pip h

theorem mem_Am (p : Tr (2 * h)) : p ∈ Am h ↔ p ≠ 0 ∧ p ≠ pip h := by simp [Am]

theorem sum_shift (F : Tr (2 * h) → ℝ) : ∑ p ∈ Am h, F (p + pip h) = ∑ p ∈ Am h, F p := by
  refine sum_equiv (Equiv.addRight (pip h)) (fun p => ?_) fun _ _ => rfl
  have e1 : p + pip h = 0 ↔ p = pip h := by rw [← pip_two (h := h)]; exact add_left_inj _
  have e2 : p + pip h = pip h ↔ p = 0 := add_eq_right
  rw [mem_Am, mem_Am, Equiv.coe_addRight, Ne, Ne, Ne, Ne, e1, e2]; exact and_comm

theorem Am_range {p : Tr (2 * h)} (hp : p ∈ Am h) : 0 < eps p ∧ 0 < 12 - eps p := by
  have pos : ∀ q : Tr (2 * h), q ≠ 0 → 0 < eps q := fun q hq => by
    have hL : (0 : ℝ) < ((2 * h : ℕ) : ℝ) := Lpos
    exact lt_of_lt_of_le (by positivity) (eps_low hq)
  have hp' := (mem_Am p).1 hp
  refine ⟨pos p hp'.1, ?_⟩
  rw [← eps_shift]
  refine pos _ fun e => hp'.2 ?_
  rw [← pip_two (h := h)] at e; exact add_left_inj _ |>.1 e

/-- `P²`. -/
noncomputable def yy (p : Tr (2 * h)) : ℝ := (1 - eps p / 6) ^ 2
theorem yy_nonneg (p : Tr (2 * h)) : 0 ≤ yy p := sq_nonneg _
theorem yy_shift (p : Tr (2 * h)) : yy (p + pip h) = yy p := by rw [yy, eps_shift, yy]; ring

/-- The finite geometric series. -/
theorem split_sum (K : ℕ) : ∑ p ∈ Am h, 1 / eps p = 1 / 6 * ∑ n ∈ range K, ∑ p ∈ Am h, yy p ^ n + ∑ p ∈ Am h, yy p ^ K / eps p := by
  have h1 : ∀ p ∈ Am h, 1 / eps p + 1 / (12 - eps p) = 1 / 3 * ∑ n ∈ range K, yy p ^ n + (yy p ^ K / eps p + yy p ^ K / (12 - eps p)) := fun p hp => by
    obtain ⟨ha, hb⟩ := Am_range hp
    have hg := geom_sum_mul_neg (yy p) K
    have hy : 1 - yy p = eps p * (12 - eps p) / 36 := by rw [yy]; ring
    rw [hy] at hg
    set G := ∑ n ∈ range K, yy p ^ n
    have e : yy p ^ K = 1 - G * (eps p * (12 - eps p) / 36) := by linarith
    rw [e]
    have ha' := ha.ne'
    have hb' := hb.ne'
    field_simp
    ring
  have h2 : ∑ p ∈ Am h, 1 / (12 - eps p) = ∑ p ∈ Am h, 1 / eps p := by
    rw [← sum_shift fun p => 1 / eps p]; exact sum_congr rfl fun p _ => by rw [eps_shift]
  have h3 : ∑ p ∈ Am h, yy p ^ K / (12 - eps p) = ∑ p ∈ Am h, yy p ^ K / eps p := by
    rw [← sum_shift fun p => yy p ^ K / eps p]; exact sum_congr rfl fun p _ => by rw [eps_shift, yy_shift]
  have h4 := sum_congr rfl h1
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, h2, h3, ← mul_sum, sum_comm] at h4
  linarith

/-- The first terms: closed walks. -/
theorem first_terms {n : ℕ} (hn : n < h) : ∑ p ∈ Am h, yy p ^ n ≤ ((2 * h : ℕ) : ℝ) ^ 3 * ((Wk n : ℝ) / 36 ^ n) := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => pow_nonneg (yy_nonneg p) n).trans (le_of_eq ?_)
  have e : ∀ p : Tr (2 * h), yy p ^ n = (c1 (p 0) + c1 (p 1) + c1 (p 2)) ^ (2 * n) / 36 ^ n := fun p => by
    rw [yy, eps_c1, show 1 - (6 - (c1 (p 0) + c1 (p 1) + c1 (p 2))) / 6 = (c1 (p 0) + c1 (p 1) + c1 (p 2)) / 6 by ring, div_pow, div_pow, ← pow_mul]
    norm_num
  rw [sum_congr rfl fun p _ => e p, ← sum_div, mom3 (by omega), mul_div_assoc]

/-- The later terms: heat kernel. -/
theorem later_terms {n : ℕ} (hn : 400 ≤ n) :
    ∑ p ∈ Am h, yy p ^ n ≤ 2 * ((1 + 49397 / 100000 * (((2 * h : ℕ) : ℝ) / √n)) ^ 3 - 1) := by
  have hnr : (400 : ℝ) ≤ n := by exact_mod_cast hn
  set t : ℝ := (n : ℝ) / 3 with ht
  have hE : ∑ p ∈ Am h, Real.exp (-t * eps p) ≤ (1 + 49397 / 100000 * (((2 * h : ℕ) : ℝ) / √n)) ^ 3 - 1 := by
    have h1 : ∑ p ∈ Am h, Real.exp (-t * eps p) ≤ ∑ p ∈ univ.erase (0 : Tr (2 * h)), Real.exp (-t * eps p) :=
      sum_le_sum_of_subset_of_nonneg (fun p hp => mem_erase.2 ⟨((mem_Am p).1 hp).1, mem_univ _⟩) fun _ _ _ => (Real.exp_pos _).le
    have h2 : ∑ p ∈ univ.erase (0 : Tr (2 * h)), Real.exp (-t * eps p) = ∑ p : Tr (2 * h), Real.exp (-t * eps p) - 1 := by
      rw [← sum_erase_add univ _ (mem_univ (0 : Tr (2 * h))), eps_zero, mul_zero, Real.exp_zero]; ring
    have h3 : ∑ p : Tr (2 * h), Real.exp (-t * eps p) = (∑ k : ZMod (2 * h), Real.exp (-t * ep1 k)) ^ 3 := by
      rw [Fintype.sum_pow]
      refine sum_congr rfl fun p _ => ?_
      rw [Fin.prod_univ_three, eps_e1, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h4 := heat (L := 2 * h) (t := t) (by rw [ht]; linarith)
    have h5 : 28518 / 100000 * (((2 * h : ℕ) : ℝ) / √t) ≤ 49397 / 100000 * (((2 * h : ℕ) : ℝ) / √n) := by
      have hs3 : √(3 : ℝ) ≤ 17321 / 10000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      have hn0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
      have e : ((2 * h : ℕ) : ℝ) / √t = √3 * (((2 * h : ℕ) : ℝ) / √n) := by
        rw [ht, Real.sqrt_div (by linarith), div_div_eq_mul_div]; ring
      rw [e]
      have h6 : 0 ≤ ((2 * h : ℕ) : ℝ) / √n := by positivity
      have h7 := mul_le_mul_of_nonneg_right hs3 h6
      linarith
    have h6 : 0 ≤ ∑ k : ZMod (2 * h), Real.exp (-t * ep1 k) := sum_nonneg fun _ _ => (Real.exp_pos _).le
    have h7 := pow_le_pow_left₀ h6 (h4.trans (add_le_add_right h5 1)) 3
    rw [← h3] at h7
    linarith
  have h1 : ∀ p ∈ Am h, yy p ^ n ≤ Real.exp (-t * eps p) + Real.exp (-t * (12 - eps p)) := fun p hp => by
    obtain ⟨ha, hb⟩ := Am_range hp
    exact pow_exp ha.le (by linarith) n
  refine (sum_le_sum h1).trans ?_
  have h2 : ∑ p ∈ Am h, Real.exp (-t * (12 - eps p)) = ∑ p ∈ Am h, Real.exp (-t * eps p) := by
    rw [← sum_shift fun p => Real.exp (-t * eps p)]; exact sum_congr rfl fun p _ => by rw [eps_shift]
  rw [sum_add_distrib, h2]
  linarith

/-- **The lattice Green function at `0`**: `L⁻³ ∑_{q ≠ 0} 1/ε_q ≤ 0.25287` for even `L ≥ 10¹⁰`. -/
theorem green_le_sharp (hh : 5000000000 ≤ h) :
    ∑ q ∈ univ.erase (0 : Tr (2 * h)), 1 / eps q ≤ 25287 / 100000 * ((2 * h : ℕ) : ℝ) ^ 3 := by
  set L : ℝ := ((2 * h : ℕ) : ℝ) with hLdef
  have hL : (10000000000 : ℝ) ≤ L := by rw [hLdef]; exact_mod_cast (show 10000000000 ≤ 2 * h by omega)
  have hL0 : 0 < L := by linarith
  -- the momentum `(π, π, π)`
  have h1 : ∑ q ∈ univ.erase (0 : Tr (2 * h)), 1 / eps q = ∑ q ∈ Am h, 1 / eps q + 1 / 12 := by
    have e : (univ.erase (0 : Tr (2 * h))).erase (pip h) = Am h := by
      ext p; rw [mem_Am, mem_erase, mem_erase]; simp only [mem_univ, and_true]; exact and_comm
    rw [← sum_erase_add _ _ (mem_erase.2 ⟨pip_ne, mem_univ (pip h)⟩), e]
    congr 2
    have := eps_shift (h := h) 0
    rwa [zero_add, eps_zero, sub_zero] at this
  set K : ℕ := (2 * h) ^ 2 with hK
  have hK400 : 400 ≤ K := by rw [hK]; nlinarith
  have hKr : (K : ℝ) = L ^ 2 := by rw [hK, hLdef]; push_cast; ring
  -- the remainder
  have hR : ∑ p ∈ Am h, yy p ^ K / eps p ≤ L ^ 2 := by
    have e1 : ∀ p ∈ Am h, yy p ^ K / eps p ≤ L ^ 2 / 16 * yy p ^ K := fun p hp => by
      have a1 := eps_low ((mem_Am p).1 hp).1
      have a2 : 1 / eps p ≤ L ^ 2 / 16 := by
        rw [div_le_iff₀ (Am_range hp).1]
        have := mul_le_mul_of_nonneg_left a1 (show 0 ≤ L ^ 2 / 16 by positivity)
        have a3 : L ^ 2 / 16 * (16 / L ^ 2) = 1 := by field_simp
        rw [a3] at this; exact this
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_right a2 (pow_nonneg (yy_nonneg p) K)
    refine (sum_le_sum e1).trans ?_
    rw [← mul_sum]
    have e2 := later_terms (h := h) hK400
    rw [hKr, Real.sqrt_sq hL0.le, ← hLdef, div_self hL0.ne'] at e2
    have e3 : ∑ p ∈ Am h, yy p ^ K ≤ 5 := e2.trans (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left e3 (show 0 ≤ L ^ 2 / 16 by positivity), sq_nonneg L]
  -- the first terms
  have hF : ∑ n ∈ range 400, ∑ p ∈ Am h, yy p ^ n ≤ L ^ 3 * (149304972 / 100000000) := by
    refine (sum_le_sum fun n hn => first_terms (h := h) (n := n) (by have := mem_range.1 hn; omega)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left Wk_sum (by positivity)
  -- the later terms
  have hT : ∑ n ∈ Ico 400 K, ∑ p ∈ Am h, yy p ^ n ≤ 241067 / 1000000 * (10001 / 10000) * L ^ 3 * (2 / (19974 / 1000)) + 50000 * L * (2 * L) := by
    have e1 : ∀ n ∈ Ico 400 K, ∑ p ∈ Am h, yy p ^ n
        ≤ 241067 / 1000000 * (10001 / 10000) * L ^ 3 * (1 / ((n : ℝ) * √(n : ℝ))) + 50000 * L * (1 / √(n : ℝ)) := fun n hn => by
      have hn' := (mem_Ico.1 hn).1
      have hnr : (400 : ℝ) ≤ n := by exact_mod_cast hn'
      have hn0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
      have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ n by linarith)
      refine (later_terms (h := h) hn').trans ?_
      rw [← hLdef]
      set v := L / √(n : ℝ) with hv
      have hv0 : 0 ≤ v := by positivity
      have e2 : L ^ 3 * (1 / ((n : ℝ) * √(n : ℝ))) = v ^ 3 := by
        rw [hv, div_pow, ← hsq]; rw [Real.sqrt_sq hn0.le]; field_simp
      have e3 : L * (1 / √(n : ℝ)) = v := by rw [hv]; ring
      have e4 : 241067 / 1000000 * (10001 / 10000) * L ^ 3 * (1 / ((n : ℝ) * √(n : ℝ))) + 50000 * L * (1 / √(n : ℝ))
          = 241067 / 1000000 * (10001 / 10000) * v ^ 3 + 50000 * v := by rw [← e2, ← e3]; ring
      rw [e4]
      have e5 := mul_nonneg hv0 (sq_nonneg (49397 / 100000 * v / 100 - 150))
      nlinarith [pow_nonneg hv0 3]
    refine (sum_le_sum e1).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    obtain ⟨b1, b2⟩ := sum_steps (M := 400) (N := K) (by norm_num) hK400
    have hs : (19974 / 1000 : ℝ) ≤ √(((400 : ℕ) : ℝ) - 1) := Real.le_sqrt_of_sq_le (by norm_num)
    have b3 : ∑ n ∈ Ico 400 K, 1 / ((n : ℝ) * √(n : ℝ)) ≤ 2 / (19974 / 1000) := by
      refine b2.trans ((sub_le_self _ (by positivity)).trans ?_)
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs
    have b4 : ∑ n ∈ Ico 400 K, 1 / √(n : ℝ) ≤ 2 * L := by
      refine b1.trans ((sub_le_self _ (by positivity)).trans ?_)
      have : √((K : ℝ) - 1) ≤ √((K : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      rw [hKr, Real.sqrt_sq hL0.le] at this
      rw [hKr]; linarith
    exact add_le_add (mul_le_mul_of_nonneg_left b3 (by positivity)) (mul_le_mul_of_nonneg_left b4 (by positivity))
  have hS := split_sum (h := h) K
  rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le 400) hK400, ← range_eq_Ico] at hS
  rw [h1, hS]
  have hV : 10000000000 * L ^ 2 ≤ L ^ 3 := by nlinarith [mul_le_mul_of_nonneg_right hL (sq_nonneg L)]
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hq : 50000 * L * (2 * L) = 100000 * L ^ 2 := by ring
  rw [hq] at hT
  norm_num at hT hF ⊢
  linarith
end torus
end Potts.LS

namespace Potts
open Finset

/-- `G(0) ≤ 0.25287` on all tori of side `2 n ≥ 10¹⁰`. -/
theorem green_bound_sharp {n : ℕ} [NeZero n] (hn : 5000000000 ≤ n) : green n ≤ 25287 / 100000 := by
  have h := LS.green_le_sharp (h := n) hn
  have hV := Vo_pos (d := 3) (n := n)
  have h2 : ∑ q ∈ univ.erase (0 : Tor 3 n), 1 / eps q ≤ 25287 / 100000 * Vo 3 n := by
    rw [Vo_three]; simp only [eps_LS]; exact h
  rw [green, inv_mul_le_iff₀ hV]; linarith

end Potts

#print axioms Potts.green_bound_sharp
