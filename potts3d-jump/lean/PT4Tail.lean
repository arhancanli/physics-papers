/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PT4Walk
import PT2Number

/-!
# The remainder of the Green function is small

`rg_small`: for every `ε > 0` there is a number `M` of steps with `rg n M ≤ ε` on all large tori. The estimates are those of `green_le_sharp` (heat kernel).
-/

open Finset Filter Topology

namespace Potts.LS
variable {h : ℕ} [NeZero h]

theorem tail_le {M : ℕ} (hM : 400 ≤ M) (hMh : M ≤ (2 * h) ^ 2) :
    ∑ q ∈ univ.erase (0 : Tr (2 * h)), (1 - eps q / 6) ^ (2 * M) / eps q
      ≤ 1 / 10 * ((2 * h : ℕ) : ℝ) ^ 3 / √((M : ℝ) - 1) + 20000 * ((2 * h : ℕ) : ℝ) ^ 2 := by
  set L : ℝ := ((2 * h : ℕ) : ℝ) with hLdef
  have hL0 : 0 < L := by rw [hLdef]; exact_mod_cast NeZero.pos (2 * h)
  have hL1 : 1 ≤ L := by rw [hLdef]; exact_mod_cast NeZero.pos (2 * h)
  have h1 : ∑ q ∈ univ.erase (0 : Tr (2 * h)), (1 - eps q / 6) ^ (2 * M) / eps q = ∑ q ∈ Am h, yy q ^ M / eps q + 1 / 12 := by
    have e : (univ.erase (0 : Tr (2 * h))).erase (pip h) = Am h := by
      ext p; rw [mem_Am, mem_erase, mem_erase]; simp only [mem_univ, and_true]; exact and_comm
    rw [← sum_erase_add _ _ (mem_erase.2 ⟨pip_ne, mem_univ (pip h)⟩), e]
    have h2 := eps_shift (h := h) 0
    rw [zero_add, eps_zero, sub_zero] at h2
    rw [h2]
    refine congrArg₂ (· + ·) (sum_congr rfl fun q _ => by rw [yy, pow_mul]) ?_
    rw [pow_mul]; norm_num
  set K : ℕ := (2 * h) ^ 2 with hK
  have hK400 : 400 ≤ K := hM.trans hMh
  have hKr : (K : ℝ) = L ^ 2 := by rw [hK, hLdef]; push_cast; ring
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
  have hs : 0 < √((M : ℝ) - 1) := Real.sqrt_pos.2 (sub_pos.2 (by exact_mod_cast (show 1 < M by omega)))
  have hT : ∑ n ∈ Ico M K, ∑ p ∈ Am h, yy p ^ n ≤ 241067 / 1000000 * (10001 / 10000) * L ^ 3 * (2 / √((M : ℝ) - 1)) + 50000 * L * (2 * L) := by
    have e1 : ∀ n ∈ Ico M K, ∑ p ∈ Am h, yy p ^ n
        ≤ 241067 / 1000000 * (10001 / 10000) * L ^ 3 * (1 / ((n : ℝ) * √(n : ℝ))) + 50000 * L * (1 / √(n : ℝ)) := fun n hn => by
      have hn' := hM.trans (mem_Ico.1 hn).1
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
    obtain ⟨b1, b2⟩ := sum_steps (M := M) (N := K) (by omega) hMh
    have b3 : ∑ n ∈ Ico M K, 1 / ((n : ℝ) * √(n : ℝ)) ≤ 2 / √((M : ℝ) - 1) := b2.trans (sub_le_self _ (by positivity))
    have b4 : ∑ n ∈ Ico M K, 1 / √(n : ℝ) ≤ 2 * L := by
      refine b1.trans ((sub_le_self _ (by positivity)).trans ?_)
      have : √((K : ℝ) - 1) ≤ √((K : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      rw [hKr, Real.sqrt_sq hL0.le] at this
      rw [hKr]; linarith
    exact add_le_add (mul_le_mul_of_nonneg_left b3 (by positivity)) (mul_le_mul_of_nonneg_left b4 (by positivity))
  have hS := (split_sum (h := h) M).symm.trans (split_sum (h := h) K)
  rw [← sum_range_add_sum_Ico _ hMh] at hS
  rw [h1]
  have h3 : 241067 / 1000000 * (10001 / 10000) * L ^ 3 * (2 / √((M : ℝ) - 1)) ≤ 6 / 10 * (L ^ 3 / √((M : ℝ) - 1)) := by
    have : 0 ≤ L ^ 3 / √((M : ℝ) - 1) := by positivity
    rw [show 241067 / 1000000 * (10001 / 10000) * L ^ 3 * (2 / √((M : ℝ) - 1)) = 241067 / 1000000 * (10001 / 10000) * 2 * (L ^ 3 / √((M : ℝ) - 1)) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) this
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
  rw [mul_div_assoc]
  linarith
end Potts.LS

namespace Potts

theorem rg_small {ε : ℝ} (hε : 0 < ε) : ∃ M : ℕ, ∀ᶠ k : ℕ in atTop, rg (2 ^ k) M ≤ ε := by
  obtain ⟨M, hM1, hM2⟩ : ∃ M : ℕ, 400 ≤ M ∧ 1 / ε ^ 2 + 1 ≤ M :=
    ⟨max 400 ⌈1 / ε ^ 2 + 1⌉₊, le_max_left _ _, (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)⟩
  refine ⟨M, ?_⟩
  have hs : 1 / ε ≤ √((M : ℝ) - 1) := Real.le_sqrt_of_sq_le (by rw [div_pow, one_pow]; linarith)
  have hL : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hL.eventually_ge_atTop (20000 / ε), hL.eventually_ge_atTop (M : ℝ)] with k h1 h2
  have h2' : M ≤ 2 ^ k := by exact_mod_cast h2
  have hMh : M ≤ (2 * 2 ^ k) ^ 2 := by nlinarith [Nat.one_le_two_pow (n := k)]
  have h := LS.tail_le (h := 2 ^ k) hM1 hMh
  have hV := Vo_pos (d := 3) (n := 2 ^ k)
  rw [rg, inv_mul_le_iff₀ hV]
  simp only [eps_LS]
  refine h.trans ?_
  rw [Vo_three]
  set L : ℝ := ((2 * 2 ^ k : ℕ) : ℝ) with hLd
  have hLr : L = 2 * 2 ^ k := by rw [hLd]; push_cast; ring
  have hL0 : 0 < L := by rw [hLr]; positivity
  have e1 : 1 / 10 * L ^ 3 / √((M : ℝ) - 1) ≤ 1 / 10 * L ^ 3 * ε := by
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hs)]
    have := mul_le_mul_of_nonneg_left hs hε.le
    rw [mul_one_div_cancel hε.ne'] at this
    have h3 := mul_le_mul_of_nonneg_left this (show 0 ≤ 1 / 10 * L ^ 3 by positivity)
    linarith
  have e2 : 20000 * L ^ 2 ≤ 1 / 2 * ε * L ^ 3 := by
    rw [div_le_iff₀ hε] at h1
    have : 20000 ≤ 1 / 2 * ε * L := by rw [hLr]; linarith
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg L)]
  nlinarith [mul_pos hε (pow_pos hL0 3)]

end Potts

#print axioms Potts.rg_small
