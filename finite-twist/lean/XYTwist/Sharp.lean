/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYTwist.Line

/-!
# Three dimensions with `L ≥ 10⁶` and the additive constant `7/20`

`Potts.LS.green_le_million`: `∑_{q ≠ 0} 1/ε_q ≤ 0.27 L³` for even `L ≥ 10⁶` (the proof of `green_le_sharp` in PT2Number with other numbers at the end).
`XYT.twist_cost_million`: `E(φ) ≥ E(0) + φ² L / 400 - 7/20`.
-/

open Finset

namespace Potts.LS
variable {h : ℕ} [NeZero h]

theorem green_le_million (hh : 500000 ≤ h) :
    ∑ q ∈ univ.erase (0 : Tr (2 * h)), 1 / eps q ≤ 27 / 100 * ((2 * h : ℕ) : ℝ) ^ 3 := by
  set L : ℝ := ((2 * h : ℕ) : ℝ) with hLdef
  have hL : (1000000 : ℝ) ≤ L := by rw [hLdef]; exact_mod_cast (show 1000000 ≤ 2 * h by omega)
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
  have hV : 1000000 * L ^ 2 ≤ L ^ 3 := by nlinarith [mul_le_mul_of_nonneg_right hL (sq_nonneg L)]
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hq : 50000 * L * (2 * L) = 100000 * L ^ 2 := by ring
  rw [hq] at hT
  norm_num at hT hF ⊢
  linarith
end Potts.LS

open Matrix
open scoped ComplexConjugate

namespace XYT
/-- The sum with the twist from the sum without twist. -/
theorem lattice_of {g : ℝ} (L : ℕ) [NeZero L] (hL : Even L) (hgr : ∑ q ∈ univ.erase (0 : Site 3 L), 1 / Potts.LS.eps q ≤ g * (L : ℝ) ^ 3)
    (φ : ℝ) (h0 : φ ≠ 0) (hφ : |φ| ≤ Real.pi) :
    ∑ q : Site 3 L, 1 / lq L φ q ≤ g * (L : ℝ) ^ 3 + 5 / 2 / (2 - 2 * Real.cos (φ / L)) := by
  have hsharp := hgr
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

/-- **Smaller size, smaller additive constant**: `E(φ) ≥ E(0) + φ² L / 400 - 7/20` for even `L ≥ 10⁶`, `|φ| ≤ π`, `d = 3`. -/
theorem twist_cost_million : TwistCost (1 / 400) (7 / 20) 1000000 := by
  intro L _ hL hL₀ φ hφ E₀ E h₀ hE
  have hL1 : (1000000 : ℝ) ≤ L := by exact_mod_cast hL₀
  have hLp : (0 : ℝ) < L := by linarith
  by_cases h0 : φ = 0
  · have := diamagnetic hL h₀ _ hE
    subst h0; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul]; linarith
  have hS : ∑ q : Site 3 L, 1 / lq L φ q ≤ 27 / 100 * (L : ℝ) ^ 3 + 5 / 2 / (2 - 2 * Real.cos (φ / L)) := by
    refine lattice_of L hL ?_ φ h0 hφ
    obtain ⟨n, rfl⟩ : ∃ n, L = 2 * n := by obtain ⟨n, hn⟩ := hL; exact ⟨n, by omega⟩
    haveI : NeZero n := ⟨by rintro rfl; omega⟩
    exact Potts.LS.green_le_million (h := n) (by omega)
  set l₁ : ℝ := 2 - 2 * Real.cos (φ / L) with hl₁
  -- size of `l₁`
  have hx0 : φ / L ≠ 0 := div_ne_zero h0 hLp.ne'
  have hx : |φ / L| ≤ 1 / 250000 := by
    rw [abs_div, abs_of_pos hLp, div_le_iff₀ hLp]
    have := Real.pi_le_four; linarith
  have hx2 : (φ / L) ^ 2 ≤ 1 / 1000000 := by rw [← sq_abs]; nlinarith [abs_nonneg (φ / L)]
  have hxp : 0 < (φ / L) ^ 2 := by positivity
  have hb := abs_le.1 (Real.cos_bound (x := φ / L) (by linarith))
  have hx4 : |φ / L| ^ 4 = (φ / L) ^ 2 * (φ / L) ^ 2 := by rw [← sq_abs (φ / L)]; ring
  rw [hx4] at hb
  have hl_lo : 999 / 1000 * (φ / L) ^ 2 ≤ l₁ := by rw [hl₁]; nlinarith [hb.2]
  have hl_hi : l₁ ≤ 1 / 100000 := by rw [hl₁]; nlinarith [hb.1]
  have hl : 0 < l₁ := lt_of_lt_of_le (by positivity) hl_lo
  have hj : ∀ q : Site 3 L, l₁ ≤ lq L φ q := by
    intro q
    unfold lq
    rw [Fin.sum_univ_three, if_pos rfl]
    have h1 := cos_low (ZMod.val_lt (q 0)) hφ
    have h2 := Real.cos_le_one ((if (1 : Fin 3) = 0 then φ / L else 0) + 2 * Real.pi * (q 1).val / L)
    have h3 := Real.cos_le_one ((if (2 : Fin 3) = 0 then φ / L else 0) + 2 * Real.pi * (q 2).val / L)
    rw [hl₁]; linarith
  have key := (plane (d := 3) (L := L) fun μ => if μ = 0 then φ / L else 0).final_bound hL h₀ hE rfl hl hj
    (X := l₁ / 20) (β := 1 / 11) (by positivity) (by norm_num) (by linarith) (by norm_num)
  change _ + _ - _ * (∑ q : Site 3 L, 1 / lq L φ q - _ + _) ≤ E at key
  have hV : ((Fintype.card (Site 3 L) : ℕ) : ℝ) = (L : ℝ) ^ 3 := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; ring
  rw [hV] at key
  set Sig : ℝ := ∑ q : Site 3 L, 1 / lq L φ q with hSig
  have hV0 : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
  have hKl : 0 ≤ 5 / 2 / l₁ := div_nonneg (by norm_num) hl.le
  -- the noise
  have n1 : l₁ / 20 / (4 * (1 / 11) * (1 - 1 / 11 * (l₁ / 20))) ≤ l₁ * (13751 / 100000) := by
    rw [div_le_iff₀ (by nlinarith)]; nlinarith
  have n0 : 0 ≤ l₁ / 20 / (4 * (1 / 11) * (1 - 1 / 11 * (l₁ / 20))) := div_nonneg (by linarith) (by nlinarith)
  have n2 : Sig - 2 * (1 / 11) * (L : ℝ) ^ 3 + 2 * ((3 : ℕ) : ℝ) * (1 / 11) ^ 2 * (L : ℝ) ^ 3 ≤ 13777 / 100000 * (L : ℝ) ^ 3 + 5 / 2 / l₁ := by
    push_cast; linarith
  have hM : 0 ≤ 13777 / 100000 * (L : ℝ) ^ 3 + 5 / 2 / l₁ := by positivity
  have n3 := mul_le_mul_of_nonneg_left n2 n0
  have n4 := mul_le_mul_of_nonneg_right n1 hM
  have n5 : l₁ * (13751 / 100000) * (13777 / 100000 * (L : ℝ) ^ 3 + 5 / 2 / l₁) = 13751 / 100000 * (13777 / 100000) * (l₁ * (L : ℝ) ^ 3) + 13751 / 100000 * (5 / 2) := by
    field_simp
  have n6 : 999 / 1000 * (φ ^ 2 * L) ≤ l₁ * (L : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_right hl_lo hV0.le
    have e : 999 / 1000 * (φ / L) ^ 2 * (L : ℝ) ^ 3 = 999 / 1000 * (φ ^ 2 * L) := by field_simp
    linarith
  have n7 : l₁ / 20 * (L : ℝ) ^ 3 * (1 - l₁ / 20 / (2 * l₁) - 2 * (1 / 11) * ((3 : ℕ) : ℝ)) = 189 / 8800 * (l₁ * (L : ℝ) ^ 3) := by
    push_cast; field_simp; norm_num
  rw [n7] at key
  have n8 : 0 ≤ φ ^ 2 * L := by positivity
  linarith
end XYT
