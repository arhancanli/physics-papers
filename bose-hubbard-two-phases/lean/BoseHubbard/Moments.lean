/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.SumRules

/-!
# Two moments of the lattice dispersion

On the torus `(ℤ/L)³` with `L ≥ 3` and `V = L³`: `∑_p ε_p = 6 V` and `∑_p ε_p² = 42 V`.
-/

namespace BoseHubbard
open Finset
open scoped ComplexConjugate

variable {L : ℕ} [NeZero L]

theorem ev_ne (hL : 3 ≤ L) (i : Fin 3) : (ev i : Tor 3 L) ≠ 0 := fun h => by
  haveI : Fact (1 < L) := ⟨by omega⟩
  have := congrFun h i
  rw [ev, Pi.single_eq_same] at this; exact one_ne_zero this
theorem ev_add_ne (hL : 3 ≤ L) (i j : Fin 3) : (ev i + ev j : Tor 3 L) ≠ 0 := fun h => by
  haveI : Fact (1 < L) := ⟨by omega⟩
  have := congrFun h i
  rw [Pi.add_apply, ev, ev, Pi.single_eq_same, Pi.zero_apply] at this
  by_cases hij : i = j
  · subst hij
    rw [Pi.single_eq_same] at this
    have h2 : ((2 : ℕ) : ZMod L) = 0 := by push_cast; rw [← this]; norm_num
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 L).mp h2)
    omega
  · rw [Pi.single_eq_of_ne hij, add_zero] at this; exact one_ne_zero this
theorem ev_sub_ne (hL : 3 ≤ L) {i j : Fin 3} (hij : i ≠ j) : (ev i - ev j : Tor 3 L) ≠ 0 := fun h => by
  haveI : Fact (1 < L) := ⟨by omega⟩
  have := congrFun h i
  rw [Pi.sub_apply, ev, ev, Pi.single_eq_same, Pi.zero_apply, Pi.single_eq_of_ne hij, sub_zero] at this
  exact one_ne_zero this

theorem sum_re (z : Tor 3 L) : ∑ p : Tor 3 L, (chr p z).re = if z = 0 then (L : ℝ) ^ 3 else 0 := by
  rw [← Complex.re_sum, chr_sum]; split_ifs
  · rw [Complex.ofReal_re, Vol_eq]
  · rfl

theorem sum_rr (hL : 3 ≤ L) (i j : Fin 3) :
    ∑ p : Tor 3 L, (chr p (ev i)).re * (chr p (ev j)).re = if i = j then (L : ℝ) ^ 3 / 2 else 0 := by
  have h : ∀ p : Tor 3 L, (chr p (ev i)).re * (chr p (ev j)).re = ((chr p (ev i + ev j)).re + (chr p (ev i - ev j)).re) / 2 := fun p => by
    rw [sub_eq_add_neg, chr_add, chr_add, chr_neg_right, chr_neg, Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  simp only [h]
  rw [← sum_div, sum_add_distrib, sum_re, sum_re, if_neg (ev_add_ne hL i j)]
  by_cases hij : i = j
  · subst hij; rw [sub_self, if_pos rfl, if_pos rfl]; ring
  · rw [if_neg (ev_sub_ne hL hij), if_neg hij]; ring

theorem mom1 (hL : 3 ≤ L) : ∑ p : Tor 3 L, eps p = 6 * (L : ℝ) ^ 3 := by
  have h : ∀ p : Tor 3 L, eps p = 6 - 2 * ∑ j, (chr p (ev j)).re := fun p => by
    rw [eps_eq, Fin.sum_univ_three, Fin.sum_univ_three]; ring
  simp only [h]
  rw [sum_sub_distrib, ← mul_sum, sum_comm]
  simp only [sum_re, if_neg (ev_ne hL _)]
  have hV : (Fintype.card (Tor 3 L) : ℝ) = (L : ℝ) ^ 3 := Vol_eq (d := 3) (L := L)
  rw [sum_const, card_univ, nsmul_eq_mul, hV]; simp; ring

theorem mom2 (hL : 3 ≤ L) : ∑ p : Tor 3 L, eps p ^ 2 = 42 * (L : ℝ) ^ 3 := by
  have h : ∀ p : Tor 3 L, eps p ^ 2 = 36 - 24 * ∑ j, (chr p (ev j)).re + 4 * ∑ i, ∑ j, (chr p (ev i)).re * (chr p (ev j)).re := fun p => by
    rw [eps_eq]; simp only [Fin.sum_univ_three]; ring
  simp only [h]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_comm, sum_comm (s := univ) (t := (univ : Finset (Fin 3)))]
  simp only [sum_comm (s := (univ : Finset (Tor 3 L))) (t := (univ : Finset (Fin 3))), sum_re, sum_rr hL, if_neg (ev_ne hL _)]
  have hV : (Fintype.card (Tor 3 L) : ℝ) = (L : ℝ) ^ 3 := Vol_eq (d := 3) (L := L)
  rw [sum_const, card_univ, nsmul_eq_mul, hV]
  simp only [Fin.sum_univ_three]; norm_num; ring
end BoseHubbard
