/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Twice
import RotatorCurrents.Pieces
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Sums over all multigraphs: the law of the walk

A finite graph has the edges `E₀` with ends `src e`, `tgt e` and couplings `b e`. A multigraph with `n` labelled edges is a sequence `f : Fin n → E₀`
with the weight `∏ (b (f i) / 2) / n!`; the sequences with given multiplicities `S_e` together have the weight `∏ (b_e / 2) ^ S_e / S_e!`. All sums
converge absolutely. -/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical Nat

namespace RotatorCurrents

noncomputable section

variable {V E₀ : Type*} [Fintype V] [Fintype E₀] (src tgt : E₀ → V) (b : E₀ → ℝ)

/-- Positions of the half-edges of the multigraph `f`: the half `false` of the edge `i` lies at the source of `f i`, the half `true` at its target. -/
def posOf {n : ℕ} (f : Fin n → E₀) : Half (Fin n) → V := fun h => if h.2 then tgt (f h.1) else src (f h.1)

/-- Weight of a multigraph. -/
def wt {n : ℕ} (f : Fin n → E₀) : ℝ := (∏ i, b (f i) / 2) / n !

/-- Weighted sum over all multigraphs. -/
def total (F : ∀ n, (Fin n → E₀) → ℝ) : ℝ := ∑' n, ∑ f : Fin n → E₀, wt b f * F n f

/-- `Z_s`: the weighted number of currents with divergence `s`. -/
def Zc (s : V → ℤ) : ℝ := total b fun _ f => ((orient (posOf src tgt f) s).card : ℝ)

/-- Mean of the product of the spins with the charges `s`: `Z_s / Z_0`. That it is the mean in the spin model is the theorem `spin_integral`. -/
def corr (s : V → ℤ) : ℝ := Zc src tgt b s / Zc src tgt b 0

/-- Probability of an event `P` that depends on the multigraph and the matching: the current has the law `w(n) / Z_s` on divergence `s`, and given the
current the matching is uniform among those that are maximal outside `U` and leave the vertices of `U` unmatched. -/
def prob (U : Set V) (s : V → ℤ) (P : ∀ n, (Half (Fin n) → V) → (Half (Fin n) → Half (Fin n)) → Prop) : ℝ :=
  total b (fun n f => (((cfg (posOf src tgt f) U s).filter fun c => P n (posOf src tgt f) c.2).card : ℝ) / choicesOff (posOf src tgt f) U s)
    / Zc src tgt b s

variable {src tgt b}

lemma summable_total {F : ∀ n, (Fin n → E₀) → ℝ} (hF : ∀ n f, |F n f| ≤ 2 ^ n) : Summable fun n => ∑ f : Fin n → E₀, wt b f * F n f := by
  refine Summable.of_norm_bounded (g := fun n => (∑ e, |b e|) ^ n / n !) (Real.summable_pow_div_factorial _) fun n => ?_
  rw [Fintype.sum_pow, sum_div]
  refine norm_sum_le_of_le _ fun f _ => ?_
  have h1 : |wt b f| = (∏ i, |b (f i)|) / 2 ^ n / n ! := by
    rw [wt, abs_div, Finset.abs_prod, Nat.abs_cast]
    congr 1
    simp only [abs_div, prod_div_distrib, prod_const, Finset.card_univ, Fintype.card_fin, abs_two]
  rw [Real.norm_eq_abs, abs_mul, h1]
  calc _ ≤ (∏ i, |b (f i)|) / 2 ^ n / n ! * 2 ^ n := mul_le_mul_of_nonneg_left (hF n f) (by positivity)
    _ = _ := by field_simp

lemma wt_nonneg (hb : ∀ e, 0 ≤ b e) {n : ℕ} (f : Fin n → E₀) : 0 ≤ wt b f :=
  div_nonneg (prod_nonneg fun i _ => div_nonneg (hb _) (by norm_num)) (by positivity)

lemma total_mono (hb : ∀ e, 0 ≤ b e) {F G : ∀ n, (Fin n → E₀) → ℝ} (hF : ∀ n f, |F n f| ≤ 2 ^ n) (hG : ∀ n f, |G n f| ≤ 2 ^ n)
    (H : ∀ n f, F n f ≤ G n f) : total b F ≤ total b G :=
  (summable_total hF).tsum_le_tsum (fun n => sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (H n f) (wt_nonneg hb f)) (summable_total hG)

lemma total_nonneg (hb : ∀ e, 0 ≤ b e) {F : ∀ n, (Fin n → E₀) → ℝ} (H : ∀ n f, 0 ≤ F n f) : 0 ≤ total b F :=
  tsum_nonneg fun n => sum_nonneg fun f _ => mul_nonneg (wt_nonneg hb f) (H n f)

lemma orient_le {n : ℕ} (f : Fin n → E₀) (s : V → ℤ) : |((orient (posOf src tgt f) s).card : ℝ)| ≤ 2 ^ n := by
  rw [Nat.abs_cast]
  have := card_le_univ (orient (posOf src tgt f) s)
  simp only [Fintype.card_pi, Fintype.card_bool, prod_const, Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this

lemma Zc_nonneg (hb : ∀ e, 0 ≤ b e) (s : V → ℤ) : 0 ≤ Zc src tgt b s := total_nonneg hb fun _ _ => Nat.cast_nonneg _

lemma choicesOff_pos {E : Type*} [Fintype E] (pos : Half E → V) (U : Set V) (s : V → ℤ) : 0 < choicesOff pos U s :=
  prod_pos fun v _ => by
    rw [choices, pos_iff_ne_zero, Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega

lemma ratio_le {n : ℕ} (f : Fin n → E₀) (U : Set V) (s : V → ℤ) (P : (E : (Fin n → Bool) × (Half (Fin n) → Half (Fin n))) → Prop) :
    (((cfg (posOf src tgt f) U s).filter P).card : ℝ) / choicesOff (posOf src tgt f) U s ≤ (orient (posOf src tgt f) s).card := by
  rw [div_le_iff₀ (by exact_mod_cast choicesOff_pos _ _ _)]
  have := card_filter_le (cfg (posOf src tgt f) U s) P
  rw [card_cfg] at this
  exact_mod_cast this

lemma ratio_abs {n : ℕ} (f : Fin n → E₀) (U : Set V) (s : V → ℤ) (P : (E : (Fin n → Bool) × (Half (Fin n) → Half (Fin n))) → Prop) :
    |(((cfg (posOf src tgt f) U s).filter P).card : ℝ) / choicesOff (posOf src tgt f) U s| ≤ 2 ^ n := by
  rw [abs_of_nonneg (by positivity)]
  exact (ratio_le f U s P).trans ((le_abs_self _).trans (orient_le f s))

/-- `Z_0 > 0`: the empty current has weight one. -/
lemma Zc_zero_pos (hb : ∀ e, 0 ≤ b e) : 0 < Zc src tgt b 0 := by
  have h1 := (summable_total (b := b) fun n f => orient_le (src := src) (tgt := tgt) f 0).le_tsum 0
    (fun n _ => sum_nonneg fun f _ => mul_nonneg (wt_nonneg hb f) (Nat.cast_nonneg _))
  have h2 : ∀ f : Fin 0 → E₀, wt b f * ((orient (posOf src tgt f) (0 : V → ℤ)).card : ℝ) = 1 := fun f => by
    have : orient (posOf src tgt f) (0 : V → ℤ) = univ := by
      ext a; simp only [mem_orient, mem_univ, iff_true]
      funext v; rw [div]; exact sum_eq_zero fun h _ => h.1.elim0
    rw [this, wt]; simp
  rw [sum_congr rfl fun f _ => h2 f] at h1
  refine lt_of_lt_of_le ?_ h1
  simp

lemma corr_zero (hb : ∀ e, 0 ≤ b e) : corr src tgt b 0 = 1 := div_self (Zc_zero_pos hb).ne'

lemma corr_nonneg (hb : ∀ e, 0 ≤ b e) (s : V → ℤ) : 0 ≤ corr src tgt b s := div_nonneg (Zc_nonneg hb s) (Zc_nonneg hb 0)

/-- `Z_s` times the probability is the weighted sum over the event. -/
lemma Zc_mul_prob (hb : ∀ e, 0 ≤ b e) (U : Set V) (s : V → ℤ) (P : ∀ n, (Half (Fin n) → V) → (Half (Fin n) → Half (Fin n)) → Prop) :
    Zc src tgt b s * prob src tgt b U s P
      = total b fun n f => (((cfg (posOf src tgt f) U s).filter fun c => P n (posOf src tgt f) c.2).card : ℝ) / choicesOff (posOf src tgt f) U s := by
  unfold prob
  by_cases h : Zc src tgt b s = 0
  · rw [h, zero_mul]
    refine le_antisymm (total_nonneg hb fun _ _ => by positivity) ?_
    rw [← h]
    exact total_mono hb (fun n f => ratio_abs f U s _) (fun n f => orient_le f s) fun n f => ratio_le f U s _
  · rw [mul_div_cancel₀ _ h]

/-- The probability lies between `0` and `1`. -/
lemma prob_mem (hb : ∀ e, 0 ≤ b e) (U : Set V) (s : V → ℤ) (P : ∀ n, (Half (Fin n) → V) → (Half (Fin n) → Half (Fin n)) → Prop) :
    0 ≤ prob src tgt b U s P ∧ prob src tgt b U s P ≤ 1 :=
  ⟨div_nonneg (total_nonneg hb fun _ _ => by positivity) (Zc_nonneg hb s),
    div_le_one_of_le₀ (total_mono hb (fun n f => ratio_abs f U s _) (fun n f => orient_le f s) fun n f => ratio_le f U s _) (Zc_nonneg hb s)⟩

/-- **Lemma 3.2.** `G(x,y) P(the walk visits v) = V(x,y;v)`, with `G(x,y) = <p_x p*_y>` and `V(x,y;v) = <p_x p_y (p*_v)²>`. -/
theorem walk_visits (hb : ∀ e, 0 ≤ b e) {x y v : V} (hxy : x ≠ y) (hx : x ≠ v) (hy : y ≠ v) :
    corr src tgt b (pt x - pt y) * prob src tgt b ∅ (pt x - pt y) (fun _ pos π => Meets pos π x v) = corr src tgt b (pt x + pt y - (2 : ℤ) • pt v) := by
  rw [corr, corr, div_mul_eq_mul_div, Zc_mul_prob hb]
  congr 1
  refine tsum_congr fun n => sum_congr rfl fun f _ => ?_
  beta_reduce
  rw [card_visit hxy hx hy, Nat.cast_mul, mul_div_cancel_right₀ _ (by exact_mod_cast (choicesOff_pos _ _ _).ne')]

/-- **Lemma 4.1 for one current.** `<s> P(the strand from i visits p before x, and then x) ≤ <s - 2p + 2x>`. -/
theorem walk_order (hb : ∀ e, 0 ≤ b e) {U : Set V} {s : V → ℤ} {i p x : V} (hp : p ∉ U) (hx : x ∉ U) (hi : i ∉ U) (hpx : p ≠ x) (sp : s p = 0) (sx : s x = 0)
    (si : s i = 1) : corr src tgt b s * prob src tgt b U s (fun _ pos π => MeetsBefore pos π i p x) ≤ corr src tgt b (s - (2 : ℤ) • pt p + (2 : ℤ) • pt x) := by
  rw [corr, corr, div_mul_eq_mul_div, Zc_mul_prob hb]
  refine div_le_div_of_nonneg_right (total_mono hb (fun n f => ratio_abs f U s _) (fun n f => orient_le f _) fun n f => ?_) (Zc_nonneg hb 0)
  rw [div_le_iff₀ (by exact_mod_cast choicesOff_pos _ _ _)]
  exact_mod_cast card_order (pos := posOf src tgt f) hp hx hi hpx sp sx si

end

end RotatorCurrents
