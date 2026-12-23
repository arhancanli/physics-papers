/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PT4Fk

/-!
# Two correlation inequalities for the Potts model with a ghost

`S F = ∑_s G(s) F(s)`, `G(s) = ∏_e (1 + j_e 1[equal colours at the ends of e])`, `I a b s = 1` if `s` has equal colours at `a` and `b`, else 0.

* `ghost_lower`, `ghost_upper`: for three points `a, b, c` (later `b` is the ghost) the mean of `I a c` lies between a function of the means of `I a b` and
  `I b c` and this function plus `q` times the covariance of `I a b` and `I b c` (written out in the statement);
* `three_point`: if `b, c` are the ends of an edge of weight `w` and `K w ≥ w + q`, then `K (I a b + I b c) - I a c` is positively correlated with `I` of every edge.
  This replaces the uniqueness of the infinite cluster in the paper: the correlation of two points is controlled along a path by the energy.
-/

open Finset Function

namespace Potts.FK
variable {V C E : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]
variable (o : C) (src tgt : E → Option V) {j : E → ℝ}

/-- Indicator of equal colours. -/
def I (a b : Option V) (s : V → C) : ℝ := if ex o s a = ex o s b then 1 else 0

/-- The sum with the Gibbs weight. -/
noncomputable def S (j : E → ℝ) (F : (V → C) → ℝ) : ℝ := ∑ s, Gs o src tgt j s * F s

theorem S_add (F F' : (V → C) → ℝ) : S o src tgt j (fun s => F s + F' s) = S o src tgt j F + S o src tgt j F' := by
  simp only [S, mul_add, sum_add_distrib]
theorem S_mul (k : ℝ) (F : (V → C) → ℝ) : S o src tgt j (fun s => k * F s) = k * S o src tgt j F := by
  simp only [S, mul_sum]; exact sum_congr rfl fun s _ => by ring

theorem Gs_pos (hj : ∀ e, 0 ≤ j e) (s : V → C) : 0 < Gs o src tgt j s :=
  prod_pos fun e _ => by have := hj e; split_ifs <;> linarith

omit [Fintype V] [DecidableEq V] [Fintype C] in
theorem sum_I (H : Finset (V → C)) (a b : Option V) : ∑ s ∈ H, I o a b s = (eqs o H a b).card := by
  simp only [I, eqs, sum_boole]

omit [Fintype V] [DecidableEq V] [Fintype C] in
theorem sum_II (H : Finset (V → C)) (a b c : Option V) : ∑ s ∈ H, I o a b s * I o a c s = (eqs o (eqs o H a b) a c).card := by
  simp only [eqs, card_filter, sum_filter, I]; push_cast
  refine sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

/-- Sums with the Gibbs weight are sums over open edges. -/
theorem S_one : S o src tgt j (fun _ : V → C => 1) = ∑ A, mu (V := V) o src tgt j A := by
  rw [S, expand]; exact sum_congr rfl fun A _ => by rw [mu]; simp

theorem S_I (a b : Option V) : S o src tgt j (I o a b) = ∑ A, mu (V := V) o src tgt j A * ra o (Hc o src tgt A) a b := by
  rw [S, expand]; exact sum_congr rfl fun A _ => by rw [mu, sum_I, mul_assoc, ra_mul (Hc_cl o src tgt A)]

theorem S_II (a b c : Option V) :
    S o src tgt j (fun s => I o a b s * I o a c s) = ∑ A, mu (V := V) o src tgt j A * ra3 o (Hc o src tgt A) a b c := by
  rw [S, expand]
  refine sum_congr rfl fun A _ => ?_
  have h1 := ra_mul (Hc_cl (V := V) o src tgt A) a b
  have h2 := ra_mul ((Hc_cl (V := V) o src tgt A).join a b) a c
  rw [mu, sum_II, ra3, ← h2, ← h1]; ring

theorem ra_edge_mono (a b : Option V) : Monotone fun A : Finset E => ra o (Hc (V := V) o src tgt A) a b := fun A B h =>
  ra_mono (Hc_cl o src tgt A) (Hc_cl o src tgt B) (Hc_anti o src tgt h) a b

section two
variable (hj : ∀ e, 0 ≤ j e) (hq : 2 ≤ Fintype.card C) (a b c : Option V)
include hj

/-- `∑ μ r_ab r_bc ≥ ⟨I a b⟩ ⟨I b c⟩ Z`. -/
theorem two_fkg : S o src tgt j (I o a b) * S o src tgt j (I o b c)
    ≤ S o src tgt j (fun _ : V → C => 1) * ∑ A, mu (V := V) o src tgt j A * (ra o (Hc o src tgt A) a b * ra o (Hc o src tgt A) b c) := by
  rw [S_one, S_I, S_I]
  exact fk_fkg o src tgt hj (fun A => ra_nonneg _ _ _ _) (fun A => ra_nonneg _ _ _ _) (ra_edge_mono o src tgt a b) (ra_edge_mono o src tgt b c)

include hq

/-- Lower bound for the probability of equal colours at `a` and `c`; `p = 1/q`, `x, y` the means of `I a b`, `I b c`. -/
theorem ghost_lower {p x y z Z : ℝ} (hp : p = 1 / Fintype.card C) (hZ : Z = S o src tgt j (fun _ : V → C => 1)) (hx : S o src tgt j (I o a b) = x * Z)
    (hy : S o src tgt j (I o b c) = y * Z) (hz : S o src tgt j (I o a c) = z * Z) : p + (x - p) * (y - p) / (1 - p) ≤ z := by
  have hq' : (2 : ℝ) ≤ Fintype.card C := by exact_mod_cast hq
  have hp0 : 0 < p := by rw [hp]; positivity
  have hp1 : p ≤ 1 / 2 := by rw [hp]; exact one_div_le_one_div_of_le two_pos hq'
  have hZ0 : 0 < Z := by rw [hZ]; exact sum_pos (fun s _ => mul_pos (Gs_pos o src tgt hj s) one_pos) ⟨fun _ => o, mem_univ _⟩
  have h1 := two_fkg o src tgt hj a b c
  rw [hx, hy, ← hZ] at h1
  have h2 : ∑ A, mu (V := V) o src tgt j A * (ra o (Hc o src tgt A) a b * ra o (Hc o src tgt A) b c)
      ≤ (1 - p) * (z * Z) + p * (x * Z) + p * (y * Z) - p * Z := by
    rw [← hx, ← hy, ← hz, S_I, S_I, S_I, hZ, S_one, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun A _ => ?_
    have hm := mu_nonneg (V := V) o src tgt hj A
    set M := mu (V := V) o src tgt j A
    have key : ra o (Hc (V := V) o src tgt A) a b * ra o (Hc (V := V) o src tgt A) b c
        ≤ (1 - p) * ra o (Hc (V := V) o src tgt A) a c + p * ra o (Hc (V := V) o src tgt A) a b + p * ra o (Hc (V := V) o src tgt A) b c - p := by
      rcases states (Hc_cl (V := V) o src tgt A) a b c with h | h | h | h | h <;> obtain ⟨-, -, -, e1, e2, e3, -⟩ := h <;>
        rw [e1, e2, e3] <;> (try rw [← hp]) <;> nlinarith [sq_nonneg (1 - p)]
    have := mul_le_mul_of_nonneg_left key hm
    linarith
  have h3 : x * y * Z ≤ (1 - p) * (z * Z) + p * (x * Z) + p * (y * Z) - p * Z := by
    have h4 : x * Z * (y * Z) = Z * (x * y * Z) := by ring
    rw [h4] at h1
    exact (le_of_mul_le_mul_left h1 hZ0).trans h2
  have h5 : x * y ≤ (1 - p) * z + p * x + p * y - p := by
    refine le_of_mul_le_mul_right ?_ hZ0
    linarith
  have h6 : 0 < 1 - p := by linarith
  have h7 : (x - p) * (y - p) / (1 - p) ≤ z - p := by rw [div_le_iff₀ h6]; linarith
  linarith

/-- Upper bound: `T` is the mean of `I a b · I a c`, that is, of three equal colours. -/
theorem ghost_upper {p x y z T Z : ℝ} (hp : p = 1 / Fintype.card C) (hZ : Z = S o src tgt j (fun _ : V → C => 1)) (hx : S o src tgt j (I o a b) = x * Z)
    (hy : S o src tgt j (I o b c) = y * Z) (hz : S o src tgt j (I o a c) = z * Z) (hT : S o src tgt j (fun s => I o a b s * I o a c s) = T * Z) :
    p * z ≤ T - p * (x + y - 2 * p) - (1 - 2 * p) / (1 - p) * ((x - p) * (y - p)) := by
  have hq' : (2 : ℝ) ≤ Fintype.card C := by exact_mod_cast hq
  have hp0 : 0 < p := by rw [hp]; positivity
  have hp1 : p ≤ 1 / 2 := by rw [hp]; exact one_div_le_one_div_of_le two_pos hq'
  have hZ0 : 0 < Z := by rw [hZ]; exact sum_pos (fun s _ => mul_pos (Gs_pos o src tgt hj s) one_pos) ⟨fun _ => o, mem_univ _⟩
  have h6 : 0 < 1 - p := by linarith
  set κ := (1 - 2 * p) / (1 - p) with hκ
  have hκ0 : 0 ≤ κ := div_nonneg (by linarith) h6.le
  have hκ1 : κ * (1 - p) = 1 - 2 * p := div_mul_cancel₀ _ h6.ne'
  have h1 := two_fkg o src tgt hj a b c
  rw [hx, hy, ← hZ] at h1
  have h2 : κ * ∑ A, mu (V := V) o src tgt j A * (ra o (Hc o src tgt A) a b * ra o (Hc o src tgt A) b c)
      = T * Z - p * (z * Z) - (p - κ * p) * (x * Z) - (p - κ * p) * (y * Z) + (2 * p * p - κ * p * p) * Z := by
    rw [← hx, ← hy, ← hz, ← hT, S_I, S_I, S_I, S_II, hZ, S_one, mul_sum, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib,
      ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun A _ => ?_
    set M := mu (V := V) o src tgt j A
    have key : κ * (ra o (Hc (V := V) o src tgt A) a b * ra o (Hc (V := V) o src tgt A) b c)
        = ra3 o (Hc (V := V) o src tgt A) a b c - p * ra o (Hc (V := V) o src tgt A) a c - (p - κ * p) * ra o (Hc (V := V) o src tgt A) a b
          - (p - κ * p) * ra o (Hc (V := V) o src tgt A) b c + (2 * p * p - κ * p * p) := by
      rcases states (Hc_cl (V := V) o src tgt A) a b c with h | h | h | h | h <;> obtain ⟨-, -, -, e1, e2, e3, e4⟩ := h <;>
        rw [e1, e2, e3, e4] <;> (try rw [← hp])
      · linear_combination (1 - p) * hκ1
      · ring
      · ring
      · ring
      · ring
    linear_combination M * key
  have h3 : κ * (x * y * Z) ≤ T * Z - p * (z * Z) - (p - κ * p) * (x * Z) - (p - κ * p) * (y * Z) + (2 * p * p - κ * p * p) * Z := by
    have h4 : x * Z * (y * Z) = Z * (x * y * Z) := by ring
    rw [h4] at h1
    rw [← h2]
    exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left h1 hZ0) hκ0
  have h5 : κ * (x * y) ≤ T - p * z - (p - κ * p) * x - (p - κ * p) * y + (2 * p * p - κ * p * p) := by
    refine le_of_mul_le_mul_right ?_ hZ0
    linarith
  linarith
end two

section three
variable (a b c : Option V) (w K : ℝ)

/-- The observable of the three-point inequality. -/
def Fb (s : V → C) : ℝ := K * (I o a b s + I o b c s) - I o a c s

/-- Its mean when the edge `(b, c)` of weight `w` is summed over both states. -/
noncomputable def Ph (H : Finset (V → C)) : ℝ := (∑ s ∈ H, Fb o a b c K s + w * ∑ s ∈ eqs o H b c, Fb o a b c K s) / (H.card + w * (eqs o H b c).card)

variable {w K}

omit [Fintype V] [DecidableEq V] [Fintype C] in
theorem sum_Fb {H : Finset (V → C)} (h : Cl o H) : ∑ s ∈ H, Fb o a b c K s = H.card * (K * (ra o H a b + ra o H b c) - ra o H a c) := by
  simp only [Fb, sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_I]
  rw [← ra_mul h a b, ← ra_mul h b c, ← ra_mul h a c]; ring

omit [Fintype V] [DecidableEq V] [Fintype C] in
theorem sum_Fb' {H : Finset (V → C)} (h : Cl o H) :
    ∑ s ∈ eqs o H b c, Fb o a b c K s = H.card * (K * (ra3 o H a b c + ra o H b c) - ra3 o H a b c) := by
  have h3 : ((eqs o (eqs o H b c) a b).card : ℝ) = H.card * ra3 o H a b c := by
    rw [ra3, ← mul_assoc, ra_mul h, ra_mul (h.join a b)]
    refine congrArg (fun X : Finset (V → C) => (X.card : ℝ)) ?_
    ext s; simp only [eqs, mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, h3.trans h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2.symm.trans h3⟩, h2⟩
  have h4 : eqs o (eqs o H b c) a c = eqs o (eqs o H b c) a b := by
    ext s; simp only [eqs, mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, h3.trans h2.symm⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, h3.trans h2⟩
  have h5 : eqs o (eqs o H b c) b c = eqs o H b c := filter_true_of_mem fun s hs => (mem_filter.1 hs).2
  simp only [Fb, sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_I]
  rw [h4, h5, h3, ← ra_mul h b c]; ring

omit [Fintype V] [DecidableEq V] [Fintype C] in
theorem Ph_eq {H : Finset (V → C)} (h : Cl o H) : Ph o a b c w K H
    = (K * (ra o H a b + w * ra3 o H a b c + (1 + w) * ra o H b c) - ra o H a c - w * ra3 o H a b c) / (1 + w * ra o H b c) := by
  have hH : (H.card : ℝ) ≠ 0 := by exact_mod_cast h.pos.ne'
  rw [Ph, sum_Fb o a b c h, sum_Fb' o a b c h, ← ra_mul h b c]
  rw [show (H.card : ℝ) * (K * (ra o H a b + ra o H b c) - ra o H a c) + w * (H.card * (K * (ra3 o H a b c + ra o H b c) - ra3 o H a b c))
      = H.card * (K * (ra o H a b + w * ra3 o H a b c + (1 + w) * ra o H b c) - ra o H a c - w * ra3 o H a b c) by ring,
    show (H.card : ℝ) + w * (H.card * ra o H b c) = H.card * (1 + w * ra o H b c) by ring, mul_div_mul_left _ _ hH]

omit [Fintype V] in
/-- **More open edges, larger mean.** This is where `K w ≥ w + q` is used. -/
theorem Ph_mono {H H' : Finset (V → C)} (h : Cl o H) (h' : Cl o H') (hs : H' ⊆ H) (hw : 0 < w) (hK : w + Fintype.card C ≤ K * w) :
    Ph o a b c w K H ≤ Ph o a b c w K H' := by
  have hq : (1 : ℝ) ≤ Fintype.card C := by exact_mod_cast Fintype.card_pos_iff.2 ⟨o⟩
  rw [Ph_eq o a b c h, Ph_eq o a b c h']
  set p : ℝ := 1 / Fintype.card C with hp
  have hp0 : 0 < p := by positivity
  have hp1 : 0 ≤ 1 - p := by rw [hp, sub_nonneg, div_le_one (by linarith)]; exact hq
  have hqp : (Fintype.card C : ℝ) * p = 1 := mul_one_div_cancel (zero_lt_one.trans_le hq).ne'
  have hK1 : 1 + w * p ≤ K * w * p := by linarith [mul_le_mul_of_nonneg_right hK hp0.le]
  have hwp : 0 < w * p := mul_pos hw hp0
  have hK2 : 1 ≤ K := by
    by_contra hc; push Not at hc
    nlinarith [mul_pos hwp (sub_pos.2 hc)]
  have m1 := mul_nonneg hp1 (sub_nonneg.2 hK1)
  have m2 := mul_nonneg hp1 (sub_nonneg.2 hK2)
  have m3 := mul_nonneg m2 hwp.le
  have m4 := mul_nonneg hp1 (mul_nonneg (by linarith : 0 ≤ K) hwp.le)
  have m5 := mul_nonneg hp1 (by linarith : 0 ≤ K)
  have t1 : ∀ x y : Option V, Aw o H x y → Aw o H' x y := fun x y hh s hs' => hh s (hs hs')
  have d1 : 0 < 1 + w * p := by linarith
  have d2 : 0 < 1 + w * 1 := by linarith
  have vbc : (K * (p + w * p + (1 + w) * 1) - p - w * p) / (1 + w * 1) = K * (p + 1) - p := by rw [div_eq_iff d2.ne']; ring
  have vall : (K * (1 + w * 1 + (1 + w) * 1) - 1 - w * 1) / (1 + w * 1) = 2 * K - 1 := by rw [div_eq_iff d2.ne']; ring
  rcases states h a b c with g | g | g | g | g <;> obtain ⟨a1, a2, a3, e1, e2, e3, e4⟩ := g <;>
    rcases states h' a b c with g' | g' | g' | g' | g' <;> obtain ⟨b1, b2, b3, f1, f2, f3, f4⟩ := g' <;>
    first
    | exact absurd (t1 _ _ a1) b1
    | exact absurd (t1 _ _ a2) b2
    | exact absurd (t1 _ _ a3) b3
    | (rw [e1, e2, e3, e4, f1, f2, f3, f4]; done)
    | (rw [e1, e2, e3, e4, f1, f2, f3, f4]
       simp only [← hp]
       first
       | (rw [vall, div_le_iff₀ d1]; nlinarith)
       | (rw [vbc, div_le_iff₀ d1]; nlinarith)
       | (rw [vall, vbc]; nlinarith)
       | (refine div_le_div_of_nonneg_right ?_ d1.le; nlinarith))

omit [Fintype V] in
theorem Ph_ge {H : Finset (V → C)} (h : Cl o H) (hw : 0 < w) (hK : 0 ≤ K) : -1 ≤ Ph o a b c w K H := by
  have hF : ∀ s : V → C, -1 ≤ Fb o a b c K s := fun s => by
    have h1 : ∀ x y : Option V, 0 ≤ I o x y s ∧ I o x y s ≤ 1 := fun x y => by unfold I; split_ifs <;> norm_num
    have h2 := mul_nonneg hK (add_nonneg (h1 a b).1 (h1 b c).1)
    unfold Fb; linarith [(h1 a c).2]
  have hs : ∀ H : Finset (V → C), -(H.card : ℝ) ≤ ∑ s ∈ H, Fb o a b c K s := fun H => by
    have := sum_le_sum fun s (_ : s ∈ H) => hF s
    rw [sum_const, nsmul_eq_mul] at this; linarith
  have hd : (0 : ℝ) < H.card + w * (eqs o H b c).card :=
    add_pos_of_pos_of_nonneg (by exact_mod_cast h.pos) (mul_nonneg hw.le (Nat.cast_nonneg _))
  rw [Ph, le_div_iff₀ hd]
  have := mul_le_mul_of_nonneg_left (hs (eqs o H b c)) hw.le
  linarith [hs H]

/-- Sums over the open sets that contain `e₁`. -/
theorem expand_open (hj : ∀ e, 0 ≤ j e) (e1 : E) (F : (V → C) → ℝ) :
    ∑ A : Finset E, (if e1 ∈ A then (1 : ℝ) else 0) * ((∏ e ∈ A, j e) * ∑ s ∈ Hc (V := V) o src tgt A, F s)
      = j e1 / (1 + j e1) * S o src tgt j fun s => F s * I o (src e1) (tgt e1) s := by
  have h1 := expand (V := V) o src tgt j F
  have h2 := expand (V := V) o src tgt (update j e1 0) F
  have h3 : ∀ A : Finset E, ∏ e ∈ A, update j e1 0 e = if e1 ∈ A then 0 else ∏ e ∈ A, j e := fun A => by
    split_ifs with h
    · exact prod_eq_zero h (update_self ..)
    · exact prod_congr rfl fun e he => update_of_ne (by rintro rfl; exact h he) ..
  have h4 : ∀ s : V → C, Gs o src tgt j s - Gs o src tgt (update j e1 0) s = j e1 / (1 + j e1) * (Gs o src tgt j s * I o (src e1) (tgt e1) s) := fun s => by
    have hd : (1 : ℝ) + j e1 ≠ 0 := by linarith [hj e1]
    have g1 : ∀ j' : E → ℝ, Gs o src tgt j' s = (1 + j' e1 * I o (src e1) (tgt e1) s) * ∏ e ∈ univ.erase e1, (1 + j' e * I o (src e) (tgt e) s) :=
      fun j' => (mul_prod_erase univ (fun e => 1 + j' e * I o (src e) (tgt e) s) (mem_univ e1)).symm
    have g2 : ∏ e ∈ univ.erase e1, (1 + update j e1 0 e * I o (src e) (tgt e) s) = ∏ e ∈ univ.erase e1, (1 + j e * I o (src e) (tgt e) s) :=
      prod_congr rfl fun e he => by rw [update_of_ne (ne_of_mem_erase he)]
    rw [g1 j, g1 (update j e1 0), g2, update_self]
    generalize ∏ e ∈ univ.erase e1, (1 + j e * I o (src e) (tgt e) s) = R
    have hI : I o (src e1) (tgt e1) s = 0 ∨ I o (src e1) (tgt e1) s = 1 := by unfold I; split_ifs <;> simp
    rcases hI with hI | hI <;> rw [hI]
    · ring
    · rw [div_mul_eq_mul_div, eq_div_iff hd]; ring
  have h5 : ∑ A : Finset E, (if e1 ∈ A then (1 : ℝ) else 0) * ((∏ e ∈ A, j e) * ∑ s ∈ Hc (V := V) o src tgt A, F s)
      = ∑ s, Gs o src tgt j s * F s - ∑ s, Gs o src tgt (update j e1 0) s * F s := by
    rw [h1, h2, ← sum_sub_distrib]
    refine sum_congr rfl fun A _ => ?_
    rw [h3]; split_ifs <;> ring
  rw [h5, ← sum_sub_distrib, S, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← sub_mul, h4]; ring

/-- Splitting by the state of one edge. -/
theorem sum_split (e0 : E) (U : Finset E → ℝ) : ∑ A, U A = ∑ A ∈ (univ.erase e0).powerset, (U A + U (insert e0 A)) := by
  have h : (univ : Finset (Finset E)) = (insert e0 (univ.erase e0)).powerset := by rw [insert_erase (mem_univ e0), powerset_univ]
  rw [h, sum_powerset_insert (notMem_erase e0 univ), sum_add_distrib]

/-- **The three-point inequality.** -/
theorem three_point (hj : ∀ e, 0 ≤ j e) (e0 : E) (he : (src e0 = b ∧ tgt e0 = c) ∨ (src e0 = c ∧ tgt e0 = b)) (hw : 0 < j e0)
    (hK : j e0 + Fintype.card C ≤ K * j e0) (e1 : E) (h1 : 0 < j e1) :
    S o src tgt j (Fb o a b c K) * S o src tgt j (I o (src e1) (tgt e1))
      ≤ S o src tgt j (fun _ : V → C => 1) * S o src tgt j fun s => Fb o a b c K s * I o (src e1) (tgt e1) s := by
  set w := j e0 with hwdef
  have hK0 : 0 ≤ K := by
    by_contra hc; push Not at hc
    have : (0 : ℝ) ≤ Fintype.card C := Nat.cast_nonneg _
    nlinarith [mul_neg_of_neg_of_pos hc hw]
  let H : Finset E → Finset (V → C) := fun A => Hc o src tgt A
  have cl : ∀ A, Cl o (H A) := fun A => Hc_cl o src tgt A
  have hins : ∀ A, H (insert e0 A) = eqs o (H A) b c := fun A => by
    show Hc o src tgt (insert e0 A) = _
    rw [Hc_insert]
    rcases he with ⟨e, e'⟩ | ⟨e, e'⟩
    · rw [e, e']
    · rw [e, e']; exact eqs_comm _ _ _
  let Ψ : Finset E → ℝ := fun A => Ph o a b c w K (H (A.erase e0)) + 1
  let χ : Finset E → ℝ := fun A => if e1 ∈ A then 1 else 0
  have hΨ0 : ∀ A, 0 ≤ Ψ A := fun A => by have := Ph_ge o a b c (cl (A.erase e0)) hw hK0; show 0 ≤ Ph _ _ _ _ _ _ _ + 1; linarith
  have hχ0 : ∀ A, 0 ≤ χ A := fun A => by show 0 ≤ (if _ then _ else _ : ℝ); split_ifs <;> norm_num
  have hΨm : Monotone Ψ := fun A B hAB => add_le_add_left (Ph_mono o a b c (cl _) (cl _) (Hc_anti o src tgt (erase_subset_erase e0 hAB)) hw hK) 1
  have hχm : Monotone χ := fun A B hAB => by
    show (if e1 ∈ A then (1 : ℝ) else 0) ≤ if e1 ∈ B then 1 else 0
    by_cases h : e1 ∈ A
    · rw [if_pos h, if_pos (hAB h)]
    · rw [if_neg h]; split_ifs <;> norm_num
  have main := fk_fkg (V := V) o src tgt hj hΨ0 hχ0 hΨm hχm
  -- the sum of `Ψ` over both states of `e₀`
  let F1 : (V → C) → ℝ := fun s => Fb o a b c K s + 1
  have cardsum : ∀ X : Finset (V → C), ∑ s ∈ X, F1 s = ∑ s ∈ X, Fb o a b c K s + X.card := fun X => by
    simp only [F1, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  have pair : ∀ A, (H A).card * (Ph o a b c w K (H A) + 1) + w * (H (insert e0 A)).card * (Ph o a b c w K (H A) + 1)
      = ∑ s ∈ H A, F1 s + w * ∑ s ∈ H (insert e0 A), F1 s := fun A => by
    have hd : (0 : ℝ) < (H A).card + w * (eqs o (H A) b c).card :=
      add_pos_of_pos_of_nonneg (by exact_mod_cast (cl A).pos) (mul_nonneg hw.le (Nat.cast_nonneg _))
    have h0 : Ph o a b c w K (H A) * ((H A).card + w * (eqs o (H A) b c).card)
        = ∑ s ∈ H A, Fb o a b c K s + w * ∑ s ∈ eqs o (H A) b c, Fb o a b c K s := div_mul_cancel₀ _ hd.ne'
    rw [hins, cardsum, cardsum]; linear_combination h0
  have one : ∀ A, (H (insert e0 A)).card * (Ph o a b c w K (H A) + 1) ≤ ∑ s ∈ H (insert e0 A), F1 s := fun A => by
    have h2 := Ph_mono o a b c (cl A) (cl (insert e0 A)) (Hc_anti o src tgt (subset_insert _ _)) hw hK
    have h3 : (H (insert e0 A)).card * Ph o a b c w K (H (insert e0 A)) = ∑ s ∈ H (insert e0 A), Fb o a b c K s := by
      have h5 : eqs o (H (insert e0 A)) b c = H (insert e0 A) := by rw [hins]; exact filter_true_of_mem fun s hs => (mem_filter.1 hs).2
      have h6 : (0 : ℝ) < (H (insert e0 A)).card := by exact_mod_cast (cl (insert e0 A)).pos
      rw [Ph, h5, mul_div_assoc', div_eq_iff (add_pos h6 (mul_pos hw h6)).ne']; ring
    rw [cardsum, ← h3]
    have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (H (insert e0 A)).card)
    linarith
  let P : Finset E → ℝ := fun A => ∏ e ∈ A, j e
  have hP0 : ∀ A, 0 ≤ P A := fun A => prod_nonneg fun e _ => hj e
  have hPi : ∀ A ∈ (univ.erase e0).powerset, e0 ∉ A ∧ P (insert e0 A) = w * P A ∧ (insert e0 A).erase e0 = A ∧ A.erase e0 = A := fun A hA => by
    have h2 : e0 ∉ A := fun h => (notMem_erase e0 univ) (mem_powerset.1 hA h)
    exact ⟨h2, prod_insert h2, erase_insert h2, erase_eq_of_notMem h2⟩
  have A1 : ∑ A, mu (V := V) o src tgt j A * Ψ A = S o src tgt j F1 := by
    rw [S, expand]
    refine (sum_split e0 _).trans (Eq.trans (sum_congr rfl fun A hA => ?_) (sum_split e0 _).symm)
    obtain ⟨-, p1, p2, p3⟩ := hPi A hA
    show P A * (H A).card * (Ph o a b c w K (H (A.erase e0)) + 1) + P (insert e0 A) * (H (insert e0 A)).card * (Ph o a b c w K (H ((insert e0 A).erase e0)) + 1)
      = P A * ∑ s ∈ H A, F1 s + P (insert e0 A) * ∑ s ∈ H (insert e0 A), F1 s
    rw [p1, p2, p3]
    linear_combination P A * pair A
  have A2 : ∑ A, mu (V := V) o src tgt j A * χ A = j e1 / (1 + j e1) * S o src tgt j (I o (src e1) (tgt e1)) := by
    have h2 := expand_open (V := V) o src tgt hj e1 fun _ => 1
    simp only [one_mul] at h2
    refine Eq.trans (sum_congr rfl fun A _ => ?_) h2
    show mu o src tgt j A * (if e1 ∈ A then (1 : ℝ) else 0) = _
    rw [mu, sum_const, nsmul_eq_mul, mul_one]; ring
  have A3 : ∑ A, mu (V := V) o src tgt j A * (Ψ A * χ A) ≤ j e1 / (1 + j e1) * S o src tgt j fun s => F1 s * I o (src e1) (tgt e1) s := by
    rw [← expand_open (V := V) o src tgt hj e1 F1]
    refine (sum_split e0 _).le.trans (le_trans (sum_le_sum fun A hA => ?_) (sum_split e0 _).ge)
    obtain ⟨p0, p1, p2, p3⟩ := hPi A hA
    show P A * (H A).card * ((Ph o a b c w K (H (A.erase e0)) + 1) * χ A)
        + P (insert e0 A) * (H (insert e0 A)).card * ((Ph o a b c w K (H ((insert e0 A).erase e0)) + 1) * χ (insert e0 A))
      ≤ χ A * (P A * ∑ s ∈ H A, F1 s) + χ (insert e0 A) * (P (insert e0 A) * ∑ s ∈ H (insert e0 A), F1 s)
    rw [p1, p2, p3]
    by_cases hee : e1 = e0
    · have c1 : χ A = 0 := if_neg (hee ▸ p0)
      have c2 : χ (insert e0 A) = 1 := if_pos (hee ▸ mem_insert_self _ _)
      rw [c1, c2]
      have := mul_le_mul_of_nonneg_left (one A) (mul_nonneg hw.le (hP0 A))
      linarith
    · have c2 : χ (insert e0 A) = χ A := by
        show (if e1 ∈ insert e0 A then (1 : ℝ) else 0) = if e1 ∈ A then 1 else 0
        simp only [mem_insert, hee, false_or]
      rw [c2]
      refine le_of_eq ?_
      linear_combination P A * χ A * pair A
  rw [A1, A2, ← S_one] at main
  have Z0 : 0 < S o src tgt j (fun _ : V → C => 1) := sum_pos (fun s _ => mul_pos (Gs_pos o src tgt hj s) one_pos) ⟨fun _ => o, mem_univ _⟩
  have main2 := main.trans (mul_le_mul_of_nonneg_left A3 Z0.le)
  have hk : 0 < j e1 / (1 + j e1) := by positivity
  have e2 : S o src tgt j F1 = S o src tgt j (Fb o a b c K) + S o src tgt j fun _ : V → C => 1 := S_add o src tgt (Fb o a b c K) fun _ => 1
  have e3 : S o src tgt j (fun s => F1 s * I o (src e1) (tgt e1) s)
      = S o src tgt j (fun s => Fb o a b c K s * I o (src e1) (tgt e1) s) + S o src tgt j (I o (src e1) (tgt e1)) := by
    rw [← S_add]; congr 1; funext s; simp only [F1]; ring
  rw [e2, e3] at main2
  refine le_of_mul_le_mul_left ?_ hk
  linarith
end three

end Potts.FK

#print axioms Potts.FK.three_point
#print axioms Potts.FK.ghost_upper
#print axioms Potts.FK.ghost_lower
