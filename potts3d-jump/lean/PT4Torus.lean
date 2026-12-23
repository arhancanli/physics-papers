/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PT4Three
import PTGap

/-!
# The correlation inequalities on the torus

`av w ζ` is the Gibbs mean on `(ℤ/2n)³`, `eqc x y` the indicator of equal colours at `x` and `y`, `p = 1/q`, `tq p m = p + (m - p)² / (1 - p)` (the probability of equal
colours of two independent sites with density `m` of the favoured colour).

* `pair_lower`, `pair_upper`: `tq p m ≤ ⟨eqc x y⟩` and `p ⟨eqc x y⟩ ≤ p tq p m + (⟨f_x f_y⟩ - m²)`;
* `three_mono`: for neighbours `y, z` the mean of `K (eqc x y + eqc y z) - eqc x z` does not decrease in `β`.
-/

open Finset Function

namespace Potts
open FK
variable {T : Type*} [Fintype T] [DecidableEq T] {n : ℕ} [NeZero n]

/-- Bonds of the torus and one edge from every site to the ghost. -/
abbrev Ed (n : ℕ) := (Tor 3 n × Fin 3) ⊕ Tor 3 n
def es : Ed n → Option (Tor 3 n)
  | .inl e => some (bs e)
  | .inr x => some x
def et : Ed n → Option (Tor 3 n)
  | .inl e => some (bt e)
  | .inr _ => none
noncomputable def jj (w ζ : ℝ) : Ed n → ℝ
  | .inl _ => w
  | .inr _ => Real.exp ζ - 1

theorem jj_nonneg {w ζ : ℝ} (hw : 0 < w) (hζ : 0 ≤ ζ) (e : Ed n) : 0 ≤ jj w ζ e := by
  rcases e with e | x
  · exact hw.le
  · have := Real.one_le_exp hζ; show 0 ≤ Real.exp ζ - 1; linarith

/-- Indicator of equal colours. -/
def eqc (x y : Tor 3 n) (s : Tor 3 n → Option T) : ℝ := if s x = s y then 1 else 0

theorem gw_Gs (w ζ : ℝ) (s : Tor 3 n → Option T) : gw w ζ s = Gs none es et (jj w ζ) s := by
  rw [gw, Gs, Fintype.prod_sum_type, mul_comm]
  refine congrArg₂ (· * ·) (prod_congr rfl fun e _ => ?_) (prod_congr rfl fun x _ => ?_)
  · show Wq w (s (bs e)) (s (bt e)) = 1 + w * if s (bs e) = s (bt e) then 1 else 0
    unfold Wq; split_ifs <;> ring
  · show Real.exp (ζ * fav (s x)) = 1 + (Real.exp ζ - 1) * if s x = none then 1 else 0
    rcases s x with _ | a <;> simp [fav]

theorem Zp_S (w ζ : ℝ) : Zp T 3 n w ζ = S none es et (jj w ζ) fun _ : Tor 3 n → Option T => 1 :=
  sum_congr rfl fun s _ => by rw [gw_Gs, mul_one]

theorem av_S {w : ℝ} (hw : 0 < w) (ζ : ℝ) (F : (Tor 3 n → Option T) → ℝ) : S none es et (jj w ζ) F = av w ζ F * Zp T 3 n w ζ := by
  rw [av, div_mul_cancel₀ _ (Zp_pos hw ζ).ne']; exact sum_congr rfl fun s _ => by rw [gw_Gs]

/-- Probability of equal colours of two independent sites. -/
noncomputable def tq (p m : ℝ) : ℝ := p + (m - p) ^ 2 / (1 - p)

theorem fav_I (x : Tor 3 n) : (fun s : Tor 3 n → Option T => fav (s x)) = FK.I none (some x) none := by
  funext s; show fav (s x) = if s x = none then 1 else 0; rcases s x with _ | a <;> simp [fav]
theorem fav_I' (x : Tor 3 n) : (fun s : Tor 3 n → Option T => fav (s x)) = FK.I none none (some x) := by
  funext s; show fav (s x) = if none = s x then 1 else 0; rcases s x with _ | a <;> simp [fav]

section pair
variable [Nonempty T] {w ζ : ℝ} (hw : 0 < w) (hζ : 0 ≤ ζ) (x y : Tor 3 n)
include hw hζ

theorem pair_lower : tq (1 / ((Fintype.card T : ℝ) + 1)) (av w ζ fun s : Tor 3 n → Option T => fav (s 0)) ≤ av w ζ (eqc (T := T) x y) := by
  have hc : 2 ≤ Fintype.card (Option T) := by rw [Fintype.card_option]; have := Fintype.card_pos (α := T); omega
  have hp : 1 / ((Fintype.card T : ℝ) + 1) = 1 / Fintype.card (Option T) := by rw [Fintype.card_option]; push_cast; rfl
  have hx : S none es et (jj w ζ) (FK.I (V := Tor 3 n) (none : Option T) (some x) none)
      = av w ζ (fun s : Tor 3 n → Option T => fav (s 0)) * Zp T 3 n w ζ := by rw [← fav_I x, av_S hw, av_site w ζ fav x]
  have hy : S none es et (jj w ζ) (FK.I (V := Tor 3 n) (none : Option T) none (some y))
      = av w ζ (fun s : Tor 3 n → Option T => fav (s 0)) * Zp T 3 n w ζ := by rw [← fav_I' y, av_S hw, av_site w ζ fav y]
  have h := ghost_lower (V := Tor 3 n) (none : Option T) es et (jj_nonneg hw hζ) hc (some x) none (some y) hp (Zp_S w ζ) hx hy (av_S hw ζ _)
  rw [tq, sq]; exact h

theorem pair_upper : 1 / ((Fintype.card T : ℝ) + 1) * av w ζ (eqc (T := T) x y)
    ≤ 1 / ((Fintype.card T : ℝ) + 1) * tq (1 / ((Fintype.card T : ℝ) + 1)) (av w ζ fun s : Tor 3 n → Option T => fav (s 0))
      + (av w ζ (fun s : Tor 3 n → Option T => fav (s x) * fav (s y)) - (av w ζ fun s : Tor 3 n → Option T => fav (s 0)) ^ 2) := by
  have hc : 2 ≤ Fintype.card (Option T) := by rw [Fintype.card_option]; have := Fintype.card_pos (α := T); omega
  have hp : 1 / ((Fintype.card T : ℝ) + 1) = 1 / Fintype.card (Option T) := by rw [Fintype.card_option]; push_cast; rfl
  have hx : S none es et (jj w ζ) (FK.I (V := Tor 3 n) (none : Option T) (some x) none)
      = av w ζ (fun s : Tor 3 n → Option T => fav (s 0)) * Zp T 3 n w ζ := by rw [← fav_I x, av_S hw, av_site w ζ fav x]
  have hy : S none es et (jj w ζ) (FK.I (V := Tor 3 n) (none : Option T) none (some y))
      = av w ζ (fun s : Tor 3 n → Option T => fav (s 0)) * Zp T 3 n w ζ := by rw [← fav_I' y, av_S hw, av_site w ζ fav y]
  have hT : (fun s : Tor 3 n → Option T => fav (s x) * fav (s y)) = fun s => FK.I none (some x) none s * FK.I none (some x) (some y) s := by
    funext s
    show fav (s x) * fav (s y) = (if s x = none then 1 else 0) * if s x = s y then 1 else 0
    rcases s x with _ | a <;> rcases s y with _ | b <;> simp [fav]
  have hT' : S none es et (jj w ζ) (fun s => FK.I (V := Tor 3 n) (none : Option T) (some x) none s * FK.I none (some x) (some y) s)
      = av w ζ (fun s : Tor 3 n → Option T => fav (s x) * fav (s y)) * Zp T 3 n w ζ := by rw [← hT, av_S hw]
  have h := ghost_upper (V := Tor 3 n) (none : Option T) es et (jj_nonneg hw hζ) hc (some x) none (some y) hp (Zp_S w ζ) hx hy (av_S hw ζ _) hT'
  set m := av w ζ fun s : Tor 3 n → Option T => fav (s 0)
  set p : ℝ := 1 / ((Fintype.card T : ℝ) + 1) with hpd
  have hT0 : (1 : ℝ) ≤ Fintype.card T := by exact_mod_cast Fintype.card_pos (α := T)
  have h1 : 1 - p ≠ 0 := by
    have : p ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
    linarith
  have key : p * tq p m - m ^ 2 = -(p * (m + m - 2 * p)) - (1 - 2 * p) / (1 - p) * ((m - p) * (m - p)) := by
    rw [tq]; field_simp; ring
  refine le_trans (b := p * av w ζ (FK.I (V := Tor 3 n) (none : Option T) (some x) (some y))) le_rfl (h.trans (le_of_eq ?_))
  linear_combination -key
end pair

/-- The number of bonds with equal ends. -/
def Nb (s : Tor 3 n → Option T) : ℝ := ∑ e : Tor 3 n × Fin 3, eqc (bs e) (bt e) s

/-- The part of the weight that does not depend on `β`. -/
noncomputable def fw (ζ : ℝ) (s : Tor 3 n → Option T) : ℝ := ∏ x, Real.exp (ζ * fav (s x))
theorem fw_pos (ζ : ℝ) (s : Tor 3 n → Option T) : 0 < fw ζ s := prod_pos fun _ _ => Real.exp_pos _

theorem gw_beta (β ζ : ℝ) (s : Tor 3 n → Option T) : gw (Real.exp β - 1) ζ s = fw ζ s * Real.exp (β * Nb s) := by
  rw [gw, fw, Nb, mul_sum, Real.exp_sum]
  exact congrArg _ (prod_congr rfl fun e _ => Wq_exp β _ _)

theorem Zp_beta (β ζ : ℝ) : Zp T 3 n (Real.exp β - 1) ζ = eZ (fw (T := T) (n := n) ζ) Nb β := sum_congr rfl fun s _ => gw_beta β ζ s
theorem av_beta (β ζ : ℝ) (G : (Tor 3 n → Option T) → ℝ) : av (Real.exp β - 1) ζ G = eM (fw ζ) Nb G β := by
  rw [av, eM, Zp_beta]; exact congrArg (· / _) (sum_congr rfl fun s _ => by rw [gw_beta])

theorem eM_deriv {A : Type*} [Fintype A] [Nonempty A] {a F : A → ℝ} (ha : ∀ s, 0 < a s) (G : A → ℝ) (ζ : ℝ) :
    HasDerivAt (eM a F G) (eM a F (fun s => F s * G s) ζ - eM a F F ζ * eM a F G ζ) ζ := by
  have hZ := (eZ_pos a F ha ζ).ne'
  refine ((sum_deriv a F G ζ).div (eZ_deriv a F ζ) hZ).congr_deriv ?_
  simp only [eM]
  rw [div_mul_div_comm, div_sub_div _ _ hZ (mul_ne_zero hZ hZ), div_eq_div_iff (pow_ne_zero 2 hZ) (mul_ne_zero hZ (mul_ne_zero hZ hZ))]
  ring

theorem av_deriv (β ζ : ℝ) (G : (Tor 3 n → Option T) → ℝ) : HasDerivAt (fun β => av (Real.exp β - 1) ζ G)
    (av (Real.exp β - 1) ζ (fun s => Nb s * G s) - av (Real.exp β - 1) ζ (Nb (T := T) (n := n)) * av (Real.exp β - 1) ζ G) β := by
  simp only [av_beta]; exact eM_deriv (fw_pos ζ) G β

theorem exp_sub_pos {β : ℝ} (hβ : 0 < β) : 0 < Real.exp β - 1 := by have := Real.add_one_lt_exp hβ.ne'; linarith

/-- **The three-point inequality, integrated in `β`.** `y` and `z` are the ends of the bond `e₀`. -/
theorem three_mono {β₁ β β' ζ K : ℝ} (h1 : 0 < β₁) (hβ : β₁ ≤ β) (hβ' : β ≤ β') (hζ : 0 ≤ ζ)
    (hK : Real.exp β₁ - 1 + (Fintype.card T + 1) ≤ K * (Real.exp β₁ - 1)) (x y z : Tor 3 n) (e0 : Tor 3 n × Fin 3)
    (he : (bs e0 = y ∧ bt e0 = z) ∨ (bs e0 = z ∧ bt e0 = y)) :
    av (Real.exp β - 1) ζ (fun s : Tor 3 n → Option T => K * (eqc x y s + eqc y z s) - eqc x z s)
      ≤ av (Real.exp β' - 1) ζ (fun s : Tor 3 n → Option T => K * (eqc x y s + eqc y z s) - eqc x z s) := by
  set F : (Tor 3 n → Option T) → ℝ := fun s => K * (eqc x y s + eqc y z s) - eqc x z s with hF
  have hw1 := exp_sub_pos h1
  have hK1 : 1 ≤ K := by
    by_contra hc; push Not at hc
    have : (0 : ℝ) ≤ Fintype.card T := Nat.cast_nonneg _
    nlinarith
  have mono : MonotoneOn (fun β => av (Real.exp β - 1) ζ F) (Set.Ici β₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici β₁) (fun b _ => (av_deriv b ζ F).continuousAt.continuousWithinAt)
      (fun b _ => (av_deriv b ζ F).differentiableAt.differentiableWithinAt) fun b hb => ?_
    rw [interior_Ici, Set.mem_Ioi] at hb
    rw [(av_deriv b ζ F).deriv]
    have hw : 0 < Real.exp b - 1 := exp_sub_pos (h1.trans hb)
    have hww : Real.exp β₁ - 1 ≤ Real.exp b - 1 := by linarith [Real.exp_le_exp.2 hb.le]
    set w := Real.exp b - 1
    have hKw : w + Fintype.card (Option T) ≤ K * w := by
      rw [Fintype.card_option]; push_cast
      nlinarith [mul_le_mul_of_nonneg_left hww (sub_nonneg.2 hK1)]
    have hZ := Zp_pos (T := T) (d := 3) (n := n) hw ζ
    have one : ∀ e : Tor 3 n × Fin 3, av w ζ F * av w ζ (eqc (T := T) (bs e) (bt e)) ≤ av w ζ fun s => F s * eqc (bs e) (bt e) s := fun e => by
      have h := three_point (V := Tor 3 n) (none : Option T) es et (some x) (some y) (some z) (K := K) (jj_nonneg (n := n) hw hζ) (.inl e0)
        (he.imp (fun h => ⟨congrArg some h.1, congrArg some h.2⟩) fun h => ⟨congrArg some h.1, congrArg some h.2⟩) hw hKw (.inl e) hw
      rw [av_S hw, av_S hw, av_S hw, av_S hw, av_const hw] at h
      have h2 : av w ζ F * av w ζ (eqc (T := T) (bs e) (bt e)) * (Zp T 3 n w ζ * Zp T 3 n w ζ)
          ≤ av w ζ (fun s => F s * eqc (bs e) (bt e) s) * (Zp T 3 n w ζ * Zp T 3 n w ζ) := by
        refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
        · show _ = av w ζ F * Zp T 3 n w ζ * (av w ζ (eqc (T := T) (bs e) (bt e)) * Zp T 3 n w ζ); ring
        · show 1 * Zp T 3 n w ζ * (av w ζ (fun s => F s * eqc (bs e) (bt e) s) * Zp T 3 n w ζ) = _; ring
      exact le_of_mul_le_mul_right h2 (mul_pos hZ hZ)
    have e1 : av w ζ (fun s : Tor 3 n → Option T => Nb s * F s) = ∑ e : Tor 3 n × Fin 3, av w ζ fun s => F s * eqc (bs e) (bt e) s := by
      rw [← av_sum]; congr 1; funext s; rw [Nb, sum_mul]; exact sum_congr rfl fun e _ => mul_comm _ _
    have e2 : av w ζ (Nb (T := T) (n := n)) = ∑ e : Tor 3 n × Fin 3, av w ζ (eqc (T := T) (bs e) (bt e)) := by
      rw [← av_sum]; rfl
    rw [e1, e2, sum_mul, sub_nonneg]
    exact sum_le_sum fun e _ => (mul_comm _ _).trans_le (one e)
  exact mono (Set.mem_Ici.2 hβ) (Set.mem_Ici.2 (hβ.trans hβ')) hβ'

end Potts

#print axioms Potts.three_mono
#print axioms Potts.pair_upper
