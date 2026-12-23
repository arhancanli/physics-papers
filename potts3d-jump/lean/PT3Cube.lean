/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PTGap
import PT3Entropy

/-!
# The entropy bound on the torus

A site `x` of the torus with no coordinate `0` and the seven sites `x - c`, `c ∈ {0,1}³`, `c ≠ 0`, form a cube; `x` has the largest sum of coordinates.
The corners are numbered by the binary digits of `c`: `0` is `x`, `1, 2, 4` are its neighbours, `3, 5, 6` the far corners of the plaquettes, `7` the opposite
corner. `press_le_cube`: for every positive function `κ` of the eight colours whose sum over the colour of `x` is at most 1,
`V⁻¹ log Z ≤ 3 log(1+w) ⟨s_0 = s_1⟩ + ζ ⟨f_0⟩ - ⟨log κ⟩ + (3/(2n)) log q`.
-/

open Finset Function

namespace Potts
variable {T : Type*} [Fintype T] [DecidableEq T] {n : ℕ} [NeZero n]

/-- The corner `i` of the cube below the origin. -/
def off (i : Fin 8) : Tor 3 n := fun j => if i.val.testBit j.val then -1 else 0

/-- The colours of the cube below `x`. -/
def cub (s : Tor 3 n → Option T) (x : Tor 3 n) (i : Fin 8) : Option T := s (x + off i)

theorem off_zero : off (n := n) 0 = 0 := by funext j; simp [off]

/-- Mean of a function of the colours of a cube. -/
noncomputable def cv (w ζ : ℝ) (n : ℕ) [NeZero n] (G : (Fin 8 → Option T) → ℝ) : ℝ := av w ζ fun s : Tor 3 n → Option T => G (cub s 0)

theorem av_cub (w ζ : ℝ) (G : (Fin 8 → Option T) → ℝ) (x : Tor 3 n) :
    av w ζ (fun s : Tor 3 n → Option T => G (cub s x)) = cv w ζ n G := by
  rw [cv, ← av_shift w ζ x fun s => G (cub s 0)]
  refine congrArg _ (funext fun s => congrArg G (funext fun i => ?_))
  simp only [cub, zero_add]; rw [add_comm]

/-- Sum of the coordinates, the order of the sites. -/
def rkt (x : Tor 3 n) : ℕ := ∑ j, (x j).val

theorem val_pred {z : ZMod (2 * n)} (h : z ≠ 0) : (z + -1).val + 1 = z.val := by
  have h1 := val_succ (z + -1) (fun h2 => h (by
    have h3 : z + -1 = -1 := ZMod.val_injective _ (h2.trans val_neg_one.symm)
    simpa using h3))
  rw [neg_add_cancel_right] at h1
  exact h1.symm

theorem rkt_off {x : Tor 3 n} (hx : ∀ j, x j ≠ 0) {i : Fin 8} (hi : i ≠ 0) : rkt (x + off i) < rkt x := by
  have h1 : ∀ j ∈ univ, ((x + off i : Tor 3 n) j).val ≤ (x j).val := fun j _ => by
    simp only [Pi.add_apply, off]
    split_ifs
    · have := val_pred (hx j); omega
    · simp
  have h2 : ∀ i : Fin 8, i ≠ 0 → ∃ j : Fin 3, i.val.testBit j.val = true := by decide
  obtain ⟨j, hj⟩ := h2 i hi
  refine sum_lt_sum h1 ⟨j, mem_univ _, ?_⟩
  simp only [Pi.add_apply, off, hj, if_true]
  have := val_pred (hx j); omega

/-- Sites on the three faces where no cube fits. -/
def faces (n : ℕ) [NeZero n] : Finset (Tor 3 n) := univ.filter fun x => ¬ ∀ j, x j ≠ 0

theorem card_faces : ((#(faces n) : ℕ) : ℝ) ≤ 3 / (2 * n) * Vo 3 n := by
  have h1 : ∀ j : Fin 3, #(univ.filter fun x : Tor 3 n => x j = 0) = (2 * n) ^ 2 := fun j => by
    have e : (univ.filter fun x : Tor 3 n => x j = 0) = Fintype.piFinset fun i => if i = j then {0} else univ := by
      ext x
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro h i; split_ifs with hi
        · subst hi; simpa using h
        · exact mem_univ _
      · intro h; simpa using h j
    rw [e, Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ j), prod_congr rfl fun i hi => by rw [if_neg (ne_of_mem_erase hi)]]
    simp [ZMod.card]
  have h2 : #(faces n) ≤ 3 * (2 * n) ^ 2 := by
    have : faces n ⊆ univ.biUnion fun j : Fin 3 => univ.filter fun x : Tor 3 n => x j = 0 := by
      intro x hx
      simp only [faces, mem_filter, mem_univ, true_and, not_forall, not_not] at hx
      simpa using hx
    refine (card_le_card this).trans (card_biUnion_le.trans ?_)
    rw [sum_congr rfl fun j _ => h1 j]; simp
  have h3 : ((#(faces n) : ℕ) : ℝ) ≤ 3 * (2 * n) ^ 2 := by exact_mod_cast h2
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [Vo_three]; push_cast
  refine h3.trans (le_of_eq ?_)
  field_simp

/-- Logarithm of the weight, averaged. -/
theorem av_log_gw {w : ℝ} (hw : 0 < w) (ζ : ℝ) :
    av w ζ (fun s : Tor 3 n → Option T => Real.log (gw w ζ s))
      = Vo 3 n * (3 * (Real.log (1 + w) * cv w ζ n (fun u : Fin 8 → Option T => if u 0 = u 1 then 1 else 0)) + ζ * cv w ζ n fun u : Fin 8 → Option T => fav (u 0)) := by
  have e1 : ∀ s : Tor 3 n → Option T, Real.log (gw w ζ s)
      = ζ * (∑ x, fav (s x)) + ∑ e : Tor 3 n × Fin 3, Real.log (1 + w) * if s (bt e) = s (bs e) then 1 else 0 := fun s => by
    rw [gw, Real.log_mul (prod_pos fun _ _ => Real.exp_pos _).ne' (prod_pos fun _ _ => Wq_pos hw _ _).ne', Real.log_prod fun _ _ => (Real.exp_pos _).ne',
      Real.log_prod fun _ _ => (Wq_pos hw _ _).ne', mul_sum]
    congr 1
    · exact sum_congr rfl fun x _ => Real.log_exp _
    · refine sum_congr rfl fun e _ => ?_
      unfold Wq
      by_cases h : s (bs e) = s (bt e)
      · rw [if_pos h, if_pos h.symm, mul_one]
      · rw [if_neg h, if_neg (Ne.symm h), mul_zero, Real.log_one]
  have e2 : ∀ x : Tor 3 n, av w ζ (fun s : Tor 3 n → Option T => fav (s x)) = cv w ζ n fun u : Fin 8 → Option T => fav (u 0) := fun x => by
    rw [← av_cub w ζ _ x]; simp [cub, off_zero]
  have e3 : ∀ e : Tor 3 n × Fin 3, av w ζ (fun s : Tor 3 n → Option T => if s (bt e) = s (bs e) then (1 : ℝ) else 0)
      = cv w ζ n fun u : Fin 8 → Option T => if u 0 = u 1 then 1 else 0 := fun e => by
    rw [av_bond w ζ (fun a b => if b = a then (1 : ℝ) else 0) e (off 1, 0), cv]
    refine congrArg _ (funext fun s => ?_)
    have h1 : bt ((off 1, 0) : Tor 3 n × Fin 3) = 0 + off 0 := by
      funext j; fin_cases j <;> simp [bt, off] <;> exact fun h => absurd h (by decide)
    simp only [cub, h1, bs, zero_add]
  rw [show (fun s : Tor 3 n → Option T => Real.log (gw w ζ s)) = fun s => ζ * (∑ x, fav (s x))
      + ∑ e : Tor 3 n × Fin 3, Real.log (1 + w) * if s (bt e) = s (bs e) then 1 else 0 from funext e1, av_add, av_const_mul, av_sum, av_sum,
    sum_congr rfl fun x _ => e2 x, sum_congr rfl fun e _ => (av_const_mul w ζ _ _).trans (congrArg _ (e3 e))]
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin]
  rw [Vo]; push_cast; ring

/-- **The entropy bound in finite volume.** -/
theorem press_le_cube {w : ℝ} (hw : 0 < w) (ζ : ℝ) (κ : (Fin 8 → Option T) → ℝ) (h0 : ∀ u, 0 < κ u) (h1 : ∀ u, ∑ a, κ (update u 0 a) ≤ 1) :
    (Vo 3 n)⁻¹ * Real.log (Zp T 3 n w ζ) ≤ 3 * (Real.log (1 + w) * cv w ζ n fun u : Fin 8 → Option T => if u 0 = u 1 then 1 else 0)
      + ζ * cv w ζ n (fun u : Fin 8 → Option T => fav (u 0)) - cv w ζ n (fun u => Real.log (κ u)) + 3 / (2 * n) * Real.log (Fintype.card (Option T)) := by
  classical
  have hq : (0 : ℝ) < Fintype.card (Option T) := by exact_mod_cast Fintype.card_pos
  have hκ : ∀ u, κ u ≤ 1 := fun u => by
    have h2 := h1 u
    have h3 := single_le_sum (fun a _ => (h0 (update u 0 a)).le) (mem_univ (u 0))
    simp only [update_eq_self] at h3
    exact h3.trans h2
  let K : Tor 3 n → (Tor 3 n → Option T) → ℝ := fun x s => if ∀ j, x j ≠ 0 then κ (cub s x) else (Fintype.card (Option T) : ℝ)⁻¹
  have hK0 : ∀ x s, 0 < K x s := fun x s => by
    by_cases hx : ∀ j, x j ≠ 0
    · simp only [K, if_pos hx]; exact h0 _
    · simp only [K, if_neg hx]; positivity
  have hK := trial_sum_le (rkt (n := n)) K (fun x s => (hK0 x s).le) (fun x s => by
    by_cases hx : ∀ j, x j ≠ 0
    · simp only [K, if_pos hx]
      refine le_trans (le_of_eq (sum_congr rfl fun a _ => congrArg κ (funext fun i => ?_))) (h1 (cub s x))
      by_cases hi : i = 0
      · subst hi; simp [cub, off_zero]
      · have : x + off i ≠ x := fun h => by have := rkt_off hx hi; rw [h] at this; exact lt_irrefl _ this
        simp [cub, update_of_ne hi, update_of_ne this]
    · simp only [K, if_neg hx, sum_const, card_univ, nsmul_eq_mul]
      exact (mul_inv_cancel₀ hq.ne').le) (fun x y hxy hne s a => by
    by_cases hx : ∀ j, x j ≠ 0
    · simp only [K, if_pos hx]
      refine congrArg κ (funext fun i => ?_)
      have : x + off i ≠ y := fun h => by
        by_cases hi : i = 0
        · subst hi; rw [off_zero, add_zero] at h; exact hne h
        · have := rkt_off hx hi; rw [h] at this; omega
      simp [cub, update_of_ne this]
    · simp only [K, if_neg hx])
  have hJ := log_sum_le (fun s : Tor 3 n → Option T => gw w ζ s) (fun s => ∏ x, K x s) (fun s => gw_pos hw ζ s) (fun s => prod_pos fun x _ => hK0 x s) hK
  change Real.log (Zp T 3 n w ζ) ≤ av w ζ (fun s : Tor 3 n → Option T => Real.log (gw w ζ s)) - av w ζ (fun s : Tor 3 n → Option T => Real.log (∏ x, K x s)) at hJ
  have h2 : ∀ x, av w ζ (fun s : Tor 3 n → Option T => Real.log (K x s)) ≥ cv w ζ n (fun u => Real.log (κ u))
      - if x ∈ faces n then Real.log (Fintype.card (Option T)) else 0 := fun x => by
    by_cases hx : ∀ j, x j ≠ 0
    · have hx' : x ∉ faces n := by simp only [faces, mem_filter, mem_univ, true_and, not_not]; exact hx
      simp only [K, if_pos hx, if_neg hx', sub_zero]
      exact (av_cub w ζ (fun u => Real.log (κ u)) x).ge
    · have hx' : x ∈ faces n := by simp only [faces, mem_filter, mem_univ, true_and]; exact hx
      simp only [K, if_neg hx, if_pos hx', av_const hw, Real.log_inv]
      have : cv w ζ n (fun u : Fin 8 → Option T => Real.log (κ u)) ≤ 0 := by
        rw [← av_const (T := T) (d := 3) (n := n) hw ζ 0]
        exact av_mono hw ζ fun s => Real.log_nonpos (h0 _).le (hκ _)
      linarith
  have h3 : av w ζ (fun s : Tor 3 n → Option T => Real.log (∏ x, K x s)) ≥ Vo 3 n * cv w ζ n (fun u => Real.log (κ u))
      - #(faces n) * Real.log (Fintype.card (Option T)) := by
    have e : (fun s : Tor 3 n → Option T => Real.log (∏ x, K x s)) = fun s => ∑ x, Real.log (K x s) :=
      funext fun s => Real.log_prod fun x _ => (hK0 x s).ne'
    rw [e, av_sum]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun x _ => h2 x)
    rw [sum_sub_distrib, sum_ite_mem, univ_inter]
    simp [Vo]
  have hlq : 0 ≤ Real.log (Fintype.card (Option T)) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have h4 := mul_le_mul_of_nonneg_right (card_faces (n := n)) hlq
  rw [av_log_gw hw] at hJ
  have hV := Vo_pos (d := 3) (n := n)
  rw [inv_mul_le_iff₀ hV]
  nlinarith

end Potts
