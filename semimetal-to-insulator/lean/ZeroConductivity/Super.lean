/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroConductivity.Follow

/-!
# The sum over one curve

The sum over all walks is not carried out.  It is below an explicit solution of an inequality: two exponentials, one for the way up and
one for the way down in time.  Only the sums `∑_y K x y ≤ T` of the hopping are used.
-/

open Finset

namespace ZeroConductivity

variable {Λ : Type} {N : ℕ}

/-- The number of time steps from a head to the border `k1`, in the direction of its sign. -/
def dst (k1 k : ZMod N) (s : Bool) : ℕ := if s then (k - k1).val else (k1 - k).val

theorem val_pred [NeZero N] (u : ZMod N) (h : u ≠ 0) : (u - 1).val + 1 = u.val := by
  have h1 : 1 ≤ u.val := Nat.one_le_iff_ne_zero.2 (by rwa [Ne, ZMod.val_eq_zero])
  have h2 : u - 1 = ((u.val - 1 : ℕ) : ZMod N) := by rw [Nat.cast_sub h1, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [h2, ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt u))]; omega

theorem val_neg_one [NeZero N] : (-1 : ZMod N).val + 1 = N := by
  have h1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have h2 : (-1 : ZMod N) = ((N - 1 : ℕ) : ZMod N) := by rw [Nat.cast_sub h1, ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [h2, ZMod.val_natCast_of_lt (by omega)]; omega

theorem val_refl [NeZero N] (u : ZMod N) : (-1 - u).val + u.val + 1 = N := by
  have h1 := ZMod.val_lt u
  have h2 : -1 - u = ((N - 1 - u.val : ℕ) : ZMod N) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub, ZMod.natCast_zmod_val]
  rw [h2, ZMod.val_natCast_of_lt (by omega)]; omega

/-- The explicit bound: `A (q^u + r q^(N-u))` at the distance `u`. -/
noncomputable def hh (N : ℕ) (A r q : ℝ) (u : ℕ) : ℝ := A * (q ^ u + r * q ^ (N - u))

/-- The two inequalities `(E1)`, `(E2)` for one time step give the inequality for the explicit bound. -/
theorem hh_super [NeZero N] {A r q a om c : ℝ} (hq : 0 < q) (hA : 0 ≤ A) (e1 : a * (1 + om) / q + a * c * om * r * q ≤ 1)
    (e2 : a * (1 + om) * r * q + a * c * om / q ≤ r) (h1 : 1 ≤ A * (1 - a * r * q * (1 + om + c * om)) * (1 - q ^ N)) (k1 k : ZMod N)
    (s : Bool) :
    (if k = k1 then (1 : ℝ) else 0) + a * (1 + om) * hh N A r q (dst k1 (nxt k ((), s)).1 s)
      + a * c * om * hh N A r q (dst k1 (nxt k ((), !s)).1 (!s)) ≤ hh N A r q (dst k1 k s) := by
  set v : ZMod N := if s then k - k1 else k1 - k with hv
  have d0 : dst k1 k s = v.val := by unfold dst; rw [hv]; split_ifs <;> rfl
  have d1 : dst k1 (nxt k ((), s)).1 s = (v - 1).val := by
    unfold dst nxt; rw [hv]; cases s <;> simp <;> congr 1 <;> ring
  have d2 : dst k1 (nxt k ((), !s)).1 (!s) = (-1 - v).val := by
    unfold dst nxt; rw [hv]; cases s <;> simp <;> congr 1 <;> ring
  have hk : k = k1 ↔ v = 0 := by
    rw [hv]; split_ifs
    · exact sub_eq_zero.symm
    · exact ⟨fun h => sub_eq_zero.2 h.symm, fun h => (sub_eq_zero.1 h).symm⟩
  rw [d0, d1, d2]
  have r1 := val_refl v
  have hlt := ZMod.val_lt v
  -- the two inequalities without division
  have f1 : a * (1 + om) + a * c * om * r * q ^ 2 ≤ q := by
    have := mul_le_mul_of_nonneg_right e1 hq.le
    calc _ = (a * (1 + om) / q + a * c * om * r * q) * q := by field_simp
      _ ≤ _ := by linarith
  have f2 : a * (1 + om) * r * q ^ 2 + a * c * om ≤ r * q := by
    have := mul_le_mul_of_nonneg_right e2 hq.le
    calc _ = (a * (1 + om) * r * q + a * c * om / q) * q := by field_simp
      _ ≤ _ := by linarith
  by_cases h0 : v = 0
  · rw [if_pos (hk.2 h0)]
    obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (NeZero.ne N))).symm⟩
    have v0 : v.val = 0 := by rw [h0, ZMod.val_zero]
    have v1 : (v - 1).val = M := by have := val_neg_one (N := N); rw [h0, zero_sub]; omega
    have v2 : (-1 - v).val = M := by omega
    rw [v0, v1, v2]
    unfold hh
    have n1 : N - M = 1 := by omega
    have n2 : N - 0 = M + 1 := by omega
    rw [n1, n2]
    rw [hM] at h1
    have hQ : 0 ≤ A * q ^ M := mul_nonneg hA (by positivity)
    have g := mul_le_mul_of_nonneg_left (add_le_add f1 f2) hQ
    have p1 : q ^ (M + 1) = q ^ M * q := pow_succ q M
    rw [p1] at h1 ⊢
    simp only [pow_zero, pow_one]
    nlinarith [g, h1]
  · rw [if_neg (fun h => h0 (hk.1 h)), zero_add]
    have v1 := val_pred v h0
    obtain ⟨u, hu⟩ : ∃ u, (v - 1).val = u := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, (-1 - v).val = m := ⟨_, rfl⟩
    rw [hu, hm, show v.val = u + 1 by omega]
    unfold hh
    rw [show N - (u + 1) = m + 1 by omega, show N - u = m + 2 by omega, show N - m = u + 2 by omega]
    have g1 := mul_le_mul_of_nonneg_left f1 (mul_nonneg hA (pow_nonneg hq.le u))
    have g2 := mul_le_mul_of_nonneg_left f2 (mul_nonneg hA (pow_nonneg hq.le m))
    calc _ = A * q ^ u * (a * (1 + om) + a * c * om * r * q ^ 2) + A * q ^ m * (a * (1 + om) * r * q ^ 2 + a * c * om) := by ring
      _ ≤ A * q ^ u * q + A * q ^ m * (r * q) := add_le_add g1 g2
      _ = _ := by ring

variable [Fintype Λ] [DecidableEq Λ]

/-- The weight of a step: `a` if the charge stays, `a e K` if it hops with the same sign, `a c e K` if it turns back in time. -/
noncomputable def wt (a e c : ℝ) (K : Λ → Λ → ℝ) : Stp N Λ → ℝ
  | (_, none) => 1
  | ((_, z, s), some (y, t)) => if y = z then (if t = s then a else 0) else a * e * K z y * (if t = s then 1 else c)

omit [Fintype Λ] in
theorem wt_nonneg {a e c : ℝ} {K : Λ → Λ → ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (hc : 0 ≤ c) (hK : ∀ x y, 0 ≤ K x y) (st : Stp N Λ) :
    0 ≤ wt a e c K st := by
  obtain ⟨⟨k, z, s⟩, _ | ⟨y, t⟩⟩ := st
  · exact zero_le_one
  · change 0 ≤ if y = z then (if t = s then a else 0) else a * e * K z y * (if t = s then 1 else c)
    have := hK z y
    split_ifs <;> positivity

/-- **The sum over the ends of a curve**, with the weight `exp (κ (φ(end) - φ(start)))`. -/
theorem sum_G_le [NeZero N] {a e c κ T A r q : ℝ} {K : Λ → Λ → ℝ} {φ : Λ → ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (hc : 0 ≤ c)
    (hK : ∀ x y, 0 ≤ K x y) (hT : ∀ x, ∑ y, K x y ≤ T) (hφ : ∀ x y, K x y ≠ 0 → φ y - φ x ≤ 1) (hκ : 0 ≤ κ) (hq : 0 < q) (hA : 0 ≤ A)
    (hr : 0 ≤ r) (e1 : a * (1 + e * T * Real.exp κ) / q + a * c * (e * T * Real.exp κ) * r * q ≤ 1)
    (e2 : a * (1 + e * T * Real.exp κ) * r * q + a * c * (e * T * Real.exp κ) / q ≤ r)
    (h1 : 1 ≤ A * (1 - a * r * q * (1 + e * T * Real.exp κ + c * (e * T * Real.exp κ))) * (1 - q ^ N)) (k1 : ZMod N) (i : ℕ) :
    ∀ h : Head N Λ, ∑ x, Real.exp (κ * (φ x - φ h.2.1)) * G (wt a e c K) k1 x i h ≤ hh N A r q (dst k1 h.1 h.2.2) := by
  have hpos : ∀ u, 0 ≤ hh N A r q u := fun u => by unfold hh; positivity
  induction i with
  | zero => intro h; simp only [G, mul_zero, sum_const_zero]; exact hpos _
  | succ i ih =>
    rintro ⟨k, z, s⟩
    set om := e * T * Real.exp κ with hom
    simp only [G]
    have s1 : ∑ x, Real.exp (κ * (φ x - φ z)) * ((if k = k1 ∧ z = x then (1 : ℝ) else 0)
        + ∑ t : Λ × Bool, wt a e c K ((k, z, s), some t) * G (wt a e c K) k1 x i (nxt k t))
        = (if k = k1 then 1 else 0) + ∑ t : Λ × Bool, wt a e c K ((k, z, s), some t) * Real.exp (κ * (φ t.1 - φ z))
          * ∑ x, Real.exp (κ * (φ x - φ t.1)) * G (wt a e c K) k1 x i (nxt k t) := by
      simp only [mul_add, sum_add_distrib, mul_sum]
      congr 1
      · rw [sum_eq_single z]
        · simp
        · intro x _ hx; rw [if_neg (fun h => hx h.2.symm), mul_zero]
        · simp
      · rw [sum_comm]
        refine sum_congr rfl fun t _ => sum_congr rfl fun x _ => ?_
        rw [show κ * (φ x - φ z) = κ * (φ t.1 - φ z) + κ * (φ x - φ t.1) by ring, Real.exp_add]; ring
    rw [s1]
    have s2 : ∀ t : Λ × Bool, wt a e c K ((k, z, s), some t) * Real.exp (κ * (φ t.1 - φ z))
          * ∑ x, Real.exp (κ * (φ x - φ t.1)) * G (wt a e c K) k1 x i (nxt k t)
        ≤ (if t.1 = z then (if t.2 = s then a else 0) else 0) * hh N A r q (dst k1 (nxt k ((), t.2)).1 t.2)
          + a * e * K z t.1 * Real.exp κ * (if t.2 = s then 1 else c) * hh N A r q (dst k1 (nxt k ((), t.2)).1 t.2) := by
      rintro ⟨y, t⟩
      have hi := ih (nxt k (y, t))
      have hn : hh N A r q (dst k1 (nxt k (y, t)).1 (nxt k (y, t)).2.2) = hh N A r q (dst k1 (nxt k ((), t)).1 t) := rfl
      rw [hn] at hi
      have hH := hpos (dst k1 (nxt k ((), t)).1 t)
      have hKz := hK z y
      simp only [wt] at hi ⊢
      by_cases hy : y = z
      · subst hy
        simp only [if_true, sub_self, mul_zero, Real.exp_zero, mul_one]
        refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hi (by split_ifs <;> positivity)) ?_
        split_ifs <;> positivity
      · simp only [if_neg hy, zero_mul, zero_add]
        by_cases hk0 : K z y = 0
        · simp [hk0]
        · have hexp : Real.exp (κ * (φ y - φ z)) ≤ Real.exp κ :=
            Real.exp_le_exp.2 (by nlinarith [hφ z y hk0])
          have hS : 0 ≤ ∑ x, Real.exp (κ * (φ x - φ y)) * G (wt a e c K) k1 x i (nxt k (y, t)) :=
            sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (G_nonneg (wt_nonneg ha he hc hK) _ _ _ _)
          have hw : 0 ≤ a * e * K z y * (if t = s then 1 else c) := by split_ifs <;> positivity
          calc _ ≤ a * e * K z y * (if t = s then 1 else c) * Real.exp κ
                * ∑ x, Real.exp (κ * (φ x - φ y)) * G (wt a e c K) k1 x i (nxt k (y, t)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hw) hS
            _ ≤ a * e * K z y * (if t = s then 1 else c) * Real.exp κ * hh N A r q (dst k1 (nxt k ((), t)).1 t) :=
                mul_le_mul_of_nonneg_left hi (by positivity)
            _ = _ := by ring
    have s3 : ∑ t : Λ × Bool, ((if t.1 = z then (if t.2 = s then a else 0) else 0) * hh N A r q (dst k1 (nxt k ((), t.2)).1 t.2)
          + a * e * K z t.1 * Real.exp κ * (if t.2 = s then 1 else c) * hh N A r q (dst k1 (nxt k ((), t.2)).1 t.2))
        = a * hh N A r q (dst k1 (nxt k ((), s)).1 s) + a * e * (∑ y, K z y) * Real.exp κ
          * (hh N A r q (dst k1 (nxt k ((), s)).1 s) + c * hh N A r q (dst k1 (nxt k ((), !s)).1 (!s))) := by
      rw [sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
      congr 1
      · rw [sum_eq_single z]
        · cases s <;> simp
        · intro y _ hy; simp [hy]
        · simp
      · simp only [Fintype.sum_bool]
        rw [mul_sum, sum_mul, sum_mul]
        refine sum_congr rfl fun y _ => ?_
        cases s <;> simp <;> ring
    have hsup := hh_super (N := N) (c := c) hq hA e1 e2 h1 k1 k s
    have p1 := hpos (dst k1 (nxt k ((), s)).1 s)
    have p2 := hpos (dst k1 (nxt k ((), !s)).1 (!s))
    calc _ ≤ (if k = k1 then (1 : ℝ) else 0) + ∑ t : Λ × Bool, _ := add_le_add le_rfl (sum_le_sum fun t _ => s2 t)
      _ = _ := by rw [s3]
      _ ≤ (if k = k1 then (1 : ℝ) else 0) + (a * hh N A r q (dst k1 (nxt k ((), s)).1 s) + a * e * T * Real.exp κ
          * (hh N A r q (dst k1 (nxt k ((), s)).1 s) + c * hh N A r q (dst k1 (nxt k ((), !s)).1 (!s)))) := by
          refine add_le_add le_rfl (add_le_add le_rfl ?_)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hT z) (by positivity))
            (Real.exp_pos κ).le) (by positivity)
      _ = (if k = k1 then (1 : ℝ) else 0) + a * (1 + om) * hh N A r q (dst k1 (nxt k ((), s)).1 s)
          + a * c * om * hh N A r q (dst k1 (nxt k ((), !s)).1 (!s)) := by rw [hom]; ring
      _ ≤ _ := hsup

end ZeroConductivity
