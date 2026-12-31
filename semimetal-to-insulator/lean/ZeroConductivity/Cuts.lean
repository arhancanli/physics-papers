/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroConductivity.Static
import ZeroConductivity.Integrals

/-!
# The correlation of two distant columns

`hgt k` maps the sites to a circle of length `2L` such that every bond is a step by `±1`; so the distance of two sites on the graph is at
least the distance of their images on the circle.  Two columns `0` and `L/2` are at the distance `L` or `L - 1`.
-/

open Matrix Finset MeasureTheory
open scoped Kronecker ComplexOrder

namespace ZeroConductivity

variable {L : ℕ} [NeZero L]

instance neZero_two_mul : NeZero (2 * L) := ⟨by have := NeZero.ne L; omega⟩

/-- `v ↦ 2v`, from the circle of length `L` to the circle of length `2L`. -/
def dbl (v : ZMod L) : ZMod (2 * L) := ((2 * v.val : ℕ) : ZMod (2 * L))

theorem dbl_pred (v : ZMod L) : dbl (v - 1) = dbl v - 2 := by
  by_cases h : v = 0
  · subst h
    unfold dbl
    rw [ZMod.val_zero, zero_sub]
    have h1 := val_neg_one (N := L)
    have h2 : ((2 * (-1 : ZMod L).val + 2 : ℕ) : ZMod (2 * L)) = 0 := by
      rw [show 2 * (-1 : ZMod L).val + 2 = 2 * L by omega]; exact ZMod.natCast_self _
    push_cast at h2 ⊢
    linear_combination h2
  · have h1 := val_pred v h
    unfold dbl
    rw [← h1]; push_cast; ring

/-- The height of a site on the circle of length `2L`. -/
def hgt (k : Fin 3) (z : Site L) : ZMod (2 * L) := if z.sub then dbl (col k z) else dbl (col k z) + 1

theorem hgt_nb (k k' : Fin 3) (p : ZMod L × ZMod L) : hgt k (nb p k') = if k' = k then hgt k (aS p) - 1 else hgt k (aS p) + 1 := by
  unfold hgt
  rw [nb_sub, col_nb, if_neg Bool.false_ne_true, if_pos (show (aS p).sub = true from rfl)]
  split_ifs
  · rw [dbl_pred]; ring
  · rfl

/-- The distance from `0` on the circle. -/
def cd (u : ZMod (2 * L)) : ℕ := min u.val (2 * L - u.val)

theorem cd_pred (u : ZMod (2 * L)) : cd (u - 1) ≤ cd u + 1 := by
  unfold cd
  by_cases h : u = 0
  · subst h
    have h1 := val_neg_one (N := 2 * L)
    rw [zero_sub, ZMod.val_zero]; omega
  · have h1 := val_pred u h
    have h2 := ZMod.val_lt u
    omega

theorem cd_succ (u : ZMod (2 * L)) : cd (u + 1) ≤ cd u + 1 := by
  unfold cd
  by_cases h : u + 1 = 0
  · rw [h, ZMod.val_zero]; omega
  · have h1 := val_pred (u + 1) h
    rw [add_sub_cancel_right] at h1
    have h2 := ZMod.val_lt (u + 1)
    omega

theorem cd_cast {n : ℕ} (h : n < 2 * L) : cd ((n : ℕ) : ZMod (2 * L)) = min n (2 * L - n) := by
  unfold cd; rw [ZMod.val_natCast_of_lt h]

/-- The distance from a fixed height changes by at most one along a bond. -/
theorem lip (t : ℝ) (k : Fin 3) (h0 : ZMod (2 * L)) (x y : Site L) (h : Kh t x y ≠ 0) :
    ((cd (hgt k y - h0) : ℕ) : ℝ) - ((cd (hgt k x - h0) : ℕ) : ℝ) ≤ 1 := by
  have key : cd (hgt k y - h0) ≤ cd (hgt k x - h0) + 1 := by
    rcases Kh_ne h with ⟨p, k', rfl, rfl⟩ | ⟨p, k', rfl, rfl⟩
    · rw [hgt_nb]
      split_ifs
      · rw [show hgt k (aS p) - 1 - h0 = hgt k (aS p) - h0 - 1 by ring]; exact cd_pred _
      · rw [show hgt k (aS p) + 1 - h0 = hgt k (aS p) - h0 + 1 by ring]; exact cd_succ _
    · rw [hgt_nb]
      split_ifs
      · have := cd_succ (hgt k (aS p) - 1 - h0)
        rwa [show hgt k (aS p) - 1 - h0 + 1 = hgt k (aS p) - h0 by ring] at this
      · have := cd_pred (hgt k (aS p) + 1 - h0)
        rwa [show hgt k (aS p) + 1 - h0 - 1 = hgt k (aS p) - h0 by ring] at this
  have : ((cd (hgt k y - h0) : ℕ) : ℝ) ≤ ((cd (hgt k x - h0) : ℕ) : ℝ) + 1 := by exact_mod_cast key
  linarith

/-- The distances between the column `0` and a column near `L/2`. -/
theorem cut_dist (hL : 2 ≤ L) {c : ZMod L} (hc : 2 * c.val = L ∨ 2 * c.val + 1 = L) :
    2 * (L - 1) ≤ cd (0 - dbl c) + cd (0 - 1 - (dbl c - 1)) ∧ 2 * (L - 1) ≤ cd (0 - 1 - dbl c) + cd (0 - (dbl c - 1)) := by
  set j := c.val with hj
  have hz : ((2 * L : ℕ) : ZMod (2 * L)) = 0 := ZMod.natCast_self _
  have e1 : (0 - dbl c : ZMod (2 * L)) = ((2 * L - 2 * j : ℕ) : ZMod (2 * L)) := by
    rw [Nat.cast_sub (by omega), hz]; rfl
  have e2 : (0 - 1 - dbl c : ZMod (2 * L)) = ((2 * L - 2 * j - 1 : ℕ) : ZMod (2 * L)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hz, Nat.cast_one]; unfold dbl; ring
  have e3 : (0 - (dbl c - 1) : ZMod (2 * L)) = ((2 * L - 2 * j + 1 : ℕ) : ZMod (2 * L)) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega), hz, Nat.cast_one]; unfold dbl; ring
  rw [show (0 - 1 - (dbl c - 1) : ZMod (2 * L)) = 0 - dbl c by ring, e1, e2, e3, cd_cast (by omega), cd_cast (by omega), cd_cast (by omega)]
  omega

/-- The bonds of type `k` in the column `c`. -/
noncomputable def Fc (k : Fin 3) (c : ZMod L) : Finset (Bd L) := by
  classical exact univ.filter fun b => b.2 = k ∧ col k (aS b.1) = c

theorem mem_Fc {k : Fin 3} {c : ZMod L} {b : Bd L} : b ∈ Fc k c ↔ b.2 = k ∧ col k (aS b.1) = c := by
  classical
  unfold Fc; simp

theorem Fc_card (k : Fin 3) (c : ZMod L) : (Fc k c).card ≤ L := by
  classical
  have h : (Fc k c).card ≤ (univ : Finset (ZMod L)).card := by
    refine card_le_card_of_injOn (fun b => if k = 2 then b.1.2 else b.1.1) (fun _ _ => mem_univ _) ?_
    rintro ⟨⟨i, j⟩, k1⟩ h1 ⟨⟨i', j'⟩, k2⟩ h2 e
    obtain ⟨a, b⟩ := mem_Fc.1 (mem_coe.1 h1)
    obtain ⟨a', b'⟩ := mem_Fc.1 (mem_coe.1 h2)
    simp only at a a'
    have hk : k1 = k2 := a.trans a'.symm
    have hij : i = i' ∧ j = j' := by
      fin_cases k
      · have b0 : -(i + j) = c := b
        have b1 : -(i' + j') = c := b'
        have e0 : i = i' := e
        exact ⟨e0, by linear_combination b1 - b0 - e0⟩
      · have b0 : j = c := b
        have b1 : j' = c := b'
        have e0 : i = i' := e
        exact ⟨e0, b0.trans b1.symm⟩
      · have b0 : i = c := b
        have b1 : i' = c := b'
        have e0 : j = j' := e
        exact ⟨b0.trans b1.symm, e0⟩
    rw [hk, hij.1, hij.2]
  rwa [card_univ, ZMod.card] at h

variable {t U κ β : ℝ}

/-- One bond in the column `c`, all bonds of the column `0`. -/
theorem cut_cc (hL : 2 ≤ L) (ht : 0 < t) (hκ : 0 ≤ κ) (hβ : 0 < β) (hU : (1 + √2) * (3 * t * Real.exp κ) < U / 2) (k : Fin 3) {c : ZMod L}
    (hc : 2 * c.val = L ∨ 2 * c.val + 1 = L) {b' : Bd L} (hb' : b' ∈ Fc k c) :
    ∑ b ∈ Fc k 0, ‖cc t U β b b'‖ ≤ 16 * Real.exp (-(2 * κ * (L - 1))) * Cw U (3 * t * Real.exp κ) ^ 2
      / (Dl U (3 * t * Real.exp κ) * (1 - Real.exp (-Dl U (3 * t * Real.exp κ) * β)) ^ 2) := by
  have hw : 0 < 3 * t * Real.exp κ := by positivity
  obtain ⟨d0, _⟩ := Dl_facts hw hU
  set C := Cw U (3 * t * Real.exp κ)
  set d := Dl U (3 * t * Real.exp κ)
  obtain ⟨hk', hcol⟩ := mem_Fc.1 hb'
  have hcont : ∀ b : Bd L, Continuous fun τ => ‖corr (ham L t U) β τ (jb b) (jb b')‖ := fun b => (corr_continuous _ _ _ _).norm
  have ha : ∀ p : ZMod L × ZMod L, hgt k (aS p) = dbl (col k (aS p)) := fun p => if_pos rfl
  have h0 : dbl (0 : ZMod L) = 0 := by unfold dbl; rw [ZMod.val_zero]; simp
  obtain ⟨g1, g2⟩ := cut_dist hL hc
  have L1 : ((2 * (L - 1) : ℕ) : ℝ) = 2 * ((L : ℝ) - 1) := by rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have g1' : 2 * ((L : ℝ) - 1) ≤ ((cd (0 - dbl c) : ℕ) : ℝ) + ((cd (0 - 1 - (dbl c - 1)) : ℕ) : ℝ) := by rw [← L1]; exact_mod_cast g1
  have g2' : 2 * ((L : ℝ) - 1) ≤ ((cd (0 - 1 - dbl c) : ℕ) : ℝ) + ((cd (0 - (dbl c - 1)) : ℕ) : ℝ) := by rw [← L1]; exact_mod_cast g2
  have c0 : cd (0 : ZMod (2 * L)) = 0 := by unfold cd; rw [ZMod.val_zero]; omega
  have pt : ∀ τ ∈ Set.Ioo 0 β, ∑ b ∈ Fc k 0, ‖corr (ham L t U) β τ (jb b) (jb b')‖
      ≤ 8 * Real.exp (-(κ * (2 * ((L : ℝ) - 1)))) * (C * gw d β τ) ^ 2 := by
    rintro τ ⟨h1, h2⟩
    refine bond_sum hL (φ := fun z => ((cd (hgt k z - hgt k (aS b'.1)) : ℕ) : ℝ)) (ψ := fun z => ((cd (hgt k z - hgt k (nb b'.1 b'.2)) : ℕ) : ℝ))
      ht hκ h1 h2 hU (lip t k _) (lip t k _) b' (Fc k 0) ?_ ?_
    · intro b hb
      obtain ⟨a, b0⟩ := mem_Fc.1 hb
      simp only [sub_self, c0, hgt_nb, if_pos a, if_pos hk', ha, b0, hcol, h0, Nat.cast_zero, sub_zero]
      exact g1'
    · intro b hb
      obtain ⟨a, b0⟩ := mem_Fc.1 hb
      simp only [sub_self, c0, hgt_nb, if_pos a, if_pos hk', ha, b0, hcol, h0, Nat.cast_zero, sub_zero]
      exact g2'
  have i1 := int_gw (β := β) d0 hβ
  calc _ ≤ ∑ b ∈ Fc k 0, ∫ τ in (0 : ℝ)..β, ‖corr (ham L t U) β τ (jb b) (jb b')‖ :=
        sum_le_sum fun b _ => intervalIntegral.norm_integral_le_integral_norm hβ.le
    _ = ∫ τ in (0 : ℝ)..β, ∑ b ∈ Fc k 0, ‖corr (ham L t U) β τ (jb b) (jb b')‖ :=
        (intervalIntegral.integral_finset_sum fun b _ => (hcont b).intervalIntegrable _ _).symm
    _ ≤ ∫ τ in (0 : ℝ)..β, 8 * Real.exp (-(κ * (2 * ((L : ℝ) - 1)))) * (C * gw d β τ) ^ 2 :=
        intervalIntegral.integral_mono_on_of_le_Ioo hβ.le ((continuous_finset_sum _ fun b _ => hcont b).intervalIntegrable _ _)
          (((((gw_continuous d β).const_mul C).pow 2).const_mul _).intervalIntegrable _ _) pt
    _ = 8 * Real.exp (-(κ * (2 * ((L : ℝ) - 1)))) * C ^ 2 * ∫ τ in (0 : ℝ)..β, gw d β τ ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; funext τ; ring
    _ ≤ 8 * Real.exp (-(κ * (2 * ((L : ℝ) - 1)))) * C ^ 2 * (2 / (d * (1 - Real.exp (-d * β)) ^ 2)) :=
        mul_le_mul_of_nonneg_left i1 (by positivity)
    _ = _ := by rw [show κ * (2 * ((L : ℝ) - 1)) = 2 * κ * (L - 1) by ring]; ring

/-- **The static response is exponentially small.** -/
theorem static_bound (hL : 2 ≤ L) (ht : 0 < t) (hκ : 0 ≤ κ) (hβ : 0 < β) (hU : (1 + √2) * (3 * t * Real.exp κ) < U / 2) (l m : Fin 2) :
    ‖Q (L := L) t U β (fun b => ((del b.2 l : ℝ) : ℂ)) (fun b => ((del b.2 m : ℝ) : ℂ))‖
      ≤ 60 * t ^ 2 * L ^ 3 * Real.exp (-(2 * κ * (L - 1))) * Cw U (3 * t * Real.exp κ) ^ 2
        / (Dl U (3 * t * Real.exp κ) * (1 - Real.exp (-Dl U (3 * t * Real.exp κ) * β)) ^ 2) := by
  classical
  set R := 16 * Real.exp (-(2 * κ * (L - 1))) * Cw U (3 * t * Real.exp κ) ^ 2
      / (Dl U (3 * t * Real.exp κ) * (1 - Real.exp (-Dl U (3 * t * Real.exp κ) * β)) ^ 2) with hR
  have hw : 0 < 3 * t * Real.exp κ := by positivity
  obtain ⟨d0, _⟩ := Dl_facts hw hU
  have hR0 : 0 ≤ R := by positivity
  set c : ZMod L := ((L / 2 : ℕ) : ZMod L) with hcd
  have hcv : c.val = L / 2 := ZMod.val_natCast_of_lt (by omega)
  have hc : 2 * c.val = L ∨ 2 * c.val + 1 = L := by rw [hcv]; omega
  have hc0 : (0 : ZMod L) ≠ c := fun e => by
    have := congrArg ZMod.val e; rw [ZMod.val_zero, hcv] at this; omega
  have one : ∀ k : Fin 3, ‖Q (L := L) t U β (chi k) (chi k)‖ ≤ L ^ 2 * (t ^ 2 * (L * R)) := fun k => by
    rw [Q_chi t U β k c, norm_mul, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e : Q (L := L) t U β (cutf k 0) (cutf k c) = -(t : ℂ) ^ 2 * ∑ b' ∈ Fc k c, ∑ b ∈ Fc k 0, cc t U β b b' := by
      have s1 : ∑ b' ∈ Fc k c, ∑ b, cutf k 0 b * cutf k c b' * mm t U β b b' = ∑ b', ∑ b, cutf k 0 b * cutf k c b' * mm t U β b b' :=
        sum_subset (subset_univ _) fun b' _ hb' => sum_eq_zero fun b _ => by
          have h0 : cutf k c b' = 0 := if_neg fun h => hb' (mem_Fc.2 h)
          rw [h0, mul_zero, zero_mul]
      have s2 : ∀ b', ∑ b ∈ Fc k 0, cutf k 0 b * cutf k c b' * mm t U β b b' = ∑ b, cutf k 0 b * cutf k c b' * mm t U β b b' := fun b' =>
        sum_subset (subset_univ _) fun b _ hb => by
          have h0 : cutf k 0 b = 0 := if_neg fun h => hb (mem_Fc.2 h)
          rw [h0, zero_mul, zero_mul]
      unfold Q
      rw [sum_comm, ← s1, mul_sum]
      refine sum_congr rfl fun b' hb' => ?_
      rw [← s2, mul_sum]
      refine sum_congr rfl fun b hb => ?_
      have h1 := mem_Fc.1 hb'
      have h2 := mem_Fc.1 hb
      rw [show cutf k c b' = 1 from if_pos h1, show cutf k 0 b = 1 from if_pos h2, mm, if_neg fun e => hc0 (by rw [← h2.2, ← h1.2, e])]
      ring
    rw [e, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc _ ≤ ∑ b' ∈ Fc k c, R := (norm_sum_le _ _).trans (sum_le_sum fun b' hb' => (norm_sum_le _ _).trans (cut_cc hL ht hκ hβ hU k hc hb'))
      _ = (Fc k c).card * R := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Fc_card k c) hR0
  refine (Q_del one l m).trans (le_of_eq ?_)
  rw [hR]; ring

end ZeroConductivity
