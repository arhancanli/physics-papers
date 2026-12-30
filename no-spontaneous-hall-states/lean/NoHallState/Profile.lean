/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoHallState.Base

/-!
# In one and two dimensions a rotation can fade out at no cost

`exists_profile`: for `d ≤ 2`, `D`, `a` and `ε > 0` there are a function `ψ` on `ℤ^d` and a number `B` with `ψ = 1` on the cube of radius `D`,
`∑_z (ψ(z+e) - ψ(z))² ≤ ε` for every step `e` with `|e| ≤ a`, and `∑_z ψ(z)² ≤ B` (sums over arbitrary finite sets of `z`).
This is the only place where the dimension enters.
-/

open Finset

namespace NoHallState

variable {d : ℕ}

/-- The size of a vector: the largest modulus of a coordinate. -/
def nm (z : Fin d → ℤ) : ℕ := univ.sup fun i => (z i).natAbs

theorem nm_le {z : Fin d → ℤ} {r : ℕ} : nm z ≤ r ↔ ∀ i, (z i).natAbs ≤ r := by simp [nm]

theorem nm_add (z e : Fin d → ℤ) : nm (z + e) ≤ nm z + nm e := by
  rw [nm_le]; intro i
  have h1 := nm_le.1 (le_refl (nm z)) i
  have h2 := nm_le.1 (le_refl (nm e)) i
  rw [Pi.add_apply]; omega

theorem nm_neg (z : Fin d → ℤ) : nm (-z) = nm z := by simp [nm]

/-- The cube of radius `r`. -/
def cube (d r : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(r : ℤ)) r

theorem mem_cube {z : Fin d → ℤ} {r : ℕ} : z ∈ cube d r ↔ nm z ≤ r := by
  rw [cube, Fintype.mem_piFinset, nm_le]
  refine forall_congr' fun i => ?_
  rw [Finset.mem_Icc]; omega

theorem card_cube (d r : ℕ) : (cube d r).card = (2 * r + 1) ^ d := by
  rw [cube, Fintype.card_piFinset, prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1; omega

/-- Harmonic numbers. -/
noncomputable def har (r : ℕ) : ℝ := ∑ i ∈ range r, 1 / ((i : ℝ) + 1)

theorem har_succ (r : ℕ) : har (r + 1) = har r + 1 / ((r : ℝ) + 1) := by rw [har, sum_range_succ, ← har]

theorem har_nonneg (r : ℕ) : 0 ≤ har r := sum_nonneg fun i _ => by positivity

theorem har_mono : Monotone har := monotone_nat_of_le_succ fun r => by
  rw [har_succ]; linarith [show (0:ℝ) ≤ 1 / ((r : ℝ) + 1) by positivity]

theorem har_tendsto : Filter.Tendsto har Filter.atTop Filter.atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop

/-- `∑_{|z| ≤ r} 1/(|z|+1)² ≤ 1 + 8 har (r+1)` in dimension at most two. -/
theorem sum_cube (hd : d ≤ 2) (r : ℕ) : ∑ z ∈ cube d r, (1 / ((nm z : ℝ) + 1)) ^ 2 ≤ 1 + 8 * har (r + 1) := by
  induction r with
  | zero =>
    have : ∑ z ∈ cube d 0, (1 / ((nm z : ℝ) + 1)) ^ 2 ≤ ∑ z ∈ cube d 0, (1 : ℝ) := by
      refine sum_le_sum fun z _ => ?_
      have h1 : (1 : ℝ) ≤ (nm z : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (nm z)]
      exact pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; exact h1)
    rw [sum_const, card_cube, nsmul_eq_mul, mul_one] at this
    refine this.trans ?_
    simp; exact har_nonneg 1
  | succ r ih =>
    have hsub : cube d r ⊆ cube d (r + 1) := fun z hz => by rw [mem_cube] at hz ⊢; omega
    rw [← sum_sdiff hsub, har_succ]
    have h1 : ∑ z ∈ cube d (r + 1) \ cube d r, (1 / ((nm z : ℝ) + 1)) ^ 2 ≤ 8 * (1 / (((r + 1 : ℕ) : ℝ) + 1)) := by
      have h2 : ∀ z ∈ cube d (r + 1) \ cube d r, (1 / ((nm z : ℝ) + 1)) ^ 2 = (1 / ((r : ℝ) + 2)) ^ 2 := by
        intro z hz
        rw [mem_sdiff, mem_cube, mem_cube] at hz
        have : nm z = r + 1 := by omega
        rw [this]; push_cast; ring_nf
      rw [sum_congr rfl h2, sum_const, card_sdiff_of_subset hsub, card_cube, card_cube, nsmul_eq_mul]
      have h3 : (2 * (r + 1) + 1) ^ d - (2 * r + 1) ^ d ≤ 8 * (r + 1) := by
        rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
        · simp
        · rw [pow_one, pow_one]; omega
        · have : (2 * (r + 1) + 1) ^ 2 = (2 * r + 1) ^ 2 + 8 * (r + 1) := by ring
          omega
      have h4 : (((2 * (r + 1) + 1) ^ d - (2 * r + 1) ^ d : ℕ) : ℝ) ≤ 8 * ((r : ℝ) + 2) := by
        have : (((2 * (r + 1) + 1) ^ d - (2 * r + 1) ^ d : ℕ) : ℝ) ≤ ((8 * (r + 1) : ℕ) : ℝ) := by exact_mod_cast h3
        push_cast at this ⊢; linarith
      calc _ ≤ 8 * ((r : ℝ) + 2) * (1 / ((r : ℝ) + 2)) ^ 2 := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = _ := by push_cast; field_simp; ring
    linarith

/-- The logarithmic profile. -/
noncomputable def lp (R : ℕ) (r : ℕ) : ℝ := min 1 (max 0 ((har R - har r) / (har R / 2)))

theorem lp_nonneg (R r : ℕ) : 0 ≤ lp R r := le_min zero_le_one (le_max_left _ _)
theorem lp_le_one (R r : ℕ) : lp R r ≤ 1 := min_le_left _ _

theorem lp_zero {R r : ℕ} (h : R ≤ r) : lp R r = 0 := by
  have h1 : (har R - har r) / (har R / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [har_mono h]) (by linarith [har_nonneg R])
  rw [lp, max_eq_left h1]; exact min_eq_right zero_le_one

theorem lp_one {R r D : ℕ} (hD : r ≤ D) (hR : 0 < har R) (h : 2 * har D ≤ har R) : lp R r = 1 := by
  have h1 : 1 ≤ (har R - har r) / (har R / 2) := by
    rw [le_div_iff₀ (by linarith)]; linarith [har_mono hD]
  exact min_eq_left (h1.trans (le_max_right _ _))

theorem lp_lip {R : ℕ} (hR : 0 < har R) (r s : ℕ) : |lp R r - lp R s| ≤ (2 / har R) * |har r - har s| := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  rw [← sub_div, show har R - har r - (har R - har s) = har s - har r by ring, abs_div, abs_sub_comm, abs_of_pos (by linarith : 0 < har R / 2)]
  apply le_of_eq; field_simp

/-- One step of size one. -/
theorem har_step {r s : ℕ} (h1 : s ≤ r + 1) (h2 : r ≤ s + 1) : |har r - har s| ≤ 2 * (1 / ((r : ℝ) + 1)) := by
  rcases (by omega : s = r ∨ s = r + 1 ∨ r = s + 1) with rfl | rfl | rfl
  · rw [sub_self, abs_zero]; positivity
  · rw [har_succ, show har r - (har r + 1 / ((r : ℝ) + 1)) = -(1 / ((r : ℝ) + 1)) by ring, abs_neg, abs_of_pos (by positivity)]
    linarith [show (0:ℝ) < 1 / ((r : ℝ) + 1) by positivity]
  · rw [har_succ, add_sub_cancel_left, abs_of_pos (by positivity)]
    push_cast
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) s]

theorem step_one (hd : d ≤ 2) {R : ℕ} (hR : 0 < har R) (e : Fin d → ℤ) (he : nm e ≤ 1) (F : Finset (Fin d → ℤ)) :
    ∑ z ∈ F, (lp R (nm (z + e)) - lp R (nm z)) ^ 2 ≤ (4 / har R) ^ 2 * (1 + 8 * (har R + 1)) := by
  have p : ∀ z : Fin d → ℤ, (lp R (nm (z + e)) - lp R (nm z)) ^ 2
      ≤ if nm z ≤ R then (4 / har R) ^ 2 * (1 / ((nm z : ℝ) + 1)) ^ 2 else 0 := by
    intro z
    have h1 := nm_add z e
    have h2 := nm_add (z + e) (-e)
    rw [add_neg_cancel_right, nm_neg] at h2
    split_ifs with hz
    · rw [← mul_pow, ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [abs_sub_comm]
      refine (lp_lip hR _ _).trans ?_
      have := mul_le_mul_of_nonneg_left (har_step (r := nm z) (s := nm (z + e)) (by omega) (by omega)) (by positivity : 0 ≤ 2 / har R)
      refine this.trans (le_of_eq ?_); ring
    · rw [lp_zero (by omega), lp_zero (by omega)]; simp
  refine (sum_le_sum fun z _ => p z).trans ?_
  rw [← sum_filter]
  have h3 : F.filter (fun z => nm z ≤ R) ⊆ cube d R := fun z hz => mem_cube.2 (mem_filter.1 hz).2
  refine (sum_le_sum_of_subset_of_nonneg h3 fun _ _ _ => by positivity).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ((sum_cube hd R).trans ?_) (by positivity)
  rw [har_succ]
  have : 1 / ((R : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) R]
  linarith

/-- Every step of size `a + 1` is a step of size `a` and a step of size one. -/
theorem split_step (a : ℕ) (e : Fin d → ℤ) (he : nm e ≤ a + 1) : ∃ u v : Fin d → ℤ, e = u + v ∧ nm u ≤ a ∧ nm v ≤ 1 := by
  refine ⟨fun i => e i - (e i).sign, fun i => (e i).sign, by ext i; simp, nm_le.2 fun i => ?_, nm_le.2 fun i => ?_⟩
  · have := nm_le.1 he i
    rcases lt_trichotomy (e i) 0 with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg h]; omega
    · rw [h]; simp
    · rw [Int.sign_eq_one_of_pos h]; omega
  · rcases lt_trichotomy (e i) 0 with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg h]; simp
    · rw [h]; simp
    · rw [Int.sign_eq_one_of_pos h]; simp

theorem step_any {f : (Fin d → ℤ) → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ e : Fin d → ℤ, nm e ≤ 1 → ∀ F : Finset (Fin d → ℤ), ∑ z ∈ F, (f (z + e) - f z) ^ 2 ≤ η) (a : ℕ) :
    ∀ e : Fin d → ℤ, nm e ≤ a → ∀ F : Finset (Fin d → ℤ), ∑ z ∈ F, (f (z + e) - f z) ^ 2 ≤ 4 ^ a * η := by
  induction a with
  | zero => intro e he F; rw [pow_zero, one_mul]; exact h e (by omega) F
  | succ a ih =>
    intro e he F
    obtain ⟨u, v, rfl, hu, hv⟩ := split_step a e he
    have h1 := ih u hu F
    have h2 := h v hv (F.map (addRightEmbedding u))
    rw [sum_map] at h2
    simp only [addRightEmbedding_apply] at h2
    have h3 : ∑ z ∈ F, (f (z + (u + v)) - f z) ^ 2
        ≤ 2 * ∑ z ∈ F, (f (z + u + v) - f (z + u)) ^ 2 + 2 * ∑ z ∈ F, (f (z + u) - f z) ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun z _ => ?_
      rw [← add_assoc]
      nlinarith [sq_nonneg ((f (z + u + v) - f (z + u)) - (f (z + u) - f z))]
    have h4 : (1 : ℝ) ≤ 4 ^ a := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right h4 hη]

theorem energy_tendsto (c : ℝ) : Filter.Tendsto (fun h : ℝ => c * ((4 / h) ^ 2 * (1 + 8 * (h + 1)))) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun h : ℝ => h⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
  have h2 : Filter.Tendsto (fun h : ℝ => (c * 144) * (h⁻¹ * h⁻¹) + (c * 128) * h⁻¹) Filter.atTop (nhds ((c * 144) * (0 * 0) + (c * 128) * 0)) :=
    ((h1.mul h1).const_mul _).add (h1.const_mul _)
  simp only [mul_zero, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with h hh
  field_simp; ring

/-- **Cheap profiles in dimension at most two.** -/
theorem exists_profile (hd : d ≤ 2) (D a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ψ : (Fin d → ℤ) → ℝ) (B : ℝ), 0 ≤ B ∧ (∀ z, nm z ≤ D → ψ z = 1) ∧
      (∀ e, nm e ≤ a → ∀ F : Finset (Fin d → ℤ), ∑ z ∈ F, (ψ (z + e) - ψ z) ^ 2 ≤ ε) ∧
      ∀ F : Finset (Fin d → ℤ), ∑ z ∈ F, ψ z ^ 2 ≤ B := by
  have hlim := energy_tendsto (4 ^ a)
  obtain ⟨R, h1, h2, h3⟩ := (((hlim.comp har_tendsto).eventually (gt_mem_nhds hε)).and
    ((har_tendsto.eventually_gt_atTop 0).and (har_tendsto.eventually_ge_atTop (2 * har D)))).exists
  refine ⟨fun z => lp R (nm z), (cube d R).card, Nat.cast_nonneg _, fun z hz => lp_one hz h2 h3, fun e he F => ?_, fun F => ?_⟩
  · exact (step_any (f := fun z => lp R (nm z)) (η := (4 / har R) ^ 2 * (1 + 8 * (har R + 1))) (by positivity)
      (fun e he F => step_one hd h2 e he F) a e he F).trans h1.le
  · have p : ∀ z : Fin d → ℤ, lp R (nm z) ^ 2 ≤ (if nm z ≤ R then (1 : ℝ) else 0) := by
      intro z; split_ifs with hz
      · exact pow_le_one₀ (lp_nonneg _ _) (lp_le_one _ _)
      · rw [lp_zero (by omega)]; simp
    refine (sum_le_sum fun z _ => p z).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
    exact card_le_card fun z hz => mem_cube.2 (mem_filter.1 hz).2

end NoHallState
