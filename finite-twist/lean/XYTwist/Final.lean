/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYTwist.Master

/-!
# Sum rules and the lower bound with one free lattice sum

`final_bound`: for modes with all `l_j ≥ l₁ > 0`, any `X > 0`, `β > 0` with `β X < 1`, `2 β d ≤ 1`, and `Σ₁ = ∑_j 1/l_j`, `V` = number of sites:
`E(A) ≥ E(0) + X V (1 - X/(2 l₁) - 2 β d) - X/(4 β (1 - β X)) (Σ₁ - 2 β V + 2 d β² V)`.
Choice in `master`: `t_j = X (1 - β l_j)/l_j`, `b² = β X`; then the weight of `n_j` is EXACTLY `2X - X²/l_j`, and only `∑ n_j = V/2` is used.
-/

open Matrix Finset
open scoped ComplexConjugate

namespace XYT
variable {d L : ℕ} [NeZero L]

/-- A complete set of modes. -/
structure FullModes (A : Bond d L → ℝ) (J : Type) [Fintype J] [DecidableEq J] extends Modes A J where
  comp : ∀ x y, ∑ j, u j x * conj (u j y) = if x = y then 1 else 0

namespace FullModes
variable {A : Bond d L → ℝ} {J : Type} [Fintype J] [DecidableEq J] (m : FullModes A J)

theorem sum_occ {ψ : Cfg (Site d L) → ℂ} (hψ : nrm ψ = 1) : ∑ j, m.occ ψ j = (Fintype.card (Site d L) : ℝ) / 2 := by
  have h : ((∑ j, m.occ ψ j : ℝ) : ℂ) = (Fintype.card (Site d L) : ℂ) / 2 := by
    rw [Complex.ofReal_sum]
    simp only [m.occ_eq hψ]
    rw [sum_comm]
    calc _ = ∑ x : Site d L, (1 / 2 : ℂ) := sum_congr rfl fun x _ => by
          rw [sum_comm, sum_eq_single x (fun y _ hy => ?_) (by simp)]
          · rw [← sum_mul, m.comp, if_pos rfl, if_pos rfl, one_mul]
          · rw [← sum_mul, m.comp, if_neg (Ne.symm hy), zero_mul]
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re, show (Fintype.card (Site d L) : ℂ) / 2 = (((Fintype.card (Site d L) : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re] at h2
  exact h2

/-- Two unit vectors against a kernel. -/
theorem two_pts {Λ : Type} [Fintype Λ] [DecidableEq Λ] (p q : Λ) (e e' : ℂ) (g : Λ → Λ → ℂ) :
    ∑ x, ∑ y, ((if x = p then 1 else 0) - e' * (if x = q then 1 else 0)) * ((if y = p then 1 else 0) - e * (if y = q then 1 else 0)) * g x y
      = g p p - e * g p q - e' * g q p + e' * e * g q q := by
  have s : ∀ (r : Λ) (f : Λ → ℂ), ∑ y, (if y = r then (1 : ℂ) else 0) * f y = f r := fun r f => by simp
  calc _ = ∑ x, ((if x = p then 1 else 0) - e' * (if x = q then 1 else 0)) * (g x p - e * g x q) := sum_congr rfl fun x _ => by
        rw [← s p (g x), ← s q (g x), mul_sum, ← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun y _ => by ring
    _ = (∑ x, (if x = p then (1 : ℂ) else 0) * (g x p - e * g x q)) - e' * ∑ x, (if x = q then (1 : ℂ) else 0) * (g x p - e * g x q) := by
        rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
    _ = _ := by rw [s, s]; ring

/-- The gradient of the unit vector at `x`. -/
noncomputable def gr (A : Bond d L → ℝ) (x : Site d L) (b : Bond d L) : ℂ :=
  (if x = b.1 then 1 else 0) - Complex.exp (Complex.I * A b) * (if x = tip b then 1 else 0)

theorem lap (x y : Site d L) : ∑ j, (m.l j : ℂ) * (m.u j x * conj (m.u j y)) = ∑ b, conj (gr A x b) * gr A y b := by
  have h := m.diag (fun z => if x = z then 1 else 0) (fun z => if y = z then 1 else 0)
  have h1 : ∀ (z : Site d L) (j : J), ∑ w, conj (m.u j w) * (if z = w then (1 : ℂ) else 0) = conj (m.u j z) := fun z j => by simp
  simp only [h1, Complex.conj_conj] at h
  exact h.symm

theorem sum_l_occ (hL : Even L) {ψ : Cfg (Site d L) → ℂ} (hψ : nrm ψ = 1) :
    ∑ j, m.l j * m.occ ψ j = (Fintype.card (Bond d L) : ℝ) + (ev ψ (H A)).re := by
  have h : ((∑ j, m.l j * m.occ ψ j : ℝ) : ℂ) = (Fintype.card (Bond d L) : ℂ) + ev ψ (H A) := by
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_mul, m.occ_eq hψ, mul_sum]
    rw [sum_comm]
    have h1 : ∀ x y : Site d L, ∑ j, (m.l j : ℂ) * (m.u j x * conj (m.u j y) * (if x = y then 1 / 2 else ev ψ ((S x)ᴴ * S y)))
        = ∑ b, conj (gr A x b) * gr A y b * (if x = y then 1 / 2 else ev ψ ((S x)ᴴ * S y)) := fun x y => by
      rw [← sum_mul, ← m.lap, sum_mul]; exact sum_congr rfl fun j _ => by ring
    calc _ = ∑ x : Site d L, ∑ y, ∑ b, conj (gr A x b) * gr A y b * (if x = y then 1 / 2 else ev ψ ((S x)ᴴ * S y)) :=
          sum_congr rfl fun x _ => by rw [sum_comm]; exact sum_congr rfl fun y _ => h1 x y
      _ = ∑ b : Bond d L, ∑ x, ∑ y, conj (gr A x b) * gr A y b * (if x = y then 1 / 2 else ev ψ ((S x)ᴴ * S y)) := by
          exact (sum_comm.trans (sum_congr rfl fun x _ => sum_comm)).symm
      _ = ∑ b : Bond d L, (1 - ev ψ (hop A b)) := sum_congr rfl fun b _ => by
          have hne := tip_ne hL b
          have e1 : ∀ x, conj (gr A x b) = (if x = b.1 then 1 else 0) - Complex.exp (-(Complex.I * A b)) * (if x = tip b then 1 else 0) := by
            intro x
            unfold gr
            rw [map_sub, map_mul, conj_exp]
            by_cases h1 : x = b.1 <;> by_cases h2 : x = tip b <;> simp [h1, h2]
          have e2 := two_pts b.1 (tip b) (Complex.exp (Complex.I * A b)) (Complex.exp (-(Complex.I * A b)))
            fun x y => if x = y then 1 / 2 else ev ψ ((S x)ᴴ * S y)
          simp only [e1]
          refine e2.trans ?_
          rw [if_pos rfl, if_pos rfl, if_neg hne, if_neg hne.symm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, hop, ev_add, ev_smul, ev_smul]
          ring
      _ = _ := by rw [sum_sub_distrib, H, ev_neg, ev_sum, sum_const, card_univ, nsmul_eq_mul]; ring
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.add_re, Complex.natCast_re] at h2
  exact h2

theorem sum_l (hL : Even L) : ∑ j, m.l j = 2 * (Fintype.card (Bond d L) : ℝ) := by
  have h : ((∑ j, m.l j : ℝ) : ℂ) = 2 * (Fintype.card (Bond d L) : ℂ) := by
    rw [Complex.ofReal_sum]
    calc _ = ∑ j, (m.l j : ℂ) * ∑ x, conj (m.u j x) * m.u j x := sum_congr rfl fun j _ => by rw [m.orth, if_pos rfl, mul_one]
      _ = ∑ x : Site d L, ∑ j, (m.l j : ℂ) * (m.u j x * conj (m.u j x)) := by
          simp only [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun x _ => sum_congr rfl fun j _ => by ring
      _ = ∑ b : Bond d L, ∑ x, conj (gr A x b) * gr A x b := by simp only [m.lap]; rw [sum_comm]
      _ = ∑ b : Bond d L, (2 : ℂ) := sum_congr rfl fun b _ => by
          have hne := tip_ne hL b
          have e1 : ∀ x, conj (gr A x b) * gr A x b = (if x = b.1 then 1 else 0) + (if x = tip b then 1 else 0) := by
            intro x
            unfold gr
            by_cases h1 : x = b.1
            · have h2 : x ≠ tip b := h1 ▸ hne
              rw [if_pos h1, if_neg h2]; simp
            · by_cases h2 : x = tip b
              · rw [if_neg h1, if_pos h2, mul_one, zero_sub, map_neg, neg_mul_neg, conj_exp, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]; simp
              · rw [if_neg h1, if_neg h2]; simp
          simp only [e1, sum_add_distrib, sum_ite_eq', mem_univ, if_true]; norm_num
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  exact_mod_cast h

/-- The lower bound with the lattice sum `∑ 1/l_j`. -/
theorem final_bound (hL : Even L) {E₀ E : ℝ} (h₀ : IsLowest (H (d := d) (L := L) 0) E₀) (hE : IsLowest (H A) E) (hJ : Fintype.card J = Fintype.card (Site d L))
    {l₁ X β : ℝ} (hl : 0 < l₁) (hj : ∀ j, l₁ ≤ m.l j) (hX : 0 < X) (hβ : 0 < β) (h1 : β * X < 1) (h2 : 2 * β * d ≤ 1) :
    E₀ + X * (Fintype.card (Site d L) : ℝ) * (1 - X / (2 * l₁) - 2 * β * d)
      - X / (4 * β * (1 - β * X)) * (∑ j, 1 / m.l j - 2 * β * (Fintype.card (Site d L) : ℝ) + 2 * d * β ^ 2 * (Fintype.card (Site d L) : ℝ)) ≤ E := by
  obtain ⟨φ, hφ, hφ'⟩ := hE.1
  -- normalise the ground state
  obtain ⟨ψ, hψ, hψE⟩ : ∃ ψ : Cfg (Site d L) → ℂ, nrm ψ = 1 ∧ (ev ψ (H A)).re = E := by
    have hp := nrm_pos hφ
    refine ⟨(((Real.sqrt (nrm φ))⁻¹ : ℝ) : ℂ) • φ, ?_, ?_⟩
    · have e0 : ∀ c : ℝ, nrm ((c : ℂ) • φ) = c * c * nrm φ := fun c => by
        unfold nrm; rw [mul_sum]
        exact sum_congr rfl fun x _ => by rw [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal]
      rw [e0, ← mul_inv, Real.mul_self_sqrt hp.le]; exact inv_mul_cancel₀ hp.ne'
    · have e1 : ev φ (H A) = ((E * nrm φ : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, ← ev_one, ← ev_smul]; unfold ev; rw [hφ', smul_mulVec, one_mulVec]
      have e2 : ev ((((Real.sqrt (nrm φ))⁻¹ : ℝ) : ℂ) • φ) (H A) = (((Real.sqrt (nrm φ))⁻¹ * (Real.sqrt (nrm φ))⁻¹ : ℝ) : ℂ) * ev φ (H A) := by
        unfold ev
        rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, RCLike.star_def, Complex.conj_ofReal]; push_cast; ring
      rw [e2, e1, ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_inv, Real.mul_self_sqrt hp.le]
      field_simp
  set V : ℝ := (Fintype.card (Site d L) : ℝ) with hV
  have hB : (Fintype.card (Bond d L) : ℝ) = d * V := by rw [Fintype.card_prod, Fintype.card_fin, hV]; push_cast; ring
  have hV0 : 0 ≤ V := Nat.cast_nonneg _
  have r1 := m.sum_occ hψ
  have r2 := m.sum_l_occ hL hψ
  have r3 := m.sum_l hL
  rw [hB, hψE] at r2
  rw [hB] at r3
  have hbX : 0 < β * X := mul_pos hβ hX
  have hcX : 0 < 1 - β * X := by linarith
  have hab : Real.sqrt (1 - β * X) ^ 2 + Real.sqrt (β * X) ^ 2 = 1 := by rw [Real.sq_sqrt hcX.le, Real.sq_sqrt hbX.le]; ring
  have key := m.master hL h₀ hψ (weak _ _ hab (Real.sqrt_pos.2 hcX).ne' (Real.sqrt_pos.2 hbX).ne') (fun j => X * (1 - β * m.l j) / m.l j)
  have ec : (weak _ _ hab (Real.sqrt_pos.2 hcX).ne' (Real.sqrt_pos.2 hbX).ne').c = 1 - β * X := Real.sq_sqrt hcX.le
  have er : (weak _ _ hab (Real.sqrt_pos.2 hcX).ne' (Real.sqrt_pos.2 hbX).ne').r = 1 / (4 * (1 - β * X) * (β * X)) := by
    show 1 / (4 * Real.sqrt (1 - β * X) ^ 2 * Real.sqrt (β * X) ^ 2) = _
    rw [Real.sq_sqrt hcX.le, Real.sq_sqrt hbX.le]
  rw [ec, er, hψE] at key
  set r : ℝ := 1 / (4 * (1 - β * X) * (β * X)) with hr
  have hr0 : 0 < r := by positivity
  have hlj : ∀ j, 0 < m.l j := fun j => hl.trans_le (hj j)
  -- the weight of `n_j` is `2 X - X² / l_j`
  have hterm : ∀ j, X * (2 - X / l₁) * m.occ ψ j - r * X ^ 2 * (1 / m.l j - 2 * β + β ^ 2 * m.l j) + β * X ^ 2 * (1 - β * m.l j)
      - (1 - (1 - β * X) ^ 2) * (m.l j * m.occ ψ j)
      ≤ m.l j * (2 * (X * (1 - β * m.l j) / m.l j) * ((1 - β * X) * (m.occ ψ j - 1 / 2) + 1 / 2)
        - (X * (1 - β * m.l j) / m.l j) ^ 2 * (m.occ ψ j - 1 / 2 + r)) := by
    intro j
    have h3 := hlj j
    have h4 := m.occ_nonneg ψ j
    have h5 : 1 / m.l j ≤ 1 / l₁ := one_div_le_one_div_of_le hl (hj j)
    have h6 : m.l j * (2 * (X * (1 - β * m.l j) / m.l j) * ((1 - β * X) * (m.occ ψ j - 1 / 2) + 1 / 2)
        - (X * (1 - β * m.l j) / m.l j) ^ 2 * (m.occ ψ j - 1 / 2 + r))
        = (2 * X - X ^ 2 * (1 / m.l j)) * m.occ ψ j - r * X ^ 2 * (1 / m.l j - 2 * β + β ^ 2 * m.l j) + β * X ^ 2 * (1 - β * m.l j)
          - (1 - (1 - β * X) ^ 2) * (m.l j * m.occ ψ j) + (1 / 2) * (X ^ 2 * (1 - β * m.l j) ^ 2 * (1 / m.l j)) := by
      field_simp; ring
    rw [h6]
    have h7 : 0 ≤ (1 / 2) * (X ^ 2 * (1 - β * m.l j) ^ 2 * (1 / m.l j)) := by positivity
    have h8 : X * (2 - X / l₁) * m.occ ψ j ≤ (2 * X - X ^ 2 * (1 / m.l j)) * m.occ ψ j := by
      refine mul_le_mul_of_nonneg_right ?_ h4
      have : X ^ 2 * (1 / m.l j) ≤ X ^ 2 * (1 / l₁) := mul_le_mul_of_nonneg_left h5 (sq_nonneg X)
      calc X * (2 - X / l₁) = 2 * X - X ^ 2 * (1 / l₁) := by ring
        _ ≤ _ := by linarith
    linarith
  have hsum := sum_le_sum fun j (_ : j ∈ (univ : Finset J)) => hterm j
  have e5 : ∑ j, (X * (2 - X / l₁) * m.occ ψ j - r * X ^ 2 * (1 / m.l j - 2 * β + β ^ 2 * m.l j) + β * X ^ 2 * (1 - β * m.l j)
      - (1 - (1 - β * X) ^ 2) * (m.l j * m.occ ψ j))
      = X * (2 - X / l₁) * (V / 2) - r * X ^ 2 * (∑ j, 1 / m.l j - 2 * β * V + β ^ 2 * (2 * (d * V))) + β * X ^ 2 * (V - β * (2 * (d * V)))
        - (1 - (1 - β * X) ^ 2) * (d * V + E) := by
    have hc : ∀ c : ℝ, ∑ _j : J, c = c * V := fun c => by rw [sum_const, card_univ, nsmul_eq_mul, hJ, mul_comm]
    have q1 : ∑ j, (1 / m.l j - 2 * β + β ^ 2 * m.l j) = ∑ j, 1 / m.l j - 2 * β * V + β ^ 2 * (2 * (d * V)) := by
      rw [sum_add_distrib, sum_sub_distrib, hc, ← mul_sum, r3]
    have q2 : ∑ j, (1 - β * m.l j) = V - β * (2 * (d * V)) := by rw [sum_sub_distrib, hc, ← mul_sum, r3, one_mul]
    rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, r1, q1, q2, r2]
  rw [e5] at hsum
  have h9 : 0 ≤ β * X ^ 2 * (V - β * (2 * (d * V))) := by
    have : V - β * (2 * (d * V)) = V * (1 - 2 * β * d) := by ring
    rw [this]; exact mul_nonneg (by positivity) (mul_nonneg hV0 (by linarith))
  have h10 : X / (4 * β * (1 - β * X)) = r * X ^ 2 := by rw [hr]; field_simp
  have h11 : 0 ≤ (β * X) ^ 2 * (d * V) := by positivity
  rw [h10]
  have h12 : X * V * (1 - X / (2 * l₁) - 2 * β * d) = X * (2 - X / l₁) * (V / 2) - 2 * (β * X) * (d * V) := by field_simp
  rw [h12]
  nlinarith [hsum, key, h9, h11]
end FullModes
end XYT
