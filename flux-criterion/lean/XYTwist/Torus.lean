/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYTwist.Cut

/-!
# Gaussian domination with a gauge field on the torus `(ℤ/L)^d`, `L` even, at `T = 0`

Bonds `b = (x, μ)` go from `x` to `tip b = x + e_μ`.  `A b` is any real number, `h b` any complex number.
* `H A = - ∑_b (e^{iA_b} S⁺_x S⁻_y + e^{-iA_b} S⁺_y S⁻_x)`, `D A b = S⁻_x - e^{iA_b} S⁻_y`.
* `gaussian_domination`: `H_A - E(0) - ∑_b (h̄_b D_b + h_b D_b*) + ∑_b |h_b|² ≥ 0` as a matrix (Proposition 3.1 of the paper in the limit `β → ∞`, with another proof).
* `diamagnetic`: `E(0) ≤ E(A)`.   `energy_bound`: `E(0) + ∑_b |⟨D_b⟩|² ≤ ⟨H_A⟩` in every normalised state.
-/

open Matrix Finset
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace XYT

/-- The sites of the torus. -/
abbrev Site (d L : ℕ) := Fin d → ZMod L
/-- The bonds: `(x, μ)` is the bond from `x` to `x + e_μ`. -/
abbrev Bond (d L : ℕ) := Site d L × Fin d
def tip {d L : ℕ} (b : Bond d L) : Site d L := b.1 + Pi.single b.2 1

section torus
variable {d L : ℕ} [NeZero L]

noncomputable def hop (A : Bond d L → ℝ) (b : Bond d L) : Op (Site d L) :=
  Complex.exp (Complex.I * A b) • ((S b.1)ᴴ * S (tip b)) + Complex.exp (-(Complex.I * A b)) • ((S (tip b))ᴴ * S b.1)
/-- The Hamiltonian with the gauge field `A`. -/
noncomputable def H (A : Bond d L → ℝ) : Op (Site d L) := -∑ b, hop A b
noncomputable def D (A : Bond d L → ℝ) (b : Bond d L) : Op (Site d L) := S b.1 - Complex.exp (Complex.I * A b) • S (tip b)

omit [NeZero L] in
theorem refl_side [NeZero L] (hL : Even L) (t : ZMod L) : (-1 - t).val < L / 2 ↔ ¬ t.val < L / 2 := by
  have h1 := ZMod.val_lt t
  have h2 : (-1 - t : ZMod L) = ((L - 1 - t.val : ℕ) : ZMod L) := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast; rw [ZMod.natCast_self, ZMod.natCast_zmod_val]; ring
  rw [h2, ZMod.val_natCast_of_lt (by omega)]
  obtain ⟨k, hk⟩ := hL
  omega

theorem step_side (hL : Even L) (t : ZMod L) : (t.val < L / 2 ↔ (t + 1).val < L / 2) ∨ 2 * (t + 1) = 0 := by
  have h1 := ZMod.val_lt t
  have h2 : t + 1 = ((t.val + 1 : ℕ) : ZMod L) := by push_cast; rw [ZMod.natCast_zmod_val]
  obtain ⟨k, hk⟩ := hL
  by_cases h3 : t.val + 1 = L
  · right; rw [h2, h3, ZMod.natCast_self, mul_zero]
  · by_cases h4 : t.val + 1 = k
    · right
      rw [h2, h4, ← Nat.cast_ofNat, ← Nat.cast_mul, show 2 * k = L by omega, ZMod.natCast_self]
    · left; rw [h2, ZMod.val_natCast_of_lt (by omega)]; omega

/-- The reflection at the plane between `x_μ = a` and `x_μ = a + 1`. -/
def torusCut (hL : Even L) (μ : Fin d) (a : ZMod L) : Cut (B := Bond d L) Prod.fst tip where
  r x := Function.update x μ (2 * a + 1 - x μ)
  rr x := by rw [Function.update_idem, Function.update_self, sub_sub_cancel, Function.update_eq_self]
  left x := decide ((x μ - a - 1).val < L / 2)
  left_r x := by
    have h := refl_side hL (x μ - a - 1)
    rw [show (-1 - (x μ - a - 1) : ZMod L) = 2 * a + 1 - x μ - a - 1 by ring] at h
    simp only [Function.update_self, h, decide_not]
  ρ b := if b.2 = μ then (Function.update (tip b) μ (2 * a + 1 - tip b μ), b.2) else (Function.update b.1 μ (2 * a + 1 - b.1 μ), b.2)
  ρρ b := by
    obtain ⟨x, ν⟩ := b
    by_cases h : ν = μ
    · subst h
      rw [if_pos rfl, if_pos rfl]
      refine Prod.ext (funext fun i => ?_) rfl
      by_cases hi : i = ν
      · subst hi; simp [tip]
      · simp [tip, Function.update_of_ne hi, Pi.single_eq_of_ne hi]
    · rw [if_neg h, if_neg h]
      refine Prod.ext (funext fun i => ?_) rfl
      by_cases hi : i = μ
      · subst hi; simp
      · simp [Function.update_of_ne hi]
  rev b := decide (b.2 = μ)
  ends b := by
    obtain ⟨x, ν⟩ := b
    by_cases h : ν = μ
    · subst h
      rw [if_pos (by simp)]
      simp only [if_pos]
      refine ⟨trivial, funext fun i => ?_⟩
      by_cases hi : i = ν
      · subst hi; simp [tip]; ring
      · simp [tip, Function.update_of_ne hi, Pi.single_eq_of_ne hi]
    · rw [if_neg (by simpa using h)]
      simp only [if_neg h]
      refine ⟨trivial, funext fun i => ?_⟩
      by_cases hi : i = μ
      · subst hi; simp [tip, Pi.single_eq_of_ne (Ne.symm h)]
      · simp [tip, Function.update_of_ne hi]
  split b := by
    obtain ⟨x, ν⟩ := b
    by_cases h : ν = μ
    · subst h
      have e : tip (x, ν) ν - a - 1 = (x ν - a - 1) + 1 := by simp [tip]; ring
      rcases step_side hL (x ν - a - 1) with h1 | h1
      · left; show decide ((x ν - a - 1).val < L / 2) = decide ((tip (x, ν) ν - a - 1).val < L / 2)
        rw [e]; exact decide_eq_decide.2 h1
      · right
        have e2 : tip (x, ν) = Function.update x ν (2 * a + 1 - x ν) := funext fun i => by
          by_cases hi : i = ν
          · subst hi; simp only [tip, Pi.add_apply, Pi.single_eq_same, Function.update_self]; linear_combination h1
          · simp [tip, Function.update_of_ne hi, Pi.single_eq_of_ne hi]
        refine ⟨e2, ?_⟩
        rw [if_pos rfl]
        refine Prod.ext ?_ rfl
        show Function.update (tip (x, ν)) ν _ = x
        rw [e2, Function.update_idem, Function.update_self, sub_sub_cancel, Function.update_eq_self]
    · left; simp [tip, Pi.single_eq_of_ne (Ne.symm h)]

theorem two_le (hL : Even L) : 2 ≤ L := by
  have := NeZero.ne L; obtain ⟨k, hk⟩ := hL; omega

omit [NeZero L] in
theorem tip_ne [NeZero L] (hL : Even L) (b : Bond d L) : b.1 ≠ tip b := by
  intro h
  haveI : Fact (1 < L) := ⟨two_le hL⟩
  have := congrFun h b.2
  simp [tip] at this

theorem torus_cov (hL : Even L) (b : Bond d L) :
    ∃ i : Fin d × ZMod L, (torusCut hL i.1 i.2).left b.1 ≠ (torusCut hL i.1 i.2).left (tip b) := by
  obtain ⟨x, μ⟩ := b
  refine ⟨(μ, x μ), ?_⟩
  show decide ((x μ - x μ - 1).val < L / 2) ≠ decide ((tip (x, μ) μ - x μ - 1).val < L / 2)
  have h0 : (tip (x, μ) μ - x μ - 1 : ZMod L) = 0 := by simp [tip]
  have h1 := refl_side hL (0 : ZMod L)
  have h2 := two_le hL
  rw [show (-1 - 0 : ZMod L) = x μ - x μ - 1 by ring, ZMod.val_zero] at h1
  rw [h0, ZMod.val_zero]
  have h3 : 0 < L / 2 := by omega
  have h4 : ¬ (x μ - x μ - 1).val < L / 2 := fun h => h1.1 h h3
  rw [decide_eq_false h4, decide_eq_true h3]; decide

theorem H_herm (A : Bond d L → ℝ) : (H A).IsHermitian := by
  unfold H IsHermitian
  rw [conjTranspose_neg, conjTranspose_sum]
  congr 1; refine sum_congr rfl fun b _ => ?_
  unfold hop
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_conj, add_comm]
  simp

theorem conj_exp (a : ℝ) : conj (Complex.exp (Complex.I * a)) = Complex.exp (-(Complex.I * a)) := by
  rw [← Complex.exp_conj]; simp
theorem exp_unit (a : ℝ) : Complex.normSq (Complex.exp (Complex.I * a)) = 1 := by
  rw [Complex.normSq_eq_norm_sq, mul_comm, Complex.norm_exp_ofReal_mul_I]; norm_num

/-- The sum of the matrices of the bonds. -/
theorem sum_Kb (A : Bond d L → ℝ) (h : Bond d L → ℂ) : ∑ b, Kb b.1 (tip b) (Complex.exp (Complex.I * A b), h b)
    = H A - ∑ b, (conj (h b) • D A b + h b • (D A b)ᴴ) + ((∑ b, Complex.normSq (h b) : ℝ) : ℂ) • (1 : Op (Site d L)) := by
  unfold H
  rw [Complex.ofReal_sum, sum_smul, ← sum_neg_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  unfold Kb hop D
  simp only [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, RCLike.star_def, conj_exp, Complex.conj_conj]

theorem ev_total (A : Bond d L → ℝ) (h : Bond d L → ℂ) (ψ : Cfg (Site d L) → ℂ) :
    ev ψ (H A - ∑ b, (conj (h b) • D A b + h b • (D A b)ᴴ) + ((∑ b, Complex.normSq (h b) : ℝ) : ℂ) • (1 : Op (Site d L)))
      = (En (B := Bond d L) Prod.fst tip (fun b => (Complex.exp (Complex.I * A b), h b)) ψ : ℂ) := by
  rw [← sum_Kb, ev_sum, En, Complex.ofReal_sum]
  exact sum_congr rfl fun b _ => ev_Kb _ _ _ _

/-- **Gaussian domination with a gauge field** (Proposition 3.1 of the paper at `T = 0`). -/
theorem gaussian_domination (hL : Even L) {E₀ : ℝ} (h₀ : IsLowest (H (d := d) (L := L) 0) E₀) (A : Bond d L → ℝ) (h : Bond d L → ℂ) :
    (H A - (E₀ : ℂ) • (1 : Op (Site d L)) - ∑ b, (conj (h b) • D A b + h b • (D A b)ᴴ)
      + ((∑ b, Complex.normSq (h b) : ℝ) : ℂ) • (1 : Op (Site d L))).PosSemidef := by
  have key := ground_min (B := Bond d L) (p := Prod.fst) (q := tip) (tip_ne hL) (fun i : Fin d × ZMod L => torusCut hL i.1 i.2)
    (torus_cov hL) (fun b => (Complex.exp (Complex.I * A b), h b)) (fun b => exp_unit _) (e₀ := E₀) (fun ψ => by
      have h1 := lowest_le (H_herm 0) h₀ ψ
      have h2 := ev_total (d := d) (L := L) 0 (fun _ => 0) ψ
      simp only [map_zero, zero_smul, add_zero, sum_const_zero, sub_zero, Complex.ofReal_zero, Pi.zero_apply, mul_zero, Complex.exp_zero] at h2
      rw [h2, Complex.ofReal_re] at h1
      exact h1)
  have hh : (∑ b, Kb b.1 (tip b) (Complex.exp (Complex.I * A b), h b)).IsHermitian := by
    unfold IsHermitian; rw [conjTranspose_sum]; exact sum_congr rfl fun b _ => Kb_herm _ _ _
  rw [sum_Kb] at hh
  have e : H A - (E₀ : ℂ) • (1 : Op (Site d L)) - ∑ b, (conj (h b) • D A b + h b • (D A b)ᴴ)
      + ((∑ b, Complex.normSq (h b) : ℝ) : ℂ) • (1 : Op (Site d L))
      = (H A - ∑ b, (conj (h b) • D A b + h b • (D A b)ᴴ) + ((∑ b, Complex.normSq (h b) : ℝ) : ℂ) • (1 : Op (Site d L)))
        - (E₀ : ℂ) • (1 : Op (Site d L)) := by abel
  rw [e]
  refine .of_dotProduct_mulVec_nonneg (hh.sub ?_) fun ψ => ?_
  · unfold IsHermitian; rw [conjTranspose_smul, conjTranspose_one, RCLike.star_def, Complex.conj_ofReal]
  · show 0 ≤ ev ψ _
    rw [ev_sub, ev_total, ev_smul, ev_one, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    exact_mod_cast sub_nonneg.2 (key ψ)

/-- The same in expectation: for every state and every `h`. -/
theorem gd_ev (hL : Even L) {E₀ : ℝ} (h₀ : IsLowest (H (d := d) (L := L) 0) E₀) (A : Bond d L → ℝ) (h : Bond d L → ℂ)
    (ψ : Cfg (Site d L) → ℂ) :
    E₀ * nrm ψ + ∑ b, (2 * (conj (h b) * ev ψ (D A b)).re - Complex.normSq (h b) * nrm ψ) ≤ (ev ψ (H A)).re := by
  have h1 := (Complex.le_def.1 ((gaussian_domination hL h₀ A h).dotProduct_mulVec_nonneg ψ)).1
  change (0 : ℂ).re ≤ (ev ψ _).re at h1
  rw [ev_add, ev_sub, ev_sub, ev_smul, ev_smul, ev_one, ev_sum] at h1
  simp only [ev_add, ev_smul, ev_conj, Complex.add_re, Complex.sub_re, Complex.zero_re, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.re_sum] at h1
  have h2 : ∀ b, (h b * conj (ev ψ (D A b))).re = (conj (h b) * ev ψ (D A b)).re := fun b => by
    rw [← Complex.conj_re, map_mul, Complex.conj_conj]
  simp only [h2] at h1
  rw [sum_sub_distrib, ← sum_mul]
  have h3 : ∑ b, 2 * (conj (h b) * ev ψ (D A b)).re = ∑ b, ((conj (h b) * ev ψ (D A b)).re + (conj (h b) * ev ψ (D A b)).re) :=
    sum_congr rfl fun b _ => two_mul _
  linarith

/-- The classical gradient energy is a lower bound of the quantum energy. -/
theorem energy_bound (hL : Even L) {E₀ : ℝ} (h₀ : IsLowest (H (d := d) (L := L) 0) E₀) (A : Bond d L → ℝ) {ψ : Cfg (Site d L) → ℂ}
    (hψ : nrm ψ = 1) : E₀ + ∑ b, ‖ev ψ (S b.1) - Complex.exp (Complex.I * A b) * ev ψ (S (tip b))‖ ^ 2 ≤ (ev ψ (H A)).re := by
  have h1 := gd_ev hL h₀ A (fun b => ev ψ (D A b)) ψ
  rw [hψ, mul_one] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 1; refine sum_congr rfl fun b _ => ?_
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, ← Complex.normSq_eq_norm_sq, D, ev_sub, ev_smul]; ring

/-- The diamagnetic inequality `E(0) ≤ E(A)`. -/
theorem diamagnetic (hL : Even L) {E₀ E : ℝ} (h₀ : IsLowest (H (d := d) (L := L) 0) E₀) (A : Bond d L → ℝ) (h : IsLowest (H A) E) : E₀ ≤ E := by
  obtain ⟨ψ, h1, h2⟩ := h.1
  have h3 := gd_ev hL h₀ A (fun _ => 0) ψ
  have h4 : ev ψ (H A) = ((E * nrm ψ : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← ev_one, ← ev_smul]; unfold ev; rw [h2, smul_mulVec, one_mulVec]
  rw [h4, Complex.ofReal_re] at h3
  simp only [map_zero, zero_mul, Complex.zero_re, mul_zero, sub_zero, sum_const_zero, add_zero] at h3
  exact le_of_mul_le_mul_right h3 (nrm_pos h1)

/-- `H A` has a lowest eigenvalue, so the theorems above are not empty. -/
theorem lowest_exists (A : Bond d L → ℝ) : ∃ E, IsLowest (H A) E := by
  obtain ⟨e, ⟨v, hv, hv'⟩, h2⟩ := exists_lowest (H_herm A)
  refine ⟨e, ⟨v, hv, hv'⟩, fun e' ⟨f, hf, hf'⟩ => ?_⟩
  have h3 := (Complex.le_def.1 (h2.dotProduct_mulVec_nonneg f)).1
  have h4 : star f ⬝ᵥ ((H A - (e : ℂ) • (1 : Op (Site d L))) *ᵥ f) = ((e' * nrm f - e * nrm f : ℝ) : ℂ) := by
    rw [sub_mulVec, hf', smul_mulVec, one_mulVec, ← sub_smul, dotProduct_smul, smul_eq_mul]
    have := ev_one f; unfold ev at this; rw [one_mulVec] at this; rw [this]; push_cast; ring
  rw [h4, Complex.zero_re, Complex.ofReal_re, ← sub_mul] at h3
  have := nonneg_of_mul_nonneg_left h3 (nrm_pos hf)
  linarith
end torus
end XYT
