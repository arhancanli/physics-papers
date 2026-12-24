/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.Halving
import GDTorus

/-!
# Gaussian domination for lattice electrons in any gauge field, T = 0 (model B)

Torus `∏_μ ℤ/(2 n_μ)`, any dimension, bonds `β = (x, μ)` from `x` to `y = x + e_μ`, reference signs `sT β = (-1)^(x_1 + ... + x_(μ-1))`, times
`(-1)^(n_μ - 1)` on the bonds that close the torus (`plaquette`: the product around every unit square is `-1`).
`A β`: any real number, the phase of a PAIR on `β`; `A β / 2` is the phase of an electron.

`H t J U V A = - t ∑_β s_β ∑_s (e^{iA/2} c*_{x,s} c_{y,s} + h.c.) - J ∑_β (e^{iA} b*_x b_y + h.c.) - U ∑_x (n_up - 1/2)(n_dn - 1/2) + V ∑_β (n_x - 1)(n_y - 1)`,
`D A β = b_x - e^{iA} b_y`.

`gaussian_domination`: `H_A - J ∑_β ( h̄_β D_β + h_β D_β* - |h_β|² ) ≥ E(0)` for all real `t, U`, all `J, V ≥ 0`, all `A` and all complex `h`.
-/

open Matrix Finset GD
open scoped ComplexConjugate ComplexOrder MatrixOrder

noncomputable section

namespace EF

variable {d : ℕ} {L : Fin d → ℕ} [hn : ∀ μ, NeZero (L μ)]

/-! ### The planes of the torus -/

def srT (μ : Fin d) (j : ZMod (2 * L μ)) : SRefl (Blk L) where
  r := rT μ j
  rr := rT_rT μ j
  left := leftT μ j
  left_r := leftT_rT μ j

def brT (μ : Fin d) (j : ZMod (2 * L μ)) : BRefl (Bnd L) where
  side := sideT μ j
  θ := θT μ j
  θθ := (RT μ j).invol
  side_θ := (RT μ j).side_θ
  rev β := decide (β.2 = μ)
  rev_θ β := by unfold θT; split_ifs <;> rfl

/-- **The pairs of planes of the torus** (geometry and signs: `GDTorus`). -/
def cutT (μ : Fin d) (j : ZMod (2 * L μ)) : Cut (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) sT where
  R := srT μ j
  C := brT μ j
  e B := prT univ B * ηT μ j B
  he B := by linear_combination (ηT μ j B * ηT μ j B) * prT_sq univ B + ηT_sq μ j B
  ends β := by
    obtain ⟨B, ν⟩ := β
    by_cases h : ν = μ
    · subst h
      rw [ite_eq_left (by simp [brT])]
      have e1 : θT ν j ⟨B, ν⟩ = ⟨rT ν j (shift B ν), ν⟩ := by unfold θT; rw [ite_eq_left rfl]
      show (θT ν j ⟨B, ν⟩).1 = rT ν j (shift B ν) ∧ shift (θT ν j ⟨B, ν⟩).1 (θT ν j ⟨B, ν⟩).2 = rT ν j B
      rw [e1]; exact ⟨rfl, shift_rT_shift ν j B⟩
    · rw [ite_eq_right (by simpa [brT] using h)]
      have e1 : θT μ j ⟨B, ν⟩ = ⟨rT μ j B, ν⟩ := by unfold θT; rw [ite_eq_right h]
      show (θT μ j ⟨B, ν⟩).1 = rT μ j B ∧ shift (θT μ j ⟨B, ν⟩).1 (θT μ j ⟨B, ν⟩).2 = rT μ j (shift B ν)
      rw [e1]; exact ⟨rfl, (rT_shift_ne μ j B h).symm⟩
  sl β hβ := side_left_T μ j β hβ
  sz β hβ := by
    obtain ⟨hν, hy⟩ := side_zero_T μ j β hβ
    obtain ⟨B, ν⟩ := β
    simp only at hν hy
    subst hν
    have h1 : shift B ν = rT ν j B := shift_eq_rT ν j B hy
    refine ⟨h1, ?_⟩
    show θT ν j ⟨B, ν⟩ = ⟨B, ν⟩
    unfold θT; rw [ite_eq_left rfl]
    show (⟨rT ν j (shift B ν), ν⟩ : Bnd L) = ⟨B, ν⟩
    rw [h1, rT_rT]
  gl β hβ := by
    have g := gauge_left_T μ j β hβ
    have h1 : prT univ (shift β.1 β.2) = - prT univ β.1 := by rw [prT_shift]; simp
    show sT β = -((prT univ β.1 * ηT μ j β.1) * (prT univ (shift β.1 β.2) * ηT μ j (shift β.1 β.2))) * sT (θT μ j β)
    rw [h1, ← g]
    linear_combination (-(ηT μ j β.1 * ηT μ j (shift β.1 β.2) * sT (θT μ j β))) * prT_sq univ β.1
  gz β hβ x hx hl := by
    have g := gauge_cross_T μ j β hβ x hx hl
    show sT β * (prT univ x * ηT μ j x) = 1
    linear_combination prT univ x * g + prT_sq univ x

/-- Every bond is cut by one of the pairs of planes. -/
theorem cutT_cov (β : Bnd L) : ∃ k : Σ μ : Fin d, ZMod (2 * L μ), (cutT k.1 k.2).C.side β = 0 := by
  obtain ⟨B, ν⟩ := β
  refine ⟨⟨ν, B ν⟩, ?_⟩
  show sideT ν (B ν) ⟨B, ν⟩ = 0
  have h1 : yT ν (B ν) B = -1 := by unfold yT; ring
  have h2 : (yT ν (B ν) B).val = 2 * L ν - 1 := (eq_neg_one_iff _).2 h1
  unfold sideT
  rw [ite_eq_left rfl, ite_eq_left (Or.inr h2)]

theorem shift_ne' (β : Bnd L) : β.1 ≠ shift β.1 β.2 := fun h => by
  have h1 := evT_shift β.1 β.2
  rw [← h] at h1
  cases h2 : evT β.1 <;> rw [h2] at h1 <;> simp at h1

/-! ### The reference signs -/

theorem sT_sq (β : Bnd L) : sT β * sT β = 1 := by
  unfold sT; linear_combination (cl (β.1 β.2) * cl (β.1 β.2)) * prT_sq (univ.filter (· < β.2)) β.1 + cl_sq (β.1 β.2)
theorem sT_shift (B : Blk L) {μ ν : Fin d} (h : μ ≠ ν) : sT (⟨shift B μ, ν⟩ : Bnd L) = (if μ < ν then -1 else 1) * sT (⟨B, ν⟩ : Bnd L) := by
  unfold sT
  show prT (univ.filter (· < ν)) (shift B μ) * cl ((shift B μ) ν) = _ * (prT (univ.filter (· < ν)) B * cl (B ν))
  rw [prT_shift, show (shift B μ) ν = B ν from upd_ne B h.symm _]
  by_cases h1 : μ < ν
  · rw [ite_eq_left (by simpa using h1), ite_eq_left h1]; ring
  · rw [ite_eq_right (by simpa using h1), ite_eq_right h1]; ring
/-- **The product of the reference signs around every unit square is `-1`** (flux `π`). -/
theorem plaquette (B : Blk L) {μ ν : Fin d} (h : μ ≠ ν) :
    sT (⟨B, μ⟩ : Bnd L) * sT (⟨shift B μ, ν⟩ : Bnd L) * sT (⟨shift B ν, μ⟩ : Bnd L) * sT (⟨B, ν⟩ : Bnd L) = -1 := by
  rw [sT_shift B h, sT_shift B h.symm]
  have h1 := sT_sq (⟨B, μ⟩ : Bnd L)
  have h2 := sT_sq (⟨B, ν⟩ : Bnd L)
  have h3 : ((if μ < ν then (-1 : ℝ) else 1) * (if ν < μ then (-1 : ℝ) else 1)) = -1 := by
    rcases lt_or_gt_of_ne h with h4 | h4
    · rw [ite_eq_left h4, ite_eq_right h4.not_gt]; norm_num
    · rw [ite_eq_right h4.not_gt, ite_eq_left h4]; norm_num
  linear_combination (sT (⟨B, μ⟩ : Bnd L) * sT (⟨B, μ⟩ : Bnd L) * (sT (⟨B, ν⟩ : Bnd L) * sT (⟨B, ν⟩ : Bnd L))) * h3
    - (sT (⟨B, ν⟩ : Bnd L) * sT (⟨B, ν⟩ : Bnd L)) * h1 - h2

/-! ### The model -/

/-- **Model B in the field `A`.** -/
def H (t J U V : ℝ) (A : Bnd L → ℝ) : Mat (Md (Blk L)) :=
  -((t : ℂ) • ∑ β : Bnd L, (sT β : ℂ) • ∑ s, (Complex.exp (Complex.I * (A β / 2)) • ((c β.1 s)ᴴ * c (shift β.1 β.2) s)
      + Complex.exp (-(Complex.I * (A β / 2))) • ((c (shift β.1 β.2) s)ᴴ * c β.1 s)))
    - (J : ℂ) • ∑ β : Bnd L, (Complex.exp (Complex.I * A β) • ((b β.1)ᴴ * b (shift β.1 β.2))
      + Complex.exp (-(Complex.I * A β)) • ((b (shift β.1 β.2))ᴴ * b β.1))
    - (U : ℂ) • ∑ x, (n x true - (1 / 2 : ℂ) • 1) * (n x false - (1 / 2 : ℂ) • 1)
    + (V : ℂ) • ∑ β : Bnd L, (n β.1 true + n β.1 false - 1) * (n (shift β.1 β.2) true + n (shift β.1 β.2) false - 1)

/-- `D_β = b_x - e^{iA_β} b_y`. -/
def D (A : Bnd L → ℝ) (β : Bnd L) : Mat (Md (Blk L)) := b β.1 - Complex.exp (Complex.I * A β) • b (shift β.1 β.2)

theorem conj_exp (x : ℝ) : conj (Complex.exp (Complex.I * x)) = Complex.exp (-(Complex.I * x)) := by rw [← Complex.exp_conj]; simp
theorem exp_unit (x : ℝ) : Complex.normSq (Complex.exp (Complex.I * x)) = 1 := by
  rw [Complex.normSq_eq_norm_sq, mul_comm, Complex.norm_exp_ofReal_mul_I]; norm_num

/-- The data of the field `A` and of the source `h`. -/
def dat (A : Bnd L → ℝ) (h : Bnd L → ℂ) (β : Bnd L) : ℂ × ℂ := (Complex.exp (Complex.I * ((A β / 2 : ℝ) : ℂ)), h β)

theorem HB_eq (t J U V : ℝ) (A : Bnd L → ℝ) (h : Bnd L → ℂ) :
    HB t J U V (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) sT (dat A h)
      = H t J U V A - (J : ℂ) • ∑ β, (conj (h β) • D A β + h β • (D A β)ᴴ - ((Complex.normSq (h β) : ℝ) : ℂ) • 1) := by
  have e1 : ∀ β, (dat A h β).1 ^ 2 = Complex.exp (Complex.I * A β) := fun β => by
    unfold dat; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have key : ∀ β, KB t J V β.1 (shift β.1 β.2) (sT β) (dat A h β)
      = -((t : ℂ) • ((sT β : ℂ) • ∑ s, (Complex.exp (Complex.I * (A β / 2)) • ((c β.1 s)ᴴ * c (shift β.1 β.2) s)
          + Complex.exp (-(Complex.I * (A β / 2))) • ((c (shift β.1 β.2) s)ᴴ * c β.1 s))))
        - (J : ℂ) • (Complex.exp (Complex.I * A β) • ((b β.1)ᴴ * b (shift β.1 β.2)) + Complex.exp (-(Complex.I * A β)) • ((b (shift β.1 β.2))ᴴ * b β.1))
        + (V : ℂ) • ((n β.1 true + n β.1 false - 1) * (n (shift β.1 β.2) true + n (shift β.1 β.2) false - 1))
        - (J : ℂ) • (conj (h β) • D A β + h β • (D A β)ᴴ - ((Complex.normSq (h β) : ℝ) : ℂ) • 1) := fun β => by
    have h1 : (dat A h β).1 • hp β.1 (shift β.1 β.2) + ((dat A h β).1 • hp β.1 (shift β.1 β.2))ᴴ
        = ∑ s, (Complex.exp (Complex.I * (A β / 2)) • ((c β.1 s)ᴴ * c (shift β.1 β.2) s)
          + Complex.exp (-(Complex.I * (A β / 2))) • ((c (shift β.1 β.2) s)ᴴ * c β.1 s)) := by
      rw [conjTranspose_smul, hp_H, RCLike.star_def, sum_add_distrib, ← smul_sum, ← smul_sum]
      unfold dat hp
      simp only [conj_exp]; push_cast; try rfl
    have h2 : (Complex.exp (Complex.I * A β) • ((b β.1)ᴴ * b (shift β.1 β.2)))ᴴ
        = Complex.exp (-(Complex.I * A β)) • ((b (shift β.1 β.2))ᴴ * b β.1) := by
      rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, RCLike.star_def, conj_exp]
    have h3 : (conj (h β) • D A β)ᴴ = h β • (D A β)ᴴ := by rw [conjTranspose_smul, RCLike.star_def, Complex.conj_conj]
    unfold KB
    rw [h1, e1, h2, smul_smul, ← Complex.ofReal_mul]
    change _ - (J : ℂ) • (conj (h β) • D A β + (conj (h β) • D A β)ᴴ) + ((J * Complex.normSq (h β) : ℝ) : ℂ) • 1 = _
    rw [h3, smul_sub (J : ℂ), smul_smul (J : ℂ), ← Complex.ofReal_mul]
    unfold q
    abel
  unfold HB H
  rw [sum_congr rfl fun β _ => key β]
  simp only [sum_sub_distrib, sum_add_distrib, sum_neg_distrib, smul_sum, smul_sub, smul_add]
  unfold att
  abel

theorem H_herm (t J U V : ℝ) (A : Bnd L → ℝ) : (H t J U V A).IsHermitian := by
  have h1 := HB_eq t J U V A (fun _ => 0)
  simp only [map_zero, zero_smul, add_zero, Complex.ofReal_zero, sub_zero, sum_const_zero, smul_zero] at h1
  rw [← h1]; exact HB_H _ _ _ _ _ _ _ _

theorem lowest_le {m : Type} [Fintype m] [DecidableEq m] [Nonempty m] {K : Matrix m m ℂ} (hK : K.IsHermitian) {E : ℝ} (h : XYT.IsLowest K E)
    (ψ : m → ℂ) : E * (ev ψ 1).re ≤ (ev ψ K).re := by
  obtain ⟨e', h1, h2⟩ := XYT.exists_lowest hK
  have h3 := (Complex.le_def.1 (h2.dotProduct_mulVec_nonneg ψ)).1
  change (0 : ℂ).re ≤ (ev ψ (K - (e' : ℂ) • 1)).re at h3
  rw [ev_sub, ev_smul, Complex.sub_re, Complex.re_ofReal_mul, Complex.zero_re] at h3
  have h5 := mul_le_mul_of_nonneg_right (h.2 h1) (ev_one_nonneg ψ)
  linarith

/-- The inequality in every state. -/
theorem gd_ev (t U : ℝ) {J V : ℝ} (hJ : 0 ≤ J) (hV : 0 ≤ V) {E₀ : ℝ} (h₀ : XYT.IsLowest (H (L := L) t J U V 0) E₀) (A : Bnd L → ℝ) (h : Bnd L → ℂ)
    (ψ : Finset (Md (Blk L)) → ℂ) : E₀ * (ev ψ 1).re
      ≤ (ev ψ (H t J U V A - (J : ℂ) • ∑ β, (conj (h β) • D A β + h β • (D A β)ᴴ - ((Complex.normSq (h β) : ℝ) : ℂ) • 1))).re := by
  have h1 : ∀ χ, E₀ * (ev χ 1).re ≤ (ev χ (HB t J U V (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) sT fun _ => (1, 0))).re := fun χ => by
    have e1 := HB_eq (L := L) t J U V 0 (fun _ => 0)
    have e2 : dat (L := L) 0 (fun _ => 0) = fun _ => (1, 0) := by funext β; simp [dat]
    simp only [map_zero, zero_smul, add_zero, Complex.ofReal_zero, sub_zero, sum_const_zero, smul_zero] at e1
    rw [← e2, e1]; exact lowest_le (H_herm _ _ _ _ _) h₀ χ
  rw [← HB_eq]
  rcases le_total 0 t with ht | ht
  · exact ground_min U ht hJ hV shift_ne' (fun k : Σ μ : Fin d, ZMod (2 * L μ) => cutT k.1 k.2) cutT_cov (dat A h) (fun β => exp_unit _) h1 ψ
  · have e3 : ∀ d' : Bnd L → ℂ × ℂ, HB t J U V (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) sT d'
        = HB (-t) J U V (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) (fun β => - sT β) d' := fun d' => by
      unfold HB KB; simp only [neg_mul_neg]
    rw [e3] at h1 ⊢
    exact ground_min U (neg_nonneg.2 ht) hJ hV shift_ne' (fun k : Σ μ : Fin d, ZMod (2 * L μ) => (cutT k.1 k.2).neg) cutT_cov (dat A h)
      (fun β => exp_unit _) h1 ψ

/-- **Gaussian domination for lattice electrons in any gauge field** (model B, equation (3.1)): with `E₀` the lowest eigenvalue WITHOUT field,
`H_A - J ∑_β ( h̄_β D_β + h_β D_β* - |h_β|² ) - E₀ ≥ 0` as a matrix, for all real `t, U`, all `J, V ≥ 0`, every `A` and every complex `h`. -/
theorem gaussian_domination (t U : ℝ) {J V : ℝ} (hJ : 0 ≤ J) (hV : 0 ≤ V) {E₀ : ℝ} (h₀ : XYT.IsLowest (H (L := L) t J U V 0) E₀) (A : Bnd L → ℝ)
    (h : Bnd L → ℂ) :
    (H t J U V A - (J : ℂ) • ∑ β, (conj (h β) • D A β + h β • (D A β)ᴴ - ((Complex.normSq (h β) : ℝ) : ℂ) • 1) - (E₀ : ℂ) • 1).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (IsHermitian.sub ?_ ?_) fun ψ => ?_
  · rw [← HB_eq]; exact HB_H _ _ _ _ _ _ _ _
  · unfold IsHermitian; rw [conjTranspose_smul, conjTranspose_one, RCLike.star_def, Complex.conj_ofReal]
  · have hh : (H t J U V A - (J : ℂ) • ∑ β, (conj (h β) • D A β + h β • (D A β)ᴴ - ((Complex.normSq (h β) : ℝ) : ℂ) • 1) - (E₀ : ℂ) • 1).IsHermitian := by
      refine IsHermitian.sub ?_ ?_
      · rw [← HB_eq]; exact HB_H _ _ _ _ _ _ _ _
      · unfold IsHermitian; rw [conjTranspose_smul, conjTranspose_one, RCLike.star_def, Complex.conj_ofReal]
    change 0 ≤ ev ψ _
    refine Complex.le_def.2 ⟨?_, ?_⟩
    · rw [ev_sub, ev_smul, Complex.sub_re, Complex.re_ofReal_mul, Complex.zero_re, sub_nonneg]
      exact gd_ev t U hJ hV h₀ A h ψ
    · have k := ev_H ψ (H t J U V A - (J : ℂ) • ∑ β, (conj (h β) • D A β + h β • (D A β)ᴴ - ((Complex.normSq (h β) : ℝ) : ℂ) • 1) - (E₀ : ℂ) • 1)
      rw [hh.eq] at k
      exact (Complex.conj_eq_iff_im.1 k.symm).symm

/-- **The field raises the energy**: `E(0) ≤ E(A)` for every gauge field. -/
theorem diamagnetic (t U : ℝ) {J V : ℝ} (hJ : 0 ≤ J) (hV : 0 ≤ V) {E₀ E : ℝ} (h₀ : XYT.IsLowest (H (L := L) t J U V 0) E₀) (A : Bnd L → ℝ)
    (h : XYT.IsLowest (H t J U V A) E) : E₀ ≤ E := by
  obtain ⟨ψ, h1, h2⟩ := h.1
  have h3 := gd_ev t U hJ hV h₀ A (fun _ => 0) ψ
  simp only [map_zero, zero_smul, add_zero, Complex.ofReal_zero, sub_zero, sum_const_zero, smul_zero] at h3
  have h4 : ev ψ (H t J U V A) = E * ev ψ 1 := by rw [← ev_smul]; unfold ev; rw [h2, smul_mulVec, one_mulVec]
  rw [h4, Complex.re_ofReal_mul] at h3
  exact le_of_mul_le_mul_right h3 (ev_one_pos h1)

/-- **The energy is at least the classical gradient energy of the pair field**: `E(0) + J ∑_β |⟨b_x⟩ - e^{iA_β} ⟨b_y⟩|² ≤ ⟨H_A⟩` in every state. -/
theorem energy_bound (t U : ℝ) {J V : ℝ} (hJ : 0 ≤ J) (hV : 0 ≤ V) {E₀ : ℝ} (h₀ : XYT.IsLowest (H (L := L) t J U V 0) E₀) (A : Bnd L → ℝ)
    {ψ : Finset (Md (Blk L)) → ℂ} (hψ : (ev ψ 1).re = 1) :
    E₀ + J * ∑ β : Bnd L, ‖ev ψ (b β.1) - Complex.exp (Complex.I * A β) * ev ψ (b (shift β.1 β.2))‖ ^ 2 ≤ (ev ψ (H t J U V A)).re := by
  have h1 := gd_ev t U hJ hV h₀ A (fun β => ev ψ (D A β)) ψ
  rw [hψ, mul_one, ev_sub, ev_smul, ev_sum, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum] at h1
  have h2 : ∀ β, (ev ψ (conj (ev ψ (D A β)) • D A β + ev ψ (D A β) • (D A β)ᴴ - ((Complex.normSq (ev ψ (D A β)) : ℝ) : ℂ) • 1)).re
      = ‖ev ψ (b β.1) - Complex.exp (Complex.I * A β) * ev ψ (b (shift β.1 β.2))‖ ^ 2 := fun β => by
    rw [ev_sub, ev_add, ev_smul, ev_smul, ev_smul, ev_H, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, hψ, mul_one,
      ← Complex.normSq_eq_conj_mul_self, Complex.mul_conj, Complex.ofReal_re, ← Complex.normSq_eq_norm_sq, ← ev_smul, ← ev_sub]
    unfold D; ring
  rw [sum_congr rfl fun β _ => h2 β] at h1
  linarith

/-- The lowest eigenvalue exists. -/
theorem lowest_exists (t J U V : ℝ) (A : Bnd L → ℝ) : ∃ E, XYT.IsLowest (H t J U V A) E := by
  obtain ⟨e, h1, h2⟩ := XYT.exists_lowest (H_herm t J U V A)
  refine ⟨e, h1, ?_⟩
  rintro e' ⟨v, hv, hv'⟩
  have h3 := (Complex.le_def.1 (h2.dotProduct_mulVec_nonneg v)).1
  change (0 : ℂ).re ≤ (ev v (H t J U V A - (e : ℂ) • 1)).re at h3
  have h4 : ev v (H t J U V A) = e' * ev v 1 := by rw [← ev_smul]; unfold ev; rw [hv', smul_mulVec, one_mulVec]
  rw [ev_sub, ev_smul, h4, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.zero_re] at h3
  exact le_of_mul_le_mul_right (by linarith) (ev_one_pos hv)

/-! ### Checks of the model -/

theorem neg_self0 {m : Type} {X : Matrix m m ℂ} (h : X = -X) : X = 0 := by
  ext i j
  have h1 := congrFun (congrFun h i) j
  rw [Matrix.neg_apply] at h1
  rw [Matrix.zero_apply]
  linear_combination (1 / 2 : ℂ) * h1


/-- `b b* + b* b = 1 - (n_up - n_dn)²`: on a site without an unpaired electron the pairs are hard-core bosons. -/
theorem pair_algebra {Λ : Type} [Fintype Λ] [LinearOrder Λ] (x : Λ) :
    b x * (b x)ᴴ + (b x)ᴴ * b x = 1 - (n x true - n x false) * (n x true - n x false) ∧ b x * b x = 0 := by
  have a1 : c x false * c x true = -(c x true * c x false) := c_c _ _ _ _
  have a0 : c x false * c x false = 0 := neg_self0 (c_c x x false false)
  have h1 : c x true * (c x true)ᴴ = 1 - n x true := c_cH _ _
  have h2 : c x false * (c x false)ᴴ = 1 - n x false := c_cH _ _
  have k1 : Commute (n x true) (c x false) := comm_of_anti (cH_c_ne (by simp)) (c_c _ _ _ _)
  have k1' : Commute (n x true) (c x false)ᴴ := comm_of_anti (cH_cH _ _ _ _) (c_cH_ne (by simp))
  have sq : ∀ s, n x s * n x s = n x s := fun s => by
    have e : c x s * c x s = 0 := neg_self0 (c_c x x s s)
    have h : n x s * n x s = (c x s)ᴴ * (c x s * (c x s)ᴴ) * c x s := by unfold n; simp only [mul_assoc]
    rw [h, c_cH, mul_sub, sub_mul, mul_one]
    have : (c x s)ᴴ * n x s * c x s = (c x s)ᴴ * (c x s)ᴴ * (c x s * c x s) := by unfold n; simp only [mul_assoc]
    rw [this, e, mul_zero, sub_zero]; rfl
  have kn : Commute (n x true) (n x false) := n_comm (by simp)
  constructor
  · have e1 : b x * (b x)ᴴ = (1 - n x true) * (1 - n x false) := by
      have : b x * (b x)ᴴ = c x false * (c x true * (c x true)ᴴ) * (c x false)ᴴ := by unfold b; rw [conjTranspose_mul]; simp only [mul_assoc]
      rw [this, h1, mul_sub, sub_mul, mul_one, h2, ← k1.eq, mul_assoc, h2]; noncomm_ring
    have e2 : (b x)ᴴ * b x = n x true * n x false := by
      have : (b x)ᴴ * b x = (c x true)ᴴ * n x false * c x true := by unfold b n; rw [conjTranspose_mul]; simp only [mul_assoc]
      have k2 : Commute (n x false) (c x true) := comm_of_anti (cH_c_ne (by simp)) (c_c _ _ _ _)
      rw [this, mul_assoc, k2.eq, ← mul_assoc]; rfl
    have e3 : (n x true - n x false) * (n x true - n x false) = n x true + n x false - (n x true * n x false + n x true * n x false) := by
      rw [sub_mul, mul_sub, mul_sub, sq, sq, ← kn.eq]; abel
    rw [e1, e2, e3]; noncomm_ring
  · unfold b
    have e4 : c x false * c x true * (c x false * c x true) = -((c x false * c x false) * (c x true * c x true)) := by
      have e5 : c x false * c x true * (c x false * c x true) = c x false * (c x true * c x false) * c x true := by simp only [mul_assoc]
      rw [e5, c_c x x true false]; simp only [mul_neg, neg_mul, mul_assoc]
    rw [e4, a0, zero_mul, neg_zero]

/-- Without electron hopping every unpaired electron stays on its site: the Hamiltonian commutes with `(n_up - n_dn)` of every site, so on the
states without unpaired electrons it is the Hamiltonian of hard-core bosons with hopping `J`, up to a constant. -/
theorem t_zero (J U V : ℝ) (A : Bnd L → ℝ) (x : Blk L) : Commute (n x true - n x false) (H 0 J U V A) := by
  have kn : ∀ (y : Blk L) (s : Bool), Commute (n x true - n x false) (n y s) := fun y s => by
    have h1 : ∀ s', Commute (n x s') (n y s) := fun s' => by
      by_cases h : (x, s') = (y, s)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact Commute.refl _
      · exact n_comm h
    exact (h1 true).sub_left (h1 false)
  have kb : ∀ y : Blk L, Commute (n x true - n x false) (b y) := fun y => by
    by_cases h : x = y
    · subst h
      have e0 : ∀ s, c x s * c x s = 0 := fun s => neg_self0 (c_c x x s s)
      have n0 : ∀ s, n x s * c x s = 0 := fun s => by unfold n; rw [mul_assoc, e0, mul_zero]
      have n1 : ∀ s, c x s * n x s = c x s := fun s => by
        unfold n; rw [← mul_assoc, c_cH, sub_mul, one_mul, n0, sub_zero]
      have k2 : ∀ s s', s ≠ s' → n x s * c x s' = c x s' * n x s := fun s s' hs =>
        (comm_of_anti (cH_c_ne (by simpa using hs)) (c_c _ _ _ _) : Commute (n x s) (c x s')).eq
      show (n x true - n x false) * (c x false * c x true) = c x false * c x true * (n x true - n x false)
      have r1 : n x true * (c x false * c x true) = 0 := by rw [← mul_assoc, k2 _ _ (by simp), mul_assoc, n0, mul_zero]
      have r2 : n x false * (c x false * c x true) = 0 := by rw [← mul_assoc, n0, zero_mul]
      have r3 : c x false * c x true * n x true = c x false * c x true := by rw [mul_assoc, n1]
      have r4 : c x false * c x true * n x false = c x false * c x true := by rw [mul_assoc, ← k2 _ _ (by simp), ← mul_assoc, n1]
      rw [sub_mul, mul_sub, r1, r2, r3, r4, sub_zero, sub_self]
    · have h1 : ∀ s s', Commute (n x s) (c y s') := fun s s' => comm_of_anti (cH_c_ne fun h' => h (congrArg Prod.fst h')) (c_c _ _ _ _)
      exact ((h1 _ _).mul_right (h1 _ _)).sub_left ((h1 _ _).mul_right (h1 _ _))
  have hN : (n x true - n x false)ᴴ = n x true - n x false := by rw [conjTranspose_sub, n_H, n_H]
  have kbH : ∀ y : Blk L, Commute (n x true - n x false) (b y)ᴴ := fun y => by
    have h1 := congrArg conjTranspose (kb y).eq
    rw [conjTranspose_mul, conjTranspose_mul, hN] at h1
    exact h1.symm
  unfold H
  rw [Complex.ofReal_zero, zero_smul, neg_zero, zero_sub]
  refine Commute.add_right (Commute.sub_right (Commute.neg_right (Commute.smul_right (Commute.sum_right _ _ _ fun β _ => ?_) _))
    (Commute.smul_right (Commute.sum_right _ _ _ fun y _ => ?_) _)) (Commute.smul_right (Commute.sum_right _ _ _ fun β _ => ?_) _)
  · exact (((kbH _).mul_right (kb _)).smul_right _).add_right (((kbH _).mul_right (kb _)).smul_right _)
  · exact ((kn _ _).sub_right ((Commute.one_right _).smul_right _)).mul_right ((kn _ _).sub_right ((Commute.one_right _).smul_right _))
  · exact (((kn _ _).add_right (kn _ _)).sub_right (Commute.one_right _)).mul_right (((kn _ _).add_right (kn _ _)).sub_right (Commute.one_right _))
end EF
