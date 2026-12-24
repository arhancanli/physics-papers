/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYLocal.Star
import XYLocal.Step

/-!
# The local inequality on the torus `(ℤ/L)^d`

* `Lap A`: the covariant Laplacian, `⟨f, Lap A f⟩ = Σ_b |f_x - e^{iA_b} f_{x+e}|²` (`Lap_quad`).
* `phiA A = ((Lap A)⁻¹/2 + (4d - Lap A)⁻¹/2)^{1/2}`.
* `local_inequality`: for every gauge field `A` and all numbers `0 ≤ W_x` with `W ≤ Lap A`
  `E(A) ≥ E(0) + (s/2) (Σ W_x/(1 + κ s) - (j/(1-s))^{1/2} Tr W phiA)`, `j = (d(d+1))^{1/2}`, `κ = (2d)^{1/2}/(2 j^{1/2})`, `0 < s < 1`.
-/

open Matrix Finset
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace XYT
variable {d L : ℕ} [NeZero L]

/-- The covariant gradient: `(nab A f)_b = f_x - e^{iA_b} f_{x+e}` for the bond `b` from `x` to `x + e`. -/
noncomputable def nab (A : Bond d L → ℝ) : Matrix (Bond d L) (Site d L) ℂ :=
  Matrix.of fun b x => (if x = b.1 then 1 else 0) - Complex.exp (Complex.I * A b) * (if x = tip b then 1 else 0)
/-- The covariant Laplacian. -/
noncomputable def Lap (A : Bond d L → ℝ) : Matrix (Site d L) (Site d L) ℂ := (nab A)ᴴ * nab A
/-- `phi(l) = ((1/l + 1/(4d-l))/2)^{1/2}` of the covariant Laplacian. -/
noncomputable def phiA (A : Bond d L → ℝ) : Matrix (Site d L) (Site d L) ℂ :=
  phiM (Lap A) (((4 * d : ℝ) : ℂ) • (1 : Matrix (Site d L) (Site d L) ℂ) - Lap A)

theorem nab_mulVec (A : Bond d L → ℝ) (f : Site d L → ℂ) (b : Bond d L) :
    (nab A *ᵥ f) b = f b.1 - Complex.exp (Complex.I * A b) * f (tip b) := by
  simp only [mulVec, dotProduct, nab, of_apply, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_assoc, ← mul_sum, sum_ite_eq', mem_univ, if_true]

/-- Sanity check: the quadratic form of `Lap A`. -/
theorem Lap_quad (A : Bond d L → ℝ) (f : Site d L → ℂ) :
    (br (Lap A) f f).re = ∑ b : Bond d L, ‖f b.1 - Complex.exp (Complex.I * A b) * f (tip b)‖ ^ 2 := by
  have h : br (Lap A) f f = star (nab A *ᵥ f) ⬝ᵥ (nab A *ᵥ f) := by
    unfold br Lap; rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  rw [h, dotProduct, Complex.re_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [Pi.star_apply, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, nab_mulVec, Complex.normSq_eq_norm_sq]
theorem Lap_psd (A : Bond d L → ℝ) : (Lap A).PosSemidef := posSemidef_conjTranspose_mul_self _

theorem H_bo (A : Bond d L → ℝ) : H A = -∑ b : Bond d L, bo (Complex.exp (Complex.I * A b)) b.1 (tip b) := by
  unfold H hop bo; simp only [conj_exp]

/-- Gaussian domination as a lower bound for `⟨H_A⟩ - ⟨m, Lap A m⟩`. -/
theorem gd_Fq (hL : Even L) {E₀ : ℝ} (h₀ : IsLowest (H (d := d) (L := L) 0) E₀) (A : Bond d L → ℝ) {φ : Cfg (Site d L) → ℂ} (hφ : nrm φ = 1) :
    E₀ ≤ Fq (H A) (Lap A) φ := by
  have h := energy_bound hL h₀ A hφ
  unfold Fq; rw [Lap_quad]; unfold ord; linarith

/-! ### The two sublattices -/
/-- The parity of a site. -/
noncomputable def par (hL : Even L) (x : Site d L) : ZMod 2 := ∑ μ, ZMod.castHom hL.two_dvd (ZMod 2) (x μ)
/-- `+1` on one sublattice, `-1` on the other. -/
noncomputable def sg (hL : Even L) (x : Site d L) : ℝ := if par hL x = 0 then 1 else -1
theorem sg_sq (hL : Even L) (x : Site d L) : sg hL x * sg hL x = 1 := by unfold sg; split_ifs <;> norm_num
theorem par_tip (hL : Even L) (b : Bond d L) : par hL (tip b) = par hL b.1 + 1 := by
  unfold par tip
  simp only [Pi.add_apply, map_add, sum_add_distrib]
  congr 1
  rw [sum_eq_single b.2 (fun μ _ h => by rw [Pi.single_eq_of_ne h, map_zero]) (by simp), Pi.single_eq_same, map_one]
theorem sg_tip (hL : Even L) (b : Bond d L) : sg hL (tip b) = -sg hL b.1 := by
  unfold sg; rw [par_tip]
  have h : ∀ a : ZMod 2, (a + 1 = 0) ↔ ¬(a = 0) := by decide
  by_cases h1 : par hL b.1 = 0
  · rw [if_neg (fun k => (h _).1 k h1), if_pos h1]
  · rw [if_pos ((h _).2 h1), if_neg h1, neg_neg]

theorem count_fst (x : Site d L) : ∑ b : Bond d L, (if x = b.1 then (1 : ℂ) else 0) = d := by
  rw [Fintype.sum_prod_type]
  show ∑ x' : Site d L, ∑ _μ : Fin d, (if x = x' then (1 : ℂ) else 0) = d
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq, if_pos (mem_univ _)]
theorem count_tip (x : Site d L) : ∑ b : Bond d L, (if x = tip b then (1 : ℂ) else 0) = d := by
  rw [Fintype.sum_prod_type, sum_comm]
  have h : ∀ μ : Fin d, ∑ x' : Site d L, (if x = tip (x', μ) then (1 : ℂ) else 0) = 1 := fun μ => by
    rw [sum_eq_single (x - Pi.single μ 1)]
    · rw [if_pos (by simp [tip])]
    · intro y _ hy; exact if_neg fun k => hy (by rw [k]; simp [tip])
    · simp
  simp only [h]; simp

/-- `D + E D E = 4d`. -/
theorem Lap_flip (hL : Even L) (A : Bond d L → ℝ) :
    diagonal (fun x => (sg hL x : ℂ)) * Lap A * diagonal (fun x => (sg hL x : ℂ)) = ((4 * d : ℝ) : ℂ) • (1 : Matrix (Site d L) (Site d L) ℂ) - Lap A := by
  rw [eq_sub_iff_add_eq]
  ext x y
  rw [Matrix.add_apply, mul_diagonal, diagonal_mul, Matrix.smul_apply, one_apply]
  have h : ∀ b : Bond d L, conj (nab A b x) * nab A b y * ((sg hL x : ℂ) * sg hL y + 1)
      = if x = y then 2 * (if x = b.1 then (1 : ℂ) else 0) + 2 * (if x = tip b then (1 : ℂ) else 0) else 0 := fun b => by
    have hne := tip_ne hL b
    have q1 : (sg hL b.1 : ℂ) * sg hL b.1 = 1 := by exact_mod_cast sg_sq hL b.1
    have q2 : (sg hL (tip b) : ℂ) = -(sg hL b.1 : ℂ) := by rw [sg_tip]; push_cast; rfl
    have q3 : conj (Complex.exp (Complex.I * A b)) * Complex.exp (Complex.I * A b) = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, exp_unit]; simp
    simp only [nab, of_apply]
    by_cases hx1 : x = b.1
    · by_cases hy1 : y = b.1
      · rw [hx1, hy1, q1, if_neg hne, if_pos (rfl : b.1 = b.1), if_pos (rfl : b.1 = b.1), mul_zero, sub_zero, map_one]; norm_num
      · by_cases hy2 : y = tip b
        · rw [hx1, hy2, q2, mul_neg, q1, neg_add_cancel, mul_zero, if_neg hne]
        · have hxy : x ≠ y := fun k => hy1 (k ▸ hx1)
          simp only [if_neg hy1, if_neg hy2, if_neg hxy]; ring
    · by_cases hx2 : x = tip b
      · by_cases hy1 : y = b.1
        · rw [hx2, hy1, q2, neg_mul, q1, neg_add_cancel, mul_zero, if_neg hne.symm]
        · by_cases hy2 : y = tip b
          · rw [hx2, hy2, q2, neg_mul_neg, q1, if_neg hne.symm, if_pos (rfl : tip b = tip b), if_pos (rfl : tip b = tip b), zero_sub, mul_one, map_neg, neg_mul_neg, q3]
            norm_num
          · have hxy : x ≠ y := fun k => hy2 (k ▸ hx2)
            simp only [if_neg hy1, if_neg hy2, if_neg hxy]; ring
      · simp only [if_neg hx1, if_neg hx2]; simp
  have e : Lap A x y = ∑ b, conj (nab A b x) * nab A b y := by
    unfold Lap; rw [mul_apply]; rfl
  calc (sg hL x : ℂ) * Lap A x y * sg hL y + Lap A x y = Lap A x y * ((sg hL x : ℂ) * sg hL y + 1) := by ring
    _ = ∑ b : Bond d L, (if x = y then 2 * (if x = b.1 then (1 : ℂ) else 0) + 2 * (if x = tip b then (1 : ℂ) else 0) else 0) := by
        rw [e, sum_mul]; exact sum_congr rfl fun b _ => h b
    _ = _ := by
        by_cases hxy : x = y
        · simp only [if_pos hxy, sum_add_distrib, ← mul_sum, count_fst, count_tip]; push_cast; rw [smul_eq_mul]; ring
        · simp only [if_neg hxy, sum_const_zero, smul_zero]

/-! ### Without a gap there is no weight -/
theorem const_of_shift {f : Site d L → ℝ} (h : ∀ x μ, f (x + Pi.single μ 1) = f x) (x y : Site d L) : f x = f y := by
  have h1 : ∀ (n : ℕ) x μ, f (x + Pi.single μ (n : ZMod L)) = f x := fun n => by
    induction n with
    | zero => intro x μ; simp
    | succ n ih => intro x μ; rw [Nat.cast_succ, Pi.single_add, ← add_assoc, h, ih]
  have h2 : ∀ (z : Site d L) (s : Finset (Fin d)) x, f (x + ∑ μ ∈ s, Pi.single μ (z μ)) = f x := fun z s => by
    induction s using Finset.induction_on with
    | empty => intro x; simp
    | insert μ s hμ ih =>
      intro x
      rw [sum_insert hμ, ← add_assoc, ih]
      have := h1 (z μ).val x μ
      rwa [ZMod.natCast_zmod_val] at this
  have h3 := h2 (y - x) univ x
  rw [univ_sum_single, add_sub_cancel] at h3; exact h3.symm

theorem weight_zero (A : Bond d L → ℝ) (hA : ¬ (Lap A).PosDef) {W : Site d L → ℝ} (hW : ∀ x, 0 ≤ W x)
    (hWD : (Lap A - diagonal fun x => (W x : ℂ)).PosSemidef) (x : Site d L) : W x = 0 := by
  have h1 : ∃ v : Site d L → ℂ, v ≠ 0 ∧ Lap A *ᵥ v = 0 := by
    by_contra hc
    refine hA ((Lap_psd A).posDef_iff_mulVec_injective.2 fun u v huv => ?_)
    by_contra hne
    exact hc ⟨u - v, sub_ne_zero.2 hne, by rw [mulVec_sub]; exact sub_eq_zero.2 huv⟩
  obtain ⟨v, hv, hv0⟩ := h1
  have h2 : (br (Lap A) v v).re = 0 := by simp [br, hv0]
  have h3 := h2
  rw [Lap_quad, sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _] at h3
  have h4 : ∀ x μ, ‖v (x + Pi.single μ 1)‖ = ‖v x‖ := fun x μ => by
    have h5 := h3 (x, μ) (mem_univ _)
    rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h5
    have h6 := congrArg norm h5
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul] at h6
    exact h6.symm
  have h7 : ∀ y, 0 < Complex.normSq (v y) := fun y => by
    obtain ⟨u, hu⟩ := Function.ne_iff.1 hv
    refine Complex.normSq_pos.2 fun k => hu ?_
    have this : ‖v u‖ = ‖v y‖ := const_of_shift (f := fun x => ‖v x‖) h4 u y
    rw [k, norm_zero] at this; exact norm_eq_zero.1 this
  have h8 := br_nonneg hWD v
  rw [br_subM, Complex.sub_re, h2, br_diag, zero_sub, neg_nonneg] at h8
  have h9 := (sum_eq_zero_iff_of_nonneg fun y (_ : y ∈ univ) => mul_nonneg (hW y) (h7 y).le).1
    (le_antisymm h8 (sum_nonneg fun y _ => mul_nonneg (hW y) (h7 y).le)) x (mem_univ x)
  exact (mul_eq_zero.1 h9).resolve_right (h7 x).ne'

/-! ### The star of a site -/
/-- The neighbours of `x`. -/
def nb (x : Site d L) (i : Fin d × Bool) : Site d L := if i.2 = true then x + Pi.single i.1 1 else x - Pi.single i.1 1
/-- The amplitudes of the bonds at `x`. -/
noncomputable def nc (A : Bond d L → ℝ) (x : Site d L) (i : Fin d × Bool) : ℂ :=
  if i.2 = true then Complex.exp (Complex.I * A (x, i.1)) else conj (Complex.exp (Complex.I * A (x - Pi.single i.1 1, i.1)))

omit [NeZero L] in
theorem nb_inj (h3 : 3 ≤ L) (x : Site d L) : Function.Injective (nb x) := by
  haveI : Fact (1 < L) := ⟨by omega⟩
  have h2 : (1 : ZMod L) + 1 ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod L) = 0 := by push_cast; rw [← h]; norm_num
    rw [ZMod.natCast_eq_zero_iff] at this
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  have hsum : ∀ μ ν : Fin d, (Pi.single μ (1 : ZMod L) : Site d L) + Pi.single ν 1 ≠ 0 := fun μ ν h => by
    have := congrFun h μ
    rw [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at this
    by_cases k : μ = ν
    · subst k; rw [Pi.single_eq_same] at this; exact h2 this
    · rw [Pi.single_eq_of_ne k, add_zero] at this; exact one_ne_zero this
  have hs : ∀ μ ν : Fin d, (Pi.single μ (1 : ZMod L) : Site d L) = Pi.single ν 1 → μ = ν := fun μ ν h => by
    by_contra k
    have := congrFun h μ
    rw [Pi.single_eq_same, Pi.single_eq_of_ne k] at this; exact one_ne_zero this
  rintro ⟨μ, a⟩ ⟨ν, b⟩ h
  cases a <;> cases b <;> simp only [nb, if_true, Bool.false_eq_true, if_false] at h
  · rw [hs μ ν (sub_right_injective h)]
  · exfalso; refine hsum μ ν ?_
    rw [sub_eq_iff_eq_add, add_assoc, left_eq_add, add_comm] at h; exact h
  · exfalso; refine hsum μ ν ?_
    rw [eq_sub_iff_add_eq, add_assoc, add_eq_left] at h; exact h
  · rw [hs μ ν (add_right_injective _ h)]

theorem bo_conj {Λ : Type} [Fintype Λ] [DecidableEq Λ] (c : ℂ) (u v : Λ) : bo (conj c) v u = bo c u v := by
  unfold bo; rw [Complex.conj_conj, add_comm]

/-- All bonds together: at most `(d(d+1))^{1/2}` for each unit of the weights `l`. -/
theorem star_sum (h3 : 3 ≤ L) (A : Bond d L → ℝ) {ψ : Cfg (Site d L) → ℂ} (hψ : nrm ψ = 1) (l : Site d L → ℝ) (hl : ∀ x, 0 ≤ l x) :
    ∑ b : Bond d L, (l b.1 + l (tip b)) * (ev ψ (bo (Complex.exp (Complex.I * A b)) b.1 (tip b))).re ≤ Real.sqrt (d * (d + 1)) * ∑ x, l x := by
  haveI : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨F, hF⟩ : ∃ F : Site d L → Fin d → ℝ, ∀ x μ, F x μ = (ev ψ (bo (Complex.exp (Complex.I * A (x, μ))) x (tip (x, μ)))).re := ⟨_, fun _ _ => rfl⟩
  have h1 : ∀ x, ∑ i, (ev ψ (bo (nc A x i) x (nb x i))).re = ∑ μ, (F x μ + F (x - Pi.single μ 1) μ) := fun x => by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun μ _ => ?_
    rw [Fintype.sum_bool, hF, hF]
    simp only [nc, nb, if_true, Bool.false_eq_true, if_false, tip, sub_add_cancel, bo_conj]
  have h2 : ∀ μ : Fin d, ∑ x, l (tip (x, μ)) * F x μ = ∑ x, l x * F (x - Pi.single μ 1) μ := fun μ => by
    refine Eq.trans (sum_congr rfl fun x _ => ?_)
      (Equiv.sum_comp (Equiv.addRight (Pi.single μ (1 : ZMod L) : Site d L)) fun x => l x * F (x - Pi.single μ 1) μ)
    show _ = l (x + Pi.single μ 1) * F (x + Pi.single μ 1 - Pi.single μ 1) μ
    rw [add_sub_cancel_right]; rfl
  have h4 : ∑ b : Bond d L, (l b.1 + l (tip b)) * (ev ψ (bo (Complex.exp (Complex.I * A b)) b.1 (tip b))).re
      = ∑ x, l x * ∑ i, (ev ψ (bo (nc A x i) x (nb x i))).re := by
    calc _ = ∑ x : Site d L, ∑ μ : Fin d, (l x + l (tip (x, μ))) * F x μ := by
          rw [Fintype.sum_prod_type]; exact sum_congr rfl fun x _ => sum_congr rfl fun μ _ => by rw [hF]
      _ = ∑ μ : Fin d, ∑ x : Site d L, (l x + l (tip (x, μ))) * F x μ := sum_comm
      _ = ∑ μ : Fin d, ∑ x : Site d L, (l x * F x μ + l x * F (x - Pi.single μ 1) μ) := sum_congr rfl fun μ _ => by
          have e1 : ∑ x : Site d L, (l x * F x μ + l x * F (x - Pi.single μ 1) μ) = ∑ x, l x * F x μ + ∑ x, l x * F (x - Pi.single μ 1) μ := sum_add_distrib
          have e2 : ∑ x : Site d L, (l x + l (tip (x, μ))) * F x μ = ∑ x, l x * F x μ + ∑ x, l (tip (x, μ)) * F x μ := by
            rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => add_mul _ _ _
          rw [e1, e2, h2 μ]
      _ = ∑ x : Site d L, ∑ μ : Fin d, (l x * F x μ + l x * F (x - Pi.single μ 1) μ) := sum_comm
      _ = _ := sum_congr rfl fun x _ => by rw [h1, mul_sum]; exact sum_congr rfl fun μ _ => (mul_add _ _ _).symm
  rw [h4, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (star_le (nb_inj h3 x) (fun i => ?_) (fun i => ?_) (by simp [mul_comm]) hψ) (hl x)
  · unfold nb
    intro h
    split_ifs at h
    · rw [add_eq_left] at h
      have := congrFun h i.1
      rw [Pi.single_eq_same] at this; exact one_ne_zero this
    · rw [sub_eq_self] at h
      have := congrFun h i.1
      rw [Pi.single_eq_same] at this; exact one_ne_zero this
  · unfold nc
    split_ifs
    · exact exp_unit _
    · rw [Complex.normSq_conj]; exact exp_unit _

/-! ### The step on the torus -/
/-- `j = (d(d+1))^{1/2}`. -/
noncomputable def jd (d : ℕ) : ℝ := Real.sqrt (d * (d + 1))
/-- `κ = (2d)^{1/2} / (2 j^{1/2})`. -/
noncomputable def kap (d : ℕ) : ℝ := Real.sqrt (2 * d) / (2 * Real.sqrt (jd d))
theorem jd_pos (hd : 0 < d) : 0 < jd d := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  exact Real.sqrt_pos.2 (by positivity)
theorem kap_nonneg (d : ℕ) : 0 ≤ kap d := by unfold kap; positivity
/-- `Tr W phi(Lap A)`. -/
noncomputable def trW (A : Bond d L → ℝ) (W : Site d L → ℝ) : ℝ := (trace (diagonal (fun x => (W x : ℂ)) * phiA A)).re

theorem torus_step (hd : 0 < d) (hL : Even L) (h4 : 4 ≤ L) (A : Bond d L → ℝ) (hA : (Lap A).PosDef) {W : Site d L → ℝ} (hW : ∀ x, 0 ≤ W x)
    (hWD : (Lap A - diagonal fun x => (W x : ℂ)).PosSemidef) {r₀ r : ℝ} (hr : 0 < r) (hrr : r ≤ r₀) {μ₀ : Site d L → ℝ} (h0 : ∀ x, 0 < μ₀ x)
    (h1 : ∀ x, μ₀ x ≤ 1) {e₀ : ℝ} (hd0 : ∀ φ, nrm φ = 1 → e₀ ≤ Fq (H A) (Qm r₀ μ₀ (Lap A)) φ) :
    ∃ μ : Site d L → ℝ, (∀ x, 0 < μ x ∧ μ x ≤ μ₀ x ∧ 1 / μ x ^ 2 ≤ 1 / μ₀ x ^ 2 + kap d * ((r₀ - r) * (r / r₀) / Real.sqrt r))
      ∧ ∀ φ, nrm φ = 1 → e₀ + (r₀ - r) / 2 * (∑ x, W x * μ x ^ 2 - Real.sqrt (jd d / r) * trW A W) ≤ Fq (H A) (Qm r μ (Lap A)) φ := by
  haveI : Nonempty (Site d L) := ⟨0⟩
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hj := jd_pos hd
  have hflip := Lap_flip hL A
  have hEE : diagonal (fun x => (sg hL x : ℂ)) * diagonal (fun x => (sg hL x : ℂ)) = (1 : Matrix (Site d L) (Site d L) ℂ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext x; exact_mod_cast sg_sq hL x
  have hEH : (diagonal fun x : Site d L => (sg hL x : ℂ))ᴴ = diagonal fun x : Site d L => (sg hL x : ℂ) := by
    rw [diagonal_conjTranspose]; congr 1; funext x; simp
  have hD' : (((4 * d : ℝ) : ℂ) • (1 : Matrix (Site d L) (Site d L) ℂ) - Lap A).PosDef := by
    have h1 := (Lap_psd A).mul_mul_conjTranspose_same (diagonal fun x : Site d L => (sg hL x : ℂ))
    rw [hEH, hflip] at h1
    refine h1.posDef_iff_isUnit.2 ?_
    have u : IsUnit (diagonal fun x : Site d L => (sg hL x : ℂ)) := IsUnit.of_mul_eq_one _ hEE
    rw [← hflip]; exact (u.mul hA.isUnit).mul u
  obtain ⟨μ, k1, k2⟩ := step (tip_ne hL) (fun b => Complex.exp (Complex.I * A b)) (H_bo A) hj
    (fun ψ hψ l hl => star_sum (by omega) A hψ l hl) hA hD' (N := 4 * d) (by positivity) (by rw [add_sub_cancel])
    (sg_sq hL) (sg_tip hL) hflip hW hWD hr hrr h0 h1 hd0
  refine ⟨μ, fun x => ⟨(k1 x).1, (k1 x).2.1, (k1 x).2.2.trans (le_of_eq ?_)⟩, k2⟩
  have hq := Real.sqrt_pos.2 hj
  have hr2 := Real.sqrt_pos.2 hr
  have hr0 : 0 < r₀ := hr.trans_le hrr
  rw [Real.sqrt_mul hj.le, show 4 * (d : ℝ) / 2 = 2 * d by ring]
  unfold kap
  first
    | (field_simp; done)
    | (field_simp; ring)

/-- The ground state as a test vector: every lower bound for `⟨H_A⟩ - ⟨m, Q m⟩`, `Q ≥ 0`, is one for `E(A)`. -/
theorem le_lowest {A : Bond d L → ℝ} {E : ℝ} (hE : IsLowest (H A) E) {Q : Matrix (Site d L) (Site d L) ℂ} (hQ : Q.PosSemidef) {e : ℝ}
    (h : ∀ φ, nrm φ = 1 → e ≤ Fq (H A) Q φ) : e ≤ E := by
  obtain ⟨φ, hφ, hφ'⟩ := hE.1
  let c : ℂ := ((Real.sqrt (nrm φ))⁻¹ : ℝ)
  have hp := nrm_pos hφ
  have hc : Complex.normSq c = (nrm φ)⁻¹ := by
    show Complex.normSq ((_ : ℝ) : ℂ) = _
    rw [Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt hp.le]
  have hu : nrm (c • φ) = 1 := by
    have := ev_scale c φ 1
    rw [ev_one, ev_one, hc] at this
    have h2 : nrm (c • φ) = (nrm φ)⁻¹ * nrm φ := by exact_mod_cast this
    rw [h2, inv_mul_cancel₀ hp.ne']
  have he : (ev (c • φ) (H A)).re = E := by
    have k : ev φ (H A) = ((E * nrm φ : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, ← ev_one, ← ev_smul]; unfold ev; rw [hφ', smul_mulVec, one_mulVec]
    rw [ev_scale, k, hc, ← Complex.ofReal_mul, Complex.ofReal_re]; field_simp
  have h5 := h _ hu
  have h6 := br_nonneg hQ (ord (c • φ))
  unfold Fq at h5; rw [he] at h5
  linarith

theorem Qm_one (D : Matrix (Site d L) (Site d L) ℂ) : Qm 1 (fun _ => 1) D = D := by ext x y; simp [Qm]

theorem weight_le {W μ : Site d L → ℝ} (hW : ∀ x, 0 ≤ W x) (hμ : ∀ x, 0 < μ x) {b : ℝ} (h : ∀ x, 1 / μ x ^ 2 ≤ b) :
    (∑ x, W x) / b ≤ ∑ x, W x * μ x ^ 2 := by
  rw [sum_div]
  refine sum_le_sum fun x _ => ?_
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (hW x)
  have b6 : 0 < 1 / μ x ^ 2 := one_div_pos.2 (pow_pos (hμ x) 2)
  calc b⁻¹ ≤ (1 / μ x ^ 2)⁻¹ := inv_anti₀ b6 (h x)
    _ = _ := by rw [one_div, inv_inv]

theorem trW_zero (A : Bond d L → ℝ) : trW A (fun _ => 0) = 0 := by simp [trW]

/-! ### The theorem -/
/-- **The local inequality**, one step: `0 < s < 1`, `0 ≤ W ≤ Lap A`. -/
theorem local_inequality (hd : 0 < d) (hL : Even L) (h4 : 4 ≤ L) {E₀ E : ℝ} (h₀ : IsLowest (H (d := d) (L := L) 0) E₀) (A : Bond d L → ℝ)
    (hE : IsLowest (H A) E) {W : Site d L → ℝ} (hW : ∀ x, 0 ≤ W x) (hWD : (Lap A - diagonal fun x => (W x : ℂ)).PosSemidef)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    E₀ + s / 2 * ((∑ x, W x) / (1 + kap d * s) - Real.sqrt (jd d / (1 - s)) * trW A W) ≤ E := by
  by_cases hA : (Lap A).PosDef
  swap
  · have hz : W = fun _ => 0 := funext fun x => weight_zero A hA hW hWD x
    subst hz
    have := diamagnetic hL h₀ A hE
    rw [trW_zero]; simpa using this
  have hr : 0 < 1 - s := by linarith
  obtain ⟨μ, h1, h2⟩ := torus_step hd hL h4 A hA hW hWD (r₀ := 1) hr (by linarith) (μ₀ := fun _ => 1) (fun _ => one_pos) (fun _ => le_rfl)
    (e₀ := E₀) (fun φ hφ => by rw [Qm_one]; exact gd_Fq hL h₀ A hφ)
  refine le_trans ?_ (le_lowest hE (Qm_psd hr.le μ (Lap_psd A)) h2)
  rw [sub_sub_cancel]
  have h7 : (∑ x, W x) / (1 + kap d * s) ≤ ∑ x, W x * μ x ^ 2 := by
    refine weight_le hW (fun x => (h1 x).1) fun x => (h1 x).2.2.trans ?_
    have hr2 := Real.sqrt_pos.2 hr
    have b1 : (1 - (1 - s)) * ((1 - s) / 1) / Real.sqrt (1 - s) ≤ s := by
      rw [sub_sub_cancel, div_one, mul_div_assoc, Real.div_sqrt]
      exact mul_le_of_le_one_right hs0.le (Real.sqrt_le_one.2 (by linarith))
    have := mul_le_mul_of_nonneg_left b1 (kap_nonneg d)
    show 1 / (1 : ℝ) ^ 2 + kap d * ((1 - (1 - s)) * ((1 - s) / 1) / Real.sqrt (1 - s)) ≤ 1 + kap d * s
    rw [one_pow, div_one (1 : ℝ)]; linarith
  have h8 := mul_le_mul_of_nonneg_left (sub_le_sub_right h7 (Real.sqrt (jd d / (1 - s)) * trW A W)) (show 0 ≤ s / 2 by linarith)
  linarith
end XYT
