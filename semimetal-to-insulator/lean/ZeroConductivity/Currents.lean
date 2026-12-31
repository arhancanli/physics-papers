/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroConductivity.Honeycomb
import ZeroConductivity.Limit
import ZeroConductivity.Integrals

/-!
# The correlations of the current on the honeycomb torus
-/

open Matrix Finset
open scoped Kronecker ComplexOrder ComplexConjugate

namespace ZeroConductivity

variable {L : ℕ} [NeZero L]

/-- The bonds: the cell of the A-site and the type. -/
abbrev Bd (L : ℕ) := (ZMod L × ZMod L) × Fin 3

/-- The current of a bond, without charge and hopping. -/
noncomputable def jb (b : Bd L) : Op L := cur cE dE (aS b.1) (nb b.1 b.2)

theorem curJ_eq (e t : ℝ) (l : Fin 2) : curJ L e t l = ((e * t : ℝ) : ℂ) • ∑ b : Bd L, ((del b.2 l : ℝ) : ℂ) • jb b := by
  simp only [curJ, jb, cur, Fintype.sum_prod_type, smul_sum, smul_smul]
  refine sum_congr rfl fun p _ => sum_congr rfl fun k _ => ?_
  congr 1; push_cast; ring

theorem corr_sum {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] (H : Matrix n n ℂ) (β τ : ℝ) (f g : ι → ℂ) (X Y : ι → Matrix n n ℂ) :
    corr H β τ (∑ b, f b • X b) (∑ b, g b • Y b) = ∑ b, ∑ b', f b * g b' * corr H β τ (X b) (Y b') := by
  unfold corr
  set A := NormedSpace.exp ((β - τ) • -H)
  set B := NormedSpace.exp (τ • -H)
  have h1 : A * (∑ b, f b • X b) * B = ∑ b, f b • (A * X b * B) := by
    rw [mul_sum, sum_mul]; exact sum_congr rfl fun b _ => by rw [mul_smul_comm, smul_mul_assoc]
  rw [h1, sum_mul_sum, trace_sum, sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [trace_sum, sum_div]
  refine sum_congr rfl fun b' _ => ?_
  rw [smul_mul_smul_comm, trace_smul, smul_eq_mul, mul_div_assoc]

theorem corr_smul {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (β τ : ℝ) (r s : ℂ) (X Y : Matrix n n ℂ) :
    corr H β τ (r • X) (s • Y) = r * s * corr H β τ X Y := by
  unfold corr
  simp only [mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul]
  ring

theorem corr_eq_cor (H : Op L) (β τ : ℝ) (X Y : Op L) : corr H β τ X Y = cor H β τ X Y / trace (NormedSpace.exp (β • -H)) := rfl

theorem corr_continuous (H X Y : Op L) (β : ℝ) : Continuous fun τ => corr H β τ X Y := by
  simp only [corr_eq_cor]
  exact (cor_continuous H X Y β).div_const _

theorem ham_herm (t U : ℝ) : (ham L t U).IsHermitian := by rw [ham_eq]; exact HK_herm U (Kh_symm t)

theorem part_pos (t U β : ℝ) : 0 < (trace (NormedSpace.exp (β • -ham L t U))).re :=
  trace_exp_pos (by rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_neg, (ham_herm t U).eq]; simp)

/-- **The sum over the bonds of `S`** of the correlations with one bond. -/
theorem bond_sum (hL : 2 ≤ L) {t U κ β τ D : ℝ} (ht : 0 < t) (hκ : 0 ≤ κ) (hτ : 0 < τ) (hτβ : τ < β)
    (hU : (1 + √2) * (3 * t * Real.exp κ) < U / 2) {φ ψ : Site L → ℝ} (hφ : ∀ x y, Kh t x y ≠ 0 → φ y - φ x ≤ 1)
    (hψ : ∀ x y, Kh t x y ≠ 0 → ψ y - ψ x ≤ 1) (b0 : Bd L) (S : Finset (Bd L))
    (hD1 : ∀ b ∈ S, D ≤ (φ (aS b.1) - φ (aS b0.1)) + (ψ (nb b.1 b.2) - ψ (nb b0.1 b0.2)))
    (hD2 : ∀ b ∈ S, D ≤ (φ (nb b.1 b.2) - φ (aS b0.1)) + (ψ (aS b.1) - ψ (nb b0.1 b0.2))) :
    ∑ b ∈ S, ‖corr (ham L t U) β τ (jb b) (jb b0)‖
      ≤ 8 * Real.exp (-(κ * D)) * (Cw U (3 * t * Real.exp κ) * gw (Dl U (3 * t * Real.exp κ)) β τ) ^ 2 := by
  classical
  have hZ := part_pos (L := L) t U β
  set Z := (trace (NormedSpace.exp (β • -ham L t U))).re with hZd
  have hZ' : Z ≤ ‖trace (NormedSpace.exp (β • -ham L t U))‖ := Complex.re_le_norm _
  set f : Bd L → Site L × Site L := fun b => (aS b.1, nb b.1 b.2) with hf
  have one : ∀ b, ‖corr (ham L t U) β τ (jb b) (jb b0)‖ ≤ 2 / Z * ‖trace (NormedSpace.exp ((β - τ) • -HK (Kh t) U) * prs cE (f b).1 (f b).2
      * NormedSpace.exp (τ • -HK (Kh t) U) * pr dE (aS b0.1) (nb b0.1 b0.2))‖ := fun b => by
    have h := cur_cur (Kh_symm t) (ε := eps) eps_Kh (fun x => by unfold eps; split_ifs <;> simp) U β τ (x := aS b.1) (y := nb b.1 b.2)
      (x' := aS b0.1) (y' := nb b0.1 b0.2) (by simp [eps, aS]) (by simp [eps, nb_sub]) (by simp [eps, aS]) (by simp [eps, nb_sub])
      (aS_ne_nb _ _ _)
    rw [corr_eq_cor, jb, jb, ham_eq, h, norm_div, norm_mul, ← ham_eq, Complex.norm_ofNat]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) hZ hZ'
  have hinj : Set.InjOn f S := fun b _ b' _ h => bond_inj hL h
  have h := pair_bound (Λ := Site L) (U := U) (T := 3 * t) (κ := κ) (β := β) (τ := τ) (D := D) (K := Kh t) (φ := φ) (ψ := ψ) (by positivity) hκ hτ hτβ
    hU (Kh_self t) (Kh_nonneg ht.le) (Kh_symm t) (fun x => (Kh_row x).le) hφ hψ (aS_ne_nb b0.1 b0.1 b0.2) (S.image f)
    (fun p hp => by obtain ⟨b, _, rfl⟩ := mem_image.1 hp; exact aS_ne_nb _ _ _)
    (fun p hp => by obtain ⟨b, hb, rfl⟩ := mem_image.1 hp; exact hD1 b hb)
    (fun p hp => by obtain ⟨b, hb, rfl⟩ := mem_image.1 hp; exact hD2 b hb)
  rw [sum_image hinj, ← ham_eq, ← hZd] at h
  calc _ ≤ ∑ b ∈ S, 2 / Z * _ := sum_le_sum fun b _ => one b
    _ = 2 / Z * ∑ b ∈ S, _ := (mul_sum _ _ _).symm
    _ ≤ 2 / Z * (4 * Z * (Real.exp (-(κ * D)) * (Cw U (3 * t * Real.exp κ) * gw (Dl U (3 * t * Real.exp κ)) β τ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← ham_eq]; exact h
    _ = _ := by field_simp; ring

theorem del_le (k : Fin 3) (l : Fin 2) : |del k l| ≤ 1 := by
  have h3 : √3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h0 := Real.sqrt_nonneg 3
  fin_cases k <;> fin_cases l <;> simp [del, abs_le] <;> constructor <;> linarith

/-- **The correlations of the current**: `|⟨J_l(τ) J_m⟩| ≤ 24 e² t² L² C² g(τ)²`. -/
theorem corr_bound (hL : 2 ≤ L) {e t U β τ : ℝ} (ht : 0 < t) (hβ : 0 < β) (hτ : τ ∈ Set.Icc 0 β) (hU : (1 + √2) * (3 * t) < U / 2)
    (l m : Fin 2) : ‖corr (ham L t U) β τ (curJ L e t l) (curJ L e t m)‖
      ≤ 24 * e ^ 2 * t ^ 2 * L ^ 2 * (Cw U (3 * t) * gw (Dl U (3 * t)) β τ) ^ 2 := by
  have key : ∀ τ ∈ Set.Ioo 0 β, ‖corr (ham L t U) β τ (curJ L e t l) (curJ L e t m)‖
      ≤ 24 * e ^ 2 * t ^ 2 * L ^ 2 * (Cw U (3 * t) * gw (Dl U (3 * t)) β τ) ^ 2 := by
    rintro τ ⟨h0, h1⟩
    have hs : ∀ b0 : Bd L, ∑ b, ‖corr (ham L t U) β τ (jb b) (jb b0)‖ ≤ 8 * (Cw U (3 * t) * gw (Dl U (3 * t)) β τ) ^ 2 := fun b0 => by
      have h := bond_sum hL (κ := 0) (D := 0) (φ := fun _ => 0) (ψ := fun _ => 0) ht le_rfl h0 h1 (by simpa using hU) (fun _ _ _ => by norm_num)
        (fun _ _ _ => by norm_num) b0 univ (fun _ _ => by norm_num) (fun _ _ => by norm_num)
      simpa using h
    rw [curJ_eq, curJ_eq, corr_smul, corr_sum, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖∑ b : Bd L, ∑ b' : Bd L, ((del b.2 l : ℝ) : ℂ) * ((del b'.2 m : ℝ) : ℂ) * corr (ham L t U) β τ (jb b) (jb b')‖
        ≤ 3 * L ^ 2 * (8 * (Cw U (3 * t) * gw (Dl U (3 * t)) β τ) ^ 2) := by
      rw [sum_comm]
      calc _ ≤ ∑ b' : Bd L, ∑ b : Bd L, ‖corr (ham L t U) β τ (jb b) (jb b')‖ := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun b' _ => (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_))
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
            have := mul_le_one₀ (del_le b.2 l) (abs_nonneg _) (del_le b'.2 m)
            exact mul_le_of_le_one_left (norm_nonneg _) this
        _ ≤ ∑ _b' : Bd L, 8 * (Cw U (3 * t) * gw (Dl U (3 * t)) β τ) ^ 2 := sum_le_sum fun b' _ => hs b'
        _ = _ := by
            rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    calc _ ≤ |e * t| * |e * t| * (3 * L ^ 2 * (8 * (Cw U (3 * t) * gw (Dl U (3 * t)) β τ) ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by rw [abs_mul_abs_self]; ring
  have hcl : IsClosed {τ : ℝ | ‖corr (ham L t U) β τ (curJ L e t l) (curJ L e t m)‖
      ≤ 24 * e ^ 2 * t ^ 2 * L ^ 2 * (Cw U (3 * t) * gw (Dl U (3 * t)) β τ) ^ 2} :=
    isClosed_le (corr_continuous _ _ _ _).norm (((gw_continuous _ _).const_mul _).pow 2 |>.const_mul _)
  have := hcl.closure_subset_iff.2 key
  rw [closure_Ioo hβ.ne] at this
  exact this hτ

/-! ### Reflection of the time -/

theorem cE_T (x : Site L) (s : Spin) : (cE x s)ᵀ = (dE x s : Op L) := by
  have h : ∀ S T : Conf (Site L), star ((cE x s : Op L) S T) = cE x s S T := by
    intro S T
    cases s
    · rw [cE, kronecker_apply, star_mul', show star (fa x S.1 T.1) = fa x S.1 T.1 from congrFun (congrFun (fa_real x) S.1) T.1, one_apply]
      split_ifs <;> simp
    · rw [cE, kronecker_apply, star_mul', show star (fa x S.2 T.2) = fa x S.2 T.2 from congrFun (congrFun (fa_real x) S.2) T.2, par,
        diagonal_apply]
      split_ifs <;> simp
  ext S T
  rw [transpose_apply, dE, conjTranspose_apply, h]

theorem hop_T (x y : Site L) : (hop cE dE x y : Op L)ᵀ = hop cE dE y x := by
  have hd : ∀ (x : Site L) s, (dE x s : Op L)ᵀ = cE x s := fun x s => by rw [← cE_T, transpose_transpose]
  simp only [hop, transpose_add, transpose_mul, cE_T, hd]

theorem ham_T (t U : ℝ) : (ham L t U)ᵀ = ham L t U := by
  simp only [ham, transpose_add, transpose_neg, transpose_smul, transpose_sum, transpose_mul, transpose_sub, transpose_one, bondD, num, hop_T,
    add_comm]

theorem curJ_T (e t : ℝ) (l : Fin 2) : (curJ L e t l)ᵀ = -curJ L e t l := by
  simp only [curJ, transpose_smul, transpose_sum, transpose_sub, hop_T, ← smul_neg, ← sum_neg_distrib, neg_sub]

/-- `⟨J_l(β - τ) J_m⟩ = ⟨J_l(τ) J_m⟩`. -/
theorem corr_reflect (e t U β τ : ℝ) (l m : Fin 2) : corr (ham L t U) β (β - τ) (curJ L e t l) (curJ L e t m)
    = corr (ham L t U) β τ (curJ L e t l) (curJ L e t m) := by
  have hE : ∀ s : ℝ, (NormedSpace.exp (s • -ham L t U))ᵀ = NormedSpace.exp (s • -ham L t U) := fun s => by
    rw [← Matrix.exp_transpose, transpose_smul, transpose_neg, ham_T]
  unfold corr
  rw [sub_sub_cancel, ← trace_transpose]
  simp only [transpose_mul, hE, curJ_T]
  rw [trace_mul_comm]
  congr 2
  noncomm_ring

/-- `⟨X(τ) Y⟩ = ⟨Y(β - τ) X⟩`. -/
theorem corr_cyclic (H X Y : Op L) (β τ : ℝ) : corr H β τ X Y = corr H β (β - τ) Y X := by
  unfold corr
  rw [sub_sub_cancel, mul_assoc, trace_mul_comm]
  simp only [mul_assoc]

end ZeroConductivity
