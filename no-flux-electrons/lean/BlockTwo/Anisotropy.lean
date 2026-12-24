/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BlockTwo.Coupling

/-!
# Block (II): the anisotropy is below `1/5`, so the block is an easy-plane block

`odd_low`: `k ≥ 5/14` on the states with an odd number of electrons (second certificate, `cert3`).  `jensen`: `⟨x, e^{-uK} x⟩ ≥ N e^{-ub}` with `N = ⟨x, x⟩`, `N b = ⟨x, K x⟩`.
Both together enclose `xi` between differences of two exponentials with rational data; with `J₀ ≥ 33` this gives `tri_an : an < 1/5`  (floating point: `an = 0.0245`).
-/

open Matrix Finset GD MeasureTheory Filter Topology
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section jensen
variable {n : Type} [Fintype n] [DecidableEq n]
theorem one_add_le_exp {M : Matrix n n ℂ} (hM : M.IsHermitian) : 1 + M ≤ NormedSpace.exp M := by
  have hs : IsSelfAdjoint M := hM
  rw [← CFC.real_exp_eq_normedSpace_exp (a := M) hs]
  have e : cfc (fun x : ℝ => 1 + x) M = 1 + M := by
    rw [cfc_const_add (R := ℝ) (1 : ℝ) (fun x => x) M, cfc_id' ℝ M]; simp
  rw [← e]
  exact cfc_mono fun x _ => by have := Real.add_one_le_exp x; linarith
theorem dot_mono {X Y : Matrix n n ℂ} (h : X ≤ Y) (x : n → ℂ) : (star x ⬝ᵥ (X *ᵥ x)).re ≤ (star x ⬝ᵥ (Y *ᵥ x)).re := by
  have h1 := (Complex.le_def.1 ((Matrix.le_iff.1 h).dotProduct_mulVec_nonneg x)).1
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re, Complex.zero_re] at h1; linarith
theorem jensen {K : Matrix n n ℂ} (hK : K.IsHermitian) {x : n → ℂ} {N b : ℝ} (hN : star x ⬝ᵥ x = (N : ℂ)) (hb : star x ⬝ᵥ (K *ᵥ x) = ((N * b : ℝ) : ℂ)) (u : ℝ) :
    N * Real.exp (-u * b) ≤ (star x ⬝ᵥ (ee K (-u) *ᵥ x)).re := by
  set M : Matrix n n ℂ := ((-u : ℝ) : ℂ) • (K - (b : ℂ) • 1) with hMd
  have hM : M.IsHermitian := by
    unfold IsHermitian; rw [hMd, conjTranspose_smul, conjTranspose_sub, conjTranspose_smul, hK.eq, conjTranspose_one, RCLike.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
  have e1 : ee K (-u) = (Real.exp (-u * b) : ℂ) • NormedSpace.exp M := by
    have h1 : K = (K - (b : ℂ) • 1) + (b : ℂ) • (1 : Matrix n n ℂ) := by rw [sub_add_cancel]
    conv_lhs => rw [h1]
    rw [ee_addC ((Commute.one_right _).smul_right _), ee_scal, mul_smul_comm, mul_one]; rfl
  have h2 := dot_mono (one_add_le_exp hM) x
  have h3 : star x ⬝ᵥ ((1 + M) *ᵥ x) = (N : ℂ) := by
    rw [add_mulVec, one_mulVec, dotProduct_add, hN, hMd, smul_mulVec, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_smul, dotProduct_sub, dotProduct_smul, hN, hb]
    simp only [smul_eq_mul]; push_cast; ring
  rw [h3, Complex.ofReal_re] at h2
  rw [e1, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_comm N]
  exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
/-- Integrals of squares of differences of two exponentials. -/
theorem two_exp (p q : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IntegrableOn (fun u : ℝ => (p * Real.exp (-u * a) - q * Real.exp (-u * b)) ^ 2) (Set.Ioi 0) ∧
    ∫ u in Set.Ioi (0 : ℝ), (p * Real.exp (-u * a) - q * Real.exp (-u * b)) ^ 2 = p ^ 2 / (2 * a) - 2 * p * q / (a + b) + q ^ 2 / (2 * b) := by
  have e : (fun u : ℝ => (p * Real.exp (-u * a) - q * Real.exp (-u * b)) ^ 2) = fun u => p ^ 2 * Real.exp (-(2 * a) * u) - 2 * p * q * Real.exp (-(a + b) * u) + q ^ 2 * Real.exp (-(2 * b) * u) := funext fun u => by
    have h1 : Real.exp (-(2 * a) * u) = Real.exp (-u * a) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h2 : Real.exp (-(2 * b) * u) = Real.exp (-u * b) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h3 : Real.exp (-(a + b) * u) = Real.exp (-u * a) * Real.exp (-u * b) := by rw [← Real.exp_add]; congr 1; ring
    rw [h1, h2, h3]; ring
  have i1 : ∀ c : ℝ, 0 < c → IntegrableOn (fun u : ℝ => Real.exp (-c * u)) (Set.Ioi 0) := fun c hc => exp_neg_integrableOn_Ioi 0 hc
  have v1 : ∀ c : ℝ, 0 < c → ∫ u in Set.Ioi (0 : ℝ), Real.exp (-c * u) = 1 / c := fun c hc => by rw [integral_exp_mul_Ioi (by linarith : -c < 0)]; simp
  have j1 := (i1 (2 * a) (by linarith)).const_mul (p ^ 2); have j2 := (i1 (a + b) (by linarith)).const_mul (2 * p * q); have j3 := (i1 (2 * b) (by linarith)).const_mul (q ^ 2)
  rw [e]
  refine ⟨(j1.sub j2).add j3, ?_⟩
  have a2 : ∫ u in Set.Ioi (0 : ℝ), (p ^ 2 * Real.exp (-(2 * a) * u) - 2 * p * q * Real.exp (-(a + b) * u))
      = p ^ 2 * (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(2 * a) * u)) - 2 * p * q * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(a + b) * u) := by
    rw [← integral_const_mul (p ^ 2), ← integral_const_mul (2 * p * q)]; exact integral_sub j1 j2
  have a1 : ∫ u in Set.Ioi (0 : ℝ), (p ^ 2 * Real.exp (-(2 * a) * u) - 2 * p * q * Real.exp (-(a + b) * u) + q ^ 2 * Real.exp (-(2 * b) * u))
      = (∫ u in Set.Ioi (0 : ℝ), (p ^ 2 * Real.exp (-(2 * a) * u) - 2 * p * q * Real.exp (-(a + b) * u))) + q ^ 2 * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(2 * b) * u) := by
    rw [← integral_const_mul (q ^ 2)]; exact integral_add (j1.sub j2) j3
  rw [a1, a2, v1 _ (by linarith), v1 _ (by linarith), v1 _ (by linarith)]; ring
end jensen

/-! ### The energies with an odd number of electrons -/
def rowT3 : List (List (ℕ × ℤ)) := [[(0, 1)],
  [(8, 56)],
  [(1, 56)],
  [(11, 24)],
  [(8, -31), (9, 2175)],
  [(31, 8)],
  [(11, 31), (12, 161)],
  [(34, 56)],
  [(1, -31), (2, 2175)],
  [(11, -31), (12, 31), (13, 1040)],
  [(4, 8)],
  [(19, 56)],
  [(12, 24), (13, -192), (14, 816)],
  [(34, 31), (35, 2175)],
  [(19, 31), (20, 2175)],
  [(43, 24)],
  [(8, 31), (9, 961), (10, 1)],
  [(32, 8)],
  [(11, -31), (12, 31), (13, -248), (14, -961), (15, 4513)],
  [(36, 56)],
  [(31, -1), (32, -1), (33, 1)],
  [(54, 1)],
  [(34, 31), (35, -961), (36, 31), (37, 29000129)],
  [(55, 8)],
  [(13, -161), (14, -372), (15, -1188), (16, 532735)],
  [(36, -31), (37, 2090175), (38, 7586504296)],
  [(19, 31), (20, -961), (21, 555184)],
  [(44, 8)],
  [(35, 1736), (37, 5444096), (38, -992428575), (39, 139512053631)],
  [(55, 1), (56, 63)],
  [(43, -31), (44, 1), (45, 158)],
  [(58, 56)],
  [(1, 31), (2, 961), (3, 1)],
  [(11, 31), (12, -31), (13, 248), (14, 961), (15, 2015), (16, 79856), (17, 327)],
  [(5, 8)],
  [(22, 56)],
  [(12, -24), (13, 31), (14, 372), (15, 372), (16, 16895), (17, -130), (18, 31)],
  [(34, -31), (35, 961), (37, 3013696), (38, -51717176), (39, -140920963120), (40, 116547749693)],
  [(22, 31), (23, 14719)],
  [(46, 8)],
  [(4, -1), (5, -1), (6, 1)],
  [(19, -31), (20, 961), (21, 53816), (22, -31), (23, 961), (24, 6846103768)],
  [(7, 1)],
  [(28, 8)],
  [(20, 1736), (21, 29791), (23, 1736), (24, -1402293153), (25, 116547749693)],
  [(43, 31), (45, 31), (46, 1), (47, 8001)],
  [(28, 1), (29, 63)],
  [(51, 56)],
  [(15, -816), (16, -19008), (17, 114), (18, 3)],
  [(36, -31), (37, 2090175), (38, -533531824), (39, -42698367824), (40, -3783665537), (41, 4466735335)],
  [(22, -31), (23, 961), (24, -533531824), (25, -39491902912), (26, 4466735335)],
  [(48, 24)],
  [(37, 3775800), (38, -64795425), (39, -46367249599), (40, -20134719976), (41, -4757371941), (42, 1)],
  [(55, 1), (56, -1), (57, 1)],
  [(46, 1), (47, -158), (48, 31), (49, 105307)],
  [(59, 56)],
  [(21, 67425), (24, -992428575), (25, -59073051517), (26, -4757371941), (27, 1)],
  [(44, 1), (45, -3), (47, 31), (48, -31), (49, 20677), (50, 31)],
  [(28, 1), (29, -1), (30, 1)],
  [(52, 56)],
  [(45, -24), (47, 1512), (49, 16380), (50, -6)],
  [(58, -31), (59, 31), (60, 1)],
  [(51, -31), (52, 31), (53, 1)],
  [(61, 1)]]
def WT3 : List ℚ := [24, 1 / 56, 1 / 121800, 67984 / 2175, 31 / 8, 31 / 8,
  961 / 4, 280, 1 / 56, 1 / 121800, 67984 / 2175, 1 / 24,
  31 / 3864, 31 / 167440, 1 / 53040, 31 / 3682608, 1 / 1240894480, 992 / 802785,
  520 / 2289, 1 / 56, 1 / 121800, 1 / 1207525200, 1 / 56, 1 / 824264,
  5 / 999011982694857488, 1 / 797897988325168143224, 896 / 520587951768458502155, 17771153568 / 4466735335, 31 / 8, 31 / 504,
  15376 / 63, 31 / 8, 31 / 8, 961 / 4, 1 / 56, 1 / 121800,
  1 / 56, 1 / 3532215712200, 1 / 220009603243054184, 1 / 1058408794215363898776, 280 / 16259815905742179785283, 896 / 520587951768458502155,
  17771153568 / 4466735335, 1 / 24, 31 / 8, 31 / 3792, 31 / 8, 31 / 10113264,
  1 / 24, 1 / 54358794, 2080 / 10191, 1 / 56, 1 / 56, 607 / 28,
  280, 31 / 8, 31 / 504, 15376 / 63, 1 / 56, 1 / 56,
  607 / 28, 24]
def ell3 (r i : ℕ) : ℚ := ((rowT3.getD i []).map fun p => if p.1 = r then (p.2 : ℚ) else 0).sum
def cz3 (i j : ℕ) : ℚ := ((rowT3.getD i []).map fun p => (p.2 : ℚ) * (WT3.getD p.1 0 * ell3 p.1 j)).sum
set_option maxRecDepth 100000 in
/-- `224 k - 80 · (1 on odd states) = ∑_r W_r ℓ_r ℓ_rᵀ`. -/
theorem cert3 : ∀ i j : Fin 64, (Kz i.val j.val : ℚ) - (if i = j then (if pc i.val % 2 = 1 then 80 else 0) else 0) = cz3 i.val j.val := by decide +kernel
theorem row3_lt : ∀ i : Fin 64, ∀ p ∈ rowT3.getD i.val [], p.1 < 62 := by decide +kernel
theorem W3_pos : ∀ r : Fin 62, 0 ≤ WT3.getD r.val 0 := by decide +kernel
theorem cz3_eq (i j : Fin 64) : cz3 i.val j.val = ∑ r : Fin 62, WT3.getD r.val 0 * (ell3 r.val i.val * ell3 r.val j.val) := by
  have key : ∀ (l : List (ℕ × ℤ)) (g : ℕ → ℚ), (∀ p ∈ l, p.1 < 62) → (l.map fun p => (p.2 : ℚ) * g p.1).sum = ∑ r : Fin 62, (l.map fun p => if p.1 = r.val then (p.2 : ℚ) else 0).sum * g r.val := fun l g h => by
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib]
      rw [ih fun q hq => h q (List.mem_cons_of_mem _ hq)]; congr 1
      rw [sum_eq_single (⟨p.1, h p List.mem_cons_self⟩ : Fin 62)]
      · simp
      · intro r _ hr; rw [if_neg fun e => hr (Fin.ext e.symm), zero_mul]
      · intro h; exact absurd (mem_univ _) h
  unfold cz3
  rw [key _ (fun r => WT3.getD r 0 * ell3 r j.val) (row3_lt i)]
  exact sum_congr rfl fun r _ => by unfold ell3; ring
theorem card_pc : ∀ i : Fin 64, (scN i.val).card = pc i.val := by decide +kernel
/-- `1` on the states with an even number of electrons. -/
def evn : Mat Orb3 := diagonal fun S => if S.card % 2 = 1 then 0 else 1
/-- `k + (5/14) (1 on even states) ≥ 5/14`. -/
theorem odd_low : ((5 / 14 : ℝ) : ℂ) • (1 : Mat Orb3) ≤ kk κT + ((5 / 14 : ℝ) : ℂ) • evn := by
  have h1 : kk κT + ((5 / 14 : ℝ) : ℂ) • evn - ((5 / 14 : ℝ) : ℂ) • (1 : Mat Orb3) = ∑ r : Fin 62, ((WT3.getD r.val 0 / 224 : ℚ) : ℂ) • kb (Ve (ell3 r.val)) (Ve (ell3 r.val)) := by
    ext S T
    obtain ⟨i, rfl⟩ := eS.surjective S; obtain ⟨j, rfl⟩ := eS.surjective T
    have hc := congrArg (fun q : ℚ => (q : ℂ) / 224) (cert3 i j)
    rw [cz3_eq] at hc
    have hp : (eS i).card = pc i.val := card_pc i
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, k_code, Matrix.sum_apply, evn, diagonal_apply, one_apply, hp]
    simp only [EmbeddingLike.apply_eq_iff_eq, Matrix.smul_apply, kb, vecMulVec_apply, Pi.star_apply, Ve_eS, RCLike.star_def, map_ratCast, smul_eq_mul]
    push_cast at hc ⊢
    rw [sum_div] at hc
    have e2 : ∑ r : Fin 62, (WT3.getD r.val 0 : ℂ) / 224 * ((ell3 r.val i.val : ℂ) * (ell3 r.val j.val : ℂ)) = ∑ r : Fin 62, (WT3.getD r.val 0 : ℂ) * ((ell3 r.val i.val : ℂ) * (ell3 r.val j.val : ℂ)) / 224 :=
      sum_congr rfl fun r _ => by ring
    rw [e2, ← hc]
    by_cases hij : i = j
    · subst hij; simp only [if_true]; by_cases hpar : pc i.val % 2 = 1
      · simp only [if_pos hpar]; push_cast; ring
      · simp only [if_neg hpar]; push_cast; ring
    · simp only [if_neg hij]; push_cast; ring
  refine Matrix.le_iff.2 ?_
  rw [h1]
  refine Matrix.posSemidef_sum _ fun r _ => ?_
  refine (Matrix.posSemidef_vecMulVec_self_star _).smul ?_
  have h2 : (0 : ℚ) ≤ WT3.getD r.val 0 / 224 := div_nonneg (W3_pos r) (by norm_num)
  have h3 : (0 : ℝ) ≤ ((WT3.getD r.val 0 / 224 : ℚ) : ℝ) := by exact_mod_cast h2
  have h4 : ((WT3.getD r.val 0 / 224 : ℚ) : ℂ) = (((WT3.getD r.val 0 / 224 : ℚ) : ℝ) : ℂ) := by push_cast <;> rfl
  rw [h4]; exact Complex.zero_le_real.2 h3
theorem evn_H : (evn : Mat Orb3)ᴴ = evn := by
  unfold evn; rw [diagonal_conjTranspose]; congr 1; funext S; rw [Pi.star_apply]; split_ifs <;> simp
/-- Upper bound for the evolution of a vector with an odd number of electrons. -/
theorem odd_decay {x : Finset Orb3 → ℂ} (hx : ∀ S, x S ≠ 0 → S.card % 2 = 1) {N : ℝ} (hN : star x ⬝ᵥ x = (N : ℂ)) {u : ℝ} (hu : 0 ≤ u) :
    (star x ⬝ᵥ (ee (kk κT) (-u) *ᵥ x)).re ≤ N * Real.exp (-u * (5 / 14)) := by
  set Y := kk κT + ((5 / 14 : ℝ) : ℂ) • evn with hY
  have hN0 : 0 ≤ N := by have := (Complex.le_def.1 (dotProduct_star_self_nonneg x)).1; rw [hN] at this; exact this
  rcases hu.eq_or_lt with rfl | hu
  · rw [neg_zero, ee_zero, one_mulVec, hN]; simp
  have ex : evn *ᵥ x = 0 := by
    funext S; unfold evn; rw [mulVec_diagonal, Pi.zero_apply]
    by_cases h : x S = 0
    · rw [h, mul_zero]
    · rw [if_pos (hx S h), zero_mul]
  have hYH : Y.IsHermitian := by
    unfold IsHermitian; rw [hY, conjTranspose_add, conjTranspose_smul, kT_H, evn_H, RCLike.star_def, Complex.conj_ofReal]
  -- the evolutions with `k` and `Y` agree on `x`
  have e0 : evn * kb x x = 0 := by rw [mul_kb, ex]; ext i j; simp [kb, vecMulVec_apply]
  have hcomm : Commute evn (kk κT) := by
    have h1 : (evn : Mat Orb3) = (1 / 2 : ℂ) • (1 + P) := by
      ext S T
      have hP : (P : Mat Orb3) S T = if S = T then (-1) ^ S.card else 0 := by
        have := P_vec (Pi.single T 1) S
        rw [mulVec_single_one] at this
        rw [show (P : Mat Orb3) S T = P.col T S from rfl, this, Pi.single_apply]; split_ifs <;> simp
      rw [Matrix.smul_apply, Matrix.add_apply, one_apply, hP]; unfold evn; rw [diagonal_apply]
      by_cases hST : S = T
      · subst hST; simp only [if_true]
        by_cases h : S.card % 2 = 1
        · rw [if_pos h, (Nat.odd_iff.2 h).neg_one_pow]; simp
        · rw [if_neg h, (Nat.even_iff.2 (by omega)).neg_one_pow]; norm_num
      · simp [hST]
    rw [h1]; exact ((Commute.one_left _).add_left (Ez.comm (Ev_blk κT)).symm).smul_left _
  have hq : Y * evn = evn * Y := by
    rw [hY, add_mul, mul_add, hcomm.eq, smul_mul_assoc, mul_smul_comm]
  have hcong : ee (kk κT) (-u) * (1 - evn) = ee Y (-u) * (1 - evn) := by
    have hee : (evn * evn : Mat Orb3) = evn := by
      unfold evn; rw [diagonal_mul_diagonal]; congr 1; funext S; split_ifs <;> simp
    refine ee_congr ?_ ?_ (-u)
    · rw [hY, add_mul, smul_mul_assoc, mul_sub evn, mul_one, hee, sub_self, smul_zero, add_zero]
    · rw [mul_sub, sub_mul, mul_one, one_mul, hq]
  have e2 : ee (kk κT) (-u) *ᵥ x = ee Y (-u) *ᵥ x := by
    have h3 : (1 - evn) *ᵥ x = x := by rw [sub_mulVec, one_mulVec, ex, sub_zero]
    rw [← h3, mulVec_mulVec, mulVec_mulVec, hcong]
  have hle : ee Y (-u) ≤ ((Real.exp (-u * (5 / 14)) : ℝ) : ℂ) • 1 := by
    refine le_norm (ee_H hYH _) ((exp_low hYH hu odd_low).trans (le_of_eq ?_)); congr 1; ring
  have h4 := dot_mono hle x
  rw [smul_mulVec, one_mulVec, dotProduct_smul, hN, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re] at h4
  rw [e2, mul_comm N]; exact h4

/-! ### The numbers -/
theorem P_val : ∑ i : Fin 64, oz true fpz i.val * oz true fpz i.val = 20064 := by decide +kernel
theorem Q_val : ∑ i : Fin 64, oz true fmz i.val * oz true fmz i.val = 18096 := by decide +kernel
theorem PK_val : ∑ i : Fin 64, oz true fpz i.val * (∑ j : Fin 64, (Kz i.val j.val : ℚ) * oz true fpz j.val) = 2164608 := by decide +kernel
theorem QK_val : ∑ i : Fin 64, oz true fmz i.val * (∑ j : Fin 64, (Kz i.val j.val : ℚ) * oz true fmz j.val) = 2092032 := by decide +kernel
theorem oz_odd_p : ∀ S : Finset Orb3, oz true fpz (csN S) ≠ 0 → S.card % 2 = 1 := by decide +kernel
theorem oz_odd_m : ∀ S : Finset Orb3, oz true fmz (csN S) ≠ 0 → S.card % 2 = 1 := by decide +kernel

/-- `⟨f, a* e^{-uk} a f⟩` between two exponentials. -/
theorem enclose {f : ℕ → ℚ} {p0 p1 : ℚ} (h0 : ∑ i : Fin 64, oz true f i.val * oz true f i.val = p0) (h1 : ∑ i : Fin 64, oz true f i.val * (∑ j : Fin 64, (Kz i.val j.val : ℚ) * oz true f j.val) = p1)
    (ho : ∀ S : Finset Orb3, oz true f (csN S) ≠ 0 → S.card % 2 = 1) (hp : 0 < p0) {u : ℝ} (hu : 0 ≤ u) :
    ((p0 / 6360 : ℚ) : ℝ) * Real.exp (-u * ((p1 / p0 / 224 : ℚ) : ℝ)) ≤ (star ((nT : ℂ) • Ve f) ⬝ᵥ (((oo ωT true)ᴴ * ee (kk κT) (-u) * oo ωT true) *ᵥ ((nT : ℂ) • Ve f))).re ∧
    (star ((nT : ℂ) • Ve f) ⬝ᵥ (((oo ωT true)ᴴ * ee (kk κT) (-u) * oo ωT true) *ᵥ ((nT : ℂ) • Ve f))).re ≤ ((p0 / 6360 : ℚ) : ℝ) * Real.exp (-u * (5 / 14)) := by
  set x : Finset Orb3 → ℂ := (nT : ℂ) • Ve (oz true f) with hx
  have e1 : star ((nT : ℂ) • Ve f) ⬝ᵥ (((oo ωT true)ᴴ * ee (kk κT) (-u) * oo ωT true) *ᵥ ((nT : ℂ) • Ve f)) = star x ⬝ᵥ (ee (kk κT) (-u) *ᵥ x) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dot_H, conjTranspose_conjTranspose, mulVec_smul, oo_Ve] <;> rfl
  have nn : ∀ (g h : ℕ → ℚ) (c : ℚ), ∑ i : Fin 64, g i.val * h i.val = c → star ((nT : ℂ) • Ve g) ⬝ᵥ ((nT : ℂ) • Ve h) = ((c / 6360 : ℚ) : ℂ) := fun g h c hc => by
    rw [star_smul, smul_dotProduct, dotProduct_smul, Ve_dot, hc, smul_eq_mul, smul_eq_mul, ← mul_assoc, RCLike.star_def, Complex.conj_ofReal, nT_sq]; push_cast; ring
  have hN : star x ⬝ᵥ x = (((p0 / 6360 : ℚ) : ℝ) : ℂ) := by rw [hx, nn _ _ _ h0]; push_cast <;> rfl
  have hp' : (p0 : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hb : star x ⬝ᵥ (kk κT *ᵥ x) = ((((p0 / 6360 : ℚ) : ℝ) * ((p1 / p0 / 224 : ℚ) : ℝ) : ℝ) : ℂ) := by
    rw [hx, mulVec_smul, k_Ve, smul_comm (nT : ℂ), dotProduct_smul, nn (oz true f) (fun i => ∑ j : Fin 64, (Kz i j.val : ℚ) * oz true f j.val) p1 h1, smul_eq_mul]; push_cast; field_simp
  rw [e1]
  refine ⟨jensen kT_H hN hb u, odd_decay (fun S hS => ho S fun e => hS ?_) hN hu⟩
  show (nT : ℂ) * ((oz true f (csN S) : ℚ) : ℂ) = 0; rw [e]; simp

/-- The other components of `xi`. -/
theorem xi_comp (u : ℝ) : tri.xi true false u = 0 ∧ tri.xi false true u = 0 ∧ tri.xi false false u = tri.xi true true u := by
  obtain ⟨l1, h1⟩ := lamT (φ := φr) (e := er) (fun α => by unfold φr; simp) (fun α => by unfold er; split_ifs <;> norm_num) rot_κ
  obtain ⟨l2, h2⟩ := lamT (φ := id) (e := esg) (fun α => rfl) (fun α => by unfold esg; split_ifs <;> norm_num) ref_κ
  have hr : ∀ f, (f = v2e ∨ f = v4e) → star f ⬝ᵥ (((oo ωT true)ᴴ * ee (kk κT) (-|u|) * oo ωT true) *ᵥ f)
      = star f ⬝ᵥ (((((if true = true then 1 else -1 : ℝ) : ℂ) • oo ωT (!true))ᴴ * ee (kk κT) (-|u|) * (((if true = true then 1 else -1 : ℝ) : ℂ) • oo ωT (!true))) *ᵥ f) := fun f hf =>
    (h1 ⟨ωT true, ωT true, rfl, (oo_rot true).symm, rfl, (oo_rot true).symm⟩ |u|).2 f hf
  have hs : ∀ (i j : Bool) f, (f = v2e ∨ f = v4e) → star f ⬝ᵥ (((oo ωT i)ᴴ * ee (kk κT) (-|u|) * oo ωT j) *ᵥ f)
      = star f ⬝ᵥ (((((if i = true then -1 else 1 : ℝ) : ℂ) • oo ωT i)ᴴ * ee (kk κT) (-|u|) * (((if j = true then -1 else 1 : ℝ) : ℂ) • oo ωT j)) *ᵥ f) := fun i j f hf =>
    (h2 ⟨ωT i, ωT j, rfl, (oo_ref i).symm, rfl, (oo_ref j).symm⟩ |u|).2 f hf
  have z : ∀ i j : Bool, i ≠ j → ∀ f, f = v2e ∨ f = v4e → star f ⬝ᵥ (((oo ωT i)ᴴ * ee (kk κT) (-|u|) * oo ωT j) *ᵥ f) = 0 := fun i j hij f hf => by
    have := hs i j f hf
    rw [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, ← Complex.ofReal_mul] at this
    have h4 : ((if i = true then -1 else 1 : ℝ) * (if j = true then -1 else 1)) = -1 := by cases i <;> cases j <;> simp at hij ⊢
    rw [h4] at this; push_cast at this
    have h5 : (2 : ℂ) * (star f ⬝ᵥ (((oo ωT i)ᴴ * ee (kk κT) (-|u|) * oo ωT j) *ᵥ f)) = 0 := by linear_combination this
    exact (mul_eq_zero.1 h5).resolve_left two_ne_zero
  have x0 : ∀ i j : Bool, i ≠ j → tri.xi i j u = 0 := fun i j hij => by
    show ((star v4e ⬝ᵥ (((oo ωT i)ᴴ * ee (kk κT) (-|u|) * oo ωT j) *ᵥ v4e)).re - (star v2e ⬝ᵥ (((oo ωT i)ᴴ * ee (kk κT) (-|u|) * oo ωT j) *ᵥ v2e)).re) / 2 = 0
    rw [z i j hij _ (Or.inr rfl), z i j hij _ (Or.inl rfl)]; simp
  refine ⟨x0 _ _ (by simp), x0 _ _ (by simp), ?_⟩
  show ((star v4e ⬝ᵥ (((oo ωT false)ᴴ * ee (kk κT) (-|u|) * oo ωT false) *ᵥ v4e)).re - (star v2e ⬝ᵥ (((oo ωT false)ᴴ * ee (kk κT) (-|u|) * oo ωT false) *ᵥ v2e)).re) / 2
    = ((star v4e ⬝ᵥ (((oo ωT true)ᴴ * ee (kk κT) (-|u|) * oo ωT true) *ᵥ v4e)).re - (star v2e ⬝ᵥ (((oo ωT true)ᴴ * ee (kk κT) (-|u|) * oo ωT true) *ᵥ v2e)).re) / 2
  rw [hr v4e (Or.inr rfl), hr v2e (Or.inl rfl)]; simp

/-- `∫₀^∞ xi_ss² ≤ 0.3705`. -/
theorem xi_int_le : ∫ u in Set.Ioi (0 : ℝ), tri.xi true true u ^ 2 ≤ 3705 / 10000 := by
  obtain ⟨i1, v1⟩ := two_exp (836 / 265) (754 / 265) (a := 5 / 14) (b := 43584 / 377 / 224) (by norm_num) (by norm_num)
  obtain ⟨i2, v2⟩ := two_exp (754 / 265) (836 / 265) (a := 5 / 14) (b := 22548 / 209 / 224) (by norm_num) (by norm_num)
  have key : ∀ u ∈ Set.Ioi (0 : ℝ), tri.xi true true u ^ 2 ≤ 1 / 4 * ((836 / 265 * Real.exp (-u * (5 / 14)) - 754 / 265 * Real.exp (-u * (43584 / 377 / 224))) ^ 2)
      + 1 / 4 * ((754 / 265 * Real.exp (-u * (5 / 14)) - 836 / 265 * Real.exp (-u * (22548 / 209 / 224))) ^ 2) := fun u hu => by
    have hu' : 0 ≤ u := le_of_lt hu
    obtain ⟨a1, a2⟩ := enclose P_val PK_val oz_odd_p (by norm_num) hu'
    obtain ⟨b1, b2⟩ := enclose Q_val QK_val oz_odd_m (by norm_num) hu'
    have e : tri.xi true true u = ((star v4e ⬝ᵥ (((oo ωT true)ᴴ * ee (kk κT) (-u) * oo ωT true) *ᵥ v4e)).re - (star v2e ⬝ᵥ (((oo ωT true)ᴴ * ee (kk κT) (-u) * oo ωT true) *ᵥ v2e)).re) / 2 := by
      show ((star v4e ⬝ᵥ (((oo ωT true)ᴴ * ee (kk κT) (-|u|) * oo ωT true) *ᵥ v4e)).re - (star v2e ⬝ᵥ (((oo ωT true)ᴴ * ee (kk κT) (-|u|) * oo ωT true) *ᵥ v2e)).re) / 2 = _
      rw [abs_of_nonneg hu']
    rw [e]
    have c1 : ((20064 / 6360 : ℚ) : ℝ) = 836 / 265 := by norm_num
    have c2 : ((18096 / 6360 : ℚ) : ℝ) = 754 / 265 := by norm_num
    have c3 : ((2164608 / 20064 / 224 : ℚ) : ℝ) = 22548 / 209 / 224 := by norm_num
    have c4 : ((2092032 / 18096 / 224 : ℚ) : ℝ) = 43584 / 377 / 224 := by norm_num
    rw [c1, c3] at a1; rw [c1] at a2; rw [c2, c4] at b1; rw [c2] at b2
    change _ ≤ (star v4e ⬝ᵥ (((oo ωT true)ᴴ * ee (kk κT) (-u) * oo ωT true) *ᵥ v4e)).re at a1
    change (star v4e ⬝ᵥ (((oo ωT true)ᴴ * ee (kk κT) (-u) * oo ωT true) *ᵥ v4e)).re ≤ _ at a2
    change _ ≤ (star v2e ⬝ᵥ (((oo ωT true)ᴴ * ee (kk κT) (-u) * oo ωT true) *ᵥ v2e)).re at b1
    change (star v2e ⬝ᵥ (((oo ωT true)ᴴ * ee (kk κT) (-u) * oo ωT true) *ᵥ v2e)).re ≤ _ at b2
    set X := (star v4e ⬝ᵥ (((oo ωT true)ᴴ * ee (kk κT) (-u) * oo ωT true) *ᵥ v4e)).re
    set Y := (star v2e ⬝ᵥ (((oo ωT true)ᴴ * ee (kk κT) (-u) * oo ωT true) *ᵥ v2e)).re
    set A := 836 / 265 * Real.exp (-u * (5 / 14)); set B' := 754 / 265 * Real.exp (-u * (43584 / 377 / 224))
    set C := 754 / 265 * Real.exp (-u * (5 / 14)); set D := 836 / 265 * Real.exp (-u * (22548 / 209 / 224))
    rcases le_total Y X with h | h
    · have h1 : (X - Y) ^ 2 ≤ (A - B') ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith [sq_nonneg (C - D)]
    · have h1 : (Y - X) ^ 2 ≤ (C - D) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith [sq_nonneg (A - B')]
  have hg : IntegrableOn (fun u : ℝ => 1 / 4 * ((836 / 265 * Real.exp (-u * (5 / 14)) - 754 / 265 * Real.exp (-u * (43584 / 377 / 224))) ^ 2)
      + 1 / 4 * ((754 / 265 * Real.exp (-u * (5 / 14)) - 836 / 265 * Real.exp (-u * (22548 / 209 / 224))) ^ 2)) (Set.Ioi 0) := (i1.const_mul (1 / 4)).add (i2.const_mul (1 / 4))
  refine (setIntegral_mono_on (tri.xi_sqi true true) hg measurableSet_Ioi key).trans ?_
  rw [integral_add (i1.const_mul (1 / 4)) (i2.const_mul (1 / 4)), integral_const_mul, integral_const_mul, v1, v2]; norm_num

/-- `an` of two spins from one component. -/
theorem an_eq {A : Type} [Fintype A] [LinearOrder A] {κ : FreeAlgebra ℝ (A × A)} {ω : Bool → A → ℝ} (B : PB κ ω) (h : ∀ u, B.xi true false u = 0 ∧ B.xi false true u = 0 ∧ B.xi false false u = B.xi true true u) :
    B.an = 16 * (∫ u in Set.Ioi (0 : ℝ), B.xi true true u ^ 2) / B.J0 := by
  unfold PB.an
  have e1 : ∫ u in Set.Ioi (0 : ℝ), B.xi true false u ^ 2 = 0 := by simp only [(h _).1]; simp
  have e2 : ∫ u in Set.Ioi (0 : ℝ), B.xi false true u ^ 2 = 0 := by simp only [(h _).2.1]; simp
  have e3 : ∫ u in Set.Ioi (0 : ℝ), B.xi false false u ^ 2 = ∫ u in Set.Ioi (0 : ℝ), B.xi true true u ^ 2 := by simp only [(h _).2.2]
  simp only [Fintype.sum_bool]
  rw [e1, e2, e3]; ring
/-- **Block (II) is an easy-plane block**: `0 ≤ an < 0.18`. -/
theorem tri_an : 0 ≤ tri.an ∧ tri.an < 9 / 50 := by
  have hJ := tri_J0
  have h0 : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), tri.xi true true u ^ 2 := integral_nonneg fun u => sq_nonneg _
  have h1 := xi_int_le
  rw [an_eq tri xi_comp]
  refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
  rw [div_lt_iff₀ (by linarith)]; linarith
end EF

#print axioms EF.tri_an
