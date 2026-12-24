/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYLocal.Diss

/-!
# The summed second variation: inequality (2) of the README
-/

open Matrix Finset
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace XYT
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- `Σ a_y S⁻_y`. -/
noncomputable def La (a : Λ → ℂ) : Op Λ := ∑ y, a y • S y
theorem La_H (a : Λ → ℂ) : (La a)ᴴ = ∑ z, conj (a z) • (S z)ᴴ := by
  unfold La; rw [conjTranspose_sum]; exact sum_congr rfl fun z _ => by rw [conjTranspose_smul]; rfl

/-- `D_zy = Σ_j conj(a_jz) a_jy`. -/
noncomputable def dmat {J : Type} [Fintype J] (a : J → Λ → ℂ) : Matrix Λ Λ ℂ := Matrix.of fun z y => ∑ j, conj (a j z) * a j y
/-- Its diagonal. -/
noncomputable def lam {J : Type} [Fintype J] (a : J → Λ → ℂ) (x : Λ) : ℝ := ∑ j, Complex.normSq (a j x)

omit [Fintype Λ] [DecidableEq Λ] in
theorem dmat_diag {J : Type} [Fintype J] (a : J → Λ → ℂ) (x : Λ) : dmat a x x = (lam a x : ℂ) := by
  unfold dmat lam; rw [of_apply, Complex.ofReal_sum]; exact sum_congr rfl fun j _ => (Complex.normSq_eq_conj_mul_self).symm
omit [Fintype Λ] [DecidableEq Λ] in
theorem dmat_conj {J : Type} [Fintype J] (a : J → Λ → ℂ) (x y : Λ) : conj (dmat a x y) = dmat a y x := by
  unfold dmat; rw [of_apply, of_apply, map_sum]; exact sum_congr rfl fun j _ => by rw [map_mul, Complex.conj_conj, mul_comm]
omit [Fintype Λ] [DecidableEq Λ] in
theorem dmat_herm {J : Type} [Fintype J] (a : J → Λ → ℂ) : (dmat a).IsHermitian := IsHermitian.ext fun x y => dmat_conj a y x

theorem diss_sum {J : Type} [Fintype J] (a : J → Λ → ℂ) (O : Op Λ) :
    ∑ j, (db (La (a j))ᴴ (La (a j)) O + db (La (a j)) (La (a j))ᴴ O) = Tt (dmat a) O := by
  have h : ∀ j, db (La (a j))ᴴ (La (a j)) O + db (La (a j)) (La (a j))ᴴ O
      = ∑ y, ∑ z, (conj (a j z) * a j y) • (db (S z)ᴴ (S y) O + db (S y) (S z)ᴴ O) := fun j => by
    have e1 : db (La (a j))ᴴ (La (a j)) O = ∑ y, ∑ z, (conj (a j z) * a j y) • db (S z)ᴴ (S y) O := by
      rw [La_H, La, db_sumM]
      refine sum_congr rfl fun y _ => ?_
      rw [db_sumN, smul_sum]; exact sum_congr rfl fun z _ => by rw [smul_smul, mul_comm]
    have e2 : db (La (a j)) (La (a j))ᴴ O = ∑ y, ∑ z, (conj (a j z) * a j y) • db (S y) (S z)ᴴ O := by
      rw [La_H, La, db_sumN]
      refine sum_congr rfl fun y _ => ?_
      rw [db_sumM, smul_sum]; exact sum_congr rfl fun z _ => by rw [smul_smul, mul_comm]
    rw [e1, e2, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_add_distrib]; exact sum_congr rfl fun z _ => by rw [smul_add]
  rw [sum_congr rfl fun j _ => h j, sum_comm, Tt_apply]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun z _ => by rw [← sum_smul]; rfl

theorem ev_diss {Y : Op Λ} (hY : Y.IsHermitian) {ψ : Cfg Λ → ℂ} (h0 : Y *ᵥ ψ = 0) (L : Op Λ) :
    (ev ψ (db Lᴴ L Y + db L Lᴴ Y)).re = 2 * (ev ψ (L * Y * Lᴴ + Lᴴ * Y * L)).re := by
  have r : ∀ X : Op Λ, ev ψ (X * Y) = 0 := fun X => by unfold ev; rw [← mulVec_mulVec, h0, mulVec_zero, dotProduct_zero]
  have l : ∀ X : Op Λ, ev ψ (Y * X) = 0 := fun X => by
    have h := ev_conj ψ (Y * X)
    rw [conjTranspose_mul, hY.eq, r] at h
    have h2 := congrArg conj h
    rw [Complex.conj_conj, map_zero] at h2; exact h2.symm
  have e : db Lᴴ L Y + db L Lᴴ Y = (2 : ℂ) • (L * Y * Lᴴ + Lᴴ * Y * L) - (Lᴴ * L + L * Lᴴ) * Y - Y * (L * Lᴴ + Lᴴ * L) := by
    unfold db; rw [two_smul]; noncomm_ring
  rw [e, ev_sub, ev_sub, r, l, ev_smul, sub_zero, sub_zero]; simp

/-- The matrix of a bond with complex amplitude `c`. -/
noncomputable def bo (c : ℂ) (u v : Λ) : Op Λ := c • ((S u)ᴴ * S v) + conj c • ((S v)ᴴ * S u)
theorem bo_herm (c : ℂ) (u v : Λ) : (bo c u v).IsHermitian := by
  unfold bo IsHermitian
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose, RCLike.star_def, Complex.conj_conj, add_comm]
theorem Tt_bo (P : Matrix Λ Λ ℂ) (c : ℂ) {u v : Λ} (h : u ≠ v) (h1 : P v u = 0) (h2 : P u v = 0) :
    Tt P (bo c u v) = (-2 * (P u u + P v v)) • bo c u v := by
  unfold bo; rw [map_add, map_smul, map_smul, Tt_hop P h h1, Tt_hop P h.symm h2]; module

/-- **The second variation at the minimiser, summed over the modes.** -/
theorem master_var {B J : Type} [Fintype B] [Fintype J] {p q : B → Λ} (hpq : ∀ b, p b ≠ q b) (c : B → ℂ) {K : Op Λ}
    (hK : K = -∑ b, bo (c b) (p b) (q b)) {Q : Matrix Λ Λ ℂ} (hQ : Q.PosSemidef) {ψ : Cfg Λ → ℂ} (hψ : nrm ψ = 1)
    (hmin : ∀ φ, nrm φ = 1 → Fq K Q ψ ≤ Fq K Q φ) (a t : J → Λ → ℂ) (hD : ∀ b, dmat a (p b) (q b) = 0) (w : Λ → ℝ)
    (hN : ∀ y x, (∑ j, conj (a j y) * conj ((Q *ᵥ t j) x)) + conj (∑ j, conj (a j x) * conj ((Q *ᵥ t j) y)) = if y = x then (w x : ℂ) else 0) :
    ∑ x, w x ≤ 2 * ∑ x, w x * Complex.normSq (ord ψ x) + ∑ b, (lam a (p b) + lam a (q b)) * (ev ψ (bo (c b) (p b) (q b))).re
      + 2 * (∑ x, (lam a x : ℂ) * (conj ((Q *ᵥ ord ψ) x) * ord ψ x)).re + ∑ j, (br Q (t j) (t j)).re := by
  have hKh : K.IsHermitian := by
    rw [hK]; unfold IsHermitian; rw [conjTranspose_neg, conjTranspose_sum]
    congr 1; exact sum_congr rfl fun b _ => bo_herm _ _ _
  have hY := Yo_herm hKh Q (Fq K Q ψ) (ord ψ)
  have h0 := Yo_zero hKh hQ hψ hmin
  have hs := sum_nonneg (s := (univ : Finset J)) fun j _ => mode_ineq hKh hQ hψ hmin (La (a j)) (t j)
  rw [sum_add_distrib, sum_add_distrib] at hs
  -- the double commutators
  have hA : ∑ j, (ev ψ (La (a j) * Yo K Q (Fq K Q ψ) (ord ψ) * (La (a j))ᴴ + (La (a j))ᴴ * Yo K Q (Fq K Q ψ) (ord ψ) * La (a j))).re
      = ∑ b, (lam a (p b) + lam a (q b)) * (ev ψ (bo (c b) (p b) (q b))).re + 2 * (∑ x, (lam a x : ℂ) * (conj ((Q *ᵥ ord ψ) x) * ord ψ x)).re := by
    have h1 : 2 * ∑ j, (ev ψ (La (a j) * Yo K Q (Fq K Q ψ) (ord ψ) * (La (a j))ᴴ + (La (a j))ᴴ * Yo K Q (Fq K Q ψ) (ord ψ) * La (a j))).re
        = (ev ψ (Tt (dmat a) (Yo K Q (Fq K Q ψ) (ord ψ)))).re := by
      rw [mul_sum, ← diss_sum, ev_sum, Complex.re_sum]
      exact sum_congr rfl fun j _ => (ev_diss hY h0 _).symm
    have h2 : Tt (dmat a) (lin (Q *ᵥ ord ψ)) = ∑ x, (-2 * ((lam a x : ℂ) * conj ((Q *ᵥ ord ψ) x))) • S x := by
      unfold lin; rw [map_sum]
      exact sum_congr rfl fun x _ => by rw [map_smul, Tt_S, dmat_diag, smul_smul]; congr 1; ring
    have h3 : (ev ψ (Tt (dmat a) (lin (Q *ᵥ ord ψ)))).re = -2 * (∑ x, (lam a x : ℂ) * (conj ((Q *ᵥ ord ψ) x) * ord ψ x)).re := by
      rw [h2, ev_sum, show (-2 : ℝ) * (∑ x, (lam a x : ℂ) * (conj ((Q *ᵥ ord ψ) x) * ord ψ x)).re
        = (((-2 : ℝ) : ℂ) * ∑ x, (lam a x : ℂ) * (conj ((Q *ᵥ ord ψ) x) * ord ψ x)).re by rw [Complex.re_ofReal_mul], mul_sum]
      congr 1; exact sum_congr rfl fun x _ => by rw [ev_smul]; unfold ord; push_cast; ring
    have h4 : (ev ψ (Tt (dmat a) K)).re = 2 * ∑ b, (lam a (p b) + lam a (q b)) * (ev ψ (bo (c b) (p b) (q b))).re := by
      rw [hK, map_neg, map_sum, ev_neg, ev_sum, Complex.neg_re, Complex.re_sum, mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun b _ => ?_
      have k : dmat a (q b) (p b) = 0 := by rw [← dmat_conj, hD, map_zero]
      rw [Tt_bo _ _ (hpq b) k (hD b), dmat_diag, dmat_diag, ev_smul,
        show (-2 * ((lam a (p b) : ℂ) + (lam a (q b) : ℂ))) = ((-2 * (lam a (p b) + lam a (q b)) : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
      ring
    have h5 : (ev ψ (Tt (dmat a) (Yo K Q (Fq K Q ψ) (ord ψ)))).re = (ev ψ (Tt (dmat a) K)).re - 2 * (ev ψ (Tt (dmat a) (lin (Q *ᵥ ord ψ)))).re := by
      unfold Yo
      rw [map_add, map_sub, map_add, map_smul, Tt_one, smul_zero, add_zero, Tt_H (dmat_herm a), ev_sub, ev_add, ev_conj, Complex.sub_re, Complex.add_re,
        Complex.conj_re]; ring
    rw [h5, h4, h3] at h1
    linarith
  -- the terms linear in `t`
  let E : Λ → Λ → ℂ := fun y x => 2 * (ord ψ x * conj (ord ψ y)) - ev ψ (S x * (S y)ᴴ + (S y)ᴴ * S x)
  have hE : ∀ y x, conj (E y x) = E x y := fun y x => by
    have h1 : (S x * (S y)ᴴ + (S y)ᴴ * S x)ᴴ = S y * (S x)ᴴ + (S x)ᴴ * S y := by
      rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [E, map_sub, map_mul, Complex.conj_conj, ← ev_conj, h1, Complex.conj_ofNat]; ring
  have hEx : ∀ x, E x x = ((2 * Complex.normSq (ord ψ x) - 1 : ℝ) : ℂ) := fun x => by
    simp only [E]; rw [S_anti, ev_one, hψ, Complex.mul_conj]; push_cast; ring
  have hB1 : ∀ j, ev ψ (G1 Q (t j) (ord ψ) * (La (a j))ᴴ + (La (a j))ᴴ * G1 Q (t j) (ord ψ))
      = ∑ y, ∑ x, conj (a j y) * conj ((Q *ᵥ t j) x) * E y x := fun j => by
    have e1 : lin (Q *ᵥ t j) * (La (a j))ᴴ + (La (a j))ᴴ * lin (Q *ᵥ t j)
        = ∑ y, ∑ x, (conj (a j y) * conj ((Q *ᵥ t j) x)) • (S x * (S y)ᴴ + (S y)ᴴ * S x) := by
      rw [La_H]; unfold lin
      rw [Finset.mul_sum, Finset.sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_add, mul_comm (conj ((Q *ᵥ t j) x))]
    have e2 : G1 Q (t j) (ord ψ) * (La (a j))ᴴ + (La (a j))ᴴ * G1 Q (t j) (ord ψ)
        = -(lin (Q *ᵥ t j) * (La (a j))ᴴ + (La (a j))ᴴ * lin (Q *ᵥ t j)) + (2 * br Q (t j) (ord ψ)) • (La (a j))ᴴ := by
      unfold G1; rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, mul_smul, two_smul]; abel
    have e3 : br Q (t j) (ord ψ) = ∑ x, conj ((Q *ᵥ t j) x) * ord ψ x := by
      rw [← ev_lin hQ.1]; unfold lin; rw [ev_sum]; exact sum_congr rfl fun x _ => ev_smul _ _ _
    have e4 : ev ψ (La (a j))ᴴ = ∑ y, conj (a j y) * conj (ord ψ y) := by
      rw [La_H, ev_sum]; exact sum_congr rfl fun y _ => by rw [ev_smul, ev_conj]; rfl
    rw [e2, e1, ev_add, ev_neg, ev_sum, ev_smul, e3, e4, mul_assoc, sum_mul_sum, sum_comm (s := univ) (t := univ)
      (f := fun x y => conj ((Q *ᵥ t j) x) * ord ψ x * (conj (a j y) * conj (ord ψ y))), mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [ev_sum, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by rw [ev_smul]; simp only [E]; ring
  have hB : ∑ j, 2 * (ev ψ (G1 Q (t j) (ord ψ) * (La (a j))ᴴ + (La (a j))ᴴ * G1 Q (t j) (ord ψ))).re
      = 2 * ∑ x, w x * Complex.normSq (ord ψ x) - ∑ x, w x := by
    let N : Λ → Λ → ℂ := fun y x => ∑ j, conj (a j y) * conj ((Q *ᵥ t j) x)
    have e1 : ∑ j, ev ψ (G1 Q (t j) (ord ψ) * (La (a j))ᴴ + (La (a j))ᴴ * G1 Q (t j) (ord ψ)) = ∑ y, ∑ x, N y x * E y x := by
      rw [sum_congr rfl fun j _ => hB1 j, sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_comm]; exact sum_congr rfl fun x _ => by simp only [N]; rw [sum_mul]
    have e2 : (∑ y, ∑ x, N y x * E y x) + conj (∑ y, ∑ x, N y x * E y x) = ∑ x, (w x : ℂ) * E x x := by
      have k : conj (∑ y, ∑ x, N y x * E y x) = ∑ y, ∑ x, conj (N x y) * E y x := by
        rw [map_sum, sum_comm]
        simp only [map_sum]
        rw [sum_comm]
        rw [sum_comm]
        exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [map_mul, hE]
      rw [k, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_add_distrib, sum_eq_single y]
      · rw [← add_mul]; simp only [N]; rw [hN, if_pos rfl]
      · intro x _ hx; rw [← add_mul]; simp only [N]; rw [hN, if_neg (Ne.symm hx), zero_mul]
      · simp
    rw [← mul_sum, ← Complex.re_sum, e1]
    have e3 := congrArg Complex.re e2
    rw [Complex.add_conj, Complex.ofReal_re] at e3
    rw [e3, Complex.re_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [hEx, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  rw [hA, hB] at hs
  linarith
end XYT
