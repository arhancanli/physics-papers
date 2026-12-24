/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Measurement.Spin
import XYLocal.Local

/-!
# The star bound for the magnet of the pairs

`bd a c x y = c S_x* S_y + h.c. - 4a s_x s_y`, `s = S³`.  Six bonds with one common block: `star_abs`: their sum is at most `a + 7/2` for `0 ≤ a ≤ 1/2` in every state, also if blocks
are broken.  (Paper: `j(a) = a + (a² + 12)^{1/2}`; here `(a² + 12)^{1/2}` is replaced by `7/2`.)
Proof: with `J = ∑ c_i S_i`, `K = ∑ s_i` the star is `T` with `(T - a)² ≤ J J* + K² + K + 1/4`, and the square of the total spin of six spins 1/2 is at most `12`
(each pair: `¼ P P' - s·s'` = half of a square, `pair_spin`).
`star_torus`: the sum over all bonds of the torus with weights `l_x + l_y`.
-/

open Matrix Finset
open scoped ComplexConjugate ComplexOrder MatrixOrder

noncomputable section

namespace EM
open EF (ev ev_add ev_sub ev_smul ev_sum ev_H ev_sq_nonneg ev_one_nonneg ev_neg)

variable {n Λ : Type} [Fintype n] [DecidableEq n] {S P : Λ → Matrix n n ℂ}

/-- `S³`. -/
def s3 (S : Λ → Matrix n n ℂ) (x : Λ) : Matrix n n ℂ := (1 / 2 : ℂ) • ((S x)ᴴ * S x - S x * (S x)ᴴ)
/-- One bond: hopping of pairs with the amplitude `c` and repulsion. -/
def bd (S : Λ → Matrix n n ℂ) (a : ℝ) (c : ℂ) (x y : Λ) : Matrix n n ℂ := c • ((S x)ᴴ * S y) + conj c • ((S y)ᴴ * S x) - ((4 * a : ℝ) : ℂ) • (s3 S x * s3 S y)

section spin
variable [Fintype Λ] (hS : Spin S P)
include hS

theorem s3_H (x : Λ) : (s3 S x)ᴴ = s3 S x := by
  unfold s3; rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]; congr 1; simp
theorem s3_S (x : Λ) : s3 S x * S x = (-(1 / 2) : ℂ) • S x := by
  unfold s3; rw [smul_mul_assoc, sub_mul, mul_assoc, hS.sq, mul_zero, hS.SSS]; module
theorem S_s3 (x : Λ) : S x * s3 S x = (1 / 2 : ℂ) • S x := by
  unfold s3; rw [mul_smul_comm, mul_sub, ← mul_assoc, ← mul_assoc, hS.sq, zero_mul, hS.SSS, sub_zero]
theorem s3_comm {x y : Λ} (h : x ≠ y) : Commute (s3 S x) (S y) ∧ Commute (s3 S x) (S y)ᴴ ∧ Commute (s3 S x) (s3 S y) := by
  have c1 : Commute (s3 S x) (S y) := (((hS.commH y x h.symm).symm.mul_left (hS.comm x y h)).sub_left ((hS.comm x y h).mul_left (hS.commH y x h.symm).symm)).smul_left _
  have c2 : Commute (s3 S x) (S y)ᴴ := (((hS.commHH h).mul_left (hS.commH x y h)).sub_left ((hS.commH x y h).mul_left (hS.commHH h))).smul_left _
  exact ⟨c1, c2, ((c2.mul_right c1).sub_right (c1.mul_right c2)).smul_right _⟩
theorem s3_sq (x : Λ) : s3 S x * s3 S x = (1 / 4 : ℂ) • P x := by
  unfold s3
  have h : ((S x)ᴴ * S x - S x * (S x)ᴴ) * ((S x)ᴴ * S x - S x * (S x)ᴴ) = (S x)ᴴ * S x * (S x)ᴴ * S x - (S x)ᴴ * (S x * S x) * (S x)ᴴ - S x * ((S x)ᴴ * (S x)ᴴ) * S x + S x * (S x)ᴴ * S x * (S x)ᴴ := by noncomm_ring
  rw [smul_mul_smul_comm, h, hS.sq, hS.sqH, hS.HSH, hS.SSS, ← hS.anti x]; simp only [mul_zero, zero_mul, sub_zero]
  rw [add_comm]; congr 1; norm_num

/-- Two spins: `s·s' ≤ ¼`, also with a phase and with broken blocks. -/
theorem pair_spin {x y : Λ} (h : x ≠ y) {c : ℂ} (hc : conj c * c = 1) (φ : n → ℂ) :
    (ev φ ((1 / 2 : ℂ) • (c • (S x * (S y)ᴴ) + conj c • ((S x)ᴴ * S y)) + s3 S x * s3 S y)).re ≤ 1 / 4 * (ev φ 1).re := by
  obtain ⟨V, hV⟩ : ∃ V, V = c • (S x * (S y)ᴴ) := ⟨_, rfl⟩
  have c1 := (hS.comm x y h).eq
  have c2 := (hS.commH x y h).eq
  have c3 := (hS.commHH h).eq
  have c4 := (hS.commH y x h.symm).eq
  have VH : Vᴴ = conj c • ((S x)ᴴ * S y) := by rw [hV, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, RCLike.star_def, c4]
  have V1 : V * Vᴴ = S x * (S x)ᴴ * ((S y)ᴴ * S y) := by
    rw [VH, hV, smul_mul_smul_comm, mul_comm c, hc, one_smul]
    calc S x * (S y)ᴴ * ((S x)ᴴ * S y) = S x * ((S y)ᴴ * (S x)ᴴ) * S y := by simp only [mul_assoc]
      _ = _ := by rw [← c3]; simp only [mul_assoc]
  have V2 : Vᴴ * V = (S x)ᴴ * S x * (S y * (S y)ᴴ) := by
    rw [VH, hV, smul_mul_smul_comm, hc, one_smul]
    calc (S x)ᴴ * S y * (S x * (S y)ᴴ) = (S x)ᴴ * (S y * S x) * (S y)ᴴ := by simp only [mul_assoc]
      _ = _ := by rw [← c1]; simp only [mul_assoc]
  have V3 : V * Vᴴ * V = V := by
    rw [V1, hV, mul_smul_comm]; congr 1
    calc S x * (S x)ᴴ * ((S y)ᴴ * S y) * (S x * (S y)ᴴ) = S x * (S x)ᴴ * ((S y)ᴴ * (S y * S x)) * (S y)ᴴ := by simp only [mul_assoc]
      _ = S x * (S x)ᴴ * (((S y)ᴴ * S x) * S y) * (S y)ᴴ := by rw [← c1]; simp only [mul_assoc]
      _ = (S x * (S x)ᴴ * S x) * ((S y)ᴴ * S y * (S y)ᴴ) := by rw [← c2]; simp only [mul_assoc]
      _ = _ := by rw [hS.SSS, hS.HSH]
  have V4 : V * V = 0 := by
    rw [hV, smul_mul_smul_comm]
    have : S x * (S y)ᴴ * (S x * (S y)ᴴ) = S x * S x * ((S y)ᴴ * (S y)ᴴ) := by
      calc S x * (S y)ᴴ * (S x * (S y)ᴴ) = S x * ((S y)ᴴ * S x) * (S y)ᴴ := by simp only [mul_assoc]
        _ = _ := by rw [← c2]; simp only [mul_assoc]
    rw [this, hS.sq, zero_mul, smul_zero]
  have V5 : Vᴴ * Vᴴ = 0 := by rw [← conjTranspose_mul, V4, conjTranspose_zero]
  have V6 : Vᴴ * V * Vᴴ = Vᴴ := by
    have := congrArg conjTranspose V3
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← mul_assoc] at this
  have hD : (Vᴴ * V - Vᴴ)ᴴ * (Vᴴ * V - Vᴴ) = Vᴴ * V + V * Vᴴ - V - Vᴴ := by
    have e : (Vᴴ * V - Vᴴ)ᴴ = Vᴴ * V - V := by rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose]
    have e2 : (Vᴴ * V - V) * (Vᴴ * V - Vᴴ) = (Vᴴ * V * Vᴴ) * V - Vᴴ * V * Vᴴ - V * Vᴴ * V + V * Vᴴ := by noncomm_ring
    rw [e, e2, V6, V3]; abel
  have q1 := ev_sq_nonneg φ (Vᴴ * V - Vᴴ)
  rw [hD] at q1
  have PPc : Commute (P x) (P y) := by
    rw [← hS.anti y]; exact ((hS.PS x y).mul_right (hS.PSH x y)).add_right ((hS.PSH x y).mul_right (hS.PS x y))
  have q2 : (ev φ (P x * P y)).re ≤ (ev φ 1).re := by
    have h1 := ev_sq_nonneg φ (P x * P y)
    have h2 := ev_sq_nonneg φ (1 - P x * P y)
    have e1 : (P x * P y)ᴴ = P x * P y := by rw [conjTranspose_mul, hS.PH, hS.PH, PPc.eq]
    have e2 : P x * P y * (P x * P y) = P x * P y := by
      calc P x * P y * (P x * P y) = P x * (P y * P x) * P y := by simp only [mul_assoc]
        _ = (P x * P x) * (P y * P y) := by rw [← PPc.eq]; simp only [mul_assoc]
        _ = _ := by rw [hS.PP, hS.PP]
    have e3 : (1 - P x * P y)ᴴ * (1 - P x * P y) = 1 - P x * P y := by
      rw [conjTranspose_sub, conjTranspose_one, e1, mul_sub, mul_one, sub_mul, one_mul, e2, sub_self, sub_zero]
    rw [e3, ev_sub, Complex.sub_re] at h2; linarith
  have key : (1 / 4 : ℂ) • (P x * P y) - ((1 / 2 : ℂ) • (V + Vᴴ) + s3 S x * s3 S y) = (1 / 2 : ℂ) • (Vᴴ * V + V * Vᴴ - V - Vᴴ) := by
    rw [V1, V2, ← hS.anti x, ← hS.anti y]
    unfold s3
    rw [smul_mul_smul_comm]
    simp only [add_mul, mul_add, sub_mul, mul_sub]
    module
  have q3 : (ev φ ((1 / 4 : ℂ) • (P x * P y) - ((1 / 2 : ℂ) • (V + Vᴴ) + s3 S x * s3 S y))).re = 1 / 2 * (ev φ (Vᴴ * V + V * Vᴴ - V - Vᴴ)).re := by
    rw [key, ev_smul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  rw [ev_sub, ev_smul, Complex.sub_re, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul] at q3
  rw [← VH, ← hV]
  linarith

section star
variable {I : Type} [Fintype I] {y : I → Λ} (hy : Function.Injective y) {c : I → ℂ} (hc : ∀ i, conj (c i) * c i = 1)
include hy

/-- Commutators of the total spin. -/
theorem KJ : (∑ i, s3 S (y i)) * (∑ i, c i • S (y i)) = (∑ i, c i • S (y i)) * (∑ i, s3 S (y i)) - ∑ i, c i • S (y i) := by
  classical
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, sum_comm, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [eq_sub_iff_add_eq, ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun k => c i • S (y i) * s3 S (y k)) (mem_univ i)]
  have h1 : ∑ k ∈ univ.erase i, s3 S (y k) * c i • S (y i) = ∑ k ∈ univ.erase i, c i • S (y i) * s3 S (y k) := sum_congr rfl fun k hk => by
    rw [mul_smul_comm, smul_mul_assoc, (s3_comm hS (fun h => (mem_erase.1 hk).1 (hy h))).1.eq]
  rw [h1, mul_smul_comm, smul_mul_assoc, s3_S hS, S_s3 hS]; module
include hc in
theorem JJc : (∑ i, c i • S (y i)) * (∑ i, c i • S (y i))ᴴ = (∑ i, c i • S (y i))ᴴ * (∑ i, c i • S (y i)) - (2 : ℂ) • ∑ i, s3 S (y i) := by
  classical
  have hH : (∑ i, c i • S (y i))ᴴ = ∑ i, conj (c i) • (S (y i))ᴴ := by rw [conjTranspose_sum]; exact sum_congr rfl fun i _ => conjTranspose_smul _ _
  rw [hH, Finset.sum_mul_sum, Finset.sum_mul_sum, sum_comm (f := fun i k => conj (c i) • (S (y i))ᴴ * c k • S (y k)), smul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [eq_sub_iff_add_eq, ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun k => conj (c k) • (S (y k))ᴴ * c i • S (y i)) (mem_univ i)]
  have h1 : ∑ k ∈ univ.erase i, c i • S (y i) * conj (c k) • (S (y k))ᴴ = ∑ k ∈ univ.erase i, conj (c k) • (S (y k))ᴴ * c i • S (y i) := sum_congr rfl fun k hk => by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (c i), (hS.commH (y i) (y k) (fun h => (mem_erase.1 hk).1 (hy h).symm)).eq]
  rw [h1, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (c i), hc, one_smul, one_smul]
  unfold s3; module

include hc in
/-- The square of the total spin of six spins 1/2 is at most `12`. -/
theorem spin_sq (hI : Fintype.card I = 6) (φ : n → ℂ) :
    (ev φ ((∑ i, c i • S (y i)) * (∑ i, c i • S (y i))ᴴ + (∑ i, s3 S (y i)) * (∑ i, s3 S (y i)) + ∑ i, s3 S (y i))).re ≤ 12 * (ev φ 1).re := by
  classical
  have hJ := JJc hS hy hc
  have hH : (∑ i, c i • S (y i))ᴴ = ∑ i, conj (c i) • (S (y i))ᴴ := by rw [conjTranspose_sum]; exact sum_congr rfl fun i _ => conjTranspose_smul _ _
  obtain ⟨J, hJd⟩ : ∃ J, J = ∑ i, c i • S (y i) := ⟨_, rfl⟩
  obtain ⟨K, hKd⟩ : ∃ K, K = ∑ i, s3 S (y i) := ⟨_, rfl⟩
  have e0 : J * Jᴴ + K * K + K = ∑ i, ∑ k, ((1 / 2 : ℂ) • ((c i * conj (c k)) • (S (y i) * (S (y k))ᴴ) + conj (c i * conj (c k)) • ((S (y i))ᴴ * S (y k))) + s3 S (y i) * s3 S (y k)) := by
    have e1 : J * Jᴴ + K * K + K = (1 / 2 : ℂ) • (J * Jᴴ + Jᴴ * J) + K * K := by
      have : Jᴴ * J = J * Jᴴ + (2 : ℂ) • K := by rw [hJd, hKd, hJ]; abel
      rw [this]; module
    rw [e1, hJd, hKd, hH, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, ← sum_add_distrib, smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [smul_mul_smul_comm, smul_mul_smul_comm, map_mul, Complex.conj_conj]
  rw [← hJd, ← hKd, e0, ev_sum, Complex.re_sum]
  have hφ := ev_one_nonneg φ
  have b1 : ∀ i k, (ev φ ((1 / 2 : ℂ) • ((c i * conj (c k)) • (S (y i) * (S (y k))ᴴ) + conj (c i * conj (c k)) • ((S (y i))ᴴ * S (y k))) + s3 S (y i) * s3 S (y k))).re
      ≤ (1 / 4 + if i = k then 1 / 2 else 0) * (ev φ 1).re := fun i k => by
    by_cases h : i = k
    · subst h
      rw [if_pos rfl, mul_comm (c i), hc, map_one, one_smul, one_smul, hS.anti, s3_sq hS]
      have h2 := ev_sq_nonneg φ (1 - P (y i))
      rw [hS.QH, hS.QQ, ev_sub, Complex.sub_re] at h2
      rw [show (1 / 2 : ℂ) • P (y i) + (1 / 4 : ℂ) • P (y i) = ((3 / 4 : ℝ) : ℂ) • P (y i) by push_cast; module, ev_smul, Complex.re_ofReal_mul]; linarith
    · rw [if_neg h, add_zero]
      refine pair_spin hS (fun e => h (hy e)) ?_ φ
      rw [map_mul, Complex.conj_conj]
      calc conj (c i) * c k * (c i * conj (c k)) = (conj (c i) * c i) * (conj (c k) * c k) := by ring
        _ = 1 := by rw [hc, hc, one_mul]
  calc _ ≤ ∑ i : I, ∑ k : I, (1 / 4 + if i = k then (1 / 2 : ℝ) else 0) * (ev φ 1).re := sum_le_sum fun i _ => by
        rw [ev_sum, Complex.re_sum]; exact sum_le_sum fun k _ => b1 i k
    _ = _ := by
        simp only [← sum_mul, sum_add_distrib, sum_const, card_univ, hI, sum_ite_eq, mem_univ, if_true]; norm_num

include hc in
/-- **Six bonds with one common block.** -/
theorem star_abs (hI : Fintype.card I = 6) {x : Λ} (hx : ∀ i, y i ≠ x) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (φ : n → ℂ) :
    ∑ i, (ev φ (bd S a (c i) x (y i))).re ≤ (a + 7 / 2) * (ev φ 1).re := by
  classical
  have hJ := JJc hS hy hc
  have hK := KJ hS hy (c := c)
  have h12 := spin_sq hS hy hc hI
  have hH : (∑ i, c i • S (y i))ᴴ = ∑ i, conj (c i) • (S (y i))ᴴ := by rw [conjTranspose_sum]; exact sum_congr rfl fun i _ => conjTranspose_smul _ _
  have cA : Commute (S x) (∑ i, c i • S (y i)) := Commute.sum_right _ _ _ fun i _ => (hS.comm x (y i) (hx i).symm).smul_right _
  have cA' : Commute (S x)ᴴ (∑ i, c i • S (y i)) := Commute.sum_right _ _ _ fun i _ => (hS.commH (y i) x (hx i)).symm.smul_right _
  have cK : Commute (S x) (∑ i, s3 S (y i)) := Commute.sum_right _ _ _ fun i _ => (s3_comm hS (hx i)).1.symm
  have cK' : Commute (S x)ᴴ (∑ i, s3 S (y i)) := Commute.sum_right _ _ _ fun i _ => (s3_comm hS (hx i)).2.1.symm
  have KH : (∑ i, s3 S (y i))ᴴ = ∑ i, s3 S (y i) := by rw [conjTranspose_sum]; exact sum_congr rfl fun i _ => s3_H hS _
  have e0 : ∑ i, bd S a (c i) x (y i) = (S x)ᴴ * (∑ i, c i • S (y i)) + (∑ i, c i • S (y i))ᴴ * S x - ((4 * a : ℝ) : ℂ) • (s3 S x * ∑ i, s3 S (y i)) := by
    rw [hH, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, smul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by unfold bd; rw [mul_smul_comm, smul_mul_assoc]
  rw [← Complex.re_sum, ← ev_sum, e0]
  generalize ∑ i, c i • S (y i) = J at *
  generalize ∑ i, s3 S (y i) = K at *
  generalize hA : S x = A at *
  have a1 : A * Aᴴ * A = A := hA ▸ hS.SSS x
  have a2 : Aᴴ * A * Aᴴ = Aᴴ := hA ▸ hS.HSH x
  have a3 : A * A = 0 := hA ▸ hS.sq x
  have a4 : Aᴴ * Aᴴ = 0 := hA ▸ hS.sqH x
  have cJ : Commute A Jᴴ := by have := congrArg conjTranspose cA'.eq; rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at this; exact this.symm
  have cPJ : Commute (P x) J := by rw [← hS.anti x, hA]; exact (cA.mul_left cA').add_left (cA'.mul_left cA)
  have cPK : Commute (P x) K := by rw [← hS.anti x, hA]; exact (cK.mul_left cK').add_left (cK'.mul_left cK)
  have p3 : ∀ {X1 X2 X3 X1' X2' X3' Y1 Y2 Y1' Y2' : Matrix n n ℂ}, Commute Y1 X1' → Commute Y1 X2' → Commute Y1 X3' → Commute Y2 X1' → Commute Y2 X2' → Commute Y2 X3' →
      (X1 * Y1 + X2 * Y2 + X3) * (X1' * Y1' + X2' * Y2' + X3') = X1 * X1' * (Y1 * Y1') + X1 * X2' * (Y1 * Y2') + X1 * X3' * Y1 + (X2 * X1' * (Y2 * Y1') + X2 * X2' * (Y2 * Y2') + X2 * X3' * Y2)
        + (X3 * X1' * Y1' + X3 * X2' * Y2' + X3 * X3') := fun {X1 X2 X3 X1' X2' X3' Y1 Y2 Y1' Y2'} h1 h2 h3 h4 h5 h6 => by
    have t1 : X1 * Y1 * X3' = X1 * X3' * Y1 := by rw [mul_assoc, h3.eq, ← mul_assoc]
    have t2 : X2 * Y2 * X3' = X2 * X3' * Y2 := by rw [mul_assoc, h6.eq, ← mul_assoc]
    have t3 : X3 * (X1' * Y1') = X3 * X1' * Y1' := (mul_assoc _ _ _).symm
    have t4 : X3 * (X2' * Y2') = X3 * X2' * Y2' := (mul_assoc _ _ _).symm
    simp only [add_mul, mul_add]
    rw [h1.mul_mul_mul_comm, h2.mul_mul_mul_comm, h4.mul_mul_mul_comm, h5.mul_mul_mul_comm, t1, t2, t3, t4]
    abel
  -- the vectors of the two spin directions of the block `x`: `p = A φ`, `q = A A* φ`
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = a + 7 / 2 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = A * Aᴴ := ⟨_, rfl⟩
  have mH : mᴴ = m := by rw [hm, conjTranspose_mul, conjTranspose_conjTranspose]
  have mA : m * A = A := by rw [hm]; exact a1
  have Am : Aᴴ * m = Aᴴ := by rw [hm, ← mul_assoc]; exact a2
  have mm : m * m = m := by nth_rewrite 2 [hm]; rw [← mul_assoc, mA, ← hm]
  have mJ : Commute m J := by rw [hm]; exact cA.mul_left cA'
  have mJ' : Commute m Jᴴ := by rw [hm]; exact cJ.mul_left (by have := congrArg conjTranspose cA.eq; rw [conjTranspose_mul, conjTranspose_mul] at this; exact this.symm)
  have mK : Commute m K := by rw [hm]; exact cK.mul_left cK'
  obtain ⟨F1, hF1⟩ : ∃ F1, F1 = m * J + ((-(2 * a) : ℝ) : ℂ) • A * K + ((-β : ℝ) : ℂ) • A := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F2, F2 = A * Jᴴ + ((2 * a : ℝ) : ℂ) • m * K + ((-β : ℝ) : ℂ) • m := ⟨_, rfl⟩
  have F1H : F1ᴴ = m * Jᴴ + ((-(2 * a) : ℝ) : ℂ) • Aᴴ * K + ((-β : ℝ) : ℂ) • Aᴴ := by
    rw [hF1]
    simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_smul, mH, KH, RCLike.star_def, Complex.conj_ofReal]
    rw [mJ'.eq, mul_smul_comm, ← cK'.eq, smul_mul_assoc]
  have F2H : F2ᴴ = Aᴴ * J + ((2 * a : ℝ) : ℂ) • m * K + ((-β : ℝ) : ℂ) • m := by
    rw [hF2]
    simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_smul, conjTranspose_conjTranspose, mH, KH, RCLike.star_def, Complex.conj_ofReal]
    rw [← cA'.eq, mul_smul_comm, ← mK.eq, smul_mul_assoc]
  have G1 : F1ᴴ * F1 = m * (Jᴴ * J) + (((-(2 * a) : ℝ) : ℂ) • (A * (Jᴴ * K)) + ((-β : ℝ) : ℂ) • (A * Jᴴ)) + (((-(2 * a) : ℝ) : ℂ) • (Aᴴ * (K * J)) + ((4 * a ^ 2 : ℝ) : ℂ) • (Aᴴ * A * (K * K))
      + ((2 * a * β : ℝ) : ℂ) • (Aᴴ * A * K)) + (((-β : ℝ) : ℂ) • (Aᴴ * J) + ((2 * a * β : ℝ) : ℂ) • (Aᴴ * A * K) + ((β ^ 2 : ℝ) : ℂ) • (Aᴴ * A)) := by
    rw [F1H, hF1, p3 mJ'.symm (cJ.symm.smul_right _) (cJ.symm.smul_right _) mK.symm (cK.symm.smul_right _) (cK.symm.smul_right _)]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mm, mA, Am]
    push_cast; module
  have G2 : F2ᴴ * F2 = Aᴴ * A * (J * Jᴴ) + (((2 * a : ℝ) : ℂ) • (Aᴴ * (J * K)) + ((-β : ℝ) : ℂ) • (Aᴴ * J)) + (((2 * a : ℝ) : ℂ) • (A * (K * Jᴴ)) + ((4 * a ^ 2 : ℝ) : ℂ) • (m * (K * K))
      + ((-(2 * a * β) : ℝ) : ℂ) • (m * K)) + (((-β : ℝ) : ℂ) • (A * Jᴴ) + ((-(2 * a * β) : ℝ) : ℂ) • (m * K) + ((β ^ 2 : ℝ) : ℂ) • m) := by
    rw [F2H, hF2, p3 cA.symm (mJ.symm.smul_right _) (mJ.symm.smul_right _) cK.symm (mK.symm.smul_right _) (mK.symm.smul_right _)]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mm, mA, Am]
    push_cast; module
  have hK2 : J * K = K * J + J := by rw [hK]; abel
  have hK3 : K * Jᴴ = Jᴴ * K + Jᴴ := by
    have := congrArg conjTranspose hK2
    rwa [conjTranspose_mul, conjTranspose_add, conjTranspose_mul, KH] at this
  have hJ2 : Jᴴ * J = J * Jᴴ + (2 : ℂ) • K := by rw [hJ]; abel
  have Pm : P x = m + Aᴴ * A := by rw [← hS.anti x, hA, hm]
  -- the square that takes away the projection of the total spin
  obtain ⟨M0, hM0⟩ : ∃ M0, M0 = P x * K + (1 / 2 : ℂ) • (Aᴴ * A - m) := ⟨_, rfl⟩
  have PA1 : P x * (Aᴴ * A - m) = Aᴴ * A - m := by
    rw [mul_sub, hm, ← mul_assoc, ← mul_assoc, ← hA, hS.PlH, hS.Pl]
  have PA2 : (Aᴴ * A - m) * P x = Aᴴ * A - m := by
    rw [sub_mul, hm, mul_assoc, mul_assoc, ← hA, hS.PrH, hS.Pr]
  have PA3 : (Aᴴ * A - m) * (Aᴴ * A - m) = P x := by
    have e1 : Aᴴ * A * (Aᴴ * A) = Aᴴ * A := by rw [← mul_assoc, a2]
    have e2 : Aᴴ * A * m = 0 := by rw [hm, mul_assoc, ← mul_assoc A A, a3, zero_mul, mul_zero]
    have e3 : m * (Aᴴ * A) = 0 := by rw [hm, mul_assoc, ← mul_assoc Aᴴ Aᴴ, a4, zero_mul, mul_zero]
    rw [sub_mul, mul_sub, mul_sub, e1, e2, e3, mm, Pm]; abel
  have cσK : Commute (Aᴴ * A - m) K := (cK'.mul_left cK).sub_left mK
  have M0H : M0ᴴ = M0 := by
    rw [hM0, conjTranspose_add, conjTranspose_mul, KH, hS.PH, ← cPK.eq, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, mH]; congr 2; simp
  have G3 : M0ᴴ * M0 = P x * (K * K) + (Aᴴ * A - m) * K + (1 / 4 : ℂ) • P x := by
    have e1 : P x * K * (P x * K) = P x * (K * K) := by rw [cPK.symm.mul_mul_mul_comm, hS.PP]
    have e2 : P x * K * (Aᴴ * A - m) = (Aᴴ * A - m) * K := by rw [mul_assoc, ← cσK.eq, ← mul_assoc, PA1]
    have e3 : (Aᴴ * A - m) * (P x * K) = (Aᴴ * A - m) * K := by rw [← mul_assoc, PA2]
    rw [M0H, hM0]
    generalize Aᴴ * A - m = σ at *
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, e1, e2, e3, PA3, smul_smul]
    module
  have G4 : P x * (J * Jᴴ + K * K + K) * P x = P x * (J * Jᴴ) + P x * (K * K) + P x * K := by
    have cPJ' : Commute (P x) Jᴴ := by have := congrArg conjTranspose cPJ.eq; rw [conjTranspose_mul, conjTranspose_mul, hS.PH] at this; exact this.symm
    have c : Commute (J * Jᴴ + K * K + K) (P x) := (((cPJ.mul_right cPJ').add_right (cPK.mul_right cPK)).add_right cPK).symm
    rw [mul_assoc, c.eq, ← mul_assoc, hS.PP, mul_add, mul_add]
  have hs : s3 S x = (1 / 2 : ℂ) • (Aᴴ * A - m) := by unfold s3; rw [hA, hm]
  have key : F1ᴴ * F1 + F2ᴴ * F2 + ((1 - 4 * a ^ 2 : ℝ) : ℂ) • (M0ᴴ * M0)
      = ((-7 : ℝ) : ℂ) • (Aᴴ * J + Jᴴ * A - ((4 * a : ℝ) : ℂ) • (s3 S x * K)) + P x * (J * Jᴴ + K * K + K) * P x + ((7 * β - 12 : ℝ) : ℂ) • P x := by
    rw [G1, G2, G3, G4, hK2, hK3, hJ2, hs, ← cJ.eq, Pm, hβ]
    simp only [mul_add, add_mul, sub_mul, smul_add, smul_sub, mul_smul_comm, smul_mul_assoc, smul_smul]
    push_cast; module
  have q1 := ev_sq_nonneg φ F1
  have q2 := ev_sq_nonneg φ F2
  have q3 := ev_sq_nonneg φ M0
  have q4 := h12 (P x *ᵥ φ)
  rw [ev_sand, ev_sand, hS.PH, mul_one, hS.PP] at q4
  have q5 := ev_sq_nonneg φ (1 - P x)
  rw [hS.QH, hS.QQ, ev_sub, Complex.sub_re] at q5
  have q6 := congrArg (fun X => (ev φ X).re) key
  simp only [ev_add, ev_smul, Complex.add_re, Complex.re_ofReal_mul] at q6
  have q7 : 0 ≤ 1 - 4 * a ^ 2 := by nlinarith
  have q8 := mul_nonneg q7 q3
  have q9 : 0 ≤ β * ((ev φ 1).re - (ev φ (P x)).re) := mul_nonneg (by rw [hβ]; linarith) q5
  rw [hβ] at q6 q9
  linarith
end star
end spin

/-! ### The torus -/
section torus
open XYT (Bond Site tip nb nc nb_inj)
variable {L : ℕ} [NeZero L] {S P : Site 3 L → Matrix n n ℂ}

theorem bd_conj (hS : Spin S P) (a : ℝ) (c : ℂ) {u v : Site 3 L} (h : u ≠ v) : bd S a (conj c) v u = bd S a c u v := by
  unfold bd; rw [Complex.conj_conj, (s3_comm hS h).2.2.eq, add_comm]

/-- **All bonds**: weights `l_x + l_y`. -/
theorem star_torus (hS : Spin S P) (h3 : 3 ≤ L) (A : Bond 3 L → ℝ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (φ : n → ℂ) (l : Site 3 L → ℝ) (hl : ∀ x, 0 ≤ l x) :
    ∑ b : Bond 3 L, (l b.1 + l (tip b)) * (ev φ (bd S a (Complex.exp (Complex.I * A b)) b.1 (tip b))).re ≤ (a + 7 / 2) * (∑ x, l x) * (ev φ 1).re := by
  haveI : Fact (1 < L) := ⟨by omega⟩
  have hne : ∀ x (μ : Fin 3), x ≠ x + (Pi.single μ 1 : Site 3 L) := fun x μ h => by
    rw [left_eq_add] at h
    have := congrFun h μ
    rw [Pi.single_eq_same] at this; exact one_ne_zero this
  obtain ⟨F, hF⟩ : ∃ F : Site 3 L → Fin 3 → ℝ, ∀ x μ, F x μ = (ev φ (bd S a (Complex.exp (Complex.I * A (x, μ))) x (tip (x, μ)))).re := ⟨_, fun _ _ => rfl⟩
  have h1 : ∀ x, ∑ i, (ev φ (bd S a (nc A x i) x (nb x i))).re = ∑ μ, (F x μ + F (x - Pi.single μ 1) μ) := fun x => by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun μ _ => ?_
    rw [Fintype.sum_bool, hF, hF]
    have e : bd S a (conj (Complex.exp (Complex.I * A (x - Pi.single μ 1, μ)))) x (x - Pi.single μ 1) = bd S a (Complex.exp (Complex.I * A (x - Pi.single μ 1, μ))) (x - Pi.single μ 1) x :=
      bd_conj hS a _ (by have := hne (x - Pi.single μ 1) μ; rwa [sub_add_cancel] at this)
    simp only [nc, nb, if_true, Bool.false_eq_true, if_false, tip, sub_add_cancel, e]
  have h2 : ∀ μ : Fin 3, ∑ x, l (tip (x, μ)) * F x μ = ∑ x, l x * F (x - Pi.single μ 1) μ := fun μ => by
    refine Eq.trans (sum_congr rfl fun x _ => ?_)
      (Equiv.sum_comp (Equiv.addRight (Pi.single μ (1 : ZMod L) : Site 3 L)) fun x => l x * F (x - Pi.single μ 1) μ)
    show _ = l (x + Pi.single μ 1) * F (x + Pi.single μ 1 - Pi.single μ 1) μ
    rw [add_sub_cancel_right]; rfl
  have h4 : ∑ b : Bond 3 L, (l b.1 + l (tip b)) * (ev φ (bd S a (Complex.exp (Complex.I * A b)) b.1 (tip b))).re = ∑ x, l x * ∑ i, (ev φ (bd S a (nc A x i) x (nb x i))).re := by
    calc _ = ∑ x : Site 3 L, ∑ μ : Fin 3, (l x + l (tip (x, μ))) * F x μ := by
          rw [Fintype.sum_prod_type]; exact sum_congr rfl fun x _ => sum_congr rfl fun μ _ => by rw [hF]
      _ = ∑ μ : Fin 3, ∑ x : Site 3 L, (l x + l (tip (x, μ))) * F x μ := sum_comm
      _ = ∑ μ : Fin 3, ∑ x : Site 3 L, (l x * F x μ + l x * F (x - Pi.single μ 1) μ) := sum_congr rfl fun μ _ => by
          rw [sum_add_distrib, ← h2 μ, ← sum_add_distrib]; exact sum_congr rfl fun x _ => add_mul _ _ _
      _ = ∑ x : Site 3 L, ∑ μ : Fin 3, (l x * F x μ + l x * F (x - Pi.single μ 1) μ) := sum_comm
      _ = _ := sum_congr rfl fun x _ => by rw [h1, mul_sum]; exact sum_congr rfl fun μ _ => (mul_add _ _ _).symm
  rw [h4]
  calc _ ≤ ∑ x, l x * ((a + 7 / 2) * (ev φ 1).re) := sum_le_sum fun x _ => by
        refine mul_le_mul_of_nonneg_left (star_abs hS (nb_inj h3 x) (fun i => ?_) (by simp) (fun i => ?_) ha ha' φ) (hl x)
        · unfold nc
          have e : ∀ θ : ℝ, conj (Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ) = 1 := fun θ => by
            rw [← Complex.normSq_eq_conj_mul_self, XYT.exp_unit]; simp
          split_ifs
          · exact e _
          · rw [Complex.conj_conj, mul_comm]; exact e _
        · unfold nb
          intro h
          split_ifs at h
          · exact hne x i.1 h.symm
          · exact hne (x - Pi.single i.1 1) i.1 (by rw [sub_add_cancel]; exact h)
    _ = _ := by rw [← sum_mul]; ring
end torus
end EM
