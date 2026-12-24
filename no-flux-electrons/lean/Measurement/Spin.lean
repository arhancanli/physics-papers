/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Measurement.Cone

/-!
# The kernel spins and the generator of the measurement

`Spin S P`: matrices `S x` (lowering operators) that act as spin 1/2 on the range of the projection `P x` and as `0` outside, commuting for different `x`.
`Gen a S u = -¼ ∑_m ([L_m,[L_m*,u]] + [L_m*,[L_m,u]])`, `L_m = ∑_x a_mx S_x`; `Gen_gam`: the same with `Γ_yz = ∑_m conj(a_my) a_mz`.
`Lg`: the sum of the modes on the triples: `Lg_u, Lg_v, Lg_z`; `Lg_tan`: it is tangent to the cone.
`Gen_S`: `Gen S_x = -½ Γ_xx S_x`.  `Gen_comm`: `Gen` commutes with the multiplication by operators that commute with all `S_x`.  `Gen_loc`: only the points of the support count.
-/

open Matrix Finset Filter Topology
open scoped ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace EM
open EF

variable {n Λ U : Type} [Fintype n] [DecidableEq n] [Fintype Λ] [Fintype U]

/-- Spin 1/2 on the range of `P x`. -/
structure Spin (S P : Λ → Matrix n n ℂ) : Prop where
  anti : ∀ x, S x * (S x)ᴴ + (S x)ᴴ * S x = P x
  sq : ∀ x, S x * S x = 0
  Pl : ∀ x, P x * S x = S x
  Pr : ∀ x, S x * P x = S x
  comm : ∀ x y, x ≠ y → Commute (S x) (S y)
  commH : ∀ x y, x ≠ y → Commute (S x) (S y)ᴴ

/-- `[A,[B,X]]`. -/
def dc (A B X : Matrix n n ℂ) : Matrix n n ℂ := A * (B * X - X * B) - (B * X - X * B) * A
theorem dc_z {A B X : Matrix n n ℂ} (h : Commute B X) : dc A B X = 0 := by unfold dc; rw [h.eq, sub_self, mul_zero, zero_mul, sub_zero]
theorem dc_z' {A B X : Matrix n n ℂ} (h : Commute A B) (h' : Commute A X) : dc A B X = 0 := by
  unfold dc; rw [sub_eq_zero]; exact ((h.mul_right h').sub_right (h'.mul_right h)).eq
theorem dc_sumA {ι : Type} (s : Finset ι) (c : ι → ℂ) (A : ι → Matrix n n ℂ) (B X : Matrix n n ℂ) : dc (∑ i ∈ s, c i • A i) B X = ∑ i ∈ s, c i • dc (A i) B X := by
  unfold dc
  rw [Finset.sum_mul, Finset.mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [smul_mul_assoc, mul_smul_comm, smul_sub]
theorem dc_sumB {ι : Type} (s : Finset ι) (c : ι → ℂ) (A : Matrix n n ℂ) (B : ι → Matrix n n ℂ) (X : Matrix n n ℂ) : dc A (∑ i ∈ s, c i • B i) X = ∑ i ∈ s, c i • dc A (B i) X := by
  unfold dc
  have h : (∑ i ∈ s, c i • B i) * X - X * (∑ i ∈ s, c i • B i) = ∑ i ∈ s, c i • (B i * X - X * B i) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [smul_mul_assoc, mul_smul_comm, smul_sub]
  rw [h, Finset.sum_mul, Finset.mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [smul_mul_assoc, mul_smul_comm, smul_sub]
theorem dc_H (A B X : Matrix n n ℂ) : (dc A B X)ᴴ = dc Aᴴ Bᴴ Xᴴ := by unfold dc; simp only [conjTranspose_sub, conjTranspose_mul]; noncomm_ring

/-- `X ↦ [A,[B,X]]` as a map. -/
def dcL (A B : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ where
  toFun := dc A B
  map_add' X X' := by unfold dc; noncomm_ring
  map_smul' c X := by simp only [dc, RingHom.id_apply, mul_smul_comm, smul_mul_assoc, ← smul_sub]
  cont := by
    have h : Continuous fun X : Matrix n n ℂ => B * X - X * B := (continuous_const.mul continuous_id).sub (continuous_id.mul continuous_const)
    exact (continuous_const.mul h).sub (h.mul continuous_const)

variable (a t : U → Λ → ℂ) (S : Λ → Matrix n n ℂ)
/-- `L_m = ∑_x a_mx S_x`. -/
def Lo (m : U) : Matrix n n ℂ := ∑ x, a m x • S x
theorem Lo_H (m : U) : (Lo a S m)ᴴ = ∑ x, conj (a m x) • (S x)ᴴ := by unfold Lo; rw [conjTranspose_sum]; exact sum_congr rfl fun x _ => conjTranspose_smul _ _
/-- The generator on operators. -/
def Gen : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := (-(1 / 4) : ℝ) • ∑ m, (dcL (Lo a S m) (Lo a S m)ᴴ + dcL (Lo a S m)ᴴ (Lo a S m))
/-- `Γ_yz = ∑_m conj (a_my) a_mz`. -/
def Gam (y z : Λ) : ℂ := ∑ m, conj (a m y) * a m z

theorem Gen_ap (X : Matrix n n ℂ) : Gen a S X = (-(1 / 4) : ℝ) • ∑ m, (dc (Lo a S m) (Lo a S m)ᴴ X + dc (Lo a S m)ᴴ (Lo a S m) X) := by
  unfold Gen; rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply]; rfl
theorem Gen_gam (X : Matrix n n ℂ) : Gen a S X = (-(1 / 4) : ℝ) • ∑ y, ∑ z, Gam a y z • (dc (S z) (S y)ᴴ X + dc (S y)ᴴ (S z) X) := by
  rw [Gen_ap]; congr 1
  have h : ∀ m, dc (Lo a S m) (Lo a S m)ᴴ X + dc (Lo a S m)ᴴ (Lo a S m) X = ∑ y, ∑ z, (conj (a m y) * a m z) • (dc (S z) (S y)ᴴ X + dc (S y)ᴴ (S z) X) := fun m => by
    have e1 : dc (Lo a S m) (Lo a S m)ᴴ X = ∑ y, ∑ z, (conj (a m y) * a m z) • dc (S z) (S y)ᴴ X := by
      rw [Lo_H, dc_sumB]
      refine sum_congr rfl fun y _ => ?_
      unfold Lo; rw [dc_sumA, smul_sum]; exact sum_congr rfl fun z _ => by rw [smul_smul]
    have e2 : dc (Lo a S m)ᴴ (Lo a S m) X = ∑ y, ∑ z, (conj (a m y) * a m z) • dc (S y)ᴴ (S z) X := by
      rw [Lo_H, dc_sumA]
      refine sum_congr rfl fun y _ => ?_
      unfold Lo; rw [dc_sumB, smul_sum]; exact sum_congr rfl fun z _ => by rw [smul_smul]
    rw [e1, e2, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_add_distrib]; exact sum_congr rfl fun z _ => by rw [smul_add]
  rw [sum_congr rfl fun m _ => h m, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun z _ => by rw [← sum_smul]; rfl

theorem Gen_one : Gen a S 1 = 0 := by
  rw [Gen_ap, sum_eq_zero fun m _ => by rw [dc_z (Commute.one_right _), dc_z (Commute.one_right _), add_zero], smul_zero]
theorem Gen_H (X : Matrix n n ℂ) : Gen a S Xᴴ = (Gen a S X)ᴴ := by
  rw [Gen_ap, Gen_ap, rsm, rsm, conjTranspose_smul, conjTranspose_sum, RCLike.star_def, Complex.conj_ofReal]; congr 1
  refine sum_congr rfl fun m _ => ?_
  rw [conjTranspose_add, dc_H, dc_H, conjTranspose_conjTranspose, add_comm]

variable {S} {P : Λ → Matrix n n ℂ}
/-- Multiplication by an operator that commutes with all spins. -/
theorem Gen_mulL {R : Matrix n n ℂ} (h : ∀ x, Commute R (S x)) (h' : ∀ x, Commute R (S x)ᴴ) (X : Matrix n n ℂ) : Gen a S (R * X) = R * Gen a S X := by
  have k : ∀ {A B : Matrix n n ℂ}, Commute R A → Commute R B → dc A B (R * X) = R * dc A B X := fun {A B} ha hb => by
    have e1 : B * (R * X) - R * X * B = R * (B * X - X * B) := by rw [← mul_assoc, ← hb.eq, mul_sub]; simp only [mul_assoc]
    have e2 : A * (R * (B * X - X * B)) = R * (A * (B * X - X * B)) := by rw [← mul_assoc, ← ha.eq, mul_assoc]
    unfold dc
    rw [e1, e2, mul_assoc R (B * X - X * B) A, ← mul_sub]
  rw [Gen_gam, Gen_gam, mul_smul_comm, Finset.mul_sum]; congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun z _ => by rw [k (h z) (h' y), k (h' y) (h z), mul_smul_comm, mul_add]
theorem Gen_mulR {R : Matrix n n ℂ} (hR : Rᴴ = R) (h : ∀ x, Commute R (S x)) (h' : ∀ x, Commute R (S x)ᴴ) (X : Matrix n n ℂ) : Gen a S (X * R) = Gen a S X * R := by
  have e : X * R = (R * Xᴴ)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose, hR]
  rw [e, Gen_H, Gen_mulL a h h', conjTranspose_mul, Gen_H, conjTranspose_conjTranspose, hR]

namespace Spin
variable (hS : Spin S P)
include hS
theorem PH (x : Λ) : (P x)ᴴ = P x := by
  rw [← hS.anti x, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
theorem sqH (x : Λ) : (S x)ᴴ * (S x)ᴴ = 0 := by rw [← conjTranspose_mul, hS.sq, conjTranspose_zero]
theorem PlH (x : Λ) : P x * (S x)ᴴ = (S x)ᴴ := by have h := congrArg conjTranspose (hS.Pr x); rwa [conjTranspose_mul, hS.PH] at h
theorem PrH (x : Λ) : (S x)ᴴ * P x = (S x)ᴴ := by have h := congrArg conjTranspose (hS.Pl x); rwa [conjTranspose_mul, hS.PH] at h
theorem SSS (x : Λ) : S x * (S x)ᴴ * S x = S x := by
  have h := hS.Pl x
  rw [← hS.anti x, add_mul, mul_assoc ((S x)ᴴ), hS.sq, mul_zero, add_zero] at h; exact h
theorem HSH (x : Λ) : (S x)ᴴ * S x * (S x)ᴴ = (S x)ᴴ := by
  have h := congrArg conjTranspose (hS.SSS x)
  rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← mul_assoc] at h
theorem PP (x : Λ) : P x * P x = P x := by
  have h : P x * (S x * (S x)ᴴ + (S x)ᴴ * S x) = S x * (S x)ᴴ + (S x)ᴴ * S x := by rw [mul_add, ← mul_assoc, ← mul_assoc, hS.Pl, hS.PlH]
  rwa [hS.anti] at h
theorem commHH {x y : Λ} (h : x ≠ y) : Commute (S x)ᴴ (S y)ᴴ := by
  have h1 := congrArg conjTranspose (hS.comm y x h.symm).eq
  rw [conjTranspose_mul, conjTranspose_mul] at h1; exact h1
theorem PS (x y : Λ) : Commute (P x) (S y) := by
  by_cases h : x = y
  · subst h; show _ = _; rw [hS.Pl, hS.Pr]
  · rw [← hS.anti x]
    exact ((hS.comm x y h).mul_left (hS.commH y x (Ne.symm h)).symm).add_left ((hS.commH y x (Ne.symm h)).symm.mul_left (hS.comm x y h))
theorem PSH (x y : Λ) : Commute (P x) (S y)ᴴ := by
  have h := congrArg conjTranspose (hS.PS x y).eq
  rw [conjTranspose_mul, conjTranspose_mul, hS.PH] at h; exact h.symm
theorem QS (x y : Λ) : Commute (1 - P x) (S y) := (Commute.one_left _).sub_left (hS.PS x y)
theorem QSH (x y : Λ) : Commute (1 - P x) (S y)ᴴ := (Commute.one_left _).sub_left (hS.PSH x y)
theorem QH (x : Λ) : (1 - P x)ᴴ = 1 - P x := by rw [conjTranspose_sub, conjTranspose_one, hS.PH]
theorem QQ (x : Λ) : (1 - P x) * (1 - P x) = 1 - P x := by rw [mul_sub, mul_one, sub_mul, one_mul, hS.PP, sub_self, sub_zero]
theorem Q0 (x : Λ) : (1 - P x) * S x = 0 := by rw [sub_mul, one_mul, hS.Pl, sub_self]
theorem Q0H (x : Λ) : (1 - P x) * (S x)ᴴ = 0 := by rw [sub_mul, one_mul, hS.PlH, sub_self]
theorem Q1 (x : Λ) : S x * (1 - P x) = 0 := by rw [mul_sub, mul_one, hS.Pr, sub_self]
theorem Q1H (x : Λ) : (S x)ᴴ * (1 - P x) = 0 := by rw [mul_sub, mul_one, hS.PrH, sub_self]

theorem Gen_Q (x : Λ) : Gen a S (1 - P x) = 0 := by
  have h := Gen_mulL a (hS.QS x) (hS.QSH x) 1
  rwa [mul_one, Gen_one, mul_zero] at h

/-- `[S,[S*,S]] = -2 S`... with the sign of `Gen`. -/
theorem dc_one (x : Λ) : dc (S x) (S x)ᴴ (S x) = (2 : ℂ) • S x := by
  unfold dc
  have h : S x * ((S x)ᴴ * S x - S x * (S x)ᴴ) - ((S x)ᴴ * S x - S x * (S x)ᴴ) * S x
      = S x * (S x)ᴴ * S x - S x * S x * (S x)ᴴ - (S x)ᴴ * (S x * S x) + S x * (S x)ᴴ * S x := by noncomm_ring
  rw [h, hS.sq, hS.SSS, mul_zero, zero_mul]; module

/-- **The measurement damps `S_x`** at the rate `Γ_xx / 2`. -/
theorem Gen_S (x : Λ) : Gen a S (S x) = (-((Gam a x x).re / 2) : ℝ) • S x := by
  classical
  have hr : Gam a x x = ((Gam a x x).re : ℂ) := by
    unfold Gam; rw [Complex.re_sum, Complex.ofReal_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  have h : ∀ y z, Gam a y z • (dc (S z) (S y)ᴴ (S x) + dc (S y)ᴴ (S z) (S x)) = if y = x then (if z = x then (Gam a x x * 2) • S x else 0) else 0 := fun y z => by
    have h1 : dc (S y)ᴴ (S z) (S x) = 0 := by
      by_cases hz : z = x
      · subst hz; exact dc_z (Commute.refl _)
      · exact dc_z (hS.comm z x hz)
    rw [h1, add_zero]
    by_cases hy : y = x
    · subst hy; rw [if_pos rfl]
      by_cases hz : z = y
      · subst hz; rw [if_pos rfl, hS.dc_one, smul_smul]
      · rw [if_neg hz, dc_z' (hS.commH z y hz) (hS.comm z y hz), smul_zero]
    · rw [if_neg hy, dc_z (hS.commH x y (Ne.symm hy)).symm, smul_zero]
  have h2 : ∑ y, ∑ z, Gam a y z • (dc (S z) (S y)ᴴ (S x) + dc (S y)ᴴ (S z) (S x)) = (Gam a x x * 2) • S x := by
    rw [sum_congr rfl fun y _ => sum_congr rfl fun z _ => h y z, sum_eq_single x (fun y _ hy => sum_eq_zero fun z _ => if_neg hy) (by simp)]
    rw [sum_eq_single x (fun z _ hz => by rw [if_pos rfl, if_neg hz]) (by simp), if_pos rfl, if_pos rfl]
  rw [Gen_gam, h2]
  rw [rsm, rsm, smul_smul]; congr 1
  rw [hr]; push_cast; rw [Complex.ofReal_re]; ring
end Spin

/-! ### The modes on the triples -/
variable (S) (Z : Matrix Λ Λ ℂ)
def Y1 (m : U) : Matrix n n ℂ := (1 / 2 : ℂ) • (Lo a S m + (Lo a S m)ᴴ)
def Y2 (m : U) : Matrix n n ℂ := (-(Complex.I / 2)) • (Lo a S m - (Lo a S m)ᴴ)
theorem Y1_H (m : U) : (Y1 a S m)ᴴ = Y1 a S m := by
  unfold Y1; rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]; congr 1; simp
theorem Y2_H (m : U) : (Y2 a S m)ᴴ = Y2 a S m := by
  unfold Y2; rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, ← neg_sub, smul_neg, ← neg_smul]; congr 1
  simp [neg_div]
/-- **The generator on the triples.** -/
def Lg : Tr n Λ →L[ℝ] Tr n Λ := ∑ m, (mode Z (Y1 a S m) (t m) + mode Z (Y2 a S m) (Complex.I • t m))

theorem Lg_tan {Z : Matrix Λ Λ ℂ} (hZ : Z.PosSemidef) : Tan (Cone (n := n) Z) (Lg a t S Z) :=
  Tan.sum (Cone_mid Z) _ fun m => (mode_tan (t m) (Y1_H a S m) hZ).add (Cone_mid Z) (mode_tan (Complex.I • t m) (Y2_H a S m) hZ)

theorem mode_u (Y : Matrix n n ℂ) (t : Λ → ℂ) (w : Tr n Λ) : (mode Z Y t w).1
    = Y * w.1 * Y - (1 / 2 : ℂ) • (Y * Y * w.1 + w.1 * (Y * Y)) + ∑ x, (2 * conj (t x)) • (w.2.1 x * Y + Y * w.2.1 x) + w.2.2 • ((ev t Z).re • (1 : Matrix n n ℂ)) := by
  show Y * w.1 * Y - (1 / 2 : ℝ) • (Y * Y * w.1 * 1 + 1 * w.1 * (Y * Y)) + (2 : ℝ) • (∑ x, conj (t x) • (1 * w.2.1 x * Y) + ∑ x, conj (t x) • (Y * w.2.1 x * 1)) + _ = _
  have h : (2 : ℝ) • (∑ x, conj (t x) • (1 * w.2.1 x * Y) + ∑ x, conj (t x) • (Y * w.2.1 x * 1)) = ∑ x, (2 * conj (t x)) • (w.2.1 x * Y + Y * w.2.1 x) := by
    rw [← sum_add_distrib, smul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [one_mul, mul_one, ← smul_add, rsm, smul_smul]; congr 2
  rw [h, mul_one, one_mul, rsm (1 / 2)]
  congr 3; congr 1; push_cast; rfl
theorem mode_v (Y : Matrix n n ℂ) (t : Λ → ℂ) (w : Tr n Λ) (x : Λ) : (mode Z Y t w).2.1 x
    = Y * w.2.1 x * Y - (1 / 2 : ℂ) • (Y * Y * w.2.1 x + w.2.1 x * (Y * Y)) + w.2.2 • ((2 * (Z *ᵥ t) x) • Y) := by
  show Y * w.2.1 x * Y - (1 / 2 : ℝ) • (Y * Y * w.2.1 x * 1 + 1 * w.2.1 x * (Y * Y)) + (2 : ℝ) • ((0 : Matrix n n ℂ) + 0) + w.2.2 • ((Z *ᵥ t) x • ((2 : ℝ) • Y)) = _
  have h : (Z *ᵥ t) x • ((2 : ℝ) • Y) = (2 * (Z *ᵥ t) x) • Y := by rw [rsm, smul_smul]; congr 1; push_cast; ring
  rw [h, mul_one, one_mul, add_zero, smul_zero, add_zero, rsm (1 / 2)]
  congr 3; push_cast; rfl
theorem mode_z (Y : Matrix n n ℂ) (t : Λ → ℂ) (w : Tr n Λ) : (mode Z Y t w).2.2 = 0 := by
  show ((0 : ℝ) - (1 / 2) * (0 + 0) + 2 * (0 + 0)) + w.2.2 * 0 = 0
  ring

theorem two_quad (L X : Matrix n n ℂ) : (((1 / 2 : ℂ) • (L + Lᴴ)) * X * ((1 / 2 : ℂ) • (L + Lᴴ)) - (1 / 2 : ℂ) • (((1 / 2 : ℂ) • (L + Lᴴ)) * ((1 / 2 : ℂ) • (L + Lᴴ)) * X + X * (((1 / 2 : ℂ) • (L + Lᴴ)) * ((1 / 2 : ℂ) • (L + Lᴴ)))))
    + (((-(Complex.I / 2)) • (L - Lᴴ)) * X * ((-(Complex.I / 2)) • (L - Lᴴ)) - (1 / 2 : ℂ) • (((-(Complex.I / 2)) • (L - Lᴴ)) * ((-(Complex.I / 2)) • (L - Lᴴ)) * X + X * (((-(Complex.I / 2)) • (L - Lᴴ)) * ((-(Complex.I / 2)) • (L - Lᴴ)))))
    = (-(1 / 4) : ℝ) • (dc L Lᴴ X + dc Lᴴ L X) := by
  have hi : (-(Complex.I / 2)) * (-(Complex.I / 2)) = -(1 / 4) := by linear_combination (1 / 4) * Complex.I_mul_I
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← smul_add]
  rw [hi, rsm]
  unfold dc
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
  push_cast
  module

/-- Biorthogonal modes. -/
def Bi (a t : U → Λ → ℂ) : Prop := ∀ y z, y ≠ z → ∑ m, t m y * a m z = 0
variable {a t}
theorem Lg_u (hb : Bi a t) (hb' : ∀ x, ∑ m, t m x * a m x = 1 / 2) (w : Tr n Λ) :
    (Lg a t S Z w).1 = Gen a S w.1 + ∑ x, (w.2.1 x * (S x)ᴴ + (S x)ᴴ * w.2.1 x) + w.2.2 • ((2 * ∑ m, (ev (t m) Z).re) • (1 : Matrix n n ℂ)) := by
  classical
  have h1 : (Lg a t S Z w).1 = ∑ m, ((mode Z (Y1 a S m) (t m) w).1 + (mode Z (Y2 a S m) (Complex.I • t m) w).1) := by
    unfold Lg; rw [ContinuousLinearMap.sum_apply, Prod.fst_sum]; rfl
  have h2 : ∀ m, (ev (Complex.I • t m) Z).re = (ev (t m) Z).re := fun m => by
    have : ev (Complex.I • t m) Z = (conj Complex.I * Complex.I) * ev (t m) Z := by
      unfold ev; rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, RCLike.star_def, mul_assoc]
    rw [this, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have h3 : ∀ m, (mode Z (Y1 a S m) (t m) w).1 + (mode Z (Y2 a S m) (Complex.I • t m) w).1
      = (-(1 / 4) : ℝ) • (dc (Lo a S m) (Lo a S m)ᴴ w.1 + dc (Lo a S m)ᴴ (Lo a S m) w.1)
        + ∑ x, ∑ y, (2 * conj (t m x * a m y)) • (w.2.1 x * (S y)ᴴ + (S y)ᴴ * w.2.1 x) + w.2.2 • ((2 * (ev (t m) Z).re) • (1 : Matrix n n ℂ)) := fun m => by
    rw [mode_u, mode_u, h2, ← two_quad]
    have e1 : ∑ x, (2 * conj (t m x)) • (w.2.1 x * Y1 a S m + Y1 a S m * w.2.1 x) + ∑ x, (2 * conj ((Complex.I • t m) x)) • (w.2.1 x * Y2 a S m + Y2 a S m * w.2.1 x)
        = ∑ x, ∑ y, (2 * conj (t m x * a m y)) • (w.2.1 x * (S y)ᴴ + (S y)ᴴ * w.2.1 x) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      have e2 : ∑ y, (2 * conj (t m x * a m y)) • (w.2.1 x * (S y)ᴴ + (S y)ᴴ * w.2.1 x) = (2 * conj (t m x)) • (w.2.1 x * (Lo a S m)ᴴ + (Lo a S m)ᴴ * w.2.1 x) := by
        rw [Lo_H, Finset.mul_sum, Finset.sum_mul, ← sum_add_distrib, smul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [mul_smul_comm, smul_mul_assoc, ← smul_add, smul_smul, map_mul, mul_assoc]
      rw [e2, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_I]
      unfold Y1 Y2
      simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_smul, smul_add, smul_sub]
      have hi : 2 * (-Complex.I * conj (t m x)) * -(Complex.I / 2) = -conj (t m x) := by linear_combination (conj (t m x)) * Complex.I_mul_I
      rw [hi]; module
    rw [← e1]; unfold Y1 Y2; simp only [rsm]; push_cast; module
  rw [h1, sum_congr rfl fun m _ => h3 m, sum_add_distrib, sum_add_distrib]
  congr 1
  · congr 1
    · rw [Gen_ap, smul_sum]
    · rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      have e : ∀ y, ∑ m, (2 * conj (t m x * a m y)) • (w.2.1 x * (S y)ᴴ + (S y)ᴴ * w.2.1 x) = if y = x then (w.2.1 x * (S x)ᴴ + (S x)ᴴ * w.2.1 x) else 0 := fun y => by
        rw [← sum_smul, ← mul_sum, ← map_sum]
        split_ifs with h
        · subst h; rw [hb', show (2 : ℂ) * conj (1 / 2) = 1 by rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]; push_cast; ring, one_smul]
        · rw [hb x y (Ne.symm h)]; simp
      rw [sum_congr rfl fun y _ => e y, sum_ite_eq', if_pos (mem_univ _)]
  · rw [← smul_sum, ← sum_smul, ← mul_sum]
theorem Lg_v (hb : Bi a t) (hb' : ∀ x, ∑ m, t m x * a m x = 1 / 2) (w : Tr n Λ) (x : Λ) :
    (Lg a t S Z w).2.1 x = Gen a S (w.2.1 x) + w.2.2 • ∑ y, Z x y • S y := by
  classical
  have h1 : (Lg a t S Z w).2.1 x = ∑ m, ((mode Z (Y1 a S m) (t m) w).2.1 x + (mode Z (Y2 a S m) (Complex.I • t m) w).2.1 x) := by
    unfold Lg; rw [ContinuousLinearMap.sum_apply, Prod.snd_sum, Prod.fst_sum, Finset.sum_apply]; rfl
  have h3 : ∀ m, (mode Z (Y1 a S m) (t m) w).2.1 x + (mode Z (Y2 a S m) (Complex.I • t m) w).2.1 x
      = (-(1 / 4) : ℝ) • (dc (Lo a S m) (Lo a S m)ᴴ (w.2.1 x) + dc (Lo a S m)ᴴ (Lo a S m) (w.2.1 x)) + w.2.2 • ((2 * (Z *ᵥ t m) x) • Lo a S m) := fun m => by
    rw [mode_v, mode_v, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have e1 : (2 * (Z *ᵥ t m) x) • Y1 a S m + (2 * (Complex.I * (Z *ᵥ t m) x)) • Y2 a S m = (2 * (Z *ᵥ t m) x) • Lo a S m := by
      unfold Y1 Y2
      have hi : 2 * (Complex.I * (Z *ᵥ t m) x) * -(Complex.I / 2) = (Z *ᵥ t m) x := by linear_combination (-(Z *ᵥ t m) x) * Complex.I_mul_I
      rw [smul_smul, smul_smul, hi]; module
    rw [add_add_add_comm, ← smul_add, e1]; congr 1; exact two_quad _ _
  rw [h1, sum_congr rfl fun m _ => h3 m, sum_add_distrib]
  congr 1
  · rw [Gen_ap, smul_sum]
  · rw [← smul_sum]; congr 1
    have e : ∀ m, (2 * (Z *ᵥ t m) x) • Lo a S m = ∑ y, ∑ x', (2 * Z x x' * (t m x' * a m y)) • S y := fun m => by
      unfold Lo; rw [smul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [smul_smul, ← sum_smul]; congr 1
      rw [mulVec, dotProduct, mul_sum, sum_mul]; exact sum_congr rfl fun x' _ => by ring
    rw [sum_congr rfl fun m _ => e m, sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp only [← sum_smul]
    congr 1
    rw [sum_comm, sum_eq_single y]
    · rw [← mul_sum, hb']; ring
    · intro x' _ hx; rw [← mul_sum, hb x' y hx, mul_zero]
    · simp
theorem Lg_z (w : Tr n Λ) : (Lg a t S Z w).2.2 = 0 := by
  have h1 : (Lg a t S Z w).2.2 = ∑ m, ((mode Z (Y1 a S m) (t m) w).2.2 + (mode Z (Y2 a S m) (Complex.I • t m) w).2.2) := by
    unfold Lg; rw [ContinuousLinearMap.sum_apply, Prod.snd_sum, Prod.snd_sum]; rfl
  rw [h1]; exact sum_eq_zero fun m _ => by rw [mode_z, mode_z, add_zero]
end EM
