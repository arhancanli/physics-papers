/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Measurement.Errors
import Measurement.Star

/-!
# The energy that the measurement destroys: the pieces

`Lc S Z X`: `X` commutes with the spins outside `Z`.  `Gen_loc`: `‖Gen X‖ ≤ 2 |Z| ∑_{x ∈ Z} γ_x ‖X‖`.
`rate_off`: a term with a rare projection `Q` on one side; `rate_two`: on both sides; `rate_loc`: any local term.
`Gen_two`: product of operators of two blocks between which `Γ` vanishes; `Gen_mag`: the magnet of the pairs, `Gen h_b = (γ_x + γ_y) (J₀/4) (star operator)`.
-/

open Matrix Finset
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace EM
open EF

variable {n Λ U : Type} [Fintype n] [DecidableEq n] [Fintype Λ] [Fintype U] {a t : U → Λ → ℂ} {S P : Λ → Matrix n n ℂ}

/-- `X` commutes with the spins outside `Z`. -/
def Lc (S : Λ → Matrix n n ℂ) (Z : Finset Λ) (X : Matrix n n ℂ) : Prop := ∀ x, x ∉ Z → Commute X (S x) ∧ Commute X (S x)ᴴ
/-- `∑_{x ∈ Z} γ_x`. -/
def gz (a : U → Λ → ℂ) (Z : Finset Λ) : ℝ := ∑ x ∈ Z, (Gam a x x).re

omit [Fintype Λ] in
theorem Gam_sq (a : U → Λ → ℂ) (x : Λ) : (Gam a x x).re = ∑ m, ‖a m x‖ ^ 2 := by
  unfold Gam; rw [Complex.re_sum]
  exact sum_congr rfl fun m _ => by rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
omit [Fintype Λ] in
theorem Gam_nonneg (a : U → Λ → ℂ) (x : Λ) : 0 ≤ (Gam a x x).re := by rw [Gam_sq]; positivity
omit [Fintype Λ] in
theorem gz_nonneg (a : U → Λ → ℂ) (Z : Finset Λ) : 0 ≤ gz a Z := sum_nonneg fun x _ => Gam_nonneg a x
omit [Fintype Λ] in
theorem Gam_le (a : U → Λ → ℂ) (y z : Λ) : ‖Gam a y z‖ ≤ ((Gam a y y).re + (Gam a z z).re) / 2 := by
  rw [Gam_sq, Gam_sq, ← sum_add_distrib, sum_div]
  unfold Gam
  refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
  rw [norm_mul, RCLike.norm_conj]; nlinarith [sq_nonneg (‖a m y‖ - ‖a m z‖)]

omit [DecidableEq n] in
theorem dc_norm [DecidableEq n] {A B : Matrix n n ℂ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (X : Matrix n n ℂ) : ‖dc A B X‖ ≤ 4 * ‖X‖ := by
  have h1 : ‖B * X - X * B‖ ≤ 2 * ‖X‖ := by
    refine (norm_sub_le _ _).trans ?_
    have := (norm_mul_le B X).trans (mul_le_of_le_one_left (norm_nonneg X) hB)
    have := (norm_mul_le X B).trans (mul_le_of_le_one_right (norm_nonneg X) hB)
    linarith
  unfold dc
  refine (norm_sub_le _ _).trans ?_
  have := (norm_mul_le A (B * X - X * B)).trans (mul_le_of_le_one_left (norm_nonneg _) hA)
  have := (norm_mul_le (B * X - X * B) A).trans (mul_le_of_le_one_right (norm_nonneg _) hA)
  linarith

/-- Outside the support nothing happens. -/
theorem dc_out (hS : Spin S P) {Z : Finset Λ} {X : Matrix n n ℂ} (h : Lc S Z X) {y z : Λ} (hyz : y ∉ Z ∨ z ∉ Z) : dc (S z) (S y)ᴴ X + dc (S y)ᴴ (S z) X = 0 := by
  by_cases e : y = z
  · subst e
    have hy : y ∉ Z := by rcases hyz with h | h <;> exact h
    rw [dc_z (h y hy).2.symm, dc_z (h y hy).1.symm, add_zero]
  · rcases hyz with hy | hz
    · rw [dc_z (h y hy).2.symm, dc_z' (hS.commH z y (Ne.symm e)).symm (h y hy).2.symm, add_zero]
    · rw [dc_z' (hS.commH z y (Ne.symm e)) (h z hz).1.symm, dc_z (h z hz).1.symm, add_zero]

/-- **The generator on a local operator.** -/
theorem Gen_loc (hS : Spin S P) {Z : Finset Λ} {X : Matrix n n ℂ} (h : Lc S Z X) : ‖Gen a S X‖ ≤ 2 * Z.card * gz a Z * ‖X‖ := by
  classical
  have h1 : ∑ y, ∑ z, Gam a y z • (dc (S z) (S y)ᴴ X + dc (S y)ᴴ (S z) X) = ∑ y ∈ Z, ∑ z ∈ Z, Gam a y z • (dc (S z) (S y)ᴴ X + dc (S y)ᴴ (S z) X) := by
    rw [← sum_subset (subset_univ Z) fun y _ hy => sum_eq_zero fun z _ => by rw [dc_out hS h (Or.inl hy), smul_zero]]
    exact sum_congr rfl fun y _ => (sum_subset (subset_univ Z) fun z _ hz => by rw [dc_out hS h (Or.inr hz), smul_zero]).symm
  have h2 : ∀ y z, ‖Gam a y z • (dc (S z) (S y)ᴴ X + dc (S y)ᴴ (S z) X)‖ ≤ ((Gam a y y).re + (Gam a z z).re) * (4 * ‖X‖) := fun y z => by
    rw [norm_smul]
    have k1 := dc_norm (hS.norm_S z) (hS.norm_SH y) X
    have k2 := dc_norm (hS.norm_SH y) (hS.norm_S z) X
    have k3 := norm_add_le (dc (S z) (S y)ᴴ X) (dc (S y)ᴴ (S z) X)
    calc _ ≤ ((Gam a y y).re + (Gam a z z).re) / 2 * (8 * ‖X‖) := mul_le_mul (Gam_le a y z) (by linarith) (norm_nonneg _) (by linarith [Gam_nonneg a y, Gam_nonneg a z])
      _ = _ := by ring
  have h3 : ‖∑ y ∈ Z, ∑ z ∈ Z, Gam a y z • (dc (S z) (S y)ᴴ X + dc (S y)ᴴ (S z) X)‖ ≤ 2 * Z.card * gz a Z * (4 * ‖X‖) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun y _ => (norm_sum_le _ _).trans (sum_le_sum fun z _ => h2 y z)).trans (le_of_eq ?_))
    simp only [← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    unfold gz; ring
  rw [Gen_gam, h1, norm_smul]
  have : ‖(-(1 / 4) : ℝ)‖ = 1 / 4 := by rw [norm_neg, Real.norm_of_nonneg (by norm_num)]
  rw [this]; linarith

section rate
variable [Nonempty n] (hb : Bi a t) (hb' : ∀ x, ∑ m, t m x * a m x = 1 / 2) {τ : ℝ} (hτ : 0 ≤ τ) {ψ : n → ℂ} (h1 : (ev ψ 1).re = 1)
include hb hb' hτ h1

theorem rate_loc (hS : Spin S P) {Z : Finset Λ} {X : Matrix n n ℂ} (h : Lc S Z X) : (ev ψ (fl (Gen a S) τ (Gen a S X))).re ≤ 2 * Z.card * gz a Z * ‖X‖ :=
  st_norm hb hb' hτ h1 (Gen_loc hS h)

theorem st_small0 {Q B : Matrix n n ℂ} (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) {q K : ℝ} (hq0 : 0 < q) (hK : 0 ≤ K) (hq : (ev ψ (fl (Gen a S) τ Q)).re ≤ q ^ 2) (hB : ‖B‖ ≤ K) :
    (ev ψ (fl (Gen a S) τ (Q * B))).re ≤ K * q := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := st_small (S := S) hb hb' hτ h1 hQ hQQ (B := -B) hq0 (show 0 < K + ε / q by positivity) hq (by rw [norm_neg]; linarith [div_pos hε hq0])
  rw [mul_neg, map_neg, ev_neg, Complex.neg_re, neg_neg, add_mul, div_mul_cancel₀ _ hq0.ne'] at h; exact h

/-- A term between the range of `1 - Q` plus terms with a rare `Q` on one side. -/
theorem rate_off (hS : Spin S P) {Q : Matrix n n ℂ} (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) (cQ : ∀ x, Commute Q (S x)) (cQ' : ∀ x, Commute Q (S x)ᴴ) {q : ℝ} (hq0 : 0 < q)
    (hq : (ev ψ (fl (Gen a S) τ Q)).re ≤ q ^ 2) {Z : Finset Λ} {X : Matrix n n ℂ} (h : Lc S Z X) :
    (ev ψ (fl (Gen a S) τ (Gen a S X))).re ≤ (ev ψ (fl (Gen a S) τ (Gen a S ((1 - Q) * X * (1 - Q))))).re + 2 * (2 * Z.card * gz a Z * ‖X‖ * q) := by
  obtain ⟨G, hG⟩ : ∃ G, G = Gen a S X := ⟨_, rfl⟩
  have nG : ‖G‖ ≤ 2 * Z.card * gz a Z * ‖X‖ := hG ▸ Gen_loc hS h
  have K0 : 0 ≤ 2 * Z.card * gz a Z * ‖X‖ := (norm_nonneg _).trans nG
  have hR : (1 - Q)ᴴ = 1 - Q := by rw [conjTranspose_sub, conjTranspose_one, hQ]
  have nR : ‖1 - Q‖ ≤ 1 := norm_le_of_ev zero_le_one fun φ => by
    have h2 := ev_sq_nonneg φ Q
    rw [hQ, hQQ] at h2
    rw [← ev_sq, hR, mul_sub, mul_one, sub_mul, one_mul, hQQ, sub_self, sub_zero, ev_sub, Complex.sub_re]; linarith
  have cR : ∀ x, Commute (1 - Q) (S x) := fun x => (Commute.one_left _).sub_left (cQ x)
  have cR' : ∀ x, Commute (1 - Q) (S x)ᴴ := fun x => (Commute.one_left _).sub_left (cQ' x)
  have e1 : Gen a S ((1 - Q) * X * (1 - Q)) = (1 - Q) * G * (1 - Q) := by rw [Gen_mulR a hR cR cR', Gen_mulL a cR cR', hG]
  have e2 : G = (1 - Q) * G * (1 - Q) + Q * G + (Q * (Gᴴ * (1 - Q)))ᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hR, hQ]; noncomm_ring
  have b1 := st_small0 (S := S) hb hb' hτ h1 hQ hQQ hq0 K0 hq nG
  have b2 := st_small0 (S := S) hb hb' hτ h1 hQ hQQ (B := Gᴴ * (1 - Q)) hq0 K0 hq
    ((norm_mul_le _ _).trans (by rw [Matrix.l2_opNorm_conjTranspose]; exact (mul_le_of_le_one_right (norm_nonneg _) nR).trans nG))
  rw [e1, ← hG]
  nth_rewrite 1 [e2]
  rw [map_add, map_add, fl_H, ev_add, ev_add, ev_H, Complex.add_re, Complex.add_re, Complex.conj_re]
  linarith

/-- A term with a rare `Q` on both sides. -/
theorem rate_two (hS : Spin S P) {Q : Matrix n n ℂ} (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) (cQ : ∀ x, Commute Q (S x)) (cQ' : ∀ x, Commute Q (S x)ᴴ) {q : ℝ}
    (hq : (ev ψ (fl (Gen a S) τ Q)).re ≤ q ^ 2) {Z : Finset Λ} {X : Matrix n n ℂ} (h : Lc S Z X) :
    (ev ψ (fl (Gen a S) τ (Gen a S (Q * X * Q)))).re ≤ 2 * Z.card * gz a Z * ‖X‖ * q ^ 2 := by
  obtain ⟨G, hG⟩ : ∃ G, G = Gen a S X := ⟨_, rfl⟩
  have nG : ‖G‖ ≤ 2 * Z.card * gz a Z * ‖X‖ := hG ▸ Gen_loc hS h
  rw [Gen_mulR a hQ cQ cQ', Gen_mulL a cQ cQ', ← hG]
  have h2 := Gen_pos (S := S) hb hb' hτ (X := (‖G‖ : ℂ) • Q - Q * G * Q) (fun φ => by
    have h3 := ev_re_le (Q *ᵥ φ) G
    rw [ev_sand, ev_sand, hQ, mul_one, hQQ] at h3
    rw [ev_sub, ev_smul, Complex.sub_re, Complex.re_ofReal_mul]; linarith) ψ
  rw [map_sub, fl_smul, ev_sub, ev_smul, Complex.sub_re, Complex.re_ofReal_mul] at h2
  have h4 : ‖G‖ * (ev ψ (fl (Gen a S) τ Q)).re ≤ ‖G‖ * q ^ 2 := mul_le_mul_of_nonneg_left hq (norm_nonneg _)
  have h5 := mul_le_mul_of_nonneg_right nG (sq_nonneg q)
  linarith
end rate

/-! ### The magnet -/
/-- One block. -/
theorem Gen_site (hS : Spin S P) {x : Λ} {X : Matrix n n ℂ} (h : Lc S {x} X) : Gen a S X = (-(1 / 4) : ℝ) • (Gam a x x • (dc (S x) (S x)ᴴ X + dc (S x)ᴴ (S x) X)) := by
  classical
  rw [Gen_gam, sum_eq_single x, sum_eq_single x]
  · intro z _ hz; rw [dc_out hS h (Or.inr (by simpa using hz)), smul_zero]
  · simp
  · intro y _ hy; exact sum_eq_zero fun z _ => by rw [dc_out hS h (Or.inl (by simpa using hy)), smul_zero]
  · simp

/-- Two blocks between which `Γ` vanishes. -/
theorem Gen_two (hS : Spin S P) {x y : Λ} (hxy : x ≠ y) (g1 : Gam a x y = 0) (g2 : Gam a y x = 0) {X Y : Matrix n n ℂ} (hX : Lc S {x} X) (hY : Lc S {y} Y) :
    Gen a S (X * Y) = Gen a S X * Y + X * Gen a S Y := by
  classical
  have hXY : Lc S {x, y} (X * Y) := fun z hz => by
    rw [mem_insert, mem_singleton, not_or] at hz
    exact ⟨((hX z (by simpa using hz.1)).1).mul_left (hY z (by simpa using hz.2)).1, ((hX z (by simpa using hz.1)).2).mul_left (hY z (by simpa using hz.2)).2⟩
  have k1 : ∀ {A B : Matrix n n ℂ}, Commute Y A → Commute Y B → dc A B (X * Y) = dc A B X * Y := fun {A B} ha hb => by
    have e1 : B * (X * Y) - X * Y * B = (B * X - X * B) * Y := by rw [mul_assoc X Y B, hb.eq, sub_mul]; simp only [mul_assoc]
    have e2 : (B * X - X * B) * Y * A = (B * X - X * B) * A * Y := by rw [mul_assoc, ha.eq, ← mul_assoc]
    unfold dc
    rw [e1, e2, ← mul_assoc A, ← sub_mul]
  have k2 : ∀ {A B : Matrix n n ℂ}, Commute X A → Commute X B → dc A B (X * Y) = X * dc A B Y := fun {A B} ha hb => by
    have e1 : B * (X * Y) - X * Y * B = X * (B * Y - Y * B) := by rw [← mul_assoc B X Y, ← hb.eq, mul_sub]; simp only [mul_assoc]
    have e2 : A * (X * (B * Y - Y * B)) = X * (A * (B * Y - Y * B)) := by rw [← mul_assoc, ← ha.eq, mul_assoc]
    unfold dc
    rw [e1, e2, mul_assoc X (B * Y - Y * B) A, ← mul_sub]
  have hz : ∀ z, z ∉ ({x, y} : Finset Λ) → ∀ w, Gam a z w • (dc (S w) (S z)ᴴ (X * Y) + dc (S z)ᴴ (S w) (X * Y)) = 0 := fun z hz w => by rw [dc_out hS hXY (Or.inl hz), smul_zero]
  have hw : ∀ w, w ∉ ({x, y} : Finset Λ) → ∀ z, Gam a z w • (dc (S w) (S z)ᴴ (X * Y) + dc (S z)ᴴ (S w) (X * Y)) = 0 := fun w hw z => by rw [dc_out hS hXY (Or.inr hw), smul_zero]
  have e : ∑ z, ∑ w, Gam a z w • (dc (S w) (S z)ᴴ (X * Y) + dc (S z)ᴴ (S w) (X * Y))
      = Gam a x x • (dc (S x) (S x)ᴴ (X * Y) + dc (S x)ᴴ (S x) (X * Y)) + Gam a y y • (dc (S y) (S y)ᴴ (X * Y) + dc (S y)ᴴ (S y) (X * Y)) := by
    rw [← sum_subset (subset_univ ({x, y} : Finset Λ)) fun z _ h => sum_eq_zero fun w _ => hz z h w, sum_pair hxy]
    rw [← sum_subset (subset_univ ({x, y} : Finset Λ)) fun w _ h => hw w h x, ← sum_subset (subset_univ ({x, y} : Finset Λ)) fun w _ h => hw w h y, sum_pair hxy, sum_pair hxy, g1, g2]
    simp
  have yx := hY x (by simpa using hxy)
  have xy := hX y (by simpa using hxy.symm)
  rw [Gen_gam, e, k1 yx.1 yx.2, k1 yx.2 yx.1, k2 xy.1 xy.2, k2 xy.2 xy.1, Gen_site hS hX, Gen_site hS hY]
  simp only [rsm]
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, smul_add]

omit [Fintype U] in
theorem Lc_S (hS : Spin S P) (x : Λ) : Lc S {x} (S x) := fun z hz => ⟨hS.comm x z (fun h => hz (by simp [h])), hS.commH x z (fun h => hz (by simp [h]))⟩
omit [Fintype U] in
theorem Lc_SH (hS : Spin S P) (x : Λ) : Lc S {x} (S x)ᴴ := fun z hz => ⟨(hS.commH z x (fun h => hz (by simp [h]))).symm, hS.commHH (fun h => hz (by simp [h]))⟩
omit [Fintype U] in
theorem Lc_s3 (hS : Spin S P) (x : Λ) : Lc S {x} (s3 S x) := fun z hz => ⟨(s3_comm hS (fun h => hz (by simp [h]))).1, (s3_comm hS (fun h => hz (by simp [h]))).2.1⟩

theorem Gen_SH (hS : Spin S P) (x : Λ) : Gen a S (S x)ᴴ = (-((Gam a x x).re / 2) : ℝ) • (S x)ᴴ := by
  rw [Gen_H, hS.Gen_S, rsm, rsm, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal]
theorem Gen_s3 (hS : Spin S P) (x : Λ) : Gen a S (s3 S x) = (-(Gam a x x).re : ℝ) • s3 S x := by
  have h1 : (S x)ᴴ * s3 S x = (-(1 / 2) : ℂ) • (S x)ᴴ := by
    have := congrArg conjTranspose (s3_S hS x)
    rw [conjTranspose_mul, s3_H hS, conjTranspose_smul] at this; rw [this]; congr 1; simp
  have h2 : s3 S x * (S x)ᴴ = (1 / 2 : ℂ) • (S x)ᴴ := by
    have := congrArg conjTranspose (S_s3 hS x)
    rw [conjTranspose_mul, s3_H hS, conjTranspose_smul] at this; rw [this]; congr 1; simp
  have hr : Gam a x x = ((Gam a x x).re : ℂ) := by
    unfold Gam; rw [Complex.re_sum, Complex.ofReal_sum]
    exact sum_congr rfl fun m _ => by rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  have h3 : dc (S x) (S x)ᴴ (s3 S x) + dc (S x)ᴴ (S x) (s3 S x) = (4 : ℂ) • s3 S x := by
    unfold dc
    rw [h1, h2, S_s3 hS, s3_S hS]
    have e : s3 S x = (1 / 2 : ℂ) • ((S x)ᴴ * S x - S x * (S x)ᴴ) := rfl
    rw [e]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]; module
  rw [Gen_site hS (Lc_s3 hS x), h3, rsm, rsm, smul_smul, smul_smul]; congr 1
  rw [hr, Complex.ofReal_re]; push_cast; ring

/-- **The magnet**: `h = -(J₀/2)(c S_x* S_y + h.c.) + J₀ α s_x s_y` changes at the rate `(γ_x + γ_y)(J₀/4)` times the star operator. -/
theorem Gen_mag (hS : Spin S P) {x y : Λ} (hxy : x ≠ y) (g1 : Gam a x y = 0) (g2 : Gam a y x = 0) (J₀ α : ℝ) (c : ℂ) :
    Gen a S (((-(J₀ / 2) : ℝ) : ℂ) • (c • ((S x)ᴴ * S y) + conj c • ((S y)ᴴ * S x)) + ((J₀ * α : ℝ) : ℂ) • (s3 S x * s3 S y))
      = ((((Gam a x x).re + (Gam a y y).re) * (J₀ / 4) : ℝ) : ℂ) • bd S α c x y := by
  rw [map_add, Gen_smul, Gen_smul, map_add, Gen_smul, Gen_smul, Gen_two hS hxy g1 g2 (Lc_SH hS x) (Lc_S hS y), Gen_two hS hxy.symm g2 g1 (Lc_SH hS y) (Lc_S hS x),
    Gen_two hS hxy g1 g2 (Lc_s3 hS x) (Lc_s3 hS y), Gen_SH hS, Gen_SH hS, hS.Gen_S, hS.Gen_S, Gen_s3 hS, Gen_s3 hS]
  unfold bd
  simp only [rsm]
  simp only [smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul]
  push_cast; module
end EM
