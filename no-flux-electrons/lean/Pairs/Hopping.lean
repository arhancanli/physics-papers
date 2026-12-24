/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pairs.PairWord

/-!
# The first order of the dressing on the lattice: `y_b = - k_b⁻¹ T_b P_b`

`Tb_form`: the hopping on a bond as a sum of products of one odd operator at each end.  `F_form`: `e^{-t k_b} T_b P_b` in the same form, so its norm is at most
`N e^{-2gt}` (`F_norm`), and `y_b` exists with a norm that does not depend on the volume or the field (`yb_norm`).
`yb_loc`: `y_b` is even and belongs to the two ends.  `yb_comm`: `[∑_x k_x, y_b] = - T_b P_b`.  `Pb_yb = 0`, `yb_Pb = y_b`.
-/

open Matrix Finset GD MeasureTheory Filter Topology
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section general
variable {Λ A : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A] [LinearOrder A]
theorem emB_cont (x : Λ) : Continuous (emB x : Mat A → Mat (Λ ×ₗ A)) :=
  LinearMap.continuous_of_finiteDimensional ((emB x : Mat A →⋆ₐ[ℂ] Mat (Λ ×ₗ A)).toAlgHom.toLinearMap)
theorem emB_ee (x : Λ) (K : Mat A) (t : ℝ) : (emB x (ee K t) : Mat (Λ ×ₗ A)) = ee (emB x K) t := by
  have h1 : HasSum _ (emB x (ee K t) : Mat (Λ ×ₗ A)) := (hasSum_exp ((t : ℂ) • K)).map (emB x : Mat A →⋆ₐ[ℂ] Mat (Λ ×ₗ A)) (emB_cont x)
  have h2 : HasSum _ (ee (emB x K : Mat (Λ ×ₗ A)) t) := hasSum_exp ((t : ℂ) • (emB x K : Mat (Λ ×ₗ A)))
  have e : ((emB x : Mat A →⋆ₐ[ℂ] Mat (Λ ×ₗ A)) ∘ fun k : ℕ => ((k.factorial : ℂ)⁻¹) • ((t : ℂ) • K) ^ k) = fun k : ℕ => ((k.factorial : ℂ)⁻¹) • ((t : ℂ) • (emB x K : Mat (Λ ×ₗ A))) ^ k := funext fun k => by
    rw [Function.comp_apply, map_smul, map_pow, map_smul]
  rw [e] at h1
  exact h1.unique h2
theorem ee_addC {n : Type} [Fintype n] [DecidableEq n] {X Y : Matrix n n ℂ} (h : Commute X Y) (t : ℝ) : ee (X + Y) t = ee X t * ee Y t := by
  unfold ee; rw [smul_add, Matrix.exp_add_of_commute _ _ ((h.smul_left _).smul_right _)]
theorem ee_deriv {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (t : ℝ) : HasDerivAt (fun t : ℝ => ee H (-t)) (-(H * ee H (-t))) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-H) t
  simp only [ee_neg] at h
  rwa [neg_mul] at h
/-- Products of commuting factors at two points. -/
theorem swap4 {R : Type} [Ring R] {a b c d e f : R} (h1 : b * c = c * b) (h2 : d * e = e * d) (h3 : b * e = e * b) : a * b * (c * d) * (e * f) = a * c * e * (b * d * f) := by
  calc a * b * (c * d) * (e * f) = a * (b * c) * (d * e) * f := by simp only [mul_assoc]
    _ = a * c * (b * e) * d * f := by rw [h1, h2]; simp only [mul_assoc]
    _ = _ := by rw [h3]; simp only [mul_assoc]
/-- Two odd operators at two points form a local even operator. -/
theorem odd_loc {x y : Λ} {X Y : Mat A} (hX : Oz X) (hY : Oz Y) : Loc {x, y} (emB x X * emB y Y : Mat (Λ ×ₗ A)) := by
  refine ⟨fun G hG => (emB_commG x (fun α => hG x (mem_insert_self _ _) α) X).mul_left (emB_commG y (fun α => hG y (mem_insert_of_mem (mem_singleton_self _)) α) Y), ?_⟩
  have hx := P_emb (Λ := Λ) x X; have hy := P_emb (Λ := Λ) y Y
  rw [show P * X * P = -X from hX, map_neg] at hx
  rw [show P * Y * P = -Y from hY, map_neg] at hy
  exact Ez.comm (Oz.mul (X := emB x X) (Y := emB y Y) hx hy)
theorem comm_int {n : Type} [Fintype n] [DecidableEq n] {F : ℝ → Matrix n n ℂ} {s : Set ℝ} (hF : IntegrableOn F s) {G : Matrix n n ℂ} (h : ∀ t, Commute (F t) G) :
    Commute (∫ t in s, F t) G := by
  show (∫ t in s, F t) * G = G * ∫ t in s, F t
  rw [← integral_mul_const_of_integrable hF, ← integral_const_mul_of_integrable hF]
  exact integral_congr_ae (Eventually.of_forall fun t => (h t).eq)
end general

section letters
variable {A J : Type} [Fintype A] [LinearOrder A] [Fintype J]
/-- The operators of one hop at the first and at the second end; `true`: an electron goes from the second to the first end. -/
def lX (ω : J → A → ℝ) (τ : Bool × J) : Mat A := if τ.1 = true then (oo ω τ.2)ᴴ else oo ω τ.2
def lY (ω : J → A → ℝ) (τ : Bool × J) : Mat A := if τ.1 = true then oo ω τ.2 else (oo ω τ.2)ᴴ
def cT (s : ℝ) (u : ℂ) (τ : Bool × J) : ℂ := if τ.1 = true then -(s * u) else s * conj u
theorem Od_lX (ω : J → A → ℝ) (τ : Bool × J) : Oz (lX ω τ) := by unfold lX; split_ifs; exacts [(PB.Od_oo ω _).H, PB.Od_oo ω _]
theorem Od_lY (ω : J → A → ℝ) (τ : Bool × J) : Oz (lY ω τ) := by unfold lY; split_ifs; exacts [PB.Od_oo ω _, (PB.Od_oo ω _).H]
theorem lX_norm (ω : J → A → ℝ) (τ : Bool × J) : ‖lX ω τ‖ ≤ PB.qq ω := by
  unfold lX; split_ifs; exacts [(Matrix.l2_opNorm_conjTranspose _).trans_le (PB.oo_norm ω _), PB.oo_norm ω _]
theorem lY_norm (ω : J → A → ℝ) (τ : Bool × J) : ‖lY ω τ‖ ≤ PB.qq ω := by
  unfold lY; split_ifs; exacts [PB.oo_norm ω _, (Matrix.l2_opNorm_conjTranspose _).trans_le (PB.oo_norm ω _)]
theorem cT_norm {s : ℝ} (hs : |s| ≤ 1) {u : ℂ} (hu : ‖u‖ = 1) (τ : Bool × J) : ‖cT s u τ‖ ≤ 1 := by
  unfold cT; split_ifs
  · rw [norm_neg, norm_mul, hu, mul_one, Complex.norm_real]; exact hs
  · rw [norm_mul, Complex.norm_conj, hu, mul_one, Complex.norm_real]; exact hs
end letters

section bond
variable {d : ℕ} {L : Fin d → ℕ} [hn : ∀ μ, NeZero (L μ)] {A J : Type} [Fintype A] [LinearOrder A] [Fintype J]

theorem nx_ne (β : Bnd L) : β.1 ≠ nx β := shift_ne' β
/-- The phase of an electron on the bond. -/
def uu (𝒜 : Bnd L → ℝ) (β : Bnd L) : ℂ := Complex.exp (Complex.I * ((𝒜 β / 2 : ℝ) : ℂ))
theorem uu_norm (𝒜 : Bnd L → ℝ) (β : Bnd L) : ‖uu 𝒜 β‖ = 1 := by unfold uu; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
theorem sT_abs (β : Bnd L) : |sT β| ≤ 1 := by
  have h := sT_sq β
  exact abs_le_one_iff_mul_self_le_one.2 h.le

/-- **The hopping on one bond: one odd operator at each end.** -/
theorem Tb_form (ω : J → A → ℝ) (𝒜 : Bnd L → ℝ) (β : Bnd L) :
    Tb ω 𝒜 β = ∑ τ, cT (sT β) (uu 𝒜 β) τ • (emB β.1 (lX ω τ) * emB (nx β) (lY ω τ)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  unfold Tb Kb
  rw [conjTranspose_smul, hB_H, RCLike.star_def, smul_add, neg_add]
  congr 1
  · unfold hB; rw [smul_sum, smul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold cT lX lY
    rw [if_pos rfl, if_pos rfl, if_pos rfl, emB_H, ← emB_orb, ← emB_orb, Complex.ofReal_one, one_smul, smul_smul, ← neg_smul]; rfl
  · unfold hB; rw [smul_sum, smul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    have h1 := orb_anti (Λ := Blk L) ω (Ne.symm (nx_ne β)) j j
    have h2 : (orb ω (nx β) j)ᴴ * orb ω β.1 j = -(orb ω β.1 j * (orb ω (nx β) j)ᴴ : Mat (Blk L ×ₗ A)) := by rw [h1, neg_neg]
    unfold cT lX lY
    rw [if_neg (by simp), if_neg (by simp), if_neg (by simp), emB_H, Complex.ofReal_one, one_smul, h2, smul_neg, smul_neg, neg_neg, smul_smul, ← emB_orb, ← emB_orb]; rfl

variable {κ : FreeAlgebra ℝ (A × A)} {ω : J → A → ℝ} (B : PB κ ω) (𝒜 : Bnd L → ℝ) (β : Bnd L)

theorem kk_comm : Commute (emB β.1 (kk κ)) (emB (nx β) (kk κ) : Mat (Blk L ×ₗ A)) := emB_comm (nx_ne β) (Ev_blk κ) _
theorem kB_ee (t : ℝ) : ee (kB κ β) t = emB β.1 (ee (kk κ) t) * emB (nx β) (ee (kk κ) t) := by
  unfold kB; rw [ee_addC (kk_comm β), emB_ee, emB_ee]

/-- An operator at each end between even operators. -/
theorem sandT {E E' : Mat A} (hE' : Ez E') :
    emB β.1 E * emB (nx β) E' * Tb ω 𝒜 β * Pj B β = ∑ τ, cT (sT β) (uu 𝒜 β) τ • (emB β.1 (E * lX ω τ * B.p) * emB (nx β) (E' * lY ω τ * B.p)) := by
  rw [Tb_form, mul_sum, sum_mul]
  refine sum_congr rfl fun τ _ => ?_
  rw [mul_smul_comm, smul_mul_assoc]; congr 1
  unfold Pj
  rw [swap4 (emB_comm (nx_ne β).symm hE' _).eq (emB_comm (nx_ne β) B.Ev_p _).eq.symm (emB_comm (nx_ne β).symm hE' _).eq]
  simp only [map_mul]

/-- `e^{-t k_b} T_b P_b`. -/
def Fb' (t : ℝ) : Mat (Blk L ×ₗ A) := ee (kB κ β) (-t) * Tb ω 𝒜 β * Pj B β
theorem F_form (t : ℝ) : Fb' B 𝒜 β t = ∑ τ, cT (sT β) (uu 𝒜 β) τ • (emB β.1 (ee (kk κ) (-t) * lX ω τ * B.p) * emB (nx β) (ee (kk κ) (-t) * lY ω τ * B.p)) := by
  unfold Fb'; rw [kB_ee]; exact sandT B 𝒜 β ((Ev_blk κ).ee _)

theorem _root_.EF.PB.end_norm (B : PB κ ω) {X : Mat A} (hX : Oz X) (hq : ‖X‖ ≤ PB.qq ω) {t : ℝ} (ht : 0 ≤ t) : ‖ee (kk κ) (-t) * X * B.p‖ ≤ PB.qq ω * Real.exp (-(B.g * t)) := by
  have e : ee (kk κ) (-t) * X * B.p = ee (kk κ) (-t) * (1 - B.p) * (X * B.p) := by
    calc _ = ee (kk κ) (-t) * (X * B.p) := mul_assoc _ _ _
      _ = ee (kk κ) (-t) * ((1 - B.p) * (X * B.p)) := by rw [B.q_odd_p hX]
      _ = _ := (mul_assoc _ _ _).symm
  rw [e]
  calc _ ≤ ‖ee (kk κ) (-t) * (1 - B.p)‖ * ‖X * B.p‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ Real.exp (-(B.g * t)) * PB.qq ω := by
      refine mul_le_mul (B.decay ht) ?_ (norm_nonneg _) (Real.exp_pos _).le
      calc _ ≤ ‖X‖ * ‖B.p‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ PB.qq ω * 1 := mul_le_mul hq B.p_norm (norm_nonneg _) (PB.qq_nonneg ω)
        _ = _ := mul_one _
    _ = _ := mul_comm _ _

/-- The size of the hopping. -/
def NT (ω : J → A → ℝ) : ℝ := 2 * Fintype.card J * PB.qq ω ^ 2
theorem NT_nonneg (ω : J → A → ℝ) : 0 ≤ NT ω := by unfold NT; positivity
theorem F_norm {t : ℝ} (ht : 0 ≤ t) : ‖Fb' B 𝒜 β t‖ ≤ NT ω * Real.exp (-(2 * B.g) * t) := by
  rw [F_form]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _τ : Bool × J, PB.qq ω ^ 2 * Real.exp (-(2 * B.g) * t) := sum_le_sum fun τ _ => by
        rw [norm_smul]
        have h1 := B.end_norm (Od_lX ω τ) (lX_norm ω τ) ht
        have h2 := B.end_norm (Od_lY ω τ) (lY_norm ω τ) ht
        have e1 : Real.exp (-(2 * B.g) * t) = Real.exp (-(B.g * t)) * Real.exp (-(B.g * t)) := by rw [← Real.exp_add]; congr 1; ring
        calc _ ≤ 1 * ((PB.qq ω * Real.exp (-(B.g * t))) * (PB.qq ω * Real.exp (-(B.g * t)))) := by
              refine mul_le_mul (cT_norm (sT_abs β) (uu_norm 𝒜 β) τ) ((Matrix.l2_opNorm_mul _ _).trans ?_) (norm_nonneg _) zero_le_one
              rw [emB_norm, emB_norm]
              exact mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (PB.qq_nonneg ω) (Real.exp_pos _).le)
          _ = _ := by rw [e1]; ring
    _ = _ := by rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]; unfold NT; push_cast; ring

theorem F_cont : Continuous (Fb' B 𝒜 β) := (((ee_cont _).comp continuous_neg).mul continuous_const).mul continuous_const
theorem exp_int : IntegrableOn (fun t : ℝ => NT ω * Real.exp (-(2 * B.g) * t)) (Set.Ioi 0) :=
  (exp_neg_integrableOn_Ioi 0 (by have := B.g_pos; linarith)).const_mul _
theorem F_int : IntegrableOn (Fb' B 𝒜 β) (Set.Ioi 0) := by
  refine (exp_int B).mono' (F_cont B 𝒜 β).aestronglyMeasurable.restrict ?_
  exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => F_norm B 𝒜 β (le_of_lt ht))
theorem yb_def : yb B 𝒜 β = -∫ t in Set.Ioi (0 : ℝ), Fb' B 𝒜 β t := rfl

/-- The bound of `y_b`: a number of the block. -/
def Cy (B : PB κ ω) : ℝ := ∫ t in Set.Ioi (0 : ℝ), NT ω * Real.exp (-(2 * B.g) * t)
theorem Cy_nonneg : 0 ≤ Cy B := setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (NT_nonneg ω) (Real.exp_pos _).le
/-- **The norm of `y_b` is bounded by a number of the block**, for every volume and field. -/
theorem yb_norm : ‖yb B 𝒜 β‖ ≤ Cy B := by
  rw [yb_def, norm_neg]
  exact norm_integral_le_of_norm_le (exp_int B) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => F_norm B 𝒜 β (le_of_lt ht)))
theorem Tb_norm (ω : J → A → ℝ) (𝒜 : Bnd L → ℝ) (β : Bnd L) : ‖Tb ω 𝒜 β‖ ≤ NT ω := by
  rw [Tb_form]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _τ : Bool × J, PB.qq ω ^ 2 := sum_le_sum fun τ _ => by
        rw [norm_smul]
        calc _ ≤ 1 * (PB.qq ω * PB.qq ω) := by
              refine mul_le_mul (cT_norm (sT_abs β) (uu_norm 𝒜 β) τ) ((Matrix.l2_opNorm_mul _ _).trans ?_) (norm_nonneg _) zero_le_one
              rw [emB_norm, emB_norm]; exact mul_le_mul (lX_norm ω τ) (lY_norm ω τ) (norm_nonneg _) (PB.qq_nonneg ω)
          _ = _ := by ring
    _ = _ := by rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]; unfold NT; push_cast; ring

/-! ### Places -/
theorem Tb_loc (ω : J → A → ℝ) (𝒜 : Bnd L → ℝ) (β : Bnd L) : Loc {β.1, nx β} (Tb ω 𝒜 β) := by
  rw [Tb_form]; exact Loc.sum _ fun τ => (odd_loc (Od_lX ω τ) (Od_lY ω τ)).smul _
theorem Pb_loc : Loc {β.1, nx β} (Pj B β) :=
  ((emB_loc β.1 B.Ev_p).mono (singleton_subset_iff.2 (mem_insert_self _ _))).mul ((emB_loc (nx β) B.Ev_p).mono (singleton_subset_iff.2 (mem_insert_of_mem (mem_singleton_self _))))
theorem Gb_loc : Loc {β.1, nx β} (Gj B 𝒜 β) :=
  (((Loc.one _).sub (Pb_loc B β)).mul (Tb_loc ω 𝒜 β)).mul ((Loc.one _).sub (Pb_loc B β))
theorem F_loc (t : ℝ) : Loc {β.1, nx β} (Fb' B 𝒜 β t) := by
  rw [F_form]; refine Loc.sum _ fun τ => (odd_loc ?_ ?_).smul _
  · exact (((Ev_blk κ).ee _).mulO (Od_lX ω τ)).mulE B.Ev_p
  · exact (((Ev_blk κ).ee _).mulO (Od_lY ω τ)).mulE B.Ev_p
theorem Loc.H {Λ A : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A] [LinearOrder A] {Z : Finset Λ} {F : Mat (Λ ×ₗ A)} (h : Loc Z F) : Loc Z Fᴴ := by
  have flip : ∀ {X Y : Mat (Λ ×ₗ A)}, Commute X Yᴴ → Commute Xᴴ Y := fun {X Y} hc => by
    have := congrArg conjTranspose hc.eq
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at this; exact this.symm
  refine ⟨fun G hG => flip (h.1 Gᴴ fun x hx α => ?_), flip (by rw [P_H]; exact h.2)⟩
  obtain ⟨h1, h2⟩ := hG x hx α
  refine ⟨?_, ?_⟩
  · have := (flip (X := (a (toLex (x, α)))ᴴ) (Y := Gᴴ) (by rw [conjTranspose_conjTranspose]; exact h2)); rwa [conjTranspose_conjTranspose] at this
  · exact flip (by rw [conjTranspose_conjTranspose]; exact h1)
/-- `y_b` is even and belongs to the two ends of `b`. -/
theorem yb_loc : Loc {β.1, nx β} (yb B 𝒜 β) := by
  rw [yb_def]
  exact Loc.neg ⟨fun G hG => comm_int (F_int B 𝒜 β) fun t => (F_loc B 𝒜 β t).1 G hG, comm_int (F_int B 𝒜 β) fun t => (F_loc B 𝒜 β t).2⟩

/-! ### Algebra -/
theorem ends_comm (X : Mat A) : Commute (emB β.1 B.p) (emB (nx β) X : Mat (Blk L ×ₗ A)) := emB_comm (nx_ne β) B.Ev_p X
theorem ends_comm' (X : Mat A) : Commute (emB (nx β) B.p) (emB β.1 X : Mat (Blk L ×ₗ A)) := emB_comm (nx_ne β).symm B.Ev_p X
theorem Pb_sq : Pj B β * Pj B β = (Pj B β : Mat (Blk L ×ₗ A)) := by
  unfold Pj
  calc _ = emB β.1 B.p * (emB (nx β) B.p * emB β.1 B.p) * emB (nx β) B.p := by simp only [mul_assoc]
    _ = emB β.1 (B.p * B.p) * emB (nx β) (B.p * B.p) := by rw [(ends_comm' B β B.p).eq, map_mul, map_mul]; simp only [mul_assoc]
    _ = _ := by rw [B.p_sq]
theorem Pb_H : (Pj B β)ᴴ = (Pj B β : Mat (Blk L ×ₗ A)) := by
  unfold Pj; rw [conjTranspose_mul, ← emB_H, ← emB_H, B.p_H]; exact (ends_comm' B β B.p).eq
theorem Pb_kB : Pj B β * kB κ β = 0 := by
  unfold Pj kB
  rw [mul_add, mul_assoc _ _ (emB β.1 (kk κ)), (ends_comm' B β _).eq, ← mul_assoc, ← map_mul, B.p_k, map_zero, zero_mul, zero_add, mul_assoc, ← map_mul, B.p_k, map_zero, mul_zero]
include B in
theorem kB_H : (kB κ β)ᴴ = kB κ β := by unfold kB; rw [conjTranspose_add, ← emB_H, ← emB_H]; rw [show (kk κ)ᴴ = kk κ from B.k_H]
theorem Pb_ee (t : ℝ) : Pj B β * ee (kB κ β) t = Pj B β := by
  have h1 : kB κ β * Pj B β = 0 := by have := congrArg conjTranspose (Pb_kB B β); rwa [conjTranspose_mul, Pb_H, kB_H B β, conjTranspose_zero] at this
  have := congrArg conjTranspose (ee_ker h1 t); rwa [conjTranspose_mul, Pb_H, ee_H (kB_H B β)] at this
theorem Pb_Tb_Pb : Pj B β * Tb ω 𝒜 β * Pj B β = 0 := by
  unfold Pj; rw [show emB β.1 B.p * emB (nx β) B.p * Tb ω 𝒜 β * (emB β.1 B.p * emB (nx β) B.p) = emB β.1 B.p * emB (nx β) B.p * Tb ω 𝒜 β * Pj B β from rfl, sandT B 𝒜 β B.Ev_p]
  exact sum_eq_zero fun τ _ => by rw [B.p_odd_p (Od_lX ω τ), map_zero, zero_mul, smul_zero]
theorem Pb_F (t : ℝ) : Pj B β * Fb' B 𝒜 β t = 0 := by
  unfold Fb'; rw [← mul_assoc, ← mul_assoc, Pb_ee, Pb_Tb_Pb]
theorem Pb_yb : Pj B β * yb B 𝒜 β = 0 := by
  rw [yb_def, mul_neg, ← integral_const_mul_of_integrable (F_int B 𝒜 β)]
  simp only [Pb_F, integral_zero, neg_zero]
theorem yb_Pb : yb B 𝒜 β * Pj B β = yb B 𝒜 β := by
  rw [yb_def, neg_mul, ← integral_mul_const_of_integrable (F_int B 𝒜 β)]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  show Fb' B 𝒜 β t * Pj B β = Fb' B 𝒜 β t
  unfold Fb'; rw [mul_assoc, Pb_sq]
theorem kB_yb : kB κ β * yb B 𝒜 β = -(Tb ω 𝒜 β * Pj B β) := by
  have hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (Fb' B 𝒜 β) (-(kB κ β * Fb' B 𝒜 β t)) t := fun t _ => by
    have h : HasDerivAt (Fb' B 𝒜 β) (-(kB κ β * ee (kB κ β) (-t)) * Tb ω 𝒜 β * Pj B β) t := ((ee_deriv (kB κ β) t).mul_const (Tb ω 𝒜 β)).mul_const (Pj B β)
    have e : -(kB κ β * Fb' B 𝒜 β t) = -(kB κ β * ee (kB κ β) (-t)) * Tb ω 𝒜 β * Pj B β := by unfold Fb'; simp only [neg_mul, mul_assoc]
    rw [e]; exact h
  have hi : IntegrableOn (fun t => -(kB κ β * Fb' B 𝒜 β t)) (Set.Ioi 0) := ((F_int B 𝒜 β).const_mul _).neg
  have h0 : Tendsto (Fb' B 𝒜 β) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht => F_norm B 𝒜 β ht) ?_
    have h1 : Tendsto (fun t : ℝ => -(2 * B.g) * t) atTop atBot := tendsto_id.const_mul_atTop_of_neg (by have := B.g_pos; linarith)
    have := (Real.tendsto_exp_atBot.comp h1).const_mul (NT ω)
    rwa [mul_zero] at this
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi h0
  have e0 : Fb' B 𝒜 β 0 = Tb ω 𝒜 β * Pj B β := by unfold Fb'; rw [neg_zero, ee_zero, one_mul]
  rw [integral_neg, integral_const_mul_of_integrable (F_int B 𝒜 β), e0, zero_sub] at h
  rw [yb_def, mul_neg, h]
theorem yb_kB : yb B 𝒜 β * kB κ β = 0 := by rw [← yb_Pb, mul_assoc, Pb_kB, mul_zero]

/-- **`[∑_x k_x, y_b] = - T_b P_b`.** -/
theorem yb_comm : (∑ x : Blk L, emB x (kk κ)) * yb B 𝒜 β - yb B 𝒜 β * ∑ x : Blk L, emB x (kk κ) = -(Tb ω 𝒜 β * Pj B β) := by
  have h1 : ∑ x : Blk L, emB x (kk κ) = kB κ β + ∑ x ∈ (univ.erase β.1).erase (nx β), (emB x (kk κ) : Mat (Blk L ×ₗ A)) := by
    unfold kB
    rw [← add_sum_erase _ _ (mem_univ β.1), ← add_sum_erase _ _ (mem_erase.2 ⟨(nx_ne β).symm, mem_univ (nx β)⟩), add_assoc]
  have h2 : Commute (∑ x ∈ (univ.erase β.1).erase (nx β), (emB x (kk κ) : Mat (Blk L ×ₗ A))) (yb B 𝒜 β) := Commute.sum_left _ _ _ fun x hx => by
    obtain ⟨hx1, hx2⟩ := mem_erase.1 hx
    refine (Loc_comm (Z := {x}) (Z' := {β.1, nx β}) ?_ (emB_loc x (Ev_blk κ)) (yb_loc B 𝒜 β))
    rw [disjoint_singleton_left, mem_insert, mem_singleton, not_or]; exact ⟨(mem_erase.1 hx2).1, hx1⟩
  rw [h1, add_mul, mul_add, h2.eq, kB_yb, yb_kB, zero_add]; abel
end bond
end EF

#print axioms EF.yb_comm
#print axioms EF.yb_norm
