/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.Block
import Electrons.OneOrbitalTorus

/-!
# General blocks: one reflection, the lowest energy, and the torus

`Act W X Z Y`: the operator `X` acts on the matrix `Ψ` of a state as `Z Ψ Y`.  `block_diamagnetic`: `E(0) ≤ E(A)` on the torus for every gauge field,
every block with the hypotheses of `Electrons/Block.lean` and every hopping strength `J_σ ≥ 0`: this is inequality (5.10) of the paper with `h = 0`.
-/

open Matrix Finset
open scoped ComplexConjugate ComplexOrder MatrixOrder

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section act
variable {Λ Λ' A σ : Type} [Fintype Λ] [LinearOrder Λ] [Fintype Λ'] [LinearOrder Λ'] [Fintype A] [LinearOrder A] [Fintype σ]
  {r : Λ → Λ} {e : Λ → ℝ} {R : Matrix A A ℝ}

/-- `X` acts on the matrix `Ψ` of a state as `Z Ψ Y`. -/
def Act (W : Fb Λ Λ' A r e R) (X : Mat (Λ ×ₗ A)) (Z Y : Mat (Λ' ×ₗ A)) : Prop := ∀ ψ, W.F (X *ᵥ ψ) = Z * W.F ψ * Y

variable {W : Fb Λ Λ' A r e R} {X X' : Mat (Λ ×ₗ A)} {Z Z' Y Y' : Mat (Λ' ×ₗ A)}

theorem Act.mul (h : Act W X Z Y) (k : Act W X' Z' Y') : Act W (X * X') (Z * Z') (Y' * Y) := fun ψ => by
  rw [← mulVec_mulVec, h, k]; simp only [mul_assoc]
theorem Act.addL (h : Act W X Z 1) (k : Act W X' Z' 1) : Act W (X + X') (Z + Z') 1 := fun ψ => by
  rw [add_mulVec, map_add, h, k]; simp only [mul_one, add_mul]
theorem Act.addR (h : Act W X 1 Y) (k : Act W X' 1 Y') : Act W (X + X') 1 (Y + Y') := fun ψ => by
  rw [add_mulVec, map_add, h, k]; simp only [one_mul, mul_add]
theorem Act.smulL (z : ℂ) (h : Act W X Z Y) : Act W (z • X) (z • Z) Y := fun ψ => by
  rw [smul_mulVec, map_smul, h, smul_mul_assoc, smul_mul_assoc]
theorem Act.smulR (z : ℂ) (h : Act W X Z Y) : Act W (z • X) Z (z • Y) := fun ψ => by
  rw [smul_mulVec, map_smul, h, mul_smul_comm]
theorem Act.one : Act W 1 1 1 := fun ψ => by rw [one_mulVec, one_mul, mul_one]
theorem Act.sumL {ι : Type} (s : Finset ι) {X : ι → Mat (Λ ×ₗ A)} {Z : ι → Mat (Λ' ×ₗ A)} (h : ∀ i, Act W (X i) (Z i) Y) :
    Act W (∑ i ∈ s, X i) (∑ i ∈ s, Z i) Y := fun ψ => by
  rw [sum_mulVec, map_sum, sum_mul, sum_mul]; exact sum_congr rfl fun i _ => h i ψ
theorem Act.sumR {ι : Type} (s : Finset ι) {X : ι → Mat (Λ ×ₗ A)} {Y : ι → Mat (Λ' ×ₗ A)} (h : ∀ i, Act W (X i) Z (Y i)) :
    Act W (∑ i ∈ s, X i) Z (∑ i ∈ s, Y i) := fun ψ => by
  rw [sum_mulVec, map_sum, mul_sum]; exact sum_congr rfl fun i _ => h i ψ
theorem Act.H (h : Act W X Z Y) : Act W Xᴴ Zᴴ Yᴴ := fun ψ => ext_iff_trace_mul_left.2 fun Φ => by
  have k : trace (Φᴴᴴ * W.F (Xᴴ *ᵥ ψ)) = trace ((W.F (X *ᵥ W.G Φᴴ))ᴴ * W.F ψ) := by
    conv_lhs => rw [← W.FG Φᴴ]
    rw [← W.inner, ← W.inner, star_mulVec, dotProduct_mulVec]
  rw [conjTranspose_conjTranspose, h, W.FG, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at k
  rw [k, mul_assoc, trace_mul_comm]; simp only [mul_assoc]

theorem Act.evL (h : Act W X Z 1) (ψ : Finset (Λ ×ₗ A) → ℂ) : ev ψ X = trace (W.F ψ * (W.F ψ)ᴴ * Z) := by
  unfold ev; rw [W.inner, h, mul_one, ← mul_assoc, trace_mul_comm, ← mul_assoc]
theorem Act.evR (h : Act W X 1 Y) (ψ : Finset (Λ ×ₗ A) → ℂ) : ev ψ X = trace ((W.F ψ)ᴴ * W.F ψ * Y) := by
  unfold ev; rw [W.inner, h, one_mul, ← mul_assoc]

/-! ### Letters -/
theorem P_odd {ι : Type} [Fintype ι] (f : ι → ℝ) (i : ι → Λ' ×ₗ A) : P * (∑ j, (f j : ℂ) • a (i j)) = -((∑ j, (f j : ℂ) • a (i j)) * P) := by
  rw [mul_sum, sum_mul, ← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by rw [mul_smul_comm, P_a, smul_neg, smul_mul_assoc]
theorem PP {u v : Mat (Λ' ×ₗ A)} (hu : P * u = -(u * P)) (hv : P * v = -(v * P)) : P * u * (vᴴ * P) = u * vᴴ := by
  have hv' : P * vᴴ = -(vᴴ * P) := by
    have := congrArg conjTranspose hv
    rw [conjTranspose_mul, conjTranspose_neg, conjTranspose_mul, P_H] at this
    rw [this, neg_neg]
  calc P * u * (vᴴ * P) = -(u * (P * vᴴ) * P) := by rw [hu]; simp only [neg_mul, mul_assoc]
    _ = u * vᴴ * (P * P) := by rw [hv']; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
    _ = _ := by rw [P_sq, mul_one]

/-- The renamed letter. -/
def cr (R : Matrix A A ℝ) (x : Λ') (α : A) : Mat (Λ' ×ₗ A) := ∑ β, (R α β : ℂ) • cB x β

theorem act_l (x : Λ') (α : A) : Act W (cB (W.ι x) α) (cB x α) 1 := fun ψ => by rw [W.fl, mul_one]
theorem act_r (x : Λ') (α : A) : Act W (cB (r (W.ι x)) α) P ((e (W.ι x) : ℂ) • (P * cr R x α)) := fun ψ => by rw [W.fr, mul_smul_comm]; rfl

theorem orb_l (ω : σ → A → ℝ) (x : Λ') (τ : σ) : Act W (orb ω (W.ι x) τ) (orb ω x τ) 1 := .sumL _ fun α => (act_l x α).smulL _
theorem orb_r {ω : σ → A → ℝ} (hω : ∀ τ β, ∑ α, ω τ α * R α β = ω τ β) (x : Λ') (τ : σ) :
    Act W (orb ω (r (W.ι x)) τ) P ((e (W.ι x) : ℂ) • (P * orb ω x τ)) := by
  have h := Act.sumR univ fun α => (act_r (W := W) x α).smulR (ω τ α : ℂ)
  have e1 : ∑ α, (ω τ α : ℂ) • (e (W.ι x) : ℂ) • (P * cr R x α) = (e (W.ι x) : ℂ) • (P * orb ω x τ) := by
    have e2 : orb ω x τ = ∑ α, (ω τ α : ℂ) • cr R x α := by
      unfold orb cr
      simp only [smul_sum, smul_smul]
      rw [sum_comm]
      refine sum_congr rfl fun β _ => ?_
      rw [← sum_smul]; congr 1; rw [← hω τ β]; push_cast; rfl
    rw [e2, mul_sum, smul_sum]
    exact sum_congr rfl fun α _ => by rw [mul_smul_comm, smul_comm]
  rw [e1] at h; exact h

/-- Two letters on the right half. -/
theorem two_r {X₁ X₂ : Mat (Λ ×ₗ A)} {u v : Mat (Λ' ×ₗ A)} {e₁ e₂ : ℝ} (hu : P * u = -(u * P)) (hv : P * v = -(v * P))
    (h₁ : Act W X₁ P ((e₁ : ℂ) • (P * u))) (h₂ : Act W X₂ P ((e₂ : ℂ) • (P * v))) : Act W (X₁ᴴ * X₂) 1 (((e₁ * e₂ : ℝ) : ℂ) • (v * uᴴ)) := by
  have h := h₁.H.mul h₂
  rw [P_H, P_sq, conjTranspose_smul, conjTranspose_mul, P_H, RCLike.star_def, Complex.conj_ofReal, smul_mul_smul_comm, PP hv hu,
    ← Complex.ofReal_mul, mul_comm e₂] at h
  exact h

theorem P_orb (ω : σ → A → ℝ) (x : Λ') (τ : σ) : P * orb ω x τ = -(orb ω x τ * P) := P_odd (ω τ) fun α => toLex (x, α)
theorem P_cr (x : Λ') (α : A) : P * cr R x α = -(cr R x α * P) := P_odd (R α) fun β => toLex (x, β)

/-! ### The block operator -/
omit [Fintype A] [LinearOrder A] in
theorem coe_smul' {m : Type} (t : ℝ) (M : Matrix m m ℂ) : t • M = (t : ℂ) • M := by ext i j; simp

theorem blk_l (κ : FreeAlgebra ℝ (A × A)) (x : Λ') : Act W (blk (cB (W.ι x)) κ) (blk (cB x) κ) 1 := by
  induction κ using FreeAlgebra.induction with
  | grade0 t => rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, coe_smul', coe_smul']; exact Act.one.smulL _
  | grade1 p =>
    have h := (act_l (W := W) x p.1).H.mul (act_l x p.2)
    rw [conjTranspose_one, one_mul] at h
    unfold blk; rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]; exact h
  | mul κ κ' h h' => rw [map_mul, map_mul]; have := h.mul h'; rwa [one_mul] at this
  | add κ κ' h h' => rw [map_add, map_add]; exact h.addL h'

theorem blk_r_aux (he : ∀ x, e x * e x = 1) (κ : FreeAlgebra ℝ (A × A)) (x : Λ') :
    Act W (blk (cB (r (W.ι x))) κ) 1 (blk (fun α => ∑ β, (R α β : ℂ) • (cB x β)ᴴ) κ)ᴴ := by
  induction κ using FreeAlgebra.induction with
  | grade0 t =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, coe_smul', coe_smul', conjTranspose_smul,
      conjTranspose_one, RCLike.star_def, Complex.conj_ofReal]; exact Act.one.smulR _
  | grade1 p =>
    have h := two_r (P_cr x p.1) (P_cr x p.2) (act_r (W := W) x p.1) (act_r (W := W) x p.2)
    rw [he, Complex.ofReal_one, one_smul] at h
    have e1 : ∀ α, (∑ β, (R α β : ℂ) • (cB x β)ᴴ) = (cr R x α)ᴴ := fun α => by
      unfold cr; rw [conjTranspose_sum]; exact sum_congr rfl fun β _ => by rw [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal]
    unfold blk; simp only [FreeAlgebra.lift_ι_apply, e1, conjTranspose_mul, conjTranspose_conjTranspose]
    exact h
  | mul κ κ' h h' => rw [map_mul, map_mul, conjTranspose_mul]; have := h.mul h'; rwa [one_mul] at this
  | add κ κ' h h' => rw [map_add, map_add, conjTranspose_add]; exact h.addR h'

/-- **The block operator of a mirror block acts from the right as the same operator.** -/
theorem blk_r (he : ∀ x, e x * e x = 1) {κ : FreeAlgebra ℝ (A × A)} (hκ : Herm κ) (hph : PHsym R κ) (x : Λ') :
    Act W (blk (cB (r (W.ι x))) κ) 1 (blk (cB x) κ) := by
  have h := blk_r_aux (W := W) he κ x
  rwa [hph _ _ (car_cB x), hκ _ _ (car_cB x)] at h

/-! ### Bonds -/
theorem Kb_l (ω : σ → A → ℝ) (J : σ → ℝ) (x y : Λ') (s : ℝ) (u : ℂ) : Act W (Kb ω J (W.ι x) (W.ι y) s u) (Kb ω J x y s u) 1 := by
  have h1 : Act W (hB ω J (W.ι x) (W.ι y)) (hB ω J x y) 1 := .sumL _ fun τ => by
    have h := (orb_l (W := W) ω x τ).H.mul (orb_l ω y τ)
    rw [conjTranspose_one, one_mul] at h; exact h.smulL _
  have h2 := h1.smulL u
  have h3 := h2.H; rw [conjTranspose_one] at h3
  have h4 := ((h2.addL h3).smulL (s : ℂ)).smulL (-1)
  unfold Kb; rwa [neg_one_smul ℂ, neg_one_smul ℂ] at h4

theorem Kb_r {ω : σ → A → ℝ} (hω : ∀ τ β, ∑ α, ω τ α * R α β = ω τ β) (J : σ → ℝ) {x y : Λ'} (h : x ≠ y) (s : ℝ) (u : ℂ) :
    Act W (Kb ω J (r (W.ι x)) (r (W.ι y)) s u) 1 (Kb ω J x y (-(e (W.ι x) * e (W.ι y)) * s) u) := by
  have h1 : Act W (hB ω J (r (W.ι x)) (r (W.ι y))) 1 (((-(e (W.ι x) * e (W.ι y)) : ℝ) : ℂ) • hB ω J x y) := by
    have k := Act.sumR univ fun τ => (two_r (P_orb ω x τ) (P_orb ω y τ) (orb_r (W := W) hω x τ) (orb_r hω y τ)).smulR (J τ : ℂ)
    have e1 : ∑ τ, (J τ : ℂ) • ((e (W.ι x) * e (W.ι y) : ℝ) : ℂ) • (orb ω y τ * (orb ω x τ)ᴴ) = ((-(e (W.ι x) * e (W.ι y)) : ℝ) : ℂ) • hB ω J x y := by
      unfold hB; rw [smul_sum]
      exact sum_congr rfl fun τ _ => by rw [orb_anti ω h, smul_comm, smul_neg, smul_neg, Complex.ofReal_neg, neg_smul]
    rw [e1] at k; exact k
  have h2 := h1.smulR u
  have h3 := h2.H; rw [conjTranspose_one] at h3
  have h4 := ((h2.addR h3).smulR (s : ℂ)).smulR (-1)
  have e1 : (s : ℂ) • (u • ((-(e (W.ι x) * e (W.ι y)) : ℝ) : ℂ) • hB ω J x y + (u • ((-(e (W.ι x) * e (W.ι y)) : ℝ) : ℂ) • hB ω J x y)ᴴ)
      = ((-(e (W.ι x) * e (W.ι y)) * s : ℝ) : ℂ) • (u • hB ω J x y + (u • hB ω J x y)ᴴ) := by
    rw [smul_comm u, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, ← smul_add, smul_smul, ← Complex.ofReal_mul]
    congr 2; ring
  rw [e1, neg_one_smul ℂ, neg_one_smul ℂ] at h4
  exact h4

/-- The energy of a bond that crosses. -/
theorem ev_x {ω : σ → A → ℝ} (hω : ∀ τ β, ∑ α, ω τ α * R α β = ω τ β) (J : σ → ℝ) (x : Λ') {s : ℝ} (hs : s * e (W.ι x) = 1) (u : ℂ)
    (ψ : Finset (Λ ×ₗ A) → ℂ) : (ev ψ (Kb ω J (W.ι x) (r (W.ι x)) s u)).re
      = -∑ τ, J τ * (2 * (u * trace ((W.F ψ)ᴴ * ((orb ω x τ)ᴴ * P) * W.F ψ * ((orb ω x τ)ᴴ * P)ᴴ)).re) := by
  have h1 : ∀ τ, ev ψ ((orb ω (W.ι x) τ)ᴴ * orb ω (r (W.ι x)) τ)
      = e (W.ι x) * trace ((W.F ψ)ᴴ * ((orb ω x τ)ᴴ * P) * W.F ψ * ((orb ω x τ)ᴴ * P)ᴴ) := fun τ => by
    have h := (orb_l (W := W) ω x τ).H.mul (orb_r hω x τ)
    unfold ev
    rw [W.inner, h, conjTranspose_one, mul_one, conjTranspose_mul, conjTranspose_conjTranspose, P_H]
    simp only [mul_smul_comm, trace_smul, smul_eq_mul, mul_assoc]
  unfold Kb
  rw [ev_neg, ev_smul, ev_add, ev_H, Complex.neg_re, Complex.re_ofReal_mul, Complex.add_re, Complex.conj_re, ev_smul]
  unfold hB
  rw [ev_sum, mul_sum, Complex.re_sum]
  congr 1
  rw [← two_mul, mul_sum, mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  rw [ev_smul, h1]
  generalize trace ((W.F ψ)ᴴ * ((orb ω x τ)ᴴ * P) * W.F ψ * ((orb ω x τ)ᴴ * P)ᴴ) = z
  rw [show u * ((J τ : ℂ) * ((e (W.ι x) : ℂ) * z)) = ((J τ * e (W.ι x) : ℝ) : ℂ) * (u * z) by push_cast; ring, Complex.re_ofReal_mul]
  linear_combination (2 * J τ * (u * z).re) * hs
end act

section model
variable {Λ A σ : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A] [LinearOrder A] [Fintype σ] {B : Type} [Fintype B] {p q' : B → Λ} {s : B → ℝ}

/-- Blocks and hopping between them, with the phase `d b` on the bond `b`. -/
def Hb (κ : FreeAlgebra ℝ (A × A)) (ω : σ → A → ℝ) (J : σ → ℝ) (p q' : B → Λ) (s : B → ℝ) (d : B → ℂ) : Mat (Λ ×ₗ A) :=
  ∑ i, Kb ω J (p i) (q' i) (s i) (d i) + ∑ x, blk (cB x) κ

theorem Hb_H {κ : FreeAlgebra ℝ (A × A)} (hκ : Herm κ) (ω : σ → A → ℝ) (J : σ → ℝ) (d : B → ℂ) : (Hb κ ω J p q' s d).IsHermitian := by
  unfold IsHermitian Hb
  rw [conjTranspose_add, conjTranspose_sum, conjTranspose_sum, sum_congr rfl fun i _ => Kb_H ω J (p i) (q' i) (s i) (d i),
    sum_congr rfl fun x _ => hκ _ _ (car_cB x)]

theorem cu {u : ℂ} (hu : Complex.normSq u = 1) : Complex.normSq (conj u) = 1 := by rw [Complex.normSq_conj, hu]

/-- **One reflection**, general blocks. -/
theorem halving_b {κ : FreeAlgebra ℝ (A × A)} (hκ : Herm κ) {R : Matrix A A ℝ} (hR : R * Rᵀ = 1) (hph : PHsym R κ) {ω : σ → A → ℝ}
    (hω : ∀ τ β, ∑ α, ω τ α * R α β = ω τ β) {J : σ → ℝ} (hJ : ∀ τ, 0 ≤ J τ) (hpq : ∀ i, p i ≠ q' i) (K : Cut p q' s) {d : B → ℂ}
    (hd : ∀ i, Complex.normSq (d i) = 1) (ψ : Finset (Λ ×ₗ A) → ℂ) :
    ∃ φ χ : Finset (Λ ×ₗ A) → ℂ, (ev φ 1).re = (ev ψ 1).re ∧ (ev χ 1).re = (ev ψ 1).re ∧
      (ev φ (Hb κ ω J p q' s (K.C.dL 1 conj d))).re + (ev χ (Hb κ ω J p q' s (K.C.dR 1 conj d))).re ≤ 2 * (ev ψ (Hb κ ω J p q' s d)).re := by
  obtain ⟨Λ', i1, i2, W, hW⟩ := exists_fb K.R K.e K.he hR
  obtain ⟨L, Q, hL, hQ, h1, h2, hP⟩ := XYT.polar (W.F ψ)
  have kL : W.F (W.G L) * (W.F (W.G L))ᴴ = W.F ψ * (W.F ψ)ᴴ := by rw [W.FG, hL.eq, h1]
  have kL' : (W.F (W.G L))ᴴ * W.F (W.G L) = W.F ψ * (W.F ψ)ᴴ := by rw [W.FG, hL.eq, h1]
  have kQ : W.F (W.G Q) * (W.F (W.G Q))ᴴ = (W.F ψ)ᴴ * W.F ψ := by rw [W.FG, hQ.eq, h2]
  have kQ' : (W.F (W.G Q))ᴴ * W.F (W.G Q) = (W.F ψ)ᴴ * W.F ψ := by rw [W.FG, hQ.eq, h2]
  have left : ∀ i {x y : Λ'} (_ : W.ι x = p i) (_ : W.ι y = q' i) (v : ℂ) (χ : Finset (Λ ×ₗ A) → ℂ),
      (ev χ (Kb ω J (p i) (q' i) (s i) v)).re = (trace (W.F χ * (W.F χ)ᴴ * Kb ω J x y (s i) v)).re := fun i x y hx hy v χ => by
    rw [← hx, ← hy, (Kb_l (W := W) ω J x y (s i) v).evL χ]
  have right : ∀ i (_ : K.C.side i = -1) {x y : Λ'} (_ : W.ι x = p i) (_ : W.ι y = q' i) (v : ℂ) (χ : Finset (Λ ×ₗ A) → ℂ),
      (ev χ (Kb ω J (p (K.C.θ i)) (q' (K.C.θ i)) (s (K.C.θ i)) v)).re
        = (trace ((W.F χ)ᴴ * W.F χ * Kb ω J x y (s i) (K.C.tw conj i v))).re := fun i hs x y hx hy v χ => by
    have h1 := K.ends i
    have h2 := K.gl i hs
    have hne : x ≠ y := fun h => hpq i (by rw [← hx, ← hy, h])
    rw [← hx, ← hy] at h1 h2
    unfold BRefl.tw
    split_ifs at h1 ⊢
    · have k := (Kb_r (W := W) hω J hne.symm (s (K.C.θ i)) v).evR χ
      rw [h1.1, h1.2, k, mul_comm (K.e _) (K.e _), ← h2, ← Kb_flip ω J x y (s i) (conj v), Complex.conj_conj]
    · have k := (Kb_r (W := W) hω J hne (s (K.C.θ i)) v).evR χ
      rw [h1.1, h1.2, k, ← h2]
  have cross : ∀ (i : B) (x : Λ') (_ : s i * K.e (W.ι x) = 1) (v : ℂ) (_ : Complex.normSq v = 1),
      (ev (W.G L) (Kb ω J (W.ι x) (K.R.r (W.ι x)) (s i) 1)).re + (ev (W.G Q) (Kb ω J (W.ι x) (K.R.r (W.ι x)) (s i) 1)).re
        ≤ 2 * (ev ψ (Kb ω J (W.ι x) (K.R.r (W.ι x)) (s i) v)).re := fun i x hs v hv => by
    rw [ev_x hω J x hs, ev_x hω J x hs, ev_x hω J x hs, W.FG, W.FG, hL.eq, hQ.eq, ← neg_add, mul_neg, neg_le_neg_iff, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun τ _ => ?_
    have k := mul_le_mul_of_nonneg_left (hop_cross hP ((orb ω x τ)ᴴ * P) hv) (hJ τ)
    simp only [one_mul]
    linarith
  have htw : ∀ i (v : ℂ), K.C.tw conj (K.C.θ i) (K.C.tw conj i v) = v := fun i v => by
    unfold BRefl.tw; rw [K.C.rev_θ]; split_ifs
    · exact Complex.conj_conj v
    · rfl
  have bonds : ∀ i, (ev (W.G L) (Kb ω J (p i) (q' i) (s i) (K.C.dL 1 conj d i))).re + (ev (W.G Q) (Kb ω J (p i) (q' i) (s i) (K.C.dR 1 conj d i))).re
      ≤ (ev ψ (Kb ω J (p i) (q' i) (s i) (d i))).re + (ev ψ (Kb ω J (p (K.C.θ i)) (q' (K.C.θ i)) (s (K.C.θ i)) (d (K.C.θ i)))).re := by
    intro i
    rcases K.C.tri i with hs | hs | hs
    · obtain ⟨x, hx⟩ := (hW _).1 (K.sl i hs).1
      obtain ⟨y, hy⟩ := (hW _).1 (K.sl i hs).2
      rw [BRefl.dL_l hs, BRefl.dR_l hs, right i hs hx hy, left i hx hy, left i hx hy, left i hx hy, kL, kQ]
    · rw [BRefl.dL_0 hs, BRefl.dR_0 hs]
      obtain ⟨e1, e2⟩ := K.sz i hs
      rw [e2, ← two_mul]
      by_cases hl : K.R.left (p i) = true
      · obtain ⟨x, hx⟩ := (hW _).1 hl
        have := cross i x (by rw [hx]; exact K.gz i hs _ (Or.inl rfl) hl) (d i) (hd i)
        rwa [hx, ← e1] at this
      · have hl' : K.R.left (q' i) = true := by rw [e1]; exact K.R.r_left hl
        have e4 : p i = K.R.r (q' i) := by rw [e1, K.R.rr]
        obtain ⟨x, hx⟩ := (hW _).1 hl'
        have := cross i x (by rw [hx]; exact K.gz i hs _ (Or.inr rfl) hl') (conj (d i)) (cu (hd i))
        rw [hx, ← e4, Kb_flip] at this
        have f1 : Kb ω J (q' i) (p i) (s i) 1 = Kb ω J (p i) (q' i) (s i) 1 := by rw [← Kb_flip ω J (p i) (q' i), map_one]
        rwa [f1] at this
    · obtain ⟨i0, rfl⟩ : ∃ i0, i = K.C.θ i0 := ⟨K.C.θ i, (K.C.θθ i).symm⟩
      have hs0 : K.C.side i0 = -1 := by rw [K.C.side_θ] at hs; rw [← neg_neg (K.C.side i0), hs]
      obtain ⟨x, hx⟩ := (hW _).1 (K.sl i0 hs0).1
      obtain ⟨y, hy⟩ := (hW _).1 (K.sl i0 hs0).2
      have t1 := htw (K.C.θ i0) (d i0)
      rw [K.C.θθ] at t1
      rw [BRefl.dL_r hs, BRefl.dR_r hs, K.C.θθ, right i0 hs0 hx hy, right i0 hs0 hx hy, right i0 hs0 hx hy, t1, kL', kQ', left i0 hx hy, add_comm]
  have sites : ∀ x : Λ, (ev (W.G L) (blk (cB x) κ)).re + (ev (W.G Q) (blk (cB x) κ)).re
      = (ev ψ (blk (cB x) κ)).re + (ev ψ (blk (cB (K.R.r x)) κ)).re := by
    intro x
    by_cases hl : K.R.left x = true
    · obtain ⟨x', rfl⟩ := (hW _).1 hl
      rw [(blk_l (W := W) κ x').evL, (blk_l (W := W) κ x').evL, (blk_l (W := W) κ x').evL, (blk_r (W := W) K.he hκ hph x').evR, kL, kQ]
    · obtain ⟨x', hx⟩ := (hW _).1 (K.R.r_left hl)
      have e1 : x = K.R.r (W.ι x') := by rw [hx, K.R.rr]
      rw [e1, K.R.rr, (blk_r (W := W) K.he hκ hph x').evR, (blk_r (W := W) K.he hκ hph x').evR, (blk_r (W := W) K.he hκ hph x').evR,
        (blk_l (W := W) κ x').evL, kL', kQ', add_comm]
  refine ⟨W.G L, W.G Q, ?_, ?_, ?_⟩
  · rw [(Act.one (W := W)).evL, (Act.one (W := W)).evL, kL]
  · rw [(Act.one (W := W)).evL, (Act.one (W := W)).evR, kQ]
  · have tot : ∀ (χ : Finset (Λ ×ₗ A) → ℂ) (d' : B → ℂ), (ev χ (Hb κ ω J p q' s d')).re
        = ∑ i, (ev χ (Kb ω J (p i) (q' i) (s i) (d' i))).re + ∑ x, (ev χ (blk (cB x) κ)).re := fun χ d' => by
      unfold Hb; rw [ev_add, ev_sum, ev_sum, Complex.add_re, Complex.re_sum, Complex.re_sum]
    have b1 := sum_le_sum fun i (_ : i ∈ univ) => bonds i
    have s1 := sum_congr rfl fun x (_ : x ∈ (univ : Finset Λ)) => sites x
    have b2 : ∑ i, (ev ψ (Kb ω J (p (K.C.θ i)) (q' (K.C.θ i)) (s (K.C.θ i)) (d (K.C.θ i)))).re = ∑ i, (ev ψ (Kb ω J (p i) (q' i) (s i) (d i))).re :=
      Equiv.sum_comp (Function.Involutive.toPerm K.C.θ K.C.θθ) fun i => (ev ψ (Kb ω J (p i) (q' i) (s i) (d i))).re
    have s2 : ∑ x, (ev ψ (blk (cB (K.R.r x)) κ)).re = ∑ x, (ev ψ (blk (cB x) κ)).re :=
      Equiv.sum_comp (Function.Involutive.toPerm K.R.r K.R.rr) fun x => (ev ψ (blk (cB x) κ)).re
    rw [sum_add_distrib, sum_add_distrib, b2] at b1
    rw [sum_add_distrib, sum_add_distrib, s2] at s1
    rw [tot, tot, tot]
    linarith

/-- **General blocks: the lowest energy with any phases is at least the one with the reference signs only.** -/
theorem block_ground_min {κ : FreeAlgebra ℝ (A × A)} (hκ : Herm κ) {R : Matrix A A ℝ} (hR : R * Rᵀ = 1) (hph : PHsym R κ) {ω : σ → A → ℝ}
    (hω : ∀ τ β, ∑ α, ω τ α * R α β = ω τ β) {J : σ → ℝ} (hJ : ∀ τ, 0 ≤ J τ) (hpq : ∀ i, p i ≠ q' i) {ι : Type} (K : ι → Cut p q' s)
    (cov : ∀ i, ∃ k, (K k).C.side i = 0) (d : B → ℂ) (hd : ∀ i, Complex.normSq (d i) = 1) {E₀ : ℝ}
    (h₀ : ∀ ψ, E₀ * (ev ψ 1).re ≤ (ev ψ (Hb κ ω J p q' s fun _ => 1)).re) (ψ : Finset (Λ ×ₗ A) → ℂ) :
    E₀ * (ev ψ 1).re ≤ (ev ψ (Hb κ ω J p q' s d)).re := by
  choose E hE hE' using fun d' : B → ℂ => exists_low (Hb_H (p := p) (q' := q') (s := s) hκ ω J d')
  have key := fewest (fun k => (K k).C) (1 : ℂ) conj (fun v => Complex.normSq v = 1) (by simp) (map_one _) (fun v hv => cu hv)
    (fun v _ => Complex.conj_conj v) cov E (fun k d' hd' => by
      obtain ⟨χ, hχ, hχ'⟩ := hE' d'
      obtain ⟨φ₁, φ₂, n1, n2, h3⟩ := halving_b hκ hR hph hω hJ hpq (K k) hd' χ
      have a1 := hE ((K k).C.dL 1 conj d') φ₁
      have a2 := hE ((K k).C.dR 1 conj d') φ₂
      rw [n1] at a1; rw [n2] at a2; rw [hχ'] at h3
      refine le_of_mul_le_mul_right ?_ (ev_one_pos hχ)
      linarith) d hd
  obtain ⟨χ, hχ, hχ'⟩ := hE' fun _ => 1
  have a1 := h₀ χ
  rw [hχ'] at a1
  have a2 := le_of_mul_le_mul_right a1 (ev_one_pos hχ)
  exact le_trans (mul_le_mul_of_nonneg_right (a2.trans key) (ev_one_nonneg ψ)) (hE d ψ)
end model

section torus
open GD
variable {d : ℕ} {L : Fin d → ℕ} [hn : ∀ μ, NeZero (L μ)] {A σ : Type} [Fintype A] [LinearOrder A] [Fintype σ]

/-- **Blocks on the torus in the field `A`** (equation (2.2) of the paper, with the block operator `κ`, contact orbitals `ω`, hopping strengths `J`):
`H_A = ∑_B κ_B - ∑_β s_β ∑_σ J_σ (e^{iA_β/2} a*_{B,σ} a_{B',σ} + e^{-iA_β/2} a*_{B',σ} a_{B,σ})`, `β = (B → B')`. -/
def HA (κ : FreeAlgebra ℝ (A × A)) (ω : σ → A → ℝ) (J : σ → ℝ) (𝒜 : Bnd L → ℝ) : Mat (Blk L ×ₗ A) :=
  ∑ B, blk (cB B) κ - ∑ β : Bnd L, (sT β : ℂ) • ∑ τ, (J τ : ℂ) • (Complex.exp (Complex.I * (𝒜 β / 2)) • ((orb ω β.1 τ)ᴴ * orb ω (shift β.1 β.2) τ)
    + Complex.exp (-(Complex.I * (𝒜 β / 2))) • ((orb ω (shift β.1 β.2) τ)ᴴ * orb ω β.1 τ))

theorem Hb_eq (κ : FreeAlgebra ℝ (A × A)) (ω : σ → A → ℝ) (J : σ → ℝ) (𝒜 : Bnd L → ℝ) :
    Hb κ ω J (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) sT (fun β => Complex.exp (Complex.I * ((𝒜 β / 2 : ℝ) : ℂ))) = HA κ ω J 𝒜 := by
  unfold Hb HA
  rw [add_comm, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun β _ => ?_
  unfold Kb
  rw [conjTranspose_smul, hB_H, RCLike.star_def, conj_exp]
  unfold hB
  rw [smul_sum, smul_sum, ← sum_add_distrib]
  congr 2
  refine sum_congr rfl fun τ _ => ?_
  rw [smul_comm _ (J τ : ℂ), smul_comm _ (J τ : ℂ), ← smul_add]; push_cast; try rfl

/-- **General blocks: no gauge field on the bonds between the blocks lowers the energy.**  Every dimension, every even torus, every strength `J_σ ≥ 0`. -/
theorem block_diamagnetic {κ : FreeAlgebra ℝ (A × A)} (hκ : Herm κ) {R : Matrix A A ℝ} (hR : R * Rᵀ = 1) (hph : PHsym R κ) {ω : σ → A → ℝ}
    (hω : ∀ τ β, ∑ α, ω τ α * R α β = ω τ β) {J : σ → ℝ} (hJ : ∀ τ, 0 ≤ J τ) (𝒜 : Bnd L → ℝ) {E₀ E : ℝ}
    (h₀ : XYT.IsLowest (HA (L := L) κ ω J 0) E₀) (h : XYT.IsLowest (HA κ ω J 𝒜) E) : E₀ ≤ E := by
  have hH : ∀ 𝒜' : Bnd L → ℝ, (HA κ ω J 𝒜').IsHermitian := fun 𝒜' => by rw [← Hb_eq]; exact Hb_H hκ ω J _
  obtain ⟨ψ, h1, h2⟩ := h.1
  have h3 := block_ground_min hκ hR hph hω hJ shift_ne' (fun k : Σ μ : Fin d, ZMod (2 * L μ) => cutT k.1 k.2) cutT_cov
    (fun β => Complex.exp (Complex.I * ((𝒜 β / 2 : ℝ) : ℂ))) (fun β => exp_unit _) (E₀ := E₀) (fun χ => by
      have e1 := Hb_eq (L := L) κ ω J 0
      simp only [Pi.zero_apply, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at e1
      rw [e1]; exact lowest_le (hH 0) h₀ χ) ψ
  have h4 : ev ψ (HA κ ω J 𝒜) = E * ev ψ 1 := by rw [← ev_smul]; unfold ev; rw [h2, smul_mulVec, one_mulVec]
  rw [Hb_eq, h4, Complex.re_ofReal_mul] at h3
  exact le_of_mul_le_mul_right h3 (ev_one_pos h1)
end torus
end EF
