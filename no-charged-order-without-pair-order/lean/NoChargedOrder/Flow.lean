/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoChargedOrder.Car

/-!
# Exponentials acting on the fermion operators, and a quadratic form that does not decrease

`q v = ∑ Re (conj v₃ v₄ - conj v₁ v₂)`.  The exponential of the hopping leaves `q` unchanged (`good_kin`), the exponential of a pair
source with coefficients of non-negative real part does not decrease it (`good_ann`, `good_cre`), and the product of one source of
each kind with coefficients of positive real part increases it strictly (`strict_src`).  A product with one strict factor has a
non-zero trace (`strict_trace`).
-/

open Matrix Finset NormedSpace
open scoped ComplexConjugate Matrix.Norms.Operator

namespace NoChargedOrder

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {n : Type} [Fintype n] [DecidableEq n]

/-! ### Exponentials -/

theorem exp_mul_exp_neg (X : Matrix n n ℂ) : exp X * exp (-X) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl X)), add_neg_cancel, exp_zero]

theorem exp_neg_mul_exp (X : Matrix n n ℂ) : exp (-X) * exp X = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl X)), neg_add_cancel, exp_zero]

theorem conj_exp (X : Matrix n n ℂ) (y : ℂ → Matrix n n ℂ) (hy : ∀ s, HasDerivAt y (X * y s - y s * X) s) :
    exp X * y 0 = y 1 * exp X := by
  set g : ℂ → Matrix n n ℂ := fun s => exp (s • (-X)) * y s * exp (s • X) with hgdef
  have hg : ∀ s, HasDerivAt g 0 s := by
    intro s
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℂ) (-X) s
    have h2 := hasDerivAt_exp_smul_const' (𝕂 := ℂ) X s
    have h := (h1.fun_mul (hy s)).fun_mul h2
    refine h.congr_deriv ?_
    noncomm_ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) 1 0
  simp only [hgdef, one_smul, zero_smul, exp_zero, one_mul, mul_one] at hc
  rw [← hc, ← mul_assoc, ← mul_assoc, exp_mul_exp_neg, one_mul]

theorem exp_shift (X Y Z : Matrix n n ℂ) (h : X * Y = Y * X + Z) (hz : X * Z = Z * X) : exp X * Y = (Y + Z) * exp X := by
  have := conj_exp X (fun s => Y + s • Z) (fun s => by
    have h1 : HasDerivAt (fun s : ℂ => Y + s • Z) ((1 : ℂ) • Z) s := ((hasDerivAt_id s).smul_const Z).const_add Y
    convert h1 using 1
    rw [mul_add, add_mul, h, mul_smul_comm, smul_mul_assoc, hz, one_smul]
    abel)
  simpa using this

theorem exp_sq_zero (X : Matrix n n ℂ) (h : X * X = 0) : exp X = 1 + X := by
  set g : ℂ → Matrix n n ℂ := fun s => (1 + s • X) * exp (s • (-X)) with hgdef
  have hg : ∀ s, HasDerivAt g 0 s := by
    intro s
    have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℂ) (-X) s
    have h2 : HasDerivAt (fun s : ℂ => 1 + s • X) ((1 : ℂ) • X) s := ((hasDerivAt_id s).smul_const X).const_add 1
    have h3 := h2.fun_mul h1
    refine h3.congr_deriv ?_
    rw [one_smul, ← mul_assoc, ← add_mul, add_mul 1, smul_mul_assoc, mul_neg, mul_neg, h]
    simp
  have hc := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) 1 0
  simp only [hgdef, one_smul, zero_smul, exp_zero, add_zero, mul_one] at hc
  calc exp X = ((1 + X) * exp (-X)) * exp X := by rw [hc, one_mul]
    _ = 1 + X := by rw [mul_assoc, exp_neg_mul_exp, mul_one]

theorem exp_cov {m : Type} [Fintype m] [DecidableEq m] (φ : (m → ℂ) →ₗ[ℂ] Matrix n n ℂ) (X : Matrix n n ℂ) (D : Matrix m m ℂ)
    (h : ∀ u, X * φ u = φ u * X + φ (D *ᵥ u)) (u : m → ℂ) : exp X * φ u = φ (exp D *ᵥ u) * exp X := by
  let L : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := fun E => φ (E *ᵥ u)
      map_add' := fun E F => by rw [add_mulVec, map_add]
      map_smul' := fun r E => by rw [smul_mulVec, map_smul, RingHom.id_apply] }
  have := conj_exp X (fun s => φ (exp (s • D) *ᵥ u)) (fun s => by
    have h1 := (L.toContinuousLinearMap.hasFDerivAt (x := exp (s • D))).comp_hasDerivAt s (hasDerivAt_exp_smul_const' (𝕂 := ℂ) D s)
    have h2 : HasDerivAt (fun s : ℂ => φ (exp (s • D) *ᵥ u)) (φ ((D * exp (s • D)) *ᵥ u)) s := h1
    convert h2 using 1
    rw [h, add_sub_cancel_left, mulVec_mulVec])
  simpa using this

theorem exp_mem (S : Subalgebra ℂ (Matrix n n ℂ)) (X : Matrix n n ℂ) (hX : X ∈ S) : exp X ∈ S := by
  have hc : IsClosed (S : Set (Matrix n n ℂ)) := (Subalgebra.toSubmodule S).closed_of_finiteDimensional
  refine hc.mem_of_tendsto (exp_series_hasSum_exp' (𝕂 := ℂ) X) (Filter.Eventually.of_forall fun s => ?_)
  exact S.sum_mem fun i _ => S.smul_mem (S.pow_mem hX i) _

/-! ### Brackets -/

omit [Fintype Λ] [DecidableEq Λ] [Fintype n] [DecidableEq n] in
theorem anti_neg {a b : Matrix n n ℂ} [Fintype n] (h : a * b + b * a = 0) : a * b = -(b * a) := eq_neg_of_add_eq_zero_left h

/-- `b_x = c_{x↓} c_{x↑}` annihilates the pair of electrons at `x`. -/
def pa (c : Λ → Spin → Matrix n n ℂ) (x : Λ) : Matrix n n ℂ := c x .dn * c x .up

/-- `b*_x = c*_{x↑} c*_{x↓}` creates it. -/
def pc (d : Λ → Spin → Matrix n n ℂ) (x : Λ) : Matrix n n ℂ := d x .up * d x .dn

section Brackets
variable {c d : Λ → Spin → Matrix n n ℂ} (h : CAR c d)
include h

theorem pa_c (x y : Λ) (s : Spin) : pa c x * c y s = c y s * pa c x := by
  rw [pa, mul_assoc, anti_neg (h.cc x .up y s), mul_neg, ← mul_assoc, anti_neg (h.cc x .dn y s), neg_mul, neg_neg, mul_assoc]

theorem pc_d (x y : Λ) (s : Spin) : pc d x * d y s = d y s * pc d x := by
  rw [pc, mul_assoc, anti_neg (h.dd x .dn y s), mul_neg, ← mul_assoc, anti_neg (h.dd x .up y s), neg_mul, neg_neg, mul_assoc]

theorem cd' (x y : Λ) (s t : Spin) : c x s * d y t = (if x = y ∧ s = t then 1 else 0) - d y t * c x s :=
  eq_sub_of_add_eq (h.cd x s y t)

theorem dc' (x y : Λ) (s t : Spin) : d x s * c y t = (if y = x ∧ t = s then 1 else 0) - c y t * d x s :=
  eq_sub_of_add_eq' (h.cd y t x s)

theorem pa_dn (x y : Λ) : pa c x * d y .dn = d y .dn * pa c x + if x = y then -c x .up else 0 := by
  rw [pa, mul_assoc, cd' h, if_neg (by simp), zero_sub, mul_neg, ← mul_assoc, cd' h, sub_mul, neg_sub, mul_assoc, sub_eq_add_neg]
  congr 1
  by_cases hxy : x = y <;> simp [hxy]

theorem pa_up (x y : Λ) : pa c x * d y .up = d y .up * pa c x + if x = y then c x .dn else 0 := by
  rw [pa, mul_assoc, cd' h, mul_sub, ← mul_assoc, cd' h x y .dn .up, if_neg (show ¬(x = y ∧ Spin.dn = Spin.up) by simp), zero_sub, neg_mul, sub_neg_eq_add, mul_assoc,
    add_comm]
  congr 1
  by_cases hxy : x = y <;> simp [hxy]

theorem pc_up (x y : Λ) : pc d x * c y .up = c y .up * pc d x + if x = y then -d x .dn else 0 := by
  rw [pc, mul_assoc, dc' h, if_neg (by simp), zero_sub, mul_neg, ← mul_assoc, dc' h, sub_mul, neg_sub, mul_assoc, sub_eq_add_neg]
  congr 1
  by_cases hxy : x = y <;> simp [hxy, eq_comm]

theorem pc_dn (x y : Λ) : pc d x * c y .dn = c y .dn * pc d x + if x = y then d x .up else 0 := by
  rw [pc, mul_assoc, dc' h, mul_sub, ← mul_assoc, dc' h x y .up .dn, if_neg (show ¬(y = x ∧ Spin.dn = Spin.up) by simp), zero_sub, neg_mul, sub_neg_eq_add, mul_assoc,
    add_comm]
  congr 1
  by_cases hxy : x = y <;> simp [hxy, eq_comm]

theorem pa_sq (x : Λ) : pa c x * pa c x = 0 := by
  have h1 : c x .up * c x .up = 0 := by
    have := h.cc x .up x .up
    rw [← two_smul ℂ] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  nth_rewrite 2 [pa]
  rw [← mul_assoc, pa_c h, mul_assoc, pa, mul_assoc, h1, mul_zero, mul_zero]

theorem pc_sq (x : Λ) : pc d x * pc d x = 0 := by
  have h1 : d x .dn * d x .dn = 0 := by
    have := h.dd x .dn x .dn
    rw [← two_smul ℂ] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  nth_rewrite 2 [pc]
  rw [← mul_assoc, pc_d h, mul_assoc, pc, mul_assoc, h1, mul_zero, mul_zero]

theorem pa_comm (x y : Λ) : pa c x * pa c y = pa c y * pa c x := by
  conv_lhs => rw [pa.eq_def c y]
  rw [← mul_assoc, pa_c h, mul_assoc, pa_c h, ← mul_assoc, ← pa]

theorem pc_comm (x y : Λ) : pc d x * pc d y = pc d y * pc d x := by
  conv_lhs => rw [pc.eq_def d y]
  rw [← mul_assoc, pc_d h, mul_assoc, pc_d h, ← mul_assoc, ← pc]

end Brackets

theorem lin_bracket (a e k : Λ → Matrix n n ℂ) (h : ∀ x y, a x * e y = e y * a x + if x = y then k x else 0) (f g : Λ → ℂ) :
    lin a f * lin e g = lin e g * lin a f + lin k (f * g) := by
  rw [lin_apply, lin_apply, sum_mul_sum, sum_mul_sum, sum_comm (s := univ) (t := univ) (f := fun i j => (g i • e i) * (f j • a j)),
    lin_apply, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have : ∀ y, (f x • a x) * (g y • e y) = (g y • e y) * (f x • a x) + if x = y then (f x * g x) • k x else 0 := by
    intro y
    rw [smul_mul_smul_comm, smul_mul_smul_comm, h, smul_add, mul_comm (g y)]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  simp_rw [this, sum_add_distrib]
  simp

theorem lin_commute (a e : Λ → Matrix n n ℂ) (h : ∀ x y, a x * e y = e y * a x) (f g : Λ → ℂ) :
    lin a f * lin e g = lin e g * lin a f := by
  have := lin_bracket a e 0 (fun x y => by simp [h]) f g
  simpa [lin_apply] using this

/-- `∑ h_x b_x`. -/
def ann (c : Λ → Spin → Matrix n n ℂ) (h : Λ → ℂ) : Matrix n n ℂ := lin (pa c) h
/-- `∑ h_x b*_x`. -/
def cre (d : Λ → Spin → Matrix n n ℂ) (h : Λ → ℂ) : Matrix n n ℂ := lin (pc d) h

/-- Action of `exp (∑ h_x b_x)`. -/
def Mann (h : Λ → ℂ) : Coef Λ →ₗ[ℂ] Coef Λ where
  toFun v := (v.1 - h * v.2.1, v.2.1, v.2.2.1 + h * v.2.2.2, v.2.2.2)
  map_add' v w := by ext x <;> simp <;> ring
  map_smul' r v := by ext x <;> simp <;> ring

/-- Action of `exp (∑ h_x b*_x)`. -/
def Mcre (h : Λ → ℂ) : Coef Λ →ₗ[ℂ] Coef Λ where
  toFun v := (v.1, v.2.1 - h * v.1, v.2.2.1, v.2.2.2 + h * v.2.2.1)
  map_add' v w := by ext x <;> simp <;> ring
  map_smul' r v := by ext x <;> simp <;> ring

omit [DecidableEq Λ] [DecidableEq n] in
theorem lin_neg_fun (a : Λ → Matrix n n ℂ) (f : Λ → ℂ) : lin (fun x => -a x) f = lin a (-f) := by simp [lin_apply]

theorem exp_ann {c d : Λ → Spin → Matrix n n ℂ} (hC : CAR c d) (h : Λ → ℂ) (v : Coef Λ) :
    exp (ann c h) * Phi c d v = Phi c d (Mann h v) * exp (ann c h) := by
  have k1 : ∀ s f, ann c h * lin (c · s) f = lin (c · s) f * ann c h := fun s f => lin_commute _ _ (fun x y => pa_c hC x y s) h f
  have k2 := fun f => lin_bracket (pa c) (d · .dn) (fun x => -c x .up) (pa_dn hC) h f
  have k3 := fun f => lin_bracket (pa c) (d · .up) (c · .dn) (pa_up hC) h f
  simp_rw [lin_neg_fun] at k2
  change ∀ f, ann c h * _ = _ * ann c h + _ at k2
  change ∀ f, ann c h * _ = _ * ann c h + _ at k3
  have := exp_shift (ann c h) (Phi c d v) (lin (c · .up) (-(h * v.2.1)) + lin (c · .dn) (h * v.2.2.2)) (by
    simp only [Phi_apply, mul_add, add_mul, k1, k2, k3]; abel) (by simp only [mul_add, add_mul, k1])
  rw [this]
  congr 1
  simp only [Phi_apply, Mann, LinearMap.coe_mk, AddHom.coe_mk, sub_eq_add_neg, map_add]
  abel

theorem exp_cre {c d : Λ → Spin → Matrix n n ℂ} (hC : CAR c d) (h : Λ → ℂ) (v : Coef Λ) :
    exp (cre d h) * Phi c d v = Phi c d (Mcre h v) * exp (cre d h) := by
  have k1 : ∀ s f, cre d h * lin (d · s) f = lin (d · s) f * cre d h := fun s f => lin_commute _ _ (fun x y => pc_d hC x y s) h f
  have k2 := fun f => lin_bracket (pc d) (c · .up) (fun x => -d x .dn) (pc_up hC) h f
  have k3 := fun f => lin_bracket (pc d) (c · .dn) (d · .up) (pc_dn hC) h f
  simp_rw [lin_neg_fun] at k2
  change ∀ f, cre d h * _ = _ * cre d h + _ at k2
  change ∀ f, cre d h * _ = _ * cre d h + _ at k3
  have := exp_shift (cre d h) (Phi c d v) (lin (d · .dn) (-(h * v.1)) + lin (d · .up) (h * v.2.2.1)) (by
    simp only [Phi_apply, mul_add, add_mul, k1, k2, k3]; abel) (by simp only [mul_add, add_mul, k1])
  rw [this]
  congr 1
  simp only [Phi_apply, Mcre, LinearMap.coe_mk, AddHom.coe_mk, sub_eq_add_neg, map_add]
  abel

/-! ### Hopping -/

/-- `∑ G_xy c*_{xs} c_{ys}`. -/
def hop (c d : Λ → Spin → Matrix n n ℂ) (s : Spin) (G : Matrix Λ Λ ℂ) : Matrix n n ℂ := ∑ x, ∑ y, G x y • (d x s * c y s)

/-- The hopping term `∑ A_xy c*_{x↑} c_{y↑} + conj A_xy c*_{x↓} c_{y↓}`. -/
def kin (c d : Λ → Spin → Matrix n n ℂ) (A : Matrix Λ Λ ℂ) : Matrix n n ℂ :=
  ∑ x, ∑ y, (A x y • (d x .up * c y .up) + conj (A x y) • (d x .dn * c y .dn))

omit [DecidableEq Λ] [DecidableEq n] in
theorem kin_eq (c d : Λ → Spin → Matrix n n ℂ) (A : Matrix Λ Λ ℂ) : kin c d A = hop c d .up A + hop c d .dn (A.map conj) := by
  simp only [kin, hop, sum_add_distrib, map_apply]

theorem hop_c {c d : Λ → Spin → Matrix n n ℂ} (h : CAR c d) (s t : Spin) (G : Matrix Λ Λ ℂ) (f : Λ → ℂ) :
    hop c d s G * lin (c · t) f = lin (c · t) f * hop c d s G + if s = t then lin (c · t) (-(Gᵀ *ᵥ f)) else 0 := by
  have e : ∀ x y z, (d x s * c y s) * c z t = c z t * (d x s * c y s) + if z = x ∧ t = s then -c y s else 0 := by
    intro x y z
    rw [mul_assoc, anti_neg (h.cc y s z t), mul_neg, ← mul_assoc, dc' h, sub_mul, neg_sub, mul_assoc, sub_eq_add_neg]
    congr 1
    by_cases h1 : z = x ∧ t = s <;> simp [h1]
  have e2 : hop c d s G * lin (c · t) f = lin (c · t) f * hop c d s G
      + ∑ x, ∑ y, ∑ z, (G x y * f z) • (if z = x ∧ t = s then -c y s else 0) := by
    simp only [hop, lin_apply, sum_mul, mul_sum]
    rw [sum_comm (s := univ) (t := univ) (f := fun z x => ∑ y, G x y • (d x s * c y s) * f z • c z t)]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm (s := univ) (t := univ) (f := fun z y => G x y • (d x s * c y s) * f z • c z t), ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [smul_mul_smul_comm, e, smul_add, smul_mul_smul_comm, mul_comm (f z)]
  rw [e2]
  congr 1
  by_cases hst : s = t
  · subst hst
    simp only [and_true, smul_ite, smul_zero, sum_ite_eq', mem_univ, if_true, if_pos]
    rw [sum_comm, lin_apply]
    refine sum_congr rfl fun y _ => ?_
    simp [mulVec, dotProduct, sum_smul, sum_neg_distrib]
  · simp [hst, Ne.symm hst]

theorem hop_d {c d : Λ → Spin → Matrix n n ℂ} (h : CAR c d) (s t : Spin) (G : Matrix Λ Λ ℂ) (f : Λ → ℂ) :
    hop c d s G * lin (d · t) f = lin (d · t) f * hop c d s G + if s = t then lin (d · t) (G *ᵥ f) else 0 := by
  have e : ∀ x y z, (d x s * c y s) * d z t = d z t * (d x s * c y s) + if y = z ∧ s = t then d x s else 0 := by
    intro x y z
    rw [mul_assoc, cd' h, mul_sub, ← mul_assoc, anti_neg (h.dd x s z t), neg_mul, sub_neg_eq_add, mul_assoc, add_comm]
    congr 1
    by_cases h1 : y = z ∧ s = t <;> simp [h1]
  have e2 : hop c d s G * lin (d · t) f = lin (d · t) f * hop c d s G
      + ∑ x, ∑ y, ∑ z, (G x y * f z) • (if y = z ∧ s = t then d x s else 0) := by
    simp only [hop, lin_apply, sum_mul, mul_sum]
    rw [sum_comm (s := univ) (t := univ) (f := fun z x => ∑ y, G x y • (d x s * c y s) * f z • d z t)]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm (s := univ) (t := univ) (f := fun z y => G x y • (d x s * c y s) * f z • d z t), ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [smul_mul_smul_comm, e, smul_add, smul_mul_smul_comm, mul_comm (f z)]
  rw [e2]
  congr 1
  by_cases hst : s = t
  · subst hst
    simp only [and_true, smul_ite, smul_zero, sum_ite_eq, mem_univ, if_true, if_pos]
    rw [lin_apply]
    refine sum_congr rfl fun y _ => ?_
    simp [mulVec, dotProduct, sum_smul]
  · simp [hst]

/-- Action of the exponential of `- t` times the hopping term. -/
noncomputable def Mkin (A : Matrix Λ Λ ℂ) (t : ℝ) : Coef Λ →ₗ[ℂ] Coef Λ where
  toFun v := (exp ((t : ℂ) • Aᵀ) *ᵥ v.1, exp (-((t : ℂ) • Aᵀ)) *ᵥ v.2.1, exp ((t : ℂ) • A) *ᵥ v.2.2.1, exp (-((t : ℂ) • A)) *ᵥ v.2.2.2)
  map_add' v w := by simp [mulVec_add]
  map_smul' r v := by simp [mulVec_smul]

theorem exp_kin {c d : Λ → Spin → Matrix n n ℂ} (h : CAR c d) (A : Matrix Λ Λ ℂ) (hA : A.IsHermitian) (t : ℝ) (v : Coef Λ) :
    exp (-((t : ℂ) • kin c d A)) * Phi c d v = Phi c d (Mkin A t v) * exp (-((t : ℂ) • kin c d A)) := by
  have hA' : A.map conj = Aᵀ := by
    ext i j; have := congrFun (congrFun hA j) i; simpa [conjTranspose_apply] using this
  rw [kin_eq, hA']
  set X := -((t : ℂ) • (hop c d .up A + hop c d .dn Aᵀ)) with hX
  have key : ∀ (e : Λ → Matrix n n ℂ) (D : Matrix Λ Λ ℂ), (∀ f, (hop c d .up A + hop c d .dn Aᵀ) * lin e f
      = lin e f * (hop c d .up A + hop c d .dn Aᵀ) + lin e (D *ᵥ f)) → ∀ f, exp X * lin e f = lin e (exp (-((t : ℂ) • D)) *ᵥ f) * exp X := by
    intro e D hD f
    refine exp_cov (lin e) X (-((t : ℂ) • D)) (fun u => ?_) f
    rw [hX, neg_mul, smul_mul_assoc, hD, smul_add, mul_neg, mul_smul_comm, neg_mulVec, smul_mulVec, map_neg, map_smul, neg_add]
  have c1 := key (c · .up) (-Aᵀ) (fun f => by
    rw [add_mul, mul_add, hop_c h, hop_c h, if_pos rfl, if_neg (by decide), neg_mulVec]; abel)
  have c2 := key (d · .dn) Aᵀ (fun f => by
    rw [add_mul, mul_add, hop_d h, hop_d h, if_neg (by decide), if_pos rfl]; abel)
  have c3 := key (c · .dn) (-A) (fun f => by
    rw [add_mul, mul_add, hop_c h, hop_c h, if_neg (by decide), if_pos rfl, neg_mulVec, transpose_transpose]; abel)
  have c4 := key (d · .up) A (fun f => by
    rw [add_mul, mul_add, hop_d h, hop_d h, if_pos rfl, if_neg (by decide)]; abel)
  simp only [smul_neg, neg_neg] at c1 c3
  simp only [Phi_apply, Mkin, LinearMap.coe_mk, AddHom.coe_mk, mul_add, add_mul, c1, c2, c3, c4]

/-! ### The quadratic form -/

/-- The quadratic form that does not decrease. -/
def q (v : Coef Λ) : ℝ := ∑ x, ((conj (v.2.2.1 x) * v.2.2.2 x).re - (conj (v.1 x) * v.2.1 x).re)

omit [DecidableEq Λ] in
theorem q_neg (v : Coef Λ) : q (-v) = q v := by simp [q]

omit [DecidableEq Λ] in
theorem q_ann (h : Λ → ℂ) (v : Coef Λ) :
    q (Mann h v) = q v + ∑ x, (h x).re * (Complex.normSq (v.2.1 x) + Complex.normSq (v.2.2.2 x)) := by
  rw [q, q, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp [Mann, Complex.normSq_apply]
  ring

omit [DecidableEq Λ] in
theorem q_cre (h : Λ → ℂ) (v : Coef Λ) :
    q (Mcre h v) = q v + ∑ x, (h x).re * (Complex.normSq (v.1 x) + Complex.normSq (v.2.2.1 x)) := by
  rw [q, q, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp [Mcre, Complex.normSq_apply]
  ring

theorem herm_inv (B : Matrix Λ Λ ℂ) (hB : B.IsHermitian) (t : ℝ) (u w : Λ → ℂ) :
    ∑ x, conj ((exp ((t : ℂ) • B) *ᵥ u) x) * (exp (-((t : ℂ) • B)) *ᵥ w) x = ∑ x, conj (u x) * w x := by
  have h1 : (exp ((t : ℂ) • B))ᴴ = exp ((t : ℂ) • B) := by
    rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hB]; simp
  change star (exp ((t : ℂ) • B) *ᵥ u) ⬝ᵥ (exp (-((t : ℂ) • B)) *ᵥ w) = star u ⬝ᵥ w
  rw [star_mulVec, h1, ← dotProduct_mulVec, mulVec_mulVec, exp_mul_exp_neg, one_mulVec]

theorem q_kin (A : Matrix Λ Λ ℂ) (hA : A.IsHermitian) (t : ℝ) (v : Coef Λ) : q (Mkin A t v) = q v := by
  have h1 := congrArg Complex.re (herm_inv A hA t v.2.2.1 v.2.2.2)
  have h2 := congrArg Complex.re (herm_inv Aᵀ hA.transpose t v.1 v.2.1)
  rw [Complex.re_sum, Complex.re_sum] at h1 h2
  rw [q, q, sum_sub_distrib, sum_sub_distrib, ← h1, ← h2]
  rfl

/-! ### Good and strict operators -/

section Good
variable (c d : Λ → Spin → Matrix n n ℂ)

/-- `W Φ(v) = Φ(M v) W`, and `W` has an inverse that is an even polynomial in the fermion operators. -/
def Acts (W : Matrix n n ℂ) (M : Coef Λ →ₗ[ℂ] Coef Λ) : Prop :=
  (∀ v, W * Phi c d v = Phi c d (M v) * W) ∧ ∃ W' ∈ evenAlg (Phi c d), W * W' = 1

/-- The action does not decrease `q`. -/
def Good (W : Matrix n n ℂ) : Prop := ∃ M, Acts c d W M ∧ ∀ v, q v ≤ q (M v)
/-- The action increases `q` strictly. -/
def Strict (W : Matrix n n ℂ) : Prop := ∃ M, Acts c d W M ∧ ∀ v, v ≠ 0 → q v < q (M v)

variable {c d}

theorem Acts.mul {W₁ W₂ : Matrix n n ℂ} {M₁ M₂ : Coef Λ →ₗ[ℂ] Coef Λ} (h₁ : Acts c d W₁ M₁) (h₂ : Acts c d W₂ M₂) :
    Acts c d (W₁ * W₂) (M₁ ∘ₗ M₂) := by
  obtain ⟨a₁, w₁, m₁, i₁⟩ := h₁
  obtain ⟨a₂, w₂, m₂, i₂⟩ := h₂
  refine ⟨fun v => ?_, w₂ * w₁, (evenAlg _).mul_mem m₂ m₁, ?_⟩
  · rw [mul_assoc, a₂, ← mul_assoc, a₁, mul_assoc]; rfl
  · rw [mul_assoc, ← mul_assoc W₂, i₂, one_mul, i₁]

theorem Good.mul {W₁ W₂ : Matrix n n ℂ} (h₁ : Good c d W₁) (h₂ : Good c d W₂) : Good c d (W₁ * W₂) := by
  obtain ⟨M₁, a₁, q₁⟩ := h₁
  obtain ⟨M₂, a₂, q₂⟩ := h₂
  exact ⟨M₁ ∘ₗ M₂, a₁.mul a₂, fun v => (q₂ v).trans (q₁ _)⟩

theorem Strict.mul_good [Nonempty n] (hC : CAR c d) {W₁ W₂ : Matrix n n ℂ} (h₁ : Strict c d W₁) (h₂ : Good c d W₂) :
    Strict c d (W₁ * W₂) := by
  obtain ⟨M₁, a₁, q₁⟩ := h₁
  obtain ⟨M₂, a₂, q₂⟩ := h₂
  refine ⟨M₁ ∘ₗ M₂, a₁.mul a₂, fun v hv => (q₂ v).trans_lt (q₁ _ fun h0 => hv ?_)⟩
  obtain ⟨a, w, _, i⟩ := a₂
  refine Phi_inj hC v ?_
  have h1 := a v
  rw [h0, map_zero, zero_mul] at h1
  calc Phi c d v = w * W₂ * Phi c d v := by rw [mul_eq_one_comm.1 i, one_mul]
    _ = 0 := by rw [mul_assoc, h1, mul_zero]

theorem c_mem (x : Λ) (s : Spin) : ∃ v, Phi c d v = c x s := by
  cases s
  · exact ⟨(Pi.single x 1, 0, 0, 0), by simp [Phi_apply, lin_apply, Pi.single_apply]⟩
  · exact ⟨(0, 0, Pi.single x 1, 0), by simp [Phi_apply, lin_apply, Pi.single_apply]⟩

theorem d_mem (x : Λ) (s : Spin) : ∃ v, Phi c d v = d x s := by
  cases s
  · exact ⟨(0, 0, 0, Pi.single x 1), by simp [Phi_apply, lin_apply, Pi.single_apply]⟩
  · exact ⟨(0, Pi.single x 1, 0, 0), by simp [Phi_apply, lin_apply, Pi.single_apply]⟩

theorem prod_mem {X Y : Matrix n n ℂ} (hX : ∃ v, Phi c d v = X) (hY : ∃ v, Phi c d v = Y) : X * Y ∈ evenAlg (Phi c d) := by
  obtain ⟨v, rfl⟩ := hX
  obtain ⟨w, rfl⟩ := hY
  exact mul_mem_even _ v w

theorem acts_exp {X : Matrix n n ℂ} {M : Coef Λ →ₗ[ℂ] Coef Λ} (hX : X ∈ evenAlg (Phi c d))
    (h : ∀ v, exp X * Phi c d v = Phi c d (M v) * exp X) : Acts c d (exp X) M :=
  ⟨h, exp (-X), exp_mem _ _ (Subalgebra.neg_mem _ hX), exp_mul_exp_neg X⟩

theorem ann_mem (h : Λ → ℂ) : ann c h ∈ evenAlg (Phi c d) :=
  Subalgebra.sum_mem _ fun x _ => Subalgebra.smul_mem _ (prod_mem (c_mem x .dn) (c_mem x .up)) _

theorem cre_mem (h : Λ → ℂ) : cre d h ∈ evenAlg (Phi c d) :=
  Subalgebra.sum_mem _ fun x _ => Subalgebra.smul_mem _ (prod_mem (d_mem x .up) (d_mem x .dn)) _

theorem kin_mem (A : Matrix Λ Λ ℂ) : kin c d A ∈ evenAlg (Phi c d) :=
  Subalgebra.sum_mem _ fun x _ => Subalgebra.sum_mem _ fun y _ => Subalgebra.add_mem _
    (Subalgebra.smul_mem _ (prod_mem (d_mem x .up) (c_mem y .up)) _) (Subalgebra.smul_mem _ (prod_mem (d_mem x .dn) (c_mem y .dn)) _)

variable (hC : CAR c d)
include hC

theorem good_kin (A : Matrix Λ Λ ℂ) (hA : A.IsHermitian) (t : ℝ) : Good c d (exp (-((t : ℂ) • kin c d A))) :=
  ⟨Mkin A t, acts_exp (Subalgebra.neg_mem _ (Subalgebra.smul_mem _ (kin_mem A) _)) (exp_kin hC A hA t), fun v => (q_kin A hA t v).ge⟩

theorem good_ann (h : Λ → ℂ) (hh : ∀ x, 0 ≤ (h x).re) : Good c d (exp (ann c h)) :=
  ⟨Mann h, acts_exp (ann_mem h) (exp_ann hC h), fun v => by
    rw [q_ann]
    have : 0 ≤ ∑ x, (h x).re * (Complex.normSq (v.2.1 x) + Complex.normSq (v.2.2.2 x)) :=
      sum_nonneg fun x _ => mul_nonneg (hh x) (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    linarith⟩

theorem good_cre (h : Λ → ℂ) (hh : ∀ x, 0 ≤ (h x).re) : Good c d (exp (cre d h)) :=
  ⟨Mcre h, acts_exp (cre_mem h) (exp_cre hC h), fun v => by
    rw [q_cre]
    have : 0 ≤ ∑ x, (h x).re * (Complex.normSq (v.1 x) + Complex.normSq (v.2.2.1 x)) :=
      sum_nonneg fun x _ => mul_nonneg (hh x) (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    linarith⟩

theorem strict_src (h' h : Λ → ℂ) (hh' : ∀ x, 0 < (h' x).re) (hh : ∀ x, 0 < (h x).re) :
    Strict c d (exp (cre d h') * exp (ann c h)) := by
  refine ⟨Mcre h' ∘ₗ Mann h, (acts_exp (cre_mem h') (exp_cre hC h')).mul (acts_exp (ann_mem h) (exp_ann hC h)), fun v hv => ?_⟩
  rw [LinearMap.comp_apply, q_cre, q_ann]
  have n1 : ∀ x, 0 ≤ (h x).re * (Complex.normSq (v.2.1 x) + Complex.normSq (v.2.2.2 x)) := fun x =>
    mul_nonneg (hh x).le (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  have n2 : ∀ x, 0 ≤ (h' x).re * (Complex.normSq ((Mann h v).1 x) + Complex.normSq ((Mann h v).2.2.1 x)) := fun x =>
    mul_nonneg (hh' x).le (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  have s1 := sum_nonneg fun x (_ : x ∈ univ) => n1 x
  have s2 := sum_nonneg fun x (_ : x ∈ univ) => n2 x
  by_contra hc
  have z1 := (sum_eq_zero_iff_of_nonneg fun x _ => n1 x).1 (le_antisymm (by linarith) s1)
  have z2 := (sum_eq_zero_iff_of_nonneg fun x _ => n2 x).1 (le_antisymm (by linarith) s2)
  have two : ∀ {r a b : ℝ}, 0 < r → 0 ≤ a → 0 ≤ b → r * (a + b) = 0 → a = 0 ∧ b = 0 := fun hr ha hb h0 => by
    have := (mul_eq_zero.1 h0).resolve_left hr.ne'
    constructor <;> linarith
  have w1 := fun x => two (hh x) (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) (z1 x (mem_univ x))
  have w2 := fun x => two (hh' x) (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) (z2 x (mem_univ x))
  simp only [Complex.normSq_eq_zero] at w1 w2
  refine hv (Prod.ext (funext fun x => ?_) (Prod.ext (funext fun x => (w1 x).1) (Prod.ext (funext fun x => ?_) (funext fun x => (w1 x).2))))
  · have := (w2 x).1; simpa [Mann, (w1 x).1] using this
  · have := (w2 x).2; simpa [Mann, (w1 x).2] using this

theorem strict_trace [Nonempty n] {W : Matrix n n ℂ} (h : Strict c d W) : trace W ≠ 0 := by
  obtain ⟨M, ⟨a, W', hW', i⟩, hq⟩ := h
  refine trace_ne_zero (Phi c d) pairing (Phi_anti hC) W M a ?_ W' i hW'
  have inj : Function.Injective (LinearMap.id + M : Coef Λ →ₗ[ℂ] Coef Λ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra h0
    have h1 : M v = -v := by
      have : v + M v = 0 := hv
      exact eq_neg_of_add_eq_zero_right this
    have := hq v h0
    rw [h1, q_neg] at this
    exact lt_irrefl _ this
  exact LinearMap.injective_iff_surjective.1 inj

end Good

end NoChargedOrder
