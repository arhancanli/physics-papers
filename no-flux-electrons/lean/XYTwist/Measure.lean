/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYTwist.Def

/-!
# An independent weak measurement on every site (Remark 5.2 of the paper)

An `Instr` is a measurement of ONE spin with finitely many outcomes `o`, matrices `M o` (2 × 2) and a complex number `ζ o` for every outcome.
Applied independently on all sites it turns `ψ` into the vectors `K ω ψ`, `ω : Λ → Ω`.  All means are exact:
* `sum_nrm`: `∑_ω ⟨ψ_ω, ψ_ω⟩ = ⟨ψ, ψ⟩`;
* `sum_hop`: `∑_ω ⟨S⁺_x S⁻_y⟩_ω = c² ⟨S⁺_x S⁻_y⟩` for `x ≠ y`;
* `sum_cross`, `sum_cross_diag`: `∑_ω ζ̄_x ⟨S⁻_y⟩_ω = c ⟨S⁺_x S⁻_y⟩` for `x ≠ y`, and `1/2` for `x = y`;
* `sum_noise`, `sum_noise_diag`: `∑_ω ζ̄_x ζ_y ⟨1⟩_ω = ⟨S⁺_x S⁻_y⟩` for `x ≠ y`, and `r` for `x = y`.
`weak a b`: the measurement of the spin component 1 or 2 with strength `2ab`, `a² + b² = 1`; `c = a²`, `r = 1/(4a²b²)`.
-/

open Matrix Finset
open scoped ComplexConjugate

namespace XYT

section tensor
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- 2 × 2 matrices; `true` = occupied. -/
abbrev M2 := Matrix Bool Bool ℂ
/-- The product matrix `⊗_x X_x`. -/
def tp (X : Λ → M2) : Op Λ := Matrix.of fun m n => ∏ x, X x (m x) (n x)
/-- `S⁻` of one site. -/
def s1 : M2 := Matrix.of fun a b => if b = true ∧ a = false then 1 else 0

theorem tp_mul (X Y : Λ → M2) : tp X * tp Y = tp fun x => X x * Y x := by
  ext m n
  simp only [tp, mul_apply, of_apply, ← prod_mul_distrib]
  rw [prod_univ_sum, Fintype.piFinset_univ]
omit [DecidableEq Λ] in
theorem tpH (X : Λ → M2) : (tp X)ᴴ = tp fun x => (X x)ᴴ := by
  ext m n; simp only [tp, conjTranspose_apply, of_apply, star_prod]
theorem tp_one : tp (fun _ : Λ => (1 : M2)) = 1 := by
  ext m n
  simp only [tp, of_apply, one_apply]
  by_cases h : m = n
  · subst h; simp
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 h
    rw [if_neg h]; exact prod_eq_zero (mem_univ x) (if_neg hx)
omit [DecidableEq Λ] in
theorem tp_smul (f : Λ → ℂ) (X : Λ → M2) : tp (fun x => f x • X x) = (∏ x, f x) • tp X := by
  ext m n; simp only [tp, of_apply, Matrix.smul_apply, smul_eq_mul, prod_mul_distrib]
theorem tp_sum {Ω : Type} [Fintype Ω] (X : Λ → Ω → M2) : ∑ ω : Λ → Ω, tp (fun x => X x (ω x)) = tp fun x => ∑ o, X x o := by
  classical
  ext m n
  simp only [tp, of_apply, Matrix.sum_apply]
  rw [prod_univ_sum, Fintype.piFinset_univ]

theorem S_tp (y : Λ) : S y = tp fun z => if z = y then s1 else 1 := by
  ext m n
  simp only [S, tp, of_apply]
  by_cases h : n y = true ∧ m = Function.update n y false
  · rw [if_pos h]
    refine (prod_eq_one fun z _ => ?_).symm
    by_cases hz : z = y
    · subst hz; rw [if_pos rfl, h.2, Function.update_self]; simp [s1, h.1]
    · rw [if_neg hz, h.2, Function.update_of_ne hz, one_apply_eq]
  · rw [if_neg h]
    by_cases h1 : n y = true ∧ m y = false
    · have : ∃ z, z ≠ y ∧ m z ≠ n z := by
        by_contra hc; push_neg at hc
        refine h ⟨h1.1, funext fun z => ?_⟩
        by_cases hz : z = y
        · subst hz; rw [Function.update_self, h1.2]
        · rw [Function.update_of_ne hz, hc z hz]
      obtain ⟨z, hz, hz'⟩ := this
      exact (prod_eq_zero (mem_univ z) (by rw [if_neg hz, one_apply_ne hz'])).symm
    · exact (prod_eq_zero (mem_univ y) (by rw [if_pos rfl]; simp only [s1, of_apply]; rw [if_neg h1])).symm

theorem hop_tp {x y : Λ} (h : x ≠ y) : (S x)ᴴ * S y = tp fun z => if z = x then s1ᴴ else if z = y then s1 else 1 := by
  rw [S_tp, S_tp, tpH, tp_mul]
  congr 1; funext z
  by_cases h1 : z = x
  · subst h1; rw [if_pos rfl, if_neg h, if_pos rfl, mul_one]
  · rw [if_neg h1, if_neg h1, conjTranspose_one, one_mul]
end tensor

/-- A measurement of one spin with finitely many outcomes. -/
structure Instr (Ω : Type) [Fintype Ω] where
  M : Ω → M2
  ζ : Ω → ℂ
  c : ℝ
  r : ℝ
  i1 : ∑ o, (M o)ᴴ * M o = 1
  i2 : ∑ o, (M o)ᴴ * s1 * M o = (c : ℂ) • s1
  i3 : ∑ o, ζ o • ((M o)ᴴ * M o) = s1
  i4 : ∑ o, conj (ζ o) • ((M o)ᴴ * s1 * M o) = (1 / 2 : ℂ) • (1 : M2)
  i5 : ∑ o, (conj (ζ o) * ζ o) • ((M o)ᴴ * M o) = (r : ℂ) • (1 : M2)

namespace Instr
variable {Λ Ω : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Ω] (I : Instr Ω) (ψ : Cfg Λ → ℂ)

theorem i2' : ∑ o, (I.M o)ᴴ * s1ᴴ * I.M o = (I.c : ℂ) • s1ᴴ := by
  have := congrArg conjTranspose I.i2
  rw [conjTranspose_sum, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal] at this
  rw [← this]
  exact sum_congr rfl fun o _ => by rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
theorem i3' : ∑ o, conj (I.ζ o) • ((I.M o)ᴴ * I.M o) = s1ᴴ := by
  have := congrArg conjTranspose I.i3
  rw [conjTranspose_sum] at this
  rw [← this]
  exact sum_congr rfl fun o _ => by rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, RCLike.star_def]

/-- The matrix of the outcome `ω`. -/
def K (ω : Λ → Ω) : Op Λ := tp fun x => I.M (ω x)

theorem ev_K (ω : Λ → Ω) (X : Op Λ) : ev (I.K ω *ᵥ ψ) X = ev ψ ((I.K ω)ᴴ * X * I.K ω) := by
  unfold ev
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mul_assoc]

/-- All means are products over the sites. -/
theorem mean (f : Λ → Ω → ℂ) (X : Λ → M2) : ∑ ω : Λ → Ω, (∏ x, f x (ω x)) * ev (I.K ω *ᵥ ψ) (tp X)
    = ev ψ (tp fun x => ∑ o, f x o • ((I.M o)ᴴ * X x * I.M o)) := by
  rw [← tp_sum, ev_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [tp_smul fun x => f x (ω x), ev_smul, ev_K, K, tpH, tp_mul, tp_mul]

theorem sum_nrm : ∑ ω : Λ → Ω, nrm (I.K ω *ᵥ ψ) = nrm ψ := by
  have h := I.mean ψ (fun _ _ => 1) (fun _ => 1)
  simp only [prod_const_one, one_mul, one_smul, mul_one, I.i1, tp_one, ev_one] at h
  exact_mod_cast h

theorem sum_hop {x y : Λ} (h : x ≠ y) :
    ∑ ω : Λ → Ω, ev (I.K ω *ᵥ ψ) ((S x)ᴴ * S y) = (I.c : ℂ) * I.c * ev ψ ((S x)ᴴ * S y) := by
  have h1 := I.mean ψ (fun _ _ => 1) (fun z => if z = x then s1ᴴ else if z = y then s1 else 1)
  simp only [prod_const_one, one_mul, one_smul] at h1
  rw [hop_tp h, h1, ← ev_smul]
  congr 1
  have h2 : (I.c : ℂ) * I.c = ∏ z, if z = x then (I.c : ℂ) else if z = y then (I.c : ℂ) else 1 := by
    rw [← prod_subset (subset_univ {x, y}) (by
      intro z _ hz; simp only [mem_insert, mem_singleton, not_or] at hz; rw [if_neg hz.1, if_neg hz.2]), prod_pair h,
      if_pos rfl, if_neg h.symm, if_pos rfl]
  rw [h2, ← tp_smul]
  congr 1; funext z
  by_cases hx : z = x
  · simp only [if_pos hx, I.i2']
  · by_cases hy : z = y
    · simp only [if_neg hx, if_pos hy, I.i2]
    · simp only [if_neg hx, if_neg hy, mul_one, I.i1, one_smul]

theorem prod_one (x : Λ) (g : Ω → ℂ) (ω : Λ → Ω) : ∏ z, (if z = x then g else fun _ => 1) (ω z) = g (ω x) := by
  rw [← prod_subset (subset_univ {x}) (by intro z _ hz; rw [mem_singleton] at hz; rw [if_neg hz]), prod_singleton, if_pos rfl]

theorem sum_cross {x y : Λ} (h : x ≠ y) :
    ∑ ω : Λ → Ω, conj (I.ζ (ω x)) * ev (I.K ω *ᵥ ψ) (S y) = (I.c : ℂ) * ev ψ ((S x)ᴴ * S y) := by
  have h1 := I.mean ψ (fun z => if z = x then fun o => conj (I.ζ o) else fun _ => 1) (fun z => if z = y then s1 else 1)
  simp only [prod_one x fun o => conj (I.ζ o)] at h1
  rw [S_tp y, h1, ← S_tp y, hop_tp h, ← ev_smul]
  congr 1
  have h2 : (I.c : ℂ) = ∏ z, if z = y then (I.c : ℂ) else 1 := by rw [prod_ite_eq' univ y fun _ => (I.c : ℂ), if_pos (mem_univ _)]
  rw [h2, ← tp_smul]
  congr 1; funext z
  by_cases hx : z = x
  · have hy : z ≠ y := hx ▸ h
    simp only [if_pos hx, if_neg hy, mul_one, I.i3', one_smul]
  · by_cases hy : z = y
    · simp only [if_neg hx, if_pos hy, one_smul, I.i2]
    · simp only [if_neg hx, if_neg hy, mul_one, one_smul, I.i1]

theorem sum_cross_diag (x : Λ) : ∑ ω : Λ → Ω, conj (I.ζ (ω x)) * ev (I.K ω *ᵥ ψ) (S x) = 1 / 2 * nrm ψ := by
  have h1 := I.mean ψ (fun z => if z = x then fun o => conj (I.ζ o) else fun _ => 1) (fun z => if z = x then s1 else 1)
  simp only [prod_one x fun o => conj (I.ζ o)] at h1
  rw [S_tp x, h1, ← ev_one, ← ev_smul]
  congr 1
  have h2 : (1 / 2 : ℂ) = ∏ z, if z = x then (1 / 2 : ℂ) else 1 := by rw [prod_ite_eq' univ x fun _ => (1 / 2 : ℂ), if_pos (mem_univ _)]
  rw [h2, ← tp_one, ← tp_smul]
  congr 1; funext z
  by_cases hx : z = x
  · simp only [if_pos hx, I.i4]
  · simp only [if_neg hx, mul_one, one_smul, I.i1]

theorem sum_noise {x y : Λ} (h : x ≠ y) :
    ∑ ω : Λ → Ω, conj (I.ζ (ω x)) * I.ζ (ω y) * nrm (I.K ω *ᵥ ψ) = ev ψ ((S x)ᴴ * S y) := by
  have h1 := I.mean ψ (fun z o => (if z = x then fun o => conj (I.ζ o) else fun _ => 1) o * (if z = y then I.ζ else fun _ => 1) o) (fun _ => 1)
  simp only [prod_mul_distrib, prod_one x fun o => conj (I.ζ o), prod_one y I.ζ, tp_one, ev_one] at h1
  rw [h1, hop_tp h]
  congr 2; funext z
  by_cases hx : z = x
  · have hy : z ≠ y := hx ▸ h
    simp only [if_pos hx, if_neg hy, mul_one, I.i3']
  · by_cases hy : z = y
    · simp only [if_neg hx, if_pos hy, one_mul, mul_one, I.i3]
    · simp only [if_neg hx, if_neg hy, mul_one, one_smul, I.i1]

theorem sum_noise_diag (x : Λ) : ∑ ω : Λ → Ω, conj (I.ζ (ω x)) * I.ζ (ω x) * nrm (I.K ω *ᵥ ψ) = (I.r : ℂ) * nrm ψ := by
  have h1 := I.mean ψ (fun z => if z = x then fun o => conj (I.ζ o) * I.ζ o else fun _ => 1) (fun _ => 1)
  simp only [prod_one x fun o => conj (I.ζ o) * I.ζ o, tp_one, ev_one] at h1
  rw [h1, ← ev_one, ← ev_smul]
  congr 1
  have h2 : (I.r : ℂ) = ∏ z, if z = x then (I.r : ℂ) else 1 := by rw [prod_ite_eq' univ x fun _ => (I.r : ℂ), if_pos (mem_univ _)]
  conv_rhs => rw [h2, ← tp_one, ← tp_smul]
  congr 1; funext z
  by_cases hx : z = x
  · simp only [if_pos hx, mul_one, I.i5]
  · simp only [if_neg hx, mul_one, one_smul, I.i1]
end Instr

/-- The spin component 1 (`true`) or 2 (`false`), twice the spin matrix. -/
def pauli : Bool → M2
  | true => Matrix.of fun a b => if a = b then 0 else 1
  | false => Matrix.of fun a b => if a = b then 0 else if a = true then -Complex.I else Complex.I

/-- The matrices of the weak measurement: `(a ± b σ) / 2`, `σ` = component 1 or 2. -/
noncomputable def wM (a b : ℝ) (o : Bool × Bool) : M2 :=
  (1 / 2 : ℂ) • ((a : ℂ) • (1 : M2) + (if o.2 = true then (b : ℂ) else -(b : ℂ)) • pauli o.1)
/-- The outcomes `± 1/(2ab)`, `∓ i/(2ab)`. -/
noncomputable def wζ (a b : ℝ) (o : Bool × Bool) : ℂ :=
  (if o.2 = true then 1 else -1) * (if o.1 = true then 1 else -Complex.I) / (2 * a * b)

theorem wM_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : ∑ o, (wM a b o)ᴴ * wM a b o = 1 := by
  have h' : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast h
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [wM, Fintype.sum_prod_type, pauli, mul_apply, Matrix.add_apply, one_apply] <;> ring_nf <;> simp <;> linear_combination h'

theorem wζ_sq {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (o : Bool × Bool) : conj (wζ a b o) * wζ a b o = ((1 / (4 * a ^ 2 * b ^ 2) : ℝ) : ℂ) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have h1 : Complex.normSq (wζ a b o) = 1 / (4 * a ^ 2 * b ^ 2) := by
    unfold wζ
    rw [Complex.normSq_div, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal]
    obtain ⟨o1, o2⟩ := o
    cases o1 <;> cases o2 <;> simp [Complex.normSq_apply] <;> ring
  rw [← Complex.normSq_eq_conj_mul_self, h1]

/-- The weak measurement of the component 1 or 2, each with probability 1/2. -/
noncomputable def weak (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) (ha : a ≠ 0) (hb : b ≠ 0) : Instr (Bool × Bool) where
  M := wM a b
  ζ := wζ a b
  c := a ^ 2
  r := 1 / (4 * a ^ 2 * b ^ 2)
  i1 := wM_one h
  i2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [wM, Fintype.sum_prod_type, pauli, mul_apply, Matrix.add_apply, one_apply, s1] <;> ring_nf <;> simp
  i3 := by
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [wM, wζ, Fintype.sum_prod_type, pauli, mul_apply, Matrix.add_apply, one_apply, s1] <;> field_simp <;> ring_nf <;>
      simp <;> norm_num
  i4 := by
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
    have h2 : (starRingEnd ℂ) 2 = 2 := Complex.conj_ofNat 2
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [wM, wζ, Fintype.sum_prod_type, pauli, mul_apply, Matrix.add_apply, one_apply, s1, h2] <;> field_simp <;> ring_nf <;>
      simp <;> norm_num
  i5 := by simp only [wζ_sq ha hb]; rw [← smul_sum, wM_one h]
end XYT
