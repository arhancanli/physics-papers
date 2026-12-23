/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYTwist.Measure
import XYTwist.Gauss

/-!
# Correlated measurement of ONE spin component on all sites

`sp α x`: the spin matrix of the component 1 (`α = true`) or 2 (`false`) at `x`; `Pj α σ`: the projector on the configuration `σ` of this component;
`Dg α g = ∑_σ g σ Pj σ`.  `Kr α B ξ = ∑_σ kk (am B σ) ξ Pj σ`, `am B σ ν = ∑_x B ν x (± 1/2)`: a Gaussian measurement of all the numbers `∑_x B ν x S^α_x`.
`e0`, `e1`, `e2`: the means over the outcome `ξ`.
-/

open Matrix Finset
open scoped ComplexConjugate

namespace XYT
section site
noncomputable def pr (α c : Bool) : M2 := (1 / 2 : ℂ) • ((1 : M2) + (if c = true then (1 : ℂ) else -1) • pauli α)
noncomputable def vl (c : Bool) : ℝ := if c = true then 1 / 2 else -(1 / 2)
noncomputable def hp (α : Bool) : M2 := (1 / 2 : ℂ) • pauli α

theorem pr_sum (α : Bool) : ∑ c, pr α c = 1 := by
  rw [Fintype.sum_bool]
  ext i j; cases α <;> cases i <;> cases j <;> simp [pr, pauli, Matrix.add_apply, one_apply] <;> norm_num
theorem pr_mul (α c c' : Bool) : pr α c * pr α c' = if c = c' then pr α c else 0 := by
  ext i j; cases α <;> cases c <;> cases c' <;> cases i <;> cases j <;>
    simp [pr, pauli, mul_apply, Matrix.add_apply, one_apply] <;> ring_nf <;> simp <;> norm_num
theorem pr_H (α c : Bool) : (pr α c)ᴴ = pr α c := by
  ext i j; cases α <;> cases c <;> cases i <;> cases j <;> simp [pr, pauli, conjTranspose_apply, Matrix.add_apply, one_apply]
theorem hp_pr (α c : Bool) : hp α * pr α c = (vl c : ℂ) • pr α c := by
  ext i j; cases α <;> cases c <;> cases i <;> cases j <;>
    simp [hp, vl, pr, pauli, mul_apply, Matrix.add_apply, one_apply] <;> ring_nf <;> simp <;> norm_num
theorem hp_oth (α c : Bool) : hp (!α) * pr α c = pr α (!c) * hp (!α) := by
  ext i j; cases α <;> cases c <;> cases i <;> cases j <;>
    simp [hp, pr, pauli, mul_apply, Matrix.add_apply, one_apply] <;> ring_nf <;> simp <;> norm_num
theorem s1_hp : s1 = hp true - Complex.I • hp false := by
  ext i j; cases i <;> cases j <;> simp [s1, hp, pauli, Matrix.sub_apply] <;> ring_nf <;> simp <;> norm_num
theorem hp_H (α : Bool) : (hp α)ᴴ = hp α := by
  ext i j; cases α <;> cases i <;> cases j <;> simp [hp, pauli, conjTranspose_apply]
end site

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- One matrix at one site. -/
def at1 (x : Λ) (X : M2) : Op Λ := tp fun z => if z = x then X else 1
/-- The spin matrix `S^α_x`. -/
noncomputable def sp (α : Bool) (x : Λ) : Op Λ := at1 x (hp α)
noncomputable def Pj (α : Bool) (σ : Cfg Λ) : Op Λ := tp fun x => pr α (σ x)
noncomputable def Dg (α : Bool) (g : Cfg Λ → ℂ) : Op Λ := ∑ σ, g σ • Pj α σ
/-- The configuration with the site `y` changed. -/
def fl (y : Λ) (σ : Cfg Λ) : Cfg Λ := Function.update σ y (!σ y)

theorem at1_apply (x : Λ) (X : M2) (m n : Cfg Λ) : at1 x X m n = X (m x) (n x) * ∏ z ∈ univ.erase x, (1 : M2) (m z) (n z) := by
  simp only [at1, tp, of_apply]
  rw [← mul_prod_erase univ _ (mem_univ x), if_pos rfl]
  congr 1; exact prod_congr rfl fun z hz => by rw [if_neg (ne_of_mem_erase hz)]
theorem S_sp (x : Λ) : S x = sp true x - Complex.I • sp false x := by
  ext m n
  rw [show S x = at1 x s1 from S_tp x, Matrix.sub_apply, Matrix.smul_apply, sp, sp, at1_apply, at1_apply, at1_apply, s1_hp, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul]; ring
theorem sp_H (α : Bool) (x : Λ) : (sp α x)ᴴ = sp α x := by
  unfold sp at1; rw [tpH]; congr 1; funext z
  by_cases h : z = x
  · simp only [if_pos h, hp_H]
  · simp only [if_neg h, conjTranspose_one]
theorem sp_comm (α α' : Bool) {x y : Λ} (h : x ≠ y) : sp α x * sp α' y = sp α' y * sp α x := by
  unfold sp at1; rw [tp_mul, tp_mul]; congr 1; funext z
  by_cases h1 : z = x
  · have h2 : z ≠ y := h1 ▸ h
    simp only [if_pos h1, if_neg h2, mul_one, one_mul]
  · simp only [if_neg h1, mul_one, one_mul]

theorem Pj_sum (α : Bool) : ∑ σ : Cfg Λ, Pj α σ = 1 := by
  unfold Pj; rw [tp_sum fun _ c => pr α c]; simp only [pr_sum]; exact tp_one
theorem Pj_H (α : Bool) (σ : Cfg Λ) : (Pj α σ)ᴴ = Pj α σ := by unfold Pj; rw [tpH]; simp only [pr_H]
theorem Pj_mul (α : Bool) (σ σ' : Cfg Λ) : Pj α σ * Pj α σ' = if σ = σ' then Pj α σ else 0 := by
  unfold Pj; rw [tp_mul]; simp only [pr_mul]
  by_cases h : σ = σ'
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h
    ext m n
    simp only [tp, of_apply, Matrix.zero_apply]
    exact prod_eq_zero (mem_univ x) (by rw [if_neg hx]; rfl)
theorem sp_Pj (α : Bool) (x : Λ) (σ : Cfg Λ) : sp α x * Pj α σ = (vl (σ x) : ℂ) • Pj α σ := by
  unfold sp at1 Pj
  have h2 : (vl (σ x) : ℂ) = ∏ z, if z = x then (vl (σ z) : ℂ) else 1 := by rw [prod_ite_eq' univ x fun z => (vl (σ z) : ℂ), if_pos (mem_univ _)]
  rw [tp_mul, h2, ← tp_smul]; congr 1; funext z
  by_cases h : z = x
  · simp only [if_pos h, hp_pr]
  · simp only [if_neg h, one_mul, one_smul]
theorem sp_oth (α : Bool) (y : Λ) (σ : Cfg Λ) : sp (!α) y * Pj α σ = Pj α (fl y σ) * sp (!α) y := by
  unfold sp at1 Pj fl; rw [tp_mul, tp_mul]; congr 1; funext z
  by_cases h : z = y
  · subst h; simp only [if_true, Function.update_self, hp_oth]
  · simp only [if_neg h, Function.update_of_ne h, one_mul, mul_one]

theorem fl_fl (y : Λ) (σ : Cfg Λ) : fl y (fl y σ) = σ := by unfold fl; simp
theorem fl_comm {x y : Λ} (h : x ≠ y) (σ : Cfg Λ) : fl x (fl y σ) = fl y (fl x σ) := by
  unfold fl; rw [Function.update_of_ne h, Function.update_of_ne h.symm, Function.update_comm h]

theorem Pj_Dg (α : Bool) (g : Cfg Λ → ℂ) (σ : Cfg Λ) : Pj α σ * Dg α g = g σ • Pj α σ := by
  unfold Dg; rw [Finset.mul_sum, sum_eq_single σ]
  · rw [mul_smul_comm, Pj_mul, if_pos rfl]
  · intro σ' _ h; rw [mul_smul_comm, Pj_mul, if_neg (Ne.symm h), smul_zero]
  · simp
theorem Dg_one (α : Bool) : Dg α (fun _ : Cfg Λ => 1) = 1 := by unfold Dg; simp only [one_smul]; exact Pj_sum α
theorem sp_Dg (α : Bool) (x : Λ) (g : Cfg Λ → ℂ) : sp α x * Dg α g = Dg α fun σ => (vl (σ x) : ℂ) * g σ := by
  unfold Dg; rw [Finset.mul_sum]; exact sum_congr rfl fun σ _ => by rw [mul_smul_comm, sp_Pj, smul_smul, mul_comm]
theorem sp_eq (α : Bool) (x : Λ) : sp α x = Dg α fun σ => (vl (σ x) : ℂ) := by
  have h := sp_Dg α x fun _ => 1
  rw [Dg_one, mul_one] at h; simpa only [mul_one] using h
theorem Dg_add (α : Bool) (g g' : Cfg Λ → ℂ) : Dg α (fun σ => g σ + g' σ) = Dg α g + Dg α g' := by
  unfold Dg; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => add_smul _ _ _
theorem Dg_smul (α : Bool) (c : ℂ) (g : Cfg Λ → ℂ) : Dg α (fun σ => c * g σ) = c • Dg α g := by
  unfold Dg; rw [smul_sum]; exact sum_congr rfl fun _ _ => mul_smul _ _ _
theorem Dg_sum (α : Bool) {ι : Type} (s : Finset ι) (g : ι → Cfg Λ → ℂ) : Dg α (fun σ => ∑ i ∈ s, g i σ) = ∑ i ∈ s, Dg α (g i) := by
  have h : ∑ i ∈ s, Dg α (g i) = ∑ σ : Cfg Λ, ∑ i ∈ s, g i σ • Pj α σ := by unfold Dg; exact Finset.sum_comm
  rw [h]; unfold Dg
  refine sum_congr rfl fun σ _ => ?_
  exact Finset.sum_smul (s := s) (f := fun i => g i σ) (x := Pj α σ)

/-- A matrix that moves the projectors by an involution `f`. -/
theorem flipsum (α : Bool) {R : Op Λ} {f : Cfg Λ → Cfg Λ} (hR : ∀ σ, R * Pj α σ = Pj α (f σ) * R) (hf : ∀ σ, f (f σ) = σ)
    (c : Cfg Λ → Cfg Λ → ℂ) (g : Cfg Λ → ℂ) :
    ∑ σ, ∑ σ', c σ σ' • (Pj α σ * (Dg α g * R) * Pj α σ') = Dg α (fun σ => c σ (f σ) * g σ) * R := by
  unfold Dg
  conv_rhs => rw [Finset.sum_mul]
  refine sum_congr rfl fun σ _ => ?_
  have h : ∀ σ', Pj α σ * ((∑ τ, g τ • Pj α τ) * R) * Pj α σ' = if σ = f σ' then g σ • (Pj α σ * R) else 0 := by
    intro σ'
    have := Pj_Dg α g σ
    unfold Dg at this
    rw [← mul_assoc, this, mul_assoc, hR, smul_mul_assoc, ← mul_assoc, Pj_mul]
    split_ifs <;> simp
  rw [sum_eq_single (f σ)]
  · rw [h, if_pos (hf σ).symm, smul_smul, smul_mul_assoc]
  · intro σ' _ hσ; rw [h, if_neg (fun e => hσ (by rw [e, hf])), smul_zero]
  · simp

section meas
variable {N : Type} [Fintype N] [DecidableEq N] (α : Bool) (B : N → Λ → ℝ) (ψ : Cfg Λ → ℂ)

noncomputable def am (σ : Cfg Λ) (ν : N) : ℝ := ∑ x, B ν x * vl (σ x)
/-- The matrix of the outcome `ξ`. -/
noncomputable def Kr (ξ : N → ℝ) : Op Λ := ∑ σ, (kk (am B σ) ξ : ℂ) • Pj α σ

omit [DecidableEq N] in
theorem ev_Kr (ξ : N → ℝ) (X : Op Λ) : ev (Kr α B ξ *ᵥ ψ) X = ∑ σ, ∑ σ', ev ψ (Pj α σ * X * Pj α σ') * ((kk (am B σ) ξ * kk (am B σ') ξ : ℝ) : ℂ) := by
  have h1 : ev (Kr α B ξ *ᵥ ψ) X = ev ψ ((Kr α B ξ)ᴴ * X * Kr α B ξ) := by
    unfold ev; rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mul_assoc]
  have h2 : (Kr α B ξ)ᴴ = Kr α B ξ := by
    unfold Kr; rw [conjTranspose_sum]
    exact sum_congr rfl fun σ _ => by rw [conjTranspose_smul, Pj_H, RCLike.star_def, Complex.conj_ofReal]
  rw [h1, h2, Kr, Finset.sum_mul, Finset.sum_mul, ev_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum, ev_sum]
  refine sum_congr rfl fun σ' _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ev_smul, ev_smul]; push_cast; ring

variable {R : Op Λ} {f : Cfg Λ → Cfg Λ} (hR : ∀ σ, R * Pj α σ = Pj α (f σ) * R) (hf : ∀ σ, f (f σ) = σ) (g : Cfg Λ → ℂ)

include hR hf in
theorem e0 : HI (fun ξ => ev (Kr α B ξ *ᵥ ψ) (Dg α g * R)) (ev ψ (Dg α (fun σ => (ov (am B σ) (am B (f σ)) : ℂ) * g σ) * R)) := by
  rw [← flipsum α hR hf (fun σ σ' => (ov (am B σ) (am B σ') : ℂ)) g, ev_sum]
  refine HI.congr (HI.sum univ fun σ _ => HI.sum univ fun σ' _ => (h0 (am B σ) (am B σ')).mul (ev ψ (Pj α σ * (Dg α g * R) * Pj α σ')))
    (fun ξ => ev_Kr α B ψ ξ _) (sum_congr rfl fun σ _ => ?_)
  rw [ev_sum]; exact sum_congr rfl fun σ' _ => by rw [ev_smul, mul_comm]
include hR hf in
theorem e1 (ν : N) : HI (fun ξ => (ξ ν : ℂ) * ev (Kr α B ξ *ᵥ ψ) (Dg α g * R))
    (ev ψ (Dg α (fun σ => ((ov (am B σ) (am B (f σ)) * ((am B σ ν + am B (f σ) ν) / 2) : ℝ) : ℂ) * g σ) * R)) := by
  rw [← flipsum α hR hf (fun σ σ' => ((ov (am B σ) (am B σ') * ((am B σ ν + am B σ' ν) / 2) : ℝ) : ℂ)) g, ev_sum]
  refine HI.congr (HI.sum univ fun σ _ => HI.sum univ fun σ' _ => (h1 (am B σ) (am B σ') ν).mul (ev ψ (Pj α σ * (Dg α g * R) * Pj α σ')))
    (fun ξ => ?_) (sum_congr rfl fun σ _ => ?_)
  · rw [ev_Kr, mul_sum]; refine sum_congr rfl fun σ _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun σ' _ => by push_cast; ring
  · rw [ev_sum]; exact sum_congr rfl fun σ' _ => by rw [ev_smul, mul_comm]
theorem e2 (ν μ : N) : HI (fun ξ => (ξ ν : ℂ) * ξ μ * nrm (Kr α B ξ *ᵥ ψ))
    (ev ψ (Dg α fun σ => ((am B σ ν * am B σ μ + if ν = μ then 1 else 0 : ℝ) : ℂ))) := by
  have k : ∀ σ σ' : Cfg Λ, Pj α σ * 1 * Pj α σ' = if σ = σ' then Pj α σ else 0 := fun σ σ' => by rw [mul_one, Pj_mul]
  refine HI.congr (HI.sum univ fun σ _ => (h2 (am B σ) ν μ).mul (ev ψ (Pj α σ))) (fun ξ => ?_) ?_
  · rw [← ev_one, ev_Kr, mul_sum]; refine sum_congr rfl fun σ _ => ?_
    rw [sum_eq_single σ (fun σ' _ h => by rw [k, if_neg (Ne.symm h)]; simp [ev]) (by simp), k, if_pos rfl]; push_cast; ring
  · unfold Dg; rw [ev_sum]; exact sum_congr rfl fun σ _ => by rw [ev_smul, mul_comm]
end meas
end XYT
