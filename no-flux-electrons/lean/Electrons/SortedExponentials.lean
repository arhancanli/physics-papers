/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.Block

/-!
# Exponentials of matrices under linear maps, sorted products of anticommuting matrices, and a trace formula

* `exp_rel`: if two linear functionals agree on all powers, `f (X^k) = g (Z^k)`, they agree on the exponentials.
* `Bz B ζ`: the product of the anticommuting matrices `B u`, `u ∈ ζ`, in DEcreasing order of `u`; `Bz_mul`: `Bz ζ * B u = ± Bz (insert u ζ)`, or `0`.
* `a_tv`: the numbers `ζ ↦ Tr (Bz ζ * Z)` form a vector of the Fock space of the letters `u`, and `Z ↦ B u * Z` is the annihilation of `u`.
* `cross_expand`: the exponential of commuting terms that act as `Ψ ↦ B u Ψ (B u)*` is a sum over all sets `ζ`.
* `trace_fold`: `Tr X = ∑ c Tr Z Tr Y` if `X` acts as `Ψ ↦ ∑ c Z Ψ Y` on the matrices of the states.
-/

open Matrix Finset
open scoped ComplexConjugate

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section expo
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
theorem hasSum_exp (X : Matrix m m ℂ) : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • X ^ k) (NormedSpace.exp X) :=
  NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X

theorem exp_rel (X : Matrix m m ℂ) (Z : Matrix n n ℂ) (f : Matrix m m ℂ →ₗ[ℂ] ℂ) (g : Matrix n n ℂ →ₗ[ℂ] ℂ)
    (h : ∀ k : ℕ, f (X ^ k) = g (Z ^ k)) : f (NormedSpace.exp X) = g (NormedSpace.exp Z) := by
  have h1 := (hasSum_exp X).map f f.continuous_of_finiteDimensional
  have h2 := (hasSum_exp Z).map g g.continuous_of_finiteDimensional
  have e : (f ∘ fun k : ℕ => ((k.factorial : ℂ)⁻¹) • X ^ k) = (g ∘ fun k : ℕ => ((k.factorial : ℂ)⁻¹) • Z ^ k) := by
    funext k; simp only [Function.comp, map_smul, h]
  rw [e] at h1
  exact h1.unique h2

theorem exp_sq_zero {X : Matrix m m ℂ} (h : X * X = 0) : NormedSpace.exp X = 1 + X := by
  have h1 := hasSum_exp X
  have h2 : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • X ^ k) (∑ k ∈ range 2, ((k.factorial : ℂ)⁻¹) • X ^ k) :=
    hasSum_sum_of_ne_finset_zero fun k hk => by
      obtain ⟨j, rfl⟩ : ∃ j, k = 2 + j := ⟨k - 2, by have := mem_range.not.1 hk; omega⟩
      rw [pow_add, pow_two, h, zero_mul, smul_zero]
  rw [h1.unique h2, sum_range_succ, sum_range_one]; simp

/-- Intertwining: `G X = Z G` gives `G e^X = e^Z G`. -/
theorem exp_inter {G X Z : Matrix m m ℂ} (h : G * X = Z * G) : G * NormedSpace.exp X = NormedSpace.exp Z * G := by
  ext i j
  refine exp_rel X Z ⟨⟨fun Y => (G * Y) i j, fun Y Y' => by rw [mul_add, Matrix.add_apply]⟩, fun c Y => by
      show (G * (c • Y)) i j = c * (G * Y) i j
      rw [mul_smul_comm, Matrix.smul_apply, smul_eq_mul]⟩
    ⟨⟨fun Y => (Y * G) i j, fun Y Y' => by rw [add_mul, Matrix.add_apply]⟩, fun c Y => by
      show ((c • Y) * G) i j = c * (Y * G) i j
      rw [smul_mul_assoc, Matrix.smul_apply, smul_eq_mul]⟩ fun k => ?_
  show (G * X ^ k) i j = (Z ^ k * G) i j
  have h1 : G * X ^ k = Z ^ k * G := by
    induction k with
    | zero => rw [pow_zero, pow_zero, mul_one, one_mul]
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, h, ← mul_assoc, ← pow_succ]
  rw [h1]

variable {I : Type} [Fintype I] [DecidableEq I] (F : (I → ℂ) →ₗ[ℂ] Matrix n n ℂ)

theorem exp_L {X : Matrix I I ℂ} {Z : Matrix n n ℂ} (h : ∀ ψ, F (X *ᵥ ψ) = Z * F ψ) (ψ : I → ℂ) :
    F (NormedSpace.exp X *ᵥ ψ) = NormedSpace.exp Z * F ψ := by
  ext i j
  refine exp_rel X Z ⟨⟨fun Y => F (Y *ᵥ ψ) i j, fun Y Y' => by rw [add_mulVec, map_add, Matrix.add_apply]⟩, fun c Y => by
      show F ((c • Y) *ᵥ ψ) i j = c * F (Y *ᵥ ψ) i j
      rw [smul_mulVec, map_smul, Matrix.smul_apply, smul_eq_mul]⟩
    ⟨⟨fun Y => (Y * F ψ) i j, fun Y Y' => by rw [add_mul, Matrix.add_apply]⟩, fun c Y => by
      show ((c • Y) * F ψ) i j = c * (Y * F ψ) i j
      rw [smul_mul_assoc, Matrix.smul_apply, smul_eq_mul]⟩ fun k => ?_
  show F (X ^ k *ᵥ ψ) i j = (Z ^ k * F ψ) i j
  have h1 : F (X ^ k *ᵥ ψ) = Z ^ k * F ψ := by
    induction k with
    | zero => rw [pow_zero, pow_zero, one_mulVec, one_mul]
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, h, ih, ← mul_assoc, ← pow_succ']
  rw [h1]

theorem exp_R {X : Matrix I I ℂ} {Y : Matrix n n ℂ} (h : ∀ ψ, F (X *ᵥ ψ) = F ψ * Y) (ψ : I → ℂ) :
    F (NormedSpace.exp X *ᵥ ψ) = F ψ * NormedSpace.exp Y := by
  ext i j
  refine exp_rel X Y ⟨⟨fun Y => F (Y *ᵥ ψ) i j, fun Y Y' => by rw [add_mulVec, map_add, Matrix.add_apply]⟩, fun c Y => by
      show F ((c • Y) *ᵥ ψ) i j = c * F (Y *ᵥ ψ) i j
      rw [smul_mulVec, map_smul, Matrix.smul_apply, smul_eq_mul]⟩
    ⟨⟨fun Y => (F ψ * Y) i j, fun Y Y' => by rw [mul_add, Matrix.add_apply]⟩, fun c Y => by
      show (F ψ * (c • Y)) i j = c * (F ψ * Y) i j
      rw [mul_smul_comm, Matrix.smul_apply, smul_eq_mul]⟩ fun k => ?_
  show F (X ^ k *ᵥ ψ) i j = (F ψ * Y ^ k) i j
  have h1 : F (X ^ k *ᵥ ψ) = F ψ * Y ^ k := by
    induction k with
    | zero => rw [pow_zero, pow_zero, one_mulVec, mul_one]
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, h, ih, mul_assoc, ← pow_succ]
  rw [h1]
end expo

/-! ### Sorted products -/
section sorted
variable {𝒰 m : Type} [Fintype 𝒰] [LinearOrder 𝒰] [Fintype m] [DecidableEq m]

theorem neg_self1 {X : Matrix m m ℂ} (h : X = -X) : X = 0 := by
  ext i j
  have h1 := congrFun (congrFun h i) j
  rw [Matrix.neg_apply] at h1
  rw [Matrix.zero_apply]
  linear_combination (1 / 2 : ℂ) * h1

/-- The product of the `D u`, `u ∈ ζ`, in increasing order. -/
def Dz (D : 𝒰 → Matrix m m ℂ) (ζ : Finset 𝒰) : Matrix m m ℂ := ((ζ.sort (· ≤ ·)).map D).prod

theorem Dz_insert (D : 𝒰 → Matrix m m ℂ) {u : 𝒰} {s : Finset 𝒰} (h : ∀ x ∈ s, u < x) : Dz D (insert u s) = D u * Dz D s := by
  unfold Dz
  rw [sort_insert (· ≤ ·) (fun b hb => (h b hb).le) (fun ha => lt_irrefl u (h u ha)), List.map_cons, List.prod_cons]

theorem mul_Dz {D : 𝒰 → Matrix m m ℂ} (hD : ∀ u v, D u * D v = -(D v * D u)) (s : Finset 𝒰) :
    ∀ y, D y * Dz D s = if y ∈ s then 0 else (GD.sg y s : ℂ) • Dz D (insert y s) := by
  induction s using Finset.induction_on_min with
  | empty => intro y; rw [ite_eq_right (notMem_empty y), Dz_insert D (by simp), PG.sg_min (by simp), Complex.ofReal_one, one_smul]
  | insert a s ha ih =>
    intro y
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rcases lt_trichotomy y a with h | h | h
    · have h1 : ∀ x ∈ insert a s, y < x := fun x hx => by
        rcases mem_insert.1 hx with rfl | hx
        · exact h
        · exact h.trans (ha x hx)
      rw [ite_eq_right fun hy => lt_irrefl y (h1 y hy), PG.sg_min fun x hx => (h1 x hx).le, Complex.ofReal_one, one_smul, Dz_insert D h1]
    · subst h
      rw [ite_eq_left (mem_insert_self y s), Dz_insert D ha, ← mul_assoc, neg_self1 (hD y y), zero_mul]
    · rw [Dz_insert D ha, ← mul_assoc, hD y a, neg_mul, mul_assoc, ih y]
      by_cases hy : y ∈ s
      · rw [ite_eq_left hy, ite_eq_left (mem_insert_of_mem hy), mul_zero, neg_zero]
      · have hy' : y ∉ insert a s := fun h' => by
          rcases mem_insert.1 h' with h'' | h''
          · exact h.ne' h''
          · exact hy h''
        have h2 : ∀ x ∈ insert y s, a < x := fun x hx => by
          rcases mem_insert.1 hx with rfl | hx
          · exact h
          · exact ha x hx
        rw [ite_eq_right hy, ite_eq_right hy', PG.sg_insert_lt has h, show insert y (insert a s) = insert a (insert y s) from by ext z; simp only [mem_insert]; tauto, Dz_insert D h2, mul_smul_comm, Complex.ofReal_neg, neg_smul]

/-- The product of the `B u`, `u ∈ ζ`, in decreasing order. -/
def Bz (B : 𝒰 → Matrix m m ℂ) (ζ : Finset 𝒰) : Matrix m m ℂ := (Dz (fun u => (B u)ᴴ) ζ)ᴴ

theorem Bz_empty (B : 𝒰 → Matrix m m ℂ) : Bz B ∅ = 1 := by unfold Bz Dz; simp

theorem Bz_mul {B : 𝒰 → Matrix m m ℂ} (hB : ∀ u v, B u * B v = -(B v * B u)) (ζ : Finset 𝒰) (u : 𝒰) :
    Bz B ζ * B u = if u ∈ ζ then 0 else (GD.sg u ζ : ℂ) • Bz B (insert u ζ) := by
  have hD : ∀ u v, (B u)ᴴ * (B v)ᴴ = -((B v)ᴴ * (B u)ᴴ) := fun u v => by
    rw [← conjTranspose_mul, hB v u, conjTranspose_neg, conjTranspose_mul]
  have h := congrArg conjTranspose (mul_Dz hD ζ u)
  rw [conjTranspose_mul, conjTranspose_conjTranspose] at h
  unfold Bz; rw [h]
  split_ifs
  · exact conjTranspose_zero
  · rw [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal]

/-- The numbers `Tr (Bz ζ * Z)`. -/
def tv (B : 𝒰 → Matrix m m ℂ) (Z : Matrix m m ℂ) (ζ : Finset 𝒰) : ℂ := trace (Bz B ζ * Z)

theorem a_tv {B : 𝒰 → Matrix m m ℂ} (hB : ∀ u v, B u * B v = -(B v * B u)) (Z : Matrix m m ℂ) (u : 𝒰) :
    a u *ᵥ tv B Z = tv B (B u * Z) := by
  funext ζ
  rw [a_act]
  unfold tv
  rw [← mul_assoc, Bz_mul hB]
  split_ifs
  · rw [zero_mul, trace_zero]
  · rw [smul_mul_assoc, trace_smul, smul_eq_mul]
    congr 1
    unfold GD.sg GD.below; push_cast; rfl

variable {I n : Type} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n] (F : (I → ℂ) →ₗ[ℂ] Matrix n n ℂ)

/-- The exponential of the terms that cross. -/
theorem cross_expand {B : 𝒰 → Matrix n n ℂ} (hB : ∀ u v, B u * B v = -(B v * B u)) {t : 𝒰 → Matrix I I ℂ} (c : 𝒰 → ℂ)
    (ht : ∀ u ψ, F (t u *ᵥ ψ) = B u * F ψ * (B u)ᴴ) (hc : ∀ u v, Commute (t u) (t v)) (hs : ∀ u, t u * t u = 0) (s : Finset 𝒰) :
    ∀ ψ, F (NormedSpace.exp (∑ u ∈ s, c u • t u) *ᵥ ψ) = ∑ ζ ∈ s.powerset, (∏ u ∈ ζ, c u) • (Bz B ζ * F ψ * (Bz B ζ)ᴴ) := by
  induction s using Finset.induction_on with
  | empty => intro ψ; simp [Bz_empty]
  | insert v s hv ih =>
    intro ψ
    have h1 : Commute (∑ u ∈ s, c u • t u) (c v • t v) := Commute.sum_left _ _ _ fun u _ => ((hc u v).smul_left _).smul_right _
    have h2 : NormedSpace.exp (c v • t v) = 1 + c v • t v := exp_sq_zero (by rw [smul_mul_smul_comm, hs, smul_zero])
    rw [sum_insert hv, add_comm, Matrix.exp_add_of_commute _ _ h1, h2, ← mulVec_mulVec, ih, sum_powerset_insert hv, ← sum_add_distrib]
    refine sum_congr rfl fun ζ hζ => ?_
    have hvζ : v ∉ ζ := fun h => hv (mem_powerset.1 hζ h)
    have h3 := Bz_mul hB ζ v
    rw [ite_eq_right hvζ] at h3
    have h4 : (GD.sg v ζ : ℂ) * GD.sg v ζ = 1 := by rw [← Complex.ofReal_mul, GD.sg_sq, Complex.ofReal_one]
    have h5 : Bz B ζ * (B v * F ψ * (B v)ᴴ) * (Bz B ζ)ᴴ = Bz B (insert v ζ) * F ψ * (Bz B (insert v ζ))ᴴ := by
      calc _ = (Bz B ζ * B v) * F ψ * (Bz B ζ * B v)ᴴ := by rw [conjTranspose_mul]; simp only [mul_assoc]
        _ = _ := by
          rw [h3, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, h4, one_smul]
    rw [add_mulVec, one_mulVec, smul_mulVec, map_add, map_smul, ht, prod_insert hvζ, mul_add, add_mul, smul_add, mul_smul_comm, smul_mul_assoc, h5,
      smul_smul, mul_comm (c v)]
end sorted

/-! ### The trace -/
section tr
variable {Λ Λ' A : Type} [Fintype Λ] [LinearOrder Λ] [Fintype Λ'] [LinearOrder Λ'] [Fintype A] [LinearOrder A] {r : Λ → Λ} {e : Λ → ℝ}
  {R : Matrix A A ℝ} (W : Fb Λ Λ' A r e R)

theorem fold_complete (Φ : Mat (Λ' ×ₗ A)) : ∑ ξ, trace ((W.F (Pi.single ξ 1))ᴴ * Φ) • W.F (Pi.single ξ 1) = Φ := by
  have h1 : ∀ ξ, trace ((W.F (Pi.single ξ 1))ᴴ * Φ) = W.G Φ ξ := fun ξ => by
    conv_lhs => rw [← W.FG Φ]
    rw [← W.inner, show (star (Pi.single ξ 1 : Finset (Λ ×ₗ A) → ℂ)) = Pi.single ξ 1 by
      funext i; by_cases hi : i = ξ
      · subst hi; simp
      · simp [hi]]
    exact single_one_dotProduct _ _
  simp only [h1, ← map_smul]
  rw [← map_sum]
  have h2 : (∑ ξ, W.G Φ ξ • (Pi.single ξ 1 : Finset (Λ ×ₗ A) → ℂ)) = W.G Φ := by
    funext i
    rw [Finset.sum_apply, sum_eq_single i]
    · simp
    · intro ξ _ hξ; simp [Ne.symm hξ]
    · intro h; exact absurd (mem_univ _) h
  rw [h2, W.FG]

theorem trace_core (Z Y : Mat (Λ' ×ₗ A)) :
    ∑ ξ, trace ((W.F (Pi.single ξ 1))ᴴ * (Z * W.F (Pi.single ξ 1) * Y)) = trace Z * trace Y := by
  have h1 : ∀ ξ, trace ((W.F (Pi.single ξ 1))ᴴ * (Z * W.F (Pi.single ξ 1) * Y))
      = ∑ i, ∑ j, trace ((W.F (Pi.single ξ 1))ᴴ * (Z * Matrix.single i j 1 * Y)) * W.F (Pi.single ξ 1) i j := fun ξ => by
    generalize W.F (Pi.single ξ 1) = M
    have h2 : Z * M * Y = ∑ i, ∑ j, M i j • (Z * Matrix.single i j 1 * Y) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single M]
      simp only [mul_sum, sum_mul]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℂ) by rw [Matrix.smul_single, smul_eq_mul, mul_one], mul_smul_comm, smul_mul_assoc]
    rw [h2]
    simp only [mul_sum, trace_sum, mul_smul_comm, trace_smul, smul_eq_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _
  simp only [h1]
  rw [sum_comm]
  have h3 : ∀ i j, ∑ ξ, trace ((W.F (Pi.single ξ 1))ᴴ * (Z * Matrix.single i j 1 * Y)) * W.F (Pi.single ξ 1) i j = Z i i * Y j j := fun i j => by
    have h4 := congrFun (congrFun (fold_complete W (Z * Matrix.single i j 1 * Y)) i) j
    rw [Matrix.sum_apply] at h4
    simp only [Matrix.smul_apply, smul_eq_mul] at h4
    rw [h4, mul_apply, sum_eq_single j]
    · rw [mul_apply, sum_eq_single i]
      · simp
      · intro k _ hk; rw [Matrix.single_apply_of_row_ne (Ne.symm hk), mul_zero]
      · intro h; exact absurd (mem_univ _) h
    · intro k _ hk
      have : (Z * Matrix.single i j (1 : ℂ)) i k = 0 := by
        rw [mul_apply]; exact sum_eq_zero fun l _ => by rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm hk), mul_zero]
      rw [this, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  calc _ = ∑ i, ∑ j, ∑ ξ, trace ((W.F (Pi.single ξ 1))ᴴ * (Z * Matrix.single i j 1 * Y)) * W.F (Pi.single ξ 1) i j :=
        sum_congr rfl fun i _ => sum_comm
    _ = ∑ i, ∑ j, Z i i * Y j j := sum_congr rfl fun i _ => sum_congr rfl fun j _ => h3 i j
    _ = _ := by unfold trace; rw [sum_mul_sum]; rfl

/-- **The trace over all states.** -/
theorem trace_fold {ι : Type} (s : Finset ι) (c : ι → ℂ) (Z Y : ι → Mat (Λ' ×ₗ A)) {X : Mat (Λ ×ₗ A)}
    (h : ∀ ψ, W.F (X *ᵥ ψ) = ∑ j ∈ s, c j • (Z j * W.F ψ * Y j)) : trace X = ∑ j ∈ s, c j * (trace (Z j) * trace (Y j)) := by
  have h1 : ∀ ξ, X ξ ξ = trace ((W.F (Pi.single ξ 1))ᴴ * W.F (X *ᵥ Pi.single ξ 1)) := fun ξ => by
    rw [← W.inner, show (star (Pi.single ξ 1 : Finset (Λ ×ₗ A) → ℂ)) = Pi.single ξ 1 by
      funext i; by_cases hi : i = ξ
      · subst hi; simp
      · simp [hi]]
    rw [single_one_dotProduct, mulVec_single_one]; rfl
  have h0 : trace X = ∑ ξ, X ξ ξ := rfl
  rw [h0, sum_congr rfl fun ξ _ => h1 ξ]
  simp only [h, mul_sum, trace_sum, mul_smul_comm, trace_smul, smul_eq_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, trace_core]
end tr
end EF
