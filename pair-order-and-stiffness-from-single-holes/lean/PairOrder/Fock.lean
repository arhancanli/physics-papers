import PairOrder.Model
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The anticommutation relations have a model: the Fock space on a finite set of modes

`r` numbers the modes; the sign of an operator counts the occupied modes with smaller number.
-/

open Finset

namespace PairOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sign that belongs to the mode `i` in the configuration `S`. -/
noncomputable def sgn (r : ι → ℕ) (i : ι) (S : Finset ι) : ℂ := (-1) ^ (S.filter fun j => r j < r i).card

theorem sgn_mul_self (r : ι → ℕ) (i : ι) (S : Finset ι) : sgn r i S * sgn r i S = 1 := by
  rw [sgn, ← pow_add, ← two_mul, pow_mul]; simp

theorem sgn_insert (r : ι → ℕ) {i j : ι} {S : Finset ι} (hj : j ∉ S) :
    sgn r i (insert j S) = (if r j < r i then -1 else 1) * sgn r i S := by
  unfold sgn
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [hj]), pow_succ]; ring
  · rw [one_mul]

/-- Annihilation of the mode `i`. -/
noncomputable def ann (r : ι → ℕ) (i : ι) :
    EuclideanSpace ℂ (Finset ι) →L[ℂ] EuclideanSpace ℂ (Finset ι) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ => WithLp.toLp 2 fun S => if i ∈ S then 0 else sgn r i S * ψ (insert i S)
      map_add' := fun ψ φ => by
        ext S; by_cases h : i ∈ S <;> simp [h, mul_add]
      map_smul' := fun a ψ => by
        ext S; by_cases h : i ∈ S <;> simp [h, mul_left_comm] }

/-- Creation of the mode `i`. -/
noncomputable def cre (r : ι → ℕ) (i : ι) :
    EuclideanSpace ℂ (Finset ι) →L[ℂ] EuclideanSpace ℂ (Finset ι) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ => WithLp.toLp 2 fun S => if i ∈ S then sgn r i S * ψ (S.erase i) else 0
      map_add' := fun ψ φ => by
        ext S; by_cases h : i ∈ S <;> simp [h, mul_add]
      map_smul' := fun a ψ => by
        ext S; by_cases h : i ∈ S <;> simp [h, mul_left_comm] }

theorem ann_apply (r : ι → ℕ) (i : ι) (ψ : EuclideanSpace ℂ (Finset ι)) (S : Finset ι) :
    ann r i ψ S = if i ∈ S then 0 else sgn r i S * ψ (insert i S) := rfl

theorem cre_apply (r : ι → ℕ) (i : ι) (ψ : EuclideanSpace ℂ (Finset ι)) (S : Finset ι) :
    cre r i ψ S = if i ∈ S then sgn r i S * ψ (S.erase i) else 0 := rfl

theorem star_ann (r : ι → ℕ) (i : ι) : star (ann r i) = cre r i := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro φ ψ
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have e1 : ∀ S, inner ℂ (cre r i φ S) (ψ S)
      = if i ∈ S then inner ℂ (sgn r i S * φ (S.erase i)) (ψ S) else 0 := by
    intro S; rw [cre_apply]; split_ifs <;> simp
  have e2 : ∀ S, inner ℂ (φ S) (ann r i ψ S)
      = if i ∉ S then inner ℂ (φ S) (sgn r i S * ψ (insert i S)) else 0 := by
    intro S; rw [ann_apply]; by_cases h : i ∈ S <;> simp [h]
  simp only [e1, e2]
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (fun S => S.erase i) (fun S => insert i S) ?_ ?_ ?_ ?_ ?_
  · intro S _; simp
  · intro S _; simp
  · intro S hS; exact insert_erase (by simpa using hS)
  · intro S hS; exact erase_insert (by simpa using hS)
  · intro S hS
    have hi : i ∈ S := by simpa using hS
    have h1 : sgn r i S = sgn r i (S.erase i) := by
      conv_lhs => rw [← insert_erase hi]
      rw [sgn_insert r (notMem_erase i S)]; simp
    have h2 : (starRingEnd ℂ) (sgn r i (S.erase i)) = sgn r i (S.erase i) := by simp [sgn]
    rw [insert_erase hi, h1, ← smul_eq_mul, ← smul_eq_mul, inner_smul_left, inner_smul_right, h2]

theorem sign_pair {r : ι → ℕ} (hr : Function.Injective r) {i j : ι} (h : i ≠ j) :
    (if r i < r j then (-1 : ℂ) else 1) = -(if r j < r i then -1 else 1) := by
  rcases lt_or_gt_of_ne (fun e => h (hr e)) with h1 | h1
  · rw [if_pos h1, if_neg (not_lt.mpr h1.le)]
  · rw [if_neg (not_lt.mpr h1.le), if_pos h1, neg_neg]

/-- **The Fock space satisfies all the relations.** -/
theorem electrons_fock {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {r : Λ × Bool → ℕ}
    (hr : Function.Injective r) : Electrons (ann r) (EuclideanSpace.single ∅ 1) where
  anti i j := by
    by_cases hij : i = j
    · subst hij
      ext ψ S
      change ann r i (ann r i ψ) S + ann r i (ann r i ψ) S = 0
      simp [ann_apply]
    · ext ψ S
      change ann r i (ann r j ψ) S + ann r j (ann r i ψ) S = 0
      by_cases h1 : i ∈ S
      · simp [ann_apply, h1]
      by_cases h2 : j ∈ S
      · simp [ann_apply, h2]
      have n1 : j ∉ insert i S := by simp [h2, Ne.symm hij]
      have n2 : i ∉ insert j S := by simp [h1, hij]
      rw [ann_apply, ann_apply, ann_apply, ann_apply, if_neg h1, if_neg n1, if_neg h2, if_neg n2,
        sgn_insert r h1, sgn_insert r h2, sign_pair hr hij, Finset.insert_comm j i S]
      ring
  mixed i j := by
    rw [star_ann]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      ext ψ S
      change ann r i (cre r i ψ) S + cre r i (ann r i ψ) S = ψ S
      by_cases h1 : i ∈ S
      · have h3 : sgn r i S = sgn r i (S.erase i) := by
          conv_lhs => rw [← insert_erase h1]
          rw [sgn_insert r (notMem_erase i S)]; simp
        rw [ann_apply, cre_apply, cre_apply, ann_apply, if_pos h1, if_pos h1, if_neg (notMem_erase i S),
          insert_erase h1, h3, ← mul_assoc, sgn_mul_self, one_mul, zero_add]
      · rw [ann_apply, cre_apply, cre_apply, if_neg h1, if_neg h1, if_pos (mem_insert_self i S),
          erase_insert h1, sgn_insert r h1, if_neg (lt_irrefl _), one_mul, ← mul_assoc, sgn_mul_self,
          one_mul, add_zero]
    · rw [if_neg hij]
      ext ψ S
      change ann r i (cre r j ψ) S + cre r j (ann r i ψ) S = 0
      by_cases h1 : i ∈ S
      · have : i ∈ S.erase j := mem_erase.mpr ⟨hij, h1⟩
        rw [ann_apply, cre_apply, cre_apply, ann_apply, if_pos h1, if_pos this]; simp
      by_cases h2 : j ∈ S
      · have n1 : j ∈ insert i S := mem_insert_of_mem h2
        have n2 : i ∉ S.erase j := fun h => h1 (mem_of_mem_erase h)
        have h3 : sgn r i S = (if r j < r i then -1 else 1) * sgn r i (S.erase j) := by
          conv_lhs => rw [← insert_erase h2]
          rw [sgn_insert r (notMem_erase j S)]
        have h4 : ((if r j < r i then (-1 : ℂ) else 1)) * (if r j < r i then -1 else 1) = 1 := by
          split_ifs <;> norm_num
        rw [ann_apply, cre_apply, cre_apply, ann_apply, if_neg h1, if_pos n1, if_pos h2, if_neg n2,
          erase_insert_of_ne hij, sgn_insert r h1, sign_pair hr hij, h3]
        linear_combination (-(sgn r i (S.erase j) * sgn r j S * ψ (insert i (S.erase j)))) * h4
      · have n1 : j ∉ insert i S := by simp [h2, Ne.symm hij]
        rw [ann_apply, cre_apply, cre_apply, if_neg h1, if_neg n1, if_neg h2]; simp
  vac_zero i := by
    ext S
    rw [ann_apply]
    simp
  vac_norm := by simp

end PairOrder
