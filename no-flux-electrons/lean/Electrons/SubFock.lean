/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.SortedExponentials

/-!
# The Fock space of some of the modes as a subspace of the Fock space of all modes

`ι : M1 → M2` an injection of modes, `R`: the modes outside the image that are FULL (the others outside are empty).
`exists_iso`: a matrix `I` with `I* I = 1` that intertwines the operators of `M1` with those of the modes `ι i`; its range is the set of all states in
which every mode outside the image is in the state given by `R`.  For electrons and storage modes this is the statement
"the electrons with the storage in its starting state are the electrons".
-/

open Matrix Finset
open scoped ComplexConjugate

noncomputable section

namespace EF

section act
variable {M : Type} [Fintype M] [LinearOrder M]

theorem sg_sqC (k : M) (ζ : Finset M) : (GD.sg k ζ : ℂ) * GD.sg k ζ = 1 := by rw [← Complex.ofReal_mul, GD.sg_sq, Complex.ofReal_one]
theorem a_act' (k : M) (ψ : Finset M → ℂ) (ζ : Finset M) : (a k *ᵥ ψ) ζ = if k ∈ ζ then 0 else (GD.sg k ζ : ℂ) * ψ (insert k ζ) := by
  rw [a_act]; split_ifs
  · rfl
  · congr 1; unfold GD.sg GD.below; push_cast; rfl

theorem a_entry (k : M) (η ζ : Finset M) : a k η ζ = if k ∈ η then 0 else (GD.sg k η : ℂ) * (if insert k η = ζ then 1 else 0) := by
  have h := a_act' k (Pi.single ζ 1) η
  rw [mulVec_single_one] at h
  refine Eq.trans h ?_
  split_ifs with h1 h2
  · rfl
  · rw [h2, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h2]

theorem aH_act (k : M) (ψ : Finset M → ℂ) (ζ : Finset M) : ((a k)ᴴ *ᵥ ψ) ζ = if k ∈ ζ then (GD.sg k (ζ.erase k) : ℂ) * ψ (ζ.erase k) else 0 := by
  simp only [mulVec, dotProduct, conjTranspose_apply, a_entry]
  split_ifs with h
  · rw [sum_eq_single (ζ.erase k)]
    · rw [ite_eq_right (notMem_erase k ζ), insert_erase h, ite_eq_left rfl, mul_one, RCLike.star_def, Complex.conj_ofReal]
    · intro η _ hη
      by_cases h1 : k ∈ η
      · rw [ite_eq_left h1, star_zero, zero_mul]
      · rw [ite_eq_right h1, ite_eq_right fun h2 => hη (by rw [← h2, erase_insert h1]), mul_zero, star_zero, zero_mul]
    · intro h1; exact absurd (mem_univ _) h1
  · refine sum_eq_zero fun η _ => ?_
    by_cases h1 : k ∈ η
    · rw [ite_eq_left h1, star_zero, zero_mul]
    · rw [ite_eq_right h1, ite_eq_right fun h2 => h (by rw [← h2]; exact mem_insert_self _ _), mul_zero, star_zero, zero_mul]

theorem aH_single (k : M) (η : Finset M) : (a k)ᴴ *ᵥ (Pi.single η 1 : Finset M → ℂ) = if k ∈ η then 0 else (GD.sg k η : ℂ) • Pi.single (insert k η) 1 := by
  funext ζ
  rw [aH_act]
  by_cases h : k ∈ η
  · rw [ite_eq_left h]
    by_cases h1 : k ∈ ζ
    · rw [ite_eq_left h1, Pi.single_eq_of_ne (fun h2 => by rw [← h2] at h; exact notMem_erase k ζ h), mul_zero]; rfl
    · rw [ite_eq_right h1]; rfl
  · rw [ite_eq_right h, Pi.smul_apply, smul_eq_mul]
    by_cases h1 : ζ = insert k η
    · subst h1
      rw [ite_eq_left (mem_insert_self k η), erase_insert h, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h1, mul_zero]
      by_cases h2 : k ∈ ζ
      · rw [ite_eq_left h2, Pi.single_eq_of_ne (fun h3 => h1 (by rw [← h3, insert_erase h2])), mul_zero]
      · rw [ite_eq_right h2]

theorem a_single (k : M) (η : Finset M) : a k *ᵥ (Pi.single η 1 : Finset M → ℂ) = if k ∈ η then (GD.sg k (η.erase k) : ℂ) • Pi.single (η.erase k) 1 else 0 := by
  funext ζ
  rw [a_act']
  by_cases h : k ∈ η
  · rw [ite_eq_left h, Pi.smul_apply, smul_eq_mul]
    by_cases h1 : ζ = η.erase k
    · subst h1
      rw [ite_eq_right (notMem_erase k η), insert_erase h, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h1, mul_zero]
      by_cases h2 : k ∈ ζ
      · rw [ite_eq_left h2]
      · rw [ite_eq_right h2, Pi.single_eq_of_ne (fun h3 => h1 (by rw [← h3, erase_insert h2])), mul_zero]
  · rw [ite_eq_right h]
    by_cases h2 : k ∈ ζ
    · rw [ite_eq_left h2]; rfl
    · rw [ite_eq_right h2, Pi.single_eq_of_ne (fun h3 => h (by rw [← h3]; exact mem_insert_self _ _)), mul_zero]; rfl
end act

section iso
variable {M1 M2 : Type} [Fintype M1] [LinearOrder M1] [Fintype M2] [LinearOrder M2]

/-- `I` embeds the states of the modes `M1`; the modes outside the image are full (`R`) or empty. -/
structure Iso (ι : M1 → M2) (R : M2 → Prop) (I : Matrix (Finset M2) (Finset M1) ℂ) : Prop where
  iso : Iᴴ * I = 1
  an : ∀ i, a (ι i) * I = I * a i
  cr : ∀ i, (a (ι i))ᴴ * I = I * (a i)ᴴ
  emp : ∀ k, k ∉ Set.range ι → ¬ R k → a k * I = 0
  ful : ∀ k, k ∉ Set.range ι → R k → (a k)ᴴ * I = 0
  all : ∀ v : Finset M2 → ℂ, (∀ k, k ∉ Set.range ι → ¬ R k → a k *ᵥ v = 0) → (∀ k, k ∉ Set.range ι → R k → (a k)ᴴ *ᵥ v = 0) → I *ᵥ (Iᴴ *ᵥ v) = v

theorem ext_single {m n : Type} [Fintype n] [DecidableEq n] {A B : Matrix m n ℂ} (h : ∀ ξ, A *ᵥ Pi.single ξ 1 = B *ᵥ Pi.single ξ 1) : A = B :=
  Matrix.ext_of_mulVec_single h

theorem exists_iso {ι : M1 → M2} (hι : Function.Injective ι) (R : M2 → Prop) : ∃ I, Iso ι R I := by
  classical
  let e : M1 ↪ M2 := ⟨ι, hι⟩
  let Rs : Finset M2 := univ.filter fun k => k ∉ Set.range ι ∧ R k
  let η : Finset M1 → Finset M2 := fun ξ => Rs ∪ ξ.map e
  have mη : ∀ (i : M1) ξ, ι i ∈ η ξ ↔ i ∈ ξ := fun i ξ => by
    simp only [η, Rs, mem_union, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact absurd ⟨i, rfl⟩ h.1
      · exact hι h ▸ hj
    · exact fun h => Or.inr ⟨i, h, rfl⟩
  have mη' : ∀ k, k ∉ Set.range ι → ∀ ξ, (k ∈ η ξ ↔ R k) := fun k hk ξ => by
    simp only [η, Rs, mem_union, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro (h | ⟨j, _, h⟩)
      · exact h.2
      · exact absurd ⟨j, h⟩ hk
    · exact fun h => Or.inl ⟨hk, h⟩
  have ηinj : Function.Injective η := fun ξ ξ' h => by ext i; rw [← mη i ξ, h, mη]
  have ηins : ∀ i ξ, η (insert i ξ) = insert (ι i) (η ξ) := fun i ξ => by
    simp only [η, map_insert]; rw [union_insert]; rfl
  have hD : ∀ i j, (a (ι i))ᴴ * (a (ι j))ᴴ = -((a (ι j))ᴴ * (a (ι i))ᴴ) := fun i j => by
    rw [← conjTranspose_mul, a_a, conjTranspose_neg, conjTranspose_mul]
  let V : Finset M1 → Finset M2 → ℂ := fun ξ => Dz (fun i => (a (ι i))ᴴ) ξ *ᵥ Pi.single (η ∅) 1
  have Vins : ∀ i ξ, i ∉ ξ → (a (ι i))ᴴ *ᵥ V ξ = (GD.sg i ξ : ℂ) • V (insert i ξ) := fun i ξ h => by
    show (a (ι i))ᴴ *ᵥ (Dz (fun i => (a (ι i))ᴴ) ξ *ᵥ _) = _
    rw [mulVec_mulVec, mul_Dz hD, ite_eq_right h, smul_mulVec]
  have Vin : ∀ i ξ, i ∈ ξ → (a (ι i))ᴴ *ᵥ V ξ = 0 := fun i ξ h => by
    show (a (ι i))ᴴ *ᵥ (Dz (fun i => (a (ι i))ᴴ) ξ *ᵥ _) = _
    rw [mulVec_mulVec, mul_Dz hD, ite_eq_left h, zero_mulVec]
  have V1 : ∀ ξ, ∃ ε : ℝ, ε * ε = 1 ∧ V ξ = (ε : ℂ) • Pi.single (η ξ) 1 := by
    intro ξ
    induction ξ using Finset.induction_on with
    | empty => exact ⟨1, one_mul _, by show Dz _ ∅ *ᵥ _ = _; rw [show Dz (fun i => (a (ι i))ᴴ) ∅ = 1 by simp [Dz], one_mulVec, Complex.ofReal_one, one_smul]⟩
    | insert i ξ hi ih =>
      obtain ⟨ε, h1, h2⟩ := ih
      have h3 := Vins i ξ hi
      rw [h2, mulVec_smul, aH_single, ite_eq_right fun h => hi ((mη i ξ).1 h), ← ηins, smul_smul] at h3
      have h4 := congrArg (fun v => (GD.sg i ξ : ℂ) • v) h3
      simp only [smul_smul] at h4
      rw [sg_sqC, one_smul] at h4
      refine ⟨GD.sg i ξ * (ε * GD.sg (ι i) (η ξ)), ?_, by rw [← h4]; push_cast; rfl⟩
      have a1 := GD.sg_sq i ξ; have a2 := GD.sg_sq (ι i) (η ξ)
      linear_combination (GD.sg i ξ * GD.sg i ξ * (GD.sg (ι i) (η ξ) * GD.sg (ι i) (η ξ))) * h1 + (GD.sg i ξ * GD.sg i ξ) * a2 + a1
  choose ε hε hV using V1
  have hεc : ∀ ξ, (ε ξ : ℂ) * ε ξ = 1 := fun ξ => by rw [← Complex.ofReal_mul, hε, Complex.ofReal_one]
  let I : Matrix (Finset M2) (Finset M1) ℂ := Matrix.of fun j ξ => V ξ j
  have hI : ∀ ξ, I *ᵥ Pi.single ξ 1 = V ξ := fun ξ => by rw [mulVec_single_one]; rfl
  have iso : Iᴴ * I = 1 := by
    ext ξ ξ'
    show ∑ j, star (V ξ j) * V ξ' j = _
    rw [hV, hV, sum_eq_single (η ξ)]
    · by_cases h : ξ = ξ'
      · subst h; rw [one_apply_eq]; simp [hεc]
      · rw [one_apply_ne h, Pi.smul_apply (ε ξ' : ℂ), Pi.single_eq_of_ne fun h' => h (ηinj h'), smul_zero, mul_zero]
    · intro j _ hj; rw [Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, star_zero, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  refine ⟨I, iso, fun i => ext_single fun ξ => ?_, fun i => ext_single fun ξ => ?_, fun k hk hR => ext_single fun ξ => ?_, fun k hk hR => ext_single fun ξ => ?_, ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, hI, a_single]
    by_cases h : i ∈ ξ
    · have h1 := Vins i (ξ.erase i) (notMem_erase i ξ)
      rw [insert_erase h] at h1
      have h2 : V ξ = (GD.sg i (ξ.erase i) : ℂ) • ((a (ι i))ᴴ *ᵥ V (ξ.erase i)) := by rw [h1, smul_smul, sg_sqC, one_smul]
      have h3 : a (ι i) *ᵥ V (ξ.erase i) = 0 := by
        rw [hV, mulVec_smul, a_single, ite_eq_right fun h' => notMem_erase i ξ ((mη i _).1 h'), smul_zero]
      rw [ite_eq_left h, mulVec_smul, hI, h2, mulVec_smul, mulVec_mulVec, a_aH, ite_eq_left rfl, sub_mulVec, one_mulVec, ← mulVec_mulVec, h3, mulVec_zero, sub_zero]
    · rw [ite_eq_right h, mulVec_zero, hV, mulVec_smul, a_single, ite_eq_right fun h' => h ((mη i _).1 h'), smul_zero]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, hI, aH_single]
    by_cases h : i ∈ ξ
    · rw [ite_eq_left h, mulVec_zero, Vin i ξ h]
    · rw [ite_eq_right h, mulVec_smul, hI, Vins i ξ h]
  · rw [← mulVec_mulVec, hI, zero_mulVec, hV, mulVec_smul, a_single, ite_eq_right fun h => hR ((mη' k hk ξ).1 h), smul_zero]
  · rw [← mulVec_mulVec, hI, zero_mulVec, hV, mulVec_smul, aH_single, ite_eq_left ((mη' k hk ξ).2 hR), smul_zero]
  · intro v h1 h2
    have h3 : v = I *ᵥ fun ξ => (ε ξ : ℂ) * v (η ξ) := by
      funext j
      show v j = ∑ ξ, V ξ j * ((ε ξ : ℂ) * v (η ξ))
      by_cases hj : ∃ ξ, j = η ξ
      · obtain ⟨ξ, rfl⟩ := hj
        rw [sum_eq_single ξ]
        · rw [hV, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, ← mul_assoc, hεc, one_mul]
        · intro ξ' _ h; rw [hV, Pi.smul_apply, Pi.single_eq_of_ne fun h' => h (ηinj h').symm, smul_zero, zero_mul]
        · intro h; exact absurd (mem_univ _) h
      · rw [sum_eq_zero fun ξ _ => by rw [hV, Pi.smul_apply, Pi.single_eq_of_ne fun h => hj ⟨ξ, h⟩, smul_zero, zero_mul]]
        by_contra hv
        apply hj
        refine ⟨univ.filter fun i => ι i ∈ j, ?_⟩
        ext k
        by_cases hk : k ∈ Set.range ι
        · obtain ⟨i, rfl⟩ := hk; rw [mη]; simp
        · rw [mη' k hk]
          constructor
          · intro hkj; by_contra hR
            have h4 := congrFun (h1 k hk hR) (j.erase k)
            rw [a_act', ite_eq_right (notMem_erase k j), insert_erase hkj] at h4
            have h5 : (GD.sg k (j.erase k) : ℂ) ≠ 0 := fun h => by have := sg_sqC k (j.erase k); rw [h, zero_mul] at this; exact zero_ne_one this
            exact hv ((mul_eq_zero.1 h4).resolve_left h5)
          · intro hR; by_contra hkj
            have h4 := congrFun (h2 k hk hR) (insert k j)
            rw [aH_act, ite_eq_left (mem_insert_self k j), erase_insert hkj] at h4
            have h5 : (GD.sg k j : ℂ) ≠ 0 := fun h => by have := sg_sqC k j; rw [h, zero_mul] at this; exact zero_ne_one this
            exact hv ((mul_eq_zero.1 h4).resolve_left h5)
    rw [h3, mulVec_mulVec _ Iᴴ, iso, one_mulVec]

/-- Two embeddings with the same modes and the same outside state differ by a phase. -/
theorem iso_unique {ι : M1 → M2} {R : M2 → Prop} {I I' : Matrix (Finset M2) (Finset M1) ℂ} (h : Iso ι R I) (h' : Iso ι R I') :
    ∃ z : ℂ, conj z * z = 1 ∧ I' = z • I := by
  set Y := Iᴴ * I' with hY
  have r1 : I * Y = I' := ext_single fun ξ => by
    rw [hY, ← Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    refine h.all _ (fun k hk hR => ?_) fun k hk hR => ?_
    · rw [mulVec_mulVec, h'.emp k hk hR, zero_mulVec]
    · rw [mulVec_mulVec, h'.ful k hk hR, zero_mulVec]
  have adj : ∀ {J : Matrix (Finset M2) (Finset M1) ℂ}, Iso ι R J → ∀ i, Jᴴ * a (ι i) = a i * Jᴴ ∧ Jᴴ * (a (ι i))ᴴ = (a i)ᴴ * Jᴴ := fun hJ i => by
    have h1 := congrArg conjTranspose (hJ.cr i); have h2 := congrArg conjTranspose (hJ.an i)
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose] at h1
    rw [conjTranspose_mul, conjTranspose_mul] at h2
    exact ⟨h1, h2⟩
  have c1 : ∀ i, a i * Y = Y * a i := fun i => by
    rw [hY, ← Matrix.mul_assoc, ← (adj h i).1, Matrix.mul_assoc, h'.an, Matrix.mul_assoc]
  have c2 : ∀ i, (a i)ᴴ * Y = Y * (a i)ᴴ := fun i => by
    rw [hY, ← Matrix.mul_assoc, ← (adj h i).2, Matrix.mul_assoc, h'.cr, Matrix.mul_assoc]
  set f := Y *ᵥ (Pi.single ∅ 1 : Finset M1 → ℂ) with hf
  have f0 : f = f ∅ • Pi.single ∅ 1 := by
    funext ζ
    by_cases hζ : ζ = ∅
    · subst hζ; rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · rw [Pi.smul_apply, Pi.single_eq_of_ne hζ, smul_zero]
      obtain ⟨k, hk⟩ := nonempty_iff_ne_empty.2 hζ
      have h1 : a k *ᵥ f = 0 := by rw [hf, mulVec_mulVec, c1, ← mulVec_mulVec, a_single, ite_eq_right (notMem_empty k), mulVec_zero]
      have h4 := congrFun h1 (ζ.erase k)
      rw [a_act', ite_eq_right (notMem_erase k ζ), insert_erase hk] at h4
      have h5 : (GD.sg k (ζ.erase k) : ℂ) ≠ 0 := fun h => by have := sg_sqC k (ζ.erase k); rw [h, zero_mul] at this; exact zero_ne_one this
      exact (mul_eq_zero.1 h4).resolve_left h5
  have Yz : Y = f ∅ • (1 : Mat M1) := by
    refine ext_single fun ξ => ?_
    rw [smul_mulVec, one_mulVec]
    induction ξ using Finset.induction_on with
    | empty => rw [← hf]; exact f0
    | insert i ξ hi ih =>
      have h1 := aH_single i ξ
      rw [ite_eq_right hi] at h1
      have h2 : (Pi.single (insert i ξ) 1 : Finset M1 → ℂ) = (GD.sg i ξ : ℂ) • ((a i)ᴴ *ᵥ Pi.single ξ 1) := by rw [h1, smul_smul, sg_sqC, one_smul]
      rw [h2, mulVec_smul, mulVec_mulVec, ← c2, ← mulVec_mulVec, ih, mulVec_smul, smul_comm]
  refine ⟨f ∅, ?_, by rw [← r1, Yz, Matrix.mul_smul, Matrix.mul_one]⟩
  have h1 : I'ᴴ * I' = 1 := h'.iso
  rw [← r1, Yz, Matrix.mul_smul, Matrix.mul_one, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, h.iso, smul_smul] at h1
  have h2 := congrFun (congrFun h1 ∅) ∅
  rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h2
  exact h2
end iso
end EF
