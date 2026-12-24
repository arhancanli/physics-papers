/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.ImaginaryTime

/-!
# One block inside the lattice

`emB x : Mat A →⋆ₐ[ℂ] Mat (Λ ×ₗ A)` puts an operator of ONE block (Fock space of the modes `A`) at the point `x` of the lattice: `emB x (a α) = c_{x,α}`
(`emB_a`), `emB x (blk a κ) = blk (cB x) κ` (`emB_blk`).  Every identity between operators of one block holds at every point of the lattice.
* `gen`: the letters `a α`, `(a α)*` generate all matrices on the Fock space.
* `emB_loc`: even operators are local at `x`; `emB_comm`, `emB_anti`: operators at different points commute, two odd ones anticommute.
* `emB_norm`: the norm does not change.
-/

open Matrix Finset
open scoped ComplexConjugate Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section one
variable {I : Type} [Fintype I] [LinearOrder I]

theorem a_ens (i : I) (ξ η : Finset I) : a i ξ η = if i ∈ ξ then 0 else (-1) ^ (ξ.filter (· < i)).card * (if insert i ξ = η then 1 else 0) := by
  have h := a_act i (Pi.single η 1) ξ
  rw [mulVec_single_one] at h
  rw [show a i ξ η = (a i).col η ξ from rfl, h, Pi.single_apply]

/-- **The letters generate all operators.** -/
theorem gen {p : Mat I → Prop} (h1 : p 1) (hs : ∀ (c : ℂ) X, p X → p (c • X)) (hadd : ∀ X Y, p X → p Y → p (X + Y)) (hmul : ∀ X Y, p X → p Y → p (X * Y))
    (ha : ∀ i, p (a i)) (haH : ∀ i, p (a i)ᴴ) (X : Mat I) : p X := by
  have h0 : p 0 := by simpa using hs 0 1 h1
  have s1 : ∀ B : Finset I, p (diagonal fun S : Finset I => if Disjoint B S then (1 : ℂ) else 0) := fun B => by
    induction B using Finset.induction_on with
    | empty => simpa using h1
    | insert i B hi ih =>
      have e : (diagonal fun S : Finset I => if Disjoint (insert i B) S then (1 : ℂ) else 0) = (a i * (a i)ᴴ) * diagonal fun S : Finset I => if Disjoint B S then (1 : ℂ) else 0 := by
        have e1 : a i * (a i)ᴴ = diagonal fun S : Finset I => if i ∈ S then (0 : ℂ) else 1 := by
          ext S T
          rw [mul_apply, diagonal_apply]
          simp only [conjTranspose_apply, a_ens]
          by_cases hS : i ∈ S
          · simp [hS]
          · rw [sum_eq_single (insert i S) (fun R _ hR => by rw [if_neg hS, if_neg (Ne.symm hR)]; simp) (fun h => absurd (mem_univ _) h)]
            by_cases hST : S = T
            · subst hST; simp [hS, ← mul_pow]
            · by_cases hT : i ∈ T
              · simp [hS, hT, hST]
              · have : insert i T ≠ insert i S := fun e => hST (by rw [← erase_insert hS, ← e, erase_insert hT])
                simp [hS, hT, hST, this]
        rw [e1, diagonal_mul_diagonal]
        congr 1; funext S
        simp only [disjoint_insert_left]
        by_cases hS : i ∈ S <;> simp [hS]
      rw [e]; exact hmul _ _ (hmul _ _ (ha i) (haH i)) ih
  have s2 : p (single (∅ : Finset I) ∅ 1) := by
    have := s1 univ
    convert this using 1
    ext S T
    rw [diagonal_apply, single_apply]
    by_cases hS : S = ∅
    · subst hS; simp
    · have : ¬ Disjoint (univ : Finset I) S := fun hd => hS (by rw [disjoint_iff_inter_eq_empty, univ_inter] at hd; exact hd)
      simp [Ne.symm hS, this]
  have s3 : ∀ S : Finset I, p (single S ∅ 1) := fun S => by
    induction S using Finset.induction_on with
    | empty => exact s2
    | insert i S hi ih =>
      have e : single (insert i S) (∅ : Finset I) (1 : ℂ) = ((-1 : ℂ) ^ (S.filter (· < i)).card) • ((a i)ᴴ * single S ∅ 1) := by
        ext T R
        rw [Matrix.smul_apply, mul_apply, sum_eq_single S (fun Q _ hQ => by rw [single_apply, if_neg fun h => hQ h.1.symm, mul_zero]) (fun h => absurd (mem_univ _) h)]
        rw [conjTranspose_apply, a_ens, if_neg hi, single_apply, single_apply]
        by_cases hT : insert i S = T <;> by_cases hR : ∅ = R <;> simp [hT, hR, ← mul_pow]
      rw [e]; exact hs _ _ (hmul _ _ (haH i) ih)
  have s4 : ∀ T : Finset I, p (single (∅ : Finset I) T 1) := fun T => by
    induction T using Finset.induction_on with
    | empty => exact s2
    | insert i S hi ih =>
      have e : single (∅ : Finset I) (insert i S) (1 : ℂ) = ((-1 : ℂ) ^ (S.filter (· < i)).card) • (single ∅ S 1 * a i) := by
        ext R T
        rw [Matrix.smul_apply, mul_apply, sum_eq_single S (fun Q _ hQ => by rw [single_apply, if_neg fun h => hQ h.2.symm, zero_mul]) (fun h => absurd (mem_univ _) h)]
        rw [a_ens, if_neg hi, single_apply, single_apply]
        by_cases hT : insert i S = T <;> by_cases hR : ∅ = R <;> simp [hT, hR, ← mul_pow]
      rw [e]; exact hs _ _ (hmul _ _ ih (ha i))
  have s5 : ∀ S T : Finset I, p (single S T (X S T)) := fun S T => by
    have e : single S T (X S T) = X S T • (single S ∅ 1 * single ∅ T 1) := by
      rw [single_mul_single_same, smul_single]; simp
    rw [e]; exact hs _ _ (hmul _ _ (s3 S) (s4 T))
  rw [matrix_eq_sum_single X]
  have hsum : ∀ (s : Finset (Finset I)) (F : Finset I → Mat I), (∀ i, p (F i)) → p (∑ i ∈ s, F i) := fun s F hF => by
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert i s hi ih => rw [sum_insert hi]; exact hadd _ _ (hF i) ih
  exact hsum _ _ fun S => hsum _ _ fun T => s5 S T
end one

section emB
variable {Λ A : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A] [LinearOrder A]

/-- The part of `S` at the point `x`. -/
def sec (x : Λ) (S : Finset (Λ ×ₗ A)) : Finset A := univ.filter fun α => toLex (x, α) ∈ S
/-- `S` with the part at `x` replaced by `T`. -/
def rpl (x : Λ) (S : Finset (Λ ×ₗ A)) (T : Finset A) : Finset (Λ ×ₗ A) := univ.filter fun p => if (ofLex p).1 = x then (ofLex p).2 ∈ T else p ∈ S
/-- The sign of the modes before the point `x`. -/
def bef (x : Λ) (S : Finset (Λ ×ₗ A)) : ℂ := (-1) ^ (S.filter fun p => (ofLex p).1 < x).card

theorem mem_sec (x : Λ) (S : Finset (Λ ×ₗ A)) (α : A) : α ∈ sec x S ↔ toLex (x, α) ∈ S := by simp [sec]
theorem mem_rpl (x : Λ) (S : Finset (Λ ×ₗ A)) (T : Finset A) (p : Λ ×ₗ A) : p ∈ rpl x S T ↔ if (ofLex p).1 = x then (ofLex p).2 ∈ T else p ∈ S := by simp [rpl]
theorem sec_rpl (x : Λ) (S : Finset (Λ ×ₗ A)) (T : Finset A) : sec x (rpl x S T) = T := by
  ext α; rw [mem_sec, mem_rpl]; simp
theorem rpl_rpl (x : Λ) (S : Finset (Λ ×ₗ A)) (T T' : Finset A) : rpl x (rpl x S T) T' = rpl x S T' := by
  ext p; by_cases h : (ofLex p).1 = x <;> simp [mem_rpl, h]
theorem rpl_sec (x : Λ) (S : Finset (Λ ×ₗ A)) : rpl x S (sec x S) = S := by
  ext p; rw [mem_rpl]; by_cases h : (ofLex p).1 = x
  · rw [if_pos h, mem_sec, ← h]; rfl
  · rw [if_neg h]
theorem bef_rpl (x : Λ) (S : Finset (Λ ×ₗ A)) (T : Finset A) : bef x (rpl x S T) = bef x S := by
  unfold bef; congr 2; ext p; rw [mem_filter, mem_filter, mem_rpl]
  by_cases h : (ofLex p).1 = x
  · rw [h]; simp
  · rw [if_neg h]
theorem bef_sq (x : Λ) (S : Finset (Λ ×ₗ A)) : bef x S * bef x S = 1 := by unfold bef; rw [← mul_pow]; simp

/-- The matrix of an operator of one block at the point `x`. -/
def emBF (x : Λ) (X : Mat A) : Mat (Λ ×ₗ A) := Matrix.of fun S' S =>
  if S' = rpl x S (sec x S') then bef x S ^ ((sec x S').card + (sec x S).card) * X (sec x S') (sec x S) else 0

theorem emBF_apply (x : Λ) (X : Mat A) (S' S : Finset (Λ ×ₗ A)) :
    emBF x X S' S = if S' = rpl x S (sec x S') then bef x S ^ ((sec x S').card + (sec x S).card) * X (sec x S') (sec x S) else 0 := rfl
theorem emBF_rpl (x : Λ) (X : Mat A) (S : Finset (Λ ×ₗ A)) (T : Finset A) : emBF x X (rpl x S T) S = bef x S ^ (T.card + (sec x S).card) * X T (sec x S) := by
  rw [emBF_apply, sec_rpl, if_pos rfl]

theorem emBF_one (x : Λ) : emBF x (1 : Mat A) = (1 : Mat (Λ ×ₗ A)) := by
  ext S' S
  rw [emBF_apply, one_apply, one_apply]
  by_cases h : S' = S
  · subst h; rw [if_pos (rpl_sec x S').symm, if_pos rfl, if_pos rfl, ← two_mul, pow_mul, sq, bef_sq, one_pow, one_mul]
  · rw [if_neg h]
    by_cases h' : S' = rpl x S (sec x S')
    · have h2 : sec x S' ≠ sec x S := fun e => h (by rw [h', e, rpl_sec])
      rw [if_neg h2, mul_zero, ite_self]
    · rw [if_neg h']
theorem emBF_mul (x : Λ) (X Y : Mat A) : (emBF x (X * Y) : Mat (Λ ×ₗ A)) = emBF x X * emBF x Y := by
  ext S'' S
  rw [mul_apply]
  have e1 : ∑ S', emBF x X S'' S' * emBF x Y S' S = ∑ T : Finset A, emBF x X S'' (rpl x S T) * emBF x Y (rpl x S T) S := by
    refine (sum_subset (subset_univ ((univ : Finset (Finset A)).image (rpl x S))) fun S' _ h => ?_).symm.trans (sum_image fun T _ T' _ e => ?_)
    · have : S' ≠ rpl x S (sec x S') := fun e => h (mem_image.2 ⟨_, mem_univ _, e.symm⟩)
      rw [emBF_apply x Y, if_neg this, mul_zero]
    · have := congrArg (sec x) e; rwa [sec_rpl, sec_rpl] at this
  rw [e1]
  simp only [emBF_rpl]
  simp only [emBF_apply, rpl_rpl, sec_rpl, bef_rpl]
  by_cases h : S'' = rpl x S (sec x S'')
  · simp only [if_pos h, mul_apply, mul_sum]
    refine sum_congr rfl fun T _ => ?_
    have h2 : bef x S ^ ((sec x S'').card + T.card) * bef x S ^ (T.card + (sec x S).card) = bef x S ^ ((sec x S'').card + (sec x S).card) := by
      rw [← pow_add, show (sec x S'').card + T.card + (T.card + (sec x S).card) = (sec x S'').card + (sec x S).card + 2 * T.card by ring, pow_add _ _ (2 * T.card), pow_mul, sq,
        bef_sq, one_pow, mul_one]
    rw [← h2]; ring
  · simp only [if_neg h, zero_mul, sum_const_zero]
theorem emBF_H (x : Λ) (X : Mat A) : (emBF x Xᴴ : Mat (Λ ×ₗ A)) = (emBF x X)ᴴ := by
  ext S' S
  rw [conjTranspose_apply, emBF_apply, emBF_apply]
  have hb : star (bef x S') = bef x S' := by unfold bef; simp
  by_cases h : S' = rpl x S (sec x S')
  · have h' : S = rpl x S' (sec x S) := by rw [h, rpl_rpl, rpl_sec]
    have h3 : bef x S' = bef x S := by rw [h, bef_rpl]
    rw [if_pos h, if_pos h', star_mul', star_pow, hb, h3, conjTranspose_apply, add_comm]
  · have h' : ¬ S = rpl x S' (sec x S) := fun e => h (by rw [e, rpl_rpl, rpl_sec])
    rw [if_neg h, if_neg h', star_zero]

/-- **An operator of one block, put at the point `x` of the lattice.** -/
def emB (x : Λ) : Mat A →⋆ₐ[ℂ] Mat (Λ ×ₗ A) where
  toFun := emBF x
  map_one' := emBF_one x
  map_mul' := emBF_mul x
  map_zero' := by ext S' S; rw [emBF_apply]; simp
  map_add' X Y := by ext S' S; rw [Matrix.add_apply, emBF_apply, emBF_apply, emBF_apply]; split_ifs <;> simp [mul_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← emBF_one x]
    ext S' S; rw [Matrix.smul_apply, emBF_apply, emBF_apply, Matrix.smul_apply]; split_ifs <;> simp [mul_left_comm]
  map_star' X := emBF_H x X

theorem emB_H (x : Λ) (X : Mat A) : (emB x Xᴴ : Mat (Λ ×ₗ A)) = (emB x X)ᴴ := emBF_H x X

/-- `emB x (a α) = c_{x,α}`. -/
theorem emB_a (x : Λ) (α : A) : (emB x (a α) : Mat (Λ ×ₗ A)) = cB x α := by
  ext S' S
  show emBF x (a α) S' S = a _ S' S
  rw [emBF_apply, a_ens, a_ens]
  have hm := mem_sec x S' α
  by_cases h1 : toLex (x, α) ∈ S'
  · rw [if_pos (hm.2 h1), if_pos h1, mul_zero, ite_self]
  · rw [if_neg (fun h => h1 (hm.1 h)), if_neg h1]
    have hi : insert (toLex (x, α)) S' = rpl x S' (insert α (sec x S')) := by
      ext p; rw [mem_insert, mem_rpl]
      by_cases hp : (ofLex p).1 = x
      · rw [if_pos hp, mem_insert, mem_sec]
        have e1 : p = toLex (x, (ofLex p).2) := by rw [← hp]; rfl
        constructor
        · rintro (h | h)
          · left; rw [h]; rfl
          · right; rw [← e1]; exact h
        · rintro (h | h)
          · left; rw [e1, h]
          · right; rw [e1]; exact h
      · rw [if_neg hp]
        constructor
        · rintro (h | h)
          · exact absurd (by rw [h]; rfl) hp
          · exact h
        · exact Or.inr
    have hc : (S'.filter (· < toLex (x, α))).card = (S'.filter fun p => (ofLex p).1 < x).card + ((sec x S').filter (· < α)).card := by
      have e1 : S'.filter (· < toLex (x, α)) = (S'.filter fun p => (ofLex p).1 < x) ∪ ((sec x S').filter (· < α)).image fun β => toLex (x, β) := by
        ext p; rw [mem_filter, mem_union, mem_filter, mem_image, Prod.Lex.lt_iff]
        constructor
        · rintro ⟨h2, h3 | ⟨h3, h4⟩⟩
          · exact Or.inl ⟨h2, h3⟩
          · have e1 : p = toLex (x, (ofLex p).2) := by rw [← (show (ofLex p).1 = x from h3)]; rfl
            exact Or.inr ⟨(ofLex p).2, mem_filter.2 ⟨(mem_sec _ _ _).2 (e1 ▸ h2), h4⟩, e1.symm⟩
        · rintro (⟨h2, h3⟩ | ⟨β, h2, rfl⟩)
          · exact ⟨h2, Or.inl h3⟩
          · obtain ⟨h3, h4⟩ := mem_filter.1 h2
            exact ⟨(mem_sec _ _ _).1 h3, Or.inr ⟨rfl, h4⟩⟩
      rw [e1, card_union_of_disjoint, card_image_of_injective _ fun β γ e => (Prod.mk.inj (toLex.injective e)).2]
      rw [disjoint_left]; rintro p h2 h3
      obtain ⟨β, _, rfl⟩ := mem_image.1 h3
      exact lt_irrefl _ (mem_filter.1 h2).2
    by_cases h2 : insert (toLex (x, α)) S' = S
    · subst h2
      have h3 : sec x (insert (toLex (x, α)) S') = insert α (sec x S') := by rw [hi, sec_rpl]
      have h4 : S' = rpl x (insert (toLex (x, α)) S') (sec x S') := by rw [hi, rpl_rpl, rpl_sec]
      have h5 : bef x (insert (toLex (x, α)) S') = bef x S' := by rw [hi, bef_rpl]
      rw [if_pos h4, h3, if_pos rfl, if_pos rfl, mul_one, mul_one, card_insert_of_notMem (fun h => h1 (hm.1 h)), h5, hc, pow_add (-1 : ℂ)]
      rw [show (sec x S').card + ((sec x S').card + 1) = 2 * (sec x S').card + 1 by ring, pow_succ, pow_mul, sq, bef_sq, one_pow, one_mul]; rfl
    · rw [if_neg h2, mul_zero]
      split_ifs with h4 h5
      · refine absurd ?_ h2
        rw [hi, h5]
        have h6 : rpl x S' (sec x S) = rpl x S (sec x S) := by rw [h4, rpl_rpl]
        rw [h6, rpl_sec]
      · rw [mul_zero, mul_zero]
      · rfl

theorem emB_orb {σ : Type} [Fintype σ] (ω : σ → A → ℝ) (x : Λ) (τ : σ) : (emB x (∑ α, (ω τ α : ℂ) • a α) : Mat (Λ ×ₗ A)) = orb ω x τ := by
  unfold orb; rw [map_sum]; exact sum_congr rfl fun α _ => by rw [map_smul, emB_a]

theorem emB_blk (x : Λ) (κ : FreeAlgebra ℝ (A × A)) : (emB x (blk a κ) : Mat (Λ ×ₗ A)) = blk (cB x) κ := by
  induction κ using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, coe_smul', coe_smul', map_smul, map_one]
  | grade1 i =>
    unfold blk; rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, map_mul, emB_H, emB_a, emB_a]
  | mul X Y hX hY => rw [map_mul, map_mul, map_mul, hX, hY]
  | add X Y hX hY => rw [map_add, map_add, map_add, hX, hY]

theorem emB_inj [Nonempty Λ] (x : Λ) : Function.Injective (emB x : Mat A → Mat (Λ ×ₗ A)) := by
  intro X Y h
  ext T S
  have h1 := congrFun (congrFun h (rpl x (rpl x ∅ S) T)) (rpl x ∅ S)
  change emBF x X _ _ = emBF x Y _ _ at h1
  rw [emBF_rpl, emBF_rpl, sec_rpl] at h1
  have hb : bef x (rpl x (∅ : Finset (Λ ×ₗ A)) S) ^ (T.card + S.card) ≠ 0 := pow_ne_zero _ (fun h0 => by have := bef_sq x (rpl x (∅ : Finset (Λ ×ₗ A)) S); rw [h0] at this; simp at this)
  exact mul_left_cancel₀ hb h1

/-- The norm of an operator of one block does not depend on the lattice around it. -/
theorem emB_norm (x : Λ) (X : Mat A) : ‖(emB x X : Mat (Λ ×ₗ A))‖ = ‖X‖ :=
  haveI : Nonempty Λ := ⟨x⟩
  NonUnitalStarAlgHom.norm_map (emB x) (emB_inj x) X

/-- What commutes with the letters at `x` commutes with all operators at `x`. -/
theorem emB_commG (x : Λ) {G : Mat (Λ ×ₗ A)} (h : ∀ α : A, Commute (cB x α) G ∧ Commute (cB x α)ᴴ G) (X : Mat A) : Commute (emB x X) G := by
  induction X using gen with
  | h1 => rw [map_one]; exact Commute.one_left _
  | hs c X hX => rw [map_smul]; exact hX.smul_left c
  | hadd X Y hX hY => rw [map_add]; exact hX.add_left hY
  | hmul X Y hX hY => rw [map_mul]; exact hX.mul_left hY
  | ha i => rw [emB_a]; exact (h i).1
  | haH i => rw [emB_H, emB_a]; exact (h i).2

/-- The parity of the lattice acts on the operators at `x` as the parity of the block. -/
theorem P_emb (x : Λ) (X : Mat A) : P * emB x X * P = (emB x (P * X * P) : Mat (Λ ×ₗ A)) := by
  induction X using gen with
  | h1 => rw [map_one, mul_one, mul_one, P_sq, P_sq, map_one]
  | hs c X hX => rw [map_smul, mul_smul_comm, smul_mul_assoc, hX, mul_smul_comm, smul_mul_assoc, map_smul]
  | hadd X Y hX hY => rw [map_add, mul_add, add_mul, hX, hY, mul_add, add_mul, map_add]
  | hmul X Y hX hY =>
    have e1 : P * emB x (X * Y) * P = (P * emB x X * P) * (P * emB x Y * P : Mat (Λ ×ₗ A)) := by
      rw [map_mul]; calc _ = P * emB x X * 1 * emB x Y * P := by simp only [mul_one, mul_assoc]
        _ = _ := by rw [← P_sq]; simp only [mul_assoc]
    have e2 : P * (X * Y) * P = (P * X * P) * (P * Y * P) := by
      calc _ = P * X * 1 * Y * P := by simp only [mul_one, mul_assoc]
        _ = _ := by rw [← P_sq]; simp only [mul_assoc]
    rw [e1, hX, hY, e2, ← map_mul]
  | ha i =>
    have h1 : (P * a i * P : Mat A) = -(a i) := by rw [P_a, neg_mul, mul_assoc, P_sq, mul_one]
    have h2 : (P * cB x i * P : Mat (Λ ×ₗ A)) = -(cB x i) := by unfold cB; rw [P_a, neg_mul, mul_assoc, P_sq, mul_one]
    rw [emB_a, h1, h2, map_neg, emB_a]
  | haH i =>
    have h1 : (P * (a i)ᴴ * P : Mat A) = -(a i)ᴴ := by rw [P_aH, neg_mul, mul_assoc, P_sq, mul_one]
    have h2 : (P * (cB x i)ᴴ * P : Mat (Λ ×ₗ A)) = -(cB x i)ᴴ := by unfold cB; rw [P_aH, neg_mul, mul_assoc, P_sq, mul_one]
    rw [emB_H, emB_a, h1, h2, map_neg, emB_H, emB_a]

/-- Even and odd operators of one block. -/
def Ez {I : Type} [Fintype I] [LinearOrder I] (X : Mat I) : Prop := P * X * P = X
def Oz {I : Type} [Fintype I] [LinearOrder I] (X : Mat I) : Prop := P * X * P = -X
theorem Ez.comm {I : Type} [Fintype I] [LinearOrder I] {X : Mat I} (h : Ez X) : Commute X P := by
  show X * P = P * X
  calc X * P = P * X * P * P := by rw [h]
    _ = _ := by rw [mul_assoc, P_sq, mul_one]
theorem Oz.anti {I : Type} [Fintype I] [LinearOrder I] {X : Mat I} (h : Oz X) : P * X = -(X * P) := by
  calc P * X = P * X * P * P := by rw [mul_assoc _ P P, P_sq, mul_one]
    _ = _ := by rw [h, neg_mul]
theorem Ez.mul {I : Type} [Fintype I] [LinearOrder I] {X Y : Mat I} (h : Ez X) (k : Ez Y) : Ez (X * Y) := by
  unfold Ez; rw [← mul_assoc, ← h.comm.eq, mul_assoc X, mul_assoc X, k]
theorem Oz.H {I : Type} [Fintype I] [LinearOrder I] {X : Mat I} (h : Oz X) : Oz Xᴴ := by
  have := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_mul, P_H, conjTranspose_neg] at this
  unfold Oz; rw [mul_assoc]; exact this
theorem Ez.H {I : Type} [Fintype I] [LinearOrder I] {X : Mat I} (h : Ez X) : Ez Xᴴ := by
  have := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_mul, P_H] at this
  unfold Ez; rw [mul_assoc]; exact this
theorem Oz.mul {I : Type} [Fintype I] [LinearOrder I] {X Y : Mat I} (h : Oz X) (k : Oz Y) : Ez (X * Y) := by
  unfold Ez; rw [← mul_assoc, h.anti, neg_mul, neg_mul, mul_assoc X, mul_assoc X, k, mul_neg, neg_neg]
theorem Ez.mulO {I : Type} [Fintype I] [LinearOrder I] {X Y : Mat I} (h : Ez X) (k : Oz Y) : Oz (X * Y) := by
  unfold Oz; rw [← mul_assoc, ← h.comm.eq, mul_assoc X, mul_assoc X, k, mul_neg]
theorem Oz.mulE {I : Type} [Fintype I] [LinearOrder I] {X Y : Mat I} (h : Oz X) (k : Ez Y) : Oz (X * Y) := by
  unfold Oz; rw [← mul_assoc, h.anti, neg_mul, neg_mul, mul_assoc X, mul_assoc X, k]
theorem Od_a {I : Type} [Fintype I] [LinearOrder I] (i : I) : Oz (a i) := by unfold Oz; rw [P_a, neg_mul, mul_assoc, P_sq, mul_one]
theorem Oz.sum {I ι : Type} [Fintype I] [LinearOrder I] (s : Finset ι) {X : ι → Mat I} (h : ∀ i, Oz (X i)) : Oz (∑ i ∈ s, X i) := by
  unfold Oz; rw [mul_sum, sum_mul, ← sum_neg_distrib]; exact sum_congr rfl fun i _ => h i
theorem Oz.smul {I : Type} [Fintype I] [LinearOrder I] {X : Mat I} (c : ℂ) (h : Oz X) : Oz (c • X) := by
  unfold Oz; rw [mul_smul_comm, smul_mul_assoc, h, smul_neg]

/-- **Even operators of one block are local.** -/
theorem emB_loc (x : Λ) {X : Mat A} (h : Ez X) : Loc {x} (emB x X : Mat (Λ ×ₗ A)) := by
  refine ⟨fun G hG => emB_commG x (fun α => hG x (mem_singleton_self x) α) X, ?_⟩
  have h1 := P_emb (Λ := Λ) x X
  rw [h] at h1; exact Ez.comm h1
theorem emB_locO (x : Λ) (X : Mat A) : LocO {x} (emB x X : Mat (Λ ×ₗ A)) := fun _ _ hd hG =>
  emB_commG x (fun α => ⟨(Loc_letter hG (disjoint_singleton_left.1 hd) α).1.symm, (Loc_letter hG (disjoint_singleton_left.1 hd) α).2.symm⟩) X
theorem emB_comm {x y : Λ} (hxy : x ≠ y) {X : Mat A} (h : Ez X) (Y : Mat A) : Commute (emB x X) (emB y Y : Mat (Λ ×ₗ A)) :=
  (emB_locO y Y _ _ (disjoint_singleton.2 (Ne.symm hxy)) (emB_loc x h)).symm
/-- Odd operators at different points anticommute. -/
theorem emB_anti {x y : Λ} (hxy : x ≠ y) {X Y : Mat A} (h : Oz X) (k : Oz Y) : emB x X * emB y Y = -(emB y Y * emB x X : Mat (Λ ×ₗ A)) := by
  have hP : ∀ (z : Λ) {Z : Mat A}, Oz Z → P * emB z Z = -(emB z Z * P : Mat (Λ ×ₗ A)) := fun z Z hZ => by
    have h1 := P_emb (Λ := Λ) z Z
    rw [show P * Z * P = -Z from hZ, map_neg] at h1; exact Oz.anti h1
  -- a letter at `x` anticommutes with an odd operator at `y`
  have key : ∀ {x y : Λ}, x ≠ y → ∀ c : Mat (Λ ×ₗ A), P * c = -(c * P) → (∀ β : A, Commute (cB y β) (P * c) ∧ Commute (cB y β)ᴴ (P * c)) → ∀ {Y : Mat A}, Oz Y →
      c * emB y Y = -(emB y Y * c : Mat (Λ ×ₗ A)) := fun {x y} hxy c hc hcomm {Y} hY => by
    have h1 : emB y Y * (P * c) = P * c * emB y Y := (emB_commG y hcomm Y).eq
    have h2 : P * (c * emB y Y) = P * (-(emB y Y * c)) := by
      rw [← mul_assoc, ← h1, ← mul_assoc, mul_neg, ← mul_assoc, hP y hY, neg_mul, neg_neg]
    calc c * emB y Y = P * (P * (c * emB y Y)) := by rw [← mul_assoc, P_sq, one_mul]
      _ = _ := by rw [h2, ← mul_assoc, P_sq, one_mul]
  have letter : ∀ β α : A, (cB y β : Mat (Λ ×ₗ A)) * cB x α = -(cB x α * cB y β) ∧ (cB y β : Mat (Λ ×ₗ A)) * (cB x α)ᴴ = -((cB x α)ᴴ * cB y β) ∧
      (cB y β : Mat (Λ ×ₗ A))ᴴ * cB x α = -(cB x α * (cB y β)ᴴ) ∧ (cB y β : Mat (Λ ×ₗ A))ᴴ * (cB x α)ᴴ = -((cB x α)ᴴ * (cB y β)ᴴ) := fun β α => by
    have hne : (toLex (y, β) : Λ ×ₗ A) ≠ toLex (x, α) := fun e => hxy (Prod.mk.inj (toLex.injective e)).1.symm
    unfold cB
    refine ⟨a_a _ _, ?_, ?_, ?_⟩
    · rw [a_aH, if_neg hne, zero_sub]
    · rw [a_aH, if_neg hne.symm, zero_sub, neg_neg]
    · rw [← conjTranspose_mul, a_a, conjTranspose_neg, conjTranspose_mul]
  have flip : ∀ {u c : Mat (Λ ×ₗ A)}, P * u = -(u * P) → u * c = -(c * u) → Commute u (P * c) := fun {u c} hu huc => by
    show u * (P * c) = P * c * u
    rw [← mul_assoc, ← neg_neg (u * P), ← hu, neg_mul, mul_assoc, huc, mul_neg, neg_neg, mul_assoc]
  have c1 : ∀ α : A, (cB x α : Mat (Λ ×ₗ A)) * emB y Y = -(emB y Y * cB x α) := fun α =>
    key hxy _ (P_a _) (fun β => ⟨flip (P_a _) (letter β α).1, flip (P_aH _) (letter β α).2.2.1⟩) k
  have c2 : ∀ α : A, (cB x α : Mat (Λ ×ₗ A))ᴴ * emB y Y = -(emB y Y * (cB x α)ᴴ) := fun α =>
    key hxy _ (P_aH _) (fun β => ⟨flip (P_a _) (letter β α).2.1, flip (P_aH _) (letter β α).2.2.2⟩) k
  have h3 := key (Ne.symm hxy) (emB y Y) (hP y k) (fun α => ⟨flip (P_a _) (c1 α), flip (P_aH _) (c2 α)⟩) h
  rw [h3, neg_neg]
end emB
end EF
