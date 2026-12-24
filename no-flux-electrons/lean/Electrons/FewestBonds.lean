/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# A minimiser with the fewest bonds that carry a field

`BRefl B`: a reflection of the bonds (left half, crossing bonds, right half).  `dL d`, `dR d`: the data of one half and their mirror image, the
reference value `z` on the crossing bonds.  `fewest`: a function `E` of the data with `E (dL d) + E (dR d) ≤ 2 E d` for a family of reflections that
cuts every bond is smallest for the reference data.  No symmetry of the reference signs enters here; it enters where the inequality is proved.
-/

open Finset

namespace EF

/-- A reflection of the set of bonds; `rev b`: it reverses the orientation of `b`. -/
structure BRefl (B : Type) where
  side : B → SignType
  θ : B → B
  θθ : ∀ b, θ (θ b) = b
  side_θ : ∀ b, side (θ b) = - side b
  rev : B → Bool
  rev_θ : ∀ b, rev (θ b) = rev b

namespace BRefl
variable {B 𝒟 : Type} (C : BRefl B) (z : 𝒟) (fl : 𝒟 → 𝒟)

/-- The datum of the mirror bond, read in the orientation of `b`. -/
def tw (b : B) (v : 𝒟) : 𝒟 := if C.rev b = true then fl v else v
/-- The data of the left half and their mirror image; the reference value on the bonds that cross. -/
def dL (d : B → 𝒟) (b : B) : 𝒟 := if C.side b = -1 then d b else if C.side b = 1 then C.tw fl b (d (C.θ b)) else z
/-- The data of the right half and their mirror image; the reference value on the bonds that cross. -/
def dR (d : B → 𝒟) (b : B) : 𝒟 := if C.side b = 1 then d b else if C.side b = -1 then C.tw fl b (d (C.θ b)) else z

variable {C z fl} {d : B → 𝒟} {b : B}
theorem dL_l (h : C.side b = -1) : C.dL z fl d b = d b := by unfold dL; rw [ite_eq_left h]
theorem dL_r (h : C.side b = 1) : C.dL z fl d b = C.tw fl b (d (C.θ b)) := by unfold dL; rw [h, ite_eq_right (by decide), ite_eq_left rfl]
theorem dL_0 (h : C.side b = 0) : C.dL z fl d b = z := by unfold dL; rw [h, ite_eq_right (by decide), ite_eq_right (by decide)]
theorem dR_r (h : C.side b = 1) : C.dR z fl d b = d b := by unfold dR; rw [ite_eq_left h]
theorem dR_l (h : C.side b = -1) : C.dR z fl d b = C.tw fl b (d (C.θ b)) := by unfold dR; rw [h, ite_eq_right (by decide), ite_eq_left rfl]
theorem dR_0 (h : C.side b = 0) : C.dR z fl d b = z := by unfold dR; rw [h, ite_eq_right (by decide), ite_eq_right (by decide)]

variable (C) in
theorem tri (b : B) : C.side b = -1 ∨ C.side b = 0 ∨ C.side b = 1 := SignType.trichotomy _

end BRefl

open Classical in
/-- The number of bonds that do not carry the reference value. -/
noncomputable def nz {B 𝒟 : Type} [Fintype B] (z : 𝒟) (d : B → 𝒟) : ℕ := ∑ b, if d b = z then 0 else 1

theorem BRefl.count {B 𝒟 : Type} [Fintype B] (C : BRefl B) {z : 𝒟} {fl : 𝒟 → 𝒟} (hfz : fl z = z) (d : B → 𝒟) (b₀ : B) (h : C.side b₀ = 0)
    (h0 : d b₀ ≠ z) : nz z (C.dL z fl d) + nz z (C.dR z fl d) < 2 * nz z d := by
  classical
  let f : B → ℕ := fun b => if d b = z then 0 else 1
  have h3 : ∑ b, f (C.θ b) = ∑ b, f b := Equiv.sum_comp (Function.Involutive.toPerm C.θ C.θθ) f
  have h5 : nz z d = ∑ b, f b := by unfold nz; exact sum_congr rfl fun b _ => by simp only [f]
  have h4 : 2 * nz z d = ∑ b, (f b + f (C.θ b)) := by rw [sum_add_distrib, h3, two_mul, h5]
  have hm : ∀ b, (if C.tw fl b (d (C.θ b)) = z then 0 else 1) ≤ f (C.θ b) := fun b => by
    simp only [f]
    by_cases e : d (C.θ b) = z
    · have : C.tw fl b (d (C.θ b)) = z := by unfold BRefl.tw; rw [e, hfz, ite_self]
      rw [ite_eq_left this, ite_eq_left e]
    · rw [ite_eq_right e]; split_ifs <;> omega
  rw [h4]; unfold nz; rw [← sum_add_distrib]
  refine sum_lt_sum (fun b _ => ?_) ⟨b₀, mem_univ _, ?_⟩
  · rcases C.tri b with hs | hs | hs
    · rw [BRefl.dL_l hs, BRefl.dR_l hs]; exact Nat.add_le_add_left (hm b) _
    · rw [BRefl.dL_0 hs, BRefl.dR_0 hs, ite_eq_left rfl]; exact Nat.zero_le _
    · rw [BRefl.dL_r hs, BRefl.dR_r hs, add_comm]; exact Nat.add_le_add_left (hm b) _
  · rw [BRefl.dL_0 h, BRefl.dR_0 h, ite_eq_left rfl]
    simp only [f]; rw [ite_eq_right h0]; omega

/-- **The minimiser with the fewest bonds that carry a field.** -/
theorem fewest {B 𝒟 ι : Type} [Fintype B] (C : ι → BRefl B) (z : 𝒟) (fl : 𝒟 → 𝒟) (adm : 𝒟 → Prop) (hz : adm z) (hfz : fl z = z)
    (hfa : ∀ v, adm v → adm (fl v)) (hff : ∀ v, adm v → fl (fl v) = v) (cov : ∀ b, ∃ i, (C i).side b = 0) (E : (B → 𝒟) → ℝ)
    (half : ∀ i d, (∀ b, adm (d b)) → E ((C i).dL z fl d) + E ((C i).dR z fl d) ≤ 2 * E d)
    (d : B → 𝒟) (hd : ∀ b, adm (d b)) : E (fun _ => z) ≤ E d := by
  classical
  let V : Finset 𝒟 := insert z (univ.image d ∪ univ.image fun b => fl (d b))
  have hV1 : ∀ v ∈ V, adm v := by
    intro v hv
    simp only [V, mem_insert, mem_union, mem_image, mem_univ, true_and] at hv
    rcases hv with rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact hz
    · exact hd b
    · exact hfa _ (hd b)
  have hV2 : ∀ v ∈ V, fl v ∈ V := by
    intro v hv
    simp only [V, mem_insert, mem_union, mem_image, mem_univ, true_and] at hv ⊢
    rcases hv with rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl hfz
    · exact Or.inr (Or.inr ⟨b, rfl⟩)
    · exact Or.inr (Or.inl ⟨b, (hff _ (hd b)).symm⟩)
  let T : Finset (B → 𝒟) := Fintype.piFinset fun _ => V
  have hT : ∀ d', d' ∈ T ↔ ∀ b, d' b ∈ V := fun d' => Fintype.mem_piFinset
  have hdT : d ∈ T := (hT d).2 fun b => by simp [V]
  have hzV : z ∈ V := mem_insert_self _ _
  have htw : ∀ i, ∀ d' ∈ T, ∀ b, (C i).tw fl b (d' ((C i).θ b)) ∈ V := by
    intro i d' h b; unfold BRefl.tw; split_ifs
    · exact hV2 _ ((hT _).1 h _)
    · exact (hT _).1 h _
  have hL : ∀ i, ∀ d' ∈ T, (C i).dL z fl d' ∈ T := fun i d' h => (hT _).2 fun b => by
    unfold BRefl.dL; split_ifs
    · exact (hT _).1 h b
    · exact htw i d' h b
    · exact hzV
  have hR : ∀ i, ∀ d' ∈ T, (C i).dR z fl d' ∈ T := fun i d' h => (hT _).2 fun b => by
    unfold BRefl.dR; split_ifs
    · exact (hT _).1 h b
    · exact htw i d' h b
    · exact hzV
  obtain ⟨m, hmT, hm⟩ := T.exists_min_image E ⟨d, hdT⟩
  obtain ⟨m', hm'T, hm'⟩ := (T.filter fun d' => E d' = E m).exists_min_image (nz z) ⟨m, mem_filter.2 ⟨hmT, rfl⟩⟩
  obtain ⟨h1, h2⟩ := mem_filter.1 hm'T
  have h0 : ∀ b, m' b = z := by
    by_contra hcon
    obtain ⟨b0, hb0⟩ := not_forall.1 hcon
    obtain ⟨i, hi⟩ := cov b0
    have k := half i m' (fun b => hV1 _ ((hT _).1 h1 b))
    have kL := hm _ (hL i m' h1)
    have kR := hm _ (hR i m' h1)
    have eL : E ((C i).dL z fl m') = E m := by linarith
    have eR : E ((C i).dR z fl m') = E m := by linarith
    have nL := hm' _ (mem_filter.2 ⟨hL i m' h1, eL⟩)
    have nR := hm' _ (mem_filter.2 ⟨hR i m' h1, eR⟩)
    have := (C i).count hfz m' b0 hi hb0
    omega
  have h6 : m' = fun _ => z := funext h0
  rw [← h6, h2]; exact hm d hdT
end EF
