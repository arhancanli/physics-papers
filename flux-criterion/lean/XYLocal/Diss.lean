/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYLocal.Var

/-!
# Sum over the modes: double commutators and the inequality (2) of the README

`Tt P O = Σ_{y,z} P_{zy} ([S⁺_z,[O,S⁻_y]] + [S⁻_y,[O,S⁺_z]])`.  On `S⁻_x` it acts as `-2 P_xx`, on `S⁺_u S⁻_v` (`u ≠ v`, `P_uv = 0`) as `-2 (P_uu + P_vv)`.
`master_var`: the second variation at the minimiser, summed over the modes.
-/

open Matrix Finset
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace XYT
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- `[N,[O,M]]`. -/
def db (N M O : Op Λ) : Op Λ := N * (O * M - M * O) - (O * M - M * O) * N

theorem db_z1 {N M O : Op Λ} (h : Commute O M) : db N M O = 0 := by unfold db; rw [h.eq, sub_self, mul_zero, zero_mul, sub_zero]
theorem db_z2 {N M O : Op Λ} (h : Commute N (O * M - M * O)) : db N M O = 0 := by unfold db; rw [h.eq, sub_self]
theorem db_H (N M O : Op Λ) : (db N M O)ᴴ = db Nᴴ Mᴴ Oᴴ := by
  unfold db; simp only [conjTranspose_sub, conjTranspose_mul]; noncomm_ring
theorem db_sumN {ι : Type} (s : Finset ι) (c : ι → ℂ) (N : ι → Op Λ) (M O : Op Λ) : db (∑ i ∈ s, c i • N i) M O = ∑ i ∈ s, c i • db (N i) M O := by
  unfold db
  rw [Finset.sum_mul, Finset.mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [smul_mul_assoc, mul_smul_comm, smul_sub]
theorem db_sumM {ι : Type} (s : Finset ι) (c : ι → ℂ) (N : Op Λ) (M : ι → Op Λ) (O : Op Λ) :
    db N (∑ i ∈ s, c i • M i) O = ∑ i ∈ s, c i • db N (M i) O := by
  unfold db
  have h : O * (∑ i ∈ s, c i • M i) - (∑ i ∈ s, c i • M i) * O = ∑ i ∈ s, c i • (O * M i - M i * O) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [smul_mul_assoc, mul_smul_comm, smul_sub]
  rw [h, Finset.sum_mul, Finset.mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [smul_mul_assoc, mul_smul_comm, smul_sub]
theorem db_add (N M O O' : Op Λ) : db N M (O + O') = db N M O + db N M O' := by unfold db; noncomm_ring
theorem db_smul (N M O : Op Λ) (c : ℂ) : db N M (c • O) = c • db N M O := by
  unfold db; simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub]

theorem cSS (x y : Λ) : Commute (S x) (S y) := by
  by_cases h : x = y
  · subst h; exact Commute.refl _
  · exact S_comm h
theorem cSH {x y : Λ} (h : x ≠ y) : Commute (S x) (S y)ᴴ := S_comm' h
theorem cHH (x y : Λ) : Commute (S x)ᴴ (S y)ᴴ := by
  have h := congrArg conjTranspose (cSS y x).eq
  rw [conjTranspose_mul, conjTranspose_mul] at h; exact h
theorem SSS (x : Λ) : S x * (S x)ᴴ * S x = S x := by
  have h : (S x)ᴴ * S x = 1 - S x * (S x)ᴴ := by rw [← S_anti x]; abel
  rw [mul_assoc, h, mul_sub, mul_one, ← mul_assoc, S_sq, zero_mul, sub_zero]
theorem HSH (x : Λ) : (S x)ᴴ * S x * (S x)ᴴ = (S x)ᴴ := by
  have h := congrArg conjTranspose (SSS x)
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← mul_assoc] at h; exact h
theorem H_sq (x : Λ) : (S x)ᴴ * (S x)ᴴ = 0 := by
  have h := congrArg conjTranspose (S_sq x)
  rw [conjTranspose_mul, conjTranspose_zero] at h; exact h

/-- One site: `[S⁻,[S⁻,S⁺]] = -2 S⁻`. -/
theorem db_one (x : Λ) : db (S x) (S x)ᴴ (S x) = (-2 : ℂ) • S x := by
  unfold db
  have h : S x * (S x * (S x)ᴴ - (S x)ᴴ * S x) - (S x * (S x)ᴴ - (S x)ᴴ * S x) * S x
      = S x * S x * (S x)ᴴ - S x * (S x)ᴴ * S x - S x * (S x)ᴴ * S x + (S x)ᴴ * (S x * S x) := by noncomm_ring
  rw [h, S_sq, SSS, mul_zero, zero_mul]; module

theorem core_S (x y z : Λ) : db (S z)ᴴ (S y) (S x) + db (S y) (S z)ᴴ (S x) = if y = x ∧ z = x then (-2 : ℂ) • S x else 0 := by
  rw [db_z1 (cSS x y), zero_add]
  by_cases hz : z = x
  · subst hz
    by_cases hy : y = z
    · subst hy; rw [if_pos ⟨rfl, rfl⟩, db_one]
    · rw [if_neg (fun h => hy h.1)]
      exact db_z2 (((cSS y z).mul_right (cSH hy)).sub_right ((cSH hy).mul_right (cSS y z)))
  · rw [if_neg (fun h => hz h.2)]
    exact db_z1 (cSH (Ne.symm hz))

/-- Two different sites. -/
theorem core_hop {u v : Λ} (h : u ≠ v) (y z : Λ) (hyz : ¬(y = u ∧ z = v)) :
    db (S z)ᴴ (S y) ((S u)ᴴ * S v) + db (S y) (S z)ᴴ ((S u)ᴴ * S v)
      = (if y = u ∧ z = u then (-2 : ℂ) • ((S u)ᴴ * S v) else 0) + (if y = v ∧ z = v then (-2 : ℂ) • ((S u)ᴴ * S v) else 0) := by
  congr 1
  · by_cases hy : y = u
    · subst hy
      have hz : z ≠ v := fun h => hyz ⟨rfl, h⟩
      have e : (S y)ᴴ * S v * S y - S y * ((S y)ᴴ * S v) = ((S y)ᴴ * S y - S y * (S y)ᴴ) * S v := by
        rw [mul_assoc, (cSS v y).eq, sub_mul]; simp only [mul_assoc]
      by_cases hz' : z = y
      · subst hz'
        rw [if_pos ⟨rfl, rfl⟩]
        unfold db
        rw [e]
        have c := (cSH (Ne.symm h)).eq
        have e2 : (S z)ᴴ * (((S z)ᴴ * S z - S z * (S z)ᴴ) * S v) - ((S z)ᴴ * S z - S z * (S z)ᴴ) * S v * (S z)ᴴ
            = ((S z)ᴴ * (S z)ᴴ) * S z * S v - (S z)ᴴ * S z * (S z)ᴴ * S v - (S z)ᴴ * S z * (S v * (S z)ᴴ) + S z * (S z)ᴴ * (S v * (S z)ᴴ) := by noncomm_ring
        rw [e2, c, H_sq, HSH]
        have e3 : (S z)ᴴ * S z * ((S z)ᴴ * S v) = (S z)ᴴ * S z * (S z)ᴴ * S v := by simp only [mul_assoc]
        have e4 : S z * (S z)ᴴ * ((S z)ᴴ * S v) = S z * ((S z)ᴴ * (S z)ᴴ) * S v := by simp only [mul_assoc]
        rw [e3, e4, HSH, H_sq]; simp only [zero_mul, mul_zero]; module
      · rw [if_neg (fun h => hz' h.2)]
        refine db_z2 ?_
        rw [e]
        have c1 := (cSH (Ne.symm hz')).symm
        exact (((cHH z y).mul_right c1).sub_right (c1.mul_right (cHH z y))).mul_right (cSH (Ne.symm hz)).symm
    · rw [if_neg (fun h => hy h.1)]
      exact db_z1 ((cSH hy).symm.mul_left (cSS v y))
  · by_cases hz : z = v
    · subst hz
      have hy : y ≠ u := fun h => hyz ⟨h, rfl⟩
      have e : (S u)ᴴ * S z * (S z)ᴴ - (S z)ᴴ * ((S u)ᴴ * S z) = (S u)ᴴ * (S z * (S z)ᴴ - (S z)ᴴ * S z) := by
        rw [← mul_assoc, (cHH z u).eq, mul_sub]; simp only [mul_assoc]
      by_cases hy' : y = z
      · subst hy'
        rw [if_pos ⟨rfl, rfl⟩]
        have k := db_one y
        unfold db at k ⊢
        rw [e, ← mul_smul_comm, ← k]
        have c := (cSH (Ne.symm h)).eq
        rw [← mul_assoc, c]; noncomm_ring
      · rw [if_neg (fun h => hy' h.1)]
        refine db_z2 ?_
        rw [e]
        have c1 := cSH hy'
        exact (cSH hy).mul_right (((cSS y z).mul_right c1).sub_right (c1.mul_right (cSS y z)))
    · rw [if_neg (fun h => hz h.2)]
      exact db_z1 ((cHH u z).mul_left (cSH (Ne.symm hz)))

/-- `Σ_{y,z} P_{zy} ([S⁺_z,[O,S⁻_y]] + [S⁻_y,[O,S⁺_z]])`. -/
noncomputable def Tt (P : Matrix Λ Λ ℂ) : Op Λ →ₗ[ℂ] Op Λ where
  toFun O := ∑ y, ∑ z, P z y • (db (S z)ᴴ (S y) O + db (S y) (S z)ᴴ O)
  map_add' O O' := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by rw [db_add, db_add]; module
  map_smul' c O := by
    simp only [RingHom.id_apply, smul_sum]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by rw [db_smul, db_smul]; module

theorem Tt_apply (P : Matrix Λ Λ ℂ) (O : Op Λ) : Tt P O = ∑ y, ∑ z, P z y • (db (S z)ᴴ (S y) O + db (S y) (S z)ᴴ O) := rfl

theorem two_ite (u : Λ) (X : Op Λ) : ∑ y : Λ, ∑ z : Λ, (if y = u ∧ z = u then X else 0) = X := by
  rw [sum_eq_single u (fun y _ hy => sum_eq_zero fun z _ => if_neg fun h => hy h.1) (by simp),
    sum_eq_single u (fun z _ hz => if_neg fun h => hz h.2) (by simp), if_pos ⟨rfl, rfl⟩]

theorem Tt_one (P : Matrix Λ Λ ℂ) : Tt P (1 : Op Λ) = 0 := by
  rw [Tt_apply]
  exact sum_eq_zero fun y _ => sum_eq_zero fun z _ => by rw [db_z1 (Commute.one_left _), db_z1 (Commute.one_left _), add_zero, smul_zero]

theorem Tt_S (P : Matrix Λ Λ ℂ) (x : Λ) : Tt P (S x) = (-2 * P x x) • S x := by
  rw [Tt_apply, ← two_ite x ((-2 * P x x) • S x)]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  rw [core_S]
  by_cases h : y = x ∧ z = x
  · rw [if_pos h, if_pos h, h.1, h.2]; module
  · rw [if_neg h, if_neg h, smul_zero]

theorem Tt_H {P : Matrix Λ Λ ℂ} (hP : P.IsHermitian) (O : Op Λ) : Tt P Oᴴ = (Tt P O)ᴴ := by
  rw [Tt_apply, Tt_apply, conjTranspose_sum]
  simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_add, db_H, conjTranspose_conjTranspose]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  rw [hP.apply, add_comm]

theorem Tt_hop (P : Matrix Λ Λ ℂ) {u v : Λ} (h : u ≠ v) (h0 : P v u = 0) : Tt P ((S u)ᴴ * S v) = (-2 * (P u u + P v v)) • ((S u)ᴴ * S v) := by
  have e : (-2 * (P u u + P v v)) • ((S u)ᴴ * S v) = (-2 * P u u) • ((S u)ᴴ * S v) + (-2 * P v v) • ((S u)ᴴ * S v) := by module
  rw [Tt_apply, e, ← two_ite u ((-2 * P u u) • ((S u)ᴴ * S v)), ← two_ite v ((-2 * P v v) • ((S u)ᴴ * S v)), ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases h1 : y = u ∧ z = v
  · rw [h1.1, h1.2, h0, zero_smul, if_neg (fun k => h k.2.symm), if_neg (fun k => h k.1), add_zero]
  · rw [core_hop h y z h1, smul_add]
    congr 1
    · by_cases h2 : y = u ∧ z = u
      · rw [if_pos h2, if_pos h2, h2.1, h2.2]; module
      · rw [if_neg h2, if_neg h2, smul_zero]
    · by_cases h2 : y = v ∧ z = v
      · rw [if_pos h2, if_pos h2, h2.1, h2.2]; module
      · rw [if_neg h2, if_neg h2, smul_zero]
end XYT
