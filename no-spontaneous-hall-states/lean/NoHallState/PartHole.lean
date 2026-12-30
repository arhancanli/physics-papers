/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoHallState.Rotation

/-!
# Exchange of particles and holes for one species of electrons

`exists_ph`: a unitary `V` on the Fock space of one species with `V a*_x a_y V* = η_x η_y a_x a*_y`, for given signs `η_x`.
`D1 m = ∑ m_xy a*_x a_y`.  `ph_even`, `ph_odd`: `V D1(m) V* = Tr m - D1(mᵀ)` if `m` connects only sites with equal signs,
`V D1(m) V* = D1(mᵀ)` if it connects only sites with opposite signs.
-/

open Matrix Finset
open scoped ComplexConjugate Kronecker

namespace NoHallState

variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

/-- `a_x + a*_x`. -/
def maj (x : Λ) : Matrix (Finset Λ) (Finset Λ) ℂ := fa x + fc x

theorem sq_zero_of_anti {M : Matrix (Finset Λ) (Finset Λ) ℂ} (h : M * M + M * M = 0) : M * M = 0 := by
  rw [← two_smul ℂ] at h; exact (smul_eq_zero.1 h).resolve_left two_ne_zero

theorem maj_sq (x : Λ) : maj x * maj x = 1 := by
  have h := fa_fc x x; rw [if_pos rfl] at h
  rw [maj, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, sq_zero_of_anti (fa_fa x x), sq_zero_of_anti (fc_fc x x), zero_add, add_zero, h]

omit [Fintype Λ] in
theorem maj_star (x : Λ) : (maj x)ᴴ = maj x := by rw [maj, conjTranspose_add, fa_star, fc_star, add_comm]

theorem maj_fa (x : Λ) : maj x * fa x = fc x * maj x := by
  rw [maj, Matrix.add_mul, Matrix.mul_add, sq_zero_of_anti (fa_fa x x), sq_zero_of_anti (fc_fc x x), zero_add, add_zero]

theorem maj_fa_ne {x y : Λ} (h : x ≠ y) : maj x * fa y = -(fa y * maj x) := by
  have h1 := eq_neg_of_add_eq_zero_left (fa_fa x y)
  have h2 := fa_fc y x; rw [if_neg h.symm] at h2
  rw [maj, Matrix.add_mul, Matrix.mul_add, h1, eq_neg_of_add_eq_zero_right h2]; abel

theorem maj_fc_ne {x y : Λ} (h : x ≠ y) : maj x * fc y = -(fc y * maj x) := by
  have h1 := eq_neg_of_add_eq_zero_left (fc_fc x y)
  have h2 := fa_fc x y; rw [if_neg h] at h2
  rw [maj, Matrix.add_mul, Matrix.mul_add, h1, eq_neg_of_add_eq_zero_left h2]; abel

/-- The product of the operators `a_x + a*_x` over a list of sites. -/
def majs (l : List Λ) : Matrix (Finset Λ) (Finset Λ) ℂ := (l.map maj).prod

theorem majs_unitary (l : List Λ) : (majs l)ᴴ * majs l = 1 ∧ majs l * (majs l)ᴴ = 1 := by
  induction l with
  | nil => simp [majs]
  | cons x l ih =>
    have e : majs (x :: l) = maj x * majs l := by simp [majs]
    rw [e, conjTranspose_mul, maj_star]
    constructor
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (maj x), maj_sq, Matrix.one_mul, ih.1]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (majs l), ih.2, Matrix.one_mul, maj_sq]

theorem majs_fa (l : List Λ) (hl : l.Nodup) : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
    ∀ y, majs l * fa y = if y ∈ l then (-s) • (fc y * majs l) else s • (fa y * majs l) := by
  induction l with
  | nil => exact ⟨1, Or.inl rfl, fun y => by simp [majs]⟩
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨s, hs, h⟩ := ih hl.2
    refine ⟨-s, by rcases hs with rfl | rfl <;> simp, fun y => ?_⟩
    have e : majs (x :: l) = maj x * majs l := by simp [majs]
    rw [e, Matrix.mul_assoc, h]
    by_cases hy : y ∈ l
    · have hne : x ≠ y := fun h => hl.1 (h ▸ hy)
      rw [if_pos hy, if_pos (List.mem_cons_of_mem _ hy), Matrix.mul_smul, ← Matrix.mul_assoc, maj_fc_ne hne, Matrix.neg_mul, Matrix.mul_assoc]
      simp
    · by_cases hxy : x = y
      · subst hxy
        rw [if_neg hy, if_pos (List.mem_cons_self), Matrix.mul_smul, ← Matrix.mul_assoc, maj_fa, Matrix.mul_assoc]
        simp
      · rw [if_neg hy, if_neg (by simp [hy, Ne.symm hxy]), Matrix.mul_smul, ← Matrix.mul_assoc, maj_fa_ne hxy, Matrix.neg_mul, Matrix.mul_assoc]
        simp

/-- Signs at the occupied sites. -/
def gauge (η : Λ → ℂ) : Matrix (Finset Λ) (Finset Λ) ℂ := diagonal fun S => ∏ x ∈ S, η x

theorem gauge_fc (η : Λ → ℂ) (y : Λ) : gauge η * fc y = η y • (fc y * gauge η) := by
  ext S T
  rw [gauge, diagonal_mul, Matrix.smul_apply, mul_diagonal, fc, of_apply]
  split_ifs with h
  · obtain ⟨h1, rfl⟩ := h
    rw [prod_insert h1, smul_eq_mul]; ring
  · simp

/-- **The exchange of particles and holes.** -/
theorem exists_ph (η : Λ → ℂ) (hη : ∀ x, η x * η x = 1) (hc : ∀ x, conj (η x) = η x) :
    ∃ V : Matrix (Finset Λ) (Finset Λ) ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ ∀ x y, V * (fc x * fa y) * Vᴴ = (η x * η y) • (fa x * fc y) := by
  obtain ⟨s, hs, h⟩ := majs_fa (univ : Finset Λ).toList (nodup_toList _)
  set G := majs (univ : Finset Λ).toList
  obtain ⟨g1, g2⟩ := majs_unitary (univ : Finset Λ).toList
  have d1 : (gauge η)ᴴ = gauge η := by
    rw [gauge, diagonal_conjTranspose]; congr 1; ext S; simp only [Pi.star_apply, Complex.star_def, map_prod, hc]
  have d2 : gauge η * gauge η = 1 := by
    rw [gauge, diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext S; rw [← prod_mul_distrib]; exact prod_eq_one fun x _ => hη x
  have v1 : (gauge η * G)ᴴ * (gauge η * G) = 1 := by
    rw [conjTranspose_mul, d1, Matrix.mul_assoc, ← Matrix.mul_assoc (gauge η), d2, Matrix.one_mul, g1]
  have v2 : (gauge η * G) * (gauge η * G)ᴴ = 1 := by
    rw [conjTranspose_mul, d1, Matrix.mul_assoc, ← Matrix.mul_assoc G, g2, Matrix.one_mul, d2]
  have a : ∀ y, (gauge η * G) * fa y * (gauge η * G)ᴴ = (-s * η y) • fc y := by
    intro y
    have h1 := h y
    rw [if_pos (by simp)] at h1
    have h2 : gauge η * ((-s) • (fc y * G)) = (-s * η y) • (fc y * (gauge η * G)) := by
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, gauge_fc, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    rw [Matrix.mul_assoc (gauge η), h1, h2, Matrix.smul_mul, Matrix.mul_assoc, v2, Matrix.mul_one]
  have hs2 : conj s = s ∧ s * s = 1 := by rcases hs with rfl | rfl <;> simp
  have b : ∀ x, (gauge η * G) * fc x * (gauge η * G)ᴴ = (-s * η x) • fa x := by
    intro x
    have gen : ∀ V A B : Matrix (Finset Λ) (Finset Λ) ℂ, V * A * Vᴴ = B → V * Aᴴ * Vᴴ = Bᴴ := by
      intro V A B h; rw [← h, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    have := gen _ _ _ (a x)
    rw [fa_star, conjTranspose_smul, fc_star] at this
    rw [this]; congr 1
    rw [Complex.star_def, map_mul, map_neg, hs2.1, hc]
  refine ⟨gauge η * G, v1, v2, fun x y => ?_⟩
  calc _ = ((gauge η * G) * fc x * (gauge η * G)ᴴ) * ((gauge η * G) * fa y * (gauge η * G)ᴴ) := by
        rw [show ((gauge η * G) * fc x * (gauge η * G)ᴴ) * ((gauge η * G) * fa y * (gauge η * G)ᴴ)
          = (gauge η * G) * fc x * ((gauge η * G)ᴴ * (gauge η * G)) * fa y * (gauge η * G)ᴴ by simp only [Matrix.mul_assoc], v1,
          Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [a, b, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1
        linear_combination (η x * η y) * hs2.2

/-- `∑ m_xy a*_x a_y` for one species. -/
def D1 (m : Matrix Λ Λ ℂ) : Matrix (Finset Λ) (Finset Λ) ℂ := ∑ x, ∑ y, m x y • (fc x * fa y)

theorem D1_add (m m' : Matrix Λ Λ ℂ) : D1 (m + m') = D1 m + D1 m' := by
  simp only [D1, Matrix.add_apply, add_smul, sum_add_distrib]

theorem D1_smul (r : ℂ) (m : Matrix Λ Λ ℂ) : D1 (r • m) = r • D1 m := by
  simp only [D1, Matrix.smul_apply, smul_eq_mul, mul_smul, smul_sum]

theorem D1_conj (m : Matrix Λ Λ ℂ) : (D1 m).map conj = D1 (m.map conj) := by
  have h : ∀ x y : Λ, (fc x * fa y).map conj = fc x * fa y := fun x y => by rw [Matrix.map_mul, fc_real, fa_real]
  ext i j
  simp only [D1, map_apply, Matrix.sum_apply, Matrix.smul_apply, map_sum, smul_eq_mul, map_mul]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
    rw [show conj ((fc x * fa y) i j) = (fc x * fa y) i j from congrFun (congrFun (h x y) i) j]

/-- The diagonal matrix with the entries `a` (up) and `b` (down). -/
def dgs (a b : ℂ) : Matrix Spin Spin ℂ := of fun s t => match s, t with | .up, .up => a | .dn, .dn => b | _, _ => 0

theorem bil_up_dn (x y : Λ) (a b : ℂ) : bil x y (dgs a b)
    = a • ((fc x * fa y) ⊗ₖ (1 : Matrix (Finset Λ) (Finset Λ) ℂ)) + b • ((1 : Matrix (Finset Λ) (Finset Λ) ℂ) ⊗ₖ (fc x * fa y)) := by
  simp only [bil, dgs, sum_spin, of_apply, zero_smul, add_zero, zero_add, dE_up, dE_dn]
  simp only [cE, ← mul_kronecker_mul, Matrix.one_mul, par_sq]

theorem one_spin : (1 : Matrix Spin Spin ℂ) = dgs 1 1 := by ext s t; cases s <;> cases t <;> simp [dgs]

theorem σ3_spin : σ3 = dgs 1 (-1) := by ext s t; cases s <;> cases t <;> simp [dgs, σ3]

theorem sum_kron_left (m : Matrix Λ Λ ℂ) (c : ℂ) :
    ∑ x, ∑ y, m x y • (c • ((fc x * fa y) ⊗ₖ (1 : Matrix (Finset Λ) (Finset Λ) ℂ))) = c • (D1 m ⊗ₖ 1) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [D1, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul, sum_mul, mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem sum_kron_right (m : Matrix Λ Λ ℂ) (c : ℂ) :
    ∑ x, ∑ y, m x y • (c • ((1 : Matrix (Finset Λ) (Finset Λ) ℂ) ⊗ₖ (fc x * fa y))) = c • (1 ⊗ₖ D1 m) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [D1, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

/-- The charge part. -/
theorem Q_one (m : Matrix Λ Λ ℂ) : Q (m ⊗ₖ (1 : Matrix Spin Spin ℂ)) = D1 m ⊗ₖ 1 + 1 ⊗ₖ D1 m := by
  rw [Q_kron, one_spin]
  simp only [bil_up_dn, smul_add, sum_add_distrib]
  rw [sum_kron_left, sum_kron_right, one_smul, one_smul]

/-- The spin part. -/
theorem Q_σ3 (m : Matrix Λ Λ ℂ) : Q (m ⊗ₖ σ3) = D1 m ⊗ₖ 1 - 1 ⊗ₖ D1 m := by
  rw [Q_kron, σ3_spin]
  simp only [bil_up_dn, smul_add, sum_add_distrib]
  rw [sum_kron_left, sum_kron_right, one_smul, neg_one_smul, sub_eq_add_neg]

section PH
variable {η : Λ → ℂ} {V : Matrix (Finset Λ) (Finset Λ) ℂ} (hη : ∀ x, η x * η x = 1)
  (hV : ∀ x y, V * (fc x * fa y) * Vᴴ = (η x * η y) • (fa x * fc y))

include hη hV in
/-- `V D1(m) V*` for `m` between sites of equal signs. -/
theorem ph_even (m : Matrix Λ Λ ℂ) (hm : ∀ x y, m x y ≠ 0 → η x * η y = 1) : V * D1 m * Vᴴ = trace m • 1 - D1 mᵀ := by
  have e : ∀ x y, V * (m x y • (fc x * fa y)) * Vᴴ = (if x = y then m x y • (1 : Matrix (Finset Λ) (Finset Λ) ℂ) else 0) - m x y • (fc y * fa x) := by
    intro x y
    rw [Matrix.mul_smul, Matrix.smul_mul, hV]
    by_cases h : m x y = 0
    · simp [h]
    · rw [hm x y h, one_smul, eq_sub_of_add_eq (fa_fc x y), smul_sub]; split_ifs <;> simp
  simp only [D1, Matrix.mul_sum, Matrix.sum_mul, e, sum_sub_distrib, sum_ite_eq, mem_univ, if_true]
  rw [trace, sum_smul]
  congr 1
  rw [sum_comm]; rfl

include hη hV in
/-- `V D1(m) V*` for `m` between sites of opposite signs. -/
theorem ph_odd (m : Matrix Λ Λ ℂ) (hm : ∀ x y, m x y ≠ 0 → η x * η y = -1) : V * D1 m * Vᴴ = D1 mᵀ := by
  have e : ∀ x y, V * (m x y • (fc x * fa y)) * Vᴴ = m x y • (fc y * fa x) := by
    intro x y
    rw [Matrix.mul_smul, Matrix.smul_mul, hV]
    by_cases h : m x y = 0
    · simp [h]
    · have hxy : x ≠ y := by
        rintro rfl; have := hm x x h; rw [hη] at this; norm_num at this
      have h2 := fa_fc x y; rw [if_neg hxy] at h2
      rw [hm x y h, eq_neg_of_add_eq_zero_left h2]; simp
  simp only [D1, Matrix.mul_sum, Matrix.sum_mul, e]
  rw [sum_comm]; rfl

end PH

/-- A unitary for the down electrons. -/
theorem lift_conj (V : Matrix (Finset Λ) (Finset Λ) ℂ) (r : V * Vᴴ = 1) (A B : Matrix (Finset Λ) (Finset Λ) ℂ) :
    ((1 : Matrix (Finset Λ) (Finset Λ) ℂ) ⊗ₖ V) * (A ⊗ₖ B) * ((1 : Matrix (Finset Λ) (Finset Λ) ℂ) ⊗ₖ V)ᴴ = A ⊗ₖ (V * B * Vᴴ) := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem lift_unitary {V : Matrix (Finset Λ) (Finset Λ) ℂ} (l : Vᴴ * V = 1) (r : V * Vᴴ = 1) :
    ((1 : Matrix (Finset Λ) (Finset Λ) ℂ) ⊗ₖ V)ᴴ * ((1 : Matrix (Finset Λ) (Finset Λ) ℂ) ⊗ₖ V) = 1 ∧
    ((1 : Matrix (Finset Λ) (Finset Λ) ℂ) ⊗ₖ V) * ((1 : Matrix (Finset Λ) (Finset Λ) ℂ) ⊗ₖ V)ᴴ = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, l, r, one_kronecker_one]
  exact ⟨rfl, rfl⟩

end NoHallState
