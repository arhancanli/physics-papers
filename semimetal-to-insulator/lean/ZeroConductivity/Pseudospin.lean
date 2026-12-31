/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroConductivity.Fock

/-!
# Pseudospin

`etaP ε = ∑ ε_z c*_{z↑} c*_{z↓}` and its adjoint `etaM ε` are the pseudospin operators.  For a bond `(x,y)` with `ε_x = 1`, `ε_y = -1`
the hopping commutes with them and the current is a component of a vector: `[η⁺, j] = 2iP`, `[η⁻, P] = -ij`, `[η⁻, j] = 2iP*`.
Everything here follows from the anticommutation relations.
-/

open Matrix Finset Complex

namespace ZeroConductivity

variable {Λ : Type} [DecidableEq Λ] {n : Type} [Fintype n] [DecidableEq n]

/-- The commutator `[X, Y] = XY - YX`, as a linear map in `Y`. -/
def cm (X : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := LinearMap.mulLeft ℂ X - LinearMap.mulRight ℂ X

theorem cm_apply (X Y : Matrix n n ℂ) : cm X Y = X * Y - Y * X := rfl

theorem cm_mul (X Y Z : Matrix n n ℂ) : cm X (Y * Z) = cm X Y * Z + Y * cm X Z := by
  simp only [cm_apply]; noncomm_ring

theorem cm_one (X : Matrix n n ℂ) : cm X 1 = 0 := by rw [cm_apply, mul_one, one_mul, sub_self]

theorem cm_swap (X Y : Matrix n n ℂ) : cm X Y = - cm Y X := by simp only [cm_apply]; abel

theorem cm_sum_left {ι : Type} (s : Finset ι) (a : ι → ℂ) (X : ι → Matrix n n ℂ) (Y : Matrix n n ℂ) :
    cm (∑ i ∈ s, a i • X i) Y = ∑ i ∈ s, a i • cm (X i) Y := by
  simp only [cm_apply, sum_mul, mul_sum, ← sum_sub_distrib, smul_sub, smul_mul_assoc, mul_smul_comm]

section Defs
variable (c d : Λ → Spin → Matrix n n ℂ)

/-- `∑_s c*_{xs} c_{ys}`: an electron hops from `y` to `x`. -/
def hop (x y : Λ) : Matrix n n ℂ := d x .up * c y .up + d x .dn * c y .dn

/-- The number of electrons at the site `z`. -/
def num (z : Λ) : Matrix n n ℂ := hop c d z z

/-- `D = ∑_s (c*_{xs} c_{ys} + c*_{ys} c_{xs})`. -/
def bondD (x y : Λ) : Matrix n n ℂ := hop c d x y + hop c d y x

/-- `j = i ∑_s (c*_{xs} c_{ys} - c*_{ys} c_{xs})`. -/
def cur (x y : Λ) : Matrix n n ℂ := I • (hop c d x y - hop c d y x)

/-- `P = c*_{x↑} c*_{y↓} - c*_{x↓} c*_{y↑}` adds a pair of electrons on the bond. -/
def pr (x y : Λ) : Matrix n n ℂ := d x .up * d y .dn - d x .dn * d y .up

/-- `P* = c_{y↓} c_{x↑} - c_{y↑} c_{x↓}` removes it. -/
def prs (x y : Λ) : Matrix n n ℂ := c y .dn * c x .up - c y .up * c x .dn

variable [Fintype Λ]

/-- `η⁺ = ∑_z ε_z c*_{z↑} c*_{z↓}`. -/
def etaP (ε : Λ → ℂ) : Matrix n n ℂ := ∑ z, ε z • (d z .up * d z .dn)

/-- `η⁻ = ∑_z ε_z c_{z↓} c_{z↑}`. -/
def etaM (ε : Λ → ℂ) : Matrix n n ℂ := ∑ z, ε z • (c z .dn * c z .up)

end Defs

variable {c d : Λ → Spin → Matrix n n ℂ}

theorem CAR.dsq (h : CAR c d) (x : Λ) (s : Spin) : d x s * d x s = 0 := by
  have h1 := h.dd x s x s
  rw [← two_smul ℂ, smul_eq_zero] at h1
  exact h1.resolve_left two_ne_zero

theorem CAR.csq (h : CAR c d) (x : Λ) (s : Spin) : c x s * c x s = 0 := by
  have h1 := h.cc x s x s
  rw [← two_smul ℂ, smul_eq_zero] at h1
  exact h1.resolve_left two_ne_zero

section Eta
variable [Fintype Λ]

theorem etaP_d (h : CAR c d) (ε : Λ → ℂ) (y : Λ) (s : Spin) : cm (etaP d ε) (d y s) = 0 := by
  rw [etaP, cm_sum_left]
  refine sum_eq_zero fun z _ => ?_
  have h1 := h.dd z .up y s
  have h2 := h.dd z .dn y s
  rw [cm_apply, show d z .up * d z .dn * d y s - d y s * (d z .up * d z .dn) = 0 by
    linear_combination (norm := noncomm_ring) d z .up * h2 - h1 * d z .dn, smul_zero]

theorem etaM_c (h : CAR c d) (ε : Λ → ℂ) (y : Λ) (s : Spin) : cm (etaM c ε) (c y s) = 0 := by
  rw [etaM, cm_sum_left]
  refine sum_eq_zero fun z _ => ?_
  have h1 := h.cc z .dn y s
  have h2 := h.cc z .up y s
  rw [cm_apply, show c z .dn * c z .up * c y s - c y s * (c z .dn * c z .up) = 0 by
    linear_combination (norm := noncomm_ring) c z .dn * h2 - h1 * c z .up, smul_zero]

theorem etaP_up (h : CAR c d) (ε : Λ → ℂ) (y : Λ) : cm (etaP d ε) (c y .up) = - ε y • d y .dn := by
  rw [etaP, cm_sum_left, sum_eq_single y]
  · have h1 := h.cd y .up y .up
    have h2 := h.cd y .up y .dn
    rw [if_pos ⟨rfl, rfl⟩] at h1
    rw [if_neg (by simp)] at h2
    rw [cm_apply, show d y .up * d y .dn * c y .up - c y .up * (d y .up * d y .dn) = - d y .dn by
      linear_combination (norm := noncomm_ring) d y .up * h2 - h1 * d y .dn, smul_neg, neg_smul]
  · intro z _ hz
    have h1 := h.cd y .up z .up
    have h2 := h.cd y .up z .dn
    rw [if_neg (by simp [hz.symm])] at h1 h2
    rw [cm_apply, show d z .up * d z .dn * c y .up - c y .up * (d z .up * d z .dn) = 0 by
      linear_combination (norm := noncomm_ring) d z .up * h2 - h1 * d z .dn, smul_zero]
  · simp

theorem etaP_dn (h : CAR c d) (ε : Λ → ℂ) (y : Λ) : cm (etaP d ε) (c y .dn) = ε y • d y .up := by
  rw [etaP, cm_sum_left, sum_eq_single y]
  · have h1 := h.cd y .dn y .up
    have h2 := h.cd y .dn y .dn
    rw [if_neg (by simp)] at h1
    rw [if_pos ⟨rfl, rfl⟩] at h2
    rw [cm_apply, show d y .up * d y .dn * c y .dn - c y .dn * (d y .up * d y .dn) = d y .up by
      linear_combination (norm := noncomm_ring) d y .up * h2 - h1 * d y .dn]
  · intro z _ hz
    have h1 := h.cd y .dn z .up
    have h2 := h.cd y .dn z .dn
    rw [if_neg (by simp [hz.symm])] at h1 h2
    rw [cm_apply, show d z .up * d z .dn * c y .dn - c y .dn * (d z .up * d z .dn) = 0 by
      linear_combination (norm := noncomm_ring) d z .up * h2 - h1 * d z .dn, smul_zero]
  · simp

theorem etaM_up (h : CAR c d) (ε : Λ → ℂ) (y : Λ) : cm (etaM c ε) (d y .up) = ε y • c y .dn := by
  rw [etaM, cm_sum_left, sum_eq_single y]
  · have h1 := h.cd y .up y .up
    have h2 := h.cd y .dn y .up
    rw [if_pos ⟨rfl, rfl⟩] at h1
    rw [if_neg (by simp)] at h2
    rw [cm_apply, show c y .dn * c y .up * d y .up - d y .up * (c y .dn * c y .up) = c y .dn by
      linear_combination (norm := noncomm_ring) c y .dn * h1 - h2 * c y .up]
  · intro z _ hz
    have h1 := h.cd z .up y .up
    have h2 := h.cd z .dn y .up
    rw [if_neg (by simp [hz])] at h1 h2
    rw [cm_apply, show c z .dn * c z .up * d y .up - d y .up * (c z .dn * c z .up) = 0 by
      linear_combination (norm := noncomm_ring) c z .dn * h1 - h2 * c z .up, smul_zero]
  · simp

theorem etaM_dn (h : CAR c d) (ε : Λ → ℂ) (y : Λ) : cm (etaM c ε) (d y .dn) = - ε y • c y .up := by
  rw [etaM, cm_sum_left, sum_eq_single y]
  · have h1 := h.cd y .up y .dn
    have h2 := h.cd y .dn y .dn
    rw [if_neg (by simp)] at h1
    rw [if_pos ⟨rfl, rfl⟩] at h2
    rw [cm_apply, show c y .dn * c y .up * d y .dn - d y .dn * (c y .dn * c y .up) = - c y .up by
      linear_combination (norm := noncomm_ring) c y .dn * h1 - h2 * c y .up, smul_neg, neg_smul]
  · intro z _ hz
    have h1 := h.cd z .up y .dn
    have h2 := h.cd z .dn y .dn
    rw [if_neg (by simp [hz])] at h1 h2
    rw [cm_apply, show c z .dn * c z .up * d y .dn - d y .dn * (c z .dn * c z .up) = 0 by
      linear_combination (norm := noncomm_ring) c z .dn * h1 - h2 * c z .up, smul_zero]
  · simp

/-- `[η⁺, ∑_s c*_{xs} c_{ys}] = -ε_y P`. -/
theorem etaP_hop (h : CAR c d) (ε : Λ → ℂ) (x y : Λ) : cm (etaP d ε) (hop c d x y) = - ε y • pr d x y := by
  rw [hop, map_add, cm_mul, cm_mul, etaP_d h, etaP_d h, etaP_up h, etaP_dn h, pr]
  simp only [zero_mul, zero_add, mul_smul_comm, smul_sub, neg_smul, mul_neg, neg_mul]; abel

/-- `[η⁻, ∑_s c*_{xs} c_{ys}] = ε_x P*`. -/
theorem etaM_hop (h : CAR c d) (ε : Λ → ℂ) (x y : Λ) : cm (etaM c ε) (hop c d x y) = ε x • prs c x y := by
  have h1 := h.cc x .dn y .up
  have h2 := h.cc x .up y .dn
  rw [hop, map_add, cm_mul, cm_mul, etaM_c h, etaM_c h, etaM_up h, etaM_dn h, prs, mul_zero, mul_zero, add_zero, add_zero,
    smul_mul_assoc, smul_mul_assoc, neg_smul, ← sub_eq_add_neg, ← smul_sub]
  congr 1
  linear_combination (norm := noncomm_ring) h1 - h2

omit [Fintype Λ] in
theorem pr_symm (h : CAR c d) (x y : Λ) : pr d y x = pr d x y := by
  have h1 := h.dd x .up y .dn
  have h2 := h.dd x .dn y .up
  rw [pr, pr]
  linear_combination (norm := noncomm_ring) h2 - h1

omit [Fintype Λ] in
theorem prs_symm (h : CAR c d) (x y : Λ) : prs c y x = prs c x y := by
  have h1 := h.cc x .up y .dn
  have h2 := h.cc x .dn y .up
  rw [prs, prs]
  linear_combination (norm := noncomm_ring) h2 - h1

/-- `[η⁻, P] = ∑_s c*_{xs} c_{ys} - ∑_s c*_{ys} c_{xs}` for a bond with `ε_x = 1`, `ε_y = -1`. -/
theorem etaM_pr (h : CAR c d) (ε : Λ → ℂ) {x y : Λ} (hxy : x ≠ y) :
    cm (etaM c ε) (pr d x y) = - ε y • hop c d x y - ε x • hop c d y x := by
  have h1 := h.cd x .dn y .dn
  have h2 := h.cd x .up y .up
  rw [if_neg (by simp [hxy])] at h1 h2
  rw [pr, map_sub, cm_mul, cm_mul, etaM_up h, etaM_up h, etaM_dn h, etaM_dn h]
  have e1 : c x .dn * d y .dn = - (d y .dn * c x .dn) := eq_neg_of_add_eq_zero_left h1
  have e2 : c x .up * d y .up = - (d y .up * c x .up) := eq_neg_of_add_eq_zero_left h2
  simp only [smul_mul_assoc, mul_smul_comm, e1, e2, hop, smul_add, smul_neg, neg_smul, mul_neg, neg_mul]; abel

/-- The bond operator of the hopping commutes with `η⁺`. -/
theorem etaP_bondD (h : CAR c d) (ε : Λ → ℂ) {x y : Λ} (hε : ε x + ε y = 0) : cm (etaP d ε) (bondD c d x y) = 0 := by
  rw [bondD, map_add, etaP_hop h, etaP_hop h, pr_symm h x y, ← add_smul, show -ε y + -ε x = 0 by linear_combination -hε, zero_smul]

theorem etaM_bondD (h : CAR c d) (ε : Λ → ℂ) {x y : Λ} (hε : ε x + ε y = 0) : cm (etaM c ε) (bondD c d x y) = 0 := by
  rw [bondD, map_add, etaM_hop h, etaM_hop h, prs_symm h x y, ← add_smul, hε, zero_smul]

/-- `[η⁺, j] = 2iP`. -/
theorem etaP_cur (h : CAR c d) (ε : Λ → ℂ) {x y : Λ} (hx : ε x = 1) (hy : ε y = -1) :
    cm (etaP d ε) (cur c d x y) = (2 * I) • pr d x y := by
  rw [cur, map_smul, map_sub, etaP_hop h, etaP_hop h, pr_symm h x y, ← sub_smul, smul_smul, hx, hy]
  congr 1; ring

/-- `[η⁻, j] = 2iP*`. -/
theorem etaM_cur (h : CAR c d) (ε : Λ → ℂ) {x y : Λ} (hx : ε x = 1) (hy : ε y = -1) :
    cm (etaM c ε) (cur c d x y) = (2 * I) • prs c x y := by
  rw [cur, map_smul, map_sub, etaM_hop h, etaM_hop h, prs_symm h x y, ← sub_smul, smul_smul, hx, hy]
  congr 1; ring

/-- `[η⁻, P] = -ij`. -/
theorem etaM_pr' (h : CAR c d) (ε : Λ → ℂ) {x y : Λ} (hxy : x ≠ y) (hx : ε x = 1) (hy : ε y = -1) :
    cm (etaM c ε) (pr d x y) = (-I) • cur c d x y := by
  rw [etaM_pr h ε hxy, cur, smul_smul, hx, hy, show -I * I = 1 by simp]
  simp

omit [Fintype Λ] in
theorem pr_self (h : CAR c d) (z : Λ) : pr d z z = (2 : ℂ) • (d z .up * d z .dn) := by
  have h1 := h.dd z .up z .dn
  rw [pr, two_smul]
  linear_combination (norm := noncomm_ring) -h1

theorem etaP_num (h : CAR c d) (ε : Λ → ℂ) (z : Λ) : cm (etaP d ε) (num c d z) = (-(2 * ε z)) • (d z .up * d z .dn) := by
  rw [num, etaP_hop h, pr_self h, smul_smul]; congr 1; ring

/-- `[η⁻, c*_{z↑} c*_{z↓}] = -ε_z (n_z - 1)`. -/
theorem etaM_pair (h : CAR c d) (ε : Λ → ℂ) (z : Λ) : cm (etaM c ε) (d z .up * d z .dn) = - ε z • (num c d z - 1) := by
  have h1 := h.cd z .dn z .dn
  rw [if_pos ⟨rfl, rfl⟩] at h1
  have e1 : c z .dn * d z .dn = 1 - d z .dn * c z .dn := eq_sub_of_add_eq h1
  rw [cm_mul, etaM_up h, etaM_dn h, smul_mul_assoc, mul_smul_comm, e1, num, hop]
  simp only [smul_sub, smul_add, neg_smul]; abel

/-- `[η⁺, η⁻] = ∑_z (n_z - 1)` if all signs are `±1`. -/
theorem etaP_etaM (h : CAR c d) (ε : Λ → ℂ) (hε : ∀ z, ε z * ε z = 1) : cm (etaP d ε) (etaM c ε) = ∑ z, (num c d z - 1) := by
  rw [cm_swap]
  conv_lhs => rw [etaP]
  rw [map_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [map_smul, etaM_pair h, smul_smul, ← neg_smul, show -(ε z * -ε z) = 1 by rw [mul_neg, neg_neg, hε], one_smul]

omit [Fintype Λ] in
theorem pair_num (h : CAR c d) (z : Λ) : d z .up * d z .dn * num c d z = 0 := by
  have s1 := h.dsq z .up
  have s2 := h.dsq z .dn
  have h4 := h.dd z .up z .dn
  rw [num, hop]
  linear_combination (norm := noncomm_ring) d z .up * h4 * c z .up - s1 * (d z .dn * c z .up) + d z .up * s2 * c z .dn

omit [Fintype Λ] in
theorem num_pair (h : CAR c d) (z : Λ) : num c d z * (d z .up * d z .dn) = (2 : ℂ) • (d z .up * d z .dn) := by
  have s1 := h.dsq z .up
  have s2 := h.dsq z .dn
  have h4 := h.dd z .up z .dn
  have h1 := h.cd z .up z .up
  have h2 := h.cd z .dn z .up
  have h3 := h.cd z .dn z .dn
  rw [if_pos ⟨rfl, rfl⟩] at h1 h3
  rw [if_neg (by simp)] at h2
  rw [num, hop, two_smul]
  linear_combination (norm := noncomm_ring) d z .up * h1 * d z .dn - s1 * (c z .up * d z .dn) + d z .dn * h2 * d z .dn
    - d z .dn * d z .up * h3 + h4 * (d z .dn * c z .dn) - d z .up * s2 * c z .dn - h4

/-- The interaction at one site commutes with `η⁺`. -/
theorem etaP_int (h : CAR c d) (ε : Λ → ℂ) (z : Λ) :
    cm (etaP d ε) ((num c d z - 1) * (num c d z - 1)) = 0 := by
  rw [cm_mul, map_sub, cm_one, sub_zero, etaP_num h, smul_mul_assoc, mul_smul_comm, ← smul_add, mul_sub, sub_mul, pair_num h,
    num_pair h, mul_one, one_mul, two_smul, show 0 - d z .up * d z .dn + (d z .up * d z .dn + d z .up * d z .dn
      - d z .up * d z .dn) = 0 by abel, smul_zero]

/-- **The current of a bond and the charge are components of vectors.**  `[η⁻, [η⁺, j]] = 2j`. -/
theorem rank_cur (h : CAR c d) (ε : Λ → ℂ) {x y : Λ} (hxy : x ≠ y) (hx : ε x = 1) (hy : ε y = -1) :
    cm (etaM c ε) (cm (etaP d ε) (cur c d x y)) = (2 : ℂ) • cur c d x y := by
  rw [etaP_cur h ε hx hy, map_smul, etaM_pr' h ε hxy hx hy, smul_smul]
  congr 1; linear_combination (-2 : ℂ) * I_mul_I

/-- `[η⁻, [η⁺, n_z - 1]] = 2 (n_z - 1)`. -/
theorem rank_num (h : CAR c d) (ε : Λ → ℂ) (hε : ∀ z, ε z * ε z = 1) (z : Λ) :
    cm (etaM c ε) (cm (etaP d ε) (num c d z - 1)) = (2 : ℂ) • (num c d z - 1) := by
  rw [map_sub, cm_one, sub_zero, etaP_num h, map_smul, etaM_pair h, smul_smul]
  congr 1; linear_combination 2 * hε z

end Eta

end ZeroConductivity
