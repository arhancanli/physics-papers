/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoHallState.Thermal

/-!
# The Fock space of electrons on a finite set of sites

A state of one kind of fermions is a function on the finite subsets `S` of the set of sites `Λ` (the occupied sites).  `fa x` removes
a particle from `x`, with the sign `(-1)^(number of occupied sites before x)`.  The electrons live on pairs `(S↑, S↓)`:
`c_{x↑} = a_x ⊗ 1`, `c_{x↓} = P ⊗ a_x`, `P = (-1)^(number of particles)`.  `car` proves the canonical anticommutation relations.
`dG M = ∑ M_ij c*_i c_j`; `dG_comm`: `[dG M, dG N] = dG [M, N]`; `norm_dG_le`: `‖dG M‖ ≤ ∑ |M_ij|`.
(The matrices of one species are taken from the Lean files of our paper `no-charged-order-without-pair-order`.)
-/

open Matrix Finset
open scoped ComplexConjugate Kronecker

namespace NoHallState

variable {Λ : Type} [LinearOrder Λ]

/-- `(-1)^(number of occupied sites before u)`. -/
def sg (u : Λ) (S : Finset Λ) : ℂ := (-1) ^ (S.filter (· < u)).card

theorem sg_sq (u : Λ) (S : Finset Λ) : sg u S * sg u S = 1 := by
  unfold sg; rw [← mul_pow]; norm_num

theorem sg_conj (u : Λ) (S : Finset Λ) : conj (sg u S) = sg u S := by simp [sg]

theorem sg_insert {u v : Λ} {S : Finset Λ} (h : v ∉ S) : sg u (insert v S) = if v < u then - sg u S else sg u S := by
  unfold sg
  rw [filter_insert]
  split_ifs with h1
  · rw [card_insert_of_notMem (by simp [h]), pow_succ]; ring
  · rfl

theorem sg_erase {u v : Λ} {S : Finset Λ} (h : v ∈ S) : sg u (S.erase v) = if v < u then - sg u S else sg u S := by
  have h1 := sg_insert (u := u) (notMem_erase v S)
  rw [insert_erase h] at h1
  split_ifs at h1 ⊢
  · rw [h1, neg_neg]
  · exact h1.symm

/-- `a_u`: the particle at `u` is removed; `0` if there is none. -/
def fa (u : Λ) : Matrix (Finset Λ) (Finset Λ) ℂ := of fun S T => if u ∈ T ∧ S = T.erase u then sg u T else 0

/-- `a*_u`: a particle is put at `u`; `0` if there is one. -/
def fc (u : Λ) : Matrix (Finset Λ) (Finset Λ) ℂ := of fun S T => if u ∉ T ∧ S = insert u T then sg u T else 0

/-- `(-1)^(number of particles)`. -/
def par : Matrix (Finset Λ) (Finset Λ) ℂ := diagonal fun S => (-1) ^ S.card

theorem fa_star (u : Λ) : (fa u)ᴴ = fc u := by
  ext S T
  simp only [conjTranspose_apply, fa, fc, of_apply]
  by_cases h : u ∈ S ∧ T = S.erase u
  · obtain ⟨h1, rfl⟩ := h
    rw [if_pos ⟨h1, rfl⟩, if_pos ⟨by simp, by rw [insert_erase h1]⟩, sg_erase h1, if_neg (lt_irrefl u)]
    exact sg_conj u S
  · rw [if_neg h, if_neg, star_zero]
    rintro ⟨h1, rfl⟩
    exact h ⟨by simp, by rw [erase_insert h1]⟩

theorem fc_star (u : Λ) : (fc u)ᴴ = fa u := by rw [← fa_star, conjTranspose_conjTranspose]

theorem fa_real (u : Λ) : (fa u).map conj = fa u := by
  ext S T; simp only [map_apply, fa, of_apply]; split_ifs
  · exact sg_conj u T
  · simp

theorem fc_real (u : Λ) : (fc u).map conj = fc u := by
  ext S T; simp only [map_apply, fc, of_apply]; split_ifs
  · exact sg_conj u T
  · simp

variable [Fintype Λ]

theorem fa_mul (u : Λ) (M : Matrix (Finset Λ) (Finset Λ) ℂ) (S T : Finset Λ) :
    (fa u * M) S T = if u ∈ S then 0 else sg u S * M (insert u S) T := by
  rw [mul_apply]
  split_ifs with h
  · refine sum_eq_zero fun R _ => ?_
    rw [fa, of_apply, if_neg, zero_mul]
    rintro ⟨_, rfl⟩
    simp at h
  · rw [sum_eq_single (insert u S)]
    · rw [fa, of_apply, if_pos ⟨by simp, by rw [erase_insert h]⟩, sg_insert h, if_neg (lt_irrefl u)]
    · intro R _ hR
      rw [fa, of_apply, if_neg, zero_mul]
      rintro ⟨h1, rfl⟩
      exact hR (by rw [insert_erase h1])
    · simp

theorem fc_mul (u : Λ) (M : Matrix (Finset Λ) (Finset Λ) ℂ) (S T : Finset Λ) :
    (fc u * M) S T = if u ∈ S then sg u S * M (S.erase u) T else 0 := by
  rw [mul_apply]
  split_ifs with h
  · rw [sum_eq_single (S.erase u)]
    · rw [fc, of_apply, if_pos ⟨by simp, by rw [insert_erase h]⟩, sg_erase h, if_neg (lt_irrefl u)]
    · intro R _ hR
      rw [fc, of_apply, if_neg, zero_mul]
      rintro ⟨h1, rfl⟩
      exact hR (by rw [erase_insert h1])
    · simp
  · refine sum_eq_zero fun R _ => ?_
    rw [fc, of_apply, if_neg, zero_mul]
    rintro ⟨_, rfl⟩
    simp at h

/-- Entries of the unit matrix, as a function. -/
def dl (S T : Finset Λ) : ℂ := (1 : Matrix (Finset Λ) (Finset Λ) ℂ) S T

theorem fa_entry (u : Λ) (S T : Finset Λ) : fa u S T = if u ∈ S then 0 else sg u S * dl (insert u S) T := by
  rw [dl, ← fa_mul, mul_one]

theorem fc_entry (u : Λ) (S T : Finset Λ) : fc u S T = if u ∈ S then sg u S * dl (S.erase u) T else 0 := by
  rw [dl, ← fc_mul, mul_one]

theorem fc_fc (u v : Λ) : fc u * fc v + fc v * fc u = 0 := by
  ext S T
  simp only [Matrix.add_apply, fc_mul, fc_entry, Matrix.zero_apply]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · rcases lt_trichotomy u v with h | rfl | h
    · simp [hu, hv, h.ne, h.ne', sg_erase, h, h.not_gt, erase_right_comm (a := u) (b := v)]; ring
    · simp
    · simp [hu, hv, h.ne, h.ne', sg_erase, h, h.not_gt, erase_right_comm (a := u) (b := v)]; ring
  · simp [hv]
  · simp [hu]
  · simp [hu, hv]

theorem fa_fa (u v : Λ) : fa u * fa v + fa v * fa u = 0 := by
  have := congrArg conjTranspose (fc_fc v u)
  simpa [conjTranspose_add, conjTranspose_mul, fc_star] using this

theorem fa_fc (u v : Λ) : fa u * fc v + fc v * fa u = if u = v then 1 else 0 := by
  ext S T
  rcases eq_or_ne u v with rfl | huv
  · simp only [Matrix.add_apply, fa_mul, fc_mul, fa_entry, fc_entry, ite_true]
    change _ = dl S T
    by_cases hu : u ∈ S
    · have h1 : sg u S * (sg u S * dl S T) = dl S T := by rw [← mul_assoc, sg_sq, one_mul]
      simp [hu, sg_erase, h1]
    · have h1 : sg u S * (sg u S * dl S T) = dl S T := by rw [← mul_assoc, sg_sq, one_mul]
      simp [hu, sg_insert, h1]
  · simp only [Matrix.add_apply, fa_mul, fc_mul, fa_entry, fc_entry, if_neg huv, Matrix.zero_apply]
    by_cases hu : u ∈ S
    · by_cases hv : v ∈ S <;> simp [hu, hv, huv]
    · by_cases hv : v ∈ S
      · have h1 : (insert u S).erase v = insert u (S.erase v) := erase_insert_of_ne huv
        rcases lt_or_gt_of_ne huv with h | h
        · simp [hu, hv, huv, huv.symm, h1, sg_insert, sg_erase, h, h.not_gt]; ring
        · simp [hu, hv, huv, huv.symm, h1, sg_insert, sg_erase, h, h.not_gt]; ring
      · simp [hu, hv, huv.symm]

theorem par_sq : (par : Matrix (Finset Λ) (Finset Λ) ℂ) * par = 1 := by
  rw [par, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext S; rw [← mul_pow]; norm_num

omit [Fintype Λ] in
theorem par_star : (par : Matrix (Finset Λ) (Finset Λ) ℂ)ᴴ = par := by
  rw [par, diagonal_conjTranspose]; congr 1; ext S; simp

theorem par_fa (u : Λ) : par * fa u + fa u * par = 0 := by
  ext S T
  rw [Matrix.add_apply, par, diagonal_mul, mul_diagonal, fa, of_apply, Matrix.zero_apply]
  split_ifs with h
  · obtain ⟨h1, rfl⟩ := h
    rw [← card_erase_add_one h1, pow_succ]; ring
  · simp

theorem par_fc (u : Λ) : par * fc u + fc u * par = 0 := by
  have := congrArg conjTranspose (par_fa u)
  rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, par_star, fa_star, conjTranspose_zero, add_comm] at this
  exact this

/-- The two spin states of an electron. -/
inductive Spin | up | dn
  deriving DecidableEq

instance : Fintype Spin := ⟨{.up, .dn}, fun x => by cases x <;> simp⟩

theorem sum_spin {β : Type*} [AddCommMonoid β] (f : Spin → β) : ∑ s, f s = f .up + f .dn := by
  change ∑ s ∈ {Spin.up, Spin.dn}, f s = _
  rw [sum_pair (by decide)]

/-- The configurations of the electrons: the sites occupied by up and by down electrons. -/
abbrev Conf (Λ : Type) := Finset Λ × Finset Λ

/-- `c_{xσ}` annihilates an electron with spin `σ` at the site `x`. -/
def cE (x : Λ) : Spin → Matrix (Conf Λ) (Conf Λ) ℂ
  | .up => fa x ⊗ₖ 1
  | .dn => par ⊗ₖ fa x

/-- The canonical anticommutation relations for a family of matrices, `c*` the adjoint of `c`. -/
structure CAR {ι n : Type*} [Fintype n] [DecidableEq n] [DecidableEq ι] (c : ι → Matrix n n ℂ) : Prop where
  cc : ∀ i j, c i * c j + c j * c i = 0
  cd : ∀ i j, c i * (c j)ᴴ + (c j)ᴴ * c i = if i = j then 1 else 0

omit [Fintype Λ] in
theorem dE_up (x : Λ) : (cE x .up)ᴴ = fc x ⊗ₖ 1 := by rw [cE, conjTranspose_kronecker, fa_star, conjTranspose_one]

omit [Fintype Λ] in
theorem dE_dn (x : Λ) : (cE x .dn)ᴴ = par ⊗ₖ fc x := by rw [cE, conjTranspose_kronecker, fa_star, par_star]

theorem kron_anti {a b : Matrix (Finset Λ) (Finset Λ) ℂ} (h : a * par + par * a = 0) :
    (a ⊗ₖ (1 : Matrix (Finset Λ) (Finset Λ) ℂ)) * (par ⊗ₖ b) + (par ⊗ₖ b) * (a ⊗ₖ 1) = 0 := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, ← add_kronecker, h, zero_kronecker]

/-- **The canonical anticommutation relations of the electrons.** -/
theorem car : CAR (fun i : Λ × Spin => cE i.1 i.2) where
  cc := by
    rintro ⟨x, s⟩ ⟨y, t⟩
    cases s <;> cases t <;> dsimp only
    · rw [cE, cE, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, ← add_kronecker, fa_fa, zero_kronecker]
    · exact kron_anti (by rw [add_comm]; exact par_fa x)
    · rw [add_comm]; exact kron_anti (by rw [add_comm]; exact par_fa y)
    · rw [cE, cE, ← mul_kronecker_mul, ← mul_kronecker_mul, par_sq, ← kronecker_add, fa_fa, kronecker_zero]
  cd := by
    rintro ⟨x, s⟩ ⟨y, t⟩
    cases s <;> cases t <;> dsimp only
    · rw [dE_up, cE, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, ← add_kronecker, fa_fc]
      by_cases h : x = y <;> simp [h]
    · rw [dE_dn, cE, kron_anti (by rw [add_comm]; exact par_fa x)]; simp
    · rw [dE_up, cE, add_comm, kron_anti (by rw [add_comm]; exact par_fc y)]; simp
    · rw [dE_dn, cE, ← mul_kronecker_mul, ← mul_kronecker_mul, par_sq, ← kronecker_add, fa_fc]
      by_cases h : x = y <;> simp [h]

/-! ### Quadratic operators -/

section Quadratic
variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

/-- `∑ M_ij c*_i c_j`. -/
def dG (c : ι → Matrix n n ℂ) (M : Matrix ι ι ℂ) : Matrix n n ℂ := ∑ i, ∑ j, M i j • ((c i)ᴴ * c j)

omit [DecidableEq ι] [DecidableEq n] in
theorem dG_add (c : ι → Matrix n n ℂ) (M N : Matrix ι ι ℂ) : dG c (M + N) = dG c M + dG c N := by
  simp only [dG, Matrix.add_apply, add_smul, sum_add_distrib]

omit [DecidableEq ι] [DecidableEq n] in
theorem dG_smul (c : ι → Matrix n n ℂ) (r : ℂ) (M : Matrix ι ι ℂ) : dG c (r • M) = r • dG c M := by
  simp only [dG, Matrix.smul_apply, smul_eq_mul, mul_smul, smul_sum]

omit [DecidableEq ι] [DecidableEq n] in
theorem dG_sub (c : ι → Matrix n n ℂ) (M N : Matrix ι ι ℂ) : dG c (M - N) = dG c M - dG c N := by
  simp only [dG, Matrix.sub_apply, sub_smul, sum_sub_distrib]

omit [DecidableEq ι] [DecidableEq n] in
theorem dG_conjTranspose (c : ι → Matrix n n ℂ) (M : Matrix ι ι ℂ) : (dG c M)ᴴ = dG c Mᴴ := by
  simp only [dG, conjTranspose_sum, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_apply]
  rw [sum_comm]

omit [DecidableEq ι] [DecidableEq n] in
theorem dG_herm (c : ι → Matrix n n ℂ) {M : Matrix ι ι ℂ} (h : M.IsHermitian) : (dG c M).IsHermitian := by
  rw [IsHermitian, dG_conjTranspose, h.eq]

variable {c : ι → Matrix n n ℂ} (h : CAR c)

include h in
omit [Fintype ι] in
theorem CAR.dd (i j : ι) : (c i)ᴴ * (c j)ᴴ + (c j)ᴴ * (c i)ᴴ = 0 := by
  have := congrArg conjTranspose (h.cc j i)
  simpa [conjTranspose_add, conjTranspose_mul] using this

include h in
omit [Fintype ι] in
theorem CAR.quad_comm (i j k l : ι) : ((c i)ᴴ * c j) * ((c k)ᴴ * c l) - ((c k)ᴴ * c l) * ((c i)ᴴ * c j)
    = (if j = k then (c i)ᴴ * c l else 0) - (if l = i then (c k)ᴴ * c j else 0) := by
  have h1 : c j * (c k)ᴴ = (if j = k then 1 else 0) - (c k)ᴴ * c j := eq_sub_of_add_eq (h.cd j k)
  have h2 : c l * (c i)ᴴ = (if l = i then 1 else 0) - (c i)ᴴ * c l := eq_sub_of_add_eq (h.cd l i)
  have h3 : (c i)ᴴ * (c k)ᴴ = -((c k)ᴴ * (c i)ᴴ) := eq_neg_of_add_eq_zero_left (h.dd i k)
  have h4 : c j * c l = -(c l * c j) := eq_neg_of_add_eq_zero_left (h.cc j l)
  have e1 : ((c i)ᴴ * c j) * ((c k)ᴴ * c l) = (if j = k then (c i)ᴴ * c l else 0) - (c i)ᴴ * (c k)ᴴ * (c j * c l) := by
    rw [show ((c i)ᴴ * c j) * ((c k)ᴴ * c l) = (c i)ᴴ * (c j * (c k)ᴴ) * c l by simp only [Matrix.mul_assoc], h1]
    split_ifs <;> simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have e2 : ((c k)ᴴ * c l) * ((c i)ᴴ * c j) = (if l = i then (c k)ᴴ * c j else 0) - (c k)ᴴ * (c i)ᴴ * (c l * c j) := by
    rw [show ((c k)ᴴ * c l) * ((c i)ᴴ * c j) = (c k)ᴴ * (c l * (c i)ᴴ) * c j by simp only [Matrix.mul_assoc], h2]
    split_ifs <;> simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [e1, e2, h3, h4]
  simp

include h in
/-- **`[dG M, dG N] = dG (M N - N M)`.** -/
theorem dG_comm (M N : Matrix ι ι ℂ) : dG c M * dG c N - dG c N * dG c M = dG c (M * N - N * M) := by
  have d : ∀ M : Matrix ι ι ℂ, dG c M = ∑ p : ι × ι, M p.1 p.2 • ((c p.1)ᴴ * c p.2) := fun M => by rw [dG, Fintype.sum_prod_type]
  have e1 : dG c M * dG c N - dG c N * dG c M = ∑ p : ι × ι, ∑ q : ι × ι, (M p.1 p.2 * N q.1 q.2) •
      (((c p.1)ᴴ * c p.2) * ((c q.1)ᴴ * c q.2) - ((c q.1)ᴴ * c q.2) * ((c p.1)ᴴ * c p.2)) := by
    have d2 : dG c N * dG c M = ∑ p : ι × ι, ∑ q : ι × ι, (N q.1 q.2 • ((c q.1)ᴴ * c q.2)) * (M p.1 p.2 • ((c p.1)ᴴ * c p.2)) := by
      rw [d M, d N, sum_mul_sum]; exact sum_comm
    rw [d2, d M, d N, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (N q.1 q.2), ← smul_sub]
  rw [e1]
  simp only [h.quad_comm, smul_sub, sum_sub_distrib, smul_ite, smul_zero, Fintype.sum_prod_type]
  rw [dG_sub]
  congr 1
  · simp only [dG, Matrix.mul_apply, sum_smul]
    refine sum_congr rfl fun i _ => ?_
    calc _ = ∑ j, ∑ l, (M i j * N j l) • ((c i)ᴴ * c l) := by
          refine sum_congr rfl fun j _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun l _ => ?_
          rw [sum_ite_eq, if_pos (mem_univ _)]
      _ = _ := sum_comm
  · simp only [dG, Matrix.mul_apply, sum_smul]
    calc _ = ∑ i, ∑ j, ∑ k, (M i j * N k i) • ((c k)ᴴ * c j) := by
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
          rw [sum_ite_eq', if_pos (mem_univ _)]
      _ = ∑ i, ∑ k, ∑ j, (M i j * N k i) • ((c k)ᴴ * c j) := sum_congr rfl fun i _ => sum_comm
      _ = ∑ k, ∑ i, ∑ j, (M i j * N k i) • ((c k)ᴴ * c j) := sum_comm
      _ = _ := by
          refine sum_congr rfl fun k _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [mul_comm]

section Norm
open scoped Matrix.Norms.L2Operator

include h in
omit [Fintype ι] in
theorem CAR.norm_le (i : ι) : ‖c i‖ ≤ 1 := by
  have h1 : c i * c i = 0 := by
    have := h.cc i i; rw [← two_smul ℂ] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  have h2 : ((c i)ᴴ * c i) * ((c i)ᴴ * c i) = (c i)ᴴ * c i := by
    have h3 : c i * (c i)ᴴ = 1 - (c i)ᴴ * c i := eq_sub_of_add_eq (by have := h.cd i i; rwa [if_pos rfl] at this)
    rw [show ((c i)ᴴ * c i) * ((c i)ᴴ * c i) = (c i)ᴴ * (c i * (c i)ᴴ) * c i by simp only [Matrix.mul_assoc], h3, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_one, show (c i)ᴴ * ((c i)ᴴ * c i) * c i = (c i)ᴴ * ((c i)ᴴ * (c i * c i)) by simp only [Matrix.mul_assoc],
      h1]
    simp
  have h4 := l2_opNorm_conjTranspose_mul_self ((c i)ᴴ * c i)
  rw [conjTranspose_mul, conjTranspose_conjTranspose, h2, l2_opNorm_conjTranspose_mul_self] at h4
  have h5 := norm_nonneg (c i)
  by_contra hc
  push Not at hc
  have h6 : 1 < ‖c i‖ * ‖c i‖ := by nlinarith
  nlinarith

include h in
theorem norm_dG_le (M : Matrix ι ι ℂ) : ‖dG c M‖ ≤ ∑ i, ∑ j, ‖M i j‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_))
  rw [norm_smul]
  refine mul_le_of_le_one_right (norm_nonneg _) ((norm_mul_le _ _).trans ?_)
  rw [l2_opNorm_conjTranspose]
  exact mul_le_one₀ (h.norm_le i) (norm_nonneg _) (h.norm_le j)

end Norm

end Quadratic

end NoHallState
