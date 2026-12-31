/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroConductivity.Pseudospin
import ZeroConductivity.Follow
import ZeroConductivity.Paths

/-!
# Entries of the hopping and of the pair operators between configurations

`Mv x y s S T`: the configuration `S` arises from `T` when an electron with spin `s` moves from `y` to `x`.  `Rs x y s S T`: it arises when
an electron with spin `s` is put at `x` and one with the other spin at `y`.  The entries of `∑_s c*_{xs} c_{ys}` and of `P` are `±1` for
such pairs and `0` else.
-/

open Matrix Finset
open scoped Kronecker

namespace ZeroConductivity

variable {Λ : Type} [LinearOrder Λ]

/-- One particle moves from `y` to `x`. -/
def mv (x y : Λ) (S T : Finset Λ) : Prop := x ∈ S ∧ y ∈ T ∧ S.erase x = T.erase y

/-- One particle is put at `x`. -/
def ins (x : Λ) (S T : Finset Λ) : Prop := x ∉ T ∧ S = insert x T

theorem mv.facts {x y : Λ} {S T : Finset Λ} (hxy : x ≠ y) (h : mv x y S T) :
    x ∈ S ∧ x ∉ T ∧ y ∉ S ∧ y ∈ T ∧ ∀ z, z ≠ x → z ≠ y → (z ∈ S ↔ z ∈ T) := by
  obtain ⟨h1, h2, h3⟩ := h
  have h4 : ∀ z, (z ≠ x ∧ z ∈ S) ↔ (z ≠ y ∧ z ∈ T) := fun z => by rw [← mem_erase, ← mem_erase, h3]
  refine ⟨h1, fun h => ((h4 x).2 ⟨hxy, h⟩).1 rfl, fun h => ((h4 y).1 ⟨hxy.symm, h⟩).1 rfl, h2, fun z a b => ?_⟩
  have := h4 z; tauto

theorem mv.left_unique {x y : Λ} {S S' T : Finset Λ} (h : mv x y S T) (h' : mv x y S' T) : S = S' := by
  rw [← insert_erase h.1, h.2.2, ← h'.2.2, insert_erase h'.1]

theorem mv.right_unique {x y : Λ} {S T T' : Finset Λ} (h : mv x y S T) (h' : mv x y S T') : T = T' := by
  rw [← insert_erase h.2.1, ← h.2.2, h'.2.2, insert_erase h'.2.1]

theorem ins.facts {x : Λ} {S T : Finset Λ} (h : ins x S T) : x ∈ S ∧ x ∉ T ∧ ∀ z, z ≠ x → (z ∈ S ↔ z ∈ T) := by
  obtain ⟨h1, rfl⟩ := h
  exact ⟨mem_insert_self _ _, h1, fun z hz => by simp [hz]⟩

theorem ins.left_unique {x : Λ} {S S' T : Finset Λ} (h : ins x S T) (h' : ins x S' T) : S = S' := h.2.trans h'.2.symm

theorem ins.right_unique {x : Λ} {S T T' : Finset Λ} (h : ins x S T) (h' : ins x S T') : T = T' := by
  rw [← erase_insert h.1, ← h.2, h'.2, erase_insert h'.1]

/-- The charge `n_z - 1` of the site `z`. -/
def qc (S : Conf Λ) (z : Λ) : ℤ := (if z ∈ S.1 then 1 else 0) + (if z ∈ S.2 then 1 else 0) - 1

theorem qc_range (S : Conf Λ) (z : Λ) : -1 ≤ qc S z ∧ qc S z ≤ 1 := by unfold qc; split_ifs <;> omega

/-- An electron with spin `s` moves from `y` to `x`. -/
def Mv (x y : Λ) : Spin → Conf Λ → Conf Λ → Prop
  | .up, S, T => mv x y S.1 T.1 ∧ S.2 = T.2
  | .dn, S, T => S.1 = T.1 ∧ mv x y S.2 T.2

/-- An electron with spin `s` is put at `x`, one with the other spin at `y`. -/
def Rs (x y : Λ) : Spin → Conf Λ → Conf Λ → Prop
  | .up, S, T => ins x S.1 T.1 ∧ ins y S.2 T.2
  | .dn, S, T => ins y S.1 T.1 ∧ ins x S.2 T.2

theorem Mv.charge {x y : Λ} {s : Spin} {S T : Conf Λ} (hxy : x ≠ y) (h : Mv x y s S T) :
    qc S x = qc T x + 1 ∧ qc T y = qc S y + 1 ∧ ∀ z, z ≠ x → z ≠ y → qc S z = qc T z := by
  cases s
  · obtain ⟨h1, h2⟩ := h
    obtain ⟨a, b, c, d, e⟩ := h1.facts hxy
    refine ⟨?_, ?_, fun z hx hy => ?_⟩
    · simp only [qc, a, b, h2, if_true, if_false]; omega
    · simp only [qc, c, d, h2, if_true, if_false]; omega
    · simp only [qc, e z hx hy, h2]
  · obtain ⟨h2, h1⟩ := h
    obtain ⟨a, b, c, d, e⟩ := h1.facts hxy
    refine ⟨?_, ?_, fun z hx hy => ?_⟩
    · simp only [qc, a, b, h2, if_true, if_false]; omega
    · simp only [qc, c, d, h2, if_true, if_false]; omega
    · simp only [qc, e z hx hy, h2]

theorem Rs.charge {x y : Λ} {s : Spin} {S T : Conf Λ} (hxy : x ≠ y) (h : Rs x y s S T) :
    qc S x = qc T x + 1 ∧ qc S y = qc T y + 1 ∧ ∀ z, z ≠ x → z ≠ y → qc S z = qc T z := by
  cases s
  · obtain ⟨h1, h2⟩ := h
    obtain ⟨a, b, c⟩ := h1.facts
    obtain ⟨a', b', c'⟩ := h2.facts
    refine ⟨?_, ?_, fun z hx hy => ?_⟩
    · simp only [qc, a, b, c' x hxy, if_true, if_false]; omega
    · simp only [qc, a', b', c y hxy.symm, if_true, if_false]; omega
    · simp only [qc, c z hx, c' z hy]
  · obtain ⟨h1, h2⟩ := h
    obtain ⟨a, b, c⟩ := h1.facts
    obtain ⟨a', b', c'⟩ := h2.facts
    refine ⟨?_, ?_, fun z hx hy => ?_⟩
    · simp only [qc, a', b', c x hxy, if_true, if_false]; omega
    · simp only [qc, a, b, c' y hxy.symm, if_true, if_false]; omega
    · simp only [qc, c z hy, c' z hx]

theorem Mv.left_unique {x y : Λ} {s : Spin} {S S' T : Conf Λ} (h : Mv x y s S T) (h' : Mv x y s S' T) : S = S' := by
  cases s
  · exact Prod.ext (h.1.left_unique h'.1) (h.2.trans h'.2.symm)
  · exact Prod.ext (h.1.trans h'.1.symm) (h.2.left_unique h'.2)

theorem Mv.right_unique {x y : Λ} {s : Spin} {S T T' : Conf Λ} (h : Mv x y s S T) (h' : Mv x y s S T') : T = T' := by
  cases s
  · exact Prod.ext (h.1.right_unique h'.1) (h.2.symm.trans h'.2)
  · exact Prod.ext (h.1.symm.trans h'.1) (h.2.right_unique h'.2)

theorem Rs.left_unique {x y : Λ} {s : Spin} {S S' T : Conf Λ} (h : Rs x y s S T) (h' : Rs x y s S' T) : S = S' := by
  cases s <;> exact Prod.ext (h.1.left_unique h'.1) (h.2.left_unique h'.2)

theorem Rs.right_unique {x y : Λ} {s : Spin} {S T T' : Conf Λ} (h : Rs x y s S T) (h' : Rs x y s S T') : T = T' := by
  cases s <;> exact Prod.ext (h.1.right_unique h'.1) (h.2.right_unique h'.2)

theorem sum_spin {β : Type*} [AddCommMonoid β] (f : Spin → β) : ∑ s, f s = f .up + f .dn := by
  rw [show (univ : Finset Spin) = {.up, .dn} from rfl, sum_pair (by decide)]

theorem sg_norm (u : Λ) (S : Finset Λ) : ‖sg u S‖ = 1 := by unfold sg; rw [norm_pow, norm_neg, norm_one, one_pow]

variable [Fintype Λ]

open Classical in
theorem fcfa_norm (x y : Λ) (S T : Finset Λ) : ‖(fc x * fa y) S T‖ = if mv x y S T then 1 else 0 := by
  rw [fc_mul]
  by_cases h1 : x ∈ S
  · rw [if_pos h1, norm_mul, sg_norm, one_mul, fa, of_apply]
    by_cases h2 : y ∈ T ∧ S.erase x = T.erase y
    · rw [if_pos h2, sg_norm, if_pos ⟨h1, h2⟩]
    · rw [if_neg h2, norm_zero, if_neg (fun h => h2 h.2)]
  · rw [if_neg h1, norm_zero, if_neg (fun h => h1 h.1)]

open Classical in
omit [Fintype Λ] in
theorem fc_norm (x : Λ) (S T : Finset Λ) : ‖fc x S T‖ = if ins x S T then 1 else 0 := by
  rw [fc, of_apply]
  by_cases h : ins x S T
  · rw [if_pos (show x ∉ T ∧ S = insert x T from h), if_pos h, sg_norm]
  · rw [if_neg (show ¬(x ∉ T ∧ S = insert x T) from h), if_neg h, norm_zero]

theorem hop_eq (x y : Λ) : hop cE dE x y = (fc x * fa y) ⊗ₖ 1 + 1 ⊗ₖ (fc x * fa y) := by
  rw [hop, dE_up, dE_dn, cE, cE, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, par_sq]

open Classical in
theorem hop_norm (x y : Λ) (S T : Conf Λ) : ‖hop cE dE x y S T‖ ≤ ∑ s : Spin, if Mv x y s S T then (1 : ℝ) else 0 := by
  rw [hop_eq, Matrix.add_apply, kronecker_apply, kronecker_apply, sum_spin]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, fcfa_norm, one_apply]
    by_cases h1 : mv x y S.1 T.1 <;> by_cases h2 : S.2 = T.2 <;> simp [Mv, h1, h2]
  · rw [norm_mul, fcfa_norm, one_apply]
    by_cases h1 : S.1 = T.1 <;> by_cases h2 : mv x y S.2 T.2 <;> simp [Mv, h1, h2]

theorem pr_eq (x y : Λ) : pr dE x y = (fc x * par) ⊗ₖ fc y - (par * fc y) ⊗ₖ fc x := by
  rw [pr, dE_up, dE_dn, dE_up, dE_dn, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one]

open Classical in
theorem pr_norm (x y : Λ) (S T : Conf Λ) : ‖pr dE x y S T‖ ≤ ∑ s : Spin, if Rs x y s S T then (1 : ℝ) else 0 := by
  have hp : ∀ R : Finset Λ, ‖((-1 : ℂ)) ^ R.card‖ = 1 := fun R => by rw [norm_pow, norm_neg, norm_one, one_pow]
  rw [pr_eq, Matrix.sub_apply, kronecker_apply, kronecker_apply, sum_spin, par, mul_diagonal, diagonal_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_mul, hp, mul_one, fc_norm, fc_norm]
    by_cases h1 : ins x S.1 T.1 <;> by_cases h2 : ins y S.2 T.2 <;> simp [Rs, h1, h2]
  · rw [norm_mul, norm_mul, hp, one_mul, fc_norm, fc_norm]
    by_cases h1 : ins y S.1 T.1 <;> by_cases h2 : ins x S.2 T.2 <;> simp [Rs, h1, h2]

omit [Fintype Λ] in
theorem pr_star [Fintype Λ] (x y : Λ) : (pr (dE (Λ := Λ)) x y)ᴴ = prs cE x y := by
  simp only [pr, prs, conjTranspose_sub, conjTranspose_mul, dE, conjTranspose_conjTranspose]

open Classical in
theorem prs_norm (x y : Λ) (S T : Conf Λ) : ‖prs cE x y S T‖ ≤ ∑ s : Spin, if Rs x y s T S then (1 : ℝ) else 0 := by
  rw [← pr_star, conjTranspose_apply, norm_star]; exact pr_norm x y T S

/-- `∑_{x,y} K_{xy} ∑_s c*_{xs} c_{ys}`; for symmetric `K` this is minus the hopping part of the Hamiltonian. -/
noncomputable def Kin (K : Λ → Λ → ℝ) : Matrix (Conf Λ) (Conf Λ) ℂ := ∑ x, ∑ y, ((K x y : ℝ) : ℂ) • hop cE dE x y

theorem hop_ne {x y : Λ} {S T : Conf Λ} (h : hop cE dE x y S T ≠ 0) : ∃ s, Mv x y s S T := by
  classical
  by_contra hc
  have h1 := hop_norm x y S T
  rw [sum_eq_zero (fun s _ => if_neg (fun hs => hc ⟨s, hs⟩))] at h1
  exact h (norm_le_zero_iff.1 h1)

theorem Kin_apply (K : Λ → Λ → ℝ) (S T : Conf Λ) : Kin K S T = ∑ x, ∑ y, ((K x y : ℝ) : ℂ) * hop cE dE x y S T := by
  simp only [Kin, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

theorem Kin_ne {K : Λ → Λ → ℝ} (hK : ∀ x, K x x = 0) {S T : Conf Λ} (h : Kin K S T ≠ 0) :
    ∃ x y s, x ≠ y ∧ K x y ≠ 0 ∧ Mv x y s S T := by
  rw [Kin_apply] at h
  obtain ⟨x, _, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨y, _, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
  have h3 : K x y ≠ 0 := fun e => h2 (by rw [e]; simp)
  obtain ⟨s, hs⟩ := hop_ne (right_ne_zero_of_mul h2)
  exact ⟨x, y, s, fun e => h3 (by rw [← e]; exact hK x), h3, hs⟩

open Classical in
/-- If the charge falls at `z` and rises at `y` only the hop from `z` to `y` contributes. -/
theorem Kin_norm {K : Λ → Λ → ℝ} (hK : ∀ x, K x x = 0) {S T : Conf Λ} {y z : Λ} (hy : qc S y = qc T y + 1)
    (hz : qc T z = qc S z + 1) : ‖Kin K S T‖ ≤ |K y z| * ∑ s : Spin, if Mv y z s S T then (1 : ℝ) else 0 := by
  have key : ∀ x' y', ((K x' y' : ℝ) : ℂ) * hop cE dE x' y' S T ≠ 0 → x' = y ∧ y' = z := by
    intro x' y' h2
    have h3 : K x' y' ≠ 0 := fun e => h2 (by rw [e]; simp)
    obtain ⟨s, hs⟩ := hop_ne (right_ne_zero_of_mul h2)
    have hxy : x' ≠ y' := fun e => h3 (by rw [← e]; exact hK x')
    obtain ⟨a, b, c⟩ := hs.charge hxy
    constructor
    · by_contra e
      by_cases e' : y = y'
      · subst e'; omega
      · have := c y (Ne.symm e) e'; omega
    · by_contra e
      by_cases e' : z = x'
      · subst e'; omega
      · have := c z e' (Ne.symm e); omega
  rw [Kin_apply, sum_eq_single y, sum_eq_single z, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  · exact mul_le_mul_of_nonneg_left (hop_norm y z S T) (abs_nonneg _)
  · intro y' _ hy'; by_contra h; exact hy' (key _ _ h).2
  · simp
  · intro x' _ hx'; refine sum_eq_zero fun y' _ => ?_; by_contra h; exact hx' (key _ _ h).1
  · simp

/-- The number of sites with a charge. -/
def nch (S : Conf Λ) : ℕ := (univ.filter fun z => qc S z ≠ 0).card

/-- The number of charges that reach a border and the number of those that leave it are together at most the number of charges on both
sides. -/
theorem ports_le (S T : Conf Λ) (P O : Finset (Λ × Bool)) (hP : ∀ p ∈ P, pres qc S T p.1 p.2)
    (hO : ∀ p ∈ O, pres qc T S p.1 p.2) : P.card + O.card ≤ nch S + nch T := by
  classical
  have key : ∀ (S T : Conf Λ) (P : Finset (Λ × Bool)), (∀ p ∈ P, pres qc S T p.1 p.2) →
      P.card ≤ (univ.filter fun z => qc T z = 1).card + (univ.filter fun z => qc S z = -1).card := by
    intro S T P hP
    have h1 : P ⊆ (univ.filter fun z => qc T z = 1).image (fun z => (z, true)) ∪ (univ.filter fun z => qc S z = -1).image (fun z => (z, false)) := by
      rintro ⟨z, s⟩ hp
      have h2 := hP _ hp
      cases s
      · exact mem_union_right _ (mem_image.2 ⟨z, mem_filter.2 ⟨mem_univ _, h2⟩, rfl⟩)
      · exact mem_union_left _ (mem_image.2 ⟨z, mem_filter.2 ⟨mem_univ _, h2⟩, rfl⟩)
    exact (card_le_card h1).trans ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))
  have cnt : ∀ S : Conf Λ, (univ.filter fun z => qc S z = 1).card + (univ.filter fun z => qc S z = -1).card ≤ nch S := by
    intro S
    rw [← card_union_of_disjoint]
    · refine card_le_card fun z hz => mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases mem_union.1 hz with h | h <;> have := (mem_filter.1 h).2 <;> omega
    · rw [disjoint_filter]; intro z _ h1 h2; omega
  have a := key S T P hP
  have b := key T S O hO
  have c := cnt S
  have d := cnt T
  omega

end ZeroConductivity
