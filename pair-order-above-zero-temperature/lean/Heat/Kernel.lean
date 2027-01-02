import Heat.StatementA
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# The kernel of a bond on words

`I` is the finite set of letters of ONE group; a word of one group is a function `I → Bool` (a letter occurs or not). `tens β` is the product kernel with
the `2 × 2` matrix `β i` at the letter `i`. `ra φ = ∑_k φ_k (raise the letter k)`, `DD x` is the diagonal kernel `x^(number of letters)`.
`wt lam` is the weight `v` of a pair of words: `v = ∑_c π(c) (lam c)^(number of letters)`; it vanishes on odd words.
`bond0 = B v - v Bᵀ` with `B = ra φ ⊗ ra ψ`. `bond0_sq`: the exact form of `(B v - v Bᵀ) v⁻¹ (B v - v Bᵀ)` as a mean over `c` of product kernels.
-/

open Finset Matrix
open scoped Kronecker

namespace Heat

variable {I : Type} [Fintype I] [DecidableEq I]

/-- `2 × 2` matrices, rows and columns indexed by "the letter occurs". -/
abbrev M2 := Matrix Bool Bool ℝ
/-- `diag(1, x)`. -/
def dg (x : ℝ) : M2 := fun a b => if a = b then (if a = true then x else 1) else 0
/-- The raising matrix. -/
def uu : M2 := fun a b => if a = true ∧ b = false then 1 else 0
/-- `diag(1, 0)`. -/
def e0 : M2 := fun a b => if a = false ∧ b = false then 1 else 0
/-- `diag(0, 1)`. -/
def e1 : M2 := fun a b => if a = true ∧ b = true then 1 else 0

theorem uu_uu : uu * uu = 0 := by ext a b; cases a <;> cases b <;> simp [uu, Matrix.mul_apply]
theorem uu_dg (x : ℝ) : uu * dg x = uu := by ext a b; cases a <;> cases b <;> simp [uu, dg, Matrix.mul_apply]
theorem dg_uuT (x : ℝ) : dg x * uuᵀ = uuᵀ := by ext a b; cases a <;> cases b <;> simp [uu, dg, Matrix.mul_apply]
theorem dg_uu (x : ℝ) : dg x * uu = x • uu := by ext a b; cases a <;> cases b <;> simp [uu, dg, Matrix.mul_apply]
theorem uuT_uu : uuᵀ * uu = e0 := by ext a b; cases a <;> cases b <;> simp [uu, e0, Matrix.mul_apply]
theorem uu_uuT : uu * uuᵀ = e1 := by ext a b; cases a <;> cases b <;> simp [uu, e1, Matrix.mul_apply]
theorem dg_e0 (x : ℝ) : dg x * e0 = e0 := by ext a b; cases a <;> cases b <;> simp [e0, dg, Matrix.mul_apply]
theorem dg_T (x : ℝ) : (dg x)ᵀ = dg x := by ext a b; cases a <;> cases b <;> simp [dg]

/-- The words of one group. -/
abbrev Wd (I : Type) := I → Bool

/-- Product kernels. -/
def tens (β : I → M2) : Matrix (Wd I) (Wd I) ℝ := fun m n => ∏ i, β i (m i) (n i)

theorem tens_mul (β γ : I → M2) : tens β * tens γ = tens fun i => β i * γ i := by
  ext m n
  rw [Matrix.mul_apply]; unfold tens; simp only [← prod_mul_distrib, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem tens_T (β : I → M2) : (tens β)ᵀ = tens fun i => (β i)ᵀ := rfl

/-- The factor at one letter. -/
def at1 (k : I) (A : M2) (i : I) : M2 := if i = k then A else 1

/-- `∑_k φ_k (raise k)`. -/
noncomputable def ra (φ : I → ℝ) : Matrix (Wd I) (Wd I) ℝ := ∑ k, φ k • tens (at1 k uu)
/-- `x^(number of letters)`. -/
def DD (I : Type) [Fintype I] (x : ℝ) : Matrix (Wd I) (Wd I) ℝ := tens fun _ : I => dg x

theorem ra_T (φ : I → ℝ) : (ra φ)ᵀ = ∑ k, φ k • tens (at1 k uuᵀ) := by
  unfold ra; rw [transpose_sum]; refine sum_congr rfl fun k _ => ?_
  rw [transpose_smul, tens_T]; congr 2; funext i; unfold at1; split_ifs
  · rfl
  · exact transpose_one

/-- The factors of a word with special matrices at `k` and at `p`; zero if `k = p`. -/
def sh (x : ℝ) (A A' : M2) (k p i : I) : M2 := if i = k then (if i = p then 0 else A) else if i = p then A' else dg x
/-- The factors with one special matrix at `k`. -/
def sh1 (x : ℝ) (A : M2) (k i : I) : M2 := if i = k then A else dg x
/-- Two letters. -/
noncomputable def PK (φ : I → ℝ) (x : ℝ) (A A' : M2) : Matrix (Wd I) (Wd I) ℝ := ∑ k, ∑ p, (φ k * φ p) • tens (sh x A A' k p)
/-- Both letters at the same place. -/
noncomputable def ON (φ : I → ℝ) (x : ℝ) (C : M2) : Matrix (Wd I) (Wd I) ℝ := ∑ k, (φ k ^ 2) • tens (sh1 x C k)

theorem tens_zero {β : I → M2} (i : I) (h : β i = 0) : tens β = 0 := by
  ext m n; unfold tens; exact prod_eq_zero (mem_univ i) (by rw [h]; rfl)

/-- All four products have the form `∑_{k,p} φ_k φ_p (factor A at k, A' at p, C at k = p)`. -/
theorem collect (φ : I → ℝ) (x y : ℝ) (A A' C : M2) (β : I → I → I → M2)
    (h1 : ∀ k p i, i ≠ k → i ≠ p → β k p i = dg x) (h2 : ∀ k p, k ≠ p → β k p k = A) (h3 : ∀ k p, k ≠ p → β k p p = y • A')
    (h4 : ∀ k, β k k k = C) : ∑ k, ∑ p, (φ k * φ p) • tens (β k p) = y • PK φ x A A' + ON φ x C := by
  unfold PK ON
  rw [smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have e : (φ k ^ 2) • tens (sh1 x C k) = ∑ p, if p = k then (φ k ^ 2) • tens (sh1 x C k) else 0 := by simp
  rw [e, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p = k
  · subst hp
    have : tens (sh x A A' p p) = 0 := tens_zero p (by simp [sh])
    rw [this, if_pos rfl, smul_zero, smul_zero, zero_add, sq]
    congr 2; funext i; by_cases hi : i = p
    · subst hi; rw [h4]; simp [sh1]
    · rw [h1 _ _ _ hi hi]; simp [sh1, hi]
  · rw [if_neg hp, add_zero, smul_comm y, ← smul_comm]
    have : tens (β k p) = y • tens (sh x A A' k p) := by
      ext m n
      rw [Matrix.smul_apply, smul_eq_mul]; unfold tens
      rw [← mul_prod_erase univ _ (mem_univ p), ← mul_prod_erase univ (fun i => sh x A A' k p i (m i) (n i)) (mem_univ p), h3 k p (Ne.symm hp)]
      have hs : sh x A A' k p p = A' := by simp [sh, hp]
      rw [hs, Matrix.smul_apply, smul_eq_mul, mul_assoc]; congr 2
      refine prod_congr rfl fun i hi => ?_
      have hi' := ne_of_mem_erase hi
      by_cases hk : i = k
      · subst hk; rw [h2 _ _ hi']; simp [sh, hi']
      · rw [h1 _ _ _ hk hi']; simp [sh, hk, hi']
    rw [this, smul_comm]

theorem at1_self (k : I) (A : M2) : at1 k A k = A := if_pos rfl
theorem at1_ne {k i : I} (h : i ≠ k) (A : M2) : at1 k A i = 1 := if_neg h

theorem K1_eq (φ : I → ℝ) (x : ℝ) : ra φ * ra φ * DD I x = PK φ x uu uu := by
  have : ra φ * ra φ * DD I x = ∑ k, ∑ p, (φ k * φ p) • tens fun i => at1 k uu i * at1 p uu i * dg x := by
    unfold ra DD; simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, tens_mul, smul_smul]; rw [sum_comm]
    exact sum_congr rfl fun _ _ => by rw [smul_sum]; exact sum_congr rfl fun _ _ => by rw [smul_smul, mul_comm]
  rw [this, collect φ x 1 uu uu 0]
  · have : ON φ x 0 = 0 := by unfold ON; refine sum_eq_zero fun k _ => ?_; rw [tens_zero k (by simp [sh1]), smul_zero]
    rw [this, one_smul, add_zero]
  · intro k p i h1 h2; rw [at1_ne h1, at1_ne h2, one_mul, one_mul]
  · intro k p h; rw [at1_self, at1_ne h, mul_one, uu_dg]
  · intro k p h; rw [at1_self, at1_ne (Ne.symm h), one_mul, uu_dg, one_smul]
  · intro k; rw [at1_self, uu_uu, zero_mul]

theorem K2_eq (φ : I → ℝ) (x : ℝ) : DD I x * (ra φ)ᵀ * (ra φ)ᵀ = PK φ x uuᵀ uuᵀ := by
  have : DD I x * (ra φ)ᵀ * (ra φ)ᵀ = ∑ k, ∑ p, (φ k * φ p) • tens fun i => dg x * at1 k uuᵀ i * at1 p uuᵀ i := by
    rw [ra_T]; unfold DD; simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, tens_mul, smul_smul]; rw [sum_comm]
    exact sum_congr rfl fun _ _ => by rw [smul_sum]; exact sum_congr rfl fun _ _ => by rw [smul_smul, mul_comm]
  rw [this, collect φ x 1 uuᵀ uuᵀ 0]
  · have : ON φ x 0 = 0 := by unfold ON; refine sum_eq_zero fun k _ => ?_; rw [tens_zero k (by simp [sh1]), smul_zero]
    rw [this, one_smul, add_zero]
  · intro k p i h1 h2; rw [at1_ne h1, at1_ne h2, mul_one, mul_one]
  · intro k p h; rw [at1_self, at1_ne h, mul_one, dg_uuT]
  · intro k p h; rw [at1_self, at1_ne (Ne.symm h), mul_one, dg_uuT, one_smul]
  · intro k; rw [at1_self, mul_assoc, ← transpose_mul, uu_uu, transpose_zero, mul_zero]

theorem K3_eq (φ : I → ℝ) (x : ℝ) : ra φ * DD I x * (ra φ)ᵀ = PK φ x uu uuᵀ + ON φ x e1 := by
  have : ra φ * DD I x * (ra φ)ᵀ = ∑ k, ∑ p, (φ k * φ p) • tens fun i => at1 k uu i * dg x * at1 p uuᵀ i := by
    rw [ra_T]; unfold ra DD; simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, tens_mul, smul_smul]; rw [sum_comm]
    exact sum_congr rfl fun _ _ => by rw [smul_sum]; exact sum_congr rfl fun _ _ => by rw [smul_smul, mul_comm]
  rw [this, collect φ x 1 uu uuᵀ e1, one_smul]
  · intro k p i h1 h2; rw [at1_ne h1, at1_ne h2, one_mul, mul_one]
  · intro k p h; rw [at1_self, at1_ne h, mul_one, uu_dg]
  · intro k p h; rw [at1_self, at1_ne (Ne.symm h), one_mul, dg_uuT, one_smul]
  · intro k; rw [at1_self, at1_self, uu_dg, uu_uuT]

theorem K4_eq (φ : I → ℝ) (x : ℝ) : DD I x * (ra φ)ᵀ * ra φ = x • PK φ x uuᵀ uu + ON φ x e0 := by
  have : DD I x * (ra φ)ᵀ * ra φ = ∑ k, ∑ p, (φ k * φ p) • tens fun i => dg x * at1 k uuᵀ i * at1 p uu i := by
    rw [ra_T]; unfold ra DD; simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, tens_mul, smul_smul]; rw [sum_comm]
    exact sum_congr rfl fun _ _ => by rw [smul_sum]; exact sum_congr rfl fun _ _ => by rw [smul_smul, mul_comm]
  rw [this, collect φ x x uuᵀ uu e0]
  · intro k p i h1 h2; rw [at1_ne h1, at1_ne h2, mul_one, mul_one]
  · intro k p h; rw [at1_self, at1_ne h, mul_one, dg_uuT]
  · intro k p h; rw [at1_self, at1_ne (Ne.symm h), mul_one, dg_uu]
  · intro k; rw [at1_self, at1_self, mul_assoc, uuT_uu, dg_e0]

/-! ### Two groups and the weight -/

/-- The number of letters. -/
def len (m : Wd I) : ℕ := #(univ.filter fun i => m i = true)

theorem DD_apply (x : ℝ) (m n : Wd I) : DD I x m n = if m = n then x ^ len m else 0 := by
  unfold DD tens dg
  rw [Finset.prod_ite_zero]
  have : (∀ i ∈ (univ : Finset I), m i = n i) ↔ m = n := by simp [funext_iff]
  simp only [this]; congr 1
  rw [prod_ite, prod_const, prod_const_one, mul_one]; rfl

/-- `ra` raises the number of letters by one. -/
theorem ra_len (φ : I → ℝ) (m n : Wd I) (h : ra φ m n ≠ 0) : len m = len n + 1 := by
  unfold ra at h; rw [Matrix.sum_apply] at h
  obtain ⟨k, _, hk⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.smul_apply, smul_eq_mul] at hk
  have hk := right_ne_zero_of_mul hk
  unfold tens at hk; rw [prod_ne_zero_iff] at hk
  have h0 := hk k (mem_univ k)
  rw [at1_self] at h0
  have hkk : m k = true ∧ n k = false := by by_contra hc; exact h0 (if_neg hc)
  have hne : ∀ i, i ≠ k → m i = n i := fun i hi => by
    have := hk i (mem_univ i); rw [at1_ne hi] at this; by_contra hc; exact this (Matrix.one_apply_ne hc)
  unfold len
  have : univ.filter (fun i => m i = true) = insert k (univ.filter fun i => n i = true) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases hi : i = k
    · subst hi; simp [hkk.1]
    · simp [hi, hne i hi]
  rw [this, card_insert_of_notMem (by simp [hkk.2])]

/-- The weight of a pair of words. -/
noncomputable def wt (lam : ℝ) (m : Wd I × Wd I) : ℝ := ∑ a : SignType, signProb a * (lam * (a : ℝ)) ^ (len m.1 + len m.2)

theorem sum_sign (f : SignType → ℝ) : ∑ a, f a = f 0 + f (-1) + f 1 := by
  have : (univ : Finset SignType) = {0, -1, 1} := by decide
  rw [this, sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring

theorem wt_zero (lam : ℝ) {m : Wd I × Wd I} (h : len m.1 + len m.2 = 0) : wt lam m = 1 := by
  unfold wt; rw [h, sum_sign]; simp only [pow_zero, mul_one, signProb]; norm_num [show (1 : SignType) ≠ 0 by decide, show (-1 : SignType) ≠ 0 by decide]
theorem wt_odd (lam : ℝ) {m : Wd I × Wd I} (h : Odd (len m.1 + len m.2)) : wt lam m = 0 := by
  have h0 : len m.1 + len m.2 ≠ 0 := by rintro e; rw [e] at h; exact absurd h (by decide)
  unfold wt; rw [sum_sign]
  simp only [signProb, show (1 : SignType) ≠ 0 by decide, show (-1 : SignType) ≠ 0 by decide, if_false, if_true, SignType.coe_zero, SignType.coe_neg_one,
    SignType.coe_one, mul_zero, zero_pow h0, mul_one, mul_neg, h.neg_pow]; ring
theorem wt_even (lam : ℝ) {m : Wd I × Wd I} (h : Even (len m.1 + len m.2)) (h0 : len m.1 + len m.2 ≠ 0) :
    wt lam m = lam ^ (len m.1 + len m.2) / 2 := by
  unfold wt; rw [sum_sign]
  simp only [signProb, show (1 : SignType) ≠ 0 by decide, show (-1 : SignType) ≠ 0 by decide, if_false, if_true, SignType.coe_zero, SignType.coe_neg_one,
    SignType.coe_one, mul_zero, zero_pow h0, mul_one, mul_neg, h.neg_pow]; ring
theorem wt_nonneg {lam : ℝ} (hl : 0 < lam) (m : Wd I × Wd I) : 0 ≤ wt lam m := by
  rcases Nat.even_or_odd (len m.1 + len m.2) with h | h
  · by_cases h0 : len m.1 + len m.2 = 0
    · rw [wt_zero lam h0]; exact zero_le_one
    · rw [wt_even lam h h0]; positivity
  · rw [wt_odd lam h]
theorem wt_pos {lam : ℝ} (hl : 0 < lam) {m : Wd I × Wd I} (h : Even (len m.1 + len m.2)) : 0 < wt lam m := by
  by_cases h0 : len m.1 + len m.2 = 0
  · rw [wt_zero lam h0]; exact zero_lt_one
  · rw [wt_even lam h h0]; positivity

theorem wt_diag (lam : ℝ) : (diagonal (wt lam) : Matrix (Wd I × Wd I) (Wd I × Wd I) ℝ)
    = ∑ a : SignType, signProb a • (DD I (lam * a) ⊗ₖ DD I (lam * a)) := by
  ext m n
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply, DD_apply]
  by_cases h : m = n
  · subst h; rw [if_pos rfl]; unfold wt; simp [pow_add]
  · rw [if_neg h]; refine (sum_eq_zero fun a _ => ?_).symm
    by_cases h1 : m.1 = n.1
    · have h2 : m.2 ≠ n.2 := fun e => h (Prod.ext h1 e)
      simp [h2]
    · simp [h1]

/-- `B = ra φ ⊗ ra ψ`. -/
noncomputable def BB (φ ψ : I → ℝ) : Matrix (Wd I × Wd I) (Wd I × Wd I) ℝ := ra φ ⊗ₖ ra ψ

theorem BB_len {φ ψ : I → ℝ} {m n : Wd I × Wd I} (h : BB φ ψ m n ≠ 0) : len m.1 + len m.2 = len n.1 + len n.2 + 2 := by
  unfold BB at h; rw [kroneckerMap_apply] at h
  have h1 := ra_len φ _ _ (left_ne_zero_of_mul h)
  have h2 := ra_len ψ _ _ (right_ne_zero_of_mul h)
  omega

theorem len_zero {m : Wd I × Wd I} (h : len m.1 + len m.2 = 0) : m = (fun _ => false, fun _ => false) := by
  have h1 : len m.1 = 0 := by omega
  have h2 : len m.2 = 0 := by omega
  unfold len at h1 h2; rw [card_eq_zero, filter_eq_empty_iff] at h1 h2
  exact Prod.ext (funext fun i => by simpa using h1 (mem_univ i)) (funext fun i => by simpa using h2 (mem_univ i))

/-- `B v - v Bᵀ`. -/
noncomputable def bond0 (lam : ℝ) (φ ψ : I → ℝ) : Matrix (Wd I × Wd I) (Wd I × Wd I) ℝ :=
  BB φ ψ * diagonal (wt lam) - diagonal (wt lam) * (BB φ ψ)ᵀ

/-- `∑_a π(a) (B D_a - D_a Bᵀ)`. -/
theorem bond0_eq (lam : ℝ) (φ ψ : I → ℝ) : bond0 lam φ ψ = ∑ a : SignType, signProb a •
    ((ra φ * DD I (lam * a)) ⊗ₖ (ra ψ * DD I (lam * a)) - (DD I (lam * a) * (ra φ)ᵀ) ⊗ₖ (DD I (lam * a) * (ra ψ)ᵀ)) := by
  unfold bond0 BB
  rw [wt_diag, mul_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← mul_kronecker_mul, ← kroneckerMap_transpose, ← mul_kronecker_mul]

/-- The exact form of `(B v - v Bᵀ) v⁻¹ (B v - v Bᵀ)`. -/
theorem bond0_sq {lam : ℝ} (hl : 0 < lam) (φ ψ : I → ℝ) :
    bond0 lam φ ψ * diagonal (fun m => (wt lam m)⁻¹) * bond0 lam φ ψ = ∑ a : SignType, signProb a •
      (PK φ (lam * a) uu uu ⊗ₖ PK ψ (lam * a) uu uu + PK φ (lam * a) uuᵀ uuᵀ ⊗ₖ PK ψ (lam * a) uuᵀ uuᵀ
        - (PK φ (lam * a) uu uuᵀ + ON φ (lam * a) e1) ⊗ₖ (PK ψ (lam * a) uu uuᵀ + ON ψ (lam * a) e1)
        - ((1 + if a = 0 then 2 else 0) / lam ^ 2) •
          (((lam * a) • PK φ (lam * a) uuᵀ uu + ON φ (lam * a) e0) ⊗ₖ ((lam * a) • PK ψ (lam * a) uuᵀ uu + ON ψ (lam * a) e0))) := by
  set B := BB φ ψ with hB
  set v := wt (I := I) lam with hv
  set D : Matrix (Wd I × Wd I) (Wd I × Wd I) ℝ := diagonal v with hD
  set Di : Matrix (Wd I × Wd I) (Wd I × Wd I) ℝ := diagonal (fun m => (v m)⁻¹) with hDi
  have DT : Dᵀ = D := diagonal_transpose _
  have DiT : Diᵀ = Di := diagonal_transpose _
  have a1 : B * D * Di * (B * D) = B * B * D := by
    ext m n
    rw [mul_assoc B D Di, mul_assoc B B D, mul_assoc B (D * Di), hD, hDi, diagonal_mul_diagonal, Matrix.mul_apply, Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [diagonal_mul, mul_diagonal]; congr 1
    by_cases h : v k = 0
    · rw [h, zero_mul, zero_mul]
      by_cases hb : B k n = 0
      · rw [hb, zero_mul]
      · have h1 := BB_len hb
        rcases Nat.even_or_odd (len k.1 + len k.2) with h2 | h2
        · exact absurd h (wt_pos hl h2).ne'
        · have : Odd (len n.1 + len n.2) := by rw [h1] at h2; exact (Nat.odd_add.1 h2).2 (by decide)
          rw [hv, wt_odd lam this, mul_zero]
    · rw [mul_inv_cancel₀ h, one_mul]
  have a2 : D * Bᵀ * Di * (D * Bᵀ) = D * Bᵀ * Bᵀ := by
    have := congrArg transpose a1
    simp only [transpose_mul, DT, DiT, ← mul_assoc] at this
    simp only [← mul_assoc]; exact this
  have a3 : B * D * Di * (D * Bᵀ) = B * D * Bᵀ := by
    have : D * Di * D = D := by
      rw [hD, hDi, diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext k
      by_cases h : v k = 0
      · rw [h]; ring
      · field_simp
    calc _ = B * (D * Di * D) * Bᵀ := by simp only [mul_assoc]
      _ = _ := by rw [this]
  have a4 : D * Bᵀ * Di * (B * D) = ∑ a : SignType, (signProb a * ((1 + if a = 0 then 2 else 0) / lam ^ 2)) •
      (DD I (lam * a) ⊗ₖ DD I (lam * a) * Bᵀ * B) := by
    have h0 : ∑ a : SignType, (signProb a * ((1 + if a = 0 then 2 else 0) / lam ^ 2)) • (DD I (lam * a) ⊗ₖ DD I (lam * a) * Bᵀ * B)
        = (lam ^ 2)⁻¹ • ((D + DD I 0 ⊗ₖ DD I 0) * (Bᵀ * B)) := by
      rw [hD, hv, wt_diag, add_mul, sum_mul, smul_add, smul_sum, sum_sign', sum_sign']
      simp only [signProb, show (1 : SignType) ≠ 0 by decide, show (-1 : SignType) ≠ 0 by decide, if_false, if_true, SignType.coe_zero, mul_zero, add_zero,
        smul_mul_assoc, smul_smul, mul_assoc]
      module
    rw [h0]
    ext m n
    rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc (D + DD I 0 ⊗ₖ DD I 0) Bᵀ B, Matrix.mul_apply, Matrix.mul_apply, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have e1 : (D * Bᵀ * Di) m k = v m * B k m * (v k)⁻¹ := by rw [hDi, mul_diagonal, hD, diagonal_mul]; rfl
    have e2 : ((D + DD I 0 ⊗ₖ DD I 0) * Bᵀ) m k = (v m + if len m.1 + len m.2 = 0 then 1 else 0) * B k m := by
      have : (D + DD I 0 ⊗ₖ DD I 0) = diagonal fun m => v m + if len m.1 + len m.2 = 0 then 1 else 0 := by
        ext m n; rw [Matrix.add_apply, hD, Matrix.diagonal_apply, Matrix.diagonal_apply, kroneckerMap_apply, DD_apply, DD_apply]
        by_cases hmn : m = n
        · subst hmn; simp only [if_true]; congr 1
          rw [← pow_add]; by_cases h : len m.1 + len m.2 = 0
          · rw [h]; simp
          · rw [zero_pow h, if_neg h]
        · rw [if_neg hmn, if_neg hmn, zero_add]
          by_cases h1 : m.1 = n.1
          · have h2 : m.2 ≠ n.2 := fun e => hmn (Prod.ext h1 e)
            simp [h2]
          · simp [h1]
      rw [this, diagonal_mul]; rfl
    rw [e1, e2, hD, mul_diagonal]
    by_cases hm : B k m = 0
    · rw [hm]; ring
    by_cases hn : B k n = 0
    · rw [hn]; ring
    have l1 := BB_len hm
    have l2 := BB_len hn
    have l3 : len n.1 + len n.2 = len m.1 + len m.2 := by omega
    have hl0 := hl.ne'
    rcases Nat.even_or_odd (len m.1 + len m.2) with h | h
    · have hk : v k = lam ^ (len m.1 + len m.2) * lam ^ 2 / 2 := by
        rw [hv, wt_even lam (by rw [l1]; exact h.add (by decide)) (by omega), l1, pow_add]
      by_cases h0 : len m.1 + len m.2 = 0
      · have hvm : v m = 1 := wt_zero lam h0
        have hvn : v n = 1 := wt_zero lam (l3.trans h0)
        rw [hk, hvm, hvn, h0, if_pos rfl]; field_simp; ring
      · have hvm : v m = lam ^ (len m.1 + len m.2) / 2 := wt_even lam h h0
        have hvn : v n = lam ^ (len m.1 + len m.2) / 2 := by rw [← l3]; exact wt_even lam (by rw [l3]; exact h) (by rw [l3]; exact h0)
        rw [hk, hvm, hvn, if_neg h0]; field_simp; ring
    · have hvm : v m = 0 := wt_odd lam h
      have h0 : len m.1 + len m.2 ≠ 0 := by rintro e; rw [e] at h; exact absurd h (by decide)
      rw [hvm, if_neg h0]; ring
  have exp : bond0 lam φ ψ * Di * bond0 lam φ ψ = B * B * D + D * Bᵀ * Bᵀ - B * D * Bᵀ - D * Bᵀ * Di * (B * D) := by
    rw [← a1, ← a2, ← a3]; unfold bond0; rw [← hB, ← hv, ← hD]; noncomm_ring
  rw [exp, a4, hD, hv, wt_diag]
  simp only [mul_sum, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [smul_sub, smul_sub, smul_add, smul_smul, ← K1_eq, ← K1_eq, ← K2_eq, ← K2_eq, ← K3_eq, ← K3_eq, ← K4_eq, ← K4_eq, hB]
  unfold BB
  simp only [mul_smul_comm, smul_mul_assoc, ← kroneckerMap_transpose, ← mul_kronecker_mul]
where
  sum_sign' {E : Type} [AddCommGroup E] (f : SignType → E) : ∑ a, f a = f 0 + f (-1) + f 1 := by
    have : (univ : Finset SignType) = {0, -1, 1} := by decide
    rw [this, sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]

/-- On odd words `B v - v Bᵀ` vanishes. -/
theorem bond0_supp {lam : ℝ} (hl : 0 < lam) (φ ψ : I → ℝ) (m n : Wd I × Wd I) (h : wt lam m = 0 ∨ wt lam n = 0) : bond0 lam φ ψ m n = 0 := by
  have key : ∀ a b : Wd I × Wd I, wt lam a = 0 ∨ wt lam b = 0 → BB φ ψ a b * wt lam b = 0 := by
    intro a b hab
    by_cases hb : BB φ ψ a b = 0
    · rw [hb, zero_mul]
    · rcases hab with h | h
      · have h1 := BB_len hb
        rcases Nat.even_or_odd (len a.1 + len a.2) with h2 | h2
        · exact absurd h (wt_pos hl h2).ne'
        · have : Odd (len b.1 + len b.2) := by rw [h1] at h2; exact (Nat.odd_add.1 h2).2 (by decide)
          rw [wt_odd lam this, mul_zero]
      · rw [h, mul_zero]
  unfold bond0; rw [Matrix.sub_apply, mul_diagonal, diagonal_mul, Matrix.transpose_apply, key m n h, mul_comm, key n m h.symm, sub_zero]

theorem bond0_anti (lam : ℝ) (φ ψ : I → ℝ) : (bond0 lam φ ψ)ᵀ = -bond0 lam φ ψ := by
  unfold bond0; rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, neg_sub]

end Heat
