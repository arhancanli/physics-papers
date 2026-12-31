/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroConductivity.Holder

/-!
# Traces as sums over cyclic histories; Schur's test
-/

open Matrix Finset
open scoped ComplexOrder

namespace ZeroConductivity

variable {n : Type} [Fintype n] [DecidableEq n]

theorem trace_paths_open (Y : ℕ → Matrix n n ℂ) (k : ℕ) (X : Matrix n n ℂ) :
    trace (PN Y (k + 1) * X)
      = ∑ p : Fin (k + 1) → n, (∏ i : Fin k, Y i (p i.castSucc) (p i.succ)) * (Y k * X) (p (Fin.last k)) (p 0) := by
  induction k generalizing X with
  | zero =>
    rw [PN, PN, one_mul, trace, ← (Equiv.funUnique (Fin 1) n).symm.sum_comp]
    refine sum_congr rfl fun a _ => ?_
    simp
  | succ k ih =>
    rw [PN, mul_assoc, ih, ← (Fin.snocEquiv fun _ : Fin (k + 2) => n).sum_comp, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_apply, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [Fin.prod_univ_castSucc]
    have h0 : (Fin.snocEquiv fun _ : Fin (k + 2) => n) (c, p) = (Fin.snoc p c : Fin (k + 2) → n) := rfl
    have h1 : ∀ i : Fin (k + 1), (Fin.snoc p c : Fin (k + 2) → n) i.castSucc = p i := fun i => Fin.snoc_castSucc (α := fun _ => n) c p i
    have h2 : (Fin.snoc p c : Fin (k + 2) → n) (Fin.last (k + 1)) = c := Fin.snoc_last (α := fun _ => n) c p
    have h3 : (Fin.snoc p c : Fin (k + 2) → n) 0 = p 0 := h1 0
    have h4 : ∀ i : Fin k, (Fin.snoc p c : Fin (k + 2) → n) i.castSucc.succ = p i.succ := fun i => by
      rw [← Fin.castSucc_succ]; exact h1 i.succ
    rw [h0, h2, h3, Fin.succ_last, h2]
    simp only [h1, h4, Fin.val_castSucc, Fin.val_last]
    ring

/-- **The trace of a product is the sum over cyclic histories.** -/
theorem trace_paths (Y : ℕ → Matrix n n ℂ) (k : ℕ) :
    trace (PN Y (k + 1)) = ∑ p : ZMod (k + 1) → n, ∏ i : ZMod (k + 1), Y i.val (p i) (p (i + 1)) := by
  have h := trace_paths_open Y k 1
  rw [mul_one, mul_one] at h
  rw [h]
  change _ = ∑ p : Fin (k + 1) → n, ∏ i : Fin (k + 1), Y (i : ℕ) (p i) (p (i + 1))
  refine sum_congr rfl fun p _ => ?_
  rw [Fin.prod_univ_castSucc, Fin.val_last, Fin.last_add_one]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [Fin.val_castSucc, Fin.coeSucc_eq_succ]

/-- **Hölder's inequality for a sum over histories**: `N = 2^(m+1)`. -/
theorem holder_paths (m : ℕ) (Y : ZMod (2 ^ (m + 1)) → Matrix n n ℂ) :
    ‖∑ p : ZMod (2 ^ (m + 1)) → n, ∏ i, Y i (p i) (p (i + 1))‖ ^ 2 ^ (m + 1) ≤ ∏ i, Sm m (Y i) := by
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ (m + 1) = k + 1 := ⟨2 ^ (m + 1) - 1, (Nat.succ_pred_eq_of_pos (by positivity)).symm⟩
  have h := holder m fun i => Y (i : ℕ)
  have e : ∀ (M : ℕ) (hM : M = k + 1) (Z : ZMod M → Matrix n n ℂ), [Fintype (ZMod M)] →
      trace (PN (fun i => Z (i : ℕ)) M) = ∑ p : ZMod M → n, ∏ i, Z i (p i) (p (i + 1)) ∧
      ∏ i ∈ range M, Sm m (Z (i : ℕ)) = ∏ i, Sm m (Z i) := by
    rintro M rfl Z inst
    have hi : inst = ZMod.fintype (k + 1) := Subsingleton.elim _ _
    subst hi
    constructor
    · rw [trace_paths]
      refine sum_congr rfl fun p _ => prod_congr rfl fun i _ => ?_
      rw [ZMod.natCast_zmod_val]
    · rw [prod_range]
      change _ = ∏ i : Fin (k + 1), Sm m (Z i)
      refine prod_congr rfl fun i _ => ?_
      congr 2
      exact ZMod.natCast_zmod_val (n := k + 1) i
  obtain ⟨e1, e2⟩ := e _ hk Y
  rw [e1, e2] at h
  exact h

/-- **Schur's test.** -/
theorem schur {Y : Matrix n n ℂ} {R R' : ℝ} (hR : ∀ T, ∑ S, ‖Y S T‖ ≤ R) (hR' : ∀ S, ∑ T, ‖Y S T‖ ≤ R') (h0 : 0 ≤ R') :
    (((R' * R : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Yᴴ * Y).PosSemidef := by
  have hh : (((R' * R : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Yᴴ * Y).IsHermitian := by
    refine IsHermitian.sub ?_ (isHermitian_conjTranspose_mul_self Y)
    rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hh fun v => ?_
  have e1 : ∀ u : n → ℂ, star u ⬝ᵥ u = ((∑ S, ‖u S‖ ^ 2 : ℝ) : ℂ) := fun u => by
    rw [dotProduct, Complex.ofReal_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have e2 : star v ⬝ᵥ ((Yᴴ * Y) *ᵥ v) = star (Y *ᵥ v) ⬝ᵥ (Y *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, e2, e1, e1, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.zero_le_real, sub_nonneg]
  calc ∑ S, ‖(Y *ᵥ v) S‖ ^ 2 ≤ ∑ S, R' * ∑ T, ‖Y S T‖ * ‖v T‖ ^ 2 := by
        refine sum_le_sum fun S _ => ?_
        have h1 : ‖(Y *ᵥ v) S‖ ≤ ∑ T, Real.sqrt ‖Y S T‖ * (Real.sqrt ‖Y S T‖ * ‖v T‖) := by
          rw [mulVec, dotProduct]
          refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun T _ => ?_))
          rw [norm_mul, ← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
        refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
        simp only [mul_pow, Real.sq_sqrt (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right (hR' S) (sum_nonneg fun T _ => by positivity)
    _ = R' * ∑ T, (∑ S, ‖Y S T‖) * ‖v T‖ ^ 2 := by
        rw [← mul_sum, sum_comm]; simp only [sum_mul]
    _ ≤ R' * ∑ T, R * ‖v T‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun T _ => mul_le_mul_of_nonneg_right (hR T) (sq_nonneg _)) h0
    _ = _ := by rw [← mul_sum, mul_assoc]

end ZeroConductivity
