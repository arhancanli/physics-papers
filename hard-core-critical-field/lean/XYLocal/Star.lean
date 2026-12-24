/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYLocal.Master

/-!
# The energy of a star: `2d` bonds with one common site have energy at most `(d(d+1))^{1/2}`

Schur's test in the occupation numbers: `|(Jφ)(m)|² ≤ (number of empty neighbours) Σ |φ|²`, and `k (2d+1-k) ≤ d(d+1)` for whole numbers `k`.
-/

open Matrix Finset
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace XYT
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

theorem sum_flip (y : Λ) (g : Cfg Λ → ℝ) :
    ∑ m : Cfg Λ, (if m y = true then 0 else g (Function.update m y true)) = ∑ m : Cfg Λ, if m y = true then g m else 0 := by
  have hi : Function.Involutive fun m : Cfg Λ => Function.update m y (!m y) := fun m => by simp
  rw [← Equiv.sum_comp hi.toPerm fun m => if m y = true then g m else 0]
  refine sum_congr rfl fun m _ => ?_
  show _ = if (Function.update m y (!m y)) y = true then g (Function.update m y (!m y)) else 0
  rw [Function.update_self]
  cases h : m y <;> simp

theorem nrm_J {I : Type} [Fintype I] [DecidableEq I] {y : I → Λ} (hy : Function.Injective y) {c : I → ℂ} (hc : ∀ i, Complex.normSq (c i) = 1)
    {d : ℕ} (hI : Fintype.card I = 2 * d) (φ : Cfg Λ → ℂ) : nrm ((∑ i, c i • S (y i)) *ᵥ φ) ≤ (d * (d + 1) : ℝ) * nrm φ := by
  let k : Cfg Λ → ℕ := fun m => (univ.filter fun i => m (y i) = true).card
  have hk : ∀ m, k m + (univ.filter fun i => ¬ m (y i) = true).card = 2 * d := fun m => by
    rw [← hI, ← card_univ]; exact card_filter_add_card_filter_not _
  have hk1 : ∀ (m : Cfg Λ) i, m (y i) ≠ true → k (Function.update m (y i) true) = k m + 1 := fun m i hm => by
    have : (univ.filter fun i' => Function.update m (y i) true (y i') = true) = insert i (univ.filter fun i' => m (y i') = true) := by
      ext i'
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      by_cases h : i' = i
      · subst h; simp
      · rw [Function.update_of_ne (fun e => h (hy e))]; simp [h]
    show (univ.filter fun i' => Function.update m (y i) true (y i') = true).card = _
    rw [this, card_insert_of_notMem (by simp [hm])]
  have h1 : ∀ m, Complex.normSq (((∑ i, c i • S (y i)) *ᵥ φ) m)
      ≤ ∑ i, if m (y i) = true then 0 else (2 * d + 1 - k (Function.update m (y i) true) : ℝ) * Complex.normSq (φ (Function.update m (y i) true)) := fun m => by
    have e : ((∑ i, c i • S (y i)) *ᵥ φ) m = ∑ i ∈ univ.filter (fun i => ¬ m (y i) = true), c i * φ (Function.update m (y i) true) := by
      rw [sum_mulVec, Finset.sum_apply, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      rw [smul_mulVec, Pi.smul_apply, S_act, smul_eq_mul]
      by_cases h : m (y i) = true
      · rw [if_pos h, if_neg (not_not.2 h), mul_zero]
      · rw [if_neg h, if_pos h]
    have e2 : ((univ.filter fun i => ¬ m (y i) = true).card : ℝ) = 2 * d - k m := by
      have := hk m
      rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast this
    have h2 := norm_sum_le (univ.filter fun i => ¬ m (y i) = true) fun i => c i * φ (Function.update m (y i) true)
    have h3 := sq_sum_le_card_mul_sum_sq (s := univ.filter fun i => ¬ m (y i) = true) (f := fun i => ‖c i * φ (Function.update m (y i) true)‖)
    rw [e2] at h3
    rw [e, Complex.normSq_eq_norm_sq]
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (h3.trans (le_of_eq ?_))
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : m (y i) = true
    · rw [if_neg (not_not.2 h), if_pos h]
    · rw [if_pos h, if_neg h, hk1 m i h, ← Complex.normSq_eq_norm_sq, Complex.normSq_mul, hc, one_mul]; push_cast; ring
  unfold nrm
  refine (sum_le_sum fun m _ => h1 m).trans ?_
  rw [sum_comm]
  simp only [sum_flip (y _) fun m => (2 * d + 1 - k m : ℝ) * Complex.normSq (φ m)]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
  show (k m : ℝ) * (2 * d + 1 - k m) ≤ d * (d + 1)
  have hz : (0 : ℤ) ≤ ((k m : ℤ) - d) * ((k m : ℤ) - d - 1) := by
    rcases le_or_gt (k m : ℤ) d with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hr : (0 : ℝ) ≤ ((k m : ℝ) - d) * ((k m : ℝ) - d - 1) := by exact_mod_cast hz
  nlinarith

/-- `2 Re ⟨u, v⟩ ≤ j |u|² + |v|²/j`. -/
theorem two_re_le {n : Type} [Fintype n] [DecidableEq n] (u v : n → ℂ) {j : ℝ} (hj : 0 < j) :
    2 * (br 1 u v).re ≤ j * (br 1 u u).re + j⁻¹ * (br 1 v v).re := by
  have h := br_nonneg (X := (1 : Matrix n n ℂ)) PosSemidef.one ((j : ℂ) • u - v)
  simp only [br_subL, br_subR, br_smulL, br_smulR, Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul] at h
  rw [br_re_symm isHermitian_one v u] at h
  have h2 : 0 ≤ j⁻¹ * (j * (j * (br 1 u u).re) - j * (br 1 u v).re - (j * (br 1 u v).re - (br 1 v v).re)) :=
    mul_nonneg (inv_pos.2 hj).le (by linarith)
  have h3 : j⁻¹ * (j * (j * (br 1 u u).re) - j * (br 1 u v).re - (j * (br 1 u v).re - (br 1 v v).re))
      = j * (br 1 u u).re - 2 * (br 1 u v).re + j⁻¹ * (br 1 v v).re := by field_simp; ring
  linarith

theorem nrm_br (φ : Cfg Λ → ℂ) : (br 1 φ φ).re = nrm φ := by
  show (ev φ 1).re = _
  rw [ev_one]; rfl

/-- **The star bound.** -/
theorem star_le {I : Type} [Fintype I] [DecidableEq I] {x : Λ} {y : I → Λ} (hy : Function.Injective y) (hx : ∀ i, y i ≠ x) {c : I → ℂ}
    (hc : ∀ i, Complex.normSq (c i) = 1) {d : ℕ} (hI : Fintype.card I = 2 * d) {ψ : Cfg Λ → ℂ} (hψ : nrm ψ = 1) :
    ∑ i, (ev ψ (bo (c i) x (y i))).re ≤ Real.sqrt (d * (d + 1)) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have : IsEmpty I := Fintype.card_eq_zero_iff.1 (by simpa using hI)
    simp
  have hj2 : (0 : ℝ) < d * (d + 1) := by positivity
  have hj := Real.sqrt_pos.2 hj2
  let J : Op Λ := ∑ i, c i • S (y i)
  have h1 : ∀ i, (ev ψ (bo (c i) x (y i))).re = 2 * (ev ψ (c i • ((S x)ᴴ * S (y i)))).re := fun i => by
    unfold bo
    rw [show conj (c i) • ((S (y i))ᴴ * S x) = (c i • ((S x)ᴴ * S (y i)))ᴴ by
      rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose]; rfl, ev_add, ev_conj, Complex.add_re, Complex.conj_re]; ring
  have h2 : ∑ i, (ev ψ (bo (c i) x (y i))).re = 2 * (ev ψ ((S x)ᴴ * J)).re := by
    simp only [h1, ← mul_sum, ← Complex.re_sum, ← ev_sum, J]
    rw [Finset.mul_sum]; congr 3; exact sum_congr rfl fun i _ => by rw [mul_smul_comm]
  have hcom : Commute (S x * (S x)ᴴ) J := by
    refine Commute.sum_right _ _ _ fun i _ => Commute.smul_right ?_ _
    exact (cSS x (y i)).mul_left (cSH (hx i)).symm
  have h3 : ev ψ ((S x)ᴴ * J) = br 1 (S x *ᵥ ψ) (J *ᵥ ((S x * (S x)ᴴ) *ᵥ ψ)) := by
    rw [mulVec_mulVec, br_mul, mul_one, ← hcom.eq, ← mul_assoc, ← mul_assoc, HSH]; rfl
  have h4 := two_re_le (S x *ᵥ ψ) (J *ᵥ ((S x * (S x)ᴴ) *ᵥ ψ)) hj
  have h5 : (br 1 (J *ᵥ ((S x * (S x)ᴴ) *ᵥ ψ)) (J *ᵥ ((S x * (S x)ᴴ) *ᵥ ψ))).re ≤ (d * (d + 1)) * nrm ((S x * (S x)ᴴ) *ᵥ ψ) := by
    rw [nrm_br]; exact nrm_J hy hc hI _
  have h6 : nrm (S x *ᵥ ψ) + nrm ((S x * (S x)ᴴ) *ᵥ ψ) = 1 := by
    rw [← nrm_br, ← nrm_br, br_mul, br_mul, mul_one, mul_one, ← Complex.add_re, ← br_addM]
    have e : (S x)ᴴ * S x + (S x * (S x)ᴴ)ᴴ * (S x * (S x)ᴴ) = 1 := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, ← mul_assoc, SSS, add_comm, S_anti]
    rw [e, nrm_br, hψ]
  rw [h2, h3]
  rw [nrm_br] at h4
  have h7 : (Real.sqrt (d * (d + 1)))⁻¹ * (d * (d + 1) * nrm ((S x * (S x)ᴴ) *ᵥ ψ)) = Real.sqrt (d * (d + 1)) * nrm ((S x * (S x)ᴴ) *ᵥ ψ) := by
    have := Real.mul_self_sqrt hj2.le
    field_simp
    rw [sq, this]
  have h8 := mul_le_mul_of_nonneg_left h5 (inv_pos.2 hj).le
  rw [h7] at h8
  have h9 : Real.sqrt (d * (d + 1)) * nrm (S x *ᵥ ψ) + Real.sqrt (d * (d + 1)) * nrm ((S x * (S x)ᴴ) *ᵥ ψ) = Real.sqrt (d * (d + 1)) := by
    rw [← mul_add, h6, mul_one]
  linarith
end XYT
