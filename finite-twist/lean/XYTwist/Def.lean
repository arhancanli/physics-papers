/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Spin-1/2 matrices on a finite set of sites, and a reflection inequality for matrices

* `S x`: the lowering matrix `S⁻_x = a_x` in the basis of the occupation numbers `n : Λ → {0,1}`.
* `ev ψ X = ⟨ψ, X ψ⟩`, `nrm ψ = ⟨ψ, ψ⟩`.
* `polar`: for every square matrix `Ψ` there are Hermitian `L`, `R` with `L² = ΨΨᴴ`, `R² = ΨᴴΨ` and `[[L, Ψ], [Ψᴴ, R]] ≥ 0`.
* `rp`: `2 Re Tr(Ψᴴ C Ψ Eᴴ) ≤ Re Tr(L C L Cᴴ) + Re Tr(R E R Eᴴ)`.  This replaces the trace inequality and the Trotter formula at `T = 0`.
-/

open Matrix Finset
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace XYT

/-- The configurations `n : Λ → {0,1}`. -/
abbrev Cfg (Λ : Type) := Λ → Bool
/-- Matrices in the basis of the configurations. -/
abbrev Op (Λ : Type) := Matrix (Cfg Λ) (Cfg Λ) ℂ

section defs
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- `⟨m| a_x |n⟩ = 1` if `n_x = 1` and `m` is `n` with `n_x` replaced by `0`; otherwise `0`.  This is `S⁻_x`; `S⁺_x` is `(S x)ᴴ`. -/
def S (x : Λ) : Op Λ := Matrix.of fun m n => if n x = true ∧ m = Function.update n x false then 1 else 0

/-- `⟨ψ, X ψ⟩`. -/
def ev (ψ : Cfg Λ → ℂ) (X : Op Λ) : ℂ := star ψ ⬝ᵥ (X *ᵥ ψ)
/-- `⟨ψ, ψ⟩`. -/
def nrm (ψ : Cfg Λ → ℂ) : ℝ := ∑ m, Complex.normSq (ψ m)

theorem S_act (x : Λ) (f : Cfg Λ → ℂ) (m : Cfg Λ) : (S x *ᵥ f) m = if m x = true then 0 else f (Function.update m x true) := by
  simp only [mulVec, dotProduct, S, of_apply]
  by_cases h : m x = true
  · rw [if_pos h]
    refine sum_eq_zero fun n _ => ?_
    rw [if_neg, zero_mul]
    rintro ⟨-, h2⟩
    rw [h2, Function.update_self] at h; exact absurd h (by decide)
  · rw [if_neg h, sum_eq_single (Function.update m x true)]
    · rw [if_pos, one_mul]
      refine ⟨Function.update_self .., ?_⟩
      rw [Function.update_idem, ← Bool.eq_false_iff.mpr h, Function.update_eq_self]
    · intro n _ hn
      rw [if_neg, zero_mul]
      rintro ⟨h1, h2⟩
      apply hn
      rw [h2, Function.update_idem, ← h1, Function.update_eq_self]
    · simp

theorem SH_act (x : Λ) (f : Cfg Λ → ℂ) (m : Cfg Λ) : ((S x)ᴴ *ᵥ f) m = if m x = true then f (Function.update m x false) else 0 := by
  simp only [mulVec, dotProduct, S, conjTranspose_apply, of_apply]
  by_cases h : m x = true
  · rw [if_pos h, sum_eq_single (Function.update m x false)]
    · simp [h]
    · intro n _ hn; simp [h, hn]
    · simp
  · rw [if_neg h]
    exact sum_eq_zero fun n _ => by simp [h]

theorem mul_S {k : Type} (Ψ : Matrix k (Cfg Λ) ℂ) (x : Λ) (u : k) (v : Cfg Λ) :
    (Ψ * S x) u v = if v x = true then Ψ u (Function.update v x false) else 0 := by
  rw [mul_apply]
  by_cases h : v x = true
  · rw [if_pos h, sum_eq_single (Function.update v x false)]
    · simp [S, h]
    · intro n _ hn; simp [S, hn]
    · simp
  · rw [if_neg h]
    exact sum_eq_zero fun n _ => by simp [S, h]

theorem ext_vec {A B : Op Λ} (h : ∀ f, A *ᵥ f = B *ᵥ f) : A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa using this

theorem S_sq (x : Λ) : S x * S x = 0 := ext_vec fun f => funext fun m => by
  rw [← mulVec_mulVec, S_act, zero_mulVec]
  split_ifs with h
  · rfl
  · rw [S_act, if_pos (Function.update_self ..)]; rfl
/-- `a a* + a* a = 1`: at most one particle on every site. -/
theorem S_anti (x : Λ) : S x * (S x)ᴴ + (S x)ᴴ * S x = 1 := ext_vec fun f => funext fun m => by
  rw [add_mulVec, Pi.add_apply, ← mulVec_mulVec, ← mulVec_mulVec, S_act, SH_act, SH_act, one_mulVec]
  by_cases h : m x = true
  · rw [if_pos h, if_pos h, S_act, Function.update_self, if_neg (by decide), Function.update_idem, ← h, Function.update_eq_self, zero_add]
  · rw [if_neg h, if_neg h, Function.update_self, if_pos rfl, Function.update_idem, ← Bool.eq_false_iff.mpr h, Function.update_eq_self, add_zero]
theorem S_comm {x y : Λ} (h : x ≠ y) : S x * S y = S y * S x := ext_vec fun f => funext fun m => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, S_act, S_act, S_act, S_act, Function.update_of_ne h.symm, Function.update_of_ne h, Function.update_comm h]
  split_ifs <;> rfl
theorem S_comm' {x y : Λ} (h : x ≠ y) : S x * (S y)ᴴ = (S y)ᴴ * S x := ext_vec fun f => funext fun m => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, S_act, SH_act, SH_act, S_act, Function.update_of_ne h.symm, Function.update_of_ne h, Function.update_comm h]
  split_ifs <;> rfl

theorem ev_conj (ψ : Cfg Λ → ℂ) (X : Op Λ) : ev ψ Xᴴ = conj (ev ψ X) := by
  unfold ev
  rw [starRingEnd_apply, ← star_dotProduct_star, star_star, star_mulVec, dotProduct_mulVec, dotProduct_comm]
theorem ev_add (ψ : Cfg Λ → ℂ) (X Y : Op Λ) : ev ψ (X + Y) = ev ψ X + ev ψ Y := by simp [ev, add_mulVec]
theorem ev_sub (ψ : Cfg Λ → ℂ) (X Y : Op Λ) : ev ψ (X - Y) = ev ψ X - ev ψ Y := by simp [ev, sub_mulVec]
theorem ev_neg (ψ : Cfg Λ → ℂ) (X : Op Λ) : ev ψ (-X) = - ev ψ X := by simp [ev, neg_mulVec]
theorem ev_smul (ψ : Cfg Λ → ℂ) (c : ℂ) (X : Op Λ) : ev ψ (c • X) = c * ev ψ X := by simp [ev, smul_mulVec]
theorem ev_sum {ι : Type} (s : Finset ι) (ψ : Cfg Λ → ℂ) (X : ι → Op Λ) : ev ψ (∑ i ∈ s, X i) = ∑ i ∈ s, ev ψ (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ev]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ev_add, ih]
theorem ev_one (ψ : Cfg Λ → ℂ) : ev ψ 1 = (nrm ψ : ℂ) := by
  simp only [ev, one_mulVec, nrm, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  exact sum_congr rfl fun m _ => by rw [Complex.normSq_eq_conj_mul_self]; rfl
theorem nrm_nonneg (ψ : Cfg Λ → ℂ) : 0 ≤ nrm ψ := sum_nonneg fun _ _ => Complex.normSq_nonneg _
theorem nrm_pos {ψ : Cfg Λ → ℂ} (h : ψ ≠ 0) : 0 < nrm ψ := by
  obtain ⟨m, hm⟩ := Function.ne_iff.1 h
  exact sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨m, mem_univ _, Complex.normSq_pos.2 hm⟩
end defs

/-! ### The reflection inequality -/
section refl
variable {n : Type} [Fintype n] [DecidableEq n]

theorem psd_diag {L R : Matrix n n ℂ} (hL : L.PosSemidef) (hR : R.PosSemidef) : (fromBlocks L 0 0 R).PosSemidef := by
  have e1 : CFC.sqrt L * CFC.sqrt L = L := CFC.sqrt_mul_sqrt_self _ hL.nonneg
  have e2 : CFC.sqrt R * CFC.sqrt R = R := CFC.sqrt_mul_sqrt_self _ hR.nonneg
  have h1 : (CFC.sqrt L)ᴴ = CFC.sqrt L := (CFC.sqrt_nonneg L).posSemidef.1
  have h2 : (CFC.sqrt R)ᴴ = CFC.sqrt R := (CFC.sqrt_nonneg R).posSemidef.1
  have := posSemidef_conjTranspose_mul_self (fromBlocks (CFC.sqrt L) 0 0 (CFC.sqrt R))
  simpa only [fromBlocks_conjTranspose, h1, h2, fromBlocks_multiply, e1, e2, conjTranspose_zero, mul_zero, zero_mul, add_zero,
    zero_add] using this

theorem trace_blocks (A B C D : Matrix n n ℂ) : trace (fromBlocks A B C D) = trace A + trace D := by
  simp [trace, Fintype.sum_sum_type]

theorem polar (Ψ : Matrix n n ℂ) : ∃ L R : Matrix n n ℂ, L.IsHermitian ∧ R.IsHermitian ∧ L * L = Ψ * Ψᴴ ∧ R * R = Ψᴴ * Ψ ∧
    (fromBlocks L Ψ Ψᴴ R).PosSemidef := by
  have h1 : (0 : Matrix n n ℂ) ≤ Ψ * Ψᴴ := (posSemidef_self_mul_conjTranspose Ψ).nonneg
  have h2 : (0 : Matrix n n ℂ) ≤ Ψᴴ * Ψ := (posSemidef_conjTranspose_mul_self Ψ).nonneg
  have hL : CFC.sqrt (Ψ * Ψᴴ) * CFC.sqrt (Ψ * Ψᴴ) = Ψ * Ψᴴ := CFC.sqrt_mul_sqrt_self _ h1
  have hR : CFC.sqrt (Ψᴴ * Ψ) * CFC.sqrt (Ψᴴ * Ψ) = Ψᴴ * Ψ := CFC.sqrt_mul_sqrt_self _ h2
  have pL : (CFC.sqrt (Ψ * Ψᴴ)).PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have pR : (CFC.sqrt (Ψᴴ * Ψ)).PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  generalize CFC.sqrt (Ψ * Ψᴴ) = L at *
  generalize CFC.sqrt (Ψᴴ * Ψ) = R at *
  refine ⟨L, R, pL.1, pR.1, hL, hR, ?_⟩
  let N : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks 0 Ψ Ψᴴ 0
  let D : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks L 0 0 R
  have hN : star N = N := by
    show Nᴴ = N
    simp only [N, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_conjTranspose]
  have hD : CFC.abs N = D := by
    unfold CFC.abs
    refine CFC.sqrt_unique ?_ (psd_diag pL pR).nonneg
    rw [hN]
    simp only [N, D, fromBlocks_multiply, hL, hR, mul_zero, zero_mul, add_zero, zero_add]
  have h3 := CFC.abs_add_self N hN
  have e : fromBlocks L Ψ Ψᴴ R = D + N := by simp only [D, N, fromBlocks_add, add_zero, zero_add]
  rw [e, ← hD, h3, two_smul]
  exact (add_nonneg (CFC.posPart_nonneg N) (CFC.posPart_nonneg N)).posSemidef

theorem trace_mul_psd {M Q : Matrix n n ℂ} (hM : M.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ trace (M * Q) := by
  have e1 : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self _ hM.nonneg
  have h1 : (CFC.sqrt M)ᴴ = CFC.sqrt M := (CFC.sqrt_nonneg M).posSemidef.1
  have := (hQ.mul_mul_conjTranspose_same (CFC.sqrt M)).trace_nonneg
  rwa [h1, trace_mul_comm, ← mul_assoc, e1] at this

/-- The reflection inequality. -/
theorem rp {L Ψ R : Matrix n n ℂ} (hP : (fromBlocks L Ψ Ψᴴ R).PosSemidef) (C E : Matrix n n ℂ) :
    2 * (trace (Ψᴴ * C * Ψ * Eᴴ)).re ≤ (trace (L * C * L * Cᴴ)).re + (trace (R * E * R * Eᴴ)).re := by
  have h := trace_mul_psd hP (hP.mul_mul_conjTranspose_same (fromBlocks C 0 0 (-E)))
  simp only [fromBlocks_conjTranspose, fromBlocks_multiply, trace_blocks, conjTranspose_zero, conjTranspose_neg, mul_zero, zero_mul,
    add_zero, zero_add, mul_neg, neg_mul, neg_neg, trace_add, trace_neg, ← mul_assoc] at h
  have h2 : trace (Ψ * E * Ψᴴ * Cᴴ) = conj (trace (Ψᴴ * C * Ψ * Eᴴ)) := by
    rw [starRingEnd_apply, ← trace_conjTranspose]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [show Ψ * E * Ψᴴ * Cᴴ = Ψ * (E * (Ψᴴ * Cᴴ)) by simp only [mul_assoc], trace_mul_comm]; simp only [mul_assoc]
  rw [h2] at h
  have h3 := (Complex.le_def.1 h).1
  simp only [Complex.add_re, Complex.neg_re, Complex.conj_re, Complex.zero_re] at h3
  linarith
end refl
end XYT
