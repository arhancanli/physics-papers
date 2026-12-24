/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TwoCopies.Trace

/-!
# From traces to lowest eigenvalues; two copies as a tensor product

`E M` is the lowest eigenvalue of a Hermitian matrix `M` (`E_isLeast`), `Tr e^{-βM} = ∑ e^{-β λ_i}`, and `β → ∞` in the trace inequality gives
`E(K(1)) ≤ E(K(U))`.  With `K(1) = H(0) ⊗ 1 + 1 ⊗ H(0)` this is `2 E(H(0)) ≤ E(K(U))`.
-/

open Matrix Finset Function
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker

namespace TwoCopies

section eig
variable {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}

theorem diagonalize (hM : M.IsHermitian) : ∃ Q : Matrix n n ℂ, Q * Qᴴ = 1 ∧ Qᴴ * Q = 1 ∧
    M = Q * diagonal (fun i => (hM.eigenvalues i : ℂ)) * Qᴴ := by
  refine ⟨hM.eigenvectorUnitary, mem_unitaryGroup_iff.1 hM.eigenvectorUnitary.2, mem_unitaryGroup_iff'.1 hM.eigenvectorUnitary.2, ?_⟩
  have h := hM.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

theorem eig_set (hM : M.IsHermitian) : {e : ℝ | ∃ v : n → ℂ, v ≠ 0 ∧ M *ᵥ v = (e : ℂ) • v} = Set.range hM.eigenvalues := by
  obtain ⟨Q, h1, h2, h3⟩ := diagonalize hM
  ext e
  constructor
  · rintro ⟨v, hv, h⟩
    have hw : Qᴴ *ᵥ v ≠ 0 := fun h0 => hv <| by
      rw [← one_mulVec v, ← h1, ← mulVec_mulVec, h0, mulVec_zero]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
    refine ⟨i, ?_⟩
    have h4 : diagonal (fun i => (hM.eigenvalues i : ℂ)) *ᵥ (Qᴴ *ᵥ v) = (e : ℂ) • (Qᴴ *ᵥ v) := by
      rw [← mulVec_smul, ← h]
      conv_rhs => rw [h3]
      rw [mulVec_mulVec, mulVec_mulVec, ← mul_assoc, ← mul_assoc, h2, one_mul]
    have h5 := congrFun h4 i
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h5
    exact_mod_cast mul_right_cancel₀ hi h5
  · rintro ⟨i, rfl⟩
    refine ⟨Q *ᵥ Pi.single i 1, fun h0 => ?_, ?_⟩
    · have : Qᴴ *ᵥ (Q *ᵥ Pi.single i (1 : ℂ)) = 0 := by rw [h0, mulVec_zero]
      rw [mulVec_mulVec, h2, one_mulVec] at this
      simpa using congrFun this i
    · conv_lhs => rw [h3]
      rw [mulVec_mulVec, mul_assoc, h2, mul_one, ← mulVec_mulVec, ← mulVec_smul]
      congr 1; funext j
      by_cases hj : j = i
      · subst hj; simp [mulVec_diagonal]
      · simp [mulVec_diagonal, hj]

/-- `E M` is the lowest eigenvalue: it is an eigenvalue, and no eigenvalue is smaller. -/
theorem E_isLeast [Nonempty n] (hM : M.IsHermitian) : IsLeast {e : ℝ | ∃ v : n → ℂ, v ≠ 0 ∧ M *ᵥ v = (e : ℂ) • v} (E M) := by
  unfold E
  rw [eig_set hM]
  exact ⟨(Set.range_nonempty _).csInf_mem (Set.finite_range _), fun _ h => csInf_le (Set.finite_range _).bddBelow h⟩

theorem trace_exp (hM : M.IsHermitian) (β : ℝ) :
    (NormedSpace.exp (-(β : ℂ) • M)).trace = ((∑ i, Real.exp (-(β * hM.eigenvalues i)) : ℝ) : ℂ) := by
  obtain ⟨Q, h1, h2, h3⟩ := diagonalize hM
  have hi : Q⁻¹ = Qᴴ := inv_eq_right_inv h1
  have hu : IsUnit Q := IsUnit.of_mul_eq_one _ h1
  have e : -(β : ℂ) • M = Q * diagonal (fun i => ((-(β * hM.eigenvalues i) : ℝ) : ℂ)) * Q⁻¹ := by
    conv_lhs => rw [h3]
    rw [hi, ← smul_mul, ← mul_smul_comm, ← diagonal_smul]
    congr 3; funext i; simp
  rw [e, Matrix.exp_conj _ _ hu, trace_mul_cycle, hi, h2, one_mul, Matrix.exp_diagonal, trace_diagonal]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]

/-- `M ≥ E(M)`. -/
theorem psd_sub_E [Nonempty n] (hM : M.IsHermitian) : (M - (E M : ℂ) • 1).PosSemidef := by
  obtain ⟨Q, h1, h2, h3⟩ := diagonalize hM
  have e : M - (E M : ℂ) • 1 = Q * diagonal (fun i => ((hM.eigenvalues i - E M : ℝ) : ℂ)) * Qᴴ := by
    have : diagonal (fun i => ((hM.eigenvalues i - E M : ℝ) : ℂ)) = diagonal (fun i => (hM.eigenvalues i : ℂ)) - (E M : ℂ) • 1 := by
      rw [smul_one_eq_diagonal, diagonal_sub]; congr 1; funext i; push_cast; try rfl
    rw [this, mul_sub, sub_mul, ← h3, mul_smul_comm, mul_one, smul_mul, h1]
  rw [e]
  refine (PosSemidef.diagonal fun i => ?_).mul_mul_conjTranspose_same Q
  have : E M ≤ hM.eigenvalues i := (E_isLeast hM).2 (by rw [eig_set hM]; exact ⟨i, rfl⟩)
  show (0 : ℂ) ≤ ((hM.eigenvalues i - E M : ℝ) : ℂ)
  exact_mod_cast sub_nonneg.2 this

theorem le_E [Nonempty n] (hM : M.IsHermitian) {e : ℝ} (h : (M - (e : ℂ) • 1).PosSemidef) : e ≤ E M := by
  obtain ⟨v, hv, hv2⟩ := (E_isLeast hM).1
  have h1 := (posSemidef_iff_dotProduct_mulVec.1 h).2 v
  rw [sub_mulVec, smul_mulVec, one_mulVec, hv2, ← sub_smul, dotProduct_smul, smul_eq_mul] at h1
  have h2 : 0 < star v ⬝ᵥ v := dotProduct_star_self_pos_iff.2 hv
  have h3 : (0 : ℂ) ≤ (E M : ℂ) - e := by
    by_contra hc
    obtain ⟨r, hr⟩ : ∃ r : ℝ, star v ⬝ᵥ v = r := ⟨(star v ⬝ᵥ v).re, Complex.ext rfl (by simpa using (Complex.lt_def.1 h2).2.symm)⟩
    rw [hr] at h1 h2
    have h2' : 0 < r := by exact_mod_cast h2
    have h1' : 0 ≤ (E M - e) * r := by exact_mod_cast h1
    exact hc (by exact_mod_cast nonneg_of_mul_nonneg_left h1' h2')
  have : (0 : ℝ) ≤ E M - e := by exact_mod_cast h3
  linarith
end eig

section compare
variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B]

theorem H_herm (s t : B → V) (μ : V → ℝ) (A : B → ℝ) : (H s t μ A).IsHermitian := by
  unfold H IsHermitian
  simp only [conjTranspose_sub, conjTranspose_neg, conjTranspose_sum, conjTranspose_add, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_conjTranspose]
  congr 1
  · congr 1
    refine sum_congr rfl fun b _ => ?_
    rw [add_comm]
    congr 2 <;> rw [Complex.star_def, ← Complex.exp_conj] <;> congr 1 <;> simp
  · refine sum_congr rfl fun x _ => ?_
    rw [Complex.star_def, Complex.conj_ofReal]

theorem K_herm (s t : B → V) (μ : V → ℝ) (U : B → Matrix (Fin 2) (Fin 2) ℂ) : (K s t μ U).IsHermitian := by
  unfold K IsHermitian
  simp only [conjTranspose_sub, conjTranspose_neg, conjTranspose_sum, conjTranspose_add, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_conjTranspose, star_star]
  refine congrArg₂ HSub.hSub (congrArg Neg.neg ?_) ?_
  · refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
    rw [add_comm]
  · refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
    rw [Complex.star_def, Complex.conj_ofReal]

theorem E_K_one_le {s t : B → V} (hst : ∀ b, s b ≠ t b) (μ : V → ℝ) {U : B → Matrix (Fin 2) (Fin 2) ℂ} (hU : ∀ b, Con (U b)) :
    E (K s t μ fun _ => 1) ≤ E (K s t μ U) := by
  set e₁ := E (K s t μ U) with he1
  set e₂ := E (K s t μ fun _ => 1) with he2
  have h1 := K_herm s t μ U; have h2 := K_herm s t μ fun _ => 1
  have l1 := E_isLeast h1; have l2 := E_isLeast h2
  rw [eig_set h1] at l1; rw [eig_set h2] at l2
  obtain ⟨i, hi⟩ := l1.1
  set D : ℝ := ((Fintype.card (V × Fin 2 → Bool) : ℕ) : ℝ)
  have hD : 0 < D := by positivity
  have key : ∀ β : ℝ, 0 ≤ β → Real.exp (-(β * e₁)) ≤ D * Real.exp (-(β * e₂)) := fun β hβ => by
    have h := (Complex.re_le_norm _).trans (norm_trace_le hst μ hU hβ)
    rw [trace_exp h1, trace_exp h2, Complex.ofReal_re, Complex.ofReal_re] at h
    calc Real.exp (-(β * e₁)) ≤ ∑ i, Real.exp (-(β * h1.eigenvalues i)) := by
          rw [he1, ← hi]
          exact single_le_sum (f := fun i => Real.exp (-(β * h1.eigenvalues i))) (fun _ _ => (Real.exp_pos _).le) (mem_univ i)
      _ ≤ _ := h
      _ ≤ ∑ _i : V × Fin 2 → Bool, Real.exp (-(β * e₂)) := sum_le_sum fun j _ =>
          Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (l2.2 ⟨j, rfl⟩) hβ))
      _ = D * Real.exp (-(β * e₂)) := by rw [sum_const, card_univ, nsmul_eq_mul]
  by_contra hc
  push Not at hc
  have hd : 0 < e₂ - e₁ := by linarith
  have h := key (D / (e₂ - e₁)) (by positivity)
  have e : Real.exp (-(D / (e₂ - e₁) * e₁)) = Real.exp D * Real.exp (-(D / (e₂ - e₁) * e₂)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [e] at h
  have h3 := le_of_mul_le_mul_right h (Real.exp_pos _)
  linarith [Real.add_one_le_exp D]

/-! ### Tensor products -/

/-- A configuration of two copies is a pair of configurations. -/
def two : (V × Fin 2 → Bool) ≃ (V → Bool) × (V → Bool) where
  toFun σ := (fun x => σ (x, 0), fun x => σ (x, 1))
  invFun p := fun q => if q.2 = 0 then p.1 q.1 else p.2 q.1
  left_inv σ := by funext ⟨x, a⟩; fin_cases a <;> simp
  right_inv p := by simp

/-- `X ⊗ Y`: `X` acts on the copy `0`, `Y` on the copy `1`. -/
def tens (X Y : Matrix (V → Bool) (V → Bool) ℂ) : Matrix (V × Fin 2 → Bool) (V × Fin 2 → Bool) ℂ := (X ⊗ₖ Y).submatrix two two

theorem tens_mul (X Y X' Y' : Matrix (V → Bool) (V → Bool) ℂ) : tens X Y * tens X' Y' = tens (X * X') (Y * Y') := by
  rw [tens, tens, submatrix_mul_equiv, ← mul_kronecker_mul]; rfl
theorem tens_conj (X Y : Matrix (V → Bool) (V → Bool) ℂ) : (tens X Y)ᴴ = tens Xᴴ Yᴴ := by
  rw [tens, conjTranspose_submatrix, conjTranspose_kronecker]; rfl
theorem tens_one : tens (1 : Matrix (V → Bool) (V → Bool) ℂ) 1 = 1 := by
  rw [tens, one_kronecker_one, submatrix_one_equiv]
theorem trace_tens (X Y : Matrix (V → Bool) (V → Bool) ℂ) : (tens X Y).trace = X.trace * Y.trace := by
  rw [← trace_kronecker]
  exact Fintype.sum_equiv two _ _ fun _ => rfl
theorem tens_psd {X Y : Matrix (V → Bool) (V → Bool) ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) : (tens X Y).PosSemidef :=
  (hX.kronecker hY).submatrix _

theorem S_zero (x : V) : S (x, (0 : Fin 2)) = tens (S x) 1 := by
  ext m n
  have e : (n (x, 0) = true ∧ m = update n (x, 0) false) ↔
      (n (x, 0) = true ∧ (fun z => m (z, 0)) = update (fun z => n (z, 0)) x false) ∧ (fun z => m (z, 1)) = fun z => n (z, 1) := by
    rw [and_assoc]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · subst h
      refine ⟨funext fun z => ?_, funext fun z => ?_⟩
      · by_cases hz : z = x
        · subst hz; simp
        · simp [hz]
      · simp
    · funext ⟨z, a⟩
      fin_cases a
      · have := congrFun h.1 z
        by_cases hz : z = x
        · subst hz; simpa using this
        · simpa [hz] using this
      · simpa using congrFun h.2 z
  show (if _ then (1 : ℂ) else 0) = (if n (x, 0) = true ∧ (fun z => m (z, 0)) = update (fun z => n (z, 0)) x false then 1 else 0) *
    (1 : Matrix (V → Bool) (V → Bool) ℂ) (fun z => m (z, 1)) (fun z => n (z, 1))
  rw [one_apply, if_congr e rfl rfl, ite_and]
  split_ifs <;> simp

theorem S_one (x : V) : S (x, (1 : Fin 2)) = tens 1 (S x) := by
  ext m n
  have e : (n (x, 1) = true ∧ m = update n (x, 1) false) ↔
      (n (x, 1) = true ∧ (fun z => m (z, 1)) = update (fun z => n (z, 1)) x false) ∧ (fun z => m (z, 0)) = fun z => n (z, 0) := by
    rw [and_assoc]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · subst h
      refine ⟨funext fun z => ?_, funext fun z => ?_⟩
      · by_cases hz : z = x
        · subst hz; simp
        · simp [hz]
      · simp
    · funext ⟨z, a⟩
      fin_cases a
      · simpa using congrFun h.2 z
      · have := congrFun h.1 z
        by_cases hz : z = x
        · subst hz; simpa using this
        · simpa [hz] using this
  show (if _ then (1 : ℂ) else 0) = (1 : Matrix (V → Bool) (V → Bool) ℂ) (fun z => m (z, 0)) (fun z => n (z, 0)) *
    (if n (x, 1) = true ∧ (fun z => m (z, 1)) = update (fun z => n (z, 1)) x false then 1 else 0)
  rw [one_apply, if_congr e rfl rfl, ite_and]
  split_ifs <;> simp

/-- `X ↦ X ⊗ 1`. -/
def left : Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix (V × Fin 2 → Bool) (V × Fin 2 → Bool) ℂ where
  toFun X := tens X 1
  map_add' X Y := by ext; simp [tens, add_mul]
  map_smul' c X := by ext; simp [tens, mul_assoc]
/-- `X ↦ 1 ⊗ X`. -/
def right : Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix (V × Fin 2 → Bool) (V × Fin 2 → Bool) ℂ where
  toFun X := tens 1 X
  map_add' X Y := by ext; simp [tens, mul_add]
  map_smul' c X := by ext; simp [tens, mul_left_comm]
theorem left_apply (X : Matrix (V → Bool) (V → Bool) ℂ) : left X = tens X 1 := rfl
theorem right_apply (X : Matrix (V → Bool) (V → Bool) ℂ) : right X = tens 1 X := rfl

theorem hop00 (x y : V) : (S (x, (0 : Fin 2)))ᴴ * S (y, (0 : Fin 2)) = left ((S x)ᴴ * S y) := by
  rw [S_zero, S_zero, tens_conj, tens_mul, conjTranspose_one, one_mul]; rfl
theorem hop11 (x y : V) : (S (x, (1 : Fin 2)))ᴴ * S (y, (1 : Fin 2)) = right ((S x)ᴴ * S y) := by
  rw [S_one, S_one, tens_conj, tens_mul, conjTranspose_one, one_mul]; rfl
theorem hop01 (x y : V) : (S (x, (0 : Fin 2)))ᴴ * S (y, (1 : Fin 2)) = tens (S x)ᴴ (S y) := by
  rw [S_zero, S_one, tens_conj, tens_mul, conjTranspose_one, one_mul, mul_one]
theorem hop10 (x y : V) : (S (x, (1 : Fin 2)))ᴴ * S (y, (0 : Fin 2)) = tens (S y) (S x)ᴴ := by
  rw [S_zero, S_one, tens_conj, tens_mul, conjTranspose_one, one_mul, mul_one]

/-- `K(1) = H(0) ⊗ 1 + 1 ⊗ H(0)`. -/
theorem K_one (s t : B → V) (μ : V → ℝ) : K s t μ (fun _ => 1) = left (H s t μ 0) + right (H s t μ 0) := by
  have e : H s t μ 0 = -∑ b, ((S (s b))ᴴ * S (t b) + (S (t b))ᴴ * S (s b)) - ∑ x : V, (μ x : ℂ) • ((S x)ᴴ * S x) := by simp [H]
  rw [e]
  simp only [K, Fin.sum_univ_two, map_sub, map_neg, map_sum, map_add, map_smul, hop00, hop11]
  simp only [one_apply_eq, one_apply_ne (zero_ne_one : (0 : Fin 2) ≠ 1), one_apply_ne (one_ne_zero : (1 : Fin 2) ≠ 0), star_one,
    star_zero, one_smul, zero_smul, add_zero, zero_add, sum_add_distrib]
  abel

/-- Twice the lowest eigenvalue of one copy is at most the lowest eigenvalue of `K(1)`. -/
theorem two_E_le (s t : B → V) (μ : V → ℝ) : 2 * E (H s t μ 0) ≤ E (K s t μ fun _ => 1) := by
  refine le_E (K_herm _ _ _ _) ?_
  have h := psd_sub_E (H_herm s t μ 0)
  have e : K s t μ (fun _ => 1) - ((2 * E (H s t μ 0) : ℝ) : ℂ) • 1 =
      tens (H s t μ 0 - (E (H s t μ 0) : ℂ) • 1) 1 + tens 1 (H s t μ 0 - (E (H s t μ 0) : ℂ) • 1) := by
    rw [← left_apply, ← right_apply, map_sub, map_sub, map_smul, map_smul, left_apply 1, right_apply 1, tens_one, K_one]
    push_cast; rw [two_mul, add_smul]; abel
  rw [e]
  exact (tens_psd h .one).add (tens_psd .one h)

/-- **The ground state inequality.** -/
theorem energy_le {s t : B → V} (hst : ∀ b, s b ≠ t b) (μ : V → ℝ) {U : B → Matrix (Fin 2) (Fin 2) ℂ} (hU : ∀ b, Con (U b)) :
    2 * E (H s t μ 0) ≤ E (K s t μ U) := (two_E_le s t μ).trans (E_K_one_le hst μ hU)
end compare

theorem energy_inequality : EnergyInequality := fun _ _ _ _ _ _ _ μ _ hst hU => energy_le hst μ hU

end TwoCopies
