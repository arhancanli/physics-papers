/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoHallState.Pressure

/-!
# The interactions, their symmetry under rotations, and the logarithmic form of the gluing inequalities

`FR`, `FA`, `FD`: the interaction of the repulsive model, of the attractive model with site energies, and of the repulsive model after the exchange of
particles and holes for the down electrons.  They are Hermitian and commute with the rotations.  `finite_a`, `finite_b`, `finite_c`: a bound for the
pressure with a source for the spin gives the same bound for the pressure with a source for the charge.
-/

open Matrix Finset
open NormedSpace (exp)
open scoped ComplexConjugate Kronecker

namespace NoHallState

variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

/-- `½ ∑ W_xy (n_x - 1)(n_y - 1)`. -/
noncomputable def FR (W : Λ → Λ → ℝ) : Matrix (Conf Λ) (Conf Λ) ℂ := quad W fun x => num x - 1

/-- `½ ∑ W_xy n_x n_y - ∑ μ_x n_x`. -/
noncomputable def FA (W : Λ → Λ → ℝ) (μ : Λ → ℝ) : Matrix (Conf Λ) (Conf Λ) ℂ := quad W num - ∑ x, (μ x : ℂ) • num x

/-- `½ ∑ W_xy (n_{x↑} - n_{x↓})(n_{y↑} - n_{y↓})`. -/
noncomputable def FD (W : Λ → Λ → ℝ) : Matrix (Conf Λ) (Conf Λ) ℂ :=
  quad W fun x : Λ => nn x ⊗ₖ (1 : Matrix (Finset Λ) (Finset Λ) ℂ) + (-1 : ℂ) • ((1 : Matrix (Finset Λ) (Finset Λ) ℂ) ⊗ₖ nn x)

variable {W : Λ → Λ → ℝ} (hW : ∀ x y, W x y = W y x)

include hW in
theorem FR_herm : (FR W).IsHermitian := quad_herm hW fun x => (num_herm x).sub isHermitian_one

omit hW in
theorem FR_rot (ψ : Λ → ℝ) : FR W * rot ψ = rot ψ * FR W := quad_comm W _ _ fun x => (num_rot x ψ).sub_left (Commute.one_left _)

include hW in
theorem FA_herm (μ : Λ → ℝ) : (FA W μ).IsHermitian := by
  refine (quad_herm hW num_herm).sub ?_
  rw [IsHermitian, conjTranspose_sum]
  exact sum_congr rfl fun x _ => by rw [conjTranspose_smul, (num_herm x).eq, Complex.star_def, Complex.conj_ofReal]

theorem FA_rot (μ : Λ → ℝ) (ψ : Λ → ℝ) : FA W μ * rot ψ = rot ψ * FA W μ :=
  (quad_comm W _ _ fun x => num_rot x ψ).sub_left (Commute.sum_left _ _ _ fun x _ => (num_rot x ψ).smul_left _)

include hW in
theorem FD_herm : (FD W).IsHermitian := by
  refine quad_herm hW fun x => ?_
  have hn : (nn x).IsHermitian := by rw [IsHermitian, nn, conjTranspose_mul, fa_star, fc_star]
  rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_kronecker, conjTranspose_kronecker, hn.eq, conjTranspose_one]
  simp

theorem HRf_eq (T : Matrix Λ Λ ℂ) : HRf T W = Q (T ⊗ₖ 1) + FR W := rfl

theorem sub_kron (A B : Matrix Λ Λ ℂ) (s : Matrix Spin Spin ℂ) : (A - B) ⊗ₖ s = A ⊗ₖ s - B ⊗ₖ s := by
  ext i j; simp only [Matrix.sub_apply, kroneckerMap_apply]; ring

theorem Q_sub (A B : Matrix (Λ × Spin) (Λ × Spin) ℂ) : Q (A - B) = Q A - Q B := dG_sub _ _ _

theorem Q_diag (a : Λ → ℂ) : Q (diagonal a ⊗ₖ (1 : Matrix Spin Spin ℂ)) = ∑ x, a x • num x := by
  rw [Q_kron]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single x]
  · rw [diagonal_apply_eq]; rfl
  · intro y _ hy; rw [diagonal_apply_ne _ hy.symm, zero_smul]
  · simp

/-- The site energies are a diagonal hopping matrix. -/
theorem HAf_eq (T : Matrix Λ Λ ℂ) (μ : Λ → ℝ) : HAf (T - diagonal fun x => (μ x : ℂ)) W = Q (T ⊗ₖ 1) + FA W μ := by
  rw [HAf, FA, sub_kron, Q_sub, Q_diag]; abel

/-- `log` of an inequality `a² ≤ b c`. -/
theorem log_half {a b c t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a ^ 2 ≤ b * c) (h1 : Real.log b ≤ t) (h2 : Real.log c ≤ t) :
    Real.log a ≤ t := by
  have h3 := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_mul hb.ne' hc.ne'] at h3
  push_cast at h3; linarith

theorem Zp_pos' (β : ℝ) {X : Matrix (Conf Λ) (Conf Λ) ℂ} (hX : X.IsHermitian) : 0 < Zp (-((β : ℂ) • X)) :=
  Zp_pos (IsHermitian.neg (IsHermitian.smul hX (Complex.conj_ofReal β)))

theorem base_herm {T : Matrix Λ Λ ℂ} (hT : T.IsHermitian) {F : Matrix (Conf Λ) (Conf Λ) ℂ} (hF : F.IsHermitian) : (Q (T ⊗ₖ 1) + F).IsHermitian :=
  (Q_herm (kron_herm hT conjTranspose_one)).add hF

theorem src_term_herm {m : Matrix Λ Λ ℂ} (hm : m.IsHermitian) (b : ℝ) {s : Matrix Spin Spin ℂ} (hs : sᴴ = s) : ((b : ℂ) • Q (m ⊗ₖ s)).IsHermitian :=
  IsHermitian.smul (Q_herm (kron_herm hm hs)) (Complex.conj_ofReal b)

section
variable {η : Λ → ℂ} (hη : ∀ x, η x * η x = 1) (hc : ∀ x, conj (η x) = η x) {T m : Matrix Λ Λ ℂ} (hTh : T.IsHermitian) (hTr : T.map conj = T)
  (hTo : ∀ x y, T x y ≠ 0 → η x * η y = -1) (hm : m.IsHermitian) {β : ℝ}

omit [LinearOrder Λ] [Fintype Λ] in
theorem symm_of_real {T : Matrix Λ Λ ℂ} (hTh : T.IsHermitian) (hTr : T.map conj = T) : Tᵀ = T := by
  ext i j
  have h1 := congrFun (congrFun hTh.eq i) j
  have h2 := congrFun (congrFun hTr j) i
  rw [conjTranspose_apply] at h1; rw [map_apply] at h2
  rw [transpose_apply, ← h1]; exact h2.symm

include hW hη hc hTh hTr hTo hm in
/-- Repulsion, sources within the sublattices. -/
theorem finite_a (hβ : 0 ≤ β) (hme : ∀ x y, m x y ≠ 0 → η x * η y = 1) (hG : (of W : Matrix Λ Λ ℝ).PosSemidef) (l t : ℝ)
    (h1 : Real.log (Zp (-((β : ℂ) • (Q (T ⊗ₖ 1) + FR W + (l : ℂ) • Q (m ⊗ₖ σ3))))) ≤ t)
    (h2 : Real.log (Zp (-((β : ℂ) • (Q (T ⊗ₖ 1) + FR W + ((-l : ℝ) : ℂ) • Q (m ⊗ₖ σ3))))) ≤ t) :
    Real.log (Zp (-((β : ℂ) • (Q (T ⊗ₖ 1) + FR W + (l : ℂ) • (Q (m ⊗ₖ 1) - trace m • 1))))) ≤ t := by
  obtain ⟨V, w1, w2, w3⟩ := exists_ph η hη hc
  have g := glueR hη w1 w2 w3 (symm_of_real hTh hTr) hTo hW hm hme hTr hG hβ l
  rw [HRf_eq] at g
  have hb := base_herm hTh (FR_herm hW)
  have hJ : ((l : ℂ) • (Q (m ⊗ₖ (1 : Matrix Spin Spin ℂ)) - trace m • 1)).IsHermitian := by
    refine IsHermitian.smul ((Q_herm (kron_herm hm conjTranspose_one)).sub ?_) (Complex.conj_ofReal l)
    rw [IsHermitian, conjTranspose_smul, conjTranspose_one, ← trace_conjTranspose, hm.eq]
  exact log_half (Zp_pos' β (hb.add hJ)) (Zp_pos' β (hb.add (src_term_herm hm l σ3h))) (Zp_pos' β (hb.add (src_term_herm hm (-l) σ3h))) g h1 h2

include hW hTh hTr hm in
/-- Attraction, sources for currents. -/
theorem finite_b (hβ : 0 ≤ β) (μ : Λ → ℝ) (hmi : m.map conj = -m) (hG : (of fun x y => -W x y : Matrix Λ Λ ℝ).PosSemidef) (l t : ℝ)
    (h1 : Real.log (Zp (-((β : ℂ) • (Q (T ⊗ₖ 1) + FA W μ + (l : ℂ) • Q (m ⊗ₖ σ3))))) ≤ t)
    (h2 : Real.log (Zp (-((β : ℂ) • (Q (T ⊗ₖ 1) + FA W μ + ((-l : ℝ) : ℂ) • Q (m ⊗ₖ σ3))))) ≤ t) :
    Real.log (Zp (-((β : ℂ) • (Q (T ⊗ₖ 1) + FA W μ + (l : ℂ) • Q (m ⊗ₖ 1))))) ≤ t := by
  have hr : (T - diagonal fun x => (μ x : ℂ)).map conj = T - diagonal fun x => (μ x : ℂ) := by
    ext x y
    have := congrFun (congrFun hTr x) y
    rw [map_apply] at this
    rw [map_apply, Matrix.sub_apply, map_sub, this, diagonal_apply]
    split_ifs <;> simp
  have g := glueA hr hW hG hmi hβ l
  rw [HAf_eq] at g
  have hb := base_herm hTh (FA_herm hW μ)
  exact log_half (Zp_pos' β (hb.add (src_term_herm hm l conjTranspose_one))) (Zp_pos' β (hb.add (src_term_herm hm l σ3h)))
    (Zp_pos' β (hb.add (src_term_herm hm (-l) σ3h))) g h1 h2

include hη hc hTh hTr hTo in
/-- Repulsion or attraction on the sites, currents between the sublattices. -/
theorem finite_c (hmo : ∀ x y, m x y ≠ 0 → η x * η y = -1) (hmt : mᵀ = -m) (l : ℝ) :
    Zp (-((β : ℂ) • (Q (T ⊗ₖ 1) + FR W + (l : ℂ) • Q (m ⊗ₖ 1)))) = Zp (-((β : ℂ) • (Q (T ⊗ₖ 1) + FD W + (l : ℂ) • Q (m ⊗ₖ σ3)))) := by
  obtain ⟨V, w1, w2, w3⟩ := exists_ph η hη hc
  exact turnR hη w1 w2 w3 (symm_of_real hTh hTr) hTo l hmo hmt

end

end NoHallState
