/-
Copyright (c) 2027 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BPTrace
import Mathlib.Topology.Instances.Matrix

/-!
# The pairing inequality, abstract form

A state of two equal systems is a matrix `M` with `tr M*M = 1`, its energy is
`en M = Re tr M* h M + Re tr M* M h - ∑ c_i Re tr M* O_i M O_i` with Hermitian `O_i` and `c_i ≥ 0`.
`E P₁ P₂` is the infimum of `en` over the states with `P₁ M P₂ = M` (the sector of the two projections).
`pairing_abstract`:  `E P₁ P₁ + E P₂ P₂ ≤ 2 E P₁ P₂`.
It is not used that `h` is Hermitian or that the projections commute with `h` and `O_i`.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder ComplexConjugate

namespace Bilayer

variable {m : Type*} [Fintype m] [DecidableEq m] {ι : Type*} [Fintype ι] {κ : Type*}

/-- The energy of the state `M`. -/
def en (h : Matrix m m ℂ) (c : ι → ℝ) (O : ι → Matrix m m ℂ) (M : Matrix m m ℂ) : ℝ :=
  rtr (Mᴴ * h * M) + rtr (Mᴴ * M * h) - ∑ i, c i * rtr (Mᴴ * O i * M * O i)

/-- Comparison of a state with its two absolute values. -/
theorem en_ineq (h : Matrix m m ℂ) (c : ι → ℝ) (O : ι → Matrix m m ℂ) (hO : ∀ i, (O i)ᴴ = O i) (hc : ∀ i, 0 ≤ c i)
    (M : Matrix m m ℂ) (h1 : rtr (Mᴴ * M) = 1) :
    en h c O (psqrt (M * Mᴴ)) + en h c O (psqrt (Mᴴ * M))
      + ∑ i, c i * (rtr (O i * (M * Mᴴ)) - rtr (O i * (Mᴴ * M))) ^ 2 ≤ 2 * en h c O M := by
  have hLL := psqrt_mul (posSemidef_self_mul_conjTranspose M)
  have hRR := psqrt_mul (posSemidef_conjTranspose_mul_self M)
  have s := Finset.sum_le_sum fun i (_ : i ∈ univ) => mul_le_mul_of_nonneg_left (key M (O i) (hO i) h1) (hc i)
  have one : ∀ L : Matrix m m ℂ, Lᴴ = L →
      en h c O L = 2 * rtr (h * (L * L)) - ∑ i, c i * rtr (L * O i * (L * O i)) := by
    intro L hL
    have a : rtr (L * h * L) = rtr (h * (L * L)) := by rw [mul_assoc, rtr_comm, mul_assoc]
    have b : rtr (L * L * h) = rtr (h * (L * L)) := rtr_comm _ _
    simp only [en, hL]; rw [a, b]; simp only [mul_assoc]; ring
  have a : rtr (Mᴴ * h * M) = rtr (h * (M * Mᴴ)) := by rw [mul_assoc, rtr_comm, mul_assoc]
  have b : rtr (Mᴴ * M * h) = rtr (h * (Mᴴ * M)) := rtr_comm _ _
  rw [one _ (psqrt_star _), one _ (psqrt_star _), hLL, hRR, en, a, b]
  have t : ∀ i, c i * (rtr (psqrt (M * Mᴴ) * O i * (psqrt (M * Mᴴ) * O i)) + rtr (psqrt (Mᴴ * M) * O i * (psqrt (Mᴴ * M) * O i))
        - 2 * rtr (Mᴴ * O i * M * O i)) = c i * rtr (psqrt (M * Mᴴ) * O i * (psqrt (M * Mᴴ) * O i))
        + c i * rtr (psqrt (Mᴴ * M) * O i * (psqrt (Mᴴ * M) * O i)) - 2 * (c i * rtr (Mᴴ * O i * M * O i)) := fun i => by ring
  simp only [t, sum_sub_distrib, sum_add_distrib, ← mul_sum] at s
  linarith

/-- States annihilated by all `X k` from the left and by all `Y k` from the right, of norm one. -/
def Sec (X Y : κ → Matrix m m ℂ) : Set (Matrix m m ℂ) :=
  {M | (∀ k, X k * M = 0) ∧ (∀ k, M * Y k = 0) ∧ rtr (Mᴴ * M) = 1}

omit [DecidableEq m] in
theorem isCompact_Sec (X Y : κ → Matrix m m ℂ) : IsCompact (Sec X Y) := by
  have hK : IsCompact (Set.pi Set.univ fun _ : m => Set.pi Set.univ fun _ : m => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine IsCompact.of_isClosed_subset (X := Matrix m m ℂ) hK ?_ ?_
  · have e : Sec X Y = ((⋂ k, {M | X k * M = 0}) ∩ ⋂ k, {M | M * Y k = 0}) ∩ {M | rtr (Mᴴ * M) = 1} := by
      ext M; simp [Sec, and_assoc]
    rw [e]
    refine ((isClosed_iInter fun k => isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_iInter fun k => isClosed_eq (by fun_prop) continuous_const)).inter (isClosed_eq ?_ continuous_const)
    unfold rtr; fun_prop
  · intro M hM i _ j _
    have h := hM.2.2
    rw [rtr_self] at h
    have h1 : ‖M i j‖ ^ 2 ≤ 1 := by
      rw [← h]
      exact (single_le_sum (f := fun i => ‖M i j‖ ^ 2) (fun _ _ => by positivity) (mem_univ i)).trans
        (single_le_sum (f := fun j => ∑ i, ‖M i j‖ ^ 2) (fun _ _ => by positivity) (mem_univ j))
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg (M i j)]

omit [DecidableEq m] in
theorem continuous_en (h : Matrix m m ℂ) (c : ι → ℝ) (O : ι → Matrix m m ℂ) : Continuous (en h c O) := by
  unfold en rtr; fun_prop

/-- The lowest energy in a sector. -/
noncomputable def Emin (h : Matrix m m ℂ) (c : ι → ℝ) (O : ι → Matrix m m ℂ) (X Y : κ → Matrix m m ℂ) : ℝ :=
  sInf (en h c O '' Sec X Y)

omit [DecidableEq m] in
theorem Emin_le {h : Matrix m m ℂ} {c : ι → ℝ} {O : ι → Matrix m m ℂ} {X Y : κ → Matrix m m ℂ} {M : Matrix m m ℂ}
    (hM : M ∈ Sec X Y) : Emin h c O X Y ≤ en h c O M :=
  csInf_le ((isCompact_Sec X Y).image (continuous_en h c O)).bddBelow (Set.mem_image_of_mem _ hM)

theorem left_mem {X Y : κ → Matrix m m ℂ} (hX : ∀ k, (X k)ᴴ = X k) {M : Matrix m m ℂ} (hM : M ∈ Sec X Y) :
    psqrt (M * Mᴴ) ∈ Sec X X := by
  have hLL := psqrt_mul (posSemidef_self_mul_conjTranspose M)
  have hs := psqrt_star (M * Mᴴ)
  have h0 : ∀ k, X k * psqrt (M * Mᴴ) = 0 := by
    intro k
    rw [← self_mul_conjTranspose_eq_zero, conjTranspose_mul, hs, hX, mul_assoc, ← mul_assoc (psqrt _), hLL, ← mul_assoc,
      ← mul_assoc, hM.1 k, zero_mul, zero_mul]
  refine ⟨h0, fun k => ?_, ?_⟩
  · have := congrArg conjTranspose (h0 k)
    rwa [conjTranspose_mul, hs, hX, conjTranspose_zero] at this
  · rw [hs, hLL, rtr_comm]; exact hM.2.2

theorem right_mem {X Y : κ → Matrix m m ℂ} (hY : ∀ k, (Y k)ᴴ = Y k) {M : Matrix m m ℂ} (hM : M ∈ Sec X Y) :
    psqrt (Mᴴ * M) ∈ Sec Y Y := by
  have hRR := psqrt_mul (posSemidef_conjTranspose_mul_self M)
  have hs := psqrt_star (Mᴴ * M)
  have h0 : ∀ k, psqrt (Mᴴ * M) * Y k = 0 := by
    intro k
    rw [← conjTranspose_mul_self_eq_zero, conjTranspose_mul, hs, hY, mul_assoc, ← mul_assoc (psqrt _), hRR, mul_assoc,
      hM.2.1 k, mul_zero, mul_zero]
  refine ⟨fun k => ?_, h0, ?_⟩
  · have := congrArg conjTranspose (h0 k)
    rwa [conjTranspose_mul, hs, hY, conjTranspose_zero] at this
  · rw [hs, hRR]; exact hM.2.2

/-- The pairing inequality with a remainder `δ`. -/
theorem Emin_ineq (h : Matrix m m ℂ) (c : ι → ℝ) (O : ι → Matrix m m ℂ) (hO : ∀ i, (O i)ᴴ = O i) (hc : ∀ i, 0 ≤ c i)
    {X Y : κ → Matrix m m ℂ} (hX : ∀ k, (X k)ᴴ = X k) (hY : ∀ k, (Y k)ᴴ = Y k) (hne : (Sec X Y).Nonempty) (δ : ℝ)
    (hδ : ∀ M ∈ Sec X Y, δ ≤ ∑ i, c i * (rtr (O i * (M * Mᴴ)) - rtr (O i * (Mᴴ * M))) ^ 2) :
    Emin h c O X X + Emin h c O Y Y + δ ≤ 2 * Emin h c O X Y := by
  have : (Emin h c O X X + Emin h c O Y Y + δ) / 2 ≤ Emin h c O X Y := by
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨M, hM, rfl⟩
    have a := Emin_le (h := h) (c := c) (O := O) (left_mem hX hM)
    have b := Emin_le (h := h) (c := c) (O := O) (right_mem hY hM)
    have := en_ineq h c O hO hc M hM.2.2
    have := hδ M hM
    linarith
  linarith

/-- The normalised states in the sector of two projections. -/
def ProjSec (P₁ P₂ : Matrix m m ℂ) : Set (Matrix m m ℂ) := {M | P₁ * M * P₂ = M ∧ rtr (Mᴴ * M) = 1}

/-- `E(P₁, P₂)`, the lowest energy in the sector of two projections. -/
noncomputable def E (h : Matrix m m ℂ) (c : ι → ℝ) (O : ι → Matrix m m ℂ) (P₁ P₂ : Matrix m m ℂ) : ℝ :=
  sInf (en h c O '' ProjSec P₁ P₂)

theorem projSec_eq {P₁ P₂ : Matrix m m ℂ} (h₁ : P₁ * P₁ = P₁) (h₂ : P₂ * P₂ = P₂) :
    ProjSec P₁ P₂ = Sec (fun _ : Unit => 1 - P₁) (fun _ : Unit => 1 - P₂) := by
  ext M
  simp only [ProjSec, Sec, Set.mem_setOf_eq, forall_const, sub_mul, mul_sub, one_mul, mul_one, sub_eq_zero]
  constructor
  · rintro ⟨a, b⟩
    refine ⟨?_, ?_, b⟩
    · conv_rhs => rw [← a, ← mul_assoc, ← mul_assoc, h₁]
      exact a.symm
    · conv_rhs => rw [← a, mul_assoc, h₂]
      exact a.symm
  · rintro ⟨a, b, c⟩
    exact ⟨by rw [← a, ← b], c⟩

omit [DecidableEq m] in
theorem exists_normalise {M : Matrix m m ℂ} (hM : M ≠ 0) : ∃ t : ℝ, rtr (((t : ℂ) • M)ᴴ * ((t : ℂ) • M)) = 1 := by
  have h0 : 0 < rtr (Mᴴ * M) := by
    refine lt_of_le_of_ne (rtr_self_nonneg M) fun h => hM ?_
    have := trace_eq_rtr M
    rw [← h, Complex.ofReal_zero] at this
    exact trace_conjTranspose_mul_self_eq_zero_iff.mp this
  refine ⟨(Real.sqrt (rtr (Mᴴ * M)))⁻¹, ?_⟩
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, rtr_smul, rtr_smul, ← mul_assoc,
    ← mul_inv, Real.mul_self_sqrt h0.le, inv_mul_cancel₀ h0.ne']

theorem projSec_nonempty {P₁ P₂ : Matrix m m ℂ} (h₁ : P₁ * P₁ = P₁) (h₂ : P₂ * P₂ = P₂) (h₁' : P₁ ≠ 0) (h₂' : P₂ ≠ 0) :
    (ProjSec P₁ P₂).Nonempty := by
  obtain ⟨i, j, hij⟩ : ∃ i j, P₁ i j ≠ 0 := by
    by_contra hc; push_neg at hc; exact h₁' (Matrix.ext hc)
  obtain ⟨k, l, hkl⟩ : ∃ i j, P₂ i j ≠ 0 := by
    by_contra hc; push_neg at hc; exact h₂' (Matrix.ext hc)
  have hM : P₁ * Matrix.single j k 1 * P₂ ≠ 0 := by
    intro hz
    have := congrFun (congrFun hz i) l
    simp [mul_apply, Matrix.single_apply, ite_and, hij, hkl] at this
  obtain ⟨t, ht⟩ := exists_normalise hM
  refine ⟨_, ?_, ht⟩
  rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, ← mul_assoc, h₁, mul_assoc _ P₂ P₂, h₂]

/-- **The pairing inequality (A)**: the mixed sector is never below the mean of the two equal ones. -/
theorem pairing_abstract (h : Matrix m m ℂ) (c : ι → ℝ) (O : ι → Matrix m m ℂ) (hO : ∀ i, (O i).IsHermitian)
    (hc : ∀ i, 0 ≤ c i) (P₁ P₂ : Matrix m m ℂ) (h₁ : P₁.IsHermitian) (h₂ : P₂.IsHermitian) (i₁ : P₁ * P₁ = P₁)
    (i₂ : P₂ * P₂ = P₂) (n₁ : P₁ ≠ 0) (n₂ : P₂ ≠ 0) :
    E h c O P₁ P₁ + E h c O P₂ P₂ ≤ 2 * E h c O P₁ P₂ := by
  have hne := projSec_nonempty i₁ i₂ n₁ n₂
  simp only [E, projSec_eq i₁ i₁, projSec_eq i₂ i₂, projSec_eq i₁ i₂] at *
  have := Emin_ineq h c O (fun i => (hO i).eq) hc (X := fun _ : Unit => 1 - P₁) (Y := fun _ : Unit => 1 - P₂)
    (fun _ => by rw [conjTranspose_sub, conjTranspose_one, h₁.eq]) (fun _ => by rw [conjTranspose_sub, conjTranspose_one, h₂.eq])
    hne 0 (fun M _ => sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _))
  simpa [Emin] using this

end Bilayer
#print axioms Bilayer.pairing_abstract
