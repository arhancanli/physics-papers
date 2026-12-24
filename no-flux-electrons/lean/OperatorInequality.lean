/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import OperatorInequalityStatement
import Electrons.PentagonInequality

/-!
# An inequality between operators for lattice electrons in a gauge field: the proofs

The definitions of `OperatorInequalityStatement.lean` agree with those of the folder `Electrons`; the theorems `EF.op_all` and `EF.block_diamagnetic` are carried over.
-/

open Matrix Finset MeasureTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder

attribute [-instance] instDecidableEqLex

noncomputable section

namespace OpIneq

/-! ### The matrices `ann` -/
theorem ann_eq {I : Type} [Fintype I] [LinearOrder I] (p : I) : ann p = EF.a p := by
  ext ξ η
  have h := EF.a_act p (Pi.single η 1) ξ
  rw [mulVec_single_one] at h
  change EF.a p ξ η = _ at h
  rw [h]
  unfold ann
  rw [of_apply]
  by_cases h1 : p ∈ ξ
  · rw [ite_eq_right fun h2 => h2.1 h1, ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : η = insert p ξ
    · rw [ite_eq_left ⟨h1, h2⟩, h2, Pi.single_eq_same, mul_one]
    · rw [ite_eq_right fun h3 => h2 h3.2, Pi.single_eq_of_ne fun h3 => h2 h3.symm, mul_zero]

/-- **The canonical anticommutation relations.** -/
theorem car {I : Type} [Fintype I] [LinearOrder I] (p q : I) :
    ann p * ann q + ann q * ann p = 0 ∧ ann p * (ann q)ᴴ + (ann q)ᴴ * ann p = if p = q then 1 else 0 := by
  rw [ann_eq, ann_eq]
  exact ⟨by rw [EF.a_a p q]; exact neg_add_cancel _, by rw [EF.a_aH p q]; exact sub_add_cancel _ _⟩

variable {d n : ℕ}

/-! ### One block -/
/-- The block as an element of the free algebra used in the proof. -/
def kf (B : Block n) : FreeAlgebra ℝ ((Fin n ×ₗ Bool) × (Fin n ×ₗ Bool)) :=
  (∑ s, ∑ i, ∑ j, B.t i j • FreeAlgebra.ι ℝ ((toLex (i, s), toLex (j, s)) : (Fin n ×ₗ Bool) × (Fin n ×ₗ Bool)))
    + B.u • ∑ i, (FreeAlgebra.ι ℝ ((toLex (i, true), toLex (i, true)) : (Fin n ×ₗ Bool) × (Fin n ×ₗ Bool)) - (1 / 2 : ℝ) • 1)
        * (FreeAlgebra.ι ℝ ((toLex (i, false), toLex (i, false)) : (Fin n ×ₗ Bool) × (Fin n ×ₗ Bool)) - (1 / 2 : ℝ) • 1)

section rep
variable {m : Type} [Fintype m] [DecidableEq m]
theorem blk_kf (B : Block n) (c : Fin n ×ₗ Bool → Matrix m m ℂ) : EF.blk c (kf B)
    = (∑ s, ∑ i, ∑ j, B.t i j • ((c (toLex (i, s)))ᴴ * c (toLex (j, s))))
      + B.u • ∑ i, ((c (toLex (i, true)))ᴴ * c (toLex (i, true)) - (1 / 2 : ℝ) • 1) * ((c (toLex (i, false)))ᴴ * c (toLex (i, false)) - (1 / 2 : ℝ) • 1) := by
  unfold kf EF.blk
  simp only [map_add, map_sub, map_smul, map_sum, map_mul, map_one, FreeAlgebra.lift_ι_apply]

theorem number_comm {A : Type} [DecidableEq A] {c : A → Matrix m m ℂ} (h : EF.CARf c) {α β : A} (hαβ : α ≠ β) : Commute ((c α)ᴴ * c α) ((c β)ᴴ * c β) := by
  have h1 : c α * (c β)ᴴ = -((c β)ᴴ * c α) := eq_neg_of_add_eq_zero_left (by rw [h.cd, ite_eq_right hαβ])
  have h1' : c β * (c α)ᴴ = -((c α)ᴴ * c β) := eq_neg_of_add_eq_zero_left (by rw [h.cd, ite_eq_right hαβ.symm])
  have h2 : (c α)ᴴ * (c β)ᴴ = -((c β)ᴴ * (c α)ᴴ) := by
    have := congrArg conjTranspose (h.cc β α)
    rwa [conjTranspose_neg, conjTranspose_mul, conjTranspose_mul] at this
  exact Commute.mul_right (EF.comm_of_anti h2 h1) (EF.comm_of_anti (by rw [h1', neg_neg]) (h.cc α β))
end rep

theorem kf_herm {B : Block n} (ht : ∀ i j, B.t j i = B.t i j) : EF.Herm (kf B) := by
  intro m _ _ c h
  rw [blk_kf, conjTranspose_add, conjTranspose_smul, star_trivial, conjTranspose_sum, conjTranspose_sum]
  congr 1
  · refine sum_congr rfl fun s _ => ?_
    rw [conjTranspose_sum, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [conjTranspose_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, star_trivial, ht]
  · congr 1
    refine sum_congr rfl fun i _ => ?_
    have hn : ∀ s, ((c (toLex (i, s)))ᴴ * c (toLex (i, s)) - (1 / 2 : ℝ) • (1 : Matrix m m ℂ))ᴴ = (c (toLex (i, s)))ᴴ * c (toLex (i, s)) - (1 / 2 : ℝ) • 1 :=
      fun s => by rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul, conjTranspose_one, star_trivial]
    rw [conjTranspose_mul, hn, hn]
    have h1 := number_comm h (α := toLex (i, false)) (β := toLex (i, true)) (by simp)
    exact ((h1.sub_right ((Commute.one_right _).smul_right _)).sub_left (((Commute.one_left _).smul_left _))).eq

/-- The renaming `(i, s) ↦ (π i, s)` with the signs `ϑ`. -/
def Rp (π : Equiv.Perm (Fin n)) (ϑ : Fin n → ℝ) : Matrix (Fin n ×ₗ Bool) (Fin n ×ₗ Bool) ℝ :=
  Matrix.of fun α β => if β = toLex (π (ofLex α).1, (ofLex α).2) then ϑ (ofLex α).1 else 0

theorem Rp_orth (π : Equiv.Perm (Fin n)) {ϑ : Fin n → ℝ} (hϑ : ∀ i, ϑ i * ϑ i = 1) : Rp π ϑ * (Rp π ϑ)ᵀ = 1 := by
  ext α β
  rw [mul_apply, sum_eq_single (toLex (π (ofLex α).1, (ofLex α).2))]
  · by_cases h : α = β
    · subst h; simp [Rp, hϑ]
    · have h1 : (toLex (π (ofLex α).1, (ofLex α).2) : Fin n ×ₗ Bool) ≠ toLex (π (ofLex β).1, (ofLex β).2) := fun e => h (by
        obtain ⟨e1, e2⟩ := Prod.mk.inj (toLex.injective e)
        exact ofLex.injective (Prod.ext (π.injective e1) e2))
      rw [one_apply_ne h]; simp [Rp, h1]
  · intro γ _ hγ; simp [Rp, hγ]
  · intro h; exact absurd (mem_univ _) h

theorem kf_ph {B : Block n} (ht : ∀ i j, B.t j i = B.t i j) (π : Equiv.Perm (Fin n)) {ϑ : Fin n → ℝ} (hϑ : ∀ i, ϑ i * ϑ i = 1)
    (hπ : ∀ i j, ϑ i * ϑ j * B.t (π i) (π j) = -B.t i j) : EF.PHsym (Rp π ϑ) (kf B) := by
  intro m _ _ c h
  have e1 : (fun α => ∑ β, (Rp π ϑ α β : ℂ) • (c β)ᴴ) = fun α => ϑ (ofLex α).1 • (c (toLex (π (ofLex α).1, (ofLex α).2)))ᴴ := funext fun α => by
    rw [sum_eq_single (toLex (π (ofLex α).1, (ofLex α).2))]
    · unfold Rp; rw [of_apply, ite_eq_left rfl, Complex.coe_smul]
    · intro β _ hβ; unfold Rp; rw [of_apply, ite_eq_right hβ, Complex.ofReal_zero, zero_smul]
    · intro h; exact absurd (mem_univ _) h
  -- the energies of the sites add up to zero
  have h0 : ∑ i, B.t i i = 0 := by
    have h1 : ∀ i, B.t (π i) (π i) = -B.t i i := fun i => by rw [← hπ i i, hϑ, one_mul]
    have h2 := Equiv.sum_comp π fun i => B.t i i
    rw [sum_congr rfl fun i _ => h1 i, sum_neg_distrib] at h2
    linarith
  rw [e1, blk_kf, blk_kf]
  simp only [conjTranspose_smul, conjTranspose_conjTranspose, ofLex_toLex, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  · refine sum_congr rfl fun s _ => ?_
    have e2 : ∀ i j : Fin n, (B.t i j * (ϑ j * ϑ i)) • (c (toLex (π i, s)) * (c (toLex (π j, s)))ᴴ)
        = B.t (π j) (π i) • ((c (toLex (π j, s)))ᴴ * c (toLex (π i, s))) + if i = j then B.t i j • (1 : Matrix m m ℂ) else 0 := fun i j => by
      have h3 : B.t i j * (ϑ j * ϑ i) = -B.t (π j) (π i) := by
        rw [ht (π i) (π j), eq_neg_iff_add_eq_zero]
        linear_combination (ϑ i * ϑ j) * hπ i j - B.t (π i) (π j) * (ϑ j * ϑ j * hϑ i + hϑ j)
      have h4 := h.cd (toLex (π i, s)) (toLex (π j, s))
      have h5 : ((toLex (π i, s) : Fin n ×ₗ Bool) = toLex (π j, s)) ↔ i = j :=
        ⟨fun e => π.injective (Prod.mk.inj (toLex.injective e)).1, fun e => by rw [e]⟩
      rw [eq_sub_of_add_eq h4, smul_sub]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, ite_eq_left rfl, hϑ, mul_one, ← sub_eq_zero]
        have h6 : B.t (π i) (π i) = -B.t i i := by rw [← hπ i i, hϑ, one_mul]
        rw [h6, neg_smul]; abel
      · rw [ite_eq_right (fun e => hij (h5.1 e)), ite_eq_right hij, h3, smul_zero, zero_sub, add_zero, neg_smul, neg_neg]
    rw [sum_congr rfl fun i _ => (sum_congr rfl fun j _ => e2 i j).trans sum_add_distrib, sum_add_distrib]
    have e3 : ∑ i, ∑ j, (if i = j then B.t i j • (1 : Matrix m m ℂ) else 0) = 0 := by
      rw [sum_congr rfl fun i _ => sum_ite_eq univ i fun j => B.t i j • (1 : Matrix m m ℂ), sum_congr rfl fun i _ => ite_eq_left (mem_univ i), ← sum_smul, h0, zero_smul]
    rw [e3, add_zero, sum_comm, Equiv.sum_comp π fun j => ∑ i, B.t j (π i) • ((c (toLex (j, s)))ᴴ * c (toLex (π i, s)))]
    exact sum_congr rfl fun j _ => Equiv.sum_comp π fun i => B.t j i • ((c (toLex (j, s)))ᴴ * c (toLex (i, s)))
  · congr 1
    have e3 : ∀ (i : Fin n) (s : Bool), (ϑ i * ϑ i) • (c (toLex (π i, s)) * (c (toLex (π i, s)))ᴴ) - (1 / 2 : ℝ) • (1 : Matrix m m ℂ)
        = -((c (toLex (π i, s)))ᴴ * c (toLex (π i, s)) - (1 / 2 : ℝ) • 1) := fun i s => by
      have h5 := h.cd (toLex (π i, s)) (toLex (π i, s))
      rw [ite_eq_left rfl] at h5
      have h6 : (1 : Matrix m m ℂ) = (1 / 2 : ℝ) • 1 + (1 / 2 : ℝ) • 1 := by rw [← add_smul]; norm_num
      rw [hϑ, one_smul, eq_sub_of_add_eq h5]
      nth_rewrite 1 [h6]; abel
    simp only [e3, neg_mul_neg]
    exact Equiv.sum_comp π fun i => ((c (toLex (i, true)))ᴴ * c (toLex (i, true)) - (1 / 2 : ℝ) • 1) * ((c (toLex (i, false)))ᴴ * c (toLex (i, false)) - (1 / 2 : ℝ) • 1)

/-- The contact orbital in the modes of the block. -/
def om (B : Block n) (τ : Bool) (α : Fin n ×ₗ Bool) : ℝ := if (ofLex α).2 = τ then B.v (ofLex α).1 else 0
theorem om_fix (B : Block n) (π : Equiv.Perm (Fin n)) {ϑ : Fin n → ℝ} (hv : ∀ i, ϑ i * B.v (π i) = B.v i) (hϑ : ∀ i, ϑ i * ϑ i = 1) (τ : Bool) (β : Fin n ×ₗ Bool) :
    ∑ α, om B τ α * Rp π ϑ α β = om B τ β := by
  rw [sum_eq_single (toLex (π.symm (ofLex β).1, (ofLex β).2))]
  · have h1 := hv (π.symm (ofLex β).1)
    rw [Equiv.apply_symm_apply] at h1
    have h3 : Rp π ϑ (toLex (π.symm (ofLex β).1, (ofLex β).2)) β = ϑ (π.symm (ofLex β).1) := by
      unfold Rp; rw [of_apply]
      refine ite_eq_left ?_
      show β = toLex (π (π.symm (ofLex β).1), (ofLex β).2)
      rw [Equiv.apply_symm_apply]; rfl
    rw [h3]
    show (if (ofLex β).2 = τ then B.v (π.symm (ofLex β).1) else 0) * ϑ (π.symm (ofLex β).1) = if (ofLex β).2 = τ then B.v (ofLex β).1 else 0
    split_ifs
    · rw [← h1, mul_comm (ϑ _), mul_assoc, hϑ, mul_one]
    · rw [zero_mul]
  · intro γ _ hγ
    have h2 : Rp π ϑ γ β = 0 := by
      unfold Rp; rw [of_apply, ite_eq_right]
      intro e; exact hγ (by rw [e]; simp)
    rw [h2, mul_zero]
  · intro h; exact absurd (mem_univ _) h

theorem Block.Mirror.data {B : Block n} (h : B.Mirror) : EF.Herm (kf B) ∧ ∃ R : Matrix (Fin n ×ₗ Bool) (Fin n ×ₗ Bool) ℝ,
    R * Rᵀ = 1 ∧ EF.PHsym R (kf B) ∧ ∀ τ β, ∑ α, om B τ α * R α β = om B τ β := by
  obtain ⟨ht, π, ϑ, h1, h2, h3⟩ := h
  have hϑ : ∀ i, ϑ i * ϑ i = 1 := fun i => by rcases h1 i with e | e <;> rw [e] <;> norm_num
  exact ⟨kf_herm ht, Rp π ϑ, Rp_orth π hϑ, kf_ph ht π hϑ h2, om_fix B π h3 hϑ⟩

/-! ### The operators on the torus -/
section torus
variable {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
/-- The bonds of the two descriptions. -/
def bondE : GD.Bnd L ≃ Bond L := ⟨fun β => (β.1, β.2), fun b => ⟨b.1, b.2⟩, fun _ => rfl, fun _ => rfl⟩

theorem c_eq (x : Point L) (i : Fin n) (s : Bool) : c x i s = EF.cB (Λ := GD.Blk L) (A := Fin n ×ₗ Bool) x (toLex (i, s)) := ann_eq (I := Mode L n) _
theorem a_eq (B : Block n) (x : Point L) (s : Bool) : a B x s = EF.orb (Λ := GD.Blk L) (om B) x s := by
  unfold a EF.orb
  rw [← Equiv.sum_comp (toLex : Fin n × Bool ≃ Fin n ×ₗ Bool), Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single s (fun s' _ h => ?_) fun h => absurd (mem_univ _) h, c_eq]
  · show _ = ((if s = s then B.v i else 0 : ℝ) : ℂ) • _
    rw [ite_eq_left rfl]; rfl
  · show ((if s' = s then B.v i else 0 : ℝ) : ℂ) • _ = _
    rw [ite_eq_right h, Complex.ofReal_zero, zero_smul]
theorem blockH_eq (B : Block n) (x : Point L) : blockH B x = EF.blk (EF.cB (Λ := GD.Blk L) (A := Fin n ×ₗ Bool) x) (kf B) := by
  rw [blk_kf]
  unfold blockH
  simp only [c_eq, ← Complex.coe_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rfl
theorem H_eq (B : Block n) (lam : ℝ) (A : Bond L → ℝ) : H B lam A = EF.HA (L := L) (kf B) (om B) (fun _ => lam) fun β => A (bondE β) := by
  unfold H EF.HA
  congr 1
  · exact sum_congr rfl fun x _ => blockH_eq B x
  · rw [smul_sum, ← Equiv.sum_comp bondE]
    refine sum_congr rfl fun β _ => ?_
    rw [smul_comm]
    show (sgn (bondE β) : ℂ) • _ = (GD.sT β : ℂ) • _
    rw [smul_sum]
    refine congrArg₂ _ rfl (sum_congr rfl fun s _ => ?_)
    rw [a_eq, a_eq]
    rfl
theorem H_herm {B : Block n} (h : B.Mirror) (lam : ℝ) (A : Bond L → ℝ) : (H B lam A).IsHermitian := by
  rw [H_eq, ← EF.Hb_eq]; exact EF.Hb_H h.data.1 _ _ _

/-- **`E(A)` is an eigenvalue of `H_A`, and the lowest one.** -/
theorem E_isLeast {B : Block n} (h : B.Mirror) (lam : ℝ) (A : Bond L → ℝ) :
    IsLeast {e : ℝ | ∃ ψ : Finset (Mode L n) → ℂ, ψ ≠ 0 ∧ H B lam A *ᵥ ψ = (e : ℂ) • ψ} (E B lam A) := by
  have key : ∃ e : ℝ, IsLeast {e : ℝ | ∃ ψ : Finset (Mode L n) → ℂ, ψ ≠ 0 ∧ H B lam A *ᵥ ψ = (e : ℂ) • ψ} e := by
    obtain ⟨e, h1, h2⟩ := XYT.exists_lowest (H_herm h lam A)
    refine ⟨e, h1, ?_⟩
    rintro e' ⟨v, hv, hv'⟩
    have h3 := (Complex.le_def.1 (h2.dotProduct_mulVec_nonneg v)).1
    change (0 : ℂ).re ≤ (EF.ev v (H B lam A - (e : ℂ) • 1)).re at h3
    have h4 : EF.ev v (H B lam A) = e' * EF.ev v 1 := by rw [← EF.ev_smul]; unfold EF.ev; rw [hv', smul_mulVec, one_mulVec]
    rw [EF.ev_sub, EF.ev_smul, h4, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.zero_re] at h3
    exact le_of_mul_le_mul_right (by linarith) (EF.ev_one_pos hv)
  obtain ⟨e, he⟩ := key
  unfold E
  rwa [he.csInf_eq]

/-- `E(A)` is a lower bound of `H_A`, as an inequality between matrices. -/
theorem E_le {B : Block n} (h : B.Mirror) (lam : ℝ) (A : Bond L → ℝ) : (E B lam A : ℂ) • (1 : Op L n) ≤ H B lam A := by
  obtain ⟨e, h1, h2⟩ := XYT.exists_lowest (H_herm h lam A)
  have h3 := EF.smul_one_mono ((E_isLeast h lam A).2 h1) (0 : Op L n)
  rw [add_zero, add_zero] at h3
  exact h3.trans (Matrix.le_iff.2 h2)

theorem evolve_eq (K : Op L n) (t : ℝ) (Y : Op L n) : evolve K t Y = EF.At K t Y := by
  unfold evolve EF.At EF.ee; rw [Complex.ofReal_neg]

/-- The matrix element of an integral of matrices is the integral of the matrix element. -/
theorem integral_entry {m : Type} [Fintype m] [DecidableEq m] {f : ℝ × ℝ → Matrix m m ℂ} {S : Set (ℝ × ℝ)} (hf : IntegrableOn f S) (i j : m) :
    (∫ p in S, f p) i j = ∫ p in S, f p i j :=
  ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).integral_comp_comm hf).symm

/-- The matrix elements of `EF.Dw`. -/
theorem Dw_entry {m J : Type} [Fintype m] [DecidableEq m] [Fintype J] (K : Matrix m m ℂ) (l lam : ℝ) {r : J → J → ℝ → ℝ} (hr : ∀ s s', Continuous (r s s'))
    (y : J → Matrix m m ℂ) (ξ η : m) :
    EF.Dw K l lam r y ξ η = (lam : ℂ) * ∑ s, ∑ s', ∫ p in EF.Tri l, (r s s' (p.1 - p.2) : ℂ) * (EF.At K p.1 (y s) * EF.At K p.2 (y s')) ξ η := by
  unfold EF.Dw
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  refine congrArg _ (sum_congr rfl fun s _ => ?_)
  rw [Matrix.sum_apply]
  refine sum_congr rfl fun s' _ => ?_
  rw [integral_entry (EF.tri_int (EF.dw_cont K hr (y s) (y s') s s') l)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  show (r s s' (p.1 - p.2) • (EF.At K p.1 (y s) * EF.At K p.2 (y s'))) ξ η = _
  rw [Matrix.smul_apply, Complex.real_smul]

theorem D_eq (B : Block n) (lam : ℝ) (A : Bond L → ℝ) (l : ℝ) {r : Bool → Bool → ℝ → ℝ} (hr : ∀ s s', Continuous (r s s')) (x : Point L) :
    D B lam A l r x = EF.Dw (EF.HA (L := L) (kf B) (om B) (fun _ => lam) fun β => A (bondE β)) l lam r (EF.orb (Λ := GD.Blk L) (om B) x) := by
  ext ξ η
  refine Eq.trans ?_ (Dw_entry _ l lam hr _ ξ η).symm
  show (lam : ℂ) * _ = (lam : ℂ) * _
  refine congrArg _ (sum_congr rfl fun s _ => sum_congr rfl fun s' _ => integral_congr_ae (Filter.Eventually.of_forall fun p => ?_))
  show (r s s' (p.1 - p.2) : ℂ) * (evolve (H B lam A) p.1 (a B x s) * evolve (H B lam A) p.2 (a B x s')) ξ η = _
  rw [evolve_eq, evolve_eq, a_eq, a_eq, H_eq]
end torus

/-! ### The theorems -/
theorem mean_bt {L : Fin d → ℕ} [∀ μ, NeZero (L μ)] (ψ : Finset (Mode L n) → ℂ) (h : ℂ) (X : Op L n) : (mean ψ (EF.bt h X)).re = 2 * (conj h * mean ψ X).re := by
  have h1 : mean ψ Xᴴ = conj (mean ψ X) := EF.ev_H ψ X
  have h2 : mean ψ (EF.bt h X) = conj h * mean ψ X + h * mean ψ Xᴴ := by
    unfold EF.bt; exact (EF.ev_add ψ _ _).trans (congrArg₂ _ (EF.ev_smul ψ _ _) (EF.ev_smul ψ _ _))
  rw [h2, h1, Complex.add_re, two_mul]
  congr 1
  rw [Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.conj_re, Complex.conj_im]; ring

/-- An inequality between matrices, read in one state. -/
theorem in_state {m I : Type} [Fintype m] [DecidableEq m] [Fintype I] {K : Matrix m m ℂ} {X : I → Matrix m m ℂ} {e l : ℝ}
    (o : ∑ β, X β ≤ (e : ℂ) • (1 : Matrix m m ℂ) + (l : ℂ) • K) (ψ : m → ℂ) (hψ : EF.ev ψ 1 = 1) : ∑ β, (EF.ev ψ (X β)).re ≤ e + l * (EF.ev ψ K).re := by
  have h := (Complex.le_def.1 ((Matrix.le_iff.1 o).dotProduct_mulVec_nonneg ψ)).1
  change (0 : ℂ).re ≤ (EF.ev ψ _).re at h
  rw [EF.ev_sub, EF.ev_add, EF.ev_smul, EF.ev_smul, EF.ev_sum, hψ, mul_one, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_sum,
    Complex.zero_re] at h
  linarith

/-- **The operator inequality.** -/
theorem inequality : Inequality := by
  intro n B hn hB d l ρ₀ κ₀ hl hρ₀ hκ₀
  obtain ⟨hκ, R, hR, hph, hω⟩ := hB.data
  have hne : Nonempty (Fin n ×ₗ Bool) := ⟨toLex (⟨0, hn⟩, true)⟩
  obtain ⟨lam₀, h0, C, hC, h1⟩ := EF.op_all (J := Bool) d hκ hR hph hω hl hρ₀ hκ₀
  refine ⟨lam₀, 2 * C / κ₀, h0, by positivity, fun lam l0 l1 r hr hk L _ A h ψ hψ => ?_⟩
  have hE : (E B lam (0 : Bond L → ℝ) : ℂ) • (1 : EF.Mat (GD.Blk L ×ₗ (Fin n ×ₗ Bool))) ≤ EF.HA (kf B) (om B) (fun _ => lam) 0 := by
    have h2 := E_le hB lam (0 : Bond L → ℝ)
    rw [H_eq] at h2
    exact h2
  have h2 := in_state (h1 lam l0 l1 r hr.continuous hr.antisymm hr.even hr.bound hk L (fun β => A (bondE β)) (fun β => h (bondE β)) _ hE) ψ hψ
  -- the means of the two descriptions
  have e0 : (mean ψ (H B lam A)).re = (EF.ev ψ (EF.HA (L := L) (kf B) (om B) (fun _ => lam) fun β => A (bondE β))).re := by rw [H_eq]; rfl
  have e1 : ∀ β : GD.Bnd L, 2 * (conj (h (bondE β)) * mean ψ (D B lam A l r (bondE β).1 - Complex.exp (Complex.I * A (bondE β)) • D B lam A l r (tip (bondE β)))).re
      = (EF.ev ψ (EF.bt (h (bondE β)) (EF.Dw (EF.HA (L := L) (kf B) (om B) (fun _ => lam) fun β => A (bondE β)) l lam r (EF.orb (om B) β.1)
        - Complex.exp (Complex.I * A (bondE β)) • EF.Dw (EF.HA (L := L) (kf B) (om B) (fun _ => lam) fun β => A (bondE β)) l lam r (EF.orb (om B) (GD.shift β.1 β.2))))).re := fun β => by
    rw [← mean_bt, D_eq B lam A l hr.continuous, D_eq B lam A l hr.continuous]; rfl
  have e2 : ∑ β : GD.Bnd L, Complex.normSq (h (bondE β)) = ∑ b, ‖h b‖ ^ 2 := by
    rw [Equiv.sum_comp bondE fun b => Complex.normSq (h b)]; exact sum_congr rfl fun b _ => Complex.normSq_eq_norm_sq _
  obtain ⟨f, hf⟩ : ∃ f : Bond L → ℝ, f = fun b => 2 * (conj (h b) * mean ψ (D B lam A l r b.1 - Complex.exp (Complex.I * A b) • D B lam A l r (tip b))).re := ⟨_, rfl⟩
  have h4 : ∑ b, f b ≤ -(l * E B lam (0 : Bond L → ℝ)) + (kap l r / 2 + C * lam ^ 2) * ∑ b, ‖h b‖ ^ 2 + l * (mean ψ (H B lam A)).re := by
    rw [← e2, e0, ← Equiv.sum_comp bondE f]
    exact (sum_congr rfl fun β _ => (congrFun hf (bondE β)).trans (e1 β)).trans_le h2
  -- the error is a small part of `κ`
  have hn' : 0 ≤ ∑ b, ‖h b‖ ^ 2 := sum_nonneg fun b _ => by positivity
  have h3 : C * lam ^ 2 ≤ kap l r * (2 * C / κ₀ * lam ^ 2) / 2 := by
    have h5 : C * lam ^ 2 = κ₀ * (2 * C / κ₀ * lam ^ 2) / 2 := by field_simp
    rw [h5]
    have h6 : 0 ≤ 2 * C / κ₀ * lam ^ 2 := by positivity
    have h8 := mul_le_mul_of_nonneg_right hk h6
    linarith
  have h7 := mul_le_mul_of_nonneg_right h3 hn'
  refine le_trans (le_of_eq (?_ : _ = ∑ b, f b - kap l r * (1 + 2 * C / κ₀ * lam ^ 2) / 2 * ∑ b, ‖h b‖ ^ 2)) ?_
  · rw [hf, mul_sum]; simp only [sum_sub_distrib]
  · nlinarith

/-- **No gauge field lowers the lowest energy.** -/
theorem noFieldLowers : NoFieldLowers := by
  intro n B hB d L _ lam hlam A
  obtain ⟨hκ, R, hR, hph, hω⟩ := hB.data
  have key : ∀ A' : Bond L → ℝ, XYT.IsLowest (EF.HA (L := L) (kf B) (om B) (fun _ => lam) fun β => A' (bondE β)) (E B lam A') := fun A' => by
    rw [← H_eq]; exact E_isLeast hB lam A'
  exact EF.block_diamagnetic hκ hR hph hω (fun _ => hlam) (fun β => A (bondE β)) (key 0) (key A)

/-- The blocks (I) to (IV) of the paper satisfy the hypothesis. -/
theorem paperBlocks : PaperBlocks := by
  refine ⟨⟨?_, ⟨![0, 2, 1, 4, 3], ![0, 2, 1, 4, 3], by decide, by decide⟩, fun _ => 1, fun _ => Or.inl rfl, ?_, ?_⟩,
    fun t U => ⟨?_, ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩, fun _ => 1, fun _ => Or.inl rfl, ?_, ?_⟩,
    fun t U => ⟨?_, ⟨fun i => 2 * i, fun i => 3 * i, by decide, by decide⟩, fun _ => 1, fun _ => Or.inl rfl, ?_, fun _ => one_mul _⟩,
    ⟨?_, ⟨![0, 4, 5, 6, 1, 2, 3], ![0, 4, 5, 6, 1, 2, 3], by decide, by decide⟩, fun _ => 1, fun _ => Or.inl rfl, ?_, ?_⟩⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [blockI]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [blockI]
  · intro i; fin_cases i <;> simp [blockI]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [blockII]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [blockII]
  · intro i; fin_cases i <;> simp [blockII]
  · intro i j
    have h1 : (j = i) ↔ (i = j) := eq_comm
    have h2 : (i = j + 1 ∨ j = i + 1) ↔ (j = i + 1 ∨ i = j + 1) := or_comm
    show (if j = i then (0 : ℝ) else if i = j + 1 ∨ j = i + 1 then -t else t) = if i = j then 0 else if j = i + 1 ∨ i = j + 1 then -t else t
    simp only [h1, h2]
  · intro i j
    have h1 : ∀ i j : Fin 5, (2 * i = 2 * j) ↔ (i = j) := by decide
    have h2 : ∀ i j : Fin 5, i ≠ j → ((2 * j = 2 * i + 1 ∨ 2 * i = 2 * j + 1) ↔ ¬(j = i + 1 ∨ i = j + 1)) := by decide
    show 1 * 1 * (if 2 * i = 2 * j then (0 : ℝ) else if 2 * j = 2 * i + 1 ∨ 2 * i = 2 * j + 1 then -t else t) = -if i = j then 0 else if j = i + 1 ∨ i = j + 1 then -t else t
    by_cases h : i = j
    · rw [ite_eq_left ((h1 i j).2 h), ite_eq_left h]; ring
    · rw [ite_eq_right fun e => h ((h1 i j).1 e), ite_eq_right h]
      by_cases h3 : j = i + 1 ∨ i = j + 1
      · rw [ite_eq_right fun e => (h2 i j h).1 e h3, ite_eq_left h3]; ring
      · rw [ite_eq_left ((h2 i j h).2 h3), ite_eq_right h3]; ring
  · intro i j; fin_cases i <;> fin_cases j <;> simp [blockIV]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [blockIV] <;> norm_num
  · intro i; fin_cases i <;> simp [blockIV]

/-- The conditions on the weight can be satisfied: a constant singlet weight `± ρ₀` has `κ = 2 ρ₀² l²`. -/
theorem weight_exists {l ρ₀ : ℝ} (hl : 0 < l) (hρ₀ : 0 ≤ ρ₀) : ∃ r, IsWeight l ρ₀ r ∧ kap l r = 2 * ρ₀ ^ 2 * l ^ 2 := by
  refine ⟨fun s s' _ => if s = s' then 0 else if s = true then ρ₀ else -ρ₀, ⟨fun _ _ => continuous_const, fun s s' _ => ?_, fun _ _ _ => rfl, fun s s' u _ => ?_⟩, ?_⟩
  · cases s <;> cases s' <;> simp
  · cases s <;> cases s' <;> simp [abs_of_nonneg hρ₀, hρ₀]
  · have hv : volume.real (Set.Ioo (-(l / 2)) (l / 2) ×ˢ Set.Ioo (-(l / 2)) (l / 2) : Set (ℝ × ℝ)) = l ^ 2 := by
      rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, ← ENNReal.ofReal_mul (by linarith), ENNReal.toReal_ofReal (by nlinarith)]
      ring
    unfold kap
    simp only [setIntegral_const, hv, Fintype.sum_bool, smul_eq_mul]
    simp
    ring
end OpIneq
