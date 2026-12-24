/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYTwist.Fold

/-!
# The lowest energy is smallest without field: finite sets of bonds with reflections

`Cut p q`: a reflection of the sites and of the bonds `b = (p b, q b)`; every bond lies in one half or is mapped to itself.
`ground_min`: if every bond is cut by one of the reflections, the lowest energy with ANY data (phase `w`, number `g` on every bond) is at least the
lowest energy without field.  Proof: `halving` (from `rp`), then a minimiser with the fewest bonds that carry a field, in a FINITE set of data.
-/

open Matrix Finset
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace XYT

/-- `e` is the lowest eigenvalue of `K`. -/
def IsLowest {n : Type} [Fintype n] (K : Matrix n n ℂ) (e : ℝ) : Prop :=
  IsLeast {e : ℝ | ∃ v : n → ℂ, v ≠ 0 ∧ K *ᵥ v = (e : ℂ) • v} e

theorem exists_lowest {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] {K : Matrix n n ℂ} (hK : K.IsHermitian) :
    ∃ e : ℝ, (∃ v : n → ℂ, v ≠ 0 ∧ K *ᵥ v = (e : ℂ) • v) ∧ (K - (e : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
  obtain ⟨i, hi⟩ := Finite.exists_min hK.eigenvalues
  refine ⟨hK.eigenvalues i, ⟨⇑(hK.eigenvectorBasis i), ?_, ?_⟩, ?_⟩
  · intro h
    exact hK.eigenvectorBasis.orthonormal.ne_zero i (by ext j; exact congrFun h j)
  · rw [hK.mulVec_eigenvectorBasis i]; ext j; simp
  · have h1 : K - ((hK.eigenvalues i : ℝ) : ℂ) • (1 : Matrix n n ℂ) = (hK.eigenvectorUnitary : Matrix n n ℂ)
        * diagonal (fun j => ((hK.eigenvalues j - hK.eigenvalues i : ℝ) : ℂ)) * (hK.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
      have h2 := hK.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h2
      have h3 : (hK.eigenvectorUnitary : Matrix n n ℂ) * (hK.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 :=
        Unitary.coe_mul_star_self hK.eigenvectorUnitary
      have h4 : diagonal (fun j => ((hK.eigenvalues j - hK.eigenvalues i : ℝ) : ℂ))
          = diagonal (RCLike.ofReal ∘ hK.eigenvalues) - ((hK.eigenvalues i : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
        rw [smul_one_eq_diagonal, diagonal_sub]; congr 1; funext j; simp
      rw [h4, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, h3]
      congr 1
    rw [h1]
    refine PosSemidef.mul_mul_conjTranspose_same (posSemidef_diagonal_iff.2 fun j => ?_) _
    exact_mod_cast sub_nonneg.2 (hi j)

theorem lowest_le {Λ : Type} [Fintype Λ] [DecidableEq Λ] {K : Op Λ} (hK : K.IsHermitian) {e : ℝ} (h : IsLowest K e) (ψ : Cfg Λ → ℂ) :
    e * nrm ψ ≤ (ev ψ K).re := by
  obtain ⟨e', h1, h2⟩ := exists_lowest hK
  have h3 := (Complex.le_def.1 (h2.dotProduct_mulVec_nonneg ψ)).1
  have h4 : star ψ ⬝ᵥ ((K - (e' : ℂ) • (1 : Op Λ)) *ᵥ ψ) = ev ψ K - e' * nrm ψ := by
    rw [← ev_one, ← ev_smul, ← ev_sub]; rfl
  rw [h4, Complex.zero_re, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re] at h3
  have h5 := mul_le_mul_of_nonneg_right (h.2 h1) (nrm_nonneg ψ)
  linarith

section bonds
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- The matrix of one bond. -/
noncomputable def Kb (p q : Λ) (v : ℂ × ℂ) : Op Λ :=
  -(v.1 • ((S p)ᴴ * S q) + (v.1 • ((S p)ᴴ * S q))ᴴ) - (conj v.2 • (S p - v.1 • S q) + (conj v.2 • (S p - v.1 • S q))ᴴ)
    + ((Complex.normSq v.2 : ℝ) : ℂ) • (1 : Op Λ)

theorem Kb_herm (p q : Λ) (v : ℂ × ℂ) : (Kb p q v).IsHermitian := by
  unfold Kb
  refine ((isHermitian_add_transpose_self _).neg.sub (isHermitian_add_transpose_self _)).add ?_
  unfold IsHermitian
  rw [conjTranspose_smul, conjTranspose_one, RCLike.star_def, Complex.conj_ofReal]

theorem ev_Kb (ψ : Cfg Λ → ℂ) (p q : Λ) (v : ℂ × ℂ) : ev ψ (Kb p q v) = (en ψ p q v : ℂ) := by
  unfold Kb en
  simp only [ev_add, ev_sub, ev_neg, ev_conj, ev_smul, ev_one, Complex.add_conj]
  rw [mul_sub, Complex.sub_re, ← mul_assoc]
  push_cast; ring

variable {B : Type} [Fintype B] [DecidableEq B] (p q : B → Λ)

/-- The energy of all bonds. -/
noncomputable def En (d : B → ℂ × ℂ) (ψ : Cfg Λ → ℂ) : ℝ := ∑ b, en ψ (p b) (q b) (d b)

theorem En_lowest (d : B → ℂ × ℂ) : ∃ e : ℝ, (∀ ψ, e * nrm ψ ≤ En p q d ψ) ∧ ∃ ψ, ψ ≠ 0 ∧ En p q d ψ = e * nrm ψ := by
  have hK : (∑ b, Kb (p b) (q b) (d b)).IsHermitian := by
    unfold IsHermitian; rw [conjTranspose_sum]; exact sum_congr rfl fun b _ => Kb_herm _ _ _
  have hE : ∀ ψ, ev ψ (∑ b, Kb (p b) (q b) (d b)) = (En p q d ψ : ℂ) := fun ψ => by
    rw [ev_sum, En, Complex.ofReal_sum]; exact sum_congr rfl fun b _ => ev_Kb _ _ _ _
  obtain ⟨e, ⟨v, hv, hv'⟩, h2⟩ := exists_lowest hK
  refine ⟨e, fun ψ => ?_, v, hv, ?_⟩
  · have h3 := (Complex.le_def.1 (h2.dotProduct_mulVec_nonneg ψ)).1
    have h4 : star ψ ⬝ᵥ (((∑ b, Kb (p b) (q b) (d b)) - (e : ℂ) • (1 : Op Λ)) *ᵥ ψ) = (En p q d ψ : ℂ) - e * nrm ψ := by
      rw [← hE, ← ev_one, ← ev_smul, ← ev_sub]; rfl
    rw [h4, Complex.zero_re, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re] at h3
    linarith
  · have h3 : ev v (∑ b, Kb (p b) (q b) (d b)) = e * nrm v := by
      rw [← ev_one, ← ev_smul]; unfold ev; rw [hv', smul_mulVec, one_mulVec]
    rw [hE] at h3; exact_mod_cast h3

/-- A reflection of sites and bonds that cuts the system into two halves. -/
structure Cut (p q : B → Λ) extends Fold Λ where
  ρ : B → B
  ρρ : ∀ b, ρ (ρ b) = b
  rev : B → Bool
  ends : ∀ b, if rev b = true then p (ρ b) = r (q b) ∧ q (ρ b) = r (p b) else p (ρ b) = r (p b) ∧ q (ρ b) = r (q b)
  split : ∀ b, left (p b) = left (q b) ∨ (q b = r (p b) ∧ ρ b = b)

namespace Cut
variable {p q} (C : Cut p q) (d : B → ℂ × ℂ)

/-- The data of the mirror image. -/
noncomputable def mir (b : B) : ℂ × ℂ := if C.rev b = true then flip (d (C.ρ b)) else d (C.ρ b)
/-- The left half and its mirror image; no field on the bonds that cross. -/
noncomputable def dL (b : B) : ℂ × ℂ :=
  if C.left (p b) = C.left (q b) then (if C.left (p b) = true then d b else C.mir d b) else (1, 0)
noncomputable def dR (b : B) : ℂ × ℂ :=
  if C.left (p b) = C.left (q b) then (if C.left (p b) = true then C.mir d b else d b) else (1, 0)

variable {d}

omit [Fintype Λ] [DecidableEq Λ] [Fintype B] [DecidableEq B] in
theorem side_ρ (b : B) (h : C.left (p b) = C.left (q b)) : C.left (p (C.ρ b)) = !C.left (p b) ∧ C.left (q (C.ρ b)) = !C.left (p b) := by
  have h1 := C.ends b
  split_ifs at h1
  · rw [h1.1, h1.2, C.left_r, C.left_r, h]; exact ⟨rfl, rfl⟩
  · rw [h1.1, h1.2, C.left_r, C.left_r, h]; exact ⟨rfl, rfl⟩

omit [Fintype B] [DecidableEq B] in
theorem en_mir (hpq : ∀ b, p b ≠ q b) (hd : ∀ b, Complex.normSq (d b).1 = 1) {φ : Cfg Λ → ℂ} (h : (C.fold φ).IsHermitian) (b : B)
    (hs : C.left (p b) = C.left (q b)) : en φ (p b) (q b) (C.mir d b) = en φ (p (C.ρ b)) (q (C.ρ b)) (d (C.ρ b)) := by
  have h1 := C.ends b
  unfold mir
  split_ifs at h1 ⊢
  · rw [h1.1, h1.2, C.mirror h (hpq b).symm hs.symm, en_flip _ _ _ (hd _)]
  · rw [h1.1, h1.2, C.mirror h (hpq b) hs]

theorem flip_zero : flip (1, 0) = (1, 0) := by simp [flip]
theorem flip_unit {v : ℂ × ℂ} (hv : Complex.normSq v.1 = 1) : Complex.normSq (flip v).1 = 1 := by simp only [flip, Complex.normSq_conj, hv]
theorem flip_flip {v : ℂ × ℂ} (hv : Complex.normSq v.1 = 1) : flip (flip v) = v := by
  have h2 : v.1 * conj v.1 = 1 := by rw [Complex.mul_conj, hv]; rfl
  refine Prod.ext (by simp [flip]) ?_
  simp only [flip, map_mul, Complex.conj_conj]
  linear_combination v.2 * h2

omit [DecidableEq B] in
/-- Two reflected states have together at most twice the energy. -/
theorem halving (hpq : ∀ b, p b ≠ q b) (hd : ∀ b, Complex.normSq (d b).1 = 1) (ψ : Cfg Λ → ℂ) :
    ∃ φ χ : Cfg Λ → ℂ, nrm φ = nrm ψ ∧ nrm χ = nrm ψ ∧ En p q (C.dL d) φ + En p q (C.dR d) χ ≤ 2 * En p q d ψ := by
  obtain ⟨L, R, hL, hR, h1, h2, hP⟩ := polar (C.fold ψ)
  have fL : C.fold (C.unfold L) = L := C.fold_unfold L
  have fR : C.fold (C.unfold R) = R := C.fold_unfold R
  have hL' : (C.fold (C.unfold L)).IsHermitian := by rw [fL]; exact hL
  have hR' : (C.fold (C.unfold R)).IsHermitian := by rw [fR]; exact hR
  have kL : C.fold (C.unfold L) * (C.fold (C.unfold L))ᴴ = C.fold ψ * (C.fold ψ)ᴴ := by rw [fL, hL.eq, h1]
  have kR : (C.fold (C.unfold R))ᴴ * C.fold (C.unfold R) = (C.fold ψ)ᴴ * C.fold ψ := by rw [fR, hR.eq, h2]
  refine ⟨C.unfold L, C.unfold R, ?_, ?_, ?_⟩
  · have : (nrm (C.unfold L) : ℂ) = nrm ψ := by rw [C.nrm_fold, C.nrm_fold, trace_mul_comm, kL, trace_mul_comm]
    exact_mod_cast this
  · have : (nrm (C.unfold R) : ℂ) = nrm ψ := by rw [C.nrm_fold, C.nrm_fold, kR]
    exact_mod_cast this
  · let f : B → ℝ := fun b => en ψ (p b) (q b) (d b)
    have h3 : ∑ b, f (C.ρ b) = ∑ b, f b := Equiv.sum_comp (Function.Involutive.toPerm C.ρ C.ρρ) f
    have h4 : 2 * En p q d ψ = ∑ b, (f b + f (C.ρ b)) := by rw [sum_add_distrib, h3, En]; ring
    rw [h4, En, En, ← sum_add_distrib]
    refine sum_le_sum fun b _ => ?_
    unfold dL dR
    by_cases hs : C.left (p b) = C.left (q b)
    · rw [if_pos hs, if_pos hs]
      obtain ⟨s1, s2⟩ := C.side_ρ b hs
      by_cases hp : C.left (p b) = true
      · rw [if_pos hp, if_pos hp, C.same_left kL hp (hs ▸ hp), C.en_mir hpq hd hR' b hs,
          C.same_right kR (by rw [s1, hp]; decide) (by rw [s2, hp]; decide) (hpq _)]
      · have hp' : C.left (p b) = false := by simpa using hp
        rw [if_neg hp, if_neg hp, C.same_right kR hp (hs ▸ hp) (hpq _), C.en_mir hpq hd hL' b hs,
          C.same_left kL (by rw [s1, hp']; decide) (by rw [s2, hp']; decide), add_comm]
    · rw [if_neg hs, if_neg hs]
      obtain ⟨e1, e2⟩ := (C.split b).resolve_left hs
      have e3 : f b + f (C.ρ b) = 2 * f b := by rw [e2]; ring
      rw [e3]
      by_cases hp : C.left (p b) = true
      · show en _ (p b) (q b) _ + en _ (p b) (q b) _ ≤ 2 * en ψ (p b) (q b) (d b)
        rw [e1]; exact C.cross_aux hL hR h1 hP hp (hd b)
      · have hq : C.left (q b) = true := by rw [e1, C.left_r]; simpa using hp
        have e4 : p b = C.r (q b) := by rw [e1, C.rr]
        have h1u : Complex.normSq ((1, 0) : ℂ × ℂ).1 = 1 := by simp
        show en _ (p b) (q b) _ + en _ (p b) (q b) _ ≤ 2 * en ψ (p b) (q b) (d b)
        rw [← en_flip _ (p b) (q b) h1u, ← en_flip _ (p b) (q b) h1u, ← en_flip _ (p b) (q b) (hd b), flip_zero, e4]
        exact C.cross_aux hL hR h1 hP hq (flip_unit (hd b))
end Cut

open Classical in
/-- The number of bonds that carry a field. -/
noncomputable def nz (d : B → ℂ × ℂ) : ℕ := ∑ b, if d b = (1, 0) then 0 else 1

omit [Fintype Λ] [DecidableEq Λ] [DecidableEq B] in
theorem Cut.count {p q : B → Λ} (C : Cut p q) (d : B → ℂ × ℂ) (b₀ : B) (h : C.left (p b₀) ≠ C.left (q b₀)) (h0 : d b₀ ≠ (1, 0)) :
    nz (C.dL d) + nz (C.dR d) < 2 * nz d := by
  classical
  let f : B → ℕ := fun b => if d b = (1, 0) then 0 else 1
  have h3 : ∑ b, f (C.ρ b) = ∑ b, f b := Equiv.sum_comp (Function.Involutive.toPerm C.ρ C.ρρ) f
  have h4 : 2 * nz d = ∑ b, (f b + f (C.ρ b)) := by
    rw [sum_add_distrib, h3, two_mul]; congr 1 <;> · unfold nz; exact sum_congr rfl fun b _ => by simp only [f]
  have hm : ∀ b, (if C.mir d b = (1, 0) then 0 else 1) ≤ f (C.ρ b) := fun b => by
    simp only [f]
    by_cases e : d (C.ρ b) = (1, 0)
    · have : C.mir d b = (1, 0) := by unfold Cut.mir; rw [e, Cut.flip_zero, ite_self]
      rw [if_pos this, if_pos e]
    · rw [if_neg e]; split_ifs <;> omega
  rw [h4]; unfold nz; rw [← sum_add_distrib]
  refine sum_lt_sum (fun b _ => ?_) ⟨b₀, mem_univ _, ?_⟩
  · unfold Cut.dL Cut.dR
    by_cases hs : C.left (p b) = C.left (q b)
    · rw [if_pos hs, if_pos hs]
      by_cases hp : C.left (p b) = true
      · rw [if_pos hp, if_pos hp]; exact Nat.add_le_add_left (hm b) _
      · rw [if_neg hp, if_neg hp, add_comm]; exact Nat.add_le_add_left (hm b) _
    · rw [if_neg hs, if_neg hs, if_pos rfl]; exact Nat.zero_le _
  · unfold Cut.dL Cut.dR
    rw [if_neg h, if_neg h, if_pos rfl]
    simp only [f]; rw [if_neg h0]; omega

/-- **The field raises the lowest energy.** -/
theorem ground_min {p q : B → Λ} (hpq : ∀ b, p b ≠ q b) {ι : Type} (C : ι → Cut p q)
    (cov : ∀ b, ∃ i, (C i).left (p b) ≠ (C i).left (q b)) (d : B → ℂ × ℂ) (hd : ∀ b, Complex.normSq (d b).1 = 1)
    {e₀ : ℝ} (h₀ : ∀ ψ, e₀ * nrm ψ ≤ En p q (fun _ => (1, 0)) ψ) (ψ : Cfg Λ → ℂ) : e₀ * nrm ψ ≤ En p q d ψ := by
  classical
  choose E hE hE' using En_lowest (Λ := Λ) p q
  let V : Finset (ℂ × ℂ) := insert (1, 0) (univ.image d ∪ univ.image fun b => flip (d b))
  have hV1 : ∀ v ∈ V, Complex.normSq v.1 = 1 := by
    intro v hv
    simp only [V, mem_insert, mem_union, mem_image, mem_univ, true_and] at hv
    rcases hv with rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩
    · simp
    · exact hd b
    · exact Cut.flip_unit (hd b)
  have hV2 : ∀ v ∈ V, flip v ∈ V := by
    intro v hv
    simp only [V, mem_insert, mem_union, mem_image, mem_univ, true_and] at hv ⊢
    rcases hv with rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl Cut.flip_zero
    · exact Or.inr (Or.inr ⟨b, rfl⟩)
    · exact Or.inr (Or.inl ⟨b, (Cut.flip_flip (hd b)).symm⟩)
  let T : Finset (B → ℂ × ℂ) := Fintype.piFinset fun _ => V
  have hT : ∀ d', d' ∈ T ↔ ∀ b, d' b ∈ V := fun d' => Fintype.mem_piFinset
  have hdT : d ∈ T := (hT d).2 fun b => by simp [V]
  have hmir : ∀ i, ∀ d' ∈ T, ∀ b, (C i).mir d' b ∈ V := by
    intro i d' h b; unfold Cut.mir; split_ifs
    · exact hV2 _ ((hT _).1 h _)
    · exact (hT _).1 h _
  have h10 : ((1, 0) : ℂ × ℂ) ∈ V := mem_insert_self _ _
  have hLT : ∀ i, ∀ d' ∈ T, (C i).dL d' ∈ T := fun i d' h => (hT _).2 fun b => by
    unfold Cut.dL; split_ifs
    · exact (hT _).1 h b
    · exact hmir i d' h b
    · exact h10
  have hRT : ∀ i, ∀ d' ∈ T, (C i).dR d' ∈ T := fun i d' h => (hT _).2 fun b => by
    unfold Cut.dR; split_ifs
    · exact hmir i d' h b
    · exact (hT _).1 h b
    · exact h10
  have half : ∀ i, ∀ d' ∈ T, E ((C i).dL d') + E ((C i).dR d') ≤ 2 * E d' := by
    intro i d' h
    obtain ⟨φ, h0, h1⟩ := hE' d'
    obtain ⟨φ₁, φ₂, n1, n2, h2⟩ := (C i).halving hpq (fun b => hV1 _ ((hT _).1 h b)) φ
    have h3 := hE ((C i).dL d') φ₁
    have h4 := hE ((C i).dR d') φ₂
    rw [n1] at h3; rw [n2] at h4
    have h5 := nrm_pos h0
    refine le_of_mul_le_mul_right ?_ h5
    rw [add_mul, mul_assoc, ← h1]; linarith
  obtain ⟨d₁, hd₁, hmin₁⟩ := exists_min_image T E ⟨d, hdT⟩
  obtain ⟨d₂, hd₂, hmin₂⟩ := exists_min_image (T.filter fun d' => E d' = E d₁) nz ⟨d₁, mem_filter.2 ⟨hd₁, rfl⟩⟩
  rw [mem_filter] at hd₂
  have hz : d₂ = fun _ => (1, 0) := by
    by_contra hne
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hne
    obtain ⟨i, hi⟩ := cov b
    have a1 := half i d₂ hd₂.1
    have a2 := hmin₁ _ (hLT i d₂ hd₂.1)
    have a3 := hmin₁ _ (hRT i d₂ hd₂.1)
    rw [hd₂.2] at a1
    have a4 := hmin₂ _ (mem_filter.2 ⟨hLT i d₂ hd₂.1, by linarith⟩)
    have a5 := hmin₂ _ (mem_filter.2 ⟨hRT i d₂ hd₂.1, by linarith⟩)
    have a6 := (C i).count d₂ b hi hb
    omega
  have h1 : E (fun _ => (1, 0)) ≤ E d := by rw [← hz, hd₂.2]; exact hmin₁ d hdT
  have h2 : e₀ ≤ E (fun _ => (1, 0)) := by
    obtain ⟨φ, h0, h3⟩ := hE' fun _ => (1, 0)
    have := h₀ φ
    rw [h3] at this
    exact le_of_mul_le_mul_right this (nrm_pos h0)
  exact (mul_le_mul_of_nonneg_right (h2.trans h1) (nrm_nonneg ψ)).trans (hE d ψ)
end bonds
end XYT
