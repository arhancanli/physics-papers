import GDElectron

/-! # Uniqueness of the representation of the anticommutation relations, in matrix form

Two families of real matrices `c`, `d = cᵀ` with the canonical relations on the Fock space of the modes `L` differ by one orthogonal matrix. -/

open Matrix Finset GD

noncomputable section

namespace PG

variable {L : Type} [Fintype L] [LinearOrder L]

theorem toM_mulVec (T : Module.End ℝ (Fock L)) (f : Finset L → ℝ) : toM T *ᵥ f = T f :=
  LinearMap.toMatrix'_mulVec T f

section Rep
variable {m : Type} [Fintype m] [DecidableEq m] {c d : L → Matrix m m ℝ}

theorem exists_vac [Nonempty m] (h : CAR c d) : ∃ v : m → ℝ, v ≠ 0 ∧ ∀ y, c y *ᵥ v = 0 := by
  have key : ∀ s : Finset L, ∃ v : m → ℝ, v ≠ 0 ∧ ∀ y ∈ s, c y *ᵥ v = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 1, fun h => one_ne_zero (congrFun h (Classical.arbitrary m)), by simp⟩
    | insert a s _ ih =>
      obtain ⟨v, hv, hs⟩ := ih
      by_cases ha : c a *ᵥ v = 0
      · refine ⟨v, hv, fun y hy => ?_⟩
        rcases mem_insert.1 hy with rfl | hy
        · exact ha
        · exact hs y hy
      · refine ⟨c a *ᵥ v, ha, fun y hy => ?_⟩
        have h1 : c y * c a = - (c a * c y) := eq_neg_of_add_eq_zero_left (h.cc y a)
        rw [mulVec_mulVec, h1, neg_mulVec, ← mulVec_mulVec]
        rcases mem_insert.1 hy with rfl | hy
        · have h2 : c y * c y = 0 := by
            have h3 := h.cc y y
            have : (2 : ℝ) • (c y * c y) = 0 := by rw [two_smul]; exact h3
            exact (smul_eq_zero.1 this).resolve_left two_ne_zero
          rw [mulVec_mulVec, h2, zero_mulVec, neg_zero]
        · rw [hs y hy, mulVec_zero, neg_zero]
  obtain ⟨v, hv, h1⟩ := key univ
  exact ⟨v, hv, fun y => h1 y (mem_univ y)⟩

/-- The state `d_{i₁} ⋯ d_{i_k} Ω`, `i₁ < ⋯ < i_k` the elements of `ξ`. -/
def st (d : L → Matrix m m ℝ) (Ω : m → ℝ) (ξ : Finset L) : m → ℝ := ((ξ.sort (· ≤ ·)).map d).prod *ᵥ Ω

theorem st_empty (d : L → Matrix m m ℝ) (Ω : m → ℝ) : st d Ω ∅ = Ω := by simp [st]

theorem st_insert (d : L → Matrix m m ℝ) (Ω : m → ℝ) {a : L} {s : Finset L} (h : ∀ x ∈ s, a < x) :
    st d Ω (insert a s) = d a *ᵥ st d Ω s := by
  unfold st
  rw [sort_insert (· ≤ ·) (fun b hb => (h b hb).le) (fun ha => lt_irrefl a (h a ha)), List.map_cons, List.prod_cons, mulVec_mulVec]

theorem sg_min {a : L} {s : Finset L} (h : ∀ x ∈ s, a ≤ x) : sg a s = 1 := by
  unfold sg below
  rw [filter_eq_empty_iff.2 (fun x hx => (h x hx).not_gt)]; simp

theorem sg_insert_lt {a y : L} {s : Finset L} (ha : a ∉ s) (h : a < y) : sg y (insert a s) = - sg y s := by
  unfold sg below
  rw [filter_insert, ite_eq_left h, card_insert_of_notMem (by simp [ha]), pow_succ]; ring

/-- Action of the operators on the states: the same formulas as in the Fock space. -/
theorem st_action (h : CAR c d) {Ω : m → ℝ} (hΩ : ∀ y, c y *ᵥ Ω = 0) (ξ : Finset L) : ∀ y,
    d y *ᵥ st d Ω ξ = (if y ∈ ξ then 0 else sg y ξ • st d Ω (insert y ξ)) ∧
    c y *ᵥ st d Ω ξ = (if y ∈ ξ then sg y ξ • st d Ω (ξ.erase y) else 0) := by
  induction ξ using Finset.induction_on_min with
  | empty =>
    intro y
    have h1 : st d Ω (insert y ∅) = d y *ᵥ st d Ω ∅ := st_insert d Ω (by simp)
    rw [ite_eq_right (notMem_empty y), ite_eq_right (notMem_empty y), h1, sg_min (by simp), one_smul, st_empty]
    exact ⟨rfl, hΩ y⟩
  | insert a s has ih =>
    have hns : a ∉ s := fun ha => lt_irrefl a (has a ha)
    have hsq : d a * d a = 0 := by
      have : (2 : ℝ) • (d a * d a) = 0 := by rw [two_smul]; exact h.dd a a
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    intro y
    rcases lt_trichotomy y a with hy | hy | hy
    · -- `y` below all elements
      have hmin : ∀ x ∈ insert a s, y < x := fun x hx => by
        rcases mem_insert.1 hx with rfl | hx
        · exact hy
        · exact hy.trans (has x hx)
      have hyn : y ∉ insert a s := fun h3 => lt_irrefl y (hmin y h3)
      have hys : y ∉ s := fun h3 => hyn (mem_insert_of_mem h3)
      rw [ite_eq_right hyn, ite_eq_right hyn, sg_min (fun x hx => (hmin x hx).le), one_smul, st_insert d Ω hmin]
      refine ⟨rfl, ?_⟩
      have h1 : c y * d a = - (d a * c y) := by
        have := h.cd y a; rw [ite_eq_right hy.ne] at this; exact eq_neg_of_add_eq_zero_left this
      rw [st_insert d Ω has, mulVec_mulVec, h1, neg_mulVec, ← mulVec_mulVec, (ih y).2, ite_eq_right hys, mulVec_zero, neg_zero]
    · subst hy
      rw [ite_eq_left (mem_insert_self y s), ite_eq_left (mem_insert_self y s), st_insert d Ω has]
      refine ⟨by rw [mulVec_mulVec, hsq, zero_mulVec], ?_⟩
      have h1 : c y * d y = 1 - d y * c y := by
        have := h.cd y y; rw [ite_eq_left rfl] at this; exact eq_sub_of_add_eq this
      rw [mulVec_mulVec, h1, sub_mulVec, one_mulVec, ← mulVec_mulVec, (ih y).2, ite_eq_right hns, mulVec_zero, sub_zero, erase_insert hns,
        sg_min (fun x hx => by
          rcases mem_insert.1 hx with rfl | hx
          · exact le_rfl
          · exact (has x hx).le), one_smul]
    · have h1 : c y * d a = - (d a * c y) := by
        have := h.cd y a; rw [ite_eq_right hy.ne'] at this; exact eq_neg_of_add_eq_zero_left this
      have h2 : d y * d a = - (d a * d y) := eq_neg_of_add_eq_zero_left (h.dd y a)
      have hmem : y ∈ insert a s ↔ y ∈ s := by rw [mem_insert]; exact ⟨fun h3 => h3.resolve_left hy.ne', Or.inr⟩
      rw [st_insert d Ω has, mulVec_mulVec, mulVec_mulVec, h1, h2, neg_mulVec, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
        (ih y).1, (ih y).2, sg_insert_lt hns hy]
      by_cases hys : y ∈ s
      · rw [ite_eq_left hys, ite_eq_left hys, ite_eq_left (hmem.2 hys), ite_eq_left (hmem.2 hys), mulVec_zero, neg_zero]
        refine ⟨rfl, ?_⟩
        rw [mulVec_smul, ← st_insert d Ω (fun x hx => has x (mem_of_mem_erase hx)), erase_insert_of_ne hy.ne, neg_smul]
      · rw [ite_eq_right hys, ite_eq_right hys, ite_eq_right (fun h3 => hys (hmem.1 h3)), ite_eq_right (fun h3 => hys (hmem.1 h3)), mulVec_zero, neg_zero]
        refine ⟨?_, rfl⟩
        rw [mulVec_smul, ← st_insert d Ω (fun x hx => by
          rcases mem_insert.1 hx with rfl | hx
          · exact hy
          · exact has x hx), show insert a (insert y s) = insert y (insert a s) by ext z; simp only [mem_insert]; tauto, neg_smul]

end Rep

/-- In the Fock space itself the states are the basis vectors. -/
theorem st_fock (ξ : Finset L) : st (dM : L → _) (Pi.single ∅ 1) ξ = Pi.single ξ 1 := by
  induction ξ using Finset.induction_on_min with
  | empty => exact st_empty _ _
  | insert a s has ih =>
    have hns : a ∉ s := fun ha => lt_irrefl a (has a ha)
    rw [st_insert _ _ has, ih]
    unfold dM
    rw [toM_mulVec]
    funext η
    rw [cr_apply, Pi.single_apply, Pi.single_apply]
    by_cases ha : a ∈ η
    · by_cases he : η.erase a = s
      · have : η = insert a s := by rw [← he, insert_erase ha]
        rw [ite_eq_left ha, ite_eq_left he, ite_eq_left this, this, sg_min (fun x hx => by
          rcases mem_insert.1 hx with rfl | hx
          · exact le_rfl
          · exact (has x hx).le), mul_one]
      · have : η ≠ insert a s := fun h3 => he (by rw [h3, erase_insert hns])
        rw [ite_eq_left ha, ite_eq_right he, ite_eq_right this, mul_zero]
    · have : η ≠ insert a s := fun h3 => ha (by rw [h3]; exact mem_insert_self _ _)
      rw [ite_eq_right ha, ite_eq_right this]

theorem cM_vac (y : L) : cM y *ᵥ (Pi.single ∅ 1 : Finset L → ℝ) = 0 := by
  unfold cM
  rw [toM_mulVec]
  funext η
  rw [an_apply, Pi.single_apply, ite_eq_right (insert_ne_empty y η)]
  simp

/-- **Uniqueness of the representation.**  Real matrices `c`, `d = cᵀ` on the Fock space with the canonical relations come from the standard ones by an
orthogonal matrix. -/
theorem car_orthogonal {c d : L → Matrix (Finset L) (Finset L) ℝ} (h : CAR c d) (ht : ∀ y, (c y)ᵀ = d y)
    (htM : ∀ y : L, (cM y)ᵀ = dM y) :
    ∃ U : Matrix (Finset L) (Finset L) ℝ, U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ (∀ y, U * cM y = c y * U) ∧ ∀ y, U * dM y = d y * U := by
  obtain ⟨v, hv, hv0⟩ := exists_vac h
  have hvv : 0 < v ⬝ᵥ v := lt_of_le_of_ne (sum_nonneg fun j _ => mul_self_nonneg _) fun h0 => hv (dotProduct_self_eq_zero.1 h0.symm)
  let Ω : Finset L → ℝ := (Real.sqrt (v ⬝ᵥ v))⁻¹ • v
  have hΩ : ∀ y, c y *ᵥ Ω = 0 := fun y => by simp only [Ω]; rw [mulVec_smul, hv0, smul_zero]
  have hΩ1 : Ω ⬝ᵥ Ω = 1 := by
    simp only [Ω]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hvv.le, inv_mul_cancel₀ hvv.ne']
  let U : Matrix (Finset L) (Finset L) ℝ := Matrix.of fun j ξ => st d Ω ξ j
  have hU : ∀ ξ, U *ᵥ Pi.single ξ 1 = st d Ω ξ := fun ξ => by
    rw [mulVec_single_one]; rfl
  have a1 := st_action h hΩ
  have a2 := st_action (CAR_M (L := L)) cM_vac
  have hc : ∀ y, U * cM y = c y * U := fun y => by
    refine Matrix.ext_of_mulVec_single fun ξ => ?_
    have h2 := (a2 ξ y).2
    rw [st_fock] at h2
    rw [← mulVec_mulVec, ← mulVec_mulVec, hU, h2, (a1 ξ y).2]
    split_ifs
    · rw [mulVec_smul, st_fock, hU]
    · rw [mulVec_zero]
  have hd : ∀ y, U * dM y = d y * U := fun y => by
    refine Matrix.ext_of_mulVec_single fun ξ => ?_
    have h2 := (a2 ξ y).1
    rw [st_fock] at h2
    rw [← mulVec_mulVec, ← mulVec_mulVec, hU, h2, (a1 ξ y).1]
    split_ifs
    · rw [mulVec_zero]
    · rw [mulVec_smul, st_fock, hU]
  have hdt : ∀ y, (d y)ᵀ = c y := fun y => by rw [← ht, transpose_transpose]
  have hdtM : ∀ y : L, (dM y)ᵀ = cM y := fun y => by rw [← htM, transpose_transpose]
  have gc : ∀ y, Uᵀ * U * cM y = cM y * (Uᵀ * U) := fun y => by
    have h3 := congrArg transpose (hd y)
    rw [transpose_mul, transpose_mul, hdt, hdtM] at h3
    rw [mul_assoc, hc, ← mul_assoc, ← h3, mul_assoc]
  have gd : ∀ y, Uᵀ * U * dM y = dM y * (Uᵀ * U) := fun y => by
    have h3 := congrArg transpose (hc y)
    rw [transpose_mul, transpose_mul, ht, htM] at h3
    rw [mul_assoc, hd, ← mul_assoc, ← h3, mul_assoc]
  have g0 : (Uᵀ * U) *ᵥ (Pi.single ∅ 1 : Finset L → ℝ) = Pi.single ∅ 1 := by
    set f := (Uᵀ * U) *ᵥ (Pi.single ∅ 1 : Finset L → ℝ) with hf
    have k1 : ∀ y, cM y *ᵥ f = 0 := fun y => by
      rw [hf, mulVec_mulVec, ← gc, ← mulVec_mulVec, cM_vac, mulVec_zero]
    funext η
    rw [Pi.single_apply]
    split_ifs with hη
    · subst hη
      rw [hf, mulVec_single_one]
      show (Uᵀ * U) ∅ ∅ = 1
      have : (Uᵀ * U) ∅ ∅ = Ω ⬝ᵥ Ω := by
        rw [mul_apply]
        refine sum_congr rfl fun j _ => ?_
        show st d Ω ∅ j * st d Ω ∅ j = _
        rw [st_empty]
      rw [this, hΩ1]
    · obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 hη
      have k2 := congrFun (k1 y) (η.erase y)
      unfold cM at k2
      rw [toM_mulVec, an_apply, ite_eq_right (notMem_erase y η), insert_erase hy] at k2
      have k3 := sg_sq y (η.erase y)
      have : sg y (η.erase y) ≠ 0 := fun h0 => by rw [h0] at k3; norm_num at k3
      exact (mul_eq_zero.1 k2).resolve_left this
  have g1 : Uᵀ * U = 1 := by
    refine Matrix.ext_of_mulVec_single fun ξ => ?_
    rw [one_mulVec]
    induction ξ using Finset.induction_on_min with
    | empty => exact g0
    | insert a s has ih =>
      rw [← st_fock, st_insert _ _ has, mulVec_mulVec, gd, ← mulVec_mulVec, st_fock, ih]
  exact ⟨U, mul_eq_one_comm.1 g1, g1, hc, hd⟩

end PG
