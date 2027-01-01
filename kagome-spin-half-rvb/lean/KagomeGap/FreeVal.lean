import KagomeGap.KernAll

/-! **WARNING: `cols` and `rows` say nothing as long as `val` is free.** In `gap_from_LT'` the sets `val p` and the depths `dep p` are
arbitrary. `free_cols`, `free_rows`: for `val p` = ALL positive numbers and `dep` = the identity both premises hold, with no property of the
tensors at all (`overlap_free` holds for any two subspaces). Only (LT) fails then (`free_not_LT`). So this is the example in which all
premises but (LT) hold at once, and the reason why `cols`, `rows` count only for the CONCRETE `val` of Line.lean. -/

namespace KagomeGap
open Real

/-- two subspaces commute in a suitable metric -/
theorem adapted {W : Type*} [AddCommGroup W] [Module ℂ W] (K₁ K₂ : Submodule ℂ W) :
    ∃ p : W →ₗ[ℂ] W, (∀ v, p v ∈ K₁) ∧ (∀ v ∈ K₁, p v = v) ∧ ∀ v ∈ K₂, p v ∈ K₁ ⊓ K₂ := by
  obtain ⟨I', hI⟩ := exists_isCompl (K₁ ⊓ K₂)
  have hB : Disjoint K₁ (K₂ ⊓ I') := by
    rw [disjoint_iff, ← inf_assoc]; exact disjoint_iff.1 hI.disjoint
  have hs : (K₁ ⊓ K₂) ⊔ (K₂ ⊓ I') = K₂ := by
    rw [inf_comm K₂ I', ← sup_inf_assoc_of_le I' (inf_le_right : K₁ ⊓ K₂ ≤ K₂), hI.sup_eq_top, top_inf_eq]
  obtain ⟨C, hC⟩ := exists_isCompl (K₁ ⊔ (K₂ ⊓ I'))
  have h : IsCompl K₁ ((K₂ ⊓ I') ⊔ C) := ⟨hB.disjoint_sup_right_of_disjoint_sup_left hC.disjoint, by
    rw [codisjoint_iff, ← sup_assoc]; exact hC.sup_eq_top⟩
  refine ⟨K₁.subtype ∘ₗ K₁.linearProjOfIsCompl _ h, fun v => (K₁.linearProjOfIsCompl _ h v).2, fun v hv => ?_, fun v hv => ?_⟩
  · exact congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left h ⟨v, hv⟩)
  · rw [← hs] at hv
    obtain ⟨i, hi, c, hc, rfl⟩ := Submodule.mem_sup.1 hv
    have e1 : K₁.linearProjOfIsCompl _ h i = ⟨i, hi.1⟩ := Submodule.linearProjOfIsCompl_apply_left h ⟨i, hi.1⟩
    have e2 : K₁.linearProjOfIsCompl _ h c = 0 := (Submodule.linearProjOfIsCompl_apply_eq_zero_iff h).2 (Submodule.mem_sup_left hc)
    rw [LinearMap.comp_apply, map_add, e1, e2, add_zero]; exact hi

/-- with all positive numbers as `val` every pair of projections is an `Overlap` -/
theorem overlap_free {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] (K₁ K₂ : Submodule ℂ W)
    {θ w : ℝ} {b : ℕ} (hb : 1 ≤ b) : Overlap (P := ℝ) id (fun _ => Set.Ioi 0) 0 θ 2 b w K₁.starProjection K₂.starProjection
      (K₁ ⊓ K₂).starProjection := by
  obtain ⟨p, p1, p2, p3⟩ := adapted K₁ K₂
  have id1 : ∀ K : Submodule ℂ W, K.map LinearMap.id = K := fun K => Submodule.map_id K
  have pos : ∀ x : W, x ≠ 0 → 0 < ‖p x‖ ^ 2 + ‖x - p x‖ ^ 2 := fun x hx => by
    by_contra h
    have a := sq_nonneg ‖p x‖
    have b := sq_nonneg ‖x - p x‖
    have a0 : p x = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
    have b0 : x - p x = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
    rw [a0, sub_zero] at b0; exact hx b0
  have pos0 : ∀ x : W, x ≠ 0 → 0 < ‖x‖ ^ 2 := fun x hx => by have := norm_pos_iff.2 hx; positivity
  refine ⟨W, W, Unit, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 2,
    fun i x => if i < 2 then ‖x‖ ^ 2 else ‖p x‖ ^ 2 + ‖x - p x‖ ^ 2,
    fun _ => θ * min (min ((0 : ℕ) : ℝ) ((b - 1 - 0 : ℕ) : ℝ)) w, fun _ => 0, LinearMap.id, fun _ v => v, K₁, K₂, fun i => ?_,
    fun i x hx => ?_, fun x x' h h' => ?_, fun i hi h1 x hx => ?_, fun n => ?_, fun i _ => (by omega : 0 < b), fun i _ => le_rfl, by simp,
    Kagome.star_congr (id1 _).symm, Kagome.star_congr (id1 _).symm, Kagome.star_congr (id1 _).symm, fun v hv u hu => ⟨p v, p3 v hv, ?_⟩⟩
  · simp
  · dsimp only; split_ifs
    · exact pos0 x hx
    · exact pos x hx
  · simp [h, h']
  · have a : i = 1 := by omega
    subst a
    exact div_pos (by simpa using pos x hx) (by simpa using pos0 x hx)
  · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  · have e : p (v - u) = p v - u := by rw [map_sub, p2 u hu]
    have e' : p (p v) = p v := p2 _ (p1 v)
    simp only [lt_self_iff_false, if_false, Finset.univ_unique, Finset.sum_singleton, e, map_sub, e']
    have a := sq_nonneg ‖p v - u‖
    have c : v - u - (p v - u) = v - p v := by abel
    rw [c]; simpa using a

namespace Kagome

/-- the energy of `R` has no term that is neither in `X` nor in `Y`, if they share two columns -/
theorem ker_cols {R : Finset Tri} {i a j b l q : ℕ} (h : l + 2 ≤ q) (hq : q ≤ a) :
    (kag R).ker ((kag R).terms i a j b) = (kag R).ker ((kag R).terms i q j b) ⊓ (kag R).ker ((kag R).terms (i + l) (a - l) j b) := by
  have c : ∀ t, (kag R).c1 t ≤ (kag R).c0 t + 2 := fun t => by
    change ((5 + 2 * t.1.1 + t.1.2) / 3).toNat ≤ ((2 * t.1.1 + t.1.2) / 3).toNat + 2; omega
  refine le_antisymm (le_inf ((kag R).ker_mono fun t ht => ?_) ((kag R).ker_mono fun t ht => ?_)) fun x hx t ht => ?_
  · rw [Sys.mem_terms] at ht ⊢; omega
  · rw [Sys.mem_terms] at ht ⊢; omega
  · rw [Sys.mem_terms] at ht
    have := c t
    by_cases k : (kag R).c0 t < i + l
    · exact hx.1 t (by rw [Sys.mem_terms]; omega)
    · exact hx.2 t (by rw [Sys.mem_terms]; omega)

theorem ker_rows {R : Finset Tri} {i a j b l q : ℕ} (h : l + 2 ≤ q) (hq : q ≤ b) :
    (kag R).ker ((kag R).terms i a j b) = (kag R).ker ((kag R).terms i a j q) ⊓ (kag R).ker ((kag R).terms i a (j + l) (b - l)) := by
  have c : ∀ t, (kag R).r1 t ≤ (kag R).r0 t + 2 := fun t => by
    change ((5 + t.1.2 - t.1.1) / 3).toNat ≤ ((t.1.2 - t.1.1) / 3).toNat + 2; omega
  refine le_antisymm (le_inf ((kag R).ker_mono fun t ht => ?_) ((kag R).ker_mono fun t ht => ?_)) fun x hx t ht => ?_
  · rw [Sys.mem_terms] at ht ⊢; omega
  · rw [Sys.mem_terms] at ht ⊢; omega
  · rw [Sys.mem_terms] at ht
    have := c t
    by_cases k : (kag R).r0 t < j + l
    · exact hx.1 t (by rw [Sys.mem_terms]; omega)
    · exact hx.2 t (by rw [Sys.mem_terms]; omega)

/-- `cols` for `val` = all positive numbers -/
theorem free_cols : ∀ (w : ℕ × ℕ) (i a j b l q h : ℕ), i + a ≤ w.1 → j + b ≤ w.2 → 2 ≤ b → q ≤ a → l + h ≤ q → 2 ≤ h →
    let y := kag (para w.1 w.2)
    Overlap (P := ℝ) id (fun _ => Set.Ioi 0) 0 1 2 b (((h : ℝ) - (2 : ℕ)) / 2) (y.Pr (y.terms i q j b)) (y.Pr (y.terms (i + l) (a - l) j b))
      (y.Pr (y.terms i a j b)) := by
  intro w i a j b l q h _ _ hb hq hl hh y
  have e : y.Pr (y.terms i a j b) = _ := star_congr (ker_cols (by omega : l + 2 ≤ q) hq)
  rw [e]; exact overlap_free _ _ (by omega)

/-- `rows` for `val` = all positive numbers -/
theorem free_rows : ∀ (w : ℕ × ℕ) (i a j b l q h : ℕ), i + a ≤ w.1 → j + b ≤ w.2 → 2 ≤ a → q ≤ b → l + h ≤ q → 2 ≤ h →
    let y := kag (para w.1 w.2)
    Overlap (P := ℝ) id (fun _ => Set.Ioi 0) 0 1 2 a (((h : ℝ) - (2 : ℕ)) / 2) (y.Pr (y.terms i a j q)) (y.Pr (y.terms i a (j + l) (b - l)))
      (y.Pr (y.terms i a j b)) := by
  intro w i a j b l q h _ _ ha hq hl hh y
  have e : y.Pr (y.terms i a j b) = _ := star_congr (ker_rows (by omega : l + 2 ≤ q) hq)
  rw [e]; exact overlap_free _ _ (by omega)

/-- and (LT) is false for it -/
theorem free_not_LT : ¬∃ C κ : ℝ, 0 < κ ∧ ∀ p : ℝ, ∀ a ∈ Set.Ioi (0 : ℝ), ∀ b ∈ Set.Ioi (0 : ℝ),
    |Real.log a - Real.log b| ≤ C * Real.exp (-(κ * id p)) := by
  rintro ⟨C, κ, _, h⟩
  have := h 0 (Real.exp (C + 1)) (Real.exp_pos _) 1 (Set.mem_Ioi.2 one_pos)
  rw [Real.log_exp, Real.log_one, id, mul_zero, neg_zero, Real.exp_zero, mul_one, sub_zero] at this
  have := (le_abs_self _).trans this
  linarith
#print axioms free_cols
#print axioms free_rows
end Kagome
end KagomeGap
