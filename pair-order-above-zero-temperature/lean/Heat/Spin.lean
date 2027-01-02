import Heat.StageOne

/-!
# The total spin of `M` spins `1/2` satisfies the hypotheses of the infrared bound

`spin₁ M`, `spin₂ M`: the first and second component of the total spin on the space of the configurations `Fin M → Bool`. They are Hermitian and every
product of them has a real trace: complex conjugation and the exchange of up and down have the same effect on both matrices.
-/

open Finset Matrix

namespace Heat

/-- `σ¹ / 2`. -/
noncomputable def half₁ : Matrix Bool Bool ℂ := fun a b => if a = b then 0 else 1 / 2
/-- `σ² / 2`. -/
noncomputable def half₂ : Matrix Bool Bool ℂ := fun a b => if a = b then 0 else if a = true then -(Complex.I / 2) else Complex.I / 2
/-- The total spin, first component. -/
noncomputable def spin₁ (M : ℕ) : Matrix (Fin M → Bool) (Fin M → Bool) ℂ := ∑ i, site i half₁
/-- The total spin, second component. -/
noncomputable def spin₂ (M : ℕ) : Matrix (Fin M → Bool) (Fin M → Bool) ℂ := ∑ i, site i half₂

theorem half₁_herm : half₁.IsHermitian := by ext a b; cases a <;> cases b <;> simp [half₁]
theorem half₂_herm : half₂.IsHermitian := by ext a b; cases a <;> cases b <;> simp [half₂] <;> ring

theorem site_herm' {V s : Type} [Fintype V] [DecidableEq V] [Fintype s] [DecidableEq s] {S : Matrix s s ℂ} (hS : S.IsHermitian) (x : V) : (site x S).IsHermitian := by
  ext η ζ; rw [conjTranspose_apply]; unfold site
  by_cases h : ∀ y, y ≠ x → η y = ζ y
  · rw [if_pos h, if_pos fun y hy => (h y hy).symm]; exact congrFun (congrFun hS (η x)) (ζ x)
  · rw [if_neg h, if_neg fun h' => h fun y hy => (h' y hy).symm, star_zero]

theorem spin₁_herm (M : ℕ) : (spin₁ M).IsHermitian := by
  unfold spin₁ Matrix.IsHermitian; rw [conjTranspose_sum]; exact sum_congr rfl fun i _ => (site_herm' half₁_herm i).eq
theorem spin₂_herm (M : ℕ) : (spin₂ M).IsHermitian := by
  unfold spin₂ Matrix.IsHermitian; rw [conjTranspose_sum]; exact sum_congr rfl fun i _ => (site_herm' half₂_herm i).eq

/-- If conjugation acts on both matrices like a relabelling of the basis, all traces of products are real. -/
theorem realTraces_of {s : Type} [Fintype s] [DecidableEq s] {S₁ S₂ : Matrix s s ℂ} (e : s ≃ s) (h1 : S₁.map (starRingEnd ℂ) = S₁.submatrix e e)
    (h2 : S₂.map (starRingEnd ℂ) = S₂.submatrix e e) : RealTraces S₁ S₂ := by
  intro l
  have key : ∀ l : List Bool, ((l.map fun a : Bool => if a then S₁ else S₂).prod).map (starRingEnd ℂ) = ((l.map fun a : Bool => if a then S₁ else S₂).prod).submatrix e e := by
    intro l; induction l with
    | nil => simp only [List.map_nil, List.prod_nil]; rw [Matrix.map_one _ (map_zero _) (map_one _), submatrix_one_equiv]
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, Matrix.map_mul, ih, ← submatrix_mul_equiv _ _ e e e]; congr 1
      cases a
      · simpa using h2
      · simpa using h1
  have h := congrArg Matrix.trace (key l)
  rw [trace_submatrix_equiv'] at h
  refine Complex.conj_eq_iff_im.1 (Eq.trans ?_ h)
  unfold Matrix.trace; rw [map_sum]; rfl
where
  trace_submatrix_equiv' {s : Type} [Fintype s] {A : Matrix s s ℂ} {e : s ≃ s} : (A.submatrix e e).trace = A.trace := by
    unfold Matrix.trace; exact Equiv.sum_comp e fun i => A i i

theorem spin_real (M : ℕ) : RealTraces (spin₁ M) (spin₂ M) := by
  let e : (Fin M → Bool) ≃ (Fin M → Bool) := (show Function.Involutive fun (η : Fin M → Bool) i => !η i from fun η => by funext i; simp).toPerm
  have he : ∀ (S : Matrix Bool Bool ℂ) (_ : ∀ a b, (starRingEnd ℂ) (S a b) = S (!a) (!b)) (i : Fin M), (site i S).map (starRingEnd ℂ) = (site i S).submatrix e e := by
    intro S hS i; ext η ζ
    rw [Matrix.map_apply, submatrix_apply]; unfold site
    have e1 : ∀ (η : Fin M → Bool) y, e η y = !η y := fun _ _ => rfl
    simp only [e1]
    have this : (∀ y, y ≠ i → (!η y) = !ζ y) ↔ ∀ y, y ≠ i → η y = ζ y := by simp
    by_cases h : ∀ y, y ≠ i → η y = ζ y
    · rw [if_pos h, if_pos (this.2 h)]; exact hS _ _
    · rw [if_neg h, if_neg fun h' => h (this.1 h')]; exact map_zero _
  have hs : ∀ (S : Matrix Bool Bool ℂ) (_ : ∀ a b, (starRingEnd ℂ) (S a b) = S (!a) (!b)),
      (∑ i : Fin M, site i S).map (starRingEnd ℂ) = (∑ i : Fin M, site i S).submatrix e e := by
    intro S hS; ext η ζ
    rw [Matrix.map_apply, submatrix_apply, Matrix.sum_apply, Matrix.sum_apply, map_sum]
    exact sum_congr rfl fun i _ => congrFun (congrFun (he S hS i) η) ζ
  have c2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
  refine realTraces_of e (hs half₁ ?_) (hs half₂ ?_)
  · intro a b; cases a <;> cases b <;> simp [half₁, c2]
  · intro a b; cases a <;> cases b <;> simp [half₂, c2] <;> ring

end Heat
