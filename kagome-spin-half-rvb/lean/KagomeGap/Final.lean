import KagomeGap.Link
import KagomeGap.Base

/-! **(LT) gives Theorem 2.1 (i)**; three statements about the model are left: `cols`, `rows` (Lemma 4.1 for the tensors), `kern`
(Proposition 2.2 (i)). -/

namespace KagomeGap.Kagome

theorem gap_from_LT {P : Type*} {dep : P → ℝ} {val : P → Set ℝ}
    (H : ∃ C κ : ℝ, 0 < κ ∧ ∀ p, ∀ a ∈ val p, ∀ b ∈ val p, |Real.log a - Real.log b| ≤ C * Real.exp (-(κ * dep p)))
    {A θ : ℝ} (hA : 0 ≤ A) (hθ : 0 < θ) (m h₁ : ℕ)
    (cols : ∀ (w : ℕ × ℕ) (i a j b l q h : ℕ), i + a ≤ w.1 → j + b ≤ w.2 → 2 ≤ b → q ≤ a → l + h ≤ q → h₁ ≤ h →
      let y := kag (para w.1 w.2)
      Overlap dep val A θ m b (((h : ℝ) - h₁) / 2) (y.Pr (y.terms i q j b)) (y.Pr (y.terms (i + l) (a - l) j b)) (y.Pr (y.terms i a j b)))
    (rows : ∀ (w : ℕ × ℕ) (i a j b l q h : ℕ), i + a ≤ w.1 → j + b ≤ w.2 → 2 ≤ a → q ≤ b → l + h ≤ q → h₁ ≤ h →
      let y := kag (para w.1 w.2)
      Overlap dep val A θ m a (((h : ℝ) - h₁) / 2) (y.Pr (y.terms i a j q)) (y.Pr (y.terms i a (j + l) (b - l))) (y.Pr (y.terms i a j b)))
    (kern : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → (kag (para a b)).ker Finset.univ = ground (para a b) (para a b)) :
    GapOnParallelograms :=
  gap_of_LT H hA hθ m h₁ cols rows (fun a b _ _ => base a b) kern

/-- the block `F` itself: one term, so the kernel is `G_F` by definition (`kern` holds for `a = b = 2`) -/
theorem kern_two : (kag (para 2 2)).ker Finset.univ = ground (para 2 2) (para 2 2) := by
  have one : ∀ z ∈ terms (para 2 2), z = (0, 0) := fun z hz => by
    have := term_range hz
    refine Prod.ext ?_ ?_ <;> simp only <;> omega
  have z0 : shift (0, 0) (para 2 2) = para 2 2 := by
    ext t; rw [mem_shift']; simp [mv]
  have mem : ((0, 0) : ℤ × ℤ) ∈ terms (para 2 2) := (mem_terms _ _).2 z0.le
  have t0 : ∀ x : Hilb (para 2 2), term (para 2 2) (0, 0) x = 0 ↔ x ∈ ground (para 2 2) (para 2 2) := fun x => by
    rw [term_apply, sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff, z0]
  ext x
  constructor
  · intro h; exact (t0 x).1 (h ⟨_, mem⟩ (Finset.mem_univ _))
  · rintro h ⟨z, hz⟩ -
    obtain rfl := one z hz
    exact (t0 x).2 h

#print axioms gap_from_LT
#print axioms kern_two
end KagomeGap.Kagome
