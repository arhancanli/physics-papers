import Heat.Main

/-!
# Checks that the statement is not empty

`fock`: the theorem for the electrons of the Fock space, without a premise on the operators. `ham_self_K`: the Hamiltonian is self-adjoint for every `K`;
`partition_pos`: `Tr e^{-H/T} > 0`; `good_proj`: the `P_v` are commuting orthogonal projections; `pair_ne`: `q_v P_v` is not zero; for the spins see `spin₁_herm`,
`spin₂_herm`, `spin_real` in `Spin.lean`.
-/

open Finset
open scoped symmDiff
open PairOrder (Electrons)

namespace Heat
open Slot

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M L : ℕ} [NeZero L] {c : Orb M L × Bool → H →L[ℂ] H} {vac : H} (he : Electrons c vac)
include he

theorem good_proj (v w : Vertex L) : star (good c v) = good c v ∧ good c v * good c v = good c v ∧ Commute (good c v) (good c w) :=
  ⟨good_star he v, good_idem he v, good_comm he v w⟩

theorem partition_pos [FiniteDimensional ℂ H] (hL : ∀ (v : Vertex L) (j : Fin 3), v ≠ v + unit j) [NeZero M] (J t T : ℝ) (hw : 0 < wv M J T true) (hw0 : 0 ≤ wv M J T false) :
    0 < (LinearMap.trace ℂ H (NormedSpace.exp (-((1 / T : ℝ) : ℂ) • ham c J 0 t) : H →L[ℂ] H).toLinearMap).re := by
  have h := denominator he hL J t T
  change 0 < (Th _).re
  rw [h, Complex.ofReal_re]; exact mul_pos (mul_pos (dim_pos he) (by positivity)) (weight_sum_pos hw hw0)

/-- `q_v` is not zero on the good states of the vertex. -/
theorem pair_ne [NeZero M] (v : Vertex L) : pairOp c v * good c v ≠ 0 := by
  intro h
  have hoe : (orb false 0 : Slot M) ≠ orb true 0 := by simp
  let a : Cf M := ⟨∅ ∆ {orb false 0, orb true 0}, toggle_even _ empty_even _ _ hoe⟩
  have h1 : pairOp c v * X c v a.1 = X c v ∅ := by
    rw [pair_X he, if_pos (by simp [a, toggle_mem]), toggle_toggle]
  have h2 : pairOp c v * good c v * ee c v a a = X c v ∅ * star (X c v a.1) := by rw [mul_assoc, good_ee he]; unfold ee; rw [← mul_assoc, h1]
  rw [h, zero_mul] at h2
  have h3 : X c v ∅ * star (X c v a.1) * X c v a.1 = X c v ∅ := by rw [mul_assoc, X_orth he v a.2 a.2, if_pos rfl, X_vacant he]
  rw [← h2, zero_mul] at h3
  have h4 := X_orth he v (empty_even (M := M)) empty_even
  rw [if_pos rfl, ← h3, mul_zero] at h4
  have h5 : vacant c v vac = vac := vacant_fix he fun s σ => he.vac_zero _
  rw [← h4] at h5
  have := he.vac_norm; rw [← h5] at this; simp at this
end

/-- **The theorem for the Fock space**, where the operators are given explicitly. -/
theorem fock (T t J : ℝ) (ht : 0 < t) (hJ : 40 * t ≤ J) (hT : T / t ∈ Set.Ioc 0 (5 / 2)) : ∃ κ : ℝ, 0 < κ ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → Even L →
    ∀ ρ : Orb 5 L × Bool → ℕ, Function.Injective ρ →
      κ ≤ (∑ x : Vertex L, ∑ y : Vertex L, thermal T (ham (PairOrder.ann ρ) J 0 t) (star (pairOp (PairOrder.ann ρ) x) * pairOp (PairOrder.ann ρ) y)) / ((L : ℝ) ^ 3) ^ 2 := by
  obtain ⟨κ, h0, L₀, h⟩ := pairOrderAboveZero_zero T t J ht hJ hT
  exact ⟨κ, h0, L₀, fun L _ h1 h2 ρ hρ => h L h1 h2 _ _ _ (PairOrder.electrons_fock hρ)⟩

end Heat
