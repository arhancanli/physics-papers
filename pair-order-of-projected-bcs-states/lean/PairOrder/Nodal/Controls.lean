import PairOrder.Nodal.Final
import PairOrder.Controls
import PairOrder.Nodal.Kernel

/-!
# The theorem without any premise, and controls

* `nodal_order_fock`: in the Fock space the operators exist, so the theorem is not empty.
* `number_lt`: the mean number of electrons is below `V` for every fugacity, so there is no such state at `δ = 0`; the claim of
  the theorem is false there.
* `grid_polarised`: without the hypothesis `h2` (the extra spin knows nothing of the other sites) the grid lemma is false. For
  polarised electrons the pair of the extra spin and an electron is the same state at every site, and a constant field has no
  error at all.
-/

open Finset Complex

namespace PairOrder.Nodal

/-- **The theorem in the Fock space, without any premise.** -/
theorem nodal_order_fock {δ lam : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (hl : 0 < lam) : ∃ ε > 0, ∃ m > 0, ∃ L₀ : ℕ, ∀ L ≥ L₀, Even L →
    ∀ (D : ℝ) (ξ : Site L → ℝ), 0 < D → (∀ q, lam * energy D ξ q ≤ D) → ∃ z > 0,
      let ψ := projected (fock (Site L)) (fockVac (Site L)) D ξ z
      let A := pairOp (fock (Site L)) D ξ ε
      mean (number (fock (Site L))) ψ = (1 - δ) * L ^ 2 ∧ ψ ≠ 0 ∧ m * L ^ 2 ≤ mean A ψ ∧ (m * L ^ 2) ^ 2 ≤ mean (A * star A) ψ := by
  obtain ⟨ε, e0, m, m0, L₀, h⟩ := nodal_order δ h0 h1 lam hl
  refine ⟨ε, e0, m, m0, L₀, fun L hL hev D ξ hD hE => ?_⟩
  obtain ⟨⟨z, z0, hz⟩, a⟩ := h L hL hev D ξ hD hE _ (fock (Site L)) (fockVac (Site L)) electrons_ref
  exact ⟨z, z0, hz, a z z0 hz⟩

section

variable {L : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
variable {c : Site L × Bool → H →L[ℂ] H} {vac : H} (he : Electrons c vac)
variable {D lam : ℝ} {ξ : Site L → ℝ} (hD : 0 < D) (h0 : 0 < lam) (hE : ∀ q, lam * energy D ξ q ≤ D)
include he hD h0 hE

/-- **Control `δ = 0`**: at every fugacity the mean number is below the number of sites. -/
theorem number_lt (hL : 0 < L) {z : ℝ} (hz : 0 < z) :
    mean (number c) (projected c vac D ξ z) < L ^ 2 := by
  have ha := mode_electrons hL he
  set ψ := projected c vac D ξ z with hψ
  -- the vacuum has a nonzero overlap with the state
  have e : ∀ l : List (Site L), inner ℂ vac (bcsList (mode c) (fun q => ((bcsU D ξ q : ℝ) : ℂ))
      (fun q => ((z * bcsV D ξ q : ℝ) : ℂ)) vac l) = (((l.map fun q => bcsU D ξ q).prod : ℝ) : ℂ) := by
    intro l
    induction l with
    | nil => simp [bcsList, inner_self_eq_norm_sq_to_K, he.vac_norm]
    | cons q l ih =>
      rw [bcsList_cons, fac_apply, inner_add_right, inner_smul_right, inner_smul_right, ih, pr, ContinuousLinearMap.mul_apply,
        ContinuousLinearMap.star_eq_adjoint (mode c (q, true)), ContinuousLinearMap.adjoint_inner_right, ha.vac_zero,
        inner_zero_left, List.map_cons, List.prod_cons]; simp
  have p : 0 < ((univ : Finset (Site L)).toList.map fun q => bcsU D ξ q).prod :=
    List.prod_pos (by
      intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
      exact (uv_facts hL hD h0 hE q).2.1)
  have ov : inner ℂ vac ψ ≠ 0 := by
    rw [hψ, projected, ← gutz_swap, he.gutz_vac, bcs_eq, e]; exact_mod_cast p.ne'
  have ψ0 : ψ ≠ 0 := fun h => ov (by rw [h, inner_zero_right])
  have hol : ∀ x, occ c (x, true) ψ + occ c (x, false) ψ = ψ - hole c x ψ := by
    intro x
    have d : (occ c (x, true) * occ c (x, false)) ψ = 0 := mem_noDouble.mp (gutz_mem (c := c) _) x
    have : hole c x = 1 - occ c (x, true) - occ c (x, false) + occ c (x, true) * occ c (x, false) := by rw [hole]; noncomm_ring
    rw [this]; simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, d]; abel
  have hn : ∀ x, (inner ℂ ψ (hole c x ψ)).re = ‖hole c x ψ‖ ^ 2 := by
    intro x
    have := re_inner_star_mul (hole c x) ψ
    rwa [he.star_hole, he.hole_idem] at this
  have num : (inner ℂ ψ (number c ψ)).re = L ^ 2 * ‖ψ‖ ^ 2 - ∑ x, ‖hole c x ψ‖ ^ 2 := by
    rw [number, ContinuousLinearMap.sum_apply, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, hol]
    rw [inner_sum, re_sum]
    have t : ∀ x : Site L, (inner ℂ ψ (ψ - hole c x ψ)).re = ‖ψ‖ ^ 2 - ‖hole c x ψ‖ ^ 2 := fun x => by
      rw [inner_sub_right, sub_re, hn]; congr 1; exact inner_self_eq_norm_sq (𝕜 := ℂ) ψ
    simp only [t]
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have pos : 0 < ∑ x, ‖hole c x ψ‖ ^ 2 := by
    have x₀ : Site L := (⟨0, hL⟩, ⟨0, hL⟩)
    refine lt_of_lt_of_le ?_ (single_le_sum (fun x _ => sq_nonneg ‖hole c x ψ‖) (mem_univ x₀))
    have h1 : hole c x₀ ψ ≠ 0 := by
      intro h
      apply ov
      have v : hole c x₀ vac = vac := by simp [hole, occ, ContinuousLinearMap.mul_apply, he.vac_zero]
      rw [← v, ← he.star_hole, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, h, inner_zero_right]
    have := norm_pos_iff.mpr h1
    positivity
  have n0 : 0 < ‖ψ‖ ^ 2 := by have := norm_pos_iff.mpr ψ0; positivity
  rw [mean, div_lt_iff₀ n0, num]; linarith

end

/-- **Control**: the grid lemma is false when the hypothesis on the other sites is left out. Here the "singlet" is replaced by a
state that is the same at every site, as for polarised electrons. -/
theorem grid_polarised (n : ℕ) (hn : 0 < n) : ∃ (s ν : Fin n → Fin n → ℝ →ₗ[ℝ] ℝ) (η : Fin n → Fin n → ℝ),
    (∀ i j v, ‖s i j v‖ ≤ ‖v‖) ∧ (∀ i j v, ‖ν i j v‖ ≤ ‖v‖) ∧ (∀ i j v, inner ℝ v (η i j) ≤ ‖s i j v‖ * ‖η i j‖) ∧
      (∀ i j, η i j - (n : ℝ)⁻¹ • ∑ j', η i j' - ((n : ℝ)⁻¹ • ∑ i', η i' j - (n : ℝ)⁻¹ • ∑ i', (n : ℝ)⁻¹ • ∑ j', η i' j') = 0) ∧
      0 < ∑ i, ∑ j, ‖η i j‖ ^ 2 := by
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨fun _ _ => LinearMap.id, fun _ _ => 0, fun _ _ => 1, fun _ _ v => le_rfl, fun _ _ v => by simp, fun _ _ v => ?_,
    fun _ _ => ?_, ?_⟩
  · exact real_inner_le_norm _ _
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul, mul_one]; field_simp; ring
  · simp only [norm_one, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; positivity

end PairOrder.Nodal

#print axioms PairOrder.Nodal.nodal_order_fock
#print axioms PairOrder.Nodal.number_lt
#print axioms PairOrder.Nodal.grid_polarised
#print axioms PairOrder.Nodal.singlet_kernel
