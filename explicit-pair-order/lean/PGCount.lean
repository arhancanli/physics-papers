import PGModelC
import PGModelA

/-! # The d-wave model: `20 L³` electrons with the constraint means `16 L³` mobile electrons -/

open GD Matrix Finset

noncomputable section

namespace PG

variable {d : ℕ} {n : Fin d → ℕ} [hn : ∀ μ, NeZero (n μ)]

/-- The number of mobile electrons in the basis state `ξ`. -/
def mobC (ξ : Finset (Blk n ×ₗ ModeC)) : ℝ := ∑ B : Blk n, ∑ x : Fin 4, ∑ i : Fin 4, ∑ s : Bool, if toLex (B, mC x i s) ∈ ξ then 1 else 0

theorem card_C {ξ : Finset (Blk n ×ₗ ModeC)} (h : ∀ B x, occ pC pC' ξ B x = 1) : (ξ.card : ℝ) = mobC ξ + 4 * Fintype.card (Blk n) := by
  have h1 : (ξ.card : ℝ) = ∑ y : Blk n ×ₗ ModeC, if y ∈ ξ then (1 : ℝ) else 0 := by simp
  rw [h1, ← Equiv.sum_comp (toLex : Blk n × ModeC ≃ Blk n ×ₗ ModeC), Fintype.sum_prod_type]
  unfold mobC
  simp only [sum_ModeC, sum_add_distrib]
  congr 1
  have h2 : ∀ B : Blk n, ∑ x : Fin 4, (if toLex (B, pC x) ∈ ξ then (1 : ℝ) else 0) + ∑ x : Fin 4, (if toLex (B, pC' x) ∈ ξ then (1 : ℝ) else 0) = 4 := fun B => by
    rw [← sum_add_distrib]
    have : ∀ x : Fin 4, ((if toLex (B, pC x) ∈ ξ then (1 : ℝ) else 0) + if toLex (B, pC' x) ∈ ξ then (1 : ℝ) else 0) = 1 := fun x => h B x
    simp [this]
  rw [← sum_add_distrib]
  simp only [h2]
  simp [mul_comm]

/-- On states with the constraint, `20 L³` electrons in all is the same as `16 L³` mobile electrons. -/
theorem sector_C {v : Finset (Blk n ×ₗ ModeC) → ℝ} (hv : (Clit qC : FM n ModeC) *ᵥ v = v) :
    (∀ ξ, ξ.card ≠ 20 * Fintype.card (Blk n) → v ξ = 0) ↔ ∀ ξ, v ξ ≠ 0 → mobC ξ = 16 * Fintype.card (Blk n) := by
  constructor
  · intro h ξ hξ
    have h1 := card_C (Clit_glue_support hv hξ)
    have h2 : ξ.card = 20 * Fintype.card (Blk n) := by by_contra h3; exact hξ (h ξ h3)
    rw [h2] at h1; push_cast at h1; linarith
  · intro h ξ hξ
    by_contra h0
    have h1 := card_C (Clit_glue_support hv h0)
    rw [h ξ h0] at h1
    exact hξ (by have : (ξ.card : ℝ) = ((20 * Fintype.card (Blk n) : ℕ) : ℝ) := by rw [h1]; push_cast; ring
                 exact_mod_cast this)

/-- **The d-wave model, ground states with exactly `16 L³` mobile electrons and one localised electron on each plaquette** (Proposition 3.4 of explicit-dwave-order at `T = 0`). -/
theorem ground_C_mobile [NeZero d] (U V tp : ℝ) {lam : ℝ} (hl : 0 ≤ lam) : ∃ (E0 : ℝ) (P0 : FM n ModeC), P0.IsSymm ∧ P0 * P0 = P0 ∧ 0 < trace P0 ∧
    (∀ v, P0 *ᵥ v = v ↔ (Clit qC : FM n ModeC) *ᵥ v = v ∧ (∀ ξ, v ξ ≠ 0 → mobC ξ = 16 * Fintype.card (Blk n)) ∧ HC n U V tp lam *ᵥ v = E0 • v) ∧
    (∀ v, (Clit qC : FM n ModeC) *ᵥ v = v → E0 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (HC n U V tp lam *ᵥ v)) ∧
    ∀ τ : ℝ, 0 < τ → ∀ w : OrbC ×ₗ Bool → OrbC ×ₗ Bool → ℝ → ℝ → ℝ, Weight τ w → ∀ h : Bnd n → ℝ,
      TKm epsB (fun _ => lam) (ψlit ωC) (fun X => (trace P0)⁻¹ * trace (P0 * X)) (HC n U V tp lam - E0 • 1) τ w h
        ≤ (1 / 2 : ℝ) * wnm (fun _ : OrbC ×ₗ Bool => lam) τ w * ∑ b, h b ^ 2 := by
  obtain ⟨E0, P0, h1, h2, h3, h4, h5, h6⟩ := ground_C (n := n) U V tp hl
  refine ⟨E0, P0, h1, h2, h3, fun v => ?_, h5, h6⟩
  rw [h4 v]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨a, (sector_C a).1 b, c⟩
  · rintro ⟨a, b, c⟩; exact ⟨a, (sector_C a).2 b, c⟩

end PG
