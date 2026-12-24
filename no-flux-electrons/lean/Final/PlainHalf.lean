/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Final.Plain
import Pairs.HalfFilling

/-!
# The same at exactly half filling: three electrons per cluster

`Ehalf`: the lowest energy among the states with exactly `3 (2n)³` electrons, one per site of the lattice on average.  `half_of_local`: the local inequality `LocalII` implies "no flux below `H₁`" for this energy too.
-/

open Matrix Finset
open scoped ComplexConjugate

attribute [-instance] instDecidableEqLex

noncomputable section

namespace ElectronFlux
open OpIneq (blockII)
open NoFlux (Bond Plaq IsMinimiser H₁)

/-- The lowest energy of the electrons in the gauge field `A` with exactly `3 (2n)³` electrons: half filling. -/
def Ehalf (B : OpIneq.Block 3) (lam : ℝ) {n : ℕ} [NeZero n] (A : Bond (2 * n) → ℝ) : ℝ :=
  sInf {e : ℝ | ∃ ψ : Finset (OpIneq.Mode (fun _ : Fin 3 => n) 3) → ℂ, ψ ≠ 0 ∧ (∀ ξ, ψ ξ ≠ 0 → ξ.card = 3 * (2 * n) ^ 3) ∧
    OpIneq.H (L := fun _ : Fin 3 => n) B lam (fun b => A (b.1, b.2)) *ᵥ ψ = (e : ℂ) • ψ}
/-- **No magnetic flux below `H₁`, at exactly half filling.** -/
def NoFluxBelowHalf : Prop := ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ g h : ℝ, 0 < g → |h| < H₁ g (lam ^ 2 / 10000) →
  ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n → IsMinimiser 2 (Ehalf (n := n) (blockII (31 / 224) 1) lam) g h 0 0 ∧
    ∀ (A : Bond (2 * n) → ℝ) (B : Plaq (2 * n) → ℝ), IsMinimiser 2 (Ehalf (n := n) (blockII (31 / 224) 1) lam) g h A B → ∀ p, B p = 0

theorem eig_shift {m : Type} [Fintype m] [DecidableEq m] (K : Matrix m m ℂ) (w : m → ℂ) (x c : ℝ) : (K + (c : ℂ) • 1) *ᵥ w = ((x + c : ℝ) : ℂ) • w ↔ K *ᵥ w = (x : ℂ) • w := by
  rw [add_mulVec, smul_mulVec, one_mulVec, Complex.ofReal_add, add_smul]; exact add_left_inj _

variable {n : ℕ} [NeZero n]
theorem card_two (ξ : Finset (GD.Blk (fun _ : Fin 3 => n) ×ₗ EF.Orb3)) : 2 * ξ.card = Fintype.card (GD.Blk (fun _ : Fin 3 => n) ×ₗ EF.Orb3) ↔ ξ.card = 3 * (2 * n) ^ 3 := by
  have h0 : Fintype.card (Fin 3 → ZMod (2 * n)) = (2 * n) ^ 3 := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have e0 : GD.Blk (fun _ : Fin 3 => n) ≃ (Fin 3 → ZMod (2 * n)) := Equiv.refl _
  have h1 : Fintype.card (GD.Blk fun _ : Fin 3 => n) = (2 * n) ^ 3 := (Fintype.card_congr e0).trans h0
  have h2 : Fintype.card EF.Orb3 = 6 := (Fintype.card_congr (ofLex : Fin 3 ×ₗ Bool ≃ Fin 3 × Bool)).trans (by simp)
  rw [EF.card_modes, h1, h2]
  generalize (2 * n) ^ 3 = N
  constructor <;> intro h <;> omega

theorem Ehalf_two {lam : ℝ} (hlam : 0 ≤ lam) (A : Bond (2 * n) → ℝ) :
    EF.Eh (n := n) EF.κT EF.ωT lam A = Ehalf (n := n) (blockII (31 / 224) 1) lam A + Fintype.card (GD.Blk fun _ : Fin 3 => n) * (6 / 7) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Fintype.card (GD.Blk fun _ : Fin 3 => n) * (6 / 7) := ⟨_, rfl⟩
  obtain ⟨S₁, hS₁⟩ : ∃ S : Set ℝ, S = {e : ℝ | ∃ v : Finset (GD.Blk (fun _ : Fin 3 => n) ×ₗ EF.Orb3) → ℂ, v ≠ 0 ∧ (∀ S, v S ≠ 0 → 2 * S.card = Fintype.card (GD.Blk (fun _ : Fin 3 => n) ×ₗ EF.Orb3)) ∧
    EF.HA (L := fun _ : Fin 3 => n) EF.κT EF.ωT (fun _ => lam) (EF.toBnd A) *ᵥ v = (e : ℂ) • v} := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S : Set ℝ, S = {e : ℝ | ∃ ψ : Finset (OpIneq.Mode (fun _ : Fin 3 => n) 3) → ℂ, ψ ≠ 0 ∧ (∀ ξ, ψ ξ ≠ 0 → ξ.card = 3 * (2 * n) ^ 3) ∧
    OpIneq.H (L := fun _ : Fin 3 => n) (blockII (31 / 224) 1) lam (fun b => A (b.1, b.2)) *ᵥ ψ = (e : ℂ) • ψ} := ⟨_, rfl⟩
  have hS : S₁ = (OrderIso.addRight c) '' S₂ := by
    rw [hS₁, hS₂]; ext e; constructor
    · rintro ⟨v, hv, h1, h2⟩
      refine ⟨e - c, ⟨v, hv, fun ξ h => (card_two ξ).1 (h1 ξ h), ?_⟩, sub_add_cancel e c⟩
      rw [HA_two, ← hc] at h2
      rw [H_eq]
      exact (eig_shift _ v (e - c) c).1 (by rw [sub_add_cancel]; exact h2)
    · rintro ⟨x, ⟨v, hv, h1, h2⟩, rfl⟩
      refine ⟨v, hv, fun ξ h => (card_two ξ).2 (h1 ξ h), ?_⟩
      rw [H_eq] at h2
      rw [HA_two, ← hc]
      exact (eig_shift _ v x c).2 h2
  have n1 : S₁.Nonempty := by
    obtain ⟨v, hv, h1, -⟩ := EF.half_zero (n := n) EF.tri.herm EF.tri.orth EF.tri.ph EF.tri.fix hlam
    obtain ⟨S, hS⟩ : ∃ S, v S ≠ 0 := by by_contra hc; push_neg at hc; exact hv (funext hc)
    have hN : EF.Num 0 (EF.HA (L := fun _ : Fin 3 => n) EF.κT EF.ωT (fun _ => lam) (EF.toBnd A)) := by rw [← EF.Hb_eq]; exact EF.Num_Hb _ _ _ _
    obtain ⟨e, u, hu, h2, h3⟩ := EF.sector_exists (EF.HA_herm (L := fun _ : Fin 3 => n) EF.κT_herm EF.ωT (fun _ => lam) (EF.toBnd A)) hN ⟨S, h1 S hS⟩
    rw [hS₁]; exact ⟨e, u, hu, h2, h3⟩
  have b2 : BddBelow S₂ := ⟨EF.Eel (n := n) EF.κT EF.ωT lam A - c, fun x hx => by
    have h1 : x + c ∈ S₁ := by rw [hS]; exact ⟨x, hx, rfl⟩
    rw [hS₁] at h1
    obtain ⟨v, hv, -, h2⟩ := h1
    have h3 := (EF.Eel_spec (n := n) EF.κT_herm EF.ωT lam A).2 ⟨v, hv, h2⟩
    linarith⟩
  have n2 : S₂.Nonempty := by rw [hS] at n1; exact n1.of_image
  have h1 : EF.Eh (n := n) EF.κT EF.ωT lam A = sInf S₁ := by rw [hS₁]; rfl
  have h2 : Ehalf (n := n) (blockII (31 / 224) 1) lam A = sInf S₂ := by rw [hS₂]; rfl
  rw [h1, h2, hS, ← (OrderIso.addRight c).map_csInf' n2 b2, ← hc]; rfl

/-- **Half filling: the plain statement follows from the local inequality.** -/
theorem half_of_local (H : LocalII) : NoFluxBelowHalf := by
  obtain ⟨lam₀, h0, H⟩ := H
  refine ⟨lam₀, h0, fun lam l0 l1 g h hg hh => ?_⟩
  obtain ⟨C, -, hloc⟩ := H lam l0 l1
  refine ⟨max 5000000000 (⌈C * g ^ 2 / (2 * Real.pi * (H₁ g (lam ^ 2 / 10000) - |h|))⌉₊ + 1), fun n _ hn => ?_⟩
  haveI : NeZero (2 * n) := ⟨by have := NeZero.ne n; omega⟩
  have n1 : 5000000000 ≤ n := (le_max_left _ _).trans hn
  have n2 : ⌈C * g ^ 2 / (2 * Real.pi * (H₁ g (lam ^ 2 / 10000) - |h|))⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn
  have h2 := EF.half_local (n := n) EF.tri.herm EF.tri.orth EF.tri.ph EF.tri.fix l0.le (hloc n (by omega))
  have h3 : ((⌈C * g ^ 2 / (2 * Real.pi * (H₁ g (lam ^ 2 / 10000) - |h|))⌉₊ : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast n2
  have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h5 := Nat.le_ceil (C * g ^ 2 / (2 * Real.pi * (H₁ g (lam ^ 2 / 10000) - |h|)))
  obtain ⟨k1, k2⟩ := NoFlux.noFluxBelow 2 (2 * n) (EF.Eh (n := n) EF.κT EF.ωT lam) (lam ^ 2 / 10000) C g h (by positivity) hg h2 hh (by push_cast; linarith)
  exact ⟨(min_shift (Ehalf_two l0.le)).1 k1, fun A B hm => (k2 A B ((min_shift (Ehalf_two l0.le)).2 hm)).1⟩
end ElectronFlux

#print axioms ElectronFlux.half_of_local
