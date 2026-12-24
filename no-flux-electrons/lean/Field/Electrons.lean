/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Field.Expel
import Electrons.BlockTorus

/-!
# Electrons: the local inequality for the lowest energy is all that is needed for "no flux below `H₁`"

`Eel κ ω lam 𝒜` = lowest eigenvalue of `H_𝒜 = HA κ ω lam 𝒜` (blocks `κ`, contact orbitals `ω`, hopping `lam` of single electrons between the blocks) on the torus with the
sides `2n`, on the whole Fock space.  `𝒜` is the phase of a PAIR; an electron sees `𝒜/2`; so `B = curl 𝒜` modulo `4π` (`q = 2` in `Field/Statement.lean`).
`E(𝒜) ≥ E(0)` is `EF.block_diamagnetic`.  The torus of `Field/Statement.lean` with the side `2n` is the torus `Blk (fun _ : Fin 3 => n)` of the electron files (`toBnd`).
-/

open Matrix Finset GD
open scoped ComplexConjugate ComplexOrder MatrixOrder

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF
open NoFlux (Bond Plaq IsMinimiser LocalMatter H₁ M)

variable {A J : Type} [Fintype A] [LinearOrder A] [Fintype J]

/-- A gauge field on the bonds of `(ℤ/2n)³`, read on the bonds of the electron files. -/
def toBnd {n : ℕ} (𝒜 : Bond (2 * n) → ℝ) : Bnd (fun _ : Fin 3 => n) → ℝ := fun β => 𝒜 (β.1, β.2)
theorem toBnd_zero {n : ℕ} : toBnd (0 : Bond (2 * n) → ℝ) = 0 := rfl
/-- The two notations describe the same torus: the ends of a bond. -/
theorem tip_shift {n : ℕ} [NeZero n] (β : Bnd (fun _ : Fin 3 => n)) : NoFlux.tip ((β.1, β.2) : Bond (2 * n)) = shift β.1 β.2 := by
  have key : ∀ (x : Fin 3 → ZMod (2 * n)) (μ ν : Fin 3), (x + (Pi.single μ 1 : Fin 3 → ZMod (2 * n))) ν = Function.update x μ (x μ + 1) ν := fun x μ ν => by
    by_cases h : ν = μ
    · subst h; simp
    · simp [h]
  exact funext fun ν => key β.1 β.2 ν

/-- The lowest energy of the electrons in the gauge field `𝒜`, over all numbers of electrons. -/
def Eel {n : ℕ} [NeZero n] (κ : FreeAlgebra ℝ (A × A)) (ω : J → A → ℝ) (lam : ℝ) (𝒜 : Bond (2 * n) → ℝ) : ℝ :=
  sInf {e : ℝ | ∃ v : Finset (Blk (fun _ : Fin 3 => n) ×ₗ A) → ℂ, v ≠ 0 ∧ HA (L := fun _ : Fin 3 => n) κ ω (fun _ => lam) (toBnd 𝒜) *ᵥ v = (e : ℂ) • v}

theorem isLowest_of_herm {m : Type} [Fintype m] [DecidableEq m] [Nonempty m] {K : Matrix m m ℂ} (hK : K.IsHermitian) : ∃ E, XYT.IsLowest K E := by
  obtain ⟨e, h1, h2⟩ := XYT.exists_lowest hK
  refine ⟨e, h1, ?_⟩
  rintro e' ⟨v, hv, hv'⟩
  have h3 := (Complex.le_def.1 (h2.dotProduct_mulVec_nonneg v)).1
  change (0 : ℂ).re ≤ (ev v (K - (e : ℂ) • 1)).re at h3
  have h4 : ev v K = e' * ev v 1 := by rw [← ev_smul]; unfold ev; rw [hv', smul_mulVec, one_mulVec]
  rw [ev_sub, ev_smul, h4, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.zero_re] at h3
  exact le_of_mul_le_mul_right (by linarith) (ev_one_pos hv)

theorem HA_herm {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)] {κ : FreeAlgebra ℝ (A × A)} (hκ : Herm κ) (ω : J → A → ℝ) (Js : J → ℝ) (𝒜 : Bnd L → ℝ) :
    (HA κ ω Js 𝒜).IsHermitian := by rw [← Hb_eq]; exact Hb_H hκ ω Js _

variable {n : ℕ} [NeZero n] {κ : FreeAlgebra ℝ (A × A)} (hκ : Herm κ) {R : Matrix A A ℝ} (hR : R * Rᵀ = 1) (hph : PHsym R κ) {ω : J → A → ℝ}
  (hω : ∀ j β, ∑ α, ω j α * R α β = ω j β) {lam : ℝ} (hlam : 0 ≤ lam)

include hκ in
/-- `Eel` is the lowest eigenvalue. -/
theorem Eel_spec (ω : J → A → ℝ) (lam : ℝ) (𝒜 : Bond (2 * n) → ℝ) : XYT.IsLowest (HA (L := fun _ : Fin 3 => n) κ ω (fun _ => lam) (toBnd 𝒜)) (Eel (n := n) κ ω lam 𝒜) := by
  obtain ⟨E, hE⟩ := isLowest_of_herm (HA_herm (L := fun _ : Fin 3 => n) hκ ω (fun _ => lam) (toBnd 𝒜))
  have : Eel (n := n) κ ω lam 𝒜 = E := hE.csInf_eq
  rw [this]; exact hE

include hκ hR hph hω hlam in
/-- No gauge field lowers the energy of the electrons. -/
theorem Eel_zero_le (𝒜 : Bond (2 * n) → ℝ) : Eel (n := n) κ ω lam 0 ≤ Eel (n := n) κ ω lam 𝒜 :=
  block_diamagnetic (L := fun _ : Fin 3 => n) hκ hR hph hω (fun _ => hlam) (toBnd 𝒜) (Eel_spec hκ ω lam 0) (Eel_spec hκ ω lam 𝒜)

include hκ hR hph hω hlam in
/-- **Electrons: no flux below `H₁` from the local inequality alone.**  Blocks with the mirror symmetry (P1), any hopping `lam ≥ 0`, torus `(ℤ/2n)³`.  If
`E(𝒜) - E(0) ≥ a M(𝒜) - C` for all gauge fields and `|h| < H₁(g, a)`, `2n > C g²/(2π(H₁ - |h|))`, then the state without field is a minimiser of
`E(𝒜) + (1/2g²) ∑_p (B_p - H_p)²`, and every minimiser has `B = 0` on every plaquette and the matter energy `E(0)`. -/
theorem electrons_no_flux {a C g h : ℝ} (ha : 0 < a) (hg : 0 < g) (hloc : ∀ 𝒜 : Bond (2 * n) → ℝ, a * M 𝒜 - C ≤ Eel (n := n) κ ω lam 𝒜 - Eel (n := n) κ ω lam 0) (hh : |h| < H₁ g a)
    (hL : C * g ^ 2 / (2 * Real.pi * (H₁ g a - |h|)) < 2 * n) :
    IsMinimiser 2 (Eel (n := n) κ ω lam) g h 0 0 ∧
    ∀ (𝒜 : Bond (2 * n) → ℝ) (B : Plaq (2 * n) → ℝ), IsMinimiser 2 (Eel (n := n) κ ω lam) g h 𝒜 B → (∀ p, B p = 0) ∧ Eel (n := n) κ ω lam 𝒜 = Eel (n := n) κ ω lam 0 :=
  NoFlux.noFluxBelow 2 (2 * n) (Eel (n := n) κ ω lam) a C g h ha hg ⟨Eel_zero_le hκ hR hph hω hlam, hloc⟩ hh (by push_cast; exact hL)

include hκ hR hph hω hlam in
/-- For `|h| > 2π` every minimiser has a field somewhere (no hypothesis on the energy). -/
theorem electrons_flux_above {g h : ℝ} (hg : 0 < g) (hh : 2 * Real.pi < |h|) (𝒜 : Bond (2 * n) → ℝ) (B : Plaq (2 * n) → ℝ)
    (hm : IsMinimiser 2 (Eel (n := n) κ ω lam) g h 𝒜 B) : ∃ p, B p ≠ 0 :=
  NoFlux.fluxAbove 2 (2 * n) (Eel (n := n) κ ω lam) g h (by norm_num) hg (Eel_zero_le hκ hR hph hω hlam) (by push_cast; linarith) 𝒜 B hm
end EF

#print axioms EF.electrons_no_flux
#print axioms EF.electrons_flux_above
#print axioms EF.tip_shift
