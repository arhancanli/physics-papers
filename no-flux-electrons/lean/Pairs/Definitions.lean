/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pairs.OneBlock
import Electrons.AllSources

/-!
# Blocks that bind one pair: the definitions (interface between the dressing and the magnet)

One block: `kk κ` = the block Hamiltonian on the Fock space of ONE block, `oo ω j` its contact orbitals.
`PB κ ω`: the block satisfies (P1) (mirror symmetry) and (P2) (the kernel of `k` is spanned by `f₋, f₊` with `n₀` and `n₀ + 2` electrons, `k ≥ g > 0` above it).
`p` = projection onto the kernel, `Sm, Sp, S3` = spin 1/2 on it (`Sm f₊ = f₋`).
`rho i j u = ⟨f₋, a_i e^{-|u|k} a_j f₊⟩`, `J0 = 2 ∑ ∫₀^∞ rho²`, `xi`, `an = (8/J0) ∑ ∫₀^∞ xi²` (paper: `ρ, J_0, ξ, 𝔞`, equation (J0def)).
Lattice: `Tb` = hopping on one bond, `H_A = ∑_x k_x + lam ∑_b T_b` (`HA_split`); `Pj` = both ends in the kernel; `yb = - k_b⁻¹ T_b P_b`; `WW = ∑_b (y_b - y_b*)`; `Gj = Q_b T_b Q_b`.
-/

open Matrix Finset GD MeasureTheory
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section one
variable {A J : Type} [Fintype A] [LinearOrder A] [Fintype J]

/-- The Hamiltonian of one block. -/
def kk (κ : FreeAlgebra ℝ (A × A)) : Mat A := blk a κ
/-- The contact orbital `a_j = ∑_α ω_j(α) c_α` of one block. -/
def oo (ω : J → A → ℝ) (j : J) : Mat A := ∑ α, (ω j α : ℂ) • a α

/-- `|v⟩⟨w|`. -/
def kb {n : Type} (v w : n → ℂ) : Matrix n n ℂ := vecMulVec v (star w)

/-- **A block that binds one pair**: (P1) and (P2) of the paper. -/
structure PB (κ : FreeAlgebra ℝ (A × A)) (ω : J → A → ℝ) where
  R : Matrix A A ℝ
  herm : Herm κ
  orth : R * Rᵀ = 1
  ph : PHsym R κ
  fix : ∀ j β, ∑ α, ω j α * R α β = ω j β
  fm : Finset A → ℂ
  fp : Finset A → ℂ
  n₀ : ℕ
  n₀_even : Even n₀
  num_m : ∀ S, fm S ≠ 0 → S.card = n₀
  num_p : ∀ S, fp S ≠ 0 → S.card = n₀ + 2
  real_m : ∀ S, conj (fm S) = fm S
  real_p : ∀ S, conj (fp S) = fp S
  unit_m : star fm ⬝ᵥ fm = 1
  unit_p : star fp ⬝ᵥ fp = 1
  ker_m : kk κ *ᵥ fm = 0
  ker_p : kk κ *ᵥ fp = 0
  g : ℝ
  g_pos : 0 < g
  gap : (g : ℂ) • (1 - (kb fm fm + kb fp fp)) ≤ kk κ
  /-- the two electrons of the pair form a singlet: the pair correlation function is antisymmetric -/
  anti : ∀ i j (u : ℝ), 0 ≤ u → star fm ⬝ᵥ ((oo ω j * ee (kk κ) (-u) * oo ω i) *ᵥ fp) = -(star fm ⬝ᵥ ((oo ω i * ee (kk κ) (-u) * oo ω j) *ᵥ fp))

namespace PB
variable {κ : FreeAlgebra ℝ (A × A)} {ω : J → A → ℝ} (B : PB κ ω)

/-- The projection onto the kernel of the block. -/
def p : Mat A := kb B.fm B.fm + kb B.fp B.fp
/-- `S⁻`: removes the pair. -/
def Sm : Mat A := kb B.fm B.fp
/-- `S⁺`: adds the pair. -/
def Sp : Mat A := kb B.fp B.fm
/-- `S³`. -/
def S3 : Mat A := (1 / 2 : ℂ) • (kb B.fp B.fp - kb B.fm B.fm)

/-- The pair correlation function `⟨f₋, a_i e^{-|u|k} a_j f₊⟩`. -/
def rho (i j : J) (u : ℝ) : ℝ := (star B.fm ⬝ᵥ ((oo ω i * ee (kk κ) (-|u|) * oo ω j) *ᵥ B.fp)).re
/-- `J_0 = 2 ∑_{ij} ∫₀^∞ rho_ij(u)² du`. -/
def J0 : ℝ := 2 * ∑ i, ∑ j, ∫ u in Set.Ioi (0 : ℝ), B.rho i j u ^ 2
/-- `⟨f_±, a_i* e^{-|u|k} a_j f_±⟩`. -/
def mup (i j : J) (u : ℝ) : ℝ := (star B.fp ⬝ᵥ (((oo ω i)ᴴ * ee (kk κ) (-|u|) * oo ω j) *ᵥ B.fp)).re
def mum (i j : J) (u : ℝ) : ℝ := (star B.fm ⬝ᵥ (((oo ω i)ᴴ * ee (kk κ) (-|u|) * oo ω j) *ᵥ B.fm)).re
/-- The part of `P a_i* e^{-uk} a_j P` proportional to `S³` (twice). -/
def xi (i j : J) (u : ℝ) : ℝ := (B.mup i j u - B.mum i j u) / 2
/-- **The anisotropy**: the pairs of neighbouring blocks repel each other with the relative strength `an`; `an < 1`: easy plane. -/
def an : ℝ := 8 / B.J0 * ∑ i, ∑ j, ∫ u in Set.Ioi (0 : ℝ), B.xi i j u ^ 2
end PB
end one

section lattice
variable {d : ℕ} {L : Fin d → ℕ} [hn : ∀ μ, NeZero (L μ)] {A J : Type} [Fintype A] [LinearOrder A] [Fintype J]

/-- The other end of the bond. -/
abbrev nx (β : Bnd L) : Blk L := shift β.1 β.2
/-- The hopping on the bond `β` (strength 1) in the field `𝒜`. -/
def Tb (ω : J → A → ℝ) (𝒜 : Bnd L → ℝ) (β : Bnd L) : Mat (Blk L ×ₗ A) :=
  Kb ω (fun _ => 1) β.1 (nx β) (sT β) (Complex.exp (Complex.I * ((𝒜 β / 2 : ℝ) : ℂ)))

theorem Kb_smul (ω : J → A → ℝ) (lam : ℝ) (x y : Blk L) (s : ℝ) (u : ℂ) : (Kb ω (fun _ => lam) x y s u : Mat (Blk L ×ₗ A)) = (lam : ℂ) • Kb ω (fun _ => 1) x y s u := by
  have h : ∀ x y : Blk L, (hB ω (fun _ => lam) x y : Mat (Blk L ×ₗ A)) = (lam : ℂ) • hB ω (fun _ => 1) x y := fun x y => by
    unfold hB; rw [smul_sum]; exact sum_congr rfl fun τ _ => by rw [Complex.ofReal_one, one_smul]
  unfold Kb
  rw [conjTranspose_smul, conjTranspose_smul, hB_H, hB_H, h, h]; module

/-- **`H_A = ∑_x k_x + lam ∑_b T_b`.** -/
theorem HA_split (κ : FreeAlgebra ℝ (A × A)) (ω : J → A → ℝ) (lam : ℝ) (𝒜 : Bnd L → ℝ) :
    HA κ ω (fun _ => lam) 𝒜 = ∑ x : Blk L, emB x (kk κ) + (lam : ℂ) • ∑ β, Tb ω 𝒜 β := by
  rw [← Hb_eq]; unfold Hb kk Tb
  rw [smul_sum, add_comm]
  congr 1
  · exact sum_congr rfl fun x _ => (emB_blk x κ).symm
  · exact sum_congr rfl fun β _ => Kb_smul ω lam _ _ _ _

variable {κ : FreeAlgebra ℝ (A × A)} {ω : J → A → ℝ} (B : PB κ ω) (𝒜 : Bnd L → ℝ)
/-- Both ends of the bond in the kernel. -/
def Pj (β : Bnd L) : Mat (Blk L ×ₗ A) := emB β.1 B.p * emB (nx β) B.p
/-- The block energies at the two ends. -/
def kB (κ : FreeAlgebra ℝ (A × A)) (β : Bnd L) : Mat (Blk L ×ₗ A) := emB β.1 (kk κ) + emB (nx β) (kk κ)
/-- `y_b = - k_b⁻¹ T_b P_b = - ∫₀^∞ e^{-u k_b} T_b P_b du`. -/
def yb (β : Bnd L) : Mat (Blk L ×ₗ A) := -∫ u in Set.Ioi (0 : ℝ), ee (kB κ β) (-u) * Tb ω 𝒜 β * Pj B β
/-- `W = ∑_b (y_b - y_b*)`. -/
def WW : Mat (Blk L ×ₗ A) := ∑ β, (yb B 𝒜 β - (yb B 𝒜 β)ᴴ)
/-- `G_b = Q_b T_b Q_b`. -/
def Gj (β : Bnd L) : Mat (Blk L ×ₗ A) := (1 - Pj B β) * Tb ω 𝒜 β * (1 - Pj B β)
/-- The second order: one pair of bonds, `½ [T_b + G_b, y_b' - y_b'*]`. -/
def V2 (β β' : Bnd L) : Mat (Blk L ×ₗ A) :=
  (1 / 2 : ℂ) • ((Tb ω 𝒜 β + Gj B 𝒜 β) * (yb B 𝒜 β' - (yb B 𝒜 β')ᴴ) - (yb B 𝒜 β' - (yb B 𝒜 β')ᴴ) * (Tb ω 𝒜 β + Gj B 𝒜 β))
/-- **The magnet**: `h_b = - (J_0/2) (e^{iA} S⁺_x S⁻_y + e^{-iA} S⁻_x S⁺_y) + J_0 an S³_x S³_y`.  The phase is `A`, not `A/2`: the pairs carry the charge `2e`. -/
def hb (β : Bnd L) : Mat (Blk L ×ₗ A) :=
  -((B.J0 / 2 : ℝ) : ℂ) • (Complex.exp (Complex.I * 𝒜 β) • (emB β.1 B.Sp * emB (nx β) B.Sm) + Complex.exp (-(Complex.I * 𝒜 β)) • (emB β.1 B.Sm * emB (nx β) B.Sp))
    + ((B.J0 * B.an : ℝ) : ℂ) • (emB β.1 B.S3 * emB (nx β) B.S3)
end lattice
end EF
