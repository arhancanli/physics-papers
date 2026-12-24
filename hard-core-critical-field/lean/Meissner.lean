/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MeissnerStatement
import Flux.Final
import Flux.Examples

/-!
# No magnetic flux below an explicit applied field in the ground state of hard-core bosons on a cubic torus: the proofs

The definitions of `MeissnerStatement.lean` agree with those of the namespaces `XYT` and `QFlux`; the theorems are carried over.
-/

open scoped Real Matrix

namespace Meissner

variable {L : ℕ} [NeZero L]

/-! ### The definitions agree with those used in the proof -/
lemma S_eq (x : Site L) : S x = XYT.S x := by
  ext m n
  simp only [S, XYT.S, Matrix.of_apply]
  try rfl
lemma H_eq (A : Bond L → ℝ) : H A = XYT.H (d := 3) A := by
  simp only [H, XYT.H, XYT.hop, S_eq]
  try rfl
lemma E_eq (A : Bond L → ℝ) : E A = QFlux.groundEnergy A := by
  unfold E
  rw [H_eq]
  exact (QFlux.groundEnergy_spec A).csInf_eq
lemma field_iff (A : Bond L → ℝ) (B : Plaq L → ℝ) : IsField A B ↔ QFlux.IsField3 A B := Iff.rfl
lemma G_eq (g h : ℝ) (A : Bond L → ℝ) (B : Plaq L → ℝ) : G g h A B = QFlux.total g h A B := by
  unfold G QFlux.total
  rw [E_eq]
  rfl
lemma min_iff (g h : ℝ) (A : Bond L → ℝ) (B : Plaq L → ℝ) : IsMinimiser g h A B ↔ QFlux.IsMinimiser g h A B := by
  simp only [IsMinimiser, QFlux.IsMinimiser, G_eq, field_iff]
lemma flux_eq (B : Plaq L → ℝ) (z : ZMod L) : flux B z = QFlux.flux B z := by
  unfold flux QFlux.flux
  rw [Fintype.sum_prod_type]
  rfl

/-! ### Checks of the definitions -/
/-- `E A` is the lowest eigenvalue of the Hamiltonian `H A`: it is an eigenvalue, and no eigenvalue is smaller. -/
theorem E_isLeast (A : Bond L → ℝ) :
    IsLeast {e : ℝ | ∃ v : (Site L → Bool) → ℂ, v ≠ 0 ∧ H A *ᵥ v = (e : ℂ) • v} (E A) := by
  rw [E_eq, H_eq]
  exact QFlux.groundEnergy_spec A
/-- `0 < H₀ < π` for every charge `g > 0`. -/
theorem H₀_range {g : ℝ} (hg : 0 < g) : 0 < H₀ g ∧ H₀ g < π := QFlux.H₁_range hg

/-- Fields with flux exist: for every integer `k` the uniform field `2πk/L²` in direction 3 is the magnetic field of a gauge
field; its flux through every plane orthogonal to direction 3 is `2πk`. -/
theorem exists_flux (L : ℕ) [NeZero L] (k : ℤ) : ∃ A : Bond L → ℝ,
    IsField A (fun p => if p.2 = 2 then 2 * π * k / L ^ 2 else 0) ∧
    ∀ z, flux (L := L) (fun p => if p.2 = 2 then 2 * π * k / L ^ 2 else 0) z = 2 * π * k := by
  let A : Bond L → ℝ := fun b => if b.2 = 0 then (QFlux.uniform L k).h (b.1 0, b.1 1)
    else if b.2 = 1 then (QFlux.uniform L k).v (b.1 0, b.1 1) else 0
  have a0 : ∀ y : Site L, A (y, 0) = (QFlux.uniform L k).h (y 0, y 1) := fun y => rfl
  have a1 : ∀ y : Site L, A (y, 1) = (QFlux.uniform L k).v (y 0, y 1) := fun y => rfl
  have a2 : ∀ y : Site L, A (y, 2) = 0 := fun y => rfl
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  refine ⟨A, ⟨?_, fun x => by simp⟩, fun z => ?_⟩
  · rintro ⟨y, ρ⟩
    have t0 : tip (y, (2 : Fin 3)) 0 = y 0 := by simp [tip]
    have t1 : tip (y, (2 : Fin 3)) 1 = y 1 := by simp [tip]
    fin_cases ρ
    · refine ⟨0, ?_⟩
      have c : curl A (y, 0) = A (y, 1) + A (tip (y, 1), 2) - A (tip (y, 2), 1) - A (y, 2) := rfl
      show (if (0 : Fin 3) = 2 then _ else (0 : ℝ)) = curl A (y, 0) + _
      rw [c, a1, a2, a1, a2, t0, t1]; simp
    · refine ⟨0, ?_⟩
      have c : curl A (y, 1) = A (y, 2) + A (tip (y, 2), 0) - A (tip (y, 0), 2) - A (y, 0) := rfl
      show (if (1 : Fin 3) = 2 then _ else (0 : ℝ)) = curl A (y, 1) + _
      rw [c, a0, a2, a0, a2, t0, t1]; simp
    · obtain ⟨n, hn⟩ := QFlux.uniform_isField (L := L) k (y 0, y 1)
      refine ⟨n, ?_⟩
      have c : curl A (y, 2) = QFlux.curl (QFlux.uniform L k) (y 0, y 1) := by
        have c' : curl A (y, 2) = A (y, 0) + A (tip (y, 0), 1) - A (tip (y, 1), 0) - A (y, 1) := rfl
        have u0 : tip (y, (0 : Fin 3)) 0 = y 0 + 1 := by simp [tip]
        have u1 : tip (y, (0 : Fin 3)) 1 = y 1 := by simp [tip]
        have w0 : tip (y, (1 : Fin 3)) 0 = y 0 := by simp [tip]
        have w1 : tip (y, (1 : Fin 3)) 1 = y 1 + 1 := by simp [tip]
        rw [c', a0, a1, a0, a1, u0, u1, w0, w1]
        simp only [QFlux.curl, QFlux.right, QFlux.up, Prod.mk_add_mk, add_zero]
      show (if (2 : Fin 3) = 2 then _ else (0 : ℝ)) = curl A (y, 2) + _
      rw [c]
      first
        | exact (ite_eq_left (rfl : (2 : Fin 3) = 2)).trans hn
        | simpa using hn
  · unfold flux
    simp only [ite_true, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp

/-! ### The theorems -/
theorem noFluxBelow : NoFluxBelow := by
  intro L _ g h hL h10 hg hh hLL
  obtain ⟨h1, h2⟩ := QFlux.no_flux (L := L) hL (le_trans (by norm_num) h10) hg hh hLL
  refine ⟨(min_iff g h _ _).2 h1, fun A B hm => ?_⟩
  rw [E_eq, E_eq]
  exact h2 A B ((min_iff g h A B).1 hm)

theorem fluxCosts : FluxCosts := by
  intro L _ g h hL h10 hg A B hB
  obtain ⟨k, hk⟩ := QFlux.flux_three hB
  refine ⟨k, fun z => (flux_eq B z).trans (hk z), ?_⟩
  rw [G_eq, G_eq]
  exact QFlux.flux_costs hL (le_trans (by norm_num) h10) hg h hB hk

theorem fluxAbove : FluxAbove := by
  intro L _ g h hL hg hh A B hm
  by_contra hc
  have hB : B = 0 := funext fun p => by_contra fun hp => hc ⟨p, hp⟩
  subst hB
  exact QFlux.flux_enters hL hg hh A ((min_iff g h A _).1 hm)

end Meissner

#print axioms Meissner.noFluxBelow
#print axioms Meissner.fluxCosts
#print axioms Meissner.fluxAbove
#print axioms Meissner.E_isLeast
#print axioms Meissner.H₀_range
#print axioms Meissner.exists_flux
