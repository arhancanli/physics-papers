/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import OperatorInequalityStatement
import Field.Statement

/-!
# No magnetic flux below an explicit field, for lattice electrons that attract each other: the statement

This file and the two files it imports need only Mathlib and contain every definition.
* `OperatorInequalityStatement.lean`: electrons on a torus of small clusters (blocks); `H B lam A` is the Hamiltonian in the gauge field `A`, `E B lam A` its lowest eigenvalue, for all numbers of electrons together;
  `blockII t U` is the cluster of three sites with the attraction `U` on every site and the hopping `-t` from site 0 to site 1, `t` from site 0 to site 2.
* `Field/Statement.lean`: magnetic fields `B` of a gauge field `A`, the energy `G` of matter and field, minimisers.
-/

open scoped Real

namespace ElectronFlux
open NoFlux (Bond Plaq IsMinimiser H₁)

/-- The lowest energy of the electrons on the torus `(ℤ/2n)³` of blocks `B` in the gauge field `A`.  `A` is the phase of a pair; an electron has the phase `A/2`. -/
noncomputable def Ee {k : ℕ} (B : OpIneq.Block k) (lam : ℝ) {n : ℕ} [NeZero n] (A : Bond (2 * n) → ℝ) : ℝ :=
  OpIneq.E (L := fun _ : Fin 3 => n) B lam fun b => A (b.1, b.2)

/-- **No magnetic flux below `H₁`, for electrons.**  Blocks of three sites with the attraction `1` on every site and the hopping `31/224` inside the blocks; hopping `lam` of single electrons between the blocks.
For every small `lam > 0`, every charge `g > 0` and every applied field `|h| < H₁`, `1/H₁ = 1/π + 10⁴ π/(g² lam²)`, on every large torus `(ℤ/2n)³`: the state without field has the least energy
`G(A, B) = E(A) + (1/2g²) ∑_p (B_p - H_p)²` among all gauge fields with all their magnetic fields (`B = curl A` modulo `4π`: flux quantum `h/e` of single electrons), and every state of least energy has `B = 0` on
every plaquette.  The numbers `lam₀` and `n₀` are not computed. -/
def NoFluxBelow : Prop := ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ g h : ℝ, 0 < g → |h| < H₁ g (lam ^ 2 / 10000) →
  ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n → IsMinimiser 2 (Ee (n := n) (OpIneq.blockII (31 / 224) 1) lam) g h 0 0 ∧
    ∀ (A : Bond (2 * n) → ℝ) (B : Plaq (2 * n) → ℝ), IsMinimiser 2 (Ee (n := n) (OpIneq.blockII (31 / 224) 1) lam) g h A B →
      (∀ p, B p = 0) ∧ Ee (n := n) (OpIneq.blockII (31 / 224) 1) lam A = Ee (n := n) (OpIneq.blockII (31 / 224) 1) lam 0

/-- The sum of the phases of a pair along the closed line through `x` in the direction `μ`. -/
noncomputable def turn {N : ℕ} [NeZero N] (A : Bond N → ℝ) (μ : Fin 3) (x : NoFlux.Site N) : ℝ := ∑ j : ZMod N, A (x + Pi.single μ j, μ)
/-- **The other states of least energy** differ from `A = 0` only by phases around the torus, and for a pair these tend to `0` modulo `2π` when the torus grows: `|1 - e^{i turn}|² ≤ C/n`, `C` independent of `n`, `g`, `h`. -/
def OnlySmallPhases : Prop := ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∃ C : ℝ, 0 ≤ C ∧ ∀ g h : ℝ, 0 < g → |h| < H₁ g (lam ^ 2 / 10000) →
  ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n → ∀ (A : Bond (2 * n) → ℝ) (B : Plaq (2 * n) → ℝ), IsMinimiser 2 (Ee (n := n) (OpIneq.blockII (31 / 224) 1) lam) g h A B →
    ∀ (μ : Fin 3) (x : NoFlux.Site (2 * n)), ‖1 - Complex.exp (Complex.I * turn A μ x)‖ ^ 2 ≤ C / n

/-- **A field above `2π`.**  For the same electrons, every `lam ≥ 0` and every torus: if `|h| > 2π`, every state of least energy has `B ≠ 0` on some plaquette. -/
def FluxAbove : Prop := ∀ (lam g h : ℝ) (n : ℕ) [NeZero n], 0 ≤ lam → 0 < g → 2 * π < |h| →
  ∀ (A : Bond (2 * n) → ℝ) (B : Plaq (2 * n) → ℝ), IsMinimiser 2 (Ee (n := n) (OpIneq.blockII (31 / 224) 1) lam) g h A B → ∃ p, B p ≠ 0

end ElectronFlux
