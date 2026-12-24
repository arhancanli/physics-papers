/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoFlux
import Flux.Final

/-!
# The two properties are satisfied by charged hard-core bosons

`QFlux.localBound_holds` (`Flux/Final.lean`) gives the local inequality with `a = 1/3000`, `C = 4` for even `L ≥ 10¹⁰`; the general theorem then
gives the theorem on hard-core bosons with the same field `1/H₁ = 1/π + 3000 π/g²`.
-/

open scoped Real

namespace NoFlux

variable {L : ℕ} [NeZero L]

theorem bosons_local (hL : Even L) (h10 : 10000000000 ≤ L) : LocalMatter (fun A : Bond L → ℝ => QFlux.groundEnergy A) (1 / 3000) 4 :=
  ⟨fun A => XYT.diamagnetic hL (QFlux.groundEnergy_spec 0) A (QFlux.groundEnergy_spec A),
   fun A => (local_iff (E := fun A : Bond L → ℝ => QFlux.groundEnergy A) (by norm_num) A).2 fun W hW => QFlux.localBound_holds hL h10 A W hW⟩

theorem bosons_no_flux (hL : Even L) (h10 : 10000000000 ≤ L) {g h : ℝ} (hg : 0 < g) (hh : |h| < H₁ g (1 / 3000))
    (hLL : 4 * g ^ 2 / (2 * π * (H₁ g (1 / 3000) - |h|)) < L) (A : Bond L → ℝ) (B : Plaq L → ℝ)
    (hm : IsMinimiser 1 (fun A : Bond L → ℝ => QFlux.groundEnergy A) g h A B) : ∀ p, B p = 0 :=
  ((noFluxBelow 1 L _ (1 / 3000) 4 g h (by norm_num) hg (bosons_local hL h10) hh hLL).2 A B hm).1

end NoFlux

#print axioms NoFlux.bosons_no_flux
