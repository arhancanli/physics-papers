/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Measurement.LocalExplicit
import BlockTwo.Anisotropy
import Final.Plain

/-!
# Block (II): no magnetic flux below an explicit field, with NO hypothesis left

`localII`: the local inequality for the electrons on blocks (II) (attraction `1`, `t = 31/224`) with `a = lam²/10⁴`, from `EM.electrons_local_ex` and `tri_J0` (`J₀ ≥ 33`), `tri_an` (`0 ≤ an < 0.18`).
`noFluxBelow : ElectronFlux.NoFluxBelow` is the statement of `Final/Statement.lean`.
-/

attribute [-instance] instDecidableEqLex

namespace ElectronFlux
/-- `33 (1 - 0.5063 √3.68)²/228 ≥ 10⁻⁴`. -/
theorem num {J an : ℝ} (hJ : 33 ≤ J) (h : an < 9 / 50) : 1 / 10000 ≤ J * ((1 - Real.sqrt (an + 7 / 2) * (5063 / 10000)) ^ 2 / 228) := by
  have h1 : Real.sqrt (an + 7 / 2) ≤ 19184 / 10000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num; linarith⟩
  have h2 : 287 / 10000 ≤ 1 - Real.sqrt (an + 7 / 2) * (5063 / 10000) := by linarith
  have h3 : (287 / 10000 : ℝ) ^ 2 ≤ (1 - Real.sqrt (an + 7 / 2) * (5063 / 10000)) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
  have h4 : 33 * ((1 - Real.sqrt (an + 7 / 2) * (5063 / 10000)) ^ 2 / 228) ≤ J * ((1 - Real.sqrt (an + 7 / 2) * (5063 / 10000)) ^ 2 / 228) := mul_le_mul_of_nonneg_right hJ (by positivity)
  have h5 : (287 / 10000 : ℝ) ^ 2 = 82369 / 100000000 := by norm_num
  rw [h5] at h3; linarith
/-- **The local inequality for block (II).** -/
theorem localII : LocalII := by
  obtain ⟨lam₀, h0, H⟩ := EM.electrons_local_ex EF.tri (lt_of_lt_of_le (by norm_num) EF.tri_J0) EF.tri_an.1 (EF.tri_an.2.le.trans (by norm_num))
  refine ⟨lam₀, h0, fun lam l0 l1 => ?_⟩
  obtain ⟨a, -, ha, C, C0, h1⟩ := H lam l0 l1
  have h2 : lam ^ 2 / 10000 ≤ a := by
    have h3 := mul_le_mul_of_nonneg_left (num EF.tri_J0 EF.tri_an.2) (sq_nonneg lam)
    rw [← mul_assoc] at h3; linarith
  refine ⟨C, C0, fun n _ hn => ?_⟩
  haveI : NeZero (2 * n) := ⟨by have := NeZero.ne n; omega⟩
  have h4 := h1 n hn
  exact ⟨h4.1, fun A => by have h5 := h4.2 A; have h6 := mul_le_mul_of_nonneg_right h2 (NoFlux.M_nonneg A); linarith⟩
/-- **Electrons with attraction on blocks of three sites: no magnetic flux below `H₁`, `1/H₁ = 1/π + 10⁴ π/(g² lam²)`.** -/
theorem noFluxBelow : NoFluxBelow := plain_of_local localII
theorem onlySmallPhases : OnlySmallPhases := phases_of_local localII
end ElectronFlux

#print axioms ElectronFlux.noFluxBelow
#print axioms ElectronFlux.onlySmallPhases
#print axioms ElectronFlux.fluxAbove
