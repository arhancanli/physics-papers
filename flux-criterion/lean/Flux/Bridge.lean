/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Flux.Expel
import XYLocal.Local

/-!
# From the local inequality (`XYLocal/Local.lean`) to the expulsion of flux

`XYT.local_inequality` contains `Tr W φ(Δ_A)`.  If this trace is bounded by `y ∑ W + C'` (the kernel bound, a hypothesis here),
the interface `LocalBound` holds with explicit constants, and the expulsion theorem follows.
-/

open scoped Real ComplexOrder

namespace QFlux
open XYT (Bond tip)

variable {L : ℕ} [NeZero L]

/-- The two forms of `W ≤ Δ_A` agree: quadratic form here, matrix inequality in `XYT.local_inequality`. -/
lemma posSemidef_of_weight {A : Bond 3 L → ℝ} {W : XYT.Site 3 L → ℝ} (hW : IsWeight3 A W) :
    (XYT.Lap A - Matrix.diagonal fun x => (W x : ℂ)).PosSemidef := by
  have hd : (Matrix.diagonal fun x => (W x : ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1; funext x; exact Complex.conj_ofReal _
  refine XYT.psd_of_br ((XYT.Lap_psd A).1.sub hd) fun f => ?_
  have h := hW.2 f
  rw [XYT.br_subM, Complex.sub_re, XYT.Lap_quad, XYT.br_diag]
  simp only [Complex.normSq_eq_norm_sq]
  linarith

/-- **The kernel bound** (hypothesis): `Tr W φ(Δ_A) ≤ y ∑ W + C'` for all gauge fields and all weights,
`φ(l) = ((1/l + 1/(12 - l))/2)^{1/2}`. -/
def KernelBound (L : ℕ) [NeZero L] (y C' : ℝ) : Prop :=
  ∀ (A : Bond 3 L → ℝ) (W : XYT.Site 3 L → ℝ), IsWeight3 A W → XYT.trW A W ≤ y * ∑ x, W x + C'

/-- The constant `a` obtained from one step of size `s`. -/
noncomputable def aOf (y s : ℝ) : ℝ := s / 2 * (1 / (1 + XYT.kap 3 * s) - √(XYT.jd 3 / (1 - s)) * y)

/-- The additive constant obtained from one step of size `s`. -/
noncomputable def cOf (C' s : ℝ) : ℝ := s / 2 * √(XYT.jd 3 / (1 - s)) * C'

/-- The kernel bound and `XYT.local_inequality` give the interface. -/
theorem localBound_of_kernel (hL : Even L) (h4 : 4 ≤ L) {y C' s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hker : KernelBound L y C') : LocalBound L (aOf y s) (cOf C' s) := by
  intro A W hW
  have h := XYT.local_inequality (d := 3) (by norm_num) hL h4 (groundEnergy_spec 0) A (groundEnergy_spec A) hW.1
    (posSemidef_of_weight hW) hs0 hs1
  have h1 := mul_le_mul_of_nonneg_left (hker A W hW)
    (show 0 ≤ s / 2 * √(XYT.jd 3 / (1 - s)) from mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  unfold aOf cOf
  set r := √(XYT.jd 3 / (1 - s))
  calc s / 2 * (1 / (1 + XYT.kap 3 * s) - r * y) * ∑ x, W x - s / 2 * r * C'
      = s / 2 * ((∑ x, W x) / (1 + XYT.kap 3 * s)) - s / 2 * r * (y * ∑ x, W x + C') := by ring
    _ ≤ s / 2 * ((∑ x, W x) / (1 + XYT.kap 3 * s)) - s / 2 * r * XYT.trW A W := by linarith
    _ = s / 2 * ((∑ x, W x) / (1 + XYT.kap 3 * s) - r * XYT.trW A W) := by ring
    _ ≤ _ := by linarith

/-- **Expulsion of the magnetic field from the kernel bound alone.** -/
theorem expulsion_of_kernel (hL : Even L) (h4 : 4 ≤ L) {g h y C' s : ℝ} (hg : 0 < g) (hs0 : 0 < s) (hs1 : s < 1)
    (hker : KernelBound L y C') (ha : 0 < aOf y s) (hh : |h| < H₀ g (aOf y s))
    (hLL : L₀ g (aOf y s) (cOf C' s) h < L) :
    IsMinimiser g h (0 : Bond 3 L → ℝ) (0 : Plaq L → ℝ) ∧
    ∀ (A : Bond 3 L → ℝ) (B : Plaq L → ℝ), IsMinimiser g h A B →
      (∀ p, B p = 0) ∧ groundEnergy A = groundEnergy (0 : Bond 3 L → ℝ) :=
  expulsion hL hg ha (localBound_of_kernel hL h4 hs0 hs1 hker) hh hLL

end QFlux

#print axioms QFlux.localBound_of_kernel
#print axioms QFlux.expulsion_of_kernel
