import Mathlib

/-!
# Coherent magnetic multilayers: definitions

One electron channel, collinear magnetisations, no spin flips.  A layer is a unitary scattering
matrix, a spacer multiplies a wave by a phase, a stack is the composition of layers and spacers,
its conductance (Landauer, in units of `e²/h`) is the sum of the transmission probabilities of the
two spins.
-/

open MeasureTheory

noncomputable section

namespace GMR

/-- Scattering amplitudes of a layer in one channel for one spin: a wave of amplitude one that
comes from the left is reflected with amplitude `r` and transmitted with amplitude `t`; a wave from
the right is reflected with `r'` and transmitted with `t'`. -/
@[ext] structure Scatterer where
  r : ℂ
  t : ℂ
  r' : ℂ
  t' : ℂ

namespace Scatterer

/-- Conservation of the current: the scattering matrix is unitary. -/
def Unitary (S : Scatterer) : Prop :=
  !![S.r, S.t'; S.t, S.r'] ∈ Matrix.unitaryGroup (Fin 2) ℂ

/-- Mirror symmetry of the layer: the same amplitudes from both sides. -/
def Mirror (S : Scatterer) : Prop := S.r' = S.r ∧ S.t' = S.t

/-- Transmission probability. -/
def transmission (S : Scatterer) : ℝ := ‖S.t‖ ^ 2

end Scatterer

/-- Two scatterers in series, with a spacer between them in which a wave collects the factor `u`
on each passage.  See `comp_waves` for the matching of the waves behind this formula. -/
def comp (S₁ : Scatterer) (u : ℂ) (S₂ : Scatterer) : Scatterer where
  r := S₁.r + S₁.t' * u ^ 2 * S₂.r * S₁.t / (1 - u ^ 2 * S₁.r' * S₂.r)
  t := S₂.t * u * S₁.t / (1 - u ^ 2 * S₁.r' * S₂.r)
  r' := S₂.r' + S₂.t * u ^ 2 * S₁.r' * S₂.t' / (1 - u ^ 2 * S₁.r' * S₂.r)
  t' := S₁.t' * u * S₂.t' / (1 - u ^ 2 * S₁.r' * S₂.r)

/-- The formula of `comp` is what the wave picture gives.  Waves `a` and `e` come in from the left
and from the right, `b` and `f` go out to the left and to the right; in the spacer `c` runs to the
right and `d` to the left, both measured at the first scatterer. -/
theorem comp_waves (S₁ S₂ : Scatterer) (u a b c d e f d₂ : ℂ)
    (hD : 1 - u ^ 2 * S₁.r' * S₂.r ≠ 0)
    (hb : b = S₁.r * a + S₁.t' * d) (hc : c = S₁.t * a + S₁.r' * d)
    (hd₂ : d₂ = S₂.r * (u * c) + S₂.t' * e) (hd : d = u * d₂)
    (hf : f = S₂.t * (u * c) + S₂.r' * e) :
    b = (comp S₁ u S₂).r * a + (comp S₁ u S₂).t' * e ∧
      f = (comp S₁ u S₂).t * a + (comp S₁ u S₂).r' * e := by
  have hc' : c = (S₁.t * a + S₁.r' * u * S₂.t' * e) / (1 - u ^ 2 * S₁.r' * S₂.r) := by
    rw [eq_div_iff hD]
    have : c = S₁.t * a + S₁.r' * (u * (S₂.r * (u * c) + S₂.t' * e)) := by
      rw [← hd₂, ← hd]; exact hc
    linear_combination this
  have hi := mul_inv_cancel₀ hD
  subst hb hf hd hd₂
  rw [hc']
  constructor
  · simp only [comp, div_eq_mul_inv]
    linear_combination (-(S₁.t' * u * S₂.t' * e)) * hi
  · simp only [comp, div_eq_mul_inv]
    ring

/-- The stack of the layers `S 0, …, S n` with the spacers `u 0, …, u (n-1)`; it has `n + 1`
layers. -/
def stack (S : ℕ → Scatterer) (u : ℕ → ℂ) : ℕ → Scatterer
  | 0 => S 0
  | n + 1 => comp (stack S u n) (u n) (S (n + 1))

/-- Transmission probability of the stack of the `N` layers `S 0, …, S (N-1)`. -/
def stackT (S : ℕ → Scatterer) (u : ℕ → ℂ) (N : ℕ) : ℝ := (stack S u (N - 1)).transmission

/-- The layer that an electron of spin `s` sees when the layer has the magnetisation `m`: type `A`
if the spin is along the magnetisation, type `B` if it is against it. -/
def seen (A B : Scatterer) (m : ℕ → Bool) (s : Bool) : ℕ → Scatterer :=
  fun j => if s = m j then A else B

/-- All layers are magnetised in the same direction. -/
def parallel : ℕ → Bool := fun _ => true

/-- The directions of the magnetisations alternate from layer to layer. -/
def alternating : ℕ → Bool := fun j => decide (Even j)

/-- Uniform distribution of a phase on the circle `ℝ / ℤ`; the phase factor is `e^{2πix}`. -/
abbrev phase : Measure UnitAddCircle := AddCircle.haarAddCircle

/-- The phase factor `e^{2πix}` of `x ∈ ℝ / ℤ`. -/
def factor (x : UnitAddCircle) : ℂ := (AddCircle.toCircle x : ℂ)

/-- Mean transmission of `N` layers when all spacers have the same, uniformly distributed phase. -/
def meanTEqual (S : ℕ → Scatterer) (N : ℕ) : ℝ :=
  ∫ x, stackT S (fun _ => factor x) N ∂phase

/-- Phase factors of finitely many spacers (`1` beyond them). -/
def factors {n : ℕ} (x : Fin n → UnitAddCircle) (j : ℕ) : ℂ :=
  if h : j < n then factor (x ⟨j, h⟩) else 1

/-- Mean transmission of `N` layers when the phases of the `N - 1` spacers are independent and
uniformly distributed. -/
def meanTIndep (S : ℕ → Scatterer) (N : ℕ) : ℝ :=
  ∫ x : Fin (N - 1) → UnitAddCircle, stackT S (factors x) N ∂(Measure.pi fun _ => phase)

/-- Mean Landauer conductance (units of `e²/h`, sum over the two spins) of `N` layers with the
magnetisations `m`, equal spacers with one uniformly distributed phase. -/
def conductanceEqual (A B : Scatterer) (m : ℕ → Bool) (N : ℕ) : ℝ :=
  ∑ s : Bool, meanTEqual (seen A B m s) N

/-- Mean Landauer conductance of `N` layers with the magnetisations `m`, spacers with independent
uniformly distributed phases. -/
def conductanceIndep (A B : Scatterer) (m : ℕ → Bool) (N : ℕ) : ℝ :=
  ∑ s : Bool, meanTIndep (seen A B m s) N

/-- Wave number across the layers of an electron with the wave vector `k` in the plane, in a free
electron gas with the Fermi wave number `kF`. -/
def kz (kF : ℝ) (k : ℝ × ℝ) : ℝ := Real.sqrt (kF ^ 2 - (k.1 ^ 2 + k.2 ^ 2))

/-- The open channels: wave vectors in the plane inside the Fermi disc. -/
def fermiDisc (kF : ℝ) : Set (ℝ × ℝ) := {k | k.1 ^ 2 + k.2 ^ 2 < kF ^ 2}

/-- Landauer conductance per area (units of `e²/h`, sum over the two spins) of the given stack of
`N` translation invariant layers in three dimensions, with spacers of thickness `d j`.  No average
is taken: it is the sum over the transverse wave vectors. -/
def conductance3D (kF : ℝ) (A B : ℝ × ℝ → Scatterer) (m : ℕ → Bool) (d : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ s : Bool, (∫ k in fermiDisc kF,
    stackT (seen (A k) (B k) m s) (fun j => Complex.exp (Complex.I * (kz kF k * d j : ℝ))) N)
      / (2 * Real.pi) ^ 2

end GMR
