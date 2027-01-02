import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Coherence from a finite store: the statements

Cut time at one moment.  `A` is a mode of the light that has left before the cut, `B` a mode of the light that
leaves after it.  The store holds at most `n` quanta at the cut and no phase comes in afterwards.  Then

  `|⟨A† B⟩| ≤ cos(π/(n+2)) · (N_A + N_B + 1)/2`.

Everything takes place in one complex Hilbert space `H`, of any dimension: light that has left, store, and all
inputs that arrive later.  Operators are taken at the time of the cut; `B` is the later mode followed back to the
cut (Heisenberg picture), so it acts on store and inputs.  `A` and `B` are unbounded, with their domains.

What is NOT formal, and has to be believed by a physicist:
* that a wave packet of the real beam is a `Mode`, that the evolution after the cut conserves the charge (so that
  `B` lowers "store plus inputs" by one), and that `A` commutes with everything on the side of the device;
* that a density operator which commutes with the charge of the inputs is a sum `∑ |Ψ i⟩⟨Ψ i|` of vectors with a
  definite charge of the inputs (spectral theorem);
* that exponential wave packets of a stationary beam have the photon numbers and the coherence written in `Beam`.
The completely positive map from the store to the later mode is not needed for `OneCut`.  `OneCutStore` and
`MapLemma` are the form of version 1 of the paper and of its programs (the remark after Theorem 2 in version 2): there
the later mode enters only through two operators on the store.
-/

open scoped InnerProductSpace
open MeasureTheory

noncomputable section

namespace Handover

universe u v

/-! ## Modes, cuts, states -/

section Defs

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- One mode of light.  `a` annihilates a photon, `ad` creates one.  Both are defined on a dense subspace `dom`
(for a real mode: the vectors with a finite mean number of photons).  `adjoint` says that `ad` is the adjoint of
`a`; `ccr` is `a a† - a† a = 1`, written with scalar products because `a` and `a†` are not bounded. -/
structure Mode (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  dom : Submodule ℂ H
  dense : Dense (dom : Set H)
  a : dom →ₗ[ℂ] H
  ad : dom →ₗ[ℂ] H
  adjoint : ∀ x y : dom, ⟪a x, (y : H)⟫_ℂ = ⟪(x : H), ad y⟫_ℂ
  ccr : ∀ x y : dom, ⟪ad x, ad y⟫_ℂ = ⟪a x, a y⟫_ℂ + ⟪(x : H), (y : H)⟫_ℂ

/-- The bounded operator `T` commutes with the mode: it maps the domain into itself, `a T = T a`, `a† T = T a†`. -/
def Mode.CommutesWith (M : Mode H) (T : H →L[ℂ] H) : Prop :=
  ∀ x : M.dom, ∃ h : T x ∈ M.dom, M.a ⟨T x, h⟩ = T (M.a x) ∧ M.ad ⟨T x, h⟩ = T (M.ad x)

/-- Projection on "store and inputs together have the charge `M`": `∑ₖ P k · Q (M - k)`. -/
def total {n : ℕ} (P : Fin (n + 1) → H →L[ℂ] H) (Q : ℤ → H →L[ℂ] H) (M : ℤ) : H →L[ℂ] H :=
  ∑ k : Fin (n + 1), P k * Q (M - (k : ℕ))

variable [CompleteSpace H]

/-- One cut, with a store of at most `n` quanta.
* `P k` projects on "the store holds `k` quanta", `k = 0, ..., n`; each value may have any number of inner states;
* `Q m` projects on "the later inputs carry the charge `m`" (pump, vacuum, heat baths), `m` any integer;
* `A` is a mode of the light that has already left: it commutes with store, inputs and `B`;
* `B` is a mode of the later light.  `charge` is the conservation law: `B` lowers the charge of store plus inputs
  by exactly one, `B T_M = T_{M-1} B` with `T_M = total P Q M`.
`A_B` is `A† B = B A†`, written with scalar products on the common domain. -/
structure Cut (n : ℕ) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  A : Mode H
  B : Mode H
  P : Fin (n + 1) → H →L[ℂ] H
  Q : ℤ → H →L[ℂ] H
  P_proj : ∀ k, IsStarProjection (P k)
  P_orth : ∀ j k, j ≠ k → P j * P k = 0
  P_sum : ∑ k, P k = 1
  Q_proj : ∀ m, IsStarProjection (Q m)
  Q_orth : ∀ l m, l ≠ m → Q l * Q m = 0
  P_Q : ∀ k m, Commute (P k) (Q m)
  A_P : ∀ k, A.CommutesWith (P k)
  A_Q : ∀ m, A.CommutesWith (Q m)
  A_B : ∀ (x y : H) (hx : x ∈ A.dom) (hx' : x ∈ B.dom) (hy : y ∈ A.dom) (hy' : y ∈ B.dom),
    ⟪A.a ⟨x, hx⟩, B.a ⟨y, hy'⟩⟫_ℂ = ⟪B.ad ⟨x, hx'⟩, A.ad ⟨y, hy⟩⟫_ℂ
  charge : ∀ (M : ℤ) (x : B.dom), ∃ h : total P Q M x ∈ B.dom,
    B.a ⟨total P Q M x, h⟩ = total P Q (M - 1) (B.a x)

/-- A state at the cut: the density operator `∑ᵢ |Ψ i⟩⟨Ψ i|` with trace one and finite photon numbers.  `charge`:
the state has no coherence between different charges of the INPUTS, so the inputs bring no phase.  Nothing is
asked of light and store: before the cut the device may have been locked to anything.  (A product of any state of
light and store with an input state that commutes with its charge has this form.)
Correlations of the past with the inputs are allowed if they carry no phase, for example every mixture of such
products.  Excluded is, for example, thermal light from ONE lamp of which one part has passed before the cut and
another part arrives after it.  That state is a mixture of products too, but of coherent states with a common phase,
so it has coherence between different charges of the inputs.  Such light has to be counted in the store. -/
structure State {n : ℕ} (C : Cut n H) (ι : Type v) where
  Ψ : ι → H
  inA : ∀ i, Ψ i ∈ C.A.dom
  inB : ∀ i, Ψ i ∈ C.B.dom
  norm : HasSum (fun i => ‖Ψ i‖ ^ 2) 1
  finA : Summable fun i => ‖C.A.a ⟨Ψ i, inA i⟩‖ ^ 2
  finB : Summable fun i => ‖C.B.a ⟨Ψ i, inB i⟩‖ ^ 2
  charge : ∀ i, ∃ m, C.Q m (Ψ i) = Ψ i

/-- `c n = cos(π/(n+2))`: 0, 0.5, 0.707, 0.809, ... -/
def c (n : ℕ) : ℝ := Real.cos (Real.pi / (n + 2))

/-- The constant grows strictly with `n` and tends to 1: a large store gives no useful limit. -/
def LargeStores : Prop := StrictMono c ∧ Filter.Tendsto c Filter.atTop (nhds 1)

/-- The weights `s n k = sin(π(k+1)/(n+2))`, positive for `k = 0, ..., n`. -/
def s (n k : ℕ) : ℝ := Real.sin (Real.pi * (k + 1) / (n + 2))

namespace State

variable {n : ℕ} {C : Cut n H} {ι : Type v} (ω : State C ι)

/-- Mean photon number `⟨A† A⟩`. -/
def NA : ℝ := ∑' i, ‖C.A.a ⟨ω.Ψ i, ω.inA i⟩‖ ^ 2

/-- Mean photon number `⟨B† B⟩`. -/
def NB : ℝ := ∑' i, ‖C.B.a ⟨ω.Ψ i, ω.inB i⟩‖ ^ 2

/-- The coherence `⟨A† B⟩`, a complex number: size and phase of the interference fringes. -/
def coh : ℂ := ∑' i, ⟪C.A.a ⟨ω.Ψ i, ω.inA i⟩, C.B.a ⟨ω.Ψ i, ω.inB i⟩⟫_ℂ

/-- Probability that the store holds `k` quanta at the cut. -/
def q (k : Fin (n + 1)) : ℝ := ∑' i, ‖C.P k (ω.Ψ i)‖ ^ 2

/-- The number `r` of the paper: `1/(2c) ∑_{k=1}^{n} q k · s (k-1) / s k`; it depends on the store only. -/
def r : ℝ := (∑ k : Fin n, ω.q k.succ * s n k / s n (k + 1)) / (2 * c n)

end State

/-- **Theorem 2, one cut.**  For every Hilbert space, cut and state:
`|⟨A†B⟩| ≤ c √((N_A + r)(N_B + 1 - r)) ≤ c (N_A + N_B + 1)/2`, `0 ≤ r ≤ 1`, `c = cos(π/(n+2))`.
(`n = 0` is included: `c = 0`, no coherence passes an empty store.) -/
def OneCut : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (n : ℕ) (C : Cut n H) (ι : Type v) (ω : State C ι),
    0 ≤ ω.r ∧ ω.r ≤ 1 ∧
    ‖ω.coh‖ ≤ c n * √((ω.NA + ω.r) * (ω.NB + 1 - ω.r)) ∧
    c n * √((ω.NA + ω.r) * (ω.NB + 1 - ω.r)) ≤ c n * ((ω.NA + ω.NB + 1) / 2)

end Defs

/-! ## Two operators on the store (the remark after Theorem 2) -/

section Store

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- As in the remark after Theorem 2: of the later mode only two operators on the store are left, `b` (the image of
`B`) and `E` (the image of `B† B`).  `lower`: `P j b P k = 0` unless `j = k - 1`; `b† b ≤ E`, `b b† ≤ E + 1`.
Here `b` and `E` are bounded (always so if the store has finitely many states); `A` is still unbounded. -/
structure StoreCut (n : ℕ) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  A : Mode H
  P : Fin (n + 1) → H →L[ℂ] H
  b : H →L[ℂ] H
  E : H →L[ℂ] H
  P_proj : ∀ k, IsStarProjection (P k)
  P_sum : ∑ k, P k = 1
  A_P : ∀ k, A.CommutesWith (P k)
  A_b : A.CommutesWith b
  lower : ∀ j k : Fin (n + 1), (j : ℕ) + 1 ≠ k → P j * b * P k = 0
  E_P : ∀ k, Commute (P k) E
  le_E : star b * b ≤ E
  le_E_one : b * star b ≤ E + 1

/-- **Theorem 2 with two operators on the store.**  State `∑ᵢ |Ψ i⟩⟨Ψ i|` of light and store, `N_B = ⟨E⟩`. -/
def OneCutStore : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (n : ℕ) (C : StoreCut n H) (ι : Type v) (Ψ : ι → H) (inA : ∀ i, Ψ i ∈ C.A.dom),
    HasSum (fun i => ‖Ψ i‖ ^ 2) 1 → Summable (fun i => ‖C.A.a ⟨Ψ i, inA i⟩‖ ^ 2) →
    ‖∑' i, ⟪C.A.a ⟨Ψ i, inA i⟩, C.b (Ψ i)⟫_ℂ‖ ≤
      c n * ((∑' i, ‖C.A.a ⟨Ψ i, inA i⟩‖ ^ 2 + ∑' i, (⟪Ψ i, C.E (Ψ i)⟫_ℂ).re + 1) / 2)

/-- **The map from the store to the later mode, for bounded operators.**  The map `Y ↦ ∑ₘ (V m)† Y (V m)`, `∑ₘ (V m)† (V m) = 1`, is the general
completely positive unital map in finite dimension (Kraus); `V m` adds the input with charge `κ m`, so it turns
`k` quanta in the store into the total charge `k + κ m`.  If `B` lowers the total charge by one and
`B B† ≤ B† B + 1`, the images `b` of `B` and `E` of `B† B` have all properties asked for in `StoreCut`. -/
def MapLemma : Prop :=
  ∀ (S : Type u) [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]
    (T : Type v) [NormedAddCommGroup T] [InnerProductSpace ℂ T] [CompleteSpace T]
    (n : ℕ) (P : Fin (n + 1) → S →L[ℂ] S) (R : ℤ → T →L[ℂ] T) (μ : Type) [Fintype μ]
    (V : μ → S →L[ℂ] T) (κ : μ → ℤ) (B : T →L[ℂ] T),
    (∀ k, IsStarProjection (P k)) → (∀ M, IsStarProjection (R M)) → (∀ L M, L ≠ M → R L * R M = 0) →
    ∑ m, (V m).adjoint ∘L V m = 1 → (∀ m k, V m ∘L P k = R ((k : ℕ) + κ m) ∘L V m) →
    (∀ M, B * R M = R (M - 1) * B) → B * star B ≤ star B * B + 1 →
    let b := ∑ m, (V m).adjoint ∘L B ∘L V m
    let E := ∑ m, (V m).adjoint ∘L (star B * B) ∘L V m
    (∀ j k : Fin (n + 1), (j : ℕ) + 1 ≠ k → P j * b * P k = 0) ∧ (∀ k, Commute (P k) E) ∧
      star b * b ≤ E ∧ b * star b ≤ E + 1

end Store

/-! ## The constant is the best one -/

/-- "Some cut with at most `n` stored quanta has the photon numbers `x`, `y` and the coherence `g`."
The Hilbert space lives in `Type` (the lowest universe).  This is no loss: a separable Hilbert space is a copy of
`ℓ²` of a countable set, which lives there, and light, store and inputs of physics are separable.  `OneCut` itself
is stated for all universes. -/
def Reaches (n : ℕ) (x y : ℝ) (g : ℂ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (C : Cut n H) (ι : Type) (ω : State C ι), ω.NA = x ∧ ω.NB = y ∧ ω.coh = g

/-- Wave functions of three numbers: photons in `A`, quanta `0, ..., n` in the store, quanta in the input. -/
abbrev Space (n : ℕ) : Type := lp (fun _ : ℕ × Fin (n + 1) × ℕ => ℂ) 2

/-- **The device.**  For every `n ≥ 1` and `m = 0, 1, 2, ...`, with `N = m + n/2`, there are a cut and a pure state
with `N_A = N_B = N` and `|⟨A†B⟩| ≥ c (N + 1/2) √(1 - ((n-1)/(2N+1))²)`.  The first three lines say that it is an
honest tensor product: `P k` and `Q j` read the numbers of store and input, `A` is the standard ladder operator of
the first factor; the fourth, that the input is the number state with `m` quanta. -/
def Device : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, ∃ (C : Cut n (Space n)) (ω : State C Unit),
    (∀ k (φ : Space n) x, C.P k φ x = if x.2.1 = k then φ x else 0) ∧
    (∀ j (φ : Space n) x, C.Q j φ x = if (x.2.2 : ℤ) = j then φ x else 0) ∧
    (∀ (φ : C.A.dom) x, C.A.a φ x = (√(x.1 + 1) : ℝ) * (φ : Space n) (x.1 + 1, x.2)) ∧
    (∀ i, C.Q m (ω.Ψ i) = ω.Ψ i) ∧
    ω.NA = m + n / 2 ∧ ω.NB = m + n / 2 ∧
    c n * ((m + n / 2 : ℝ) + 1 / 2) * √(1 - ((n - 1) / (2 * (m + n / 2 : ℝ) + 1)) ^ 2) ≤ ‖ω.coh‖

/-- **Best constant.**  No number below `cos(π/(n+2))` bounds the visibility `|⟨A†B⟩|/N`. -/
def BestConstant : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ ε > 0, ∃ N > 0, ∃ g, Reaches n N N g ∧ c n - ε < ‖g‖ / N

/-- **Example `n = 1`**: the bound `½ (N + ½)` is reached exactly for `N = ½, 3/2, 5/2, ...`. -/
def OneQuantum : Prop :=
  c 1 = 1 / 2 ∧ ∀ m : ℕ, ∃ g, Reaches 1 (m + 1 / 2) (m + 1 / 2) g ∧ ‖g‖ = 1 / 2 * ((m + 1 / 2 : ℝ) + 1 / 2)

/-- **Control.**  With one more quantum in the store the bound with the constant of `n` is false. -/
def Control : Prop :=
  ∀ n : ℕ, ∃ N > 0, ∃ g, Reaches (n + 1) N N g ∧ c n * ((N + N + 1) / 2) < ‖g‖

/-! ## Stationary beams -/

/-- **Corollary 5 (a), as pure algebra.**  `N y = C b/(b + y)` is the photon number of an exponential mode of
rate `y` for a line with peak `C` and half width `b`.  The growth law holds for all `y > 0` exactly if
`1 + 2C ≤ cot⁴(π/(2(n+2)))`. -/
def LorentzAlgebra : Prop :=
  ∀ (n : ℕ) (C b : ℝ), 0 ≤ C → 0 < b →
    ((∀ y > 0, -y * deriv (fun y => C * b / (b + y)) y ≤ c n * (C * b / (b + y) + 1 / 2)) ↔
      1 + 2 * C ≤ Real.cot (Real.pi / (2 * (n + 2))) ^ 4)

/-- Photon number of an exponential mode with rate `y`: `N_y = ∫ e^{-y|t|} G(t) dt`. -/
def photons (G : ℝ → ℂ) (y : ℝ) : ℝ := ∫ t : ℝ, Real.exp (-(y * |t|)) * (G t).re

/-- A stationary beam from a store with at most `n` quanta: `G t = ⟨b†(u+t) b(u)⟩`, measurable, bounded by the
flux.  `cut`: for each `y > 0` the exponential modes that end and begin at the cut are the two modes of a cut in the
sense above (`Reaches`, Hilbert space in `Type`, see there), with photon numbers `N_y` and coherence `2y ∫₀^∞ τ e^{-yτ} G(-τ) dτ`. -/
structure Beam (n : ℕ) where
  G : ℝ → ℂ
  flux : ℝ
  meas : AEStronglyMeasurable G volume
  bound : ∀ t, ‖G t‖ ≤ flux
  herm : ∀ t, G (-t) = starRingEnd ℂ (G t)
  cut : ∀ y > 0, Reaches n (photons G y) (photons G y)
    (((2 * y : ℝ) : ℂ) * ∫ τ in Set.Ioi (0 : ℝ), ((τ * Real.exp (-(y * τ)) : ℝ) : ℂ) * G (-τ))

/-- **Theorem 4.**  `-y N'(y) ≤ c (N_y + ½)`, and `(N_y + ½) y^c` does not decrease with `y`. -/
def Growth : Prop :=
  ∀ (n : ℕ) (β : Beam n),
    (∀ y > 0, DifferentiableAt ℝ (photons β.G) y ∧
      -y * deriv (photons β.G) y ≤ c n * (photons β.G y + 1 / 2)) ∧
    MonotoneOn (fun y => (photons β.G y + 1 / 2) * y ^ c n) (Set.Ioi 0)

/-- **Corollary 5 (a).**  A beam whose line is Lorentzian with peak `C` (photons in the best mode) and half width `b`
has `1 + 2C ≤ cot⁴(π/(2(n+2)))`. -/
def LorentzBeam : Prop :=
  ∀ (n : ℕ) (β : Beam n) (C b : ℝ), 0 ≤ C → 0 < b → (∀ y > 0, photons β.G y = C * b / (b + y)) →
    1 + 2 * C ≤ Real.cot (Real.pi / (2 * (n + 2))) ^ 4

end Handover
