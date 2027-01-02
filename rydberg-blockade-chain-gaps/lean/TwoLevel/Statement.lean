import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A gap, or two low levels, on every larger ring, from traces on rings of `n - 2`, `n` and `n + 1` sites

Only numbers occur in this file.  Inverse temperatures are called `b`, ring lengths `N` and `L`.
-/

namespace TwoLevel

/-- Two families of spectra that are tied together by traces.
* `E N i`, `i : Λ N`: the energies of the ring of `N` sites, with multiplicity (one label for each state);
* `κ b a`, `a = 0, 1, 2, ...`: the eigenvalues, with multiplicity, of one real symmetric operator `K_b` that
  does not know `N`; ordered by absolute value, the first one positive.
For every `N ≥ 2`, even or odd, and every `b > 0` the partition function is the trace of the `N`-th power.

`trace` is demanded for ALL `b > 0` and ALL `N ≥ 2`, although the rules below use it only at `b, 2b, 4b, 8b, ...`.
For the ring of atoms with blockade this is Lemma 1 of the paper (the operator `K_β` on histories of one atom);
it is an assumption here and is not proved in this file. -/
structure RingSystem where
  κ : ℝ → ℕ → ℝ
  Λ : ℕ → Type
  E : (N : ℕ) → Λ N → ℝ
  top_pos : ∀ b, 0 < b → 0 < κ b 0
  ordered : ∀ b, 0 < b → ∀ a, |κ b (a + 1)| ≤ |κ b a|
  summable_sq : ∀ b, 0 < b → Summable fun a => κ b a ^ 2
  summable_exp : ∀ b, 0 < b → ∀ N, 2 ≤ N → Summable fun i : Λ N => Real.exp (-b * E N i)
  trace : ∀ b, 0 < b → ∀ N, 2 ≤ N → ∑' i : Λ N, Real.exp (-b * E N i) = ∑' a, κ b a ^ N

variable (S : RingSystem)

/-- The partition function of the ring of `N` sites at the inverse temperature `b`. -/
noncomputable def RingSystem.Z (b : ℝ) (N : ℕ) : ℝ := ∑' i : S.Λ N, Real.exp (-b * S.E N i)

/-! ## Conclusions -/

/-- One state lies at least `g` below all others. -/
def OneLevel (N : ℕ) (g : ℝ) : Prop :=
  ∃ i₀ : S.Λ N, ∀ i, i ≠ i₀ → S.E N i₀ + g ≤ S.E N i

/-- Two states `i₀`, `i₁`: the second at most `δ` above the first, every other state at least `g` above both. -/
def TwoLevels (N : ℕ) (g δ : ℝ) : Prop :=
  ∃ i₀ i₁ : S.Λ N, i₀ ≠ i₁ ∧ S.E N i₀ ≤ S.E N i₁ ∧ S.E N i₁ ≤ S.E N i₀ + δ ∧
    ∀ i, i ≠ i₀ → i ≠ i₁ → S.E N i₁ + g ≤ S.E N i

/-! ## Data at one length `L` and one inverse temperature `b` -/

/-- Data of the rule for one level: `Z_{2L}(b) ≥ (1-p) Z_L(b)²` and `Z_{2L}(2b) ≥ (1-q) Z_{2L}(b)²`. -/
structure OneData (L : ℕ) (b p q : ℝ) : Prop where
  length : (1 - p) * S.Z b L ^ 2 ≤ S.Z b (2 * L)
  temperature : (1 - q) * S.Z b (2 * L) ^ 2 ≤ S.Z (2 * b) (2 * L)

/-- Data of the rule for two levels.  `e₁`, `e₂`, `v` say that the sum of the squares of the weights
`exp(-bE)/Z` is close to one half: `Z_L(2b)/Z_L(b)² ≤ (1+e₁)/2`, `Z_L(4b)/Z_L(2b)² ≤ (1+e₂)/2`,
`Z_{2L}(2b)/Z_{2L}(b)² ≥ (1-v)/2`. -/
structure TwoData (L : ℕ) (b u d e₁ e₂ v : ℝ) : Prop where
  negative : S.κ b 1 < 0
  second : 1 - d ≤ (|S.κ b 1| / S.κ b 0) ^ L
  rest : ∑' a, (|S.κ b (a + 2)| / S.κ b 0) ^ L ≤ u
  upper : 2 * S.Z (2 * b) L ≤ (1 + e₁) * S.Z b L ^ 2
  upper' : 2 * S.Z (4 * b) L ≤ (1 + e₂) * S.Z (2 * b) L ^ 2
  lower : (1 - v) * S.Z b (2 * L) ^ 2 ≤ 2 * S.Z (2 * b) (2 * L)

/-! ## The same data from traces on the rings of `L - 2`, `L` and `L + 1` sites alone -/

/-- Traces that are enough for `OneData`.  `η` bounds the ratio of `∑ κ^(L+1)` and `∑ |κ|^(L+1)`;
without the odd ring take `η = 1`. -/
structure OneTraces (L : ℕ) (b p q η : ℝ) : Prop where
  eta_nonneg : 0 ≤ η
  eta_le : η ≤ 1
  odd : η = 1 ∨ S.Z b (L + 1) ^ 2 * S.Z b (L - 2) ≤ η ^ 2 * S.Z b L ^ 3
  length : (1 - p) * S.Z b (L - 2) ^ (L / 2) ≤ S.Z b L ^ (L / 2 - 1)
  temperature : (1 - q) * ((1 + η ^ 2) / 2) ^ 2 * S.Z b L ^ 4 * S.Z (2 * b) (L - 2) ^ (L / 2)
    ≤ S.Z (2 * b) L ^ (L / 2 + 1)

/-- Traces that are enough for `TwoData`; `W = (1+η)/2` and `π` bound the largest weight `κ₀^L / Z_L` from
above and from below. -/
structure TwoTraces (L : ℕ) (b u d e₁ e₂ v η W π : ℝ) : Prop where
  eta_nonneg : 0 ≤ η
  eta_lt : η < 1
  W_eq : W = (1 + η) / 2
  pi_pos : 0 < π
  odd : S.Z b (L + 1) ^ 2 * S.Z b (L - 2) ≤ η ^ 2 * S.Z b L ^ 3
  length : π * S.Z b (L - 2) ^ (L / 2) ≤ S.Z b L ^ (L / 2 - 1)
  rest_pi : 1 - π - 2 * π * (1 - π) ≤ u * π * (1 - π)
  rest_W : 1 - π - 2 * W * (1 - W) ≤ u * π * (1 - W)
  second : (1 - d) * (W * (1 - W)) ≤ π - W ^ 2
  sign : W < 1 - u
  upper : 2 * S.Z (2 * b) L ≤ (1 + e₁) * S.Z b L ^ 2
  upper' : 2 * S.Z (4 * b) L ≤ (1 + e₂) * S.Z (2 * b) L ^ 2
  temperature : (1 - v) * (1 + η ^ 2) ^ 2 * S.Z b L ^ 4 * S.Z (2 * b) (L - 2) ^ (L / 2)
    ≤ 8 * S.Z (2 * b) L ^ (L / 2 + 1)

/-! ## The rules -/

/-- If `p, q ≤ m` at one even length `L` and one `b`, then EVERY ring of at least `2L` sites, even or odd,
has one lowest state and above it the gap `g / b`. -/
def OneLevelRule (m g : ℝ) : Prop :=
  ∀ (S : RingSystem) (L : ℕ) (b p q : ℝ), Even L → 2 ≤ L → 0 < b → p ≤ m → q ≤ m →
    OneData S L b p q → ∀ N, 2 * L ≤ N → OneLevel S N (g / b)

/-- If the five numbers are `≤ m` at one even length `L` and one `b`, then EVERY even ring of at least `2L`
sites has two low states; their distance is at most `exp(-gN/(4L)) / (8b)`, and every other state lies at
least `g / b` above both. -/
def TwoLevelRule (m g : ℝ) : Prop :=
  ∀ (S : RingSystem) (L : ℕ) (b u d e₁ e₂ v : ℝ), Even L → 2 ≤ L → 0 < b →
    u ≤ m → d ≤ m → e₁ ≤ m → e₂ ≤ m → v ≤ m → TwoData S L b u d e₁ e₂ v →
    ∀ N, Even N → 2 * L ≤ N → TwoLevels S N (g / b) (Real.exp (-(g * N / (4 * L))) / (8 * b))

/-- The rule for one level, from traces on rings of at most `L + 1` sites. -/
def OneTraceRule (m g : ℝ) : Prop :=
  ∀ (S : RingSystem) (L : ℕ) (b p q η : ℝ), Even L → 4 ≤ L → 0 < b → p ≤ m → q ≤ m →
    OneTraces S L b p q η → ∀ N, 2 * L ≤ N → OneLevel S N (g / b)

/-- The rule for two levels, from traces on rings of at most `L + 1` sites. -/
def TwoTraceRule (m g : ℝ) : Prop :=
  ∀ (S : RingSystem) (L : ℕ) (b u d e₁ e₂ v η W π : ℝ), Even L → 4 ≤ L → 0 < b → 0 ≤ d →
    u ≤ m → d ≤ m → e₁ ≤ m → e₂ ≤ m → v ≤ m → TwoTraces S L b u d e₁ e₂ v η W π →
    ∀ N, Even N → 2 * L ≤ N → TwoLevels S N (g / b) (Real.exp (-(g * N / (4 * L))) / (8 * b))

/-- STAGE 1 and 2 together.  The first box for two levels is that of the paper (4.2e-3); the second one is
smaller and has a better gap. -/
def MainStatement : Prop :=
  (OneLevelRule (1 / 10) (3 / 5) ∧ TwoLevelRule (21 / 5000) (1 / 40) ∧ TwoLevelRule (3 / 1000) (2 / 5)) ∧
  (OneTraceRule (1 / 10) (3 / 5) ∧ TwoTraceRule (21 / 5000) (1 / 40) ∧ TwoTraceRule (3 / 1000) (2 / 5))

end TwoLevel
