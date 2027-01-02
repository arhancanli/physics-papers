import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Statement of stage 1: the infrared bound for the pair field (Theorem A of the paper)

* `Site d L`: the torus `(ℤ/L)^d`.  `Bond d L`: the bond `b = (x, i)` joins `b.1 = x` and `b.head = x + e_i`.
* `site x A`: the matrix `A` acting on the spin at the vertex `x`, on the space of all functions of the spin configurations `V → s`.
* `g x = true`: the vertex `x` is good; on a broken vertex the spin operators are zero.  `c b ∈ {0, 1, -1}`: the field on the bonds.
* `hop S₁ S₂ g c = ∑_b c_b (S¹_x S¹_y + S²_x S²_y)`, the sum of `c_l X_l` for ONE group of spins.
* `Zone = Tr exp(β λ hop)` for one group.
* `two φ x y = ∫₀^β ∫₀^β φ(τ) φ(τ') ⟨T S¹_x(τ) S¹_y(τ')⟩ dτ dτ'` for one group at fixed `(g, c)`: the mean of `Φ_x Φ_y`.
* `weight`: the weight of `(g, c)`: `∏_v w(g_v) ∏_b π(c_b) exp((β K / 2) ∑_p ∏ g ∏ c) Zone²`, with `π(0) = 1/2`, `π(±1) = 1/4`. The square is
  there because there are two groups of spins in the same field.  `mean f`: the mean with these weights.
  Read with care: on a broken vertex the spin operators are zero, but the space `s` of that vertex stays in the trace. So `Zone²` carries the factor
  `|s|²` for every broken vertex. Therefore in the application to the electrons `w false = D exp(-β J) / |s|²` with the number `D` of broken states of a
  vertex, and `w true = 2^6`.
* `pair φ ψ x y`: the mean of `P_x P_y = Φ_x Ψ_x Φ_y Ψ_y` in the two groups at fixed `(g, c)`. For fixed `(g, c)` the groups are independent,
  so this is the product of the two means.
* `InfraredBound K`: the theorem, for real `h` on the bonds. `⟨∇_b P ∇_b' P⟩` is written out with `pair`.

`RealTraces`: the trace of every product of matrices `S¹`, `S²` is real. Total spin operators have this property (the rotation by `π` about
the first axis changes the sign of `S²`, and `S¹`, `i S²` are real).
-/

open Matrix Finset

namespace Heat

/-- The torus. -/
abbrev Site (d L : ℕ) := Fin d → ZMod L
/-- The bond `(x, i)` joins `x` and `x + e_i`. -/
abbrev Bond (d L : ℕ) := Site d L × Fin d
/-- The unit vector of direction `i`. -/
def ev {d L : ℕ} (i : Fin d) : Site d L := Pi.single i 1
/-- The second end of a bond. -/
def head {d L : ℕ} (b : Bond d L) : Site d L := b.1 + ev b.2

section Spins
variable {V s : Type} [Fintype V] [DecidableEq V] [Fintype s] [DecidableEq s]

/-- The matrix `A` at the vertex `x`. -/
def site (x : V) (A : Matrix s s ℂ) : Matrix (V → s) (V → s) ℂ :=
  fun η ζ => if ∀ y, y ≠ x → η y = ζ y then A (η x) (ζ x) else 0

/-- Every product of the two matrices has a real trace. -/
def RealTraces (S₁ S₂ : Matrix s s ℂ) : Prop := ∀ l : List Bool, ((l.map fun a : Bool => if a then S₁ else S₂).prod).trace.im = 0

end Spins

section Model
variable {d L : ℕ} [NeZero L] {s : Type} [Fintype s] [DecidableEq s] (S₁ S₂ : Matrix s s ℂ)

/-- `1` on good vertices, `0` on broken ones. -/
def on (g : Site d L → Bool) (x : Site d L) : ℝ := if g x then 1 else 0

/-- `∑_b c_b X_b` for one group. -/
noncomputable def hop (g : Site d L → Bool) (c : Bond d L → SignType) : Matrix (Site d L → s) (Site d L → s) ℂ :=
  ∑ b : Bond d L, (((c b : ℝ) * on g b.1 * on g (head b) : ℝ) : ℂ) •
    (site b.1 S₁ * site (head b) S₁ + site b.1 S₂ * site (head b) S₂)

/-- The partition function of one group. -/
noncomputable def Zone (β lam : ℝ) (g : Site d L → Bool) (c : Bond d L → SignType) : ℝ :=
  (NormedSpace.exp (((β * lam : ℝ) : ℂ) • hop S₁ S₂ g c)).trace.re

/-- The trace with the two spin operators at the times `u ≤ v`. -/
noncomputable def ordered (β lam : ℝ) (g : Site d L → Bool) (c : Bond d L → SignType) (x y : Site d L) (u v : ℝ) : ℂ :=
  (NormedSpace.exp (((u * lam : ℝ) : ℂ) • hop S₁ S₂ g c) * site x S₁ * NormedSpace.exp ((((v - u) * lam : ℝ) : ℂ) • hop S₁ S₂ g c)
    * site y S₁ * NormedSpace.exp ((((β - v) * lam : ℝ) : ℂ) • hop S₁ S₂ g c)).trace

/-- The time-ordered trace. -/
noncomputable def timeOrdered (β lam : ℝ) (g : Site d L → Bool) (c : Bond d L → SignType) (x y : Site d L) (u v : ℝ) : ℝ :=
  if u ≤ v then (ordered S₁ S₂ β lam g c x y u v).re else (ordered S₁ S₂ β lam g c y x v u).re

/-- The mean of `Φ_x Φ_y` in one group, `Φ_x = ∫ φ(τ) S¹_x(τ) dτ`. -/
noncomputable def two (β lam : ℝ) (φ : ℝ → ℝ) (g : Site d L → Bool) (c : Bond d L → SignType) (x y : Site d L) : ℝ :=
  on g x * on g y * (∫ u in (0 : ℝ)..β, ∫ v in (0 : ℝ)..β, φ u * φ v * timeOrdered S₁ S₂ β lam g c x y u v) / Zone S₁ S₂ β lam g c

/-- The product of the four signs and the four vertex variables of the face with corner `x` in the plane `i, j`. -/
def face (g : Site d L → Bool) (c : Bond d L → SignType) (x : Site d L) (i j : Fin d) : ℝ :=
  on g x * on g (x + ev i) * on g (x + ev i + ev j) * on g (x + ev j)
    * ((c (x, i) : ℝ) * (c (x + ev i, j) : ℝ) * (c (x + ev j, i) : ℝ) * (c (x, j) : ℝ))

/-- The probability of a sign. -/
noncomputable def signProb (a : SignType) : ℝ := if a = 0 then 1 / 2 else 1 / 4

/-- The weight of `(g, c)`, both groups included; `w true`, `w false` are the weights of a good and of a broken vertex. -/
noncomputable def weight (β lam K : ℝ) (w : Bool → ℝ) (g : Site d L → Bool) (c : Bond d L → SignType) : ℝ :=
  (∏ x, w (g x)) * (∏ b, signProb (c b)) * Real.exp (β * K / 2 * ∑ x, ∑ i, ∑ j, if i < j then face g c x i j else 0)
    * Zone S₁ S₂ β lam g c ^ 2

/-- The mean over `(g, c)`. -/
noncomputable def mean (β lam K : ℝ) (w : Bool → ℝ) (f : (Site d L → Bool) → (Bond d L → SignType) → ℝ) : ℝ :=
  (∑ g : Site d L → Bool, ∑ c : Bond d L → SignType, weight S₁ S₂ β lam K w g c * f g c)
    / ∑ g : Site d L → Bool, ∑ c : Bond d L → SignType, weight S₁ S₂ β lam K w g c

/-- The mean of `P_x P_y` at fixed `(g, c)`: the two groups are independent. -/
noncomputable def pair (β lam : ℝ) (φ ψ : ℝ → ℝ) (g : Site d L → Bool) (c : Bond d L → SignType) (x y : Site d L) : ℝ :=
  two S₁ S₂ β lam φ g c x y * two S₁ S₂ β lam ψ g c x y

end Model

/-- **The infrared bound (Theorem A)** on the torus `(ℤ/2r)^d`, for the coupling `K` of the faces. -/
def InfraredBound (K : ℝ) : Prop :=
  ∀ (d r : ℕ) [NeZero r] (s : Type) [Fintype s] [DecidableEq s] [Nonempty s] (S₁ S₂ : Matrix s s ℂ),
    S₁.IsHermitian → S₂.IsHermitian → RealTraces S₁ S₂ →
    ∀ (β lam : ℝ) (w : Bool → ℝ) (φ ψ : ℝ → ℝ), 0 < β → 0 < lam → 0 < w true → 0 ≤ w false →
      Continuous φ → Continuous ψ → ∫ u in (0 : ℝ)..β, φ u ^ 2 = 1 → ∫ u in (0 : ℝ)..β, ψ u ^ 2 = 1 →
      ∀ h : Bond d (2 * r) → ℝ,
        mean S₁ S₂ β lam K w (fun g c => ∑ b, ∑ b', h b * h b' *
            (pair S₁ S₂ β lam φ ψ g c b.1 b'.1 - pair S₁ S₂ β lam φ ψ g c b.1 (head b')
              - pair S₁ S₂ β lam φ ψ g c (head b) b'.1 + pair S₁ S₂ β lam φ ψ g c (head b) (head b')))
          ≤ ∑ b, h b ^ 2 *
            ((1 + 2 * mean S₁ S₂ β lam K w (fun _ c => if c b = 0 then 1 else 0)) / lam ^ 2
              + 1 / lam * mean S₁ S₂ β lam K w (fun g c => (c b : ℝ) * (two S₁ S₂ β lam φ g c b.1 (head b) + two S₁ S₂ β lam ψ g c b.1 (head b)))
              - mean S₁ S₂ β lam K w (fun g c => if c b = 0 then pair S₁ S₂ β lam φ ψ g c b.1 (head b) else 0))

end Heat
