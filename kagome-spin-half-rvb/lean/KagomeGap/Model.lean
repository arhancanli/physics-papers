import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic

/-! **The model** (Section 2 of the paper), only what the statement of the gap theorem on parallelograms needs.
Points of `ℤ²` = hexagons of the kagome lattice; site = step between neighbouring points; `u₀ = (1,0)`, `u₁ = (0,1)`, `u₂ = (-1,1)`. -/

namespace KagomeGap.Kagome
open scoped InnerProductSpace

/-- the step from `(x, y)` in the direction `u_d` -/
structure Site where
  x : ℤ
  y : ℤ
  d : Fin 3
deriving DecidableEq, Repr

/-- `up`: the corners `p, p+u₀, p+u₁`; not `up`: `p, p+u₁, p+u₂`; `p = (x, y)` -/
structure Tri where
  x : ℤ
  y : ℤ
  up : Bool
deriving DecidableEq, Repr

/-- the three sides, anticlockwise -/
def Tri.side (t : Tri) (k : Fin 3) : Site :=
  if t.up then ![⟨t.x, t.y, 0⟩, ⟨t.x + 1, t.y, 2⟩, ⟨t.x, t.y, 1⟩] k
  else ![⟨t.x, t.y, 1⟩, ⟨t.x - 1, t.y + 1, 0⟩, ⟨t.x, t.y, 2⟩] k

/-- the six triangles at the point `(x, y)` -/
def star (x y : ℤ) : Finset Tri :=
  {⟨x, y, true⟩, ⟨x - 1, y, true⟩, ⟨x, y - 1, true⟩, ⟨x, y, false⟩, ⟨x, y - 1, false⟩, ⟨x + 1, y - 1, false⟩}

/-- the parallelogram `R_{a,b}`: the tiles in the columns `0 .. a-1` and the rows `0 .. b-1`; tile `(m, n)` = star of `(m-n, m+2n)` -/
def para (a b : ℕ) : Finset Tri :=
  (Finset.range a ×ˢ Finset.range b).biUnion fun p => star ((p.1 : ℤ) - p.2) (p.1 + 2 * p.2)

def sites (R : Finset Tri) : Finset Site := R.biUnion fun t => Finset.univ.image t.side

/-- the number of triangles of `R` with the side `s` -/
def deg (R : Finset Tri) (s : Site) : ℕ := (R.filter fun t => ∃ k, t.side k = s).card

def legs (R : Finset Tri) : Finset Site := (sites R).filter fun s => deg R s = 1

/-- a label: `none` = the spin of the leg is used inside (`0` in the paper), `some s` = it is used outside and has the value `s` -/
abbrev Label := Site → Option (Fin 2)

/-- a choice for every triangle: no pair, or the pair of the two sides other than `f` -/
abbrev Choice (R : Finset Tri) := ↥R → Option (Fin 3)

/-- how many triangles of `R` use the spin `s` -/
def used {R : Finset Tri} (c : Choice R) (s : Site) : ℕ :=
  (Finset.univ.filter fun p : ↥R × Fin 3 => p.1.1.side p.2 = s ∧ ∃ f, c p.1 = some f ∧ f ≠ p.2).card

/-- a covering with the label `l`: a spin is used once, or not at all if it is a leg that is used outside -/
def Covers {R : Finset Tri} (c : Choice R) (l : Label) : Prop :=
  ∀ s ∈ sites R, used c s = if deg R s = 1 ∧ l s ≠ none then 0 else 1

instance {R : Finset Tri} (c : Choice R) (l : Label) : Decidable (Covers c l) := by unfold Covers; infer_instance

/-- the singlet `|12> - |21>` (without `1/√2`: a positive factor that depends only on the label) -/
def sing (a b : Fin 2) : ℤ := if a = b then 0 else if a = 0 then 1 else -1

def amp {R : Finset Tri} (c : Choice R) (σ : Site → Fin 2) : ℤ :=
  ∏ t : ↥R, match c t with
    | none => 1
    | some f => sing (σ (t.1.side (f + 1))) (σ (t.1.side (f + 2)))

/-- `V_R |l>` at the configuration `σ`: the sum of all coverings with the label `l` -/
def V (R : Finset Tri) (l : Label) (σ : Site → Fin 2) : ℤ :=
  if ∀ s ∈ legs R, l s = none ∨ l s = some (σ s) then ∑ c : Choice R, if Covers c l then amp c σ else 0 else 0

/-- the spins 1/2 on the sites of `R` -/
abbrev Hilb (R : Finset Tri) := EuclideanSpace ℂ (↥(sites R) → Fin 2)

/-- a configuration on `R`, continued by 0 -/
def ext {R : Finset Tri} (σ : ↥(sites R) → Fin 2) (s : Site) : Fin 2 := if h : s ∈ sites R then σ ⟨s, h⟩ else 0

/-- `V_F |l>` times the configuration `τ` of the other spins -/
noncomputable def vec (R F : Finset Tri) (l : Label) (τ : Site → Fin 2) : Hilb R :=
  WithLp.toLp 2 fun σ => if ∀ s ∈ sites R, s ∉ sites F → ext σ s = τ s then (V F l (ext σ) : ℂ) else 0

/-- `G_F ⊗ (all other spins)` -/
noncomputable def ground (R F : Finset Tri) : Submodule ℂ (Hilb R) :=
  Submodule.span ℂ (Set.range fun p : Label × (Site → Fin 2) => vec R F p.1 p.2)

/-- translation by `(u, v)` -/
def shift (z : ℤ × ℤ) (F : Finset Tri) : Finset Tri := F.image fun t => ⟨t.x + z.1, t.y + z.2, t.up⟩

/-- all translates of `F = R_{2,2}` inside `R`. (`F` contains the triangle `(0, 0, up)`, so no translate is forgotten.) -/
def terms (R : Finset Tri) : Finset (ℤ × ℤ) := (R.image fun t => (t.x, t.y)).filter fun z => shift z (para 2 2) ⊆ R

/-- `H_R = ∑ (1 - projection onto G_F' ⊗ ...)` -/
noncomputable def ham (R : Finset Tri) : Hilb R →L[ℂ] Hilb R :=
  ∑ z ∈ terms R, (1 - (ground R (shift z (para 2 2))).starProjection)

/-- **Theorem 2.1 (i) as a statement**: the kernel of `H_R` is `G_R`, all other eigenvalues are at least `γ`,
one `γ` for all parallelograms. A definition, NOT proved here. -/
def GapOnParallelograms : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → ∀ ψ : Hilb (para a b),
    (ham (para a b) ψ = 0 ↔ ψ ∈ ground (para a b) (para a b)) ∧
    γ * (‖ψ‖ ^ 2 - ‖(ground (para a b) (para a b)).starProjection ψ‖ ^ 2) ≤ (⟪ψ, ham (para a b) ψ⟫_ℂ).re

/-- no translate is forgotten -/
theorem mem_terms (R : Finset Tri) (z : ℤ × ℤ) : z ∈ terms R ↔ shift z (para 2 2) ⊆ R := by
  refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩
  have o : (⟨0, 0, true⟩ : Tri) ∈ para 2 2 := by decide
  have : (⟨0 + z.1, 0 + z.2, true⟩ : Tri) ∈ R := h (Finset.mem_image.2 ⟨_, o, rfl⟩)
  exact Finset.mem_image.2 ⟨_, this, by simp⟩

/-! Counts of Section 2.1: one tile: 6 triangles, 12 sites, 6 legs; the block `F`: 24 triangles, 43 sites, 14 legs. -/
example : (para 1 1).card = 6 ∧ (sites (para 1 1)).card = 12 ∧ (legs (para 1 1)).card = 6 := by decide +kernel
example : (para 2 2).card = 24 ∧ (sites (para 2 2)).card = 43 ∧ (legs (para 2 2)).card = 14 := by decide +kernel
end KagomeGap.Kagome
