import PairOrder.Model
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.DeriveFintype

/-!
# Statement of stage 2: order of electron pairs at every temperature `0 < T ≤ 2.5 t`, in the limit of infinite volume

* `Vertex L = (ℤ/L)³`.  `Slot M`: the `2 M + 7` orbitals of a vertex: `orb f i` the site orbital `i` of the group `f`; `fwd j`, `bwd j` the near ends of the
  edges to `v + e_j` and `v - e_j`; `idle` the idle orbital.
* `c (a, true)`, `c (a, false)` annihilate an electron with spin up, down in the orbital `a`. They are any operators on any finite-dimensional
  complex Hilbert space with the canonical anticommutation relations (`PairOrder.Electrons`; `PairOrder.electrons_fock` constructs them on the Fock space).
* `singlet c a b` creates a normalised singlet. `cluster c v A` creates one electron on every orbital of the even set `A`, in singlets: first with second,
  third with fourth, ... in the fixed order `slots`. The first two slots are the first orbitals of the two groups; so the cluster of a set
  that contains both is the singlet `Q⁺` times the cluster of the rest, as in the paper.
* `swap c v A' A = |s_A'⟩⟨s_A|` on the vertex `v`; `good c v = ∑_A swap A A` is the projection `P_v`.
* `hop c v j` (`T_l`): one electron goes from a site orbital of `v + e_j` to one of `v` in the same group; the electron of the edge changes its end.
* `turn c v i j` (`B_p`): the electrons on the four edges of a face change their ends; zero if an edge does not hold one electron or a corner is broken.
* `ham = J ∑_v (1 - P_v) - t ∑_l (T_l + T_l⁺) - (K/2) ∑_p B_p`.
* `pairOp c v = (c_{1'↓} c_{1↑} - c_{1'↑} c_{1↓}) / √2`, `1 = orb false 0`, `1' = orb true 0`: the bare singlet.
* `thermal c T h A = Re Tr(e^{-h/T} A) / Re Tr e^{-h/T}`, trace over the whole space: all electron numbers, all broken vertices, all signs of the edges.
-/

open Finset
open scoped symmDiff
open PairOrder (Electrons occ hole)

namespace Heat

/-- The cubic lattice with side `L`, periodic. -/
abbrev Vertex (L : ℕ) := Fin 3 → ZMod L

/-- The orbitals of a vertex. -/
inductive Slot (M : ℕ)
  | orb (f : Bool) (i : Fin M)
  | fwd (j : Fin 3)
  | bwd (j : Fin 3)
  | idle
  deriving DecidableEq, Fintype

open Slot

/-- The fixed order of the slots: `1, 1', 2, 2', ...`, then the edges, then the idle orbital. -/
def slots (M : ℕ) : List (Slot M) :=
  ((List.finRange M).flatMap fun i => [orb false i, orb true i]) ++ [fwd 0, fwd 1, fwd 2, bwd 0, bwd 1, bwd 2, idle]

/-- All orbitals. -/
abbrev Orb (M L : ℕ) := Vertex L × Slot M

/-- The unit vector of direction `j`. -/
def unit {L : ℕ} (j : Fin 3) : Vertex L := Pi.single j 1

/-- The sets with an even number of elements. -/
def evens (M : ℕ) : Finset (Finset (Slot M)) := univ.filter fun A => Even #A

section Electrons
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M L : ℕ} [NeZero L] (c : Orb M L × Bool → H →L[ℂ] H)

/-- The creator of a normalised singlet. -/
noncomputable def singlet (a b : Orb M L) : H →L[ℂ] H :=
  ((√2 : ℝ) : ℂ)⁻¹ • (star (c (a, true)) * star (c (b, false)) - star (c (a, false)) * star (c (b, true)))

/-- Singlets on the first and second, third and fourth, ... slot of a list. -/
noncomputable def fill (v : Vertex L) : List (Slot M) → (H →L[ℂ] H)
  | s :: s' :: l => singlet c (v, s) (v, s') * fill v l
  | _ => 1

/-- The chosen singlet state on `A`, as a creator. -/
noncomputable def cluster (v : Vertex L) (A : Finset (Slot M)) : H →L[ℂ] H := fill c v ((slots M).filter (· ∈ A))

/-- The projection onto the states without electrons at `v`. -/
noncomputable def vacant (v : Vertex L) : H →L[ℂ] H := ((slots M).map fun s => hole c (v, s)).prod

/-- `|s_A'⟩⟨s_A|` at the vertex `v`. -/
noncomputable def swap (v : Vertex L) (A' A : Finset (Slot M)) : H →L[ℂ] H := cluster c v A' * vacant c v * star (cluster c v A)

/-- `P_v`. -/
noncomputable def good (v : Vertex L) : H →L[ℂ] H := ∑ A ∈ evens M, swap c v A A

/-- `T_l` for the edge from `v` to `v + e_j`. -/
noncomputable def move (v : Vertex L) (j : Fin 3) : H →L[ℂ] H :=
  ∑ f : Bool, ∑ i : Fin M, ∑ i' : Fin M, ∑ A ∈ evens M, ∑ B ∈ evens M,
    if orb f i ∉ A ∧ orb f i' ∈ B ∧ (fwd j ∈ A ↔ bwd j ∉ B) then
      swap c v (A ∆ {orb f i, fwd j}) A * swap c (v + unit j) (B ∆ {orb f i', bwd j}) B else 0

/-- `B_p` for the face with the corners `v`, `v + e_i`, `v + e_i + e_j`, `v + e_j`. -/
noncomputable def turn (v : Vertex L) (i j : Fin 3) : H →L[ℂ] H :=
  ∑ A ∈ evens M, ∑ B ∈ evens M, ∑ C ∈ evens M, ∑ D ∈ evens M,
    if (fwd i ∈ A ↔ bwd i ∉ B) ∧ (fwd j ∈ B ↔ bwd j ∉ C) ∧ (fwd i ∈ D ↔ bwd i ∉ C) ∧ (fwd j ∈ A ↔ bwd j ∉ D) then
      swap c v (A ∆ {fwd i, fwd j}) A * swap c (v + unit i) (B ∆ {bwd i, fwd j}) B
        * swap c (v + unit i + unit j) (C ∆ {bwd i, bwd j}) C * swap c (v + unit j) (D ∆ {fwd i, bwd j}) D else 0

/-- The Hamiltonian. -/
noncomputable def ham (J K t : ℝ) : H →L[ℂ] H :=
  (J : ℂ) • ∑ v, (1 - good c v) - (t : ℂ) • ∑ v, ∑ j, (move c v j + star (move c v j))
    - ((K / 2 : ℝ) : ℂ) • ∑ v, ∑ i, ∑ j, (if i < j then turn c v i j else 0)

/-- The bare singlet of the first orbitals of the two groups, `q_v`. -/
noncomputable def pairOp [NeZero M] (v : Vertex L) : H →L[ℂ] H :=
  ((√2 : ℝ) : ℂ)⁻¹ • (c ((v, orb true 0), false) * c ((v, orb false 0), true) - c ((v, orb true 0), true) * c ((v, orb false 0), false))

omit [CompleteSpace H] in
/-- The thermal mean at the temperature `T`, over the whole space. -/
noncomputable def thermal (T : ℝ) (h A : H →L[ℂ] H) : ℝ :=
  (LinearMap.trace ℂ H (NormedSpace.exp (-((1 / T : ℝ) : ℂ) • h) * A : H →L[ℂ] H).toLinearMap).re
    / (LinearMap.trace ℂ H (NormedSpace.exp (-((1 / T : ℝ) : ℂ) • h) : H →L[ℂ] H).toLinearMap).re

end Electrons

/-- **Pair order at positive temperature**, for the temperatures in `I` (in units of `t`), `M = 5` orbitals in each group, `J ≥ 40 t` and the coupling `K` of
the faces. For each `T`, `t`, `J` there are `κ > 0` and `L₀` such that in every even cube with side `L ≥ L₀` the mean of `⟨q_x⁺ q_y⟩` over all pairs of
vertices is at least `κ`. So the lower limit for `L → ∞` is positive. -/
def PairOrderAt (I : Set ℝ) (K : ℝ) : Prop :=
  ∀ T t J : ℝ, 0 < t → 40 * t ≤ J → T / t ∈ I → ∃ κ : ℝ, 0 < κ ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → Even L →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
      (c : Orb 5 L × Bool → H →L[ℂ] H) (vac : H), Electrons c vac →
      κ ≤ (∑ x : Vertex L, ∑ y : Vertex L, thermal T (ham c J K t) (star (pairOp c x) * pairOp c y)) / ((L : ℝ) ^ 3) ^ 2

/-- The goal: every temperature `0 < T ≤ 2.5 t`. -/
def PairOrderAboveZero (K : ℝ) : Prop := PairOrderAt (Set.Ioc 0 (5 / 2)) K

end Heat
