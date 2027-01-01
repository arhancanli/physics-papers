import PairOrder.Fock
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.DeriveFintype

/-!
# The statement: pair order of a designed electron Hamiltonian at every doping, in three dimensions

All definitions used, in plain words.

* `Site L`: the cubic lattice `(ℤ/L)³` with periodic boundary conditions, `L³` sites. `step j` is the unit vector of direction `j`.
  The bond `(v, j)` joins `v` and `v + step j`.
* `Slot`: seven orbitals belong to each site `v`: the site orbital `site`, and one orbital on each of the six bonds at `v`, namely the orbital
  at the end `v` of that bond: `fwd j` on the bond from `v` to `v + step j`, `bwd j` on the bond from `v - step j` to `v`.
  So every bond `(v, j)` carries two orbitals, `(v, fwd j)` and `(v + step j, bwd j)`, one at each end. `Orb L` is the set of all orbitals.
* `c (a, true)`, `c (a, false)` annihilate an electron with spin up and down in the orbital `a`. They are any operators on any complex Hilbert
  space that satisfy the canonical anticommutation relations, with a vacuum `vac` (`PairOrder.Electrons`; the star is the adjoint).
  `PairOrder.electrons_fock` constructs such operators on a Fock space, so the premise is never empty.
* `num c a`: the number of electrons in the orbital `a`.  `total c`: the number of all electrons.
* `singlet c a b = (c⁺(a,up) c⁺(b,down) - c⁺(a,down) c⁺(b,up)) / √2` creates two electrons with total spin zero on `a`, `b`.
* `cluster c v A`, for a set `A` of slots with an even number of elements: creates one electron in every orbital of `A` at the site `v`, in
  singlets: first with second, third with fourth, fifth with sixth, in the fixed order `slots`.
* `vacant c v`: the projection onto the states without electrons in the seven orbitals of `v`.
* `swap c v A' A = cluster A' · vacant · (cluster A)⁺`: replaces the singlets on `A` by those on `A'`, and gives zero on everything else.
* `good c v = ∑ swap c v A A`: the projection onto "the electrons at `v` sit in singlets on an even set `A`".
* `bond c v j`: the number of electrons on the bond `(v, j)`.
* `hop c v j` (the `T_l` of the paper): moves one electron from the site orbital of `w = v + step j` to the site orbital of `v`, and the electron
  on the bond `(v, j)` from one end to the other. It acts only if both sites are good and the bond carries one electron.
* `pairOut c v j` (the `D_l` of the paper): removes the two electrons in the site orbitals of the neighbours `v`, `w` and turns the electron on
  the bond `(v, j)` between them. It has spin zero and lowers the number of electrons by two.
* `faceOne` (`G_p`): the projection onto "the four corners of the face are good and its four bonds carry one electron each";
  `faceTurn` (`B_p`): turns the electrons on the four bonds of such a face.
* `ham c J U K t = J ∑_v (1 - good v) + U ∑_l (n_l - 1)² + (K/2) ∑_p (G_p - B_p) - t ∑_l (T_l + T_l⁺)`.
* `IsGround c h Ne Ψ`: `Ψ` is a normalised state of `Ne` electrons, and no normalised state of `Ne` electrons has a lower energy.
* Without doping there are `4 L³` electrons: one in every site orbital and one on every bond. `doping L Ne = (4 L³ - Ne) / L³`.

The constants `κ`, `L₀` depend on `δ₁` only; they are not explicit. Nothing is assumed about bosons, spin, uniqueness or order.

Read with care: `hop`, `good` and `faceTurn` are designed interactions of several electrons, not the terms of a material; the ordered pair leaves the
electron on its bond turned; and nothing is said about positive temperature or about a magnetic field through the faces of the lattice.
-/

open Finset
open scoped ComplexConjugate InnerProductSpace symmDiff
open PairOrder (Electrons occ hole)

namespace Doped

/-- The sites of the cube with side `L` and periodic boundary conditions. -/
abbrev Site (L : ℕ) := Fin 3 → ZMod L

/-- The seven orbitals of a site: the site orbital, and the near ends of the six bonds. -/
inductive Slot
  | site
  | fwd (j : Fin 3)
  | bwd (j : Fin 3)
  deriving DecidableEq, Fintype

open Slot

/-- The fixed order of the seven slots. -/
def slots : List Slot := [site, fwd 0, fwd 1, fwd 2, bwd 0, bwd 1, bwd 2]

/-- All orbitals. -/
abbrev Orb (L : ℕ) := Site L × Slot

/-- The unit vector of direction `j`. -/
def step {L : ℕ} (j : Fin 3) : Site L := Pi.single j 1

/-- The sets of slots with an even number of elements. -/
def evens : Finset (Finset Slot) := univ.filter fun A => Even #A

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {L : ℕ} [NeZero L] (c : Orb L × Bool → H →L[ℂ] H)

/-- The number of electrons in the orbital `a`. -/
noncomputable def num (a : Orb L) : H →L[ℂ] H := occ c (a, true) + occ c (a, false)

/-- The creator of a normalised singlet on the orbitals `a`, `b`. -/
noncomputable def singlet (a b : Orb L) : H →L[ℂ] H :=
  ((√2 : ℝ) : ℂ)⁻¹ • (star (c (a, true)) * star (c (b, false)) - star (c (a, false)) * star (c (b, true)))

/-- Singlets on the first and second, third and fourth, ... slot of a list, at the site `v`. -/
noncomputable def fill (v : Site L) : List Slot → (H →L[ℂ] H)
  | s :: s' :: l => singlet c (v, s) (v, s') * fill v l
  | _ => 1

/-- Singlets on the slots of `A`, in the fixed order. -/
noncomputable def cluster (v : Site L) (A : Finset Slot) : H →L[ℂ] H := fill c v (slots.filter (· ∈ A))

/-- The projection onto the states without electrons at `v`. -/
noncomputable def vacant (v : Site L) : H →L[ℂ] H := (slots.map fun s => hole c (v, s)).prod

/-- Replaces the singlets on `A` by those on `A'`. -/
noncomputable def swap (v : Site L) (A' A : Finset Slot) : H →L[ℂ] H := cluster c v A' * vacant c v * star (cluster c v A)

/-- The projection onto: the electrons at `v` sit in singlets on an even set of slots. -/
noncomputable def good (v : Site L) : H →L[ℂ] H := ∑ A ∈ evens, swap c v A A

/-- The number of electrons on the bond `(v, j)`. -/
noncomputable def bond (v : Site L) (j : Fin 3) : H →L[ℂ] H := num c (v, fwd j) + num c (v + step j, bwd j)

/-- `T_l`: one electron goes from the site orbital of `v + step j` to that of `v`, and the electron on the bond changes its end. -/
noncomputable def hop (v : Site L) (j : Fin 3) : H →L[ℂ] H :=
  ∑ A ∈ evens, ∑ B ∈ evens, if site ∉ A ∧ site ∈ B ∧ (fwd j ∈ A ↔ bwd j ∉ B) then
    swap c v (A ∆ {site, fwd j}) A * swap c (v + step j) (B ∆ {site, bwd j}) B else 0

/-- `D_l`: removes the electrons in the two site orbitals at the ends of the bond, and the electron on the bond changes its end. -/
noncomputable def pairOut (v : Site L) (j : Fin 3) : H →L[ℂ] H :=
  ∑ A ∈ evens, ∑ B ∈ evens, if site ∈ A ∧ site ∈ B ∧ (fwd j ∈ A ↔ bwd j ∉ B) then
    swap c v (A ∆ {site, fwd j}) A * swap c (v + step j) (B ∆ {site, bwd j}) B else 0

/-- The corners `v`, `v + step i`, `v + step i + step j`, `v + step j` of a face have the sets `A`, `B`, `C`, `D`: on each of the four bonds
exactly one end is occupied. -/
def Closed (i j : Fin 3) (A B C D : Finset Slot) : Prop :=
  (fwd i ∈ A ↔ bwd i ∉ B) ∧ (fwd j ∈ B ↔ bwd j ∉ C) ∧ (fwd i ∈ D ↔ bwd i ∉ C) ∧ (fwd j ∈ A ↔ bwd j ∉ D)

instance (i j : Fin 3) (A B C D : Finset Slot) : Decidable (Closed i j A B C D) := by unfold Closed; infer_instance

/-- `G_p`: the projection onto "the four corners are good, and the four bonds carry one electron each". -/
noncomputable def faceOne (v : Site L) (i j : Fin 3) : H →L[ℂ] H :=
  ∑ A ∈ evens, ∑ B ∈ evens, ∑ C ∈ evens, ∑ D ∈ evens, if Closed i j A B C D then
    swap c v A A * swap c (v + step i) B B * swap c (v + step i + step j) C C * swap c (v + step j) D D else 0

/-- `B_p`: the electrons on the four bonds of the face change their ends. -/
noncomputable def faceTurn (v : Site L) (i j : Fin 3) : H →L[ℂ] H :=
  ∑ A ∈ evens, ∑ B ∈ evens, ∑ C ∈ evens, ∑ D ∈ evens, if Closed i j A B C D then
    swap c v (A ∆ {fwd i, fwd j}) A * swap c (v + step i) (B ∆ {bwd i, fwd j}) B
      * swap c (v + step i + step j) (C ∆ {bwd i, bwd j}) C * swap c (v + step j) (D ∆ {fwd i, bwd j}) D else 0

/-- The number of all electrons. -/
noncomputable def total : H →L[ℂ] H := ∑ a : Orb L, num c a

/-- The Hamiltonian. -/
noncomputable def ham (J U K t : ℝ) : H →L[ℂ] H :=
  (J : ℂ) • ∑ v, (1 - good c v) + (U : ℂ) • ∑ v, ∑ j, (bond c v j - 1) ^ 2
    + ((K / 2 : ℝ) : ℂ) • ∑ v, ∑ i, ∑ j, (if i < j then faceOne c v i j - faceTurn c v i j else 0)
    - (t : ℂ) • ∑ v, ∑ j, (hop c v j + star (hop c v j))

/-- `Ψ` is a normalised state of `Ne` electrons with the lowest energy. -/
structure IsGround (h : H →L[ℂ] H) (Ne : ℕ) (Ψ : H) : Prop where
  number : total c Ψ = (Ne : ℂ) • Ψ
  norm : ‖Ψ‖ = 1
  least : ∀ Φ : H, total c Φ = (Ne : ℂ) • Φ → ‖Φ‖ = 1 → (⟪Ψ, h Ψ⟫_ℂ).re ≤ (⟪Φ, h Φ⟫_ℂ).re

/-- The doping: missing electrons per site, counted from one electron in every site orbital and one on every bond. -/
noncomputable def doping (L Ne : ℕ) : ℝ := (4 * (L : ℝ) ^ 3 - Ne) / (L : ℝ) ^ 3

/-- **Pair order at every doping.** For every `δ₁ > 0` there are `κ > 0` and `L₀` such that for all `L ≥ L₀`, all couplings with
`J, U > 6 t > 0` and `K ≥ 0`, all electrons, and every even number of electrons with doping between `δ₁` and `1 - δ₁`:
in every ground state `Ψ`, `⟨Ψ, D_l⁺ D_l' Ψ⟩ ≥ κ` for any two bonds `l`, `l'` without a common site, at any distance. -/
def PairOrderAtEveryDoping.{u} : Prop :=
  ∀ δ₁ : ℝ, 0 < δ₁ → ∃ κ : ℝ, 0 < κ ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∀ J U K t : ℝ, 0 < t → 6 * t < J → 6 * t < U → 0 ≤ K →
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (c : Orb L × Bool → H →L[ℂ] H) (vac : H),
      Electrons c vac → ∀ Ne : ℕ, Even Ne → δ₁ ≤ doping L Ne → doping L Ne ≤ 1 - δ₁ →
      ∀ Ψ : H, IsGround c (ham c J U K t) Ne Ψ → ∀ (v : Site L) (j : Fin 3) (v' : Site L) (j' : Fin 3),
        Disjoint ({v, v + step j} : Finset (Site L)) {v', v' + step j'} →
        κ ≤ (⟪Ψ, star (pairOut c v j) (pairOut c v' j' Ψ)⟫_ℂ).re

end Doped
