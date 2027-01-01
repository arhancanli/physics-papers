import KagomeFront.Window

/-! **The core**: five whole tiles around the coarse edge from `(0,0)` upwards. The step `e₀ = k_i` of the text is the first, second or third fine step
of this coarse edge (`e₀At t`); the steps of `K'` below it are `kSteps x N` and, for the second and third position, `behind t`.
Only definitions, so that `Free`, `LocalWin`, `split` can use them. Tiles: `(0,0)`; `(1,-2)`, which has the middle step of the coarse edge below as a leg,
for both directions of that edge; `(1,1)` and `(-1,2)`, the two sides of the second position; `(0,3)`, which contains the third position. -/

namespace KagomeFront
open Win

def coreTiles : List (ℤ × ℤ) := [(0, 0), (1, -2), (1, 1), (-1, 2), (0, 3)]
/-- the triangles that share a step with one of the five tiles. They are kept too, so that no lost cell has an uncut step in common with a tile of the core:
for functionals that see the END of `B'` at such a step (`RatRaw`, text l. 277) the ratio has no bound otherwise -/
def coreRing : List Tri := [((-2, 2), false), ((-2, 1), true), ((-1, 0), false), ((-2, 3), true), ((-1, 3), false), ((-1, -1), true), ((0, -2), false), ((-1, 4), true), ((0, -3), true),
  ((1, 3), false), ((2, -4), false), ((1, -1), true), ((2, -2), false), ((2, -1), false), ((1, 2), true), ((2, 1), false), ((2, -3), true), ((2, 0), true)]
/-- the five tiles and the ring around them -/
def core : List Tri := coreTiles.flatMap Win.star ++ coreRing
/-- the three positions of `e₀` on the coarse edge -/
def e₀At (t : Fin 3) : Win.Step := ((0, (t.1 : ℤ)), 1)
/-- the steps of `K'` between the node `(0,0)` and `e₀At t` -/
def behind (t : Fin 3) : List Win.Step := [((0, 0), 1), ((0, 1), 1)].take t.1
/-- `X` does not meet the core -/
def OffCore (X : Set Tri) : Prop := ∀ T ∈ core, T ∉ X

example : core.length = 48 ∧ core.Nodup := by decide
/-- **the ring is complete**: a triangle with a step in common with a tile of the core lies in the core -/
theorem core_nb : ∀ T ∈ coreTiles.flatMap Win.star, ∀ i ∈ ([-1, 0, 1] : List ℤ), ∀ j ∈ ([-1, 0, 1] : List ℤ), ∀ u : Bool, (∃ s ∈ sides T, s ∈ sides ((T.1.1 + i, T.1.2 + j), u)) → ((T.1.1 + i, T.1.2 + j), u) ∈ core := by decide +kernel
/-- both triangles at `e₀`, at the steps behind it and at the last two steps of `K'` below `(0,0)` (both directions) lie in the core -/
theorem core_has : ∀ s ∈ ([((0, 0), 1), ((0, 1), 1), ((0, 2), 1), ((0, -1), 1), ((1, -1), 2)] : List Win.Step), ∃ T ∈ core, ∃ T' ∈ core, T ≠ T' ∧ s ∈ sides T ∧ s ∈ sides T' := by decide
/-- each of the two possible middle steps of the coarse edge below is a side of the tile `(1,-2)` -/
theorem core_leg : ∀ s ∈ ([((0, -2), 1), ((2, -2), 2)] : List Win.Step), ∃ T ∈ Win.star (1, -2), s ∈ sides T := by decide
/-- the core is small: a window at a coarse distance of a few steps does not meet it -/
theorem core_small : ∀ T ∈ core, -4 ≤ T.1.1 ∧ T.1.1 ≤ 4 ∧ -4 ≤ T.1.2 ∧ T.1.2 ≤ 4 := by decide
end KagomeFront
