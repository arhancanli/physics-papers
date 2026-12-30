/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoHallState.Lattice

/-!
# The honeycomb lattice: neighbours, hopping and interaction

`graT`, `graW`: the hopping amplitudes and the interaction of the Hubbard model on the honeycomb lattice with a repulsion between neighbours.
Only the three values of `graW` (`graW_self`, `graW_nb`, `graW_far`) are used later.
-/

open Matrix Finset

namespace NoHallState

/-- The cells of the three neighbours of a site of the first kind, relative to its own cell. -/
def nbCells : Finset (Fin 2 → ℤ) := {0, ![-1, 0], ![0, -1]}

/-- Nearest neighbours on the honeycomb lattice: every cell `z ∈ ℤ²` has two sites, `(z, 0)` and `(z, 1)`; the neighbours of `(z, 0)` are
`(z, 1)`, `(z - e₁, 1)`, `(z - e₂, 1)`. -/
def Nb (x y : Site 2 2) : Prop :=
  (x.orb = 0 ∧ y.orb = 1 ∧ y.cell - x.cell ∈ nbCells) ∨ (x.orb = 1 ∧ y.orb = 0 ∧ x.cell - y.cell ∈ nbCells)

theorem Nb.symm {x y : Site 2 2} (h : Nb x y) : Nb y x := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inr ⟨h2, h1, h3⟩
  · exact Or.inl ⟨h2, h1, h3⟩

theorem Nb.orb {x y : Site 2 2} (h : Nb x y) : x.orb ≠ y.orb := by
  rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rw [h1, h2] <;> decide

theorem Nb.shift {x y : Site 2 2} (k : Fin 2 → ℤ) : Nb (NoHallState.shift k x) (NoHallState.shift k y) ↔ Nb x y := by
  simp only [Nb, NoHallState.shift, add_sub_add_right_eq_sub]

/-- The three neighbours of a site. -/
noncomputable def nbs (x : Site 2 2) : Finset (Site 2 2) :=
  if x.orb = 0 then nbCells.image fun s => ⟨x.cell + s, 1⟩ else nbCells.image fun s => ⟨x.cell - s, 0⟩

theorem mem_nbs {x y : Site 2 2} (h : Nb x y) : y ∈ nbs x := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [nbs, if_pos h1, mem_image]
    exact ⟨_, h3, Site.ext (by dsimp only; abel) h2.symm⟩
  · rw [nbs, if_neg (by rw [h1]; decide), mem_image]
    exact ⟨_, h3, Site.ext (by dsimp only; abel) h2.symm⟩

theorem card_nbs (x : Site 2 2) : (nbs x).card ≤ 3 := by
  rw [nbs]; split_ifs <;> exact card_image_le.trans card_le_three

theorem card_nbs_filter (x : Site 2 2) (S : Finset (Site 2 2)) [DecidablePred (Nb x)] : (S.filter (Nb x)).card ≤ 3 :=
  (card_le_card fun _ hy => mem_nbs (mem_filter.1 hy).2).trans (card_nbs x)

theorem small_nbCells {s : Fin 2 → ℤ} (hs : s ∈ nbCells) : nm s ≤ 1 := by
  simp only [nbCells, mem_insert, mem_singleton] at hs
  rw [nm_le]
  rcases hs with rfl | rfl | rfl <;> intro i <;> fin_cases i <;> simp

theorem Nb.near {x y : Site 2 2} (h : Nb x y) : nm (y.cell - x.cell) ≤ 1 := by
  rcases h with ⟨_, _, h3⟩ | ⟨_, _, h3⟩
  · exact small_nbCells h3
  · have := small_nbCells h3; rwa [← nm_neg, neg_sub] at this

open Classical in
/-- The hopping amplitudes: `t` between neighbours. -/
noncomputable def graT (t : ℝ) (x y : Site 2 2) : ℝ := if Nb x y then t else 0

open Classical in
/-- The interaction: `U` on a site, `V` between neighbours. -/
noncomputable def graW (U V : ℝ) (x y : Site 2 2) : ℝ := if x = y then U else if Nb x y then V else 0

theorem graT_nb {t : ℝ} {x y : Site 2 2} (h : Nb x y) : graT t x y = t := by unfold graT; exact if_pos h
theorem graT_far {t : ℝ} {x y : Site 2 2} (h : ¬ Nb x y) : graT t x y = 0 := by unfold graT; exact if_neg h
theorem graW_self (U V : ℝ) (x : Site 2 2) : graW U V x x = U := by unfold graW; exact if_pos rfl
theorem graW_nb {U V : ℝ} {x y : Site 2 2} (h : Nb x y) : graW U V x y = V := by
  unfold graW; rw [if_neg fun e => h.orb (congrArg Site.orb e), if_pos h]
theorem graW_far {U V : ℝ} {x y : Site 2 2} (h1 : x ≠ y) (h : ¬ Nb x y) : graW U V x y = 0 := by unfold graW; rw [if_neg h1, if_neg h]

theorem graT_symm (t : ℝ) (x y : Site 2 2) : graT t x y = graT t y x := by
  by_cases h : Nb x y
  · rw [graT_nb h, graT_nb h.symm]
  · rw [graT_far h, graT_far fun h' => h h'.symm]

theorem graT_shift (t : ℝ) (k : Fin 2 → ℤ) (x y : Site 2 2) : graT t (shift k x) (shift k y) = graT t x y := by
  by_cases h : Nb x y
  · rw [graT_nb h, graT_nb ((Nb.shift k).2 h)]
  · rw [graT_far h, graT_far fun h' => h ((Nb.shift k).1 h')]

theorem graW_symm (U V : ℝ) (x y : Site 2 2) : graW U V x y = graW U V y x := by
  by_cases e : x = y
  · rw [e]
  · by_cases h : Nb x y
    · rw [graW_nb h, graW_nb h.symm]
    · rw [graW_far e h, graW_far (Ne.symm e) fun h' => h h'.symm]

theorem graW_shift (U V : ℝ) (k : Fin 2 → ℤ) (x y : Site 2 2) : graW U V (shift k x) (shift k y) = graW U V x y := by
  by_cases e : x = y
  · rw [e, graW_self, graW_self]
  · by_cases h : Nb x y
    · rw [graW_nb h, graW_nb ((Nb.shift k).2 h)]
    · rw [graW_far e h, graW_far (fun h' => e (shift_inj k h')) fun h' => h ((Nb.shift k).1 h')]

theorem graW_summable (U V : ℝ) (x : Site 2 2) : Summable fun y => |graW U V x y| := by
  refine summable_of_ne_finset_zero (s := insert x (nbs x)) fun y hy => ?_
  rw [mem_insert, not_or] at hy
  rw [graW_far (Ne.symm hy.1) fun h => hy.2 (mem_nbs h), abs_zero]

end NoHallState
