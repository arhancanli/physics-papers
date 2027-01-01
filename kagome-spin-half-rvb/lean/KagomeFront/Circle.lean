/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Winding

/-! # What "closed" means

The text (kagome-spin-half-rvb.tex, Section 4.2, `sec:coins`) uses the walk in ONE sentence: "We have D = 0 if a closed circuit of cut steps surrounds e_0 and all lost cells are outside: then rho is a tensor product of the inside and the outside."  With Lemma `lem:step` this gives (P),
sup |r_i(x) - r_i(x')| <= h_1 P(no circuit), and Proposition `prop:circuit` bounds P(no circuit).  `Surrounds` is this event.

* The lattice here is the lattice of STEPS of the text; `cut v w`: the step from `v` to `w` is cut.  `Surrounds` of the coarse circuit, three steps for each coarse edge: `fine_surrounds` (Fine.lean).
* A lost cell is the component of a patch that contains the lost step.  It is connected and is not crossed by a cut step, so it lies on one side of the circuit, the side of any of its points that is not on the circuit.  `lost` is a set with one such point for each lost cell: the end of the lost step
  that is not a node of the coarse lattice (`3 O + u` for the step 0, `3 O + 2 u` for the steps 1 and 2 of the coarse edge from `O` in the direction `u`).  The end `O_1` of the coarse edge would be wrong: after a loss at `K'` it can lie on the circuit, though the cell is outside.
* The circuit need not be simple: if the arm has met itself, `e_0` still has the winding number `1`, a lost cell the number `0`, and they are in different components.  This is all that the tensor product needs: `Surrounds.no_way`. -/

namespace KagomeFront

/-- **A closed circuit of cut coarse edges surrounds `e_0 = (0, 0)`, all lost cells are outside, and it lies in the region** (within `n` of `e_0`). -/
structure Surrounds (cut : ℤ × ℤ → ℤ × ℤ → Prop) (lost : Set (ℤ × ℤ)) (n : ℝ) (M : ℕ) (q : ℕ → ℤ × ℤ) : Prop where
  closed : q M = q 0
  edge : ∀ i, i < M → Nb (q i) (q (i + 1)) ∧ (cut (q i) (q (i + 1)) ∨ cut (q (i + 1)) (q i))
  round : wind (0, 0) q M = 1
  off : ∀ i, i ≤ M → q i ≠ (0, 0)
  size : ∀ i, i ≤ M → ∀ j, av j (q i) ≤ n
  outside : ∀ z ∈ lost, wind z q M = 0 ∧ ∀ i, i ≤ M → q i ≠ z

/-- **What the tensor product needs**: there is no way on the lattice from `e_0` to a lost cell or out of the region that does not meet the circuit. -/
theorem Surrounds.no_way {cut : ℤ × ℤ → ℤ × ℤ → Prop} {lost : Set (ℤ × ℤ)} {n : ℝ} {M : ℕ} {q : ℕ → ℤ × ℤ} (H : Surrounds cut lost n M q) {r : ℕ → ℤ × ℤ} {k : ℕ} (r0 : r 0 = (0, 0)) (rs : ∀ i, i < k → Nb (r i) (r (i + 1)))
    (ends : r k ∈ lost ∨ ∃ j, n < av j (r k)) : ∃ i, i ≤ k ∧ ∃ i', i' ≤ M ∧ q i' = r i := by
  by_contra h
  push_neg at h
  have st := fun i hi => (H.edge i hi).1
  have e := wind_path st H.closed rs h
  rw [r0, H.round] at e
  rcases ends with l | ⟨j, hj⟩
  · rw [(H.outside _ l).1] at e; exact one_ne_zero e
  · rw [wind_far (j := j) st H.closed fun i hi => by
      have := lt_of_le_of_lt (H.size i hi j) hj
      unfold av at this
      exact_mod_cast this] at e
    exact one_ne_zero e

/-- more lost cells outside: still a circuit; more cut edges too -/
theorem Surrounds.mono {cut cut' : ℤ × ℤ → ℤ × ℤ → Prop} {lost lost' : Set (ℤ × ℤ)} {n : ℝ} {M : ℕ} {q : ℕ → ℤ × ℤ} (H : Surrounds cut lost n M q) (hc : ∀ v w, cut v w → cut' v w) (hl : lost' ⊆ lost) : Surrounds cut' lost' n M q :=
  ⟨H.closed, fun i hi => ⟨(H.edge i hi).1, (H.edge i hi).2.imp (hc _ _) (hc _ _)⟩, H.round, H.off, H.size, fun z hz => H.outside z (hl hz)⟩

end KagomeFront
