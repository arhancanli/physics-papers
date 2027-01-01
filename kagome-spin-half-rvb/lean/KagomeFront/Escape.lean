/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Circle
import KagomeFront.Real

/-! # All lost cells lie outside the circuit, for the whole walk

`Esc S n M q y`: from the lost point `y` a path on the lattice of steps leaves the region and meets neither the closed curve `q` (arm, plan, `K'`) nor the set `S` (`K'` below `e_0`).
* `Esc.outside`: then the curve goes round `y` zero times and does not meet it.
* **`Esc.step`**: if the plan is taken anew, the SAME path is still good, provided that every point of the new curve lies on the old one, on `S`, or in the inside of the old one (winding number not `0`).  So the older lost cells do not have to be looked at: the condition is about the new plan only.
* **`esc_walk`**: the whole walk.  `Surrounds.of_esc`: the circuit. -/

namespace KagomeFront

/-- an escape path -/
def Esc (S : Set (ℤ × ℤ)) (n : ℝ) (M : ℕ) (q : ℕ → ℤ × ℤ) (y : ℤ × ℤ) : Prop := ∃ (k : ℕ) (r : ℕ → ℤ × ℤ), r 0 = y ∧ (∀ i, i < k → Nb (r i) (r (i + 1))) ∧ (∃ j, n < av j (r k)) ∧ ∀ i, i ≤ k → r i ∉ S ∧ ∀ i', i' ≤ M → q i' ≠ r i

/-- a closed curve on the lattice of steps inside the region -/
structure Curve (n : ℝ) (M : ℕ) (q : ℕ → ℤ × ℤ) : Prop where
  nb : ∀ i, i < M → Nb (q i) (q (i + 1))
  closed : q M = q 0
  size : ∀ i, i ≤ M → ∀ j, av j (q i) ≤ n

variable {S : Set (ℤ × ℤ)} {n : ℝ} {M M' : ℕ} {q q' : ℕ → ℤ × ℤ} {y : ℤ × ℤ}

/-- every point of an escape path has the winding number `0` -/
theorem Curve.zero (C : Curve n M q) {k : ℕ} {r : ℕ → ℤ × ℤ} (rs : ∀ i, i < k → Nb (r i) (r (i + 1))) (far : ∃ j, n < av j (r k)) (off : ∀ i, i ≤ k → ∀ i', i' ≤ M → q i' ≠ r i) {i : ℕ} (hi : i ≤ k) : wind (r i) q M = 0 := by
  obtain ⟨j, hj⟩ := far
  have e := wind_path (p := q) (m := M) C.nb C.closed (r := fun l => r (i + l)) (k := k - i) (fun l hl => rs (i + l) (by omega)) fun l hl => off (i + l) (by omega)
  simp only [Nat.add_zero, show i + (k - i) = k by omega] at e
  rw [e]
  exact wind_far (j := j) C.nb C.closed fun i hi => by
    have := lt_of_le_of_lt (C.size i hi j) hj
    unfold av at this
    exact_mod_cast this

theorem Esc.outside (C : Curve n M q) (E : Esc S n M q y) : wind y q M = 0 ∧ ∀ i, i ≤ M → q i ≠ y := by
  obtain ⟨k, r, r0, rs, far, off⟩ := E
  rw [← r0]
  exact ⟨C.zero rs far (fun i hi => (off i hi).2) (Nat.zero_le k), (off 0 (Nat.zero_le k)).2⟩

/-- **One step of the walk.**  `left`: the new curve runs on the old one, on `K'`, or inside the old one. -/
theorem Esc.step (C : Curve n M q) (E : Esc S n M q y) (left : ∀ i, i ≤ M' → q' i ∈ S ∨ (∃ i', i' ≤ M ∧ q i' = q' i) ∨ wind (q' i) q M ≠ 0) : Esc S n M' q' y := by
  obtain ⟨k, r, r0, rs, far, off⟩ := E
  refine ⟨k, r, r0, rs, far, fun i hi => ⟨(off i hi).1, fun i' hi' e => ?_⟩⟩
  rcases left i' hi' with h | ⟨l, hl, h⟩ | h
  · rw [e] at h; exact (off i hi).1 h
  · exact (off i hi).2 l hl (h.trans e)
  · rw [e] at h; exact h (C.zero rs far (fun i hi => (off i hi).2) hi)

/-- **The whole walk.**  `q j`: the closed curve after `j` steps; `lost j`: the lost points after `j` steps; `birth`: a point that is lost in the step `j` can escape then; `left`: every new plan lies on the left of the old one.  Then every point ever lost can escape at the end. -/
theorem esc_walk {M : ℕ → ℕ} {q : ℕ → ℕ → ℤ × ℤ} {lost : ℕ → Set (ℤ × ℤ)} {N : ℕ} (C : ∀ j, j < N → Curve n (M j) (q j)) (start : ∀ y ∈ lost 0, Esc S n (M 0) (q 0) y) (birth : ∀ j, j < N → ∀ y ∈ lost (j + 1), y ∈ lost j ∨ Esc S n (M (j + 1)) (q (j + 1)) y)
    (left : ∀ j, j < N → ∀ i, i ≤ M (j + 1) → q (j + 1) i ∈ S ∨ (∃ i', i' ≤ M j ∧ q j i' = q (j + 1) i) ∨ wind (q (j + 1) i) (q j) (M j) ≠ 0) : ∀ j, j ≤ N → ∀ y ∈ lost j, Esc S n (M j) (q j) y
  | 0, _, y, hy => start y hy
  | j + 1, h, y, hy => by
    rcases birth j (by omega) y hy with o | e
    · exact (esc_walk C start birth left j (by omega) y o).step (C j (by omega)) (left j (by omega))
    · exact e

/-- the circuit with all lost cells outside -/
theorem Surrounds.of_esc {cut : ℤ × ℤ → ℤ × ℤ → Prop} {lost : Set (ℤ × ℤ)} (H : Surrounds cut ∅ n M q) (E : ∀ y ∈ lost, Esc S n M q y) : Surrounds cut lost n M q :=
  ⟨H.closed, H.edge, H.round, H.off, H.size, fun y hy => (E y hy).outside ⟨fun i hi => (H.edge i hi).1, H.closed, H.size⟩⟩

/-- **the field `shut` of `Holes`** from two statements: `D0` (the model: a circuit of cut steps with all lost steps outside gives `D = 0`) and `A` (a fitting state of phase 7 has such a circuit).  `CutIn u`, `LostIn u`: the cut steps and the lost points of the state `u` of the model. -/
theorem shut_of {St : Type*} {m : Ensemble} {ph : St → ℕ} {z : St → Set m.St} (CutIn : m.St → ℤ × ℤ → ℤ × ℤ → Prop) (LostIn : m.St → Set (ℤ × ℤ))
    (D0 : ∀ u n M q, Surrounds (CutIn u) (LostIn u) n M q → m.Osc u 0) (A : ∀ s, ph s = 7 → ∀ u ∈ z s, ∃ cut lost n M q, Surrounds cut lost n M q ∧ (∀ v w, cut v w → CutIn u v w) ∧ LostIn u ⊆ lost) : ∀ s, ph s = 7 → ∀ u ∈ z s, m.Osc u 0 := fun s h u hu => by
  obtain ⟨cut, lost, n, M, q, H, h1, h2⟩ := A s h u hu
  exact D0 u n M q (H.mono h1 h2)

end KagomeFront

#print axioms KagomeFront.esc_walk
#print axioms KagomeFront.Surrounds.of_esc
#print axioms KagomeFront.shut_of
