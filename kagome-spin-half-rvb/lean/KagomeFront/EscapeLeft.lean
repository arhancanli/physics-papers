/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Escape

/-! # `left` and `birth` of `esc_walk`, made local

`left` (every point of the new curve lies on the old one, on `K'` or inside) follows from the same statement at the points where the new plan LEAVES the old curve: in between the winding number does not change (`left_of_leave`).
`birth` (a new lost point can escape) follows if the point has a neighbour that can escape (`Esc.cons`); so it is enough to carry the right-hand neighbours of the arm as "lost" points too. -/

namespace KagomeFront

variable {S : Set (ℤ × ℤ)} {n : ℝ} {M M' : ℕ} {q q' : ℕ → ℤ × ℤ} {y y' : ℤ × ℤ}

/-- two neighbours that are not on the curve have the same winding number -/
theorem Curve.wind_nb (C : Curve n M q) {v w : ℤ × ℤ} (h : Nb v w) (a : ∀ i, i ≤ M → q i ≠ v) (b : ∀ i, i ≤ M → q i ≠ w) : wind v q M = wind w q M := by
  have e := wind_path (p := q) (m := M) C.nb C.closed (r := fun l => if l = 0 then v else w) (k := 1) (fun l hl => by
    obtain rfl : l = 0 := by omega
    simpa using h) fun l hl i hi => by
    by_cases c : l = 0
    · simp only [c, if_true]; exact a i hi
    · simp only [c, if_false]; exact b i hi
  simpa using e

/-- **`left` is a statement about the nodes where the new plan leaves the old curve.**  `arm`: up to the number `i₁` the new curve is the old arm; `stay`: when it has reached `K'` it goes back along `K'`; `leave`: the local statement. -/
theorem left_of_leave (C : Curve n M q) (nb' : ∀ i, i < M' → Nb (q' i) (q' (i + 1))) {i₁ : ℕ} (arm : ∀ i, i ≤ i₁ → ∃ i', i' ≤ M ∧ q i' = q' i) (stay : ∀ i, i₁ < i → i < M' → q' i ∈ S → q' (i + 1) ∈ S)
    (leave : ∀ i, i₁ ≤ i → i < M' → (∃ i', i' ≤ M ∧ q i' = q' i) → q' (i + 1) ∈ S ∨ (∃ i', i' ≤ M ∧ q i' = q' (i + 1)) ∨ wind (q' (i + 1)) q M ≠ 0) :
    ∀ i, i ≤ M' → q' i ∈ S ∨ (∃ i', i' ≤ M ∧ q i' = q' i) ∨ wind (q' i) q M ≠ 0 := by
  intro i
  induction i with
  | zero => exact fun _ => Or.inr (Or.inl (arm 0 (Nat.zero_le _)))
  | succ i ih =>
    intro h
    by_cases c : i + 1 ≤ i₁
    · exact Or.inr (Or.inl (arm _ c))
    by_cases o' : ∃ i', i' ≤ M ∧ q i' = q' i
    · exact leave i (by omega) (by omega) o'
    rcases ih (by omega) with a | a | a
    · rcases Nat.lt_or_ge i₁ i with d | d
      · exact Or.inl (stay i d (by omega) a)
      · exact absurd (arm i d) o'
    · exact absurd a o'
    · by_cases o : ∃ i', i' ≤ M ∧ q i' = q' (i + 1)
      · exact Or.inr (Or.inl o)
      · push_neg at o o'
        refine Or.inr (Or.inr ?_)
        rwa [← C.wind_nb (nb' i (by omega)) o' o]

/-- a point with a neighbour that can escape can escape -/
theorem Esc.cons (E : Esc S n M q y') (h : Nb y y') (hS : y ∉ S) (off : ∀ i, i ≤ M → q i ≠ y) : Esc S n M q y := by
  obtain ⟨k, r, r0, rs, ⟨j, far⟩, av⟩ := E
  refine ⟨k + 1, fun i => if i = 0 then y else r (i - 1), if_pos rfl, fun i hi => ?_, ⟨j, ?_⟩, fun i hi => ?_⟩
  · rcases i with _ | i
    · simpa [r0] using h
    · simpa using rs i (by omega)
  · simpa using far
  · rcases i with _ | i
    · exact ⟨by simpa using hS, fun i' h' => by simpa using off i' h'⟩
    · simpa using av i (by omega)

/-- one step of the walk with both local statements: the old points keep their way out, a new point gets one from a neighbour that has one already -/
theorem Esc.renew (C : Curve n M q) (nb' : ∀ i, i < M' → Nb (q' i) (q' (i + 1))) {i₁ : ℕ} (arm : ∀ i, i ≤ i₁ → ∃ i', i' ≤ M ∧ q i' = q' i) (stay : ∀ i, i₁ < i → i < M' → q' i ∈ S → q' (i + 1) ∈ S)
    (leave : ∀ i, i₁ ≤ i → i < M' → (∃ i', i' ≤ M ∧ q i' = q' i) → q' (i + 1) ∈ S ∨ (∃ i', i' ≤ M ∧ q i' = q' (i + 1)) ∨ wind (q' (i + 1)) q M ≠ 0) {lost lost' : Set (ℤ × ℤ)} (old : ∀ y ∈ lost, Esc S n M q y)
    (new : ∀ y ∈ lost', y ∈ lost ∨ y ∉ S ∧ (∀ i, i ≤ M' → q' i ≠ y) ∧ ∃ y' ∈ lost, Nb y y') : ∀ y ∈ lost', Esc S n M' q' y := fun y hy => by
  have L := left_of_leave C nb' arm stay leave
  rcases new y hy with h | ⟨a, b, y', h, e⟩
  · exact (old y h).step C L
  · exact ((old y' h).step C L).cons e a b

end KagomeFront

#print axioms KagomeFront.Esc.renew
