/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.HolesFit
import KagomeFront.FitsIn

/-! # The field `runs` of `Holes` for states in a finite region

`fitZin Ω K₀ m`: as `fitZ` (HolesFit.lean) with `FitsIn Ω` in place of `FitsB`.  `UnitIn`: what one unit of the real process needs (text: Section 5.2, the coins; Section 6.2, the windows; Section 9, (a) to (d); the nodes `Ω s` that count depend on the state).  **`runs_in`**: it gives `RunsU`, the
field `runs`; `osc_in`, `shut_in`: the fields `osc` and `shut` from the two statements about the model.  The field `loss` is a statement about boards (`Geo`), as `LegalisesG ℓ QGeo` gives it. -/

namespace KagomeFront

open Win

variable {c : Params} {K Kf : ℝ} {Λ : Law} {m : Model} {Ω : State c K Kf Λ → Set (ℤ × ℤ)} {K₀ : Set Win.Step} {ℓ : Pic.Gen.Line} {h₁ : ℝ}

/-- **the states of the model for a state of the walk**, in a region -/
def fitZin (Ω : State c K Kf Λ → Set (ℤ × ℤ)) (K₀ : Set Win.Step) (m : Model) (s : State c K Kf Λ) : Set Cell := {u | FitsIn (Ω s) K₀ s.B u ∧ (Cell.Held m.e₀ u ∧ ∀ s ∈ K₀, s ∈ u.M) ∧ (s.ph = 7 → Cell.Closed m.e₀ u)}

/-- the field `osc` of `Holes` -/
theorem osc_in (b : m.Bounded h₁) : ∀ s : State c K Kf Λ, ∀ u ∈ fitZin Ω K₀ m s, m.ens.Osc u h₁ := fun _ _ hu => b.osc hu.2.1.1
/-- the field `shut` of `Holes` -/
theorem shut_in (l : m.Local) : ∀ s : State c K Kf Λ, s.ph = 7 → ∀ u ∈ fitZin Ω K₀ m s, m.ens.Osc u 0 := fun _ p _ hu => l.osc (hu.2.2 p)

/-- the begin of the coarse edge of the step `i` of the unit -/
def Board.beg (B : Board) (i : ℕ) : ℤ × ℤ := B.Γ.p B.o + if i / 3 = 0 then 0 else u (B.Γ.D B.o)

/-- **what one unit of the real process needs** (losses `fs`, results `t`) -/
structure UnitIn (Ω : State c K Kf Λ → Set (ℤ × ℤ)) (K₀ : Set Win.Step) (m : Model) (s : State c K Kf Λ) (fs : List ℕ) (t : Fin 7 → State c K Kf Λ) : Prop where
  /-- a unit of six steps has two edges, or an edge and its overshoot -/
  two : 3 < fs.length → s.B.o + 1 < s.B.n
  /-- the unit lies well inside the region: distance at least `2 n / 3` from the rim (Section 9 (b)) -/
  room : ∀ i, i < fs.length → s.B.beg i ∈ Ω s ∧ s.B.beg i + U (dir6 (s.B.Γ.D s.B.o)) ∈ Ω s
  /-- the nodes that count become fewer (`FitsIn`) -/
  small : ∀ i : Fin 7, (i : ℕ) < fs.length → Ω (t i) ⊆ Ω s
  /-- the step is not cut yet (geometry) -/
  opn : ∀ u ∈ fitZin Ω K₀ m s, ∀ i, i < fs.length → Win.stp (s.B.stepAt i).1 (s.B.stepAt i).2 ∉ (u.cuts (s.B.steps i)).M
  /-- the window stays away from `e_0` (from `not Low` and the size of the walk) -/
  away : ∀ u ∈ fitZin Ω K₀ m s, ∀ i, i < fs.length → FarFrom m.e₀ ((u.cuts (s.B.steps i)).win (s.B.stepAt i))
  /-- no step of `K'` is lost (Lemma 6.1 (v)) -/
  keep : ∀ u ∈ fitZin Ω K₀ m s, ∀ i, i < fs.length → ∀ x ∈ K₀, (u.cuts (s.B.steps i)).Kept (s.B.stepAt i) x
  /-- Lemma 6.2 and the seven numbers: the window is the window of the table -/
  num : ∀ u ∈ fitZin Ω K₀ m s, ∀ i (h : i < fs.length), m.Num (u.cuts (s.B.steps i)) (s.B.stepAt i) ((fs[i] : ℕ) / 10000)
  /-- `LegalisesG ℓ QGeo`, carried by `Tr` -/
  loss : ∀ i : Fin 7, (i : ℕ) < fs.length → Geo s.B (t i).B i
  /-- the new start does not lie on `K'` -/
  off : ∀ i : Fin 7, (i : ℕ) < fs.length → (t i).B.Off K₀
  /-- a completed unit -/
  win : ∀ u ∈ fitZin Ω K₀ m s, FitsIn (Ω (t 6)) K₀ (t 6).B (u.cuts (s.B.steps fs.length))
  /-- a unit does not lead to phase 7 -/
  ph : ∀ i : Fin 7, (i : ℕ) < fs.length ∨ i = 6 → (t i).ph ≠ 7

/-- **the field `runs` of `Holes`** -/
theorem runs_in {Tr : State c K Kf Λ → List ℕ → ℕ → Fin 7 → State c K Kf Λ → Prop} (H : ∀ (s : State c K Kf Λ) (l : List ℕ) (T N : ℕ), s.ph ≤ 5 → ¬ s.start → s.B.Sound l T N → ∀ t : Fin 7 → State c K Kf Λ,
      (∀ i : Fin 7, ((i : ℕ) < (Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → Tr s l N i (t i)) → ¬ s.Low → UnitIn Ω K₀ m s (Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)) t) :
    RunsU c K Kf Λ m.ens (fitZin Ω K₀ m) ℓ Tr := by
  intro s l T N p st S t hT lo u hu
  have R := H s l T N p st S t hT lo
  have L := losses_len ℓ (Pic.unitK ⟨true, l, 0⟩ N)
  generalize Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N) = fs at R L ⊢
  have tk : ∀ i, i ≤ fs.length → (s.B.steps fs.length).take i = s.B.steps i := fun i hi => by
    unfold Board.steps; rw [← List.map_take, List.take_range, min_eq_left hi]
  have ln : (s.B.steps fs.length).length = fs.length := by simp [Board.steps]
  have gt : ∀ i (h : i < (s.B.steps fs.length).length), (s.B.steps fs.length)[i] = s.B.stepAt i := fun i h => by simp [Board.steps]
  have held : ∀ i, Cell.Held m.e₀ (u.cuts (s.B.steps i)) := fun i => hu.2.1.1.mono (Cell.cuts_U _ _) fun x hx => (Cell.mem_cuts _ _).2 (Or.inl hx)
  refine ⟨s.B.steps fs.length, Cell.losts u (s.B.steps fs.length), Cell.cuts u (s.B.steps fs.length), ?_, fun i hi => ?_, R.win u hu, ⟨held _, fun x hx => (Cell.mem_cuts _ _).2 (Or.inl (hu.2.1.2 x hx))⟩, fun e => absurd e (R.ph 6 (Or.inr rfl))⟩
  · refine Model.run m _ _ u (by simp [Board.steps]) fun i h1 h2 => ?_
    have hi : i < fs.length := by rwa [ln] at h1
    rw [tk i hi.le, gt i h1, List.getElem_map]
    exact ⟨⟨hu.1.clear_unit (by omega) (fun i3 => R.two (by omega)) (R.room i hi).1 (R.room i hi).2, R.opn u hu i hi, fun T hT e => R.away u hu i hi m.e₀ (ends_self _) T e hT⟩, R.num u hu i hi⟩
  · have hi' : (i : ℕ) < fs.length := by rwa [Cell.losts_length, ln] at hi
    rw [Cell.losts_get, tk i hi'.le, gt]
    exact ⟨(hu.1.lose (R.loss i hi') (R.off i hi')).mono (R.small i hi'), ⟨(held _).lose (R.away u hu i hi'), fun x hx => ⟨(Cell.mem_cuts _ _).2 (Or.inl (hu.2.1.2 x hx)), R.keep u hu i hi' x hx⟩⟩, fun e => absurd e (R.ph i (Or.inl hi'))⟩

end KagomeFront

#print axioms KagomeFront.osc_in
#print axioms KagomeFront.shut_in
#print axioms KagomeFront.runs_in
