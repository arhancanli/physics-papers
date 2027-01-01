/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Assembled
import KagomeFront.OscState
import KagomeFront.FitsLose

/-! # The fields `LegalisesG`, `runs`, `osc`, `shut` of `Holes`, with the states of the model named

`fitZ K₀ m s`: the states `(U, M)` that fit the state `s` of the walk.  With it `osc` and `shut` are the two statements about the model (`Model.Bounded`: Lemma 3.3 (iii); `Model.Local`: Section 5.2), and `runs` follows from
`UnitReal`, a list of premises about ONE unit.  `LegalisesG ℓ (QFit K₀)` follows from `LegalisesG ℓ (QKeeps K₀)` (`legalisesG_fit`). -/

namespace KagomeFront

open Win

variable {c : Params} {K Kf : ℝ} {Λ : Law} {m : Model} {K₀ : Set Win.Step} {ℓ : Pic.Gen.Line} {h₁ : ℝ}

/-- **the states of the model for a state of the walk**: they fit the board, nothing at `e_0` is lost, `K'` is cut, and in phase 7 the circuit is closed -/
def fitZ (K₀ : Set Win.Step) (m : Model) (s : State c K Kf Λ) : Set Cell := {u | FitsB K₀ s.B u ∧ (Cell.Held m.e₀ u ∧ ∀ s ∈ K₀, s ∈ u.M) ∧ (s.ph = 7 → Cell.Closed m.e₀ u)}

/-- the field `osc` of `Holes` -/
theorem holes_osc (b : m.Bounded h₁) : ∀ s : State c K Kf Λ, ∀ u ∈ fitZ K₀ m s, m.ens.Osc u h₁ := fun _ _ hu => b.osc hu.2.1.1
/-- the field `shut` of `Holes` -/
theorem holes_shut (l : m.Local) : ∀ s : State c K Kf Λ, s.ph = 7 → ∀ u ∈ fitZ K₀ m s, m.ens.Osc u 0 := fun _ p _ hu => l.osc (hu.2.2 p)

/-- **what one unit needs** (losses `fs`, results `t`) -/
structure UnitReal (K₀ : Set Win.Step) (m : Model) (s : State c K Kf Λ) (l : List ℕ) (N : ℕ) (fs : List ℕ) (t : Fin 7 → State c K Kf Λ) : Prop where
  /-- a unit of six steps has two edges, or an edge and its overshoot -/
  two : 3 < fs.length → s.B.o + 1 < s.B.n
  /-- the step is not cut yet (geometry) -/
  opn : ∀ u ∈ fitZ K₀ m s, ∀ i, i < fs.length → Win.stp (s.B.stepAt i).1 (s.B.stepAt i).2 ∉ (u.cuts (s.B.steps i)).M
  /-- the window stays away from `e_0` (from `not Low` and the size of the walk) -/
  away : ∀ u ∈ fitZ K₀ m s, ∀ i, i < fs.length → FarFrom m.e₀ ((u.cuts (s.B.steps i)).win (s.B.stepAt i))
  /-- no step of `K'` is lost: the window does not contain both of its triangles (Lemma 6.1 (v)).  Not in `FitsB`: `LegalisesG` speaks about ALL boards, also about plans that run along `K'` -/
  keep : ∀ u ∈ fitZ K₀ m s, ∀ i, i < fs.length → ∀ x ∈ K₀, (u.cuts (s.B.steps i)).Kept (s.B.stepAt i) x
  /-- Lemma 6.2 and the seven numbers -/
  num : ∀ u ∈ fitZ K₀ m s, ∀ i (h : i < fs.length), m.Num (u.cuts (s.B.steps i)) (s.B.stepAt i) ((fs[i] : ℕ) / 10000)
  /-- `Q` of `LegalisesG`, carried by `Tr` -/
  loss : ∀ i : Fin 7, (i : ℕ) < fs.length → QFit K₀ s.B l N i (t i).B l
  /-- a completed unit -/
  win : ∀ u ∈ fitZ K₀ m s, FitsB K₀ (t 6).B (u.cuts (s.B.steps fs.length))
  /-- a unit does not lead to phase 7 -/
  ph : ∀ i : Fin 7, (i : ℕ) < fs.length ∨ i = 6 → (t i).ph ≠ 7

theorem losses_len (ℓ : Pic.Gen.Line) (k : ℕ) : (Pic.Gen.losses ℓ k).length = 3 ∨ (Pic.Gen.losses ℓ k).length = 6 := by rcases k with _ | _ | _ | k <;> simp [Pic.Gen.losses]

/-- the premises `lo` and `small` of `ratios_of_fills`, for a place whose ratios are ratios of one state -/
theorem fills_small (b : m.Bounded h₁) {u : Cell} (hu : Cell.Held m.e₀ u) {val : Set ℝ} (sub : val ⊆ m.R u) : ∀ x ∈ val, ∀ y ∈ val, |x - y| ≤ h₁ := fun x hx y hy => b.osc hu x (sub hx) y (sub hy)
theorem fills_lo {a₀ : ℝ} (b : m.Lower a₀) {u : Cell} {val : Set ℝ} (sub : val ⊆ m.R u) : ∀ x ∈ val, a₀ ≤ x := fun x hx => b u x (sub hx)

/-- **the field `runs` of `Holes`** -/
theorem runs_fit {Tr : State c K Kf Λ → List ℕ → ℕ → Fin 7 → State c K Kf Λ → Prop} (H : ∀ (s : State c K Kf Λ) (l : List ℕ) (T N : ℕ), s.ph ≤ 5 → ¬ s.start → s.B.Sound l T N → ∀ t : Fin 7 → State c K Kf Λ,
      (∀ i : Fin 7, ((i : ℕ) < (Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → Tr s l N i (t i)) → ¬ s.Low → UnitReal K₀ m s l N (Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)) t) :
    RunsU c K Kf Λ m.ens (fitZ K₀ m) ℓ Tr := by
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
    exact ⟨⟨hu.1.clear_unit (by omega) fun i3 => R.two (by omega), R.opn u hu i hi, fun T hT e => R.away u hu i hi m.e₀ (ends_self _) T e hT⟩, R.num u hu i hi⟩
  · have hi' : (i : ℕ) < fs.length := by rwa [Cell.losts_length, ln] at hi
    rw [Cell.losts_get, tk i hi'.le, gt]
    exact ⟨R.loss i hi' u hu.1, ⟨(held _).lose (R.away u hu i hi'), fun x hx => ⟨(Cell.mem_cuts _ _).2 (Or.inl (hu.2.1.2 x hx)), R.keep u hu i hi' x hx⟩⟩, fun e => absurd e (R.ph i (Or.inl hi'))⟩

end KagomeFront

#print axioms KagomeFront.holes_osc
#print axioms KagomeFront.holes_shut
#print axioms KagomeFront.runs_fit
