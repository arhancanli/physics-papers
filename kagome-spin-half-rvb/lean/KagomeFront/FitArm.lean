/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.TurnCut
import KagomeFront.ModelThree

/-! # The fitting states with memory: `fitArm`

`fitZin_blind`: `fitZin` sees of a state only the region, the board and whether the phase is 7; the memory of the arm (which from `g = 4` on is the only place where the arm from `K'` to `h` stands) is not seen, so `CloseR` cannot use that it is cut.
`fitArm`: `fitZin`, and the memory is cut, and all cut steps lie on coarse edges.  **`runs_arm`**: the field `runs` from `UnitArm`, which is `UnitIn` asked only of these states, with ONE new field `arm`: no step of the memory is lost.
**`turn_arm`**: the field for the raise, from ONE good next state.  `start_arm`: the start state fits.  Parts of `UnitIn` and `runs_in` are copied by a script. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win

section
variable {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {W : ℤ} {I : Inv} {m : Model} {K₀ : Set Win.Step} {ℓ : Pic.Gen.Line}

theorem fitZin_blind {Ω : State c K Kf Λ → Set (ℤ × ℤ)} {s t : State c K Kf Λ} (hB : s.B = t.B) (hp : s.ph = t.ph) (hΩ : Ω s = Ω t) : fitZin Ω K₀ m s = fitZin Ω K₀ m t := by
  unfold fitZin; rw [hB, hp, hΩ]

variable {Ω : State c K Kf (lawI c K Kf Λ x W I) → Set (ℤ × ℤ)}

/-- the steps of the memory -/
def armSteps (P : ℕ → ℤ × ℤ) (e : ℕ) : Set Win.Step := {q | ∃ i d, i < e ∧ d < 6 ∧ P (i + 1) = P i + U d ∧ q ∈ fine (P i) d}

theorem armIn_cuts {z : Cell} {P : ℕ → ℤ × ℤ} {e : ℕ} (h : ArmIn z.M P e) (ws : List Try) : ArmIn (z.cuts ws).M P e := fun i hi d hd a q hq => (Cell.mem_cuts _ _).2 (Or.inl (h i hi d hd a q hq))

theorem armIn_lose {z : Cell} {w : Try} {P : ℕ → ℤ × ℤ} {e : ℕ} (h : ArmIn z.M P e) (k : ∀ q ∈ armSteps P e, z.Kept w q) : ArmIn (z.lose w).M P e := fun i hi d hd a q hq => ⟨h i hi d hd a q hq, k q ⟨i, d, hi, hd, a, hq⟩⟩

/-- **the states that fit, with the memory of the arm** -/
def fitArm (Ω : State c K Kf (lawI c K Kf Λ x W I) → Set (ℤ × ℤ)) (K₀ : Set Win.Step) (m : Model) (s : State c K Kf (lawI c K Kf Λ x W I)) : Set Cell := {u | u ∈ fitZin Ω K₀ m s ∧ u.Coarse ∧ (¬ s.start → ArmIn u.M s.mark.past.p s.mark.past.e)}

theorem start_arm {s : State c K Kf (lawI c K Kf Λ x W I)} (st : s.start) {u : Cell} (h : u ∈ fitZin Ω K₀ m s) (hc : u.Coarse) : u ∈ fitArm Ω K₀ m s := ⟨h, hc, fun ns => absurd st ns⟩

/-- **what one unit needs, for the fitting states with memory** -/
structure UnitArm (Ω : State c K Kf (lawI c K Kf Λ x W I) → Set (ℤ × ℤ)) (K₀ : Set Win.Step) (m : Model) (s : State c K Kf (lawI c K Kf Λ x W I)) (fs : List ℕ) (t : Fin 7 → State c K Kf (lawI c K Kf Λ x W I)) : Prop where
  /-- a unit of six steps has two edges, or an edge and its overshoot -/
  two : 3 < fs.length → s.B.o + 1 < s.B.n
  /-- the unit lies well inside the region: distance at least `2 n / 3` from the rim (Section 9 (b)) -/
  room : ∀ i, i < fs.length → s.B.beg i ∈ Ω s ∧ s.B.beg i + U (dir6 (s.B.Γ.D s.B.o)) ∈ Ω s
  /-- the nodes that count become fewer (`FitsIn`) -/
  small : ∀ i : Fin 7, (i : ℕ) < fs.length → Ω (t i) ⊆ Ω s
  /-- the step is not cut yet (geometry) -/
  opn : ∀ u ∈ fitArm Ω K₀ m s, ∀ i, i < fs.length → Win.stp (s.B.stepAt i).1 (s.B.stepAt i).2 ∉ (u.cuts (s.B.steps i)).M
  /-- the window stays away from `e_0` (from `not Low` and the size of the walk) -/
  away : ∀ u ∈ fitArm Ω K₀ m s, ∀ i, i < fs.length → FarFrom m.e₀ ((u.cuts (s.B.steps i)).win (s.B.stepAt i))
  /-- no step of `K'` is lost (Lemma 6.1 (v)) -/
  keep : ∀ u ∈ fitArm Ω K₀ m s, ∀ i, i < fs.length → ∀ x ∈ K₀, (u.cuts (s.B.steps i)).Kept (s.B.stepAt i) x
  /-- Lemma 6.2 and the seven numbers: the window is the window of the table -/
  num : ∀ u ∈ fitArm Ω K₀ m s, ∀ i (h : i < fs.length), m.Num (u.cuts (s.B.steps i)) (s.B.stepAt i) ((fs[i] : ℕ) / 10000)
  /-- `LegalisesG ℓ QGeo`, carried by `Tr` -/
  loss : ∀ i : Fin 7, (i : ℕ) < fs.length → Geo s.B (t i).B i
  /-- the new start does not lie on `K'` -/
  off : ∀ i : Fin 7, (i : ℕ) < fs.length → (t i).B.Off K₀
  /-- a completed unit -/
  win : ∀ u ∈ fitArm Ω K₀ m s, FitsIn (Ω (t 6)) K₀ (t 6).B (u.cuts (s.B.steps fs.length))
  /-- a unit does not lead to phase 7 -/
  ph : ∀ i : Fin 7, (i : ℕ) < fs.length ∨ i = 6 → (t i).ph ≠ 7
  /-- **new: no step of the memory is lost** -/
  arm : ∀ u ∈ fitArm Ω K₀ m s, ∀ i, i < fs.length → ∀ q ∈ armSteps s.mark.past.p s.mark.past.e, (u.cuts (s.B.steps i)).Kept (s.B.stepAt i) q

/-- **the field `runs` for the fitting states with memory** -/
theorem runs_arm {Tr : State c K Kf (lawI c K Kf Λ x W I) → List ℕ → ℕ → Fin 7 → State c K Kf (lawI c K Kf Λ x W I) → Prop} (past : ∀ s l N i t, Tr s l N i t → t.mark.past = s.mark.past) (H : ∀ (s : State c K Kf (lawI c K Kf Λ x W I)) (l : List ℕ) (T N : ℕ), s.ph ≤ 5 → ¬ s.start → s.B.Sound l T N → ∀ t : Fin 7 → State c K Kf (lawI c K Kf Λ x W I),
      (∀ i : Fin 7, ((i : ℕ) < (Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → Tr s l N i (t i)) → ¬ s.Low → UnitArm Ω K₀ m s (Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)) t) :
    RunsU c K Kf (lawI c K Kf Λ x W I) m.ens (fitArm Ω K₀ m) ℓ Tr := by
  intro s l T N p st S t hT lo u hu
  have R := H s l T N p st S t hT lo
  have pa : ∀ i : Fin 7, (i : ℕ) < (Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).length → (t i).mark.past = s.mark.past := fun i hi => past _ _ _ _ _ (hT i (Or.inl hi))
  have p6 := past _ _ _ _ _ (hT 6 (Or.inr rfl))
  have L := losses_len ℓ (Pic.unitK ⟨true, l, 0⟩ N)
  generalize Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N) = fs at R L pa ⊢
  have tk : ∀ i, i ≤ fs.length → (s.B.steps fs.length).take i = s.B.steps i := fun i hi => by
    unfold Board.steps; rw [← List.map_take, List.take_range, min_eq_left hi]
  have ln : (s.B.steps fs.length).length = fs.length := by simp [Board.steps]
  have gt : ∀ i (h : i < (s.B.steps fs.length).length), (s.B.steps fs.length)[i] = s.B.stepAt i := fun i h => by simp [Board.steps]
  have held : ∀ i, Cell.Held m.e₀ (u.cuts (s.B.steps i)) := fun i => hu.1.2.1.1.mono (Cell.cuts_U _ _) fun x hx => (Cell.mem_cuts _ _).2 (Or.inl hx)
  refine ⟨s.B.steps fs.length, Cell.losts u (s.B.steps fs.length), Cell.cuts u (s.B.steps fs.length), ?_, fun i hi => ?_, ⟨⟨R.win u hu, ⟨held _, fun x hx => (Cell.mem_cuts _ _).2 (Or.inl (hu.1.2.1.2 x hx))⟩, fun e => absurd e (R.ph 6 (Or.inr rfl))⟩, hu.2.1.cuts _ _, fun _ => by rw [p6]; exact armIn_cuts (hu.2.2 st) _⟩⟩
  · refine Model.run m _ _ u (by simp [Board.steps]) fun i h1 h2 => ?_
    have hi : i < fs.length := by rwa [ln] at h1
    rw [tk i hi.le, gt i h1, List.getElem_map]
    exact ⟨⟨hu.1.1.clear_unit (by omega) (fun i3 => R.two (by omega)) (R.room i hi).1 (R.room i hi).2, R.opn u hu i hi, fun T hT e => R.away u hu i hi m.e₀ (ends_self _) T e hT⟩, R.num u hu i hi⟩
  · have hi' : (i : ℕ) < fs.length := by rwa [Cell.losts_length, ln] at hi
    rw [Cell.losts_get, tk i hi'.le, gt]
    refine ⟨⟨(hu.1.1.lose (R.loss i hi') (R.off i hi')).mono (R.small i hi'), ⟨(held _).lose (R.away u hu i hi'), fun x hx => ⟨(Cell.mem_cuts _ _).2 (Or.inl (hu.1.2.1.2 x hx)), R.keep u hu i hi' x hx⟩⟩, fun e => absurd e (R.ph i (Or.inl hi'))⟩, (hu.2.1.cuts _ _).lose _, fun _ => ?_⟩
    rw [pa i hi']; exact armIn_lose (armIn_cuts (hu.2.2 st) _) (R.arm u hu i hi')

/-- **the field for the raise**, from one good next state: its boards (`GeoOver`, `Off`) and its memory -/
theorem turn_arm (T : ∀ s : State c K Kf (lawI c K Kf Λ x W I), s.ph ≤ 4 → ¬ s.start → ¬ (ruleOf (Coins.still _)).failed c s → s.turn → (ruleOf (Coins.still _)).safe c s → Round s → (ruleOf (Coins.still _)).Sector c s → Due s →
      ∃ t : State c K Kf (lawI c K Kf Λ x W I), TurnMove s t ∧ Ω t ⊆ Ω s ∧ GeoOver (Ω t) s.B t.B ∧ t.B.Off K₀ ∧ ∀ i, i < t.mark.past.e → (i < s.mark.past.e ∧ t.mark.past.p i = s.mark.past.p i ∧ t.mark.past.p (i + 1) = s.mark.past.p (i + 1)) ∨
        ∃ k, s.B.a ≤ k ∧ k < s.B.o ∧ t.mark.past.p i = s.B.Γ.p k ∧ t.mark.past.p (i + 1) = s.B.Γ.p (k + 1)) : TurnR c K Kf (lawI c K Kf Λ x W I) m.ens (fitArm Ω K₀ m) := fun C s a1 a2 a3 a4 a5 a6 a7 a8 => by
  obtain ⟨t, M, o, G, off, h2⟩ := T s a1 a2 a3 a4 a5 a6 a7 a8
  have key : fitArm Ω K₀ m s ⊆ fitArm Ω K₀ m t := fun u hu => by
    refine ⟨over_in (by have := M.ph; omega) o G off hu.1, hu.2.1, fun _ i hi => ?_⟩
    rcases h2 i hi with ⟨i1, e, e'⟩ | ⟨k, k1, k2, e, e'⟩
    · rw [e, e']; exact hu.2.2 a2 i i1
    · rw [e, e']; exact edge_chain hu.1.1.chain k1 k2
  exact ⟨Coins.to t, fun _ => ⟨M, key⟩⟩
end

end KagomeFront

#print axioms KagomeFront.runs_arm
#print axioms KagomeFront.turn_arm
