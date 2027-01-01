/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.CloseParts

/-! # The other fields for the fitting states that record the lost cells

`fitLost` is smaller than `fitArm`, so every field has to be asked again.
* **`runs_lost`**: the field `runs` from the SAME statement `UnitArm` as for `fitArm` (`runs_arm`): nothing new is needed.  `lost_over`: a move without coins that does not forget a recorded point.  `start_lost`: the start state.
* **`seven_or_touch`**: the three cases of `SeesArm` are all: the first edge ends on `K'`; or the unit has six tries and the second edge or overshoot ends on `K'`; or every try has one of the seven windows. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win

section
variable {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {W : ℤ} {I : Inv} {m : Model} {K₀ : Set Win.Step} {ℓ : Pic.Gen.Line} {Ω : State c K Kf (lawI c K Kf Λ x W I) → Set (ℤ × ℤ)}

/-- **the field `runs` for the states with memory of the arm and of the lost cells** -/
theorem runs_lost {Tr : State c K Kf (lawI c K Kf Λ x W I) → List ℕ → ℕ → Fin 7 → State c K Kf (lawI c K Kf Λ x W I) → Prop}
    (tr : ∀ s l N i t, Tr s l N i t → t.mark.past = s.mark.past ∧ (i ≠ 6 → t.mark.lost = s.mark.lost ∪ {lostPt s.B i}) ∧ (i = 6 → t.mark.lost = s.mark.lost))
    (H : ∀ (s : State c K Kf (lawI c K Kf Λ x W I)) (l : List ℕ) (T N : ℕ), s.ph ≤ 5 → ¬ s.start → s.B.Sound l T N → ∀ t : Fin 7 → State c K Kf (lawI c K Kf Λ x W I),
      (∀ i : Fin 7, ((i : ℕ) < (Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → Tr s l N i (t i)) → ¬ s.Low → UnitArm Ω K₀ m s (Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)) t) :
    RunsU c K Kf (lawI c K Kf Λ x W I) m.ens (fitLost Ω K₀ m) ℓ Tr := by
  intro s l T N p st S t hT lo u hu
  have R := H s l T N p st S t hT lo
  have L := losses_len ℓ (Pic.unitK ⟨true, l, 0⟩ N)
  have T6 := tr _ _ _ _ _ (hT 6 (Or.inr rfl))
  have Ti := fun (i : Fin 7) (hi : (i : ℕ) < (Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).length) => tr _ _ _ _ _ (hT i (Or.inl hi))
  clear hT
  generalize Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N) = fs at R L Ti ⊢
  have e : (fs.map fun f : ℕ => (f : ℝ) / 10000).length = fs.length := List.length_map _
  have l6 : fs.length ≤ 6 := by omega
  have US : UnitSix (Ω s) K₀ m (fitLost Ω K₀ m s) s.mark.past s.B (fs.map fun f : ℕ => (f : ℝ) / 10000) fun i => (t i).B :=
    ⟨by rw [e]; exact l6, by rw [e]; exact R.two, by rw [e]; exact R.room, by rw [e]; exact fun u hu => R.opn u hu.1, by rw [e]; exact fun u hu => R.away u hu.1, by rw [e]; exact fun u hu => R.keep u hu.1,
      fun u hu i h => by rw [List.getElem_map]; exact R.num u hu.1 i (by rw [e] at h; exact h), by rw [e]; exact R.loss, by rw [e]; exact R.off, by rw [e]; exact fun u hu => R.arm u hu.1⟩
  obtain ⟨ws, ls, r, r1, r2⟩ := six_run (fun u hu => fit_good st hu) US (Ω₆ := Ω (t 6)) (B₆ := (t 6).B) (fun u hu => by rw [e]; exact R.win u hu.1) u hu
  have len : ls.length = fs.length := by simpa using (Ensemble.Run.length _ _ _ _ _ r).1
  refine ⟨ws, ls, _, r, fun i hi => ?_, ?_⟩
  · have hi' : (i : ℕ) < fs.length := by omega
    obtain ⟨a, b, -⟩ := Ti i hi'
    refine good_fit (Ω₀ := Ω s) (R.ph i (Or.inl hi')) (R.small i hi') ?_
    rw [a, b fun h => by rw [h] at hi'; change 6 < fs.length at hi'; omega]
    exact r1 i hi
  · refine good_fit (Ω₀ := Ω (t 6)) (R.ph 6 (Or.inr rfl)) subset_rfl ?_
    rw [T6.1, T6.2.2 rfl]; exact r2

/-- `TrT` (the record of a unit in the assembled theorem) has the form that `runs_lost` asks for -/
theorem trT_record {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop} : ∀ (s : State c K Kf (lawI c K Kf Λ x W I)) l N i t, TrT ℓ Q s l N i t → t.mark.past = s.mark.past ∧ (i ≠ 6 → t.mark.lost = s.mark.lost ∪ {lostPt s.B i}) ∧ (i = 6 → t.mark.lost = s.mark.lost) :=
  fun _ _ _ _ _ h => ⟨h.1.1, fun a => (h.1.2.1 a).1, fun a => (h.1.2.2 a).1⟩

/-- a move without coins -/
theorem lost_over {s t : State c K Kf (lawI c K Kf Λ x W I)} (h : fitArm Ω K₀ m s ⊆ fitArm Ω K₀ m t) (l : s.mark.lost ⊆ t.mark.lost) : fitLost Ω K₀ m s ⊆ fitLost Ω K₀ m t := fun _ hu => ⟨h hu.1, hu.2.mono l⟩

/-- the start state -/
theorem start_lost {s : State c K Kf (lawI c K Kf Λ x W I)} {R : ℤ} {M : Set Win.Step} (h : (⟨outside R, M⟩ : Cell) ∈ fitArm Ω K₀ m s) (hR : 3 * c.n ≤ ((3 * R + 12 : ℤ) : ℝ)) : (⟨outside R, M⟩ : Cell) ∈ fitLost Ω K₀ m s := ⟨h, moored_start hR⟩
end

/-! ## The three cases -/

theorem off_line {x : ℕ → ℤ} {N : ℕ} {Y : ℤ × ℤ} (h : ∀ b, Y ≠ kn x b) : ∀ e, e < 6 → ∀ q ∈ fine Y e, q ∉ kSteps x N := by
  rintro e e6 q hq ⟨j, d, -, d6, hj, hq'⟩
  rcases fine_ends e6 d6 hq hq' with ⟨a, -⟩ | ⟨a, -⟩
  · exact h _ a
  · exact h _ (a.trans hj)

/-- **In every fitting state**: the first edge ends on `K'`, or the second edge or overshoot does, or every try has one of the seven windows -/
theorem seven_or_touch {Ω₀ : Set (ℤ × ℤ)} {x : ℕ → ℤ} {N : ℕ} {B : Board} {len j : ℕ} (D : B.Done len j) (hF : B.Fine) (o2 : 3 < len → B.o + 1 < B.n) (A : UnitAway Ω₀ (kSteps x N) B len) :
    (∃ b, B.Γ.p (B.o + 1) = kn x b) ∨ (len = 6 ∧ ∃ b, B.Γ.fin B.o = kn x b) ∨
      ∀ z : Cell, FitsIn Ω₀ (kSteps x N) B z → z.Coarse → (∀ q ∈ kSteps x N, q ∈ z.M) → ∀ i, i < len → ∃ k, LooksW k (z.cuts (B.steps i)) (B.stepAt i) ∧ (3 ≤ i → k = 0) ∧ (i < 3 → k = 0 ∨ k = i + 1 ∨ k = i + 4) := by
  have l : len = 3 ∨ len = 6 := by rcases D with ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ <;> omega
  by_cases a : ∃ b, B.Γ.p (B.o + 1) = kn x b
  · exact Or.inl a
  by_cases b : len = 6 ∧ ∃ b, B.Γ.fin B.o = kn x b
  · exact Or.inr (Or.inl b)
  refine Or.inr (Or.inr fun z F co inK => front_seven F hF co (whole_k x N) inK (by omega) o2 A (off_line fun b h => a ⟨b, h⟩) fun l3 => off_line fun b' h => b ⟨by omega, b', h⟩)

end KagomeFront

#print axioms KagomeFront.runs_lost
#print axioms KagomeFront.seven_or_touch
