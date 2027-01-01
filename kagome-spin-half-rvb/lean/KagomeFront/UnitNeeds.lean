/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Completed

/-! # The field `UnitIn` again: what is left of it when the relation between a state and its results says enough

`TrT`: `TrI` with three more things that `unit_I` knows and threw away: the move is a `UnitMove`, the state is typical (`safe`, not `turn`, `Round`, `Sector`), and a completed unit is `Done`.  `UnitNeeds`: the FIVE fields that are left
(`opn`, `away`, `keep`, `num`, `off`).  **`unitIn_of_needs`**: with the constant region `ball R`, `n + 2 <= R`, the other seven fields of `UnitIn` are proved; **`runs_T`**: the field `runs` of `Holes`. -/

namespace KagomeFront

open Win Pic

section

variable {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {W : ℤ} {I : Inv} {m : Model} {K₀ : Set Win.Step} {R : ℤ} {ℓ : Gen.Line}

/-- the premises of a unit on typical paths, for the state alone (the coins do not occur in them) -/
def State.Typical {Λ : Law} (s : State c K Kf Λ) : Prop := (ruleOf (Coins.still (State c K Kf Λ))).safe c s ∧ ¬ s.turn ∧ (1 ≤ s.ph → Round s ∧ (ruleOf (Coins.still (State c K Kf Λ))).Sector c s)

/-- **the relation between a state and the result `i` of its unit, as it has to be** -/
def TrT (ℓ : Gen.Line) (Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop) (s : State c K Kf (lawI c K Kf Λ x W I)) (l : List ℕ) (N : ℕ) (i : Fin 7) (t : State c K Kf (lawI c K Kf Λ x W I)) : Prop :=
  TrI id Q s l N i t ∧ UnitMove s t ∧ s.Typical ∧ (i = 6 → ∃ (k : ℕ) (h : s.B.o + k < s.B.n), s.B.Done (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length k ∧ t.B = s.B.go k h)

/-- **What is left of `UnitIn`**; to be proved from `Typical`, `KLine`, `QGeo` (geometry) and from the certificates (`num`) -/
structure UnitNeeds (Ω : State c K Kf Λ → Set (ℤ × ℤ)) (K₀ : Set Win.Step) (m : Model) (s : State c K Kf Λ) (fs : List ℕ) (t : Fin 7 → State c K Kf Λ) : Prop where
  opn : ∀ u ∈ fitZin Ω K₀ m s, ∀ i, i < fs.length → Win.stp (s.B.stepAt i).1 (s.B.stepAt i).2 ∉ (u.cuts (s.B.steps i)).M
  away : ∀ u ∈ fitZin Ω K₀ m s, ∀ i, i < fs.length → FarFrom m.e₀ ((u.cuts (s.B.steps i)).win (s.B.stepAt i))
  keep : ∀ u ∈ fitZin Ω K₀ m s, ∀ i, i < fs.length → ∀ e ∈ K₀, (u.cuts (s.B.steps i)).Kept (s.B.stepAt i) e
  num : ∀ u ∈ fitZin Ω K₀ m s, ∀ i (h : i < fs.length), m.Num (u.cuts (s.B.steps i)) (s.B.stepAt i) ((fs[i] : ℕ) / 10000)
  off : ∀ i : Fin 7, (i : ℕ) < fs.length → (t i).B.Off K₀

/-- the front and its next coarse edges lie in `ball R` -/
theorem room_ball {B : Board} {n : ℝ} (fr : ∀ j, av j (B.Γ.p B.o) ≤ n) (hR : n + 2 ≤ (R : ℝ)) (i : ℕ) : B.beg i ∈ ball R ∧ B.beg i + U (dir6 (B.Γ.D B.o)) ∈ ball R := by
  have key : ∀ j, advance j (B.Γ.p B.o) + 2 ≤ R := fun j => by
    have h := fr j
    unfold av at h
    have : ((advance j (B.Γ.p B.o) + 2 : ℤ) : ℝ) ≤ (R : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have a0 : (B.Γ.p B.o).1 + 2 ≤ R := by simpa [advance, adv] using key 0
  have a1 : (B.Γ.p B.o).1 + (B.Γ.p B.o).2 + 2 ≤ R := by simpa [advance, adv] using key 1
  have a2 : (B.Γ.p B.o).2 + 2 ≤ R := by simpa [advance, adv] using key 2
  have a3 : -(B.Γ.p B.o).1 + 2 ≤ R := by simpa [advance, adv] using key 3
  have a4 : -(B.Γ.p B.o).1 - (B.Γ.p B.o).2 + 2 ≤ R := by simpa [advance, adv] using key 4
  have a5 : -(B.Γ.p B.o).2 + 2 ≤ R := by simpa [advance, adv] using key 5
  have ud : ∀ d, d < 6 → (U d).1 ≤ 1 ∧ (U d).1 + (U d).2 ≤ 1 ∧ (U d).2 ≤ 1 ∧ -1 ≤ (U d).1 ∧ -1 ≤ (U d).1 + (U d).2 ∧ -1 ≤ (U d).2 := fun d hd => by interval_cases d <;> decide
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := ud _ (dir6_lt (B.Γ.D B.o))
  unfold Board.beg
  rw [u_dir6]
  generalize U (dir6 (B.Γ.D B.o)) = e at u1 u2 u3 u4 u5 u6 ⊢
  generalize B.Γ.p B.o = v at a0 a1 a2 a3 a4 a5 ⊢
  change hexa R _ ∧ hexa R _
  unfold hexa
  split_ifs <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] <;> omega

/-- **seven of the twelve fields of `UnitIn` are proved**, for the constant region `ball R` -/
theorem unitIn_of_needs (hR : c.n + 2 ≤ (R : ℝ)) {s : State c K Kf (lawI c K Kf Λ x W I)} (h5 : s.ph ≤ 5) (ns : ¬ s.start) {l : List ℕ} {N : ℕ} {t : Fin 7 → State c K Kf (lawI c K Kf Λ x W I)}
    (T : ∀ i : Fin 7, ((i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → TrT ℓ QGeo s l N i (t i)) (U : UnitNeeds (fun _ => ball R) K₀ m s (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)) t) :
    UnitIn (fun _ => ball R) K₀ m s (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)) t where
  two h3 := by
    obtain ⟨-, -, -, k⟩ := T 6 (Or.inr rfl)
    obtain ⟨k, h, D, -⟩ := k rfl
    rcases D with ⟨a, -⟩ | ⟨-, a, -⟩ | ⟨-, a, -⟩ <;> omega
  room i _ := room_ball ((s.legal.1.2.2.1 ns (by omega)).2 s.B.o s.B.a_le le_rfl) hR i
  small _ _ := subset_rfl
  opn := U.opn
  away := U.away
  keep := U.keep
  num := U.num
  loss i hi := by
    have len : (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length ≤ 6 := by rcases losses_len ℓ (unitK ⟨true, l, 0⟩ N) with e | e <;> omega
    obtain ⟨-, l', -, q⟩ := (T i (Or.inl hi)).1.2.1 fun e => by rw [e] at hi; exact absurd hi (by simpa using len)
    exact q
  off := U.off
  win u hu := by
    obtain ⟨-, -, -, k⟩ := T 6 (Or.inr rfl)
    obtain ⟨k, h, D, e⟩ := k rfl
    rw [e]; exact hu.1.done D
  ph i hi := by have := (T i hi).2.1.ph; omega

/-- **the field `runs` of `Holes` for `TrT`** -/
theorem runs_T (hR : c.n + 2 ≤ (R : ℝ)) (H : ∀ (s : State c K Kf (lawI c K Kf Λ x W I)) (l : List ℕ) (T N : ℕ), s.ph ≤ 5 → ¬ s.start → s.Typical → s.B.Sound l T N → ∀ t : Fin 7 → State c K Kf (lawI c K Kf Λ x W I),
      (∀ i : Fin 7, ((i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → TrT ℓ QGeo s l N i (t i)) → ¬ s.Low → UnitNeeds (fun _ => ball R) K₀ m s (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)) t) :
    RunsU c K Kf (lawI c K Kf Λ x W I) m.ens (fitZin (fun _ => ball R) K₀ m) ℓ (TrT ℓ QGeo) :=
  runs_in fun s l T N p st S t hT lo => unitIn_of_needs hR p st hT (H s l T N p st (hT 6 (Or.inr rfl)).2.2.1 S t hT lo)

end

end KagomeFront

#print axioms KagomeFront.unitIn_of_needs
#print axioms KagomeFront.runs_T
