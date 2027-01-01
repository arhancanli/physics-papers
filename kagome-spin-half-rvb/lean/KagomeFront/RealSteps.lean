/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.RealCircuit
import KagomeFront.UnitCoins
import KagomeFront.Begins

/-! # Single steps with real coins: what is left, for ANY law

`Law.tidy`: the law with `start → ph = 0` (without it `BeginsF` is false).  `StepsFit`: the hypothesis for the law `Λ` itself (any law), only for states with `start → ph = 0`; `StepsFit.real` gives `StepsReal`, the hypothesis of `circuit_real`.
`real_of_unit`, `real_of_begin`: the coins of `UnitQ` and of `begins_f` are real as soon as the tried steps are a `Run` of the model with the losses of the table and the results fit (`z`). -/

namespace KagomeFront

open Pic

variable {c : Params} {K Kf : ℝ} {Λ : Law} {ι : Type*} [Fintype ι]

/-- the law with one more condition: a try begins in phase 0 -/
def Law.tidy (Λ : Law) : Law where
  Mark := Λ.Mark
  legal ph clock start late turn V B tag mk := Λ.legal ph clock start late turn V B tag mk ∧ (start → ph = 0)

def State.forget (s : State c K Kf Λ.tidy) : State c K Kf Λ where
  ph := s.ph
  clock := s.clock
  start := s.start
  late := s.late
  turn := s.turn
  V := s.V
  B := s.B
  tag := s.tag
  dir_eq := s.dir_eq
  below := s.below
  above := s.above
  cost_ge := s.cost_ge
  cost_last := s.cost_last
  late_of := s.late_of
  turn_late := s.turn_late
  tag_le := s.tag_le
  tag_mono := s.tag_mono
  mark := s.mark
  fresh := s.fresh
  legal := s.legal.1

def State.lift (t : State c K Kf Λ) (h : t.start → t.ph = 0) : State c K Kf Λ.tidy where
  ph := t.ph
  clock := t.clock
  start := t.start
  late := t.late
  turn := t.turn
  V := t.V
  B := t.B
  tag := t.tag
  dir_eq := t.dir_eq
  below := t.below
  above := t.above
  cost_ge := t.cost_ge
  cost_last := t.cost_last
  late_of := t.late_of
  turn_late := t.turn_late
  tag_le := t.tag_le
  tag_mono := t.tag_mono
  mark := t.mark
  fresh := t.fresh
  legal := ⟨t.legal, h⟩

theorem State.lift_eq {s : State c K Kf Λ.tidy} : ∀ (t : State c K Kf Λ) (h : t.start → t.ph = 0), t = s.forget → t.lift h = s := by
  rintro _ h rfl; rfl

/-- the same move for the tidy law -/
def Coins.lift (D : Coins (State c K Kf Λ) ι) (s : State c K Kf Λ.tidy) (h : ∀ i, (D.next s.forget i).start → (D.next s.forget i).ph = 0) : Coins (State c K Kf Λ.tidy) ι :=
  ⟨fun _ => D.p s.forget, fun _ i => (D.next s.forget i).lift (h i), fun _ => D.p_nonneg _, fun _ => D.p_sum _⟩

theorem UnitMove.lift {s : State c K Kf Λ.tidy} {t : State c K Kf Λ} (h : t.start → t.ph = 0) (M : UnitMove s.forget t) : UnitMove s (t.lift h) :=
  ⟨M.low, M.ph, M.start, M.clock, M.path, M.tag, M.late, M.late'⟩

theorem TurnMove.lift {s : State c K Kf Λ.tidy} {t : State c K Kf Λ} (h : t.start → t.ph = 0) (M : TurnMove s.forget t) : TurnMove s (t.lift h) :=
  ⟨M.turn, M.low, M.ph, M.start, M.chain, M.far, M.cost, M.late⟩

theorem LastMove.lift {s : State c K Kf Λ.tidy} {t : State c K Kf Λ} (h : t.start → t.ph = 0) (M : LastMove s.forget t) : LastMove s (t.lift h) :=
  ⟨M.turn, M.low, M.ph, M.start, M.a, M.o, M.chain, M.below, M.cost⟩

theorem At.lift {D : Coins (State c K Kf Λ) ι} {s : State c K Kf Λ.tidy} (hn : ∀ i, (D.next s.forget i).start → (D.next s.forget i).ph = 0) (h : At D s.forget) : At (D.lift s hn) s where
  moves := fun a b i => by
    rcases h.moves a b i with e | M | M | M | e
    · exact Or.inl (State.lift_eq _ (hn i) e)
    · exact Or.inr (Or.inl (M.lift (hn i)))
    · exact Or.inr (Or.inr (Or.inl (M.lift (hn i))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (M.lift (hn i)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr e)))
  begins := fun a => by
    obtain ⟨b1, b2, b3⟩ := h.begins a
    refine ⟨b1, b2, fun i => ?_⟩
    rcases b3 i with F | F
    · exact Or.inl ⟨F.ph, F.start, F.clock, F.base, F.X, F.depth, F.far, F.front, F.late⟩
    · exact Or.inr F
  fails := fun a i => h.fails a i
  unit := fun a b d e g k => by
    obtain ⟨u1, u2, u3⟩ := h.unit a b d e g k
    exact ⟨u1, fun i => (u2 i).lift (hn i), u3⟩
  turned := fun a b d e g k l o i => (h.turned a b d e g k l o i).lift (hn i)
  last := fun a b d e g k l i => (h.last a b d e g k l i).lift (hn i)
  close := fun a b d e lo hX => by
    rcases h.close a b d e lo hX with ⟨u1, u2⟩ | ⟨u1, u2⟩
    · exact Or.inl ⟨u1, fun i => (u2 i).lift (hn i)⟩
    · exact Or.inr ⟨fun i => ⟨(u1 i).1, (u1 i).2.imp id (fun M => M.lift (hn i))⟩, u2⟩

/-- **What is left, for the law `Λ` itself.**  `z s`: all states of the model that fit `s`. -/
def StepsFit (c : Params) (K Kf : ℝ) (Λ : Law) (ι : Type*) [Fintype ι] (m : Ensemble) (z : State c K Kf Λ → Set m.St) (h : ℝ) : Prop := ∀ s : State c K Kf Λ, (s.start → s.ph = 0) →
  (∀ u ∈ z s, m.Osc u h) ∧ (s.ph = 7 → ∀ u ∈ z s, m.Osc u 0) ∧
    ∃ D : Coins (State c K Kf Λ) ι, At D s ∧ (∀ i, (D.next s i).start → (D.next s i).ph = 0) ∧ (s.ph ≠ 7 → ¬ s.Low → m.RealAt D z s)

theorem StepsFit.real {m : Ensemble} {z : State c K Kf Λ → Set m.St} {h : ℝ} (H : StepsFit c K Kf Λ ι m z h) : StepsReal c K Kf Λ.tidy ι m (fun s => z s.forget) h := fun s => by
  obtain ⟨a, b, D, d1, d2, d3⟩ := H s.forget s.legal.2
  exact ⟨a, b, D.lift s d2, d1.lift d2, fun p lo => d3 p lo⟩

/-- the coins of `UnitQ` are real: `run` is what the geometry (Lemmas 6.1 to 6.3) and the certificates (the seven numbers) have to give -/
theorem real_of_unit {m : Ensemble} {S : Type*} {z : S → Set m.St} {D : Coins S (Fin 7)} {s : S} {k : ℕ} (hco : ∀ i : Fin 7, D.p s i = coin (losses k) i)
    (run : ∀ u ∈ z s, ∃ ws ls v, m.Run u ws ((losses k).map (fun f : ℕ => (f : ℝ) / 10000)) ls v ∧ (∀ (i : Fin 7) (hi : (i : ℕ) < ls.length), ls[(i : ℕ)] ∈ z (D.next s i)) ∧ v ∈ z (D.next s 6)) : m.RealAt D z s := by
  have a : (∀ f ∈ losses k, f ≤ 10000) ∧ (losses k).length ≤ 6 := by rcases k with _ | _ | _ | k <;> simp [losses]
  exact Ensemble.real_unit a.1 a.2 (probs_sum k).2.2 (probs_sum k).2.1 hco run

/-- the coins of `begins_f` are real -/
theorem real_of_begin {m : Ensemble} {S : Type*} {z : S → Set m.St} {D : Coins S (Fin 7)} {s t t' : S} {ps : ℝ} (h0 : 0 < ps) (h1 : ps < 1) (hp : D.p s 6 = ps) (h6 : D.next s 6 = t) (hj : ∀ j, j ≠ 6 → D.next s j = t')
    (run : ∀ u ∈ z s, ∃ ws fs ls v, m.Run u ws fs ls v ∧ (fs.map (fun f => 1 - f)).prod = ps ∧ (∀ l ∈ ls, l ∈ z t') ∧ v ∈ z t) : m.RealAt D z s :=
  Ensemble.real_start (win := 6) h0 h1 hp fun u hu => by
    obtain ⟨ws, fs, ls, v, r, e, a, b⟩ := run u hu
    exact ⟨ws, fs, ls, v, r, e, fun j j6 l hl => by rw [hj j j6]; exact a l hl, by rw [h6]; exact b⟩

end KagomeFront

#print axioms KagomeFront.StepsFit.real
#print axioms KagomeFront.real_of_unit
#print axioms KagomeFront.real_of_begin
