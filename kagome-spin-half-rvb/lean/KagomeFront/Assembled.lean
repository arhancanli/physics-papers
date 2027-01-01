/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import KagomeFront.LineB.Coins
import KagomeFront.LineB.Turn
import KagomeFront.RealSteps

/-! # The assembled theorem: the circuit for a general line, the open parts as named hypotheses

1. `UnitR`, `TurnR`, `LastR`, `BeginR`, `FailR`, `CloseR`: six statements about ONE step with real coins, for ANY law; `stepsFit_of`: together they give `StepsFit`.
2. `cst`, `wide`, `far`: ONE choice of the constants for the lines A, B, C; `room_cst`.
3. `Holes`: what is left, for any law on top of the law of the line (`lawK`, `lawO`).  **`circuit_line`**: trees, Lemma 7.4 with the lost cells, and `Holes` give (LT) for one place `e_0`.
4. `LogRatios`: (LT) of the text for all places; `Fills`; `ratios_of_fills`; `plain_half`: the seven numbers in ONE of the three lines are enough.

The parts that are proved (unit with the coins of the table, turned, begins, fails, for every line) are INPUTS of the holes: a hole only has to carry them over to the law with `K'`.  No file about windows is imported. -/

namespace KagomeFront

open Pic Cost

/-! ## 1. Six statements about one step -/

section

variable (c : Params) (K Kf : ℝ) (Λ : Law) (m : Ensemble) (z : State c K Kf Λ → Set m.St)

/-- one unit: (8.1) with Lemmas 7.3, 7.4, and the raise -/
def UnitR : Prop := ∀ (C : Coins (State c K Kf Λ) (Fin 7)) (s : State c K Kf Λ), s.ph ≤ 5 → ¬ s.start → ¬ s.turn → (ruleOf C).safe c s → (1 ≤ s.ph → Round s ∧ (ruleOf C).Sector c s) →
  ∃ D : Coins (State c K Kf Λ) (Fin 7), (ruleOf D).Fall c s ∧ (∀ i, UnitMove s (D.next s i)) ∧ (s.late → (ruleOf D).Two c.p₀ State.turn (fun t => t.B.Half) s) ∧ (¬ s.Low → m.RealAt D z s)

/-- step (b); no coin is thrown: every state of the model that fits `s` fits the next state -/
def TurnR : Prop := ∀ (C : Coins (State c K Kf Λ) (Fin 7)) (s : State c K Kf Λ), s.ph ≤ 4 → ¬ s.start → ¬ (ruleOf C).failed c s → s.turn → (ruleOf C).safe c s → Round s → (ruleOf C).Sector c s → Due s →
  ∃ D : Coins (State c K Kf Λ) (Fin 7), ∀ i, TurnMove s (D.next s i) ∧ z s ⊆ z (D.next s i)

/-- step (f), the target line is put anew; no coin -/
def LastR : Prop := ∀ (C : Coins (State c K Kf Λ) (Fin 7)) (s : State c K Kf Λ), s.ph = 5 → ¬ s.start → s.turn → (ruleOf C).safe c s → Round s → (ruleOf C).Sector c s → Due s →
  ∃ D : Coins (State c K Kf Λ) (Fin 7), ∀ i, LastMove s (D.next s i) ∧ z s ⊆ z (D.next s i)

/-- step (a), a try begins -/
def BeginR : Prop := ∀ (C : Coins (State c K Kf Λ) (Fin 7)) (s : State c K Kf Λ), s.start → s.ph = 0 → ∃ D : Coins (State c K Kf Λ) (Fin 7), c.ps ≤ (ruleOf D).chance (fun t => ¬ t.start) s ∧
  (∀ i, (ruleOf D).Fresh c s (D.next s i) ∨ ((D.next s i).start ∧ (D.next s i).ph = 0 ∧ av 0 (s.B.Γ.p s.B.a) - c.K₂ ≤ av 0 ((D.next s i).B.Γ.p (D.next s i).B.a) ∧
    av 0 ((D.next s i).B.Γ.p (D.next s i).B.a) ≤ av 0 (s.B.Γ.p s.B.a))) ∧ (¬ s.Low → m.RealAt D z s)

/-- step (a), after a failed try; no coin -/
def FailR : Prop := ∀ (C : Coins (State c K Kf Λ) (Fin 7)) (s : State c K Kf Λ), (ruleOf C).failed c s → ∃ D : Coins (State c K Kf Λ) (Fin 7), ∀ i, (D.next s i).start ∧ (D.next s i).ph = 0 ∧
  av 0 (s.B.Γ.p s.B.a) - c.K₂ * (s.clock + 1) ≤ av 0 ((D.next s i).B.Γ.p (D.next s i).B.a) ∧ av 0 ((D.next s i).B.Γ.p (D.next s i).B.a) ≤ av 0 (s.B.Γ.p s.B.a) ∧ z s ⊆ z (D.next s i)

/-- steps (d), (e), (f): a unit that does not touch `K'`, or one that closes the circuit with a chance of at least `pc`; the premises `low` and `X ≤ η n / 2^21` are supplied for typical paths by `Rule.closes_met` -/
def CloseR : Prop := ∀ (C : Coins (State c K Kf Λ) (Fin 7)) (s : State c K Kf Λ), s.ph = 6 → ¬ s.start → (ruleOf C).safe c s → Round s → c.n / 1048576 ≤ av 5 (s.B.Γ.p s.B.o) → s.V - c.η * ((s.B.rr : ℤ) : ℝ) ≤ c.η * c.n / 2097152 →
  ∃ D : Coins (State c K Kf Λ) (Fin 7), (((ruleOf D).Fall c s ∧ ∀ i, UnitMove s (D.next s i)) ∨
    ((∀ i, (D.next s i).V - s.V ≤ c.J ∧ ((D.next s i).ph = 7 ∨ UnitMove s (D.next s i))) ∧ c.pc ≤ (ruleOf D).chance (fun t => t.ph = 7) s)) ∧
    (∀ i, (D.next s i).ph = 7 → ¬ (D.next s i).start) ∧ m.RealAt D z s

variable {c K Kf Λ m z}

/-- **The six statements give `StepsFit`**, the hypothesis of `circuit_real` for the law `Λ.tidy`. -/
theorem stepsFit_of {h : ℝ} (h1 : UnitR c K Kf Λ m z) (h2 : TurnR c K Kf Λ m z) (h3 : LastR c K Kf Λ m z) (h4 : BeginR c K Kf Λ m z) (h5 : FailR c K Kf Λ m z) (h6 : CloseR c K Kf Λ m z)
    (o1 : ∀ s, ∀ u ∈ z s, m.Osc u h) (o2 : ∀ s : State c K Kf Λ, s.ph = 7 → ∀ u ∈ z s, m.Osc u 0) : StepsFit c K Kf Λ (Fin 7) m z h := by
  classical
  intro s tidy
  refine ⟨o1 s, o2 s, ?_⟩
  let St : Coins (State c K Kf Λ) (Fin 7) := ⟨fun _ i => if i = 6 then 1 else 0, fun t _ => t, fun _ i => by split_ifs <;> norm_num, fun _ => by simp⟩
  have stR : m.RealAt St z s := Ensemble.real_same fun _ => subset_rfl
  by_cases st : s.start
  · obtain ⟨D, b2, b3, b4⟩ := h4 St s st (tidy st)
    exact ⟨D, ⟨fun h => absurd st h, fun _ => ⟨tidy st, b2, fun i => (b3 i).imp id fun q => ⟨q.1, q.2.2.1, q.2.2.2⟩⟩, fun h => absurd st h.2.1, fun _ h => absurd st h, fun _ h => absurd st h, fun _ h => absurd st h, fun _ h => absurd st h⟩,
      fun i q => (b3 i).elim (fun F => absurd q F.start) fun q => q.2.1, fun _ lo => b4 lo⟩
  by_cases fa : (ruleOf St).failed c s
  · have p0 : s.ph = 0 := fa.1
    obtain ⟨D, hD⟩ := h5 St s fa
    exact ⟨D, ⟨fun _ h => absurd fa h, fun h => absurd h st, fun _ i => ⟨(hD i).1, (hD i).2.2.1, (hD i).2.2.2.1⟩, fun _ _ h => absurd fa h, fun _ _ h => absurd fa h, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩,
      fun i _ => (hD i).2.1, fun _ _ => Ensemble.real_same fun i => (hD i).2.2.2.2⟩
  by_cases p6 : s.ph = 6
  · by_cases ok : (ruleOf St).safe c s ∧ Round s ∧ c.n / 1048576 ≤ av 5 (s.B.Γ.p s.B.o) ∧ s.V - c.η * ((s.B.rr : ℤ) : ℝ) ≤ c.η * c.n / 2097152
    · obtain ⟨D, hD, n7, r⟩ := h6 St s p6 st ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
      refine ⟨D, ⟨fun _ _ i => ?_, fun h => absurd h st, fun h => absurd h fa, fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ _ _ _ _ _ => hD⟩, fun i q => ?_, fun _ _ => r⟩
      · rcases hD with ⟨-, u⟩ | ⟨u, -⟩
        · exact Or.inr (Or.inl (u i))
        · rcases (u i).2 with q | q
          · exact Or.inr (Or.inr (Or.inr (Or.inr q)))
          · exact Or.inr (Or.inl q)
      · rcases hD with ⟨-, u⟩ | ⟨u, -⟩
        · exact absurd q (u i).start
        · rcases (u i).2 with e | e
          · exact absurd q (n7 i e)
          · exact absurd q e.start
    · exact ⟨St, ⟨fun _ _ _ => Or.inl rfl, fun h => absurd h st, fun h => absurd h fa, fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ _ a b d e => absurd ⟨a, b, d, e⟩ ok⟩,
        fun _ => tidy, fun _ _ => stR⟩
  by_cases tu : s.turn
  · by_cases ok : (ruleOf St).safe c s ∧ Round s ∧ (ruleOf St).Sector c s ∧ Due s
    · rcases (show s.ph ≤ 4 ∨ s.ph = 5 ∨ 7 ≤ s.ph by omega) with p | p | p
      · obtain ⟨D, hD⟩ := h2 St s p st fa tu ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
        exact ⟨D, ⟨fun _ _ i => Or.inr (Or.inr (Or.inl (hD i).1)), fun h => absurd h st, fun h => absurd h fa, fun _ _ _ h => absurd tu h, fun _ _ _ _ _ _ _ _ i => (hD i).1, fun h => absurd h (by omega), fun h => absurd h p6⟩,
          fun i q => absurd q (hD i).1.start, fun _ _ => Ensemble.real_same fun i => (hD i).2⟩
      · obtain ⟨D, hD⟩ := h3 St s p st tu ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
        exact ⟨D, ⟨fun _ _ i => Or.inr (Or.inr (Or.inr (Or.inl (hD i).1))), fun h => absurd h st, fun h => absurd h fa, fun _ _ _ h => absurd tu h, fun h => absurd h (by omega), fun _ _ _ _ _ _ _ i => (hD i).1, fun h => absurd h p6⟩,
          fun i q => absurd q (hD i).1.start, fun _ _ => Ensemble.real_same fun i => (hD i).2⟩
      · exact ⟨St, ⟨fun _ _ _ => Or.inl rfl, fun h => absurd h st, fun h => absurd h fa, fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h p6⟩, fun _ => tidy, fun _ _ => stR⟩
    · exact ⟨St, ⟨fun _ _ _ => Or.inl rfl, fun h => absurd h st, fun h => absurd h fa, fun _ _ _ h => absurd tu h, fun _ _ _ _ a b d e => absurd ⟨a, b, d, e⟩ ok, fun _ _ _ a b d e => absurd ⟨a, b, d, e⟩ ok,
        fun h => absurd h p6⟩, fun _ => tidy, fun _ _ => stR⟩
  by_cases ok : s.ph ≤ 5 ∧ (ruleOf St).safe c s ∧ (1 ≤ s.ph → Round s ∧ (ruleOf St).Sector c s)
  · obtain ⟨D, u1, u2, u3, u4⟩ := h1 St s ok.1 st tu ok.2.1 ok.2.2
    exact ⟨D, ⟨fun _ _ i => Or.inr (Or.inl (u2 i)), fun h => absurd h st, fun h => absurd h fa, fun _ _ _ _ _ _ => ⟨u1, u2, u3⟩, fun _ _ _ h => absurd h tu, fun _ _ h => absurd h tu, fun h => absurd h p6⟩,
      fun i q => absurd q (u2 i).start, fun _ lo => u4 lo⟩
  · exact ⟨St, ⟨fun _ _ _ => Or.inl rfl, fun h => absurd h st, fun h => absurd h fa, fun a _ _ _ b d => absurd ⟨a, b, d⟩ ok, fun _ _ _ h => absurd h tu, fun _ _ h => absurd h tu, fun h => absurd h p6⟩, fun _ => tidy, fun _ _ => stR⟩

end

/-! ## The coins of a unit: the table (proved) and the model (open) are separated -/

section

variable (c : Params) (K Kf : ℝ) (Λ : Law) (m : Ensemble) (z : State c K Kf Λ → Set m.St) (ℓ : Gen.Line) (Tr : State c K Kf Λ → List ℕ → ℕ → Fin 7 → State c K Kf Λ → Prop)

/-- `UnitR` without the model: the probabilities are those of the table of the line, and `Tr s l N i t` says what is recorded of the result `i` (`i < 6`: step `i` is lost; `6`: all steps are cut) -/
def UnitN : Prop := ∀ (C : Coins (State c K Kf Λ) (Fin 7)) (s : State c K Kf Λ), s.ph ≤ 5 → ¬ s.start → ¬ s.turn → (ruleOf C).safe c s → (1 ≤ s.ph → Round s ∧ (ruleOf C).Sector c s) →
  ∃ D : Coins (State c K Kf Λ) (Fin 7), (ruleOf D).Fall c s ∧ (∀ i, UnitMove s (D.next s i)) ∧ (s.late → (ruleOf D).Two c.p₀ State.turn (fun t => t.B.Half) s) ∧
    ∃ l T N, s.B.Sound l T N ∧ (∀ i : Fin 7, D.p s i = coin (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)) i) ∧ ∀ i : Fin 7, ((i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → Tr s l N i (D.next s i)

/-- **the model side of a unit**: the steps of the unit are tried one after the other (`Ensemble.Run`: Lemma 5.1, windows of Lemmas 6.1 to 6.3, the numbers of the table), and the results fit -/
def RunsU : Prop := ∀ (s : State c K Kf Λ) (l : List ℕ) (T N : ℕ), s.ph ≤ 5 → ¬ s.start → s.B.Sound l T N → ∀ t : Fin 7 → State c K Kf Λ,
  (∀ i : Fin 7, ((i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → Tr s l N i (t i)) → ¬ s.Low →
    ∀ u ∈ z s, ∃ ws ls v, m.Run u ws ((Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).map (fun f : ℕ => (f : ℝ) / 10000)) ls v ∧ (∀ (i : Fin 7) (hi : (i : ℕ) < ls.length), ls[(i : ℕ)] ∈ z (t i)) ∧ v ∈ z (t 6)

variable {c K Kf Λ m z ℓ Tr}

theorem le_of_full : ∀ fs : List ℕ, 0 < Pic.full fs → ∀ f ∈ fs, f ≤ 10000
  | [], _, _, h => by simp at h
  | a :: fs, p, f, h => by
    have e : Pic.full (a :: fs) = (10000 - a) * Pic.full fs := by simp [Pic.full]
    rw [e] at p
    have p1 : 10000 - a ≠ 0 := fun h => by rw [h, Nat.zero_mul] at p; exact lt_irrefl _ p
    have p2 : 0 < Pic.full fs := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at p; exact lt_irrefl _ p
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · exact le_of_full fs p2 f h

theorem unitR_of (Fl : ℓ.Full) (Nu : ℓ.Num) (h : UnitN c K Kf Λ ℓ Tr) (r : RunsU c K Kf Λ m z ℓ Tr) : UnitR c K Kf Λ m z := fun C s a1 a2 a3 a4 a5 => by
  obtain ⟨D, u1, u2, u3, l, T, N, S, co, tr⟩ := h C s a1 a2 a3 a4 a5
  refine ⟨D, u1, u2, u3, fun lo => ?_⟩
  obtain ⟨-, q1, q2⟩ := probs_sumG Fl.toGood (unitK ⟨true, l, 0⟩ N)
  exact Ensemble.real_unit (le_of_full _ q1) (by rw [← length_probs]; exact (Nu _).2.2) q2 q1 co (r s l T N a1 a2 S (D.next s) tr lo)

end

/-- **`BeginsF` for every line** -/
theorem begins_all {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ} (P : Fare f η) {c : Params} {K Kf : ℝ} (Rm : Room c K Kf) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (hK₀ : 14 * (η : ℝ) ≤ c.K₀) (l3 : 3 ≤ c.lam) (lf : (c.lam : ℝ) ≤ Kf)
    (hn : 4 * Kf + 8 ≤ c.n) (ps0 : 0 ≤ c.ps) (ps1 : c.ps ≤ 1) : BeginsF f c K Kf (Fin 7) := fun C s st p0 => by
  obtain ⟨_, _, _, _, D, _, _, _, _, _, _, _, _, _, _, b1, b2⟩ := begins_f P Rm hη hK hK₀ l3 lf hn ps0 ps1 (up := 0) (by have := Rm.K₂; have := Rm.Kf2; push_cast; linarith) C s st p0
  exact ⟨D, b1, b2⟩

/-! ## 2. One choice of the constants -/

/-- the size of a try at its beginning -/
abbrev wideL (lam : ℕ) : ℝ := lam + 14
/-- from this depth on everything holds -/
abbrev farL (lam : ℕ) : ℝ := 1048576 * (lam + 73)

/-- **the constants**, the same for A, B, C but for the price `η` of an edge: `q = 800`, `p₀ = 10^-24`, `K = K₀ = 14 η`, `K₁ = J + 16 η`, `Kf = lam + 14`, `K₂ = lam + 14 η + 16`; free: `J` (at least the largest rise), `K₃`, `lam` -/
noncomputable abbrev cst (η J K₃ δ c₂ : ℝ) (lam : ℕ) (ps pc n : ℝ) : Params := ⟨800, J, 1 / 10 ^ 24, η, J + 16 * η, K₃, 14 * η, δ, c₂, lam, ps, lam + 14 * η + 16, pc, n⟩

theorem room_cst {η J K₃ δ c₂ ps pc n : ℝ} {lam : ℕ} (e1 : 1 ≤ η) (j0 : 0 ≤ J) (hn : farL lam ≤ n) : Room (cst η J K₃ δ c₂ lam ps pc n) (14 * η) (wideL lam) := by
  have l0 : (0 : ℝ) ≤ lam := Nat.cast_nonneg _
  refine ⟨by change 0 < η; linarith, j0, by linarith, by change 14 * η + J + 2 * η ≤ J + 16 * η; linarith, by change (2 : ℝ) ≤ lam + 14; linarith, by change (lam : ℝ) + 14 + 2 ≤ lam + 14 * η + 16; linarith, ?_⟩
  change (lam : ℝ) + 14 ≤ n / 1048576
  change 1048576 * ((lam : ℝ) + 73) ≤ n at hn
  rw [le_div_iff₀ (by norm_num)]; linarith

/-- the relations that the proved parts ask for, and `K`, `K₁ - J` for the three lines as numbers -/
theorem relations {η : ℝ} (e1 : 1 ≤ η) (lam : ℕ) : 14 * η ≤ η * wideL lam ∧ 8 + 14 * η ≤ lam + 14 * η + 16 ∧ 4 * wideL lam + 8 ≤ farL lam ∧ 73 * 1048576 ≤ farL lam := by
  have l0 : (0 : ℝ) ≤ lam := Nat.cast_nonneg _
  refine ⟨by change 14 * η ≤ η * ((lam : ℝ) + 14); nlinarith [mul_nonneg l0 (by linarith : (0 : ℝ) ≤ η)], by linarith, ?_, ?_⟩
  · change 4 * ((lam : ℝ) + 14) + 8 ≤ 1048576 * ((lam : ℝ) + 73); linarith
  · change (73 : ℝ) * 1048576 ≤ 1048576 * ((lam : ℝ) + 73); linarith

/-! ## 3. The holes, and the circuit for one place `e_0` -/

/-- the states of the walk for the line `ℓ`, for any law `Λ` on top of the law of the line (`lawK`, `lawO`) -/
abbrev LineWalk (ℓ : Gen.Line) (c : Params) (Kf : ℝ) (Λ : Law) := State c (14 * (ℓ.eta : ℝ)) Kf Λ

/-- **What is left for one place `e_0`.**  The premises on the left of the arrows are PROVED for every line; `Λ`: ANY law on top (the conclusion of `circuit_line` speaks only about the model, so an empty law cannot be used: `shut` asks for `D = 0` in phase 7), `z s`: the states of the model that fit `s`, `Tr`: what a unit records. -/
structure Holes (ℓ : Gen.Line) (Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop) (c : Params) (Kf : ℝ) (Λ : Law) (m : Ensemble) (z : LineWalk ℓ c Kf Λ → Set m.St) (h : ℝ)
    (Tr : LineWalk ℓ c Kf Λ → List ℕ → ℕ → Fin 7 → LineWalk ℓ c Kf Λ → Prop) : Prop where
  /-- closing law: the unit carried over (arm, lost cells, nodes within `n`) -/
  unit : UnitQG ℓ c (14 * (ℓ.eta : ℝ)) Kf Q → UnitN c (14 * (ℓ.eta : ℝ)) Kf Λ ℓ Tr
  /-- model: Lemma 5.1, the windows (Lemmas 6.1 to 6.3, repaired `Cut`), the certificate -/
  runs : RunsU c (14 * (ℓ.eta : ℝ)) Kf Λ m z ℓ Tr
  /-- closing law and fitting states -/
  turned : TurnedF (costG ℓ) c (14 * (ℓ.eta : ℝ)) Kf (Fin 7) → TurnR c (14 * (ℓ.eta : ℝ)) Kf Λ m z
  begins : BeginsF (costG ℓ) c (14 * (ℓ.eta : ℝ)) Kf (Fin 7) → BeginR c (14 * (ℓ.eta : ℝ)) Kf Λ m z
  fails : FailsF (costG ℓ) c (14 * (ℓ.eta : ℝ)) Kf (Fin 7) → FailR c (14 * (ℓ.eta : ℝ)) Kf Λ m z
  /-- `LastK` with the fitting states -/
  last : LastR c (14 * (ℓ.eta : ℝ)) Kf Λ m z
  /-- `CloseK` with real coins -/
  close : CloseR c (14 * (ℓ.eta : ℝ)) Kf Λ m z
  /-- model: `D ≤ h₁` while the lost cells are away from `e_0` (Lemma 4.3 (iii)) -/
  osc : ∀ s, ∀ u ∈ z s, m.Osc u h
  /-- model: `D = 0` if a circuit surrounds `e_0` and all lost cells are outside -/
  shut : ∀ s : LineWalk ℓ c Kf Λ, s.ph = 7 → ∀ u ∈ z s, m.Osc u 0

/-- **The assembled theorem, for a general line and one place `e_0` of depth `n`.**  Hypotheses: `hb` (the trees of the line), `hL` (Lemmas 7.3, 7.4 with the lost cells `Q`), `X` (the holes).  Everything else is proved. -/
theorem circuit_line {ℓ : Gen.Line} (Fl : ℓ.Full) (U : ℓ.Upper) (Ab : ℓ.Above) (Nu : ℓ.Num) {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop} (hb : Gen.BeginningsK ℓ) (hL : LegalisesG ℓ Q) :
    ∃ J₀ J₁ : ℕ, ∀ J : ℝ, (J₁ : ℝ) ≤ J → ∃ δ c₂ : ℝ, 0 < δ ∧ 0 < c₂ ∧ ∃ lam₀ : ℕ, ∀ lam, lam₀ ≤ lam → ∀ ps pc : ℝ, 0 < ps → ps < 1 → 0 < pc → pc ≤ 1 → ∃ C κ : ℝ, 0 < κ ∧ ∀ n : ℝ, farL lam ≤ n →
      ∀ (Λ : Law) (m : Ensemble) (z : LineWalk ℓ (cst ℓ.eta J J₀ δ c₂ lam ps pc n) (wideL lam) Λ → Set m.St) (h : ℝ) (Tr), 0 ≤ h → Holes ℓ Q (cst ℓ.eta J J₀ δ c₂ lam ps pc n) (wideL lam) Λ m z h Tr →
        ∀ s : LineWalk ℓ (cst ℓ.eta J J₀ δ c₂ lam ps pc n) (wideL lam) Λ, s.start → s.ph = 0 → n / 1024 ≤ av 0 (s.B.Γ.p s.B.a) → av 0 (s.B.Γ.p s.B.a) ≤ n / 440 → ∀ u ∈ z s, m.Osc u (h * (C * Real.exp (-(κ * n)))) := by
  have P := fareG Fl U Ab
  obtain ⟨J₀, J₁, hU⟩ := unit_state_coinG Fl Nu P hb hL
  have e1 : (1 : ℝ) ≤ ℓ.eta := by exact_mod_cast Fl.pos
  refine ⟨J₀, J₁, fun J hJ => ?_⟩
  have j0 : 0 ≤ J := (Nat.cast_nonneg (α := ℝ) J₁).trans hJ
  have j1 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  obtain ⟨δ, c₂, d1, d2, lam₀, H⟩ := circuit_real (ι := Fin 7) (q := 800) (J := J) (p₀ := 1 / 10 ^ 24) (η := ℓ.eta) (K₁ := J + 16 * ℓ.eta) (K₃ := J₀) (K₀ := 14 * ℓ.eta) (K := 14 * ℓ.eta) (by norm_num) j0 (by norm_num) (by norm_num) (by linarith) j1
    (by linarith) (by linarith) (by linarith)
  refine ⟨δ, c₂, d1, d2, max lam₀ 3, fun lam hl ps pc p1 p2 p3 p4 => ?_⟩
  have l0 : (0 : ℝ) ≤ lam := Nat.cast_nonneg _
  obtain ⟨C, κ, k1, k2⟩ := H lam (le_trans (le_max_left _ _) hl) ps (lam + 14 * ℓ.eta + 16) pc (lam + 14) p1 (by linarith) (by linarith) p3 p4
  refine ⟨C, κ, k1, fun n hn Λ m z h Tr h0 X s st p0 b1 b2 u hu => ?_⟩
  have Rm : Room (cst ℓ.eta J J₀ δ c₂ lam ps pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) := room_cst e1 j0 hn
  obtain ⟨r1, r2, r3, r4⟩ := relations e1 lam
  have n0 : 0 ≤ n := by linarith
  have h1 : UnitQG ℓ (cst ℓ.eta J J₀ δ c₂ lam ps pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) Q :=
    hU _ _ _ Rm rfl le_rfl (by change (0 : ℝ) ≤ lam + 14 * ℓ.eta + 16; linarith) (by change (J₀ : ℝ) ≤ J + (J + 16 * ℓ.eta) + J₀; linarith) hJ le_rfl le_rfl (r4.trans hn)
  have h2 := turned_f P Rm rfl le_rfl j1 r1 r2 (Fin 7)
  have h4 := begins_all P Rm rfl le_rfl le_rfl (le_trans (le_max_right _ _) hl) (by change (lam : ℝ) ≤ lam + 14; linarith) (r3.trans hn) p1.le p2.le
  have F := stepsFit_of (unitR_of Fl Nu (X.unit h1) X.runs) (X.turned h2) X.last (X.begins h4) (X.fails fails_f) X.close X.osc X.shut
  exact k2 n n0 Λ.tidy m (fun s => z s.forget) h h0 F.real (s.lift fun _ => p0) st b1 b2 u hu

/-! ## 4. (LT) of the text, and the three lines -/

/-- **(LT) of the text**: `P`: all pairs (parallelogram `B`, place `e_0 = k_i`), `dep` the depth, `val p` the values `r_i(x)` for all labels `x` of the right parity -/
def LogRatios {P : Type*} (dep : P → ℝ) (val : P → Set ℝ) : Prop := ∃ C κ : ℝ, 0 < κ ∧ ∀ p, ∀ a ∈ val p, ∀ b ∈ val p, |Real.log a - Real.log b| ≤ C * Real.exp (-(κ * dep p))

theorem log_close {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) : |Real.log x - Real.log y| ≤ |x - y| / a := by
  have key : ∀ u v : ℝ, a ≤ u → a ≤ v → Real.log u - Real.log v ≤ |u - v| / a := fun u v hu hv => by
    have u0 := ha.trans_le hu
    have v0 := ha.trans_le hv
    have t := Real.log_le_sub_one_of_pos (div_pos u0 v0)
    rw [Real.log_div u0.ne' v0.ne'] at t
    have e : u / v - 1 = (u - v) / v := by rw [sub_div, div_self v0.ne']
    rw [e] at t
    exact t.trans ((div_le_div_of_nonneg_right (le_abs_self _) v0.le).trans (div_le_div_of_nonneg_left (abs_nonneg _) ha hv))
  have h1 := key x y hx hy
  have h2 := key y x hy hx
  rw [abs_sub_comm y x] at h2
  rw [abs_le]; constructor <;> linarith

/-- **What the open parts have to give for a line, for all places at once**: lost cells `Q` with Lemmas 7.3, 7.4; `J'`, `lam₁`, `N₁`: from there on; `ps`, `pc`: chances of a beginning and of a closing; for every place a model, `K'`, the fitting states, the holes, and a START that fits -/
def Fills (ℓ : Gen.Line) {P : Type*} (dep : P → ℝ) (val : P → Set ℝ) (h : ℝ) : Prop := ∃ Q, LegalisesG ℓ Q ∧ ∃ J' : ℝ, ∀ (J : ℝ) (J₀ : ℕ) (δ c₂ : ℝ), J' ≤ J → 0 < δ → 0 < c₂ → ∃ lam₁ : ℕ, ∀ lam, lam₁ ≤ lam →
  ∃ ps pc N₁ : ℝ, 0 < ps ∧ ps < 1 ∧ 0 < pc ∧ pc ≤ 1 ∧ ∀ p, N₁ ≤ dep p → ∃ (Λ : Law) (m : Ensemble) (z : LineWalk ℓ (cst ℓ.eta J J₀ δ c₂ lam ps pc (dep p)) (wideL lam) Λ → Set m.St) (Tr : _),
    Holes ℓ Q (cst ℓ.eta J J₀ δ c₂ lam ps pc (dep p)) (wideL lam) Λ m z h Tr ∧
    ∃ s : LineWalk ℓ (cst ℓ.eta J J₀ δ c₂ lam ps pc (dep p)) (wideL lam) Λ, s.start ∧ s.ph = 0 ∧ dep p / 1024 ≤ av 0 (s.B.Γ.p s.B.a) ∧ av 0 (s.B.Γ.p s.B.a) ≤ dep p / 440 ∧ ∃ u ∈ z s, val p ⊆ m.R u

/-- **(LT) for a line**; `a₀ = r / 2` (Lemma 4.3 (ii)), `h = h₁` (Lemma 4.3 (iii)) -/
theorem ratios_of_fills {ℓ : Gen.Line} (Fl : ℓ.Full) (U : ℓ.Upper) (Ab : ℓ.Above) (Nu : ℓ.Num) {P : Type*} {dep : P → ℝ} {val : P → Set ℝ} {h a₀ : ℝ} (h0 : 0 ≤ h) (ha : 0 < a₀) (lo : ∀ p, ∀ a ∈ val p, a₀ ≤ a)
    (small : ∀ p, ∀ a ∈ val p, ∀ b ∈ val p, |a - b| ≤ h) (hb : Gen.BeginningsK ℓ) (F : Fills ℓ dep val h) : LogRatios dep val := by
  obtain ⟨Q, hL, J', F⟩ := F
  obtain ⟨J₀, J₁, H⟩ := circuit_line Fl U Ab Nu hb hL
  obtain ⟨δ, c₂, d1, d2, lam₀, H⟩ := H (max J₁ J') (le_max_left _ _)
  obtain ⟨lam₁, F⟩ := F (max J₁ J') J₀ δ c₂ (le_max_right _ _) d1 d2
  obtain ⟨ps, pc, N₁, p1, p2, p3, p4, F⟩ := F (max lam₀ lam₁) (le_max_right _ _)
  obtain ⟨C, κ, k1, H⟩ := H (max lam₀ lam₁) (le_max_left _ _) ps pc p1 p2 p3 p4
  obtain ⟨N, hN⟩ : ∃ N, N = max (farL (max lam₀ lam₁)) N₁ := ⟨_, rfl⟩
  refine ⟨h * (|C| + Real.exp (κ * N)) / a₀, κ, k1, fun p a pa b pb => ?_⟩
  refine (log_close ha (lo p a pa) (lo p b pb)).trans ?_
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ ha.le
  have E := Real.exp_pos (-(κ * dep p))
  have E' := Real.exp_pos (κ * N)
  have c0 := abs_nonneg C
  rw [mul_assoc]
  rcases le_or_gt N (dep p) with big | sm
  · rw [hN] at big
    obtain ⟨Λ, m, z, Tr, X, s, s1, s2, s3, s4, u, hu, sub⟩ := F p ((le_max_right _ _).trans big)
    have := H (dep p) ((le_max_left _ _).trans big) Λ m z h Tr h0 X s s1 s2 s3 s4 u hu a (sub pa) b (sub pb)
    exact this.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by have := le_abs_self C; linarith) E.le) h0)
  · have o : 1 ≤ Real.exp (κ * N) * Real.exp (-(κ * dep p)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by have := mul_lt_mul_of_pos_left sm k1; linarith)
    refine (small p a pa b pb).trans ?_
    have t : h * 1 ≤ h * ((|C| + Real.exp (κ * N)) * Real.exp (-(κ * dep p))) := mul_le_mul_of_nonneg_left (by rw [add_mul]; linarith [mul_nonneg c0 E.le]) h0
    rw [mul_one] at t; exact t

/-- the seven numbers of the certificate: `t j` is the larger one of `f(T_j)`, `f(W_j)`, and `s = f(S)` -/
structure Seven where
  (t₀ t₁ t₂ s : ℝ)

/-- the lines A, B, C of (needed) -/
def Seven.A (v : Seven) : Prop := v.t₀ ≤ 0.0140 ∧ v.t₁ ≤ 0.0220 ∧ v.t₂ ≤ 0.0300 ∧ v.s ≤ 0.0434
def Seven.B (v : Seven) : Prop := v.t₀ ≤ 0.0140 ∧ v.t₁ ≤ 0.0220 ∧ v.t₂ ≤ 0.0300 ∧ v.s ≤ 0.0438
def Seven.C (v : Seven) : Prop := v.t₀ ≤ 0.0111 ∧ v.t₁ ≤ 0.0220 ∧ v.t₂ ≤ 0.0295 ∧ v.s ≤ 0.0440

/-- **The statement that the theorem of the plain-half certificate needs** (Proposition "circuit" with (P), = (LT)): if the seven numbers lie below the limits of ONE of the three lines, the logarithms of the ratios differ by at most
`C exp (-κ depth)`.  Open:  -/
theorem plain_half (v : Seven) {P : Type*} {dep : P → ℝ} {val : P → Set ℝ} {h a₀ : ℝ} (h0 : 0 ≤ h) (ha : 0 < a₀) (lo : ∀ p, ∀ a ∈ val p, a₀ ≤ a) (small : ∀ p, ∀ a ∈ val p, ∀ b ∈ val p, |a - b| ≤ h)
    (tA : KagomeFront.BeginningsK) (tB : Gen.BeginningsK Gen.lineB) (tC : Gen.BeginningsK Gen.lineC) (A : v.A → Fills Gen.lA dep val h) (B : v.B → Fills Gen.lineB dep val h) (C : v.C → Fills Gen.lineC dep val h)
    (need : v.A ∨ v.B ∨ v.C) : LogRatios dep val := by
  rcases need with n | n | n
  · exact ratios_of_fills Gen.fulllA Gen.upperlA aboveA numA h0 ha lo small (Gen.beginningsK_lA.2 tA) (A n)
  · exact ratios_of_fills Gen.fullB Gen.upperB aboveB numB h0 ha lo small tB (B n)
  · exact ratios_of_fills Gen.fullC Gen.upperC aboveC numC h0 ha lo small tC (C n)

end KagomeFront

#print axioms KagomeFront.Rule.closes_met
#print axioms KagomeFront.stepsFit_of
#print axioms KagomeFront.begins_all
#print axioms KagomeFront.circuit_line
#print axioms KagomeFront.plain_half
