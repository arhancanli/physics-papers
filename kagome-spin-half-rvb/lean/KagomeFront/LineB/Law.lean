/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.TurnedLaw

/-! # Section 9 with the cost of a plan as a parameter

`Fare f η`: the three facts about the costs that Section 9 uses.  `lawF f n`: the law of the walk.  `UnitF`, `TurnedF`, `LastF`, `BeginsF`, `FailsF`, `CloseF`: the statements about ONE step; `steps_of_leftF`: together they
give `Steps`.  Line A is the instance `costA`, `616177` BY DEFINITION (`rfl`).  Who proves one of these statements uses the costs only through `Fare.real_ge`, `Fare.real_le`, `Fare.real_last`: then it holds for A, B and C.
 -/

namespace KagomeFront

open Pic Cost

/-- **What Section 9 uses of the costs of the plans**: `f l T N` is the cost of the plan with the rays `l` whose present ray has the class `(T, N)`, `η` the price of one edge.  Nothing else about a line of the paper is needed. -/
structure Fare (f : List ℕ → ℕ → ℕ → ℕ) (η : ℕ) : Prop where
  pos : 0 < η
  ge : ∀ (l : List ℕ) (T N : ℕ), T = 0 ∨ T = 1 → (∀ q ∈ l.tail, 2 ≤ q) → η * l.sum ≤ f l T N + 14 * η
  le : ∀ (l : List ℕ) (T N : ℕ), T = 0 ∨ T = 1 → N ≤ 3 → f l T N ≤ η * l.sum + 6 * η * l.length

/-- the cost of line A -/
abbrev costA : List ℕ → ℕ → ℕ → ℕ := fun l T N => oldCost ⟨true, l, 0⟩ T N

theorem fareA : Fare costA 616177 := ⟨by norm_num, fun l _ _ h h2 => old_ge ⟨true, l, 0⟩ h h2, fun _ _ N h _ => old_le (by omega) N⟩

namespace Fare

variable {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ} {B : Board} {l : List ℕ} {T N : ℕ}

theorem edges (S : B.Sound l T N) : ((l.sum : ℕ) : ℝ) = (B.n : ℝ) - B.o := by
  have ln := S.rays.1
  rw [dirs_sum] at ln
  rw [ln, Nat.cast_sub B.o_lt.le]

theorem nonneg (_ : Fare f η) : (0 : ℝ) ≤ η := Nat.cast_nonneg _

/-- a plan costs at least `η` for every edge, up to `14 η` -/
theorem real_ge (P : Fare f η) (S : B.Sound l T N) : (η : ℝ) * ((B.n : ℝ) - B.o) ≤ (f l T N : ℕ) + 14 * η := by
  rw [← edges S]; exact_mod_cast P.ge l T N S.kind.small.1 S.pos'

/-- a plan costs at most `η` for every edge and `6 η` for every ray -/
theorem real_le (P : Fare f η) (S : B.Sound l T N) : ((f l T N : ℕ) : ℝ) ≤ η * ((B.n : ℝ) - B.o) + 6 * η * l.length := by
  rw [← edges S]; exact_mod_cast P.le l T N S.kind.small.1 S.kind.small.2

/-- a plan whose edges have the final direction, but for the first one, costs at most `η` for every edge, up to `14 η` -/
theorem real_last (P : Fare f η) (S : B.Sound l T N) (h : ∀ k, B.o + 1 ≤ k → k < B.n → B.Γ.D k = B.g) : ((f l T N : ℕ) : ℝ) ≤ η * ((B.n : ℝ) - B.o) + 14 * η := by
  have a := P.real_le S
  have b : ((l.length : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Board.two_rays S.rays S.pos h
  have c := mul_le_mul_of_nonneg_left b (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) P.nonneg)
  have := P.nonneg
  linarith

/-- the chain has at least 34 edges if the plan is cheap -/
theorem chain34 (P : Fare f η) {J : ℕ} (S : B.Sound l T N) (hJ : 64 * η ≤ J) (cheap : ((f l T N + J : ℕ) : ℤ) ≤ η * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a))) : B.a + 34 ≤ B.o := by
  have ao := B.a_le
  have on := B.o_lt
  have e0 : (0 : ℤ) < η := by exact_mod_cast P.pos
  have s1 : (η : ℤ) * (l.sum : ℕ) ≤ (f l T N : ℕ) + 14 * η := by exact_mod_cast P.ge l T N S.kind.small.1 S.pos'
  have s2 : (64 : ℤ) * η ≤ J := by exact_mod_cast hJ
  have s : ((l.sum : ℕ) : ℤ) + 50 ≤ advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a) := by
    refine le_of_mul_le_mul_left ?_ e0
    push_cast at cheap; linarith
  have num := S.rays.1
  rw [dirs_sum] at num
  have lp := (B.Γ.lip B.g B.o (B.n - B.o) (by omega)).2
  have lq := (B.Γ.lip B.g B.a (B.o - B.a) (by omega)).2
  rw [show B.o + (B.n - B.o) = B.n by omega] at lp
  rw [show B.a + (B.o - B.a) = B.o by omega] at lq
  omega

end Fare

/-- **The law of the walk for every line**: `lawS` with the cost `f` in place of the cost of line A -/
def lawF (f : List ℕ → ℕ → ℕ → ℕ) (n : ℝ) : Law where
  Mark := Unit
  legal ph _ start late turn V B tag _ := (start ∨ ph = 0 → ∀ j, |av j (B.Γ.p B.a)| ≤ n / 4) ∧ (¬ start → ph ≤ 6 → B.Tagged tag ∧ B.Base ph ∧ B.Small n ∧ (turn ↔ late ∧ ph ≤ 5 ∧ B.Ready) ∧
    ∃ (l : List ℕ) (T N : ℕ), B.Sound l T N ∧ V = (f l T N : ℕ))

theorem lawF_A (n : ℝ) : lawF costA n = lawS n := rfl

/-- a start state at every place `A` of `K'` -/
theorem lawF_start {f : List ℕ → ℕ → ℕ → ℕ} {c : Params} {K Kf : ℝ} {i i' : ℕ} (hi : |(i : ℝ) - i'| ≤ c.K₂) (hs : ∀ j, |av j ((i' : ℤ), -(i : ℤ) - i')| ≤ c.n / 4) : ∃ t : State c K Kf (lawF f c.n), t.start ∧ t.ph = 0 ∧ t.B.Γ.p t.B.a = ((i' : ℤ), -(i : ℤ) - i') := by
  obtain ⟨B', e, H⟩ := start_state (K := K) (Kf := Kf) (Λ := (lawF f c.n)) hi
  obtain ⟨t, t1, t2, t3⟩ := H 0 () ⟨fun _ j => by rw [e]; exact hs j, fun h => absurd trivial h⟩
  exact ⟨t, t1, t2, by rw [t3]; exact e⟩

section

variable (f : List ℕ → ℕ → ℕ → ℕ) (c : Params) (K Kf : ℝ) (ι : Type) [Fintype ι]

/-- step (b); from `turned_move` (start at the last corner), `turned_rear` (at the node before the front), `Board.Turn.fine`, `under_tips0`, `under_tips3` and the cost of the new last ray -/
def TurnedF : Prop := ∀ (C : Coins (State c K Kf (lawF f c.n)) ι) (s : State c K Kf (lawF f c.n)), s.ph ≤ 4 → ¬ s.start → ¬ (ruleOf C).failed c s → s.turn → (ruleOf C).safe c s → Round s → (ruleOf C).Sector c s → Due s →
  ∃ D : Coins (State c K Kf (lawF f c.n)) ι, ∀ i, TurnMove s (D.next s i)

/-- step (f); from `last_move` and `Board.cut` -/
def LastF : Prop := ∀ (C : Coins (State c K Kf (lawF f c.n)) ι) (s : State c K Kf (lawF f c.n)), s.ph = 5 → ¬ s.start → s.turn → (ruleOf C).safe c s → Round s → (ruleOf C).Sector c s → Due s →
  ∃ D : Coins (State c K Kf (lawF f c.n)) ι, ∀ i, LastMove s (D.next s i)

/-- step (a), a try begins in phase 0 (a start in another phase is excluded by `Law.tidy`); from `fresh_state` -/
def BeginsF : Prop := ∀ (C : Coins (State c K Kf (lawF f c.n)) ι) (s : State c K Kf (lawF f c.n)), s.start → s.ph = 0 → ∃ D : Coins (State c K Kf (lawF f c.n)) ι, c.ps ≤ (ruleOf D).chance (fun t => ¬ t.start) s ∧
  ∀ i, (ruleOf D).Fresh c s (D.next s i) ∨ ((D.next s i).start ∧ av 0 (s.B.Γ.p s.B.a) - c.K₂ ≤ av 0 ((D.next s i).B.Γ.p (D.next s i).B.a) ∧ av 0 ((D.next s i).B.Γ.p (D.next s i).B.a) ≤ av 0 (s.B.Γ.p s.B.a))

/-- step (a), after a failed try; from `lawS_start` -/
def FailsF : Prop := ∀ (C : Coins (State c K Kf (lawF f c.n)) ι) (s : State c K Kf (lawF f c.n)), (ruleOf C).failed c s → ∃ D : Coins (State c K Kf (lawF f c.n)) ι, ∀ i, (D.next s i).start ∧
  av 0 (s.B.Γ.p s.B.a) - c.K₂ * (s.clock + 1) ≤ av 0 ((D.next s i).B.Γ.p (D.next s i).B.a) ∧ av 0 ((D.next s i).B.Γ.p (D.next s i).B.a) ≤ av 0 (s.B.Γ.p s.B.a)

/-- steps (d), (e), (f): a unit that does not touch `K'`, or one that closes the circuit with a chance of at least `pc` (Lemma 9.2) -/
def CloseF : Prop := ∀ (C : Coins (State c K Kf (lawF f c.n)) ι) (s : State c K Kf (lawF f c.n)), s.ph = 6 → ¬ s.start → (ruleOf C).safe c s → Round s → ∃ D : Coins (State c K Kf (lawF f c.n)) ι,
  ((ruleOf D).Fall c s ∧ ∀ i, UnitMove s (D.next s i)) ∨ ((∀ i, (D.next s i).V - s.V ≤ c.J ∧ ((D.next s i).ph = 7 ∨ UnitMove s (D.next s i))) ∧ c.pc ≤ (ruleOf D).chance (fun t => t.ph = 7) s)

end

/-- (8.1) and the raise, for one step -/
def UnitF (f : List ℕ → ℕ → ℕ → ℕ) (c : Params) (K Kf : ℝ) : Prop := ∀ (C : Coins (State c K Kf (lawF f c.n)) (Fin 7)) (s : State c K Kf (lawF f c.n)), s.ph ≤ 5 → ¬ s.start → ¬ s.turn → (ruleOf C).safe c s → (1 ≤ s.ph → Round s ∧ (ruleOf C).Sector c s) →
  ∃ D : Coins (State c K Kf (lawF f c.n)) (Fin 7), (ruleOf D).Fall c s ∧ (∀ i, UnitMove s (D.next s i)) ∧ (s.late → (ruleOf D).Two c.p₀ State.turn (fun t => t.B.Half) s)

/-- **`UnitF` and five statements about one step give `Steps`**, for every line. -/
theorem steps_of_leftF {f : List ℕ → ℕ → ℕ → ℕ} {c : Params} {K Kf : ℝ} (C₀ : Coins (State c K Kf (lawF f c.n)) (Fin 7)) (h1 : UnitF f c K Kf) (h2 : TurnedF f c K Kf (Fin 7)) (h3 : LastF f c K Kf (Fin 7)) (h4 : BeginsF f c K Kf (Fin 7))
    (h5 : FailsF f c K Kf (Fin 7)) (h6 : CloseF f c K Kf (Fin 7)) : ∀ s : State c K Kf (lawF f c.n), (s.start → s.ph = 0) → ∃ D : Coins (State c K Kf (lawF f c.n)) (Fin 7), At D s := by
  classical
  intro s tidy
  let St : Coins (State c K Kf (lawF f c.n)) (Fin 7) := { C₀ with next := fun t _ => t }
  by_cases st : s.start
  · have b1 := tidy st
    obtain ⟨D, b2, b3⟩ := h4 C₀ s st b1
    exact ⟨D, fun h => absurd st h, fun _ => ⟨b1, b2, b3⟩, fun h => absurd st h.2.1, fun _ h => absurd st h, fun _ h => absurd st h, fun _ h => absurd st h, fun _ h => absurd st h⟩
  by_cases fa : (ruleOf C₀).failed c s
  · have p0 : s.ph = 0 := fa.1
    obtain ⟨D, hD⟩ := h5 C₀ s fa
    exact ⟨D, fun _ h => absurd fa h, fun h => absurd h st, fun _ => hD, fun _ _ h => absurd fa h, fun _ _ h => absurd fa h, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  by_cases p6 : s.ph = 6
  · by_cases ok : (ruleOf C₀).safe c s ∧ Round s
    · obtain ⟨D, hD⟩ := h6 C₀ s p6 st ok.1 ok.2
      refine ⟨D, fun _ _ i => ?_, fun h => absurd h st, fun h => absurd h fa, fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ _ _ _ _ _ => hD⟩
      rcases hD with ⟨-, u⟩ | ⟨u, -⟩
      · exact Or.inr (Or.inl (u i))
      · rcases (u i).2 with q | q
        · exact Or.inr (Or.inr (Or.inr (Or.inr q)))
        · exact Or.inr (Or.inl q)
    · exact ⟨St, fun _ _ _ => Or.inl rfl, fun h => absurd h st, fun h => absurd h fa, fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ _ a b _ _ => absurd ⟨a, b⟩ ok⟩
  by_cases tu : s.turn
  · by_cases ok : (ruleOf C₀).safe c s ∧ Round s ∧ (ruleOf C₀).Sector c s ∧ Due s
    · rcases (show s.ph ≤ 4 ∨ s.ph = 5 ∨ 7 ≤ s.ph by omega) with p | p | p
      · obtain ⟨D, hD⟩ := h2 C₀ s p st fa tu ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
        exact ⟨D, fun _ _ i => Or.inr (Or.inr (Or.inl (hD i))), fun h => absurd h st, fun h => absurd h fa, fun _ _ _ h => absurd tu h, fun _ _ _ _ _ _ _ _ => hD, fun h => absurd h (by omega), fun h => absurd h p6⟩
      · obtain ⟨D, hD⟩ := h3 C₀ s p st tu ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
        exact ⟨D, fun _ _ i => Or.inr (Or.inr (Or.inr (Or.inl (hD i)))), fun h => absurd h st, fun h => absurd h fa, fun _ _ _ h => absurd tu h, fun h => absurd h (by omega), fun _ _ _ _ _ _ _ => hD, fun h => absurd h p6⟩
      · exact ⟨St, fun _ _ _ => Or.inl rfl, fun h => absurd h st, fun h => absurd h fa, fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h p6⟩
    · exact ⟨St, fun _ _ _ => Or.inl rfl, fun h => absurd h st, fun h => absurd h fa, fun _ _ _ h => absurd tu h, fun _ _ _ _ a b d e => absurd ⟨a, b, d, e⟩ ok, fun _ _ _ a b d e => absurd ⟨a, b, d, e⟩ ok,
        fun h => absurd h p6⟩
  by_cases ok : s.ph ≤ 5 ∧ (ruleOf C₀).safe c s ∧ (1 ≤ s.ph → Round s ∧ (ruleOf C₀).Sector c s)
  · obtain ⟨D, u1, u2, u3⟩ := h1 C₀ s ok.1 st tu ok.2.1 ok.2.2
    exact ⟨D, fun _ _ i => Or.inr (Or.inl (u2 i)), fun h => absurd h st, fun h => absurd h fa, fun _ _ _ _ _ _ => ⟨u1, u2, u3⟩, fun _ _ _ h => absurd h tu, fun _ _ h => absurd h tu, fun h => absurd h p6⟩
  · exact ⟨St, fun _ _ _ => Or.inl rfl, fun h => absurd h st, fun h => absurd h fa, fun a _ _ _ b d => absurd ⟨a, b, d⟩ ok, fun _ _ _ h => absurd h tu, fun _ _ h => absurd h tu, fun h => absurd h p6⟩

/-! ## Line A is the instance `costA`, by definition -/

section

variable (c : Params) (K Kf : ℝ) (ι : Type) [Fintype ι]

theorem unitF_A : UnitF costA c K Kf = UnitS c K Kf := rfl
theorem turnedF_A : TurnedF costA c K Kf ι = TurnedA c K Kf ι := rfl
theorem lastF_A : LastF costA c K Kf ι = LastA c K Kf ι := rfl
theorem beginsF_A : BeginsF costA c K Kf ι = BeginsA c K Kf ι := rfl
theorem failsF_A : FailsF costA c K Kf ι = FailsA c K Kf ι := rfl
theorem closeF_A : CloseF costA c K Kf ι = CloseA c K Kf ι := rfl

end

end KagomeFront
