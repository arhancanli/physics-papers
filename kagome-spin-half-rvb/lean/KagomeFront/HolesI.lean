/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LawI
import KagomeFront.Escape

/-! # The holes of the assembled theorem for the ONE law `lawI`

`holes_I`: for `lawI` the fields `unit`, `turned`, `begins`, `fails`, `last` of `Holes` hold, for every line.  What is left is named:
* `Keep`: the invariant `I` of the lost points survives a loss, a raise, ... (one statement about one move each);
* `Zok`: the states of the model that fit a state (`z`) go over with the moves without coins; the beginning of a try is a run of the model; `osc`, `shut`;
* `runs` (the steps of a unit are a run of the model) and `close` (Lemma 9.2), unchanged.
`g`: what a move records of the lost points: `id` for the theorem; `fun _ => ∅` (nothing is recorded) for the check that the hypotheses can be satisfied (SaneI.lean). -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Pic Cost

/-- an invariant: phase, memory of the arm, board, lost points -/
abbrev Inv := ℕ → Past → Board → Set (ℤ × ℤ) → Prop

/-- a board on which no edge has been tried: no chain, direction 0, `1 <= x` -/
def Bare (B : Board) : Prop := 1 ≤ (B.Γ.p B.a).1 ∧ B.a = B.o ∧ ∀ k, B.Γ.D k = 0

/-- **THE law** (one for the whole theorem), `lawK` with three more fields: the board of a start is `Bare` (otherwise no state of the model fits all starts); the invariant `I` of the lost points in the phases 0 to 6 of a try; **phase 7 carries its arm**: `mk.past` is then the WHOLE arm from `K'` to `K'`,
and this arm with the piece of `K'` between its ends is the circuit, all lost points outside.  So the states of the model that fit a state of phase 7 are those in which the edges of `mk.past` are cut (`shut_I`). -/
def lawI (c : Params) (K Kf : ℝ) (Λ : Law) (x : ℕ → ℤ) (W : ℤ) (I : Inv) : Law where
  Mark := Mem c K Kf Λ
  legal ph clock start late turn V B tag mk := (lawK c K Kf Λ x W).legal ph clock start late turn V B tag mk ∧ (start → Bare B) ∧ (¬ start → ph ≤ 6 → I ph mk.past B mk.lost) ∧
    (ph = 7 → ∃ (M : ℕ) (q : ℕ → ℤ × ℤ), Surrounds (fineCut (cutBy x mk.past.p mk.past.e)) mk.lost (3 * c.n) M q)

variable {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {w W : ℤ} {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ} {I : Inv} {g : Set (ℤ × ℤ) → Set (ℤ × ℤ)} {ℓ : Gen.Line} {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop}

/-- the state without the invariant -/
def State.toL (s : State c K Kf (lawI c K Kf Λ x W I)) : State c K Kf (lawK c K Kf Λ x W) := State.over s s.late s.turn id s.turn_late s.mark s.legal.1

def State.toI (t : State c K Kf (lawK c K Kf Λ x W)) (h1 : t.start → Bare t.B) (h2 : ¬ t.start → t.ph ≤ 6 → I t.ph t.mark.past t.B t.mark.lost) (h3 : t.ph ≠ 7) : State c K Kf (lawI c K Kf Λ x W I) :=
  State.over t t.late t.turn id t.turn_late t.mark ⟨t.legal, h1, h2, fun h => absurd h h3⟩

/-- the same state with other lost points -/
def State.relabel (t : State c K Kf (lawK c K Kf Λ x W)) (h : t.ph ≠ 7) (L : Set (ℤ × ℤ)) : State c K Kf (lawK c K Kf Λ x W) :=
  State.over t t.late t.turn id t.turn_late ⟨t.mark.low, t.mark.past, L⟩ ⟨t.legal.1, t.legal.2.1, t.legal.2.2.1, t.legal.2.2.2.1, t.legal.2.2.2.2.1, t.legal.2.2.2.2.2.1, fun a => absurd a h⟩

theorem UnitMove.toI {s : State c K Kf (lawI c K Kf Λ x W I)} {t : State c K Kf (lawK c K Kf Λ x W)} (M : UnitMove s.toL t) (h1) (h2) (h3) : UnitMove s (t.toI (I := I) h1 h2 h3) := ⟨M.low, M.ph, M.start, M.clock, M.path, M.tag, M.late, M.late'⟩
theorem TurnMove.toI {s : State c K Kf (lawI c K Kf Λ x W I)} {t : State c K Kf (lawK c K Kf Λ x W)} (M : TurnMove s.toL t) (h1) (h2) (h3) : TurnMove s (t.toI (I := I) h1 h2 h3) := ⟨M.turn, M.low, M.ph, M.start, M.chain, M.far, M.cost, M.late⟩
theorem LastMove.toI {s : State c K Kf (lawI c K Kf Λ x W I)} {t : State c K Kf (lawK c K Kf Λ x W)} (M : LastMove s.toL t) (h1) (h2) (h3) : LastMove s (t.toI (I := I) h1 h2 h3) := ⟨M.turn, M.low, M.ph, M.start, M.a, M.o, M.chain, M.below, M.cost⟩

/-- the state of phase 7 with the board of `s` -/
def State.seven {Λ' : Law} (s : State c K Kf Λ) (p6 : s.ph = 6) (mk : Λ'.Mark) (lg : Λ'.legal 7 s.clock False False False s.V s.B s.tag mk) : State c K Kf Λ' where
  ph := 7
  clock := s.clock
  start := False
  late := False
  turn := False
  V := s.V
  B := s.B
  tag := s.tag
  dir_eq := by rw [s.dir_eq, if_neg (by omega), if_neg (by norm_num)]
  below := fun h => absurd h (by norm_num)
  above := fun _ h => absurd h (by norm_num)
  cost_ge := fun _ h => absurd h (by norm_num)
  cost_last := fun _ h => absurd h (by norm_num)
  late_of := fun h => absurd h (by norm_num)
  turn_late := fun h => h
  tag_le := fun i a b => (s.tag_le i a b).trans (by omega)
  tag_mono := s.tag_mono
  mark := mk
  legal := lg
  fresh := fun h => absurd h (by norm_num)

/-- **a state of phase 7 of the one law** from any arm `P` with `m` edges that is a circuit together with `K'` -/
def State.closedI (s : State c K Kf (lawI c K Kf Λ x W I)) (p6 : s.ph = 6) (P : ℕ → ℤ × ℤ) (m : ℕ) (L : Set (ℤ × ℤ)) (h : ∃ (M : ℕ) (q : ℕ → ℤ × ℤ), Surrounds (fineCut (cutBy x P m)) L (3 * c.n) M q) : State c K Kf (lawI c K Kf Λ x W I) :=
  s.seven p6 (⟨s.mark.low, ⟨m, P, fun _ => 0⟩, L⟩ : Mem c K Kf Λ)
    ⟨⟨fun h => absurd h (by norm_num), fun h => h.elim, fun _ h => absurd h (by norm_num), fun _ h => absurd h (by norm_num), fun _ h => absurd h (by norm_num), fun _ h => absurd h (by norm_num), fun _ => ⟨P, m, h⟩⟩, fun h => h.elim,
      fun _ h => absurd h (by norm_num), fun _ => h⟩

/-- **the field `shut`** from the model (`D0`: a circuit of cut steps with all lost steps outside gives `D = 0`) and from what "fits" means in phase 7 (`fit`: the arm that the state carries and `K'` below `e_0` are cut, every lost cell is recorded) -/
theorem shut_I {m : Ensemble} {z : State c K Kf (lawI c K Kf Λ x W I) → Set m.St} (CutIn : m.St → ℤ × ℤ → ℤ × ℤ → Prop) (LostIn : m.St → Set (ℤ × ℤ)) (D0 : ∀ u n M q, Surrounds (CutIn u) (LostIn u) n M q → m.Osc u 0)
    (fit : ∀ s, s.ph = 7 → ∀ u ∈ z s, (∀ v v', fineCut (cutBy x s.mark.past.p s.mark.past.e) v v' → CutIn u v v') ∧ LostIn u ⊆ s.mark.lost) : ∀ s, s.ph = 7 → ∀ u ∈ z s, m.Osc u 0 :=
  shut_of CutIn LostIn D0 fun s h u hu => by
    obtain ⟨M, q, H⟩ := s.legal.2.2.2 h
    exact ⟨_, _, _, M, q, H, (fit s h u hu).1, (fit s h u hu).2⟩

theorem sameL (s : State c K Kf (lawI c K Kf Λ x W I)) : SameB s s.toL := ⟨rfl, rfl, Iff.rfl, rfl, rfl, rfl⟩

theorem sameI (s : State c K Kf (lawI c K Kf Λ x W I)) (h : s.ph ≤ 6) : SameB s s.mark.low := by
  have q := low_same s.toL h
  exact ⟨q.ph, q.clock, q.start, q.V, q.B, q.tag⟩

/-! ## What is recorded -/

/-- the point that stands for the cell lost at step `i` of a unit (step `i % 3` of the coarse edge number `i / 3` in front of the front): the end of the step that is no coarse node (Circle.lean) -/
def lostPt (B : Board) (i : ℕ) : ℤ × ℤ := third (B.Γ.p (B.o + i / 3)) (B.Γ.p (B.o + i / 3 + 1)) (if i % 3 = 0 then 1 else 2)

/-- the points of all steps of the chain (a try that failed at its beginning) -/
def lostLine (B : Board) : Set (ℤ × ℤ) := {y | ∃ (i : ℕ) (r : ℤ), B.a ≤ i ∧ i < B.o ∧ (r = 1 ∨ r = 2) ∧ y = third (B.Γ.p i) (B.Γ.p (i + 1)) r}

/-- what a unit records of the result `i` -/
def TrI (g : Set (ℤ × ℤ) → Set (ℤ × ℤ)) (Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop) (s : State c K Kf (lawI c K Kf Λ x W I)) (l : List ℕ) (N : ℕ) (i : Fin 7) (t : State c K Kf (lawI c K Kf Λ x W I)) : Prop :=
  t.mark.past = s.mark.past ∧ (i ≠ 6 → t.mark.lost = g (s.mark.lost ∪ {lostPt s.B i}) ∧ ∃ l', t.B.Rays l' ∧ Q s.B l N i t.B l') ∧ (i = 6 → t.mark.lost = g s.mark.lost ∧ ∃ (m : ℕ) (h : s.B.o + m < s.B.n), t.B = s.B.go m h)

/-- **What the invariant has to satisfy, move by move.**  `s`: a state of the law; `t`: the state after the move, legal but for the invariant. -/
structure Keep (c : Params) (K Kf : ℝ) (Λ : Law) (x : ℕ → ℤ) (W : ℤ) (I : Inv) (g : Set (ℤ × ℤ) → Set (ℤ × ℤ)) (Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop) : Prop where
  first : ∀ (s : State c K Kf (lawI c K Kf Λ x W I)) (t : State c K Kf (lawK c K Kf Λ x W)), s.start → s.ph = 0 → t.ph = 0 → ¬ t.start → t.B.Γ.p t.B.a = s.B.Γ.p s.B.a → t.mark.past.e = 0 → t.mark.lost = g s.mark.lost →
    I t.ph t.mark.past t.B t.mark.lost
  ahead : ∀ (s : State c K Kf (lawI c K Kf Λ x W I)) (t : State c K Kf (lawK c K Kf Λ x W)), ¬ s.start → s.ph ≤ 5 → (1 ≤ s.ph → Round s) → UnitMove s.toL t → (∃ (m : ℕ) (h : s.B.o + m < s.B.n), t.B = s.B.go m h) → t.mark.past = s.mark.past →
    t.mark.lost = g s.mark.lost → I t.ph t.mark.past t.B t.mark.lost
  loss : ∀ (s : State c K Kf (lawI c K Kf Λ x W I)) (t : State c K Kf (lawK c K Kf Λ x W)) (l l' : List ℕ) (N i : ℕ), ¬ s.start → s.ph ≤ 5 → (1 ≤ s.ph → Round s) → UnitMove s.toL t → i < 6 → t.B.Rays l' → Q s.B l N i t.B l' →
    t.mark.past = s.mark.past → t.mark.lost = g (s.mark.lost ∪ {lostPt s.B i}) → I t.ph t.mark.past t.B t.mark.lost
  turn : ∀ (s : State c K Kf (lawI c K Kf Λ x W I)) (t : State c K Kf (lawK c K Kf Λ x W)), ¬ s.start → s.ph ≤ 4 → Round s → Due s → TurnMove s.toL t → (∀ i, i ≤ s.mark.past.e → t.mark.past.p i = s.mark.past.p i) →
    t.mark.lost = g s.mark.lost → I t.ph t.mark.past t.B t.mark.lost
  last : ∀ (s : State c K Kf (lawI c K Kf Λ x W I)) (t : State c K Kf (lawK c K Kf Λ x W)), ¬ s.start → s.ph = 5 → LastMove s.toL t → t.mark.past = s.mark.past → (∀ i, t.B.Γ.p i = s.B.Γ.p i) → t.B.n ≤ s.B.n →
    t.mark.lost = g s.mark.lost → I t.ph t.mark.past t.B t.mark.lost

/-- **What the states of the model that fit a state have to satisfy** (`z`), but for the units (`RunsU`) and the closing (`CloseR`).  `pick`: where the next try begins after a failed one, `up`: so many rows higher after a loss at the beginning. -/
structure Zok (c : Params) (K Kf : ℝ) (Λ : Law) (x : ℕ → ℤ) (W : ℤ) (I : Inv) (g : Set (ℤ × ℤ) → Set (ℤ × ℤ)) (m : Ensemble) (z : State c K Kf (lawI c K Kf Λ x W I) → Set m.St) (h : ℝ) (up : ℕ)
    (pick : State c K Kf (lawI c K Kf Λ x W I) → ℕ) : Prop where
  turn : ∀ s t : State c K Kf (lawI c K Kf Λ x W I), s.ph ≤ 4 → s.turn → Round s → TurnMove s t → (∀ i, i ≤ s.mark.past.e → t.mark.past.p i = s.mark.past.p i) → t.mark.lost = g s.mark.lost → z s ⊆ z t
  last : ∀ s t : State c K Kf (lawI c K Kf Λ x W I), Round s → LastMove s t → t.mark.past = s.mark.past → (∀ i, t.B.Γ.p i = s.B.Γ.p i) → t.B.n ≤ s.B.n → t.mark.lost = g s.mark.lost → z s ⊆ z t
  fail : ∀ s t : State c K Kf (lawI c K Kf Λ x W I), (ruleOf (Coins.still _)).failed c s → t.start → t.ph = 0 → t.B.Γ.p t.B.a = kn x (pick s) → t.mark.lost = g s.mark.lost → z s ⊆ z t
  begin_ : ∀ s t t' : State c K Kf (lawI c K Kf Λ x W I), s.start → s.ph = 0 → ¬ s.Low → (ruleOf (Coins.still _)).Fresh c s t → t.B.a + c.lam = t.B.o → (∀ k, t.B.Γ.D k = 0) → t.mark.past.e = 0 → t.mark.lost = g s.mark.lost →
    t'.start → t'.ph = 0 → (∀ a : ℕ, s.B.Γ.p s.B.a = kn x a → 1 ≤ x (a - up) → t'.B.Γ.p t'.B.a = kn x (a - up)) → t'.mark.lost = g (s.mark.lost ∪ lostLine t.B) →
      ∀ u ∈ z s, ∃ ws fs ls v, m.Run u ws fs ls v ∧ (fs.map (fun f => 1 - f)).prod = c.ps ∧ (∀ l ∈ ls, l ∈ z t') ∧ v ∈ z t
  osc : ∀ s : State c K Kf (lawI c K Kf Λ x W I), ∀ u ∈ z s, m.Osc u h
  shut : ∀ s : State c K Kf (lawI c K Kf Λ x W I), s.ph = 7 → ∀ u ∈ z s, m.Osc u 0

/-- where a try may begin after a failed one -/
def PickOk (x : ℕ → ℤ) (pick : State c K Kf (lawI c K Kf Λ x W I) → ℕ) : Prop := ∀ s : State c K Kf (lawI c K Kf Λ x W I), (ruleOf (Coins.still _)).failed c s →
  1 ≤ x (pick s) ∧ (pick s : ℝ) ≤ c.n / 4 ∧ (x (pick s) : ℝ) ≤ av 0 (s.B.Γ.p s.B.a) ∧ av 0 (s.B.Γ.p s.B.a) - c.K₂ * (s.clock + 1) ≤ x (pick s)

/-! ## The five fields -/

theorem chance_eq {S S' ι : Type*} [Fintype ι] (D : Coins S ι) (D' : Coins S' ι) {s : S} {s' : S'} {P : S → Prop} {P' : S' → Prop} (hp : ∀ i, D.p s i = D'.p s' i) (h : ∀ i, D.p s i = 0 ∨ (P (D.next s i) ↔ P' (D'.next s' i))) :
    D.chance P s = D'.chance P' s' := by
  unfold Coins.chance
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hp i]
  rcases h i with e | e
  · rw [e, ite_self, ite_self]
  · by_cases q : P (D.next s i)
    · rw [if_pos q, if_pos (e.1 q)]
    · rw [if_neg q, if_neg (fun r => q (e.2 r))]

/-- always the same next state -/
noncomputable def Coins.to {S : Type*} (t : S) : Coins S (Fin 7) := ⟨fun _ i => if i = 6 then 1 else 0, fun _ _ => t, fun _ i => by split_ifs <;> norm_num, fun _ => by simp⟩

/-- **`unit`** -/
theorem unit_I (Nu : ℓ.Num) (Rm : Room c K Kf) (hm : 2 ≤ c.n / 1048576) (hW : (W : ℝ) + 2 ≤ c.n / 1048576) (hW2 : (W : ℝ) ≤ c.K₂) (Kp : Keep c K Kf (lawF (costG ℓ) c.n) x W I g Q) (hU : UnitQG ℓ c K Kf Q) :
    UnitN c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I) ℓ (TrI g Q) := by
  intro C s h5 ns nt sf RS
  have H := sameI s (by omega)
  obtain ⟨D, u1, u2, u3, l, T, N, S, -, co, q1, m₆, hm₆, q6⟩ := hU (Coins.still _) s.mark.low (by rw [H.ph]; exact h5) (fun h => ns (H.start.1 h)) (lawK_turn s.toL ns h5 nt) (H.safe sf)
    (fun p => ⟨H.round (RS (by rw [← H.ph]; exact p)).1, H.sector (RS (by rw [← H.ph]; exact p)).2⟩)
  have len : (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length ≤ 6 := by rw [← length_probs]; exact (Nu _).2.2
  rw [H.B] at S q1 hm₆
  have q6 : (D.next s.mark.low 6).B = s.B.go m₆ hm₆ := by rw [q6]; congr 1; exact H.B
  have R : 1 ≤ s.ph → Round s := fun p => (RS p).1
  have six : ∃ t : State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I), UnitMove s t ∧ t.V = (D.next s.mark.low 6).V ∧ t.B = (D.next s.mark.low 6).B ∧ (s.ph ≤ 4 → (t.turn ↔ (D.next s.mark.low 6).turn)) ∧ TrI g Q s l N 6 t := by
    obtain ⟨t, M, e1, e2, e3, e4⟩ := unit_K Rm hm hW hW2 s.toL h5 ns nt R (u2 6) (g s.mark.lost)
    have go : ∃ (m : ℕ) (h : s.B.o + m < s.B.n), t.B = s.B.go m h := ⟨m₆, hm₆, e2.trans q6⟩
    have i := Kp.ahead s t ns h5 R M go (by rw [e3]; rfl) (by rw [e3])
    exact ⟨t.toI (fun h => absurd h M.start) (fun _ _ => i) (by have q := M.ph; change t.ph = s.ph at q; omega), M.toI _ _ _, e1, e2, e4, by change t.mark.past = _; rw [e3]; rfl, fun h => absurd rfl h, fun _ => ⟨by change t.mark.lost = _; rw [e3], go⟩⟩
  have all : ∀ i : Fin 7, ∃ t : State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I), UnitMove s t ∧ t.V - s.V ≤ c.J ∧
      (D.p s.mark.low i = 0 ∨ (t.V = (D.next s.mark.low i).V ∧ t.B = (D.next s.mark.low i).B ∧ (s.ph ≤ 4 → (t.turn ↔ (D.next s.mark.low i).turn)))) ∧
      (((i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → TrI g Q s l N i t) := by
    intro i
    by_cases i6 : i = 6
    · subst i6
      obtain ⟨t, M, e1, e2, e3, e4⟩ := six
      exact ⟨t, M, by rw [e1, ← H.V]; exact u1.2.1 6, Or.inr ⟨e1, e2, e3⟩, fun _ => e4⟩
    by_cases il : (i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length
    · obtain ⟨l', r1, r2⟩ := q1 i il
      obtain ⟨t, M, e1, e2, e3, e4⟩ := unit_K Rm hm hW hW2 s.toL h5 ns nt R (u2 i) (g (s.mark.lost ∪ {lostPt s.B i}))
      rw [← e2] at r1 r2
      have j := Kp.loss s t l l' N i ns h5 R M (by omega) r1 r2 (by rw [e3]; rfl) (by rw [e3])
      exact ⟨t.toI (fun h => absurd h M.start) (fun _ _ => j) (by have q := M.ph; change t.ph = s.ph at q; omega), M.toI _ _ _, by change t.V - s.V ≤ _; rw [e1, ← H.V]; exact u1.2.1 i, Or.inr ⟨e1, e2, e4⟩,
        fun _ => ⟨by change t.mark.past = _; rw [e3]; rfl, fun _ => ⟨by change t.mark.lost = _; rw [e3], l', r1, r2⟩, fun h => absurd h i6⟩⟩
    · obtain ⟨t, M, e1, e2, e3, e4⟩ := six
      refine ⟨t, M, by rw [e1, ← H.V]; exact u1.2.1 6, Or.inl ?_, fun h => (h.elim il i6).elim⟩
      rw [co i, coin, if_neg (show ¬ (i : ℕ) = 6 from fun h => i6 (Fin.ext h)), List.getD_eq_default _ _ (by rw [length_probs]; omega)]
      simp
  choose n a1 a2 a3 a4 using all
  let N' : Coins (State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I)) (Fin 7) := ⟨fun _ => D.p s.mark.low, fun _ => n, fun _ => D.p_nonneg _, fun _ => D.p_sum _⟩
  refine ⟨N', ⟨u1.1, a2, ?_⟩, a1, fun sl => ?_, l, T, N, S, co, a4⟩
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) u1.2.2
    change D.p s.mark.low i * ((n i).V - s.V) = D.p s.mark.low i * ((D.next s.mark.low i).V - s.mark.low.V)
    rcases a3 i with e | ⟨e, -⟩
    · rw [e, zero_mul, zero_mul]
    · rw [e, H.V]
  · rcases Nat.lt_or_ge s.ph 5 with p | p
    · have iffs := (s.legal.1.1 (by omega)).2.2.2.2.2.2 (by omega)
      obtain ⟨v1, v2⟩ := u3 (iffs.1.2 sl)
      have tr : ∀ i, D.p s.mark.low i = 0 ∨ ((n i).turn ↔ (D.next s.mark.low i).turn) := fun i => (a3 i).imp id fun q => q.2.2 (by omega)
      have hf : ∀ i, D.p s.mark.low i = 0 ∨ ((n i).turn ∨ (n i).B.Half ↔ (D.next s.mark.low i).turn ∨ (D.next s.mark.low i).B.Half) := fun i => (a3 i).imp id fun q => by rw [q.2.2 (by omega), q.2.1]
      have e : s.mark.low.B.Half ↔ s.B.Half := by rw [H.B]
      have c1 : N'.chance State.turn s = D.chance State.turn s.mark.low := chance_eq N' D (fun _ => rfl) tr
      have c2 : N'.chance (fun t => t.turn ∨ t.B.Half) s = D.chance (fun t => t.turn ∨ t.B.Half) s.mark.low := chance_eq (P := fun t => t.turn ∨ t.B.Half) (P' := fun t => t.turn ∨ t.B.Half) N' D (fun _ => rfl) hf
      exact ⟨fun h => le_trans (v1 (e.2 h)) (le_of_eq c1.symm), fun h => le_trans (v2 (fun q => h (e.1 q))) (le_of_eq c2.symm)⟩
    · exact absurd ((s.legal.1.2.2.2.2.1 ns (by omega)).1.2 sl) nt

/-- **`turned`** -/
theorem turn_I (Rm : Room c K Kf) (hm : 2 ≤ c.n / 1048576) (hW : (W : ℝ) + 2 ≤ c.n / 1048576) (hW2 : (W : ℝ) ≤ c.K₂) (Kp : Keep c K Kf (lawF f c.n) x W I g Q) {m : Ensemble} {z : State c K Kf (lawI c K Kf (lawF f c.n) x W I) → Set m.St} {h : ℝ} {up : ℕ} {pick}
    (Z : Zok c K Kf (lawF f c.n) x W I g m z h up pick) (hT : TurnedF f c K Kf (Fin 7)) : TurnR c K Kf (lawI c K Kf (lawF f c.n) x W I) m z := by
  intro C s p4 ns nf tu sf R S d
  have H := sameI s (by omega)
  have iffs := (s.legal.1.1 (by omega)).2.2.2.2.2.2 (by omega)
  obtain ⟨D, hD⟩ := hT (Coins.still _) s.mark.low (by rw [H.ph]; exact p4) (fun h => ns (H.start.1 h)) (fun h => nf (H.symm.failed h)) (iffs.2.2 tu) (H.safe sf) (H.round R) (H.sector S) (H.due d)
  obtain ⟨t, M, -, -, e3, e4⟩ := turned_K Rm hm hW hW2 s.toL p4 ns tu R (hD 0) (g s.mark.lost)
  have i := Kp.turn s t ns p4 R d M e4 e3
  have h1 : t.start → Bare t.B := fun h => absurd h M.start
  have h7 : t.ph ≠ 7 := by have q := M.ph; change t.ph = s.ph + 1 at q; omega
  have M' := M.toI (I := I) h1 (fun _ _ => i) h7
  exact ⟨Coins.to (t.toI (I := I) h1 (fun _ _ => i) h7), fun _ => ⟨M', Z.turn s _ p4 tu R M' e4 e3⟩⟩

/-- **`last`** -/
theorem last_I (Rm : Room c K Kf) (P : Fare f η) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (k : KLine x w) (hW : w + 6 ≤ W) (w2 : 27 + (w : ℝ) ≤ c.K₂) (b1 : K / c.η + 1 ≤ c.n / 1048576) (b2 : 9 + c.K₂ + w ≤ c.n / 4) (Kp : Keep c K Kf (lawF f c.n) x W I g Q)
    {m : Ensemble} {z : State c K Kf (lawI c K Kf (lawF f c.n) x W I) → Set m.St} {h : ℝ} {up : ℕ} {pick} (Z : Zok c K Kf (lawF f c.n) x W I g m z h up pick) : LastR c K Kf (lawI c K Kf (lawF f c.n) x W I) m z := by
  intro C s p5 ns tn sf R S d
  obtain ⟨t, M, e1, e2, -, -, e5, e6, -⟩ := lastK_state (C := Coins.still _) Rm P hη hK k hW w2 b1 b2 s.toL p5 ns tn ((sameL s).safe sf) ((sameL s).sector S) d
  have M' : LastMove s.toL (t.relabel (by rw [M.ph]; norm_num) (g s.mark.lost)) := ⟨M.turn, M.low, M.ph, M.start, M.a, M.o, M.chain, M.below, M.cost⟩
  have i := Kp.last s _ ns p5 M' e1 e5 e6 rfl
  have h1 : (t.relabel (by rw [M.ph]; norm_num) (g s.mark.lost)).start → Bare (t.relabel (by rw [M.ph]; norm_num) (g s.mark.lost)).B := fun h => absurd h M.start
  have h7 : (t.relabel (by rw [M.ph]; norm_num) (g s.mark.lost)).ph ≠ 7 := by change t.ph ≠ 7; rw [M.ph]; norm_num
  have M2 := M'.toI (I := I) h1 (fun _ _ => i) h7
  exact ⟨Coins.to ((t.relabel (by rw [M.ph]; norm_num) (g s.mark.lost)).toI (I := I) h1 (fun _ _ => i) h7), fun _ => ⟨M2, Z.last s _ R M2 e1 e5 e6 rfl⟩⟩

theorem av0_kn (x : ℕ → ℤ) (a : ℕ) : av 0 (kn x a) = x a := by unfold av; norm_num [advance, adv, kn]

/-- **`begins`** -/
theorem begin_I (P : Fare f η) (Rm : Room c K Kf) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (hK₀ : 14 * (η : ℝ) ≤ c.K₀) (l3 : 3 ≤ c.lam) (lf : (c.lam : ℝ) ≤ Kf) (hn : 4 * Kf + 8 ≤ c.n) (ps0 : 0 < c.ps) (ps1 : c.ps < 1) (k : KLine x w) (wK : (w : ℝ) ≤ c.K₂)
    (Kp : Keep c K Kf (lawF f c.n) x W I g Q) {m : Ensemble} {z : State c K Kf (lawI c K Kf (lawF f c.n) x W I) → Set m.St} {h : ℝ} {up : ℕ} (hup : (up : ℝ) ≤ c.K₂) {pick}
    (Z : Zok c K Kf (lawF f c.n) x W I g m z h up pick) : BeginR c K Kf (lawI c K Kf (lawF f c.n) x W I) m z := by
  intro C s st p0
  have H := sameI s (by omega)
  have K2 : 0 ≤ c.K₂ := by have := Rm.K₂; have := Rm.Kf2; linarith
  have n6 : 6 ≤ c.n := by have := Rm.Kf2; linarith
  obtain ⟨_, _, t, t', D, -, q1, -, -, r1, r2, r3, r4, r5, F, r6, -⟩ := begins_f P Rm hη hK hK₀ l3 lf hn ps0.le ps1.le (up := 0) (by push_cast; exact K2) (Coins.still _) s.mark.low (H.start.2 st) (H.ph.trans p0)
  obtain ⟨a, a1, ea⟩ := s.legal.1.2.1 st
  have xa : 1 ≤ x a := by have := (s.legal.2.1 st).1; rw [ea] at this; exact this
  have eb : t.B.Γ.p t.B.a = kn x a := (show t.B.Γ.p t.B.a = s.mark.low.B.Γ.p s.mark.low.B.a from F.base).trans (by rw [H.B]; exact ea)
  have sz : ∀ j, |av j (kn x a)| ≤ c.n / 4 := fun j => by have := s.mark.low.legal.1 (Or.inl (H.start.2 st)) j; rw [H.B, ea] at this; exact this
  have an : (a : ℝ) ≤ c.n / 4 := by
    have := (abs_le.1 (sz 5)).2
    unfold av at this; rw [adv5] at this
    change ((-(-(a : ℤ)) : ℤ) : ℝ) ≤ _ at this
    rw [neg_neg] at this; exact_mod_cast this
  obtain ⟨t1, ht1⟩ : ∃ t1 : State c K Kf (lawK c K Kf (lawF f c.n) x W), t1 = freshOver t F.ph F.start n6 F.far a1 xa eb (fun j => by have := (abs_le.1 (sz j)).2; linarith) (g s.mark.lost) := ⟨_, rfl⟩
  have i1 := Kp.first s t1 st p0 (by rw [ht1]; exact F.ph) (by rw [ht1]; exact F.start) (by rw [ht1]; exact eb.trans ea.symm) (by rw [ht1]; rfl) (by rw [ht1]; rfl)
  have h7 : t1.ph ≠ 7 := by rw [ht1]; change t.ph ≠ 7; rw [show t.ph = 0 from F.ph]; norm_num
  have fresh : (ruleOf (Coins.still _)).Fresh c s (t1.toI (I := I) (fun h => absurd h (by rw [ht1]; exact F.start)) (fun _ _ => i1) h7) := by
    subst ht1
    refine ⟨F.ph, F.start, F.clock, eb.trans ea.symm, F.X, F.depth, F.far, ?_, F.late⟩
    exact F.front
  -- the next start after a loss
  obtain ⟨b, b1, b2, b3, b4, b5⟩ : ∃ b : ℕ, b ≤ a ∧ 1 ≤ x b ∧ x b ≤ x a ∧ x a - up ≤ x b ∧ (1 ≤ x (a - up) → b = a - up) := by
    by_cases q : 1 ≤ x (a - up)
    · have l := k.lip (a - up) up
      have : up ≤ a := by
        by_contra h
        rw [show a - up = 0 by omega, k.zero] at q; omega
      rw [Nat.sub_add_cancel this] at l
      exact ⟨a - up, by omega, q, l.1, by omega, fun _ => rfl⟩
    · exact ⟨a, le_rfl, xa, le_rfl, by omega, fun h => absurd h q⟩
  have b0 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with e | e
    · rw [e, k.zero] at b2; omega
    · exact e
  obtain ⟨t2, s1, s2, s3, s4, s5, s6⟩ := start_K (c := c) (K := K) (Kf := Kf) (f := f) (W := W) k wK b0 ((Nat.cast_le.2 b1).trans an) (g (s.mark.lost ∪ lostLine t.B))
  obtain ⟨T1, hT1⟩ : ∃ T1, T1 = t1.toI (I := I) (fun h => absurd h (by rw [ht1]; exact F.start)) (fun _ _ => i1) h7 := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T2, T2 = t2.toI (I := I) (fun _ => ⟨by rw [s3]; exact b2, s5, s6⟩) (fun h => absurd s1 h) (by rw [s2]; norm_num) := ⟨_, rfl⟩
  have T1s : ¬ T1.start := by rw [hT1]; change ¬ t1.start; rw [ht1]; exact F.start
  have T2s : T2.start := by rw [hT2]; exact s1
  have T2b : T2.B.Γ.p T2.B.a = kn x b := by rw [hT2]; exact s3
  rw [← hT1] at fresh
  let N' : Coins (State c K Kf (lawI c K Kf (lawF f c.n) x W I)) (Fin 7) := ⟨fun _ => D.p s.mark.low, fun _ i => if i = 6 then T1 else T2, fun _ => D.p_nonneg _, fun _ => D.p_sum _⟩
  have ch : D.chance (fun t => ¬ t.start) s.mark.low = N'.chance (fun t => ¬ t.start) s := by
    refine chance_eq (P := fun t => ¬ t.start) (P' := fun t => ¬ t.start) D N' (fun _ => rfl) fun i => Or.inr ?_
    change ¬ (D.next s.mark.low i).start ↔ ¬ (if i = 6 then T1 else T2).start
    by_cases j : i = 6
    · rw [if_pos j, j, r4]; exact iff_of_true F.start T1s
    · rw [if_neg j, r5 i j]; exact iff_of_false (fun h => h q1) (fun h => h T2s)
  refine ⟨N', le_trans r6 (le_of_eq ch), fun i => ?_, fun lo => ?_⟩
  · change (ruleOf _).Fresh c s (if i = 6 then T1 else T2) ∨ ((if i = 6 then T1 else T2).start ∧ (if i = 6 then T1 else T2).ph = 0 ∧ _ ≤ av 0 ((if i = 6 then T1 else T2).B.Γ.p (if i = 6 then T1 else T2).B.a) ∧
      av 0 ((if i = 6 then T1 else T2).B.Γ.p (if i = 6 then T1 else T2).B.a) ≤ _)
    by_cases j : i = 6
    · rw [if_pos j]; exact Or.inl ⟨fresh.ph, fresh.start, fresh.clock, fresh.base, fresh.X, fresh.depth, fresh.far, fresh.front, fresh.late⟩
    · rw [if_neg j]
      refine Or.inr ⟨T2s, by rw [hT2]; exact s2, ?_, ?_⟩
      · rw [T2b, ea, av0_kn, av0_kn]
        have : (x a : ℝ) - up ≤ x b := by exact_mod_cast b4
        linarith
      · rw [T2b, ea, av0_kn, av0_kn]; exact_mod_cast b3
  · refine Ensemble.real_start (win := 6) ps0 ps1 r3 fun u hu => ?_
    have lt1 : lostLine T1.B = lostLine t.B := by rw [hT1]; change lostLine t1.B = _; rw [ht1]; rfl
    obtain ⟨ws, fs, ls, v, z1, z2, z3, z4⟩ := Z.begin_ s T1 T2 st p0 lo fresh (by rw [hT1]; change t1.B.a + _ = t1.B.o; rw [ht1]; exact r1) (by rw [hT1]; change ∀ k, t1.B.Γ.D k = 0; rw [ht1]; exact r2)
      (by rw [hT1]; change t1.mark.past.e = 0; rw [ht1]; rfl) (by rw [hT1]; change t1.mark.lost = _; rw [ht1]; rfl) T2s (by rw [hT2]; exact s2)
      (fun a' ha' q => by
        have : a' = a := kn_row (ha'.symm.trans ea)
        subst this
        rw [T2b, b5 q]) (by rw [lt1, hT2]; exact s4) u hu
    exact ⟨ws, fs, ls, v, z1, z2, fun j j6 l hl => by change l ∈ z (if j = 6 then T1 else T2); rw [if_neg j6]; exact z3 l hl, by change v ∈ z (if (6 : Fin 7) = 6 then T1 else T2); rw [if_pos rfl]; exact z4⟩

/-- after a failed try there is a place for the next one -/
theorem exists_pick (Rm : Room c K Kf) (k : KLine x w) (wK : (w : ℝ) ≤ c.K₂) (wn : (w : ℝ) + 2 ≤ c.n / 4) : ∃ pick : State c K Kf (lawI c K Kf (lawF f c.n) x W I) → ℕ, PickOk x pick := by
  have K2 : 0 ≤ c.K₂ := by have := Rm.K₂; have := Rm.Kf2; linarith
  have key : ∀ s : State c K Kf (lawI c K Kf (lawF f c.n) x W I), (ruleOf (Coins.still _)).failed c s → ∃ a : ℕ, 1 ≤ x a ∧ (a : ℝ) ≤ c.n / 4 ∧ (x a : ℝ) ≤ av 0 (s.B.Γ.p s.B.a) ∧ av 0 (s.B.Γ.p s.B.a) - c.K₂ * (s.clock + 1) ≤ x a := by
    intro s fa
    have p0 : s.ph = 0 := fa.1
    have ns : ¬ s.start := fa.2.1
    have H := sameI s (by omega)
    obtain ⟨i, i', e, hi⟩ := s.below (by omega)
    have hi := (abs_le.1 (hi p0)).1
    obtain ⟨F, -⟩ := s.legal.1.2.2.1 ns (by omega)
    have i1 : (1 : ℤ) ≤ i' := by
      have a := F.tag
      have b := s.tag_le s.B.a le_rfl s.B.a_le
      have q := insec_xy (F.sec s.mark.past.e le_rfl).2
      rw [F.last, e] at q
      simp only at q
      omega
    have an : ((i + i' : ℕ) : ℝ) ≤ c.n / 4 := by
      have := (abs_le.1 (s.mark.low.legal.1 (Or.inr (H.ph.trans p0)) 5)).2
      rw [H.B, e] at this
      unfold av at this; rw [show advance 5 ((i' : ℤ), -(i : ℤ) - i') = (i : ℤ) + i' by rw [adv5]; ring] at this
      push_cast at this ⊢; linarith
    have ck : c.K₂ ≤ c.K₂ * (s.clock + 1) := by have := mul_nonneg K2 (Nat.cast_nonneg (α := ℝ) s.clock); linarith
    have a0 : av 0 (s.B.Γ.p s.B.a) = (i' : ℝ) := by rw [e]; unfold av; norm_num [advance, adv]
    rw [a0]
    have m := (k.mid (i + i')).2
    have mr : ((i : ℝ) + i') ≤ 2 * (x (i + i') : ℝ) + w := by exact_mod_cast m
    rcases (show x (i + i') < 1 ∨ (1 ≤ x (i + i') ∧ x (i + i') ≤ i') ∨ (i' : ℤ) < x (i + i') by omega) with q | ⟨q1, q2⟩ | q
    · have w0 : 0 ≤ w := by push_cast at m; omega
      have q' := (k.mid (w + 2).toNat).2
      obtain ⟨a, a1, a2⟩ := k.reach (v := 1) (by norm_num) (w + 2).toNat (by omega)
      have a3 : (a : ℤ) ≤ w + 2 := by omega
      have a3 : (a : ℝ) ≤ w + 2 := by exact_mod_cast a3
      have q : (x (i + i') : ℝ) ≤ 0 := by exact_mod_cast (show x (i + i') ≤ 0 by omega)
      have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      refine ⟨a, by omega, a3.trans wn, by rw [a2]; exact_mod_cast i1, by rw [a2, Int.cast_one]; linarith⟩
    · refine ⟨i + i', q1, an, by exact_mod_cast q2, ?_⟩
      linarith
    · obtain ⟨a, a1, a2⟩ := k.reach (v := i') (by omega) (i + i') q.le
      exact ⟨a, by omega, (Nat.cast_le.2 a1).trans an, by rw [a2]; exact le_of_eq (Int.cast_natCast i'), by rw [a2, Int.cast_natCast]; linarith⟩
  choose! pick hp using key
  exact ⟨pick, hp⟩

/-- **`fails`** -/
theorem fail_I (k : KLine x w) (wK : (w : ℝ) ≤ c.K₂) {m : Ensemble} {z : State c K Kf (lawI c K Kf (lawF f c.n) x W I) → Set m.St} {h : ℝ} {up : ℕ} {pick} (pk : PickOk x pick) (Z : Zok c K Kf (lawF f c.n) x W I g m z h up pick) :
    FailR c K Kf (lawI c K Kf (lawF f c.n) x W I) m z := by
  intro C s fa
  have fa' : (ruleOf (Coins.still _)).failed c s := SameB.failed (C := C) ⟨rfl, rfl, Iff.rfl, rfl, rfl, rfl⟩ fa
  obtain ⟨a1, a2, a3, a4⟩ := pk s fa'
  have b0 : 1 ≤ pick s := by
    rcases Nat.eq_zero_or_pos (pick s) with e | e
    · rw [e, k.zero] at a1; omega
    · exact e
  obtain ⟨t, s1, s2, s3, s4, s5, s6⟩ := start_K (c := c) (K := K) (Kf := Kf) (f := f) (W := W) k wK b0 a2 (g s.mark.lost)
  have e : av 0 (t.B.Γ.p t.B.a) = x (pick s) := by rw [s3, av0_kn]
  refine ⟨Coins.to (t.toI (I := I) (fun _ => ⟨by rw [s3]; exact a1, s5, s6⟩) (fun h => absurd s1 h) (by rw [s2]; norm_num)), fun _ => ⟨s1, s2, ?_, ?_, Z.fail s _ fa' s1 s2 s3 s4⟩⟩
  · exact a4.trans (le_of_eq e.symm)
  · exact (le_of_eq e).trans a3

end KagomeFront

#print axioms KagomeFront.shut_I
#print axioms KagomeFront.unit_I
#print axioms KagomeFront.turn_I
#print axioms KagomeFront.last_I
#print axioms KagomeFront.begin_I
#print axioms KagomeFront.fail_I
#print axioms KagomeFront.exists_pick
