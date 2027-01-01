/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Circle
import KagomeFront.KLine
import KagomeFront.Lawful

/-! # Step (d) for the walk: the memory of the arm, and the closed circuit

A state knows its chain only from the last crossing with `h` on.  `Past` is the older part of the arm, from the node `A` of `K'`, with the phases in which its nodes were cut.  `Past.Fits`: it fits the present chain.  `Fits.unit`, `Fits.turn`, `Fits.last_`: every move of the walk keeps
this (a raise adds the part of the chain that is erased).  **`Past.closed`**: if in step (f) the next coarse edge ends on `K'`, the arm and the piece of `K'` between its ends are a circuit (`Surrounds`, Circle.lean); that the lost cells are outside is a hypothesis.  For every law, so for A, B and C. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

/-- the erased part of the arm: nodes `p 0, ..., p e` and their phases -/
structure Past where
  e : ℕ
  p : ℕ → ℤ × ℤ
  t : ℕ → ℕ

/-- the memory fits the board `B`: it begins on `K'` below `e_0`, ends at the first node of the chain, and its nodes lie in the sectors of their phases -/
structure Past.Fits (A : Past) (x : ℕ → ℤ) (n : ℝ) (B : Board) (tag : ℕ → ℕ) : Prop where
  foot : ∃ a : ℕ, 1 ≤ a ∧ A.p 0 = kn x a
  zero : A.t 0 = 0
  last : A.p A.e = B.Γ.p B.a
  tag : A.t A.e ≤ tag B.a
  step : ∀ i, i < A.e → Nb (A.p i) (A.p (i + 1)) ∧ A.t i ≤ A.t (i + 1)
  sec : ∀ i, i ≤ A.e → A.t i ≤ 4 ∧ InSec (A.t i) (A.p i)
  size : ∀ i, i ≤ A.e → ∀ j, av j (A.p i) ≤ n

theorem Walk.nb {n : ℕ} (P : Walk n) {i : ℕ} (h : i < n) : Nb (P.p i) (P.p (i + 1)) := ⟨P.D i, P.step i h⟩

variable {c : Params} {K Kf : ℝ} {Λ : Law} {A : Past} {x : ℕ → ℤ} {w : ℤ} {n : ℝ}

theorem insec_of_round {s : State c K Kf Λ} (hn : 1048576 ≤ c.n) (R : Round s) {i : ℕ} (h1 : s.B.a ≤ i) (h2 : i ≤ s.B.o) (h5 : s.tag i ≤ 5) : InSec (s.tag i) (s.B.Γ.p i) := by
  obtain ⟨r1, r2⟩ := R i h1 h2 h5
  have one : (1 : ℝ) ≤ c.n / 1048576 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have q1 := one.trans r1; have q2 := one.trans r2
  unfold av at q1 q2
  exact ⟨fun _ => ⟨by exact_mod_cast q1, by exact_mod_cast q2⟩, fun h => absurd h (by omega)⟩

/-- a unit keeps the memory -/
theorem Past.Fits.unit {s t : State c K Kf Λ} (F : A.Fits x n s.B s.tag) (M : UnitMove s t) : A.Fits x n t.B t.tag := by
  refine ⟨F.foot, F.zero, by rw [F.last, move_base M.path], ?_, F.step, F.sec, F.size⟩
  have ta := M.a
  have q := s.tag_le s.B.a le_rfl s.B.a_le
  rcases M.tag t.B.a le_rfl t.B.a_le with ⟨-, -, e⟩ | ⟨-, e⟩
  · rw [e, ta]; exact F.tag
  · rw [e, M.ph]; exact F.tag.trans q

/-- so does step (f) -/
theorem Past.Fits.last_ {s t : State c K Kf Λ} (F : A.Fits x n s.B s.tag) (M : LastMove s t) : A.Fits x n t.B t.tag := by
  obtain ⟨e1, e2⟩ := M.chain s.B.a le_rfl s.B.a_le
  exact ⟨F.foot, F.zero, by rw [F.last, M.a, e1], by rw [M.a, e2]; exact F.tag, F.step, F.sec, F.size⟩

/-- a raise of the final direction adds the erased part of the chain to the memory -/
theorem Past.Fits.turn {s t : State c K Kf Λ} (hn : 1048576 ≤ c.n) (R : Round s) (sz : ∀ i, s.B.a ≤ i → i ≤ s.B.o → ∀ j, av j (s.B.Γ.p i) ≤ n) (F : A.Fits x n s.B s.tag) (M : TurnMove s t) :
    ∃ A' : Past, A'.Fits x n t.B t.tag ∧ ∀ i, i ≤ A.e → A'.p i = A.p i := by
  obtain ⟨a', m, h1, h2, h3, h4, h5⟩ := M.chain
  have on := s.B.o_lt
  have q0 := h5 0 (Nat.zero_le _)
  rw [Nat.add_zero, Nat.add_zero] at q0
  let P : ℕ → ℤ × ℤ := fun i => if i ≤ A.e then A.p i else s.B.Γ.p (s.B.a + (i - A.e))
  let T : ℕ → ℕ := fun i => if i ≤ A.e then A.t i else s.tag (s.B.a + (i - A.e))
  have P1 : ∀ i, i ≤ A.e → P i = A.p i := fun i hi => if_pos hi
  have P2 : ∀ i, A.e ≤ i → P i = s.B.Γ.p (s.B.a + (i - A.e)) := fun i hi => by
    rcases hi.lt_or_eq with c | rfl
    · exact if_neg (by omega)
    · rw [P1 _ le_rfl, F.last, Nat.sub_self, Nat.add_zero]
  have T1 : ∀ i, i ≤ A.e → T i = A.t i := fun i hi => if_pos hi
  have T2 : ∀ i, A.e < i → T i = s.tag (s.B.a + (i - A.e)) := fun i hi => if_neg (by omega)
  refine ⟨⟨A.e + (a' - s.B.a), P, T⟩, ⟨?_, ?_, ?_, ?_, fun i hi => ⟨?_, ?_⟩, fun i hi => ?_, fun i hi j => ?_⟩, P1⟩
  · obtain ⟨a, a1, a2⟩ := F.foot
    exact ⟨a, a1, by rw [← a2]; exact P1 0 (Nat.zero_le _)⟩
  · exact (T1 0 (Nat.zero_le _)).trans F.zero
  · change P (A.e + (a' - s.B.a)) = _
    rw [P2 _ (by omega), q0.1, show s.B.a + (A.e + (a' - s.B.a) - A.e) = a' by omega]
  · change T (A.e + (a' - s.B.a)) ≤ _
    rw [q0.2]
    rcases h1.lt_or_eq with c | c
    · rw [T2 _ (by omega), show s.B.a + (A.e + (a' - s.B.a) - A.e) = a' by omega]
    · rw [T1 _ (by omega), show A.e + (a' - s.B.a) = A.e by omega, ← c]; exact F.tag
  · change i < A.e + (a' - s.B.a) at hi
    change Nb (P i) (P (i + 1))
    rcases Nat.lt_or_ge i A.e with c | c
    · rw [P1 i c.le, P1 (i + 1) c]; exact (F.step i c).1
    · rw [P2 i c, P2 (i + 1) (by omega), show s.B.a + (i + 1 - A.e) = s.B.a + (i - A.e) + 1 by omega]; exact s.B.Γ.nb (by omega)
  · change i < A.e + (a' - s.B.a) at hi
    change T i ≤ T (i + 1)
    rcases Nat.lt_or_ge i A.e with c | c
    · rw [T1 i c.le, T1 (i + 1) c]; exact (F.step i c).2
    · rw [T2 (i + 1) (by omega)]
      rcases c.lt_or_eq with d | d
      · rw [T2 i d]; exact s.tag_mono _ _ (by omega) (by omega) (by omega)
      · rw [T1 i (by omega), ← d]; exact F.tag.trans (s.tag_mono _ _ le_rfl (by omega) (by omega))
  · change i ≤ A.e + (a' - s.B.a) at hi
    change T i ≤ 4 ∧ InSec (T i) (P i)
    rcases Nat.lt_or_ge A.e i with c | c
    · have l := s.tag_le (s.B.a + (i - A.e)) (by omega) (by omega)
      have := M.low
      rw [T2 i c, P2 i c.le]
      exact ⟨by omega, insec_of_round hn R (by omega) (by omega) (by omega)⟩
    · rw [T1 i c, P1 i c]; exact F.sec i c
  · change i ≤ A.e + (a' - s.B.a) at hi
    change av j (P i) ≤ n
    rcases Nat.lt_or_ge A.e i with c | c
    · rw [P2 i c.le]; exact sz _ (by omega) (by omega) j
    · rw [P1 i c]; exact F.size i c j

/-- the whole arm: the memory, the chain, and one more node `v` -/
def Past.arm (A : Past) (B : Board) (v : ℤ × ℤ) (i : ℕ) : ℤ × ℤ := if i ≤ A.e then A.p i else if i ≤ A.e + (B.o - B.a) then B.Γ.p (B.a + (i - A.e)) else v

/-- the number of the last node of the arm -/
def Past.len (A : Past) (B : Board) : ℕ := A.e + (B.o - B.a) + 1

/-- the cut coarse edges that the circuit uses: those of `K'` below `e_0` and those of the arm -/
def cutBy (x : ℕ → ℤ) (P : ℕ → ℤ × ℤ) (m : ℕ) (v v' : ℤ × ℤ) : Prop := (∃ j, v = kn x (j + 1) ∧ v' = kn x j) ∨ ∃ i, i < m ∧ v = P i ∧ v' = P (i + 1)

/-- **Step (d).**  In step (f) (`ph = 6`) let the coarse edge from the front to `v` be cut, and let `v` lie on `K'` below `e_0`.  Then the arm and the piece of `K'` between its ends are a circuit round `e_0`, if the lost cells are outside.  `low`: the nodes cut in step (f) lie below `e_0`. -/
theorem Past.closed (h : Room c K Kf) (k : KLine x w) {s : State c K Kf Λ} (hn : 1048576 ≤ c.n) (p6 : s.ph = 6) (R : Round s) (F : A.Fits x n s.B s.tag) (sz : ∀ i, s.B.a ≤ i → i ≤ s.B.o → ∀ j, av j (s.B.Γ.p i) ≤ n)
    (low : ∀ i, s.B.a ≤ i → i ≤ s.B.o → s.tag i = 6 → (s.B.Γ.p i).2 ≤ -1) {v : ℤ × ℤ} (nv : Nb (s.B.Γ.p s.B.o) v) (sv : ∀ j, av j v ≤ n) {b : ℕ} (b1 : 1 ≤ b) (vb : v = kn x b) :
    ∃ (M : ℕ) (q : ℕ → ℤ × ℤ), A.len s.B ≤ M ∧ (∀ i, i ≤ A.len s.B → q i = A.arm s.B v i) ∧ (∀ i, A.len s.B ≤ i → i ≤ M → ∃ j, 1 ≤ j ∧ q i = kn x j) ∧
      ∀ lost : Set (ℤ × ℤ), (∀ z ∈ lost, wind z q M = 0 ∧ ∀ i, i ≤ M → q i ≠ z) → Surrounds (cutBy x (A.arm s.B v) (A.len s.B)) lost n M q := by
  have ao := s.B.a_le
  have on := s.B.o_lt
  obtain ⟨a, a1, pa⟩ := F.foot
  have two : ∀ i, s.B.a ≤ i → i ≤ s.B.o → 2 ≤ s.tag i := fun i h1 h2 =>
    (tag_two h R le_rfl s.B.a_le (State.above_zero h s (by omega) (by omega))).trans (s.tag_mono _ _ le_rfl h1 h2)
  have twoe : 2 ≤ A.t A.e := by
    obtain ⟨i, i', e⟩ := s.above (by omega) (by omega)
    have q := insec_xy (F.sec A.e le_rfl).2
    rw [F.last, e] at q
    simp only at q
    omega
  unfold Past.len
  let T : ℕ → ℕ := fun i => if i ≤ A.e then A.t i else if i ≤ A.e + (s.B.o - s.B.a) then s.tag (s.B.a + (i - A.e)) else 6
  have P1 : ∀ i, i ≤ A.e → A.arm s.B v i = A.p i := fun i hi => if_pos hi
  have P2 : ∀ i, A.e ≤ i → i ≤ A.e + (s.B.o - s.B.a) → A.arm s.B v i = s.B.Γ.p (s.B.a + (i - A.e)) := fun i hi hi' => by
    rcases hi.lt_or_eq with c | rfl
    · exact (if_neg (by omega)).trans (if_pos hi')
    · rw [P1 _ le_rfl, F.last, Nat.sub_self, Nat.add_zero]
  have P3 : ∀ i, A.e + (s.B.o - s.B.a) < i → A.arm s.B v i = v := fun i hi => (if_neg (by omega)).trans (if_neg (by omega))
  have T1 : ∀ i, i ≤ A.e → T i = A.t i := fun i hi => if_pos hi
  have T2 : ∀ i, A.e < i → i ≤ A.e + (s.B.o - s.B.a) → T i = s.tag (s.B.a + (i - A.e)) := fun i hi hi' => (if_neg (by omega)).trans (if_pos hi')
  have T3 : ∀ i, A.e + (s.B.o - s.B.a) < i → T i = 6 := fun i hi => (if_neg (by omega)).trans (if_neg (by omega))
  have T4 : ∀ i, A.e ≤ i → 2 ≤ T i := fun i hi => by
    rcases hi.lt_or_eq with c | rfl
    · rcases Nat.lt_or_ge (A.e + (s.B.o - s.B.a)) i with d | d
      · rw [T3 i d]; omega
      · rw [T2 i c d]; exact two _ (by omega) (by omega)
    · rw [T1 _ le_rfl]; exact twoe
  have six : ∀ i, s.B.a ≤ i → i ≤ s.B.o → s.tag i ≤ 6 := fun i h1 h2 => by have := s.tag_le i h1 h2; omega
  have loop := close_loop k (n := n) (p := A.arm s.B v) (τ := T) (m := A.e + (s.B.o - s.B.a) + 1) (a := a) (b := b) (fun i hi => ?_) (fun i hi j => ?_) (fun i hi => ?_) (fun i hi => ?_) (fun i hi t1 => ?_)
    ((T1 0 (Nat.zero_le _)).trans F.zero) (T4 _ (by omega)) ((P1 0 (Nat.zero_le _)).trans pa) ((P3 _ (by omega)).trans vb) a1 b1
  · obtain ⟨M, q, m1, m2, m3, m4, m5, m6, m7, m8, -⟩ := loop
    refine ⟨M, q, m1, m2, fun i i1 i2 => ?_, fun lost out => ⟨m5, fun i hi => ⟨m4 i hi, ?_⟩, m6, m7, m8, out⟩⟩
    · obtain ⟨j, j1, -, j3⟩ := m3 i i1 i2
      exact ⟨j, by omega, j3⟩
    · rcases Nat.lt_or_ge i (A.e + (s.B.o - s.B.a) + 1) with c | c
      · exact Or.inl (Or.inr ⟨i, c, m2 i c.le, m2 (i + 1) c⟩)
      · obtain ⟨j, -, -, e⟩ := m3 i c hi.le
        obtain ⟨j', -, -, e'⟩ := m3 (i + 1) (by omega) hi
        have nn := nb_cases (m4 i hi)
        rw [e, e'] at nn ⊢
        simp only [kn] at nn
        rcases (show j = j' ∨ j' = j + 1 ∨ j = j' + 1 by omega) with rfl | rfl | rfl
        · omega
        · exact Or.inr (Or.inl ⟨j, rfl, rfl⟩)
        · exact Or.inl (Or.inl ⟨j', rfl, rfl⟩)
  · rcases Nat.lt_or_ge i A.e with c | c
    · rw [P1 i c.le, P1 (i + 1) c]; exact (F.step i c).1
    · rcases Nat.lt_or_ge i (A.e + (s.B.o - s.B.a)) with d | d
      · rw [P2 i c d.le, P2 (i + 1) (by omega) d, show s.B.a + (i + 1 - A.e) = s.B.a + (i - A.e) + 1 by omega]; exact s.B.Γ.nb (by omega)
      · rw [P2 i c (by omega), P3 (i + 1) (by omega), show s.B.a + (i - A.e) = s.B.o by omega]; exact nv
  · rcases Nat.lt_or_ge i A.e with c | c
    · rw [P1 i c.le]; exact F.size i c.le j
    · rcases Nat.lt_or_ge (A.e + (s.B.o - s.B.a)) i with d | d
      · rw [P3 i d]; exact sv j
      · rw [P2 i c d]; exact sz _ (by omega) (by omega) j
  · rcases Nat.lt_or_ge A.e i with c | c
    · rcases Nat.lt_or_ge (A.e + (s.B.o - s.B.a)) i with d | d
      · rw [P3 i d, T3 i d, vb]
        refine ⟨fun q => absurd q (by omega), fun _ => ?_⟩
        have e : advance 5 (kn x b) = b := by simp [advance, adv, kn]
        rw [e]; omega
      · rw [P2 i c.le d, T2 i c d]
        rcases Nat.lt_or_ge (s.tag (s.B.a + (i - A.e))) 6 with t6 | t6
        · exact insec_of_round hn R (by omega) (by omega) (by omega)
        · have := six (s.B.a + (i - A.e)) (by omega) (by omega)
          have lo := low (s.B.a + (i - A.e)) (by omega) (by omega) (by omega)
          refine ⟨fun q => absurd q (by omega), fun _ => ?_⟩
          have e : advance 5 (s.B.Γ.p (s.B.a + (i - A.e))) = -(s.B.Γ.p (s.B.a + (i - A.e))).2 := by simp [advance, adv]
          rw [e]; omega
    · rw [P1 i c, T1 i c]; exact (F.sec i c).2
  · rcases Nat.lt_or_ge i A.e with c | c
    · rw [T1 i c.le, T1 (i + 1) c]; exact (F.step i c).2
    · rcases Nat.lt_or_ge i (A.e + (s.B.o - s.B.a)) with d | d
      · rw [T2 (i + 1) (by omega) d]
        rcases c.lt_or_eq with e | e
        · rw [T2 i e d.le]; exact s.tag_mono _ _ (by omega) (by omega) (by omega)
        · rw [T1 i (by omega), ← e]; exact F.tag.trans (s.tag_mono _ _ le_rfl (by omega) (by omega))
      · rw [T3 (i + 1) (by omega)]
        rcases c.lt_or_eq with e | e
        · rw [T2 i e (by omega)]; exact six _ (by omega) (by omega)
        · rw [T1 i (by omega), ← e]; have := (F.sec A.e le_rfl).1; omega
  · rcases Nat.lt_or_ge i A.e with c | c
    · rw [T1 (i + 1) c]; exact (F.sec (i + 1) c).1
    · have := T4 i c; omega

end KagomeFront
