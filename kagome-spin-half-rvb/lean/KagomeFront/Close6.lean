/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LawK
import KagomeFront.LineB.Coins

/-! # Steps (d), (e), (f): one unit of the walk near `K'` (`CloseK`)

* `GoalK.keep`: the target line stays nine steps below every node of the chain and behind `K'`, after a cut edge and after a lost step.  (Text, step (f))
* `closed_board`: a chain on the left of `K'` whose next edge ends on `K'` closes the circuit, whatever board it belongs to.
* `next6`: a result of the unit is either a state of phase 6 again (`UnitMove`), or its chain has reached `K'`: then there is the state with the closed circuit.
* `hX`: the plan is hardly more than its last ray (`X ≤ η n / 2^21`, as in `Due`).  Without it a new plan may start so far behind that the chain ends above `e_0`; starts 42 and 80 nodes behind the front occur.
* File CloseUnit: `closeK_gen`, `closeK_line`.

Lost cells: the state of a closed circuit keeps those lost points that are outside the curve (`next6`); that these are ALL of them is `OutK` (file Outside), not proved here. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Finset Pic Cost

variable {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {w W : ℤ} {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ}

theorem adv_five (v : ℤ × ℤ) : advance 5 v = -v.2 := by simp [advance, adv]

theorem adv_seven (v : ℤ × ℤ) : advance (5 + 2) v = v.1 + v.2 := by norm_num [advance, adv]

theorem straight5 {n : ℕ} (P : Walk n) {i : ℕ} : ∀ m : ℕ, i + m ≤ n → (∀ k, i ≤ k → k < i + m → P.D k = 5) → P.p (i + m) = ((P.p i).1 + m, (P.p i).2 - m)
  | 0, _, _ => by simp
  | m + 1, h, D => by
    have ih := straight5 P m (by omega) fun k a b => D k a (by omega)
    have st := P.step (i + m) (by omega)
    have e : u 5 = (1, -1) := by simp [u, ux, uy]
    rw [D (i + m) (by omega) (by omega), ih, e] at st
    rw [show i + (m + 1) = i + m + 1 by omega, st]
    exact Prod.ext (by simp only [Prod.fst_add]; push_cast; ring) (by simp only [Prod.snd_add]; push_cast; ring)

/-- the end of the plan lies on a line at least nine rows below `e_0`, nine steps to the right of where `K'` stands nine rows higher -/
def GoalK (x : ℕ → ℤ) (B : Board) : Prop := ∃ T : ℕ, 9 ≤ T ∧ (B.Γ.p B.n).2 = -(T : ℤ) ∧ x (T - 9) + 9 ≤ (B.Γ.p B.n).1

/-- a node of the plan on the left of `K'` is not nearer to the target line than the chain, or it has ten steps to go -/
theorem GoalK.node (k : KLine x w) {B : Board} (g5 : B.g = 5) (H : GoalK x B) {j : ℕ} (h1 : B.o ≤ j) (h2 : j < B.n) (l : LeftK x (B.Γ.p (j + 1))) :
    advance 5 (B.Γ.p (j + 1)) ≤ B.top ∨ advance 5 (B.Γ.p (j + 1)) + 10 ≤ advance 5 (B.Γ.p B.n) := by
  rcases le_or_gt (advance 5 (B.Γ.p (j + 1))) B.top with c | c
  · exact Or.inl c
  · right
    obtain ⟨z, z1, z2, z3, -, z5⟩ := B.corner
    have zj := z5 j h1 h2 (by rw [g5]; exact c)
    obtain ⟨T, T9, gT, xT⟩ := H
    have e := straight5 B.Γ (i := j + 1) (B.n - (j + 1)) (by omega) fun i a b => (z3 i (by omega) (by omega)).trans g5
    rw [show j + 1 + (B.n - (j + 1)) = B.n by omega] at e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only at e1 e2
    have q : B.Γ.p (j + 1) = ((B.Γ.p B.n).1 - ((B.n - (j + 1) : ℕ) : ℤ), -(T : ℤ) + ((B.n - (j + 1) : ℕ) : ℤ)) := Prod.ext (by simp only; omega) (by simp only; omega)
    have q2 := congrArg Prod.snd q
    simp only at q2
    rw [q] at l
    have := k.ten T9 xT l
    rw [adv_five, adv_five]
    omega

/-- **the target line stays nine steps below the chain and behind `K'`** -/
theorem GoalK.keep (k : KLine x w) {s t : Board} (g5 : s.g = 5) (hg : t.g = s.g) (way : Ahead s t ∨ Renew s t) (rm : 9 ≤ s.rr) (H : GoalK x s) (l : ∀ i, t.a ≤ i → i ≤ t.o → LeftK x (t.Γ.p i)) : 9 ≤ t.rr ∧ GoalK x t := by
  have rs : s.rr = advance 5 (s.Γ.p s.n) - s.top := by rw [← g5]; rfl
  have rt : t.rr = advance 5 (t.Γ.p t.n) - t.top := by rw [← g5, ← hg]; rfl
  have on := s.o_lt
  have tn := t.o_lt
  have st : ∀ i, s.a ≤ i → i ≤ s.o → advance 5 (s.Γ.p i) ≤ s.top := fun i a b => by have q := s.le_top a b; rwa [g5] at q
  obtain ⟨i, i1, i2, i3⟩ := t.top_at
  rw [hg, g5] at i3
  rcases way with A | ⟨y, V⟩
  · have e1 := A.n; have e2 := A.a; have e3 := A.lt; have e4 := A.le
    have goal : t.Γ.p t.n = s.Γ.p s.n := (congrArg t.Γ.p A.n).trans (A.p s.n le_rfl)
    have H' : GoalK x t := by unfold GoalK; rw [goal]; exact H
    refine ⟨?_, H'⟩
    rw [rt, goal, ← i3]
    have li := l i i1 i2
    rw [A.p i (by omega)] at li ⊢
    rcases Nat.lt_or_ge s.o i with c | c
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rcases H.node k g5 (by omega) (by omega) li with q | q <;> omega
    · have := st i (by omega) c; omega
  · have e1 := V.y_le; have e2 := V.a; have e3 := V.o_ge; have e4 := V.o_le; have e5 := V.a_le
    have ga : advance 5 (t.Γ.p t.n) = advance 5 (s.Γ.p s.n) := by have q := V.goal; rwa [g5] at q
    have sd := V.side
    rw [g5, adv_seven, adv_seven] at sd
    have H' : GoalK x t := by
      obtain ⟨T, T9, gT, xT⟩ := H
      have ga' := ga
      rw [adv_five, adv_five] at ga'
      exact ⟨T, T9, by omega, by omega⟩
    have old : ∀ i, t.a ≤ i → i ≤ y → LeftK x (t.Γ.p i) → advance 5 (t.Γ.p i) + 9 ≤ advance 5 (t.Γ.p t.n) := fun i h1 h2 li => by
      rw [ga]
      rw [V.p i h2] at li ⊢
      rcases Nat.lt_or_ge s.o i with c | c
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rcases H.node k g5 (by omega) (by omega) li with q | q <;> omega
      · have := st i (by omega) c; omega
    refine ⟨?_, H'⟩
    rw [rt, ← i3]
    rcases Nat.lt_or_ge y i with c | c
    · obtain rfl : i = y + 1 := by omega
      let t' : Board := { t with o := y, a_le := by omega, o_lt := by omega, right := V.right }
      have top' : t'.top + 9 ≤ advance 5 (t.Γ.p t.n) := by
        obtain ⟨i', j1, j2, j3⟩ := t'.top_at
        have j3 : advance t.g (t.Γ.p i') = t'.top := j3
        have j2 : i' ≤ y := j2
        have j1 : t.a ≤ i' := j1
        rw [hg, g5] at j3
        rw [← j3]
        exact old i' j1 j2 (l i' j1 (by omega))
      rcases GoalK.node k (B := t') (hg.trans g5) H' (j := y) le_rfl (by change y < t.n; omega) (l (y + 1) i1 i2) with q | q
      · have q : advance 5 (t.Γ.p (y + 1)) ≤ t'.top := q
        omega
      · have q : advance 5 (t.Γ.p (y + 1)) + 10 ≤ advance 5 (t.Γ.p t.n) := q
        omega
    · have := old i i1 c (l i i1 i2); omega

/-- the law without conditions -/
def lawT : Law where
  Mark := Unit
  legal _ _ _ _ _ _ _ _ _ := True

/-- **A chain on the left of `K'` whose next edge ends on `K'` closes the circuit.**  `B'`: any board with the base path of the state `s`; its chain consists of nodes of the chain of `s` and of nodes below `e_0`. -/
theorem closed_board (Rm : Room c K Kf) (k : KLine x w) (hn : 1048576 ≤ c.n) {s : State c K Kf Λ} (p6 : s.ph = 6) (R : Round s) {A : Past} (F : A.Fits x c.n s.B s.tag) {B' : Board} (g' : B'.g = 5) (ea : B'.a = s.B.a) (pa : B'.Γ.p B'.a = s.B.Γ.p s.B.a) {tag' : ℕ → ℕ}
    (mono : ∀ i j, B'.a ≤ i → i ≤ j → j ≤ B'.o → tag' i ≤ tag' j) (old : ∀ i, B'.a ≤ i → i ≤ B'.o → (i ≤ s.B.o ∧ B'.Γ.p i = s.B.Γ.p i ∧ tag' i = s.tag i) ∨ tag' i = 6)
    (low : ∀ i, B'.a ≤ i → i ≤ B'.o → tag' i = 6 → (B'.Γ.p i).2 ≤ -1) (sz : ∀ i, B'.a ≤ i → i ≤ B'.o + 1 → ∀ j, av j (B'.Γ.p i) ≤ c.n) {b : ℕ} (b1 : 1 ≤ b) (vb : B'.Γ.p (B'.o + 1) = kn x b) :
    ∃ (P : ℕ → ℤ × ℤ) (m M : ℕ) (q : ℕ → ℤ × ℤ), ∀ lost : Set (ℤ × ℤ), (∀ y ∈ lost, wind y q M = 0 ∧ ∀ i, i ≤ M → q i ≠ y) → Surrounds (fineCut (cutBy x P m)) lost (3 * c.n) M q := by
  have ao := B'.a_le
  have six : ∀ i, B'.a ≤ i → i ≤ B'.o → tag' i ≤ 6 := fun i h1 h2 => by
    rcases old i h1 h2 with ⟨a, -, e⟩ | e
    · have := s.tag_le i (by omega) a; omega
    · omega
  let s' : State c K Kf lawT :=
    { ph := 6, clock := 0, start := False, late := False, turn := False, V := c.η * ((B'.n : ℝ) - B'.o), B := B', tag := tag'
      dir_eq := by rw [g']; rfl
      below := fun h => absurd h (by norm_num)
      above := fun _ _ => by rw [pa]; exact s.above (by omega) (by omega)
      cost_ge := fun _ _ => by have := Rm.K0; linarith
      cost_last := fun _ _ _ => by have := Rm.K0; linarith
      late_of := fun h => absurd h (by norm_num)
      turn_late := fun h => h
      tag_le := six
      tag_mono := mono
      mark := ()
      legal := trivial
      fresh := fun h => absurd h (by norm_num) }
  have Rs : Round s' := fun i h1 h2 h5 => by
    change c.n / 1048576 ≤ av ((tag' i : ℤ) - 1) (B'.Γ.p i) ∧ c.n / 1048576 ≤ av (tag' i) (B'.Γ.p i)
    have h5 : tag' i ≤ 5 := h5
    have h1 : B'.a ≤ i := h1
    rcases old i h1 h2 with ⟨a, e1, e2⟩ | e
    · rw [e1, e2]; exact R i (by omega) a (by omega)
    · omega
  have F' : A.Fits x c.n s'.B s'.tag := by
    refine ⟨F.foot, F.zero, F.last.trans pa.symm, ?_, F.step, F.sec, F.size⟩
    change A.t A.e ≤ tag' B'.a
    rcases old B'.a le_rfl ao with ⟨-, -, e⟩ | e
    · rw [e, ea]; exact F.tag
    · have := (F.sec A.e le_rfl).1; omega
  obtain ⟨M, q, -, -, -, c4⟩ := Past.closed Rm k (s := s') hn rfl Rs F' (fun i h1 h2 => sz i h1 (by have h2 : i ≤ B'.o := h2; omega)) low (v := B'.Γ.p (B'.o + 1)) (B'.Γ.nb B'.o_lt) (sz _ (by omega) le_rfl) b1 vb
  have H := c4 ∅ fun z hz => hz.elim
  exact ⟨_, _, _, _, fun lost out => fine_surrounds H out⟩

/-- the state with a closed circuit -/
theorem seven_state (s : State c K Kf (lawK c K Kf Λ x W)) (p6 : s.ph = 6) {L : Set (ℤ × ℤ)} {P : ℕ → ℤ × ℤ} {m M : ℕ} {q : ℕ → ℤ × ℤ} (Sd : Surrounds (fineCut (cutBy x P m)) L (3 * c.n) M q) :
    ∃ t : State c K Kf (lawK c K Kf Λ x W), t.ph = 7 ∧ ¬ t.start ∧ t.V = s.V ∧ t.B = s.B ∧ t.mark.past = s.mark.past ∧ t.mark.lost = L := by
  refine ⟨⟨7, s.clock, False, False, False, s.V, s.B, s.tag, ?_, fun h => absurd h (by norm_num), fun _ h => absurd h (by norm_num), fun _ h => absurd h (by norm_num), fun _ h => absurd h (by norm_num), fun h => absurd h (by norm_num), fun h => h,
    fun i h1 h2 => ?_, s.tag_mono, ⟨s.mark.low, s.mark.past, L⟩, ⟨fun h => absurd h (by norm_num), fun h => h.elim, fun _ h => absurd h (by norm_num), fun _ h => absurd h (by norm_num), fun _ h => absurd h (by norm_num), fun _ h => absurd h (by norm_num), fun _ => ⟨P, m, M, q, Sd⟩⟩,
    fun h => absurd h (by norm_num)⟩, rfl, fun h => h, rfl, rfl, rfl, rfl⟩
  · rw [s.dir_eq, if_neg (by omega), if_neg (by norm_num)]
  · have := s.tag_le i h1 h2; omega

/-- a state of phase 6 with a new board on the same base path -/
def sixState (P : Fare f η) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) {Λ' : Law} (s : State c K Kf Λ') (p6 : s.ph = 6) {B' : Board} (eg : B'.g = 5) (pa : B'.Γ.p B'.a = s.B.Γ.p s.B.a) {l : List ℕ} {T N : ℕ} (S : B'.Sound l T N) (tag' : ℕ → ℕ)
    (t1 : ∀ i, B'.a ≤ i → i ≤ B'.o → tag' i ≤ 6) (t2 : ∀ i j, B'.a ≤ i → i ≤ j → j ≤ B'.o → tag' i ≤ tag' j) (mk : Λ.Mark) (lg : Λ.legal 6 (s.clock + 1) False s.late False ((f l T N : ℕ) : ℝ) B' tag' mk) : State c K Kf Λ where
  ph := 6
  clock := s.clock + 1
  start := False
  late := s.late
  turn := False
  V := ((f l T N : ℕ) : ℝ)
  B := B'
  tag := tag'
  dir_eq := by rw [eg]; rfl
  below := fun h => absurd h (by norm_num)
  above := fun _ _ => by rw [pa]; exact s.above (by omega) (by omega)
  cost_ge := fun _ _ => by have := P.real_ge S; rw [hη]; linarith
  cost_last := fun _ _ h => by have := P.real_last S h; rw [hη]; linarith
  late_of := fun h => absurd h (by norm_num)
  turn_late := fun h => h.elim
  tag_le := t1
  tag_mono := t2
  mark := mk
  legal := lg
  fresh := fun h => absurd h (by norm_num)

/-- **One result of the unit in phase 6**: a state of phase 6 again, or a closed circuit.  `L`: the lost points after the unit. -/
theorem next6 (Rm : Room c K Kf) (P : Fare f η) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (k : KLine x w) (hn : 73 * 1048576 ≤ c.n) (s : State c K Kf (lawK c K Kf (lawF f c.n) x W)) (p6 : s.ph = 6) (ns : ¬ s.start) (R : Round s)
    (front : ∀ j, |av j (s.B.Γ.p s.B.o)| ≤ c.n / 2) (deep : (s.B.Γ.p s.B.o).2 ≤ -73) (lo : c.n / 1048576 ≤ av 5 (s.B.Γ.p s.B.o))
    (hX : s.V - c.η * ((s.B.rr : ℤ) : ℝ) ≤ c.η * c.n / 2097152) (hc : (c.J + K) / c.η + 40 ≤ c.n / 2097152) (r : s.B.Result) (r1 : (r.fare f : ℝ) ≤ s.V + c.J) (L : Set (ℤ × ℤ)) :
    (∃ t : State c K Kf (lawK c K Kf (lawF f c.n) x W), UnitMove s t ∧ t.V = (r.fare f : ℝ) ∧ t.B = r.t ∧ t.mark.past = s.mark.past ∧ t.mark.lost = L) ∨
    ∃ t : State c K Kf (lawK c K Kf (lawF f c.n) x W), t.ph = 7 ∧ ¬ t.start ∧ t.V = s.V ∧ t.B = s.B ∧ t.mark.past = s.mark.past ∧
      ∃ (P : ℕ → ℤ × ℤ) (m M : ℕ) (q : ℕ → ℤ × ℤ), Surrounds (fineCut (cutBy x P m)) t.mark.lost (3 * c.n) M q ∧ t.mark.lost = {y | y ∈ L ∧ wind y q M = 0 ∧ ∀ i, i ≤ M → q i ≠ y} := by
  classical
  obtain ⟨t, l, T, N, way, hg, S⟩ := r
  change ((f l T N : ℕ) : ℝ) ≤ s.V + c.J at r1
  obtain ⟨y, M⟩ : ∃ y, (Ahead s.B t ∧ y = s.B.o) ∨ RenewAt s.B t y := by
    rcases way with A | ⟨y, A⟩
    · exact ⟨_, Or.inl ⟨A, rfl⟩⟩
    · exact ⟨y, Or.inr A⟩
  obtain ⟨L1, -, L3, -, -, L6, -⟩ := s.legal
  obtain ⟨m1, -, m3, m4, m5, m6, -⟩ := L1 (by omega)
  obtain ⟨F, sz⟩ := L3 ns (by omega)
  obtain ⟨le, rr9, beh⟩ := L6 ns p6
  have g5 : s.B.g = 5 := by rw [s.dir_eq, if_neg (by omega)]
  have ml := s.mark.low.legal.2 (fun h => ns (m3.1 h)) (by omega)
  rw [m1, m5, m6, p6] at ml
  obtain ⟨q1, q2, q3, -, -⟩ := ml
  have ao := s.B.a_le
  have on := s.B.o_lt
  have tn := t.o_lt
  have ta : t.a = s.B.a := by
    rcases M with ⟨A, -⟩ | A
    · exact A.a
    · exact A.a
  have num : s.B.a ≤ y ∧ y ≤ s.B.o + 1 ∧ y ≤ t.o ∧ t.o ≤ y + 2 := by
    rcases M with ⟨A, e⟩ | A
    · have := A.lt; have := A.le; omega
    · have := A.y_le; have := A.a_le; have := A.o_ge; have := A.o_le; omega
  obtain ⟨n1, n2, n3, n4⟩ := num
  have same : ∀ i, i ≤ y → t.Γ.p i = s.B.Γ.p i := fun i hi => by
    rcases M with ⟨A, e⟩ | A
    · exact A.p i (by omega)
    · exact A.p i hi
  have pa : t.Γ.p t.a = s.B.Γ.p s.B.a := by rw [ta]; exact same _ n1
  have ga : advance 5 (t.Γ.p t.n) = advance 5 (s.B.Γ.p s.B.n) := by
    rcases M with ⟨A, -⟩ | A
    · exact congrArg (advance 5) ((congrArg t.Γ.p A.n).trans (A.p s.B.n le_rfl))
    · have q := A.goal; rwa [g5] at q
  -- the new plan is not dearer than the old one by more than `J`, so its start is not far behind the front in height
  have fl : (t.Γ.p t.o).2 ≤ -40 := by
    have η0 := Rm.η
    have a1 := P.real_ge S
    have a2 := (t.Γ.lip 5 t.o (t.n - t.o) (by omega)).2
    rw [show t.o + (t.n - t.o) = t.n by omega, ga, Nat.cast_sub tn.le] at a2
    have a3 : s.B.rr = advance 5 (s.B.Γ.p s.B.n) - s.B.top := by rw [← g5]; rfl
    have a4 := s.B.le_top ao le_rfl
    rw [g5] at a4
    have a5 : ((s.B.rr : ℤ) : ℝ) + ((advance 5 (s.B.Γ.p s.B.o) : ℤ) : ℝ) ≤ ((advance 5 (t.Γ.p t.o) : ℤ) : ℝ) + ((t.n : ℝ) - t.o) := by
      have : s.B.rr + advance 5 (s.B.Γ.p s.B.o) ≤ advance 5 (t.Γ.p t.o) + ((t.n : ℤ) - t.o) := by omega
      exact_mod_cast this
    have a6 : c.η * ((t.n : ℝ) - t.o) ≤ s.V + c.J + K := by rw [hη]; linarith
    have a7 : (t.n : ℝ) - t.o ≤ ((s.B.rr : ℤ) : ℝ) + c.n / 2097152 + (c.J + K) / c.η := by
      refine le_of_mul_le_mul_left ?_ η0
      rw [mul_add, mul_add, mul_div_cancel₀ _ η0.ne']; linarith
    have a8 : (40 : ℝ) ≤ ((advance 5 (t.Γ.p t.o) : ℤ) : ℝ) := by unfold av at lo; linarith
    have a8 : (40 : ℤ) ≤ advance 5 (t.Γ.p t.o) := by exact_mod_cast a8
    rw [adv_five] at a8; omega
  have down : ∀ i, y ≤ i → i ≤ t.o → (t.Γ.p i).2 ≤ -1 := fun i h1 h2 => by
    have q := (t.Γ.lip 5 i (t.o - i) (by omega)).2
    rw [show i + (t.o - i) = t.o by omega, adv_five, adv_five] at q
    omega
  let tag' : ℕ → ℕ := fun i => if i ≤ y ∧ i ≤ s.B.o then s.tag i else 6
  have g1 : ∀ i, i ≤ y → i ≤ s.B.o → tag' i = s.tag i := fun i a b => if_pos ⟨a, b⟩
  have g2 : ∀ i, y < i ∨ s.B.o < i → tag' i = 6 := fun i a => if_neg (by omega)
  have t1 : ∀ i, t.a ≤ i → i ≤ t.o → tag' i ≤ 6 := fun i i1 i2 => by
    simp only [tag']
    split_ifs with q
    · have := s.tag_le i (by omega) q.2; omega
    · exact le_rfl
  have t2 : ∀ i j, t.a ≤ i → i ≤ j → j ≤ t.o → tag' i ≤ tag' j := fun i j i1 i2 i3 => by
    simp only [tag']
    split_ifs with q q' q'
    · exact s.tag_mono i j (by omega) i2 q'.2
    · have := s.tag_le i (by omega) q.2; omega
    · omega
    · exact le_rfl
  have t6 : ∀ i, t.a ≤ i → i ≤ t.o → tag' i = 6 → (t.Γ.p i).2 ≤ -1 := fun i i1 i2 e => by
    by_cases h : i ≤ y ∧ i ≤ s.B.o
    · rw [same i h.1]; rw [g1 i h.1 h.2] at e; exact (le i (by omega) h.2).2 e
    · exact down i (by omega) i2
  have Sm := q3.unit way front
  have szt : ∀ i, t.a ≤ i → i ≤ t.o → ∀ j, av j (t.Γ.p i) ≤ c.n := fun i h1 h2 j => by
    rcases Nat.lt_or_ge i t.o with h | h
    · have := (abs_le.1 (Sm.chain i h1 h j)).2; linarith
    · obtain rfl : i = t.o := by omega
      have := (abs_le.1 (Sm.front j)).2; linarith
  by_cases hl : ∀ i, t.a ≤ i → i ≤ t.o → LeftK x (t.Γ.p i)
  · left
    obtain ⟨rt, T₀, T9, gT, xT⟩ := GoalK.keep k g5 hg way rr9 beh hl
    have lgF : (lawF f c.n).legal 6 (s.clock + 1) False s.late False ((f l T N : ℕ) : ℝ) t tag' () :=
      ⟨fun h => h.elim False.elim (fun h => absurd h (by norm_num)), fun _ _ => ⟨q1.unit (Or.inr g5) hg M g1 g2, q2.unit way, Sm, ⟨False.elim, fun h => absurd h.2.1 (by norm_num)⟩, l, T, N, S, rfl⟩⟩
    have lgK : (lawK c K Kf (lawF f c.n) x W).legal 6 (s.clock + 1) False s.late False ((f l T N : ℕ) : ℝ) t tag' ⟨sixState (Λ := lawF f c.n) P hη hK s p6 (hg.trans g5) pa S tag' t1 t2 () lgF, s.mark.past, L⟩ := by
      refine ⟨fun _ => ⟨rfl, rfl, Iff.rfl, rfl, rfl, rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩, fun h => h.elim, fun _ _ => ⟨⟨F.foot, F.zero, F.last.trans pa.symm, ?_, F.step, F.sec, F.size⟩, szt⟩, fun _ h => absurd h (by norm_num), fun _ h => absurd h (by norm_num),
        fun _ _ => ⟨fun i h1 h2 => ⟨hl i h1 h2, t6 i h1 h2⟩, rt, T₀, T9, gT, xT⟩, fun h => absurd h (by norm_num)⟩
      rw [g1 t.a (by omega) (by omega), ta]; exact F.tag
    exact ⟨sixState (Λ := lawK c K Kf (lawF f c.n) x W) P hη hK s p6 (hg.trans g5) pa S tag' t1 t2 _ lgK, ⟨by omega, p6.symm, fun h => h, rfl, way, unit_tag M g1 g2, fun h => Or.inl h, fun h => h⟩, rfl, rfl, rfl, rfl⟩
  · right
    push_neg at hl
    have hs := Nat.find_spec hl
    have hm : ∀ i, i < Nat.find hl → t.a ≤ i → i ≤ t.o → LeftK x (t.Γ.p i) := fun i h h1 h2 => by
      by_contra h3; exact Nat.find_min hl h ⟨h1, h2, h3⟩
    generalize Nat.find hl = j at hs hm
    obtain ⟨j1, j2, j3⟩ := hs
    have jn : ¬ (j ≤ y ∧ j ≤ s.B.o) := fun h => j3 (by rw [same j h.1]; exact (le j (by omega) h.2).1)
    have yj : y ≤ j := by omega
    have e0 : j - 1 + 1 = j := by omega
    have lj := hm (j - 1) (by omega) (by omega) (by omega)
    have dj := down j yj j2
    have dj' : (t.Γ.p (j - 1)).2 ≤ 0 := by
      rcases Nat.lt_or_ge (j - 1) y with h | h
      · rw [same (j - 1) (by omega), show j - 1 = s.B.o by omega]; omega
      · have := down (j - 1) h (by omega); omega
    have nb := t.Γ.nb (i := j - 1) (by omega)
    rw [e0] at nb
    obtain ⟨b, hb⟩ := (k.left_step nb lj dj' (by omega)).resolve_left j3
    have b1 : 1 ≤ b := by have q := congrArg Prod.snd hb; simp only [kn] at q; omega
    obtain ⟨P', m, M', q, G⟩ : ∃ (P : ℕ → ℤ × ℤ) (m M : ℕ) (q : ℕ → ℤ × ℤ), ∀ lost : Set (ℤ × ℤ), (∀ y ∈ lost, wind y q M = 0 ∧ ∀ i, i ≤ M → q i ≠ y) → Surrounds (fineCut (cutBy x P m)) lost (3 * c.n) M q := by
      rcases Nat.lt_or_ge (j - 1) y with h | h
      · obtain rfl : j = s.B.o + 1 := by omega
        have e : t.Γ.p (s.B.o + 1) = s.B.Γ.p (s.B.o + 1) := same _ (by omega)
        refine closed_board Rm k (by linarith) p6 R F (B' := s.B) g5 rfl rfl (tag' := s.tag) s.tag_mono (fun i h1 h2 => Or.inl ⟨h2, rfl, rfl⟩) (fun i h1 h2 => (le i h1 h2).2) (fun i h1 h2 n => ?_) b1 (e.symm.trans hb)
        rcases Nat.lt_or_ge s.B.o i with q | q
        · obtain rfl : i = s.B.o + 1 := by omega
          rw [← e]; exact szt _ j1 j2 n
        · exact sz i h1 q n
      · have rg : ∀ k, j - 1 ≤ k → k + 1 < t.n → t.Γ.D (k + 1) = t.Γ.D k ∨ t.Γ.D (k + 1) = t.Γ.D k - 1 := fun k k1 k2 => by
          rcases M with ⟨A, e⟩ | A
          · have en := A.n
            rw [A.D (k + 1) (by omega), A.D k (by omega)]; exact s.B.right k (by omega) (by omega)
          · exact A.right k (by omega) k2
        let B' : Board := { t with o := j - 1, a_le := by omega, o_lt := by omega, right := rg }
        refine closed_board Rm k (by linarith) p6 R F (B' := B') (hg.trans g5) ta pa (tag' := tag') (fun a b h1 h2 h3 => t2 a b h1 h2 (by have h3 : b ≤ j - 1 := h3; omega)) (fun i h1 h2 => ?_) (fun i h1 h2 => t6 i h1 (by have h2 : i ≤ j - 1 := h2; omega))
          (fun i h1 h2 => szt i h1 (by have h2 : i ≤ j - 1 + 1 := h2; omega)) b1 (by change t.Γ.p (j - 1 + 1) = _; rw [e0]; exact hb)
        by_cases c : i ≤ y ∧ i ≤ s.B.o
        · exact Or.inl ⟨c.2, same i c.1, g1 i c.1 c.2⟩
        · exact Or.inr (g2 i (by omega))
    have Sd := G {y | y ∈ L ∧ wind y q M' = 0 ∧ ∀ i, i ≤ M' → q i ≠ y} fun y hy => hy.2
    obtain ⟨u, u1, u2, u3, u4, u5, u6⟩ := seven_state s p6 Sd
    exact ⟨u, u1, u2, u3, u4, u5, P', m, M', q, by rw [u6]; exact Sd, u6⟩

end KagomeFront
