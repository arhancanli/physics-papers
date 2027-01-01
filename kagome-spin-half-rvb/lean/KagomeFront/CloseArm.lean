/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.MooredUnit
import KagomeFront.CloseEars

/-! # The closing with its arm named, for the one law `lawI`

* **`arm_blind`**: a fitting state (`fitArm`) stays fitting when more triangles are lost that cannot be seen from the region and from `e_0`.  `not_closed`: if one of them can be reached from `e_0`, no later state of phase 7 fits.  So `CloseR` with `fitArm` has no proof by runs of tries: the circuit may contain a lost cell.
* **`fitLost`**: `fitArm`, and the lost triangles are `Moored` at the points that the walk records.
* `closed_board'`, `next6'`: `closed_board`, `next6` of Close6 with the arm named (copied by a script, the end is new).  `nextI`, `touchI`: the next state in the law `lawI`; in phase 7 it carries the closed arm as memory, and the NEW board.
* `six_run`: the run of a unit in phase 6. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Finset Win

section blind
variable {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {W : ℤ} {I : Inv} {m : Model} {K₀ : Set Win.Step} {Ω : State c K Kf (lawI c K Kf Λ x W I) → Set (ℤ × ℤ)}

/-- `Y` cannot be seen from the region `Ω₀`, nor from `e_0` -/
structure Unseen (e₀ : Win.Step) (Ω₀ : Set (ℤ × ℤ)) (z : Cell) (Y : Set Tri) : Prop where
  win : ∀ X d, d < 6 → X ∈ Ω₀ → X + U d ∈ Ω₀ → z.Open X d → (⟨z.U ∪ Y, z.M⟩ : Cell).Open X d
  far : FarFrom e₀ Y

theorem arm_blind {s : State c K Kf (lawI c K Kf Λ x W I)} (p7 : s.ph ≠ 7) {u : Cell} (hu : u ∈ fitArm Ω K₀ m s) {Y : Set Tri} (h : Unseen m.e₀ (Ω s) u Y) : (⟨u.U ∪ Y, u.M⟩ : Cell) ∈ fitArm Ω K₀ m s := by
  obtain ⟨⟨F, ⟨⟨e, h1, h2, h3, h4, h5⟩, hk⟩, -⟩, co, ar⟩ := hu
  refine ⟨⟨⟨F.chain, F.only, F.whole, fun X d p a b => h.win X d ?_ a b (F.clear X d p a b), fun X d d6 a b n => F.right X d d6 a b fun o => n (h.win X d d6 a b o)⟩, ⟨⟨e, h1, h2, h3, h4, fun T hT hU => ?_⟩, hk⟩, fun e => absurd e p7⟩, co, ar⟩
  · obtain ⟨k, -, -, e, -⟩ := p; rw [e]; exact dir6_lt _
  · rcases hU with hU | hU
    · exact h5 T hT hU
    · rcases hT with hT | hT
      · exact h.far e h3 T hT hU
      · exact h.far m.e₀ (ends_self _) T hT hU

theorem not_closed {t : State c K Kf (lawI c K Kf Λ x W I)} (p7 : t.ph = 7) {u : Cell} {Y : Set Tri} {T : Tri} (hT : T ∈ Y) (h : Cell.Inside m.e₀ ⟨u.U ∪ Y, u.M⟩ T) : (⟨u.U ∪ Y, u.M⟩ : Cell) ∉ fitArm Ω K₀ m t := fun q => q.1.2.2 p7 T h (Or.inr hT)

/-- **the states that fit, with the memory of the arm and of the lost cells** -/
def fitLost (Ω : State c K Kf (lawI c K Kf Λ x W I) → Set (ℤ × ℤ)) (K₀ : Set Win.Step) (m : Model) (s : State c K Kf (lawI c K Kf Λ x W I)) : Set Cell := {u | u ∈ fitArm Ω K₀ m s ∧ Moored u s.mark.lost (3 * c.n)}

/-- what a fitting state has, for a board, a memory and lost points that are named -/
def Good (Ω₀ : Set (ℤ × ℤ)) (K₀ : Set Win.Step) (e₀ : Win.Step) (n : ℝ) (A : Past) (B : Board) (L : Set (ℤ × ℤ)) (u : Cell) : Prop :=
  FitsIn Ω₀ K₀ B u ∧ (Cell.Held e₀ u ∧ ∀ q ∈ K₀, q ∈ u.M) ∧ u.Coarse ∧ ArmIn u.M A.p A.e ∧ Moored u L (3 * n)

theorem fit_good {s : State c K Kf (lawI c K Kf Λ x W I)} (ns : ¬ s.start) {u : Cell} (h : u ∈ fitLost Ω K₀ m s) : Good (Ω s) K₀ m.e₀ c.n s.mark.past s.B s.mark.lost u := ⟨h.1.1.1, h.1.1.2.1, h.1.2.1, h.1.2.2 ns, h.2⟩

theorem good_fit {Ω₀ : Set (ℤ × ℤ)} {t : State c K Kf (lawI c K Kf Λ x W I)} (p7 : t.ph ≠ 7) (o : Ω t ⊆ Ω₀) {u : Cell} (h : Good Ω₀ K₀ m.e₀ c.n t.mark.past t.B t.mark.lost u) : u ∈ fitLost Ω K₀ m t :=
  ⟨⟨⟨h.1.mono o, h.2.1, fun e => absurd e p7⟩, h.2.2.1, fun _ => h.2.2.2.1⟩, h.2.2.2.2⟩

/-- **in phase 7**: the closed arm is cut, so the state is closed -/
theorem good_closed {Ω₀ : Set (ℤ × ℤ)} {t : State c K Kf (lawI c K Kf Λ x W I)} (p7 : t.ph = 7) (e0 : m.e₀ = ((0, 0), 1)) (o : Ω t ⊆ Ω₀) {N : ℕ} (kK : kSteps x N ⊆ K₀) (hN : c.n ≤ N) {A : Past} {u : Cell}
    (h : Good Ω₀ K₀ m.e₀ c.n A t.B t.mark.lost u) (a : ArmIn u.M t.mark.past.p t.mark.past.e) : u ∈ fitLost Ω K₀ m t := by
  obtain ⟨M, q, H⟩ := t.legal.2.2.2 p7
  exact ⟨⟨⟨h.1.mono o, h.2.1, fun _ => by rw [e0]; exact closed_arm H hN (fun q hq => h.2.1.2 q (kK hq)) a h.2.2.2.2⟩, h.2.2.1, fun _ => a⟩, h.2.2.2.2⟩
end blind

/-! ## The run of a unit -/

/-- **what a unit in phase 6 needs of the model**: numbers `fs`, boards `Rs i` after the loss of the step `i` (`Z`: the fitting states) -/
structure UnitSix (Ω₀ : Set (ℤ × ℤ)) (K₀ : Set Win.Step) (m : Model) (Z : Set Cell) (A : Past) (B : Board) (fs : List ℝ) (Rs : Fin 7 → Board) : Prop where
  six : fs.length ≤ 6
  two : 3 < fs.length → B.o + 1 < B.n
  room : ∀ i, i < fs.length → B.beg i ∈ Ω₀ ∧ B.beg i + U (dir6 (B.Γ.D B.o)) ∈ Ω₀
  opn : ∀ u ∈ Z, ∀ i, i < fs.length → Win.stp (B.stepAt i).1 (B.stepAt i).2 ∉ (u.cuts (B.steps i)).M
  away : ∀ u ∈ Z, ∀ i, i < fs.length → FarFrom m.e₀ ((u.cuts (B.steps i)).win (B.stepAt i))
  keep : ∀ u ∈ Z, ∀ i, i < fs.length → ∀ q ∈ K₀, (u.cuts (B.steps i)).Kept (B.stepAt i) q
  num : ∀ u ∈ Z, ∀ i (h : i < fs.length), m.Num (u.cuts (B.steps i)) (B.stepAt i) fs[i]
  loss : ∀ i : Fin 7, (i : ℕ) < fs.length → Geo B (Rs i) i
  off : ∀ i : Fin 7, (i : ℕ) < fs.length → (Rs i).Off K₀
  arm : ∀ u ∈ Z, ∀ i, i < fs.length → ∀ q ∈ armSteps A.p A.e, (u.cuts (B.steps i)).Kept (B.stepAt i) q

theorem six_run {Ω₀ : Set (ℤ × ℤ)} {K₀ : Set Win.Step} {m : Model} {Z : Set Cell} {A : Past} {B B₆ : Board} {fs : List ℝ} {Rs : Fin 7 → Board} {n : ℝ} {L : Set (ℤ × ℤ)} (hZ : ∀ u ∈ Z, Good Ω₀ K₀ m.e₀ n A B L u) (S : UnitSix Ω₀ K₀ m Z A B fs Rs)
    {Ω₆ : Set (ℤ × ℤ)} (win : ∀ u ∈ Z, FitsIn Ω₆ K₀ B₆ (u.cuts (B.steps fs.length))) :
    ∀ u ∈ Z, ∃ ws ls, m.ens.Run u ws fs ls (u.cuts (B.steps fs.length)) ∧ (∀ (i : Fin 7) (hi : (i : ℕ) < ls.length), Good Ω₀ K₀ m.e₀ n A (Rs i) (L ∪ {lostPt B i}) ls[(i : ℕ)]) ∧ Good Ω₆ K₀ m.e₀ n A B₆ L (u.cuts (B.steps fs.length)) := by
  intro u hu
  obtain ⟨F, ⟨he, hk⟩, co, ar, mo⟩ := hZ u hu
  have s6 := S.six
  have tk : ∀ i, i ≤ fs.length → (B.steps fs.length).take i = B.steps i := fun i hi => by
    unfold Board.steps; rw [← List.map_take, List.take_range, min_eq_left hi]
  have ln : (B.steps fs.length).length = fs.length := by simp [Board.steps]
  have gt : ∀ i (h : i < (B.steps fs.length).length), (B.steps fs.length)[i] = B.stepAt i := fun i h => by simp [Board.steps]
  have held : ∀ i, Cell.Held m.e₀ (u.cuts (B.steps i)) := fun i => he.mono (Cell.cuts_U _ _) fun x hx => (Cell.mem_cuts _ _).2 (Or.inl hx)
  have cl : ∀ i, i < fs.length → (u.cuts (B.steps i)).Clear (B.stepAt i) := fun i hi => F.clear_unit (by omega) (fun i3 => S.two (by omega)) (S.room i hi).1 (S.room i hi).2
  obtain ⟨mo1, mo2⟩ := moored_unit co B s6 S.two (fun i hi => ⟨(cl i hi).tri, S.opn u hu i hi⟩) mo
  refine ⟨B.steps fs.length, Cell.losts u (B.steps fs.length), Model.run m _ _ u (by simp [Board.steps]) fun i h1 h2 => ?_, fun i hi => ?_, win u hu, ⟨held _, fun x hx => (Cell.mem_cuts _ _).2 (Or.inl (hk x hx))⟩, co.cuts B _, armIn_cuts ar _, mo1 _ le_rfl⟩
  · have hi : i < fs.length := by rwa [ln] at h1
    rw [tk i hi.le, gt i h1]
    exact ⟨⟨cl i hi, S.opn u hu i hi, fun T hT e => S.away u hu i hi m.e₀ (ends_self _) T e hT⟩, S.num u hu i hi⟩
  · have hi' : (i : ℕ) < fs.length := by rwa [Cell.losts_length, ln] at hi
    rw [Cell.losts_get, tk i hi'.le, gt]
    exact ⟨F.lose (S.loss i hi') (S.off i hi'), ⟨(held _).lose (S.away u hu i hi'), fun x hx => ⟨(Cell.mem_cuts _ _).2 (Or.inl (hk x hx)), S.keep u hu i hi' x hx⟩⟩, (co.cuts B i).lose _, armIn_lose (armIn_cuts ar _) (S.arm u hu i hi'), mo2 i hi'⟩

/-- the two edges that a unit tries are cut when it is completed -/
theorem edge_tried (z : Cell) (B : Board) {n : ℕ} : (3 ≤ n → EdgeIn (z.cuts (B.steps n)).M (B.Γ.p B.o) (B.Γ.p (B.o + 1))) ∧ (6 ≤ n → EdgeIn (z.cuts (B.steps n)).M (B.Γ.p (B.o + 1)) (B.Γ.fin B.o)) := by
  constructor <;> intro hn d hd e q hq
  · rw [next_eq] at e
    obtain rfl := U_inj _ (dir6_lt _) d hd (add_left_cancel e)
    obtain ⟨r, r3, h⟩ := fine_iff.1 hq
    exact (Cell.mem_cuts _ _).2 (Or.inr ⟨B.stepAt r, List.mem_map.2 ⟨r, List.mem_range.2 (by omega), rfl⟩, by rw [stepAt_first r3]; exact h⟩)
  · rw [fin_eq] at e
    obtain rfl := U_inj _ (dir6_lt _) d hd (add_left_cancel e)
    obtain ⟨r, r3, h⟩ := fine_iff.1 hq
    exact (Cell.mem_cuts _ _).2 (Or.inr ⟨B.stepAt (3 + r), List.mem_map.2 ⟨3 + r, List.mem_range.2 (by omega), rfl⟩, by rw [stepAt_second r3]; exact h⟩)

/-! ## The next state -/

variable {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {w W : ℤ} {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ}

/-- `closed_board` with the arm named -/
theorem closed_board' (Rm : Room c K Kf) (k : KLine x w) (hn : 1048576 ≤ c.n) {s : State c K Kf Λ} (p6 : s.ph = 6) (R : Round s) {A : Past} (F : A.Fits x c.n s.B s.tag) {B' : Board} (g' : B'.g = 5) (ea : B'.a = s.B.a) (pa : B'.Γ.p B'.a = s.B.Γ.p s.B.a) {tag' : ℕ → ℕ}
    (mono : ∀ i j, B'.a ≤ i → i ≤ j → j ≤ B'.o → tag' i ≤ tag' j) (old : ∀ i, B'.a ≤ i → i ≤ B'.o → (i ≤ s.B.o ∧ B'.Γ.p i = s.B.Γ.p i ∧ tag' i = s.tag i) ∨ tag' i = 6)
    (low : ∀ i, B'.a ≤ i → i ≤ B'.o → tag' i = 6 → (B'.Γ.p i).2 ≤ -1) (sz : ∀ i, B'.a ≤ i → i ≤ B'.o + 1 → ∀ j, av j (B'.Γ.p i) ≤ c.n) {b : ℕ} (b1 : 1 ≤ b) (vb : B'.Γ.p (B'.o + 1) = kn x b) :
    ∃ (M : ℕ) (q : ℕ → ℤ × ℤ), ∀ lost : Set (ℤ × ℤ), (∀ y ∈ lost, wind y q M = 0 ∧ ∀ i, i ≤ M → q i ≠ y) → Surrounds (fineCut (cutBy x (A.arm B' (B'.Γ.p (B'.o + 1))) (A.len B'))) lost (3 * c.n) M q := by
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
  exact ⟨_, _, fun lost out => fine_surrounds H out⟩

/-- `next6` with the arm named -/
theorem next6' (Rm : Room c K Kf) (P : Fare f η) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (k : KLine x w) (hn : 73 * 1048576 ≤ c.n) (s : State c K Kf (lawK c K Kf (lawF f c.n) x W)) (p6 : s.ph = 6) (ns : ¬ s.start) (R : Round s)
    (front : ∀ j, |av j (s.B.Γ.p s.B.o)| ≤ c.n / 2) (deep : (s.B.Γ.p s.B.o).2 ≤ -73) (lo : c.n / 1048576 ≤ av 5 (s.B.Γ.p s.B.o))
    (hX : s.V - c.η * ((s.B.rr : ℤ) : ℝ) ≤ c.η * c.n / 2097152) (hc : (c.J + K) / c.η + 40 ≤ c.n / 2097152) (r : s.B.Result) (r1 : (r.fare f : ℝ) ≤ s.V + c.J) (L : Set (ℤ × ℤ)) :
    (∃ t : State c K Kf (lawK c K Kf (lawF f c.n) x W), UnitMove s t ∧ t.V = (r.fare f : ℝ) ∧ t.B = r.t ∧ t.mark.past = s.mark.past ∧ t.mark.lost = L) ∨
    ∃ B' : Board, r.t.a = B'.a ∧ B'.Γ.p B'.a = s.B.Γ.p s.B.a ∧ B'.o + 1 ≤ r.t.o ∧ (∀ i, i ≤ B'.o + 1 → B'.Γ.p i = r.t.Γ.p i) ∧ ∃ (M : ℕ) (q : ℕ → ℤ × ℤ), ∀ lost : Set (ℤ × ℤ), (∀ y ∈ lost, wind y q M = 0 ∧ ∀ i, i ≤ M → q i ≠ y) →
      Surrounds (fineCut (cutBy x (s.mark.past.arm B' (B'.Γ.p (B'.o + 1))) (s.mark.past.len B'))) lost (3 * c.n) M q := by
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
    rcases Nat.lt_or_ge (j - 1) y with h | h
    · obtain rfl : j = s.B.o + 1 := by omega
      have e : t.Γ.p (s.B.o + 1) = s.B.Γ.p (s.B.o + 1) := same _ (by omega)
      refine ⟨s.B, ta, rfl, j2, fun i hi => (same i (by omega)).symm, ?_⟩
      refine closed_board' Rm k (by linarith) p6 R F (B' := s.B) g5 rfl rfl (tag' := s.tag) s.tag_mono (fun i h1 h2 => Or.inl ⟨h2, rfl, rfl⟩) (fun i h1 h2 => (le i h1 h2).2) (fun i h1 h2 n => ?_) b1 (e.symm.trans hb)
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
      refine ⟨B', rfl, pa, (by change j - 1 + 1 ≤ t.o; omega), fun i _ => rfl, ?_⟩
      refine closed_board' Rm k (by linarith) p6 R F (B' := B') (hg.trans g5) ta pa (tag' := tag') (fun a b h1 h2 h3 => t2 a b h1 h2 (by have h3 : b ≤ j - 1 := h3; omega)) (fun i h1 h2 => ?_) (fun i h1 h2 => t6 i h1 (by have h2 : i ≤ j - 1 := h2; omega))
        (fun i h1 h2 => szt i h1 (by have h2 : i ≤ j - 1 + 1 := h2; omega)) b1 (by change t.Γ.p (j - 1 + 1) = _; rw [e0]; exact hb)
      by_cases c : i ≤ y ∧ i ≤ s.B.o
      · exact Or.inl ⟨c.2, same i c.1, g1 i c.1 c.2⟩
      · exact Or.inr (g2 i (by omega))

variable {I : Inv} {m : Model} {K₀ : Set Win.Step} {Ω : State c K Kf (lawI c K Kf (lawF f c.n) x W I) → Set (ℤ × ℤ)}

/-- **every circuit made of steps of the arm `P` and of `K'` has the points `L` outside** -/
def OutC (x : ℕ → ℤ) (n : ℝ) (P : ℕ → ℤ × ℤ) (e : ℕ) (L : Set (ℤ × ℤ)) : Prop := ∀ M q, Surrounds (fineCut (cutBy x P e)) ∅ (3 * n) M q → ∀ y ∈ L, wind y q M = 0 ∧ ∀ i, i ≤ M → q i ≠ y

/-- a state of phase 7 with any board `B'` on the same side and the closed arm as memory -/
def State.sevenB (s : State c K Kf (lawI c K Kf Λ x W I)) (p6 : s.ph = 6) (B' : Board) (g : B'.g = s.B.g) (A : Past) (L : Set (ℤ × ℤ)) (h : ∃ (M : ℕ) (q : ℕ → ℤ × ℤ), Surrounds (fineCut (cutBy x A.p A.e)) L (3 * c.n) M q) : State c K Kf (lawI c K Kf Λ x W I) where
  ph := 7
  clock := s.clock
  start := False
  late := False
  turn := False
  V := s.V
  B := B'
  tag := fun _ => 0
  dir_eq := by rw [g, s.dir_eq, if_neg (by omega), if_neg (by norm_num)]
  below := fun h => absurd h (by norm_num)
  above := fun _ h => absurd h (by norm_num)
  cost_ge := fun _ h => absurd h (by norm_num)
  cost_last := fun _ h => absurd h (by norm_num)
  late_of := fun h => absurd h (by norm_num)
  turn_late := fun h => h
  tag_le := fun _ _ _ => Nat.zero_le _
  tag_mono := fun _ _ _ _ _ => le_rfl
  mark := (⟨s.mark.low, A, L⟩ : Mem c K Kf Λ)
  legal := ⟨⟨fun h => absurd h (by norm_num), fun h => h.elim, fun _ h => absurd h (by norm_num), fun _ h => absurd h (by norm_num), fun _ h => absurd h (by norm_num), fun _ h => absurd h (by norm_num), fun _ => ⟨A.p, A.e, h⟩⟩, fun h => h.elim,
      fun _ h => absurd h (by norm_num), fun _ => h⟩
  fresh := fun h => absurd h (by norm_num)

/-- **what the invariant of the lost points has to give for a result of a unit in phase 6** (new board `t`, recorded points `L`): it holds again, or the circuit that the new chain closes has all of them outside -/
structure Hold6 (s : State c K Kf (lawI c K Kf Λ x W I)) (t : Board) (L : Set (ℤ × ℤ)) : Prop where
  keep : ∀ t' : State c K Kf (lawK c K Kf Λ x W), UnitMove s.toL t' → t'.B = t → t'.mark.past = s.mark.past → t'.mark.lost = L → I t'.ph t'.mark.past t'.B t'.mark.lost
  out : ∀ B' : Board, t.a = B'.a → B'.o + 1 ≤ t.o → (∀ i, i ≤ B'.o + 1 → B'.Γ.p i = t.Γ.p i) → OutC x c.n (s.mark.past.arm B' (B'.Γ.p (B'.o + 1))) (s.mark.past.len B') L

/-- **the next state for a result of a unit** -/
theorem nextI (Rm : Room c K Kf) (P : Fare f η) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (k : KLine x w) (hn : 73 * 1048576 ≤ c.n) (s : State c K Kf (lawI c K Kf (lawF f c.n) x W I)) (p6 : s.ph = 6) (ns : ¬ s.start) (R : Round s.toL)
    (front : ∀ j, |av j (s.B.Γ.p s.B.o)| ≤ c.n / 2) (deep : (s.B.Γ.p s.B.o).2 ≤ -73) (lo : c.n / 1048576 ≤ av 5 (s.B.Γ.p s.B.o)) (hX : s.V - c.η * ((s.B.rr : ℤ) : ℝ) ≤ c.η * c.n / 2097152) (hc : (c.J + K) / c.η + 40 ≤ c.n / 2097152)
    (r : s.B.Result) (r1 : (r.fare f : ℝ) ≤ s.V + c.J) (L : Set (ℤ × ℤ)) (h : Hold6 s r.t L) (e0 : m.e₀ = ((0, 0), 1)) {N : ℕ} (kK : kSteps x N ⊆ K₀) (hN : c.n ≤ N) (small : ∀ t, UnitMove s t ∨ t.ph = 7 → Ω t ⊆ Ω s) :
    ∃ t : State c K Kf (lawI c K Kf (lawF f c.n) x W I), ((UnitMove s t ∧ t.V = (r.fare f : ℝ)) ∨ (t.ph = 7 ∧ ¬ t.start ∧ t.V = s.V)) ∧ ∀ u, Good (Ω s) K₀ m.e₀ c.n s.mark.past r.t L u → u ∈ fitLost Ω K₀ m t := by
  rcases next6' Rm P hη hK k hn s.toL p6 ns R front deep lo hX hc r r1 L with ⟨t, M, e1, e2, e3, e4⟩ | ⟨B', b1, pa, b2, b3, M, q, G⟩
  · have p : t.ph = s.ph := M.ph
    let t' := t.toI (I := I) (fun h' => absurd h' M.start) (fun _ _ => h.keep t M e2 e3 e4) (by omega)
    have M' : UnitMove s t' := M.toI _ _ _
    refine ⟨t', Or.inl ⟨M', e1⟩, fun u hu => good_fit (Ω₀ := Ω s) (by change t.ph ≠ 7; omega) (small _ (Or.inl M')) ?_⟩
    change Good _ _ _ _ t.mark.past t.B t.mark.lost u
    rw [e2, e3, e4]; exact hu
  · have SL := G L (h.out B' b1 b2 b3 M q (G ∅ fun z hz => hz.elim))
    refine ⟨s.sevenB p6 r.t r.g ⟨s.mark.past.len B', s.mark.past.arm B' (B'.Γ.p (B'.o + 1)), fun _ => 0⟩ L ⟨M, q, SL⟩, Or.inr ⟨rfl, fun h => h, rfl⟩, fun u hu => good_closed (A := s.mark.past) (Ω₀ := Ω s) rfl e0 (small _ (Or.inr rfl)) kK hN hu ?_⟩
    have ab := B'.a_le
    have ed : ∀ i, r.t.a ≤ i → i < r.t.o → EdgeIn u.M (r.t.Γ.p i) (r.t.Γ.p (i + 1)) := fun i a b => edge_chain hu.1.chain a b
    have F := (s.toL.legal.2.2.1 ns (by change s.ph ≤ 6; omega)).1
    exact arm_cut (A := s.mark.past) (F.last.trans pa.symm) hu.2.2.2.1 (fun i i1 i2 => by rw [b3 i (by omega), b3 (i + 1) (by omega)]; exact ed i (by omega) (by omega)) (by rw [b3 (B'.o + 1) le_rfl, b3 B'.o (by omega)]; exact ed _ (by omega) (by omega))

/-- **the state after a completed unit that touches `K'`**: with its first edge (`i₀ = o`), or with its second edge or overshoot (`i₀ = o + 1`) -/
theorem touchI (Rm : Room c K Kf) (k : KLine x w) (hn : 1048576 ≤ c.n) (s : State c K Kf (lawI c K Kf Λ x W I)) (p6 : s.ph = 6) (ns : ¬ s.start) (R : Round s.toL) (front : ∀ j, |av j (s.B.Γ.p s.B.o)| ≤ c.n / 2) (deep : (s.B.Γ.p s.B.o).2 ≤ -73)
    {Ω : State c K Kf (lawI c K Kf Λ x W I) → Set (ℤ × ℤ)} (e0 : m.e₀ = ((0, 0), 1)) {N : ℕ} (kK : kSteps x N ⊆ K₀) (hN : c.n ≤ N) {Ω₆ : Set (ℤ × ℤ)} (small : ∀ t : State c K Kf (lawI c K Kf Λ x W I), t.ph = 7 → Ω t ⊆ Ω₆) {i₀ : ℕ} (i1 : s.B.o ≤ i₀) (i2 : i₀ ≤ s.B.o + 2) (i3 : i₀ < s.B.n)
    {v : ℤ × ℤ} (nv : Nb (s.B.Γ.p i₀) v) {b : ℕ} (vb : v = kn x b) (B₆ : Board) (g6 : B₆.g = s.B.g) {L : Set (ℤ × ℤ)} (out : OutC x c.n (s.mark.past.arm (s.B.upTo i₀ i1 i3) v) (s.mark.past.len (s.B.upTo i₀ i1 i3)) L) :
    ∃ t : State c K Kf (lawI c K Kf Λ x W I), (t.ph = 7 ∧ ¬ t.start ∧ t.V = s.V) ∧ ∀ u, Good Ω₆ K₀ m.e₀ c.n s.mark.past B₆ L u → (∀ i, s.B.a ≤ i → i < i₀ → EdgeIn u.M (s.B.Γ.p i) (s.B.Γ.p (i + 1))) → EdgeIn u.M (s.B.Γ.p i₀) v → u ∈ fitLost Ω K₀ m t := by
  obtain ⟨F, sz⟩ := s.toL.legal.2.2.1 ns (by change s.ph ≤ 6; omega)
  have le := (s.toL.legal.2.2.2.2.2.1 ns p6).1
  obtain ⟨M, q, G⟩ := closed_end_arm Rm k hn (s := s.toL) p6 R F (fun i h1 h2 => (le i h1 h2).2) sz front deep i1 i2 i3 nv vb
  have SL := G L (out M q (G ∅ fun z hz => hz.elim))
  exact ⟨s.sevenB p6 B₆ g6 ⟨s.mark.past.len (s.B.upTo i₀ i1 i3), s.mark.past.arm (s.B.upTo i₀ i1 i3) v, fun _ => 0⟩ L ⟨M, q, SL⟩, ⟨rfl, fun h => h, rfl⟩, fun u hu ch la =>
    good_closed (A := s.mark.past) (Ω₀ := Ω₆) rfl e0 (small _ rfl) kK hN hu (arm_cut (A := s.mark.past) (B := s.B.upTo i₀ i1 i3) F.last hu.2.2.2.1 ch la)⟩

end KagomeFront

#print axioms KagomeFront.nextI
#print axioms KagomeFront.touchI
#print axioms KagomeFront.six_run
