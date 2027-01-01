/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.SideInv
import KagomeFront.LastGeo
import KagomeFront.FailOver
import KagomeFront.LegalFirst
import KagomeFront.Strand
import KagomeFront.PtLeftM

/-! # THE INVARIANT `I` of all fields of KagomeFront/Fields.lean

`InvW x n`: for a line with the line `K' = x` and the size `n` put `I := InvW x n`.  Numbers I1 to I20: Which field uses which clause:
It says only what the LAW of a state does not say.  Already in the law (`lawK`, `lawF`): `Board.Fine` (I1, I1e, I4), `Tagged` (I3), `Base` (I5), `Past.Fits` (sectors of the memory), chain left of `K'` in the phases 5 and 6 (I9),
in phase 6 the end of the plan nine columns behind `K'` and the target line nine rows below the chain (I17, I18).  The distances of the FRONT (I13) are `Sector` in `State.Typical` and `Round`.
Not a clause: the core (I10) follows from these distances, so its radius does not occur here; the flag `back` (TEXT_CHANGES 34, 40) speaks of the dead nodes of ONE loss: it is used up in `Geo.whole`, and between two losses `FitsInZ.whole` carries what is left of it;
`right` and `only` (text l. 346: nothing lost or cut meets the closure of L) speak of cells, so the fitting states carry them (`FitsInZ`), here only the recorded POINTS occur, and in the closed form: a hanging point is an inner point of the star of a node on the right, so it is not on the path.
The circuit may close with A = B: no clause speaks of two different nodes of `K'`. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

/-- farther than `n` from `e_0` (fine coordinates): outside of every circuit -/
def PtFar (n : ℝ) (y : ℤ × ℤ) : Prop := ∃ j : ℤ, 3 * n < av j y

/-- a fine point strictly on the right of `K'` (nothing is asked above row 0) -/
def PtRight (x : ℕ → ℤ) (y : ℤ × ℤ) : Prop := ∀ m : ℕ, y.2 = -(m : ℤ) → kf x m < y.1

/-- a coarse node strictly on the right of `K'` -/
def NodeRight (x : ℕ → ℤ) (v : ℤ × ℤ) : Prop := ∀ j : ℕ, v.2 = -(j : ℤ) → x j < v.1

/-- `y` is an inner point of an edge with an end on the right side of the board -/
def HangE (B : Board) (y : ℤ × ℤ) : Prop := ∃ (X : ℤ × ℤ) (e : ℤ), B.Right (X + u e) ∧ (y = third X (X + u e) 1 ∨ y = third X (X + u e) 2)

/-- `y` is an inner point of the star of a node on the right side (corners of lost cells of earlier tries) -/
def Hang (B : Board) (y : ℤ × ℤ) : Prop := ∃ X : ℤ × ℤ, B.Right X ∧ ∀ j : ℤ, advance j (y - tr X) ≤ 2

/-- as `HangE`; from phase 5 on the edge lies between the top row and the row of the target line (`SideP`) -/
def HangR (ph : ℕ) (B : Board) (y : ℤ × ℤ) : Prop := ∃ (X : ℤ × ℤ) (e : ℤ), B.Right (X + u e) ∧ (5 ≤ ph → (B.Γ.p B.n).2 ≤ X.2 ∧ X.2 ≤ (B.Γ.p 0).2) ∧ (y = third X (X + u e) 1 ∨ y = third X (X + u e) 2)

/-- the nodes of the chain behind `p_a` and the ends of the older lines at its corners: after a loss the chain consists of such nodes -/
def Board.Ends (B : Board) (v : ℤ × ℤ) : Prop := (∃ k, B.a < k ∧ k ≤ B.o ∧ v = B.Γ.p k) ∨ ∃ k, B.a ≤ k ∧ k < B.o ∧ B.Γ.D (k + 1) ≠ B.Γ.D k ∧ v = B.Γ.fin k

/-- where the fronts of the phases 4 to 6 are, with a margin: the sectors of the phases 4 and 5, half as deep; below `e_0` up to `K'` -/
def LateZ (x : ℕ → ℤ) (n : ℝ) (v : ℤ × ℤ) : Prop := n / 2097152 ≤ av 3 v ∧ n / 2097152 ≤ av 4 v ∨ n / 2097152 ≤ av 5 v ∧ v ∈ NearK x

/-- the coarse edges of which a later circuit can consist: `K'`, memory, chain, older lines, and every edge in `LateZ` -/
def cutZ (x : ℕ → ℤ) (n : ℝ) (A : Past) (B : Board) (v v' : ℤ × ℤ) : Prop :=
  cutBy x A.p A.e v v' ∨ (∃ k, B.a ≤ k ∧ k < B.o ∧ (v = B.Γ.p k ∧ v' = B.Γ.p (k + 1) ∨ B.Γ.D (k + 1) ≠ B.Γ.D k ∧ v = B.Γ.p (k + 1) ∧ v' = B.Γ.fin k)) ∨ Nb v v' ∧ LateZ x n v ∧ LateZ x n v'

/-- **no closed curve of such edges goes round `y` or through it** (I6, I16 for the points that were lost before the memory was cut off).  `1 ≤ M`: a curve without an edge is no curve. -/
def NoCurve (x : ℕ → ℤ) (n : ℝ) (A : Past) (B : Board) (y : ℤ × ℤ) : Prop :=
  ∀ (M : ℕ) (q : ℕ → ℤ × ℤ), 1 ≤ M → q M = q 0 → (∀ i, i < M → Nb (q i) (q (i + 1)) ∧ (fineCut (cutZ x n A B) (q i) (q (i + 1)) ∨ fineCut (cutZ x n A B) (q (i + 1)) (q i))) → wind y q M = 0 ∧ ∀ i, i ≤ M → q i ≠ y

/-- **THE INVARIANT.**  `ph`: phase, `A`: memory, `B`: board, `L`: recorded points -/
structure InvW (x : ℕ → ℤ) (n : ℝ) (ph : ℕ) (A : Past) (B : Board) (L : Set (ℤ × ℤ)) : Prop where
  /-- I3a.  Use: field `low`; premise of `QLow`, so of `Geo` in `keep`, `six`, `sees` -/
  low : B.Low
  /-- the memory is empty until `g = 4` is fixed.  Use: `six` (`arm`), `turn` -/
  mem0 : ph ≤ 3 → A.e = 0
  /-- I9, I11: chain and ends of older lines strictly right of `K'`.  Use: `turn` 0 to 1 (the base path from below is `K'`) and 3 to 4 (`memR`, `memO`) -/
  right : ph ≤ 3 → ∀ v, B.Ends v → NodeRight x v
  /-- I5: the base path of the phases 1 to 3 is not on the right of `K'` in the rows that count.  Use: `turn` 3 to 4 (`NoCurve` for points below row 0) -/
  base : 1 ≤ ph → ph ≤ 3 → ∀ i, i ≤ B.a → ∀ j : ℕ, (B.Γ.p i).2 = -(j : ℤ) → (j : ℝ) ≤ n + 2 → (B.Γ.p i).1 ≤ x j
  /-- I6, I9: a recorded point lies right of `K'` and hangs on the right side; `Hang` for the cells of earlier tries, all below row 0.  Use: `turn` (all raises up to 4) -/
  lostR : ph ≤ 3 → ∀ y ∈ L, PtFar n y ∨ PtRight x y ∧ (HangE B y ∨ y.2 < 0 ∧ Hang B y)
  /-- I5, decision (1): the chain begins on the column `x = 0` above `e_0`.  Use: `turn` 4 to 5 (base path), `sees` (`pa` of `side_out`) -/
  col : 4 ≤ ph → (B.Γ.p B.a).1 = 0 ∧ 1 ≤ (B.Γ.p B.a).2
  /-- I12: the memory was cut in the phases 0 to 2, so with `Past.Fits.sec` it is far from the fronts of the phases 4 to 6.  Use: `six`, `sees` (`arm`), `turn` -/
  tags : 4 ≤ ph → ∀ i, i ≤ A.e → A.t i ≤ 2
  /-- I12: and right of `K'`, but for its foot `A`.  Use: `six`, `sees` (`arm`, closing) -/
  memR : 4 ≤ ph → ∀ i, 1 ≤ i → i ≤ A.e → NodeRight x (A.p i)
  /-- I12 in the form that `side_out` and `arm_kept` ask for -/
  memO : 4 ≤ ph → MemOut x A
  /-- I1, I1e: memory apart from chain and ends.  Use: `sees` (`apart` of `side_out`) -/
  apart : 4 ≤ ph → ∀ i, i ≤ A.e → ∀ v, B.Ends v → A.p i ≠ v
  /-- I6, I16, I18: a recorded point is far, or no later circuit can go round it, or it lies on the left and hangs on the right side of the board, or (phase 6) it lies below the target line.  Use: `sees` (`out` of `Hold6`, closing) -/
  lostL : 4 ≤ ph → ∀ y ∈ L, PtFar n y ∨ NoCurve x n A B y ∨ PtLeftM A x y ∧ (HangR ph B y ∨ ph = 6 ∧ y.2 < 3 * (B.Γ.p B.n).2)

/-! ## Use of the clauses -/

/-- **the field `low`** -/
theorem low_I {x : ℕ → ℤ} {n : ℝ} : ∀ ph A B L, InvW x n ph A B L → B.Low := fun _ _ _ _ h => h.low

/-- `NoCurve` gives `OutC`: every circuit of such edges has `y` outside -/
theorem NoCurve.out {x : ℕ → ℤ} {n r : ℝ} {A : Past} {B : Board} {y : ℤ × ℤ} (h : NoCurve x n A B y) {cut : ℤ × ℤ → ℤ × ℤ → Prop} (sub : ∀ a b, cut a b → cutZ x n A B a b) {M : ℕ} {q : ℕ → ℤ × ℤ} (S : Surrounds (fineCut cut) ∅ r M q) :
    wind y q M = 0 ∧ ∀ i, i ≤ M → q i ≠ y := by
  have mono : ∀ v v', fineCut cut v v' → fineCut (cutZ x n A B) v v' := fun v v' ⟨a, b, ρ, c, r0, r2, e, e'⟩ => ⟨a, b, ρ, sub a b c, r0, r2, e, e'⟩
  have M1 : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with e | e
    · have := S.round; subst e; simp [wind] at this
    · exact e
  exact h M q M1 S.closed fun i hi => ⟨(S.edge i hi).1, (S.edge i hi).2.imp (mono _ _) (mono _ _)⟩

/-- phase 5 or 6: -/
theorem HangR.side {x : ℕ → ℤ} {ph : ℕ} {B : Board} {y : ℤ × ℤ} (h : HangR ph B y) (p : 5 ≤ ph) (l : LeftY x y) : SideP x B y := by
  obtain ⟨X, e, r, a, t⟩ := h
  exact ⟨l, X, e, r, (a p).1, (a p).2, t⟩

/-- hanging survives when the right side grows (`Geo.grow`, a loss; `right_go`, a completed unit) -/
theorem HangE.grow {B t : Board} {y : ℤ × ℤ} (h : HangE B y) (g : ∀ v, B.Right v → t.Right v) : HangE t y := by obtain ⟨X, e, r, a⟩ := h; exact ⟨X, e, g _ r, a⟩
theorem Hang.grow {B t : Board} {y : ℤ × ℤ} (h : Hang B y) (g : ∀ v, B.Right v → t.Right v) : Hang t y := by obtain ⟨X, r, a⟩ := h; exact ⟨X, g _ r, a⟩

/-- **step (f): the invariant of phase 5 survives the cut of the plan** (`hI` of `last_geo`); a point whose edge is not above the new line lies below it -/
theorem cut_I {x : ℕ → ℤ} {n : ℝ} (A : Past) (B t : Board) (L : Set (ℤ × ℤ)) (h : InvW x n 5 A B L) (c : CutOff B t) : InvW x n 6 A t L := by
  have en : ∀ v, t.Ends v ↔ B.Ends v := fun v => by unfold Board.Ends Walk.fin; simp only [c.a, c.o, c.p, c.D]
  have cz : cutZ x n A t = cutZ x n A B := by funext v v'; unfold cutZ Walk.fin; simp only [c.a, c.o, c.p, c.D]
  refine ⟨?_, fun q => absurd q (by norm_num), fun q => absurd q (by norm_num), fun _ q => absurd q (by norm_num), fun q => absurd q (by norm_num), fun _ => ?_, fun _ => h.tags (by norm_num), fun _ => h.memR (by norm_num), fun _ => h.memO (by norm_num),
    fun _ i hi v hv => h.apart (by norm_num) i hi v ((en v).1 hv), fun _ y hy => ?_⟩
  · have := h.low; unfold Board.Low at this ⊢; rw [c.a, c.D, c.g']; rwa [c.g] at this
  · rw [c.a, c.p]; exact h.col (by norm_num)
  · rcases h.lostL (by norm_num) y hy with q | q | ⟨l, q | ⟨q, -⟩⟩
    · exact Or.inl q
    · refine Or.inr (Or.inl ?_); unfold NoCurve at q ⊢; rw [cz]; exact q
    · refine Or.inr (Or.inr ⟨l, ?_⟩)
      obtain ⟨X, e, r, rg, t3⟩ := q
      have s := advFive_step X e
      have bn : (t.Γ.p t.n).2 = (B.Γ.p t.n).2 := by rw [c.p]
      by_cases a : (B.Γ.p t.n).2 ≤ (X + u e).2 ∧ (B.Γ.p t.n).2 ≤ X.2
      · exact Or.inl ⟨X, e, c.right r a.1, fun _ => ⟨by rw [bn]; exact a.2, by rw [c.p]; exact (rg le_rfl).2⟩, t3⟩
      · refine Or.inr ⟨rfl, ?_⟩
        rw [bn]
        rcases t3 with rfl | rfl
        · change 3 * X.2 + 1 * ((X + u e).2 - X.2) < _; omega
        · change 3 * X.2 + 2 * ((X + u e).2 - X.2) < _; omega
    · exact absurd q (by norm_num)

/-! ## The invariant is not empty: a state of phase 0 and a state of phase 4, both with lost points; two controls -/

/-- phase 0: `A = (10,-20)` on `K'`, three edges of the first ray, a lost cell under it -/
def ex0 : Board := Board.straight (10, -20) 5 8 12 (by norm_num) (by norm_num) (by norm_num)

theorem inv_ex0 : InvW (fun j => (j : ℤ) / 2) 100 0 ⟨0, fun _ => (10, -20), fun _ => 0⟩ ex0 {((34 : ℤ), (-63 : ℤ))} := by
  refine ⟨by change (0 : ℤ) ≤ 0 + 2; norm_num, fun _ => rfl, ?_, fun q => absurd q (by norm_num), ?_, fun q => absurd q (by norm_num), fun q => absurd q (by norm_num), fun q => absurd q (by norm_num), fun q => absurd q (by norm_num),
    fun q => absurd q (by norm_num), fun q => absurd q (by norm_num)⟩
  · rintro - v (⟨k, k1, -, rfl⟩ | ⟨k, -, -, ne, -⟩)
    · intro j e
      have k1 : 5 < k := k1
      have e : (-20 : ℤ) = -(j : ℤ) := e
      change (j : ℤ) / 2 < 10 + (k : ℤ) - ((5 : ℕ) : ℤ)
      push_cast; omega
    · exact absurd rfl ne
  · rintro - y rfl
    refine Or.inr ⟨fun m e => ?_, Or.inl ⟨(11, -21), 0, ?_, Or.inl (by decide)⟩⟩
    · obtain rfl : m = 63 := by have e : (-63 : ℤ) = -(m : ℤ) := e; omega
      change kf _ 63 < (34 : ℤ); norm_num [kf]
    · have e : ((11, -21) : ℤ × ℤ) + u 0 = (12, -21) := by decide
      rw [e]
      exact right_bare (t := ex0) (fun _ => rfl) (by change (-21 : ℤ) < -20; norm_num) (by change (10 : ℤ) + ((0 : ℕ) : ℤ) - ((5 : ℕ) : ℤ) ≤ 12; norm_num) (by change (12 : ℤ) ≤ 10 + ((12 : ℕ) : ℤ) - ((5 : ℕ) : ℤ); norm_num)

/-- control: the same state with a lost point on the left of `K'` is refused -/
theorem inv_ex0_not : ¬ InvW (fun j => (j : ℤ) / 2) 100 0 ⟨0, fun _ => (10, -20), fun _ => 0⟩ ex0 {((3 : ℤ), (-63 : ℤ))} := fun h => by
  rcases h.lostR (by norm_num) _ rfl with ⟨j, q⟩ | ⟨q, -⟩
  · have a : advance j ((3 : ℤ), (-63 : ℤ)) ≤ 63 := by unfold advance adv; dsimp only; split_ifs <;> omega
    have b : av j ((3 : ℤ), (-63 : ℤ)) ≤ 63 := by unfold av; exact_mod_cast a
    linarith
  · have := q 63 (by norm_num); norm_num [kf] at this

/-- phase 4: column down to `(0,1)`, five edges to the left, the plan down -/
def ex4 : Board where
  g := 4
  n := 8
  a := 1
  o := 6
  Γ :=
    { p := fun i => if i = 0 then (0, 2) else if i ≤ 6 then (1 - (i : ℤ), 1) else (-5, 7 - (i : ℤ))
      D := fun i => if i = 0 then 4 else if i ≤ 5 then 3 else 4
      step := fun i hi => by interval_cases i <;> decide
      simple := fun i j hij hj => by interval_cases j <;> interval_cases i <;> decide
      turn := fun i hi => by have hi' : i < 8 := by omega
                             interval_cases i <;> decide }
  a_pos := le_rfl
  a_le := by norm_num
  o_lt := by norm_num
  right := fun k h1 h2 => by have h3 : k < 8 := by omega
                             interval_cases k <;> decide
  last := fun k h => by obtain rfl : k = 7 := by omega
                        decide
  target := fun i hi => by interval_cases i <;> decide
  base := fun i hi => by interval_cases i <;> decide
  slit := fun i hi => by interval_cases i <;> decide

/-- the line `K'` of the example, and the memory from `A = (1,-1)` to `(0,1)` -/
def x4 (j : ℕ) : ℤ := ((j : ℤ) + 1) / 2
def mem4 : Past := ⟨2, fun i => if i = 0 then (1, -1) else if i = 1 then (1, 0) else (0, 1), fun i => i⟩

theorem right4 : ex4.Right (-4, 2) := by
  have e : ((-4, 2) : ℤ × ℤ) = ex4.Γ.p 4 + u 2 := by decide
  rw [e]
  refine ⟨4, by decide, by decide, OnRight.start ex4.base ex4.target' (by norm_num) (by decide) (by decide) (by decide) ?_ (by decide) (by decide)⟩
  intro j hj
  have hj : j ≤ 8 := hj
  interval_cases j <;> decide

theorem memO4 : MemOut x4 mem4 := by
  rintro q ⟨i, d, hi, hd, e, hq⟩
  have hi : i < 2 := hi
  obtain ⟨r, r3, rfl⟩ := fine_iff.1 hq
  interval_cases i
  · have d1 : d = 1 := by revert e; interval_cases d <;> decide
    subst d1
    interval_cases r
    · exact ⟨((3, -3), true), by decide, fun h => absurd ((h.2 2 (by norm_num)).1 rfl) (by decide)⟩
    · exact ⟨((3, -2), true), by decide, fun h => absurd ((h.2 1 (by norm_num)).1 rfl) (by decide)⟩
    · exact ⟨((3, -1), true), by decide, fun h => absurd ((h.2 0 (by norm_num)).1 rfl) (by decide)⟩
  · have d2 : d = 2 := by revert e; interval_cases d <;> decide
    subst d2
    interval_cases r
    · exact ⟨((2, 0), true), by decide, fun h => absurd h.1 (by decide)⟩
    · exact ⟨((1, 1), true), by decide, fun h => absurd h.1 (by decide)⟩
    · exact ⟨((0, 2), true), by decide, fun h => absurd h.1 (by decide)⟩

/-- a hanging point on the left, at `(-14,6)` -/
theorem inv_ex4 : InvW x4 100 4 mem4 ex4 {((-14 : ℤ), (6 : ℤ))} := by
  refine ⟨by change ex4.Γ.D 1 ≤ 4 + 2; decide, fun q => absurd q (by norm_num), fun q => absurd q (by norm_num), fun _ q => absurd q (by norm_num), fun q => absurd q (by norm_num), fun _ => by decide, fun _ i hi => hi, ?_, fun _ => memO4, ?_, ?_⟩
  · intro _ i i1 i2 j e
    have i2 : i ≤ 2 := i2
    interval_cases i
    · obtain rfl : j = 0 := by have e : (0 : ℤ) = -(j : ℤ) := e; omega
      decide
    · have e : (1 : ℤ) = -(j : ℤ) := e; omega
  · intro _ i hi v hv
    have hi : i ≤ 2 := hi
    rcases hv with ⟨k, k1, k2, rfl⟩ | ⟨k, k1, k2, ne, rfl⟩
    · have k1 : 1 < k := k1
      have k2 : k ≤ 6 := k2
      interval_cases k <;> interval_cases i <;> decide
    · have k1 : 1 ≤ k := k1
      have k2 : k < 6 := k2
      clear ne
      interval_cases k <;> interval_cases i <;> decide
  · rintro - y rfl
    refine Or.inr (Or.inr ⟨Or.inl (Or.inr ⟨by norm_num, by norm_num⟩), Or.inl ⟨(-5, 2), 0, ?_, fun q => absurd q (by norm_num), Or.inl (by decide)⟩⟩)
    have e : ((-5, 2) : ℤ × ℤ) + u 0 = (-4, 2) := by decide
    rw [e]; exact right4

end KagomeFront

#print axioms KagomeFront.cut_I
#print axioms KagomeFront.NoCurve.out
#print axioms KagomeFront.inv_ex0
#print axioms KagomeFront.inv_ex0_not
#print axioms KagomeFront.inv_ex4
