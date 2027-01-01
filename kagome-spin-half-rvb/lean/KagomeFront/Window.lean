/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Pictures

/-! # Windows of coarse edges (Section 2.3), and a check of them by numbers

`Win M X d t`: the window of the step `t` of the coarse edge from `X` in the direction `d`, when the steps in `M` are cut: all triangles of a patch around the step that can be reached from it over uncut steps.
`Clash`: two windows have a triangle or an uncut step in common.  `Allowed M j X d`: no window of the edge clashes with the lost cell, the window of the step `j` of the edge from `(0,0)` to `(1,0)`.
`listOK_sound`: a computation with numbers as sets of triangles (one number for each orientation) that ends with `true` proves `Allowed`; the filling itself needs no proof, only its result is checked to be closed.
Fine nodes: the coarse node `X` is `3 X`. -/

namespace KagomeFront.Win

open Pic (force force_eq)

/-- `(p, true)` has the corners `p, p + u_0, p + u_1`; `(p, false)` the corners `p, p + u_1, p + u_2` -/
abbrev Tri := (ℤ × ℤ) × Bool
/-- `(p, k)`: the step from `p` to `p + u_k`, `k = 0, 1, 2` -/
abbrev Step := (ℤ × ℤ) × ℕ

def sides : Tri → List Step
  | (p, true) => [(p, 0), (p, 1), ((p.1 + 1, p.2), 2)]
  | (p, false) => [(p, 1), (p, 2), ((p.1 - 1, p.2 + 1), 0)]

def U : ℕ → ℤ × ℤ
  | 0 => (1, 0) | 1 => (0, 1) | 2 => (-1, 1) | 3 => (-1, 0) | 4 => (0, -1) | _ => (1, -1)
def go (p : ℤ × ℤ) (d : ℕ) (k : ℤ) : ℤ × ℤ := (p.1 + k * (U d).1, p.2 + k * (U d).2)
/-- the step from `p` in the direction `d < 6` -/
def stp (p : ℤ × ℤ) (d : ℕ) : Step := if d < 3 then (p, d) else (go p d 1, d - 3)
/-- begin of the step `t` of the coarse edge `(X, d)` -/
def org (X : ℤ × ℤ) (d t : ℕ) : ℤ × ℤ := go (3 * X.1, 3 * X.2) d t
def fine (X : ℤ × ℤ) (d : ℕ) : List Step := [stp (org X d 0) d, stp (org X d 1) d, stp (org X d 2) d]

/-- nodes of the patch, in the directions `d` and `d + 1`, relative to the begin of the step -/
def Q : List (ℤ × ℤ) := [(-1, 0), (0, 0), (1, 0), (2, 0), (-2, 1), (-1, 1), (0, 1), (1, 1), (2, 1), (-2, 2), (-1, 2), (0, 2), (1, 2), (-1, -1), (0, -1), (1, -1), (2, -1), (3, -1), (0, -2), (1, -2), (2, -2), (3, -2)]
/-- the six triangles at a node -/
def star (p : ℤ × ℤ) : List Tri := [(p, true), ((p.1 - 1, p.2), true), ((p.1, p.2 - 1), true), (p, false), ((p.1, p.2 - 1), false), ((p.1 + 1, p.2 - 1), false)]
def patch (d : ℕ) : List Tri := Q.flatMap fun q => star (go (go (0, 0) d q.1) ((d + 1) % 6) q.2)
def InPatch (X : ℤ × ℤ) (d t : ℕ) (T : Tri) : Prop := ((T.1.1 - (org X d t).1, T.1.2 - (org X d t).2), T.2) ∈ patch d

/-- the steps that are cut for the window of the step `t`: `M`, and the steps `0, …, t - 1` of the edge, which are behind it (text, Section 2.3; until 1 Jan 2027 the steps ahead stood here); the step itself is not -/
def Cut (M : List Step) (X : ℤ × ℤ) (d t : ℕ) (s : Step) : Prop := (s ∈ M ∨ s ∈ (fine X d).take t) ∧ s ≠ stp (org X d t) d

inductive Win (M : List Step) (X : ℤ × ℤ) (d t : ℕ) : Tri → Prop
  | seed (T : Tri) : InPatch X d t T → stp (org X d t) d ∈ sides T → Win M X d t T
  | pass (T T' : Tri) (s : Step) : Win M X d t T → s ∈ sides T → ¬ Cut M X d t s → s ∈ sides T' → InPatch X d t T' → Win M X d t T'

/-- the window of the step `t` of `(X, d)` and the cell lost at the step `j` of the edge from `(0,0)` to `(1,0)` have a triangle or an uncut step in common -/
def Clash (M : List Step) (X : ℤ × ℤ) (d t j : ℕ) : Prop :=
  (∃ T, Win M X d t T ∧ Win M (0, 0) 0 j T) ∨ ∃ T T' s, Win M X d t T ∧ Win M (0, 0) 0 j T' ∧ s ∈ sides T ∧ s ∈ sides T' ∧ ¬ Cut M X d t s ∧ ¬ Cut M (0, 0) 0 j s

def Allowed (M : List Step) (j : ℕ) (X : ℤ × ℤ) (d : ℕ) : Prop := ∀ t, t < 3 → ¬ Clash M X d t j

theorem Win.mono {M M' : List Step} (h : ∀ s ∈ M, s ∈ M') {X : ℤ × ℤ} {d t : ℕ} {T : Tri} (w : Win M' X d t T) : Win M X d t T := by
  induction w with
  | seed T h1 h2 => exact .seed T h1 h2
  | pass T T' s _ h1 h2 h3 h4 ih => exact .pass T T' s ih h1 (fun c => h2 ⟨c.1.imp (h s) id, c.2⟩) h3 h4

/-- more cut steps: more is allowed -/
theorem Allowed.mono {M M' : List Step} (h : ∀ s ∈ M, s ∈ M') {j d : ℕ} {X : ℤ × ℤ} (A : Allowed M j X d) : Allowed M' j X d := fun t ht c => by
  have k : ∀ {X : ℤ × ℤ} {d t : ℕ} {s : Step}, ¬ Cut M' X d t s → ¬ Cut M X d t s := fun h2 c => h2 ⟨c.1.imp (h _) id, c.2⟩
  rcases c with ⟨T, h1, h2⟩ | ⟨T, T', s, h1, h2, h3, h4, h5, h6⟩
  · exact A t ht (Or.inl ⟨T, h1.mono h, h2.mono h⟩)
  · exact A t ht (Or.inr ⟨T, T', s, h1.mono h, h2.mono h, h3, h4, k h5, k h6⟩)

/-! ## Numbers as sets -/

def code (p : ℤ × ℤ) : ℕ := (128 * (p.1 + 64) + (p.2 + 64)).toNat
def Box (r : ℤ) (p : ℤ × ℤ) : Prop := -r ≤ p.1 ∧ p.1 ≤ r ∧ -r ≤ p.2 ∧ p.2 ≤ r
instance (r : ℤ) (p : ℤ × ℤ) : Decidable (Box r p) := by unfold Box; infer_instance

theorem code_inj {p q : ℤ × ℤ} (hp : Box 63 p) (hq : Box 63 q) (h : code p = code q) : p = q := by
  unfold Box at hp hq; unfold code at h
  exact Prod.ext (by omega) (by omega)

def bts : List ℕ → ℕ
  | [] => 0
  | c :: l => 2 ^ c ||| bts l

theorem bts_bit : ∀ (l : List ℕ) (c : ℕ), (bts l).testBit c = true ↔ c ∈ l
  | [], c => by simp [bts]
  | x :: l, c => by
    rw [bts, Nat.testBit_or, Bool.or_eq_true, bts_bit l c, Nat.testBit_two_pow, decide_eq_true_iff, List.mem_cons, eq_comm]

def pick (a b c k : ℕ) : ℕ := match k with | 0 => a | 1 => b | _ => c
def dif (a b : ℕ) : ℕ := a ^^^ (a &&& b)
theorem dif_bit (a b i : ℕ) : (dif a b).testBit i = (a.testBit i && !b.testBit i) := by
  unfold dif; rw [Nat.testBit_xor, Nat.testBit_and]; cases a.testBit i <;> cases b.testBit i <;> rfl

/-- sides of the triangles `(A, B)`, for each direction -/
def s0 (A B : ℕ) : ℕ := A ||| (B >>> 127)
def s1 (A B : ℕ) : ℕ := A ||| B
def s2 (A B : ℕ) : ℕ := (A <<< 128) ||| B
/-- triangles at the steps `(a, b, c)` -/
def ups (a b c : ℕ) : ℕ := a ||| b ||| (c >>> 128)
def downs (a b c : ℕ) : ℕ := (a <<< 127) ||| b ||| c

theorem code_east {p : ℤ × ℤ} (h : Box 60 p) : code (p.1 + 1, p.2) = code p + 128 := by unfold Box at h; unfold code; dsimp only; omega
theorem code_up {p : ℤ × ℤ} (h : Box 60 p) : code (p.1 - 1, p.2 + 1) + 127 = code p := by unfold Box at h; unfold code; dsimp only; omega

theorem side_bit {A B : ℕ} : ∀ {T : Tri} {s : Step}, s ∈ sides T → Box 60 T.1 → (cond T.2 A B).testBit (code T.1) = true → (pick (s0 A B) (s1 A B) (s2 A B) s.2).testBit (code s.1) = true
  | (p, true), s, hs, hB, h => by
    have h : A.testBit (code p) = true := h
    simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · change (s0 A B).testBit (code p) = true; rw [s0, Nat.testBit_or, h, Bool.true_or]
    · change (s1 A B).testBit (code p) = true; rw [s1, Nat.testBit_or, h, Bool.true_or]
    · change (s2 A B).testBit (code (p.1 + 1, p.2)) = true
      rw [code_east hB, s2, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.add_sub_cancel, h, decide_eq_true (Nat.le_add_left _ _)]; rfl
  | (p, false), s, hs, hB, h => by
    have h : B.testBit (code p) = true := h
    simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · change (s1 A B).testBit (code p) = true; rw [s1, Nat.testBit_or, h, Bool.or_true]
    · change (s2 A B).testBit (code p) = true; rw [s2, Nat.testBit_or, h, Bool.or_true]
    · change (s0 A B).testBit (code (p.1 - 1, p.2 + 1)) = true
      rw [s0, Nat.testBit_or, Nat.testBit_shiftRight, Nat.add_comm, code_up hB, h, Bool.or_true]

theorem tri_bit {a b c : ℕ} : ∀ {T : Tri} {s : Step}, s ∈ sides T → Box 60 T.1 → (pick a b c s.2).testBit (code s.1) = true → (cond T.2 (ups a b c) (downs a b c)).testBit (code T.1) = true
  | (p, true), s, hs, hB, h => by
    change (ups a b c).testBit (code p) = true
    simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at hs
    rw [ups, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftRight]
    rcases hs with rfl | rfl | rfl
    · have h : a.testBit (code p) = true := h
      rw [h]; rfl
    · have h : b.testBit (code p) = true := h
      rw [h, Bool.or_true]; rfl
    · have h : c.testBit (code (p.1 + 1, p.2)) = true := h
      rw [code_east hB, Nat.add_comm] at h
      rw [h, Bool.or_true]
  | (p, false), s, hs, hB, h => by
    change (downs a b c).testBit (code p) = true
    simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at hs
    rw [downs, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft]
    rcases hs with rfl | rfl | rfl
    · have h : b.testBit (code p) = true := h
      rw [h, Bool.or_true]; rfl
    · have h : c.testBit (code p) = true := h
      rw [h, Bool.or_true]
    · have h : a.testBit (code (p.1 - 1, p.2 + 1)) = true := h
      rw [← code_up hB, Nat.add_sub_cancel, h, decide_eq_true (Nat.le_add_left _ _)]; rfl

theorem side_box {T : Tri} {s : Step} (hs : s ∈ sides T) (hB : Box 60 T.1) : Box 63 s.1 ∧ s.2 < 3 := by
  obtain ⟨p, b⟩ := T
  unfold Box at hB ⊢
  cases b <;> simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at hs <;> rcases hs with rfl | rfl | rfl <;> dsimp only at hB ⊢ <;> omega

/-! ## The computation -/

/-- the steps of a list in one direction -/
def stepMask (l : List Step) (k : ℕ) : ℕ := bts ((l.filter fun s => s.2 == k).map fun s => code s.1)
/-- the patch in the direction `d`, near `(0, 0)` -/
def patchMask (d : ℕ) (o : Bool) : ℕ := bts (((patch d).filter fun T => T.2 == o).map fun T => (128 * (T.1.1 + 8) + (T.1.2 + 8)).toNat)
def off (c : ℤ × ℤ) : ℕ := (128 * (c.1 + 56) + (c.2 + 56)).toNat

noncomputable def it1 (pU pD c0 c1 c2 : ℕ) (A B : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  force (dif (s0 A B) c0) fun a => force (dif (s1 A B) c1) fun b => force (dif (s2 A B) c2) fun c =>
    force (A ||| (pU &&& ups a b c)) fun A' => force (B ||| (pD &&& downs a b c)) fun B' => k A' B'
noncomputable def it4 (pU pD c0 c1 c2 : ℕ) (A B : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  it1 pU pD c0 c1 c2 A B fun A B => it1 pU pD c0 c1 c2 A B fun A B => it1 pU pD c0 c1 c2 A B fun A B => it1 pU pD c0 c1 c2 A B k
noncomputable def it16 (pU pD c0 c1 c2 : ℕ) (A B : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  it4 pU pD c0 c1 c2 A B fun A B => it4 pU pD c0 c1 c2 A B fun A B => it4 pU pD c0 c1 c2 A B fun A B => it4 pU pD c0 c1 c2 A B k

theorem it1_some {pU pD c0 c1 c2 A B : ℕ} {k : ℕ → ℕ → Bool} (h : it1 pU pD c0 c1 c2 A B k = true) : ∃ A B, k A B = true := by
  unfold it1 at h; simp only [force_eq] at h; exact ⟨_, _, h⟩
theorem it4_some {pU pD c0 c1 c2 A B : ℕ} {k : ℕ → ℕ → Bool} (h : it4 pU pD c0 c1 c2 A B k = true) : ∃ A B, k A B = true := by
  unfold it4 at h
  obtain ⟨_, _, h⟩ := it1_some h; obtain ⟨_, _, h⟩ := it1_some h; obtain ⟨_, _, h⟩ := it1_some h; exact it1_some h
theorem it16_some {pU pD c0 c1 c2 A B : ℕ} {k : ℕ → ℕ → Bool} (h : it16 pU pD c0 c1 c2 A B k = true) : ∃ A B, k A B = true := by
  unfold it16 at h
  obtain ⟨_, _, h⟩ := it4_some h; obtain ⟨_, _, h⟩ := it4_some h; obtain ⟨_, _, h⟩ := it4_some h; exact it4_some h

/-- `(A, B)` contains the triangles at the step `(w0, w1, w2)` and is closed -/
def closed (pU pD c0 c1 c2 w0 w1 w2 A B : ℕ) : Bool :=
  Nat.beq (A ||| (pU &&& ups w0 w1 w2)) A && Nat.beq (B ||| (pD &&& downs w0 w1 w2)) B &&
    Nat.beq (A ||| (pU &&& ups (dif (s0 A B) c0) (dif (s1 A B) c1) (dif (s2 A B) c2))) A && Nat.beq (B ||| (pD &&& downs (dif (s0 A B) c0) (dif (s1 A B) c1) (dif (s2 A B) c2))) B

/-- fills the window of `(X, d, t)`; `m0, m1, m2`: the steps of `M`; `gU, gD`: the patch.  The result and the cut steps are handed on. -/
noncomputable def fill (m0 m1 m2 gU gD : ℕ) (X : ℤ × ℤ) (d t : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  decide (Box 50 (org X d t)) && decide (∀ s ∈ fine X d, Box 63 s.1) &&
  force (off (org X d t)) fun o => force (gU <<< o) fun pU => force (gD <<< o) fun pD =>
  force (m0 ||| stepMask ((fine X d).take t) 0) fun c0 => force (m1 ||| stepMask ((fine X d).take t) 1) fun c1 => force (m2 ||| stepMask ((fine X d).take t) 2) fun c2 =>
  force (stepMask [stp (org X d t) d] 0) fun w0 => force (stepMask [stp (org X d t) d] 1) fun w1 => force (stepMask [stp (org X d t) d] 2) fun w2 =>
  Nat.beq (c0 &&& w0) 0 && Nat.beq (c1 &&& w1) 0 && Nat.beq (c2 &&& w2) 0 &&
  force (pU &&& ups w0 w1 w2) fun A => force (pD &&& downs w0 w1 w2) fun B => it16 pU pD c0 c1 c2 A B fun A B => closed pU pD c0 c1 c2 w0 w1 w2 A B && k A B c0 c1 c2

/-- nothing in common -/
def apart (A B c0 c1 c2 A' B' e0 e1 e2 : ℕ) : Bool :=
  Nat.beq (A &&& A') 0 && Nat.beq (B &&& B') 0 && Nat.beq (dif (s0 A B &&& s0 A' B') (c0 ||| e0)) 0 && Nat.beq (dif (s1 A B &&& s1 A' B') (c1 ||| e1)) 0 && Nat.beq (dif (s2 A B &&& s2 A' B') (c2 ||| e2)) 0

noncomputable def edgeOK (m0 m1 m2 gU gD : ℕ) (d : ℕ) (A B e0 e1 e2 : ℕ) (X : ℤ × ℤ) : Bool :=
  fill m0 m1 m2 gU gD X d 0 (fun A' B' c0 c1 c2 => apart A' B' c0 c1 c2 A B e0 e1 e2) && fill m0 m1 m2 gU gD X d 1 (fun A' B' c0 c1 c2 => apart A' B' c0 c1 c2 A B e0 e1 e2) &&
    fill m0 m1 m2 gU gD X d 2 (fun A' B' c0 c1 c2 => apart A' B' c0 c1 c2 A B e0 e1 e2)

/-- the edges from the nodes `Xs` in the direction `d` are allowed -/
noncomputable def listOK (M : List Step) (j d : ℕ) (Xs : List (ℤ × ℤ)) : Bool :=
  M.all (fun s => decide (Box 63 s.1)) &&
  force (stepMask M 0) fun m0 => force (stepMask M 1) fun m1 => force (stepMask M 2) fun m2 => force (patchMask 0 true) fun u0 => force (patchMask 0 false) fun d0 =>
  force (patchMask d true) fun gU => force (patchMask d false) fun gD =>
  fill m0 m1 m2 u0 d0 (0, 0) 0 j fun A B e0 e1 e2 => force A fun A => force B fun B => force e0 fun e0 => force e1 fun e1 => force e2 fun e2 => Xs.all (edgeOK m0 m1 m2 gU gD d A B e0 e1 e2)

end KagomeFront.Win
