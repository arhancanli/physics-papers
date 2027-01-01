/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Return
import Mathlib.Data.List.GetD

/-! # Plans as lists of rays, and the finite test of the programs

A plan is written as the programs write it: the lengths of its rays; behind each ray it turns to the right by one direction.
The old plan `F` starts at `(0,0)` (the front `O`) in the direction `0`; a new plan `N` starts at `P` in the direction `d`.
`Fits last F P N` says what the programs ask of `N`, except the dead nodes:
right corners only, simple, no overshoot on a node of `N`, (β), (γ), and the right end: the end of the known part of `F`, along its last ray (`last = false`), or the target line (`last = true`).
`fits` is the same as a program, `fits_sound` says that the program is right. -/

namespace KagomeFront

/-- directions of consecutive rays with the given lengths, turning to the right behind each -/
def dirs : ℤ → List ℕ → List ℤ
  | _, [] => []
  | d, l :: ls => List.replicate l d ++ dirs (d - 1) ls

/-- node number `t` of the path that starts at `P` and has the directions `ds` -/
def node : ℤ × ℤ → List ℤ → ℕ → ℤ × ℤ
  | P, _, 0 => P
  | P, [], _ + 1 => P
  | P, d :: ds, t + 1 => node (P + u d) ds t

@[simp] theorem node_zero (P : ℤ × ℤ) (ds : List ℤ) : node P ds 0 = P := by cases ds <;> rfl

theorem node_succ : ∀ (ds : List ℤ) (P : ℤ × ℤ) (t : ℕ), t < ds.length → node P ds (t + 1) = node P ds t + u (ds.getD t 0)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | d :: ds, P, 0, _ => by simp [node]
  | d :: ds, P, t + 1, h => by
    simp only [List.length_cons] at h
    have := node_succ ds (P + u d) t (by omega)
    simp only [node, List.getD_cons_succ] at this ⊢
    exact this

/-- the tests of the programs -/
structure Fits (last : Bool) (F : List ℤ) (P : ℤ × ℤ) (N : List ℤ) : Prop where
  posF : 0 < F.length
  posN : 0 < N.length
  rightF : ∀ t, t + 1 < F.length → F.getD (t + 1) 0 = F.getD t 0 ∨ F.getD (t + 1) 0 = F.getD t 0 - 1
  rightN : ∀ t, t + 1 < N.length → N.getD (t + 1) 0 = N.getD t 0 ∨ N.getD (t + 1) 0 = N.getD t 0 - 1
  simple : ∀ s t, s < t → t ≤ N.length → node P N s ≠ node P N t
  /-- both end with the same assigned direction -/
  same : N.getD (N.length - 1) 0 = F.getD (F.length - 1) 0
  arrive : last = false → node P N N.length = node (0, 0) F F.length
  target : last = true → advance (F.getD (F.length - 1) 0) (node P N N.length) = advance (F.getD (F.length - 1) 0) (node (0, 0) F F.length) ∧
    ∀ s, s < N.length → advance (F.getD (F.length - 1) 0) (node P N s) < advance (F.getD (F.length - 1) 0) (node P N N.length)
  beta : ∀ s t, s < N.length → t < F.length → N.getD s 0 = F.getD t 0 →
    advance (F.getD t 0 + 2) (node (0, 0) F t) ≤ advance (F.getD t 0 + 2) (node P N s)
  gamma : ∀ s t, s < N.length → t ≤ F.length → F.getD 0 0 < N.getD s 0 → node P N (s + 1) ≠ node (0, 0) F t
  tips : ∀ s, s + 1 < N.length → N.getD (s + 1) 0 = N.getD s 0 - 1 → ∀ t, t ≤ N.length → node P N t ≠ node P N (s + 1) + u (N.getD s 0)

/-! ## The program -/

/-- the edges of a path: direction and first node -/
def edges : ℤ × ℤ → List ℤ → List (ℤ × ℤ × ℤ)
  | _, [] => []
  | P, d :: ds => (d, P) :: edges (P + u d) ds

/-- the nodes of a path -/
def nodes : ℤ × ℤ → List ℤ → List (ℤ × ℤ)
  | P, [] => [P]
  | P, d :: ds => P :: nodes (P + u d) ds

def off (q : ℤ × ℤ) (l : List (ℤ × ℤ)) : Bool := l.all fun r => !(decide (r.1 = q.1) && decide (r.2 = q.2))

def simpleB : List (ℤ × ℤ) → Bool
  | [] => true
  | q :: l => off q l && simpleB l

/-- right corners only; the overshoot at every corner is not one of the nodes `l` -/
def cornersB (l : List (ℤ × ℤ)) : List (ℤ × ℤ × ℤ) → Bool
  | [] => true
  | [_] => true
  | (d, P) :: (d', P') :: es =>
    (decide (d' = d) || (decide (d' = d - 1) && off (P + u d + u d) l)) && cornersB l ((d', P') :: es)

def lastDir (ds : List ℤ) : ℤ := ds.getLastD 0

def lastNode : ℤ × ℤ → List ℤ → ℤ × ℤ
  | P, [] => P
  | P, d :: ds => lastNode (P + u d) ds

/-- the test, on directions -/
def fits (last : Bool) (F : List ℤ) (P : ℤ × ℤ) (N : List ℤ) : Bool :=
  let eF := edges (0, 0) F
  let nF := nodes (0, 0) F
  let eN := edges P N
  let nN := nodes P N
  let g := lastDir F
  let E := lastNode (0, 0) F
  !F.isEmpty && !N.isEmpty && cornersB [] eF && cornersB nN eN && simpleB nN && decide (lastDir N = g) &&
  (if last then decide (advance g (lastNode P N) = advance g E) && eN.all (fun e => decide (advance g e.2 < advance g E))
    else decide (lastNode P N = E)) &&
  (eN.all fun e => (eF.all fun f => !(decide (e.1 = f.1)) || decide (advance (f.1 + 2) f.2 ≤ advance (f.1 + 2) e.2)) &&
    (!(decide (F.headD 0 < e.1)) || off (e.2 + u e.1) nF))

/-! ## The program is right -/

theorem mem_edges : ∀ (ds : List ℤ) (P : ℤ × ℤ) (t : ℕ), t < ds.length → (ds.getD t 0, node P ds t) ∈ edges P ds
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | d :: ds, P, 0, _ => by simp [edges]
  | d :: ds, P, t + 1, h => by
    simp only [List.length_cons] at h
    simpa [edges, node] using Or.inr (mem_edges ds (P + u d) t (by omega))

theorem length_nodes : ∀ (ds : List ℤ) (P : ℤ × ℤ), (nodes P ds).length = ds.length + 1
  | [], _ => rfl
  | d :: ds, P => by simp [nodes, length_nodes ds]

theorem get_nodes : ∀ (ds : List ℤ) (P : ℤ × ℤ) (t : ℕ), t ≤ ds.length → (nodes P ds)[t]? = some (node P ds t)
  | [], P, t, h => by obtain rfl : t = 0 := by simpa using h
                      rfl
  | d :: ds, P, 0, _ => by simp [nodes]
  | d :: ds, P, t + 1, h => by
    simp only [List.length_cons] at h
    simpa [nodes, node] using get_nodes ds (P + u d) t (by omega)

theorem mem_nodes (ds : List ℤ) (P : ℤ × ℤ) (t : ℕ) (h : t ≤ ds.length) : node P ds t ∈ nodes P ds :=
  List.mem_of_getElem? (get_nodes ds P t h)

theorem off_ne {q r : ℤ × ℤ} {l : List (ℤ × ℤ)} (h : off q l = true) (hr : r ∈ l) : r ≠ q := by
  rintro rfl
  have := List.all_eq_true.1 h r hr
  simp at this

theorem simpleB_ne : ∀ (l : List (ℤ × ℤ)), simpleB l = true → ∀ (s t : ℕ) (a b : ℤ × ℤ), s < t → l[s]? = some a → l[t]? = some b → a ≠ b
  | [], _, s, t, a, b, _, h, _ => by simp at h
  | q :: l, h, 0, t + 1, a, b, _, h1, h2 => by
    simp only [simpleB, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at h1 h2
    subst h1
    exact (off_ne h.1 (List.mem_of_getElem? h2)).symm
  | q :: l, h, s + 1, t + 1, a, b, hst, h1, h2 => by
    simp only [simpleB, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_succ] at h1 h2
    exact simpleB_ne l h.2 s t a b (by omega) h1 h2

theorem cornersB_right (l : List (ℤ × ℤ)) : ∀ (ds : List ℤ) (P : ℤ × ℤ), cornersB l (edges P ds) = true → ∀ t, t + 1 < ds.length →
    ds.getD (t + 1) 0 = ds.getD t 0 ∨ (ds.getD (t + 1) 0 = ds.getD t 0 - 1 ∧ off (node P ds (t + 1) + u (ds.getD t 0)) l = true)
  | [], _, _, _, h => by simp at h
  | [d], _, _, _, h => by simp at h
  | d :: d' :: ds, P, h, 0, _ => by
    simp only [edges, cornersB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    simpa [node] using h.1
  | d :: d' :: ds, P, h, t + 1, ht => by
    simp only [edges, cornersB, Bool.and_eq_true] at h
    simp only [List.length_cons] at ht
    have := cornersB_right l (d' :: ds) (P + u d) h.2 t (by simp only [List.length_cons]; omega)
    simpa [node] using this

theorem lastNode_eq : ∀ (ds : List ℤ) (P : ℤ × ℤ), lastNode P ds = node P ds ds.length
  | [], P => by simp [lastNode]
  | d :: ds, P => by simp [lastNode, node, lastNode_eq ds]

theorem lastDir_eq (ds : List ℤ) (h : 0 < ds.length) : lastDir ds = ds.getD (ds.length - 1) 0 := by
  unfold lastDir
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]

theorem headD_eq (ds : List ℤ) : ds.headD 0 = ds.getD 0 0 := by cases ds <;> rfl

theorem fits_sound {last : Bool} {F : List ℤ} {P : ℤ × ℤ} {N : List ℤ} (h : fits last F P N = true) : Fits last F P N := by
  unfold fits at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  have hF : 0 < F.length := by cases F with | nil => simp at h1 | cons a l => simp
  have hN : 0 < N.length := by cases N with | nil => simp at h2 | cons a l => simp
  rw [lastDir_eq N hN, lastDir_eq F hF] at h6
  rw [lastDir_eq F hF, lastNode_eq, lastNode_eq] at h7
  refine ⟨hF, hN, fun t ht => ?_, fun t ht => ?_, fun s t hst ht => ?_, h6, fun hl => ?_, fun hl => ?_, fun s t hs ht hd => ?_, fun s t hs ht hd => ?_,
    fun s hs hc t ht => ?_⟩
  · rcases cornersB_right _ F _ h3 t ht with h | h
    · exact Or.inl h
    · exact Or.inr h.1
  · rcases cornersB_right _ N _ h4 t ht with h | h
    · exact Or.inl h
    · exact Or.inr h.1
  · exact simpleB_ne _ h5 s t _ _ hst (get_nodes N P s (by omega)) (get_nodes N P t ht)
  · subst hl
    simpa using h7
  · subst hl
    simp only [if_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h7
    refine ⟨h7.1, fun s hs => ?_⟩
    rw [h7.1]
    exact h7.2 _ (mem_edges N P s hs)
  · rcases (h8 _ (mem_edges N P s hs)).1 _ (mem_edges F _ t ht) with h | h
    · exact absurd hd h
    · exact h
  · rcases (h8 _ (mem_edges N P s hs)).2 with h | h
    · rw [headD_eq] at h
      exact absurd hd h
    · rw [node_succ N P s hs]
      exact (off_ne h (mem_nodes F _ t ht)).symm
  · rcases cornersB_right _ N _ h4 s hs with h | h
    · omega
    · exact off_ne h.2 (mem_nodes N P t ht)

end KagomeFront
