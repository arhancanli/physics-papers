/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.OtherAll

/-! # The field `other`, all edges, second half

The window of an edge is followed: `NN` (no corner right of the new path, and not right at a common corner), `C2` (a new node that is an end of the edge), `C3` and `C4` (the two triangles on the right of the first edge of the new plan at `p y`).
**`Loss.other`**: the field `other` of `GeoDead` for every edge. -/

namespace KagomeFront

open Win Finset

def NN (t : Board) (y : ℕ) (A : Tri) : Prop := (∀ v ∈ corners A, ¬ t.Right v) ∧ ∀ m, m ≤ y → t.Γ.p m ∈ corners A → ¬ t.AtR m A
def C2 (t : Board) (y : ℕ) (X X' : ℤ × ℤ) (A : Tri) : Prop := ∃ k, y < k ∧ k ≤ t.n ∧ t.Γ.p k ∈ corners A ∧ (t.Γ.p k = X ∨ t.Γ.p k = X')
def C3 (t : Board) (y : ℕ) (X X' : ℤ × ℤ) (A : Tri) : Prop := t.Γ.p y ∈ corners A ∧ t.Γ.p (y + 1) ∈ corners A ∧ t.AtR y A ∧ t.o = y ∧ (t.Γ.p y = X ∨ t.Γ.p y = X')
def C4 (B t : Board) (y : ℕ) (X X' : ℤ × ℤ) (A : Tri) : Prop := A = tri (t.Γ.p y) (dir6 (B.Γ.D (y - 1))) ∧ t.o = y ∧ (t.Γ.p y = X ∨ t.Γ.p y = X') ∧ t.Γ.D y = B.Γ.D (y - 1) + 2 ∧ B.Γ.D y ≠ B.Γ.D (y - 1) + 1

/-- an edge near the front whose ends are not right of the new path, which is not on the right side of a common node and no edge of the chain -/
structure Ends (B t : Board) (y : ℕ) (X X' : ℤ × ℤ) : Prop where
  adj : ∃ e : ℤ, X' = X + u e
  right : ∀ x, x = X ∨ x = X' → ¬ t.Right x
  lo : ∀ x, x = X ∨ x = X' → advance B.g (B.Γ.p B.o) ≤ advance B.g x + 6
  hi : ∀ x, x = X ∨ x = X' → advance B.g x ≤ advance B.g (B.Γ.p B.o) + 5
  edge : ∀ x x', (x = X ∧ x' = X' ∨ x = X' ∧ x' = X) → ∀ m, m ≤ y → t.Γ.p m = x → ∀ e : ℤ, x' = t.Γ.p m + u e → t.Γ.D (m - 1) - 3 ≤ e → e ≤ t.Γ.D m → m = y ∧ e = t.Γ.D y ∧ t.o = y

theorem Ends.ne {B t : Board} {y : ℕ} {X X' : ℤ × ℤ} (E : Ends B t y X X') : X' ≠ X := by
  obtain ⟨e, rfl⟩ := E.adj
  exact fun z => u_zero (add_eq_left.1 z)

theorem Ends.adj' {B t : Board} {y : ℕ} {X X' : ℤ × ℤ} (E : Ends B t y X X') {x x' : ℤ × ℤ} (h : x = X ∨ x = X') (h' : x' = X ∨ x' = X') : x' = x ∨ ∃ e : ℤ, x' = x + u e := by
  obtain ⟨e, he⟩ := E.adj
  have b : X = X' + u (e + 3) := by rw [he]; exact (u_opp (by omega)).symm
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl
  · exact .inl rfl
  · exact .inr ⟨e, he⟩
  · exact .inr ⟨e + 3, b⟩
  · exact .inl rfl

theorem tri_far (X : ℤ × ℤ) (f : ℤ) : X + u (f + 1) ∈ corners (tri X (dir6 f)) := by
  rw [u_dir6, dir6_succ]
  have h := dir6_lt f
  generalize dir6 f = d at h ⊢
  obtain ⟨a, b⟩ := X
  interval_cases d <;> simp [tri, U, mem_up, mem_dn] <;> ring

theorem third_ne {A A' : Tri} {v x : ℤ × ℤ} {e : ℤ} (ne : A ≠ A') (a1 : v ∈ corners A) (a2 : v + u e ∈ corners A) (b1 : v ∈ corners A') (b2 : v + u e ∈ corners A') (x1 : x ∈ corners A) (x2 : x ≠ v) (x3 : x ≠ v + u e)
    (y1 : x ∈ corners A') : False := by
  have up : x ∈ corners (tri v (dir6 e)) → x = v + u (e + 1) := fun h => by
    rcases tri_mem' h with r | r | r
    exacts [absurd r x2, absurd r x3, r]
  have dn : x ∈ corners (tri v (dir6 (e - 1))) → x = v + u (e - 1) := fun h => by
    rcases tri_mem' h with r | r | r
    · exact absurd r x2
    · exact r
    · rw [sub_add_cancel] at r; exact absurd r x3
  have no : x = v + u (e + 1) → x = v + u (e - 1) → False := fun a b => by
    have := same_dir (a.symm.trans b); omega
  rcases tri_of' a1 a2 with r | r <;> rcases tri_of' b1 b2 with r' | r'
  · exact ne (r.trans r'.symm)
  · exact no (up (r ▸ x1)) (dn (r' ▸ y1))
  · exact no (up (r' ▸ y1)) (dn (r ▸ x1))
  · exact ne (r.trans r'.symm)

variable {B t : Board} {i σ y : ℕ} {Dead : ℤ × ℤ → Prop} {X X' : ℤ × ℤ}

/-- an end of the edge lies on every side over which its window passes -/
theorem Ends.side (E : Ends B t y X X') {A A' : Tri} {v w : ℤ × ℤ} {s : Win.Step} (ne : A ≠ A') (S : Sd s v w) (a1 : v ∈ corners A) (a2 : w ∈ corners A) (b1 : v ∈ corners A') (b2 : w ∈ corners A')
    (h : ∃ x ∈ corners A, x = X ∨ x = X') (h' : ∃ x ∈ corners A', x = X ∨ x = X') : ∃ z, (z = X ∨ z = X') ∧ (z = v ∨ z = w) := by
  obtain ⟨e, rfl, -⟩ := S
  obtain ⟨x, x1, x2⟩ := h
  obtain ⟨x', y1, y2⟩ := h'
  by_contra z
  push_neg at z
  obtain ⟨p1, p2⟩ := z x x2
  obtain ⟨q1, q2⟩ := z x' y2
  rcases E.adj' x2 y2 with r | ⟨e', r⟩
  · rw [r] at y1; exact third_ne ne a1 a2 b1 b2 x1 p1 p2 y1
  · exact third_far ne a1 a2 b1 b2 x1 p1 p2 y1 q1 q2 e' r

namespace Loss

section
variable (L : Loss B t i σ y Dead) (E : Ends B t y X X')
include L E

theorem near {T : Tri} (h : ∃ x ∈ corners (co T), x = X ∨ x = X') {v : ℤ × ℤ} (hv : v ∈ corners (co T)) : advance B.g (B.Γ.p B.o) ≤ advance B.g v + 7 ∧ advance B.g v ≤ advance B.g (B.Γ.p B.o) + 6 := by
  obtain ⟨x, x1, x2⟩ := h
  have a := corner_adv1 B.g x1 hv
  have b := E.lo x x2
  have c := E.hi x x2
  omega

/-- from a corner right of the path to a common corner -/
theorem atR_of {T : Tri} (h : ∃ x ∈ corners (co T), x = X ∨ x = X') {v : ℤ × ℤ} (hv : v ∈ corners (co T)) (r : t.Right v) {m : ℕ} (my : m ≤ y) (c : t.Γ.p m ∈ corners (co T)) : t.AtR m (co T) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := L.nums
  obtain ⟨a1, a2, a3, a4⟩ := L.mid my (L.near E h c).1
  obtain ⟨e, he⟩ := corner_step c hv (fun z => Board.node_off (t := t) (j := m) (by omega) (by rw [← z]; exact r))
  rw [he] at r hv
  exact Board.atR_right a1 a2 a3 a4 r c hv

theorem atR_to {T : Tri} (h : ∃ x ∈ corners (co T), x = X ∨ x = X') {l m : ℕ} (ly : l ≤ y) (my : m ≤ y) (r : t.AtR l (co T)) (c0 : t.Γ.p l ∈ corners (co T)) (c : t.Γ.p m ∈ corners (co T)) : t.AtR m (co T) := by
  by_cases e : l = m
  · exact e ▸ r
  obtain ⟨a1, a2, -, -⟩ := L.mid my (L.near E h c).1
  obtain ⟨b1, b2, -, -⟩ := L.mid ly (L.near E h c0).1
  exact Board.atR_other b1 b2 a1 a2 e r c

/-- a triangle that is not of the first kind has a corner that is right, or it is right at a common corner -/
theorem not_NN {T : Tri} (h : ¬ NN t y (co T)) : (∃ v ∈ corners (co T), t.Right v) ∨ ∃ m, m ≤ y ∧ t.Γ.p m ∈ corners (co T) ∧ t.AtR m (co T) := by
  by_contra z
  push_neg at z
  exact h ⟨z.1, z.2⟩

/-- then it is right at every common corner, and every corner off the path is right -/
theorem all_right {T : Tri} (hx : ∃ x ∈ corners (co T), x = X ∨ x = X') (h : ¬ NN t y (co T)) : (∀ m, m ≤ y → t.Γ.p m ∈ corners (co T) → t.AtR m (co T)) ∧ ∀ v ∈ corners (co T), (∀ j, j ≤ t.n → t.Γ.p j ≠ v) → t.Right v := by
  rcases L.not_NN E h with ⟨v, v1, v2⟩ | ⟨m, m1, m2, m3⟩
  · refine ⟨fun m my c => L.atR_of E hx v1 v2 my c, fun w w1 off => ?_⟩
    by_cases q : w = v
    · rw [q]; exact v2
    · obtain ⟨e, rfl⟩ := corner_step v1 w1 q
      have n := L.near E hx v1
      exact L.next v2 off n.1 n.2
  · exact ⟨fun m' my c => L.atR_to E hx m1 my m3 m2 c, fun w w1 off => L.right_off m1 (L.near E hx m2).1 m3 w1 off⟩

theorem seed {T : Tri} (a : X ∈ corners (co T)) (b : X' ∈ corners (co T)) : NN t y (co T) ∨ ((∃ k, y < k ∧ k ≤ t.n ∧ t.Γ.p k = X) ∧ ∃ k, y < k ∧ k ≤ t.n ∧ t.Γ.p k = X') ∨ C3 t y X X' (co T) := by
  by_cases hn : NN t y (co T)
  · exact .inl hn
  right
  have hx : ∃ x ∈ corners (co T), x = X ∨ x = X' := ⟨X, a, .inl rfl⟩
  obtain ⟨all, off⟩ := L.all_right E hx hn
  have key : ∀ x x', (x = X ∧ x' = X' ∨ x = X' ∧ x' = X) → x ∈ corners (co T) → x' ∈ corners (co T) → (∃ k, y < k ∧ k ≤ t.n ∧ t.Γ.p k = x) ∨ C3 t y X X' (co T) := fun x x' px c c' => by
    have xe : x = X ∨ x = X' := px.imp And.left And.left
    have xn : x' ≠ x := by
      rcases px with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [E.ne, E.ne.symm]
    rcases L.kinds x with ⟨m, my, hm⟩ | h | h
    · right
      have r := all m my (by rw [hm]; exact c)
      obtain ⟨e, q, e1, e2, e3, -⟩ := L.closed my (by rw [hm]; exact (L.near E hx c).1) r c' (by rw [hm]; exact xn)
      obtain ⟨rfl, w1, w2⟩ := E.edge x x' px m my hm e q e1 e2
      refine ⟨by rw [hm]; exact c, by rw [← e3 w1]; exact c', r, w2, by rw [hm]; exact xe⟩
    · exact .inl h
    · exact (E.right x xe (off x c h)).elim
  rcases key X X' (.inl ⟨rfl, rfl⟩) a b with h | h
  · rcases key X' X (.inr ⟨rfl, rfl⟩) b a with h' | h'
    · exact .inl ⟨h, h'⟩
    · exact .inr h'
  · exact .inr h

/-- from a triangle of the first kind -/
theorem stepN {T T' : Tri} {s : Win.Step} (s1 : s ∈ sides T) (s2 : s ∈ sides T') (cut : s ∉ (B.bare i).M) (ne : co T ≠ co T') (N : NN t y (co T)) (h : ∃ x ∈ corners (co T), x = X ∨ x = X')
    (h' : ∃ x ∈ corners (co T'), x = X ∨ x = X') : NN t y (co T') ∨ C2 t y X X' (co T') ∨ C3 t y X X' (co T') := by
  by_contra z
  push_neg at z
  obtain ⟨z1, z2, z3⟩ := z
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := L.nums
  have R := L.h.renew
  obtain ⟨all, off⟩ := L.all_right E h' z1
  obtain ⟨v, w, v1, w1, v2, w2, S1, S2⟩ := pass_side s1 s2 ne
  obtain ⟨x, x1, x2⟩ := E.side ne S1 v1 w1 v2 w2 h h'
  have cr : ∀ a b, Sd s a b → a ∈ corners (co T) → b ∈ corners (co T) → a ∈ corners (co T') → b ∈ corners (co T') → (x = a ∨ x = b) → ∀ m, m ≤ y → t.Γ.p m = a → False := by
    rintro a b ⟨e, rfl, hs⟩ a1 b1 a2 b2 xa m my rfl
    obtain ⟨c1, c2, -, -⟩ := L.mid my (L.near E h' a2).1
    rcases L.h.turnR L.i6 my c1 c2 (all m my a2) a1 b2 b1 hs cut with q | ⟨rfl, q⟩
    · exact N.2 m my a1 q
    · have oy : t.o = m := by
        rcases L.h.start with ⟨o1, -⟩ | ⟨-, o2, -⟩
        · exact o1
        · exfalso
          have lf := L.h.full.left
          have st := t.Γ.step m (by omega)
          rw [← q] at st
          refine cut (Board.cut_tip (k := m - 1) (by omega) (by omega) (by rw [show m - 1 + 1 = m by omega]; omega) ?_)
          rw [show m - 1 + 1 = m by omega, ← R.p m le_rfl, o2, ← dir6_congr (same_dir st)]; exact hs
      rcases xa with r | r
      · exact z3 ⟨a2, by rw [← q]; exact b2, all m my a2, oy, by rw [← r]; exact x1⟩
      · exact z2 ⟨m + 1, by omega, by omega, by rw [← q]; exact b2, by rw [← q, ← r]; exact x1⟩
  rcases L.kinds x with ⟨m, my, hm⟩ | ⟨k, k1, k2, k3⟩ | h0
  · rcases x2 with q | q
    · exact cr v w S1 v1 w1 v2 w2 (.inl q) m my (hm.trans q)
    · exact cr w v S2 w1 v1 w2 v2 (.inl q) m my (hm.trans q)
  · refine z2 ⟨k, k1, k2, ?_, by rw [k3]; exact x1⟩
    rcases x2 with q | q <;> rw [k3, q]
    exacts [v2, w2]
  · have : t.Right x := by
      rcases x2 with q | q <;> rw [q] at h0 ⊢
      exacts [off v v2 h0, off w w2 h0]
    exact E.right x x1 this

/-- a triangle that is right at `p y` and has the first new node as a corner -/
theorem first_tri {A : Tri} (r : t.AtR y A) (c : t.Γ.p (y + 1) ∈ corners A) : A = tri (t.Γ.p y) (dir6 (t.Γ.D y - 1)) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := L.nums
  obtain ⟨f, f1, f2, f3⟩ := r
  have tt := t.Γ.turn (y - 1) (by omega)
  rw [show y - 1 + 1 = y by omega] at tt
  rw [f3, t.Γ.step y n2] at c
  rcases tri_mem' c with q | q | q
  · exact (u_zero (add_eq_left.1 q)).elim
  · have := same_dir q; omega
  · have := same_dir q
    rw [f3, show f = t.Γ.D y - 1 by omega]

/-- the edge from `p y` in the direction of the ray that arrives is cut, unless the chain turns left there -/
theorem cut_in {s : Win.Step} (hs : s ∈ fine (t.Γ.p y) (dir6 (B.Γ.D (y - 1)))) (q : B.Γ.D y ≤ B.Γ.D (y - 1)) : s ∈ (B.bare i).M := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := L.nums
  have yo := L.yo
  rw [L.h.renew.p y le_rfl] at hs
  by_cases e : B.Γ.D y = B.Γ.D (y - 1)
  · have : y < B.o := by
      rcases yo with h | ⟨rfl, h⟩
      · exact h
      · exact absurd e h
    exact Board.cut_edge n5.le this (by rw [e]; exact hs)
  · exact Board.cut_tip (k := y - 1) (by omega) (by omega) (by rw [show y - 1 + 1 = y by omega]; exact e) (by rw [show y - 1 + 1 = y by omega]; exact hs)

theorem step3 {T T' : Tri} {s : Win.Step} (s1 : s ∈ sides T) (s2 : s ∈ sides T') (cut : s ∉ (B.bare i).M) (ne : co T ≠ co T') (N : C3 t y X X' (co T)) (h' : ∃ x ∈ corners (co T'), x = X ∨ x = X') :
    NN t y (co T') ∨ C2 t y X X' (co T') ∨ C3 t y X X' (co T') ∨ C4 B t y X X' (co T') := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := N
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := L.nums
  have R := L.h.renew
  have A := L.first_tri E c3 c2
  have tt := t.Γ.turn (y - 1) (by omega)
  rw [show y - 1 + 1 = y by omega, R.D (y - 1) (by omega)] at tt
  have lf := L.h.full.left
  have st := t.Γ.step y n2
  have nw : t.Γ.p (y + 1) ≠ t.Γ.p y := fun z => t.Γ.simple y (y + 1) (by omega) (by omega) z.symm
  obtain ⟨v, w, v1, w1, v2, w2, S1, S2⟩ := pass_side s1 s2 ne
  by_cases py : t.Γ.p y ∈ corners (co T')
  swap
  · -- the side opposite to `p y`
    obtain ⟨x, x1, x2⟩ := h'
    obtain ⟨x', q1, q2⟩ := E.side ne S1 v1 w1 v2 w2 ⟨_, c1, c5⟩ ⟨x, x1, x2⟩
    have xT : x' ∈ corners (co T) ∧ x' ∈ corners (co T') := by rcases q2 with rfl | rfl; exacts [⟨v1, v2⟩, ⟨w1, w2⟩]
    have xn : x' ≠ t.Γ.p y := fun z => py (z ▸ xT.2)
    obtain ⟨e, q, e1, e2, e3, -⟩ := L.closed le_rfl (L.near E ⟨_, c1, c5⟩ c1).1 c3 xT.1 xn
    have pr : t.Γ.p y = X ∧ x' = X' ∨ t.Γ.p y = X' ∧ x' = X := by
      rcases c5 with r | r <;> rcases q1 with r' | r'
      · exact absurd (r'.trans r.symm) xn
      · exact .inl ⟨r, r'⟩
      · exact .inr ⟨r, r'⟩
      · exact absurd (r'.trans r.symm) xn
    obtain ⟨-, w3, -⟩ := E.edge _ x' pr y le_rfl rfl e q e1 e2
    exact .inr (.inl ⟨y + 1, by omega, by omega, by rw [← e3 w3]; exact xT.2, by rw [← e3 w3]; exact q1⟩)
  by_cases pz : t.Γ.p (y + 1) ∈ corners (co T')
  · -- over the first edge to the left
    left
    by_contra z
    obtain ⟨all, -⟩ := L.all_right E h' z
    exact ne (A.trans (L.first_tri E (all y le_rfl py) pz).symm)
  -- over the edge to the right of it
  obtain ⟨b, e, hb, hs, b1, b2⟩ : ∃ b, ∃ e : ℤ, b = t.Γ.p y + u e ∧ s ∈ fine (t.Γ.p y) (dir6 e) ∧ b ∈ corners (co T) ∧ b ∈ corners (co T') := by
    by_cases g1 : v = t.Γ.p y
    · obtain ⟨e, e1, e2⟩ := S1
      rw [g1] at e1 e2
      exact ⟨w, e, e1, e2, w1, w2⟩
    by_cases g2 : w = t.Γ.p y
    · obtain ⟨e, e1, e2⟩ := S2
      rw [g2] at e1 e2
      exact ⟨v, e, e1, e2, v1, v2⟩
    obtain ⟨e, rfl, -⟩ := S1
    exact (third_ne ne v1 w1 v2 w2 c1 (Ne.symm g1) (Ne.symm g2) py).elim
  rw [hb] at b1 b2
  have e0 : (e - (t.Γ.D y - 1)) % 6 = 0 := by
    rw [A] at b1
    rcases tri_mem' b1 with q | q | q
    · exact (u_zero (add_eq_left.1 q)).elim
    · exact same_dir q
    · rw [sub_add_cancel, ← st] at q
      rw [q] at b2; exact absurd b2 pz
  rw [u_congr e0] at b2
  rw [dir6_congr e0] at hs
  have A' : co T' = tri (t.Γ.p y) (dir6 (t.Γ.D y - 2)) := by
    rcases tri_of' py b2 with q | q
    · exact absurd (A.trans q.symm) ne
    · rw [q, show t.Γ.D y - 1 - 1 = t.Γ.D y - 2 by ring]
  have s0 : B.Γ.D (y - 1) < t.Γ.D y := by
    rcases L.h.start with ⟨-, o⟩ | ⟨o, -⟩
    · exact o
    · omega
  have tu := L.F.turns (y - 1) (by omega) (by omega)
  rw [show y - 1 + 1 = y by omega] at tu
  have d2 : t.Γ.D y = B.Γ.D (y - 1) + 2 := by
    by_contra z
    exact cut (L.cut_in E (by rw [show B.Γ.D (y - 1) = t.Γ.D y - 1 by omega]; exact hs) (by omega))
  refine .inr (.inr (.inr ⟨by rw [A', d2, add_sub_cancel_right], c4, c5, d2, fun z => ?_⟩))
  rw [show t.Γ.D y - 1 = B.Γ.D y by omega, R.p y le_rfl] at hs
  rcases Nat.lt_or_ge y (B.o + i / 3) with g | g
  · exact cut (Board.cut_old n5.le g L.i6 hs)
  · have yo : y = B.o + i / 3 := le_antisymm L.h.full.y_le g
    refine L.new (k := y + 1) (by omega) (by omega) ?_
    rw [st, R.p y le_rfl, show t.Γ.D y = B.Γ.D y + 1 by omega, yo]
    exact .first _ L.h.lost.left_

theorem step4 {T T' : Tri} {s : Win.Step} (s1 : s ∈ sides T) (s2 : s ∈ sides T') (cut : s ∉ (B.bare i).M) (ne : co T ≠ co T') (N : C4 B t y X X' (co T)) (h' : ∃ x ∈ corners (co T'), x = X ∨ x = X') : C3 t y X X' (co T') := by
  obtain ⟨A, c4, c5, d2, d3⟩ := N
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := L.nums
  have R := L.h.renew
  have lf := L.h.full.left
  have tu := L.F.turns (y - 1) (by omega) (by omega)
  rw [show y - 1 + 1 = y by omega] at tu
  have Dm := R.D (y - 1) (by omega)
  have st := t.Γ.step y n2
  have c1 : t.Γ.p y ∈ corners (co T) := by rw [A]; exact tri_self _ (dir6_lt _)
  have c3 : t.AtR y (co T) := ⟨B.Γ.D (y - 1), by omega, by omega, A⟩
  obtain ⟨v, w, v1, w1, v2, w2, S1, S2⟩ := pass_side s1 s2 ne
  by_cases py : t.Γ.p y ∈ corners (co T')
  swap
  · exfalso
    obtain ⟨x', q1, q2⟩ := E.side ne S1 v1 w1 v2 w2 ⟨_, c1, c5⟩ h'
    have xT : x' ∈ corners (co T) ∧ x' ∈ corners (co T') := by rcases q2 with rfl | rfl; exacts [⟨v1, v2⟩, ⟨w1, w2⟩]
    have xn : x' ≠ t.Γ.p y := fun z => py (z ▸ xT.2)
    have pr : t.Γ.p y = X ∧ x' = X' ∨ t.Γ.p y = X' ∧ x' = X := by
      rcases c5 with r | r <;> rcases q1 with r' | r'
      · exact absurd (r'.trans r.symm) xn
      · exact .inl ⟨r, r'⟩
      · exact .inr ⟨r, r'⟩
      · exact absurd (r'.trans r.symm) xn
    have x3 := xT.1
    rw [A] at x3
    rcases tri_mem' x3 with q | q | q
    · exact xn q
    · have := (E.edge _ x' pr y le_rfl rfl _ q (by omega) (by omega)).2.1; omega
    · have := (E.edge _ x' pr y le_rfl rfl _ q (by omega) (by omega)).2.1; omega
  obtain ⟨b, e, hb, hs, b1, b2⟩ : ∃ b, ∃ e : ℤ, b = t.Γ.p y + u e ∧ s ∈ fine (t.Γ.p y) (dir6 e) ∧ b ∈ corners (co T) ∧ b ∈ corners (co T') := by
    by_cases g1 : v = t.Γ.p y
    · obtain ⟨e, e1, e2⟩ := S1
      rw [g1] at e1 e2
      exact ⟨w, e, e1, e2, w1, w2⟩
    by_cases g2 : w = t.Γ.p y
    · obtain ⟨e, e1, e2⟩ := S2
      rw [g2] at e1 e2
      exact ⟨v, e, e1, e2, v1, v2⟩
    obtain ⟨e, rfl, -⟩ := S1
    exact (third_ne ne v1 w1 v2 w2 c1 (Ne.symm g1) (Ne.symm g2) py).elim
  rw [hb] at b1 b2
  rw [A] at b1
  rcases tri_mem' b1 with q | q | q
  · exact (u_zero (add_eq_left.1 q)).elim
  · rw [dir6_congr (same_dir q)] at hs
    exact (cut (L.cut_in E hs (by omega))).elim
  · rw [q] at b2
    rcases tri_of' py b2 with r | r
    · refine ⟨py, ?_, ⟨_, by omega, by omega, r⟩, c4, c5⟩
      rw [r, st, d2, show B.Γ.D (y - 1) + 2 = B.Γ.D (y - 1) + 1 + 1 by ring]
      exact tri_far _ _
    · rw [add_sub_cancel_right] at r
      exact absurd (A.trans r.symm) ne

theorem step2 {T T' : Tri} {s : Win.Step} (s1 : s ∈ sides T) (s2 : s ∈ sides T') (cut : s ∉ (B.bare i).M) (ne : co T ≠ co T') (N : C2 t y X X' (co T)) (h' : ∃ x ∈ corners (co T'), x = X ∨ x = X') :
    NN t y (co T') ∨ C2 t y X X' (co T') ∨ C3 t y X X' (co T') ∨ C4 B t y X X' (co T') := by
  obtain ⟨k, k1, k2, k3, k4⟩ := N
  by_cases pk : t.Γ.p k ∈ corners (co T')
  · exact .inr (.inl ⟨k, k1, k2, pk, k4⟩)
  obtain ⟨v, w, v1, w1, v2, w2, S1, S2⟩ := pass_side s1 s2 ne
  obtain ⟨x, q1, q2⟩ := E.side ne S1 v1 w1 v2 w2 ⟨_, k3, k4⟩ h'
  have xT : x ∈ corners (co T) ∧ x ∈ corners (co T') := by rcases q2 with rfl | rfl; exacts [⟨v1, v2⟩, ⟨w1, w2⟩]
  have xn : x ≠ t.Γ.p k := fun z => pk (z ▸ xT.2)
  have ends : X ∈ corners (co T) ∧ X' ∈ corners (co T) := by
    rcases k4 with r | r <;> rcases q1 with r' | r'
    · exact absurd (r'.trans r.symm) xn
    · exact ⟨r ▸ k3, r' ▸ xT.1⟩
    · exact ⟨r' ▸ xT.1, r ▸ k3⟩
    · exact absurd (r'.trans r.symm) xn
  rcases L.seed E ends.1 ends.2 with r | ⟨⟨a, a1, a2, a3⟩, b, b1, b2, b3⟩ | r
  · rcases L.stepN E s1 s2 cut ne r ⟨_, k3, k4⟩ h' with q | q | q
    exacts [.inl q, .inr (.inl q), .inr (.inr (.inl q))]
  · rcases q1 with r | r
    · exact .inr (.inl ⟨a, a1, a2, by rw [a3, ← r]; exact xT.2, .inl a3⟩)
    · exact .inr (.inl ⟨b, b1, b2, by rw [b3, ← r]; exact xT.2, .inr b3⟩)
  · exact L.step3 E s1 s2 cut ne r h'

end
end Loss

end KagomeFront
#print axioms KagomeFront.Loss.step2
#print axioms KagomeFront.Loss.step4
