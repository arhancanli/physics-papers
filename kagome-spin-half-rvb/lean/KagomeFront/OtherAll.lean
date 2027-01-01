/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LossOld

/-! # The field `other`, all edges, from two statements about the old board

`Board.Around`: the third corner of a coarse triangle next to the lost window is dead (a statement about the table of dead nodes).  `Board.Pocket`: the lost window does not enter the pocket behind a left chord whose outer neighbour is not reached.
`Loss`: everything that is known of a loss.  `Loss.beside`: the window does not touch a triangle with a new node.  The window of an edge is followed with four classes of coarse triangles (`NN`, `C2`, `C3`, `C4`). -/

namespace KagomeFront

open Win Finset

variable {B t : Board} {i σ y : ℕ} {Dead : ℤ × ℤ → Prop}

namespace Loss

section
variable (L : Loss B t i σ y Dead)
include L

/-- part 2: the first node of the common side is a common node -/
theorem beside_common {T T' : Tri} {s : Win.Step} (hT' : T' ∈ (B.bare i).win (B.stepAt i)) (cut : s ∉ (B.bare i).M) {k : ℕ} (yk : y < k) (kn : k ≤ t.n) (kn' : k < t.n) (hk : t.Γ.p k ∈ corners (co T)) (ne : co T ≠ co T')
    {m l : ℕ} {f' : ℤ} (am : B.a < m) (ml1 : m + 1 < l) (lo : l ≤ B.o + i / 3) (hl : B.Γ.p l = B.Γ.p m + u f') (hs : s ∈ fine (B.Γ.p m) (dir6 f')) (c1 : B.Γ.p m ∈ corners (co T)) (c2 : B.Γ.p l ∈ corners (co T)) (c3 : B.Γ.p m ∈ corners (co T'))
    (c4 : B.Γ.p l ∈ corners (co T')) (p2 : f' ≠ B.Γ.D m) (p3 : -2 ≤ f' - B.Γ.D (m - 1)) (p4 : f' - B.Γ.D (m - 1) ≤ 2) (p5 : f' < B.Γ.D m → 1 ≤ f' - B.Γ.D (l - 1) ∧ f' - B.Γ.D (l - 1) ≤ 5) (p6 : B.Γ.D m < f' → 1 ≤ B.Γ.D (l - 1) - f' ∧ B.Γ.D (l - 1) - f' ≤ 5)
    (p7 : -2 ≤ B.Γ.D l - f') (p8 : B.Γ.D l - f' ≤ 2) (c : m ≤ y) : False := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := L.nums
  have R := L.h.renew
  have i6 := L.i6
  have o2 := L.o2
  have aw := L.aw
  have goal := R.goal
  have nk := L.new yk kn
  have fm := (Board.front_near B.g hT' c3).1
  have fm' := (Board.front_near B.g hT' c3).2
  have tm := B.Γ.turn (m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega] at tm
  have un : ∀ {m' : ℕ}, m' ≤ y → B.Γ.p m' = t.Γ.p m' := fun h => (R.p _ h).symm
  have ml : m < l := by omega
  have pk : B.Γ.D m < f' → t.Γ.p k = B.Γ.p m + u (f' + 1) → False := fun q1 q2 => L.beside_pk hT' cut yk kn kn' hk ne am ml1 lo hl hs c1 c2 c3 c4 p2 p3 p4 p5 p6 p7 p8 q1 q2
  have cm : t.Γ.p m ∈ corners (co T') := by rw [← un c]; exact c3
  have cm1 : t.Γ.p m ∈ corners (co T) := by rw [← un c]; exact c1
  have lo7 : advance B.g (B.Γ.p B.o) ≤ advance B.g (t.Γ.p m) + 7 := by rw [← un c]; omega
  obtain ⟨a1, a2, -, -⟩ := L.mid c lo7
  have r' := L.h.win_colour L.F i6 (by omega) L.N aw T' hT' m c cm
  have hl' := hl
  rw [un c] at hl' hs
  have r : t.AtR m (co T) := by
    rcases L.h.turnR i6 c a1 a2 r' cm1 (by rw [← hl']; exact c4) (by rw [← hl']; exact c2) hs cut with q | ⟨-, q⟩
    · exact q
    · rw [← hl'] at q
      exact (L.new (k := y + 1) (by omega) (by omega) (by rw [← q]; exact (L.reach hT' c4).2)).elim
  obtain ⟨e, q, e1, e2, e3, e4⟩ := L.closed c lo7 r hk (fun z => t.Γ.simple m k (by omega) kn z.symm)
  have x2 : e ≠ t.Γ.D (m - 1) - 3 := fun z => t.Γ.simple (m - 1) k (by omega) kn (e4 z).symm
  by_cases x1 : e = t.Γ.D m
  · have km := e3 x1
    have km : k = m + 1 := by
      rcases lt_trichotomy k (m + 1) with w | w | w
      · omega
      · exact w
      · exact (t.Γ.simple (m + 1) k w kn km.symm).elim
    obtain rfl : m = y := by omega
    have lf := L.h.full.left
    have tt := t.Γ.turn (m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega, R.D (m - 1) (by omega)] at tt
    rw [R.D (m - 1) (by omega)] at e1 x2
    -- the other node is the next one to the right
    have z := L.closed c lo7 r c2 (by rw [← un c]; exact fun z => B.Γ.simple m l ml (by omega) z.symm)
    obtain ⟨e', q', e1', e2', e3', e4'⟩ := z
    have w0 : e' ≠ t.Γ.D m := fun w => L.new (k := m + 1) (by omega) (by omega) (by rw [← e3' w]; exact (L.reach hT' c4).2)
    have w1 := same_dir (hl'.symm.trans q')
    rw [R.D (m - 1) (by omega)] at e1'
    have w2 : (e - e' - 1) % 6 = 0 := by
      rw [q'] at c2
      rw [q] at hk
      rcases tri_of' cm1 c2 with v | v <;> rw [v] at hk <;> rcases tri_mem' hk with w | w | w
      · exact (u_zero (add_eq_left.1 w)).elim
      · have := same_dir w; omega
      · have := same_dir w; omega
      · exact (u_zero (add_eq_left.1 w)).elim
      · exfalso
        have := same_dir w
        have w5 := e4' (by rw [R.D (m - 1) (by omega)]; omega)
        rw [R.p (m - 1) (by omega)] at w5
        exact B.Γ.simple (m - 1) l (by omega) (by omega) w5.symm
      · have := same_dir w; omega
    have w3 : f' = t.Γ.D m - 1 := by omega
    exact pk (by omega) (by rw [un c, w3, sub_add_cancel, ← x1]; exact q)
  · obtain ⟨j, j1, j2⟩ := L.h.right_edge L.Ft L.low a1.le c (by omega) (by omega : e < t.Γ.D m) (by rw [← q]; exact Board.node_off kn)
    rw [← q] at j2
    exact t.Γ.simple j k (by omega) kn j2


/-- **the lost window does not touch a triangle that has a new node as a corner** -/
theorem beside {T T' : Tri} {s : Win.Step} (hT' : T' ∈ (B.bare i).win (B.stepAt i)) (s1 : s ∈ sides T) (s2 : s ∈ sides T') (cut : s ∉ (B.bare i).M) {k : ℕ} (yk : y < k) (kn : k ≤ t.n) (hk : t.Γ.p k ∈ corners (co T)) : False := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := L.nums
  have R := L.h.renew
  have i6 := L.i6
  have o2 := L.o2
  have aw := L.aw
  have goal := R.goal
  have far := Board.far7 L.F (le_refl B.o)
  have nk := L.new yk kn
  have ne : co T ≠ co T' := fun z => nk (L.reach hT' (z ▸ hk)).2
  obtain ⟨v, w, v1, w1, v2, w2, S1, S2⟩ := pass_side s1 s2 ne
  have dk := L.around T T' s hT' s1 s2 cut ne _ hk
  have old : ∀ x, x ∈ corners (co T) → x ∈ corners (co T') → ∃ j, j ≤ B.o + i / 3 ∧ B.Γ.p j = x := fun x x1 x2 => by
    by_contra z
    push_neg at z
    obtain ⟨e, he⟩ := corner_step x1 hk (fun q => nk (by rw [q]; exact (L.reach hT' x2).2))
    rw [he] at dk nk
    exact nk (.next _ _ (L.reach hT' x2).2 z dk)
  -- the two nodes in their order
  obtain ⟨m, l, f, ml, lo, hl, hs, c1, c2, c3, c4⟩ : ∃ (m l : ℕ) (f : ℤ), m < l ∧ l ≤ B.o + i / 3 ∧ B.Γ.p l = B.Γ.p m + u f ∧ s ∈ fine (B.Γ.p m) (dir6 f) ∧ B.Γ.p m ∈ corners (co T) ∧ B.Γ.p l ∈ corners (co T) ∧ B.Γ.p m ∈ corners (co T') ∧
      B.Γ.p l ∈ corners (co T') := by
    obtain ⟨m, m1, rfl⟩ := old v v1 v2
    obtain ⟨l, l1, rfl⟩ := old w w1 w2
    have nn := S1.ne
    obtain ⟨e, e1, e2⟩ := S1
    obtain ⟨e', e1', e2'⟩ := S2
    rcases lt_trichotomy m l with c | c | c
    · exact ⟨m, l, e, c, l1, e1, e2, v1, w1, v2, w2⟩
    · rw [c] at nn; exact absurd rfl nn
    · exact ⟨l, m, e', c, m1, e1', e2', w1, v1, w2, v2⟩
  have fm := (Board.front_near B.g hT' c3).1
  have fm' := (Board.front_near B.g hT' c3).2
  have am : B.a < m := Board.late aw hT' c3 (j := m) (by omega)
  have tm := B.Γ.turn (m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega] at tm
  have ml1 : m + 1 < l := by
    by_contra z
    obtain rfl : l = m + 1 := by omega
    have st := B.Γ.step m (by omega)
    rw [hl] at st
    exact cut (Board.cut_old am.le (by omega) i6 (by rw [← dir6_congr (same_dir st)]; exact hs))
  have kn' : k < t.n := by
    rcases kn.lt_or_eq with c | c
    · exact c
    · have q := (corner_adv1 B.g c1 hk).2
      rw [show t.Γ.p k = t.Γ.p t.n from congrArg t.Γ.p c, goal] at q
      omega
  have un : ∀ {m' : ℕ}, m' ≤ y → B.Γ.p m' = t.Γ.p m' := fun h => (R.p _ h).symm
  -- the numbers of the chord
  obtain ⟨f', p1, p2, p3, p4, p5, p6, p7, p8⟩ := pairW B.base B.target' (by omega) ml1 (by omega) hl
  rw [← u_congr p1] at hl
  rw [← dir6_congr p1] at hs
  rcases Nat.lt_or_ge y m with c | c
  · exact L.beside_old hT' cut yk kn kn' hk ne am ml1 lo hl hs c1 c2 c3 c4 p2 p3 p4 p5 p6 p7 p8 c
  · exact L.beside_common hT' cut yk kn kn' hk ne am ml1 lo hl hs c1 c2 c3 c4 p2 p3 p4 p5 p6 p7 p8 c

end
end Loss

end KagomeFront
#print axioms KagomeFront.Loss.beside
