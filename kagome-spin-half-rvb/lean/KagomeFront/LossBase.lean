/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Colour
import KagomeFront.OtherRight
import KagomeFront.CornPath

/-! # What is known of a loss

`Board.Around`: the third corner of a coarse triangle next to the lost window is dead (a statement about the table of dead nodes).  `Board.Pocket`: the lost window does not enter the pocket behind a left chord whose outer neighbour is not reached.
`Loss`: everything that is known of a loss.  `Loss.beside`: the window does not touch a triangle with a new node.  The window of an edge is followed with four classes of coarse triangles (`NN`, `C2`, `C3`, `C4`). -/

namespace KagomeFront

open Win Finset

def Board.Around (B : Board) (i : ℕ) (Dead : ℤ × ℤ → Prop) : Prop := ∀ (T T' : Tri) (s : Win.Step), T' ∈ (B.bare i).win (B.stepAt i) → s ∈ sides T → s ∈ sides T' → s ∉ (B.bare i).M → co T ≠ co T' → ∀ v ∈ corners (co T), Dead v

def Board.Pocket (B : Board) (i : ℕ) (Dead : ℤ × ℤ → Prop) : Prop := ∀ T' ∈ (B.bare i).win (B.stepAt i), ∀ (m l : ℕ) (f g : ℤ), B.a < m → m + 1 < l → l ≤ B.o + i / 3 → B.Γ.p l = B.Γ.p m + u f → B.Γ.D m < f → f < B.Γ.D (m - 1) + 3 →
  ¬ KagomeFront.Reach B.Γ (B.o + i / 3) Dead (B.Γ.p m + u (f + 1)) → f + 3 ≤ g → g + 1 ≤ B.Γ.D (l - 1) + 3 → co T' ≠ tri (B.Γ.p l) (dir6 g)

/-- all that is known of a loss -/
structure Loss (B t : Board) (i σ y : ℕ) (Dead : ℤ × ℤ → Prop) : Prop where
  h : Bk.NewPath B t (B.o + i / 3) σ Dead y
  F : B.Fine
  Ft : t.Fine
  low : B.Low
  i6 : i < 6
  o2 : B.o + 2 < B.n
  N : B.NearD i Dead
  aw : advance B.g (B.Γ.p B.a) + 8 ≤ advance B.g (B.Γ.p B.o)
  yo : y < B.o ∨ y = B.o ∧ B.Γ.D B.o ≠ B.Γ.D (B.o - 1)
  clause : B.Γ.D y = B.Γ.D (y - 1) ∨ B.Γ.D y = B.Γ.D (y - 1) - 1 ∧ Dead (B.Γ.p y + u (B.Γ.D (y - 1) + 1)) → Dead (B.Γ.p y) → Lf.Reach B.Γ B.g B.a (B.o + i / 3) Dead (B.Γ.p y + u (B.Γ.D (y - 1) + 1)) →
    (y + 1 = B.o + i / 3 ∨ ∀ j, j ≤ B.o + i / 3 → B.Γ.p j ≠ B.Γ.p y + u (B.Γ.D (y - 1) + 1)) → y < B.o + i / 3 → t.Γ.D y ≠ B.Γ.D (y - 1) + 2
  around : B.Around i Dead
  pocket : B.Pocket i Dead

/-- the step `s` lies on the coarse edge from `v` to `w` -/
def Sd (s : Win.Step) (v w : ℤ × ℤ) : Prop := ∃ e : ℤ, w = v + u e ∧ s ∈ fine v (dir6 e)

theorem pass_side {T T' : Tri} {s : Win.Step} (h1 : s ∈ sides T) (h3 : s ∈ sides T') (ne : co T ≠ co T') :
    ∃ v w, v ∈ corners (co T) ∧ w ∈ corners (co T) ∧ v ∈ corners (co T') ∧ w ∈ corners (co T') ∧ Sd s v w ∧ Sd s w v := by
  rcases co_pass h1 h3 with q | ⟨X, d, d3, fs, -, -⟩
  · exact absurd q ne
  have d6 : d < 6 := by omega
  obtain ⟨x1, x2⟩ := at_fine d6 fs h1
  obtain ⟨y1, y2⟩ := at_fine d6 fs h3
  have dd : dir6 (d : ℤ) = d := by unfold dir6; omega
  have ud : U d = u (d : ℤ) := by rw [u_dir6, dd]
  refine ⟨X, X + U d, at_co x1, at_co x2, at_co y1, at_co y2, ⟨d, by rw [ud], by rw [dd]; exact fs⟩, ⟨(d : ℤ) + 3, by rw [ud]; exact (u_opp (by omega)).symm, ?_⟩⟩
  rw [show dir6 ((d : ℤ) + 3) = (d + 3) % 6 by unfold dir6; omega]; exact edge_sym d6 fs

theorem Sd.ne {s : Win.Step} {v w : ℤ × ℤ} (h : Sd s v w) : w ≠ v := by
  obtain ⟨e, rfl, -⟩ := h
  exact fun z => u_zero (add_eq_left.1 z)

/-- the third corners of two triangles with a common edge are not neighbours -/
theorem third_far {A A' : Tri} {v x x' : ℤ × ℤ} {e : ℤ} (ne : A ≠ A') (a1 : v ∈ corners A) (a2 : v + u e ∈ corners A) (b1 : v ∈ corners A') (b2 : v + u e ∈ corners A') (x1 : x ∈ corners A) (x2 : x ≠ v) (x3 : x ≠ v + u e)
    (y1 : x' ∈ corners A') (y2 : x' ≠ v) (y3 : x' ≠ v + u e) (e' : ℤ) : x' ≠ x + u e' := by
  intro q
  obtain ⟨-, f1⟩ := side_far (dir6 e) (dir6_lt e)
  have g := f1 (dir6 e') (dir6_lt _)
  rw [show U ((dir6 e + 1) % 6) = u (e + 1) from by rw [← dir6_succ, u_dir6], show U ((dir6 e + 5) % 6) = u (e - 1) from by rw [← dir6_pred, u_dir6], ← u_dir6 e'] at g
  have up : ∀ {z}, z ∈ corners (tri v (dir6 e)) → z ≠ v → z ≠ v + u e → z = v + u (e + 1) := fun h p1 p2 => by
    rcases tri_mem' h with r | r | r
    exacts [absurd r p1, absurd r p2, r]
  have dn : ∀ {z}, z ∈ corners (tri v (dir6 (e - 1))) → z ≠ v → z ≠ v + u e → z = v + u (e - 1) := fun h p1 p2 => by
    rcases tri_mem' h with r | r | r
    · exact absurd r p1
    · exact r
    · rw [sub_add_cancel] at r; exact absurd r p2
  rcases tri_of' a1 a2 with r | r <;> rcases tri_of' b1 b2 with r' | r'
  · exact ne (r.trans r'.symm)
  · rw [r] at x1; rw [r'] at y1
    rw [up x1 x2 x3, dn y1 y2 y3, add_assoc] at q
    exact g.1 (add_left_cancel q).symm
  · rw [r] at x1; rw [r'] at y1
    rw [dn x1 x2 x3, up y1 y2 y3, add_assoc] at q
    exact g.2 (add_left_cancel q).symm
  · exact ne (r.trans r'.symm)

theorem corner_adv1 {T : Tri} {v w : ℤ × ℤ} (g : ℤ) (h : v ∈ corners (co T)) (k : w ∈ corners (co T)) : advance g v ≤ advance g w + 1 ∧ advance g w ≤ advance g v + 1 := by
  by_cases q : w = v
  · rw [q]; omega
  · obtain ⟨e, rfl⟩ := corner_step h k q
    have := Board.adv_nb g v e
    omega

variable {B t : Board} {i σ y : ℕ} {Dead : ℤ × ℤ → Prop}

namespace Loss

section
variable (L : Loss B t i σ y Dead)
include L

theorem nums : y ≤ B.o ∧ y < t.n ∧ t.a = B.a ∧ t.g = B.g ∧ B.a < y ∧ 1 ≤ B.a ∧ y ≤ t.o ∧ t.o ≤ y + 1 := by
  have R := L.h.renew
  have := L.yo
  exact ⟨by omega, lt_of_le_of_lt R.o_ge t.o_lt, R.a, L.h.g, L.h.full.a_lt, B.a_pos, R.o_ge, R.o_le⟩

theorem reach {T : Tri} (hT : T ∈ (B.bare i).win (B.stepAt i)) {v : ℤ × ℤ} (hv : v ∈ corners (co T)) : Dead v ∧ KagomeFront.Reach B.Γ (B.o + i / 3) Dead v :=
  Board.win_reach' L.F L.i6 (by have := L.o2; omega) L.N hT (co_at hv)

theorem new {k : ℕ} (yk : y < k) (kn : k ≤ t.n) : ¬ KagomeFront.Reach B.Γ (B.o + i / 3) Dead (t.Γ.p k) := fun r => L.h.full.alive k yk kn (Lf.Reach.of r)

theorem mid {m : ℕ} (my : m ≤ y) (lo : advance B.g (B.Γ.p B.o) ≤ advance B.g (t.Γ.p m) + 7) :
    t.a < m ∧ m + 1 < t.n ∧ advance t.g (t.Γ.p 0) + 2 ≤ advance t.g (t.Γ.p m) ∧ advance t.g (t.Γ.p m) + 2 ≤ advance t.g (t.Γ.p t.n) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := L.nums
  have R := L.h.renew
  have f := Board.far7 L.F (show m ≤ B.o by omega)
  have aw := L.aw
  have d := L.F.deep B.a le_rfl (by have := B.o_lt; omega)
  have goal := R.goal
  have pm := R.p m my
  rw [pm] at lo
  rw [n4, goal, R.p 0 (by omega), pm]
  have am : B.a < m := by
    by_contra z
    have := B.slit m (by omega)
    omega
  refine ⟨by omega, ?_, by omega, by omega⟩
  by_contra z
  have z : m + 1 = t.n := by omega
  have s := t.Γ.step m (by omega)
  have nb := Board.adv_nb B.g (t.Γ.p m) (t.Γ.D m)
  rw [← s, show t.Γ.p (m + 1) = t.Γ.p t.n from congrArg t.Γ.p z, goal, pm] at nb
  omega

theorem kinds (v : ℤ × ℤ) : (∃ m, m ≤ y ∧ t.Γ.p m = v) ∨ (∃ k, y < k ∧ k ≤ t.n ∧ t.Γ.p k = v) ∨ ∀ j, j ≤ t.n → t.Γ.p j ≠ v := by
  by_cases h : ∃ j, j ≤ t.n ∧ t.Γ.p j = v
  · obtain ⟨j, j1, j2⟩ := h
    rcases Nat.lt_or_ge y j with w | w
    · exact .inr (.inl ⟨j, w, j1, j2⟩)
    · exact .inl ⟨j, w, j2⟩
  · push_neg at h; exact .inr (.inr h)

theorem next {v : ℤ × ℤ} {e : ℤ} (r : t.Right v) (off : ∀ j, j ≤ t.n → t.Γ.p j ≠ v + u e) (lo : advance B.g (B.Γ.p B.o) ≤ advance B.g v + 7) (hi : advance B.g v ≤ advance B.g (B.Γ.p B.o) + 6) : t.Right (v + u e) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := L.nums
  have R := L.h.renew
  obtain ⟨z, z1, z2, q⟩ := r
  have f := Board.far7 L.F (le_refl B.o)
  have aw := L.aw
  have s0 := B.slit 0 (by omega)
  have nb := Board.adv_nb B.g v e
  have goal := R.goal
  have p0 := R.p 0 (by omega)
  have on := t.o_lt
  exact ⟨z, z1, z2, q.next (by omega) e off (by rw [n4, p0]; omega) (by rw [n4, goal]; omega)⟩

theorem closed {m : ℕ} (my : m ≤ y) (lo : advance B.g (B.Γ.p B.o) ≤ advance B.g (t.Γ.p m) + 7) {A : Tri} (r : t.AtR m A) {v : ℤ × ℤ} (hv : v ∈ corners A) (ne : v ≠ t.Γ.p m) :
    ∃ e : ℤ, v = t.Γ.p m + u e ∧ t.Γ.D (m - 1) - 3 ≤ e ∧ e ≤ t.Γ.D m ∧ (e = t.Γ.D m → v = t.Γ.p (m + 1)) ∧ (e = t.Γ.D (m - 1) - 3 → v = t.Γ.p (m - 1)) := by
  obtain ⟨a1, a2, -, -⟩ := L.mid my lo
  have s := t.Γ.step m (by omega)
  have b := back_step t.Γ (i := m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega] at b
  obtain ⟨f, f1, f2, rfl⟩ := r
  rcases tri_mem' hv with q | q | q
  · exact absurd q ne
  · exact ⟨f, q, f1, by omega, fun z => by omega, fun z => by rw [q, ← b, u_congr (show (f - (t.Γ.D (m - 1) + 3)) % 6 = 0 by omega)]⟩
  · exact ⟨f + 1, q, by omega, f2, fun z => by rw [q, s, z], fun z => by omega⟩

/-- a corner off the path of a triangle that is right at a common node is right of the path -/
theorem right_off {m : ℕ} (my : m ≤ y) (lo : advance B.g (B.Γ.p B.o) ≤ advance B.g (t.Γ.p m) + 7) {A : Tri} (r : t.AtR m A) {v : ℤ × ℤ} (hv : v ∈ corners A) (off : ∀ j, j ≤ t.n → t.Γ.p j ≠ v) : t.Right v := by
  obtain ⟨a1, a2, -, -⟩ := L.mid my lo
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := L.nums
  obtain ⟨e, q, e1, e2, e3, e4⟩ := L.closed my lo r hv (fun z => off m (by omega) z.symm)
  have x1 : e ≠ t.Γ.D m := fun z => off (m + 1) (by omega) (e3 z).symm
  have x2 : e ≠ t.Γ.D (m - 1) - 3 := fun z => off (m - 1) (by omega) (e4 z).symm
  rw [q] at off ⊢
  exact Board.start_right L.Ft a1.le (by omega) (by omega) (by omega) off

end
end Loss

end KagomeFront
