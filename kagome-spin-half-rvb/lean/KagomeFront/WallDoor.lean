/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WallBeta
import KagomeFront.WallLeft

/-! # The coarse triangles beside a right chord and their two outer edges

`Board.RC`: a right chord `p l = p m + u e` with `a < m`, `l ≤ o`.  `Board.Beside`: the coarse triangle on the side away from the pocket, and its one or two neighbours that can be reached without a cut.
**`Board.exit`**: who leaves these triangles without a cut and not over the chord does it through one of two outer edges (`DoorA`, `DoorB`).
**`Board.reach_door`**: if the lost window has one of these triangles, or the one in the pocket at the chord, it stands at an outer edge, outside. -/

namespace KagomeFront

open Win Finset

theorem tri_turn (X : ℤ × ℤ) (f : ℤ) : tri (X + u f) (dir6 (f + 2)) = tri X (dir6 f) := by
  have h : dir6 (f + 2) = (dir6 f + 2) % 6 := by unfold dir6; omega
  rw [h, u_dir6]
  have d := dir6_lt f
  obtain ⟨a, b⟩ := X
  generalize dir6 f = k at d ⊢
  interval_cases k <;> simp only [tri, U, Prod.mk_add_mk, Prod.mk.injEq] <;> first | (simp; done) | (norm_num; done) | (refine ⟨⟨?_, ?_⟩, ?_⟩ <;> first | omega | rfl) | (simp; omega)

theorem tri_other {V : ℤ × ℤ} {g : ℤ} {A : Tri} {x : Win.Step} (q : x = Win.stp V (dir6 g)) (h : x ∈ sides A) : A = tri V (dir6 g) ∨ A = tri V (dir6 (g - 1)) := by
  have e : (dir6 (g - 1) + 1) % 6 = dir6 g := by rw [← dir6_succ, sub_add_cancel]
  have b := tri_b V (dir6_lt (g - 1))
  have n := tri_ne V (dir6_lt (g - 1))
  rw [e] at b n
  exact two_tri (q ▸ tri_a V (dir6_lt g)) (q ▸ b) h n

/-- the three neighbours of a coarse triangle -/
theorem nbr3 {V X : ℤ × ℤ} {f : ℤ} {A : Tri} {d : ℕ} (d3 : d < 3) {s : Win.Step} (fs : s ∈ fine X d) (a1 : ((X, d) : Win.Step) ∈ sides (tri V (dir6 f))) (a2 : ((X, d) : Win.Step) ∈ sides A) (ne : A ≠ tri V (dir6 f)) :
    (s ∈ fine V (dir6 f) ∧ A = tri V (dir6 (f - 1))) ∨ (s ∈ fine V (dir6 (f + 1)) ∧ A = tri V (dir6 (f + 1))) ∨ (s ∈ fine (V + u f) (dir6 (f + 2)) ∧ A = tri (V + u f) (dir6 (f + 1))) := by
  rcases sides_tri (dir6_lt _) a1 with q | q | q
  · exact .inl ⟨fine_of_stp d3 q fs, (tri_other q a2).resolve_left ne⟩
  · rw [← dir6_succ] at q
    refine .inr (.inl ⟨fine_of_stp d3 q fs, (tri_other q a2).resolve_right fun z => ne ?_⟩)
    rwa [add_sub_cancel_right] at z
  · rw [show (dir6 f + 2) % 6 = dir6 (f + 2) by unfold dir6; omega, ← u_dir6] at q
    refine .inr (.inr ⟨fine_of_stp d3 q fs, ?_⟩)
    have := (tri_other q a2).resolve_left fun z => ne (by rw [z, tri_turn])
    rwa [show f + 2 - 1 = f + 1 by ring] at this

namespace Board

/-- a right chord of the chain behind `p a` -/
structure RC (B : Board) (m l : ℕ) (e : ℤ) : Prop where
  am : B.a < m
  ml : m + 1 < l
  lo : l ≤ B.o
  he : B.Γ.p l = B.Γ.p m + u e
  e1 : B.Γ.D (m - 1) - 3 < e
  e2 : e < B.Γ.D m

def Beside (B : Board) (m l : ℕ) (e : ℤ) (A : Tri) : Prop :=
  A = tri (B.Γ.p m) (dir6 (e - 1)) ∨ (B.Γ.D (l - 1) = e - 1 ∧ B.Γ.D l ≠ e - 2 ∧ A = tri (B.Γ.p l) (dir6 (e - 2))) ∨ (B.Γ.D (m - 1) = e + 1 ∧ A = tri (B.Γ.p m) (dir6 (e - 2)))

def DoorA (B : Board) (m l : ℕ) (e : ℤ) (s : Win.Step) (A : Tri) : Prop :=
  B.Γ.D (l - 1) = e - 1 ∧ B.Γ.D l ≠ e - 2 ∧ s ∈ fine (B.Γ.p m + u (e - 1)) (dir6 e) ∧ A = tri (B.Γ.p m + u (e - 1)) (dir6 (e - 1))

def DoorB (B : Board) (m : ℕ) (e : ℤ) (s : Win.Step) (A : Tri) : Prop :=
  B.Γ.D (m - 1) = e + 1 ∧ s ∈ fine (B.Γ.p (m - 1)) (dir6 e) ∧ A = tri (B.Γ.p (m - 1)) (dir6 (e - 1))

variable {B : Board} {m l : ℕ} {e : ℤ}

/-- the plan does not go from the front to the third corner -/
theorem no_third (F : B.Fine) (low : B.Low) (o2 : B.o + 2 < B.n) (C : B.RC m l e) : B.Γ.p (B.o + 1) ≠ B.Γ.p m + u (e - 1) := by
  obtain ⟨am, ml, lo, he, e1, e2⟩ := C
  intro q
  have bk := back_p B.Γ (k := m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega] at bk
  by_cases z : B.Γ.D (m - 1) = e + 2
  · rw [z, show e + 2 - 3 = e - 1 by ring] at bk
    exact B.Γ.simple (m - 1) (B.o + 1) (by omega) (by omega) (bk.symm.trans q.symm)
  · obtain ⟨cm, -⟩ := chord_ends F am.le ml (by omega) he e1 e2
    have cm := cm am
    have := (strand F low am.le (l := B.o + 1) (by omega) (by omega) (by omega) q (by omega) (by omega)).1
    omega

theorem exit (F : B.Fine) (low : B.Low) (o2 : B.o + 2 < B.n) (C : B.RC m l e) {i : ℕ} {A A' : Tri} (hA : B.Beside m l e A) {X : ℤ × ℤ} {d : ℕ} (d3 : d < 3) {s : Win.Step} (fs : s ∈ fine X d)
    (cut : s ∉ (B.bare i).M) (nc : s ∉ fine (B.Γ.p m) (dir6 e)) (a1 : ((X, d) : Win.Step) ∈ sides A) (a2 : ((X, d) : Win.Step) ∈ sides A') (ne : A' ≠ A) :
    B.Beside m l e A' ∨ B.DoorA m l e s A' ∨ B.DoorB m e s A' := by
  have no_w := no_third F low o2 C
  obtain ⟨am, ml, lo, he, e1, e2⟩ := C
  have ap := B.a_pos
  have on := B.o_lt
  obtain ⟨cm', cl⟩ := chord_ends F am.le ml (by omega) he e1 e2
  have cm := cm' am
  have sl : B.o = l → B.Γ.D (l - 1) < B.Γ.D l := fun q => by
    have := (strand F low am.le ml q.le (by omega) he e1 e2).2
    rwa [q] at this
  have w1 := third_node he
  have m1 : m - 1 + 1 = m := by omega
  have l1 : l - 1 + 1 = l := by omega
  have bk := back_p B.Γ (k := m - 1) (by omega)
  rw [m1] at bk
  have t0 : tri (B.Γ.p l) (dir6 (e - 3)) = tri (B.Γ.p m) (dir6 (e - 1)) := by
    have h1 := tri_turn (B.Γ.p m) (e - 1)
    have h2 := tri_turn (B.Γ.p m + u (e - 1)) (e + 1)
    rw [show B.Γ.p m + u (e - 1) + u (e + 1) = B.Γ.p l by rw [he, (u_base e).1]; abel] at h2
    rw [show e - 1 + 2 = e + 1 by ring] at h1
    rw [show dir6 (e - 3) = dir6 (e + 1 + 2) by unfold dir6; omega, h2, h1]
  rcases hA with rfl | ⟨a3, a4, rfl⟩ | ⟨a3, rfl⟩
  · rcases nbr3 d3 fs a1 a2 ne with ⟨h, q⟩ | ⟨h, q⟩ | ⟨h, q⟩
    · rw [show e - 1 - 1 = e - 2 by ring] at q
      rcases cm with z | z | z
      · exact (cut (cut_tip (k := m - 1) (by omega) (by omega) (by rw [m1]; omega) (by rw [m1, z]; exact h))).elim
      · exact .inl (.inr (.inr ⟨z, q⟩))
      · exact (cut (cut_back (k := m - 1) (by omega) (by omega) (by rw [m1, z, show e + 2 - 3 = e - 1 by ring]; exact h))).elim
    · rw [sub_add_cancel] at h
      exact (nc h).elim
    · rw [show e - 1 + 2 = e + 1 by ring] at h
      rw [sub_add_cancel] at q
      have h' : s ∈ fine (B.Γ.p l) (dir6 (e - 2)) := w_fine_back (by rw [w1, show dir6 (e - 2 - 3) = dir6 (e + 1) by unfold dir6; omega]; exact h)
      have q' : A' = tri (B.Γ.p l) (dir6 (e - 2)) := by rw [q, ← tri_turn (B.Γ.p l) (e - 2), w1, sub_add_cancel]
      by_cases z : B.Γ.D l = e - 2
      · exfalso
        rcases lo.lt_or_eq with c | c
        · exact cut (cut_edge (k := l) (by omega) c (by rw [z]; exact h'))
        · have st := B.Γ.step l (by omega)
          rw [z, w1] at st
          exact no_w (by rw [← c]; exact st)
      · rcases cl with y | y | y
        · exact .inl (.inr (.inl ⟨y, z, q'⟩))
        · exact (cut (cut_tip (k := l - 1) (by omega) (by omega) (by rw [l1]; omega) (by rw [l1, y]; exact h'))).elim
        · exact (z y.2).elim
  · rcases nbr3 d3 fs a1 a2 ne with ⟨h, q⟩ | ⟨h, q⟩ | ⟨h, q⟩
    · rw [show e - 2 - 1 = e - 3 by ring, t0] at q
      exact .inl (.inl q)
    · rw [show e - 2 + 1 = e - 1 by ring] at h
      exfalso
      by_cases z : B.Γ.D l = e - 1
      · rcases lo.lt_or_eq with c | c
        · exact cut (cut_edge (k := l) (by omega) c (by rw [z]; exact h))
        · have := sl c.symm; omega
      · exact cut (cut_tip (k := l - 1) (by omega) (by omega) (by rw [l1]; omega) (by rw [l1, a3]; exact h))
    · rw [w1, sub_add_cancel] at h
      rw [w1, show e - 2 + 1 = e - 1 by ring] at q
      exact .inr (.inl ⟨a3, a4, h, q⟩)
  · rw [a3, show e + 1 - 3 = e - 2 by ring] at bk
    rcases nbr3 d3 fs a1 a2 ne with ⟨h, q⟩ | ⟨h, q⟩ | ⟨h, q⟩
    · exact (cut (cut_back (k := m - 1) (by omega) (by omega) (by rw [m1, a3, show e + 1 - 3 = e - 2 by ring]; exact h))).elim
    · rw [show e - 2 + 1 = e - 1 by ring] at q
      exact .inl (.inl q)
    · rw [bk, sub_add_cancel] at h
      rw [bk, show e - 2 + 1 = e - 1 by ring] at q
      exact .inr (.inr ⟨a3, h, q⟩)

/-- the two sides of the chord have different winding numbers -/
theorem up_ne (F : B.Fine) (C : B.RC m l e) : windT (tri (B.Γ.p m) (dir6 e)) (ringP B.Γ m l) (l - m + 1) ≠ 0 := by
  obtain ⟨am, ml, lo, he, e1, e2⟩ := C
  have on := B.o_lt
  have st := ring_st (P := B.Γ) (by omega : m < l) (by omega) he
  have cl := ring_cl (P := B.Γ) (by omega : m < l)
  have low := below_zero F am.le ml (by omega) he e2 (e - 1 - (B.Γ.D (m - 1) - 3)).toNat (by omega)
  rw [show B.Γ.D (m - 1) - 3 + ((e - 1 - (B.Γ.D (m - 1) - 3)).toNat : ℤ) = e - 1 by omega] at low
  have j := windT_jump (q := ringP B.Γ m l) (M := l - m) st cl (T := tri (B.Γ.p m) (dir6 e)) (T' := tri (B.Γ.p m) (dir6 (e - 1))) (s := Win.stp (B.Γ.p m) (dir6 e)) (tri_a _ (dir6_lt _))
    (by have := tri_b (B.Γ.p m) (dir6_lt (e - 1)); rwa [← dir6_succ, sub_add_cancel] at this) (by have := tri_ne (B.Γ.p m) (dir6_lt (e - 1)); rwa [← dir6_succ, sub_add_cancel] at this)
    (fun k hk => fan_free am.le ml (by omega) he e2 e1 le_rfl k (by omega) (fun _ => hk))
    (by rw [ringP_in (by omega), ringP_end (by omega), show m + (l - m) = l by omega, w_uses_stp (dir6_lt _), ← u_dir6]; exact .inr ⟨rfl, he⟩)
    (by rw [ringP_in (by omega), ringP_end (by omega), show m + (l - m) = l by omega]; exact fun q => B.Γ.simple m l (by omega) (by omega) q.symm)
  rw [low] at j
  omega

/-- a window triangle with a number that is not 0: the window has crossed the chord -/
theorem crossed (F : B.Fine) (C : B.RC m l e) {i : ℕ} {T : Tri} (h : T ∈ (B.bare i).win (B.stepAt i)) (num : windT (co T) (ringP B.Γ m l) (l - m + 1) ≠ 0) :
    ∃ T₁ ∈ (B.walled i m e).win (B.stepAt i), co T₁ = tri (B.Γ.p m) (dir6 (e - 1)) := by
  obtain ⟨am, ml, lo, he, e1, e2⟩ := C
  rcases wall_or (m := m) (e := e) h with h | ⟨T₁, h1, s₁, k1, k2⟩
  · exact absurd (wall am.le ml lo he h) num
  · obtain ⟨T₂, g1, g2, -⟩ := wall_below F am.le ml lo he e1 e2 (walled_le h1) k1 k2
    exact ⟨T₂, g1, g2⟩

/-- the number does not change over an edge that is no edge of the loop -/
theorem num_edge (C : B.RC m l e) {A A' : Tri} {x : Win.Step} (a1 : x ∈ sides A) (a2 : x ∈ sides A') (no : ∀ k, m ≤ k → k < l → ¬ Uses x (B.Γ.p k) (B.Γ.p (k + 1))) (nc : ¬ Uses x (B.Γ.p l) (B.Γ.p m)) :
    windT A (ringP B.Γ m l) (l - m + 1) = windT A' (ringP B.Γ m l) (l - m + 1) := by
  obtain ⟨am, ml, lo, he, e1, e2⟩ := C
  have on := B.o_lt
  refine windT_cross (ring_st (P := B.Γ) (by omega : m < l) (by omega) he) (ring_cl (P := B.Γ) (by omega : m < l)) a1 a2 (fun j hj hu => ?_)
  rcases Nat.lt_or_ge (m + j) l with c | c
  · rw [ringP_in (by omega), ringP_in (by omega)] at hu
    exact no (m + j) (by omega) c hu
  · obtain rfl : j = l - m := by omega
    rw [ringP_in (by omega), ringP_end (by omega), show m + (l - m) = l by omega] at hu
    exact nc hu

/-- nor over an edge with a step that is not cut, if it is not the chord -/
theorem num_pass (C : B.RC m l e) {i : ℕ} {A A' : Tri} {X : ℤ × ℤ} {d : ℕ} (d3 : d < 3) {s : Win.Step} (fs : s ∈ fine X d) (cut : s ∉ (B.bare i).M) (nc : s ∉ fine (B.Γ.p m) (dir6 e))
    (a1 : ((X, d) : Win.Step) ∈ sides A) (a2 : ((X, d) : Win.Step) ∈ sides A') : windT A (ringP B.Γ m l) (l - m + 1) = windT A' (ringP B.Γ m l) (l - m + 1) := by
  have on := B.o_lt
  have lo := C.lo
  have am := C.am
  refine num_edge C a1 a2 (fun k k1 k2 hu => ?_) (fun hu => ?_)
  · rw [B.Γ.step k (by omega)] at hu
    exact cut (cut_edge (by omega) (by omega) (fine_use d3 hu fs))
  · rw [C.he] at hu
    exact nc (fine_use d3 (uses_swap hu) fs)

/-- **if the window has a triangle beside the chord, it stands at an outer edge** -/
theorem reach_door (F : B.Fine) (low : B.Low) (o2 : B.o + 2 < B.n) (C : B.RC m l e) {i : ℕ} {T : Tri} (h : T ∈ (B.bare i).win (B.stepAt i)) (hT : co T = tri (B.Γ.p m) (dir6 e) ∨ B.Beside m l e (co T)) :
    ∃ T₁ ∈ (B.bare i).win (B.stepAt i), ∃ s ∈ sides T₁, s ∉ (B.bare i).M ∧ (B.DoorA m l e s (co T₁) ∨ B.DoorB m e s (co T₁)) := by
  have no_w := no_third F low o2 C
  obtain ⟨T₀, h0, c0⟩ : ∃ T₀ ∈ (B.walled i m e).win (B.stepAt i), B.Beside m l e (co T₀) := by
    rcases hT with c | c
    · obtain ⟨T₁, g1, g2⟩ := crossed F C h (by rw [c]; exact up_ne F C)
      exact ⟨T₁, g1, .inl g2⟩
    · rcases wall_or (m := m) (e := e) h with h | ⟨T₁, h1, s₁, k1, k2⟩
      · exact ⟨T, h, c⟩
      · obtain ⟨T₂, g1, g2, -⟩ := wall_below F C.am.le C.ml C.lo C.he C.e1 C.e2 (walled_le h1) k1 k2
        exact ⟨T₂, g1, .inl g2⟩
  have nf : ∀ k, k ≤ B.o → B.Γ.p (B.o + 1) ≠ B.Γ.p k := fun k hk q => B.Γ.simple k (B.o + 1) (by omega) (by omega) q.symm
  have su : ∀ f : ℤ, U ((dir6 f + 1) % 6) = u (f + 1) := fun f => by rw [u_dir6, dir6_succ]
  have sd : ∀ T, Near (B.stepAt i).1 (B.stepAt i).2 T → Win.stp (B.stepAt i).1 (B.stepAt i).2 ∈ sides T → co T ∉ {A | B.Beside m l e A} := by
    rintro T - sd c
    have f := front_corner sd
    obtain ⟨am, ml, lo, he, e1, e2⟩ := C
    have w1 := third_node he
    have bk := back_p B.Γ (k := m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega] at bk
    rcases c with c | ⟨a1, a2, c⟩ | ⟨a1, c⟩ <;> rw [c] at f <;> rcases tri_mem (dir6_lt _) f with q | q | q
    · exact nf _ (by omega) q
    · rw [← u_dir6] at q; exact no_w q
    · rw [su, sub_add_cancel, ← he] at q; exact nf _ lo q
    · exact nf _ lo q
    · rw [← u_dir6, w1] at q; exact no_w q
    · rw [su, show e - 2 + 1 = e - 1 by ring] at q
      by_cases z : B.Γ.D l = e - 1
      · rcases lo.lt_or_eq with c | c
        · have st := B.Γ.step l (by omega)
          rw [z] at st
          exact nf (l + 1) (by omega) (q.trans st.symm)
        · have := (strand F low am.le ml c.ge (by omega) he e1 e2).2
          rw [← c] at this; omega
      · exact F.ends_ (l - 1) (by omega) (by omega) (by rw [show l - 1 + 1 = l by omega]; omega) (B.o + 1) (by omega) (by unfold Walk.fin; rw [show l - 1 + 1 = l by omega, a1]; exact q)
    · exact nf _ (by omega) q
    · rw [← u_dir6, show e - 2 = B.Γ.D (m - 1) - 3 by omega, bk] at q; exact nf _ (by omega) q
    · rw [su, show e - 2 + 1 = e - 1 by ring] at q; exact no_w q
  have h0' : InWin (B.walled i m e).M (B.stepAt i).1 (B.stepAt i).2 T₀ := h0
  obtain ⟨T₁, T₂, s', i1, n1, c2, k1, k2, k3, X, d, d3, fs, g1, g2⟩ := entry _ sd h0' c0
  have r := exit F low o2 C (i := i) c2 d3 fs (fun z => k3 (.inl z)) (fun z => k3 (.inr z)) g2 g1 (fun q => n1 (q ▸ c2))
  exact ⟨T₁, walled_le i1, s', k1, fun z => k3 (.inl z), r.resolve_left n1⟩

end Board

end KagomeFront
#print axioms KagomeFront.Board.reach_door
