/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Wall

/-! # A right chord is reached only through the outer edge of one of two coarse triangles

**`Board.outer`**: `p l = p m + u e` a right chord, `a < m`, `l ≤ o`, `w = p m + u (e - 1)`.  If the lost window has a triangle at the chord, it comes in through the edge from `w` in the direction `e` (then `D (l-1) = e - 1`, `D l ≠ e - 2`)
or through the edge from `p (m-1)` to `w` (then `D (m-1) = e + 1`), from outside.  All other edges next to the chord are cut.  `Board.win_front`: every coarse triangle of the window has an end of the lost edge as a corner. -/

namespace KagomeFront

open Win Finset

theorem stp_rev (X : ℤ × ℤ) {d : ℕ} (d6 : d < 6) : Win.stp (X + U d) ((d + 3) % 6) = Win.stp X d := by
  obtain ⟨a, b⟩ := X
  interval_cases d <;> simp [Win.stp, go, U] <;> omega

theorem back_p {n : ℕ} (P : Walk n) {k : ℕ} (h : k < n) : P.p (k + 1) + u (P.D k - 3) = P.p k := by
  obtain ⟨a1, a2⟩ := P.pt h
  have b1 := ux_add_three (P.D k - 3)
  have b2 := uy_add_three (P.D k - 3)
  rw [sub_add_cancel] at b1 b2
  refine Prod.ext ?_ ?_
  · change (P.p (k + 1)).1 + ux (P.D k - 3) = _; omega
  · change (P.p (k + 1)).2 + uy (P.D k - 3) = _; omega

theorem third_node {p q : ℤ × ℤ} {e : ℤ} (he : q = p + u e) : q + u (e - 2) = p + u (e - 1) := by
  obtain ⟨a1, a2⟩ := u_sum e
  subst he
  refine Prod.ext ?_ ?_
  · change p.1 + ux e + ux (e - 2) = p.1 + ux (e - 1); omega
  · change p.2 + uy e + uy (e - 2) = p.2 + uy (e - 1); omega

theorem tri_self (X : ℤ × ℤ) {d : ℕ} (d6 : d < 6) : X ∈ corners (tri X d) := by
  obtain ⟨a, b⟩ := X
  interval_cases d <;> simp [tri, mem_up, mem_dn]

theorem tri_corner' (X : ℤ × ℤ) {d : ℕ} (d6 : d < 6) : X + U ((d + 1) % 6) ∈ corners (tri X d) := by
  obtain ⟨a, b⟩ := X
  interval_cases d <;> simp [tri, U, mem_up, mem_dn] <;> omega

theorem u_zero {f : ℤ} (h : u f = 0) : False := by
  have h1 : ux f = 0 := congrArg Prod.fst h
  have h2 : uy f = 0 := congrArg Prod.snd h
  rcases u_cases f with k | k | k | k | k | k <;> omega

theorem u_two {e : ℤ} (h : u e + u (e - 1) = 0) : False := by
  have h1 : ux e + ux (e - 1) = 0 := congrArg Prod.fst h
  have h2 : uy e + uy (e - 1) = 0 := congrArg Prod.snd h
  obtain ⟨a1, a2⟩ := u_sum e
  rcases u_cases e with k | k | k | k | k | k <;> rcases u_cases (e - 1) with k' | k' | k' | k' | k' | k' <;> omega

namespace Board

variable {B : Board}

theorem cut_edge {i k : ℕ} (ak : B.a ≤ k) (ko : k < B.o) {s : Win.Step} (h : s ∈ fine (B.Γ.p k) (dir6 (B.Γ.D k))) : s ∈ (B.bare i).M := Or.inl ⟨k, ak, ko, .inl h⟩

theorem cut_tip {i k : ℕ} (ak : B.a ≤ k) (ko : k < B.o) (ne : B.Γ.D (k + 1) ≠ B.Γ.D k) {s : Win.Step} (h : s ∈ fine (B.Γ.p (k + 1)) (dir6 (B.Γ.D k))) : s ∈ (B.bare i).M := Or.inl ⟨k, ak, ko, .inr ⟨ne, h⟩⟩

theorem cut_back {i k : ℕ} (ak : B.a ≤ k) (ko : k < B.o) {s : Win.Step} (h : s ∈ fine (B.Γ.p (k + 1)) (dir6 (B.Γ.D k - 3))) : s ∈ (B.bare i).M := by
  have on := B.o_lt
  rw [B.Γ.step k (by omega)] at h
  exact cut_edge ak ko (w_fine_back h)

theorem outer (F : B.Fine) (low : B.Low) (o2 : B.o + 1 < B.n) {m l i : ℕ} {e : ℤ} (am : B.a < m) (ml : m + 1 < l) (lo : l ≤ B.o) (he : B.Γ.p l = B.Γ.p m + u e) (e1 : B.Γ.D (m - 1) - 3 < e) (e2 : e < B.Γ.D m)
    {T : Tri} (h : T ∈ (B.bare i).win (B.stepAt i)) {s : Win.Step} (hs : s ∈ fine (B.Γ.p m) (dir6 e)) (hT : s ∈ sides T) :
    ∃ T₁ ∈ (B.walled i m e).win (B.stepAt i), (B.Γ.D (l - 1) = e - 1 ∧ B.Γ.D l ≠ e - 2 ∧ Win.stp (B.Γ.p m + u (e - 1)) (dir6 e) ∈ sides (co T₁) ∧ co T₁ ≠ tri (B.Γ.p l) (dir6 (e - 2))) ∨
      (B.Γ.D (m - 1) = e + 1 ∧ Win.stp (B.Γ.p (m - 1)) (dir6 e) ∈ sides (co T₁) ∧ co T₁ ≠ tri (B.Γ.p m) (dir6 (e - 2))) := by
  have ap := B.a_pos
  obtain ⟨T₀, h0, c0, -⟩ := wall_below F am.le ml lo he e1 e2 h hs hT
  obtain ⟨cm', cl0⟩ := chord_ends F am.le ml (by omega) he e1 e2
  have cm0 := cm' am
  have sl0 : B.o = l → B.Γ.D (l - 1) < B.Γ.D l := fun q => by
    have := (strand F low am.le ml q.le (by omega) he e1 e2).2
    rwa [q] at this
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  obtain ⟨L, rfl⟩ : ∃ L, l = L + 1 := ⟨l - 1, by omega⟩
  have sw0 := fun q : B.Γ.p (B.o + 1) = B.Γ.p (M + 1) + u (e - 1) => strand F low (m := M + 1) (l := B.o + 1) (e := e - 1) am.le (by omega) (by omega) o2 q
  have cm : B.Γ.D M = e - 1 ∨ B.Γ.D M = e + 1 ∨ B.Γ.D M = e + 2 := cm0
  have cl : B.Γ.D L = e - 1 ∨ B.Γ.D L = e - 2 ∨ B.Γ.D L = e - 4 ∧ B.Γ.D (L + 1) = e - 2 := cl0
  have e1 : B.Γ.D M - 3 < e := e1
  have sl : B.o = L + 1 → B.Γ.D L < B.Γ.D (L + 1) := sl0
  have sw : B.Γ.p (B.o + 1) = B.Γ.p (M + 1) + u (e - 1) → B.Γ.D M - 3 < e - 1 → e - 1 < B.Γ.D (M + 1) → B.o + 1 = B.o ∧ B.Γ.D (B.o - 1) < B.Γ.D B.o := sw0
  change ∃ T₁ ∈ (B.walled i (M + 1) e).win (B.stepAt i), (B.Γ.D L = e - 1 ∧ B.Γ.D (L + 1) ≠ e - 2 ∧ Win.stp (B.Γ.p (M + 1) + u (e - 1)) (dir6 e) ∈ sides (co T₁) ∧ co T₁ ≠ tri (B.Γ.p (L + 1)) (dir6 (e - 2))) ∨
      (B.Γ.D M = e + 1 ∧ Win.stp (B.Γ.p M) (dir6 e) ∈ sides (co T₁) ∧ co T₁ ≠ tri (B.Γ.p (M + 1)) (dir6 (e - 2)))
  have tl := turn4 F (k := L) (by omega) (by omega)
  have w1 := third_node he
  have bk := back_p B.Γ (k := M) (by omega)
  have nf : ∀ k, k ≤ B.o → B.Γ.p (B.o + 1) ≠ B.Γ.p k := fun k hk q => B.Γ.simple k (B.o + 1) (by omega) (by omega) q.symm
  have no_w : B.Γ.p (B.o + 1) ≠ B.Γ.p (M + 1) + u (e - 1) := fun q => by
    by_cases z : B.Γ.D M = e + 2
    · rw [z, show e + 2 - 3 = e - 1 by ring] at bk
      exact nf M (by omega) (q.trans bk)
    · have := (sw q (by omega) (by omega)).1; omega
  have no_z : B.Γ.D L = e - 1 → B.Γ.D (L + 1) ≠ e - 2 → B.Γ.p (B.o + 1) ≠ B.Γ.p (L + 1) + u (e - 1) := fun z1 _ q => by
    by_cases z : B.Γ.D (L + 1) = e - 1
    · rcases lo.lt_or_eq with c | c
      · have st := B.Γ.step (L + 1) (by omega)
        rw [z] at st
        exact nf (L + 1 + 1) (by omega) (q.trans st.symm)
      · have := sl c.symm; omega
    · exact F.ends_ L (by omega) (by omega) (by omega) (B.o + 1) (by omega) (by unfold Walk.fin; rw [z1]; exact q)
  have su : ∀ f : ℤ, U ((dir6 f + 1) % 6) = u (f + 1) := fun f => by rw [u_dir6, dir6_succ]
  have t1 : e - 1 + 1 = e := by ring
  have t2 : e - 2 + 1 = e - 1 := by ring
  let S : Set Tri := {A | A = tri (B.Γ.p (M + 1)) (dir6 (e - 1)) ∨ (B.Γ.D L = e - 1 ∧ B.Γ.D (L + 1) ≠ e - 2 ∧ A = tri (B.Γ.p (L + 1)) (dir6 (e - 2))) ∨ (B.Γ.D M = e + 1 ∧ A = tri (B.Γ.p (M + 1)) (dir6 (e - 2)))}
  have sd : ∀ T, Near (B.stepAt i).1 (B.stepAt i).2 T → Win.stp (B.stepAt i).1 (B.stepAt i).2 ∈ sides T → co T ∉ S := by
    rintro T - sd c
    have f := front_corner sd
    rcases c with c | ⟨a1, a2, c⟩ | ⟨a1, c⟩ <;> rw [c] at f <;> rcases tri_mem (dir6_lt _) f with q | q | q
    · exact nf _ (by omega) q
    · rw [← u_dir6] at q; exact no_w q
    · rw [su, t1, ← he] at q; exact nf _ lo q
    · exact nf _ lo q
    · rw [← u_dir6, w1] at q; exact no_w q
    · rw [su, t2] at q; exact no_z a1 a2 q
    · exact nf _ (by omega) q
    · rw [← u_dir6, show e - 2 = B.Γ.D M - 3 by omega, bk] at q; exact nf _ (by omega) q
    · rw [su, t2] at q; exact no_w q
  have h0' : InWin (B.walled i (M + 1) e).M (B.stepAt i).1 (B.stepAt i).2 T₀ := h0
  obtain ⟨T₁, T₂, s', i1, n1, c2, k1, k2, k3, X, d, d3, fs, g1, g2⟩ := entry S sd h0' (.inl c0)
  have kc : s' ∉ (B.bare i).M := fun z => k3 (.inl z)
  have ke : s' ∉ fine (B.Γ.p (M + 1)) (dir6 e) := fun z => k3 (.inr z)
  have nS : ∀ {A A' : Tri}, ((X, d) : Win.Step) ∈ sides A → ((X, d) : Win.Step) ∈ sides A' → A ≠ A' → A ∈ S → A' ∈ S → False := fun x1 x2 ne s1 s2 => by
    rcases two_tri x1 x2 g1 ne with q | q
    · exact n1 (q ▸ s1)
    · exact n1 (q ▸ s2)
  have d1 : dir6 (e - 1) = (dir6 (e - 2) + 1) % 6 := by rw [← dir6_succ, t2]
  have d2 : (dir6 (e - 1) + 2) % 6 = (dir6 (e - 2) + 3) % 6 := by unfold dir6; omega
  have d4 : (dir6 (e - 2) + 2) % 6 = dir6 e := by unfold dir6; omega
  have E0 : Win.stp (B.Γ.p (M + 1) + U (dir6 (e - 1))) ((dir6 (e - 1) + 2) % 6) = Win.stp (B.Γ.p (L + 1)) (dir6 (e - 2)) := by
    rw [d2, ← u_dir6, ← w1, u_dir6, stp_rev _ (dir6_lt _)]
  have third : Win.stp (B.Γ.p (L + 1)) (dir6 (e - 2)) ∈ sides (tri (B.Γ.p (M + 1)) (dir6 (e - 1))) := by
    have c1 : B.Γ.p (L + 1) ∈ corners (tri (B.Γ.p (M + 1)) (dir6 (e - 1))) := by
      have := tri_corner' (B.Γ.p (M + 1)) (dir6_lt (e - 1)); rwa [su, t1, ← he] at this
    have c2 : B.Γ.p (L + 1) + U (dir6 (e - 2)) ∈ corners (tri (B.Γ.p (M + 1)) (dir6 (e - 1))) := by
      have := tri_corner (B.Γ.p (M + 1)) (dir6_lt (e - 1)); rwa [← u_dir6, ← w1, u_dir6] at this
    rcases tri_of (dir6_lt _) c1 c2 with q | q
    · rw [q]; exact tri_a _ (dir6_lt _)
    · rw [q]
      have := tri_b (B.Γ.p (L + 1)) (Nat.mod_lt (dir6 (e - 2) + 5) (by omega : 0 < 6))
      rwa [show ((dir6 (e - 2) + 5) % 6 + 1) % 6 = dir6 (e - 2) by have := dir6_lt (e - 2); omega] at this
  have ne1 : tri (B.Γ.p (M + 1)) (dir6 (e - 1)) ≠ tri (B.Γ.p (M + 1)) (dir6 (e - 2)) := by
    have := tri_ne (B.Γ.p (M + 1)) (dir6_lt (e - 2)); rwa [← d1] at this
  have ne2 : tri (B.Γ.p (M + 1)) (dir6 (e - 1)) ≠ tri (B.Γ.p (L + 1)) (dir6 (e - 2)) := fun q => by
    have c := tri_corner (B.Γ.p (M + 1)) (dir6_lt (e - 1))
    have c' : B.Γ.p (M + 1) ∈ corners (tri (B.Γ.p (M + 1)) (dir6 (e - 1))) := tri_self _ (dir6_lt _)
    rw [q] at c'
    rcases tri_mem (dir6_lt _) c' with r | r | r
    · exact B.Γ.simple (M + 1) (L + 1) (by omega) (by omega) r
    · rw [← u_dir6, w1] at r; exact u_zero (left_eq_add.1 r)
    · rw [su, t2, he, add_assoc] at r; exact u_two (left_eq_add.1 r)
  refine ⟨T₁, i1, ?_⟩
  rcases c2 with c2 | ⟨a1, a2, c2⟩ | ⟨a1, c2⟩ <;> rw [c2] at g2 <;> rcases sides_tri (dir6_lt _) g2 with q | q | q
  · exfalso
    have fm := fine_of_stp d3 q fs
    rcases cm with z | z | z
    · exact kc (cut_tip (k := M) (by omega) (by omega) (by omega) (by rw [z]; exact fm))
    · exact nS g2 (by rw [q, d1]; exact tri_b _ (dir6_lt _)) ne1 (.inl rfl) (.inr (.inr ⟨z, rfl⟩))
    · exact kc (cut_back (k := M) (by omega) (by omega) (by rw [z, show e + 2 - 3 = e - 1 by ring]; exact fm))
  · rw [← dir6_succ, t1] at q
    exact absurd (fine_of_stp d3 q fs) ke
  · exfalso
    rw [E0] at q
    have fl := fine_of_stp d3 q fs
    by_cases z : B.Γ.D (L + 1) = e - 2
    · rcases lo.lt_or_eq with c | c
      · exact kc (cut_edge (k := L + 1) (by omega) c (by rw [z]; exact fl))
      · have := sl c.symm
        have st := B.Γ.step (L + 1) (by omega)
        rw [z, w1] at st
        exact no_w (by rw [← c]; exact st)
    · rcases cl with y | y | y
      · exact nS g2 (by rw [q]; exact tri_a _ (dir6_lt _)) ne2 (.inl rfl) (.inr (.inl ⟨y, z, rfl⟩))
      · exact kc (cut_tip (k := L) (by omega) (by omega) (by omega) (by rw [y]; exact fl))
      · exact z y.2
  · exact (nS (by rw [q]; exact third) g2 ne2 (.inl rfl) (.inr (.inl ⟨a1, a2, rfl⟩))).elim
  · exfalso
    rw [← d1] at q
    have fl := fine_of_stp d3 q fs
    by_cases z : B.Γ.D (L + 1) = e - 1
    · rcases lo.lt_or_eq with c | c
      · exact kc (cut_edge (k := L + 1) (by omega) c (by rw [z]; exact fl))
      · have := sl c.symm; omega
    · exact kc (cut_tip (k := L) (by omega) (by omega) (by omega) (by rw [a1]; exact fl))
  · left
    rw [d4, ← u_dir6, w1] at q
    exact ⟨a1, a2, q ▸ g1, fun r => n1 (.inr (.inl ⟨a1, a2, r⟩))⟩
  · exfalso
    exact kc (cut_back (k := M) (by omega) (by omega) (by rw [a1, show e + 1 - 3 = e - 2 by ring]; exact fine_of_stp d3 q fs))
  · exfalso
    rw [← d1] at q
    exact nS (by rw [q]; exact tri_a _ (dir6_lt _)) g2 ne1 (.inl rfl) (.inr (.inr ⟨a1, rfl⟩))
  · right
    rw [d4, ← u_dir6, show e - 2 = B.Γ.D M - 3 by omega, bk] at q
    exact ⟨a1, q ▸ g1, fun r => n1 (.inr (.inr ⟨a1, r⟩))⟩

/-- every coarse triangle of the lost window has an end of the lost edge as a corner -/
theorem win_front {i : ℕ} {M : Set Win.Step} {T : Tri} (h : InWin M (B.stepAt i).1 (B.stepAt i).2 T) :
    (B.Γ.p B.o + if i / 3 = 0 then 0 else u (B.Γ.D B.o)) ∈ corners (co T) ∨ (B.Γ.p B.o + if i / 3 = 0 then 0 else u (B.Γ.D B.o)) + u (B.Γ.D B.o) ∈ corners (co T) := by
  rcases Near.cover (dir6_lt _) (Nat.mod_lt i (by omega : 0 < 3)) (inWin_near h) with c | c
  · exact .inl (at_co c)
  · rw [← u_dir6] at c; exact .inr (at_co c)

end Board

end KagomeFront
#print axioms KagomeFront.Board.outer
#print axioms KagomeFront.Board.win_front
