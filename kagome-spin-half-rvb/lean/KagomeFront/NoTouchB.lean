/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.NoTouchA

/-! # The window does not touch a right chord

`Board.stepB`: it does not stand at the outer edge B.  **`Board.no_touch`**, **`Board.no_door`**: induction on the length `l - m` of the pocket, the longest first. -/

namespace KagomeFront

open Win Finset

namespace Board

variable {B : Board} {m l i : ℕ} {e : ℤ}

theorem stepB (F : B.Fine) (low : B.Low) (o2 : B.o + 2 < B.n) (aw : advance B.g (B.Γ.p B.a) + 8 ≤ advance B.g (B.Γ.p B.o)) (C : B.RC m l e) {T : Tri} (h : T ∈ (B.bare i).win (B.stepAt i)) {s : Win.Step} (cut : s ∉ (B.bare i).M) (dr : B.DoorB m e s (co T))
    (IH : ∀ m' l' e', B.RC m' l' e' → l - m < l' - m' → ¬ B.Touch i m' l' e') : False := by
  have C₀ := C
  obtain ⟨z, fs, cT⟩ := dr
  have off := offB F low aw C₀ z h cut fs cT IH
  obtain ⟨am, ml, lo, he, e1, e2⟩ := C
  have on := B.o_lt
  have ap := B.a_pos
  have m1 : m - 1 + 1 = m := by omega
  have bk := back_p B.Γ (k := m - 1) (by omega)
  rw [m1, z, show e + 1 - 3 = e - 2 by ring] at bk
  have yw : B.Γ.p (m - 1) + u e = B.Γ.p m + u (e - 1) := by rw [← bk, (u_base e).2.2.2.1]; abel
  have hy : B.Γ.p (m - 1) ∈ corners (co T) := by rw [cT]; exact tri_self _ (dir6_lt _)
  have am1 : B.a < m - 1 := late aw h hy (by omega)
  have m2 : m - 1 - 1 + 1 = m - 1 := by omega
  have t2 := turn4 F (k := m - 1 - 1) (by omega) (by omega)
  rw [m2] at t2
  have b2 := back_p B.Γ (k := m - 1 - 1) (by omega)
  rw [m2] at b2
  obtain ⟨v, hv, fv⟩ := front_node o2 h
  rw [cT] at hv
  have tv := tri_mem (dir6_lt _) hv
  rw [← u_dir6, ← dir6_succ, sub_add_cancel, ← u_dir6, yw] at tv
  rcases fv with ⟨k, k1, k2, rfl, k4⟩ | ⟨c, rfl⟩ <;> rcases tv with q | q | q
  · have := inj_p (by omega) (by omega) q; omega
  · by_cases y : B.Γ.D (m - 1 - 1) = e + 2
    · rw [y, show e + 2 - 3 = e - 1 by ring] at b2
      have := inj_p (by omega) (by omega) (q.trans b2); omega
    · have ko := (strand F low am1.le (l := k) (by omega) (by omega) (by omega) q (by omega) (by omega)).1
      subst ko
      exact IH (m - 1) B.o (e - 1) ⟨am1, by omega, le_rfl, q, by omega, by omega⟩ (by omega) ⟨T, h, .inl cT⟩
  · exact off k (by omega) q
  · exact F.ends_ B.o B.a_le (by omega) c (m - 1) (by omega) q.symm
  · by_cases y : B.Γ.D (m - 1 - 1) = e + 2
    · rw [y, show e + 2 - 3 = e - 1 by ring] at b2
      exact F.ends_ B.o B.a_le (by omega) c (m - 1 - 1) (by omega) (b2.symm.trans q.symm)
    · exact beta F low o2 (μ := m - 1) (ε := e - 1) am1.le (by omega) (by omega) (by omega) c q
  · exact beta F low o2 am.le (by omega) (by omega) (by omega) c q

/-- **The window of a lost step does not touch a right chord of the chain**, neither in the pocket nor beside it -/
theorem no_touch (F : B.Fine) (low : B.Low) (o2 : B.o + 2 < B.n) (aw : advance B.g (B.Γ.p B.a) + 8 ≤ advance B.g (B.Γ.p B.o)) : ∀ (r m l : ℕ) (e : ℤ), B.RC m l e → B.o - (l - m) ≤ r → ¬ B.Touch i m l e := by
  intro r
  induction r with
  | zero => intro m l e C hr; have := C.lo; have := C.am; have := C.ml; omega
  | succ r ih =>
    rintro m l e C hr ⟨T, h, hT⟩
    have IH : ∀ m' l' e', B.RC m' l' e' → l - m < l' - m' → ¬ B.Touch i m' l' e' := fun m' l' e' C' lt => ih m' l' e' C' (by have := C'.lo; omega)
    obtain ⟨T₁, h1, s, -, cut, d | d⟩ := reach_door F low o2 C h hT
    · exact stepA F low o2 aw C h1 cut d IH
    · exact stepB F low o2 aw C h1 cut d IH

/-- and it does not stand at one of the two outer edges -/
theorem no_door (F : B.Fine) (low : B.Low) (o2 : B.o + 2 < B.n) (aw : advance B.g (B.Γ.p B.a) + 8 ≤ advance B.g (B.Γ.p B.o)) (C : B.RC m l e) {T : Tri} (h : T ∈ (B.bare i).win (B.stepAt i)) {s : Win.Step} (cut : s ∉ (B.bare i).M) : ¬ (B.DoorA m l e s (co T) ∨ B.DoorB m e s (co T)) := by
  rintro (d | d)
  · exact stepA F low o2 aw C h cut d fun m' l' e' C' _ => no_touch F low o2 aw _ m' l' e' C' le_rfl
  · exact stepB F low o2 aw C h cut d fun m' l' e' C' _ => no_touch F low o2 aw _ m' l' e' C' le_rfl

end Board

end KagomeFront
#print axioms KagomeFront.Board.no_touch
#print axioms KagomeFront.Board.no_door
