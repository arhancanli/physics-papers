/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.NoTouchB

/-! # `no_chord`: the windows of a right chord have nothing in common with the lost window -/

namespace KagomeFront

open Win Finset

namespace Board

variable {B : Board} {m l i : ℕ} {e : ℤ}

/-- the triangles behind the outer edges have no end of the chord as a corner -/
theorem door_far (C : B.RC m l e) {v : ℤ × ℤ} (hv : v = B.Γ.p m ∨ v = B.Γ.p l) : v ∉ corners (tri (B.Γ.p m + u (e - 1)) (dir6 (e - 1))) ∧ v ∉ corners (tri (B.Γ.p m + u (e - 2)) (dir6 (e - 1))) := by
  have a0 : adv (e - 1) (ux e) (uy e) = 0 := by rw [adv_dir]; split_ifs <;> omega
  have a1 : adv (e - 1) (ux (e - 1)) (uy (e - 1)) = 1 := by rw [adv_dir]; split_ifs <;> omega
  have a2 : adv (e - 1) (ux (e - 2)) (uy (e - 2)) = 1 := by rw [adv_dir]; split_ifs <;> omega
  have v0 : advance (e - 1) v = advance (e - 1) (B.Γ.p m) := by
    rcases hv with rfl | rfl
    · rfl
    · rw [C.he, adv_step, a0, add_zero]
  constructor <;> intro h <;> have t := tri_mem (dir6_lt _) h <;> rw [← u_dir6, ← dir6_succ, sub_add_cancel, ← u_dir6] at t <;> rcases t with q | q | q <;>
    (have := congrArg (advance (e - 1)) q; simp only [adv_step, a0, a1, a2] at this; omega)

/-- **`no_chord`** -/
theorem no_chord (F : B.Fine) (low : B.Low) (o2 : B.o + 2 < B.n) (aw : advance B.g (B.Γ.p B.a) + 8 ≤ advance B.g (B.Γ.p B.o)) (C : B.RC m l e) {X : ℤ × ℤ} {d : ℕ} (d6 : d < 6) (hX : X = B.Γ.p m ∧ X + U d = B.Γ.p l ∨ X = B.Γ.p l ∧ X + U d = B.Γ.p m) {j : ℕ} (j3 : j < 3) :
    (B.bare i).Apart (B.stepAt i) (own X d j) (Win.org X d j, d) := by
  have NT := no_touch (i := i) F low o2 aw _ m l e C le_rfl
  have at_ : ∀ {A : Tri}, B.Γ.p m ∈ corners A → B.Γ.p l ∈ corners A → A = tri (B.Γ.p m) (dir6 e) ∨ A = tri (B.Γ.p m) (dir6 (e - 1)) := fun x y => by
    rw [C.he, u_dir6] at y
    rcases tri_of (dir6_lt e) x y with q | q
    · exact .inl q
    · exact .inr (by rw [q, dir6_pred])
  have on_ : ∀ {T : Tri} {s : Win.Step}, s ∈ fine (B.Γ.p m) (dir6 e) → s ∈ sides T → co T = tri (B.Γ.p m) (dir6 e) ∨ co T = tri (B.Γ.p m) (dir6 (e - 1)) := fun x y => by
    obtain ⟨c1, c2⟩ := at_fine (dir6_lt _) x y
    rw [← u_dir6, ← C.he] at c2
    exact at_ (at_co c1) (at_co c2)
  have bad : ∀ {T : Tri}, T ∈ (B.bare i).win (B.stepAt i) → (windT (co T) (ringP B.Γ m l) (l - m + 1) ≠ 0 ∨ B.Beside m l e (co T)) → False := fun {T} hW r => by
    rcases r with r | r
    · obtain ⟨T₁, g1, g2⟩ := crossed F C hW r
      exact NT ⟨T₁, walled_le g1, .inr (.inl g2)⟩
    · exact NT ⟨T, hW, .inr r⟩
  have inv : ∀ T, InWin ((B.bare i).M ∪ own X d j) (Win.org X d j) d T → windT (co T) (ringP B.Γ m l) (l - m + 1) ≠ 0 ∨ B.Beside m l e (co T) := by
    intro T h
    induction h with
    | seed T nr sd =>
      obtain ⟨c1, c2⟩ := at_fine d6 (mem_fine j3) sd
      have q : co T = tri (B.Γ.p m) (dir6 e) ∨ co T = tri (B.Γ.p m) (dir6 (e - 1)) := by
        rcases hX with ⟨q1, q2⟩ | ⟨q1, q2⟩
        · exact at_ (q1 ▸ at_co c1) (q2 ▸ at_co c2)
        · exact at_ (q2 ▸ at_co c2) (q1 ▸ at_co c1)
      rcases q with q | q
      · exact .inl (by rw [q]; exact up_ne F C)
      · exact .inr (.inl q)
    | pass T T' s w h1 h2 h3 nr ih =>
      by_cases sc : s ∈ fine (B.Γ.p m) (dir6 e)
      · rcases on_ sc h3 with q | q
        · exact .inl (by rw [q]; exact up_ne F C)
        · exact .inr (.inl q)
      rcases co_pass h1 h3 with q | ⟨X', d', d3, fs, a1, a2⟩
      · rw [← q]; exact ih
      have c1 : s ∉ (B.bare i).M := fun z => h2 (.inl z)
      rcases ih with r | r
      · exact .inl (by rw [← num_pass C d3 fs c1 sc a1 a2]; exact r)
      by_cases eq : co T' = co T
      · rw [eq]; exact .inr r
      have cov : B.Γ.p m ∈ corners (co T') ∨ B.Γ.p l ∈ corners (co T') := by
        rcases Near.cover d6 j3 nr with c | c <;> rcases hX with ⟨q1, q2⟩ | ⟨q1, q2⟩
        · exact .inl (q1 ▸ at_co c)
        · exact .inr (q1 ▸ at_co c)
        · exact .inr (q2 ▸ at_co c)
        · exact .inl (q2 ▸ at_co c)
      rcases exit F low o2 C r d3 fs c1 sc a1 a2 eq with g | ⟨-, -, -, g⟩ | ⟨z, -, g⟩
      · exact .inr g
      · rw [g] at cov
        exact (cov.elim (door_far C (.inl rfl)).1 (door_far C (.inr rfl)).1).elim
      · have bk := back_p B.Γ (k := m - 1) (by have := C.ml; have := C.lo; have := B.o_lt; omega)
        rw [show m - 1 + 1 = m by have := C.am; omega, z, show e + 1 - 3 = e - 2 by ring] at bk
        rw [g, ← bk] at cov
        exact (cov.elim (door_far C (.inl rfl)).2 (door_far C (.inr rfl)).2).elim
  refine ⟨fun T hT hW => bad hW (inv T hT), fun T hT T' hT' s s1 s2 => ?_⟩
  by_contra cut
  have c1 : s ∉ (B.bare i).M := fun z => cut (.inl z)
  by_cases sc : s ∈ fine (B.Γ.p m) (dir6 e)
  · rcases on_ sc s2 with q | q
    · exact NT ⟨T', hT', .inl q⟩
    · exact NT ⟨T', hT', .inr (.inl q)⟩
  rcases co_pass s1 s2 with q | ⟨X', d', d3, fs, a1, a2⟩
  · exact bad hT' (q ▸ inv T hT)
  rcases inv T hT with r | r
  · exact bad hT' (.inl (by rw [← num_pass C d3 fs c1 sc a1 a2]; exact r))
  by_cases eq : co T' = co T
  · exact bad hT' (.inr (by rw [eq]; exact r))
  rcases exit F low o2 C r d3 fs c1 sc a1 a2 eq with g | g
  · exact bad hT' (.inr g)
  · exact no_door F low o2 aw C hT' c1 g

end Board

end KagomeFront
#print axioms KagomeFront.Board.no_chord
