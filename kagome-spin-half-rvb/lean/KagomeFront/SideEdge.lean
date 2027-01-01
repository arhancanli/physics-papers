/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.SideStep

/-! # Points of edges

`one_eq`, `side_edge_eq`, `share`, `ctr_off`: which points of the fine lattice lie on an edge, and on which one. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Finset

/-! ## Points of edges -/

/-- a node as a point of the fine lattice -/
def tr (a : ℤ × ℤ) : ℤ × ℤ := (3 * a.1, 3 * a.2)

theorem u6 (d : ℤ) : u d = (1, 0) ∨ u d = (0, 1) ∨ u d = (-1, 1) ∨ u d = (-1, 0) ∨ u d = (0, -1) ∨ u d = (1, -1) := by
  have h := nb_cases (⟨d, rfl⟩ : Nb (0, 0) ((0, 0) + u d))
  simp only [zero_add, Prod.fst_add, Prod.snd_add] at h
  rcases h with h | h | h | h | h | h
  · exact Or.inl (Prod.ext (by simpa using h.1) (by simpa using h.2))
  · exact Or.inr (Or.inl (Prod.ext (by simpa using h.1) (by simpa using h.2)))
  · exact Or.inr (Or.inr (Or.inl (Prod.ext (by simpa using h.1) (by simpa using h.2))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext (by simpa using h.1) (by simpa using h.2)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext (by simpa using h.1) (by simpa using h.2))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Prod.ext (by simpa using h.1) (by simpa using h.2))))))

theorem u_row (d : ℤ) : -1 ≤ (u d).2 ∧ (u d).2 ≤ 1 := by rcases u6 d with h | h | h | h | h | h <;> rw [h] <;> constructor <;> norm_num

theorem u_same {e d : ℤ} (h : u e = u d) : (6 : ℤ) ∣ e - d := by
  rw [u_dir6, u_dir6] at h
  have key : ∀ a, a < 6 → ∀ b, b < 6 → Win.U a = Win.U b → a = b := by decide
  have q := key _ (dir6_lt e) _ (dir6_lt d) h
  unfold dir6 at q; omega

theorem third_one (a v : ℤ × ℤ) : third a (a + v) 1 = tr a + v := by unfold third tr; ext <;> simp
theorem third_two (a v : ℤ × ℤ) : third a (a + v) 2 = tr a + v + v := by unfold third tr; ext <;> simp <;> ring
theorem third_three (a v : ℤ × ℤ) : third a (a + v) 3 = tr (a + v) := by unfold third tr; ext <;> simp <;> ring
theorem tr_add (a v : ℤ × ℤ) : tr (a + v) = tr a + v + v + v := by unfold tr; ext <;> simp <;> ring

theorem node_add (a : ℤ × ℤ) : a + u 3 + u 0 = a := by rw [add_assoc, show u 3 + u 0 = 0 by rfl, add_zero]
theorem nb_arc (p : ℤ × ℤ) (x : ℤ) : Nb (p + u x) (p + u (x + 1)) := ⟨x + 2, by rw [u_left x, add_assoc]⟩

/-- size of a unit vector -/
theorem u_cmp (d : ℤ) : -1 ≤ (u d).1 ∧ (u d).1 ≤ 1 ∧ -1 ≤ (u d).2 ∧ (u d).2 ≤ 1 ∧ -1 ≤ (u d).1 + (u d).2 ∧ (u d).1 + (u d).2 ≤ 1 ∧ ((u d).1 ≠ 0 ∨ (u d).2 ≠ 0) := by
  rcases u6 d with h | h | h | h | h | h <;> rw [h] <;> norm_num

/-- the first point of an edge lies on no other edge -/
theorem one_eq {a c : ℤ × ℤ} {e d r : ℤ} (r0 : 0 ≤ r) (r3 : r ≤ 3) (h : third c (c + u d) r = tr a + u e) : (a = c ∧ u e = u d) ∨ (a = c + u d ∧ u e + u d = 0) := by
  have p := u_cmp d
  have q := u_cmp e
  generalize u d = P at *
  generalize u e = Q at *
  obtain ⟨a1, a2⟩ := a
  obtain ⟨c1, c2⟩ := c
  obtain ⟨p1, p2⟩ := P
  obtain ⟨q1, q2⟩ := Q
  simp only [third, tr, Prod.mk_add_mk, Prod.mk.injEq, Prod.mk_eq_zero] at h p q ⊢
  interval_cases r <;> omega

/-- points 1 to 3 of the edge from `a` to `b` on the edge from `c` to `d`: then `b` is an end of it -/
theorem side_edge_eq {a c : ℤ × ℤ} {e d r s : ℤ} (r0 : 0 ≤ r) (r3 : r ≤ 3) (s1 : 1 ≤ s) (s3 : s ≤ 3) (h : third c (c + u d) r = third a (a + u e) s) : a + u e = c ∨ a + u e = c + u d := by
  have p := u_cmp d
  have q := u_cmp e
  generalize u d = P at *
  generalize u e = Q at *
  obtain ⟨a1, a2⟩ := a
  obtain ⟨c1, c2⟩ := c
  obtain ⟨p1, p2⟩ := P
  obtain ⟨q1, q2⟩ := Q
  simp only [third, Prod.mk_add_mk, Prod.mk.injEq] at h p q ⊢
  interval_cases r <;> interval_cases s <;> omega

/-- a point of two edges, not the last point of the first one: the first edge begins at an end of the other one, and if the point is no node, it ends there too -/
theorem share {a c : ℤ × ℤ} {e d r s : ℤ} (r0 : 0 ≤ r) (r2 : r ≤ 2) (s0 : 0 ≤ s) (s3 : s ≤ 3) (h : third c (c + u d) r = third a (a + u e) s) : (c = a ∨ c = a + u e) ∧ (1 ≤ r → c + u d = a ∨ c + u d = a + u e) ∧ (s ≤ 2 → (c = a ∧ r = s) ∨ (c = a + u e ∧ c + u d = a)) := by
  have p := u_cmp d
  have q := u_cmp e
  generalize u d = P at *
  generalize u e = Q at *
  obtain ⟨a1, a2⟩ := a
  obtain ⟨c1, c2⟩ := c
  obtain ⟨p1, p2⟩ := P
  obtain ⟨q1, q2⟩ := Q
  simp only [third, Prod.mk_add_mk, Prod.mk.injEq] at h p q ⊢
  interval_cases r <;> interval_cases s <;> refine ⟨?_, fun _ => ?_, fun _ => ?_⟩ <;> omega

theorem ctr_mod (d : ℤ) : u (d - 1) + u d = (1, 1) ∨ u (d - 1) + u d = (-1, 2) ∨ u (d - 1) + u d = (-2, 1) ∨ u (d - 1) + u d = (-1, -1) ∨ u (d - 1) + u d = (1, -2) ∨ u (d - 1) + u d = (2, -1) := by
  rw [u_dir6 (d - 1), u_dir6 d, show dir6 d = (dir6 (d - 1) + 1) % 6 by unfold dir6; omega]
  have key : ∀ e, e < 6 → Win.U e + Win.U ((e + 1) % 6) = (1, 1) ∨ Win.U e + Win.U ((e + 1) % 6) = (-1, 2) ∨ Win.U e + Win.U ((e + 1) % 6) = (-2, 1) ∨ Win.U e + Win.U ((e + 1) % 6) = (-1, -1) ∨ Win.U e + Win.U ((e + 1) % 6) = (1, -2) ∨ Win.U e + Win.U ((e + 1) % 6) = (2, -1) := by decide
  exact key _ (dir6_lt (d - 1))

/-- the centre of a triangle lies on no edge -/
theorem ctr_off {a c : ℤ × ℤ} {d d' r : ℤ} (r0 : 0 ≤ r) (r3 : r ≤ 3) : third c (c + u d') r ≠ tr a + u (d - 1) + u d := fun h => by
  have p := u_cmp d'
  rw [add_assoc] at h
  generalize u d' = P at *
  obtain ⟨a1, a2⟩ := a
  obtain ⟨c1, c2⟩ := c
  obtain ⟨p1, p2⟩ := P
  rcases ctr_mod d with q | q | q | q | q | q <;> rw [q] at h <;> simp only [third, tr, Prod.mk_add_mk, Prod.mk.injEq] at h p <;> interval_cases r <;> omega

end KagomeFront
