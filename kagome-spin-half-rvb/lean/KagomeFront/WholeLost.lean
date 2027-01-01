/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WholeFits
import KagomeFront.WholeDead
import KagomeFront.Moves2

/-! # The dead nodes of whole plans in Section 7

`Lost.change`: the conditions `Lost` of Section 7 ask of the dead nodes only that they are not too far away and that two places next to the front are dead.  `deadW_near`: these nodes are dead in the sense of `DeadW`, they belong to none of the three exceptions.
So `Lost` holds with `DeadW` (`Board.lostW`).  `Board.join_alive`: no node of the joined path behind its first one is dead in this sense. -/

namespace KagomeFront

open Pic

theorem Lost.change {n a o : ℕ} {g : ℤ} {P : Walk n} {Dead Dead' : ℤ × ℤ → Prop} (L : Lost P g a o Dead) (h0 : ∀ q, Dead' q → Dead q) (h1 : Dead' (P.p o + u (P.D o))) (h2 : Dead' (P.p o + u (P.D o + 1))) : Lost P g a o Dead' :=
  { a_pos := L.a_pos, a_lt := L.a_lt, o_lt := L.o_lt, base := L.base, target := L.target, slit := L.slit, far := L.far, deep := L.deep, lastP := L.lastP, turns := L.turns
    ends_ := L.ends_, ends_ne := L.ends_ne, two := L.two, low := fun q hq => L.low q (h0 q hq), high := fun q hq => L.high q (h0 q hq), one := h1, left_ := h2 }

/-- the three nodes next to the front that `Lost` can ask for are in none of the exceptions of `DeadW` -/
theorem deadW_near {A : ℕ → ℤ} {M r K i : ℕ} (hi : i < 6) {q : ℤ × ℤ} (h : q = (((i / 3 : ℕ) : ℤ) + 1, 0) ∨ q = (((i / 3 : ℕ) : ℤ), 1) ∨ q = (((i / 3 : ℕ) : ℤ) + 1, -1)) : DeadW A M r K i q := by
  refine ⟨?_, ?_, fun c => ?_, fun c => ?_⟩
  · interval_cases i <;> rcases h with rfl | rfl | rfl <;> decide
  · unfold Behind
    rcases h with rfl | rfl | rfl <;> split_ifs <;> dsimp only <;> omega
  · have c := c.1
    rcases h with rfl | rfl | rfl <;> dsimp only at c <;> omega
  · have c := c.2.1
    rcases h with rfl | rfl | rfl <;> dsimp only at c <;> omega

/-- **`Lost` for the dead nodes of whole plans**, in the frame of the pictures; `L`: `Lost` with more dead nodes, those of the pictures (`deadW_dead`) -/
theorem Board.lostW {B : Board} {i M r K : ℕ} (hi : i < 6) {Dead : ℤ × ℤ → Prop} (dd : ∀ q, DeadW B.back M r K i q → Dead q) (L : Lost B.turned B.gt B.a (B.o + i / 3) Dead) :
    Lost B.turned B.gt B.a (B.o + i / 3) (DeadW B.back M r K i) := by
  have D0 : B.turned.D B.o = 0 := sub_self _
  have on := L.o_lt
  rcases (show i / 3 = 0 ∨ i / 3 = 1 by omega) with e | e
  · refine L.change dd ?_ ?_
    · rw [show B.o + i / 3 = B.o by omega, B.turned_front, D0]; exact deadW_near hi (Or.inl (by rw [e]; decide))
    · rw [show B.o + i / 3 = B.o by omega, B.turned_front, D0]; exact deadW_near hi (Or.inr (Or.inl (by rw [e]; decide)))
  · have p1 : B.turned.p (B.o + 1) = (1, 0) := by rw [B.turned.step B.o (by omega), B.turned_front, D0]; decide
    have D1 : B.turned.D (B.o + 1) = 0 ∨ B.turned.D (B.o + 1) = -1 := by
      have := B.right B.o le_rfl (by omega)
      change B.Γ.D (B.o + 1) - B.Γ.D B.o = 0 ∨ B.Γ.D (B.o + 1) - B.Γ.D B.o = -1
      omega
    refine L.change dd ?_ ?_
    · rw [show B.o + i / 3 = B.o + 1 by omega, p1]
      rcases D1 with D1 | D1 <;> rw [D1]
      · exact deadW_near hi (Or.inl (by rw [e]; decide))
      · exact deadW_near hi (Or.inr (Or.inr (by rw [e]; decide)))
    · rw [show B.o + i / 3 = B.o + 1 by omega, p1]
      rcases D1 with D1 | D1 <;> rw [D1]
      · exact deadW_near hi (Or.inr (Or.inl (by rw [e]; decide)))
      · exact deadW_near hi (Or.inl (by rw [e]; decide))

theorem tail_mem {ds : List ℤ} {P : ℤ × ℤ} {t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ ds.length) : node P ds t ∈ (nodes P ds).tail := by
  cases ds with
  | nil => simp only [List.length_nil] at h2; omega
  | cons d ds =>
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    exact mem_nodes ds (P + u d) t' (by simpa using h2)

theorem node_drop (N : List ℤ) (P : ℤ × ℤ) {v : ℕ} (hv : v ≤ N.length) (t : ℕ) : node (node P N v) (N.drop v) t = node P N (v + t) := by
  have e := node_append_right (N.take v) (N.drop v) P t
  rw [List.take_append_drop, List.length_take, min_eq_left hv] at e
  have e2 := node_append_left (N.take v) (N.drop v) P v (by rw [List.length_take]; omega)
  rw [List.take_append_drop] at e2
  rw [e, e2]

/-- **The joined path is alive**: the new part by `Plan.alive`, the rest by `rest_usable` (the last clause of `PlanW`, here `us`) -/
theorem Board.join_alive {B : Board} {l : List ℕ} {r T N J₀ : ℕ} (h : B.Good l r T N J₀) {k m i y kd : ℕ} {P : ℤ × ℤ} {d : ℤ} {R : List ℕ} (hi : i < 6)
    (p : Plan ⟨false, l.take k, 0⟩ B.back m T N i y kd P d R)
    (us : ∀ q ∈ (nodes (lastNode (0, 0) (dirs 0 (l.take k))) (dirs (-k) (l.drop k))).tail ++ tips (lastNode (0, 0) (dirs 0 (l.take k))) (dirs (-k) (l.drop k) ++ [-(l.length : ℤ)]),
      ¬ DeadW B.back (B.o - B.a) r (l.headD 0) i q) {v t : ℕ} (hv : v < (dirs d R).length) (h1 : 1 ≤ t) (h2 : t ≤ ((dirs d R).drop v ++ dirs (-k) (l.drop k)).length) :
    ¬ DeadW B.back (B.o - B.a) r (l.headD 0) i (node (node P (dirs d R) v) ((dirs d R).drop v ++ dirs (-k) (l.drop k)) t) := by
  have ld : ((dirs d R).drop v).length = (dirs d R).length - v := List.length_drop
  rw [List.length_append] at h2
  rcases le_or_gt t ((dirs d R).length - v) with c | c
  · rw [node_append_left _ _ _ _ (by omega), node_drop _ _ hv.le]
    intro z
    have a1 := p.alive.1 _ (List.mem_append_left _ (tail_mem (P := P) (ds := dirs d R) (t := v + t) (by omega) (by omega)))
    rw [deadW_dead h.cls h.far hi z] at a1
    simp at a1
  · obtain ⟨t', rfl⟩ : ∃ t', t = ((dirs d R).drop v).length + t' := ⟨t - ((dirs d R).drop v).length, by omega⟩
    have fits : Fits false (dirs 0 (l.take k)) P (dirs d R) := p.fits
    rw [node_append_right, node_drop _ _ hv.le, show v + ((dirs d R).drop v).length = (dirs d R).length by omega, fits.arrive rfl, ← lastNode_eq]
    exact us _ (List.mem_append_left _ (tail_mem (by omega) (by omega)))

end KagomeFront

#print axioms KagomeFront.Board.lostW
#print axioms KagomeFront.Board.join_alive
