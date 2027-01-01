/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WindowFree

/-! # Lemma 6.1 (iv): a present ray of less than two edges behind a right corner, and the start at the shield

`m` edges of the present ray behind the lost edge, older line in the direction `1` at `(-m, 0)`.  `allowed_typ`: an edge whose ends are not dead in the sense of `Pic.dead m j` is allowed.
`allowed_shield`: the first edge of a plan that starts at the corner `(-m, 0)` itself, in the direction `2` or `3`. -/

namespace KagomeFront.Win

/-- edges with a node that is dead for `3`, but none that is dead for `m` -/
def candT (m j d : ℕ) : List (ℤ × ℤ) := grid.filter fun X => (Pic.dead 3 j X || Pic.dead 3 j (go X d 1)) && (!Pic.dead m j X && !Pic.dead m j (go X d 1))

noncomputable def typOK (m : ℕ) (line : List ℕ) : Bool := (List.range 3).all fun j => (List.range 6).all fun d => listOK (cuts m line []) j d (candT m j d)
noncomputable def shieldOK (m j : ℕ) : Bool := listOK (cuts m [1] []) j 2 [(-(m : ℤ), 0)] && listOK (cuts m [1] []) j 3 [(-(m : ℤ), 0)]

set_option maxRecDepth 100000 in
theorem typ0 : typOK 0 [1] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem typ1 : typOK 1 [1] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem typ2 : typOK 2 [1] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem shields : (shieldOK 0 0 && shieldOK 0 1 && shieldOK 0 2 && (shieldOK 1 0 && shieldOK 1 1 && shieldOK 1 2) && shieldOK 2 0) = true := by decide +kernel
/-- controls: without the older line the list for `m = 0` fails; without the older line the start at the shield fails for `m = 0` -/
theorem control_typ : typOK 0 [] = false := by decide +kernel
theorem control_shield : listOK (cuts 0 [] []) 0 2 [(0, 0)] = false := by decide +kernel

/-- **Lemma 6.1 (iv)** -/
theorem allowed_typ {m j d : ℕ} {X : ℤ × ℤ} {M : List Step} (hm : m < 3) (hj : j < 3) (hd : d < 6) (hM : ∀ s ∈ cuts m [1] [], s ∈ M) (a1 : Pic.dead m j X = false) (a2 : Pic.dead m j (go X d 1) = false) : Allowed M j X d := by
  by_cases dd : Pic.dead 3 j X = true ∨ Pic.dead 3 j (go X d 1) = true
  · have key : typOK m [1] = true := by
      interval_cases m
      · exact typ0
      · exact typ1
      · exact typ2
    unfold typOK at key
    have k3 := List.all_eq_true.1 (List.all_eq_true.1 key j (List.mem_range.2 hj)) d (List.mem_range.2 hd)
    have g := go_near (X := X) hd
    have mem : X ∈ candT m j d := List.mem_filter.2 ⟨by rcases dd with h | h <;> have b := dead_in hj h <;> exact mem_grid (by omega) (by omega) (by omega) (by omega),
      by rw [a1, a2, Bool.not_false, Bool.and_true, Bool.and_true, Bool.or_eq_true]; exact dd⟩
    exact Allowed.mono hM (listOK_sound hd k3 X mem)
  · exact allowed_free hj hd (Bool.eq_false_iff.2 fun c => dd (Or.inl c)) (Bool.eq_false_iff.2 fun c => dd (Or.inr c))

/-- the start at the shield -/
theorem allowed_shield {m j d : ℕ} {M : List Step} (hj : j < 3) (hd : d = 2 ∨ d = 3) (hm : m ≤ 1 ∨ m = 2 ∧ j = 0) (hM : ∀ s ∈ cuts m [1] [], s ∈ M) : Allowed M j (-(m : ℤ), 0) d := by
  have key : shieldOK m j = true := by
    have k := shields
    simp only [Bool.and_eq_true] at k
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, ⟨⟨e, f⟩, g⟩⟩, h⟩ := k
    rcases hm with hm | ⟨rfl, rfl⟩
    · interval_cases m <;> interval_cases j
      · exact a
      · exact b
      · exact c
      · exact e
      · exact f
      · exact g
    · exact h
  unfold shieldOK at key
  rw [Bool.and_eq_true] at key
  rcases hd with rfl | rfl
  · exact Allowed.mono hM (listOK_sound (by omega) key.1 _ (List.mem_singleton.2 rfl))
  · exact Allowed.mono hM (listOK_sound (by omega) key.2 _ (List.mem_singleton.2 rfl))

end KagomeFront.Win

#print axioms KagomeFront.Win.allowed_typ
#print axioms KagomeFront.Win.allowed_shield
