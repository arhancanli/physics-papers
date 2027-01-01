/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Rule

/-! # Step (d): a closed lattice path that goes once round `e_0` separates it from far points

No turning numbers and no simple path are needed.  `cross q v w`: the edge from `v` to `w` crosses the half-row to the right of `q`, counted with sign; `wind q p m`: the sum over a path.
* `wind_nb`: for a closed path it is the same at two neighbours that are not on the path; `wind_far`: it is `0` far away.  Hence `wind_separates`: if it is not `0` at `e_0`, every lattice path from `e_0` to a far point meets the closed path.
That the arm of the walk has the sum `1`: ArmWind. -/

set_option maxHeartbeats 3200000

namespace KagomeFront

open Finset

/-- two neighbours of the lattice -/
def Nb (v w : ℤ × ℤ) : Prop := ∃ d : ℤ, w = v + u d

theorem nb_cases {v w : ℤ × ℤ} (h : Nb v w) : (w.1 = v.1 + 1 ∧ w.2 = v.2) ∨ (w.1 = v.1 ∧ w.2 = v.2 + 1) ∨ (w.1 = v.1 - 1 ∧ w.2 = v.2 + 1) ∨ (w.1 = v.1 - 1 ∧ w.2 = v.2) ∨
    (w.1 = v.1 ∧ w.2 = v.2 - 1) ∨ (w.1 = v.1 + 1 ∧ w.2 = v.2 - 1) := by
  obtain ⟨d, rfl⟩ := h
  simp only [u, ux, uy, Prod.fst_add, Prod.snd_add]
  split_ifs <;> omega

theorem ne_pair {v q : ℤ × ℤ} (h : v ≠ q) : v.1 ≠ q.1 ∨ v.2 ≠ q.2 := by
  by_contra a
  rw [not_or, not_not, not_not] at a
  exact h (Prod.ext a.1 a.2)

/-- the edge from `v` to `w` crosses the half-row to the right of `q`, just above the row of `q`; counted `1` upwards, `-1` downwards -/
def cross (q v w : ℤ × ℤ) : ℤ := (if v.2 = q.2 ∧ w.2 = q.2 + 1 ∧ q.1 < v.1 then 1 else 0) - (if w.2 = q.2 ∧ v.2 = q.2 + 1 ∧ q.1 < w.1 then 1 else 0)

/-- the crossings of a path with the half-row to the right of `q`: for a closed path its winding number round `q` -/
def wind (q : ℤ × ℤ) (p : ℕ → ℤ × ℤ) (m : ℕ) : ℤ := ∑ i ∈ range m, cross q (p i) (p (i + 1))

theorem cross_up {q v w : ℤ × ℤ} (x : ℤ) (hx : x = q.1 ∨ x = q.1 - 1) (h : Nb v w) (a : v ≠ q) (b : w ≠ q) (a' : v ≠ (x, q.2 + 1)) (b' : w ≠ (x, q.2 + 1)) :
    cross q v w - cross (x, q.2 + 1) v w = (if w.2 = q.2 + 1 ∧ x < w.1 then 1 else 0) - (if v.2 = q.2 + 1 ∧ x < v.1 then 1 else 0) := by
  have a := ne_pair a; have b := ne_pair b; have a' := ne_pair a'; have b' := ne_pair b'
  simp only at a' b'
  simp only [cross]
  rcases nb_cases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx with hx | hx <;> clear h <;> split_ifs <;> omega

theorem cross_side {q v w : ℤ × ℤ} (h : Nb v w) (a : v ≠ (q.1 + 1, q.2)) (b : w ≠ (q.1 + 1, q.2)) : cross q v w = cross (q.1 + 1, q.2) v w := by
  have a := ne_pair a; have b := ne_pair b
  simp only at a b
  simp only [cross]
  split_ifs <;> omega

/-- the winding numbers round two neighbours differ by a sum that vanishes for a closed path -/
theorem cross_nb {q q' : ℤ × ℤ} (h : Nb q q') : ∃ F : ℤ × ℤ → ℤ, ∀ v w, Nb v w → v ≠ q → w ≠ q → v ≠ q' → w ≠ q' → cross q v w - cross q' v w = F w - F v := by
  rcases nb_cases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain rfl : q' = (q.1 + 1, q.2) := Prod.ext h1 h2
    exact ⟨fun _ => 0, fun v w n _ _ a b => by rw [cross_side n a b]; ring⟩
  · obtain rfl : q' = (q.1, q.2 + 1) := Prod.ext h1 h2
    exact ⟨_, fun v w n a b a' b' => cross_up q.1 (Or.inl rfl) n a b a' b'⟩
  · obtain rfl : q' = (q.1 - 1, q.2 + 1) := Prod.ext h1 h2
    exact ⟨_, fun v w n a b a' b' => cross_up (q.1 - 1) (Or.inr rfl) n a b a' b'⟩
  · obtain rfl : q = (q'.1 + 1, q'.2) := Prod.ext (by omega) h2.symm
    exact ⟨fun _ => 0, fun v w n a b _ _ => by rw [cross_side (q := q') n a b]; ring⟩
  · obtain rfl : q = (q'.1, q'.2 + 1) := Prod.ext h1.symm (by omega)
    refine ⟨fun z => -(if z.2 = q'.2 + 1 ∧ q'.1 < z.1 then 1 else 0), fun v w n a b a' b' => ?_⟩
    have := cross_up (q := q') q'.1 (Or.inl rfl) n a' b' a b
    linarith
  · obtain rfl : q = (q'.1 - 1, q'.2 + 1) := Prod.ext (by omega) (by omega)
    refine ⟨fun z => -(if z.2 = q'.2 + 1 ∧ q'.1 - 1 < z.1 then 1 else 0), fun v w n a b a' b' => ?_⟩
    have := cross_up (q := q') (q'.1 - 1) (Or.inr rfl) n a' b' a b
    linarith

/-- **The winding number is constant off the path.** -/
theorem wind_nb {q q' : ℤ × ℤ} (h : Nb q q') {p : ℕ → ℤ × ℤ} {m : ℕ} (st : ∀ i, i < m → Nb (p i) (p (i + 1))) (cl : p m = p 0) (a : ∀ i, i ≤ m → p i ≠ q) (b : ∀ i, i ≤ m → p i ≠ q') : wind q p m = wind q' p m := by
  obtain ⟨F, hF⟩ := cross_nb h
  have e : wind q p m - wind q' p m = ∑ i ∈ range m, (F (p (i + 1)) - F (p i)) := by
    unfold wind
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i hi => by
      have := mem_range.1 hi
      exact hF _ _ (st i this) (a i (by omega)) (a (i + 1) (by omega)) (b i (by omega)) (b (i + 1) (by omega))
  rw [sum_range_sub (fun i => F (p i)) m, cl] at e
  linarith

theorem cross_far (j : ℤ) (q : ℤ × ℤ) : ∃ F : ℤ × ℤ → ℤ, ∀ v w, Nb v w → advance j v < advance j q → advance j w < advance j q → cross q v w = F w - F v := by
  rcases (show j % 6 = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3 ∨ j % 6 = 4 ∨ j % 6 = 5 by omega) with h | h | h | h | h | h
  · refine ⟨fun _ => 0, fun v w _ a b => ?_⟩
    simp only [advance, adv, h] at a b
    simp at a b
    simp only [cross]; split_ifs <;> omega
  · refine ⟨fun _ => 0, fun v w n a b => ?_⟩
    simp only [advance, adv, h] at a b
    simp at a b
    simp only [cross]; split_ifs <;> omega
  · refine ⟨fun _ => 0, fun v w n a b => ?_⟩
    simp only [advance, adv, h] at a b
    simp at a b
    simp only [cross]; split_ifs <;> omega
  · refine ⟨fun z => if q.2 + 1 ≤ z.2 then 1 else 0, fun v w n a b => ?_⟩
    simp only [advance, adv, h] at a b
    simp at a b
    have := nb_cases n
    simp only [cross]; split_ifs <;> omega
  · refine ⟨fun z => if q.2 + 1 ≤ z.2 then 1 else 0, fun v w n a b => ?_⟩
    simp only [advance, adv, h] at a b
    simp at a b
    have := nb_cases n
    simp only [cross]; split_ifs <;> omega
  · refine ⟨fun _ => 0, fun v w n a b => ?_⟩
    simp only [advance, adv, h] at a b
    simp at a b
    simp only [cross]; split_ifs <;> omega

/-- far away the winding number is `0` -/
theorem wind_far {q : ℤ × ℤ} {j : ℤ} {p : ℕ → ℤ × ℤ} {m : ℕ} (st : ∀ i, i < m → Nb (p i) (p (i + 1))) (cl : p m = p 0) (a : ∀ i, i ≤ m → advance j (p i) < advance j q) : wind q p m = 0 := by
  obtain ⟨F, hF⟩ := cross_far j q
  have e : wind q p m = ∑ i ∈ range m, (F (p (i + 1)) - F (p i)) := sum_congr rfl fun i hi => by
    have := mem_range.1 hi
    exact hF _ _ (st i this) (a i (by omega)) (a (i + 1) (by omega))
  rw [e, sum_range_sub (fun i => F (p i)) m, cl]; ring

/-- **Two points with different winding numbers are separated**: a lattice path between them meets the closed path. -/
theorem wind_path {p : ℕ → ℤ × ℤ} {m : ℕ} (st : ∀ i, i < m → Nb (p i) (p (i + 1))) (cl : p m = p 0) {r : ℕ → ℤ × ℤ} {k : ℕ} (rs : ∀ i, i < k → Nb (r i) (r (i + 1))) (off : ∀ i, i ≤ k → ∀ i', i' ≤ m → p i' ≠ r i) :
    wind (r 0) p m = wind (r k) p m := by
  induction k with
  | zero => rfl
  | succ k ih => exact (ih (fun i hi => rs i (by omega)) fun i hi => off i (by omega)).trans (wind_nb (rs k (by omega)) st cl (off k (by omega)) (off (k + 1) le_rfl))

theorem wind_separates {n : ℝ} {p : ℕ → ℤ × ℤ} {m : ℕ} (st : ∀ i, i < m → Nb (p i) (p (i + 1))) (cl : p m = p 0) (sz : ∀ i, i ≤ m → ∀ j, av j (p i) ≤ n) {r : ℕ → ℤ × ℤ} {k : ℕ}
    (rs : ∀ i, i < k → Nb (r i) (r (i + 1))) (w0 : wind (r 0) p m ≠ 0) (far : ∃ j, n < av j (r k)) : ∃ i, i ≤ k ∧ ∃ i', i' ≤ m ∧ p i' = r i := by
  by_contra h
  push_neg at h
  obtain ⟨j, hj⟩ := far
  refine w0 ((wind_path st cl rs h).trans (wind_far (j := j) st cl fun i hi => ?_))
  have := lt_of_le_of_lt (sz i hi j) hj
  unfold av at this
  exact_mod_cast this

end KagomeFront
