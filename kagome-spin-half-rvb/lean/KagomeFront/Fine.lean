/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Circle

/-! # The circuit in the lattice of steps

A coarse edge has three steps.  `fineP q`: the path of steps of a coarse path `q`.  **`fine_surrounds`**: a coarse circuit gives a circuit of cut steps (`Surrounds`), with the winding number `1` round `e_0`; that the points of the lost cells are outside stays a hypothesis. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Finset

/-- the point number `r` of the coarse edge from `a` to `b` -/
def third (a b : ℤ × ℤ) (r : ℤ) : ℤ × ℤ := (3 * a.1 + r * (b.1 - a.1), 3 * a.2 + r * (b.2 - a.2))

/-- the path of steps of the coarse path `q` -/
def fineP (q : ℕ → ℤ × ℤ) (i : ℕ) : ℤ × ℤ := third (q (i / 3)) (q (i / 3 + 1)) ((i % 3 : ℕ) : ℤ)

/-- the three steps of a cut coarse edge are cut -/
def fineCut (cut : ℤ × ℤ → ℤ × ℤ → Prop) (v w : ℤ × ℤ) : Prop := ∃ (a b : ℤ × ℤ) (r : ℤ), cut a b ∧ 0 ≤ r ∧ r ≤ 2 ∧ v = third a b r ∧ w = third a b (r + 1)

theorem fineP_at (q : ℕ → ℤ × ℤ) (i r : ℕ) (hr : r ≤ 3) : fineP q (3 * i + r) = third (q i) (q (i + 1)) r := by
  rcases hr.lt_or_eq with c | rfl
  · unfold fineP; rw [show (3 * i + r) / 3 = i by omega, show (3 * i + r) % 3 = r by omega]
  · unfold fineP third
    rw [show (3 * i + 3) / 3 = i + 1 by omega, show (3 * i + 3) % 3 = 0 by omega]
    apply Prod.ext <;> push_cast <;> ring

theorem cross_flat {v w : ℤ × ℤ} (h : w.2 = v.2) : cross (0, 0) v w = 0 := by
  simp only [cross]; split_ifs <;> omega

theorem cross_one {v w : ℤ × ℤ} (h : w.2 = v.2 + 1) : cross (0, 0) v w = if v.2 = 0 ∧ 0 < v.1 then 1 else 0 := by
  simp only [cross]; split_ifs <;> omega

theorem cross_back {v w : ℤ × ℤ} (h : w.2 = v.2 - 1) : cross (0, 0) v w = -(if w.2 = 0 ∧ 0 < w.1 then 1 else 0) := by
  simp only [cross]; split_ifs <;> omega

theorem fine_cross {v w : ℤ × ℤ} (n : Nb v w) : cross (0, 0) (third v w 0) (third v w 1) + cross (0, 0) (third v w 1) (third v w 2) + cross (0, 0) (third v w 2) (third v w 3) = cross (0, 0) v w := by
  have e : ∀ r, (third v w r).2 = 3 * v.2 + r * (w.2 - v.2) := fun _ => rfl
  have f : ∀ r, (third v w r).1 = 3 * v.1 + r * (w.1 - v.1) := fun _ => rfl
  rcases (show w.2 = v.2 ∨ w.2 = v.2 + 1 ∨ w.2 = v.2 - 1 by have := nb_cases n; omega) with h | h | h
  · rw [cross_flat (by rw [e, e, h]; ring), cross_flat (by rw [e, e, h]; ring), cross_flat (by rw [e, e, h]; ring), cross_flat h]; rfl
  · rw [cross_one (by rw [e, e, h]; ring), cross_one (by rw [e, e, h]; ring), cross_one (by rw [e, e, h]; ring), cross_one h, e, e, e, f, f, f, h,
      if_neg (c := 3 * v.2 + 1 * (v.2 + 1 - v.2) = 0 ∧ _) (by omega), if_neg (c := 3 * v.2 + 2 * (v.2 + 1 - v.2) = 0 ∧ _) (by omega)]
    split_ifs <;> omega
  · rw [cross_back (by rw [e, e, h]; ring), cross_back (by rw [e, e, h]; ring), cross_back (by rw [e, e, h]; ring), cross_back h, e, e, e, f, f, f, h,
      if_neg (c := 3 * v.2 + 1 * (v.2 - 1 - v.2) = 0 ∧ _) (by omega), if_neg (c := 3 * v.2 + 2 * (v.2 - 1 - v.2) = 0 ∧ _) (by omega)]
    split_ifs <;> omega

theorem fine_wind {q : ℕ → ℤ × ℤ} : ∀ M : ℕ, (∀ i, i < M → Nb (q i) (q (i + 1))) → wind (0, 0) (fineP q) (3 * M) = wind (0, 0) q M
  | 0, _ => rfl
  | M + 1, h => by
    have ih := fine_wind M fun i hi => h i (by omega)
    have f0 := fineP_at q M 0 (by omega)
    have f1 := fineP_at q M 1 (by omega)
    have f2 := fineP_at q M 2 (by omega)
    have f3 := fineP_at q M 3 (by omega)
    have c := fine_cross (h M (by omega))
    unfold wind at ih ⊢
    rw [show 3 * (M + 1) = 3 * M + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ (n := M)]
    rw [Nat.add_zero] at f0
    rw [f0, f1, show 3 * M + 1 + 1 = 3 * M + 2 by ring, f2, show 3 * M + 2 + 1 = 3 * M + 3 by ring, f3]
    push_cast
    linarith

/-- **From coarse edges to steps.** -/
theorem fine_surrounds {cut : ℤ × ℤ → ℤ × ℤ → Prop} {n : ℝ} {M : ℕ} {q : ℕ → ℤ × ℤ} (H : Surrounds cut ∅ n M q) {lost : Set (ℤ × ℤ)} (out : ∀ z ∈ lost, wind z (fineP q) (3 * M) = 0 ∧ ∀ i, i ≤ 3 * M → fineP q i ≠ z) :
    Surrounds (fineCut cut) lost (3 * n) (3 * M) (fineP q) := by
  have split : ∀ i, i ≤ 3 * M → ∃ a r, a < M ∧ r ≤ 3 ∧ i = 3 * a + r ∨ (M = 0 ∧ i = 0) := fun i hi => by
    rcases Nat.eq_zero_or_pos M with c | c
    · exact ⟨0, 0, Or.inr ⟨c, by omega⟩⟩
    · rcases Nat.lt_or_ge i (3 * M) with d | d
      · exact ⟨i / 3, i % 3, Or.inl ⟨by omega, by omega, by omega⟩⟩
      · exact ⟨M - 1, 3, Or.inl ⟨by omega, by omega, by omega⟩⟩
  have pos : M ≠ 0 := by
    rintro rfl
    have := H.round
    simp [wind] at this
  refine ⟨?_, fun i hi => ?_, by rw [fine_wind M fun i hi => (H.edge i hi).1]; exact H.round, fun i hi => ?_, fun i hi j => ?_, out⟩
  · have a := fineP_at q M 0 (by omega)
    have b := fineP_at q 0 0 (by omega)
    rw [Nat.add_zero] at a b
    rw [a, show (0 : ℕ) = 3 * 0 by rfl, b]
    unfold third
    apply Prod.ext <;> push_cast <;> rw [H.closed] <;> ring
  · obtain ⟨a, r, hr, rfl⟩ : ∃ a r : ℕ, r ≤ 2 ∧ i = 3 * a + r := ⟨i / 3, i % 3, by omega, by omega⟩
    obtain ⟨⟨d, hd⟩, c⟩ := H.edge a (by omega)
    rw [Nat.add_assoc, fineP_at q a r (by omega), fineP_at q a (r + 1) (by omega)]
    have d1 : (q (a + 1)).1 = (q a).1 + (u d).1 := congrArg Prod.fst hd
    have d2 : (q (a + 1)).2 = (q a).2 + (u d).2 := congrArg Prod.snd hd
    refine ⟨⟨d, ?_⟩, ?_⟩
    · unfold third
      apply Prod.ext
      · change _ = _ + (u d).1; rw [d1]; push_cast; ring
      · change _ = _ + (u d).2; rw [d2]; push_cast; ring
    · rcases c with c | c
      · exact Or.inl ⟨_, _, r, c, by omega, by omega, rfl, by push_cast; rfl⟩
      · refine Or.inr ⟨_, _, 2 - r, c, by omega, by omega, ?_, ?_⟩ <;> unfold third <;> apply Prod.ext <;> push_cast <;> ring
  · obtain ⟨a, r, ⟨a1, r1, rfl⟩ | ⟨c, -⟩⟩ := split i hi
    · rw [fineP_at q a r r1]
      have o := ne_pair (H.off a a1.le)
      have o' := ne_pair (H.off (a + 1) a1)
      have nn := nb_cases (H.edge a a1).1
      intro e
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only [third] at e1 e2 o o'
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl <;> push_cast at e1 e2 <;> omega
    · exact absurd c pos
  · obtain ⟨a, r, ⟨a1, r1, rfl⟩ | ⟨c, -⟩⟩ := split i hi
    · rw [fineP_at q a r r1]
      have s := H.size a a1.le j
      have s' := H.size (a + 1) a1 j
      have e : advance j (third (q a) (q (a + 1)) r) = (3 - r) * advance j (q a) + r * advance j (q (a + 1)) := by
        unfold advance adv third
        split_ifs <;> ring
      have r3 : (r : ℝ) ≤ 3 := by exact_mod_cast r1
      have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      unfold av at s s' ⊢
      rw [e]; push_cast
      nlinarith [mul_le_mul_of_nonneg_left s (by linarith : (0 : ℝ) ≤ 3 - r), mul_le_mul_of_nonneg_left s' r0]
    · exact absurd c pos

end KagomeFront
