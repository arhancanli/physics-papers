/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.SidePart

/-! # The direction of the edge that ends on `K'`

**`touch_dir`**: a simple path starts downwards in its highest node, runs on the left of `K'` below row 0, and its next edge, of counted direction `δ ≥ 5`, ends on `K'`.  Then `δ ≤ 7`.
Reason: go on along `K'` to the bottom (`kWalk`); the last direction is `4` or `5` up to the full turns in `δ`, and a simple path from the top to the bottom that starts with `4` ends below `9` (`Walk.same_turn`). -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win

variable {x : ℕ → ℤ} {w : ℤ}

theorem uu4 : u 4 = (0, -1) := by rw [u_dir6]; decide
theorem uu5 : u 5 = (1, -1) := by rw [u_dir6]; decide
theorem uu6 : u 6 = (1, 0) := by rw [u_dir6]; decide
theorem uu7 : u 7 = (0, 1) := by rw [u_dir6]; decide
theorem uu8 : u 8 = (-1, 1) := by rw [u_dir6]; decide
theorem uu9 : u 9 = (-1, 0) := by rw [u_dir6]; decide
theorem uu10 : u 10 = (0, -1) := by rw [u_dir6]; decide
theorem uu_add (q r : ℤ) : u (6 * q + r) = u r := by rw [u_dir6, u_dir6]; congr 1; unfold dir6; congr 1; omega

theorem kn_step (k : KLine x w) (j : ℕ) : kn x (j + 1) = kn x j + u (if x (j + 1) = x j then 4 else 5) := by
  rcases k.step j with s | s
  · rw [if_pos s, uu4]; unfold kn; rw [s]; ext <;> simp; ring
  · rw [if_neg (by omega), uu5]; unfold kn; rw [s]; ext <;> simp; ring

/-- the path up to `p m`, the edge to `K'`, then `M` edges of `K'` downwards -/
def kWalk (k : KLine x w) {n : ℕ} (P : Walk n) {m : ℕ} (mn : m ≤ n) (left : ∀ i, i ≤ m → (P.p i).2 ≤ -1 → LeftK x (P.p i)) {δ q : ℤ} {b : ℕ} (b1 : 1 ≤ b) (e : P.p m + u δ = kn x b)
    (tu : -2 ≤ δ - P.D (m - 1) ∧ δ - P.D (m - 1) ≤ 2) (hδ : 6 * q + 5 ≤ δ ∧ δ ≤ 6 * q + 7) (h7 : δ = 6 * q + 7 → x (b + 1) = x b + 1) (M : ℕ) : Walk (m + 1 + M) where
  p i := if i ≤ m then P.p i else kn x (b + (i - (m + 1)))
  D i := if i < m then P.D i else if i = m then δ else 6 * q + (if x (b + (i - (m + 1)) + 1) = x (b + (i - (m + 1))) then 4 else 5)
  step i hi := by
    rcases lt_trichotomy i m with h | h | h
    · rw [if_pos (show i + 1 ≤ m by omega), if_pos h.le, if_pos h]; exact P.step i (by omega)
    · rw [if_neg (show ¬ i + 1 ≤ m by omega), if_pos h.le, if_neg (show ¬ i < m by omega), if_pos h, h, e, Nat.sub_self, Nat.add_zero]
    · obtain ⟨j, rfl⟩ : ∃ j, i = m + 1 + j := ⟨i - (m + 1), by omega⟩
      rw [if_neg (show ¬ m + 1 + j + 1 ≤ m by omega), if_neg (show ¬ m + 1 + j ≤ m by omega), if_neg (show ¬ m + 1 + j < m by omega), if_neg (show ¬ m + 1 + j = m by omega), uu_add,
        show m + 1 + j + 1 - (m + 1) = j + 1 by omega, show m + 1 + j - (m + 1) = j by omega, ← Nat.add_assoc]
      exact kn_step k (b + j)
  simple i j ij hj := by
    have kl : ∀ i, i ≤ m → ∀ c, 1 ≤ c → P.p i ≠ kn x c := fun i hi c c1 h => by
      have l := left i hi (by rw [h]; unfold kn; dsimp only; omega)
      rw [h] at l; exact not_left x c l
    by_cases h2 : j ≤ m
    · rw [if_pos (show i ≤ m by omega), if_pos h2]; exact P.simple i j ij (by omega)
    · rw [if_neg h2]
      by_cases h1 : i ≤ m
      · rw [if_pos h1]; exact kl i h1 _ (by omega)
      · rw [if_neg h1]; intro h
        have h := congrArg Prod.snd h
        unfold kn at h; dsimp only at h; omega
  turn i hi := by
    rcases lt_trichotomy (i + 1) m with h | h | h
    · rw [if_pos h, if_pos (show i < m by omega)]; exact P.turn i (by omega)
    · rw [if_neg (show ¬ i + 1 < m by omega), if_pos h, if_pos (show i < m by omega)]
      rw [show m - 1 = i by omega] at tu; exact tu
    · rw [if_neg (show ¬ i + 1 < m by omega), if_neg (show ¬ i + 1 = m by omega), if_neg (show ¬ i < m by omega)]
      by_cases h' : i = m
      · rw [if_pos h', show i + 1 - (m + 1) = 0 by omega, Nat.add_zero b]
        by_cases c : x (b + 1) = x b
        · rw [if_pos c]
          have : δ ≠ 6 * q + 7 := fun h => by have := h7 h; omega
          constructor <;> omega
        · rw [if_neg c]; constructor <;> omega
      · rw [if_neg h']; split_ifs <;> constructor <;> omega

/-- **the edge that ends on `K'` has a direction at most 7** -/
theorem touch_dir (k : KLine x w) {n : ℕ} (P : Walk n) {m : ℕ} (m1 : 1 ≤ m) (mn : m ≤ n) (D0 : P.D 0 = 4) (p0 : 0 ≤ (P.p 0).2) (top : ∀ i, i ≤ m → (P.p i).2 ≤ (P.p 0).2) {T : ℕ} (bot : ∀ i, i ≤ m → -(T : ℤ) ≤ (P.p i).2)
    (left : ∀ i, i ≤ m → (P.p i).2 ≤ -1 → LeftK x (P.p i)) (lm : LeftK x (P.p m)) {δ : ℤ} {b : ℕ} (b1 : 1 ≤ b) (e : P.p m + u δ = kn x b) (tu : -2 ≤ δ - P.D (m - 1) ∧ δ - P.D (m - 1) ≤ 2) (d5 : 5 ≤ δ) : δ ≤ 7 := by
  obtain ⟨q, hq⟩ : ∃ q : ℤ, δ = 6 * q + 5 ∨ δ = 6 * q + 6 ∨ δ = 6 * q + 7 ∨ δ = 6 * q + 8 ∨ δ = 6 * q + 9 ∨ δ = 6 * q + 10 := ⟨(δ - 5) / 6, by omega⟩
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  rw [Prod.fst_add] at e1; rw [Prod.snd_add] at e2
  have k1 : (kn x b).1 = x b := rfl
  have k2 : (kn x b).2 = -(b : ℤ) := rfl
  have sb := k.step b
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have sb' := k.step b'
  have main : 6 * q + 5 ≤ δ ∧ δ ≤ 6 * q + 7 ∧ (δ = 6 * q + 7 → x (b' + 1 + 1) = x (b' + 1) + 1) := by
    rcases hq with h | h | h | h | h | h
    · exact ⟨by omega, by omega, fun _ => by omega⟩
    · exact ⟨by omega, by omega, fun _ => by omega⟩
    · rw [h, uu_add, uu7] at e1 e2
      have := lm (b' + 1 + 1) (by push_cast at *; omega)
      exact ⟨by omega, by omega, fun _ => by push_cast at *; omega⟩
    · exfalso; rw [h, uu_add, uu8] at e1 e2
      have := lm (b' + 1 + 1) (by push_cast at *; omega)
      push_cast at *; omega
    · exfalso; rw [h, uu_add, uu9] at e1 e2
      have := lm (b' + 1) (by push_cast at *; omega)
      push_cast at *; omega
    · exfalso; rw [h, uu_add, uu10] at e1 e2
      have := lm b' (by push_cast at *; omega)
      push_cast at *; omega
  obtain ⟨h5, h7', h7⟩ := main
  let W := kWalk k P mn left b1 e tu ⟨h5, h7'⟩ h7 (T + 1)
  have p1 : ∀ i, i ≤ m → W.p i = P.p i := fun i h => if_pos h
  have p2 : ∀ j, W.p (m + 1 + j) = kn x (b' + 1 + j) := fun j => by
    change (if m + 1 + j ≤ m then _ else kn x (b' + 1 + (m + 1 + j - (m + 1)))) = _
    rw [if_neg (show ¬ m + 1 + j ≤ m by omega), show m + 1 + j - (m + 1) = j by omega]
  have row : ∀ i, i ≤ m + 1 + (T + 1) → (W.p i).2 ≤ (P.p 0).2 ∧ -((b' + 1 + (T + 1) : ℕ) : ℤ) ≤ (W.p i).2 := fun i hi => by
    by_cases h : i ≤ m
    · rw [p1 i h]; exact ⟨top i h, by have := bot i h; push_cast; omega⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = m + 1 + j := ⟨i - (m + 1), by omega⟩
      rw [p2 j]; unfold kn; dsimp only; constructor <;> push_cast <;> omega
  have t := W.same_turn 5 (a := 0) (b := m + 1 + (T + 1)) (by omega) le_rfl (fun i _ h => by rw [adv_five, adv_five, p1 0 (by omega)]; have := (row i h).1; omega)
    (fun i _ h => by rw [adv_five, adv_five, p2 (T + 1)]; have := (row i h.le).2; unfold kn; dsimp only; omega)
  have D0' : W.D 0 = 4 := (if_pos (show 0 < m by omega)).trans D0
  have DN : 6 * q + 4 ≤ W.D (m + 1 + (T + 1) - 1) := by
    rw [show m + 1 + (T + 1) - 1 = m + 1 + T by omega]
    change 6 * q + 4 ≤ (if m + 1 + T < m then _ else if m + 1 + T = m then δ else 6 * q + (if _ then 4 else 5))
    rw [if_neg (show ¬ m + 1 + T < m by omega), if_neg (show ¬ m + 1 + T = m by omega)]
    split_ifs <;> omega
  rw [D0'] at t
  omega

end KagomeFront

#print axioms KagomeFront.touch_dir
