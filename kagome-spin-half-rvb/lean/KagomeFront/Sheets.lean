/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Spiral

/-! # The angle between the ends of a chord, seen along the path

A chord of `t` edges between a node and a later node of the path, no other node of the path on it: the angle between its ends, lifted along the path, stays on one sheet (`sheet_run`), and it is the sheet
`0` for a path that begins behind everything (`sheet_base`).  `close_two`: the chord of two edges. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Pic

namespace Walk

variable {n : ℕ}

/-- a chord of `t` edges in the direction `e` from the node `A + 1` to the later node `b`, seen from the node `k`: the sheet `m` of the angle between its ends -/
def Sheet (w : Walk n) (Θ : ℕ → ℕ → ℤ) (A b : ℕ) (e m : ℤ) (k : ℕ) : Prop :=
  (advance (e + 2) (w.p k) < advance (e + 2) (w.p (A + 1)) ∧ 12 * m - 4 ≤ Θ k b - Θ k (A + 1) ∧ Θ k b - Θ k (A + 1) ≤ 12 * m) ∨
  (advance (e + 2) (w.p k) = advance (e + 2) (w.p (A + 1)) ∧ Θ k b - Θ k (A + 1) = 12 * m) ∨
  (advance (e + 2) (w.p (A + 1)) < advance (e + 2) (w.p k) ∧ 12 * m ≤ Θ k b - Θ k (A + 1) ∧ Θ k b - Θ k (A + 1) ≤ 12 * m + 4)

theorem sheet_ex (w : Walk n) {Θ : ℕ → ℕ → ℤ} (L : IsLift w Θ) {A b : ℕ} (hA : A + 1 < b) (hb : b ≤ n) {e : ℤ} {t : ℕ} (he : w.p b = w.p (A + 1) + ku t e) {k : ℕ} (hk : k ≤ A)
    (free : ∀ t' : ℕ, 1 ≤ t' → t' < t → w.p k ≠ w.p (A + 1) + ku t' e) : ∃ m, Sheet w Θ A b e m k := by
  have pp := adv_ku_self e (w.p (A + 1)) t
  rw [← he] at pp
  obtain ⟨a, β, ea, eb, z, m1⟩ := dc_frame (w.simple k (A + 1) (by omega) (by omega)) e
  obtain ⟨a', β', ea', eb', z', m1'⟩ := dc_frame (w.simple k b (by omega) hb) e
  have m2 := L.2.1 k (A + 1) (by omega) (by omega)
  have m2' := L.2.1 k b (by omega) hb
  have ne : ¬(a < 0 ∧ 0 < a' ∧ β = 0) := fun c => by
    obtain ⟨t', t1, t2⟩ := on_line_ku (d := e) (P := w.p (A + 1)) (X := w.p k) (by omega) (by omega)
    exact free t' (by omega) (by omega) t1
  have key : ∃ ω : ℤ, (Θ k b - Θ k (A + 1) - ω) % 12 = 0 ∧ ((0 < β ∧ -4 ≤ ω ∧ ω ≤ 0) ∨ (β = 0 ∧ ω = 0) ∨ (β < 0 ∧ 0 ≤ ω ∧ ω ≤ 4)) := by
    by_cases h0 : β = 0
    · refine ⟨0, ?_, Or.inr (Or.inl ⟨h0, rfl⟩)⟩
      rcases cls_cases a β z with h | h | h | h | h | h | h | h | h | h | h | h <;> rcases cls_cases a' β' z' with r | r | r | r | r | r | r | r | r | r | r | r <;> omega
    · refine ⟨cls a' β' - cls a β, by omega, ?_⟩
      rcases cls_cases a β z with h | h | h | h | h | h | h | h | h | h | h | h <;> rcases cls_cases a' β' z' with r | r | r | r | r | r | r | r | r | r | r | r <;> omega
  obtain ⟨ω, c1, c2⟩ := key
  refine ⟨(Θ k b - Θ k (A + 1) - ω) / 12, ?_⟩
  unfold Sheet
  omega

theorem sheet_next (w : Walk n) {Θ : ℕ → ℕ → ℤ} (L : IsLift w Θ) {A b : ℕ} (hA : A + 1 < b) (hb : b ≤ n) {e m m' : ℤ} {k : ℕ} (hk : k + 1 ≤ A) (h : Sheet w Θ A b e m k)
    (h' : Sheet w Θ A b e m' (k + 1)) : m' = m := by
  have a1 := L.2.2.2 k b (by omega) hb
  have a2 := L.2.2.2 k (A + 1) (by omega) (by omega)
  have q2 := w.adv1 (e + 2) (i := k) (by omega)
  have q3 := adv_unit_le (e + 2) (w.D k)
  unfold Sheet at h h'
  rcases h with h | h | h <;> rcases h' with h' | h' | h' <;> omega

theorem sheet_base (w : Walk n) {Θ : ℕ → ℕ → ℤ} (L : IsLift w Θ) (g : ℤ) (low : ∀ i, i ≤ n → advance g (w.p 0) ≤ advance g (w.p i)) {A b : ℕ} (hA : A + 1 < b) (hb : b ≤ n) {e m : ℤ}
    (h : Sheet w Θ A b e m 0) : m = 0 := by
  have s1 := base_sheet w L g low b (by omega) hb
  have s2 := base_sheet w L g low (A + 1) (by omega) (by omega)
  unfold Sheet at h
  omega

/-- the sheet does not change along a piece of the path that does not meet the chord -/
theorem sheet_run (w : Walk n) {Θ : ℕ → ℕ → ℤ} (L : IsLift w Θ) {A b : ℕ} (hA : A + 1 < b) (hb : b ≤ n) {e m : ℤ} {t : ℕ} (he : w.p b = w.p (A + 1) + ku t e) {k : ℕ} (h : Sheet w Θ A b e m k) :
    ∀ q, k + q ≤ A → (∀ i, k < i → i ≤ k + q → ∀ t' : ℕ, 1 ≤ t' → t' < t → w.p i ≠ w.p (A + 1) + ku t' e) → Sheet w Θ A b e m (k + q)
  | 0, _, _ => h
  | q + 1, h1, h2 => by
    have ih := sheet_run w L hA hb he h q (by omega) (fun i i1 i2 => h2 i i1 (by omega))
    obtain ⟨m', h'⟩ := w.sheet_ex L hA hb he (k := k + q + 1) (by omega) (h2 (k + q + 1) (by omega) (by omega))
    have := w.sheet_next L hA hb (by omega) ih h'
    subst this
    exact h'

/-- a chord of two edges between two nodes, its middle free of older nodes: the path does not wind round the older end (compare `close_from_base`) -/
theorem close_two (w : Walk n) {Θ : ℕ → ℕ → ℤ} (L : IsLift w Θ) (g : ℤ) (low : ∀ i, i ≤ n → advance g (w.p 0) ≤ advance g (w.p i)) {A b : ℕ} (hA : A + 1 < b) (hb : b ≤ n) {e : ℤ}
    (he : w.p b = w.p (A + 1) + u e + u e) (mid : ∀ k, k ≤ A → w.p k ≠ w.p (A + 1) + u e) : -4 ≤ Θ A b - 2 * w.D A ∧ Θ A b - 2 * w.D A ≤ 4 := by
  have he' : w.p b = w.p (A + 1) + ku 2 e := by rw [he, ku_head 1, ku_head 0, ku_nil]
  have free : ∀ k, k ≤ A → ∀ t' : ℕ, 1 ≤ t' → t' < 2 → w.p k ≠ w.p (A + 1) + ku t' e := fun k hk t' h1 h2 => by
    rw [show t' = 0 + 1 by omega, ku_head 0, ku_nil]; exact mid k hk
  obtain ⟨m, hm⟩ := w.sheet_ex L hA hb he' (k := 0) (by omega) (free 0 (by omega))
  have := w.sheet_base L g low hA hb hm
  subst this
  have k1 := w.sheet_run L hA hb he' hm A (by omega) (fun i _ i2 => free i (by omega))
  rw [Nat.zero_add] at k1
  have k2 := L.1 A (by omega)
  unfold Sheet at k1
  omega

end Walk

end KagomeFront
