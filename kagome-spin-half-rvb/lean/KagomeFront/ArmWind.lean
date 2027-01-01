/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Winding

/-! # Step (d): the arm goes once round `e_0`

`arm_wind`: a path whose nodes lie in the sectors of their tags (`Rule.Sector`, `Round`), with growing tags from `0` to at least `2` and without a jump from `0, 1` to `5, 6`, crosses the half-row to the right of `e_0` once, counted with sign.
`round_separates`: with the piece of `K'` below `e_0` it is a closed path that separates `e_0` from far points. -/

set_option maxHeartbeats 3200000

namespace KagomeFront

open Finset

/-! ## The arm -/

/-- the node `v` lies in the sector of the phase `τ`; in step (f) (`τ = 6`) it only lies below `e_0` -/
def InSec (τ : ℕ) (v : ℤ × ℤ) : Prop := (τ ≤ 5 → 1 ≤ advance ((τ : ℤ) - 1) v ∧ 1 ≤ advance (τ : ℤ) v) ∧ (6 ≤ τ → 1 ≤ advance 5 v)

/-- how often the arm has crossed the half-row to the right of `e_0` when it has reached the node `v` in the phase `τ` -/
def turned (τ : ℕ) (v : ℤ × ℤ) : ℤ := if τ = 0 then 0 else if τ = 1 then (if 1 ≤ v.2 then 1 else 0) else 1

theorem insec_xy {τ : ℕ} {v : ℤ × ℤ} (h : InSec τ v) : (τ = 0 ∧ 1 ≤ v.1 ∧ v.2 ≤ -1) ∨ (τ = 1 ∧ 1 ≤ v.1 ∧ 1 ≤ v.1 + v.2) ∨ (τ = 2 ∧ 1 ≤ v.1 + v.2 ∧ 1 ≤ v.2) ∨ (τ = 3 ∧ 1 ≤ v.2 ∧ v.1 ≤ -1) ∨
    (τ = 4 ∧ v.1 ≤ -1 ∧ v.1 + v.2 ≤ -1) ∨ (τ = 5 ∧ v.1 + v.2 ≤ -1 ∧ v.2 ≤ -1) ∨ (6 ≤ τ ∧ v.2 ≤ -1) := by
  rcases Nat.lt_or_ge τ 6 with c | c
  · have a := h.1 (by omega)
    clear h
    rcases (show τ = 0 ∨ τ = 1 ∨ τ = 2 ∨ τ = 3 ∨ τ = 4 ∨ τ = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [advance, adv] at a <;> omega
  · have a := h.2 c
    norm_num [advance, adv] at a
    omega

theorem arm_step {τ τ' : ℕ} {v w : ℤ × ℤ} (n : Nb v w) (h : InSec τ v) (h' : InSec τ' w) (mono : τ ≤ τ') (jump : τ ≤ 1 → τ' ≤ 4) : cross (0, 0) v w = turned τ' w - turned τ v := by
  have a := insec_xy h; have b := insec_xy h'
  have c := nb_cases n
  clear h h' n
  simp only [cross, turned]
  rcases a with ⟨a, a1⟩ | ⟨a, a1⟩ | ⟨a, a1⟩ | ⟨a, a1⟩ | ⟨a, a1⟩ | ⟨a, a1⟩ | ⟨a, a1⟩ <;> rcases b with ⟨b, b1⟩ | ⟨b, b1⟩ | ⟨b, b1⟩ | ⟨b, b1⟩ | ⟨b, b1⟩ | ⟨b, b1⟩ | ⟨b, b1⟩ <;> split_ifs <;> omega

/-- **An arm through the sectors goes once round `e_0`.** -/
theorem arm_wind {p : ℕ → ℤ × ℤ} {τ : ℕ → ℕ} {m : ℕ} (st : ∀ i, i < m → Nb (p i) (p (i + 1))) (sec : ∀ i, i ≤ m → InSec (τ i) (p i)) (mono : ∀ i, i < m → τ i ≤ τ (i + 1)) (jump : ∀ i, i < m → τ i ≤ 1 → τ (i + 1) ≤ 4)
    (t0 : τ 0 = 0) (tm : 2 ≤ τ m) : wind (0, 0) p m = 1 := by
  have e : wind (0, 0) p m = ∑ i ∈ range m, (turned (τ (i + 1)) (p (i + 1)) - turned (τ i) (p i)) := sum_congr rfl fun i hi => by
    have := mem_range.1 hi
    exact arm_step (st i this) (sec i (by omega)) (sec (i + 1) (by omega)) (mono i this) (jump i this)
  rw [e, sum_range_sub (fun i => turned (τ i) (p i)) m]
  simp only [turned, t0]
  rw [if_neg (by omega), if_neg (by omega)]; rfl

/-- **Step (d), the circuit.**  `p 0, ..., p m₁` is the arm from `A` to `B` with its tags, `p m₁, ..., p (m₁ + m₂)` the piece of `K'` from `B` back to `A`, below `e_0`.  The winding number round `e_0` is `1`, and every lattice path from `e_0` to a point farther away than `n` meets the
closed path.  The arm need not be simple and may meet `K'` elsewhere. -/
theorem round_separates {n : ℝ} {p : ℕ → ℤ × ℤ} {τ : ℕ → ℕ} {m₁ m₂ : ℕ} (st : ∀ i, i < m₁ + m₂ → Nb (p i) (p (i + 1))) (cl : p (m₁ + m₂) = p 0) (sz : ∀ i, i ≤ m₁ + m₂ → ∀ j, av j (p i) ≤ n)
    (sec : ∀ i, i ≤ m₁ → InSec (τ i) (p i)) (mono : ∀ i, i < m₁ → τ i ≤ τ (i + 1)) (jump : ∀ i, i < m₁ → τ i ≤ 1 → τ (i + 1) ≤ 4) (t0 : τ 0 = 0) (tm : 2 ≤ τ m₁)
    (low : ∀ i, m₁ ≤ i → i ≤ m₁ + m₂ → (p i).2 ≤ -1) :
    wind (0, 0) p (m₁ + m₂) = 1 ∧ ∀ (k : ℕ) (r : ℕ → ℤ × ℤ), r 0 = (0, 0) → (∀ i, i < k → Nb (r i) (r (i + 1))) → (∃ j, n < av j (r k)) → ∃ i, i ≤ k ∧ ∃ i', i' ≤ m₁ + m₂ ∧ p i' = r i := by
  have one : wind (0, 0) p (m₁ + m₂) = 1 := by
    have a := arm_wind (fun i hi => st i (by omega)) sec mono jump t0 tm
    have b : ∑ i ∈ range m₂, cross (0, 0) (p (m₁ + i)) (p (m₁ + i + 1)) = 0 := sum_eq_zero fun i hi => by
      have := mem_range.1 hi
      have l1 := low (m₁ + i) (by omega) (by omega)
      have l2 := low (m₁ + i + 1) (by omega) (by omega)
      simp only [cross]; split_ifs <;> omega
    unfold wind at a ⊢
    rw [sum_range_add, a, b]; rfl
  refine ⟨one, fun k r r0 rs far => wind_separates st cl sz rs ?_ far⟩
  rw [r0, one]; exact one_ne_zero

end KagomeFront
