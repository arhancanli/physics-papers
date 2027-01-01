/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Use
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # The base path is not met: a finite table and one inequality between constants

The base path `Σ_g` goes back from the first node `a` of the chain with steps of two directions: `u_1, u_2` for `g = 0, 4, 5`, and `u_4, u_5` for `g = 1, 2, 3`.
None of these steps leads towards the target line (`slit_step`).  So no node of `Σ_g` is in front of `a`, and a plan with a node on `Σ_g` has at least `r + D` edges, where `D` is the
number of steps by which the nearest node of the chain is in front of `a`.  With `cost ≥ η (edges) - K₁` this is more than `V + J` as soon as `A + J + K₁ < η D`, `A` a bound of `V - η r`. -/

namespace KagomeFront

/-- directions of the base path, seen from the chain -/
def slitDir (g d : ℤ) : Prop := if g = 1 ∨ g = 2 ∨ g = 3 then d = 4 ∨ d = 5 else d = 1 ∨ d = 2

theorem slit_step {g d : ℤ} (hg : 0 ≤ g) (hg' : g ≤ 5) (h : slitDir g d) : adv g (ux d) (uy d) ≤ 0 ∧ -1 ≤ adv g (ux d) (uy d) := by
  unfold slitDir at h
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h <;> rcases h with rfl | rfl <;> decide

/-- no node of the base path is in front of its end `p a`: `p i`, `i < a`, comes from `p (i+1)` by a step of the base path -/
theorem slit_behind {g : ℤ} (hg : 0 ≤ g) (hg' : g ≤ 5) {p : ℕ → ℤ × ℤ} {a : ℕ} (h : ∀ i, i < a → ∃ d, slitDir g d ∧ p i = p (i + 1) + u d) :
    ∀ k i, i + k = a → advance g (p i) ≤ advance g (p a) := by
  intro k
  induction k with
  | zero => intro i hi; rw [show i = a by omega]
  | succ k ih =>
    intro i hi
    obtain ⟨d, h1, h2⟩ := h i (by omega)
    have := ih (i + 1) (by omega)
    have s := (slit_step hg hg' h1).1
    rw [h2, advance_add]
    change _ + adv g (ux d) (uy d) ≤ _
    omega

/-- from a node to the end of a path: every edge leads at most one step towards the target line -/
theorem edges_needed (g : ℤ) (P : ℤ × ℤ) (ds : List ℤ) (t : ℕ) : ∀ k, t + k ≤ ds.length → advance g (node P ds (t + k)) ≤ advance g (node P ds t) + k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro h
    have := ih (by omega)
    rw [show t + (k + 1) = t + k + 1 by omega, node_succ ds P _ (by omega), advance_add]
    have s := adv_le_one g (ds.getD (t + k) 0)
    change _ + adv g (ux (ds.getD (t + k) 0)) (uy (ds.getD (t + k) 0)) ≤ _
    push_cast
    omega

/-- **The base path is not met.**  `ds` is the whole new plan (up to the target line), `b = p a` the first node of the chain, `D` and `r` the steps from `b` to the nearest node of the
chain and from there to the target line. -/
theorem base_path_not_met {g : ℤ} (hg : 0 ≤ g) (hg' : g ≤ 5) {p : ℕ → ℤ × ℤ} {a : ℕ} (h : ∀ i, i < a → ∃ d, slitDir g d ∧ p i = p (i + 1) + u d)
    {P : ℤ × ℤ} {ds : List ℤ} {D r : ℤ} (hT : advance g (node P ds ds.length) = advance g (p a) + D + r)
    {V η K₁ J A cost : ℝ} (hη : 0 ≤ η) (edges : η * ds.length - K₁ ≤ cost) (cheap : cost ≤ V + J) (level : V - η * r ≤ A) (gap : A + J + K₁ < η * D) :
    ∀ t, t ≤ ds.length → ∀ i, i ≤ a → p i ≠ node P ds t := by
  intro t ht i hi heq
  have h1 := slit_behind hg hg' h (a - i) i (by omega)
  have h2 := edges_needed g P ds t (ds.length - t) (by omega)
  rw [show t + (ds.length - t) = ds.length by omega, hT, ← heq] at h2
  have h3 : D + r ≤ (ds.length : ℤ) := by omega
  have h4 : (D : ℝ) + r ≤ (ds.length : ℝ) := by exact_mod_cast h3
  have h5 := mul_le_mul_of_nonneg_left h4 hη
  linarith

end KagomeFront
