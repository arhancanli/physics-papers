/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Secant

/-! # Two walks that separate: sides without planar topology

`Fork`: two self-avoiding walks `v` (the path `Γ`) and `w` (the chain up to `p y`, then a new plan) that agree up to the node number `y`, leave
it in different directions and both end on the target line.  `w` leaves `v` to the left if `v.D y < w.D y`.

* `polygon`: at the first node where the two pieces meet again, the order of the directions is reversed (this replaces "a simple
  polygon turns by `+6` or `-6`").
* `comes_from_its_side`: `w` arrives at `v` from the side to which it had left.
* `ends_on_its_side`: if they never meet again, `w` ends on the target line on the side to which it had left. -/

namespace KagomeFront

/-- class of `Q - P` -/
def dc (P Q : ℤ × ℤ) : ℤ := cls (Q.1 - P.1) (Q.2 - P.2)

theorem diff_ne {P Q : ℤ × ℤ} (h : P ≠ Q) : ¬(Q.1 - P.1 = 0 ∧ Q.2 - P.2 = 0) := by
  rintro ⟨h1, h2⟩
  exact h (Prod.ext (by omega) (by omega))

theorem dc_right {P Q Q' : ℤ × ℤ} {d : ℤ} (h : P ≠ Q) (h' : P ≠ Q') (e : Q' = Q + u d) :
    (dc P Q' - dc P Q + 2) % 12 ≤ 4 := by
  have ex : Q'.1 - P.1 = Q.1 - P.1 + ux d := by rw [e]; change Q.1 + ux d - P.1 = _; omega
  have ey : Q'.2 - P.2 = Q.2 - P.2 + uy d := by rw [e]; change Q.2 + uy d - P.2 = _; omega
  have h1 := diff_ne h'
  unfold dc
  rw [ex, ey] at h1 ⊢
  exact cls_step _ _ _ (diff_ne h) h1

theorem dc_left {P P' Q : ℤ × ℤ} {d : ℤ} (h : P ≠ Q) (h' : P' ≠ Q) (e : P' = P + u d) :
    (dc P' Q - dc P Q + 2) % 12 ≤ 4 := by
  have ex : Q.1 - P'.1 = Q.1 - P.1 + ux (d + 3) := by rw [e, ux_add_three]; change Q.1 - (P.1 + ux d) = _; omega
  have ey : Q.2 - P'.2 = Q.2 - P.2 + uy (d + 3) := by rw [e, uy_add_three]; change Q.2 - (P.2 + uy d) = _; omega
  have h1 := diff_ne h'
  unfold dc
  rw [ex, ey] at h1 ⊢
  exact cls_step _ _ _ (diff_ne h) h1

theorem dc_neg {P Q : ℤ × ℤ} (h : P ≠ Q) : (dc Q P - dc P Q - 6) % 12 = 0 := by
  have h1 := diff_ne h
  have h2 := diff_ne h.symm
  unfold dc
  rcases cls_cases _ _ h1 with k | k | k | k | k | k | k | k | k | k | k | k <;>
    rcases cls_cases _ _ h2 with l | l | l | l | l | l | l | l | l | l | l | l <;> omega

theorem dc_half {P Q : ℤ × ℤ} (g : ℤ) (h : P ≠ Q) (hle : advance g P ≤ advance g Q) :
    (dc P Q - (2 * g - 4)) % 12 ≤ 6 :=
  cls_half g _ _ (diff_ne h) (by rw [adv_sub]; unfold advance at hle; omega)

/-- Integers on a rectangle of pairs, from classes that change by at most two: the square argument again. -/
theorem lift_grid (cc : ℕ → ℕ → ℤ) (i0 i1 j0 j1 : ℕ)
    (hr : ∀ i j, i0 ≤ i → i ≤ i1 → j0 ≤ j → j + 1 ≤ j1 → (cc i (j + 1) - cc i j + 2) % 12 ≤ 4)
    (hc : ∀ i j, i0 ≤ i → i + 1 ≤ i1 → j0 ≤ j → j ≤ j1 → (cc (i + 1) j - cc i j + 2) % 12 ≤ 4)
    (t : ℤ) (ht : (t - cc i0 j0) % 12 = 0) (hi : i0 ≤ i1) (hj : j0 ≤ j1) : ∃ Φ : ℕ → ℕ → ℤ, Φ i0 j0 = t ∧
      (∀ i j, i0 ≤ i → i ≤ i1 → j0 ≤ j → j ≤ j1 → (Φ i j - cc i j) % 12 = 0) ∧
      (∀ i j, i0 ≤ i → i ≤ i1 → j0 ≤ j → j + 1 ≤ j1 → -2 ≤ Φ i (j + 1) - Φ i j ∧ Φ i (j + 1) - Φ i j ≤ 2) ∧
      (∀ i j, i0 ≤ i → i + 1 ≤ i1 → j0 ≤ j → j ≤ j1 → -2 ≤ Φ (i + 1) j - Φ i j ∧ Φ (i + 1) j - Φ i j ≤ 2) := by
  let c0 : ℕ → ℤ := fun k => Nat.rec t (fun k r => r + ((cc (i0 + k + 1) j0 - cc (i0 + k) j0 + 6) % 12 - 6)) k
  let G : ℕ → ℕ → ℤ := fun k m =>
    Nat.rec (c0 k) (fun m r => r + ((cc (i0 + k) (j0 + m + 1) - cc (i0 + k) (j0 + m) + 6) % 12 - 6)) m
  have c0s : ∀ k, c0 (k + 1) = c0 k + ((cc (i0 + k + 1) j0 - cc (i0 + k) j0 + 6) % 12 - 6) := fun k => rfl
  have G0 : ∀ k, G k 0 = c0 k := fun k => rfl
  have Gs : ∀ k m, G k (m + 1) = G k m + ((cc (i0 + k) (j0 + m + 1) - cc (i0 + k) (j0 + m) + 6) % 12 - 6) :=
    fun k m => rfl
  have m0 : ∀ k, i0 + k ≤ i1 → (c0 k - cc (i0 + k) j0) % 12 = 0 := by
    intro k
    induction k with
    | zero => intro _; exact ht
    | succ k ih =>
      intro h
      have := ih (by omega)
      have e : i0 + (k + 1) = i0 + k + 1 := rfl
      rw [c0s, e]
      omega
  have mG : ∀ k m, i0 + k ≤ i1 → j0 + m ≤ j1 → (G k m - cc (i0 + k) (j0 + m)) % 12 = 0 := by
    intro k m hk
    induction m with
    | zero => intro _; exact m0 k hk
    | succ m ih =>
      intro h
      have := ih (by omega)
      have e : j0 + (m + 1) = j0 + m + 1 := rfl
      rw [Gs, e]
      omega
  have rG : ∀ k m, i0 + k ≤ i1 → j0 + m + 1 ≤ j1 → -2 ≤ G k (m + 1) - G k m ∧ G k (m + 1) - G k m ≤ 2 := by
    intro k m hk hm
    have := hr (i0 + k) (j0 + m) (by omega) hk (by omega) hm
    rw [Gs]
    omega
  have cG : ∀ k m, i0 + k + 1 ≤ i1 → j0 + m ≤ j1 → -2 ≤ G (k + 1) m - G k m ∧ G (k + 1) m - G k m ≤ 2 := by
    intro k m hk
    induction m with
    | zero =>
      intro _
      have := hc (i0 + k) j0 (by omega) hk le_rfl hj
      rw [G0 (k + 1), G0 k, c0s]
      omega
    | succ m ih =>
      intro h
      have a1 := ih (by omega)
      have a2 := rG (k + 1) m hk h
      have a3 := rG k m (by omega) h
      have a4 := mG (k + 1) (m + 1) hk h
      have a5 := mG k (m + 1) (by omega) h
      have a6 := hc (i0 + k) (j0 + m + 1) (by omega) hk (by omega) h
      have e : cc (i0 + (k + 1)) (j0 + (m + 1)) = cc (i0 + k + 1) (j0 + m + 1) := rfl
      have e' : cc (i0 + k) (j0 + (m + 1)) = cc (i0 + k) (j0 + m + 1) := rfl
      rw [e] at a4
      rw [e'] at a5
      omega
  refine ⟨fun i j => G (i - i0) (j - j0), ?_, ?_, ?_, ?_⟩
  · simp only [Nat.sub_self]; rfl
  · intro i j h1 h2 h3 h4
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h3
    simp only [Nat.add_sub_cancel_left]
    exact mG k m h2 h4
  · intro i j h1 h2 h3 h4
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h3
    have e : j0 + m + 1 - j0 = m + 1 := by omega
    simp only [Nat.add_sub_cancel_left, e]
    exact rG k m h2 h4
  · intro i j h1 h2 h3 h4
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h3
    have e : i0 + k + 1 - i0 = k + 1 := by omega
    simp only [Nat.add_sub_cancel_left, e]
    exact cG k m h2 h4

/-- Two slowly changing sequences whose difference is `-2, ..., 2` modulo `12`: if they are close once, they are close always. -/
theorem near (X Y : ℕ → ℤ) {a b m : ℕ}
    (hX : ∀ k, a ≤ k → k + 1 ≤ b → -2 ≤ X (k + 1) - X k ∧ X (k + 1) - X k ≤ 2)
    (hY : ∀ k, a ≤ k → k + 1 ≤ b → -2 ≤ Y (k + 1) - Y k ∧ Y (k + 1) - Y k ≤ 2)
    (hm : ∀ k, a ≤ k → k ≤ b → (X k - Y k + 2) % 12 ≤ 4)
    (h1 : a ≤ m) (h2 : m ≤ b) (h : -2 ≤ X m - Y m ∧ X m - Y m ≤ 2) :
    ∀ k, a ≤ k → k ≤ b → -2 ≤ X k - Y k ∧ X k - Y k ≤ 2 := by
  have up : ∀ k, m ≤ k → k ≤ b → -2 ≤ X k - Y k ∧ X k - Y k ≤ 2 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; exact h
    | succ k hk ih =>
      intro hb
      have := ih (by omega)
      have := hX k (by omega) hb
      have := hY k (by omega) hb
      have := hm (k + 1) (by omega) hb
      omega
  have down : ∀ d, a + d ≤ m → -2 ≤ X (m - d) - Y (m - d) ∧ X (m - d) - Y (m - d) ≤ 2 := by
    intro d
    induction d with
    | zero => intro _; exact h
    | succ d ih =>
      intro hd
      have := ih (by omega)
      have e : m - (d + 1) + 1 = m - d := by omega
      have k1 := hX (m - (d + 1)) (by omega) (by omega)
      have k2 := hY (m - (d + 1)) (by omega) (by omega)
      have := hm (m - (d + 1)) (by omega) (by omega)
      rw [e] at k1 k2
      omega
  intro k ha hb
  rcases le_total m k with hk | hk
  · exact up k hk hb
  · have := down (m - k) (by omega)
    have e : m - (m - k) = k := by omega
    rwa [e] at this

end KagomeFront
