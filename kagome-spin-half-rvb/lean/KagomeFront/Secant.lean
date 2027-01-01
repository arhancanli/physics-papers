/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Lattice

/-! # The angle of `p j - p i`, lifted to the integers

This file replaces planar topology (Jordan curves, turning number of a simple closed polygon).
A walk visits `p 0, ..., p n`, no point twice; `D i` is the direction of the step from `p i` to `p (i+1)`, counted with
winding: at a corner it changes by at most two units of 60 degrees.  `lifted_angle` says that there is one integer `Θ i j`
for every pair `i < j` that is the angle of `p j - p i` in units of 30 degrees up to full turns, equals `2 D i` for
neighbours, and changes by at most `2` when `i` or `j` moves by one.  Reason: round a small square of pairs four changes of
size at most two have a sum that is divisible by twelve, so the sum is zero. -/

namespace KagomeFront

/-- A self-avoiding walk with `n` steps on the triangular lattice, with directions counted with winding. -/
structure Walk (n : ℕ) where
  /-- the points -/
  p : ℕ → ℤ × ℤ
  /-- the directions, counted with winding -/
  D : ℕ → ℤ
  step : ∀ i, i < n → p (i + 1) = p i + u (D i)
  simple : ∀ i j, i < j → j ≤ n → p i ≠ p j
  turn : ∀ i, i + 1 < n → -2 ≤ D (i + 1) - D i ∧ D (i + 1) - D i ≤ 2

namespace Walk

variable {n : ℕ} (w : Walk n)

/-- class of `p j - p i` -/
def c (i j : ℕ) : ℤ := cls ((w.p j).1 - (w.p i).1) ((w.p j).2 - (w.p i).2)

theorem sec_ne {i j : ℕ} (hij : i < j) (hj : j ≤ n) :
    ¬((w.p j).1 - (w.p i).1 = 0 ∧ (w.p j).2 - (w.p i).2 = 0) := by
  rintro ⟨h1, h2⟩
  exact w.simple i j hij hj (Prod.ext (by omega) (by omega))

theorem step_fst {i : ℕ} (h : i < n) : (w.p (i + 1)).1 = (w.p i).1 + ux (w.D i) := by rw [w.step i h]; rfl

theorem step_snd {i : ℕ} (h : i < n) : (w.p (i + 1)).2 = (w.p i).2 + uy (w.D i) := by rw [w.step i h]; rfl

theorem c_right {i j : ℕ} (hij : i < j) (hj : j + 1 ≤ n) : (w.c i (j + 1) - w.c i j + 2) % 12 ≤ 4 := by
  have h0 := w.sec_ne hij (by omega : j ≤ n)
  have h1 := w.sec_ne (by omega : i < j + 1) hj
  have ex : (w.p (j + 1)).1 - (w.p i).1 = (w.p j).1 - (w.p i).1 + ux (w.D j) := by
    have := w.step_fst (by omega : j < n); omega
  have ey : (w.p (j + 1)).2 - (w.p i).2 = (w.p j).2 - (w.p i).2 + uy (w.D j) := by
    have := w.step_snd (by omega : j < n); omega
  rw [ex, ey] at h1
  unfold c
  rw [ex, ey]
  exact cls_step _ _ _ h0 h1

theorem c_left {i j : ℕ} (hij : i + 1 < j) (hj : j ≤ n) : (w.c (i + 1) j - w.c i j + 2) % 12 ≤ 4 := by
  have h0 := w.sec_ne (by omega : i < j) hj
  have h1 := w.sec_ne hij hj
  have ex : (w.p j).1 - (w.p (i + 1)).1 = (w.p j).1 - (w.p i).1 + ux (w.D i + 3) := by
    have := w.step_fst (by omega : i < n); rw [ux_add_three]; omega
  have ey : (w.p j).2 - (w.p (i + 1)).2 = (w.p j).2 - (w.p i).2 + uy (w.D i + 3) := by
    have := w.step_snd (by omega : i < n); rw [uy_add_three]; omega
  rw [ex, ey] at h1
  unfold c
  rw [ex, ey]
  exact cls_step _ _ _ h0 h1

theorem c_edge {i : ℕ} (h : i < n) : (2 * w.D i - w.c i (i + 1)) % 12 = 0 := by
  have ex : (w.p (i + 1)).1 - (w.p i).1 = ux (w.D i) := by have := w.step_fst h; omega
  have ey : (w.p (i + 1)).2 - (w.p i).2 = uy (w.D i) := by have := w.step_snd h; omega
  unfold c
  rw [ex, ey]
  exact cls_u _

/-- the lifted angle of `p (i+k+1) - p i` -/
def th (i : ℕ) : ℕ → ℤ
  | 0 => 2 * w.D i
  | k + 1 => th i k + ((w.c i (i + k + 1 + 1) - w.c i (i + k + 1) + 6) % 12 - 6)

theorem th_mod (i k : ℕ) (h : i + k + 1 ≤ n) : (w.th i k - w.c i (i + k + 1)) % 12 = 0 := by
  induction k with
  | zero => exact w.c_edge (by omega)
  | succ k ih =>
    have ih := ih (by omega)
    change (w.th i k + ((w.c i (i + k + 1 + 1) - w.c i (i + k + 1) + 6) % 12 - 6) - w.c i (i + k + 1 + 1)) % 12 = 0
    omega

theorem th_right (i k : ℕ) (h : i + k + 1 + 1 ≤ n) :
    -2 ≤ w.th i (k + 1) - w.th i k ∧ w.th i (k + 1) - w.th i k ≤ 2 := by
  have h1 := w.c_right (by omega : i < i + k + 1) h
  change -2 ≤ w.th i k + ((w.c i (i + k + 1 + 1) - w.c i (i + k + 1) + 6) % 12 - 6) - w.th i k ∧
    w.th i k + ((w.c i (i + k + 1 + 1) - w.c i (i + k + 1) + 6) % 12 - 6) - w.th i k ≤ 2
  omega

/-- The square argument: four changes of size at most two, with a sum divisible by twelve. -/
theorem th_left (i k : ℕ) (h : i + 1 + k + 1 ≤ n) :
    -2 ≤ w.th (i + 1) k - w.th i (k + 1) ∧ w.th (i + 1) k - w.th i (k + 1) ≤ 2 := by
  induction k with
  | zero =>
    have m1 := w.th_mod (i + 1) 0 h
    have m2 := w.th_mod i 1 (by omega)
    have m3 := w.c_left (by omega : i + 1 < i + 1 + 0 + 1) h
    have e : i + 1 + 1 = i + 1 + 0 + 1 := rfl
    rw [e] at m2
    have t := w.turn i (by omega)
    have r := w.th_right i 0 (by omega)
    have z1 : w.th (i + 1) 0 = 2 * w.D (i + 1) := rfl
    have z2 : w.th i 0 = 2 * w.D i := rfl
    simp only [Nat.zero_add] at r ⊢
    omega
  | succ k ih =>
    have e : i + (k + 1 + 1) + 1 = i + 1 + (k + 1) + 1 := by omega
    have m1 := w.th_mod (i + 1) (k + 1) h
    have m2 := w.th_mod i (k + 1 + 1) (by omega)
    have m3 := w.c_left (by omega : i + 1 < i + 1 + (k + 1) + 1) h
    rw [e] at m2
    have i1 := ih (by omega)
    have r1 := w.th_right (i + 1) k (by omega)
    have r2 := w.th_right i (k + 1) (by omega)
    omega

/-- **The lifted angle.**  Every self-avoiding walk has integers `Θ i j`, `i < j ≤ n`, with these four properties. -/
theorem lifted_angle : ∃ Θ : ℕ → ℕ → ℤ,
    (∀ i, i < n → Θ i (i + 1) = 2 * w.D i) ∧
    (∀ i j, i < j → j ≤ n → (Θ i j - cls ((w.p j).1 - (w.p i).1) ((w.p j).2 - (w.p i).2)) % 12 = 0) ∧
    (∀ i j, i < j → j + 1 ≤ n → -2 ≤ Θ i (j + 1) - Θ i j ∧ Θ i (j + 1) - Θ i j ≤ 2) ∧
    (∀ i j, i + 1 < j → j ≤ n → -2 ≤ Θ (i + 1) j - Θ i j ∧ Θ (i + 1) j - Θ i j ≤ 2) := by
  refine ⟨fun i j => w.th i (j - i - 1), ?_, ?_, ?_, ?_⟩
  · intro i _
    have e : i + 1 - i - 1 = 0 := by omega
    simp only [e]
    rfl
  · intro i j hij hj
    obtain ⟨k, rfl⟩ : ∃ k, j = i + k + 1 := ⟨j - i - 1, by omega⟩
    have e : i + k + 1 - i - 1 = k := by omega
    simp only [e]
    exact w.th_mod i k hj
  · intro i j hij hj
    obtain ⟨k, rfl⟩ : ∃ k, j = i + k + 1 := ⟨j - i - 1, by omega⟩
    have e : i + k + 1 - i - 1 = k := by omega
    have e' : i + k + 1 + 1 - i - 1 = k + 1 := by omega
    simp only [e, e']
    exact w.th_right i k hj
  · intro i j hij hj
    obtain ⟨k, rfl⟩ : ∃ k, j = i + 1 + k + 1 := ⟨j - i - 2, by omega⟩
    have e : i + 1 + k + 1 - (i + 1) - 1 = k := by omega
    have e' : i + 1 + k + 1 - i - 1 = k + 1 := by omega
    simp only [e, e']
    exact w.th_left i k hj

/-- **Lemma 7.1 for a strip.**  If a piece `p a, ..., p b` of a self-avoiding walk begins at a point that is not in front of
any other and ends at a point that is not behind any other, then its first and its last direction, counted with winding,
belong to the same turn: the multiples of `12` in `2 D - (2 g - 4)` agree. -/
theorem same_turn (g : ℤ) {a b : ℕ} (hab : a < b) (hb : b ≤ n)
    (low : ∀ j, a < j → j ≤ b → advance g (w.p a) ≤ advance g (w.p j))
    (high : ∀ i, a ≤ i → i < b → advance g (w.p i) ≤ advance g (w.p b)) :
    (2 * w.D a - (2 * g - 4)) / 12 = (2 * w.D (b - 1) - (2 * g - 4)) / 12 := by
  obtain ⟨Θ, h1, h2, h3, h4⟩ := w.lifted_angle
  have half : ∀ i j, i < j → j ≤ n → advance g (w.p i) ≤ advance g (w.p j) → (Θ i j - (2 * g - 4)) % 12 ≤ 6 := by
    intro i j hij hj hle
    have hs := cls_half g _ _ (w.sec_ne hij hj) (by rw [adv_sub]; unfold advance at hle; omega)
    have hm := h2 i j hij hj
    omega
  have row : ∀ j, a + 1 ≤ j → j ≤ b → (Θ a j - (2 * g - 4)) / 12 = (2 * w.D a - (2 * g - 4)) / 12 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; rw [h1 a (by omega)]
    | succ j hj ih =>
      intro hjb
      have i1 := ih (by omega)
      have s1 := half a j (by omega) (by omega) (low j (by omega) (by omega))
      have s2 := half a (j + 1) (by omega) (by omega) (low (j + 1) (by omega) hjb)
      have s3 := h3 a j (by omega) (by omega)
      omega
  have col : ∀ m, m ≤ b - 1 - a →
      (Θ (b - 1 - m) b - (2 * g - 4)) / 12 = (2 * w.D (b - 1) - (2 * g - 4)) / 12 := by
    intro m
    induction m with
    | zero =>
      intro _
      have e := h1 (b - 1) (by omega)
      have e' : b - 1 + 1 = b := by omega
      rw [e'] at e
      rw [Nat.sub_zero, e]
    | succ m ih =>
      intro hm
      have i1 := ih (by omega)
      have e : b - 1 - (m + 1) + 1 = b - 1 - m := by omega
      have s1 := half (b - 1 - m) b (by omega) hb (high _ (by omega) (by omega))
      have s2 := half (b - 1 - (m + 1)) b (by omega) hb (high _ (by omega) (by omega))
      have s3 := h4 (b - 1 - (m + 1)) b (by omega) hb
      rw [e] at s3
      omega
  have r := row b (by omega) le_rfl
  have k := col (b - 1 - a) le_rfl
  have e : b - 1 - (b - 1 - a) = a := by omega
  rw [e] at k
  omega

end Walk

end KagomeFront
