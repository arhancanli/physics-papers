/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.SideCount
import KagomeFront.SidePot

/-! # A point with the value 0 on the left of `K'` is outside of the circuit

`LeftY`: strictly on the left of `K'`, one coarse row below `e_0` or lower.  `mid_sum`: if `val B.Γ y = 0`, the crossings of the chain and of the plan up to `K'` add up to 0: the base path lies above the row 0, and what follows after the first node on `K'` stays on the right of `K'` (`rk_step`).
`step_out`: the memory does not cross the half-row on the left of `y` (from `MemOut`).  **`close_arm`**: then every closed curve made of the arm and of `K'` goes round `y` zero times. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Finset Win

variable {x : ℕ → ℤ} {w : ℤ}

def LeftY (x : ℕ → ℤ) (y : ℤ × ℤ) : Prop := y.2 ≤ -3 ∧ ∀ m : ℕ, y.2 = -(m : ℤ) → y.1 < kf x m

theorem kf4 (x : ℕ → ℤ) (j : ℕ) : kf x (3 * j) = 3 * x j ∧ kf x (3 * j + 1) = 2 * x j + x (j + 1) ∧ kf x (3 * j + 2) = x j + 2 * x (j + 1) ∧ kf x (3 * j + 3) = 3 * x (j + 1) := by
  have h0 := kf_at x j 0 (by norm_num)
  have h1 := kf_at x j 1 (by norm_num)
  have h2 := kf_at x j 2 (by norm_num)
  have h3 := kf_at x j 3 le_rfl
  rw [add_zero] at h0
  push_cast at h0 h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem kf_mono (k : KLine x w) (m : ℕ) : kf x m ≤ kf x (m + 1) ∧ kf x (m + 1) ≤ kf x m + 1 := by
  obtain ⟨j, t, t3, rfl⟩ : ∃ j t, t < 3 ∧ m = 3 * j + t := ⟨m / 3, m % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  obtain ⟨a, b, c, d⟩ := kf4 x j
  have s := k.step j
  interval_cases t
  · rw [add_zero, a, b]; omega
  · rw [show 3 * j + 1 + 1 = 3 * j + 2 by ring, b, c]; omega
  · rw [show 3 * j + 2 + 1 = 3 * j + 3 by ring, c, d]; omega

theorem eg_zero {y a b : ℤ × ℤ} (h : ∀ r : ℤ, 0 ≤ r → r ≤ 3 → (third a b r).2 = y.2 → y.1 ≤ (third a b r).1) : eg y a b = 0 := by
  unfold eg
  rw [cl_zero (h 1 (by norm_num) (by norm_num)) (h 0 le_rfl (by norm_num)), cl_zero (h 2 (by norm_num) (by norm_num)) (h 1 (by norm_num) (by norm_num)), cl_zero (h 3 (by norm_num) le_rfl) (h 2 (by norm_num) (by norm_num))]; rfl

/-- on `K'` or on its right; above `e_0`: not on the left of it -/
def RK (x : ℕ → ℤ) (v : ℤ × ℤ) : Prop := (∀ j : ℕ, v.2 = -(j : ℤ) → x j ≤ v.1) ∧ (0 < v.2 → 0 ≤ v.1)

theorem rk_kn (x : ℕ → ℤ) (b : ℕ) : RK x (kn x b) := ⟨fun j h => by
  have e : b = j := by unfold kn at h; dsimp only at h; omega
  subst e; exact le_rfl, fun h => by unfold kn at h; dsimp only at h; omega⟩

/-- the directions 5, 6, 7 do not lead back to the left of `K'` -/
theorem rk_step (k : KLine x w) {v : ℤ × ℤ} (h : RK x v) {d : ℤ} (d5 : 5 ≤ d) (d7 : d ≤ 7) : RK x (v + u d) ∧ ∀ y, LeftY x y → eg y v (v + u d) = 0 := by
  obtain ⟨v1, v2⟩ := v
  obtain ⟨h1, h2⟩ := h
  have z := k.zero
  have u5 : u 5 = (1, -1) := rfl
  have u6' : u 6 = (1, 0) := rfl
  have u7 : u 7 = (0, 1) := rfl
  dsimp only at h1 h2
  have cases : d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases cases with rfl | rfl | rfl
  · rw [u5]
    refine ⟨⟨fun j hj => ?_, fun hj => ?_⟩, fun y ly => eg_zero fun r r0 r3 e => ?_⟩
    · simp only [Prod.mk_add_mk] at hj ⊢
      rcases Nat.eq_zero_or_pos j with rfl | j1
      · have := h2 (by push_cast at hj; omega); omega
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have := h1 i (by push_cast at hj; omega)
        have := k.step i; omega
    · simp only [Prod.mk_add_mk] at hj ⊢
      have := h2 (by omega); omega
    · obtain ⟨l1, l2⟩ := ly
      simp only [third, Prod.mk_add_mk] at e ⊢
      have v0 : v2 ≤ 0 := by
        by_contra g
        interval_cases r <;> omega
      obtain ⟨j, hj⟩ : ∃ j : ℕ, v2 = -(j : ℤ) := ⟨(-v2).toNat, by omega⟩
      have q := h1 j hj
      have s := k.step j
      obtain ⟨a, b, c, d⟩ := kf4 x j
      interval_cases r
      · have := l2 (3 * j) (by push_cast; omega); omega
      · have := l2 (3 * j + 1) (by push_cast; omega); omega
      · have := l2 (3 * j + 2) (by push_cast; omega); omega
      · have := l2 (3 * j + 3) (by push_cast; omega); omega
  · rw [u6']
    refine ⟨⟨fun j hj => ?_, fun hj => ?_⟩, fun y ly => eg_zero fun r r0 r3 e => ?_⟩
    · simp only [Prod.mk_add_mk] at hj ⊢
      have := h1 j (by omega); omega
    · simp only [Prod.mk_add_mk] at hj ⊢
      have := h2 (by omega); omega
    · obtain ⟨l1, l2⟩ := ly
      simp only [third, Prod.mk_add_mk] at e ⊢
      have e : 3 * v2 = y.2 := by rw [← e]; ring
      obtain ⟨j, hj⟩ : ∃ j : ℕ, v2 = -(j : ℤ) := ⟨(-v2).toNat, by omega⟩
      have q := h1 j hj
      have a := (kf4 x j).1
      have := l2 (3 * j) (by push_cast; omega)
      interval_cases r <;> omega
  · rw [u7]
    refine ⟨⟨fun j hj => ?_, fun hj => ?_⟩, fun y ly => eg_zero fun r r0 r3 e => ?_⟩
    · simp only [Prod.mk_add_mk] at hj ⊢
      have := h1 (j + 1) (by push_cast; omega)
      have := k.step j; omega
    · simp only [Prod.mk_add_mk] at hj ⊢
      rcases lt_or_ge 0 v2 with g | g
      · have := h2 g; omega
      · have := h1 0 (by push_cast; omega); omega
    · obtain ⟨l1, l2⟩ := ly
      simp only [third, Prod.mk_add_mk] at e ⊢
      obtain ⟨j, hj⟩ : ∃ j : ℕ, v2 = -((j : ℤ) + 1) := ⟨(-v2 - 1).toNat, by interval_cases r <;> omega⟩
      have q := h1 (j + 1) (by push_cast; omega)
      have s := k.step j
      obtain ⟨a, b, c, d⟩ := kf4 x j
      interval_cases r
      · have := l2 (3 * j + 3) (by push_cast; omega); omega
      · have := l2 (3 * j + 2) (by push_cast; omega); omega
      · have := l2 (3 * j + 1) (by push_cast; omega); omega
      · have := l2 (3 * j) (by push_cast; omega); omega

theorem val_sum {n : ℕ} {P : Walk n} {y : ℤ × ℤ} (h : y.2 < 3 * (P.p 0).2) : val P y = ∑ i ∈ range n, eg y (P.p i) (P.p (i + 1)) := by
  have e : ∀ i, hang P (i + 1) = fineP P.p i := fun i => by unfold hang; rw [if_neg (by omega), Nat.add_sub_cancel]
  have z : cl y (hang P 0) (hang P (0 + 1)) = 0 := cl_zero (fun h' => by rw [hang_one] at h'; simp [third] at h'; omega) (fun h' => by rw [hang_zero] at h'; dsimp only at h'; omega)
  rw [← cnt_fine]
  unfold val cnt
  rw [sum_range_succ', z, add_zero]
  exact sum_congr rfl fun i _ => by rw [e, e]

/-- **the crossings of chain and plan up to `K'`** -/
theorem mid_sum (k : KLine x w) {n : ℕ} {P : Walk n} {y : ℤ × ℤ} (ly : LeftY x y) {a j₀ : ℕ} (aj : a ≤ j₀) (jn : j₀ ≤ n) (base : ∀ i, i ≤ a → 0 ≤ (P.p i).2) (rk : RK x (P.p j₀)) (dir : ∀ i, j₀ ≤ i → i < n → 5 ≤ P.D i ∧ P.D i ≤ 7) (v : val P y = 0) :
    ∑ i ∈ range (j₀ - a), eg y (P.p (a + i)) (P.p (a + i + 1)) = 0 := by
  obtain ⟨m₁, rfl⟩ := Nat.exists_eq_add_of_le aj
  obtain ⟨m₂, rfl⟩ := Nat.exists_eq_add_of_le jn
  have l := ly.1
  rw [val_sum (by have := base 0 (Nat.zero_le _); omega), sum_range_add, sum_range_add] at v
  have s1 : ∑ i ∈ range a, eg y (P.p i) (P.p (i + 1)) = 0 := sum_eq_zero fun i hi => by
    have hi := mem_range.1 hi
    have a1 := base i hi.le
    have a2 := base (i + 1) hi
    refine eg_zero fun r r0 r3 e => ?_
    unfold third at e; dsimp only at e; interval_cases r <;> omega
  have rs : ∀ i, i ≤ m₂ → RK x (P.p (a + m₁ + i)) := fun i => by
    induction i with
    | zero => intro _; exact rk
    | succ i ih => intro hi; have q := dir (a + m₁ + i) (by omega) (by omega); rw [← add_assoc, P.step _ (by omega)]; exact (rk_step k (ih (by omega)) q.1 q.2).1
  have s2 : ∑ i ∈ range m₂, eg y (P.p (a + m₁ + i)) (P.p (a + m₁ + i + 1)) = 0 := sum_eq_zero fun i hi => by
    have hi := mem_range.1 hi
    have q := dir (a + m₁ + i) (by omega) (by omega)
    rw [P.step (a + m₁ + i) (by omega)]; exact (rk_step k (rs i hi.le) q.1 q.2).2 y ly
  rw [s1, s2] at v
  rw [Nat.add_sub_cancel_left]; linarith

theorem cl_ne {y v w : ℤ × ℤ} (h : cl y v w ≠ 0) : (w.2 = y.2 ∧ v.2 = y.2 + 1 ∧ w.1 < y.1) ∨ (v.2 = y.2 ∧ w.2 = y.2 + 1 ∧ v.1 < y.1) := by
  by_contra c
  rw [not_or] at c
  apply h; unfold cl; rw [if_neg c.1, if_neg c.2]; rfl

/-- a step with a side that is not on the left of `K'` does not meet `y` nor the half-row on the left of `y` -/
theorem step_out (k : KLine x w) {y : ℤ × ℤ} (ly : LeftY x y) {p : ℤ × ℤ} {d : ℕ} (d6 : d < 6) {T : Tri} (sT : Win.stp p d ∈ sides T) (nT : ¬ LeftTri x T) : p ≠ y ∧ p + U d ≠ y ∧ cl y p (p + U d) = 0 := by
  have main : (p = y ∨ p + U d = y ∨ cl y p (p + U d) ≠ 0) → LeftTri x T := fun h => by
    obtain ⟨l1, l2⟩ := ly
    obtain ⟨m, hm⟩ : ∃ m : ℕ, y.2 = -(m : ℤ) := ⟨(-y.2).toNat, by omega⟩
    have K := l2 m hm
    have q : (p.2 = y.2 ∧ p.1 ≤ y.1 ∧ ((p + U d).2 = y.2 + 1 ∨ p.1 = y.1)) ∨ ((p + U d).2 = y.2 ∧ (p + U d).1 ≤ y.1 ∧ (p.2 = y.2 + 1 ∨ (p + U d).1 = y.1)) := by
      rcases h with h | h | h
      · exact Or.inl ⟨by rw [h], by rw [h], Or.inr (by rw [h])⟩
      · exact Or.inr ⟨by rw [h], by rw [h], Or.inr (by rw [h])⟩
      · rcases cl_ne h with h | h
        · exact Or.inr ⟨h.1, h.2.2.le, Or.inl h.2.1⟩
        · exact Or.inl ⟨h.1, h.2.2.le, Or.inl h.2.1⟩
    clear h l2
    obtain ⟨⟨s, t⟩, β⟩ := T
    obtain ⟨a, b⟩ := p
    obtain ⟨y1, y2⟩ := y
    have M := kf_mono k
    have go : t < 0 ∧ ∀ m' : ℕ, t = -((m' : ℤ) + 1) → (β = true → s + 1 ≤ kf x (m' + 1)) ∧ (β = false → s ≤ kf x m') := by
      dsimp only at hm K l1 q
      have tm : (t = -(m : ℤ) ∨ t = -(m : ℤ) - 1) ∧ (β = true → t = -(m : ℤ) → s ≤ y1) ∧ (β = true → t = -(m : ℤ) - 1 → s ≤ y1) ∧ (β = false → t = -(m : ℤ) → s ≤ y1) ∧ (β = false → t = -(m : ℤ) - 1 → s ≤ y1 + 1) := by
        interval_cases d <;> cases β <;> simp [Win.stp, Win.go, Win.U, sides] at sT q ⊢ <;> omega
      refine ⟨by omega, fun m' h' => ?_⟩
      have a1 := M m'
      have e : m' + 1 = m ∨ m' = m := by omega
      cases β
      · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        rcases e with rfl | rfl
        · have := tm.2.2.2.1 rfl (by push_cast; omega); omega
        · have := tm.2.2.2.2 rfl (by omega); omega
      · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        rcases e with rfl | rfl
        · have := tm.2.1 rfl (by push_cast; omega); omega
        · have := tm.2.2.1 rfl (by omega); omega
    exact go
  by_contra c
  refine nT (main ?_)
  by_contra c'
  simp only [not_or, not_not] at c'
  exact c ⟨c'.1, c'.2.1, c'.2.2⟩

/-- an edge of the memory -/
theorem mem_out (k : KLine x w) {y : ℤ × ℤ} (ly : LeftY x y) {A : Past} (mo : MemOut x A) {i : ℕ} (hi : i < A.e) (nb : Nb (A.p i) (A.p (i + 1))) :
    (∀ r : ℤ, 0 ≤ r → r ≤ 2 → cl y (third (A.p i) (A.p (i + 1)) r) (third (A.p i) (A.p (i + 1)) (r + 1)) = 0) ∧ ∀ r : ℤ, 0 ≤ r → r ≤ 3 → third (A.p i) (A.p (i + 1)) r ≠ y := by
  obtain ⟨D, e⟩ := nb
  rw [u_dir6] at e
  have d6 := dir6_lt D
  have one : ∀ r : ℕ, r < 3 → third (A.p i) (A.p (i + 1)) r ≠ y ∧ third (A.p i) (A.p (i + 1)) ((r : ℤ) + 1) ≠ y ∧ cl y (third (A.p i) (A.p (i + 1)) r) (third (A.p i) (A.p (i + 1)) ((r : ℤ) + 1)) = 0 := fun r hr => by
    obtain ⟨T, sT, nT⟩ := mo (Win.stp (org (A.p i) (dir6 D) r) (dir6 D)) ⟨i, dir6 D, hi, d6, e, fine_iff.2 ⟨r, hr, rfl⟩⟩
    have e1 : org (A.p i) (dir6 D) r = third (A.p i) (A.p (i + 1)) r := by rw [e]; unfold third; ext <;> simp [Win.org, Win.go]
    have e2 : org (A.p i) (dir6 D) r + U (dir6 D) = third (A.p i) (A.p (i + 1)) ((r : ℤ) + 1) := by rw [e1, e]; unfold third; ext <;> simp <;> ring
    have q := step_out k ly d6 sT nT
    rw [e2, e1] at q; exact q
  refine ⟨fun r r0 r2 => ?_, fun r r0 r3 => ?_⟩
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, r = t := ⟨r.toNat, by omega⟩
    exact (one t (by omega)).2.2
  · rcases (show r ≤ 2 ∨ r = 3 by omega) with h | rfl
    · obtain ⟨t, rfl⟩ : ∃ t : ℕ, r = t := ⟨r.toNat, by omega⟩
      exact (one t (by omega)).1
    · exact (one 2 (by norm_num)).2.1

/-- an edge of `K'` -/
theorem line_out {y : ℤ × ℤ} (ly : LeftY x y) (j : ℕ) :
    (∀ r : ℤ, 0 ≤ r → r ≤ 2 → cl y (third (kn x (j + 1)) (kn x j) r) (third (kn x (j + 1)) (kn x j) (r + 1)) = 0) ∧ ∀ r : ℤ, 0 ≤ r → r ≤ 3 → third (kn x (j + 1)) (kn x j) r ≠ y := by
  have one : ∀ r : ℤ, 0 ≤ r → r ≤ 3 → (third (kn x (j + 1)) (kn x j) r).2 = y.2 → y.1 < (third (kn x (j + 1)) (kn x j) r).1 := fun r r0 r3 e => by
    obtain ⟨a, b, c, d⟩ := kf4 x j
    unfold third kn at e ⊢
    push_cast at e
    dsimp only at e ⊢
    interval_cases r
    · have := ly.2 (3 * j + 3) (by push_cast; omega); omega
    · have := ly.2 (3 * j + 2) (by push_cast; omega); omega
    · have := ly.2 (3 * j + 1) (by push_cast; omega); omega
    · have := ly.2 (3 * j) (by push_cast; omega); omega
  exact ⟨fun r r0 r2 => cl_zero (fun h => (one _ (by omega) (by omega) h).le) fun h => (one r r0 (by omega) h).le, fun r r0 r3 e => lt_irrefl _ (by have := one r r0 r3 (by rw [e]); rwa [e] at this)⟩

/-- the edges of an arm: `K'`, memory, chain and plan up to `i₀`, last edge -/
theorem arm_split {A : Past} {B B' : Board} {v a b : ℤ × ℤ} (last : A.p A.e = B.Γ.p B.a) (ea : B'.a = B.a) (ep : ∀ i, B.a ≤ i → i ≤ B'.o → B'.Γ.p i = B.Γ.p i) (h : cutBy x (A.arm B' v) (A.len B') a b) :
    (∃ j, a = kn x (j + 1) ∧ b = kn x j) ∨ (∃ i, i < A.e ∧ a = A.p i ∧ b = A.p (i + 1)) ∨ (∃ i, B.a ≤ i ∧ i < B'.o ∧ a = B.Γ.p i ∧ b = B.Γ.p (i + 1)) ∨ (a = B.Γ.p B'.o ∧ b = v) := by
  have ab := B'.a_le
  rcases h with ⟨j, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
  · exact Or.inl ⟨j, rfl, rfl⟩
  · unfold Past.len at hi
    rcases Nat.lt_or_ge i A.e with q | q
    · exact Or.inr (Or.inl ⟨i, q, by unfold Past.arm; rw [if_pos (by omega)], by unfold Past.arm; rw [if_pos (by omega)]⟩)
    · have e1 : A.arm B' v i = B.Γ.p (B.a + (i - A.e)) := by
        unfold Past.arm
        rcases Nat.lt_or_ge A.e i with r | r
        · rw [if_neg (by omega), if_pos (by omega), ea]; exact ep _ (by omega) (by omega)
        · obtain rfl : i = A.e := by omega
          rw [if_pos le_rfl, last, Nat.sub_self, Nat.add_zero]
      rcases Nat.lt_or_ge i (A.e + (B'.o - B'.a)) with r | r
      · refine Or.inr (Or.inr (Or.inl ⟨B.a + (i - A.e), by omega, by omega, e1, ?_⟩))
        unfold Past.arm
        rw [if_neg (by omega), if_pos (by omega), ea, show B.a + (i + 1 - A.e) = B.a + (i - A.e) + 1 by omega]
        exact ep _ (by omega) (by omega)
      · refine Or.inr (Or.inr (Or.inr ⟨?_, by unfold Past.arm; rw [if_neg (by omega), if_neg (by omega)]⟩))
        rw [e1, show B.a + (i - A.e) = B'.o by omega]

/-- **the closing**: `y` is outside of every circuit made of `K'`, the memory, the board up to the node `B'.o` and one edge from there to `K'` -/
theorem close_arm (k : KLine x w) {A : Past} {B B' : Board} {y v : ℤ × ℤ} {n : ℝ} (ly : LeftY x y) (last : A.p A.e = B.Γ.p B.a) (nb : ∀ i, i < A.e → Nb (A.p i) (A.p (i + 1))) (mo : MemOut x A) (ea : B'.a = B.a) (ep : ∀ i, B.a ≤ i → i ≤ B'.o → B'.Γ.p i = B.Γ.p i)
    (ao : B.a < B'.o) (on : B'.o ≤ B.n) (apart : ∀ i, i ≤ A.e → ∀ j, B.a < j → j ≤ B'.o → A.p i ≠ B.Γ.p j) (left : ∀ j, B.a ≤ j → j ≤ B'.o → LeftK x (B.Γ.p j)) {δ : ℤ} (ev : v = B.Γ.p B'.o + u δ) {b : ℕ} (vb : v = kn x b)
    (sum : ∑ i ∈ range (B'.o - B.a), eg y (B.Γ.p (B.a + i)) (B.Γ.p (B.a + i + 1)) + eg y (B.Γ.p B'.o) v = 0) (off : ∀ i, B.a ≤ i → i < B'.o → ∀ r : ℤ, 0 ≤ r → r ≤ 3 → third (B.Γ.p i) (B.Γ.p (i + 1)) r ≠ y) (off' : ∀ r : ℤ, 0 ≤ r → r ≤ 3 → third (B.Γ.p B'.o) v r ≠ y)
    {M : ℕ} {q : ℕ → ℤ × ℤ} (S : Surrounds (fineCut (cutBy x (A.arm B' v) (A.len B'))) ∅ n M q) : wind y q M = 0 ∧ ∀ i, i ≤ M → q i ≠ y := by
  obtain ⟨L, hL⟩ := Nat.exists_eq_add_of_lt ao
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℤ × ℤ, ∀ i, c i = if i ≤ L + 1 then B.Γ.p (B.a + i) else v := ⟨_, fun _ => rfl⟩
  have c0 : ∀ i, i ≤ L + 1 → c i = B.Γ.p (B.a + i) := fun i hi => by rw [hc, if_pos hi]
  have c1 : c (L + 1 + 1) = v := by rw [hc, if_neg (by omega)]
  have oe : B.a + (L + 1) = B'.o := by omega
  have nk : ∀ i, i ≤ L + 1 → ∀ j, B.Γ.p (B.a + i) ≠ kn x j := fun i hi j e => not_left x j (e ▸ left _ (by omega) (by omega))
  refine pot_zero (c := c) (δ := fun i => if i ≤ L then B.Γ.D (B.a + i) else δ) (L := L + 1) (fun i hi => ?_) (fun i j ij jL => ?_) ?_ (fun a b hc' => ?_) (fun a b hc' => ?_) S
  · rw [c0 i hi]
    rcases Nat.lt_or_ge i (L + 1) with h | h
    · rw [c0 (i + 1) h, if_pos (by omega), ← add_assoc]; exact B.Γ.step _ (by omega)
    · obtain rfl : i = L + 1 := by omega
      rw [c1, if_neg (by omega), oe]; exact ev
  · rw [c0 i (by omega)]
    rcases Nat.lt_or_ge j (L + 1 + 1) with h | h
    · rw [c0 j (by omega)]; exact B.Γ.simple _ _ (by omega) (by omega)
    · obtain rfl : j = L + 1 + 1 := by omega
      rw [c1, vb]; exact nk i (by omega) b
  · rw [sum_range_succ, c0 (L + 1) le_rfl, c1, oe, ← sum, show B'.o - B.a = L + 1 by omega]
    congr 1
    exact sum_congr rfl fun i hi => by have hi := mem_range.1 hi; rw [c0 i (by omega), c0 (i + 1) (by omega), add_assoc]
  · rcases arm_split last ea ep hc' with ⟨j, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, i1, i2, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine Or.inr ⟨?_, (line_out ly j).1, fun i hi => Or.inl ⟨by rw [c0 i hi]; exact nk i hi _, by rw [c0 i hi]; exact nk i hi _⟩⟩
      rcases k.step j with s | s
      · exact ⟨1, by unfold kn; rw [s]; ext <;> simp [u, ux, uy]⟩
      · exact ⟨2, by unfold kn; rw [s]; ext <;> simp [u, ux, uy]⟩
    · refine Or.inr ⟨nb i hi, (mem_out k ly mo hi (nb i hi)).1, fun j hj => ?_⟩
      rcases Nat.eq_zero_or_pos j with rfl | j0
      · refine Or.inr ⟨rfl, ?_, ?_⟩ <;> rw [c0 1 (by omega)]
        · exact (apart i hi.le _ (by omega) (by omega)).symm
        · exact (apart (i + 1) hi _ (by omega) (by omega)).symm
      · refine Or.inl ⟨?_, ?_⟩ <;> rw [c0 j hj]
        · exact (apart i hi.le _ (by omega) (by omega)).symm
        · exact (apart (i + 1) hi _ (by omega) (by omega)).symm
    · refine Or.inl ⟨i - B.a, by omega, ?_, ?_⟩
      · rw [c0 _ (by omega), show B.a + (i - B.a) = i by omega]
      · rw [c0 _ (by omega), show B.a + (i - B.a + 1) = i + 1 by omega]
    · exact Or.inl ⟨L + 1, le_rfl, by rw [c0 _ le_rfl, oe], c1.symm⟩
  · rcases arm_split last ea ep hc' with ⟨j, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, i1, i2, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (line_out ly j).2
    · exact (mem_out k ly mo hi (nb i hi)).2
    · exact off i i1 i2
    · exact off'

end KagomeFront

#print axioms KagomeFront.mid_sum
#print axioms KagomeFront.close_arm
