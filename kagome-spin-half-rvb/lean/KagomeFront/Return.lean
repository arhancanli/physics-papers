/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Left

/-! # A walk that comes back to an older node; gluing two walks

`return_side`, `return_single`: `w` leaves `v` at `p y` and its next step after `w.p n₂` would end at the older node `v.p (A+1)`.  Then the side to which
`w` had left decides the counted direction `e` of this last step.  `splice`: the beginning of one walk followed by a piece of another. -/

namespace KagomeFront

theorem u_add (d κ : ℤ) (h : κ % 6 = 0) : u (d + κ) = u d := by
  unfold u
  rcases u_cases d with k | k | k | k | k | k <;> rcases u_cases (d + κ) with l | l | l | l | l | l <;>
    first
      | (exfalso; omega)
      | (rw [k.2.1, k.2.2, l.2.1, l.2.2])

theorem u_inj {d d' : ℤ} (h : u d = u d') : (d - d') % 6 = 0 := by
  have h1 : ux d = ux d' := congrArg Prod.fst h
  have h2 : uy d = uy d' := congrArg Prod.snd h
  rcases u_cases d with k | k | k | k | k | k <;> rcases u_cases d' with l | l | l | l | l | l <;> omega

theorem u_opp {P : ℤ × ℤ} {d d' : ℤ} (h : (d - d') % 6 = 3) : P + u d' + u d = P := by
  have h1 : ux d = -ux d' := by
    rcases u_cases d with k | k | k | k | k | k <;> rcases u_cases d' with l | l | l | l | l | l <;> omega
  have h2 : uy d = -uy d' := by
    rcases u_cases d with k | k | k | k | k | k <;> rcases u_cases d' with l | l | l | l | l | l <;> omega
  apply Prod.ext
  · change P.1 + ux d' + ux d = P.1; omega
  · change P.2 + uy d' + uy d = P.2; omega

theorem exists_count (d d0 : ℤ) (h : (d - d0) % 6 ≠ 3) : ∃ κ : ℤ, κ % 6 = 0 ∧ -2 ≤ d + κ - d0 ∧ d + κ - d0 ≤ 2 :=
  ⟨-6 * ((d - d0 + 2) / 6), by omega, by omega, by omega⟩

theorem dc_step {P : ℤ × ℤ} (e : ℤ) : (2 * e - dc P (P + u e)) % 12 = 0 := by
  have ex : (P + u e).1 - P.1 = ux e := by change P.1 + ux e - P.1 = _; omega
  have ey : (P + u e).2 - P.2 = uy e := by change P.2 + uy e - P.2 = _; omega
  unfold dc
  rw [ex, ey]
  exact cls_u e

theorem lift_ne {P : ℤ × ℤ} (e : ℤ) : P ≠ P + u e := by
  intro h
  have h1 : P.1 = P.1 + ux e := congrArg Prod.fst h
  have h2 : P.2 = P.2 + uy e := congrArg Prod.snd h
  rcases u_cases e with k | k | k | k | k | k <;> omega

/-- `w.p b` has the neighbour `P = w.p b + u e`, an older node `w.p (A+1)`: seen from the base the two are close -/
theorem close_from_base {n : ℕ} (w : Walk n) {Θ : ℕ → ℕ → ℤ} (h : IsLift w Θ) (g : ℤ)
    (low : ∀ i, i ≤ n → advance g (w.p 0) ≤ advance g (w.p i)) {A b : ℕ} (hA : A + 1 < b) (hb : b ≤ n) {e : ℤ}
    (he : w.p (A + 1) = w.p b + u e) : -2 ≤ Θ A b - 2 * w.D A ∧ Θ A b - 2 * w.D A ≤ 2 := by
  have md : ∀ k, k ≤ A → (Θ k b - Θ k (A + 1) + 2) % 12 ≤ 4 := by
    intro k hk
    have b1 := h.2.1 k b (by omega) hb
    have b2 := h.2.1 k (A + 1) (by omega) (by omega)
    have b3 := dc_right (w.simple k b (by omega) hb) (w.simple k (A + 1) (by omega) (by omega)) he
    omega
  have s1 := base_sheet w h g low b (by omega) hb
  have s2 := base_sheet w h g low (A + 1) (by omega) (by omega)
  have r := near (fun k => Θ k b) (fun k => Θ k (A + 1)) (a := 0) (b := A) (m := 0)
    (fun k _ hk => h.2.2.2 k b (by omega) hb) (fun k _ hk => h.2.2.2 k (A + 1) (by omega) (by omega))
    (fun k _ hk => md k hk) le_rfl (by omega) (by have := md 0 (by omega); omega) A (by omega) le_rfl
  have e1 := h.1 A (by omega)
  omega

namespace Fork

variable {g : ℤ} {n₁ n₂ y : ℕ} (f : Fork g n₁ n₂ y)

/-- **Return to an older node.**  `w` leaves `v` at `p y`, has no further node on `v`, and the next step, of counted direction `e`, would end at
the older node `v.p (A+1)`.  Then `e - v.D A` is `1, ..., 5` if `w` had left to the left (`s = 6`), and `-5, ..., -1` if to the right (`s = -6`). -/
theorem return_side (T : f.Target) {A B : ℕ} (hA : A + 1 < y) (hB : B + 1 = n₂) {e : ℤ} (he : f.v.p (A + 1) = f.w.p n₂ + u e)
    (hturn : -2 ≤ e - f.w.D B ∧ e - f.w.D B ≤ 2)
    (apart : ∀ i j, y ≤ i → i ≤ n₁ → y + 1 ≤ j → j ≤ n₂ → f.v.p i ≠ f.w.p j) {s : ℤ} (hs : f.Side s) :
    -4 ≤ 2 * e - s - 2 * f.v.D A ∧ 2 * e - s - 2 * f.v.D A ≤ 4 := by
  obtain ⟨Θ₁, h₁⟩ := f.v.exists_lift
  obtain ⟨Θ₂, h₂⟩ := f.w.exists_lift
  have lv := f.lt_v
  have lw := f.lt_w
  obtain ⟨Φ, k1, k2, k3, k4, k5⟩ := f.core h₁ h₂ (by omega : y + 1 ≤ n₁) le_rfl (by omega : y + 1 ≤ n₂) le_rfl apart hs
  have back : ∀ j, y + 1 ≤ j → j ≤ n₂ → (Φ n₁ j - (2 * g - 4) - 6) % 12 ≤ 6 := by
    intro j a1 a2
    have ne1 := apart n₁ j (by omega) le_rfl a1 a2
    have b1 := k1 n₁ j (by omega) le_rfl a1 a2
    have b2 := dc_neg ne1.symm
    have b3 := dc_half g ne1.symm (T.2 j (by omega))
    omega
  have flo : ∀ j, y + 1 ≤ j → j ≤ n₂ → (Φ n₁ j - (2 * g - 4) - 6) / 12 = (Φ n₁ (y + 1) - (2 * g - 4) - 6) / 12 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; rfl
    | succ j hj ih =>
      intro h
      have := ih (by omega)
      have := back j hj (by omega)
      have := back (j + 1) (by omega) h
      have := k2 n₁ j (by omega) le_rfl hj h
      omega
  have e1 := end_sheet f.v h₁ g f.base_v T.1 y f.lt_v
  have e2 := end_sheet f.v h₁ g f.base_v T.1 (A + 1) (by omega)
  have md : ∀ k, y ≤ k → k ≤ n₁ → (Φ k n₂ - (Θ₁ (A + 1) k + s) + 2) % 12 ≤ 4 := by
    intro k a1 a2
    have ne1 := f.v.simple (A + 1) k (by omega) a2
    have b1 := k1 k n₂ a1 a2 (by omega) le_rfl
    have b2 := h₁.2.1 (A + 1) k (by omega) a2
    have b3 := dc_neg ne1
    have b4 := dc_right (apart k n₂ a1 a2 (by omega) le_rfl) ne1.symm he
    rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have r1 := near (fun k => Φ k n₂) (fun k => Θ₁ (A + 1) k + s) (a := y) (b := n₁) (m := n₁)
    (fun k a1 a2 => k3 k n₂ a1 a2 (by omega) le_rfl)
    (fun k a1 a2 => by have := h₁.2.2.1 (A + 1) k (by omega) a2; omega) md (by omega) le_rfl
    (by
      have b1 := md n₁ (by omega) le_rfl
      have b2 := flo n₂ (by omega) le_rfl
      have b3 := back n₂ (by omega) le_rfl
      have b4 := back (y + 1) le_rfl (by omega)
      have b5 := k5 n₁ (by omega) le_rfl
      rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) y le_rfl (by omega)
  have r1' := k4 n₂ (by omega) le_rfl
  have pre : ∀ j, A + 2 ≤ j → j ≤ y → Θ₂ (A + 1) j = Θ₁ (A + 1) j := by
    have mo : ∀ j, A + 2 ≤ j → j ≤ y → (Θ₂ (A + 1) j - Θ₁ (A + 1) j) % 12 = 0 := by
      intro j a1 a2
      have b1 := h₂.2.1 (A + 1) j (by omega) (by omega)
      have b2 := h₁.2.1 (A + 1) j (by omega) (by omega)
      rw [f.same_p (A + 1) (by omega), f.same_p j a2] at b1
      omega
    intro j a1 a2
    have r := near (fun k => Θ₂ (A + 1) k) (fun k => Θ₁ (A + 1) k) (a := A + 2) (b := y) (m := A + 2)
      (fun k a1 a2 => h₂.2.2.1 (A + 1) k (by omega) (by omega)) (fun k a1 a2 => h₁.2.2.1 (A + 1) k (by omega) (by omega))
      (fun k a1 a2 => by have := mo k a1 a2; omega) le_rfl (by omega)
      (by
        have c1 := h₂.1 (A + 1) (by omega)
        have c2 := h₁.1 (A + 1) (by omega)
        rw [f.same_D (A + 1) (by omega)] at c1
        have : A + 1 + 1 = A + 2 := rfl
        rw [this] at c1 c2
        omega) j a1 a2
    have := mo j a1 a2
    omega
  have pre := pre y (by omega) le_rfl
  have he' : f.w.p (A + 1) = f.w.p n₂ + u e := by rw [f.same_p (A + 1) (by omega)]; exact he
  have r2 := near (fun k => Θ₂ k n₂) (fun k => Θ₂ (A + 1) k + s) (a := A + 2) (b := B) (m := y)
    (fun k a1 a2 => h₂.2.2.2 k n₂ (by omega) le_rfl)
    (fun k a1 a2 => by have := h₂.2.2.1 (A + 1) k (by omega) (by omega); omega)
    (fun k a1 a2 => by
      have ne1 := f.w.simple (A + 1) k (by omega) (by omega)
      have b1 := h₂.2.1 k n₂ (by omega) le_rfl
      have b2 := h₂.2.1 (A + 1) k (by omega) (by omega)
      have b3 := dc_neg ne1
      have b4 := dc_right (f.w.simple k n₂ (by omega) le_rfl) ne1.symm he'
      rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) (by omega) (by omega) (by omega) B (by omega) le_rfl
  have t1 := h₂.1 B (by omega)
  rw [hB] at t1
  have t2 := h₂.2.2.1 (A + 1) B (by omega) (by omega)
  rw [hB] at t2
  have t3 := h₂.2.1 (A + 1) n₂ (by omega) le_rfl
  have t4 := dc_neg (f.w.simple (A + 1) n₂ (by omega) le_rfl)
  have t5 := dc_step (P := f.w.p n₂) e
  rw [← he'] at t5
  have key : Θ₂ (A + 1) n₂ = 2 * e - s := by rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have c := close_from_base f.w h₂ g f.base_w (by omega : A + 1 < n₂) le_rfl he'
  have c' := h₂.2.2.2 A n₂ (by omega) le_rfl
  rw [f.same_D A (by omega)] at c
  omega

end Fork

/-- the same when `w` consists of the last step only -/
theorem return_single {n : ℕ} (v : Walk n) (g : ℤ) (low : ∀ i, i ≤ n → advance g (v.p 0) ≤ advance g (v.p i))
    (high : ∀ i, i ≤ n → advance g (v.p i) ≤ advance g (v.p n)) {A Y : ℕ} (hA : A + 1 < Y + 1) (hY : Y + 1 < n) {e : ℤ}
    (he : v.p (A + 1) = v.p (Y + 1) + u e) (hturn : -2 ≤ e - v.D Y ∧ e - v.D Y ≤ 2) {s : ℤ}
    (hs : (s = 6 ∧ v.D (Y + 1) < e) ∨ (s = -6 ∧ e < v.D (Y + 1))) :
    -4 ≤ 2 * e - s - 2 * v.D A ∧ 2 * e - s - 2 * v.D A ≤ 4 := by
  obtain ⟨Θ, h⟩ := v.exists_lift
  have e1 := end_sheet v h g low high (Y + 1) hY
  have e2 := end_sheet v h g low high (A + 1) (by omega)
  have md : ∀ k, Y + 1 + 1 ≤ k → k ≤ n → (Θ (Y + 1) k - Θ (A + 1) k + 2) % 12 ≤ 4 := by
    intro k a1 a2
    have b1 := h.2.1 (Y + 1) k (by omega) a2
    have b2 := h.2.1 (A + 1) k (by omega) a2
    have b3 := dc_left (v.simple (Y + 1) k (by omega) a2) (v.simple (A + 1) k (by omega) a2) he
    omega
  have r := near (fun k => Θ (Y + 1) k) (fun k => Θ (A + 1) k) (a := Y + 1 + 1) (b := n) (m := n)
    (fun k a1 a2 => h.2.2.1 (Y + 1) k (by omega) a2) (fun k a1 a2 => h.2.2.1 (A + 1) k (by omega) a2) md (by omega) le_rfl
    (by have := md n (by omega) le_rfl; omega) (Y + 1 + 1) le_rfl (by omega)
  have t1 := h.1 (Y + 1) hY
  have t2 := h.2.2.1 (A + 1) (Y + 1) hA (by omega)
  have t3 := h.2.1 (A + 1) (Y + 1) hA (by omega)
  have t4 := dc_neg (v.simple (A + 1) (Y + 1) hA (by omega))
  have t5 := dc_step (P := v.p (Y + 1)) e
  rw [← he] at t5
  have t6 := v.turn Y (by omega)
  have key : Θ (A + 1) (Y + 1) = 2 * e - s := by rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have c := close_from_base v h g low hA (by omega) he
  have c' := h.2.2.2 A (Y + 1) hA (by omega)
  omega

/-- The walk `v` up to its node `A+1`, then `L` steps of `w` from its node `b` on; the directions of `w` are shifted by full turns `κ`. -/
def splice {n₁ n₂ : ℕ} (v : Walk n₁) (w : Walk n₂) (A b L : ℕ) (κ : ℤ) (hA : A + 1 ≤ n₁) (hb : b + L ≤ n₂) (hκ : κ % 6 = 0)
    (meet : w.p b = v.p (A + 1)) (apart : ∀ i j, i ≤ A → 1 ≤ j → j ≤ L → v.p i ≠ w.p (b + j))
    (turn : -2 ≤ w.D b + κ - v.D A ∧ w.D b + κ - v.D A ≤ 2) : Walk (A + 1 + L) where
  p i := if i < A + 1 then v.p i else w.p (b + (i - (A + 1)))
  D i := if i < A + 1 then v.D i else w.D (b + (i - (A + 1))) + κ
  step := by
    intro i hi
    rcases Nat.lt_or_ge i (A + 1) with h | h
    · rw [if_pos h, if_pos h]
      rcases Nat.lt_or_ge (i + 1) (A + 1) with h' | h'
      · rw [if_pos h', v.step i (by omega)]
      · rw [if_neg (by omega)]
        have e : i = A := by omega
        subst e
        rw [show b + (i + 1 - (i + 1)) = b by omega, meet, v.step i (by omega)]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), u_add _ _ hκ,
        show b + (i + 1 - (A + 1)) = b + (i - (A + 1)) + 1 by omega, w.step _ (by omega)]
  simple := by
    intro i j hij hj
    rcases Nat.lt_or_ge i (A + 1) with h | h <;> rcases Nat.lt_or_ge j (A + 1) with h' | h'
    · rw [if_pos h, if_pos h']; exact v.simple i j hij (by omega)
    · rw [if_pos h, if_neg (by omega)]
      rcases Nat.eq_or_lt_of_le h' with h'' | h''
      · rw [← h'', show b + (A + 1 - (A + 1)) = b by omega, meet]
        exact v.simple i (A + 1) h hA
      · exact apart i _ (by omega) (by omega) (by omega)
    · omega
    · rw [if_neg (by omega), if_neg (by omega)]; exact w.simple _ _ (by omega) (by omega)
  turn := by
    intro i hi
    rcases Nat.lt_or_ge i (A + 1) with h | h
    · rcases Nat.lt_or_ge (i + 1) (A + 1) with h' | h'
      · rw [if_pos h, if_pos h']; exact v.turn i (by omega)
      · rw [if_pos h, if_neg (by omega)]
        have e : i = A := by omega
        subst e
        rw [show b + (i + 1 - (i + 1)) = b by omega]
        exact turn
    · rw [if_neg (by omega), if_neg (by omega), show b + (i + 1 - (A + 1)) = b + (i - (A + 1)) + 1 by omega]
      have := w.turn (b + (i - (A + 1))) (by omega)
      omega

section
variable {n₁ n₂ : ℕ} (v : Walk n₁) (w : Walk n₂) (A b L : ℕ) (κ : ℤ) (hA : A + 1 ≤ n₁) (hb : b + L ≤ n₂) (hκ : κ % 6 = 0)
    (meet : w.p b = v.p (A + 1)) (apart : ∀ i j, i ≤ A → 1 ≤ j → j ≤ L → v.p i ≠ w.p (b + j))
    (turn : -2 ≤ w.D b + κ - v.D A ∧ w.D b + κ - v.D A ≤ 2)

theorem splice_p_left {i : ℕ} (h : i ≤ A + 1) : (splice v w A b L κ hA hb hκ meet apart turn).p i = v.p i := by
  change (if i < A + 1 then v.p i else w.p (b + (i - (A + 1)))) = v.p i
  split_ifs with h'
  · rfl
  · have e : i = A + 1 := by omega
    subst e
    rw [show b + (A + 1 - (A + 1)) = b by omega, meet]

theorem splice_p_right (j : ℕ) : (splice v w A b L κ hA hb hκ meet apart turn).p (A + 1 + j) = w.p (b + j) := by
  change (if A + 1 + j < A + 1 then v.p (A + 1 + j) else w.p (b + (A + 1 + j - (A + 1)))) = _
  rw [if_neg (by omega), show b + (A + 1 + j - (A + 1)) = b + j by omega]

theorem splice_D_left {i : ℕ} (h : i < A + 1) : (splice v w A b L κ hA hb hκ meet apart turn).D i = v.D i := if_pos h

theorem splice_D_right (j : ℕ) : (splice v w A b L κ hA hb hκ meet apart turn).D (A + 1 + j) = w.D (b + j) + κ := by
  change (if A + 1 + j < A + 1 then v.D (A + 1 + j) else w.D (b + (A + 1 + j - (A + 1))) + κ) = _
  rw [if_neg (by omega), show b + (A + 1 + j - (A + 1)) = b + j by omega]

/-- `v` and the glued walk form a fork at the node `A + 1` -/
def spliceFork (g : ℤ) (hA' : A + 1 < n₁) (hL : 1 ≤ L) (low : ∀ i, i ≤ n₁ → advance g (v.p 0) ≤ advance g (v.p i))
    (low' : ∀ j, j ≤ L → advance g (v.p 0) ≤ advance g (w.p (b + j))) : Fork g n₁ (A + 1 + L) (A + 1) where
  v := v
  w := splice v w A b L κ hA hb hκ meet apart turn
  pos := by omega
  lt_v := hA'
  lt_w := by omega
  same_p i h := splice_p_left v w A b L κ hA hb hκ meet apart turn h
  same_D i h := splice_D_left v w A b L κ hA hb hκ meet apart turn h
  base_v := low
  base_w i h := by
    rw [splice_p_left v w A b L κ hA hb hκ meet apart turn (by omega : 0 ≤ A + 1)]
    rcases Nat.lt_or_ge i (A + 1) with h' | h'
    · rw [splice_p_left v w A b L κ hA hb hκ meet apart turn (by omega : i ≤ A + 1)]
      exact low i (by omega)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h'
      rw [splice_p_right]
      exact low' j (by omega)

end

end KagomeFront
