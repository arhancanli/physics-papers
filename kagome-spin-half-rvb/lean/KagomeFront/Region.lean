/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Board
import KagomeFront.Long

/-! # The right side of a path (tools for Lemmas 7.3 and 7.4)

`P` is a simple path from behind everything to the target line; `y` is the node at which it leaves the chain.  `OnRight P g y q`: the node `q` can be reached by a walk that leaves `P` at the node number `y`
to the right and does not meet `P` again.  `OnRight.next`: this set is closed under steps that do not hit `P`.  `OnRight.barrier`: it contains no node next to `P` on its left side.
`older`: if an older node of `P` lies next to a later one on its left side, `P` leaves this older node to the right of the edge between them, and all numbers are known.  `not_later`: behind a node, a path with
right corners only never comes back to the left side of this node.  No Jordan curve is used; everything follows from `Fork.first_contact` and `return_single`. -/

namespace KagomeFront

namespace Walk

variable {n : ℕ}

/-- a walk that stops earlier -/
def take (w : Walk n) (m : ℕ) (h : m ≤ n) : Walk m where
  p := w.p
  D := w.D
  step i hi := w.step i (by omega)
  simple i j hij hj := w.simple i j hij (by omega)
  turn i hi := w.turn i (by omega)

/-- one more edge at the end -/
def grow (W : Walk n) (q : ℤ × ℤ) (e : ℤ) (hq : q = W.p n + u e) (new : ∀ i, i ≤ n → W.p i ≠ q) (t : ∀ i, i + 1 = n → -2 ≤ e - W.D i ∧ e - W.D i ≤ 2) : Walk (n + 1) where
  p i := if i ≤ n then W.p i else q
  D i := if i < n then W.D i else e
  step i hi := by
    change (if i + 1 ≤ n then W.p (i + 1) else q) = (if i ≤ n then W.p i else q) + u (if i < n then W.D i else e)
    rcases Nat.lt_or_ge i n with h | h
    · rw [if_pos (by omega), if_pos (by omega), if_pos h]; exact W.step i h
    · obtain rfl : i = n := by omega
      rw [if_neg (by omega), if_pos le_rfl, if_neg (by omega)]; exact hq
  simple i j hij hj := by
    change (if i ≤ n then W.p i else q) ≠ (if j ≤ n then W.p j else q)
    rcases Nat.lt_or_ge n j with h | h
    · rw [if_pos (by omega), if_neg (by omega)]; exact new i (by omega)
    · rw [if_pos (by omega), if_pos h]; exact W.simple i j hij h
  turn i hi := by
    change -2 ≤ (if i + 1 < n then W.D (i + 1) else e) - (if i < n then W.D i else e) ∧ (if i + 1 < n then W.D (i + 1) else e) - (if i < n then W.D i else e) ≤ 2
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · rw [if_pos h, if_pos (by omega)]; exact W.turn i h
    · rw [if_neg (by omega), if_pos (by omega)]; exact t i (by omega)

section
variable (W : Walk n) (q : ℤ × ℤ) (e : ℤ) (hq : q = W.p n + u e) (new : ∀ i, i ≤ n → W.p i ≠ q) (t : ∀ i, i + 1 = n → -2 ≤ e - W.D i ∧ e - W.D i ≤ 2)
theorem grow_p {i : ℕ} (h : i ≤ n) : (W.grow q e hq new t).p i = W.p i := if_pos h
theorem grow_end : (W.grow q e hq new t).p (n + 1) = q := if_neg (by omega)
theorem grow_D {i : ℕ} (h : i < n) : (W.grow q e hq new t).D i = W.D i := if_pos h
theorem grow_last : (W.grow q e hq new t).D n = e := if_neg (by omega)
end

/-- a walk can be prolonged to every new neighbour of its end; the direction is counted -/
theorem prolong {m : ℕ} (W : Walk (m + 1)) (q : ℤ × ℤ) (e : ℤ) (hq : q = W.p (m + 1) + u e) (new : ∀ i, i ≤ m + 1 → W.p i ≠ q) :
    ∃ κ : ℤ, κ % 6 = 0 ∧ -2 ≤ e + κ - W.D m ∧ e + κ - W.D m ≤ 2 := by
  refine exists_count _ _ fun h => ?_
  have r := u_opp (P := W.p m) (d := e) (d' := W.D m) h
  rw [← W.step m (by omega), ← hq] at r
  exact new m (by omega) r.symm

end Walk

/-- the walk `W` leaves `P` at the node number `y` to the right, does not meet `P` again and ends at `q` -/
structure Flood {n : ℕ} (P : Walk n) (g : ℤ) (y : ℕ) (q : ℤ × ℤ) (m : ℕ) (W : Walk m) : Prop where
  lt : y < m
  same_p : ∀ i, i ≤ y → W.p i = P.p i
  same_D : ∀ i, i < y → W.D i = P.D i
  right : W.D y < P.D y
  ends : W.p m = q
  off : ∀ i, y < i → i ≤ m → ∀ j, j ≤ n → P.p j ≠ W.p i
  low : ∀ i, i ≤ m → advance g (P.p 0) ≤ advance g (W.p i)
  high : ∀ i, i ≤ m → advance g (W.p i) ≤ advance g (P.p n)

def OnRight {n : ℕ} (P : Walk n) (g : ℤ) (y : ℕ) (q : ℤ × ℤ) : Prop := ∃ m, ∃ W : Walk m, Flood P g y q m W

variable {n y : ℕ} {P : Walk n} {g : ℤ}

/-- the right side is closed under steps that do not hit `P` -/
theorem OnRight.next {q : ℤ × ℤ} (h : OnRight P g y q) (hy : y ≤ n) (e : ℤ) (off : ∀ j, j ≤ n → P.p j ≠ q + u e)
    (low : advance g (P.p 0) ≤ advance g (q + u e)) (high : advance g (q + u e) ≤ advance g (P.p n)) : OnRight P g y (q + u e) := by
  obtain ⟨m, W, F⟩ := h
  by_cases hit : ∃ i, y < i ∧ i ≤ m ∧ W.p i = q + u e
  · obtain ⟨i, h1, h2, h3⟩ := hit
    exact ⟨i, W.take i h2, ⟨h1, F.same_p, F.same_D, F.right, h3, fun k a b => F.off k a (by omega), fun k a => F.low k (by omega), fun k a => F.high k (by omega)⟩⟩
  · push_neg at hit
    have new : ∀ i, i ≤ m → W.p i ≠ q + u e := by
      intro i hi
      rcases Nat.lt_or_ge y i with h | h
      · exact hit i h hi
      · rw [F.same_p i h]; exact off i (by omega)
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := F.lt; omega⟩
    have hq : q + u e = W.p (m' + 1) + u e := by rw [F.ends]
    obtain ⟨κ, k1, k2, k3⟩ := W.prolong (q + u e) e hq new
    have hq' : q + u e = W.p (m' + 1) + u (e + κ) := by rw [u_add _ _ k1]; exact hq
    have t : ∀ i, i + 1 = m' + 1 → -2 ≤ e + κ - W.D i ∧ e + κ - W.D i ≤ 2 := fun i hi => by rw [show i = m' by omega]; exact ⟨k2, k3⟩
    have lt := F.lt
    have cases : ∀ i, i ≤ m' + 1 + 1 → (i ≤ m' + 1 ∧ (W.grow (q + u e) (e + κ) hq' new t).p i = W.p i) ∨ (i = m' + 1 + 1 ∧ (W.grow (q + u e) (e + κ) hq' new t).p i = q + u e) := by
      intro i hi
      rcases Nat.lt_or_ge (m' + 1) i with h | h
      · obtain rfl : i = m' + 1 + 1 := by omega
        exact Or.inr ⟨rfl, W.grow_end _ _ _ _ _⟩
      · exact Or.inl ⟨h, W.grow_p _ _ _ _ _ h⟩
    refine ⟨m' + 1 + 1, W.grow (q + u e) (e + κ) hq' new t, ⟨by omega, fun i hi => ?_, fun i hi => ?_, ?_, W.grow_end _ _ _ _ _, fun i h1 h2 j hj => ?_, fun i hi => ?_, fun i hi => ?_⟩⟩
    · rw [W.grow_p _ _ _ _ _ (by omega)]; exact F.same_p i hi
    · rw [W.grow_D _ _ _ _ _ (by omega)]; exact F.same_D i hi
    · rw [W.grow_D _ _ _ _ _ (by omega)]; exact F.right
    · rcases cases i h2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b]
      · exact F.off i h1 a j hj
      · exact off j hj
    · rcases cases i hi with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b]
      · exact F.low i a
      · exact low
    · rcases cases i hi with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b]
      · exact F.high i a
      · exact high

/-- a walk that agrees with `P` up to the node number `i`, goes on without meeting `P` and then steps on the later node `P.p (j+1)`: the numbers of its last step -/
theorem hit_numbers {m i j : ℕ} (W : Walk m) (hi : 1 ≤ i) (him : i ≤ m) (hij : i < j + 1) (hj : j + 1 ≤ n)
    (base : ∀ i, i ≤ n → advance g (P.p 0) ≤ advance g (P.p i)) (target : ∀ i, i ≤ n → advance g (P.p i) ≤ advance g (P.p n))
    (sp : ∀ k, k ≤ i → W.p k = P.p k) (sD : ∀ k, k < i → W.D k = P.D k) (off : ∀ k, i < k → k ≤ m → ∀ l, l ≤ n → P.p l ≠ W.p k)
    (low : ∀ i, i ≤ m → advance g (P.p 0) ≤ advance g (W.p i)) (high : ∀ i, i ≤ m → advance g (W.p i) ≤ advance g (P.p n))
    {e : ℤ} (he : P.p (j + 1) = W.p m + u e) :
    ∃ κ : ℤ, κ % 6 = 0 ∧ (-2 ≤ e + κ - W.D (m - 1) ∧ e + κ - W.D (m - 1) ≤ 2) ∧ (P.D i ≠ (if i < m then W.D i else e + κ) →
      (P.D i < (if i < m then W.D i else e + κ) → 1 ≤ P.D j - (e + κ) ∧ P.D j - (e + κ) ≤ 5) ∧
      ((if i < m then W.D i else e + κ) < P.D i → 1 ≤ (e + κ) - P.D j ∧ (e + κ) - P.D j ≤ 5) ∧
      (j + 1 < n → -2 ≤ P.D (j + 1) - (e + κ) ∧ P.D (j + 1) - (e + κ) ≤ 2)) := by
  have new : ∀ k, k ≤ m → W.p k ≠ P.p (j + 1) := by
    intro k hk h
    rcases Nat.lt_or_ge i k with h' | h'
    · exact off k h' hk (j + 1) hj h.symm
    · rw [sp k h'] at h; exact P.simple k (j + 1) (by omega) hj h
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨κ, k1, k2, k3⟩ := W.prolong (P.p (j + 1)) e he new
  have he' : P.p (j + 1) = W.p (m' + 1) + u (e + κ) := by rw [u_add _ _ k1]; exact he
  have t : ∀ i, i + 1 = m' + 1 → -2 ≤ e + κ - W.D i ∧ e + κ - W.D i ≤ 2 := fun i hi => by rw [show i = m' by omega]; exact ⟨k2, k3⟩
  have e0 : (W.grow (P.p (j + 1)) (e + κ) he' new t).p 0 = P.p 0 := by rw [W.grow_p _ _ _ _ _ (by omega)]; exact sp 0 (by omega)
  have all : ∀ k, k ≤ m' + 1 + 1 → advance g (P.p 0) ≤ advance g ((W.grow (P.p (j + 1)) (e + κ) he' new t).p k) ∧ advance g ((W.grow (P.p (j + 1)) (e + κ) he' new t).p k) ≤ advance g (P.p n) := by
    intro k hk
    rcases Nat.lt_or_ge (m' + 1) k with h | h
    · obtain rfl : k = m' + 1 + 1 := by omega
      rw [W.grow_end]; exact ⟨base _ hj, target _ hj⟩
    · rw [W.grow_p _ _ _ _ _ h]; exact ⟨low k h, high k h⟩
  let f : Fork g n (m' + 1 + 1) i :=
    { v := P, w := W.grow (P.p (j + 1)) (e + κ) he' new t, pos := hi, lt_v := by omega, lt_w := by omega
      same_p := fun k hk => by rw [W.grow_p _ _ _ _ _ (by omega)]; exact sp k hk
      same_D := fun k hk => by rw [W.grow_D _ _ _ _ _ (by omega)]; exact sD k hk
      base_v := base
      base_w := fun k hk => by rw [e0]; exact (all k hk).1 }
  have T : f.Target := ⟨target, fun k hk => (all k hk).2⟩
  have di : f.w.D i = if i < m' + 1 then W.D i else e + κ := rfl
  have dl : f.w.D (m' + 1) = e + κ := W.grow_last (P.p (j + 1)) (e + κ) he' new t
  refine ⟨κ, k1, ⟨k2, k3⟩, fun hne => ?_⟩
  have c := f.first_contact T (a := j) (b := m' + 1) (by omega) hj him (by omega) (W.grow_end (P.p (j + 1)) (e + κ) he' new t)
    (fun k l a1 a2 a3 a4 => by
      change P.p k ≠ (W.grow (P.p (j + 1)) (e + κ) he' new t).p l
      rw [W.grow_p _ _ _ _ _ a4]; exact off l (by omega) a4 k a2) (by rw [di]; exact hne)
  rw [dl, di] at c
  exact c

/-- **The barrier.**  No node of the right side lies next to `P` on its left side. -/
theorem OnRight.barrier {q : ℤ × ℤ} (h : OnRight P g y q) (hy : 1 ≤ y) (base : ∀ i, i ≤ n → advance g (P.p 0) ≤ advance g (P.p i))
    (target : ∀ i, i ≤ n → advance g (P.p i) ≤ advance g (P.p n)) {j : ℕ} (h1 : y ≤ j) (h2 : j + 1 < n) {ε : ℤ} (hq : q = P.p (j + 1) + u ε)
    (lo : P.D (j + 1) + 1 ≤ ε) (hi : ε ≤ P.D j + 2) : False := by
  obtain ⟨m, W, F⟩ := h
  have lt := F.lt
  have back : P.p (j + 1) = W.p m + u (ε + 3) := by rw [F.ends, hq]; exact (u_opp (by omega)).symm
  obtain ⟨κ, k1, -, k⟩ := hit_numbers W hy lt.le (by omega) (by omega : j + 1 ≤ n) base target F.same_p F.same_D F.off F.low F.high back
  have r := F.right
  rw [if_pos lt] at k
  obtain ⟨-, c2, c3⟩ := k (by omega)
  have c2 := c2 r
  have c3 := c3 h2
  omega

/-- **An older node on the left side.**  `P.p i` lies next to the later node `P.p (j+1)`, on its left side.  Then the edge from `P.p i` to `P.p (j+1)`, counted from `P.p i`, has the direction `ε - 3`, and `P` leaves `P.p i` on
the right of this edge. -/
theorem older (base : ∀ i, i ≤ n → advance g (P.p 0) ≤ advance g (P.p i)) (target : ∀ i, i ≤ n → advance g (P.p i) ≤ advance g (P.p n)) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j + 1 < n)
    {ε : ℤ} (hq : P.p i = P.p (j + 1) + u ε) (lo : P.D (j + 1) + 1 ≤ ε) (up : ε ≤ P.D j + 2) :
    P.D i < ε - 3 ∧ -2 ≤ ε - 3 - P.D (i - 1) ∧ ε - 3 - P.D (i - 1) ≤ 2 := by
  have back : P.p (j + 1) = (P.take i (by omega)).p i + u (ε + 3) := by
    change P.p (j + 1) = P.p i + u (ε + 3); rw [hq]; exact (u_opp (by omega)).symm
  obtain ⟨κ, k1, ⟨k2, k3⟩, k⟩ := hit_numbers (P.take i (by omega)) hi le_rfl (by omega) (by omega : j + 1 ≤ n) base target (fun _ _ => rfl) (fun _ _ => rfl) (fun k a b => by omega)
    (fun k a => base k (by omega)) (fun k a => target k (by omega)) back
  rw [if_neg (lt_irrefl i)] at k
  change -2 ≤ ε + 3 + κ - P.D (i - 1) at k2
  change ε + 3 + κ - P.D (i - 1) ≤ 2 at k3
  have ne : P.D i ≠ ε + 3 + κ := by
    intro h
    have s := P.step i (by omega)
    rw [h, u_add _ _ k1] at s
    exact P.simple (i + 1) (j + 1) (by omega) (by omega) (s.trans back.symm)
  obtain ⟨c1, c2, c3⟩ := k ne
  have c3 := c3 hj
  rcases lt_or_gt_of_ne ne with h | h
  · have := c1 h; omega
  · have := c2 h; omega

theorem adv_prev (g : ℤ) : adv g (ux (g - 1)) (uy (g - 1)) = 1 := by
  rcases adv_cases g (ux (g - 1)) (uy (g - 1)) with k | k | k | k | k | k <;> rcases u_cases (g - 1) with h | h | h | h | h | h <;> omega

/-- **Behind a node, a path with right corners only does not come back to the left side of this node.** -/
theorem not_later (base : ∀ i, i ≤ n → advance g (P.p 0) ≤ advance g (P.p i)) (target : ∀ i, i ≤ n → advance g (P.p i) ≤ advance g (P.p n)) {j t : ℕ} (hjt : j + 1 < t) (ht : t < n)
    (right : ∀ k, j + 1 ≤ k → k + 1 < n → P.D (k + 1) = P.D k ∨ P.D (k + 1) = P.D k - 1) (hr : P.D (j + 1) = P.D j ∨ P.D (j + 1) = P.D j - 1)
    {ε : ℤ} (hq : P.p t = P.p (j + 1) + u ε) (lo : P.D (j + 1) + 1 ≤ ε) (up : ε ≤ P.D j + 2) : False := by
  have mono : ∀ k, j + 1 ≤ k → k < n → P.D k ≤ P.D (j + 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ k hk ih => intro h; have := ih (by omega); rcases right k hk h with r | r <;> omega
  have ge : ∀ k, j + 1 ≤ k → k ≤ t → P.D t ≤ P.D k := by
    intro k h1 h2
    obtain ⟨r, rfl⟩ : ∃ r, t = k + r := ⟨t - k, by omega⟩
    clear hjt h2 hq
    induction r with
    | zero => exact le_rfl
    | succ r ih => have := ih (by omega); rcases right (k + r) (by omega) (by omega) with q | q <;> (rw [show k + (r + 1) = k + r + 1 by omega]; omega)
  have m1 := mono t (by omega) ht
  obtain ⟨T, rfl⟩ : ∃ T, t = T + 1 := ⟨t - 1, by omega⟩
  have m2 := mono T (by omega) (by omega)
  have back : P.p (j + 1) = P.p (T + 1) + u (ε + 3) := by rw [hq]; exact (u_opp (by omega)).symm
  have nT : T ≠ j + 1 := by
    rintro rfl
    have s := P.step (j + 1) (by omega)
    rw [hq] at s
    have := u_inj (add_left_cancel s)
    omega
  have h3 : (ε + 3 - P.D T) % 6 ≠ 3 := by
    intro h
    have r := u_opp (P := P.p T) (d := ε + 3) (d' := P.D T) h
    rw [← P.step T (by omega), ← back] at r
    exact P.simple (j + 1) T (by omega) (by omega) r
  obtain ⟨κ, k1, k2, k3⟩ := exists_count _ _ h3
  have back' : P.p (j + 1) = P.p (T + 1) + u (ε + 3 + κ) := by rw [u_add _ _ k1]; exact back
  have ne : P.D (T + 1) ≠ ε + 3 + κ := by
    intro h
    have s := P.step (T + 1) (by omega)
    rw [h, ← back'] at s
    exact P.simple (j + 1) (T + 1 + 1) (by omega) (by omega) s.symm
  obtain ⟨s, hs⟩ : ∃ s : ℤ, (s = 6 ∧ P.D (T + 1) < ε + 3 + κ) ∨ (s = -6 ∧ ε + 3 + κ < P.D (T + 1)) := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨6, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨-6, Or.inr ⟨rfl, h⟩⟩
  have c := return_single P g base target (A := j) (Y := T) (by omega) ht back' ⟨k2, k3⟩ hs
  have low : P.D (j + 1) - 1 ≤ P.D (T + 1) := by rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have up : ∀ m : ℕ, j + 1 + m ≤ T + 1 → advance (P.D (j + 1)) (P.p (j + 1 + m)) = advance (P.D (j + 1)) (P.p (j + 1)) + m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro h
      have a1 := ih (by omega)
      have a2 := VirtualPlan.advance_step' P (P.D (j + 1)) (show j + 1 + m < n by omega)
      have a3 := mono (j + 1 + m) (by omega) (by omega)
      have a4 := ge (j + 1 + m) (by omega) (by omega)
      have a5 : adv (P.D (j + 1)) (ux (P.D (j + 1 + m))) (uy (P.D (j + 1 + m))) = 1 := by
        rcases (by omega : P.D (j + 1 + m) = P.D (j + 1) ∨ P.D (j + 1 + m) = P.D (j + 1) - 1) with e | e
        · exact adv_u_self _ _ e
        · rw [e]; exact adv_prev _
      rw [show j + 1 + (m + 1) = j + 1 + m + 1 by omega, a2, a5, a1]; push_cast; ring
  have a1 := up (T - j) (by omega)
  rw [show j + 1 + (T - j) = T + 1 by omega, hq, advance_add] at a1
  have a2 : adv (P.D (j + 1)) (ux ε) (uy ε) ≤ 0 := by
    rcases (by omega : ε = P.D (j + 1) + 1 ∨ ε = P.D (j + 1) + 2 ∨ ε = P.D (j + 1) + 3) with e | e | e <;>
      rcases adv_cases (P.D (j + 1)) (ux ε) (uy ε) with k | k | k | k | k | k <;> rcases u_cases ε with l | l | l | l | l | l <;> omega
  change advance (P.D (j + 1)) (P.p (j + 1)) + adv (P.D (j + 1)) (ux ε) (uy ε) = _ at a1
  have a3 : 0 < ((T - j : ℕ) : ℤ) := by omega
  omega

/-- the same for the last node, if the path ends with the direction `g` and reaches the target line only there -/
theorem not_later' (base : ∀ i, i ≤ n → advance g (P.p 0) ≤ advance g (P.p i)) (only : ∀ i, i < n → advance g (P.p i) < advance g (P.p n)) (last : ∀ k, k + 1 = n → P.D k = g)
    {j t : ℕ} (hjt : j + 1 < t) (ht : t ≤ n) (right : ∀ k, j + 1 ≤ k → k + 1 < n → P.D (k + 1) = P.D k ∨ P.D (k + 1) = P.D k - 1) (hr : P.D (j + 1) = P.D j ∨ P.D (j + 1) = P.D j - 1)
    {ε : ℤ} (hq : P.p t = P.p (j + 1) + u ε) (lo : P.D (j + 1) + 1 ≤ ε) (up : ε ≤ P.D j + 2) : False := by
  have ug : adv g (ux g) (uy g) = 1 := adv_u_self g g rfl
  have top : advance g (P.p n + u g) = advance g (P.p n) + 1 := by rw [advance_add]; change _ + adv g (ux g) (uy g) = _; rw [ug]
  have le : ∀ i, i ≤ n → advance g (P.p i) ≤ advance g (P.p n) := fun i hi => by
    rcases Nat.lt_or_ge i n with h | h
    · exact (only i h).le
    · rw [show i = n by omega]
  have new : ∀ i, i ≤ n → P.p i ≠ P.p n + u g := fun i hi h => by have := le i hi; rw [h, top] at this; omega
  have tt : ∀ i, i + 1 = n → -2 ≤ g - P.D i ∧ g - P.D i ≤ 2 := fun i hi => by rw [last i hi]; omega
  have pe : ∀ i, i ≤ n → (P.grow (P.p n + u g) g rfl new tt).p i = P.p i := fun i hi => P.grow_p _ _ _ _ _ hi
  have De : ∀ i, i < n → (P.grow (P.p n + u g) g rfl new tt).D i = P.D i := fun i hi => P.grow_D _ _ _ _ _ hi
  have pn : (P.grow (P.p n + u g) g rfl new tt).p (n + 1) = P.p n + u g := P.grow_end _ _ _ _ _
  have Dn : (P.grow (P.p n + u g) g rfl new tt).D n = g := P.grow_last _ _ _ _ _
  refine not_later (P := P.grow (P.p n + u g) g rfl new tt) (g := g) (j := j) (t := t) (ε := ε) ?_ ?_ hjt (by omega) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [pe 0 (by omega)]
    rcases Nat.lt_or_ge n i with h | h
    · rw [show i = n + 1 by omega, pn, top]; have := base n le_rfl; omega
    · rw [pe i h]; exact base i h
  · intro i hi
    rw [pn, top]
    rcases Nat.lt_or_ge n i with h | h
    · rw [show i = n + 1 by omega, pn, top]
    · rw [pe i h]; have := le i h; omega
  · intro k h1 h2
    rcases Nat.lt_or_ge (k + 1) n with h | h
    · rw [De _ h, De k (by omega)]; exact right k h1 h
    · obtain rfl : n = k + 1 := by omega
      rw [Dn, De k (by omega), last k rfl]; exact Or.inl rfl
  · rw [De _ (by omega), De j (by omega)]; exact hr
  · rw [pe t ht, pe (j + 1) (by omega)]; exact hq
  · rw [De _ (by omega)]; exact lo
  · rw [De j (by omega)]; exact up

end KagomeFront
