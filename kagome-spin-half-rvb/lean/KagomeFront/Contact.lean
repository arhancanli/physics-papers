/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Fast
import Mathlib.Tactic.LinearCombination

/-! # The last contact (parts of Lemma 7.3)

`v` is `Γ`; `p (A+1)` is a node of the chain where `v` arrives with the direction `c = D A`; at a right corner `Z' = p (A+1)` the tip is `T' = Z' + u c`.
`M` is a whole new plan, up to the target line, seen from the contact on.  `counted_path` is step (1) of Lemma 7.2 for any path with turns of at most two units.
`contact_tip`: the first direction behind `T'` is `c + x` with `-2 ≤ x ≤ 2`.  From this the lists of the cases (B), (C), (D) of the paper; then the case `x = -1` of (C); then the node
identities of all replacements, for all directions and lengths.  NOT here: that the edge in (B) leaves the chain to the left; the dead nodes; the order of the contacts; the end of the procedure. -/

namespace KagomeFront

theorem u_sum (c : ℤ) : ux c + ux (c - 2) = ux (c - 1) ∧ uy c + uy (c - 2) = uy (c - 1) := by
  have h2 := u_cases (c - 2)
  rcases u_cases c with h | h | h | h | h | h <;> rcases u_cases (c - 1) with k | k | k | k | k | k <;> omega

theorem u_mod {a b : ℤ} (h : (a - b) % 6 = 0) : ux a = ux b ∧ uy a = uy b := by
  rcases u_cases a with k | k | k | k | k | k <;> rcases u_cases b with l | l | l | l | l | l <;> omega

/-- **Counted directions.**  `Γ` up to `p (A+1)`, then `M`: `M` begins within two units of the direction with which `Γ` arrives. -/
theorem counted_path {n₁ m A : ℕ} {g : ℤ} (v : Walk n₁) (M : Walk m) (hA : A + 1 ≤ n₁) (hm : 0 < m) (base : ∀ i, i ≤ n₁ → advance g (v.p 0) ≤ advance g (v.p i))
    (target : ∀ i, i ≤ n₁ → advance g (v.p i) ≤ advance g (v.p n₁)) (lastv : v.D (n₁ - 1) = g) (meet : M.p 0 = v.p (A + 1))
    (apart : ∀ i j, i ≤ A → 1 ≤ j → j ≤ m → v.p i ≠ M.p j) (low : ∀ j, j ≤ m → advance g (v.p 0) ≤ advance g (M.p j))
    (high : ∀ j, j ≤ m → advance g (M.p j) ≤ advance g (v.p n₁)) (ends : advance g (M.p m) = advance g (v.p n₁)) (lastM : M.D (m - 1) = g) :
    -2 ≤ M.D 0 - v.D A ∧ M.D 0 - v.D A ≤ 2 := by
  have h3 : (M.D 0 - v.D A) % 6 ≠ 3 := by
    intro h
    have e := u_opp (P := v.p A) h
    rw [← v.step A (by omega), ← meet, ← M.step 0 hm] at e
    exact apart A 1 le_rfl le_rfl hm e.symm
  obtain ⟨κ, k1, k2, k3⟩ := exists_count _ _ h3
  have ap : ∀ i j, i ≤ A → 1 ≤ j → j ≤ m → v.p i ≠ M.p (0 + j) := fun i j a1 a2 a3 => by rw [show 0 + j = j by omega]; exact apart i j a1 a2 a3
  let w := splice v M A 0 m κ hA (by omega) k1 meet ap ⟨k2, k3⟩
  have w1 : ∀ i, i ≤ A + 1 → w.p i = v.p i := fun i hi => splice_p_left _ _ _ _ _ _ _ _ _ _ _ _ hi
  have w2 : ∀ j, w.p (A + 1 + j) = M.p j := fun j => by
    change (splice v M A 0 m κ hA (by omega) k1 meet ap ⟨k2, k3⟩).p (A + 1 + j) = _
    rw [splice_p_right, show 0 + j = j by omega]
  have w3 : w.D 0 = v.D 0 := splice_D_left _ _ _ _ _ _ _ _ _ _ _ _ (by omega)
  have w4 : w.D (A + 1 + (m - 1)) = g + κ := by
    change (splice v M A 0 m κ hA (by omega) k1 meet ap ⟨k2, k3⟩).D (A + 1 + (m - 1)) = _
    rw [splice_D_right, show 0 + (m - 1) = m - 1 by omega, lastM]
  have all : ∀ i, i ≤ A + 1 + m → advance g (w.p 0) ≤ advance g (w.p i) ∧ advance g (w.p i) ≤ advance g (w.p (A + 1 + m)) := by
    intro i hi
    rw [w1 0 (by omega), w2 m, ends]
    rcases Nat.lt_or_ge i (A + 1) with h | h
    · rw [w1 i h.le]; exact ⟨base i (by omega), target i (by omega)⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = A + 1 + j := ⟨i - (A + 1), by omega⟩
      rw [w2]; exact ⟨low j (by omega), high j (by omega)⟩
  have t1 := v.same_turn g (a := 0) (b := n₁) (by omega) le_rfl (fun i _ h => base i (by omega)) (fun i _ h => target i (by omega))
  have t2 := w.same_turn g (a := 0) (b := A + 1 + m) (by omega) le_rfl (fun i _ h => (all i (by omega)).1) (fun i _ h => (all i (by omega)).2)
  rw [lastv] at t1
  rw [show A + 1 + m - 1 = A + 1 + (m - 1) by omega, w4, w3] at t2
  have : κ = 0 := by omega
  subst this
  omega

/-- one more edge in front of a walk -/
def Walk.cons {m : ℕ} (M : Walk m) (P : ℤ × ℤ) (d : ℤ) (e : M.p 0 = P + u d) (new : ∀ j, j ≤ m → P ≠ M.p j) (t : 0 < m → -2 ≤ M.D 0 - d ∧ M.D 0 - d ≤ 2) : Walk (m + 1) where
  p i := match i with | 0 => P | j + 1 => M.p j
  D i := match i with | 0 => d | j + 1 => M.D j
  step i hi := by cases i with | zero => exact e | succ j => exact M.step j (by omega)
  simple i j hij hj := by
    cases j with
    | zero => omega
    | succ j => cases i with | zero => exact new j (by omega) | succ i => exact M.simple i j (by omega) (by omega)
  turn i hi := by cases i with | zero => exact t (by omega) | succ j => exact M.turn j (by omega)

/-- the hypotheses of a contact with the tip `T' = Z' + u c` of the right corner `Z' = p (A+1)` of the chain (`p o` the front): behind `T'` the plan `M` meets no node of the chain -/
structure TipContact {n₁ m : ℕ} (v : Walk n₁) (M : Walk m) (A o : ℕ) (g : ℤ) : Prop where
  corner : v.D (A + 1) = v.D A - 1
  on_chain : A + 2 ≤ o
  front : o < n₁
  pos : 0 < m
  base : ∀ i, i ≤ n₁ → advance g (v.p 0) ≤ advance g (v.p i)
  target : ∀ i, i ≤ n₁ → advance g (v.p i) ≤ advance g (v.p n₁)
  lastv : v.D (n₁ - 1) = g
  start : M.p 0 = v.p (A + 1) + u (v.D A)
  apart : ∀ i j, i ≤ o → j ≤ m → v.p i ≠ M.p j
  low : ∀ j, j ≤ m → advance g (v.p 0) ≤ advance g (M.p j)
  high : ∀ j, j ≤ m → advance g (M.p j) ≤ advance g (v.p n₁)
  ends : advance g (M.p m) = advance g (v.p n₁)
  lastM : M.D (m - 1) = g

namespace TipContact

variable {n₁ m A o : ℕ} {g : ℤ} {v : Walk n₁} {M : Walk m}

/-- **Behind the tip the counted direction is `c + x` with `-1 ≤ x ≤ 2`** (`x = -2` would lead to the next node of the chain). -/
theorem direction (h : TipContact v M A o g) : -1 ≤ M.D 0 - v.D A ∧ M.D 0 - v.D A ≤ 2 := by
  have h0 := h.on_chain
  have hf := h.front
  have hp := h.pos
  have h3 : (v.D A - M.D 0) % 6 ≠ 3 := by
    intro e
    have r := u_opp (P := v.p (A + 1)) (d := M.D 0) (d' := v.D A) (by omega)
    rw [← h.start, ← M.step 0 hp] at r
    exact h.apart (A + 1) 1 (by omega) hp r.symm
  obtain ⟨κ, k1, k2, k3⟩ := exists_count _ _ h3
  have c := counted_path v (M.cons (v.p (A + 1)) (v.D A + κ) (by rw [u_add _ _ k1]; exact h.start) (fun j hj => h.apart (A + 1) j (by omega) hj) (fun _ => by omega))
    (A := A) (by omega) (by omega) h.base h.target h.lastv rfl
    (by rintro i (_ | j) a1 a2 a3; · omega
        · exact h.apart i j (by omega) (by omega))
    (by rintro (_ | j) a1; · exact h.base (A + 1) (by omega)
        · exact h.low j (by omega))
    (by rintro (_ | j) a1; · exact h.target (A + 1) (by omega)
        · exact h.high j (by omega))
    h.ends (by obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
               exact h.lastM)
  change -2 ≤ v.D A + κ - v.D A ∧ v.D A + κ - v.D A ≤ 2 at c
  have : κ = 0 := by omega
  subst this
  refine ⟨?_, by omega⟩
  by_contra hx
  have e : M.D 0 = v.D A - 2 := by omega
  have s1 := M.step 0 hp
  have s2 := v.step (A + 1) (by omega)
  rw [h.corner] at s2
  rw [e, h.start] at s1
  refine h.apart (A + 1 + 1) 1 (by omega) hp ?_
  rw [s2]
  change _ = M.p (0 + 1)
  rw [s1]
  have q := KagomeFront.u_sum (v.D A)
  apply Prod.ext
  · change (v.p (A + 1)).1 + ux (v.D A - 1) = (v.p (A + 1)).1 + ux (v.D A) + ux (v.D A - 2); omega
  · change (v.p (A + 1)).2 + uy (v.D A - 1) = (v.p (A + 1)).2 + uy (v.D A) + uy (v.D A - 2); omega

/-- **Case (D).**  `M` = the edge from `T'` back to the corner `Z_N` of `N` (direction `d - 3`), then `N` behind `Z_N` (direction `d - 1`): `d - 3 = c + x` with `-1 ≤ x ≤ 1`. -/
theorem case_D (h : TipContact v M A o g) (hm : 2 ≤ m) (next : M.D 1 = M.D 0 + 2) : -1 ≤ M.D 0 - v.D A ∧ M.D 0 - v.D A ≤ 1 := by
  have h1 := h.direction
  have h0 := h.on_chain
  refine ⟨h1.1, ?_⟩
  by_contra hx
  have e : M.D 0 = v.D A + 2 := by omega
  have s1 := M.step 0 (by omega)
  have s2 := M.step 1 (by omega)
  rw [next, e] at s2
  rw [e, h.start] at s1
  refine h.apart (A + 1) 2 (by omega) hm ?_
  change _ = M.p (1 + 1)
  rw [s2]
  change _ = M.p (0 + 1) + _
  rw [s1]
  have a1 := KagomeFront.u_sum (v.D A + 2)
  have a2 := KagomeFront.u_sum (v.D A + 2 + 2 - 1)
  have a3 := ux_add_three (v.D A)
  have a4 := uy_add_three (v.D A)
  rw [show v.D A + 2 - 2 = v.D A by ring] at a1
  rw [show v.D A + 2 + 2 - 1 = v.D A + 3 by ring, show v.D A + 3 - 2 = v.D A + 1 by ring, show v.D A + 3 - 1 = v.D A + 2 by ring] at a2
  have a5 := KagomeFront.u_sum (v.D A + 2 + 2)
  rw [show v.D A + 2 + 2 - 2 = v.D A + 2 by ring, show v.D A + 2 + 2 - 1 = v.D A + 3 by ring] at a5
  apply Prod.ext
  · change (v.p (A + 1)).1 = (v.p (A + 1)).1 + ux (v.D A) + ux (v.D A + 2) + ux (v.D A + 2 + 2); omega
  · change (v.p (A + 1)).2 = (v.p (A + 1)).2 + uy (v.D A) + uy (v.D A + 2) + uy (v.D A + 2 + 2); omega

end TipContact

/-- **Case (B).**  The overshoot of `N` ends at the node `y = p (A+1)` of the chain; `M` = the edge from `y` to the corner `Z_N` (direction `d - 3`), then `N` (direction `d - 1`), without a
node of the chain behind `y`.  Then `d - 3 = c' + x` with `-2 ≤ x ≤ 1`: the value `2` of the paper is excluded.  (That `x ≤ 0` leaves only the tip is the side statement, not here.) -/
theorem case_B {n₁ m A o : ℕ} {g : ℤ} (v : Walk n₁) (M : Walk m) (hA : A + 1 ≤ o) (ho : o ≤ n₁) (hm : 2 ≤ m) (base : ∀ i, i ≤ n₁ → advance g (v.p 0) ≤ advance g (v.p i))
    (target : ∀ i, i ≤ n₁ → advance g (v.p i) ≤ advance g (v.p n₁)) (lastv : v.D (n₁ - 1) = g) (meet : M.p 0 = v.p (A + 1))
    (apart : ∀ i j, i ≤ o → 1 ≤ j → j ≤ m → v.p i ≠ M.p j) (low : ∀ j, j ≤ m → advance g (v.p 0) ≤ advance g (M.p j))
    (high : ∀ j, j ≤ m → advance g (M.p j) ≤ advance g (v.p n₁)) (ends : advance g (M.p m) = advance g (v.p n₁)) (lastM : M.D (m - 1) = g)
    (next : M.D 1 = M.D 0 + 2) : -2 ≤ M.D 0 - v.D A ∧ M.D 0 - v.D A ≤ 1 := by
  have h1 := counted_path v M (by omega) (by omega) base target lastv meet (fun i j a1 a2 a3 => apart i j (by omega) a2 a3) low high ends lastM
  refine ⟨h1.1, ?_⟩
  by_contra hx
  have e : M.D 0 = v.D A + 2 := by omega
  have s0 := v.step A (by omega)
  have s1 := M.step 0 (by omega)
  have s2 := M.step 1 (by omega)
  rw [next, e] at s2
  rw [e, meet, s0] at s1
  refine apart A 2 (by omega) (by omega) hm ?_
  change _ = M.p (1 + 1)
  rw [s2]
  change _ = M.p (0 + 1) + _
  rw [s1]
  have a3 := ux_add_three (v.D A)
  have a4 := uy_add_three (v.D A)
  have a5 := KagomeFront.u_sum (v.D A + 2 + 2)
  rw [show v.D A + 2 + 2 - 2 = v.D A + 2 by ring, show v.D A + 2 + 2 - 1 = v.D A + 3 by ring] at a5
  apply Prod.ext
  · change (v.p A).1 = (v.p A).1 + ux (v.D A) + ux (v.D A + 2) + ux (v.D A + 2 + 2); omega
  · change (v.p A).2 = (v.p A).2 + uy (v.D A) + uy (v.D A + 2) + uy (v.D A + 2 + 2); omega

/-- nodes of a straight piece -/
theorem Walk.straight {n : ℕ} (w : Walk n) {i q : ℕ} {e : ℤ} (hq : i + q ≤ n) (h : ∀ j, j < q → w.D (i + j) = e) : ∀ j, j ≤ q → w.p (i + j) = w.p i + ku j e := by
  intro j
  induction j with
  | zero => intro _; rw [ku_zero]; rfl
  | succ j ih =>
    intro hj
    rw [show i + (j + 1) = i + j + 1 by omega, w.step _ (by omega), ih (by omega), h j (by omega), ku_succ]

/-- **Case (C), `x = -1`.**  Behind `T'` the plan has `L` edges of direction `c - 1` and turns to the right.  The ray of the chain that leaves `Z'` has `q` edges.  Then `q ≤ L`; it does not end with a left corner; if it
ends with a right corner whose tip is not on `N`, then `q ≤ L - 1`. -/
theorem TipContact.parallel {n₁ m A o q L : ℕ} {g : ℤ} {v : Walk n₁} {M : Walk m} (h : TipContact v M A o g) (hL : L + 1 ≤ m) (ray : ∀ t, t < L → M.D t = v.D A - 1)
    (turn : M.D L = v.D A - 2) (hq : 1 ≤ q) (hqo : A + 1 + q ≤ o) (run : ∀ j, j < q → v.D (A + 1 + j) = v.D A - 1) :
    q ≤ L ∧ (A + 1 + q < o → v.D (A + 1 + q) ≠ v.D A ∧ v.D (A + 1 + q) ≠ v.D A + 1) ∧
      ((∀ t, t ≤ m → M.p t ≠ v.p (A + 1 + q) + u (v.D A - 1)) → q + 1 ≤ L) := by
  have hf := h.front
  have pv := v.straight (i := A + 1) (q := q) (by omega) run
  have pM := M.straight (i := 0) (q := L) (by omega) (fun j hj => by rw [show 0 + j = j by omega]; exact ray j hj)
  have a1 := KagomeFront.u_sum (v.D A)
  have a2 := KagomeFront.u_sum (v.D A + 1)
  rw [show v.D A + 1 - 2 = v.D A - 1 by ring, show v.D A + 1 - 1 = v.D A by ring] at a2
  have last : M.p (L + 1) = v.p (A + 1) + ku (L + 1) (v.D A - 1) := by
    have e := pM L le_rfl
    rw [show 0 + L = L by omega] at e
    rw [M.step L (by omega), turn, e, h.start]
    apply Prod.ext
    · change (v.p (A + 1)).1 + ux (v.D A) + (L : ℤ) * ux (v.D A - 1) + ux (v.D A - 2) = (v.p (A + 1)).1 + ((L + 1 : ℕ) : ℤ) * ux (v.D A - 1)
      push_cast; rw [← a1.1]; ring
    · change (v.p (A + 1)).2 + uy (v.D A) + (L : ℤ) * uy (v.D A - 1) + uy (v.D A - 2) = (v.p (A + 1)).2 + ((L + 1 : ℕ) : ℤ) * uy (v.D A - 1)
      push_cast; rw [← a1.2]; ring
  have hqL : q ≤ L := by
    by_contra hc
    exact h.apart (A + 1 + (L + 1)) (L + 1) (by omega) hL (by rw [pv _ (by omega), last])
  refine ⟨hqL, fun hlt => ⟨fun e => ?_, fun e => ?_⟩, fun tip => ?_⟩
  · have s := v.step (A + 1 + q) (by omega)
    rw [e, pv q le_rfl] at s
    have r := pM q hqL
    rw [h.start] at r
    refine h.apart (A + 1 + q + 1) (0 + q) (by omega) (by omega) ?_
    rw [s, r, add_right_comm]
  · have s := v.step (A + 1 + q) (by omega)
    rw [e, pv q le_rfl] at s
    have r := pM (q - 1) (by omega)
    rw [h.start] at r
    refine h.apart (A + 1 + q + 1) (0 + (q - 1)) (by omega) (by omega) ?_
    rw [s, r]
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [show q' + 1 - 1 = q' by omega]
    apply Prod.ext
    · change (v.p (A + 1)).1 + ((q' + 1 : ℕ) : ℤ) * ux (v.D A - 1) + ux (v.D A + 1) = (v.p (A + 1)).1 + ux (v.D A) + (q' : ℤ) * ux (v.D A - 1)
      push_cast; rw [← a2.1]; ring
    · change (v.p (A + 1)).2 + ((q' + 1 : ℕ) : ℤ) * uy (v.D A - 1) + uy (v.D A + 1) = (v.p (A + 1)).2 + uy (v.D A) + (q' : ℤ) * uy (v.D A - 1)
      push_cast; rw [← a2.2]; ring
  · by_contra hc
    have : q = L := by omega
    subst this
    refine tip (q + 1) hL ?_
    rw [last, pv q le_rfl, ku_succ]

/-! ## The identities between nodes, for all directions and lengths

Each line: the old plan and the new plan end their ray after next at the same node.  `Z` is the corner `Z'`, `T' = Z + u c`; in (B) `y` is the contact and `c` the direction in which the chain arrives. -/

theorem shifts (Z : ℤ × ℤ) (c : ℤ) (L M P : ℕ) :
    -- (C) x = 1: rays c+1, c with L, P edges from T'; new: L, P+1 from Z
    (Z + u c + ku L (c + 1) + ku P c = Z + ku L (c + 1) + ku (P + 1) c) ∧
    -- (C) x = 2: L+1, P from T'; new: L, P+1 from Z
    (Z + u c + ku (L + 1) (c + 2) + ku P (c + 1) = Z + ku L (c + 2) + ku (P + 1) (c + 1)) ∧
    -- (B) corner y + u (c+1), rays c+3, c+2 with M+1, P; new: from y + M u (c+3) with P+1 edges
    (Z + u (c + 1) + ku (M + 1) (c + 3) + ku P (c + 2) = Z + ku M (c + 3) + ku (P + 1) (c + 2)) ∧
    -- (D) x = -1: corner T' + u (c-1), rays c+1, c with M+1, P; new: M, P+2 from Z
    (Z + u c + u (c - 1) + ku (M + 1) (c + 1) + ku P c = Z + ku M (c + 1) + ku (P + 2) c) ∧
    -- (D) x = 0: corner T' + u c, rays c+2, c+1 with M+2, P; new: M, P+2 from Z
    (Z + u c + u c + ku (M + 2) (c + 2) + ku P (c + 1) = Z + ku M (c + 2) + ku (P + 2) (c + 1)) ∧
    -- (D) x = 1: corner T' + u (c+1), rays c+3, c+2 with M+2, P; new: from Z + M u (c+3) with P+1 edges
    (Z + u c + u (c + 1) + ku (M + 2) (c + 3) + ku P (c + 2) = Z + ku M (c + 3) + ku (P + 1) (c + 2)) ∧
    -- (C) x = -1, c_0 = c - 3: from P_0 = Z + u (c+1), rays c-1, c-2 with L+1, P; new: from P_0 + u c with L, P+1
    (Z + u (c + 1) + ku (L + 1) (c - 1) + ku P (c - 2) = Z + u (c + 1) + u c + ku L (c - 1) + ku (P + 1) (c - 2)) := by
  have a0 := u_sum c
  have a1 := u_sum (c + 1)
  have a2 := u_sum (c + 2)
  have a3 := u_sum (c + 3)
  rw [show c + 1 - 2 = c - 1 by ring, show c + 1 - 1 = c by ring] at a1
  rw [show c + 2 - 2 = c by ring, show c + 2 - 1 = c + 1 by ring] at a2
  rw [show c + 3 - 2 = c + 1 by ring, show c + 3 - 1 = c + 2 by ring] at a3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, u, ku] <;> push_cast
  · ring
  · ring
  · linear_combination a2.1
  · linear_combination a2.2
  · linear_combination a3.1
  · linear_combination a3.2
  · linear_combination a1.1
  · linear_combination a1.2
  · linear_combination 2 * a2.1
  · linear_combination 2 * a2.2
  · linear_combination a2.1 + 2 * a3.1
  · linear_combination a2.2 + 2 * a3.2
  · linear_combination -a0.1
  · linear_combination -a0.2

end KagomeFront
