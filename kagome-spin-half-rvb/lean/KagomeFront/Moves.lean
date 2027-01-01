/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Region
import KagomeFront.Contact

/-! # Lemma 7.3: one operation for all replacements

`Chain`: the path `Γ` with the front `o` and what is used of the chain.  `St`: a plan `w` that leaves the chain at its last node on it, the node number `y`, to the left; right corners only; up to the target line.
`beside`: the nodes at distance one on the left of a ray, `Z r = w.p (r+1) + u (d+2)`; a node of the chain there is OLDER than `y`, and the chain leaves it and arrives at it with known directions.
`shift`: the ray is moved by one line to the left and starts at the last node of the chain on this line.  The cases (A), (B), (D) and (C) with `x = 0, 1, 2` of Lemma 7.3 are all this operation, for original and for
replaced plans; no property (α), (β), (γ) is needed. -/

namespace KagomeFront

/-- the path `Γ`: base path up to `a`, chain up to the front `o`, old plan up to `n` -/
structure Chain {n : ℕ} (P : Walk n) (g : ℤ) (a o : ℕ) : Prop where
  a_pos : 1 ≤ a
  a_lt : a < o
  o_lt : o < n
  base : ∀ i, i ≤ n → advance g (P.p 0) ≤ advance g (P.p i)
  target : ∀ i, i ≤ n → advance g (P.p i) ≤ advance g (P.p n)
  /-- the base path is behind its end `p a` -/
  slit : ∀ i, i ≤ a → advance g (P.p i) ≤ advance g (P.p a)
  /-- the chain is eight steps before the target line -/
  far : ∀ i, i ≤ o → advance g (P.p i) + 8 ≤ advance g (P.p n)
  /-- the base path begins behind all nodes of the chain -/
  deep : ∀ i, a ≤ i → i ≤ n → advance g (P.p 0) + 1 ≤ advance g (P.p i)
  lastP : P.D (n - 1) = g
  /-- right corners of 60 degrees, left corners of 60 or 120 degrees -/
  turns : ∀ k, a ≤ k → k + 1 ≤ o → P.D (k + 1) = P.D k ∨ P.D (k + 1) = P.D k - 1 ∨ P.D (k + 1) = P.D k + 1 ∨ P.D (k + 1) = P.D k + 2

/-- a plan `w` that leaves the chain for good at the node number `y`, to the left -/
structure St {n : ℕ} (P : Walk n) (g : ℤ) (a o σ : ℕ) {m : ℕ} (w : Walk m) (y : ℕ) : Prop where
  a_lt : a < y
  y_le : y ≤ o
  lt : y < m
  same_p : ∀ i, i ≤ y → w.p i = P.p i
  same_D : ∀ i, i < y → w.D i = P.D i
  left : P.D y < w.D y
  off : ∀ i j, i ≤ o → y < j → j ≤ m → P.p i ≠ w.p j
  right : ∀ k, y ≤ k → k + 1 < m → w.D (k + 1) = w.D k ∨ w.D (k + 1) = w.D k - 1
  last : ∀ k, k + 1 = m → w.D k = g
  high : ∀ i, i < m → advance g (w.p i) < advance g (w.p m)
  goal : advance g (w.p m) = advance g (P.p n)
  /-- the plan is too short to reach the base path, by `σ` edges to spare -/
  short : (m : ℤ) - y + advance g (P.p a) + σ < advance g (P.p n)
  /-- the end on the target line is that of the old plan, or left of it -/
  side : advance (g + 2) (P.p n) ≤ advance (g + 2) (w.p m)

variable {n a o σ m y : ℕ} {P : Walk n} {g : ℤ} {w : Walk m}

theorem adv_two (g : ℤ) : adv g (ux (g + 2)) (uy (g + 2)) = -1 ∧ adv g (ux (g + 1)) (uy (g + 1)) = 0 := by
  constructor
  · rcases adv_cases g (ux (g + 2)) (uy (g + 2)) with k | k | k | k | k | k <;> rcases u_cases (g + 2) with h | h | h | h | h | h <;> omega
  · rcases adv_cases g (ux (g + 1)) (uy (g + 1)) with k | k | k | k | k | k <;> rcases u_cases (g + 1) with h | h | h | h | h | h <;> omega

theorem adv_side (g : ℤ) : 0 ≤ adv (g + 2) (ux (g + 1)) (uy (g + 1)) := by
  rcases adv_cases (g + 2) (ux (g + 1)) (uy (g + 1)) with k | k | k | k | k | k <;> rcases u_cases (g + 1) with h | h | h | h | h | h <;> omega

/-- one more edge beyond the target line -/
theorem extend (base : ∀ i, i ≤ n → advance g (P.p 0) ≤ advance g (P.p i)) (only : ∀ i, i < n → advance g (P.p i) < advance g (P.p n)) (last : ∀ k, k + 1 = n → P.D k = g) :
    ∃ Q : Walk (n + 1), (∀ i, i ≤ n → Q.p i = P.p i) ∧ (∀ i, i < n → Q.D i = P.D i) ∧ Q.D n = g ∧ (∀ i, i ≤ n + 1 → advance g (Q.p 0) ≤ advance g (Q.p i)) ∧
      ∀ i, i ≤ n + 1 → advance g (Q.p i) ≤ advance g (Q.p (n + 1)) := by
  have top : advance g (P.p n + u g) = advance g (P.p n) + 1 := by rw [advance_add]; change _ + adv g (ux g) (uy g) = _; rw [adv_u_self g g rfl]
  have le : ∀ i, i ≤ n → advance g (P.p i) ≤ advance g (P.p n) := fun i hi => by
    rcases Nat.lt_or_ge i n with h | h
    · exact (only i h).le
    · rw [show i = n by omega]
  have new : ∀ i, i ≤ n → P.p i ≠ P.p n + u g := fun i hi h => by have := le i hi; rw [h, top] at this; omega
  have tt : ∀ i, i + 1 = n → -2 ≤ g - P.D i ∧ g - P.D i ≤ 2 := fun i hi => by rw [last i hi]; omega
  have pe : ∀ i, i ≤ n → (P.grow (P.p n + u g) g rfl new tt).p i = P.p i := fun i hi => P.grow_p _ _ _ _ _ hi
  have pn : (P.grow (P.p n + u g) g rfl new tt).p (n + 1) = P.p n + u g := P.grow_end _ _ _ _ _
  refine ⟨P.grow (P.p n + u g) g rfl new tt, pe, fun i hi => P.grow_D _ _ _ _ _ hi, P.grow_last _ _ _ _ _, fun i hi => ?_, fun i hi => ?_⟩
  · rw [pe 0 (by omega)]
    rcases Nat.lt_or_ge n i with h | h
    · rw [show i = n + 1 by omega, pn, top]; have := base n le_rfl; omega
    · rw [pe i h]; exact base i h
  · rw [pn, top]
    rcases Nat.lt_or_ge n i with h | h
    · rw [show i = n + 1 by omega, pn, top]
    · rw [pe i h]; have := le i h; omega

theorem advance_u (g e : ℤ) (q : ℤ × ℤ) : advance g (q + u e) = advance g q + adv g (ux e) (uy e) := advance_add g q (u e)

/-- three neighbours in a row -/
theorem u_mid (q : ℤ × ℤ) (d : ℤ) : q + u d + u (d + 2) = q + u (d + 1) ∧ q + u (d + 2) + u d = q + u (d + 1) := by
  have h := u_sum (d + 2)
  rw [show d + 2 - 2 = d by ring, show d + 2 - 1 = d + 1 by ring] at h
  constructor <;> apply Prod.ext
  · change q.1 + ux d + ux (d + 2) = q.1 + ux (d + 1); omega
  · change q.2 + uy d + uy (d + 2) = q.2 + uy (d + 1); omega
  · change q.1 + ux (d + 2) + ux d = q.1 + ux (d + 1); omega
  · change q.2 + uy (d + 2) + uy d = q.2 + uy (d + 1); omega

namespace St

variable (C : Chain P g a o) (S : St P g a o σ w y)
include C S

theorem p0 : w.p 0 = P.p 0 := S.same_p 0 (by omega)

theorem target : ∀ i, i ≤ m → advance g (w.p i) ≤ advance g (w.p m) := fun i hi => by
  rcases Nat.lt_or_ge i m with h | h
  · exact (S.high i h).le
  · rw [show i = m by omega]

/-- every node of the plan is in front of the base path -/
theorem ahead {i : ℕ} (h1 : y ≤ i) (h2 : i ≤ m) : advance g (P.p a) + (i - y) < advance g (w.p i) := by
  have l := (w.lip g i (m - i) (by omega)).2
  rw [show i + (m - i) = m by omega, S.goal] at l
  have s := S.short
  push_cast [Nat.cast_sub h2] at l
  linarith

theorem base : ∀ i, i ≤ m → advance g (w.p 0) ≤ advance g (w.p i) := fun i hi => by
  rw [S.p0 C]
  rcases Nat.lt_or_ge y i with h | h
  · have := S.ahead C h.le hi; have := C.slit 0 (by omega); omega
  · rw [S.same_p i h]; exact C.base i (by have := S.y_le; have := C.o_lt; omega)

/-- the directions of the plan fall -/
theorem anti {j k : ℕ} (h1 : y ≤ j) (h2 : j ≤ k) (h3 : k < m) : w.D k ≤ w.D j := by
  induction k, h2 using Nat.le_induction with
  | base => exact le_rfl
  | succ k h2 ih => have := ih (by omega); rcases S.right k (by omega) h3 with h | h <;> omega

theorem ge_g {j : ℕ} (h1 : y ≤ j) (h2 : j < m) : g ≤ w.D j := by
  have := S.anti C h1 (show j ≤ m - 1 by omega) (by omega)
  rwa [S.last (m - 1) (by omega)] at this

/-- **Lemma 8.1 for the plan**: up to its last corner no node is nearer to the target line than all nodes of the chain -/
theorem behind {j : ℕ} (h1 : y ≤ j) (h2 : j < m) (h3 : w.D j ≠ g) : advance g (w.p (j + 1)) + 8 ≤ advance g (w.p m) := by
  obtain ⟨z, c, e⟩ := w.last_corner S.lt S.right S.last (S.target C)
  obtain ⟨k, -, -⟩ := c.growing_front S.a_lt.le (by rw [e]; exact S.base C) (by
    rw [e]; intro i hi; rw [S.same_p i (by have := S.a_lt; omega), S.same_p a (by have := S.a_lt; omega)]; exact C.slit i hi)
  rw [e] at k
  have jz : j < z := by
    by_contra hh
    have := c.lastRay j (by omega) h2
    rw [e] at this; exact h3 this
  obtain ⟨i, i1, i2, i3⟩ := k (j + 1) (by omega) (by omega)
  rw [S.same_p i i2] at i3
  have := C.far i (by have := S.y_le; omega)
  rw [S.goal]; omega

/-- the chain behind `y` is on the right side of the plan -/
theorem young {k : ℕ} (h1 : y < k) (h2 : k ≤ o) : OnRight w g y (P.p k) := by
  have ho := C.o_lt
  refine ⟨k, P.take k (by omega), ⟨h1, fun i hi => (S.same_p i hi).symm, fun i hi => (S.same_D i hi).symm, S.left, rfl, fun i i1 i2 j hj => ?_, fun i hi => ?_, fun i hi => ?_⟩⟩
  · rcases Nat.lt_or_ge y j with h | h
    · exact (S.off i j (by omega) h hj).symm
    · rw [S.same_p j h]; exact P.simple j i (by omega) (by omega)
  · rw [S.p0 C]; exact C.base i (by omega)
  · rw [S.goal]; exact C.target i (by omega)

/-- **A node of the chain beside the plan, on its left, is older than `y`**; the numbers of its directions. -/
theorem beside {d : ℤ} {r k : ℕ} (h1 : y ≤ r) (h2 : r < m) (hd : w.D r = d ∨ w.D r = d + 1) (hd' : ∀ h : r + 1 < m, w.D (r + 1) = d ∨ w.D (r + 1) = d - 1) (hk : k ≤ o)
    (e : P.p k = w.p (r + 1) + u (d + 2)) : a < k ∧ k < y ∧ r + 1 < m ∧ P.D k < d - 1 ∧ d - 3 ≤ P.D (k - 1) ∧ P.D (k - 1) ≤ d + 1 := by
  have hr : r + 1 < m := by
    by_contra hh
    obtain rfl : m = r + 1 := by omega
    have l := S.last r rfl
    have f := C.far k hk
    have a1 := (adv_two g).1
    have g1 := S.goal
    rcases hd with hd | hd
    · rw [e, advance_u, show d = g by omega, a1] at f; omega
    · rw [e, advance_u, show d + 2 = g + 1 by omega, (adv_two g).2] at f; omega
  have hd' := hd' hr
  have ak : a < k := by
    by_contra hh
    have s := C.slit k (by omega)
    have b := S.ahead C (show y ≤ r + 1 by omega) hr.le
    have b1 := adv_ge g (d + 2)
    rw [e, advance_u] at s
    push_cast at b; omega
  have ky : k ≤ y := by
    by_contra hh
    exact (S.young C (by omega) hk).barrier (by have := S.a_lt; have := C.a_pos; omega) (S.base C) (S.target C) (j := r) h1 hr e (by omega) (by omega)
  have e' : w.p k = w.p (r + 1) + u (d + 2) := by rw [S.same_p k ky]; exact e
  have kr : k < r ∨ (k = y ∧ r = y) := by omega
  rcases kr with kr | ⟨rfl, rfl⟩
  · obtain ⟨c1, c2, c3⟩ := older (S.base C) (S.target C) (by omega) kr hr e' (by omega) (by omega)
    have ky' : k ≠ y := by
      rintro rfl
      have := S.anti C le_rfl h1 h2
      omega
    rw [S.same_D k (by omega)] at c1
    rw [S.same_D (k - 1) (by omega)] at c2 c3
    exact ⟨ak, by omega, hr, by omega, by omega, by omega⟩
  · exfalso
    rw [w.step r (by omega)] at e'
    have h1 : ux (w.D r) + ux (d + 2) = 0 := by
      have := congrArg Prod.fst e'; change (w.p r).1 = (w.p r).1 + ux (w.D r) + ux (d + 2) at this; omega
    have h2 : uy (w.D r) + uy (d + 2) = 0 := by
      have := congrArg Prod.snd e'; change (w.p r).2 = (w.p r).2 + uy (w.D r) + uy (d + 2) at this; omega
    rcases u_cases (w.D r) with q | q | q | q | q | q <;> rcases u_cases (d + 2) with q' | q' | q' | q' | q' | q' <;> omega

/-- the nodes beside a ray are not on the plan behind `y` -/
theorem beside_off {d : ℤ} {r t : ℕ} (h1 : y ≤ r) (h2 : r < m) (hd : w.D r = d ∨ w.D r = d + 1) (hd' : ∀ h : r + 1 < m, w.D (r + 1) = d ∨ w.D (r + 1) = d - 1)
    (ht : y ≤ t) (ht' : t ≤ m) : w.p t ≠ w.p (r + 1) + u (d + 2) := by
  intro e
  rcases Nat.lt_trichotomy t (r + 1) with h | h | h
  · rcases Nat.lt_or_ge t r with h' | h'
    · obtain ⟨Q, q1, q2, q3, q4, q5⟩ := extend (S.base C) S.high S.last
      have lo : Q.D (r + 1) + 1 ≤ d + 2 := by
        rcases Nat.lt_or_ge (r + 1) m with hr | hr
        · rw [q2 _ hr]; have := hd' hr; omega
        · rw [show r + 1 = m by omega, q3]; have := S.last r (by omega); omega
      obtain ⟨c1, -, -⟩ := older q4 q5 (i := t) (j := r) (by have := S.a_lt; omega) h' (by omega) (by rw [q1 t (by omega), q1 (r + 1) (by omega)]; exact e) lo (by rw [q2 r h2]; omega)
      rw [q2 t (by omega)] at c1
      have := S.anti C ht h'.le h2
      omega
    · obtain rfl : t = r := by omega
      rw [w.step t (by omega)] at e
      have h1 : ux (w.D t) + ux (d + 2) = 0 := by
        have := congrArg Prod.fst e; change (w.p t).1 = (w.p t).1 + ux (w.D t) + ux (d + 2) at this; omega
      have h2 : uy (w.D t) + uy (d + 2) = 0 := by
        have := congrArg Prod.snd e; change (w.p t).2 = (w.p t).2 + uy (w.D t) + uy (d + 2) at this; omega
      rcases u_cases (w.D t) with q | q | q | q | q | q <;> rcases u_cases (d + 2) with q' | q' | q' | q' | q' | q' <;> omega
  · rw [h] at e; exact lift_ne _ e
  · exact not_later' (S.base C) (S.high) S.last (j := r) h ht' (fun k a1 a2 => S.right k (by omega) a2) (S.right r h1 (by omega)) e
      (by rcases hd' (by omega) with q | q <;> omega) (by omega)

end St

/-! ## New plans -/

/-- the path `P` up to the node number `y'`, then the nodes `q 1, q 2, ...` -/
def graft (P : Walk n) (y' l : ℕ) (q : ℕ → ℤ × ℤ) (E : ℕ → ℤ) (h1 : 1 ≤ y') (h2 : y' ≤ n) (q0 : q 0 = P.p y') (step : ∀ r, r < l → q (r + 1) = q r + u (E r))
    (inj : ∀ r s, 1 ≤ r → r < s → s ≤ l → q r ≠ q s) (off : ∀ i r, i ≤ y' → 1 ≤ r → r ≤ l → P.p i ≠ q r) (t0 : -2 ≤ E 0 - P.D (y' - 1) ∧ E 0 - P.D (y' - 1) ≤ 2)
    (right : ∀ r, r + 1 < l → E (r + 1) = E r ∨ E (r + 1) = E r - 1) : Walk (y' + l) where
  p i := if i < y' then P.p i else q (i - y')
  D i := if i < y' then P.D i else E (i - y')
  step i hi := by
    change (if i + 1 < y' then P.p (i + 1) else q (i + 1 - y')) = (if i < y' then P.p i else q (i - y')) + u (if i < y' then P.D i else E (i - y'))
    rcases Nat.lt_trichotomy (i + 1) y' with h | h | h
    · rw [if_pos h, if_pos (by omega), if_pos (by omega)]; exact P.step i (by omega)
    · rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), show i + 1 - y' = 0 by omega, q0, ← h]; exact P.step i (by omega)
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show i + 1 - y' = i - y' + 1 by omega]; exact step _ (by omega)
  simple i j hij hj := by
    change (if i < y' then P.p i else q (i - y')) ≠ (if j < y' then P.p j else q (j - y'))
    rcases Nat.lt_or_ge j y' with h | h
    · rw [if_pos (by omega), if_pos h]; exact P.simple i j hij (by omega)
    · rw [if_neg (by omega : ¬ j < y')]
      rcases Nat.eq_or_lt_of_le h with h' | h'
      · rw [if_pos (by omega), show j - y' = 0 by omega, q0]; exact P.simple i y' (by omega) h2
      · rcases Nat.lt_or_ge i y' with h'' | h''
        · rw [if_pos h'']; exact off i _ (by omega) (by omega) (by omega)
        · rw [if_neg (by omega)]
          rcases Nat.eq_or_lt_of_le h'' with e | e
          · rw [show i - y' = 0 by omega, q0]; exact off y' _ le_rfl (by omega) (by omega)
          · exact inj _ _ (by omega) (by omega) (by omega)
  turn i hi := by
    change -2 ≤ (if i + 1 < y' then P.D (i + 1) else E (i + 1 - y')) - (if i < y' then P.D i else E (i - y')) ∧ (if i + 1 < y' then P.D (i + 1) else E (i + 1 - y')) - (if i < y' then P.D i else E (i - y')) ≤ 2
    rcases Nat.lt_trichotomy (i + 1) y' with h | h | h
    · rw [if_pos h, if_pos (by omega)]; exact P.turn i (by omega)
    · rw [if_neg (by omega), if_pos (by omega), show i + 1 - y' = 0 by omega, show i = y' - 1 by omega]; exact t0
    · rw [if_neg (by omega), if_neg (by omega), show i + 1 - y' = i - y' + 1 by omega]
      rcases right (i - y') (by omega) with r | r <;> omega

/-- the constructor for plans -/
theorem St.make (C : Chain P g a o) {y' l : ℕ} (h1 : a < y') (h2 : y' ≤ o) (hl : 1 ≤ l) (q : ℕ → ℤ × ℤ) (E : ℕ → ℤ) (q0 : q 0 = P.p y') (step : ∀ r, r < l → q (r + 1) = q r + u (E r))
    (inj : ∀ r s, 1 ≤ r → r < s → s ≤ l → q r ≠ q s) (off : ∀ i r, i ≤ o → 1 ≤ r → r ≤ l → P.p i ≠ q r) (t0 : -2 ≤ E 0 - P.D (y' - 1) ∧ E 0 - P.D (y' - 1) ≤ 2) (left : P.D y' < E 0)
    (right : ∀ r, r + 1 < l → E (r + 1) = E r ∨ E (r + 1) = E r - 1) (last : ∀ r, r + 1 = l → E r = g) (high : ∀ r, r < l → advance g (q r) < advance g (P.p n)) (goal : advance g (q l) = advance g (P.p n))
    (short : (l : ℤ) + advance g (P.p a) + σ < advance g (P.p n)) (side : advance (g + 2) (P.p n) ≤ advance (g + 2) (q l)) :
    ∃ w : Walk (y' + l), St P g a o σ w y' ∧ (∀ r, r ≤ l → w.p (y' + r) = q r) ∧ ∀ r, r < l → w.D (y' + r) = E r := by
  have ho := C.o_lt
  have p1 : ∀ r, (graft P y' l q E (by omega) (by omega) q0 step inj (fun i r a1 a2 a3 => off i r (by omega) a2 a3) t0 right).p (y' + r) = q r := fun r => by
    change (if y' + r < y' then _ else q (y' + r - y')) = _
    rw [if_neg (by omega), show y' + r - y' = r by omega]
  have d1 : ∀ r, (graft P y' l q E (by omega) (by omega) q0 step inj (fun i r a1 a2 a3 => off i r (by omega) a2 a3) t0 right).D (y' + r) = E r := fun r => by
    change (if y' + r < y' then _ else E (y' + r - y')) = _
    rw [if_neg (by omega), show y' + r - y' = r by omega]
  have p2 : ∀ i, i ≤ y' → (graft P y' l q E (by omega) (by omega) q0 step inj (fun i r a1 a2 a3 => off i r (by omega) a2 a3) t0 right).p i = P.p i := fun i hi => by
    rcases Nat.eq_or_lt_of_le hi with e | e
    · subst e; have := p1 0; rw [Nat.add_zero] at this; rw [this, q0]
    · exact if_pos e
  refine ⟨graft P y' l q E (by omega) (by omega) q0 step inj (fun i r a1 a2 a3 => off i r (by omega) a2 a3) t0 right, ⟨h1, h2, by omega, p2, fun i hi => if_pos hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun r _ => p1 r, fun r _ => d1 r⟩
  · have := d1 0; rw [Nat.add_zero] at this; rw [this]; exact left
  · intro i j a1 a2 a3
    obtain ⟨r, rfl⟩ : ∃ r, j = y' + r := ⟨j - y', by omega⟩
    rw [p1]; exact off i r a1 (by omega) (by omega)
  · intro k a1 a2
    obtain ⟨r, rfl⟩ : ∃ r, k = y' + r := ⟨k - y', by omega⟩
    rw [show y' + r + 1 = y' + (r + 1) by omega, d1, d1]; exact right r (by omega)
  · intro k a1
    obtain ⟨r, rfl⟩ : ∃ r, k = y' + r := ⟨k - y', by omega⟩
    rw [d1]; exact last r (by omega)
  · intro i hi
    rw [p1, goal]
    rcases Nat.lt_or_ge i y' with h | h
    · rw [p2 i h.le]; have := C.far i (by omega); omega
    · obtain ⟨r, rfl⟩ : ∃ r, i = y' + r := ⟨i - y', by omega⟩
      rw [p1]; exact high r (by omega)
  · rw [p1, goal]
  · push_cast; linarith
  · rw [p1]; exact side

/-- the ray of direction `d` behind the node number `t₀` (which is on it or is its first corner), up to its corner `j₁`, or up to the target line -/
structure Ray (g : ℤ) {m : ℕ} (w : Walk m) (y t₀ j₁ : ℕ) (d : ℤ) : Prop where
  start : y ≤ t₀
  lt : t₀ < j₁
  le : j₁ ≤ m
  first : w.D t₀ = d ∨ w.D t₀ = d + 1
  dir : ∀ r, t₀ < r → r < j₁ → w.D r = d
  corner : (j₁ < m ∧ w.D j₁ = d - 1) ∨ (j₁ = m ∧ d = g)

namespace Ray

variable {t₀ j₁ : ℕ} {d : ℤ} (R : Ray g w y t₀ j₁ d)
include R

theorem at_ {r : ℕ} (h1 : t₀ ≤ r) (h2 : r < j₁) : w.D r = d ∨ w.D r = d + 1 := by
  rcases Nat.eq_or_lt_of_le h1 with e | e
  · rw [← e]; exact R.first
  · exact Or.inl (R.dir r e h2)

theorem next {r : ℕ} (h1 : t₀ ≤ r) (h2 : r < j₁) (h : r + 1 < m) : w.D (r + 1) = d ∨ w.D (r + 1) = d - 1 := by
  rcases Nat.lt_or_ge (r + 1) j₁ with e | e
  · exact Or.inl (R.dir _ (by omega) e)
  · rw [show r + 1 = j₁ by omega]
    rcases R.corner with ⟨_, c⟩ | ⟨c, _⟩
    · exact Or.inr c
    · omega

variable (C : Chain P g a o) (S : St P g a o σ w y)
include C S

/-- the nodes beside the ray lie before the target line -/
theorem high {r : ℕ} (h1 : t₀ ≤ r) (h2 : r < j₁) : advance g (w.p (r + 1) + u (d + 2)) < advance g (P.p n) := by
  have hj := R.le
  have h0 := R.start
  rw [advance_u, ← S.goal]
  by_cases h : w.D r = g
  · have dg : d = g := by
      rcases R.at_ h1 h2 with e | e
      · omega
      · rcases R.corner with ⟨c1, c2⟩ | ⟨c1, c2⟩
        · have := S.ge_g C (show y ≤ j₁ by omega) c1; omega
        · exact c2
    have := S.target C (r + 1) (by omega)
    rw [dg, (adv_two g).1]; omega
  · have := S.behind C (show y ≤ r by omega) (by omega) h
    have := adv_le_one g (d + 2)
    omega

/-- **The operation.**  If a node of the chain lies beside the ray, the ray is moved by one line to the left and starts at the last such node `p y'`, which is older than `y`.  `i`: number of the edge of `w` beside it. -/
theorem shift (hit : ∃ r, t₀ ≤ r ∧ r < j₁ ∧ ∃ k, k ≤ o ∧ P.p k = w.p (r + 1) + u (d + 2)) :
    ∃ i y', t₀ ≤ i ∧ i < j₁ ∧ i + 1 < m ∧ y' < y ∧ P.p y' = w.p (i + 1) + u (d + 2) ∧ (∀ r, i < r → r < j₁ → ∀ k, k ≤ o → P.p k ≠ w.p (r + 1) + u (d + 2)) ∧ ∃ w' : Walk (y' + (m - i)), St P g a o σ w' y' ∧
      (∀ r, r ≤ m - i → w'.p (y' + r) = if i + r < j₁ then w.p (i + r + 1) + u (d + 2) else if j₁ < m then w.p (i + r) else w.p m + u (g + 1)) ∧
      (∀ r, r < m - i → w'.D (y' + r) = if i + r + 1 < j₁ then d else if i + r + 1 = j₁ then (if j₁ < m then d - 1 else g) else w.D (i + r)) ∧
      (P.D (y' - 1) < w'.D y' ∨ (i + 1 = j₁ ∧ j₁ < m ∧ P.D y' = P.D (y' - 1) - 1 ∧ w.p j₁ = P.p y' + u (P.D (y' - 1)) ∧ P.D (y' - 1) = d - 1)) := by
  classical
  have hs := R.start
  have hj := R.le
  have hR := R.lt
  -- the last node of the chain beside the ray
  obtain ⟨i, i1, i2, ⟨y', yo, ey⟩, imax⟩ : ∃ i, t₀ ≤ i ∧ i < j₁ ∧ (∃ k, k ≤ o ∧ P.p k = w.p (i + 1) + u (d + 2)) ∧ ∀ r, i < r → r < j₁ → ¬ ∃ k, k ≤ o ∧ P.p k = w.p (r + 1) + u (d + 2) := by
    obtain ⟨r, r1, r2, r3⟩ := hit
    let Z : ℕ → Prop := fun r => t₀ ≤ r ∧ ∃ k, k ≤ o ∧ P.p k = w.p (r + 1) + u (d + 2)
    have z := Nat.findGreatest_spec (P := Z) (show r ≤ j₁ - 1 by omega) ⟨r1, r3⟩
    have b := Nat.findGreatest_le (P := Z) (j₁ - 1)
    refine ⟨Nat.findGreatest Z (j₁ - 1), z.1, by omega, z.2, fun s s1 s2 s3 => ?_⟩
    exact Nat.findGreatest_is_greatest (P := Z) s1 (by omega) ⟨by have := z.1; omega, s3⟩
  have imax' : ∀ r, i < r → r < j₁ → ∀ k, k ≤ o → P.p k ≠ w.p (r + 1) + u (d + 2) := fun r a1 a2 k a3 a4 => imax r a1 a2 ⟨k, a3, a4⟩
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := S.beside C (show y ≤ i by omega) (by omega) (R.at_ i1 i2) (R.next i1 i2) yo ey
  have tn := C.turns (y' - 1) (by omega) (by omega)
  rw [show y' - 1 + 1 = y' by omega] at tn
  have c1 : P.D (y' - 1) ≤ d - 1 := by omega
  have on := C.o_lt
  let q : ℕ → ℤ × ℤ := fun r => if i + r < j₁ then w.p (i + r + 1) + u (d + 2) else if j₁ < m then w.p (i + r) else w.p m + u (g + 1)
  let E : ℕ → ℤ := fun r => if i + r + 1 < j₁ then d else if i + r + 1 = j₁ then (if j₁ < m then d - 1 else g) else w.D (i + r)
  have qa : ∀ r, i + r < j₁ → q r = w.p (i + r + 1) + u (d + 2) := fun r h => if_pos h
  have qb : ∀ r, j₁ ≤ i + r → j₁ < m → q r = w.p (i + r) := fun r h h' => by
    change (if i + r < j₁ then _ else if j₁ < m then _ else _) = _; rw [if_neg (by omega), if_pos h']
  have qc : ∀ r, j₁ ≤ i + r → j₁ = m → q r = w.p m + u (g + 1) := fun r h h' => by
    change (if i + r < j₁ then _ else if j₁ < m then _ else _) = _; rw [if_neg (by omega), if_neg (by omega)]
  have Ea : ∀ r, i + r + 1 < j₁ → E r = d := fun r h => if_pos h
  have Eb : ∀ r, i + r + 1 = j₁ → j₁ < m → E r = d - 1 := fun r h h' => by
    change (if i + r + 1 < j₁ then _ else if i + r + 1 = j₁ then (if j₁ < m then _ else _) else _) = _; rw [if_neg (by omega), if_pos h, if_pos h']
  have Ec : ∀ r, i + r + 1 = j₁ → j₁ = m → E r = g := fun r h h' => by
    change (if i + r + 1 < j₁ then _ else if i + r + 1 = j₁ then (if j₁ < m then _ else _) else _) = _; rw [if_neg (by omega), if_pos h, if_neg (by omega)]
  have Ed : ∀ r, j₁ ≤ i + r → E r = w.D (i + r) := fun r h => by
    change (if i + r + 1 < j₁ then _ else if i + r + 1 = j₁ then (if j₁ < m then _ else _) else _) = _; rw [if_neg (by omega), if_neg (by omega)]
  have E0 : (i + 1 < j₁ ∧ E 0 = d ∧ d - 2 ≤ P.D (y' - 1)) ∨ (i + 1 = j₁ ∧ j₁ < m ∧ E 0 = d - 1) := by
    rcases Nat.lt_or_ge (i + 1) j₁ with h | h
    · refine Or.inl ⟨h, Ea 0 (by omega), ?_⟩
      by_contra hh
      have e : P.D (y' - 1) = d - 3 := by omega
      have s := P.step (y' - 1) (by omega)
      rw [show y' - 1 + 1 = y' by omega, e, ey] at s
      refine imax' (i + 1) (by omega) h (y' - 1) (by omega) ?_
      have s2 := w.step (i + 1) (by omega)
      rw [R.dir (i + 1) (by omega) h] at s2
      rw [s2]
      have e3 := ux_add_three (d - 3); have e4 := uy_add_three (d - 3)
      rw [show d - 3 + 3 = d by ring] at e3 e4
      apply Prod.ext
      · have := congrArg Prod.fst s; change (w.p (i + 1)).1 + ux (d + 2) = (P.p (y' - 1)).1 + ux (d - 3) at this
        change (P.p (y' - 1)).1 = (w.p (i + 1)).1 + ux d + ux (d + 2); omega
      · have := congrArg Prod.snd s; change (w.p (i + 1)).2 + uy (d + 2) = (P.p (y' - 1)).2 + uy (d - 3) at this
        change (P.p (y' - 1)).2 = (w.p (i + 1)).2 + uy d + uy (d + 2); omega
    · exact Or.inr ⟨by omega, by omega, Eb 0 (by omega) (by omega)⟩
  have top1 : advance g (w.p m + u (g + 1)) = advance g (P.p n) := by rw [advance_u, (adv_two g).2, S.goal]; ring
  obtain ⟨w', S', p', D'⟩ := St.make (σ := σ) C (y' := y') (l := m - i) b1 yo (by omega) q E (by rw [qa 0 (by omega)]; exact ey.symm)
    (by -- steps
      intro r hr
      rcases Nat.lt_trichotomy (i + r + 1) j₁ with h | h | h
      · rw [qa r (by omega), qa (r + 1) (by omega), Ea r h, show i + (r + 1) + 1 = i + r + 1 + 1 by omega, w.step _ (by omega), R.dir _ (by omega) h, add_right_comm]
      · rcases Nat.lt_or_ge j₁ m with h' | h'
        · rw [qa r (by omega), qb (r + 1) (by omega) h', Eb r h h', show i + (r + 1) = i + r + 1 by omega]
          exact (u_opp (by omega)).symm
        · have dg : d = g := by rcases R.corner with ⟨c, _⟩ | ⟨_, c⟩ <;> omega
          rw [qa r (by omega), qc (r + 1) (by omega) (by omega), Ec r h (by omega), h, show j₁ = m by omega, dg]
          exact (u_mid _ g).2.symm
      · rw [qb r (by omega) (by omega), qb (r + 1) (by omega) (by omega), Ed r (by omega)]
        exact w.step (i + r) (by omega))
    (by -- different nodes
      intro r s r1 rs sl
      rcases Nat.lt_or_ge (i + s) j₁ with h | h
      · rw [qa r (by omega), qa s h]
        intro e; exact w.simple (i + r + 1) (i + s + 1) (by omega) (by omega) (add_right_cancel e)
      · rcases Nat.lt_or_ge j₁ m with h' | h'
        · rw [qb s h h']
          rcases Nat.lt_or_ge (i + r) j₁ with h2 | h2
          · rw [qa r h2]
            exact (S.beside_off C (by omega) (by omega) (R.at_ (by omega) h2) (R.next (by omega) h2) (by omega) (by omega)).symm
          · rw [qb r h2 h']; exact w.simple _ _ (by omega) (by omega)
        · rw [qc s h (by omega), qa r (by omega)]
          intro e
          have := R.high C S (r := i + r) (by omega) (by omega)
          rw [e, top1] at this; omega)
    (by -- not on the chain
      intro k r hk r1 rl
      rcases Nat.lt_or_ge (i + r) j₁ with h | h
      · rw [qa r h]; exact imax' (i + r) (by omega) h k hk
      · rcases Nat.lt_or_ge j₁ m with h' | h'
        · rw [qb r h h']; exact S.off k _ hk (by omega) (by omega)
        · rw [qc r h (by omega)]
          intro e
          have := C.far k hk
          rw [e, top1] at this; omega)
    (by rcases E0 with ⟨-, e, e'⟩ | ⟨-, -, e⟩ <;> rw [e] <;> omega) (by rcases E0 with ⟨-, e, e'⟩ | ⟨-, -, e⟩ <;> rw [e] <;> omega)
    (by -- right corners
      intro r hr
      rcases Nat.lt_trichotomy (i + r + 1) j₁ with h | h | h
      · rw [Ea r h]
        rcases Nat.lt_or_ge (i + r + 2) j₁ with h' | h'
        · rw [Ea (r + 1) (by omega)]; exact Or.inl rfl
        · rcases R.corner with ⟨c, _⟩ | ⟨c, c'⟩
          · rw [Eb (r + 1) (by omega) c]; exact Or.inr rfl
          · rw [Ec (r + 1) (by omega) c]; exact Or.inl c'.symm
      · rcases R.corner with ⟨c, c'⟩ | ⟨c, _⟩
        · rw [Eb r h c, Ed (r + 1) (by omega), show i + (r + 1) = j₁ by omega, c']; exact Or.inl rfl
        · omega
      · rw [Ed r (by omega), Ed (r + 1) (by omega)]; exact S.right (i + r) (by omega) (by omega))
    (by
      intro r hr
      rcases R.corner with ⟨c, _⟩ | ⟨c, _⟩
      · rw [Ed r (by omega)]; exact S.last _ (by omega)
      · exact Ec r (by omega) c)
    (by
      intro r hr
      rcases Nat.lt_or_ge (i + r) j₁ with h | h
      · rw [qa r h]; exact R.high C S (by omega) h
      · rw [qb r h (by omega), ← S.goal]; exact S.high _ (by omega))
    (by
      rcases R.corner with ⟨c, _⟩ | ⟨c, _⟩
      · rw [qb _ (by omega) c, show i + (m - i) = m by omega]; exact S.goal
      · rw [qc _ (by omega) c]; exact top1)
    (by have := S.short; push_cast [Nat.cast_sub (show i ≤ m by omega)]; have yi : (y : ℤ) ≤ i := (by exact_mod_cast (by omega : y ≤ i)); linarith)
    (by
      rcases R.corner with ⟨c, _⟩ | ⟨c, _⟩
      · rw [qb _ (by omega) c, show i + (m - i) = m by omega]; exact S.side
      · rw [qc _ (by omega) c, advance_u]; have := adv_side g; have := S.side; omega)
  refine ⟨i, y', i1, i2, b3, b2, ey, imax', w', S', p', D', ?_⟩
  have := D' 0 (by omega)
  rw [Nat.add_zero] at this
  rw [this]
  change P.D (y' - 1) < E 0 ∨ _
  rcases E0 with ⟨-, e, e'⟩ | ⟨e1, e2, e⟩ <;> rw [e]
  · left; omega
  · by_cases h : P.D (y' - 1) = d - 1
    · refine Or.inr ⟨e1, e2, by omega, ?_, h⟩
      rw [h, ey, e1]; exact (u_opp (by omega)).symm
    · left; omega

end Ray

end KagomeFront
