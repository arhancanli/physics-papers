/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Moves2

/-! # Lemma 7.3: the contacts

`Full.push`: a ray is moved to the left although no node of the chain lies beside it (first half of case (D)).  `old_tip`: a tip that belongs to a corner before `y`: five pairs of directions.
`Full.straight`: go straight on at such a tip.  Open: a tip that belongs to a corner behind `y` is met with `x = -1` only, on a straight piece; the new plan starts at the node behind the corner
(case (C), `x = -1`):  -/

namespace KagomeFront

variable {n a o σ m y : ℕ} {P : Walk n} {g : ℤ} {w : Walk m} {Dead : ℤ × ℤ → Prop}

/-- a walk from its node number `t` on -/
def Walk.rear {m : ℕ} (w : Walk m) (t : ℕ) (h : t ≤ m) : Walk (m - t) where
  p i := w.p (t + i)
  D i := w.D (t + i)
  step i hi := w.step (t + i) (by omega)
  simple i j hij hj := w.simple _ _ (by omega) (by omega)
  turn i hi := w.turn (t + i) (by omega)

/-- the end of the ray that contains or follows the node number `t₀` -/
theorem St.ray (C : Chain P g a o) (S : St P g a o σ w y) {t₀ : ℕ} {d : ℤ} (h1 : y ≤ t₀) (h2 : t₀ < m) (hd : w.D t₀ = d ∨ (w.D t₀ = d + 1 ∧ t₀ + 1 < m ∧ w.D (t₀ + 1) = d)) :
    ∃ j₁, Ray g w y t₀ j₁ d ∧ (w.D t₀ = d + 1 → t₀ + 1 < j₁) := by
  classical
  have ex : ∃ r, t₀ < r ∧ (r = m ∨ w.D r ≠ d) := ⟨m, h2, Or.inl rfl⟩
  obtain ⟨q1, q2⟩ := Nat.find_spec ex
  have mn := fun r (h : r < Nat.find ex) => Nat.find_min ex h
  have qm : Nat.find ex ≤ m := by
    by_contra h
    exact mn m (by omega) ⟨h2, Or.inl rfl⟩
  have dir : ∀ r, t₀ < r → r < Nat.find ex → w.D r = d := fun r r1 r2 => by
    by_contra h
    exact mn r r2 ⟨r1, Or.inr h⟩
  have big : w.D t₀ = d + 1 → t₀ + 1 < Nat.find ex := fun h => by
    rcases hd with h' | ⟨-, h3, h4⟩
    · omega
    · rcases Nat.eq_or_lt_of_le (show t₀ + 1 ≤ Nat.find ex by omega) with e | e
      · rw [← e] at q2; rcases q2 with q2 | q2
        · omega
        · exact absurd h4 q2
      · exact e
  have prev : ∀ r, r + 1 = Nat.find ex → w.D r = d := fun r hr => by
    rcases Nat.eq_or_lt_of_le (show t₀ ≤ r by omega) with e | e
    · rw [← e]; rcases hd with h | ⟨h, -⟩
      · exact h
      · have := big h; omega
    · exact dir r e (by omega)
  refine ⟨Nat.find ex, ⟨h1, q1, qm, by rcases hd with h | ⟨h, -⟩; exacts [Or.inl h, Or.inr h], dir, ?_⟩, big⟩
  rcases Nat.eq_or_lt_of_le qm with e | e
  · exact Or.inr ⟨e, by rw [← prev (m - 1) (by omega)]; exact S.last _ (by omega)⟩
  · left
    refine ⟨e, ?_⟩
    rcases q2 with q2 | q2
    · omega
    · have r := S.right (Nat.find ex - 1) (by omega) (by omega)
      rw [show Nat.find ex - 1 + 1 = Nat.find ex by omega, prev (Nat.find ex - 1) (by omega)] at r
      rcases r with r | r
      · exact absurd r q2
      · exact r

namespace Full

variable (L : Lost P g a o Dead)
include L

/-- **The ray behind the corner `t`, of at least two edges, is moved to the left; the ray before it is longer by one edge.** -/
theorem push (F : Full P g a o Dead (σ + 1) w y) {t j₁ : ℕ} {d : ℤ} (yt : y < t) (R : Ray g w y t j₁ d) (c1 : w.D (t - 1) = d + 1) (c2 : w.D t = d) (long : t + 1 < j₁)
    (free : ∀ r, t ≤ r → r < j₁ → ∀ k, k ≤ o → P.p k ≠ w.p (r + 1) + u (d + 2)) :
    ∃ w' : Walk (y + (m + 1 - y)), Full P g a o Dead σ w' y ∧
      (∀ r, r ≤ m + 1 - y → w'.p (y + r) = if y + r ≤ t then w.p (y + r) else if y + r ≤ j₁ then w.p (y + r) + u (d + 2) else if j₁ < m then w.p (y + r - 1) else w.p m + u (g + 1)) ∧
      (∀ r, r < m + 1 - y → w'.D (y + r) = if y + r < t then w.D (y + r) else if y + r = t then d + 1 else if y + r < j₁ then d else if y + r = j₁ then (if j₁ < m then d - 1 else g) else w.D (y + r - 1)) := by
  have C := L.toChain; have S := F.toSt
  have hj := R.le; have hR := R.lt; have hy := S.y_le; have on := C.o_lt
  let q : ℕ → ℤ × ℤ := fun r => if y + r ≤ t then w.p (y + r) else if y + r ≤ j₁ then w.p (y + r) + u (d + 2) else if j₁ < m then w.p (y + r - 1) else w.p m + u (g + 1)
  let E : ℕ → ℤ := fun r => if y + r < t then w.D (y + r) else if y + r = t then d + 1 else if y + r < j₁ then d else if y + r = j₁ then (if j₁ < m then d - 1 else g) else w.D (y + r - 1)
  have qe : ∀ r, q r = if y + r ≤ t then w.p (y + r) else if y + r ≤ j₁ then w.p (y + r) + u (d + 2) else if j₁ < m then w.p (y + r - 1) else w.p m + u (g + 1) := fun _ => rfl
  have Ee : ∀ r, E r = if y + r < t then w.D (y + r) else if y + r = t then d + 1 else if y + r < j₁ then d else if y + r = j₁ then (if j₁ < m then d - 1 else g) else w.D (y + r - 1) := fun _ => rfl
  have qa : ∀ r, y + r ≤ t → q r = w.p (y + r) := fun r h => by rw [qe, if_pos h]
  have qb : ∀ r, t < y + r → y + r ≤ j₁ → q r = w.p (y + r) + u (d + 2) := fun r h h' => by rw [qe, if_neg (by omega), if_pos h']
  have qc : ∀ r, j₁ < y + r → j₁ < m → q r = w.p (y + r - 1) := fun r h h' => by rw [qe, if_neg (by omega), if_neg (by omega), if_pos h']
  have qd : ∀ r, j₁ < y + r → j₁ = m → q r = w.p m + u (g + 1) := fun r h h' => by rw [qe, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have Ea : ∀ r, y + r < t → E r = w.D (y + r) := fun r h => by rw [Ee, if_pos h]
  have Eb : ∀ r, y + r = t → E r = d + 1 := fun r h => by rw [Ee, if_neg (by omega), if_pos h]
  have Ec : ∀ r, t < y + r → y + r < j₁ → E r = d := fun r h h' => by rw [Ee, if_neg (by omega), if_neg (by omega), if_pos h']
  have Ed : ∀ r, y + r = j₁ → j₁ < m → E r = d - 1 := fun r h h' => by rw [Ee, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h, if_pos h']
  have Ef : ∀ r, y + r = j₁ → j₁ = m → E r = g := fun r h h' => by rw [Ee, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h, if_neg (by omega)]
  have Eg : ∀ r, j₁ < y + r → E r = w.D (y + r - 1) := fun r h => by rw [Ee, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have top1 : advance g (w.p m + u (g + 1)) = advance g (P.p n) := by rw [advance_u, (adv_two g).2, S.goal]; ring
  have E0 : E 0 = w.D y := by have := Ea 0 (by omega); rwa [Nat.add_zero] at this
  have tn := w.turn (y - 1) (by have := S.a_lt; have := S.lt; omega)
  rw [show y - 1 + 1 = y by have := S.a_lt; omega, S.same_D (y - 1) (by have := S.a_lt; omega)] at tn
  -- a node beside the ray: number `s = y + r`, `t < s ≤ j₁`
  have bs : ∀ s, t < s → s ≤ j₁ → ∀ v, y ≤ v → v ≤ m → w.p v ≠ w.p s + u (d + 2) := fun s s1 s2 v v1 v2 => by
    have := S.beside_off C (r := s - 1) (d := d) (by omega) (by omega) (R.at_ (by omega) (by omega)) (R.next (by omega) (by omega)) v1 v2
    rwa [show s - 1 + 1 = s by omega] at this
  have hb : ∀ s, t < s → s ≤ j₁ → advance g (w.p s + u (d + 2)) < advance g (P.p n) := fun s s1 s2 => by
    have := R.high C S (r := s - 1) (by omega) (by omega)
    rwa [show s - 1 + 1 = s by omega] at this
  have fr : ∀ s, t < s → s ≤ j₁ → ∀ k, k ≤ o → P.p k ≠ w.p s + u (d + 2) := fun s s1 s2 k hk => by
    have := free (s - 1) (by omega) (by omega) k hk
    rwa [show s - 1 + 1 = s by omega] at this
  obtain ⟨w', S', p', D'⟩ := St.make (σ := σ) C (y' := y) (l := m + 1 - y) S.a_lt hy (by omega) q E (by rw [qa 0 (by omega)]; exact S.same_p y le_rfl)
    (by
      intro r hr
      rcases Nat.lt_trichotomy (y + r) t with h | h | h
      · rw [qa r (by omega), qa (r + 1) (by omega), Ea r h]; exact w.step (y + r) (by omega)
      · rw [qa r (by omega), qb (r + 1) (by omega) (by omega), Eb r h, show y + (r + 1) = y + r + 1 by omega, w.step _ (by omega), h, c2]
        exact (u_mid _ d).1
      · rcases Nat.lt_trichotomy (y + r) j₁ with h' | h' | h'
        · rw [qb r h (by omega), qb (r + 1) (by omega) (by omega), Ec r h h', show y + (r + 1) = y + r + 1 by omega, w.step _ (by omega), R.dir _ h h', add_right_comm]
        · rcases R.corner with ⟨c, _⟩ | ⟨c, dg⟩
          · rw [qb r h (by omega), qc (r + 1) (by omega) c, Ed r h' c, show y + (r + 1) - 1 = y + r by omega]
            exact (u_opp (by omega)).symm
          · rw [qb r h (by omega), qd (r + 1) (by omega) c, Ef r h' c, h', c, dg]
            exact (u_mid _ g).2.symm
        · rcases R.corner with ⟨c, _⟩ | ⟨c, _⟩
          · rw [qc r h' c, qc (r + 1) (by omega) c, Eg r h', show y + (r + 1) - 1 = y + r - 1 + 1 by omega]; exact w.step (y + r - 1) (by omega)
          · omega)
    (by
      have key : ∀ r s, 1 ≤ r → r < s → s ≤ m + 1 - y → q r ≠ q s := by
        intro r s r1 rs sl
        rcases Nat.lt_or_ge t (y + s) with h | h
        · rcases Nat.lt_or_ge j₁ (y + s) with h' | h'
          · rcases R.corner with ⟨c, _⟩ | ⟨c, _⟩
            · rw [qc s h' c]
              rcases Nat.lt_or_ge t (y + r) with h2 | h2
              · rcases Nat.lt_or_ge j₁ (y + r) with h3 | h3
                · rw [qc r h3 c]; exact w.simple _ _ (by omega) (by omega)
                · rw [qb r h2 h3]; exact (bs _ h2 h3 _ (by omega) (by omega)).symm
              · rw [qa r h2]; exact w.simple _ _ (by omega) (by omega)
            · rw [qd s h' c]
              intro e
              have : advance g (q r) < advance g (P.p n) := by
                rcases Nat.lt_or_ge t (y + r) with h2 | h2
                · rw [qb r h2 (by omega)]; exact hb _ h2 (by omega)
                · rw [qa r h2, ← S.goal]; exact S.high _ (by omega)
              rw [e, top1] at this; omega
          · rw [qb s h h']
            rcases Nat.lt_or_ge t (y + r) with h2 | h2
            · rw [qb r h2 (by omega)]; intro e; exact w.simple _ _ (by omega) (by omega) (add_right_cancel e)
            · rw [qa r h2]; exact bs _ h h' _ (by omega) (by omega)
        · rw [qa r (by omega), qa s h]; exact w.simple _ _ (by omega) (by omega)
      exact key)
    (by
      intro k r hk r1 rl
      rcases Nat.lt_or_ge t (y + r) with h | h
      · rcases Nat.lt_or_ge j₁ (y + r) with h' | h'
        · rcases R.corner with ⟨c, _⟩ | ⟨c, _⟩
          · rw [qc r h' c]; exact S.off k _ hk (by omega) (by omega)
          · rw [qd r h' c]; intro e; have := C.far k hk; rw [e, top1] at this; omega
        · rw [qb r h h']; exact fr _ h h' k hk
      · rw [qa r h]; exact S.off k _ hk (by omega) (by omega))
    (by rw [E0]; exact tn) (by rw [E0]; exact S.left)
    (by
      intro r hr
      rcases Nat.lt_trichotomy (y + r) t with h | h | h
      · rcases Nat.lt_or_ge (y + r + 1) t with h' | h'
        · rw [Ea r h, Ea (r + 1) (by omega)]; exact S.right (y + r) (by omega) (by omega)
        · rw [Ea r h, Eb (r + 1) (by omega), show y + r = t - 1 by omega, c1]; exact Or.inl rfl
      · rw [Eb r h]
        rw [Ec (r + 1) (by omega) (by omega)]; right; ring
      · rcases Nat.lt_trichotomy (y + r) j₁ with h' | h' | h'
        · rw [Ec r h h']
          rcases Nat.lt_or_ge (y + r + 1) j₁ with h2 | h2
          · rw [Ec (r + 1) (by omega) (by omega)]; exact Or.inl rfl
          · rcases R.corner with ⟨c, c'⟩ | ⟨c, c'⟩
            · rw [Ed (r + 1) (by omega) c]; exact Or.inr rfl
            · rw [Ef (r + 1) (by omega) c, ← c']; exact Or.inl rfl
        · rcases R.corner with ⟨c, c'⟩ | ⟨c, c'⟩
          · rw [Ed r h' c, Eg (r + 1) (by omega), show y + (r + 1) - 1 = j₁ by omega, c']; exact Or.inl rfl
          · omega
        · rw [Eg r h', Eg (r + 1) (by omega), show y + (r + 1) - 1 = y + r - 1 + 1 by omega]; exact S.right _ (by omega) (by omega))
    (by
      intro r hr
      rcases R.corner with ⟨c, _⟩ | ⟨c, _⟩
      · rw [Eg r (by omega)]; exact S.last _ (by omega)
      · exact Ef r (by omega) c)
    (by
      intro r hr
      rcases Nat.lt_or_ge t (y + r) with h | h
      · rcases Nat.lt_or_ge j₁ (y + r) with h' | h'
        · rw [qc r h' (by omega), ← S.goal]; exact S.high _ (by omega)
        · rw [qb r h h']; exact hb _ h h'
      · rw [qa r h, ← S.goal]; exact S.high _ (by omega))
    (by
      rcases R.corner with ⟨c, _⟩ | ⟨c, _⟩
      · rw [qc _ (by omega) c, show y + (m + 1 - y) - 1 = m by omega]; exact S.goal
      · rw [qd _ (by omega) c]; exact top1)
    (by have := S.short; push_cast [Nat.cast_sub (show y ≤ m + 1 by omega)] at *; linarith)
    (by
      have ym := S.lt
      rcases R.corner with ⟨c, _⟩ | ⟨c, _⟩
      · rw [qc _ (by omega) c, show y + (m + 1 - y) - 1 = m by omega]; exact S.side
      · rw [qd _ (by omega) c, advance_u]; have := adv_side g; have := S.side; omega)
  have cases : ∀ j, y < j → j ≤ y + (m + 1 - y) → (∃ s, t < s ∧ s ≤ j₁ ∧ w'.p j = w.p s + u (d + 2)) ∨ (∃ s, y < s ∧ s ≤ m ∧ w'.p j = w.p s) ∨ w'.p j = w.p m + u (g + 1) := by
    intro j h1 h2
    obtain ⟨r, rfl⟩ : ∃ r, j = y + r := ⟨j - y, by omega⟩
    rw [p' r (by omega), qe]
    split_ifs with c1 c2 c3
    · exact Or.inr (Or.inl ⟨y + r, by omega, by omega, rfl⟩)
    · exact Or.inl ⟨y + r, by omega, c2, rfl⟩
    · exact Or.inr (Or.inl ⟨y + r - 1, by omega, by omega, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  have lo : ∀ s, t < s → s ≤ j₁ → ∀ h : s - 1 + 1 < m, w.D (s - 1 + 1) + 1 ≤ d + 2 := fun s s1 s2 h => by rcases R.next (r := s - 1) (by omega) (by omega) h with e | e <;> omega
  have hi : ∀ s, t < s → s ≤ j₁ → d + 2 ≤ w.D (s - 1) + 2 := fun s s1 s2 => by rcases R.at_ (r := s - 1) (by omega) (by omega) with e | e <;> omega
  have Dy : w'.D y = w.D y := by have q0 : w'.D y = E 0 := D' 0 (by omega); rw [q0, E0]
  refine ⟨w', ⟨S', ?_, ?_, ?_, ?_⟩, p', D'⟩
  · intro j h1 h2
    rcases cases j h1 h2 with ⟨s, s1, s2, e⟩ | ⟨s, s1, s2, e⟩ | e <;> rw [e]
    · have := F.beside_alive L (j := s - 1) (ε := d + 2) (by omega) (by omega) (lo s s1 s2) (hi s s1 s2) (by rw [show s - 1 + 1 = s by omega]; exact fr s s1 s2)
      rwa [show s - 1 + 1 = s by omega] at this
    · exact F.alive s s1 s2
    · intro h; have := L.high _ (reach_dead L F h); omega
  · intro h; have := F.rim h; rw [← h] at this ⊢; rw [Dy]; exact this
  · intro k k1 k2 k3 j h1 h2
    rcases cases j h1 h2 with ⟨s, s1, s2, e⟩ | ⟨s, s1, s2, e⟩ | e <;> rw [e]
    · have := F.stub_beside L k1 k2 k3 (j := s - 1) (ε := d + 2) (by omega) (by omega) (lo s s1 s2) (hi s s1 s2)
      rw [show s - 1 + 1 = s by omega] at this; exact this.symm
    · exact F.stub k k1 k2 k3 s s1 s2
    · intro h; have := (F.fin_bounds L k1 k2).2; rw [← h] at this; omega
  · intro h3 h4 j h1 h2
    rw [Dy] at h3
    have a1 := S.a_lt
    rcases cases j h1 h2 with ⟨s, s1, s2, e⟩ | ⟨s, s1, s2, e⟩ | e <;> rw [e]
    · have := F.fin_beside L (k := y - 1) (j := s - 1) (ε := d + 2) (by omega) (by omega) (by rw [show y - 1 + 1 = y by omega]; omega) (by left; rw [show y - 1 + 1 = y by omega]; exact h3)
        (F.own h3 h4) (by omega) (by omega) (lo s s1 s2) (hi s s1 s2)
      rw [show s - 1 + 1 = s by omega] at this; exact this.symm
    · exact F.own h3 h4 s s1 s2
    · intro h; have := (F.fin_bounds L (show a ≤ y - 1 by omega) (by omega)).2; rw [← h] at this; omega

variable (F : Full P g a o Dead σ w y)
include F

/-- **A tip of a corner before `y` on the plan**: the numbers of the plan there, and the node of the chain beside it. -/
theorem old_tip {t k : ℕ} (yt : y < t) (tm : t < m) (k1 : a ≤ k) (k2 : k + 1 < y) (kc : P.D (k + 1) = P.D k - 1) (e : w.p t = P.fin k) :
    (w.D t = P.D k ∧ w.D (t - 1) = P.D k + 1 ∧ t = y + 1 ∧ y = k + 2) ∨ (w.D t = P.D k + 1 ∧ P.p (k + 1) = w.p t + u (w.D t + 2) ∧ (w.D (t - 1) = w.D t ∨ w.D (t - 1) = w.D t + 1)) ∨
      (w.D t = P.D k + 2 ∧ P.p (k + 1) = w.p (t + 1) + u (w.D t + 2) ∧ (w.D (t - 1) = w.D t ∨ w.D (t - 1) = w.D t + 1)) := by
  have C := L.toChain; have S := F.toSt
  have hy := S.y_le; have ha := C.a_pos
  have e1 : w.p (t - 1 + 1) = w.p (k + 1) + u (P.D k) := by rw [show t - 1 + 1 = t by omega, e, S.same_p (k + 1) k2.le]; rfl
  obtain ⟨κ, x1, ⟨x2, x3⟩, x4⟩ := hit_numbers (P := w) (g := g) (i := k + 1) (j := t - 1) (w.take (k + 1) (by omega)) (by omega) le_rfl (by omega) (by omega) (S.base C) (S.target C) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun s s1 s2 => by omega) (fun s hs => S.base C s (by omega)) (fun s hs => S.target C s (by omega)) e1
  rw [if_neg (lt_irrefl _)] at x4
  have dk : (w.take (k + 1) (by omega)).D (k + 1 - 1) = P.D k := by change w.D (k + 1 - 1) = _; rw [Nat.add_sub_cancel]; exact S.same_D k (by omega)
  rw [dk] at x2 x3
  have k0 : κ = 0 := by omega
  subst k0
  have dk1 : w.D (k + 1) = P.D k - 1 := by rw [S.same_D (k + 1) k2, kc]
  obtain ⟨x5, -, x6⟩ := x4 (by omega)
  have x5 := x5 (by omega)
  have x6 := x6 (by omega)
  rw [show t - 1 + 1 = t by omega] at x6
  have r := S.right (t - 1) (by omega) (by omega)
  rw [show t - 1 + 1 = t by omega] at r
  have h3 : w.D t = P.D k + 1 → P.p (k + 1) = w.p t + u (w.D t + 2) := fun h => by rw [h, e]; exact (u_opp (by omega)).symm
  have h4 : w.D t = P.D k + 2 → P.p (k + 1) = w.p (t + 1) + u (w.D t + 2) := fun h => by
    rw [w.step t tm, (u_mid _ _).1, h, e]; exact (u_opp (by omega)).symm
  by_cases h0 : w.D t = P.D k
  · left
    have q1 : w.D (t - 1) = P.D k + 1 := by omega
    have s1 := w.step (t - 1) (by omega)
    rw [show t - 1 + 1 = t by omega, e, q1] at s1
    have s2 := P.step (k + 1) (by have := C.o_lt; omega)
    have v := u_mid (P.p (k + 1)) (P.D k - 1)
    have e3 : w.p (t - 1) = P.p (k + 1 + 1) := by
      rw [s2, kc]
      have v2 := v.1
      rw [show P.D k - 1 + 2 = P.D k + 1 by ring, show P.D k - 1 + 1 = P.D k by ring] at v2
      have : P.fin k = P.p (k + 1) + u (P.D k) := rfl
      rw [this, ← v2] at s1
      exact (add_right_cancel s1).symm
    rcases Nat.lt_or_ge y (t - 1) with h | h
    · exact absurd e3.symm (S.off _ _ (by omega) h (by omega))
    · have ty : t - 1 = y := by omega
      rw [ty, S.same_p y le_rfl] at e3
      have := P.index_eq (by have := C.o_lt; omega) (by have := C.o_lt; omega) e3
      exact ⟨h0, q1, by omega, by omega⟩
  · by_cases h1 : w.D t = P.D k + 1
    · right; left; exact ⟨h1, h3 h1, by omega⟩
    · right; right; exact ⟨by omega, h4 (by omega), by omega⟩

/-- **Straight on at the tip** -/
theorem straight {k : ℕ} (hy : y = k + 2) (k1 : a ≤ k) (kc : P.D (k + 1) = P.D k - 1) (tm : y + 1 < m) (e : w.p (y + 1) = P.fin k) (hd : w.D (y + 1) = P.D k) :
    ∃ w' : Walk (k + 1 + (m - y)), Full P g a o Dead σ w' (k + 1) ∧ ∀ r, r < m - y → w'.D (k + 1 + r) = if r = 0 then P.D k else w.D (y + r) := by
  have C := L.toChain; have S := F.toSt
  have hyo := S.y_le; have on := C.o_lt; have ha := C.a_pos
  obtain ⟨w', S', p', D'⟩ := St.make (σ := σ) C (y' := k + 1) (l := m - y) (by omega) (by omega) (by omega) (fun r => if r = 0 then P.p (k + 1) else w.p (y + r)) (fun r => if r = 0 then P.D k else w.D (y + r)) rfl
    (by
      intro r hr
      change (if r + 1 = 0 then _ else _) = (if r = 0 then _ else _) + u (if r = 0 then _ else _)
      rw [if_neg (by omega)]
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h; rw [if_pos rfl, if_pos rfl]; exact e
      · rw [if_neg (by omega), if_neg (by omega)]; exact w.step (y + r) (by omega))
    (by
      intro r s r1 rs sl
      change (if r = 0 then _ else _) ≠ (if s = 0 then _ else _)
      rw [if_neg (by omega), if_neg (by omega)]; exact w.simple _ _ (by omega) (by omega))
    (by
      intro i r hi r1 rl
      change _ ≠ (if r = 0 then _ else _)
      rw [if_neg (by omega)]; exact S.off i _ hi (by omega) (by omega))
    (by change -2 ≤ P.D k - P.D (k + 1 - 1) ∧ P.D k - P.D (k + 1 - 1) ≤ 2; rw [Nat.add_sub_cancel]; omega) (by change P.D (k + 1) < P.D k; omega)
    (by
      intro r hr
      change (if r + 1 = 0 then _ else _) = (if r = 0 then _ else _) ∨ (if r + 1 = 0 then _ else _) = (if r = 0 then _ else _) - 1
      rw [if_neg (by omega)]
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h; rw [if_pos rfl]; exact Or.inl hd
      · rw [if_neg (by omega)]; exact S.right (y + r) (by omega) (by omega))
    (by
      intro r hr
      change (if r = 0 then _ else _) = _
      rw [if_neg (by omega)]; exact S.last _ (by omega))
    (by
      intro r hr
      change advance g (if r = 0 then _ else _) < _
      split_ifs
      · have := C.far (k + 1) (by omega); omega
      · rw [← S.goal]; exact S.high _ (by omega))
    (by
      change advance g (if m - y = 0 then _ else _) = _
      rw [if_neg (by omega), show y + (m - y) = m by omega]; exact S.goal)
    (by have := S.short; push_cast [Nat.cast_sub S.lt.le]; linarith)
    (by
      change _ ≤ advance (g + 2) (if m - y = 0 then _ else _)
      rw [if_neg (by omega), show y + (m - y) = m by omega]; exact S.side)
  have nd : ∀ j, k + 1 < j → j ≤ k + 1 + (m - y) → ∃ s, y < s ∧ s ≤ m ∧ w'.p j = w.p s := by
    intro j h1 h2
    obtain ⟨r, rfl⟩ : ∃ r, j = k + 1 + r := ⟨j - (k + 1), by omega⟩
    exact ⟨y + r, by omega, by omega, by rw [p' r (by omega)]; exact if_neg (by omega)⟩
  refine ⟨w', ⟨S', fun j h1 h2 => ?_, fun h => by omega, fun q q1 q2 q3 j h1 h2 => ?_, fun h3 => ?_⟩, D'⟩
  · obtain ⟨s, s1, s2, s3⟩ := nd j h1 h2; rw [s3]; exact F.alive s s1 s2
  · obtain ⟨s, s1, s2, s3⟩ := nd j h1 h2; rw [s3]; exact F.stub q q1 q2 q3 s s1 s2
  · exfalso
    have q0 : w'.D (k + 1) = P.D k := D' 0 (by omega)
    rw [q0, Nat.add_sub_cancel] at h3; omega

end Full

end KagomeFront
