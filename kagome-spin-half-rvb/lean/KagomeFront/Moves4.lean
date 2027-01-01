/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Moves3
import KagomeFront.LegalList

/-! # Lemma 7.3: the last contact

`Strokes w s d l`: from its node number `s` on the plan has rays of the lengths `l`, the first one in the direction `d`.  `TipAt`, `OverAt`: the contacts (C) and (B), (D); a node of the chain on the plan (A)
does not occur in a `Full` plan.  `ahead_dir`, `dent`: a tip that belongs to a corner behind `y` (case (C), `x = -1`).  `tip_out`, `over_out`: the last contact is removed by one of the operations, and
what happens to the lengths of the rays is `Slid` or `Dented`; the overshoot at a tip (D) is `push` and then `slid`.  `finish`: straight on at a tip ends the procedure. -/

namespace KagomeFront

open Cost

variable {n a o σ m y : ℕ} {P : Walk n} {g : ℤ} {w : Walk m} {Dead : ℤ × ℤ → Prop}

/-! ## The lengths of the rays -/

def Strokes {m : ℕ} (w : Walk m) : ℕ → ℤ → List ℕ → Prop
  | s, _, [] => s = m
  | s, d, q :: l => 1 ≤ q ∧ (∀ r, s ≤ r → r < s + q → w.D r = d) ∧ Strokes w (s + q) (d - 1) l

namespace Strokes

theorem sum {l : List ℕ} : ∀ {s : ℕ} {d : ℤ}, Strokes w s d l → s + l.sum = m := by
  induction l with
  | nil => intro s d h; have h' : s = m := h; simpa using h'
  | cons q l ih => intro s d h; have := ih h.2.2; rw [List.sum_cons]; omega

theorem pos {l : List ℕ} : ∀ {s : ℕ} {d : ℤ}, Strokes w s d l → ∀ q ∈ l, 1 ≤ q := by
  induction l with
  | nil => intro s d _ q hq; cases hq
  | cons q l ih =>
    intro s d h q' hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact h.1
    · exact ih h.2.2 q' hq

/-- the ray that contains the edge number `r` -/
theorem at_ {l : List ℕ} : ∀ {s : ℕ} {d : ℤ}, Strokes w s d l → ∀ r, s ≤ r → r < m →
    ∃ pre q l', l = pre ++ q :: l' ∧ s + pre.sum ≤ r ∧ r < s + pre.sum + q ∧ Strokes w (s + pre.sum) (w.D r) (q :: l') := by
  induction l with
  | nil => intro s d h r h1 h2; have h' : s = m := h; omega
  | cons q l ih =>
    intro s d h r h1 h2
    rcases Nat.lt_or_ge r (s + q) with h3 | h3
    · refine ⟨[], q, l, rfl, by simpa using h1, by simpa using h3, ?_⟩
      rw [h.2.1 r h1 h3, List.sum_nil, Nat.add_zero]; exact h
    · obtain ⟨pre, q', l', e, e1, e2, e3⟩ := ih h.2.2 r h3 h2
      refine ⟨q :: pre, q', l', by rw [e]; rfl, ?_, ?_, ?_⟩
      · rw [List.sum_cons]; omega
      · rw [List.sum_cons]; omega
      · rw [List.sum_cons, ← Nat.add_assoc]; exact e3

theorem move {m' : ℕ} {w' : Walk m'} {l : List ℕ} : ∀ {s s' : ℕ} {d : ℤ}, Strokes w s d l → s + m' = s' + m → (∀ k, s + k < m → w'.D (s' + k) = w.D (s + k)) → Strokes w' s' d l := by
  induction l with
  | nil => intro s s' d h e _; have h' : s = m := h; change s' = m'; omega
  | cons q l ih =>
    intro s s' d h e D
    have b := h.2.2.sum
    refine ⟨h.1, fun r r1 r2 => ?_, ih h.2.2 (by omega) (fun k hk => ?_)⟩
    · have := D (r - s') (by omega)
      rw [show s' + (r - s') = r by omega] at this
      rw [this]; exact h.2.1 _ (by omega) (by omega)
    · rw [show s' + q + k = s' + (q + k) by omega, show s + q + k = s + (q + k) by omega]; exact D (q + k) (by omega)

theorem ray (S : St P g a o σ w y) {s q t₀ : ℕ} {d : ℤ} {l : List ℕ} (A : Strokes w s d (q :: l)) (h1 : y ≤ t₀) (h2 : s ≤ t₀ + 1) (h3 : t₀ < s + q) (hd : w.D t₀ = d ∨ w.D t₀ = d + 1) :
    Ray g w y t₀ (s + q) d := by
  have b := A.2.2.sum
  have q1 := A.1
  refine ⟨h1, h3, by omega, hd, fun r r1 r2 => A.2.1 r (by omega) r2, ?_⟩
  cases l with
  | nil =>
    right
    have e : s + q = m := A.2.2
    have e1 := A.2.1 (s + q - 1) (by omega) (by omega)
    have e2 := S.last (s + q - 1) (by omega)
    exact ⟨e, by omega⟩
  | cons q₂ l =>
    left
    have := A.2.2.1
    rw [List.sum_cons] at b
    exact ⟨by omega, A.2.2.2.1 (s + q) le_rfl (by omega)⟩

theorem same {s q r : ℕ} {d : ℤ} {l : List ℕ} (A : Strokes w s d (q :: l)) (h1 : r < m) (h2 : r ≤ s + q) (h3 : w.D r = d) : r < s + q := by
  by_contra h
  obtain rfl : r = s + q := by omega
  cases l with
  | nil => have e : s + q = m := A.2.2; omega
  | cons q₂ l => have := A.2.2.2.1 (s + q) le_rfl (by have := A.2.2.1; omega); omega

end Strokes

/-! ## The contacts -/

/-- (C): the node number `t` of the plan is a tip of the chain; the tip at which the plan goes straight on at its start does not count -/
def TipAt {n m : ℕ} (P : Walk n) (a o : ℕ) (w : Walk m) (y t : ℕ) : Prop :=
  y < t ∧ t ≤ m ∧ ∃ k, a ≤ k ∧ k + 1 ≤ o ∧ P.D (k + 1) = P.D k - 1 ∧ w.p t = P.fin k ∧ (t = y + 1 → k + 1 = y → P.D k < w.D y)

/-- (B), (D): the overshoot of the plan at its corner number `t` ends at a node or at a tip of the chain -/
def OverAt {n m : ℕ} (P : Walk n) (a o : ℕ) (w : Walk m) (y t : ℕ) : Prop :=
  y < t ∧ t < m ∧ w.D t = w.D (t - 1) - 1 ∧ ((∃ i, i ≤ o ∧ P.p i = w.p t + u (w.D (t - 1))) ∨
    ∃ k, a ≤ k ∧ k + 1 ≤ o ∧ P.D (k + 1) = P.D k - 1 ∧ w.p t + u (w.D (t - 1)) = P.fin k)

def Clean {n m : ℕ} (P : Walk n) (a o : ℕ) (w : Walk m) (y : ℕ) : Prop := ∀ t, ¬ TipAt P a o w y t ∧ ¬ OverAt P a o w y t

/-- what the removal of the last contact gives; `ex = 1` if the plan starts straight on at a tip (then its first edge, up to the tip, is not counted) -/
def Turned {n : ℕ} (P : Walk n) (g : ℤ) (a o : ℕ) (Dead : ℤ × ℤ → Prop) (σ y ex : ℕ) (l : List ℕ) : Prop :=
  (∃ m', ∃ w' : Walk m', ∃ y' l₂, Full P g a o Dead σ w' y' ∧ P.D (y' - 1) < w'.D y' ∧ Strokes w' y' (w'.D y') l₂ ∧
    ∃ pre q l' κ, l = pre ++ q :: l' ∧ (pre = [] → κ + ex ≤ q) ∧ κ ≤ q + 1 ∧ ((y' < y ∧ Slid κ l' l₂) ∨ Dented κ l' l₂)) ∨
  (∃ m', ∃ w' : Walk m', ∃ y' q r, Full P g a o Dead σ w' y' ∧ P.D (y' - 1) = w'.D y' ∧ Strokes w' y' (w'.D y') ((q + 1) :: r) ∧ Clean P a o w' y' ∧ l = 1 :: q :: r)

namespace Full

variable (L : Lost P g a o Dead)
include L

/-- **The operation `shift` on the lengths of the rays** -/
theorem slid (F : Full P g a o Dead σ w y) {s q t₀ : ℕ} {d : ℤ} {l : List ℕ} (A : Strokes w s d (q :: l)) (h1 : y ≤ t₀) (h2 : s ≤ t₀ + 1) (h3 : t₀ < s + q)
    (hd : w.D t₀ = d ∨ w.D t₀ = d + 1) (hit : ∃ r, t₀ ≤ r ∧ r < s + q ∧ ∃ k, k ≤ o ∧ P.p k = w.p (r + 1) + u (d + 2))
    (later : ∀ y' i, a < y' → y' < y → t₀ ≤ i → i < s + q → P.p y' = w.p (i + 1) + u (d + 2) → P.D y' = P.D (y' - 1) - 1 → ∀ t, s + q ≤ t → t ≤ m → w.p t ≠ P.fin (y' - 1)) :
    ∃ m', ∃ w' : Walk m', ∃ y' l₂, Full P g a o Dead σ w' y' ∧ y' < y ∧ P.D (y' - 1) < w'.D y' ∧ m' + t₀ ≤ y' + m ∧ Strokes w' y' (w'.D y') l₂ ∧ Slid (s + q - t₀) l l₂ := by
  have R := A.ray F.toSt h1 h2 h3 hd
  obtain ⟨i, y', i1, i2, i3, y1, w', F', left, D'⟩ := F.shift_start L R hit later
  have b := A.2.2.sum
  have q1 := A.1
  have Dk : ∀ k, k < m - i → ∀ r, r = y' + k → w'.D r = if i + k + 1 < s + q then d else if i + k + 1 = s + q then (if s + q < m then d - 1 else g) else w.D (i + k) :=
    fun k hk r hr => by rw [hr]; exact D' k hk
  cases l with
  | nil =>
    have e : s + q = m := A.2.2
    have dg : d = g := by
      have e1 := A.2.1 (s + q - 1) (by omega) (by omega)
      have e2 := F.last (s + q - 1) (by omega)
      omega
    have all : ∀ r, y' ≤ r → r < y' + (m - i) → w'.D r = g := fun r r1 r2 => by
      rw [Dk (r - y') (by omega) r (by omega)]
      split_ifs <;> omega
    exact ⟨_, w', y', [m - i], F', y1, left, by omega, ⟨by omega, fun r r1 r2 => by rw [all r r1 r2, all y' le_rfl (by omega)], rfl⟩,
      Or.inl ⟨m - i, 0, by omega, by omega, Or.inl rfl, rfl⟩⟩
  | cons q₂ l =>
    have p1 := A.2.2.1
    have A2 := A.2.2.2.2
    have b2 := A2.sum
    have jm : s + q < m := by omega
    have Dk' : ∀ k, k < m - i → ∀ r, r = y' + k → w'.D r = if i + k + 1 < s + q then d else if i + k + 1 = s + q then d - 1 else w.D (i + k) :=
      fun k hk r hr => by rw [Dk k hk r hr, if_pos jm]
    have nx : ∀ k, s + q ≤ i + k + 1 → i + k < s + q + q₂ → ∀ r, r = y' + k → w'.D r = d - 1 := fun k k1 k2 r hr => by
      rw [Dk' k (by omega) r hr, if_neg (by omega)]
      split_ifs with c2
      · rfl
      · exact A.2.2.2.1 _ (by omega) (by omega)
    have tl : ∀ s1, s1 + i = y' + (s + q + q₂) → Strokes w' s1 (d - 1 - 1) l := fun s1 hs => by
      refine A2.move (by omega) (fun k hk => ?_)
      rw [Dk' (s + q + q₂ - i + k) (by omega) _ (by omega), if_neg (by omega), if_neg (by omega), show i + (s + q + q₂ - i + k) = s + q + q₂ + k by omega]
    rcases Nat.lt_or_ge (i + 1) (s + q) with hb | hb
    · have e0 : w'.D y' = d := by rw [Dk' 0 (by omega) y' rfl, if_pos (by omega)]
      refine ⟨_, w', y', (s + q - 1 - i) :: (q₂ + 1) :: l, F', y1, left, by omega, ?_, Or.inl ⟨s + q - 1 - i, 1, by omega, by omega, Or.inr le_rfl, rfl⟩⟩
      rw [e0]
      refine ⟨by omega, fun r r1 r2 => ?_, by omega, fun r r1 r2 => ?_, tl _ (by omega)⟩
      · rw [Dk' (r - y') (by omega) r (by omega), if_pos (by omega)]
      · exact nx (r - y') (by omega) (by omega) r (by omega)
    · have e0 : w'.D y' = d - 1 := nx 0 (by omega) (by omega) y' rfl
      refine ⟨_, w', y', (q₂ + 1) :: l, F', y1, left, by omega, ?_, Or.inr ⟨q₂, l, 1, rfl, le_rfl, by omega, rfl⟩⟩
      rw [e0]
      exact ⟨by omega, fun r r1 r2 => nx (r - y') (by omega) (by omega) r (by omega), tl _ (by omega)⟩

variable (F : Full P g a o Dead σ w y)
include F

/-- a tip on the plan lies far before the target line -/
theorem tip_far {t k : ℕ} (tm : t ≤ m) (k1 : a ≤ k) (k2 : k + 1 ≤ o) (e : w.p t = P.fin k) : t + 7 ≤ m := by
  obtain ⟨-, b2⟩ := F.fin_bounds L k1 k2
  have l := (w.lip g t (m - t) (by omega)).2
  have gl := F.goal
  rw [show t + (m - t) = m by omega, gl, e] at l
  push_cast [Nat.cast_sub tm] at l
  have : (t : ℤ) + 7 ≤ m := by linarith
  omega

/-- the chain beside a straight piece of the plan behind a tip -/
theorem pace {κ s : ℕ} {c : ℤ} (k1 : a < κ) (k2 : κ ≤ o) (pr : P.D (κ - 1) = c - 1) (ys : y + 1 < s) (sm : s < m) (e1 : w.p s = P.p κ + u c) (e2 : w.p (s - 1) = P.p κ + u (c + 1)) :
    (P.D κ = c - 1 ∧ κ + 1 ≤ o) ∨ P.D κ = c - 2 := by
  have C := L.toChain; have S := F.toSt
  have on := C.o_lt
  have tn := C.turns (κ - 1) (by omega) (by omega)
  rw [show κ - 1 + 1 = κ by omega, pr] at tn
  rcases Nat.eq_or_lt_of_le k2 with h | h
  · have d1 := L.one; have d2 := L.left_
    have al1 := F.alive s (by omega) sm.le
    have al2 := F.alive (s - 1) (by omega) (by omega)
    rw [e1, h] at al1; rw [e2, h] at al2; rw [h] at tn ⊢
    rcases tn with t | t | t | t
    · rw [t, show c - 1 + 1 = c by ring] at d2; exact absurd (Reach.first _ d2) al1
    · right; omega
    · rw [t, show c - 1 + 1 = c by ring] at d1; exact absurd (Reach.first _ d1) al1
    · rw [t, show c - 1 + 2 = c + 1 by ring] at d1; exact absurd (Reach.first _ d1) al2
  · have st := P.step κ (by omega)
    rcases tn with t | t | t | t
    · exact Or.inl ⟨t, by omega⟩
    · right; omega
    · rw [t, show c - 1 + 1 = c by ring, ← e1] at st; exact absurd st (S.off _ _ (by omega) (by omega) (by omega))
    · rw [t, show c - 1 + 2 = c + 1 by ring, ← e2] at st; exact absurd st (S.off _ _ (by omega) (by omega) (by omega))

/-- **A tip of a corner behind `y`**: it is met with `x = -1`, on a straight piece, and the chain goes on beside the plan. -/
theorem ahead_dir {t k : ℕ} (yt : y < t) (tm : t ≤ m) (k0 : y < k + 1) (k1 : a ≤ k) (k2 : k + 1 ≤ o) (kc : P.D (k + 1) = P.D k - 1) (e : w.p t = P.fin k) :
    w.D (t - 1) = P.D k - 1 ∧ w.D t = P.D k - 1 ∧ k + 3 ≤ o ∧ P.D (k + 2) = P.D k - 1 ∧ w.D (t + 1) = P.D k - 1 ∧ w.p (t + 1) = P.p (k + 2) + u (P.D k) := by
  have C := L.toChain; have S := F.toSt
  have on := C.o_lt; have ay := S.a_lt
  have far := F.tip_far L tm k1 k2 e
  have k3 : k + 2 ≤ o := by
    by_contra h
    have h : o = k + 1 := by omega
    have d := L.left_
    rw [h, kc, show P.D k - 1 + 1 = P.D k by ring] at d
    refine F.alive t yt tm ?_
    rw [e]
    have := Reach.first (P := P) (o := o) (Dead := Dead) (P.D k) (by rw [h]; exact d)
    rw [h] at this ⊢; exact this
  have T : TipContact P (w.rear t tm) k o g :=
    { corner := kc
      on_chain := k3
      front := on
      pos := by omega
      base := C.base
      target := C.target
      lastv := C.lastP
      start := e
      apart := fun i j hi hj => S.off i (t + j) hi (by omega) (by omega)
      low := fun j hj => by have := S.base C (t + j) (by omega); rwa [S.p0 C] at this
      high := fun j hj => by have := S.target C (t + j) (by omega); rwa [S.goal] at this
      ends := by change advance g (w.p (t + (m - t))) = _; rw [show t + (m - t) = m by omega]; exact S.goal
      lastM := by change w.D (t + (m - t - 1)) = g; exact S.last _ (by omega) }
  obtain ⟨x1, x2⟩ := T.direction
  change -1 ≤ w.D t - P.D k at x1
  change w.D t - P.D k ≤ 2 at x2
  have r := S.right (t - 1) (by omega) (by omega)
  have s := w.step (t - 1) (by omega)
  rw [show t - 1 + 1 = t by omega] at r s
  rw [e] at s
  have nc : w.D (t - 1) ≠ P.D k := by
    intro h
    rw [h] at s
    have s' : P.p (k + 1) = w.p (t - 1) := add_right_cancel (b := u (P.D k)) s
    rcases Nat.lt_or_ge y (t - 1) with h' | h'
    · exact S.off _ _ k2 h' (by omega) s'
    · rw [S.same_p (t - 1) h'] at s'
      exact P.simple (t - 1) (k + 1) (by omega) (by omega) s'.symm
  have x0 : w.D t = P.D k - 1 := by
    by_contra hx
    refine (S.young C k0 k2).barrier (by omega) (S.base C) (S.target C) (j := t - 1) (ε := P.D k + 3) (by omega) (by omega) ?_ ?_ ?_
    · rw [show t - 1 + 1 = t by omega, e]; exact (u_opp (by omega)).symm
    · rw [show t - 1 + 1 = t by omega]; omega
    · omega
  have s1 := w.step t (by omega)
  have s2 := P.step (k + 1) (by omega)
  rw [x0, e] at s1
  rw [kc] at s2
  have e1 : w.p (t + 1) = P.p (k + 2) + u (P.D k) := by
    rw [s1]; change P.p (k + 1) + u (P.D k) + u (P.D k - 1) = P.p (k + 1 + 1) + _; rw [s2]; exact add_right_comm _ _ _
  have e2 : w.p t = P.p (k + 2) + u (P.D k + 1) := by
    have v := (u_mid (P.p (k + 1)) (P.D k - 1)).1
    rw [show P.D k - 1 + 2 = P.D k + 1 by ring, show P.D k - 1 + 1 = P.D k by ring, ← s2] at v
    rw [e]; exact v.symm
  have pc := F.pace L (κ := k + 2) (s := t + 1) (c := P.D k) (by omega) k3 kc (by omega) (by omega) e1 e2
  have q1 : P.D (k + 2) = P.D k - 1 ∧ k + 2 + 1 ≤ o := by
    rcases pc with h | h
    · exact h
    · exact absurd (by rw [h, kc]; ring) (L.two k k1 k3 kc)
  have r1 := S.right t (by omega) (by omega)
  refine ⟨by omega, x0, q1.2, q1.1, ?_, e1⟩
  rcases r1 with r1 | r1
  · omega
  · exfalso
    have s3 := w.step (t + 1) (by omega)
    have s4 := P.step (k + 2) (by omega)
    have v := (u_mid (P.p (k + 2)) (P.D k - 2)).2
    rw [show P.D k - 2 + 2 = P.D k by ring, show P.D k - 2 + 1 = P.D k - 1 by ring] at v
    rw [r1, x0, e1, show P.D k - 1 - 1 = P.D k - 2 by ring, v] at s3
    rw [q1.1, ← s3] at s4
    exact S.off _ _ q1.2 (by omega) (by omega) s4

/-- **Case (C), `x = -1`**: the new plan starts at the node behind the corner, one edge to the left, then on the ray. -/
theorem ahead_tip {t k : ℕ} (yt : y < t) (tm : t ≤ m) (k0 : y < k + 1) (k1 : a ≤ k) (k2 : k + 1 ≤ o) (kc : P.D (k + 1) = P.D k - 1) (e : w.p t = P.fin k) :
    ∃ w' : Walk (k + 2 + (m - t)), Full P g a o Dead σ w' (k + 2) ∧ ∀ r, r < m - t → w'.D (k + 2 + r) = if r = 0 then P.D k else w.D (t + r) := by
  have C := L.toChain; have S := F.toSt
  have on := C.o_lt; have ay := S.a_lt
  have far := F.tip_far L tm k1 k2 e
  obtain ⟨D1, D2, k3, D3, D4, e1⟩ := F.ahead_dir L yt tm k0 k1 k2 kc e
  obtain ⟨w', S', p', D'⟩ := St.make (σ := σ) C (y' := k + 2) (l := m - t) (by omega) (by omega) (by omega) (fun r => if r = 0 then P.p (k + 2) else w.p (t + r))
    (fun r => if r = 0 then P.D k else w.D (t + r)) rfl
    (by
      intro r hr
      change (if r + 1 = 0 then _ else _) = (if r = 0 then _ else _) + u (if r = 0 then _ else _)
      rw [if_neg (by omega)]
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h; rw [if_pos rfl, if_pos rfl]; exact e1
      · rw [if_neg (by omega), if_neg (by omega)]; exact w.step (t + r) (by omega))
    (by
      intro r s r1 rs sl
      change (if r = 0 then _ else _) ≠ (if s = 0 then _ else _)
      rw [if_neg (by omega), if_neg (by omega)]; exact w.simple _ _ (by omega) (by omega))
    (by
      intro i r hi r1 rl
      change _ ≠ (if r = 0 then _ else _)
      rw [if_neg (by omega)]; exact S.off i _ hi (by omega) (by omega))
    (by change -2 ≤ P.D k - P.D (k + 1) ∧ P.D k - P.D (k + 1) ≤ 2; omega) (by change P.D (k + 2) < P.D k; omega)
    (by
      intro r hr
      change (if r + 1 = 0 then _ else _) = (if r = 0 then _ else _) ∨ (if r + 1 = 0 then _ else _) = (if r = 0 then _ else _) - 1
      rw [if_neg (by omega)]
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h; rw [if_pos rfl]; exact Or.inr D4
      · rw [if_neg (by omega)]; exact S.right (t + r) (by omega) (by omega))
    (by
      intro r hr
      change (if r = 0 then _ else _) = _
      rw [if_neg (by omega)]; exact S.last _ (by omega))
    (by
      intro r hr
      change advance g (if r = 0 then _ else _) < _
      split_ifs
      · have := C.far (k + 2) (by omega); omega
      · rw [← S.goal]; exact S.high _ (by omega))
    (by
      change advance g (if m - t = 0 then _ else _) = _
      rw [if_neg (by omega), show t + (m - t) = m by omega]; exact S.goal)
    (by have := S.short; have ty : (y : ℤ) < t := by exact_mod_cast yt
        push_cast [Nat.cast_sub tm]; linarith)
    (by
      change _ ≤ advance (g + 2) (if m - t = 0 then _ else _)
      rw [if_neg (by omega), show t + (m - t) = m by omega]; exact S.side)
  have nd : ∀ j, k + 2 < j → j ≤ k + 2 + (m - t) → ∃ s, y < s ∧ s ≤ m ∧ w'.p j = w.p s := by
    intro j h1 h2
    obtain ⟨r, rfl⟩ : ∃ r, j = k + 2 + r := ⟨j - (k + 2), by omega⟩
    exact ⟨t + r, by omega, by omega, by rw [p' r (by omega)]; exact if_neg (by omega)⟩
  refine ⟨w', ⟨S', fun j h1 h2 => ?_, fun h => by omega, fun q q1 q2 q3 j h1 h2 => ?_, fun _ h4 => ?_⟩, D'⟩
  · obtain ⟨s, s1, s2, s3⟩ := nd j h1 h2; rw [s3]; exact F.alive s s1 s2
  · obtain ⟨s, s1, s2, s3⟩ := nd j h1 h2; rw [s3]; exact F.stub q q1 q2 q3 s s1 s2
  · exfalso
    change P.D (k + 2) = P.D (k + 1) - 1 at h4; omega

/-- the same with the lengths of the rays: at least three edges behind the tip, if no other tip is on the plan behind it -/
theorem dent {t k s q : ℕ} {l : List ℕ} (yt : y < t) (tm : t ≤ m) (k0 : y < k + 1) (k1 : a ≤ k) (k2 : k + 1 ≤ o) (kc : P.D (k + 1) = P.D k - 1) (e : w.p t = P.fin k)
    (no : ∀ s, t < s → s ≤ m → ∀ k', a ≤ k' → k' + 1 ≤ o → P.D (k' + 1) = P.D k' - 1 → w.p s ≠ P.fin k')
    (A : Strokes w s (w.D (t - 1)) (q :: l)) (s1 : s ≤ t - 1) (s2 : t - 1 < s + q) :
    ∃ m', ∃ w' : Walk m', ∃ y' K, Full P g a o Dead σ w' y' ∧ P.D (y' - 1) < w'.D y' ∧ Strokes w' y' (w'.D y') (1 :: K :: l) ∧ 2 ≤ K ∧ K + t + 1 = s + q := by
  have C := L.toChain; have S := F.toSt
  have on := C.o_lt; have ay := S.a_lt
  have far := F.tip_far L tm k1 k2 e
  obtain ⟨D1, D2, k3, D3, D4, e1⟩ := F.ahead_dir L yt tm k0 k1 k2 kc e
  obtain ⟨w', F', D'⟩ := F.ahead_tip L yt tm k0 k1 k2 kc e
  have D5 : w.D (t + 1 + 1) = P.D k - 1 := by
    rcases S.right (t + 1) (by omega) (by omega) with r | r
    · omega
    · exfalso
      have a1 := w.step (t + 1) (by omega)
      have a2 := w.step (t + 1 + 1) (by omega)
      have a3 := P.step (k + 2) (by omega)
      rw [D4, e1] at a1
      rw [D3] at a3
      have e3 : w.p (t + 1 + 1) = P.p (k + 2 + 1) + u (P.D k) := by rw [a1, a3]; exact add_right_comm _ _ _
      have e4 : w.p (t + 1) = P.p (k + 2 + 1) + u (P.D k + 1) := by
        have v := (u_mid (P.p (k + 2)) (P.D k - 1)).1
        rw [show P.D k - 1 + 2 = P.D k + 1 by ring, show P.D k - 1 + 1 = P.D k by ring, ← a3] at v
        rw [e1]; exact v.symm
      have v := (u_mid (P.p (k + 2 + 1)) (P.D k - 2)).2
      rw [show P.D k - 2 + 2 = P.D k by ring, show P.D k - 2 + 1 = P.D k - 1 by ring] at v
      rw [r, D4, e3, show P.D k - 1 - 1 = P.D k - 2 by ring, v] at a2
      rcases F.pace L (κ := k + 2 + 1) (s := t + 1 + 1) (c := P.D k) (by omega) k3 D3 (by omega) (by omega) e3 e4 with ⟨h, h'⟩ | h
      · have a4 := P.step (k + 2 + 1) (by omega)
        rw [h, ← a2] at a4
        exact S.off _ _ h' (by omega) (by omega) a4
      · refine no (t + 1 + 1 + 1) (by omega) (by omega) (k + 2) (by omega) k3 (by rw [h, D3]; ring) ?_
        rw [a2, ← D3]; rfl
  have x1 := A.same (r := t) (by omega) (by omega) (by omega)
  have x2 := A.same (r := t + 1) (by omega) (by omega) (by omega)
  have x3 := A.same (r := t + 1 + 1) (by omega) (by omega) (by omega)
  have b := A.2.2.sum
  have e0 : w'.D (k + 2) = P.D k := D' 0 (by omega)
  have Dr : ∀ r, 1 ≤ r → r < m - t → w'.D (k + 2 + r) = w.D (t + r) := fun r r1 r2 => by rw [D' r r2, if_neg (by omega)]
  have A2 := A.2.2
  rw [D1] at A2
  refine ⟨_, w', k + 2, s + q - t - 1, F', by rw [e0]; change P.D (k + 1) < _; omega, ?_, by omega, by omega⟩
  rw [e0]
  refine ⟨le_rfl, fun r r1 r2 => ?_, by omega, fun r r1 r2 => ?_, A2.move (by omega) (fun κ hκ => ?_)⟩
  · rw [show r = k + 2 by omega]; exact e0
  · have := Dr (r - (k + 2)) (by omega) (by omega)
    rw [show k + 2 + (r - (k + 2)) = r by omega] at this
    rw [this, A.2.1 _ (by omega) (by omega), D1]
  · have := Dr (s + q - t + κ) (by omega) (by omega)
    rw [show k + 2 + (s + q - t + κ) = k + 2 + 1 + (s + q - t - 1) + κ by omega, show t + (s + q - t + κ) = s + q + κ by omega] at this
    exact this

/-- **Straight on at the last contact**: the new plan has no contact, and the procedure ends. -/
theorem finish {l : List ℕ} (A : Strokes w y (w.D y) l) {k : ℕ} (hy : y = k + 2) (k1 : a ≤ k) (kc : P.D (k + 1) = P.D k - 1) (tm : y + 1 < m) (e : w.p (y + 1) = P.fin k)
    (h1 : w.D (y + 1) = P.D k) (h0 : w.D y = P.D k + 1) (last : ∀ s, y + 1 < s → ¬ TipAt P a o w y s ∧ ¬ OverAt P a o w y s) :
    ∃ m', ∃ w' : Walk m', ∃ y' q r, Full P g a o Dead σ w' y' ∧ P.D (y' - 1) = w'.D y' ∧ Strokes w' y' (w'.D y') ((q + 1) :: r) ∧ Clean P a o w' y' ∧ l = 1 :: q :: r := by
  have C := L.toChain; have S := F.toSt
  have yo := S.y_le
  obtain ⟨w', F', D'⟩ := F.straight L hy k1 kc tm e h1
  have e0 : w'.D (k + 1) = P.D k := D' 0 (by omega)
  have Dr : ∀ r, 1 ≤ r → r < m - y → w'.D (k + 1 + r) = w.D (y + r) := fun r r1 r2 => by rw [D' r r2, if_neg (by omega)]
  have pr : ∀ r, 1 ≤ r → r ≤ m - y → w'.p (k + 1 + r) = w.p (y + r) := by
    intro r r1
    induction r, r1 using Nat.le_induction with
    | base => intro _; rw [w'.step (k + 1) (by omega), F'.same_p _ le_rfl, e0, e]; rfl
    | succ r h ih =>
      intro r2
      rw [show k + 1 + (r + 1) = k + 1 + r + 1 by omega, w'.step _ (by omega), ih (by omega), Dr r h (by omega), show y + (r + 1) = y + r + 1 by omega, w.step _ (by omega)]
  have cl : Clean P a o w' (k + 1) := by
    intro t'
    constructor
    · rintro ⟨a1, a2, k', b1, b2, b3, b4, b5⟩
      obtain ⟨r, rfl⟩ : ∃ r, t' = k + 1 + r := ⟨t' - (k + 1), by omega⟩
      rw [pr r (by omega) (by omega)] at b4
      by_cases hr : r = 1
      · subst hr
        rw [e] at b4
        by_cases hk : k' = k
        · subst hk; have := b5 rfl rfl; omega
        · rcases Nat.lt_or_ge k k' with h | h
          · exact L.ends_ne k k' k1 h b2 (by omega) (by omega) b4
          · exact L.ends_ne k' k b1 (by omega) (by omega) (by omega) (by omega) b4.symm
      · exact (last (y + r) (by omega)).1 ⟨by omega, by omega, k', b1, b2, b3, b4, fun h => by omega⟩
    · rintro ⟨a1, a2, b1, b2⟩
      obtain ⟨r, rfl⟩ : ∃ r, t' = k + 1 + r := ⟨t' - (k + 1), by omega⟩
      have z1 := Dr r (by omega) (by omega)
      by_cases hr : r = 1
      · subst hr
        rw [z1, h1, show k + 1 + 1 - 1 = k + 1 by omega, e0] at b1; omega
      · have z2 := Dr (r - 1) (by omega) (by omega)
        rw [show k + 1 + (r - 1) = k + 1 + r - 1 by omega, show y + (r - 1) = y + r - 1 by omega] at z2
        rw [z1, z2] at b1
        rw [z2, pr r (by omega) (by omega)] at b2
        exact (last (y + r) (by omega)).2 ⟨by omega, by omega, b1, b2⟩
  cases l with
  | nil => have h : y = m := A; omega
  | cons q₀ l =>
    obtain rfl : q₀ = 1 := by
      have := A.1
      by_contra h
      have := A.2.1 (y + 1) (by omega) (by omega); omega
    cases l with
    | nil => have h : y + 1 = m := A.2.2; omega
    | cons q r =>
      have B := A.2.2
      have b := B.2.2.sum
      have B1 := B.1
      refine ⟨_, w', k + 1, q, r, F', by rw [e0]; rfl, ⟨by omega, fun ρ r1 r2 => ?_, ?_⟩, cl, rfl⟩
      · rcases Nat.eq_or_lt_of_le r1 with h | h
        · rw [← h]
        · have := Dr (ρ - (k + 1)) (by omega) (by omega)
          rw [show k + 1 + (ρ - (k + 1)) = ρ by omega, B.2.1 _ (by omega) (by omega)] at this
          omega
      · have B2 := B.2.2
        rw [show w.D y - 1 - 1 = w'.D (k + 1) - 1 by omega] at B2
        refine B2.move (by omega) (fun κ hκ => ?_)
        have := Dr (q + 1 + κ) (by omega) (by omega)
        rwa [show k + 1 + (q + 1 + κ) = k + 1 + (q + 1) + κ by omega, show y + (q + 1 + κ) = y + 1 + q + κ by omega] at this

/-- **The last contact is a tip.** -/
theorem tip_out {l : List ℕ} (A : Strokes w y (w.D y) l) {ex : ℕ} (hz : ex = 0 ∨ ex = 1 ∧ P.D (y - 1) = w.D y ∧ ∀ k, y ≤ k → k + 1 ≤ o → P.D (k + 1) = P.D k - 1 → w.p (y + 2) ≠ P.fin k) {t : ℕ} (T : TipAt P a o w y t)
    (last : ∀ s, t < s → ¬ TipAt P a o w y s ∧ ¬ OverAt P a o w y s) : Turned P g a o Dead σ y ex l := by
  have C := L.toChain; have S := F.toSt
  have on := C.o_lt; have yo := S.y_le; have ay := S.a_lt
  have T0 := T
  obtain ⟨yt, tm, k, k1, k2, kc, e, nt⟩ := T
  have far := F.tip_far L tm k1 k2 e
  have no : ∀ s, t < s → s ≤ m → ∀ k', a ≤ k' → k' + 1 ≤ o → P.D (k' + 1) = P.D k' - 1 → w.p s ≠ P.fin k' :=
    fun s h1 h2 k' a1 a2 a3 a4 => (last s h1).1 ⟨by omega, h2, k', a1, a2, a3, a4, fun h => by omega⟩
  have later : ∀ j, t < j → ∀ y', a < y' → y' < y → P.D y' = P.D (y' - 1) - 1 → ∀ r, j ≤ r → r ≤ m → w.p r ≠ P.fin (y' - 1) :=
    fun j hj y' h1 h2 h3 r r1 r2 => no r (by omega) r2 (y' - 1) (by omega) (by omega) (by rw [show y' - 1 + 1 = y' by omega]; exact h3)
  have ct := C.turns (y - 1) (by omega) (by omega)
  rw [show y - 1 + 1 = y by omega] at ct
  have lf := S.left
  have sy := w.step y (by omega)
  rw [S.same_p y le_rfl] at sy
  -- the first node behind a start at a tip is this tip and no other one
  have own1 : P.D (y - 1) = w.D y → t = y + 1 → False := by
    intro z1 ty
    rw [← z1] at sy
    have cy : P.D (y - 1 + 1) = P.D (y - 1) - 1 := by rw [show y - 1 + 1 = y by omega]; omega
    have e' : P.fin (y - 1) = P.fin k := by
      rw [← e, ty, sy]; unfold Walk.fin; rw [show y - 1 + 1 = y by omega]
    by_cases hk : k = y - 1
    · have := nt ty (by omega); rw [hk] at this; omega
    · rcases Nat.lt_or_ge k (y - 1) with h | h
      · exact L.ends_ne k (y - 1) k1 h (by omega) (by omega) (by omega) e'.symm
      · exact L.ends_ne (y - 1) k (by omega) (by omega) k2 (by omega) (by omega) e'
  have ex2 : y + 1 + ex ≤ t := by
    rcases hz with h | ⟨h, h1, -⟩
    · omega
    · by_contra h'; exact own1 h1 (by omega)
  rcases Nat.lt_trichotomy (k + 1) y with h | h | h
  · obtain ⟨pre, q, l', el, s1, s2, As⟩ := A.at_ t yt.le (by omega)
    have s0 : pre = [] → pre.sum = 0 := fun hp => by rw [hp]; rfl
    rcases F.old_tip L yt (by omega) k1 h kc e with ⟨o1, o2, o3, o4⟩ | ⟨o1, o2, o3⟩ | ⟨o1, o2, o3⟩
    · right
      subst o3
      exact F.finish L A o4 k1 kc (by omega) e o1 (by rw [Nat.add_sub_cancel] at o2; exact o2) last
    · left
      obtain ⟨m', w', y', l₂, F', y1, lf', -, A', sl⟩ := F.slid L (t₀ := t - 1) As (by omega) (by omega) (by omega) o3
        ⟨t - 1, le_rfl, by omega, k + 1, by omega, by rw [show t - 1 + 1 = t by omega]; exact o2⟩ (fun y' i h1 h2 _ _ _ h3 => later _ s2 y' h1 h2 h3)
      exact ⟨m', w', y', l₂, F', lf', A', pre, q, l', _, el, fun hp => by have := s0 hp; omega, by omega, Or.inl ⟨y1, sl⟩⟩
    · left
      obtain ⟨m', w', y', l₂, F', y1, lf', -, A', sl⟩ := F.slid L (t₀ := t) As (by omega) (by omega) (by omega) (Or.inl rfl)
        ⟨t, le_rfl, s2, k + 1, by omega, o2⟩ (fun y' i h1 h2 _ _ _ h3 => later _ s2 y' h1 h2 h3)
      exact ⟨m', w', y', l₂, F', lf', A', pre, q, l', _, el, fun hp => by have := s0 hp; omega, by omega, Or.inl ⟨y1, sl⟩⟩
  · exfalso
    subst h
    rcases lt_or_ge (P.D k) (w.D (k + 1)) with h' | h'
    · exact F.own h' kc t yt tm e
    · have h2 : w.D (k + 1) = P.D k := by omega
      rw [h2] at sy
      have := w.index_eq tm (by omega) (e.trans sy.symm)
      have := nt this rfl
      omega
  · left
    obtain ⟨D1, D2, k3, D3, D4, e1⟩ := F.ahead_dir L yt tm h k1 k2 kc e
    rcases Nat.eq_or_lt_of_le (show y + 1 ≤ t from yt) with ty | ty
    · -- one edge before the tip: the plan starts one node earlier
      have ex0 : ex = 0 := by omega
      subst ty
      rw [Nat.add_sub_cancel] at D1
      cases l with
      | nil => have h : y = m := A; omega
      | cons q l =>
        have q1 := A.1
        have yq := A.same (r := y + 1) (by omega) (by omega) (by omega)
        have tn := w.turn (y - 1) (by omega)
        rw [show y - 1 + 1 = y by omega, S.same_D (y - 1) (by omega)] at tn
        rw [D1] at sy
        have sy' := sy.symm.trans e
        change P.p y + u (P.D k - 1) = P.p (k + 1) + u (P.D k) at sy'
        have hit : P.p (y - 1) = w.p (y + 1) + u (w.D y + 2) := by
          have c3 : P.D (y - 1) = P.D k - 1 ∨ P.D (y - 1) = P.D k - 2 ∨ P.D (y - 1) = P.D k - 3 := by omega
          rcases c3 with c | c | c
          · exact absurd (own1 (by omega) rfl) not_false
          · exfalso
            -- the edge of the older line leads to the corner
            have v := (u_mid (P.p y) (P.D k - 2)).1
            rw [show P.D k - 2 + 2 = P.D k by ring, show P.D k - 2 + 1 = P.D k - 1 by ring, sy'] at v
            have v' : P.p y + u (P.D k - 2) = P.p (k + 1) := add_right_cancel v
            by_cases hc : P.D y = P.D (y - 1)
            · have s3 := P.step y (by omega)
              rw [hc, c, v'] at s3
              have := P.index_eq (by omega) (by omega) s3
              rw [show y = k by omega] at hc c
              omega
            · refine L.ends_ (y - 1) (by omega) (by omega) (by rw [show y - 1 + 1 = y by omega]; exact hc) (k + 1) k2 ?_
              unfold Walk.fin; rw [show y - 1 + 1 = y by omega, c]; exact v'.symm
          · have s3 := P.step (y - 1) (by omega)
            rw [show y - 1 + 1 = y by omega, c] at s3
            have v := (u_mid (P.p y) (P.D k - 1)).1
            rw [show P.D k - 1 + 1 = P.D k by ring] at v
            rw [sy, D1, v, s3]; exact (u_opp (by omega)).symm
        obtain ⟨m', w', y', l₂, F', y1, lf', -, A', sl⟩ := F.slid L (t₀ := y) A le_rfl (by omega) (by omega) (Or.inl rfl)
          ⟨y, le_rfl, by omega, y - 1, by omega, hit⟩ (fun y' i h1 h2 _ _ _ h3 => later _ yq y' h1 h2 h3)
        exact ⟨m', w', y', l₂, F', lf', A', [], q, l, _, rfl, fun _ => by omega, by omega, Or.inl ⟨y1, sl⟩⟩
    · obtain ⟨pre, q, l', el, s1, s2, As⟩ := A.at_ (t - 1) (by omega) (by omega)
      have s0 : pre = [] → pre.sum = 0 := fun hp => by rw [hp]; rfl
      obtain ⟨m', w', y', K, F', lf', A', K2, K3⟩ := F.dent L yt tm h k1 k2 kc e no As s1 s2
      have ex3 : y + 2 + ex ≤ t := by
        rcases hz with h' | ⟨h', -, h1⟩
        · omega
        · by_contra h''
          exact h1 k (by omega) k2 kc (by rw [show y + 2 = t by omega]; exact e)
      exact ⟨m', w', y', _, F', lf', A', pre, q, l', K + 3, el, fun hp => by have := s0 hp; omega, by omega, Or.inr ⟨K, K2, le_rfl, rfl⟩⟩

end Full

end KagomeFront
