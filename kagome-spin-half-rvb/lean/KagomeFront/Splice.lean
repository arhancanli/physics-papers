/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.NewRay

/-! # The new board of step (b)

`Splice.walk`: a new base path, a part of the old path from the node `a'` on (the chain and the plan up to its last corner) and a straight last ray are one self-avoiding path.
`Board.Turn.board`: it is a board for the final direction `g + 1`.  The hypotheses that ask for something are the fields `s1`, `s2`, `s3` of `Splice`; they are proved in Turned.lean. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

section

variable {n A : ℕ} (w : Walk n) (b : Walk A) (a' m : ℕ) (d : ℤ)

def spP (i : ℕ) : ℤ × ℤ := if i < A then b.p i else if i ≤ A + m then w.p (a' + (i - A)) else w.p (a' + m) + ku (i - (A + m)) d

def spD (i : ℕ) : ℤ := if i < A then b.D i else if i < A + m then w.D (a' + (i - A)) else d

theorem spP_mid {j : ℕ} (h : j ≤ m) : spP w b a' m d (A + j) = w.p (a' + j) := by
  unfold spP; rw [if_neg (by omega), if_pos (by omega), show A + j - A = j by omega]

theorem spP_ray (t : ℕ) : spP w b a' m d (A + m + t) = w.p (a' + m) + ku t d := by
  rcases Nat.eq_zero_or_pos t with rfl | h
  · rw [ku_zero, Nat.add_zero]; exact spP_mid w b a' m d le_rfl
  · unfold spP; rw [if_neg (by omega), if_neg (by omega), show A + m + t - (A + m) = t by omega]

theorem spP_base (join : b.p A = w.p a') {i : ℕ} (h : i ≤ A) : spP w b a' m d i = b.p i := by
  rcases Nat.lt_or_ge i A with h' | h'
  · unfold spP; rw [if_pos h']
  · have e : i = A := by omega
    have := spP_mid w b a' m d (j := 0) (Nat.zero_le _)
    rw [Nat.add_zero, Nat.add_zero] at this
    rw [e, this, join]

theorem spD_base {i : ℕ} (h : i < A) : spD w b a' m d i = b.D i := by unfold spD; rw [if_pos h]

theorem spD_mid {j : ℕ} (h : j < m) : spD w b a' m d (A + j) = w.D (a' + j) := by
  unfold spD; rw [if_neg (by omega), if_pos (by omega), show A + j - A = j by omega]

theorem spD_ray (t : ℕ) : spD w b a' m d (A + m + t) = d := by unfold spD; rw [if_neg (by omega), if_neg (by omega)]

/-- a node of the new path lies on the base path, on the old part or on the new ray -/
theorem sp_where (A m i : ℕ) : i < A ∨ (∃ j, j ≤ m ∧ i = A + j) ∨ ∃ t, 1 ≤ t ∧ i = A + m + t := by
  rcases Nat.lt_or_ge i A with h | h
  · exact Or.inl h
  · rcases Nat.lt_or_ge (A + m) i with h' | h'
    · exact Or.inr (Or.inr ⟨i - (A + m), by omega, by omega⟩)
    · exact Or.inr (Or.inl ⟨i - A, by omega, by omega⟩)

theorem ku_inj {P : ℤ × ℤ} {d : ℤ} {t t' : ℕ} (h : P + ku t d = P + ku t' d) : t = t' := by
  have h1 := (adv_ku_self d P t).1
  have h2 := (adv_ku_self d P t').1
  rw [h] at h1; omega

/-- the three pieces fit together -/
structure Splice : Prop where
  A1 : 1 ≤ A
  m1 : 1 ≤ m
  hm : a' + m ≤ n
  join : b.p A = w.p a'
  t1 : -2 ≤ w.D a' - b.D (A - 1) ∧ w.D a' - b.D (A - 1) ≤ 2
  t2 : -2 ≤ d - w.D (a' + m - 1) ∧ d - w.D (a' + m - 1) ≤ 2
  /-- the new base path does not meet the old part -/
  s1 : ∀ i j : ℕ, i < A → j ≤ m → b.p i ≠ w.p (a' + j)
  /-- the new ray does not meet the new base path -/
  s2 : ∀ i t : ℕ, i < A → 1 ≤ t → b.p i ≠ w.p (a' + m) + ku t d
  /-- the new ray does not meet the old part -/
  s3 : ∀ j t : ℕ, j < m → 1 ≤ t → w.p (a' + j) ≠ w.p (a' + m) + ku t d

end

variable {n A : ℕ} {w : Walk n} {b : Walk A} {a' m : ℕ} {d : ℤ}

/-- the new path -/
def Splice.walk (S : Splice w b a' m d) (M : ℕ) : Walk (A + m + M) where
  p := spP w b a' m d
  D := spD w b a' m d
  step i hi := by
    rcases Nat.lt_or_ge i A with h | h
    · rw [spP_base w b a' m d S.join (show i + 1 ≤ A by omega), spP_base w b a' m d S.join h.le, spD_base w b a' m d h]; exact b.step i h
    · obtain ⟨j, rfl⟩ : ∃ j, i = A + j := ⟨i - A, by omega⟩
      rcases Nat.lt_or_ge j m with h' | h'
      · rw [show A + j + 1 = A + (j + 1) by omega, spP_mid w b a' m d (show j + 1 ≤ m by omega), spP_mid w b a' m d h'.le, spD_mid w b a' m d h']
        exact w.step (a' + j) (by have := S.hm; omega)
      · obtain ⟨t, rfl⟩ : ∃ t, j = m + t := ⟨j - m, by omega⟩
        rw [show A + (m + t) + 1 = A + m + (t + 1) by omega, show A + (m + t) = A + m + t by omega, spP_ray, spP_ray, spD_ray]
        exact (ku_succ t d _).symm
  simple i j hij hj := by
    rcases sp_where A m i with hi | ⟨i', i1, rfl⟩ | ⟨i', i1, rfl⟩ <;> rcases sp_where A m j with hj' | ⟨j', j1, rfl⟩ | ⟨j', j1, rfl⟩
    · rw [spP_base w b a' m d S.join hi.le, spP_base w b a' m d S.join hj'.le]; exact b.simple i j hij hj'.le
    · rw [spP_base w b a' m d S.join hi.le, spP_mid w b a' m d j1]; exact S.s1 i j' hi j1
    · rw [spP_base w b a' m d S.join hi.le, spP_ray]; exact S.s2 i j' hi j1
    · omega
    · rw [spP_mid w b a' m d i1, spP_mid w b a' m d j1]; exact w.simple _ _ (by omega) (by have := S.hm; omega)
    · rw [spP_mid w b a' m d i1, spP_ray]
      rcases Nat.lt_or_ge i' m with h | h
      · exact S.s3 i' j' h j1
      · intro e
        rw [show i' = m by omega] at e
        have := ku_inj (t := 0) (t' := j') (by rw [ku_zero]; exact e)
        omega
    · omega
    · omega
    · rw [spP_ray, spP_ray]; intro e; have := ku_inj e; omega
  turn i hi := by
    rcases Nat.lt_or_ge (i + 1) A with h | h
    · rw [spD_base w b a' m d h, spD_base w b a' m d (show i < A by omega)]; exact b.turn i h
    · rcases Nat.lt_or_ge i A with h1 | h1
      · have e := spD_mid w b a' m d (j := 0) S.m1
        rw [Nat.add_zero, Nat.add_zero] at e
        rw [show i + 1 = A by omega, e, spD_base w b a' m d h1, show i = A - 1 by omega]; exact S.t1
      · obtain ⟨j, rfl⟩ : ∃ j, i = A + j := ⟨i - A, by omega⟩
        rcases Nat.lt_or_ge (j + 1) m with h' | h'
        · rw [show A + j + 1 = A + (j + 1) by omega, spD_mid w b a' m d h', spD_mid w b a' m d (show j < m by omega)]
          exact w.turn (a' + j) (by have := S.hm; omega)
        · rcases Nat.lt_or_ge j m with h2 | h2
          · have e := spD_ray w b a' m d 0
            rw [Nat.add_zero] at e
            rw [show A + j + 1 = A + m by omega, e, spD_mid w b a' m d h2, show a' + j = a' + m - 1 by omega]; exact S.t2
          · obtain ⟨t, rfl⟩ : ∃ t, j = m + t := ⟨j - m, by omega⟩
            rw [show A + (m + t) + 1 = A + m + (t + 1) by omega, show A + (m + t) = A + m + t by omega, spD_ray, spD_ray]; omega

/-- **Data of step (b)**: `a'` first node of the new chain, `a' + m` last corner of the old plan, `M` length of the new last ray, `b` new base path -/
structure Board.Turn (B : Board) {A : ℕ} (b : Walk A) (a' m M : ℕ) : Prop where
  sp : Splice B.Γ b a' m (B.g + 1)
  ao : a' ≤ B.o
  oc : B.o ≤ a' + m
  cn : a' + m < B.n
  M1 : 1 ≤ M
  corner : B.o < a' + m → B.Γ.D (a' + m - 1) = B.g + 1
  back : ∀ i, i ≤ A → advance (B.g + 1) (b.p 0) ≤ advance (B.g + 1) (b.p i)
  slit : ∀ i, i ≤ A → advance (B.g + 1) (b.p i) ≤ advance (B.g + 1) (b.p A)
  deep : ∀ j, j ≤ m → advance (B.g + 1) (b.p 0) ≤ advance (B.g + 1) (B.Γ.p (a' + j))
  far : ∀ j, j ≤ m → advance (B.g + 1) (B.Γ.p (a' + j)) < advance (B.g + 1) (B.Γ.p (a' + m)) + M

namespace Board.Turn

variable {B : Board} {b : Walk A} {M : ℕ}

theorem mid (T : B.Turn b a' m M) {j : ℕ} (h : j ≤ m) : (T.sp.walk M).p (A + j) = B.Γ.p (a' + j) := spP_mid B.Γ b a' m _ h

theorem midD (T : B.Turn b a' m M) {j : ℕ} (h : j < m) : (T.sp.walk M).D (A + j) = B.Γ.D (a' + j) := spD_mid B.Γ b a' m _ h

theorem ray (T : B.Turn b a' m M) (t : ℕ) : (T.sp.walk M).p (A + m + t) = B.Γ.p (a' + m) + ku t (B.g + 1) := spP_ray B.Γ b a' m _ t

theorem rayD (T : B.Turn b a' m M) (t : ℕ) : (T.sp.walk M).D (A + m + t) = B.g + 1 := spD_ray B.Γ b a' m _ t

theorem old (T : B.Turn b a' m M) {i : ℕ} (h : i ≤ A) : (T.sp.walk M).p i = b.p i := spP_base B.Γ b a' m _ T.sp.join h

/-- **The new board.** -/
def board (T : B.Turn b a' m M) : Board where
  g := B.g + 1
  n := A + m + M
  a := A
  o := A + (B.o - a')
  Γ := T.sp.walk M
  a_pos := T.sp.A1
  a_le := by omega
  o_lt := by have := T.oc; have := T.M1; have := T.ao; omega
  right k h1 h2 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = A + j := ⟨k - A, by omega⟩
    have h3 := T.ao; have h4 := T.oc; have h5 := T.cn
    rcases Nat.lt_or_ge (j + 1) m with h | h
    · rw [show A + j + 1 = A + (j + 1) by omega, T.midD h, T.midD (show j < m by omega)]
      exact B.right (a' + j) (by omega) (by omega)
    · rcases Nat.lt_or_ge j m with h' | h'
      · have e := T.rayD 0
        rw [Nat.add_zero] at e
        rw [show A + j + 1 = A + m by omega, e, T.midD h', show a' + j = a' + m - 1 by omega, T.corner (by omega)]
        exact Or.inl rfl
      · obtain ⟨t, rfl⟩ : ∃ t, j = m + t := ⟨j - m, by omega⟩
        rw [show A + (m + t) + 1 = A + m + (t + 1) by omega, show A + (m + t) = A + m + t by omega, T.rayD, T.rayD]
        exact Or.inl rfl
  last k h := by
    have := T.M1
    obtain ⟨t, rfl⟩ : ∃ t, k = A + m + t := ⟨k - (A + m), by omega⟩
    exact T.rayD t
  target i hi := by
    have e := (adv_ku_self (B.g + 1) (B.Γ.p (a' + m)) M).1
    rw [T.ray M, e]
    rcases sp_where A m i with h | ⟨j, j1, rfl⟩ | ⟨t, t1, rfl⟩
    · rw [T.old h.le]
      have h1 := T.slit i h.le
      have h2 := T.far 0 (Nat.zero_le _)
      rw [T.sp.join] at h1
      rw [Nat.add_zero] at h2
      omega
    · rw [T.mid j1]; exact T.far j j1
    · rw [T.ray t, (adv_ku_self (B.g + 1) (B.Γ.p (a' + m)) t).1]; omega
  base i hi := by
    rw [T.old (Nat.zero_le _)]
    rcases sp_where A m i with h | ⟨j, j1, rfl⟩ | ⟨t, t1, rfl⟩
    · rw [T.old h.le]; exact T.back i h.le
    · rw [T.mid j1]; exact T.deep j j1
    · rw [T.ray t, (adv_ku_self (B.g + 1) (B.Γ.p (a' + m)) t).1]
      have := T.deep m le_rfl; omega
  slit i hi := by rw [T.old hi, T.old le_rfl]; exact T.slit i hi

end Board.Turn

end KagomeFront
