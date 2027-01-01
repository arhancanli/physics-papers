/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Paths

/-! # Long rays (the geometric part of Lemma 8.4)

`F` has a long ray of direction `e`, and `N` has a ray of direction `e`; behind it there is nothing or one more ray of direction `e - 1`.
`σ = advance (e + 1)` is the number `s` of the paper.  If everything of `N` before its ray of direction `e` has a smaller `σ` than the end of the long ray of `F`,
and the ray of `N` goes at least as far as this end, then both rays may be made longer by the same number `q` of edges: the test is still passed. -/

namespace KagomeFront

theorem node_append_left : ∀ (X Z : List ℤ) (P : ℤ × ℤ) (t : ℕ), t ≤ X.length → node P (X ++ Z) t = node P X t
  | [], Z, P, t, h => by obtain rfl : t = 0 := by simpa using h
                         simp
  | d :: X, Z, P, 0, _ => by simp
  | d :: X, Z, P, t + 1, h => by
    simp only [List.length_cons] at h
    simpa [node] using node_append_left X Z (P + u d) t (by omega)

theorem node_append_right : ∀ (X Z : List ℤ) (P : ℤ × ℤ) (t : ℕ), node P (X ++ Z) (X.length + t) = node (node P X X.length) Z t
  | [], Z, P, t => by simp
  | d :: X, Z, P, t => by
    have := node_append_right X Z (P + u d) t
    rw [List.length_cons, show X.length + 1 + t = X.length + t + 1 by omega]
    simpa [node] using this

theorem node_shift (v : ℤ × ℤ) : ∀ (Z : List ℤ) (P : ℤ × ℤ) (t : ℕ), node (P + v) Z t = node P Z t + v
  | [], P, 0 => by simp
  | [], P, t + 1 => by simp [node]
  | d :: Z, P, 0 => by simp
  | d :: Z, P, t + 1 => by
    have := node_shift v Z (P + u d) t
    simp only [node]
    rw [← this]
    congr 1
    exact add_right_comm P v (u d)

/-- `k` steps of direction `e` -/
def ku (k : ℕ) (e : ℤ) : ℤ × ℤ := ((k : ℤ) * ux e, (k : ℤ) * uy e)

theorem ku_zero (e : ℤ) (P : ℤ × ℤ) : P + ku 0 e = P := by
  apply Prod.ext <;> simp [ku]

theorem ku_succ (k : ℕ) (e : ℤ) (P : ℤ × ℤ) : P + ku k e + u e = P + ku (k + 1) e := by
  apply Prod.ext
  · change P.1 + (k : ℤ) * ux e + ux e = P.1 + ((k + 1 : ℕ) : ℤ) * ux e
    push_cast; ring
  · change P.2 + (k : ℤ) * uy e + uy e = P.2 + ((k + 1 : ℕ) : ℤ) * uy e
    push_cast; ring

theorem node_replicate (e : ℤ) (q : ℕ) (P : ℤ × ℤ) : ∀ k, k ≤ q → node P (List.replicate q e) k = P + ku k e
  | 0, _ => by rw [node_zero, ku_zero]
  | k + 1, h => by
    rw [node_succ _ _ _ (by rw [List.length_replicate]; omega), node_replicate e q P k (by omega), ← ku_succ]
    congr 2
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left (by omega)]
    rfl

theorem adv_mul (g : ℤ) (k : ℤ) (x y : ℤ) : adv g (k * x) (k * y) = k * adv g x y := by
  unfold adv
  split_ifs <;> ring

theorem advance_add (g : ℤ) (P Q : ℤ × ℤ) : advance g (P + Q) = advance g P + advance g Q := adv_add g P.1 P.2 Q.1 Q.2

theorem advance_ku (g e : ℤ) (k : ℕ) (P : ℤ × ℤ) : advance g (P + ku k e) = advance g P + (k : ℤ) * adv g (ux e) (uy e) := by
  rw [advance_add]
  congr 1
  exact adv_mul g k (ux e) (uy e)

theorem adv_values (e : ℤ) : adv (e + 1) (ux e) (uy e) = 1 ∧ adv (e + 1) (ux (e - 1)) (uy (e - 1)) = 0 ∧ adv (e + 2) (ux e) (uy e) = 0 ∧
    adv e (ux e) (uy e) = 1 ∧ adv (e - 1) (ux e) (uy e) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold adv; rcases u_cases e with k | k | k | k | k | k <;> split_ifs <;> omega
  · unfold adv; rcases u_cases (e - 1) with k | k | k | k | k | k <;> split_ifs <;> omega
  · unfold adv; rcases u_cases e with k | k | k | k | k | k <;> split_ifs <;> omega
  · unfold adv; rcases u_cases e with k | k | k | k | k | k <;> split_ifs <;> omega
  · unfold adv; rcases u_cases e with k | k | k | k | k | k <;> split_ifs <;> omega

theorem adv_le_one (g d : ℤ) : adv g (ux d) (uy d) ≤ 1 := by
  unfold adv
  rcases u_cases d with k | k | k | k | k | k <;> split_ifs <;> omega

theorem getD_left (X Z : List ℤ) {t : ℕ} (h : t < X.length) : (X ++ Z).getD t 0 = X.getD t 0 := by
  rw [List.getD_append _ _ _ _ h]

theorem getD_right (X Z : List ℤ) (t : ℕ) : (X ++ Z).getD (X.length + t) 0 = Z.getD t 0 := by
  rw [List.getD_append_right _ _ _ _ (by omega)]; congr 1; omega

theorem getD_replicate' (e : ℤ) {q t : ℕ} (h : t < q) : (List.replicate q e).getD t 0 = e := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left h]; rfl

/-- how a path changes when `q` steps of direction `e` are inserted behind its first `m` steps -/
structure Longer (m : ℕ) (e : ℤ) (q : ℕ) (p : ℕ → ℤ × ℤ) (D : ℕ → ℤ) (p' : ℕ → ℤ × ℤ) (D' : ℕ → ℤ) : Prop where
  p1 : ∀ t, t ≤ m → p' t = p t
  p2 : ∀ k, k ≤ q → p' (m + k) = p m + ku k e
  p3 : ∀ j, p' (m + q + j) = p (m + j) + ku q e
  D1 : ∀ t, t < m → D' t = D t
  D2 : ∀ k, k < q → D' (m + k) = e
  D3 : ∀ j, D' (m + q + j) = D (m + j)

theorem longer (X Y : List ℤ) (e : ℤ) (q : ℕ) (P : ℤ × ℤ) :
    Longer X.length e q (node P (X ++ Y)) (fun t => (X ++ Y).getD t 0) (node P (X ++ (List.replicate q e ++ Y)))
      (fun t => (X ++ (List.replicate q e ++ Y)).getD t 0) where
  p1 t ht := by rw [node_append_left _ _ _ _ ht, node_append_left _ _ _ _ ht]
  p2 k hk := by rw [node_append_right, node_append_left _ _ _ _ (by simpa using hk), node_replicate _ _ _ _ hk, node_append_left _ _ _ _ le_rfl]
  p3 j := by
    rw [show X.length + q + j = X.length + (q + j) by omega, node_append_right, node_append_right]
    have := node_append_right (List.replicate q e) Y (node P X X.length) j
    rw [List.length_replicate, node_replicate _ _ _ _ le_rfl, node_shift] at this
    exact this
  D1 t ht := by simp only [getD_left _ _ ht]
  D2 k hk := by simp only [getD_right]; rw [getD_left _ _ (by simpa using hk), getD_replicate' e hk]
  D3 j := by
    have := getD_right (List.replicate q e) Y j
    rw [List.length_replicate] at this
    simp only [show X.length + q + j = X.length + (q + j) by omega, getD_right, this]

theorem add_ku_inj {P Q : ℤ × ℤ} {k : ℕ} {e : ℤ} (h : P + ku k e = Q + ku k e) : P = Q := add_right_cancel h

/-- `Fits` for numbers and functions instead of lists -/
structure Test (last : Bool) (n nF : ℕ) (p r : ℕ → ℤ × ℤ) (D E : ℕ → ℤ) : Prop where
  posF : 0 < nF
  posN : 0 < n
  rightF : ∀ t, t + 1 < nF → E (t + 1) = E t ∨ E (t + 1) = E t - 1
  rightN : ∀ t, t + 1 < n → D (t + 1) = D t ∨ D (t + 1) = D t - 1
  simple : ∀ s t, s < t → t ≤ n → p s ≠ p t
  same : D (n - 1) = E (nF - 1)
  arrive : last = false → p n = r nF
  target : last = true → advance (E (nF - 1)) (p n) = advance (E (nF - 1)) (r nF) ∧ ∀ s, s < n → advance (E (nF - 1)) (p s) < advance (E (nF - 1)) (p n)
  beta : ∀ s t, s < n → t < nF → D s = E t → advance (E t + 2) (r t) ≤ advance (E t + 2) (p s)
  gamma : ∀ s t, s < n → t ≤ nF → E 0 < D s → p (s + 1) ≠ r t
  tips : ∀ s, s + 1 < n → D (s + 1) = D s - 1 → ∀ t, t ≤ n → p t ≠ p (s + 1) + u (D s)

theorem fits_iff {last : Bool} {F : List ℤ} {P : ℤ × ℤ} {N : List ℤ} :
    Fits last F P N ↔ Test last N.length F.length (node P N) (node (0, 0) F) (fun t => N.getD t 0) (fun t => F.getD t 0) :=
  ⟨fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ => ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩,
    fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ => ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩⟩

set_option maxHeartbeats 3000000 in
theorem stretch_core {last : Bool} {m my l ly q α : ℕ} {e : ℤ} {p r p' r' : ℕ → ℤ × ℤ} {D E D' E' : ℕ → ℤ} (h : Test last (m + my) (l + ly) p r D E)
    (LN : Longer m e q p D p' D') (LF : Longer l e q r E r' E') (stepN : ∀ t, t < m + my → p (t + 1) = p t + u (D t))
    (stepF : ∀ t, t < l + ly → r (t + 1) = r t + u (E t)) (hα : α < m) (h1 : ∀ t, t < α → e < D t) (h2 : ∀ t, α ≤ t → t < m → D t = e)
    (h3 : ∀ j, j < my → D (m + j) = e - 1) (hXF : 0 < l) (f1 : ∀ t, t < l → e ≤ E t) (f2 : E (l - 1) = e) (f3 : ∀ j, j < ly → E (l + j) = e - 1)
    (near : ∀ t, t ≤ α → advance (e + 1) (p t) < advance (e + 1) (r l)) (far : advance (e + 1) (r l) ≤ advance (e + 1) (p m)) :
    Test last (m + q + my) (l + q + ly) p' r' D' E' := by
  obtain ⟨v1, v2, v3, v4, v5⟩ := adv_values e
  obtain ⟨p1, p2, p3, D1, D2, D3⟩ := LN
  obtain ⟨r1, r2, r3, E1, E2, E3⟩ := LF
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := h
  -- the number σ along `N`
  have up : ∀ k, k ≤ m - α → advance (e + 1) (p m) = advance (e + 1) (p (m - k)) + k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have a1 := ih (by omega)
      have a2 := stepN (m - (k + 1)) (by omega)
      rw [show m - (k + 1) + 1 = m - k by omega, h2 _ (by omega) (by omega)] at a2
      rw [a2, advance_add] at a1
      change _ = _ + adv (e + 1) (ux e) (uy e) + _ at a1
      rw [v1] at a1
      push_cast
      omega
  have low : ∀ t, t ≤ m → advance (e + 1) (p t) ≤ advance (e + 1) (p m) := by
    intro t ht
    rcases Nat.le_total t α with h | h
    · have := near t h; omega
    · have := up (m - t) (by omega)
      rw [show m - (m - t) = t by omega] at this
      omega
  have flat : ∀ j, j ≤ my → advance (e + 1) (p (m + j)) = advance (e + 1) (p m) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have a2 := stepN (m + j) (by omega)
      rw [h3 j (by omega)] at a2
      rw [show m + (j + 1) = m + j + 1 by omega, a2, advance_add, ih (by omega)]
      change _ + adv (e + 1) (ux (e - 1)) (uy (e - 1)) = _
      rw [v2]; omega
  have flatF : ∀ j, j ≤ ly → advance (e + 1) (r (l + j)) = advance (e + 1) (r l) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have a2 := stepF (l + j) (by omega)
      rw [f3 j (by omega)] at a2
      rw [show l + (j + 1) = l + j + 1 by omega, a2, advance_add, ih (by omega)]
      change _ + adv (e + 1) (ux (e - 1)) (uy (e - 1)) = _
      rw [v2]; omega
  -- σ of the new nodes
  have new2 : ∀ k, k ≤ q → advance (e + 1) (p' (m + k)) = advance (e + 1) (p m) + k := by
    intro k hk; rw [p2 k hk, advance_ku, v1]; omega
  have new3 : ∀ j, j ≤ my → advance (e + 1) (p' (m + q + j)) = advance (e + 1) (p m) + q := by
    intro j hj; rw [p3 j, advance_ku, v1, flat j hj]; omega
  have cls : ∀ t, t ≤ m + q + my → t ≤ m ∨ (∃ k, 1 ≤ k ∧ k < q ∧ t = m + k) ∨ ∃ j, j ≤ my ∧ t = m + q + j ∧ (1 ≤ q ∨ 1 ≤ j) := by
    intro t ht
    rcases Nat.lt_or_ge m t with h | h
    · rcases Nat.lt_or_ge t (m + q) with h' | h'
      · exact Or.inr (Or.inl ⟨t - m, by omega, by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨t - (m + q), by omega, by omega, by omega⟩)
    · exact Or.inl h
  have clsD : ∀ t, t < m + q + my → (t < m ∧ D' t = D t ∧ p' t = p t) ∨ (∃ k, k < q ∧ t = m + k ∧ D' t = e ∧ p' t = p m + ku k e) ∨
      ∃ j, j < my ∧ t = m + q + j ∧ D' t = e - 1 ∧ D (m + j) = e - 1 ∧ p' t = p (m + j) + ku q e := by
    intro t ht
    rcases Nat.lt_or_ge t m with h | h
    · exact Or.inl ⟨h, D1 t h, p1 t h.le⟩
    · rcases Nat.lt_or_ge t (m + q) with h' | h'
      · obtain ⟨k, rfl⟩ : ∃ k, t = m + k := ⟨t - m, by omega⟩
        exact Or.inr (Or.inl ⟨k, by omega, rfl, D2 k (by omega), p2 k (by omega)⟩)
      · obtain ⟨j, rfl⟩ : ∃ j, t = m + q + j := ⟨t - (m + q), by omega⟩
        exact Or.inr (Or.inr ⟨j, by omega, rfl, by rw [D3, h3 j (by omega)], h3 j (by omega), p3 j⟩)
  have clsE : ∀ t, t < l + q + ly → (t < l ∧ E' t = E t ∧ r' t = r t) ∨ (∃ k, k < q ∧ t = l + k ∧ E' t = e ∧ r' t = r l + ku k e) ∨
      ∃ j, j < ly ∧ t = l + q + j ∧ E' t = e - 1 ∧ E (l + j) = e - 1 ∧ r' t = r (l + j) + ku q e := by
    intro t ht
    rcases Nat.lt_or_ge t l with h | h
    · exact Or.inl ⟨h, E1 t h, r1 t h.le⟩
    · rcases Nat.lt_or_ge t (l + q) with h' | h'
      · obtain ⟨k, rfl⟩ : ∃ k, t = l + k := ⟨t - l, by omega⟩
        exact Or.inr (Or.inl ⟨k, by omega, rfl, E2 k (by omega), r2 k (by omega)⟩)
      · obtain ⟨j, rfl⟩ : ∃ j, t = l + q + j := ⟨t - (l + q), by omega⟩
        exact Or.inr (Or.inr ⟨j, by omega, rfl, by rw [E3, f3 j (by omega)], f3 j (by omega), r3 j⟩)
  have geN : ∀ t, t < m → e ≤ D t := by
    intro t ht
    rcases Nat.lt_or_ge t α with h | h
    · exact (h1 t h).le
    · exact (h2 t h ht).ge
  have eN : D (m - 1) = e := h2 _ (by omega) (by omega)
  have lastN : p m = p (m - 1) + u e := by
    have := stepN (m - 1) (by omega)
    rwa [show m - 1 + 1 = m by omega, eN] at this
  have lastF : r l = r (l - 1) + u e := by
    have := stepF (l - 1) (by omega)
    rwa [show l - 1 + 1 = l by omega, f2] at this
  have hN2 : advance (e + 2) (p m) = advance (e + 2) (p (m - 1)) := by
    rw [lastN, advance_add]; change _ + adv (e + 2) (ux e) (uy e) = _; rw [v3]; omega
  have hF2 : advance (e + 2) (r l) = advance (e + 2) (r (l - 1)) := by
    rw [lastF, advance_add]; change _ + adv (e + 2) (ux e) (uy e) = _; rw [v3]; omega
  have E0 : E' 0 = E 0 := E1 0 hXF
  have endD : D' (m + q + my - 1) = D (m + my - 1) := by
    rcases Nat.eq_zero_or_pos my with h | h
    · subst h
      rw [show m + 0 - 1 = m - 1 by omega, eN]
      rcases Nat.eq_zero_or_pos q with h' | h'
      · subst h'; rw [show m + 0 + 0 - 1 = m - 1 by omega, D1 _ (by omega), eN]
      · rw [show m + q + 0 - 1 = m + (q - 1) by omega, D2 _ (by omega)]
    · rw [show m + q + my - 1 = m + q + (my - 1) by omega, D3, show m + my - 1 = m + (my - 1) by omega]
  have endE : E' (l + q + ly - 1) = E (l + ly - 1) := by
    rcases Nat.eq_zero_or_pos ly with h | h
    · subst h
      rw [show l + 0 - 1 = l - 1 by omega, f2]
      rcases Nat.eq_zero_or_pos q with h' | h'
      · subst h'; rw [show l + 0 + 0 - 1 = l - 1 by omega, E1 _ (by omega), f2]
      · rw [show l + q + 0 - 1 = l + (q - 1) by omega, E2 _ (by omega)]
    · rw [show l + q + ly - 1 = l + q + (ly - 1) by omega, E3, show l + ly - 1 = l + (ly - 1) by omega]
  have endG : E (l + ly - 1) = e ∨ E (l + ly - 1) = e - 1 := by
    rcases Nat.eq_zero_or_pos ly with h | h
    · subst h; left; rw [show l + 0 - 1 = l - 1 by omega, f2]
    · right; rw [show l + ly - 1 = l + (ly - 1) by omega]; exact f3 _ (by omega)
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases clsE t (by omega) with ⟨a1, a2, -⟩ | ⟨k, a1, a2, a3, -⟩ | ⟨j, a1, a2, a3, -, -⟩ <;>
      rcases clsE (t + 1) (by omega) with ⟨b1, b2, -⟩ | ⟨k', b1, b2, b3, -⟩ | ⟨j', b1, b2, b3, -, -⟩ <;> try omega
    · rw [a2, b2]; exact c3 t (by omega)
    · have : t = l - 1 := by omega
      subst this; rw [a2, f2, b3]; left; rfl
    · have : t = l - 1 := by omega
      subst this; rw [a2, f2, b3]; right; rfl
  · intro t ht
    rcases clsD t (by omega) with ⟨a1, a2, -⟩ | ⟨k, a1, a2, a3, -⟩ | ⟨j, a1, a2, a3, -, -⟩ <;>
      rcases clsD (t + 1) (by omega) with ⟨b1, b2, -⟩ | ⟨k', b1, b2, b3, -⟩ | ⟨j', b1, b2, b3, -, -⟩ <;> try omega
    · rw [a2, b2]; exact c4 t (by omega)
    · have : t = m - 1 := by omega
      subst this; rw [a2, eN, b3]; left; rfl
    · have : t = m - 1 := by omega
      subst this; rw [a2, eN, b3]; right; rfl
  · intro s t hst ht heq
    have ht0 := heq
    replace heq := congrArg (advance (e + 1)) heq
    rcases cls s (by omega) with a | ⟨k, a1, a2, rfl⟩ | ⟨j, a1, rfl, a3⟩ <;>
      rcases cls t ht with b | ⟨k', b1, b2, rfl⟩ | ⟨j', b1, rfl, b3⟩ <;> try omega
    · rw [p1 s a, p1 t b] at ht0; exact c5 s t hst (by omega) ht0
    · have := low s a; rw [p1 s a, new2 k' (by omega)] at heq; omega
    · rcases Nat.eq_zero_or_pos q with h' | h'
      · subst h'
        rw [p1 s a, p3 j', ku_zero] at ht0
        exact c5 s (m + j') (by omega) (by omega) ht0
      · have := low s a; rw [p1 s a, new3 j' b1] at heq; omega
    · rw [new2 k (by omega), new2 k' (by omega)] at heq; omega
    · rw [new2 k (by omega), new3 j' b1] at heq; omega
    · rw [p3 j, p3 j'] at ht0
      exact c5 (m + j) (m + j') (by omega) (by omega) (add_ku_inj ht0)
  · rw [endD, endE]; exact c6
  · intro hl
    rw [p3 my, r3 ly, c7 hl]
  · intro hl
    obtain ⟨d1, d2⟩ := c8 hl
    rw [endE, p3 my, r3 ly, advance_ku, advance_ku, d1]
    refine ⟨rfl, fun s hs => ?_⟩
    have a0 : 0 ≤ adv (E (l + ly - 1)) (ux e) (uy e) := by rcases endG with h | h <;> rw [h] <;> omega
    have a00 : 0 ≤ (q : ℤ) * adv (E (l + ly - 1)) (ux e) (uy e) := mul_nonneg (by omega) a0
    rw [← d1]
    rcases clsD s hs with ⟨a1, -, a3⟩ | ⟨k, a1, -, -, a4⟩ | ⟨j, a1, -, -, -, a5⟩
    · rw [a3]; have := d2 s (by omega); omega
    · rw [a4, advance_ku]
      rcases Nat.eq_zero_or_pos my with h' | h'
      · subst h'
        have g1 : E (l + ly - 1) = e := by rw [← c6, show m + 0 - 1 = m - 1 by omega, eN]
        rw [g1, v4, show m + 0 = m by omega]; omega
      · have g1 : E (l + ly - 1) = e - 1 := by rw [← c6, show m + my - 1 = m + (my - 1) by omega]; exact h3 _ (by omega)
        have := d2 m (by omega)
        rw [g1] at this ⊢
        rw [v5]; omega
    · rw [a5, advance_ku]; have := d2 (m + j) (by omega); omega
  · intro s t hs ht hd
    rcases clsD s hs with ⟨a1, a2, a3⟩ | ⟨k, a1, a2, a3, a4⟩ | ⟨j, a1, a2, a3, a4, a5⟩ <;>
      rcases clsE t ht with ⟨b1, b2, b3⟩ | ⟨k', b1, b2, b3, b4⟩ | ⟨j', b1, b2, b3, b4, b5⟩
    · rw [b2, a3, b3]; exact c9 s t (by omega) (by omega) (by omega)
    · rw [b3, a3, b4, advance_ku, v3, hF2]
      have := c9 s (l - 1) (by omega) (by omega) (by omega)
      rw [f2] at this; omega
    · have := geN s a1; omega
    · have b := c9 (m - 1) t (by omega) (by omega) (by omega)
      have : E t = e := by omega
      rw [b2, a4, b3, this, advance_ku, v3, hN2]
      rw [this] at b; omega
    · have b := c9 (m - 1) (l - 1) (by omega) (by omega) (by omega)
      rw [b3, a4, b4, advance_ku, advance_ku, v3, hN2, hF2]
      rw [f2] at b; omega
    · omega
    · have := f1 t b1; omega
    · omega
    · have b := c9 (m + j) (l + j') (by omega) (by omega) (by omega)
      rw [b4] at b
      rw [b3, a5, b5, advance_ku, advance_ku]; omega
  · intro s t hs ht hd
    rw [E0] at hd
    have e0 := f1 0 hXF
    have hsα : s < α := by
      rcases clsD s hs with ⟨a1, a2, -⟩ | ⟨k, a1, a2, a3, -⟩ | ⟨j, a1, a2, a3, -, -⟩
      · by_contra h
        have := h2 s (by omega) a1
        omega
      · omega
      · omega
    rw [p1 (s + 1) (by omega)]
    have n1 := near (s + 1) (by omega)
    rcases Nat.lt_or_ge l t with h | h
    · intro heq
      replace heq := congrArg (advance (e + 1)) heq
      rcases Nat.lt_or_ge t (l + q) with h' | h'
      · obtain ⟨k, rfl⟩ : ∃ k, t = l + k := ⟨t - l, by omega⟩
        rw [r2 k (by omega), advance_ku, v1] at heq; omega
      · obtain ⟨j, rfl⟩ : ∃ j, t = l + q + j := ⟨t - (l + q), by omega⟩
        rw [r3 j, advance_ku, v1, flatF j (by omega)] at heq; omega
    · rw [r1 t h]
      exact c10 s t (by omega) (by omega) (by rw [← D1 s (by omega)]; exact hd)
  · intro s hs hc t ht heq
    have hσ := congrArg (advance (e + 1)) heq
    rw [advance_add] at hσ
    change _ = _ + adv (e + 1) (ux (D' s)) (uy (D' s)) at hσ
    rcases clsD s (by omega) with ⟨a1, a2, a3⟩ | ⟨k, a1, a2, a3, a4⟩ | ⟨j, a1, a2, a3, a4, a5⟩
    · rcases Nat.lt_or_ge (s + 1) m with h | h
      · have hsα : s < α := by
          by_contra h'
          have := h2 s (by omega) a1
          have := h2 (s + 1) (by omega) h
          have := D1 (s + 1) h
          omega
        rw [p1 (s + 1) h.le] at heq hσ
        have n1 := near (s + 1) (by omega)
        have n2 := adv_le_one (e + 1) (D' s)
        rcases cls t ht with b | ⟨k', b1, b2, rfl⟩ | ⟨j', b1, rfl, b3⟩
        · rw [p1 t b, a2] at heq
          exact c11 s (by omega) (by rw [← D1 (s + 1) h, ← a2]; exact hc) t (by omega) heq
        · rw [new2 k' (by omega)] at hσ; omega
        · rcases Nat.eq_zero_or_pos q with h' | h'
          · subst h'
            rw [p3 j', ku_zero, a2] at heq
            exact c11 s (by omega) (by rw [← D1 (s + 1) h, ← a2]; exact hc) (m + j') (by omega) heq
          · rw [new3 j' b1] at hσ; omega
      · have hs' : s + 1 = m := by omega
        have ds : D' s = e := by rw [a2, show s = m - 1 by omega, eN]
        rw [ds, v1, hs', p1 m le_rfl] at hσ
        rcases Nat.eq_zero_or_pos q with h' | h'
        · subst h'
          rcases cls t ht with b | ⟨k', b1, b2, rfl⟩ | ⟨j', b1, rfl, b3⟩
          · have := low t b; rw [p1 t b] at hσ; omega
          · omega
          · rw [new3 j' b1] at hσ; omega
        · have := D2 0 h'
          rw [show m + 0 = s + 1 by omega] at this
          omega
    · rcases Nat.lt_or_ge (k + 1) q with h | h
      · have := D2 (k + 1) h
        rw [show m + (k + 1) = s + 1 by omega] at this
        omega
      · rw [a3, v1, show s + 1 = m + q by omega, new2 q le_rfl] at hσ
        rcases cls t ht with b | ⟨k', b1, b2, rfl⟩ | ⟨j', b1, rfl, b3⟩
        · have := low t b; rw [p1 t b] at hσ; omega
        · rw [new2 k' (by omega)] at hσ; omega
        · rw [new3 j' b1] at hσ; omega
    · have := D3 (j + 1)
      rw [h3 (j + 1) (by omega), show m + q + (j + 1) = s + 1 by omega] at this
      omega


theorem stretch {last : Bool} {X Y XF YF : List ℤ} {e : ℤ} {P : ℤ × ℤ} (q : ℕ) (h : Fits last (XF ++ YF) P (X ++ Y)) (α : ℕ) (hα : α < X.length)
    (h1 : ∀ t, t < α → e < (X ++ Y).getD t 0) (h2 : ∀ t, α ≤ t → t < X.length → (X ++ Y).getD t 0 = e)
    (h3 : ∀ j, j < Y.length → (X ++ Y).getD (X.length + j) 0 = e - 1)
    (hXF : 0 < XF.length) (f1 : ∀ t, t < XF.length → e ≤ (XF ++ YF).getD t 0) (f2 : (XF ++ YF).getD (XF.length - 1) 0 = e)
    (f3 : ∀ j, j < YF.length → (XF ++ YF).getD (XF.length + j) 0 = e - 1)
    (near : ∀ t, t ≤ α → advance (e + 1) (node P (X ++ Y) t) < advance (e + 1) (node (0, 0) (XF ++ YF) XF.length))
    (far : advance (e + 1) (node (0, 0) (XF ++ YF) XF.length) ≤ advance (e + 1) (node P (X ++ Y) X.length)) :
    Fits last (XF ++ (List.replicate q e ++ YF)) P (X ++ (List.replicate q e ++ Y)) := by
  have ln : (X ++ (List.replicate q e ++ Y)).length = X.length + q + Y.length := by simp; omega
  have lf : (XF ++ (List.replicate q e ++ YF)).length = XF.length + q + YF.length := by simp; omega
  have l0 : (X ++ Y).length = X.length + Y.length := by simp
  have lF0 : (XF ++ YF).length = XF.length + YF.length := by simp
  rw [fits_iff, l0, lF0] at h
  rw [fits_iff, ln, lf]
  exact stretch_core h (longer X Y e q P) (longer XF YF e q (0, 0)) (fun t ht => node_succ _ _ _ (by rw [l0]; exact ht))
    (fun t ht => node_succ _ _ _ (by rw [lF0]; exact ht)) hα h1 h2 h3 hXF f1 f2 f3 near far

end KagomeFront
