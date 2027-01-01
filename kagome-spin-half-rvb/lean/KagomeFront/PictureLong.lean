/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.PictureSound

/-! # The costs in Lemma 8.4 (line A)

If the long ray of the old plan has `2 i` edges more, its cost grows by exactly `2 i η` (`old_long`); if the parallel ray of the new plan has `2 i` edges more, its cost grows by at most this, compared
with the largest value over the lengths that the test uses (`new_long`).  So the inequality (8.1) for the length in the test gives the one for all lengths of the same parity (`long_sum`). -/

namespace KagomeFront.Pic

open Cost

/-! Sums of four numbers.  (`omega` compares its atoms by unfolding them; costs must not be unfolded.) -/

theorem max4 (a b c d e : ℕ) : max (max (a + e) (b + e)) (max (c + e) (d + e)) = max (max a b) (max c d) + e := by omega
theorem le1 {a' b e : ℕ} (r : ℕ) (h : a' ≤ b + e) : a' + r ≤ b + r + e := by omega
theorem le2 {r' r e : ℕ} (a : ℕ) (h : r' ≤ r + e) : a + r' ≤ a + r + e := by omega
theorem eq1 {a' a e : ℕ} (r : ℕ) (h : a' = a + e) : a' + r = a + r + e := by omega
theorem eq2 {r' r e : ℕ} (a : ℕ) (h : r' = r + e) : a + r' = a + r + e := by omega

theorem perA : Period wA 1232354 := by decide +kernel

/-- `2 η` in units of `1/1000` -/
theorem hat_true (f : ℕ → ℕ) (L : ℕ) : f L ≤ runCost true f L ∧ f (L + 2) ≤ runCost true f L + 1232354 ∧ f (L + 4) ≤ runCost true f L + 2 * 1232354 ∧ f (L + 6) ≤ runCost true f L + 3 * 1232354 := by
  unfold runCost
  rw [if_pos rfl]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem run_false (f : ℕ → ℕ) (L : ℕ) : runCost false f L = f L := by unfold runCost; rw [if_neg (by decide)]

theorem X_long (l : Bool) (x : Fin 6) {L : ℕ} (hL : 6 ≤ L) : ∀ i, X wA l x (L + 2 * i) = X wA l x L + i * 1232354
  | 0 => by simp
  | i + 1 => by
    rw [show L + 2 * (i + 1) = L + 2 * i + 2 by ring, per perA l x (by omega), X_long l x hL i]
    ring

theorem first_long (kd : ℕ) (l : Bool) {L : ℕ} (hL : 6 ≤ L) (i : ℕ) : firstCost kd l (L + 2 * i) = firstCost kd l L + i * 1232354 := by
  unfold firstCost
  split_ifs
  · rw [X_long l 2 hL i, X_long l 3 hL i, X_long l 4 hL i, X_long l 5 hL i]; exact max4 _ _ _ _ _
  · exact X_long l 0 hL i

theorem run_ge {f : ℕ → ℕ} (hf : ∀ L, 6 ≤ L → ∀ i, f (L + 2 * i) = f L + i * 1232354) (L i : ℕ) : f (L + 2 * i) ≤ runCost true f L + i * 1232354 := by
  obtain ⟨h0, h1, h2, h3⟩ := hat_true f L
  rcases i with _ | _ | _ | i
  · rw [Nat.zero_mul]; exact h0
  · rw [show L + 2 * (0 + 1) = L + 2 by ring]; omega
  · rw [show L + 2 * (0 + 1 + 1) = L + 4 by ring]; omega
  · rw [show L + 2 * (i + 1 + 1 + 1) = L + 6 + 2 * i by ring, hf (L + 6) (by omega) i]
    omega

theorem raise_head (q L : ℕ) (R : List ℕ) : raise 0 q (L :: R) = (L + q) :: R := by simp [raise]
theorem raise_tail (k q L : ℕ) (R : List ℕ) : raise (k + 1) q (L :: R) = L :: raise k q R := by simp [raise]
theorem raise_ne (k q : ℕ) (R : List ℕ) : raise k q R ≠ [] := by simp [raise]

theorem rest_one (last : Bool) (k L : ℕ) : restCost last k [L] = runCost (k == 1) (X wA last 1) L := rfl
theorem new_cons (kd : ℕ) (last : Bool) (k L : ℕ) (R : List ℕ) : newCost kd last k (L :: R) = runCost (k == 1) (firstCost kd (last && R.isEmpty)) L + restCost last (k - 1) R := rfl
theorem b0 : ((0 : ℕ) == 1) = false := rfl
theorem b1 : ((0 : ℕ) + 1 == 1) = true := rfl
theorem b2 (k : ℕ) : (k + 1 + 1 == 1) = false := by simp

theorem rest_cons {last : Bool} {k L : ℕ} {R : List ℕ} (h : R ≠ []) : restCost last k (L :: R) = runCost (k == 1) (X wA false 1) L + restCost last (k - 1) R := by
  cases R with
  | nil => exact absurd rfl h
  | cons L' R => rfl

/-- the rays behind the first one, the ray number `k` longer -/
theorem rest_long (last : Bool) (i : ℕ) : ∀ (R : List ℕ) (k : ℕ), k < R.length → restCost last 0 (raise k (2 * i) R) ≤ restCost last (k + 1) R + i * 1232354
  | [], k, h => absurd h (by simp)
  | L :: R, 0, _ => by
    rw [raise_head]
    by_cases hR : R = []
    · subst hR
      rw [rest_one, rest_one, b0, b1, run_false]
      exact run_ge (fun L hL i => X_long last 1 hL i) L i
    · rw [rest_cons hR, rest_cons hR, b0, b1, run_false, Nat.zero_sub]
      exact le1 _ (run_ge (f := X wA false 1) (fun L hL i => X_long false 1 hL i) L i)
  | L :: R, k + 1, h => by
    have hk : k < R.length := by simpa using h
    have hR : R ≠ [] := by rintro rfl; simp at hk
    rw [raise_tail, rest_cons (raise_ne _ _ _), rest_cons hR, b0, b2, run_false, Nat.zero_sub, Nat.add_sub_cancel]
    exact le2 _ (rest_long last i R k hk)

/-- **the new plan** with its ray number `k` (from `0`) longer by `2 i` edges -/
theorem new_long (kd : ℕ) (last : Bool) (i : ℕ) (R : List ℕ) (k : ℕ) (hk : k < R.length) : newCost kd last 0 (raise k (2 * i) R) ≤ newCost kd last (k + 1) R + i * 1232354 := by
  cases R with
  | nil => simp at hk
  | cons L R =>
    cases k with
    | zero =>
      rw [raise_head]
      rw [new_cons, new_cons, b0, b1, run_false, Nat.zero_sub]
      exact le1 _ (run_ge (f := firstCost kd (last && R.isEmpty)) (fun L hL i => first_long kd _ hL i) L i)
    | succ k =>
      have hk : k < R.length := by simpa using hk
      have hR : R ≠ [] := by rintro rfl; simp at hk
      rw [raise_tail]
      have e1 : (raise k (2 * i) R).isEmpty = false := by rw [List.isEmpty_eq_false_iff]; exact raise_ne _ _ _
      have e2 : R.isEmpty = false := by rw [List.isEmpty_eq_false_iff]; exact hR
      have ih := rest_long last i R k hk
      rw [new_cons, new_cons, b0, b2, run_false, run_false, Nat.zero_sub, Nat.add_sub_cancel, e1, e2]
      exact le2 _ ih

/-- the rays behind the first one of the old plan, the ray number `k` longer: equality -/
theorem rest_old (last : Bool) (i : ℕ) : ∀ (R : List ℕ) (k : ℕ), k < R.length → 6 ≤ R.getD k 0 → restCost last 0 (raise k (2 * i) R) = restCost last 0 R + i * 1232354
  | [], k, h, _ => absurd h (by simp)
  | L :: R, 0, _, h6 => by
    have h6 : 6 ≤ L := by simpa using h6
    rw [raise_head]
    by_cases hR : R = []
    · subst hR; rw [rest_one, rest_one, b0, run_false, run_false]; exact X_long last 1 h6 i
    · rw [rest_cons hR, rest_cons hR, b0, run_false, run_false, X_long false 1 h6 i]; exact eq1 _ rfl
  | L :: R, k + 1, h, h6 => by
    have hk : k < R.length := by simpa using h
    have hR : R ≠ [] := by rintro rfl; simp at hk
    rw [raise_tail, rest_cons (raise_ne _ _ _), rest_cons hR, b0, run_false, Nat.zero_sub]
    exact eq2 _ (rest_old last i R k hk (by simpa using h6))

theorem lray_two {t : ℕ} (ht : t = 0 ∨ t = 1) {L : ℕ} (hL : 6 ≤ L) : lray wA t (L + 2) = lray wA t L + 1232354 := by
  unfold lray
  rw [show L + 2 - 1 = L - 1 + 2 by omega, ltail_per perA ht (by omega) (by omega)]; exact (Nat.add_assoc _ _ _).symm

theorem two_steps {f : ℕ → ℕ} (hf : ∀ L, 6 ≤ L → f (L + 2) = f L + 1232354) {L : ℕ} (hL : 6 ≤ L) : ∀ i, f (L + 2 * i) = f L + i * 1232354
  | 0 => by simp
  | i + 1 => by rw [show L + 2 * (i + 1) = L + 2 * i + 2 by ring, hf _ (by omega), two_steps hf hL i]; ring

/-- **the old plan** with its ray number `a` (from `0`) longer by `2 i` edges -/
theorem old_long (b : Beg) (a i t n lg : ℕ) (ha : a < b.l.length) (h6 : 6 ≤ b.l.getD a 0) (ht : t = 0 ∨ t = 1) :
    oldCost ⟨b.last, raise a (2 * i) b.l, lg⟩ t n = oldCost b t n + i * 1232354 := by
  obtain ⟨last, l, lg'⟩ := b
  cases l with
  | nil => simp at ha
  | cons L R =>
    cases a with
    | zero =>
      have h6 : 6 ≤ L := by simpa using h6
      simp only [raise_head]
      have e : Beg.lone ⟨last, (L + 2 * i) :: R, lg⟩ = Beg.lone ⟨last, L :: R, lg'⟩ := by unfold Beg.lone; simp
      unfold oldCost
      simp only [e]
      split_ifs with c1 c2 c3
      · rw [two_steps (f := lray wA t) (fun L hL => lray_two ht hL) h6 i]; exact eq1 _ rfl
      · rw [two_steps (f := fun L => ltail wA t L n) (fun L hL => ltail_per perA ht (by omega) (by omega)) h6 i]; exact eq1 _ rfl
      · rw [two_steps (f := ray wA t) (fun L hL => ray_per perA ht hL) h6 i]; exact eq1 _ rfl
      · rw [two_steps (f := tip wA t n) (fun L hL => tip_per perA ht (by omega) hL) h6 i]; exact eq1 _ rfl
    | succ a =>
      have ha : a < R.length := by simpa using ha
      simp only [raise_tail]
      have len : (raise a (2 * i) R).length = R.length := by simp [raise]; omega
      have e : Beg.lone ⟨last, L :: raise a (2 * i) R, lg⟩ = Beg.lone ⟨last, L :: R, lg'⟩ := by unfold Beg.lone; simp [len]
      have r := rest_old last i R a ha (by simpa using h6)
      unfold oldCost
      simp only [e, r]
      exact eq2 _ rfl

/-- **(8.1) for the longer ray.**  `ps`: probabilities, `cs`: costs in the test, `cs'`: costs of the longer new plans, each larger by at most `2 i η`; `V`, `V'`: costs of the old plan. -/
theorem long_sum {ps cs cs' : List ℕ} {S V V' q i : ℕ} (l1 : cs.length = ps.length) (l2 : cs'.length = ps.length) (hc : ∀ k, k < ps.length → cs'.getD k 0 ≤ cs.getD k 0 + i * 1232354)
    (hV : V' = V + i * 1232354) (h : (List.zipWith (fun p c => p * (c + allow)) ps cs).sum + q ≤ V * ps.sum + S) :
    (List.zipWith (fun p c => p * (c + allow)) ps cs').sum + q ≤ V' * ps.sum + S := by
  have key : ∀ (ps cs cs' : List ℕ), cs.length = ps.length → cs'.length = ps.length → (∀ k, k < ps.length → cs'.getD k 0 ≤ cs.getD k 0 + i * 1232354) →
      (List.zipWith (fun p c => p * (c + allow)) ps cs').sum ≤ (List.zipWith (fun p c => p * (c + allow)) ps cs).sum + i * 1232354 * ps.sum := by
    intro ps
    induction ps with
    | nil => intro cs cs' _ _ _; simp
    | cons p ps ih =>
      intro cs cs' l1 l2 hc
      cases cs with
      | nil => simp at l1
      | cons c cs =>
      cases cs' with
      | nil => simp at l2
      | cons c' cs' =>
        have h0 : c' ≤ c + i * 1232354 := by simpa using hc 0 (by simp)
        have h1 := ih cs cs' (by simpa using l1) (by simpa using l2) (fun k hk => by simpa using hc (k + 1) (by simpa using hk))
        simp only [List.zipWith_cons_cons, List.sum_cons]
        have h2 := Nat.mul_le_mul_left p (Nat.add_le_add_right h0 allow)
        refine (Nat.add_le_add h2 h1).trans (le_of_eq ?_)
        ring
  have := key ps cs cs' l1 l2 hc
  rw [hV, Nat.add_mul]
  omega

end KagomeFront.Pic
