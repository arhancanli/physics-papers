/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LineB.Loop
import KagomeFront.PictureLong

/-! # The costs of Lemma 8.4 for every line

`Line.Good`: the finite facts about the numbers of a line that are used: period of the costs, probabilities, Lemma 7.4 with the allowance table.  `new_long`, `old_long`, `long_sum`: as in `PictureLong`.
 -/

namespace KagomeFront.Pic.Gen

open Cost

/-- what is used of the numbers of a line; proved for the three lines by the kernel -/
structure Line.Good (ℓ : Line) : Prop where
  per : Period ℓ.w ℓ.h
  even : 2 ∣ ℓ.h
  /-- the probabilities add up to one; every step can be lost and every unit can succeed -/
  fair : ∀ K < 4, (probs (losses ℓ K)).sum + full (losses ℓ K) = 10000 ^ (losses ℓ K).length ∧ 0 < full (losses ℓ K) ∧ ∀ p ∈ probs (losses ℓ K), 0 < p
  /-- Lemma 7.4 -/
  loop : LoopP ℓ.w (price ℓ)

theorem goodA : lineA.Good := ⟨by decide +kernel, by decide, by decide +kernel, loop_lineA⟩
theorem goodB : lineB.Good := ⟨by decide +kernel, by decide, by decide +kernel, loop_lineB⟩
theorem goodC : lineC.Good := ⟨by decide +kernel, by decide, by decide +kernel, loop_lineC⟩

theorem Line.al_long (ℓ : Line) (kd : ℕ) (l : Bool) {L : ℕ} (hL : 6 ≤ L) : ∀ i, ℓ.al kd l (L + 2 * i) = ℓ.al kd l L
  | 0 => rfl
  | i + 1 => by rw [show L + 2 * (i + 1) = L + 2 * i + 2 by ring, ℓ.al_per kd l (by omega), ℓ.al_long kd l hL i]

variable {ℓ : Line}

theorem hat_true (f : ℕ → ℕ) (L : ℕ) : f L ≤ runCost ℓ true f L ∧ f (L + 2) ≤ runCost ℓ true f L + ℓ.h ∧ f (L + 4) ≤ runCost ℓ true f L + 2 * ℓ.h ∧ f (L + 6) ≤ runCost ℓ true f L + 3 * ℓ.h := by
  unfold runCost
  rw [if_pos rfl]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem run_false (f : ℕ → ℕ) (L : ℕ) : runCost ℓ false f L = f L := by unfold runCost; rw [if_neg (by decide)]

theorem X_long (G : ℓ.Good) (l : Bool) (x : Fin 6) {L : ℕ} (hL : 6 ≤ L) : ∀ i, X ℓ.w l x (L + 2 * i) = X ℓ.w l x L + i * ℓ.h
  | 0 => by simp
  | i + 1 => by
    rw [show L + 2 * (i + 1) = L + 2 * i + 2 by ring, per G.per l x (by omega), X_long G l x hL i]
    ring

theorem first_long (G : ℓ.Good) (kd : ℕ) (l : Bool) {L : ℕ} (hL : 6 ≤ L) (i : ℕ) : firstCost ℓ kd l (L + 2 * i) = firstCost ℓ kd l L + i * ℓ.h := by
  unfold firstCost
  rw [ℓ.al_long kd l hL i]
  split_ifs
  · rw [X_long G l 2 hL i, X_long G l 3 hL i, X_long G l 4 hL i, X_long G l 5 hL i, max4]; exact Nat.add_right_comm _ _ _
  · rw [X_long G l 0 hL i]; exact Nat.add_right_comm _ _ _

theorem run_ge {f : ℕ → ℕ} (hf : ∀ L, 6 ≤ L → ∀ i, f (L + 2 * i) = f L + i * ℓ.h) (L i : ℕ) : f (L + 2 * i) ≤ runCost ℓ true f L + i * ℓ.h := by
  obtain ⟨h0, h1, h2, h3⟩ := hat_true f L
  rcases i with _ | _ | _ | i
  · rw [Nat.zero_mul]; exact h0
  · rw [show L + 2 * (0 + 1) = L + 2 by ring]; omega
  · rw [show L + 2 * (0 + 1 + 1) = L + 4 by ring]; omega
  · rw [show L + 2 * (i + 1 + 1 + 1) = L + 6 + 2 * i by ring, hf (L + 6) (by omega) i, show (i + 1 + 1 + 1) * ℓ.h = i * ℓ.h + 3 * ℓ.h by ring]
    omega

theorem rest_one (last : Bool) (k L : ℕ) : restCost ℓ last k [L] = runCost ℓ (k == 1) (X ℓ.w last 1) L := rfl

theorem new_cons (kd : ℕ) (last : Bool) (k L : ℕ) (R : List ℕ) : newCost ℓ kd last k (L :: R) = runCost ℓ (k == 1) (firstCost ℓ kd (last && R.isEmpty)) L + restCost ℓ last (k - 1) R := rfl

theorem rest_cons {last : Bool} {k L : ℕ} {R : List ℕ} (h : R ≠ []) : restCost ℓ last k (L :: R) = runCost ℓ (k == 1) (X ℓ.w false 1) L + restCost ℓ last (k - 1) R := by
  cases R with
  | nil => exact absurd rfl h
  | cons L' R => rfl

theorem rest_long (G : ℓ.Good) (last : Bool) (i : ℕ) : ∀ (R : List ℕ) (k : ℕ), k < R.length → restCost ℓ last 0 (raise k (2 * i) R) ≤ restCost ℓ last (k + 1) R + i * ℓ.h
  | [], k, h => absurd h (by simp)
  | L :: R, 0, _ => by
    rw [raise_head]
    by_cases hR : R = []
    · subst hR
      rw [rest_one, rest_one, b0, b1, run_false]
      exact run_ge (fun L hL i => X_long G last 1 hL i) L i
    · rw [rest_cons hR, rest_cons hR, b0, b1, run_false, Nat.zero_sub]
      exact le1 _ (run_ge (f := X ℓ.w false 1) (fun L hL i => X_long G false 1 hL i) L i)
  | L :: R, k + 1, h => by
    have hk : k < R.length := by simpa using h
    have hR : R ≠ [] := by rintro rfl; simp at hk
    rw [raise_tail, rest_cons (raise_ne _ _ _), rest_cons hR, b0, b2, run_false, Nat.zero_sub, Nat.add_sub_cancel]
    exact le2 _ (rest_long G last i R k hk)

theorem new_long (G : ℓ.Good) (kd : ℕ) (last : Bool) (i : ℕ) (R : List ℕ) (k : ℕ) (hk : k < R.length) : newCost ℓ kd last 0 (raise k (2 * i) R) ≤ newCost ℓ kd last (k + 1) R + i * ℓ.h := by
  cases R with
  | nil => simp at hk
  | cons L R =>
    cases k with
    | zero =>
      rw [raise_head]
      rw [new_cons, new_cons, b0, b1, run_false, Nat.zero_sub]
      exact le1 _ (run_ge (f := firstCost ℓ kd (last && R.isEmpty)) (fun L hL i => first_long G kd _ hL i) L i)
    | succ k =>
      have hk : k < R.length := by simpa using hk
      have hR : R ≠ [] := by rintro rfl; simp at hk
      rw [raise_tail]
      have e1 : (raise k (2 * i) R).isEmpty = false := by rw [List.isEmpty_eq_false_iff]; exact raise_ne _ _ _
      have e2 : R.isEmpty = false := by rw [List.isEmpty_eq_false_iff]; exact hR
      have ih := rest_long G last i R k hk
      rw [new_cons, new_cons, b0, b2, run_false, run_false, Nat.zero_sub, Nat.add_sub_cancel, e1, e2]
      exact le2 _ ih

theorem rest_old (G : ℓ.Good) (last : Bool) (i : ℕ) : ∀ (R : List ℕ) (k : ℕ), k < R.length → 6 ≤ R.getD k 0 → restCost ℓ last 0 (raise k (2 * i) R) = restCost ℓ last 0 R + i * ℓ.h
  | [], k, h, _ => absurd h (by simp)
  | L :: R, 0, _, h6 => by
    have h6 : 6 ≤ L := by simpa using h6
    rw [raise_head]
    by_cases hR : R = []
    · subst hR; rw [rest_one, rest_one, b0, run_false, run_false]; exact X_long G last 1 h6 i
    · rw [rest_cons hR, rest_cons hR, b0, run_false, run_false, X_long G false 1 h6 i]; exact eq1 _ rfl
  | L :: R, k + 1, h, h6 => by
    have hk : k < R.length := by simpa using h
    have hR : R ≠ [] := by rintro rfl; simp at hk
    rw [raise_tail, rest_cons (raise_ne _ _ _), rest_cons hR, b0, run_false, Nat.zero_sub]
    exact eq2 _ (rest_old G last i R k hk (by simpa using h6))

theorem lray_two (G : ℓ.Good) {t : ℕ} (ht : t = 0 ∨ t = 1) {L : ℕ} (hL : 6 ≤ L) : lray ℓ.w t (L + 2) = lray ℓ.w t L + ℓ.h := by
  unfold lray
  rw [show L + 2 - 1 = L - 1 + 2 by omega, ltail_per G.per ht (by omega) (by omega)]; exact (Nat.add_assoc _ _ _).symm

theorem two_steps {f : ℕ → ℕ} (hf : ∀ L, 6 ≤ L → f (L + 2) = f L + ℓ.h) {L : ℕ} (hL : 6 ≤ L) : ∀ i, f (L + 2 * i) = f L + i * ℓ.h
  | 0 => by simp
  | i + 1 => by rw [show L + 2 * (i + 1) = L + 2 * i + 2 by ring, hf _ (by omega), two_steps hf hL i]; ring

theorem old_long (G : ℓ.Good) (b : Beg) (a i t n lg : ℕ) (ha : a < b.l.length) (h6 : 6 ≤ b.l.getD a 0) (ht : t = 0 ∨ t = 1) :
    oldCost ℓ ⟨b.last, raise a (2 * i) b.l, lg⟩ t n = oldCost ℓ b t n + i * ℓ.h := by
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
      · rw [two_steps (f := lray ℓ.w t) (fun L hL => lray_two G ht hL) h6 i]; exact eq1 _ rfl
      · rw [two_steps (f := fun L => ltail ℓ.w t L n) (fun L hL => ltail_per G.per ht (by omega) (by omega)) h6 i]; exact eq1 _ rfl
      · rw [two_steps (f := ray ℓ.w t) (fun L hL => ray_per G.per ht hL) h6 i]; exact eq1 _ rfl
      · rw [two_steps (f := tip ℓ.w t n) (fun L hL => tip_per G.per ht (by omega) hL) h6 i]; exact eq1 _ rfl
    | succ a =>
      have ha : a < R.length := by simpa using ha
      simp only [raise_tail]
      have len : (raise a (2 * i) R).length = R.length := by simp [raise]; omega
      have e : Beg.lone ⟨last, L :: raise a (2 * i) R, lg⟩ = Beg.lone ⟨last, L :: R, lg'⟩ := by unfold Beg.lone; simp [len]
      have r := rest_old G last i R a ha (by simpa using h6)
      unfold oldCost
      simp only [e, r]
      exact eq2 _ rfl

theorem long_sum {ps cs cs' : List ℕ} {S V V' q i : ℕ} (l1 : cs.length = ps.length) (l2 : cs'.length = ps.length) (hc : ∀ k, k < ps.length → cs'.getD k 0 ≤ cs.getD k 0 + i * ℓ.h)
    (hV : V' = V + i * ℓ.h) (h : (List.zipWith (fun p c => p * (c + ℓ.allow)) ps cs).sum + q ≤ V * ps.sum + S) :
    (List.zipWith (fun p c => p * (c + ℓ.allow)) ps cs').sum + q ≤ V' * ps.sum + S := by
  have key : ∀ (ps cs cs' : List ℕ), cs.length = ps.length → cs'.length = ps.length → (∀ k, k < ps.length → cs'.getD k 0 ≤ cs.getD k 0 + i * ℓ.h) →
      (List.zipWith (fun p c => p * (c + ℓ.allow)) ps cs').sum ≤ (List.zipWith (fun p c => p * (c + ℓ.allow)) ps cs).sum + i * ℓ.h * ps.sum := by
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
        have h0 : c' ≤ c + i * ℓ.h := by simpa using hc 0 (by simp)
        have h1 := ih cs cs' (by simpa using l1) (by simpa using l2) (fun k hk => by simpa using hc (k + 1) (by simpa using hk))
        simp only [List.zipWith_cons_cons, List.sum_cons]
        have h2 := Nat.mul_le_mul_left p (Nat.add_le_add_right h0 ℓ.allow)
        refine (Nat.add_le_add h2 h1).trans (le_of_eq ?_)
        ring
  have := key ps cs cs' l1 l2 hc
  rw [hV, Nat.add_mul]
  omega

end KagomeFront.Pic.Gen
