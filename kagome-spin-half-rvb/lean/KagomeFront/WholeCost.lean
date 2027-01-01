/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.ReduceCost
import KagomeFront.Remaining

/-! # Lemma 8.2: the costs, from a beginning to the whole plan (line A)

`solved_app`: the rest `S` of the plan is added on both sides of (8.1).  The new plans need not follow `S` exactly: `e i` is an allowance for the plan after the loss of step `i`.
`rest_dead`: the allowance is needed.  Lemma 8.2 of the text adds the old rest `F'` to the new plan; but a later ray of `F'` may come back to the dead nodes round the lost edge, and then the new plan
followed by `F'` is not a virtual plan (`alive` fails).  So the rays of `F'` next to the lost edge have to be moved, and `e` pays for this. -/

namespace KagomeFront.Pic

open Cost

theorem rest_split (last : Bool) {S : List ℕ} (hS : S ≠ []) : ∀ r : List ℕ, restCost last 0 (r ++ S) = restCost false 0 r + restCost last 0 S
  | [] => by simp [restCost]
  | x :: r => by
    rw [List.cons_append, rest_cons (by simp [hS]), Nat.zero_sub, rest_split last hS r]
    by_cases hr : r = []
    · subst hr; rw [rest_one]; simp [restCost]
    · rw [rest_cons hr, Nat.zero_sub, Nat.add_assoc]

theorem new_split (kd : ℕ) (last : Bool) {R S : List ℕ} (hR : R ≠ []) (hS : S ≠ []) : newCost kd last 0 (R ++ S) = newCost kd false 0 R + restCost last 0 S := by
  cases R with
  | nil => exact absurd rfl hR
  | cons L Ls =>
    have h : (Ls ++ S).isEmpty = false := by simp [hS]
    simp only [List.cons_append, newCost, h, Bool.and_false, Bool.false_and, Nat.zero_sub, rest_split last hS Ls, Nat.add_assoc]

variable {r S : List ℕ}

theorem lone_app (hr : r ≠ []) (hS : S ≠ []) (last : Bool) : Beg.lone ⟨last, r ++ S, 0⟩ = false := by
  have h1 := List.length_pos_of_ne_nil hr
  have h2 := List.length_pos_of_ne_nil hS
  have : ((r ++ S).length == 1) = false := by rw [List.length_append, beq_eq_false_iff_ne]; omega
  unfold Beg.lone; simp only [this, Bool.and_false]

theorem lone_false (l : List ℕ) (k : ℕ) : Beg.lone ⟨false, l, k⟩ = false := by unfold Beg.lone; simp

theorem head_app (hr : r ≠ []) : (r ++ S).headD 0 = r.headD 0 := by
  cases r with
  | nil => exact absurd rfl hr
  | cons => rfl

theorem old_split (hr : r ≠ []) (hS : S ≠ []) (last : Bool) (T N : ℕ) : oldCost ⟨last, r ++ S, 0⟩ T N = oldCost ⟨false, r, 0⟩ T N + restCost last 0 S := by
  have h1 := lone_app hr hS last
  have h2 := lone_false r 0
  cases r with
  | nil => exact absurd rfl hr
  | cons L Ls =>
    unfold oldCost
    rw [h1, h2]
    simp only [List.cons_append, rest_split last hS Ls, Nat.add_assoc]

theorem unit_app (hr : r ≠ []) (hS : S ≠ []) (last : Bool) (N : ℕ) : unitK ⟨last, r ++ S, 0⟩ N = unitK ⟨false, r, 0⟩ N := by
  unfold unitK
  rw [lone_app hr hS last, lone_false]
  simp only [head_app hr]

theorem probs_six (K : ℕ) : (probs (losses K)).length ≤ 6 := by
  match K with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | n + 3 => show (probs [434, 434, 434]).length ≤ 6; decide

theorem zip_le (a q : ℕ) : ∀ ps cs ds : List ℕ, cs.length = ps.length → ds.length = ps.length → (∀ i, i < ps.length → cs.getD i 0 ≤ ds.getD i 0 + q) →
    (List.zipWith (fun p c => p * (c + a)) ps cs).sum ≤ (List.zipWith (fun p c => p * (c + a)) ps ds).sum + q * ps.sum
  | [], _, _, _, _, _ => by simp
  | p :: ps, [], _, h, _, _ => by simp at h
  | p :: ps, _ :: _, [], _, h, _ => by simp at h
  | p :: ps, c :: cs, d :: ds, h1, h2, h => by
    have ih := zip_le a q ps cs ds (by simpa using h1) (by simpa using h2) (fun i hi => by simpa using h (i + 1) (by simpa using hi))
    have h0 : c ≤ d + q := by simpa using h 0 (by simp)
    have h3 : p * (c + a) ≤ p * (d + a) + q * p := by
      calc p * (c + a) ≤ p * (d + q + a) := Nat.mul_le_mul_left _ (by omega)
        _ = p * (d + a) + q * p := by ring
    simp only [List.zipWith_cons_cons, List.sum_cons, Nat.mul_add] at *
    omega

/-- (8.1) with an additional allowance `e i` for the plan after the loss of step `i` -/
def SolvedE (b : Beg) (A : ℕ → ℤ) (m T N : ℕ) (e : ℕ → ℕ) : Prop :=
  let K := unitK b N
  let ps := probs (losses K)
  (K = 3 ∧ N = 1) ∨ ∃ cs ds : List ℕ, cs.length = ps.length ∧ ds.length = ps.length ∧
    (∀ i, i < ps.length → ds.getD i 0 = cs.getD i 0 + e i ∧ ∃ kd P d R, Plan b A m T N i (cs.getD i 0) kd P d R) ∧
    (List.zipWith (fun p c => p * (c + allow)) ps ds).sum + full (losses K) * (1000 * edgesK K) ≤
      oldCost b T N * ps.sum + full (losses K) * H wA K T N (if b.lone then 4 else b.l.headD 0 - 1)

theorem solvedE_zero {b : Beg} {A : ℕ → ℤ} {m T N : ℕ} (h : Solved b A m T N) : SolvedE b A m T N 0 := by
  rcases h with h | ⟨cs, h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨cs, cs, h1, h1, fun i hi => ⟨rfl, h2 i hi⟩, h3⟩

/-- **Lemma 8.2, the costs.**  If (8.1) holds for the beginning `r` of the plan, with the allowance `e`, and every new plan of the beginning can be continued to a plan for the whole of `r ++ S` that costs
at most `e i` more than the old rest, then (8.1) holds for the whole plan. -/
theorem solved_app {A : ℕ → ℤ} {m m' T N : ℕ} {e : ℕ → ℕ} (hr : r ≠ []) (hS : S ≠ []) (h : SolvedE ⟨false, r, 0⟩ A m T N e)
    (geo : ∀ i x kd P d R, i < 6 → Plan ⟨false, r, 0⟩ A m T N i x kd P d R →
      ∃ x' kd' P' d' R', x' ≤ x + e i + restCost true 0 S ∧ Plan ⟨true, r ++ S, 0⟩ A m' T N i x' kd' P' d' R') :
    Solved ⟨true, r ++ S, 0⟩ A m' T N := by
  classical
  unfold SolvedE at h
  unfold Solved
  simp only at h ⊢
  rw [unit_app hr hS true N, lone_app hr hS true, old_split hr hS true T N, head_app hr]
  rw [lone_false] at h
  rcases h with h | ⟨cs, ds, h1, h2, h3, h4⟩
  · exact Or.inl h
  · refine Or.inr ?_
    generalize hps : probs (losses (unitK ⟨false, r, 0⟩ N)) = ps at h1 h2 h3 h4 ⊢
    have l6 : ps.length ≤ 6 := hps ▸ probs_six _
    have ex : ∀ i, ∃ y, i < ps.length → y ≤ ds.getD i 0 + restCost true 0 S ∧ ∃ kd P d R, Plan ⟨true, r ++ S, 0⟩ A m' T N i y kd P d R := by
      intro i
      by_cases hi : i < ps.length
      · obtain ⟨a1, kd, P, d, R, a2⟩ := h3 i hi
        obtain ⟨x', kd', P', d', R', b1, b2⟩ := geo i _ kd P d R (by omega) a2
        exact ⟨x', fun _ => ⟨by rw [a1]; exact b1, kd', P', d', R', b2⟩⟩
      · exact ⟨0, fun c => absurd c hi⟩
    choose f hf using ex
    have gf : ∀ i, i < ps.length → ((List.range ps.length).map f).getD i 0 = f i := by
      intro i hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl
    refine ⟨(List.range ps.length).map f, by simp, fun i hi => by rw [gf i hi]; exact (hf i hi).2, ?_⟩
    have z := zip_le allow (restCost true 0 S) ps ((List.range ps.length).map f) ds (by simp) h2 (fun i hi => by rw [gf i hi]; exact (hf i hi).1)
    rw [Nat.add_mul]
    omega

/-- **the rest of the plan can come back to the dead nodes**: rays of 2, 2, 2, 2 and 30 edges; the node number 10 of the plan, on its last ray, is `(0, -2)`, dead after the loss of step 0 of the edge at the
front.  The text decides plans that begin with 2, 2, 2 edges by new plans that end at the third corner, node number 6; followed by the old rest such a plan is not alive. -/
theorem rest_dead : node (0, 0) (dirs 0 [2, 2, 2, 2, 30]) 10 = (0, -2) ∧ dead 3 0 (0, -2) = true ∧ dead 0 0 (0, -2) = true ∧ (dirs 0 [2, 2, 2]).length = 6 := by decide +kernel

/-- no virtual plan for the whole of this old plan keeps its last two rays -/
theorem rest_dead_plan {A : ℕ → ℤ} {m N x kd : ℕ} {P : ℤ × ℤ} {d : ℤ} {R : List ℕ} (h : Plan ⟨true, [2, 2, 2, 2, 30], 0⟩ A m 0 N 0 x kd P d R) :
    ((0, -2) : ℤ × ℤ) ∉ (nodes P (dirs d R)).tail := fun c => by
  have := h.alive.1 _ (List.mem_append_left _ c)
  rw [if_neg (by decide : ¬ (0 : ℕ) = 1)] at this
  exact absurd this (by decide +kernel)

end KagomeFront.Pic
