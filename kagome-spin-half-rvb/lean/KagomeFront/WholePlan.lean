/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.RestUsable

/-! # (8.1) for whole plans, with the rest of the old plan

`PlanW`: a new plan for the whole of the old plan `l`: a plan of the test for `l` itself, or a plan `R` of the test for the first `k` rays, followed by the rest of the old plan, whose nodes and overshoots are not
dead in the sense of `DeadW`.  `whole_w`: (8.1) holds with such plans.  Hypothesis: `BeginningsK`, that is `BeginningsT` with the condition of `rest_usable` on `k`. -/

namespace KagomeFront

open Pic Cost

/-- a new plan of cost `x` for the whole of the old plan `l` after the loss of step `i` -/
def Board.PlanW (B : Board) (l : List ℕ) (r T N i x : ℕ) : Prop :=
  (∃ m kd P d R, m ≤ B.o - B.a ∧ Plan ⟨true, l, 0⟩ B.back m T N i x kd P d R) ∨
  ∃ k m y kd P d R, 1 ≤ k ∧ k < l.length ∧ (2 ≤ k ∨ 6 ≤ l.headD 0) ∧ m ≤ B.o - B.a ∧ Plan ⟨false, l.take k, 0⟩ B.back m T N i y kd P d R ∧ x = y + restCost true 0 (l.drop k) ∧
    ∀ q ∈ (nodes (lastNode (0, 0) (dirs 0 (l.take k))) (dirs (-k) (l.drop k))).tail ++ tips (lastNode (0, 0) (dirs 0 (l.take k))) (dirs (-k) (l.drop k) ++ [-(l.length : ℤ)]),
      ¬ DeadW B.back (B.o - B.a) r (l.headD 0) i q

/-- (8.1) for the whole plan `l`, with new plans in the sense of `PlanW` -/
def Board.SolvedW (C : ℕ) (B : Board) (l : List ℕ) (r T N : ℕ) : Prop :=
  let b : Beg := ⟨true, l, 0⟩
  let K := unitK b N
  let ps := probs (losses K)
  (K = 3 ∧ N = 1) ∨ ∃ cs : List ℕ, cs.length = ps.length ∧ (∀ i, i < ps.length → B.PlanW l r T N i (cs.getD i 0)) ∧ (∀ i, i < ps.length → cs.getD i 0 ≤ oldCost b T N + C) ∧
    (List.zipWith (fun p c => p * (c + allow)) ps cs).sum + full (losses K) * (1000 * edgesK K) ≤
      oldCost b T N * ps.sum + full (losses K) * H wA K T N (if b.lone then 4 else b.l.headD 0 - 1)

/-- **(8.1) for whole plans** (Lemma 8.2 with the repaired statement about the rest) -/
theorem whole_w (hb : BeginningsK) : ∃ J₀ C : ℕ, ∀ (B : Board) (l : List ℕ) (r T N : ℕ), B.Good l r T N J₀ → B.SolvedW C l r T N := by
  obtain ⟨J₁, hb⟩ := hb
  refine ⟨max J₁ (26 * 616177), J₁, fun B l r T N h => ?_⟩
  have g := h.mono (le_max_left J₁ (26 * 616177))
  obtain ⟨k, k1, k2, k3, m, hm, s⟩ := hb B l g.rays g.tips g.lengths g.far g.legal g.chain r T N g.cls g.cheap
  by_cases hk : k = l.length
  · subst hk
    rw [List.take_length, decide_eq_true rfl] at s
    unfold SolvedR at s
    unfold Board.SolvedW
    rcases s with s | ⟨cs, c1, c2, c4, c3⟩
    · exact Or.inl s
    · exact Or.inr ⟨cs, c1, fun i hi => by obtain ⟨kd, P, d, R, p⟩ := c2 i hi; exact Or.inl ⟨m, kd, P, d, R, hm, p⟩, c4, c3⟩
  · have kl : k < l.length := by omega
    have ht : l.take k ≠ [] := by rw [← List.length_pos_iff, List.length_take]; omega
    have hd : l.drop k ≠ [] := by rw [← List.length_pos_iff, List.length_drop]; omega
    have us : ∀ i, i < 6 → _ := fun i hi => rest_usable h (le_max_right J₁ (26 * 616177)) k1 kl (by omega) hi (-(l.length : ℤ))
    rw [decide_eq_false hk] at s
    have e1 := unit_app ht hd true N
    have e2 := lone_app ht hd true
    have e3 := old_split ht hd true T N
    have e4 : (l.take k ++ l.drop k).headD 0 = (l.take k).headD 0 := head_app ht
    rw [List.take_append_drop] at e1 e2 e3 e4
    unfold SolvedR at s
    unfold Board.SolvedW
    simp only at s ⊢
    rw [e1, e2, e3, e4]
    rw [lone_false] at s
    rcases s with s | ⟨cs, c1, c2, c4, c3⟩
    · exact Or.inl s
    · right
      generalize hps : probs (losses (unitK ⟨false, l.take k, 0⟩ N)) = ps at c1 c2 c3 c4 ⊢
      have l6 : ps.length ≤ 6 := hps ▸ probs_six _
      have gf : ∀ i, i < ps.length → (cs.map (· + restCost true 0 (l.drop k))).getD i 0 = cs.getD i 0 + restCost true 0 (l.drop k) := by
        intro i hi
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl
      refine ⟨cs.map (· + restCost true 0 (l.drop k)), by simpa using c1, fun i hi => ?_, fun i hi => by rw [gf i hi]; have := c4 i hi; omega, ?_⟩
      · obtain ⟨kd, P, d, R, p⟩ := c2 i hi
        exact Or.inr ⟨k, m, cs.getD i 0, kd, P, d, R, k1, kl, by omega, hm, p, gf i hi, us i (by omega)⟩
      · have z := zip_le allow (restCost true 0 (l.drop k)) ps (cs.map (· + restCost true 0 (l.drop k))) cs (by simpa using c1) c1 (fun i hi => le_of_eq (gf i hi))
        rw [Nat.add_mul]
        omega

end KagomeFront
