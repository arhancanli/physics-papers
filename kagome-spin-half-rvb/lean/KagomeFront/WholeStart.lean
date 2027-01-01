/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WholeHigh
import KagomeFront.ReduceMain

/-! # Where the new plan leaves the chain -/

namespace KagomeFront

open Pic Cost

theorem two_unit (Q : ℤ × ℤ) (e : ℤ) : Q - u e ≠ Q + u e := by
  intro z
  have z1 := congrArg (advance e) z
  have z2 : advance e (Q - u e) + advance e (u e) = advance e Q := by rw [← advance_add, sub_add_cancel]
  rw [advance_add] at z1
  have u1 : advance e (u e) = 1 := (adv_unit e).1
  linarith

/-- the node behind the plan ahead: a node of the plan of the board is known -/
theorem Board.ahead_known {B : Board} {l : List ℕ} (hl : B.Rays l) {j t : ℕ} (ht : B.o + t ≤ B.n) : Known ⟨true, l, 0⟩ B.back j (B.turned.p (B.o + t)) := by
  have ht' : t ≤ (dirs 0 l).length := by rw [hl.1]; omega
  rw [Board.plan_node hl ht']
  have h1 : node (0, 0) (dirs 0 l) t ∈ nodes (0, 0) (Beg.path ⟨true, l, 0⟩) := by
    unfold Beg.path
    exact nodes_prefix ⟨_, rfl⟩ (mem_nodes _ _ _ ht')
  have h2 : Beg.near ⟨true, l, 0⟩ (node (0, 0) (dirs 0 l) t) := Or.inl rfl
  left
  unfold Beg.known
  exact List.mem_filter.2 ⟨List.mem_append_left _ h1, decide_eq_true h2⟩

/-- the end of the older line at a corner of the chain is no node of the board, if the base path does not meet it -/
theorem Board.end_free {B : Board} {l : List ℕ} (hl : B.Rays l) (chain : ∀ j, j < B.o - B.a → Far ⟨true, l, 0⟩ B.back j) {j : ℕ} (hj : j < B.o - B.a) (ne : B.back j ≠ out B.back j)
    (base : ∀ i, i < B.a → B.turned.p i ≠ nd B.back j + u (B.back j)) : ∀ i, i ≤ B.n → B.turned.p i ≠ nd B.back j + u (B.back j) := by
  intro i' hi' cP
  have ao := B.a_le
  have tipK := (chain j hj).line ne
  rcases Nat.lt_or_ge i' B.a with c1 | c1
  · exact base i' c1 cP
  rcases le_or_gt i' B.o with c2 | c2
  · have e1 := Board.nd_turned B (B.o - i') (by omega)
    rw [show B.o - (B.o - i') = i' by omega, cP] at e1
    rcases Nat.lt_trichotomy (B.o - i') (j + 1) with c3 | c3 | c3
    · exact tipK (Or.inr (Or.inl ⟨B.o - i', by omega, e1.symm⟩))
    · rw [c3] at e1
      exact two_unit (nd B.back j) (B.back j) e1
    · have fr := (chain (B.o - i' - 1) (by omega)).free
      rw [show B.o - i' - 1 + 1 = B.o - i' by omega, e1] at fr
      exact fr (Or.inr (Or.inr ⟨j, by omega, ne, rfl⟩))
  · obtain ⟨t, rfl⟩ : ∃ t, i' = B.o + t := ⟨i' - B.o, by omega⟩
    have q := Board.ahead_known hl (j := j) hi'
    rw [cP] at q
    exact tipK q

theorem Board.new_start {B : Board} {l : List ℕ} (hl : B.Rays l) (chain : ∀ j, j < B.o - B.a → Far ⟨true, l, 0⟩ B.back j) {b : Beg} {F : List ℤ} (S : Setting B.n B.a B.o B.gt F) (hS : S.Γ = B.turned)
    {m T N i y kd : ℕ} {P : ℤ × ℤ} {d : ℤ} {R : List ℕ} (hm : m ≤ B.o - B.a) (p : Plan b B.back m T N i y kd P d R) (cl : S.Clear P (dirs d R)) : ∃ Q ds, S.Starts P d (dirs d R) Q ds := by
  have ao := B.a_le
  have on : ∀ j, j ≤ m → P = nd B.back j → S.Starts P d (dirs d R) P (dirs d R) := fun j hj q =>
    Or.inl ⟨rfl, rfl, B.o - j, by omega, by omega, by rw [hS, q]; exact (Board.nd_turned B j (by omega)).symm⟩
  rcases p.start with ⟨-, j, q1, q2, -⟩ | ⟨-, j, q1, q2, q3, q4, -⟩ | ⟨-, -, -, q1, q2, -⟩
  · exact ⟨_, _, on j q1 q2⟩
  · have ne : B.back j ≠ out B.back j := by omega
    have fr := Board.end_free hl chain (j := j) (by omega) ne (fun i' hi' c => (cl 0 (Nat.zero_le _)).1 i' hi' (by rw [hS, node_zero, c, q4]))
    exact ⟨nd B.back j, d :: dirs d R, Or.inr ⟨by rw [q4, q3], rfl, ⟨B.o - j, by omega, by omega, by rw [hS]; exact (Board.nd_turned B j (by omega)).symm⟩, fun i' hi' => by rw [hS, q4]; exact fr i' hi'⟩⟩
  · exact ⟨_, _, on N q1 q2⟩

end KagomeFront
