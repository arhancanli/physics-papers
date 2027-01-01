/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WholeNew
import KagomeFront.WholePlan
import KagomeFront.ReduceMain

/-! # The new plan of `whole_w` stays in front of the base path: it is cheap (`new_big`) -/

namespace KagomeFront

open Pic Cost

/-- the numbers of the two parts `l.take k`, `l.drop k` of the plan of a board -/
theorem Board.parts {B : Board} {l : List ℕ} (hl : B.Rays l) (hL : Lengths l) {k : ℕ} (k1 : 1 ≤ k) (kl : k < l.length) :
    (l.take k).length = k ∧ 1 ≤ (l.take k).sum ∧ 1 ≤ (l.drop k).sum ∧ B.o + (l.take k).sum + (l.drop k).sum = B.n ∧ ∀ x ∈ l.drop k, 2 ≤ x := by
  have on := B.o_lt
  have pos := lengths_pos hL
  have num := hl.1
  rw [dirs_length] at num
  have ltk : (l.take k).length = k := by rw [List.length_take]; omega
  have sumE : l.sum = (l.take k).sum + (l.drop k).sum := by rw [← List.sum_append, List.take_append_drop]
  have posS : ∀ z : List ℕ, z ≠ [] → (∀ x ∈ z, 1 ≤ x) → 1 ≤ z.sum := by
    intro z hz hx
    obtain ⟨x, z', rfl⟩ := List.exists_cons_of_ne_nil hz
    have := hx x (by simp)
    rw [List.sum_cons]; omega
  have s1 : 1 ≤ (l.take k).sum := posS _ (by rw [← List.length_pos_iff, ltk]; omega) (fun x hx => pos.2 x (List.mem_of_mem_take hx))
  have s2 : 1 ≤ (l.drop k).sum := posS _ (by rw [← List.length_pos_iff, List.length_drop]; omega) (fun x hx => pos.2 x (List.mem_of_mem_drop hx))
  refine ⟨ltk, s1, s2, by omega, fun x hx => ?_⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  refine Board.lengths_two hL x ?_
  cases l with
  | nil => simp at hx
  | cons z l => rw [List.drop_succ_cons] at hx; exact List.mem_of_mem_drop hx

theorem Board.first_setting {B : Board} {l : List ℕ} (hl : B.Rays l) (hL : Lengths l) {k : ℕ} (k1 : 1 ≤ k) (kl : k < l.length) :
    ∃ S : Setting B.n B.a B.o B.gt (dirs 0 (l.take k)), S.Γ = B.turned := by
  obtain ⟨-, s1, -, -, -⟩ := Board.parts hl hL k1 kl
  have hpre : dirs 0 (l.take k) <+: dirs 0 l := ⟨dirs (0 - ((l.take k).length : ℤ)) (l.drop k), by rw [← dirs_append, List.take_append_drop]⟩
  exact ⟨Board.setting hl hpre (by rw [dirs_length]; omega), rfl⟩

theorem high_arith {y rc cost Rs Xs t : ℕ} {an aa af az : ℤ} (c1 : 616177 * Rs ≤ cost + 14 * 616177) (c2 : cost = y) (c3 : 616177 * Xs ≤ rc + 7 * 616177)
    (ch : ((y + rc + 26 * 616177 : ℕ) : ℤ) ≤ 616177 * (an - aa)) (lp : an ≤ af + (Xs : ℤ)) (e : af ≤ az + ((Rs - t : ℕ) : ℤ)) : aa + 5 ≤ az := by
  have f1 : (616177 : ℤ) * Rs ≤ cost + 14 * 616177 := by exact_mod_cast c1
  have f3 : (616177 : ℤ) * Xs ≤ rc + 7 * 616177 := by exact_mod_cast c3
  have f2 : (cost : ℤ) = y := by exact_mod_cast c2
  have f4 : ((Rs - t : ℕ) : ℤ) ≤ Rs := by exact_mod_cast Nat.sub_le Rs t
  push_cast at ch
  linarith

/-- the new plan is at least five steps in front of the first node of the chain -/
theorem Board.new_high {B : Board} {l : List ℕ} (hl : B.Rays l) (hL : Lengths l) {A : ℕ → ℤ} {k m T N i y kd : ℕ} {P : ℤ × ℤ} {d : ℤ} {R : List ℕ} (k1 : 1 ≤ k) (kl : k < l.length)
    (p : Plan ⟨false, l.take k, 0⟩ A m T N i y kd P d R)
    (cheap' : ((y + restCost true 0 (l.drop k) + 26 * 616177 : ℕ) : ℤ) ≤ 616177 * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a))) :
    ∀ t, t ≤ (dirs d R).length → advance B.gt (B.turned.p B.a) + 5 ≤ advance B.gt (node P (dirs d R) t) := by
  intro t ht
  obtain ⟨ltk, s1, s2, sn, two⟩ := Board.parts hl hL k1 kl
  obtain ⟨S, hS⟩ := Board.first_setting hl hL k1 kl
  have fits : Fits false (dirs 0 (l.take k)) P (dirs d R) := p.fits
  have endN : node P (dirs d R) (dirs d R).length = B.turned.p (B.o + (l.take k).sum) := by
    have := S.node_F _ le_rfl
    rw [hS, dirs_length] at this
    rw [fits.arrive rfl, dirs_length]; exact this.symm
  have c1 := new_big kd false p.two
  have c2 := p.cost_eq
  have pl : Beg.place ⟨false, l.take k, 0⟩ d = 0 := rfl
  rw [pl] at c2
  have c3 := restCost_ge true (l.drop k) two
  have lp := (B.Γ.lip B.g (B.o + (l.take k).sum) (l.drop k).sum (by omega)).2
  rw [sn] at lp
  have e := edges_needed B.gt P (dirs d R) t ((dirs d R).length - t) (by omega)
  rw [Nat.add_sub_cancel' ht, endN, Board.turned_adv, dirs_length] at e
  rw [Board.turned_adv]
  have q := high_arith (t := t) (az := advance B.gt (node P (dirs d R) t) + advance B.g (B.Γ.p B.o)) c1 c2 c3 cheap' lp (by linarith)
  linarith

theorem Board.new_clear {B : Board} {l : List ℕ} {F N : List ℤ} {P : ℤ × ℤ} (S : Setting B.n B.a B.o B.gt F) (hS : S.Γ = B.turned)
    (high : ∀ t, t ≤ N.length → advance B.gt (B.turned.p B.a) + 5 ≤ advance B.gt (node P N t)) : S.Clear P N := fun t ht => by
  have h0 := high t ht
  rw [hS]
  refine ⟨fun i' hi c => ?_, ?_⟩
  · rw [← c, Board.turned_adv, Board.turned_adv] at h0
    have := B.slit i' (by omega)
    linarith
  · rw [Board.turned_adv]
    rw [Board.turned_adv] at h0
    have := B.slit 0 (by have := B.a_pos; omega)
    linarith

end KagomeFront
