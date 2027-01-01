/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WholePieces

/-! # Where the joined path starts, and its cost -/

namespace KagomeFront

open Cost Pic

/-- where the joined path starts, and its cost -/
theorem Board.join_begins {B : Board} {l : List ℕ} {b : Beg} {m T N i y kd v b₀ : ℕ} {P : ℤ × ℤ} {d d' : ℤ} {R X l' : List ℕ} {F : List ℤ} {Dead : ℤ × ℤ → Prop} (S : Setting B.n B.a B.o B.gt F) (hS : S.Γ = B.turned)
    (ao : B.a < B.o) (hm : m ≤ B.o - B.a) (i6 : i < 6) (p : Plan b B.back m T N i y kd P d R) (hb : b.last = false) (hl : b.lg = 0) (hX : X ≠ []) (hXX : ∀ x ∈ X, 2 ≤ x)
    (dd : ∀ q, Dead q → Pic.dead (if T = 1 then N else 3) i q = true)
    (hv : v < (dirs d R).length) (con : 0 < v → ∃ k, B.a ≤ k ∧ k ≤ B.o ∧ B.turned.p k = node P (dirs d R) v)
    {pre : List ℕ} {q : ℕ} (e : R = pre ++ q :: l') (b1 : 1 ≤ b₀) (b2 : b₀ ≤ q) (b3 : pre.sum + q = v + b₀) (hd : d' = d - (pre.length : ℕ)) :
    ∃ ex, S.Begins Dead (node P (dirs d R) v) d' ex ∧ (ex = 0 → Rel wA (y + restCost true 0 X) 0 0 (b₀ :: (l' ++ X))) ∧
      (ex = 1 → ∀ z : Fin 6, 2 ≤ z.val → Cost.plan wA z b₀ (l' ++ X) ≤ y + restCost true 0 X) := by
  have on := B.o_lt
  obtain ⟨q₀, r₀, hR⟩ : ∃ q₀ r₀, R = q₀ :: r₀ := by
    cases R with
    | nil => exact absurd p.first (by simp)
    | cons q r => exact ⟨q, r, rfl⟩
  have q1 : 1 ≤ q₀ := by have := p.first; rw [hR] at this; exact this
  have cost : newCost kd false 0 (q₀ :: r₀) = y := by
    have c := p.cost_eq
    have pl : b.place d = 0 := by unfold Beg.place; rw [if_pos hl]
    rwa [pl, hb, hR] at c
  have big : ∀ x ∈ r₀ ++ X, 2 ≤ x := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact p.two x (by rw [hR]; exact hx)
    · exact hXX x hx
  have el : q₀ :: (r₀ ++ X) = pre ++ q :: (l' ++ X) := by rw [← List.cons_append, ← hR, e, List.append_assoc, List.cons_append]
  rcases Nat.eq_zero_or_pos v with v0 | v0
  · clear con
    have p0 : pre = [] := by
      cases pre with
      | nil => rfl
      | cons p' pre =>
        exfalso
        have : p' = q₀ := by rw [e] at hR; exact (List.cons.inj hR).1
        rw [List.sum_cons] at b3; omega
    subst p0
    rw [List.nil_append] at el
    obtain ⟨e1, e2⟩ := List.cons.inj el
    rw [List.sum_nil] at b3
    have eb : b₀ = q₀ := by omega
    rw [← e2, v0, node_zero, eb]
    have dq : d' = d := by rw [hd]; simp
    have start : ∀ j, j ≤ m → P = nd B.back j → ∃ k, B.a ≤ k ∧ k ≤ B.o ∧ S.Γ.p k = P := fun j j1 j2 => ⟨B.o - j, by omega, by omega, by rw [hS, j2, Board.nd_turned B j (by omega)]⟩
    have zero : kd ≠ 1 → Rel wA (y + restCost true 0 X) 0 0 (q₀ :: (r₀ ++ X)) := fun h => Rel.start 0 (join_cost hX cost 0 (Or.inl ⟨h, rfl⟩)) q1 (by simp) big
    rcases p.start with ⟨h, j, j1, j2, -⟩ | ⟨h, j, j1, j2, j3, j4, j5⟩ | ⟨h, -, -, h1, h2, -⟩
    · exact ⟨0, Or.inl ⟨rfl, start j j1 j2⟩, fun _ => zero (by omega), fun h => absurd h (by omega)⟩
    · have ho : j < B.o := by omega
      have e1 : B.turned.D (B.o - (j + 1) + 1) = out B.back j := by rw [show B.o - (j + 1) + 1 = B.o - j by omega, Board.out_turned B (by omega)]
      have e2 : B.turned.D (B.o - (j + 1)) = B.back j := (Board.back_turned B ho).symm
      refine ⟨1, Or.inr ⟨rfl, fun h' => ?_, B.o - (j + 1), by omega, by omega, ?_, ?_, ?_, fun k' k1 k2 k3 h' => ?_⟩, fun h => absurd h (by omega), fun _ z hz => join_cost hX cost z (Or.inr ⟨h, hz⟩)⟩
      · have := p.alive.2 (by omega)
        rw [dd _ h'] at this; exact absurd this (by decide)
      · rw [hS, e1, e2]; omega
      · rw [hS, e2, dq]; exact j3
      · rw [hS, Board.fin_back B ho]; exact j4
      · rw [hS] at k3 h'
        refine j5 (Or.inr (Or.inr ⟨B.o - (k' + 1), by omega, fun e => ?_, ?_⟩))
        · rw [Board.back_turned B (by omega), Board.out_turned B (by omega), show B.o - (B.o - (k' + 1) + 1) = k' by omega, show B.o - (B.o - (k' + 1)) = k' + 1 by omega] at e
          omega
        · rw [← Board.fin_back B (by omega), show B.o - (B.o - (k' + 1) + 1) = k' by omega, ← dq]; exact h'
    · exact ⟨0, Or.inl ⟨rfl, start N h1 h2⟩, fun _ => zero (by omega), fun h => absurd h (by omega)⟩
  · obtain ⟨k₀, kk⟩ := con v0
    clear con
    have cut : pre = [] → b₀ + 1 + 0 ≤ q := fun h => by rw [h, List.sum_nil] at b3; omega
    refine ⟨0, Or.inl ⟨rfl, by rw [hS]; exact ⟨k₀, kk⟩⟩, fun _ => ?_, fun h => absurd h (by omega)⟩
    by_cases hk : kd = 1
    · have H : Rel wA (y + restCost true 0 X) 2 0 (q₀ :: (r₀ ++ X)) := Rel.start 0 (join_cost hX cost 2 (Or.inr ⟨hk, by decide⟩)) q1 (fun h => absurd h (by decide)) big
      exact Rel.cut loopA H el b1 cut b2
    · have H : Rel wA (y + restCost true 0 X) 0 0 (q₀ :: (r₀ ++ X)) := Rel.start 0 (join_cost hX cost 0 (Or.inl ⟨hk, rfl⟩)) q1 (by simp) big
      exact Rel.cut loopA H el b1 cut b2

end KagomeFront
