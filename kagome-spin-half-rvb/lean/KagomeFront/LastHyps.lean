/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LawK
import KagomeFront.LastLine

/-! # Step (f): the hypotheses of `Board.line_behind` hold in every state in which `LastK` asks for the new target line

`R` is a bound for `n / 2^21 + K / η` (excess of the plan over its last ray, from `Due`), and `n` is large.  So the board of `LastK` exists: `lastK_board`.  Left of `LastK`: the marks of the new state. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

variable {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {w W : ℤ} {ι : Type*} [Fintype ι]

theorem lastK_board (Rm : Room c K Kf) (k : KLine x w) {V : ℤ} (hK : c.K₂ ≤ V) (hW : 0 ≤ V + w) {C : Coins (State c K Kf (lawK c K Kf Λ x W)) ι} (s : State c K Kf (lawK c K Kf Λ x W)) (p5 : s.ph = 5) (ns : ¬ s.start) (tn : s.turn)
    (sf : (ruleOf C).safe c s) (S : (ruleOf C).Sector c s) (d : Due s) {R : ℕ} (hR : c.n / 2097152 + K / c.η ≤ R) (hR' : (R : ℝ) ≤ c.n / 524288) (big : ((9 + V + w + 4 * R : ℤ) : ℝ) ≤ c.n / 2) :
    ∃ (B' : Board) (z T : ℕ), (B'.g = 5 ∧ B'.a = s.B.a ∧ B'.o = s.B.o ∧ (∀ i, B'.Γ.p i = s.B.Γ.p i) ∧ (∀ i, B'.Γ.D i = s.B.Γ.D i) ∧ B'.n ≤ s.B.n ∧ B'.top = s.B.top) ∧
      (9 ≤ B'.rr ∧ B'.rr ≤ 9 + V + w + 3 * R ∧ (B'.n : ℤ) ≤ s.B.o + 9 + V + w + 6 * R) ∧ (s.B.o ≤ z ∧ z ≤ s.B.o + R ∧ z + 9 ≤ B'.n ∧ ∀ i, z ≤ i → i < s.B.n → s.B.Γ.D i = s.B.g) ∧
      9 ≤ T ∧ (B'.Γ.p B'.n).2 = -(T : ℤ) ∧ x (T - 9) + 9 ≤ (B'.Γ.p B'.n).1 := by
  have g5 : s.B.g = 5 := by rw [s.dir_eq, if_pos (by omega), p5]; rfl
  have on := s.B.o_lt
  have hη := Rm.η
  have near : -2 * (s.B.Γ.p s.B.o).1 - (s.B.Γ.p s.B.o).2 ≤ V := by exact_mod_cast ((s.legal.2.2.2.2.1 ns p5).2.2.1 ((s.legal.2.2.2.2.1 ns p5).1.1 tn)).trans hK
  have far := s.legal.2.2.2.1 ns (by omega)
  have cost := s.cost_ge ns (by omega)
  have few' : ((s.B.n : ℝ) - s.B.o - ((s.B.rr : ℤ) : ℝ)) ≤ R := by
    refine le_trans ?_ hR
    refine le_of_mul_le_mul_left ?_ hη
    have e : c.η * (c.n / 2097152 + K / c.η) = c.η * c.n / 2097152 + K := by field_simp
    rw [e]
    have := d.1
    linarith
  have few : (s.B.n : ℤ) - s.B.o - s.B.rr ≤ R := by exact_mod_cast few'
  have a5 : ∀ v : ℤ × ℤ, advance 5 v = -v.2 := fun v => by simp [advance, adv]
  have deep : (s.B.Γ.p s.B.o).2 ≤ -(R : ℤ) := by
    have q := (S (by change s.ph ≤ 5; omega)).2
    rw [dir_g, g5] at q
    have q := hR'.trans q
    change (R : ℝ) ≤ ((advance 5 (s.B.Γ.p s.B.o) : ℤ) : ℝ) at q
    rw [a5] at q
    have q : (R : ℤ) ≤ -(s.B.Γ.p s.B.o).2 := by exact_mod_cast q
    omega
  refine Board.line_behind k g5 hW near few deep ?_
  have fr := (abs_le.1 (sf.2.1 5)).2
  change ((advance 5 (s.B.Γ.p s.B.o) : ℤ) : ℝ) ≤ c.n / 2 at fr
  have ln := (s.B.Γ.lip 5 s.B.o (s.B.n - s.B.o) (by omega)).2
  rw [show s.B.o + (s.B.n - s.B.o) = s.B.n by omega, Nat.cast_sub on.le] at ln
  have ln : ((advance 5 (s.B.Γ.p s.B.n) : ℤ) : ℝ) ≤ ((advance 5 (s.B.Γ.p s.B.o) : ℤ) : ℝ) + ((s.B.n : ℝ) - s.B.o) := by exact_mod_cast ln
  rw [g5] at far
  change c.n ≤ ((advance 5 (s.B.Γ.p s.B.n) : ℤ) : ℝ) at far
  have fin : ((9 + V + w + 3 * R : ℤ) : ℝ) ≤ ((s.B.rr : ℤ) : ℝ) := by push_cast at big ⊢; linarith
  exact_mod_cast fin

end KagomeFront
