/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LostRuns

/-! # `UnitAway` in phase 6: what follows from the law

The law gives that the chain is on the left of `K'` (`LeftK`); so the front is not on `K'`.  Left of `UnitAway`: the region (`front`, `next`, `far`) and the two fields about the right side of the chain (`left`, `tip`). -/

namespace KagomeFront

open Win

theorem left_ne {x : ℕ → ℤ} {v : ℤ × ℤ} (h : LeftK x v) (b : ℕ) : v ≠ kn x b := fun e => lt_irrefl _ ((h b (by rw [e]; rfl)).trans_eq (by rw [e]; rfl))

theorem away_six {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {W : ℤ} {I : Inv} {s : State c K Kf (lawI c K Kf Λ x W I)} (p6 : s.ph = 6) (ns : ¬ s.start) {Ω₀ : Set (ℤ × ℤ)} {N len : ℕ}
    (front : s.B.Γ.p s.B.o ∈ Ω₀ ∧ ∀ e, e < 6 → s.B.Γ.p s.B.o + U e ∈ Ω₀) (next : ∀ e, e < 6 → s.B.Γ.p (s.B.o + 1) + U e ∈ Ω₀) (far : 3 < len → ∀ e, e < 6 → s.B.Γ.fin s.B.o + U e ∈ Ω₀) (np : 3 < len → ∀ b, s.B.Γ.p (s.B.o + 1) ≠ kn x b)
    (left : s.B.Γ.D s.B.o = s.B.Γ.D (s.B.o - 1) + 1 → ¬ s.B.Right (s.B.Γ.p s.B.o + u (s.B.Γ.D s.B.o + 1))) (tip : 3 < len → s.B.Γ.D (s.B.o + 1) ≠ s.B.Γ.D s.B.o → ¬ s.B.Right (s.B.Γ.fin s.B.o)) : UnitAway Ω₀ (kSteps x N) s.B len :=
  ⟨front, next, far, off_line (left_ne ((s.toL.legal.2.2.2.2.2.1 ns p6).1 s.B.o s.B.a_le le_rfl).1), fun l3 => off_line (np l3), left, tip⟩

end KagomeFront

#print axioms KagomeFront.away_six
