/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LineB.Legal

/-! # What Section 9 needs from the costs of a line

`State.cost_ge` (Lawful) asks for `η` per edge up to a constant `K`: `Gen.old_ge`, `K = 14 η`.  `State.cost_last` asks for the other side for a plan that is only a last ray, up to its first edge: here,
`K = 3 η`, for every line.  Finite lists below length 8, then the period (`per_le`). -/

namespace KagomeFront.Pic.Gen

open Cost

variable {ℓ : Line}

theorem per_le (F : ℓ.Full) {f : ℕ → ℕ} (hf : ∀ L, 6 ≤ L → f (L + 2) = f L + ℓ.h) {C : ℕ} (b : ∀ L < 8, f L ≤ ℓ.eta * L + C) (L : ℕ) : f L ≤ ℓ.eta * L + C := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    rcases Nat.lt_or_ge L 8 with h | h
    · exact b L h
    · obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
      have := ih m (by omega)
      have := F.two
      rw [hf m (by omega), Nat.mul_add]; omega

/-- the finite lists -/
structure Line.Upper (ℓ : Line) : Prop where
  lone : ∀ T < 2, ∀ L < 8, lray ℓ.w T L ≤ ℓ.eta * L + 3 * ℓ.eta
  tail : ∀ T < 2, ∀ N < 4, ∀ L < 8, ltail ℓ.w T L N ≤ ℓ.eta * L + 3 * ℓ.eta
  one : ∀ T < 2, ray ℓ.w T 1 ≤ 4 * ℓ.eta ∧ ∀ N < 4, 1 ≤ N → tip ℓ.w T N 1 ≤ 4 * ℓ.eta
  last : ∀ L < 8, X ℓ.w true 1 (L + 1) ≤ ℓ.eta * (L + 1)

theorem upperA : lineA.Upper := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem upperlA : lA.Upper := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem upperB : lineB.Upper := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem upperC : lineC.Upper := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **A plan that is one last ray costs at most `η` for every edge, up to `3 η`.** -/
theorem lone_le (F : ℓ.Full) (U : ℓ.Upper) {T N : ℕ} (hT : T = 0 ∨ T = 1) (hN : N ≤ 3) (L : ℕ) : oldCost ℓ ⟨true, [L], 0⟩ T N ≤ ℓ.eta * L + 3 * ℓ.eta := by
  have T2 : T < 2 := by omega
  change (if N = 0 then lray ℓ.w T L else ltail ℓ.w T L N) + 0 ≤ _
  rw [Nat.add_zero]
  split_ifs with h
  · exact per_le F (f := lray ℓ.w T) (fun L hL => lray_two F.toGood hT hL) (U.lone T T2) L
  · exact per_le F (f := fun L => ltail ℓ.w T L N) (fun L hL => ltail_per F.per hT (by omega) (by omega)) (U.tail T T2 N (by omega)) L

/-- the same for a plan with one edge before its last ray (the state after a unit that has cut the ray but for one edge) -/
theorem one_le (F : ℓ.Full) (U : ℓ.Upper) {T N : ℕ} (hT : T = 0 ∨ T = 1) (hN : N ≤ 3) {L : ℕ} (hL : 1 ≤ L) : oldCost ℓ ⟨true, [1, L], 0⟩ T N ≤ ℓ.eta * (1 + L) + 3 * ℓ.eta := by
  have T2 : T < 2 := by omega
  have h2 : ∀ L, X ℓ.w true 1 (L + 1) ≤ ℓ.eta * L + ℓ.eta := per_le F (f := fun L => X ℓ.w true 1 (L + 1)) (fun L hL => by change X ℓ.w true 1 (L + 1 + 2) = _; exact Cost.per F.per true 1 (by omega))
    (fun L hL => (U.last L hL).trans (by rw [Nat.mul_add, Nat.mul_one]))
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  have h2 := h2 m
  have h1 := U.one T T2
  have e : oldCost ℓ ⟨true, [1, m + 1], 0⟩ T N = (if N = 0 then ray ℓ.w T 1 else tip ℓ.w T N 1) + X ℓ.w true 1 (m + 1) := rfl
  rw [e, Nat.mul_add, Nat.mul_add, Nat.mul_one]
  split_ifs with h
  · have := h1.1; omega
  · have := h1.2 N (by omega) (by omega); omega

end KagomeFront.Pic.Gen

#print axioms KagomeFront.Pic.Gen.upperB
#print axioms KagomeFront.Pic.Gen.one_le
