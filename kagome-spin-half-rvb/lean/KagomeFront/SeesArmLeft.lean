/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.AwaySix

/-! # The fields `left` and `tip` of `UnitAway`, for every board

* **`Board.left_fan`**: at a node `p (k+1)` of the plan (`o <= k`) every neighbour in a direction strictly to the left of the next edge, up to 120 degrees to the left of the edge before, is not on the right side of the chain.  From `hit_numbers`: a path on the right side that reaches this neighbour would hit the plan from the right.
* `Board.left_next`, `Board.left_tip`: the two fields.  No law, no `K'`, no window; only that the plan goes on (`o + 1 < n`).
* **`away_unit`**: `UnitAway` in phase 6 from the region alone. -/

namespace KagomeFront

open Win

theorem u_left (D : ℤ) : u (D + 1) = u D + u (D + 2) := by
  have a : dir6 (D + 1) = (dir6 D + 1) % 6 := by unfold dir6; omega
  have b : dir6 (D + 2) = (dir6 D + 2) % 6 := by unfold dir6; omega
  have key : ∀ d, d < 6 → U ((d + 1) % 6) = U d + U ((d + 2) % 6) := by decide
  rw [u_dir6 (D + 1), u_dir6 D, u_dir6 (D + 2), a, b]; exact key _ (dir6_lt _)

theorem u_rev (D : ℤ) : u D + u (D + 3) = 0 := by
  have b : dir6 (D + 3) = (dir6 D + 3) % 6 := by unfold dir6; omega
  have key : ∀ d, d < 6 → U d + U ((d + 3) % 6) = 0 := by decide
  rw [u_dir6 D, u_dir6 (D + 3), b]; exact key _ (dir6_lt _)

/-- **the left fan at a node of the plan is not on the right side** -/
theorem Board.left_fan (B : Board) {k : ℕ} (k1 : B.o ≤ k) (k2 : k + 1 < B.n) {δ : ℤ} (h1 : B.Γ.D (k + 1) < δ) (h2 : δ ≤ B.Γ.D k + 2) : ¬ B.Right (B.Γ.p (k + 1) + u δ) := by
  rintro ⟨y, y1, y2, m, W, F⟩
  have a1 := B.a_pos
  have lt := F.lt
  have e : B.Γ.p (k + 1) = W.p m + u (δ + 3) := by rw [F.ends, add_assoc, u_rev, add_zero]
  obtain ⟨κ, k0, -, H⟩ := hit_numbers (P := B.Γ) (g := B.g) (i := y) (j := k) W (by omega) lt.le (by omega) k2.le B.base
    (fun i hi => by
      rcases Nat.lt_or_ge i B.n with q | q
      · exact (B.target i q).le
      · rw [show i = B.n by omega])
    F.same_p F.same_D F.off F.low F.high e
  rw [if_pos lt] at H
  obtain ⟨-, q2, q3⟩ := H (by have := F.right; omega)
  have q2 := q2 F.right
  have q3 := q3 k2
  have r := B.right k k1 k2
  omega

/-- **the field `left`** (at every front, also without a corner) -/
theorem Board.left_next (B : Board) (o2 : B.o + 1 < B.n) : ¬ B.Right (B.Γ.p B.o + u (B.Γ.D B.o + 1)) := by
  have r := B.right B.o le_rfl o2
  have h := B.left_fan (k := B.o) le_rfl o2 (δ := B.Γ.D B.o + 2) (by omega) le_rfl
  rwa [B.Γ.step B.o B.o_lt, add_assoc, ← u_left] at h

/-- **the field `tip`**, at every right corner of the plan -/
theorem Board.left_tip (B : Board) {k : ℕ} (k1 : B.o ≤ k) (k2 : k + 1 < B.n) (h : B.Γ.D (k + 1) ≠ B.Γ.D k) : ¬ B.Right (B.Γ.fin k) := by
  have r := B.right k k1 k2
  exact B.left_fan k1 k2 (by omega) (by omega)

/-- **`UnitAway` in phase 6 from the region alone** -/
theorem away_unit {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {W : ℤ} {I : Inv} {s : State c K Kf (lawI c K Kf Λ x W I)} (p6 : s.ph = 6) (ns : ¬ s.start) (o2 : s.B.o + 1 < s.B.n) {Ω₀ : Set (ℤ × ℤ)} {N len : ℕ}
    (front : s.B.Γ.p s.B.o ∈ Ω₀ ∧ ∀ e, e < 6 → s.B.Γ.p s.B.o + U e ∈ Ω₀) (next : ∀ e, e < 6 → s.B.Γ.p (s.B.o + 1) + U e ∈ Ω₀) (far : 3 < len → ∀ e, e < 6 → s.B.Γ.fin s.B.o + U e ∈ Ω₀) (np : 3 < len → ∀ b, s.B.Γ.p (s.B.o + 1) ≠ kn x b) :
    UnitAway Ω₀ (kSteps x N) s.B len :=
  away_six p6 ns front next far np (fun _ => s.B.left_next o2) (fun _ => s.B.left_tip le_rfl o2)

end KagomeFront

#print axioms KagomeFront.Board.left_fan
#print axioms KagomeFront.Board.left_next
#print axioms KagomeFront.Board.left_tip
#print axioms KagomeFront.away_unit
