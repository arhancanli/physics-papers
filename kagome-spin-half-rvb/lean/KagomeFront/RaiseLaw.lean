/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.RaiseSeen

/-! # The state with the straight board (split off from RaiseMake.lean because of the memory) -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

theorem law_of {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ} (P : Fare f η) {c : Params} {K Kf : ℝ} (Rm : Room c K Kf) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (K3 : 0 ≤ c.K₃) (hf : K ≤ c.η * Kf) (h2 : 8 + K ≤ c.K₂) {ι : Type*} [Fintype ι]
    (C : Coins (State c K Kf (lawF f c.n)) ι) {s : State c K Kf (lawF f c.n)} (h4 : s.ph ≤ 4) (p3 : s.ph ≠ 3) (ns : ¬ s.start) (tn : s.turn) (sf : (ruleOf C).safe c s) (R : Round s) (S : (ruleOf C).Sector c s) (d : Due s) {k₀ : ℕ} (hk : c.n + |av (s.B.g + 1) (s.B.Γ.p s.B.o)| + |av (s.B.g + 1) (s.B.Γ.p (s.B.o - 1))| + ((s.B.n : ℕ) : ℝ) ≤ k₀)
    {B₁ : Board} {z A M : ℕ} {b : Walk A} (Q : RaiseCorner s B₁ z) (T : B₁.Turn b s.B.a (z - s.B.a) M) (FT : T.board.Fine) (NM : k₀ ≤ M) (new2 : s.ph ≤ 2 → ∀ i, i < A → b.D i = 1 ∨ b.D i = 2) (new3 : 3 ≤ s.ph → ∀ i, i < A → b.D i = 4) :
    ∃ t : State c K Kf (lawF f c.n), TurnMove s t ∧ t.B = T.board ∧ ∀ q ∈ t.B.chainCut, q ∈ s.B.chainCut := by
  have a2 := Q.a2
  have o2 := Q.o2
  have a5 : s.B.a + 1 < s.B.o := by clear * - a2; omega
  have a6 : s.B.a < B₁.o := by clear * - a2 o2; omega
  have hi3 : 3 ≤ s.ph → ∃ i i' : ℕ, s.B.Γ.p s.B.a = (-(i' : ℤ), (i : ℤ) + i') := fun q => s.above (by clear * - q p3; omega) (by clear * - h4; omega)
  exact board_law P Rm hη hK K3 hf h2 C h4 ns tn sf R S d hk T FT Q.hp Q.hD Q.hg Q.hn' Q.o1 Q.o2 Q.z1 Q.z2 Q.z3 Q.sh (fun e => ⟨Q.zo e, Q.z4 e⟩) ⟨Q.zf, Q.b1, Q.b2⟩ le_rfl a5 a6 NM (fun _ => rfl) hi3 new2 new3

end KagomeFront

#print axioms KagomeFront.law_of
