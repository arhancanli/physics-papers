/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WallTools

/-! # Lemma S with the front put back; the end of an overshoot of the plan: see WallTools.lean -/

namespace KagomeFront

open Win Finset

namespace Board

variable {B : Board}

/-- the same path with the front put back to `l` -/
def backTo (B : Board) (l : ℕ) (al : B.a ≤ l) (lo : l ≤ B.o) (r : ∀ k, l ≤ k → k + 1 < B.n → B.Γ.D (k + 1) = B.Γ.D k ∨ B.Γ.D (k + 1) = B.Γ.D k - 1) : Board :=
  { B with o := l, a_le := al, o_lt := lt_of_le_of_lt lo B.o_lt, right := r }

/-- **Lemma S with the front put back**: a right chord that ends at `l ≤ o` has a left corner at `l` if only right corners follow -/
theorem back_strand (F : B.Fine) (low : B.Low) {m l : ℕ} {e : ℤ} (am : B.a ≤ m) (ml : m + 1 < l) (lo : l ≤ B.o) (r : ∀ k, l ≤ k → k + 1 < B.n → B.Γ.D (k + 1) = B.Γ.D k ∨ B.Γ.D (k + 1) = B.Γ.D k - 1)
    (he : B.Γ.p l = B.Γ.p m + u e) (e1 : B.Γ.D (m - 1) - 3 < e) (e2 : e < B.Γ.D m) : B.Γ.D (l - 1) < B.Γ.D l := by
  have on := B.o_lt
  have F' : (B.backTo l (by omega) lo r).Fine :=
    { a_lt := (by omega : B.a < l)
      deep := F.deep
      far := fun i hi => F.far i (lt_of_lt_of_le hi lo)
      turns := fun k h1 h2 => F.turns k h1 (le_trans h2 lo)
      two := F.two
      ends_ := F.ends_
      ends_ne := F.ends_ne }
  exact (strand (B := B.backTo l (by omega) lo r) F' low am ml le_rfl (lt_of_le_of_lt lo on) he e1 e2).2

/-- the end of the overshoot behind the first edge of the plan is no right neighbour of a chain node -/
theorem beta (F : B.Fine) (low : B.Low) (o2 : B.o + 2 < B.n) {μ : ℕ} {ε : ℤ} (aμ : B.a ≤ μ) (μo : μ ≤ B.o) (ε1 : B.Γ.D (μ - 1) - 3 < ε) (ε2 : ε < B.Γ.D μ) (c : B.Γ.D (B.o + 1) ≠ B.Γ.D B.o)
    (h : B.Γ.fin B.o = B.Γ.p μ + u ε) : False := by
  have ap := B.a_pos
  have c1 := (B.right B.o le_rfl (by omega)).resolve_left c
  have c2 := B.right (B.o + 1) (by omega) (by omega)
  have off : ∀ j, j ≤ B.n → B.Γ.p j ≠ B.Γ.p μ + u ε := fun j hj => by rw [← h]; exact F.ends_ B.o B.a_le (by omega) c j hj
  have s1 := B.Γ.step B.o (by omega)
  have s2 := B.Γ.step (B.o + 1) (by omega)
  rw [c1] at s2
  have h1 : B.Γ.p (B.o + 1) = B.Γ.p μ + u ε - u (B.Γ.D B.o) := by rw [← h]; unfold Walk.fin; abel
  rw [h1] at s2
  rcases μo.eq_or_lt with q | q
  · rw [← q] at h1 s1
    rw [s1] at h1
    have h2 : u (B.Γ.D μ) + u (B.Γ.D μ) = u ε := by
      have : B.Γ.p μ + (u (B.Γ.D μ) + u (B.Γ.D μ)) = B.Γ.p μ + u ε := by
        calc _ = B.Γ.p μ + u (B.Γ.D μ) + u (B.Γ.D μ) := by abel
          _ = _ := by rw [h1]; abel
      exact add_left_cancel this
    have x1 : ux (B.Γ.D μ) + ux (B.Γ.D μ) = ux ε := congrArg Prod.fst h2
    have x2 : uy (B.Γ.D μ) + uy (B.Γ.D μ) = uy ε := congrArg Prod.snd h2
    rcases u_cases ε with k | k | k | k | k | k <;> omega
  have dp := F.deep μ aμ (by omega)
  have fr := far7 F μo
  have nb := adv_nb B.g (B.Γ.p μ) ε
  obtain ⟨W, H, hW⟩ := leg aμ (by omega) ε1 ε2 off (by omega) (by omega)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := u_base ε
  have r6 : (B.Γ.D B.o - ε) % 6 = 0 ∨ (B.Γ.D B.o - ε) % 6 = 1 ∨ (B.Γ.D B.o - ε) % 6 = 2 ∨ (B.Γ.D B.o - ε) % 6 = 3 ∨ (B.Γ.D B.o - ε) % 6 = 4 ∨ (B.Γ.D B.o - ε) % 6 = 5 := by omega
  rcases r6 with r | r | r | r | r | r
  · rw [u_congr r] at h1
    exact B.Γ.simple μ (B.o + 1) (by omega) (by omega) (by rw [h1]; abel)
  · rw [u_congr (show (B.Γ.D B.o - (ε + 1)) % 6 = 0 by omega), b1] at h1
    have h1 : B.Γ.p (B.o + 1) = B.Γ.p μ + u (ε - 1) := by rw [h1]; abel
    by_cases z : B.Γ.D (μ - 1) - 3 < ε - 1
    · have := (strand F low aμ (by omega) (by omega) (by omega) h1 z (by omega)).1; omega
    · have bk := back_p B.Γ (k := μ - 1) (by omega)
      rw [show μ - 1 + 1 = μ by omega, show B.Γ.D (μ - 1) - 3 = ε - 1 by omega, ← h1] at bk
      exact B.Γ.simple (μ - 1) (B.o + 1) (by omega) (by omega) bk.symm
  · rw [u_congr (show (B.Γ.D B.o - (ε + 2)) % 6 = 0 by omega), u_congr (show (B.Γ.D B.o - 1 - (ε + 1)) % 6 = 0 by omega), b1, b2] at s2
    have := H.hit (by omega) (f := ε) hW (by omega) (by omega) (k := B.o + 1 + 1) (by omega) (by omega) (by rw [s2]; abel)
    rw [Nat.add_sub_cancel] at this
    omega
  · rw [u_congr (show (B.Γ.D B.o - (ε + 3)) % 6 = 0 by omega), b3] at h1
    have := H.hit (by omega) (f := ε) hW (by omega) (by omega) (k := B.o + 1) (by omega) (by omega) (by rw [h1]; abel)
    rw [Nat.add_sub_cancel] at this
    omega
  · rw [u_congr (show (B.Γ.D B.o - (ε - 2)) % 6 = 0 by omega), u_congr (show (B.Γ.D B.o - 1 - (ε - 3)) % 6 = 0 by omega), b4, b5] at s2
    have s2 : B.Γ.p (B.o + 1 + 1) = B.Γ.p μ + u (ε + 1) := by rw [s2, b1]; abel
    by_cases z : B.Γ.D μ = ε + 1
    · have st := B.Γ.step μ (by omega)
      rw [z, ← s2] at st
      exact B.Γ.simple (μ + 1) (B.o + 1 + 1) (by omega) (by omega) st
    · have := (strand F low aμ (by omega) (by omega) (by omega) s2 (by omega) (by omega)).1; omega
  · rw [u_congr (show (B.Γ.D B.o - (ε - 1)) % 6 = 0 by omega), u_congr (show (B.Γ.D B.o - 1 - (ε - 2)) % 6 = 0 by omega), b4] at s2
    exact B.Γ.simple μ (B.o + 1 + 1) (by omega) (by omega) (by rw [s2]; abel)

/-- and it is not two steps away on a straight line, if the node between is off the path -/
theorem beta2 (F : B.Fine) (o2 : B.o + 2 < B.n) {μ : ℕ} {ε : ℤ} (aμ : B.a ≤ μ) (μo : μ ≤ B.o) (ε1 : B.Γ.D (μ - 1) - 3 < ε) (ε2 : ε < B.Γ.D μ) (c : B.Γ.D (B.o + 1) ≠ B.Γ.D B.o)
    (off : ∀ j, j ≤ B.n → B.Γ.p j ≠ B.Γ.p μ + u ε) (h : B.Γ.fin B.o = B.Γ.p μ + u ε + u ε) (lo : advance B.g (B.Γ.p 0) ≤ advance B.g (B.Γ.fin B.o)) (hi : advance B.g (B.Γ.fin B.o) ≤ advance B.g (B.Γ.p B.n)) : False := by
  have ap := B.a_pos
  have c1 := (B.right B.o le_rfl (by omega)).resolve_left c
  have c2 := B.right (B.o + 1) (by omega) (by omega)
  have off2 : ∀ j, j ≤ B.n → B.Γ.p j ≠ B.Γ.p μ + u ε + u ε := fun j hj => by rw [← h]; exact F.ends_ B.o B.a_le (by omega) c j hj
  have s2 := B.Γ.step (B.o + 1) (by omega)
  rw [c1] at s2
  have h1 : B.Γ.p (B.o + 1) = B.Γ.p μ + u ε + u ε - u (B.Γ.D B.o) := by rw [← h]; unfold Walk.fin; abel
  rw [h1] at s2
  have dp := F.deep μ aμ (by omega)
  have fr := far7 F μo
  have nb := adv_nb B.g (B.Γ.p μ) ε
  obtain ⟨W, H, hW⟩ := leg aμ (by omega) ε1 ε2 off (by omega) (by omega)
  obtain ⟨W, H, hW⟩ := leg2 H hW (ε' := ε) (by omega) (by omega) off2 (by omega) (by rw [← h]; exact lo) (by rw [← h]; exact hi)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := u_base ε
  have r6 : (B.Γ.D B.o - ε) % 6 = 0 ∨ (B.Γ.D B.o - ε) % 6 = 1 ∨ (B.Γ.D B.o - ε) % 6 = 2 ∨ (B.Γ.D B.o - ε) % 6 = 3 ∨ (B.Γ.D B.o - ε) % 6 = 4 ∨ (B.Γ.D B.o - ε) % 6 = 5 := by omega
  rcases r6 with r | r | r | r | r | r
  · rw [u_congr r] at h1
    exact off (B.o + 1) (by omega) (by rw [h1]; abel)
  · rw [u_congr (show (B.Γ.D B.o - (ε + 1)) % 6 = 0 by omega), u_congr (show (B.Γ.D B.o - 1 - ε) % 6 = 0 by omega), b1] at s2
    have := H.hit (by omega) (f := ε - 1) hW (by omega) (by omega) (k := B.o + 1 + 1) (by omega) (by omega) (by rw [s2]; abel)
    rw [Nat.add_sub_cancel] at this
    omega
  · rw [u_congr (show (B.Γ.D B.o - (ε + 2)) % 6 = 0 by omega), u_congr (show (B.Γ.D B.o - 1 - (ε + 1)) % 6 = 0 by omega), b1, b2] at s2
    have := H.hit (by omega) (f := ε) hW (by omega) (by omega) (k := B.o + 1 + 1) (by omega) (by omega) (by rw [s2]; abel)
    rw [Nat.add_sub_cancel] at this
    omega
  · rw [u_congr (show (B.Γ.D B.o - (ε + 3)) % 6 = 0 by omega), b3] at h1
    have := H.hit (by omega) (f := ε) hW (by omega) (by omega) (k := B.o + 1) (by omega) (by omega) (by rw [h1]; abel)
    rw [Nat.add_sub_cancel] at this
    omega
  · rw [u_congr (show (B.Γ.D B.o - (ε - 2)) % 6 = 0 by omega), u_congr (show (B.Γ.D B.o - 1 - (ε - 3)) % 6 = 0 by omega), b4, b5] at s2
    have := H.hit (by omega) (f := ε + 2) hW (by omega) (by omega) (k := B.o + 1 + 1) (by omega) (by omega) (by rw [s2, b2]; abel)
    rw [Nat.add_sub_cancel] at this
    omega
  · rw [u_congr (show (B.Γ.D B.o - (ε - 1)) % 6 = 0 by omega), u_congr (show (B.Γ.D B.o - 1 - (ε - 2)) % 6 = 0 by omega), b4] at s2
    exact off (B.o + 1 + 1) (by omega) (by rw [s2]; abel)

end Board

end KagomeFront
#print axioms KagomeFront.Board.back_strand
#print axioms KagomeFront.Board.beta
#print axioms KagomeFront.Board.beta2
