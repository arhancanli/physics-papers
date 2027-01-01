/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.TouchDir
import KagomeFront.OverSum

/-! # The overshoot to the right, `D o = 6`, that ends on `K'`

The corner `p (o + 1)` is the left neighbour of a node of `K'`, the plan goes on in the direction 5 along `K'`.  **`over_six`**: no edge of this plan crosses the half-row on the left of `y`: otherwise `y` lies between the plan and `K'`, on an edge whose ends are nodes of the plan or direct left neighbours of it (`Board.left_fan`), and none of them is on the right. -/

set_option maxHeartbeats 3200000

namespace KagomeFront

open Finset Win

variable {x : ℕ → ℤ} {w : ℤ} {B : Board} {y : ℤ × ℤ}

theorem over_six (k : KLine x w) (g5 : B.g = 5) (endr : ∀ j : ℕ, (B.Γ.p B.n).2 = -(j : ℤ) → x j ≤ (B.Γ.p B.n).1) (ly : LeftY x y ∨ -3 < y.2) {X : ℤ × ℤ} {e : ℤ} (hr : B.Right (X + u e)) (ye : y = third X (X + u e) 1 ∨ y = third X (X + u e) 2) {b : ℕ} (mn : B.o + 1 < B.n) (hD : B.Γ.D (B.o + 1) = B.Γ.D B.o - 1) (h6 : B.Γ.D B.o = 6)
    (v1 : (B.Γ.p (B.o + 1)).1 + 1 = x b) (v2 : (B.Γ.p (B.o + 1)).2 = -(b : ℤ)) (dm : (B.Γ.p (B.o + 1)).2 ≤ -5) : ∀ i, B.o + 1 ≤ i → i < B.n → eg y (B.Γ.p i) (B.Γ.p (i + 1)) = 0 := by
  have ol := B.o_lt
  have five : ∀ i, B.o ≤ i → i < B.n → 5 ≤ B.Γ.D i := fun i i1 i2 => plan_dir g5 (B.n - i - 1) i i1 (by omega)
  have r5 : ∀ i, B.o + 1 ≤ i → i < B.n → B.Γ.D i = 5 := fun i i1 i2 => by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le i1
    have a := five (B.o + 1 + t) (by omega) i2
    have b := plan_fall (B := B) (i₀ := B.o + 1) (by omega) t i2
    omega
  have pos : ∀ t : ℕ, B.o + 1 + t ≤ B.n → (B.Γ.p (B.o + 1 + t)).1 = x b - 1 + t ∧ (B.Γ.p (B.o + 1 + t)).2 = -(b : ℤ) - t := by
    intro t
    induction t with
    | zero => intro _; simp only [Nat.add_zero, Nat.cast_zero]; constructor <;> omega
    | succ t ih =>
      intro ht
      obtain ⟨i1, i2⟩ := ih (by omega)
      have s := B.Γ.step (B.o + 1 + t) (by omega)
      rw [r5 _ (by omega) (by omega), uu5] at s
      rw [← Nat.add_assoc, s, Prod.fst_add, Prod.snd_add, i1, i2]; dsimp only; push_cast; constructor <;> ring
  have rest : ∀ i, B.o + 1 ≤ i → i < B.n → eg y (B.Γ.p i) (B.Γ.p (i + 1)) = 0 := by
    intro i i1 i2
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le i1
    by_contra c
    obtain ⟨r, r0, r2, h⟩ := eg_ne c
    obtain ⟨a1, a2⟩ := pos t i2.le
    have a3 : (B.Γ.p (B.o + 1 + t + 1)).1 = x b - 1 + ((t + 1 : ℕ) : ℤ) := (pos (t + 1) i2).1
    have a4 : (B.Γ.p (B.o + 1 + t + 1)).2 = -(b : ℤ) - ((t + 1 : ℕ) : ℤ) := (pos (t + 1) i2).2
    push_cast at a3 a4
    obtain ⟨s, s1, s3, E1, E2⟩ : ∃ s : ℕ, 1 ≤ s ∧ s ≤ 3 ∧ y.2 = -((3 * b + (3 * t + s) : ℕ) : ℤ) ∧ 3 * (x b - 1 + t) + s < y.1 := by
      rcases cl_ne h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> unfold third at h1 h2 h3 <;> dsimp only at h1 h2 h3 <;> interval_cases r
      · exact ⟨1, by norm_num, by norm_num, by push_cast; omega, by push_cast; omega⟩
      · exact ⟨2, by norm_num, by norm_num, by push_cast; omega, by push_cast; omega⟩
      · exact ⟨3, by norm_num, by norm_num, by push_cast; omega, by push_cast; omega⟩
      all_goals exfalso; omega
    have bb : 5 ≤ (b : ℤ) := by omega
    have ly : LeftY x y := ly.resolve_right (by push_cast at E1; omega)
    have q1 := ly.2 _ E1
    have q2 := kf_add71 k (3 * b) (3 * t + s)
    rw [(kf4 x b).1] at q2
    push_cast at q2 E1
    have R : ((X + u e).1 = x b - 1 + t ∧ (X + u e).2 = -(b : ℤ) - t) ∨ ((X + u e).1 = x b + t ∧ (X + u e).2 = -(b : ℤ) - t - 1) ∨ ((X + u e).1 = x b + t ∧ (X + u e).2 = -(b : ℤ) - t) ∨
        (s = 3 ∧ (X + u e).1 = x b + t + 1 ∧ (X + u e).2 = -(b : ℤ) - t - 1) := by
      rcases u6 e with h | h | h | h | h | h <;> rw [h] at ye ⊢ <;> rcases ye with ye | ye <;> have y1 := congrArg Prod.fst ye <;> have y2 := congrArg Prod.snd ye <;>
        simp only [third, Prod.fst_add, Prod.snd_add] at y1 y2 ⊢ <;> omega
    rcases R with ⟨R1, R2⟩ | ⟨R1, R2⟩ | ⟨R1, R2⟩ | ⟨s3', R1, R2⟩
    · exact Board.right_off hr (B.o + 1 + t) i2.le (Prod.ext (by omega) (by omega))
    · exact Board.right_off hr (B.o + 1 + t + 1) i2 (Prod.ext (by omega) (by omega))
    · have lf := B.left_fan (k := B.o + t) (by omega) (by omega) (δ := 6) (by rw [show B.o + t + 1 = B.o + 1 + t by omega, r5 _ (by omega) i2]; norm_num) (by have := five (B.o + t) (by omega) (by omega); omega)
      rw [show B.o + t + 1 = B.o + 1 + t by omega, uu6] at lf
      have e' : B.Γ.p (B.o + 1 + t) + (1, 0) = X + u e := Prod.ext (by rw [Prod.fst_add]; dsimp only; omega) (by rw [Prod.snd_add]; dsimp only; omega)
      rw [e'] at lf; exact lf hr
    · by_cases fin : B.o + 1 + t + 1 < B.n
      · have lf := B.left_fan (k := B.o + 1 + t) (by omega) fin (δ := 6) (by rw [r5 _ (by omega) fin]; norm_num) (by have := five (B.o + 1 + t) (by omega) (by omega); omega)
        rw [uu6] at lf
        have e' : B.Γ.p (B.o + 1 + t + 1) + (1, 0) = X + u e := Prod.ext (by rw [Prod.fst_add]; dsimp only; omega) (by rw [Prod.snd_add]; dsimp only; omega)
        rw [e'] at lf; exact lf hr
      · have nn : B.Γ.p B.n = B.Γ.p (B.o + 1 + t + 1) := congrArg B.Γ.p (by omega)
        have en := endr (b + t + 1) (by rw [nn, a4]; push_cast; ring)
        rw [nn, a3] at en
        have q3 := ly.2 (3 * (b + t + 1)) (by push_cast; omega)
        rw [(kf4 x (b + t + 1)).1] at q3
        omega
  exact rest

end KagomeFront

#print axioms KagomeFront.over_six
