/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.RaiseBase
import KagomeFront.RaiseDef

/-! # What the straight board of a raise has in common with the old one

`Pre B t f z Z`: `Up` without the choice between the straight plan and the way out; it holds for the straight board in every case.  `RaiseFoot`: `Raised` without `Up`, that is the base path and the strip.  `Pre.up0`: `Up` with the straight plan, if the last corner is not the new front; `Pre.corner_front`: if it is, then `f = z`. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

structure Pre (B t : Board) (f z Z : ℕ) : Prop where
  g : t.g = B.g + 1
  deep : ∀ i, B.a ≤ i → i ≤ B.n → advance B.g (B.Γ.p 0) + 1 ≤ advance B.g (B.Γ.p i)
  af : B.a < f
  fo : f ≤ B.o
  oo : B.o ≤ f + 1
  fz : f ≤ z
  zn : z + 3 ≤ B.n
  fzo : f < z → B.o = f
  o : t.o = t.a + (f - B.a)
  hZ : Z = t.a + (z - B.a)
  Zn : Z + 2 ≤ t.n
  p : ∀ j, j ≤ z - B.a → t.Γ.p (t.a + j) = B.Γ.p (B.a + j)
  D : ∀ j, j < z - B.a → t.Γ.D (t.a + j) = B.Γ.D (B.a + j)
  zg : ∀ k, z ≤ k → k < B.n → B.Γ.D k = B.g
  lo : B.g ≤ B.Γ.D (z - 1)
  up : B.Γ.D (z - 1) ≤ B.g + 1
  corner : f < z → B.Γ.D (z - 1) = B.g + 1
  atF : B.o = z → B.Γ.D (z - 1) = B.g + 1
  /-- the plan behind `p_z` is straight -/
  ray : ∀ k, Z ≤ k → k < t.n → t.Γ.D k = B.g + 1
  new : ∀ i, 1 ≤ i → Z + i ≤ t.n → ∀ j, j ≤ B.n → B.Γ.p j ≠ t.Γ.p (Z + i)
  side : ∀ s, s ≤ 2 → ∀ j, j ≤ B.n → B.Γ.p j ≠ B.Γ.p (z + s) + u (B.g + 1)

structure RaiseFoot (N ph : ℕ) (B t : Board) : Prop where
  strip : ∀ v, Bd N v → advance t.g (t.Γ.p 0) ≤ advance t.g v ∧ advance t.g v ≤ advance t.g (t.Γ.p t.n)
  col : ph = 0 → Col B t
  base : 1 ≤ ph → (∀ i, i < t.a → (∃ i', i' < B.a ∧ t.Γ.p i = B.Γ.p i') ∨ advance B.g (t.Γ.p i) < advance B.g (B.Γ.p 0)) ∧ t.Γ.D (t.a - 1) = B.Γ.D (B.a - 1)
  low : 1 ≤ ph → ph ≤ 2 → ∀ i, i < t.a → (∃ i', i' < B.a ∧ t.Γ.p i = B.Γ.p i') ∨ (t.Γ.p i).2 < (B.Γ.p 0).2 ∧ ((t.Γ.p i).1 = (B.Γ.p 0).1 ∨ (t.Γ.p i).2 ≤ (B.Γ.p 0).2 - N)
  top : ph = 4 → (N : ℤ) ≤ (t.Γ.p 0).2

theorem RaiseFoot.raised {N ph : ℕ} {B t : Board} {f z c Z : ℕ} (S : RaiseFoot N ph B t) (U : Up B t f z c Z) : Raised N ph B t f z c Z := ⟨U, S.strip, S.col, S.base, S.low, S.top⟩

namespace Pre
variable {B t : Board} {f z Z : ℕ}

theorem up0 (H : Pre B t f z Z) (st : f = z → B.Γ.D (z - 1) = B.g) : Up B t f z 0 Z :=
  ⟨H.g, H.deep, H.af, H.fo, H.oo, H.fz, H.zn, H.fzo, H.o, H.hZ, H.Zn, H.p, H.D, H.zg, H.lo, H.up, H.corner, H.atF, Or.inr ⟨rfl, st⟩, by rw [H.ray Z le_rfl (by have := H.Zn; omega)]; simp, fun i _ h => H.ray _ (by omega) h, H.new, H.side⟩

/-- directions of a plan do not grow -/
theorem _root_.KagomeFront.Board.plan_le (B : Board) : ∀ m, B.o + m < B.n → B.Γ.D (B.o + m) ≤ B.Γ.D B.o
  | 0, _ => le_rfl
  | m + 1, h => by
    have a := B.plan_le m (by omega)
    have b := B.right (B.o + m) (by omega) (by omega)
    rw [show B.o + m + 1 = B.o + (m + 1) by omega] at b
    omega

/-- if the last corner of the old plan is the new front, the edge before it has the direction `g + 1` -/
theorem corner_front (H : Pre B t f z Z) (lc : B.LastCorner) : f = z ∧ B.Γ.D (z - 1) = B.g + 1 := by
  obtain ⟨l0, l1⟩ := lc
  have h1 := H.fo; have h2 := H.oo; have h3 := H.fz; have h4 := H.zn; have af := H.af
  have e : f = z := by
    by_contra q
    have a := H.fzo (by omega); have b := H.corner (by omega)
    have l := B.plan_le (z - 1 - B.o) (by omega)
    rw [show B.o + (z - 1 - B.o) = z - 1 by omega] at l
    omega
  refine ⟨e, ?_⟩
  rcases Nat.eq_or_lt_of_le h1 with q | q
  · exact H.atF (by omega)
  · have a := H.zg (B.o - 1) (by omega) (by omega)
    rcases l1 with l | ⟨-, l⟩
    · omega
    · rw [show B.o - 2 = z - 1 by omega] at l; exact l

end Pre

/-- **a straight board satisfies `Pre`** -/
theorem Pre.of_turn {B B₁ : Board} {A z M : ℕ} {b : Walk A} (T : B₁.Turn b B.a (z - B.a) M) (hp : ∀ i, B₁.Γ.p i = B.Γ.p i) (hD : ∀ i, B₁.Γ.D i = B.Γ.D i) (hg : B₁.g = B.g) (F : B.Fine) (af : B.a < B₁.o) (fo : B₁.o ≤ B.o) (oo : B.o ≤ B₁.o + 1)
    (fz : B₁.o ≤ z) (zn : z + 3 ≤ B.n) (fzo : B₁.o < z → B.o = B₁.o) (zg : ∀ k, z ≤ k → k < B.n → B.Γ.D k = B.g) (lo : B.g ≤ B.Γ.D (z - 1)) (up : B.Γ.D (z - 1) ≤ B.g + 1) (corner : B₁.o < z → B.Γ.D (z - 1) = B.g + 1)
    (atF : B.o = z → B.Γ.D (z - 1) = B.g + 1) (M2 : 2 ≤ M) (ray : ∀ s, s ≤ 2 → ∀ i, i < z + s → ∀ t : ℕ, 1 ≤ t → B.Γ.p i ≠ B.Γ.p (z + s) + ku t (B.g + 1)) :
    Pre B T.board B₁.o z (A + (z - B.a)) := by
  have late : ∀ s, s ≤ 2 → ∀ j, j ≤ B.n → ∀ t : ℕ, 1 ≤ t → B.Γ.p j ≠ B.Γ.p (z + s) + ku t (B.g + 1) := fun s hs j hj t ht => by
    rcases Nat.lt_or_ge j (z + s) with q | q
    · exact ray s hs j q t ht
    · intro e
      have h1 := (B.Γ.ray_adv (g := B.g) (z + s) (j - (z + s)) (by omega) (fun k a b => zg k (by omega) (by omega))).1
      rw [show z + s + (j - (z + s)) = j by omega] at h1
      have h2 := advance_side B.g (B.Γ.p (z + s)) t
      rw [← e, h1] at h2
      obtain rfl : j = z + s := by omega
      have h3 := (adv_ku_self (B.g + 1) (B.Γ.p (z + s)) t).1
      rw [← e] at h3; omega
  have ez : B.a + (z - B.a) = z := by omega
  have k1 : ∀ P : ℤ × ℤ, P + ku 1 (B.g + 1) = P + u (B.g + 1) := fun P => by have := ku_succ 0 (B.g + 1) P; rw [ku_zero] at this; exact this.symm
  refine ⟨by change B₁.g + 1 = _; rw [hg], F.deep, af, fo, oo, fz, zn, fzo, rfl, rfl, by change A + (z - B.a) + 2 ≤ A + (z - B.a) + M; omega, fun j hj => (T.mid hj).trans (hp _), fun j hj => (T.midD hj).trans (hD _), zg, lo, up, corner, atF, fun k k1 _ => ?_, fun i i1 _ j hj => ?_, fun s hs j hj => ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ i, k = A + (z - B.a) + i := ⟨k - (A + (z - B.a)), by omega⟩
    change (T.sp.walk M).D _ = _; rw [T.rayD, hg]
  · change _ ≠ (T.sp.walk M).p _
    rw [T.ray, ez, hp, hg]; exact late 0 (by omega) j hj i i1
  · rw [← k1]; exact late s hs j hj 1 le_rfl

end KagomeFront

#print axioms KagomeFront.Pre.corner_front
#print axioms KagomeFront.Pre.of_turn
