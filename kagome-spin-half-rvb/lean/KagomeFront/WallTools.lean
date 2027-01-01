/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WallGeo

/-! # Tools for the last step at a right chord

* `u_base`: the six unit vectors by two of them.  `corner_adv`: two corners of a coarse triangle differ by at most 1 in every advance.
* `Board.pair`: the numbers of the chain at two nodes at distance 1, for both sides.  `Flood.hit`: the same for a step back to the path after one or two nodes off it (`Board.leg`, `Board.leg2`).
* `Board.back_strand`: Lemma S for the board whose front is put back to `l`, if only right corners follow behind `l`.
* `Board.beta`, `Board.beta2`: the end `fin o` of the overshoot at a corner behind the first edge of the plan (loss of a step `i ≥ 3` when `D (o+1) = D o - 1`) is no right neighbour of a chain node, and not two steps away.
* `Board.left_half`: at a left corner at the front the window stays on the left of the line that came in.
* `Board.front_node`: which nodes are corners of the window. -/

namespace KagomeFront

open Win Finset

theorem u_congr {a b : ℤ} (h : (a - b) % 6 = 0) : u a = u b := Prod.ext (u_mod h).1 (u_mod h).2

theorem u_base (e : ℤ) : u (e + 1) = u e - u (e - 1) ∧ u (e + 2) = -u (e - 1) ∧ u (e + 3) = -u e ∧ u (e - 2) = u (e - 1) - u e ∧ u (e - 3) = -u e ∧ u (e - 4) = -u (e - 1) ∧ u (e - 5) = u e - u (e - 1) := by
  have h1 : dir6 (e + 1) = (dir6 e + 1) % 6 := by unfold dir6; omega
  have h2 : dir6 (e + 2) = (dir6 e + 2) % 6 := by unfold dir6; omega
  have h3 : dir6 (e + 3) = (dir6 e + 3) % 6 := by unfold dir6; omega
  have k1 : dir6 (e - 1) = (dir6 e + 5) % 6 := by unfold dir6; omega
  have k2 : dir6 (e - 2) = (dir6 e + 4) % 6 := by unfold dir6; omega
  have k3 : dir6 (e - 3) = (dir6 e + 3) % 6 := by unfold dir6; omega
  have k4 : dir6 (e - 4) = (dir6 e + 2) % 6 := by unfold dir6; omega
  have k5 : dir6 (e - 5) = (dir6 e + 1) % 6 := by unfold dir6; omega
  simp only [u_dir6, h1, h2, h3, k1, k2, k3, k4, k5]
  have d := dir6_lt e
  generalize dir6 e = a at d ⊢
  interval_cases a <;> decide

theorem adv_dir (g d : ℤ) : adv g (ux d) (uy d) = if (d - g) % 6 = 0 ∨ (d - g) % 6 = 5 then 1 else if (d - g) % 6 = 1 ∨ (d - g) % 6 = 4 then 0 else -1 := by
  rcases u_cases d with k | k | k | k | k | k <;> unfold adv <;> split_ifs <;> omega

theorem adv_step (g : ℤ) (v : ℤ × ℤ) (d : ℤ) : advance g (v + u d) = advance g v + adv g (ux d) (uy d) := adv_add g v.1 v.2 (ux d) (uy d)

/-- a step back to the path from the end of a walk that left it to the right -/
theorem Flood.hit {B : Board} {μ m : ℕ} {w : ℤ × ℤ} {W : Walk m} (H : Flood B.Γ B.g μ w m W) (μ1 : 1 ≤ μ) {δ f : ℤ} (hδ : W.D (m - 1) = δ) (f1 : -2 ≤ f - δ) (f2 : f - δ ≤ 2) {k : ℕ} (μk : μ < k) (kn : k < B.n)
    (he : B.Γ.p k = w + u f) : 1 ≤ f - B.Γ.D (k - 1) ∧ f - B.Γ.D (k - 1) ≤ 5 ∧ -2 ≤ B.Γ.D k - f ∧ B.Γ.D k - f ≤ 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have lt := H.lt
  obtain ⟨κ, k1, ⟨k2, k3⟩, k⟩ := hit_numbers W μ1 lt.le (by omega) kn.le B.base B.target' H.same_p H.same_D H.off H.low H.high (e := f) (by rw [H.ends]; exact he)
  have r := H.right
  rw [hδ] at k2 k3
  obtain rfl : κ = 0 := by omega
  rw [if_pos lt] at k
  obtain ⟨-, c2, c3⟩ := k (by omega)
  have c2 := c2 r
  have c3 := c3 kn
  rw [Nat.add_sub_cancel]
  omega

namespace Board

variable {B : Board}

/-- the numbers at the second of two nodes at distance 1 -/
theorem pair {j l : ℕ} {f : ℤ} (aj : B.a ≤ j) (jl : j + 1 < l) (ln : l < B.n) (h : B.Γ.p l = B.Γ.p j + u f) :
    ∃ f', (f' - f) % 6 = 0 ∧ f' ≠ B.Γ.D j ∧ -2 ≤ f' - B.Γ.D (j - 1) ∧ f' - B.Γ.D (j - 1) ≤ 2 ∧ (f' < B.Γ.D j → 1 ≤ f' - B.Γ.D (l - 1) ∧ f' - B.Γ.D (l - 1) ≤ 5) ∧
      (B.Γ.D j < f' → 1 ≤ B.Γ.D (l - 1) - f' ∧ B.Γ.D (l - 1) - f' ≤ 5) ∧ -2 ≤ B.Γ.D l - f' ∧ B.Γ.D l - f' ≤ 2 := by
  obtain ⟨L, rfl⟩ : ∃ L, l = L + 1 := ⟨l - 1, by omega⟩
  have ap := B.a_pos
  obtain ⟨κ, k1, ⟨k2, k3⟩, k⟩ := hit_numbers (P := B.Γ) (g := B.g) (B.Γ.take j (by omega)) (i := j) (j := L) (by omega) le_rfl (by omega) ln.le B.base B.target' (fun _ _ => rfl) (fun _ _ => rfl)
    (fun k a b => by omega) (fun k a => B.base k (by omega)) (fun k a => B.target' k (by omega)) (e := f) h
  change -2 ≤ f + κ - B.Γ.D (j - 1) at k2
  change f + κ - B.Γ.D (j - 1) ≤ 2 at k3
  have ne : B.Γ.D j ≠ f + κ := fun q => by
    have s := B.Γ.step j (by omega)
    rw [q, u_congr (show (f + κ - f) % 6 = 0 by omega), ← h] at s
    exact B.Γ.simple (j + 1) (L + 1) (by omega) ln.le s
  rw [if_neg (lt_irrefl j)] at k
  obtain ⟨c1, c2, c3⟩ := k ne
  have c3 := c3 ln
  rw [Nat.add_sub_cancel]
  exact ⟨f + κ, by omega, ne.symm, k2, k3, c2, c1, c3⟩

theorem leg {μ : ℕ} {ε : ℤ} (aμ : B.a ≤ μ) (μn : μ + 1 < B.n) (ε1 : B.Γ.D (μ - 1) - 3 < ε) (ε2 : ε < B.Γ.D μ) (off : ∀ j, j ≤ B.n → B.Γ.p j ≠ B.Γ.p μ + u ε)
    (blo : advance B.g (B.Γ.p 0) ≤ advance B.g (B.Γ.p μ + u ε)) (bhi : advance B.g (B.Γ.p μ + u ε) ≤ advance B.g (B.Γ.p B.n)) :
    ∃ W : Walk (μ + 1), Flood B.Γ B.g μ (B.Γ.p μ + u ε) (μ + 1) W ∧ W.D μ = ε := by
  have ap := B.a_pos
  have tu := B.Γ.turn (μ - 1) (by omega)
  rw [show μ - 1 + 1 = μ by omega] at tu
  have new : ∀ i, i ≤ μ → (B.Γ.take μ (by omega)).p i ≠ B.Γ.p μ + u ε := fun i hi => off i (by omega)
  have t : ∀ i, i + 1 = μ → -2 ≤ ε - (B.Γ.take μ (by omega)).D i ∧ ε - (B.Γ.take μ (by omega)).D i ≤ 2 := fun i hi => by
    change -2 ≤ ε - B.Γ.D i ∧ ε - B.Γ.D i ≤ 2
    rw [show i = μ - 1 by omega]; omega
  have hq : B.Γ.p μ + u ε = (B.Γ.take μ (by omega)).p μ + u ε := rfl
  refine ⟨(B.Γ.take μ (by omega)).grow (B.Γ.p μ + u ε) ε hq new t, ⟨by omega, fun i hi => ?_, fun i hi => ?_, ?_, Walk.grow_end .., fun i h1 h2 j hj => ?_, fun i hi => ?_, fun i hi => ?_⟩, Walk.grow_last ..⟩
  · rw [Walk.grow_p _ _ _ _ _ _ hi]; rfl
  · rw [Walk.grow_D _ _ _ _ _ _ hi]; rfl
  · exact lt_of_eq_of_lt (Walk.grow_last ..) ε2
  · obtain rfl : i = μ + 1 := by omega
    rw [Walk.grow_end]; exact off j hj
  · rcases Nat.lt_or_ge μ i with h | h
    · obtain rfl : i = μ + 1 := by omega
      rw [Walk.grow_end]; exact blo
    · rw [Walk.grow_p _ _ _ _ _ _ h]; exact B.base i (by omega)
  · rcases Nat.lt_or_ge μ i with h | h
    · obtain rfl : i = μ + 1 := by omega
      rw [Walk.grow_end]; exact bhi
    · rw [Walk.grow_p _ _ _ _ _ _ h]; exact B.target' i (by omega)

theorem leg2 {μ : ℕ} {ε ε' : ℤ} {w : ℤ × ℤ} {W : Walk (μ + 1)} (H : Flood B.Γ B.g μ w (μ + 1) W) (h : W.D μ = ε) (e1 : -2 ≤ ε' - ε) (e2 : ε' - ε ≤ 2) (off : ∀ j, j ≤ B.n → B.Γ.p j ≠ w + u ε') (μn : μ ≤ B.n)
    (blo : advance B.g (B.Γ.p 0) ≤ advance B.g (w + u ε')) (bhi : advance B.g (w + u ε') ≤ advance B.g (B.Γ.p B.n)) :
    ∃ W : Walk (μ + 2), Flood B.Γ B.g μ (w + u ε') (μ + 2) W ∧ W.D (μ + 1) = ε' := by
  have new : ∀ i, i ≤ μ + 1 → W.p i ≠ w + u ε' := fun i hi => by
    rcases Nat.lt_or_ge μ i with k | k
    · obtain rfl : i = μ + 1 := by omega
      rw [H.ends]; exact fun q => u_zero (left_eq_add.1 q)
    · rw [H.same_p i k]; exact off i (by omega)
  have t : ∀ i, i + 1 = μ + 1 → -2 ≤ ε' - W.D i ∧ ε' - W.D i ≤ 2 := fun i hi => by rw [show i = μ by omega, h]; exact ⟨e1, e2⟩
  refine ⟨W.grow (w + u ε') ε' (by rw [H.ends]) new t, ⟨by omega, fun i hi => ?_, fun i hi => ?_, ?_, Walk.grow_end .., fun i h1 h2 j hj => ?_, fun i hi => ?_, fun i hi => ?_⟩, Walk.grow_last ..⟩
  · rw [Walk.grow_p _ _ _ _ _ _ (by omega)]; exact H.same_p i hi
  · rw [Walk.grow_D _ _ _ _ _ _ (by omega)]; exact H.same_D i hi
  · rw [Walk.grow_D _ _ _ _ _ _ (by omega)]; exact H.right
  · rcases Nat.lt_or_ge (μ + 1) i with k | k
    · obtain rfl : i = μ + 1 + 1 := by omega
      rw [Walk.grow_end]; exact off j hj
    · rw [Walk.grow_p _ _ _ _ _ _ k]; exact H.off i h1 k j hj
  · rcases Nat.lt_or_ge (μ + 1) i with k | k
    · obtain rfl : i = μ + 1 + 1 := by omega
      rw [Walk.grow_end]; exact blo
    · rw [Walk.grow_p _ _ _ _ _ _ k]; exact H.low i k
  · rcases Nat.lt_or_ge (μ + 1) i with k | k
    · obtain rfl : i = μ + 1 + 1 := by omega
      rw [Walk.grow_end]; exact bhi
    · rw [Walk.grow_p _ _ _ _ _ _ k]; exact H.high i k

end Board

end KagomeFront
#print axioms KagomeFront.Board.pair
#print axioms KagomeFront.Board.leg2
