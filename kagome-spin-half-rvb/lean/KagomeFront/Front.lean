/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Secant
import Mathlib.Data.Nat.Find

/-! # Lemma 8.1: the growing front, with an explicit condition on the base

The walk `p 0, ..., p n` consists of a path of the base, the chain `C` and the plan `N`:
`p 0, ..., p a` runs along the slit to the first node `p a` of `C`; `p a, ..., p y` is `C` up to the last node of `N` on `C`;
`p y, ..., p n` is `N`, with its last corner at `p z` and its last ray prolonged until no node is in front of its end `p n`.
`advance g` grows towards the target line.  Directions are counted with winding, along the whole walk. -/

namespace KagomeFront

/-- A chain followed by a plan: a self-avoiding walk that has only right corners behind `p y`, its last corner at `p z`,
the final direction `g`, and ends in front (`p n`). -/
structure ChainAndPlan (n : ℕ) (g : ℤ) (y z : ℕ) extends Walk n where
  start_le : y ≤ z
  corner_lt : z < n
  rightCorners : ∀ i, y ≤ i → i + 1 < n → D (i + 1) = D i ∨ D (i + 1) = D i - 1
  lastCorner : ∀ i, y ≤ i → i + 1 = z → D i = g + 1
  lastRay : ∀ i, z ≤ i → i < n → D i = g
  target : ∀ i, i ≤ n → advance g (p i) ≤ advance g (p n)

namespace ChainAndPlan

variable {n : ℕ} {g : ℤ} {y z : ℕ} (w : ChainAndPlan n g y z)

theorem advance_step {i : ℕ} (h : i < n) :
    advance g (w.p (i + 1)) = advance g (w.p i) + adv g (ux (w.D i)) (uy (w.D i)) := by
  unfold advance
  rw [w.step_fst h, w.step_snd h, adv_add]

theorem D_antitone {i j : ℕ} (hy : y ≤ i) (hij : i ≤ j) (hj : j < n) : w.D j ≤ w.D i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have := ih (by omega)
    rcases w.rightCorners j (by omega) hj with h | h <;> omega

/-- before the last corner every direction is larger than `g` -/
theorem D_gt {i : ℕ} (hy : y ≤ i) (hz : i < z) : g < w.D i := by
  have h1 := w.lastCorner (z - 1) (by omega) (by omega)
  have h2 := w.D_antitone hy (by omega : i ≤ z - 1) (by have := w.corner_lt; omega)
  omega

/-- on the last ray every step leads forward -/
theorem lastRay_advance {j : ℕ} (hz : z ≤ j) (hj : j ≤ n) :
    advance g (w.p j) = advance g (w.p z) + ((j : ℤ) - z) := by
  induction j, hz using Nat.le_induction with
  | base => omega
  | succ j hz ih =>
    have h1 := ih (by omega)
    have h2 := w.advance_step (by omega : j < n)
    rw [adv_u_self g _ (w.lastRay j hz (by omega))] at h2
    push_cast
    omega

/-- A step that leads forward before the last corner has a direction of at least `g + 5`. -/
theorem forward_step {i : ℕ} (hy : y ≤ i) (hz : i < z) (h : advance g (w.p i) < advance g (w.p (i + 1))) :
    g + 5 ≤ w.D i := by
  have h1 := w.advance_step (by have := w.corner_lt; omega : i < n)
  have h2 := adv_u_pos g (w.D i) (by omega)
  have h3 := w.D_gt hy hz
  omega

/-- **Lemma 8.1 (i).**  The last corner of a plan is not in front of its start.  No condition on the base. -/
theorem last_corner_not_in_front : advance g (w.p z) ≤ advance g (w.p y) := by
  classical
  by_contra hc
  have hzn := w.corner_lt
  have hyz := w.start_le
  let P : ℕ → Prop := fun i => y ≤ i ∧ advance g (w.p i) ≤ advance g (w.p y)
  have hv : P (Nat.findGreatest P z) := Nat.findGreatest_spec (P := P) hyz ⟨le_rfl, le_rfl⟩
  have hvz : Nat.findGreatest P z ≤ z := Nat.findGreatest_le z
  have hmax : ∀ i, Nat.findGreatest P z < i → i ≤ z → ¬ P i := fun i h1 h2 => Nat.findGreatest_is_greatest h1 h2
  generalize Nat.findGreatest P z = v at hv hvz hmax
  obtain ⟨hv1, hv2⟩ := hv
  have hne : v ≠ z := by rintro rfl; exact hc hv2
  have behind : ∀ j, v < j → j ≤ n → advance g (w.p y) < advance g (w.p j) := by
    intro j h1 h2
    rcases le_total j z with h | h
    · have := hmax j h1 h
      by_contra h3
      exact this ⟨by omega, by omega⟩
    · have := w.lastRay_advance h h2
      omega
  have s := w.same_turn g (by omega : v < n) le_rfl
    (fun j h1 h2 => by have := behind j h1 h2; omega) (fun i _ h2 => w.target i (by omega))
  have d1 := w.lastRay (n - 1) (by omega) (by omega)
  have d2 := w.forward_step hv1 (by omega) (by have := behind (v + 1) (by omega) (by omega); omega)
  rw [d1] at s
  omega

/-- **Lemma 8.1 (ii).**  Condition on the base: no node lies farther behind than `p 0`.  Then no node of the plan up to its last
corner is in front of all nodes up to the start of the plan. -/
theorem no_node_in_front (base : ∀ i, i ≤ n → advance g (w.p 0) ≤ advance g (w.p i)) {j : ℕ} (hj : y < j) (hz : j ≤ z) :
    ∃ i, i ≤ y ∧ advance g (w.p j) ≤ advance g (w.p i) := by
  classical
  by_contra hc
  have hzn := w.corner_lt
  have hex : ∃ k, y < k ∧ k ≤ z ∧ ∀ i, i ≤ y → advance g (w.p i) < advance g (w.p k) :=
    ⟨j, hj, hz, fun i hi => by by_contra h; exact hc ⟨i, hi, by omega⟩⟩
  obtain ⟨k1, k2, k3⟩ := Nat.find_spec hex
  have kmin : ∀ m, m < Nat.find hex → ¬(y < m ∧ m ≤ z ∧ ∀ i, i ≤ y → advance g (w.p i) < advance g (w.p m)) :=
    fun m hm => Nat.find_min hex hm
  generalize Nat.find hex = k at k1 k2 k3 kmin
  have before : ∀ i, i < k → advance g (w.p i) < advance g (w.p k) := by
    intro i hi
    rcases le_or_gt i y with h | h
    · exact k3 i h
    · have := kmin i hi
      by_contra h3
      apply this
      refine ⟨h, by omega, fun i' hi' => ?_⟩
      have := k3 i' hi'
      omega
  have e : k - 1 + 1 = k := by omega
  have d2 := w.forward_step (i := k - 1) (by omega) (by omega) (by rw [e]; exact before _ (by omega))
  have s1 := w.same_turn g (by omega : 0 < k) (by omega) (fun i _ h => base i (by omega))
    (fun i _ h => by have := before i h; omega)
  have s2 := w.same_turn g (by omega : 0 < n) le_rfl (fun i _ h => base i h) (fun i _ h => w.target i (by omega))
  rw [w.lastRay (n - 1) (by omega) (by omega)] at s2
  omega

/-- **Lemma 8.1 as it is used in Section 9.**  `p 0, ..., p a` is a path along the slit from a point behind everything to the first node
`p a` of the chain, and no node of this path is in front of `p a`.  Then
(1) no node of the plan up to its last corner is in front of all nodes of the chain;
(2) if a step of the plan makes the front nearer to the target line than every node of the chain, it lies on the last ray;
(3) if every node of the chain is at least `m` steps before the target line, the last ray has at least `m` edges. -/
theorem growing_front {a : ℕ} (hay : a ≤ y)
    (base : ∀ i, i ≤ n → advance g (w.p 0) ≤ advance g (w.p i))
    (slit : ∀ i, i ≤ a → advance g (w.p i) ≤ advance g (w.p a)) :
    (∀ j, y < j → j ≤ z → ∃ i, a ≤ i ∧ i ≤ y ∧ advance g (w.p j) ≤ advance g (w.p i)) ∧
    (∀ j, y ≤ j → j < n → (∀ i, a ≤ i → i ≤ y → advance g (w.p i) < advance g (w.p (j + 1))) → z ≤ j) ∧
    (∀ m : ℕ, (∀ i, a ≤ i → i ≤ y → advance g (w.p i) + m ≤ advance g (w.p n)) → z + m ≤ n) := by
  have first : ∀ j, y < j → j ≤ z → ∃ i, a ≤ i ∧ i ≤ y ∧ advance g (w.p j) ≤ advance g (w.p i) := by
    intro j hj hz
    obtain ⟨i, hi, h⟩ := w.no_node_in_front base hj hz
    rcases le_total a i with h1 | h1
    · exact ⟨i, h1, hi, h⟩
    · exact ⟨a, le_rfl, hay, le_trans h (slit i h1)⟩
  refine ⟨first, ?_, ?_⟩
  · intro j hj _ hall
    by_contra hlt
    obtain ⟨i, h1, h2, h3⟩ := first (j + 1) (by omega) (by omega)
    have := hall i h1 h2
    omega
  · intro m hm
    have h1 := hm y hay le_rfl
    have h2 := w.last_corner_not_in_front
    have h3 := w.lastRay_advance w.corner_lt.le le_rfl
    omega

end ChainAndPlan

end KagomeFront
