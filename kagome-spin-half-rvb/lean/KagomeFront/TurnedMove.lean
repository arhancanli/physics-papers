/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Turned

/-! # Step (b) as a move of the walk

`last_cross`: when the final direction 3 is raised, the chain has a last node on the half-line `h` above `e_0`; it leaves `h` in the direction 2 or 3 (with winding).
`Under`: what the rule keeps true of the base path (straight from the left in phase 0, from below in the phases 1 to 3, along `h` in the phases 4, 5; long enough for the later final directions).
`turned_board`: the new board, for all four changes.  `turned_move`: with a cost and a legal mark for it this is a `TurnMove`. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

/-- the base path, and the size of the chain -/
structure Under {c : Params} {K Kf : ℝ} {Λ : Law} (s : State c K Kf Λ) : Prop where
  b0 : s.ph = 0 → ∀ i, i < s.B.a → s.B.Γ.D i = 0
  b1 : 1 ≤ s.ph → s.ph ≤ 3 → ∀ i, i < s.B.a → s.B.Γ.D i = 1 ∨ s.B.Γ.D i = 2
  b4 : 4 ≤ s.ph → ∀ i, i < s.B.a → s.B.Γ.D i = 4
  d1 : 1 ≤ s.ph → s.ph ≤ 3 → av 2 (s.B.Γ.p 0) ≤ -(2 * c.n) ∧ av 3 (s.B.Γ.p 0) ≤ -(2 * c.n)
  d4 : 4 ≤ s.ph → av 5 (s.B.Γ.p 0) ≤ -(2 * c.n)
  small : ∀ i, s.B.a ≤ i → i ≤ s.B.o → ∀ j, -c.n ≤ av j (s.B.Γ.p i)

section

variable {c : Params} {K Kf : ℝ} {Λ : Law} {ι : Type*} [Fintype ι] {C : Coins (State c K Kf Λ) ι} (h : Room c K Kf)

include h

/-- **The last crossing with `h`.** -/
theorem last_cross (hK : K ≤ c.η * Kf) {s : State c K Kf Λ} (p3 : s.ph = 3) (ns : ¬ s.start) (S : (ruleOf C).Sector c s) (d : Due s) (R : Round s) :
    ∃ a', s.B.a ≤ a' ∧ a' < s.B.o ∧ (s.B.Γ.p a').1 = 0 ∧ 0 < (s.B.Γ.p a').2 ∧ (∀ i, a' < i → i ≤ s.B.n → (s.B.Γ.p i).1 < 0) ∧ 2 ≤ s.B.Γ.D a' ∧ s.B.Γ.D a' ≤ 3 := by
  classical
  obtain ⟨i₀, i1, i2, i3, i4, i5⟩ := crosses h R S p3
  have g3 : s.B.g = 3 := by rw [s.dir_eq, if_pos (by omega), p3]; rfl
  have hn := h.n; have hf := h.Kf2
  have pl : ∀ k, s.B.o ≤ k → k ≤ s.B.n → (s.B.Γ.p k).1 < 0 := fun k k1 k2 => by
    have := plan_pos h hK (by omega) ns S d k1 k2
    rw [g3, (adv_xy _).2.2.2.1] at this; omega
  have lo := s.B.o_lt
  have fr := pl s.B.o le_rfl lo.le
  have ex : ∃ m, m ≤ s.B.o ∧ (s.B.Γ.p (s.B.o - m)).1 = 0 ∧ i₀ ≤ s.B.o - m :=
    ⟨s.B.o - i₀, by omega, by rw [show s.B.o - (s.B.o - i₀) = i₀ by omega]; exact i4, by omega⟩
  obtain ⟨m1, m2, m3⟩ := Nat.find_spec ex
  have mi := fun j (hj : j < Nat.find ex) => Nat.find_min ex hj
  generalize Nat.find ex = m at m1 m2 m3 mi
  have m0 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with e | e
    · rw [e, Nat.sub_zero] at m2; omega
    · exact e
  have high : ∀ i, i₀ ≤ i → i ≤ s.B.o → 0 < (s.B.Γ.p i).2 := by
    intro i j1 j2
    have t1 := s.tag_mono i₀ i i1 j1 j2
    have t2 := s.tag_le i (by omega) j2
    obtain ⟨r1, r2⟩ := R i (by omega) j2 (by omega)
    have key : 0 < advance 2 (s.B.Γ.p i) := by
      rcases (show s.tag i = 2 ∨ s.tag i = 3 by omega) with e | e
      · rw [e, show ((2 : ℕ) : ℤ) = 2 by norm_num] at r2
        unfold av at r2
        have : (0 : ℝ) < ((advance 2 (s.B.Γ.p i) : ℤ) : ℝ) := by linarith
        exact_mod_cast this
      · rw [e, show ((3 : ℕ) : ℤ) - 1 = 2 by norm_num] at r1
        unfold av at r1
        have : (0 : ℝ) < ((advance 2 (s.B.Γ.p i) : ℤ) : ℝ) := by linarith
        exact_mod_cast this
    rw [(adv_xy _).2.2.1] at key; exact key
  have neg : ∀ j, j < m → (s.B.Γ.p (s.B.o - j)).1 < 0 := by
    intro j
    induction j with
    | zero => intro _; exact fr
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := (s.B.Γ.lip 0 (s.B.o - (j + 1)) 1 (by omega)).1
      rw [show s.B.o - (j + 1) + 1 = s.B.o - j by omega, (adv_xy _).1, (adv_xy _).1] at h2
      have h3 : (s.B.Γ.p (s.B.o - (j + 1))).1 ≠ 0 := fun e => mi (j + 1) hj ⟨by omega, e, by omega⟩
      push_cast at h2
      omega
  have after : ∀ i, s.B.o - m < i → i ≤ s.B.n → (s.B.Γ.p i).1 < 0 := by
    intro i j1 j2
    rcases Nat.lt_or_ge i s.B.o with e | e
    · have := neg (s.B.o - i) (by omega)
      rwa [show s.B.o - (s.B.o - i) = i by omega] at this
    · exact pl i e j2
  obtain ⟨Θ, L⟩ := s.B.Γ.exists_lift
  have le := Walk.lift_end L (g := s.B.g) s.B.target s.B.last (s.B.n - (s.B.o - m + 1)) (s.B.o - m) (by omega)
  have dn : ∀ k, s.B.o - m + 1 + k ≤ s.B.n → 3 ≤ Θ (s.B.o - m) (s.B.n - k) ∧ Θ (s.B.o - m) (s.B.n - k) ≤ 7 := by
    intro k
    induction k with
    | zero => intro _; rw [Nat.sub_zero]; omega
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := L.2.2.1 (s.B.o - m) (s.B.n - (k + 1)) (by omega) (by omega)
      rw [show s.B.n - (k + 1) + 1 = s.B.n - k by omega] at h2
      have h3 := L.2.1 (s.B.o - m) (s.B.n - (k + 1)) (by omega) (by omega)
      have h4 := after (s.B.n - (k + 1)) (by omega) (by omega)
      obtain ⟨ρ, r1, r2⟩ := dc_side (s.B.Γ.simple (s.B.o - m) (s.B.n - (k + 1)) (by omega) (by omega)) 1
      rw [show (1 : ℤ) + 2 = 3 by rfl, (adv_xy _).2.2.2.1, (adv_xy _).2.2.2.1, m2] at r2
      rcases r2 with r2 | r2 | r2 | r2 <;> omega
  have f1 := dn (s.B.n - (s.B.o - m + 1)) (by omega)
  rw [show s.B.n - (s.B.n - (s.B.o - m + 1)) = s.B.o - m + 1 by omega, L.1 (s.B.o - m) (by omega)] at f1
  exact ⟨s.B.o - m, by omega, by omega, m2, high _ m3 (by omega), after, by omega, by omega⟩

/-- the plan has at most `(X + K) / η` edges before its last ray -/
theorem short_before {s : State c K Kf Λ} (ns : ¬ s.start) (p6 : s.ph ≤ 6) {z : ℕ} (z1 : s.B.o ≤ z) (z2 : z < s.B.n) (z4 : s.B.o < z → s.B.Γ.D (z - 1) = s.B.g + 1) :
    c.η * ((z : ℝ) - s.B.o) ≤ s.V - c.η * ((s.B.rr : ℤ) : ℝ) + K := by
  obtain ⟨y, y1, y2, y3, y4, -⟩ := s.B.corner
  have zy : z ≤ y := by
    by_contra hh
    have e1 := z4 (by omega)
    have e2 := y3 (z - 1) (by omega) (by omega)
    omega
  have v := s.cost_ge ns p6
  have q : (z : ℤ) + s.B.rr ≤ s.B.n := by omega
  have q' : (z : ℝ) + ((s.B.rr : ℤ) : ℝ) ≤ s.B.n := by exact_mod_cast q
  have := mul_le_mul_of_nonneg_left q' h.η.le
  linarith

/-- chain and plan up to the last corner are far in front of the first node of the base path -/
theorem deep_ok (hK : K ≤ c.η * Kf) {s : State c K Kf Λ} (ns : ¬ s.start) (p6 : s.ph ≤ 6) (d : Due s) (U : Under s) {z : ℕ} (z1 : s.B.o ≤ z) (z2 : z < s.B.n) (z4 : s.B.o < z → s.B.Γ.D (z - 1) = s.B.g + 1)
    (j : ℤ) {i : ℕ} (i1 : s.B.a ≤ i) (i2 : i ≤ z) : -(2 * c.n) ≤ av j (s.B.Γ.p i) := by
  have hn := h.n; have hf := h.Kf2; have hη := h.η
  rcases Nat.lt_or_ge s.B.o i with io | io
  · have q := short_before h ns p6 z1 z2 z4
    have d1 := d.1
    have m2 := mul_le_mul_of_nonneg_left hn hη.le
    have e2 : c.η * (c.n / 1048576) = c.η * c.n / 1048576 := by ring
    rw [e2] at m2
    have x0 : 0 < c.η * c.n := mul_pos hη (by linarith)
    have r : (z : ℝ) - s.B.o ≤ c.n := le_of_mul_le_mul_left (show c.η * ((z : ℝ) - s.B.o) ≤ c.η * c.n by linarith) hη
    have l := s.B.Γ.near j io.le (show i ≤ s.B.o + (z - s.B.o) by omega) (by omega)
    have l1 := (abs_le.mp l).1
    rw [Nat.cast_sub z1] at l1
    have := U.small s.B.o s.B.a_le le_rfl j
    linarith
  · have := U.small i i1 io j
    linarith

/-- **The new board of step (b)**, for `g = 0, 1, 2, 3, 4`. -/
theorem turned_board (K3 : 0 ≤ c.K₃) (hK : K ≤ c.η * Kf) {s : State c K Kf Λ} (h4 : s.ph ≤ 4) (ns : ¬ s.start) (sf : (ruleOf C).safe c s) (S : (ruleOf C).Sector c s) (R : Round s) (d : Due s)
    (E : s.B.Tagged s.tag) (U : Under s) (ao : s.B.a < s.B.o) (tu : s.B.Γ.D (s.B.o - 1) ≤ s.B.Γ.D s.B.o + 1) (N : ℕ) :
    ∃ (z A : ℕ) (b : Walk A) (a' M : ℕ) (_ : s.B.Turn b a' (z - a') M), s.B.o ≤ z ∧ z < s.B.n ∧ c.η * ((z : ℝ) - s.B.o) ≤ s.V - c.η * ((s.B.rr : ℤ) : ℝ) + K ∧ s.B.a ≤ a' ∧ a' < s.B.o ∧ N ≤ M ∧
      (s.ph ≤ 2 → a' = s.B.a) ∧ (3 ≤ s.ph → ∃ i i' : ℕ, s.B.Γ.p a' = (-(i' : ℤ), (i : ℤ) + i')) ∧
      (s.ph ≤ 2 → (∀ i, i < A → b.D i = 1 ∨ b.D i = 2) ∧ av 2 (b.p 0) ≤ -(2 * c.n) ∧ av 3 (b.p 0) ≤ -(2 * c.n)) ∧ (3 ≤ s.ph → (∀ i, i < A → b.D i = 4) ∧ av 5 (b.p 0) ≤ -(2 * c.n)) := by
  obtain ⟨z, z1, z2, z3, z4⟩ := s.B.last_ray
  obtain ⟨b1, b2⟩ := corner_dir h E R S (by omega) ao tu z1 z2 z3 z4
  have sh := short_before h ns (by omega) z1 z2 z4
  have g := s.dir_eq
  rw [if_pos (by omega)] at g
  have chain := fun (i t : ℕ) (i1 : s.B.a ≤ i) (i2 : i < z) (ht : 1 ≤ t) => ray_chain h hK (by omega) ns S d R E (by omega) z2 z3 b1 b2 i1 i2 ht
  have base := fun (i t : ℕ) (hi : i < s.B.a) (_ : 1 ≤ t) => ray_base h K3 ns (by omega) sf (by omega) z2 (t := t) hi.le
  have deep := fun j (i : ℕ) (i1 : s.B.a ≤ i) (i2 : i ≤ z) => deep_ok h hK ns (by omega) d U z1 z2 z4 j i1 i2
  have deepZ : ∀ j : ℤ, av j (s.B.Γ.p 0) ≤ -(2 * c.n) → ∀ i, s.B.a ≤ i → i ≤ z → advance j (s.B.Γ.p 0) ≤ advance j (s.B.Γ.p i) := fun j q i i1 i2 => by
    have := q.trans (deep j i i1 i2)
    unfold av at this; exact_mod_cast this
  rcases (show s.ph = 0 ∨ (s.ph = 1 ∨ s.ph = 2) ∨ s.ph = 3 ∨ s.ph = 4 by omega) with p | p | p | p
  · have g0 : s.B.g = 0 := by rw [g, p]; rfl
    obtain ⟨k, hk⟩ := exists_nat_ge (2 * c.n + |((s.B.Γ.p s.B.a).1 : ℝ)| + |((s.B.Γ.p s.B.a).2 : ℝ)|)
    have x1 := abs_nonneg ((s.B.Γ.p s.B.a).1 : ℝ)
    have x2 := neg_abs_le ((s.B.Γ.p s.B.a).1 : ℝ)
    have y1 := abs_nonneg ((s.B.Γ.p s.B.a).2 : ℝ)
    have y2 := le_abs_self ((s.B.Γ.p s.B.a).2 : ℝ)
    have T := s.B.turn_first g0 (U.b0 p) ao (fun i i1 i2 => by have := E i i1 i2; omega) z1 z2 z3 z4 b1 b2 (r := s.B.n + k) (q := 1 + k) (M := s.B.n + 1 + N) (by omega) (by omega) (by omega)
    refine ⟨z, _, _, s.B.a, _, T, z1, z2, sh, le_rfl, ao, by omega, fun _ => rfl, fun _ => by omega, fun _ => ⟨fun i _ => ?_, ?_, ?_⟩, fun _ => by omega⟩
    · show (if i < s.B.n + k then (1 : ℤ) else 2) = 1 ∨ (if i < s.B.n + k then (1 : ℤ) else 2) = 2
      split_ifs <;> simp
    · unfold av; rw [(adv_xy _).2.2.1]
      change (((s.B.Γ.p s.B.a).2 - (((s.B.n + k : ℕ) : ℤ) + ((1 + k : ℕ) : ℤ)) + ((0 : ℕ) : ℤ) : ℤ) : ℝ) ≤ _
      push_cast
      have : (0 : ℝ) ≤ s.B.n := Nat.cast_nonneg _
      linarith
    · unfold av; rw [(adv_xy _).2.2.2.1]
      change ((-((s.B.Γ.p s.B.a).1 + (if 0 ≤ s.B.n + k then ((1 + k : ℕ) : ℤ) else ((s.B.n + k : ℕ) : ℤ) + ((1 + k : ℕ) : ℤ) - ((0 : ℕ) : ℤ))) : ℤ) : ℝ) ≤ _
      rw [if_pos (Nat.zero_le _)]
      push_cast
      linarith
  · have D := U.b1 (by omega) (by omega)
    obtain ⟨d2, d3⟩ := U.d1 (by omega) (by omega)
    have g1 : s.B.g + 1 = 2 ∨ s.B.g + 1 = 3 := by omega
    have T := s.B.turn_old ao z1 z2 z4 b1 b2 (fun i hi => by rcases g1 with e | e <;> rcases D i hi with f | f <;> rw [e, f] <;> decide)
      (fun i i1 i2 => by rcases g1 with e | e <;> rw [e]; exacts [deepZ 2 d2 i i1 i2, deepZ 3 d3 i i1 i2]) base chain (M := s.B.n + 1 + N) (by omega)
    exact ⟨z, _, _, s.B.a, _, T, z1, z2, sh, le_rfl, ao, by omega, fun _ => rfl, fun _ => by omega, fun _ => ⟨D, d2, d3⟩, fun _ => by omega⟩
  · have g3 : s.B.g = 3 := by rw [g, p]; rfl
    obtain ⟨a', a1, a2, x0, y0, after, e1, e2⟩ := last_cross h hK p ns S d R
    obtain ⟨k, hk⟩ := exists_nat_ge (2 * c.n)
    have T := s.B.turn_h g3 a2 z1 z2 z4 b1 b2 x0 (fun i i1 i2 => after i i1 (by omega)) ⟨e1, by omega⟩ (fun i t i1 i2 ht => chain i t (by omega) i2 ht) (A := s.B.n + k) (M := s.B.n + 1 + N) (by omega) (by omega)
    refine ⟨z, _, _, a', _, T, z1, z2, sh, a1, a2, by omega, fun _ => by omega, fun _ => ⟨(s.B.Γ.p a').2.toNat, 0, ?_⟩, fun _ => by omega, fun _ => ⟨fun _ _ => rfl, ?_⟩⟩
    · apply Prod.ext
      · change (s.B.Γ.p a').1 = -((0 : ℕ) : ℤ); rw [x0]; rfl
      · change (s.B.Γ.p a').2 = (((s.B.Γ.p a').2.toNat : ℕ) : ℤ) + ((0 : ℕ) : ℤ); omega
    · unfold av; rw [(adv_xy _).2.2.2.2.2]
      change ((-((s.B.Γ.p a').2 + ((s.B.n + k : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) : ℤ) : ℝ) ≤ _
      push_cast
      have : (0 : ℝ) ≤ s.B.n := Nat.cast_nonneg _
      have : (0 : ℝ) < ((s.B.Γ.p a').2 : ℝ) := by exact_mod_cast y0
      linarith
  · have D := U.b4 (by omega)
    have d5 := U.d4 (by omega)
    have g1 : s.B.g + 1 = 5 := by omega
    have T := s.B.turn_old ao z1 z2 z4 b1 b2 (fun i hi => by rw [g1, D i hi]; decide) (fun i i1 i2 => by rw [g1]; exact deepZ 5 d5 i i1 i2) base chain (M := s.B.n + 1 + N) (by omega)
    exact ⟨z, _, _, s.B.a, _, T, z1, z2, sh, le_rfl, ao, by omega, fun _ => by omega, fun _ => s.above (by omega) (by omega), fun _ => by omega, fun _ => ⟨D, d5⟩⟩

/-- **`At.turned`, the geometry:** the new board, its tags and its base path; with a cost `V'` as the weights give it and a legal mark this is the move `TurnMove`.
`e` is the number of edges before the new last ray; `K'` bounds the cost of such an edge. -/
theorem turned_move (K3 : 0 ≤ c.K₃) (hK : K ≤ c.η * Kf) {K' : ℝ} (hK' : 0 ≤ K') (hK2 : 2 + K' / c.η + K ≤ c.K₂) {s : State c K Kf Λ} (h4 : s.ph ≤ 4) (tn : s.turn) (ns : ¬ s.start)
    (sf : (ruleOf C).safe c s) (S : (ruleOf C).Sector c s) (R : Round s) (d : Due s) (E : s.B.Tagged s.tag) (U : Under s) (ao : s.B.a < s.B.o) (tu : s.B.Γ.D (s.B.o - 1) ≤ s.B.Γ.D s.B.o + 1) :
    ∃ (B' : Board) (tag' : ℕ → ℕ) (e : ℕ), B'.g = s.B.g + 1 ∧ B'.a < B'.o ∧ B'.o + e < B'.n ∧ (∀ k, B'.o + e ≤ k → k < B'.n → B'.Γ.D k = B'.g) ∧ B'.Tagged tag' ∧
      ∀ (V' : ℝ) (late' : Prop) (mk : Λ.Mark), c.η * ((B'.n : ℝ) - B'.o) ≤ V' + K → V' ≤ c.η * ((B'.n : ℝ) - B'.o) + K + K' * e →
        ((∀ k, B'.o + 1 ≤ k → k < B'.n → B'.Γ.D k = B'.g) → V' ≤ c.η * ((B'.n : ℝ) - B'.o) + K) →
        (late' ↔ 2 * av (B'.g - 1) (B'.Γ.p B'.o) ≤ av B'.g (B'.Γ.p B'.o)) → Λ.legal (s.ph + 1) (s.clock + 1) False late' False V' B' tag' mk →
        ∃ t : State c K Kf Λ, TurnMove s t ∧ t.B = B' ∧ t.tag = tag' ∧ t.V = V' ∧ Under t := by
  obtain ⟨k, hk⟩ := exists_nat_ge (c.n + |av (s.B.g + 1) (s.B.Γ.p s.B.o)| + ((s.B.n : ℕ) : ℝ))
  obtain ⟨z, A, b, a', M, T, z1, z2, sh, a1, a2, NM, low2, hi3, new2, new3⟩ := turned_board h K3 hK h4 ns sf S R d E U ao tu k
  have g := s.dir_eq
  rw [if_pos (by omega)] at g
  have hη := h.η; have hn := h.n; have hf := h.Kf2; have k1 := h.K₁; have k0 := h.K0; have kJ := h.J
  have az : a' + (z - a') = z := by omega
  have front : T.board.Γ.p T.board.o = s.B.Γ.p s.B.o := by
    change (T.sp.walk M).p (A + (s.B.o - a')) = _
    rw [T.mid (by omega), show a' + (s.B.o - a') = s.B.o by omega]
  have goal : T.board.Γ.p T.board.n = s.B.Γ.p z + ku M (s.B.g + 1) := by
    change (T.sp.walk M).p (A + (z - a') + M) = _
    rw [T.ray M, az]
  have foot : T.board.Γ.p T.board.a = s.B.Γ.p a' := by
    change (T.sp.walk M).p A = _
    rw [T.old le_rfl, T.sp.join]
  have first : T.board.Γ.p 0 = b.p 0 := T.old (Nat.zero_le _)
  have nodes : ∀ i, i ≤ s.B.o - a' → T.board.Γ.p (T.board.a + i) = s.B.Γ.p (a' + i) := fun i hi => T.mid (by omega)
  have numb : ((T.board.n : ℕ) : ℝ) - ((T.board.o : ℕ) : ℝ) = M + ((z : ℝ) - s.B.o) := by
    have : (T.board.n : ℤ) - T.board.o = M + ((z : ℤ) - s.B.o) := by
      change ((A + (z - a') + M : ℕ) : ℤ) - ((A + (s.B.o - a') : ℕ) : ℤ) = _; omega
    exact_mod_cast this
  have e0 : (((z - s.B.o : ℕ) : ℕ) : ℝ) = (z : ℝ) - s.B.o := by rw [Nat.cast_sub z1]
  have reach : av (s.B.g + 1) (s.B.Γ.p s.B.o) - ((z : ℝ) - s.B.o) + M ≤ av (s.B.g + 1) (T.board.Γ.p T.board.n) := by
    have l := (abs_le.mp (s.B.Γ.near (s.B.g + 1) z1 (show z ≤ s.B.o + (z - s.B.o) by omega) z2.le)).1
    rw [e0] at l
    have q : av (s.B.g + 1) (T.board.Γ.p T.board.n) = av (s.B.g + 1) (s.B.Γ.p z) + M := by
      rw [goal]; unfold av; rw [(adv_ku_self (s.B.g + 1) (s.B.Γ.p z) M).1]; push_cast; ring
    linarith
  have zn : (z : ℝ) ≤ s.B.n := by exact_mod_cast z2.le
  have o0 : (0 : ℝ) ≤ s.B.o := Nat.cast_nonneg _
  have zo : (0 : ℝ) ≤ (z : ℝ) - s.B.o := by have : (s.B.o : ℝ) ≤ z := by exact_mod_cast z1
                                            linarith
  have tg : T.board.Tagged (fun i => s.tag (a' + (i - A))) := by
    refine E.part (a' := a') (m := s.B.o - a') a1 rfl (by omega) (fun i hi => T.midD (by omega)) (fun i _ => ?_)
    change s.tag (a' + (A + i - A)) = _
    rw [show A + i - A = i by omega]
  refine ⟨T.board, fun i => s.tag (a' + (i - A)), z - s.B.o, rfl, ?_, ?_, ?_, tg, fun V' late' mk v1 v2 v3 hl leg => ?_⟩
  · change A < A + (s.B.o - a'); omega
  · have := T.M1; change A + (s.B.o - a') + (z - s.B.o) < A + (z - a') + M; omega
  · intro i j1 j2
    change A + (s.B.o - a') + (z - s.B.o) ≤ i at j1
    obtain ⟨t, rfl⟩ : ∃ t, i = A + (z - a') + t := ⟨i - (A + (z - a')), by omega⟩
    exact T.rayD t
  · refine ⟨⟨s.ph + 1, s.clock + 1, False, late', False, V', T.board, fun i => s.tag (a' + (i - A)), ?_, fun p => ?_, fun p _ => ?_, fun _ _ => v1, fun _ _ => v3, fun _ _ => hl.mpr, False.elim,
      fun i j1 j2 => ?_, fun i j j1 j2 j3 => ?_, mk, leg, fun p => by omega⟩, ⟨tn, h4, rfl, fun x => x, ⟨a', s.B.o - a', a1, rfl, by omega, by omega, fun i hi => ⟨nodes i hi, ?_⟩⟩, ?_, ?_, fun x => ?_⟩, rfl, rfl, rfl, ?_⟩
    · change s.B.g + 1 = _; rw [if_pos (by omega), g]; push_cast; ring
    · obtain ⟨i, i', e, -⟩ := s.below (by omega)
      rw [foot, low2 (by omega)]; exact ⟨i, i', e, fun p' => by omega⟩
    · rw [foot]; exact hi3 (by omega)
    · change A ≤ i at j1; change i ≤ A + (s.B.o - a') at j2
      have := s.tag_le (a' + (i - A)) (by omega) (by omega); omega
    · change A ≤ i at j1; change j ≤ A + (s.B.o - a') at j3
      exact s.tag_mono _ _ (by omega) (by omega) (by omega)
    · change s.tag (a' + (A + i - A)) = _
      rw [show A + i - A = i by omega]
    · change c.n ≤ av (s.B.g + 1) (T.board.Γ.p T.board.n)
      have n1 := neg_abs_le (av (s.B.g + 1) (s.B.Γ.p s.B.o))
      have : (k : ℝ) ≤ M := by exact_mod_cast NM
      linarith
    · change V' ≤ c.η * (av (s.B.g + 1) (T.board.Γ.p T.board.n) - av (s.B.g + 1) (T.board.Γ.p T.board.o)) + c.K₂ * (1 + (s.V - c.η * ((s.B.rr : ℤ) : ℝ)) + c.K₁)
      rw [front]
      rw [numb, e0] at v2
      have r1 := mul_le_mul_of_nonneg_left reach hη.le
      set X := s.V - c.η * ((s.B.rr : ℤ) : ℝ)
      set y := (z : ℝ) - s.B.o
      have y1 : 0 ≤ c.η * y := mul_nonneg hη.le zo
      have r2 : K' * y = K' / c.η * (c.η * y) := by field_simp
      have r3 : K' / c.η * (c.η * y) ≤ K' / c.η * (X + K) := mul_le_mul_of_nonneg_left sh (div_nonneg hK' hη.le)
      have r4 : (2 + K' / c.η + K) * (1 + X + c.K₁) ≤ c.K₂ * (1 + X + c.K₁) := mul_le_mul_of_nonneg_right hK2 (by linarith)
      have r5 : 0 ≤ K' / c.η * (1 + c.K₁ - K) := mul_nonneg (div_nonneg hK' hη.le) (by linarith)
      have r6 : 0 ≤ K * (X + c.K₁) := mul_nonneg k0 (by linarith)
      nlinarith
    · have := hl.mp x
      change 2 * av (s.B.g + 1 - 1) (T.board.Γ.p T.board.o) ≤ av (s.B.g + 1) (T.board.Γ.p T.board.o) at this
      rw [show s.B.g + 1 - 1 = s.B.g by ring] at this
      have := div_nonneg hK' hη.le
      linarith
    · refine ⟨fun p => ?_, fun _ p => ?_, fun p => ?_, fun _ p => ?_, fun p => ?_, fun i j1 j2 j => ?_⟩
      · change s.ph + 1 = 0 at p; omega
      · change s.ph + 1 ≤ 3 at p
        intro i hi
        have := (new2 (by omega)).1 i hi
        have e := spD_base s.B.Γ b a' (z - a') (s.B.g + 1) hi
        change spD s.B.Γ b a' (z - a') (s.B.g + 1) i = 1 ∨ spD s.B.Γ b a' (z - a') (s.B.g + 1) i = 2
        rw [e]; exact this
      · change 4 ≤ s.ph + 1 at p
        intro i hi
        have := (new3 (by omega)).1 i hi
        have e := spD_base s.B.Γ b a' (z - a') (s.B.g + 1) hi
        change spD s.B.Γ b a' (z - a') (s.B.g + 1) i = 4
        rw [e]; exact this
      · change s.ph + 1 ≤ 3 at p
        change av 2 (T.board.Γ.p 0) ≤ _ ∧ av 3 (T.board.Γ.p 0) ≤ _
        rw [first]; exact (new2 (by omega)).2
      · change 4 ≤ s.ph + 1 at p
        change av 5 (T.board.Γ.p 0) ≤ _
        rw [first]; exact (new3 (by omega)).2
      · change A ≤ i at j1; change i ≤ A + (s.B.o - a') at j2
        obtain ⟨i', rfl⟩ : ∃ i', i = A + i' := ⟨i - A, by omega⟩
        change -c.n ≤ av j (T.board.Γ.p (T.board.a + i'))
        rw [nodes i' (by omega)]
        exact U.small (a' + i') (by omega) (by omega) j

end

end KagomeFront
