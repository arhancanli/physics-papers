/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Splice
import KagomeFront.Lawful

/-! # Step (b): what the new last ray and the new base path meet

* `Board.Tagged`: the direction of an edge of the chain is not below the phase in which its end was cut (step (f) counts as 5).  Every move keeps it (`Tagged.unit`, `Tagged.part`).
* `ray_chain`: in a round state with its front in the sector the new last ray does not meet the chain; `ray_base`: in a safe state it does not meet the old base path (`safe` is the hypothesis on `D`).
* `Walk.upper`: in the phase 0 the base path comes straight from the left and all directions are `≥ 0`; then chain and plan stay on or above the line of the base path.  So the new base path of the phase 1,
  which comes from below, is free.
* `Board.turn_first` (0 to 1), `Board.turn_old` (1 to 2, 2 to 3, 4 to 5), `Board.turn_h` (3 to 4): the data for the new board (`Board.Turn.board`). -/

set_option maxHeartbeats 1600000

namespace KagomeFront

/-! ## The directions of the chain and the phases -/

def Board.Tagged (B : Board) (tag : ℕ → ℕ) : Prop := ∀ i, B.a ≤ i → i < B.o → (tag (i + 1) : ℤ) ≤ B.Γ.D i ∨ 5 ≤ B.Γ.D i

theorem Walk.right_ge {n : ℕ} (w : Walk n) {g : ℤ} {y : ℕ} (R : ∀ k, y ≤ k → k + 1 < n → w.D (k + 1) = w.D k ∨ w.D (k + 1) = w.D k - 1) (L : ∀ k, k + 1 = n → w.D k = g) :
    ∀ m k, k + 1 + m = n → y ≤ k → g ≤ w.D k
  | 0, k, e, _ => (L k e).ge
  | m + 1, k, e, h => by
    have h1 := w.right_ge R L m (k + 1) (by omega) (by omega)
    have h2 := R k h (by omega)
    omega

/-- **One unit keeps `Tagged`**: up to the node `y` (and the old front) the tags stay, every new node gets the present phase. -/
theorem Board.Tagged.unit {s t : Board} {tag tag' : ℕ → ℕ} {ph y : ℕ} (E : s.Tagged tag) (hs : s.g = (ph : ℤ) ∨ s.g = 5) (hg : t.g = s.g)
    (M : (Ahead s t ∧ y = s.o) ∨ RenewAt s t y) (h1 : ∀ i, i ≤ y → i ≤ s.o → tag' i = tag i) (h2 : ∀ i, y < i ∨ s.o < i → tag' i = ph) : t.Tagged tag' := by
  intro i a1 a2
  have ho := s.o_lt
  have pl : ∀ k, s.o ≤ k → k < s.n → s.g ≤ s.Γ.D k := fun k k1 k2 => s.plan_ge (s.n - k - 1) k (by omega) k1
  rcases M with ⟨A, ey⟩ | V
  · have e1 := A.n; have e2 := A.a; have e3 := A.le; have e4 := t.o_lt
    rw [A.D i (by omega)]
    rcases Nat.lt_or_ge i s.o with h | h
    · rw [h1 (i + 1) (by omega) h]; exact E i (by omega) h
    · rw [h2 (i + 1) (Or.inr (by omega))]
      have := pl i h (by omega); omega
  · have e1 := V.y_le; have e2 := V.y_lt; have e3 := V.a; have e4 := V.o_le; have e5 := t.o_lt
    rcases Nat.lt_or_ge i y with h | h
    · rw [V.D i h]
      rcases Nat.lt_or_ge i s.o with h' | h'
      · rw [h1 (i + 1) h h']; exact E i (by omega) h'
      · rw [h2 (i + 1) (Or.inr (by omega))]
        have := pl i h' (by omega); omega
    · rw [h2 (i + 1) (Or.inl (by omega))]
      have := t.Γ.right_ge V.right t.last (t.n - i - 1) i (by omega) h
      omega

/-- these tags are those of `UnitMove` -/
theorem unit_tag {s t : Board} {tag tag' : ℕ → ℕ} {ph y : ℕ} (M : (Ahead s t ∧ y = s.o) ∨ RenewAt s t y) (h1 : ∀ i, i ≤ y → i ≤ s.o → tag' i = tag i) (h2 : ∀ i, y < i ∨ s.o < i → tag' i = ph) :
    ∀ i, t.a ≤ i → i ≤ t.o → (i ≤ s.o ∧ t.Γ.p i = s.Γ.p i ∧ tag' i = tag i) ∨ (t.o ≤ i + 2 ∧ tag' i = ph) := by
  intro i _ i2
  have ho := s.o_lt
  by_cases h : i ≤ y ∧ i ≤ s.o
  · refine Or.inl ⟨h.2, ?_, h1 i h.1 h.2⟩
    rcases M with ⟨A, -⟩ | V
    · exact A.p i (by omega)
    · exact V.p i h.1
  · refine Or.inr ⟨?_, h2 i (by omega)⟩
    rcases M with ⟨A, ey⟩ | V
    · have := A.le; omega
    · have := V.y_le; have := V.o_le; omega

/-- **Steps (b) and (f) keep `Tagged`**: the new chain is a part of the old one. -/
theorem Board.Tagged.part {s t : Board} {tag tag' : ℕ → ℕ} (E : s.Tagged tag) {a' m : ℕ} (ha : s.a ≤ a') (ho : t.o = t.a + m) (hm : a' + m ≤ s.o)
    (same : ∀ i, i < m → t.Γ.D (t.a + i) = s.Γ.D (a' + i)) (ht : ∀ i, i ≤ m → tag' (t.a + i) = tag (a' + i)) : t.Tagged tag' := by
  intro i a1 a2
  obtain ⟨j, rfl⟩ : ∃ j, i = t.a + j := ⟨i - t.a, by omega⟩
  rw [same j (by omega), show t.a + j + 1 = t.a + (j + 1) by omega, ht (j + 1) (by omega)]
  exact E (a' + j) (by omega) (by omega)

/-- the first node of the last ray -/
theorem Board.last_ray (B : Board) : ∃ z, B.o ≤ z ∧ z < B.n ∧ (∀ k, z ≤ k → k < B.n → B.Γ.D k = B.g) ∧ (B.o < z → B.Γ.D (z - 1) = B.g + 1) := by
  classical
  have ex : ∃ z, B.o ≤ z ∧ z < B.n ∧ ∀ k, z ≤ k → k < B.n → B.Γ.D k = B.g := by
    obtain ⟨z, z1, z2, z3, -⟩ := B.corner; exact ⟨z, z1, z2, z3⟩
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec ex
  have mi := fun j (hj : j < Nat.find ex) => Nat.find_min ex hj
  generalize Nat.find ex = z at h1 h2 h3 mi
  refine ⟨z, h1, h2, h3, fun hz => ?_⟩
  have h4 := h3 z le_rfl h2
  have h5 := B.right (z - 1) (by omega) (by omega)
  rw [show z - 1 + 1 = z by omega, h4] at h5
  rcases h5 with h5 | h5
  · exfalso
    refine mi (z - 1) (by omega) ⟨by omega, by omega, fun k k1 k2 => ?_⟩
    rcases Nat.eq_or_lt_of_le k1 with e | e
    · rw [← e, ← h5]
    · exact h3 k (by omega) k2
  · omega

/-- **When the final direction may be raised:** the front is before the last ray (or at its first node, after a right corner), or the last edge of the chain lies on the last ray and the edge before it has the
direction `g` or `g + 1`.  In the second case the new plan starts at the node before the front. -/
def Board.Ready (B : Board) : Prop := B.Γ.D B.o ≠ B.g ∨ B.Γ.D (B.o - 1) = B.g + 1 ∨ (B.Γ.D (B.o - 1) = B.g ∧ (B.Γ.D (B.o - 2) = B.g ∨ B.Γ.D (B.o - 2) = B.g + 1))

/-- **Waiting ends:** after a unit that cuts two edges of the plan the final direction may be raised, whatever the chain is. -/
theorem Board.ready_of_two {s t : Board} (A : Ahead s t) (hg : t.g = s.g) (two : t.o = s.o + 2) : t.Ready := by
  have e1 := A.n; have e2 := t.o_lt
  have r1 := s.right s.o le_rfl (by omega)
  have r2 := s.right (s.o + 1) (by omega) (by omega)
  have g0 := s.plan_ge (s.n - s.o - 1) s.o (by omega) le_rfl
  have g1 := s.plan_ge (s.n - (s.o + 1) - 1) (s.o + 1) (by omega) (by omega)
  unfold Board.Ready
  rw [hg, two, A.D (s.o + 2) (by omega), show s.o + 2 - 1 = s.o + 1 by omega, show s.o + 2 - 2 = s.o by omega, A.D (s.o + 1) (by omega), A.D s.o (by omega)]
  rw [show s.o + 1 + 1 = s.o + 2 by omega] at r2
  omega

/-- the first node `c` of the new last ray: the last corner of the plan, or the node before the front -/
theorem Board.Ready.node {B : Board} (h : B.Ready) : ∃ c, B.o ≤ c + 1 ∧ c < B.n ∧ (∀ k, c ≤ k → k < B.n → B.Γ.D k = B.g) ∧ (B.Γ.D (c - 1) = B.g ∨ B.Γ.D (c - 1) = B.g + 1) ∧
    (B.o ≤ c → B.Γ.D (c - 1) = B.g + 1) := by
  obtain ⟨z, z1, z2, z3, z4⟩ := B.last_ray
  have on := B.o_lt; have a1 := B.a_pos; have a2 := B.a_le
  rcases Nat.eq_or_lt_of_le z1 with e | e
  · have q := z3 B.o (by omega) on
    rcases h with h | h | ⟨h, h'⟩
    · exact absurd q h
    · exact ⟨z, by omega, z2, z3, Or.inr (by rw [← e]; exact h), fun _ => by rw [← e]; exact h⟩
    · refine ⟨B.o - 1, by omega, by omega, fun k k1 k2 => ?_, by rw [show B.o - 1 - 1 = B.o - 2 by omega]; exact h', fun x => by omega⟩
      rcases Nat.eq_or_lt_of_le k1 with f | f
      · rw [← f]; exact h
      · exact z3 k (by omega) k2
  · exact ⟨z, by omega, z2, z3, Or.inr (z4 e), fun _ => z4 e⟩

/-- the board seen from the node before the front, if the last edge of the chain lies on the last ray -/
def Board.rearOne (B : Board) (h : B.a < B.o) (e1 : B.Γ.D (B.o - 1) = B.g) (e0 : B.Γ.D B.o = B.g) : Board :=
  { B with
    o := B.o - 1
    a_le := by omega
    o_lt := by have := B.o_lt; omega
    right := fun k k1 k2 => by
      rcases Nat.lt_or_ge k B.o with f | f
      · left; rw [show k + 1 = B.o by omega, show k = B.o - 1 by omega, e0, e1]
      · exact B.right k f k2 }

theorem advance_side (g : ℤ) (P : ℤ × ℤ) (t : ℕ) : advance g (P + ku t (g + 1)) = advance g P := by
  have h1 := (adv_ku_self (g + 1) P t).2
  have h2 := advance_opp3 g P
  have h3 := advance_opp3 g (P + ku t (g + 1))
  rw [show g + 1 + 2 = g + 3 by ring] at h1
  omega

/-! ## The new ray in a state of the walk -/

section

variable {c : Params} {K Kf : ℝ} {Λ : Law} {ι : Type*} [Fintype ι] {C : Coins (State c K Kf Λ) ι} (h : Room c K Kf)

include h

/-- a front in the sector of `g` was cut in the phase `g - 1` or `g` -/
theorem front_tag {s : State c K Kf Λ} (R : Round s) (S : (ruleOf C).Sector c s) (h5 : s.ph ≤ 5) : s.ph ≤ s.tag s.B.o + 1 := by
  by_contra hh
  have hn := h.n; have hf := h.Kf2
  have t1 := tag_ge h R (by omega) s.B.a_le le_rfl
  have d := s.dir_eq
  rw [if_pos h5] at d
  have q := (S (by change s.ph ≤ 5; exact h5)).2
  rw [dir_g] at q
  change c.n / 524288 ≤ av s.B.g (s.B.Γ.p s.B.o) at q
  obtain ⟨r1, r2⟩ := R s.B.o s.B.a_le le_rfl (by omega)
  have o1 := advance_opp3 ((s.tag s.B.o : ℤ) - 1) (s.B.Γ.p s.B.o)
  have o2 := advance_opp3 (s.tag s.B.o : ℤ) (s.B.Γ.p s.B.o)
  unfold av at q r1 r2
  rcases (show s.B.g = (s.tag s.B.o : ℤ) - 1 + 3 ∨ s.B.g = (s.tag s.B.o : ℤ) + 3 by omega) with e | e
  · rw [e, o1] at q; push_cast at q; linarith
  · rw [e, o2] at q; push_cast at q; linarith

/-- the nodes of a plan are at most `(X + K) / η` steps behind the nearest node of the chain -/
theorem plan_adv {s : State c K Kf Λ} (ns : ¬ s.start) (p6 : s.ph ≤ 6) {k : ℕ} (h1 : s.B.o ≤ k) (h2 : k ≤ s.B.n) :
    c.η * ((s.B.top : ℤ) : ℝ) - (s.V - c.η * ((s.B.rr : ℤ) : ℝ)) - K ≤ c.η * av s.B.g (s.B.Γ.p k) := by
  have v := s.cost_ge ns p6
  have l := (s.B.Γ.lip s.B.g k (s.B.n - k) (by omega)).2
  rw [show k + (s.B.n - k) = s.B.n by omega] at l
  have e : s.B.rr = advance s.B.g (s.B.Γ.p s.B.n) - s.B.top := rfl
  have q : s.B.top + s.B.rr - ((s.B.n : ℤ) - s.B.o) ≤ advance s.B.g (s.B.Γ.p k) := by omega
  have q' : ((s.B.top : ℤ) : ℝ) + ((s.B.rr : ℤ) : ℝ) - ((s.B.n : ℝ) - s.B.o) ≤ av s.B.g (s.B.Γ.p k) := by unfold av; exact_mod_cast q
  have := mul_le_mul_of_nonneg_left q' h.η.le
  linarith

/-- in a safe state the plan lies in front of the base path -/
theorem plan_off (K3 : 0 ≤ c.K₃) {s : State c K Kf Λ} (ns : ¬ s.start) (p6 : s.ph ≤ 6) (sf : (ruleOf C).safe c s) {k : ℕ} (h1 : s.B.o ≤ k) (h2 : k ≤ s.B.n) :
    advance s.B.g (s.B.Γ.p s.B.a) + 1 < advance s.B.g (s.B.Γ.p k) := by
  have q := sf.1
  unfold Rule.X Rule.depth at q
  rw [dir_g] at q
  change s.V - c.η * ((s.B.rr : ℤ) : ℝ) + c.J + c.K₁ + c.K₃ < c.η * (av s.B.g (s.B.Γ.p s.B.n) - ((s.B.rr : ℤ) : ℝ) - av s.B.g (s.B.Γ.p s.B.a)) at q
  have a := plan_adv h ns p6 h1 h2
  have e : ((s.B.rr : ℤ) : ℝ) = av s.B.g (s.B.Γ.p s.B.n) - ((s.B.top : ℤ) : ℝ) := by
    unfold av; rw [show s.B.rr = advance s.B.g (s.B.Γ.p s.B.n) - s.B.top from rfl]; push_cast; ring
  have e' : c.η * (av s.B.g (s.B.Γ.p s.B.n) - ((s.B.rr : ℤ) : ℝ) - av s.B.g (s.B.Γ.p s.B.a)) = c.η * ((s.B.top : ℤ) : ℝ) - c.η * av s.B.g (s.B.Γ.p s.B.a) := by rw [e]; ring
  have k1 := h.K₁; have k2 := h.J; have k3 := h.η
  have := lt_of_mul_lt_mul_left (show c.η * (av s.B.g (s.B.Γ.p s.B.a) + 1) < c.η * av s.B.g (s.B.Γ.p k) by rw [mul_add, mul_one]; linarith) h.η.le
  unfold av at this
  exact_mod_cast this

/-- when the final direction is due to be raised, the plan lies in front of `e_0` -/
theorem plan_pos (hK : K ≤ c.η * Kf) {s : State c K Kf Λ} (h5 : s.ph ≤ 5) (ns : ¬ s.start) (S : (ruleOf C).Sector c s) (d : Due s) {k : ℕ} (h1 : s.B.o ≤ k) (h2 : k ≤ s.B.n) :
    0 < advance s.B.g (s.B.Γ.p k) := by
  have q := (S (by change s.ph ≤ 5; exact h5)).2
  rw [dir_g] at q
  change c.n / 524288 ≤ av s.B.g (s.B.Γ.p s.B.o) at q
  have t : av s.B.g (s.B.Γ.p s.B.o) ≤ ((s.B.top : ℤ) : ℝ) := by unfold av; exact_mod_cast s.B.le_top s.B.a_le le_rfl
  have a := plan_adv h ns (by omega) h1 h2
  have hn := h.n; have hf := h.Kf2; have hη := h.η
  have x0 : 0 < c.η * c.n := mul_pos hη (by linarith)
  have m1 := mul_le_mul_of_nonneg_left (q.trans t) hη.le
  have m2 := mul_le_mul_of_nonneg_left hn hη.le
  have d1 := d.1
  by_contra hh
  have b1 : av s.B.g (s.B.Γ.p k) ≤ 0 := by unfold av; exact_mod_cast not_lt.mp hh
  have b2 := mul_le_mul_of_nonneg_left b1 hη.le
  rw [mul_zero] at b2
  have e1 : c.η * (c.n / 524288) = c.η * c.n / 524288 := by ring
  have e2 : c.η * (c.n / 1048576) = c.η * c.n / 1048576 := by ring
  rw [e1] at m1
  rw [e2] at m2
  linarith

/-- the same for the node before the front -/
theorem plan_off' (K3 : 0 ≤ c.K₃) {s : State c K Kf Λ} (ns : ¬ s.start) (p6 : s.ph ≤ 6) (sf : (ruleOf C).safe c s) {k : ℕ} (h1 : s.B.o ≤ k + 1) (h2 : k ≤ s.B.n) :
    advance s.B.g (s.B.Γ.p s.B.a) < advance s.B.g (s.B.Γ.p k) := by
  rcases Nat.lt_or_ge k s.B.o with e | e
  · have q := plan_off h K3 ns p6 sf le_rfl s.B.o_lt.le
    have l := (s.B.Γ.lip s.B.g k 1 (by have := s.B.o_lt; omega)).2
    rw [show k + 1 = s.B.o by omega] at l
    push_cast at l; omega
  · have := plan_off h K3 ns p6 sf e h2; omega

theorem plan_pos' (hK : K ≤ c.η * Kf) {s : State c K Kf Λ} (h5 : s.ph ≤ 5) (ns : ¬ s.start) (S : (ruleOf C).Sector c s) (d : Due s) {k : ℕ} (h1 : s.B.o ≤ k + 1) (h2 : k ≤ s.B.n) :
    0 < advance s.B.g (s.B.Γ.p k) := by
  rcases Nat.lt_or_ge k s.B.o with e | e
  · have q := (S (by change s.ph ≤ 5; exact h5)).2
    rw [dir_g] at q
    change c.n / 524288 ≤ av s.B.g (s.B.Γ.p s.B.o) at q
    have hn := h.n; have hf := h.Kf2
    unfold av at q
    have q1 : (1 : ℝ) < ((advance s.B.g (s.B.Γ.p s.B.o) : ℤ) : ℝ) := by linarith
    have q2 : 1 < advance s.B.g (s.B.Γ.p s.B.o) := by exact_mod_cast q1
    have l := (s.B.Γ.lip s.B.g k 1 (by have := s.B.o_lt; omega)).2
    rw [show k + 1 = s.B.o by omega] at l
    push_cast at l; omega
  · exact plan_pos h hK h5 ns S d e h2

/-- the direction before the last ray -/
theorem corner_dir {s : State c K Kf Λ} (E : s.B.Tagged s.tag) (R : Round s) (S : (ruleOf C).Sector c s) (h5 : s.ph ≤ 5) (ao : s.B.a < s.B.o) (tu : s.B.Γ.D (s.B.o - 1) ≤ s.B.Γ.D s.B.o + 1)
    {z : ℕ} (z1 : s.B.o ≤ z) (z2 : z < s.B.n) (z3 : ∀ k, z ≤ k → k < s.B.n → s.B.Γ.D k = s.B.g) (z4 : s.B.o < z → s.B.Γ.D (z - 1) = s.B.g + 1) :
    s.B.g - 1 ≤ s.B.Γ.D (z - 1) ∧ s.B.Γ.D (z - 1) ≤ s.B.g + 1 := by
  rcases Nat.eq_or_lt_of_le z1 with e | e
  · have f := front_tag h R S h5
    have t := E (s.B.o - 1) (by omega) (by omega)
    rw [show s.B.o - 1 + 1 = s.B.o by omega] at t
    have d := s.dir_eq
    rw [if_pos h5] at d
    have r := z3 z le_rfl z2
    rw [← e] at r ⊢
    omega
  · have := z4 e; omega

/-- **F4.2, the chain:** the new last ray meets neither the chain nor the plan. -/
theorem ray_chain (hK : K ≤ c.η * Kf) {s : State c K Kf Λ} (h5 : s.ph ≤ 5) (ns : ¬ s.start) (S : (ruleOf C).Sector c s) (d : Due s) (R : Round s) (E : s.B.Tagged s.tag)
    {z : ℕ} (z1 : s.B.o ≤ z + 1) (z2 : z < s.B.n) (z3 : ∀ k, z ≤ k → k < s.B.n → s.B.Γ.D k = s.B.g) (b1 : s.B.g - 1 ≤ s.B.Γ.D (z - 1)) (b2 : s.B.Γ.D (z - 1) ≤ s.B.g + 1)
    {i t : ℕ} (i1 : s.B.a ≤ i) (i2 : i < z) (ht : 1 ≤ t) : s.B.Γ.p i ≠ s.B.Γ.p z + ku t (s.B.g + 1) := by
  have d0 := s.dir_eq
  rw [if_pos h5] at d0
  have pl : ∀ j, s.B.o ≤ j → j < z → s.B.g - 2 ≤ s.B.Γ.D j := fun j j1 j2 => by have := s.B.plan_ge (s.B.n - j - 1) j (by omega) j1; omega
  rcases Nat.lt_or_ge i s.B.o with io | io
  · by_cases ht' : s.B.g ≤ (s.tag (i + 1) : ℤ) + 2
    · refine Walk.ray_free s.B.target z2 z3 b1 b2 (i₀ := i) (fun j j1 j2 => ?_) t ht i le_rfl i2
      rcases Nat.lt_or_ge j s.B.o with jo | jo
      swap
      · exact pl j jo j2
      have e := E j (by omega) jo
      have m := s.tag_mono (i + 1) (j + 1) (by omega) (by omega) (by omega)
      omega
    · have g1 := tag_ge h R (by omega) i1 io.le
      have m := s.tag_mono i (i + 1) i1 (by omega) (by omega)
      have tl := s.tag_le i i1 io.le
      obtain ⟨-, r2⟩ := R i i1 io.le (by omega)
      have po := plan_pos' h hK h5 ns S d z1 z2.le
      intro e
      have a1 := advance_side s.B.g (s.B.Γ.p z) t
      rw [← e] at a1
      have a2 := advance_opp3 (s.tag i : ℤ) (s.B.Γ.p i)
      rw [show (s.tag i : ℤ) + 3 = s.B.g by omega, a1] at a2
      unfold av at r2
      have hn := h.n; have hf := h.Kf2
      have r3 : (0 : ℝ) < ((advance (s.tag i : ℤ) (s.B.Γ.p i) : ℤ) : ℝ) := by linarith
      have r4 : 0 < advance (s.tag i : ℤ) (s.B.Γ.p i) := by exact_mod_cast r3
      omega
  · exact Walk.ray_free s.B.target z2 z3 b1 b2 (i₀ := s.B.o) pl t ht i io i2

/-- **F4.2, the base path:** in a safe state the new last ray does not meet the old base path. -/
theorem ray_base (K3 : 0 ≤ c.K₃) {s : State c K Kf Λ} (ns : ¬ s.start) (p6 : s.ph ≤ 6) (sf : (ruleOf C).safe c s) {z : ℕ} (z1 : s.B.o ≤ z + 1) (z2 : z < s.B.n) {i t : ℕ} (hi : i ≤ s.B.a) :
    s.B.Γ.p i ≠ s.B.Γ.p z + ku t (s.B.g + 1) := by
  intro e
  have a1 := advance_side s.B.g (s.B.Γ.p z) t
  rw [← e] at a1
  have := plan_off' h K3 ns p6 sf z1 z2.le
  have := s.B.slit i hi
  omega

end

/-! ## Phase 0: chain and plan stay above the line of the base path -/

theorem step_down {d e : ℤ} (h : advance (d + 2) (u e) = -1) : (e - d) % 6 = 4 ∨ (e - d) % 6 = 5 := by
  have h1 := advance_opp3 (d + 2) (u e)
  rw [h] at h1
  have := adv_u_pos (d + 2 + 3) e (by change 0 < advance (d + 2 + 3) (u e); omega)
  omega

/-- a path that begins with a straight base path of direction `d` from behind all nodes and has directions `≥ d` afterwards does not come below the line of the base path -/
theorem Walk.upper {n : ℕ} (w : Walk n) {a : ℕ} {d : ℤ} (a1 : 1 ≤ a) (base : ∀ i, i < a → w.D i = d) (back : ∀ i, i ≤ n → advance d (w.p 0) ≤ advance d (w.p i))
    (up : ∀ i, a ≤ i → i < n → d ≤ w.D i) : ∀ i, a ≤ i → i ≤ n → advance (d + 2) (w.p a) ≤ advance (d + 2) (w.p i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro h1 h2
  rcases Nat.eq_or_lt_of_le h1 with e | h1'
  · rw [← e]
  obtain ⟨J, rfl⟩ : ∃ J, i = J + 1 := ⟨i - 1, by omega⟩
  by_contra low
  have low' := not_le.mp low
  have hJ := ih J (by omega) (by omega) (by omega)
  have s1 := w.adv1 (d + 2) (i := J) (by omega)
  have s2 := adv_unit_le (d + 2) (w.D J)
  have lev : advance (d + 2) (w.p J) = advance (d + 2) (w.p a) := by omega
  have dn := step_down (d := d) (e := w.D J) (by omega)
  have tJ := w.turn (J - 1) (by omega)
  rw [show J - 1 + 1 = J by omega] at tJ
  have uJ := up J (by omega) (by omega)
  rcases Nat.eq_or_lt_of_le (show a ≤ J by omega) with e | aJ
  · have := base (J - 1) (by omega)
    omega
  have along : ∀ m, m ≤ a → advance d (w.p m) = advance d (w.p 0) + m ∧ advance (d + 2) (w.p m) = advance (d + 2) (w.p 0) := by
    intro m hm
    have q := w.ray_adv (g := d) 0 m (by omega) (fun k _ k2 => base k (by omega))
    rw [Nat.zero_add] at q
    have q1 := advance_opp d (w.p m)
    have q2 := advance_opp d (w.p 0)
    exact ⟨q.1, by omega⟩
  have A0 := along a le_rfl
  have right : advance d (w.p a) < advance d (w.p J) := by
    by_contra hh
    have hb := back J (by omega)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = advance d (w.p J) - advance d (w.p 0) := ⟨(advance d (w.p J) - advance d (w.p 0)).toNat, by omega⟩
    have q := along m (by omega)
    have same : ∀ v v' : ℤ × ℤ, advance d v = advance d v' → advance (d + 2) v = advance (d + 2) v' → v = v' := fun v v' e1 e2 => by
      obtain ⟨x, y⟩ := v
      obtain ⟨x', y'⟩ := v'
      unfold advance adv at e1 e2
      dsimp only at e1 e2
      have : x = x' ∧ y = y' := by split_ifs at e1 e2 <;> omega
      rw [this.1, this.2]
    exact w.simple m J (by omega) (by omega) (same _ _ (by omega) (by omega))
  obtain ⟨Θ, L⟩ := w.exists_lift
  have ta := w.turn (a - 1) (by omega)
  rw [show a - 1 + 1 = a by omega, base (a - 1) (by omega)] at ta
  have ua := up a le_rfl (by omega)
  have A1 : ∀ m, a + 1 + m ≤ J → 2 * d ≤ Θ a (a + 1 + m) ∧ Θ a (a + 1 + m) ≤ 2 * d + 6 := by
    intro m
    induction m with
    | zero => intro _; have := L.1 a (by omega); rw [Nat.add_zero]; omega
    | succ m im =>
      intro hm
      have h3 := im (by omega)
      have h4 := L.2.2.1 a (a + 1 + m) (by omega) (by omega)
      have h5 := L.2.1 a (a + 1 + m + 1) (by omega) (by omega)
      have h6 := ih (a + 1 + m + 1) (by omega) (by omega) (by omega)
      obtain ⟨ρ, r1, r2⟩ := dc_side (w.simple a (a + 1 + m + 1) (by omega) (by omega)) d
      rw [show a + 1 + (m + 1) = a + 1 + m + 1 by omega]
      rcases r2 with r2 | r2 | r2 | r2 <;> omega
  have EJ : Θ a J = 2 * d := by
    have h3 := A1 (J - a - 1) (by omega)
    rw [show a + 1 + (J - a - 1) = J by omega] at h3
    have h5 := L.2.1 a J (by omega) (by omega)
    obtain ⟨ρ, r1, r2⟩ := dc_side (w.simple a J (by omega) (by omega)) d
    rcases r2 with r2 | r2 | r2 | r2 <;> omega
  have A2 : ∀ m, a + m + 1 ≤ J → 2 * d - 6 ≤ Θ (a + m) J ∧ Θ (a + m) J ≤ 2 * d := by
    intro m
    induction m with
    | zero => intro _; rw [Nat.add_zero, EJ]; omega
    | succ m im =>
      intro hm
      have h3 := im (by omega)
      have h4 := L.2.2.2 (a + m) J (by omega) (by omega)
      have h5 := L.2.1 (a + m + 1) J (by omega) (by omega)
      have h6 := ih (a + m + 1) (by omega) (by omega) (by omega)
      obtain ⟨ρ, r1, r2⟩ := dc_side (w.simple (a + m + 1) J (by omega) (by omega)) d
      rw [show a + (m + 1) = a + m + 1 by omega]
      rcases r2 with r2 | r2 | r2 | r2 <;> omega
  have f1 := A2 (J - 1 - a) (by omega)
  have f2 := L.1 (J - 1) (by omega)
  rw [show a + (J - 1 - a) = J - 1 by omega] at f1
  rw [show J - 1 + 1 = J by omega] at f2
  have f3 := up (J - 1) (by omega) (by omega)
  omega

/-! ## The new base paths -/

theorem adv_xy (v : ℤ × ℤ) : advance 0 v = v.1 ∧ advance 1 v = v.1 + v.2 ∧ advance 2 v = v.2 ∧ advance 3 v = -v.1 ∧ advance 4 v = -v.1 - v.2 ∧ advance 5 v = -v.2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [advance, adv]

def upP (P : ℤ × ℤ) (r q i : ℕ) : ℤ × ℤ := (P.1 + (if i ≤ r then (q : ℤ) else (r : ℤ) + q - i), P.2 - ((r : ℤ) + q) + i)

/-- the base path of the phases 1, 2, 3: `r` edges of direction 1, then `q` edges of direction 2, up to `P` -/
def upPath (P : ℤ × ℤ) (r q : ℕ) : Walk (r + q) where
  p := upP P r q
  D i := if i < r then 1 else 2
  step i hi := by
    have u1 : u 1 = ((0 : ℤ), (1 : ℤ)) := by decide
    have u2 : u 2 = ((-1 : ℤ), (1 : ℤ)) := by decide
    show upP P r q (i + 1) = upP P r q i + u (if i < r then 1 else 2)
    by_cases h : i < r
    · rw [if_pos h, u1]; unfold upP; rw [if_pos (by omega), if_pos (by omega)]
      apply Prod.ext
      · change P.1 + (q : ℤ) = P.1 + q + 0; ring
      · change P.2 - ((r : ℤ) + q) + ((i + 1 : ℕ) : ℤ) = P.2 - ((r : ℤ) + q) + i + 1; push_cast; ring
    · rw [if_neg h, u2]; unfold upP; rw [if_neg (by omega : ¬ i + 1 ≤ r)]
      apply Prod.ext
      · change P.1 + ((r : ℤ) + q - ((i + 1 : ℕ) : ℤ)) = P.1 + (if i ≤ r then (q : ℤ) else (r : ℤ) + q - i) + -1
        split_ifs <;> push_cast <;> omega
      · change P.2 - ((r : ℤ) + q) + ((i + 1 : ℕ) : ℤ) = P.2 - ((r : ℤ) + q) + i + 1; push_cast; ring
  simple i j hij hj e := by
    have := congrArg Prod.snd e
    change P.2 - ((r : ℤ) + q) + (i : ℤ) = P.2 - ((r : ℤ) + q) + (j : ℤ) at this
    omega
  turn i hi := by
    show -2 ≤ (if i + 1 < r then (1 : ℤ) else 2) - (if i < r then 1 else 2) ∧ (if i + 1 < r then (1 : ℤ) else 2) - (if i < r then 1 else 2) ≤ 2
    split_ifs <;> omega

/-- the base path of the phases 4, 5: straight down the half-line `h`, from `(0, y + A)` to `(0, y)` -/
def downPath (y : ℤ) (A : ℕ) : Walk A where
  p i := (0, y + A - i)
  D _ := 4
  step i hi := by
    have u4 : u 4 = ((0 : ℤ), (-1 : ℤ)) := by decide
    show ((0 : ℤ), y + A - ((i + 1 : ℕ) : ℤ)) = ((0 : ℤ), y + A - (i : ℤ)) + u 4
    rw [u4]
    apply Prod.ext
    · rfl
    · change y + A - ((i + 1 : ℕ) : ℤ) = y + A - (i : ℤ) + -1; push_cast; ring
  simple i j hij hj e := by
    have := congrArg Prod.snd e
    change y + A - (i : ℤ) = y + A - (j : ℤ) at this
    omega
  turn i hi := by show -2 ≤ (4 : ℤ) - 4 ∧ (4 : ℤ) - 4 ≤ 2; omega

/-- the first part of a path -/
def Walk.first {n : ℕ} (w : Walk n) (A : ℕ) (h : A ≤ n) : Walk A where
  p := w.p
  D := w.D
  step i hi := w.step i (by omega)
  simple i j hij hj := w.simple i j hij (by omega)
  turn i hi := w.turn i (by omega)

/-- an advance that no edge of the base path lowers -/
theorem Walk.rising {A : ℕ} (b : Walk A) {j : ℤ} (up : ∀ i, i < A → 0 ≤ advance j (u (b.D i))) : ∀ m i, i + m ≤ A → advance j (b.p i) ≤ advance j (b.p (i + m))
  | 0, i, _ => le_rfl
  | m + 1, i, hm => by
    have h1 := b.rising up m i (by omega)
    have h2 := b.adv1 j (i := i + m) (by omega)
    have h3 := up (i + m) (by omega)
    rw [show i + (m + 1) = i + m + 1 by omega]; omega

namespace Board

variable (B : Board)

theorem far_of {z a' M : ℕ} (z2 : z < B.n) (hM : B.n < M) (hz : a' ≤ z) (g : ℤ) : ∀ j, j ≤ z - a' → advance g (B.Γ.p (a' + j)) < advance g (B.Γ.p (a' + (z - a'))) + M := by
  intro j hj
  have := (B.Γ.lip g (a' + j) (z - a' - j) (by omega)).1
  rw [show a' + j + (z - a' - j) = a' + (z - a') by omega] at this
  omega

/-- **0 to 1.**  Old base path: straight from the left; new base path: from below. -/
theorem turn_first (g0 : B.g = 0) (str : ∀ i, i < B.a → B.Γ.D i = 0) (ao : B.a < B.o) (up : ∀ i, B.a ≤ i → i < B.o → 0 ≤ B.Γ.D i) {z : ℕ} (z1 : B.o ≤ z) (z2 : z < B.n)
    (z3 : ∀ k, z ≤ k → k < B.n → B.Γ.D k = B.g) (z4 : B.o < z → B.Γ.D (z - 1) = B.g + 1) (b1 : B.g - 1 ≤ B.Γ.D (z - 1)) (b2 : B.Γ.D (z - 1) ≤ B.g + 1) {r q M : ℕ} (hr : B.n ≤ r) (hq : 1 ≤ q)
    (hM : B.n < M) : B.Turn (upPath (B.Γ.p B.a) r q) B.a (z - B.a) M := by
  have a1 := B.a_pos
  have g1 : B.g + 1 = 1 := by rw [g0]; rfl
  have ups : ∀ i, B.a ≤ i → i < B.n → 0 ≤ B.Γ.D i := fun i i1 i2 => by
    rcases Nat.lt_or_ge i B.o with h | h
    · exact up i i1 h
    · have := B.plan_ge (B.n - i - 1) i (by omega) h; omega
  have base := B.base
  rw [g0] at base
  have U := B.Γ.upper (d := 0) a1 str base ups
  have ta := B.Γ.turn (B.a - 1) (by omega)
  rw [show B.a - 1 + 1 = B.a by omega, str (B.a - 1) (by omega)] at ta
  have ua := ups B.a le_rfl (by omega)
  have ez : B.a + (z - B.a) = z := by omega
  have bp : ∀ i, (upPath (B.Γ.p B.a) r q).p i = upP (B.Γ.p B.a) r q i := fun _ => rfl
  have b2' : ∀ i, advance 2 (upP (B.Γ.p B.a) r q i) = (B.Γ.p B.a).2 - ((r : ℤ) + q) + i := fun i => (adv_xy _).2.2.1
  have pa := (adv_xy (B.Γ.p B.a)).2.2.1
  have rise : ∀ i, i < r + q → 0 ≤ advance 1 (u ((upPath (B.Γ.p B.a) r q).D i)) := by
    intro i _
    show 0 ≤ advance 1 (u (if i < r then 1 else 2))
    split_ifs <;> decide
  have top : (upPath (B.Γ.p B.a) r q).p (r + q) = B.Γ.p B.a := by
    rw [bp]; unfold upP; rw [if_neg (by omega)]
    apply Prod.ext
    · change (B.Γ.p B.a).1 + ((r : ℤ) + q - ((r + q : ℕ) : ℤ)) = _; push_cast; ring
    · change (B.Γ.p B.a).2 - ((r : ℤ) + q) + ((r + q : ℕ) : ℤ) = _; push_cast; ring
  refine ⟨⟨by omega, by omega, by omega, top, ?_, ?_, ?_, ?_, ?_⟩, ao.le, by omega, by omega, by omega, fun h => ?_, ?_, ?_, ?_, ?_⟩
  · have : (upPath (B.Γ.p B.a) r q).D (r + q - 1) = 2 := by show (if r + q - 1 < r then (1 : ℤ) else 2) = 2; rw [if_neg (by omega)]
    rw [this]; omega
  · rw [ez]; omega
  · intro i j hi hj e
    have h1 := U (B.a + j) (by omega) (by omega)
    rw [← e, bp, show (0 : ℤ) + 2 = 2 by rfl, b2', pa] at h1
    omega
  · intro i t hi ht e
    have h1 := U z (by omega) (by omega)
    have h2 := advance_ku 2 1 t (B.Γ.p z)
    rw [ez, g1] at e
    rw [← e, bp, b2', show adv 2 (ux 1) (uy 1) = 1 by decide] at h2
    rw [show (0 : ℤ) + 2 = 2 by rfl, pa] at h1
    omega
  · intro j t hj ht
    rw [ez]
    exact B.new_ray (i₀ := B.a) z1 z2 z3 b1 b2 (fun i i1 i2 => by have := up i i1 i2; omega) t ht (B.a + j) (by omega) (by omega)
  · rw [ez] at h ⊢; exact z4 h
  · intro i hi
    rw [g1]
    have := (upPath (B.Γ.p B.a) r q).rising rise i 0 (by omega)
    rwa [Nat.zero_add] at this
  · intro i hi
    rw [g1]
    have := (upPath (B.Γ.p B.a) r q).rising rise (r + q - i) i (by omega)
    rwa [show i + (r + q - i) = r + q by omega] at this
  · intro j hj
    rw [g1, bp]
    have h1 := (B.Γ.lip 1 B.a j (by omega)).1
    have h2 := (adv_xy (upP (B.Γ.p B.a) r q 0)).2.1
    have h3 := (adv_xy (B.Γ.p B.a)).2.1
    have h4 : (upP (B.Γ.p B.a) r q 0).1 + (upP (B.Γ.p B.a) r q 0).2 = (B.Γ.p B.a).1 + (if 0 ≤ r then (q : ℤ) else (r : ℤ) + q - (0 : ℕ)) + ((B.Γ.p B.a).2 - ((r : ℤ) + q) + (0 : ℕ)) := rfl
    rw [if_pos (Nat.zero_le _)] at h4
    push_cast at h4
    omega
  · exact B.far_of z2 hM (by omega) _

/-- **1 to 2, 2 to 3, 4 to 5.**  The base path stays. -/
theorem turn_old (ao : B.a < B.o) {z : ℕ} (z1 : B.o ≤ z) (z2 : z < B.n) (z4 : B.o < z → B.Γ.D (z - 1) = B.g + 1) (b1 : B.g - 1 ≤ B.Γ.D (z - 1)) (b2 : B.Γ.D (z - 1) ≤ B.g + 1)
    (rise : ∀ i, i < B.a → 0 ≤ advance (B.g + 1) (u (B.Γ.D i))) (deep : ∀ i, B.a ≤ i → i ≤ z → advance (B.g + 1) (B.Γ.p 0) ≤ advance (B.g + 1) (B.Γ.p i))
    (s2 : ∀ i t : ℕ, i < B.a → 1 ≤ t → B.Γ.p i ≠ B.Γ.p z + ku t (B.g + 1)) (s3 : ∀ i t : ℕ, B.a ≤ i → i < z → 1 ≤ t → B.Γ.p i ≠ B.Γ.p z + ku t (B.g + 1)) {M : ℕ} (hM : B.n < M) :
    B.Turn (B.Γ.first B.a (by omega)) B.a (z - B.a) M := by
  have a1 := B.a_pos
  have ez : B.a + (z - B.a) = z := by omega
  refine ⟨⟨a1, by omega, by omega, rfl, ?_, ?_, ?_, ?_, ?_⟩, ao.le, by omega, by omega, by omega, fun h => ?_, ?_, ?_, ?_, ?_⟩
  · have := B.Γ.turn (B.a - 1) (by omega)
    rw [show B.a - 1 + 1 = B.a by omega] at this; exact this
  · rw [ez]; omega
  · intro i j hi hj; exact B.Γ.simple i (B.a + j) (by omega) (by omega)
  · intro i t hi ht; rw [ez]; exact s2 i t hi ht
  · intro j t hj ht; rw [ez]; exact s3 (B.a + j) t (by omega) (by omega) ht
  · rw [ez] at h ⊢; exact z4 h
  · intro i hi
    have := (B.Γ.first B.a (by omega)).rising (j := B.g + 1) rise i 0 (by omega)
    rwa [Nat.zero_add] at this
  · intro i hi
    have := (B.Γ.first B.a (by omega)).rising (j := B.g + 1) rise (B.a - i) i (by omega)
    rwa [show i + (B.a - i) = B.a by omega] at this
  · intro j hj; exact deep (B.a + j) (by omega) (by omega)
  · exact B.far_of z2 hM (by omega) _

/-- **3 to 4.**  The chain is cut at a node `a'` of the half-line `h` after which it stays on the left; the new base path comes down along `h`. -/
theorem turn_h (g3 : B.g = 3) {a' : ℕ} (a2 : a' < B.o) {z : ℕ} (z1 : B.o ≤ z) (z2 : z < B.n) (z4 : B.o < z → B.Γ.D (z - 1) = B.g + 1) (b1 : B.g - 1 ≤ B.Γ.D (z - 1))
    (b2 : B.Γ.D (z - 1) ≤ B.g + 1) (x0 : (B.Γ.p a').1 = 0) (after : ∀ i, a' < i → i ≤ z → (B.Γ.p i).1 < 0) (dir : 2 ≤ B.Γ.D a' ∧ B.Γ.D a' ≤ 6)
    (s3 : ∀ i t : ℕ, a' ≤ i → i < z → 1 ≤ t → B.Γ.p i ≠ B.Γ.p z + ku t (B.g + 1)) {A M : ℕ} (hA : B.n ≤ A) (hM : B.n < M) :
    B.Turn (downPath (B.Γ.p a').2 A) a' (z - a') M := by
  have g4 : B.g + 1 = 4 := by rw [g3]; rfl
  have ez : a' + (z - a') = z := by omega
  have on := B.o_lt
  have bp : ∀ i, (downPath (B.Γ.p a').2 A).p i = (0, (B.Γ.p a').2 + A - i) := fun _ => rfl
  have b4 : ∀ i, advance 4 ((downPath (B.Γ.p a').2 A).p i) = -((B.Γ.p a').2 + A - i) := fun i => by rw [bp, (adv_xy _).2.2.2.2.1]; ring
  have top : (downPath (B.Γ.p a').2 A).p A = B.Γ.p a' := by rw [bp]; exact Prod.ext x0.symm (by change (B.Γ.p a').2 + A - A = _; ring)
  refine ⟨⟨by omega, by omega, by omega, top, ?_, ?_, ?_, ?_, ?_⟩, a2.le, by omega, by omega, by omega, fun h => ?_, ?_, ?_, ?_, ?_⟩
  · have : (downPath (B.Γ.p a').2 A).D (A - 1) = 4 := rfl
    rw [this]; omega
  · rw [ez]; omega
  · intro i j hi hj e
    rw [bp] at e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    change (0 : ℤ) = (B.Γ.p (a' + j)).1 at e1
    change (B.Γ.p a').2 + A - (i : ℤ) = (B.Γ.p (a' + j)).2 at e2
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, Nat.add_zero] at e2; omega
    · have := after (a' + j) (by omega) (by omega); omega
  · intro i t hi ht e
    rw [ez, bp] at e
    have h1 := advance_side B.g (B.Γ.p z) t
    rw [← e, g3, (adv_xy _).2.2.2.1, (adv_xy _).2.2.2.1] at h1
    have h2 := after z (by omega) le_rfl
    change -(0 : ℤ) = -(B.Γ.p z).1 at h1
    omega
  · intro j t hj ht; rw [ez]; exact s3 (a' + j) t (by omega) (by omega) ht
  · rw [ez] at h ⊢; exact z4 h
  · intro i hi; rw [g4, b4, b4]; push_cast; omega
  · intro i hi; rw [g4, b4, b4]; omega
  · intro j hj
    have h1 := (B.Γ.lip 4 a' j (by omega)).1
    have h3 := (adv_xy (B.Γ.p a')).2.2.2.2.1
    rw [g4, b4]
    push_cast
    omega
  · exact B.far_of z2 hM (by omega) _

end Board

end KagomeFront
