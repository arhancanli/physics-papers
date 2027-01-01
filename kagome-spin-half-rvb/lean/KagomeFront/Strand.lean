/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.DeadWhole

/-! # Two strands side by side

A right chord of a board: two nodes `p m`, `p l` at distance 1, `m + 1 < l`, the edge between them leaves `p m` on the right side of the path.
**`Board.strand`**: if `p l` is the front or a node of the plan, then `p l` is the front and the path has a LEFT corner there.  No other right chord ends behind the front.
Reason: otherwise the rule for the ends of the older lines (`Fine.ends_`) forces the path before `p m` and the plan behind `p l` to run side by side at distance 1 (`Board.parallel`); they end at the target line, against `target`, or at `p a`, against `Board.Low`.

`Board.Low`, `D a ≤ g + 2`, is a NEW PREMISE, not contained in `Fine` or `GoodL`, and it is needed:
It holds by construction: `D a` and `g` do not change under a renewal (`Low.new`), a raise makes `g` larger, and the raise 3 to 4 starts at a node with `D ≤ 6`. -/

namespace KagomeFront

theorem Walk.pt {n : ℕ} (w : Walk n) {i : ℕ} (h : i < n) : (w.p (i + 1)).1 = (w.p i).1 + ux (w.D i) ∧ (w.p (i + 1)).2 = (w.p i).2 + uy (w.D i) :=
  ⟨congrArg Prod.fst (w.step i h), congrArg Prod.snd (w.step i h)⟩

namespace Board

variable {B : Board}

/-- the first edge of the chain does not point straight back -/
def Low (B : Board) : Prop := B.Γ.D B.a ≤ B.g + 2

theorem g_le {l : ℕ} (ol : B.o ≤ l) (ln : l < B.n) : B.g ≤ B.Γ.D l := by
  have h := B.Γ.right_antitone B.right ol (by omega : l ≤ B.n - 1) (by omega)
  rw [B.last (B.n - 1) (by omega)] at h
  exact h

theorem turn4 (F : B.Fine) {k : ℕ} (ak : B.a ≤ k) (kn : k + 1 < B.n) :
    B.Γ.D (k + 1) = B.Γ.D k ∨ B.Γ.D (k + 1) = B.Γ.D k - 1 ∨ B.Γ.D (k + 1) = B.Γ.D k + 1 ∨ B.Γ.D (k + 1) = B.Γ.D k + 2 := by
  rcases Nat.lt_or_ge k B.o with h | h
  · exact F.turns k ak (by omega)
  · rcases B.right k h kn with q | q
    · exact .inl q
    · exact .inr (.inl q)

/-- two parallel strands at distance 1, the second one in the plan: impossible -/
theorem parallel (F : B.Fine) (low : B.Low) : ∀ (r m l : ℕ) (e : ℤ), m = B.a + r → m + 1 < l → B.o ≤ l → l < B.n → B.Γ.p l = B.Γ.p m + u e → e < B.Γ.D m →
    (B.a < m → B.Γ.D (m - 1) ≤ e + 2) → B.Γ.D l = e - 2 → False := by
  intro r
  induction r with
  | zero =>
    intro m l e hm _ ol ln _ e2 _ dl
    have h := g_le ol ln
    obtain rfl : m = B.a := by omega
    unfold Low at low
    omega
  | succ r ih =>
    intro m l e hm ml ol ln he e2 e3 dl
    obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨B.a + r, by omega⟩
    have e3 := e3 (by omega)
    rw [Nat.add_sub_cancel] at e3
    have t := turn4 F (k := M) (by omega) (by omega)
    obtain ⟨m1, m2⟩ := B.Γ.pt (i := M) (by omega)
    obtain ⟨l1, l2⟩ := B.Γ.pt ln
    rw [dl] at l1 l2
    have h1 : (B.Γ.p l).1 = (B.Γ.p (M + 1)).1 + ux e := congrArg Prod.fst he
    have h2 : (B.Γ.p l).2 = (B.Γ.p (M + 1)).2 + uy e := congrArg Prod.snd he
    obtain ⟨a1, a2⟩ := u_sum e
    obtain ⟨b1, b2⟩ := u_sum (e + 1)
    rw [show e + 1 - 2 = e - 1 by ring, show e + 1 - 1 = e by ring] at b1 b2
    have c1 := ux_add_three (e - 1)
    have c2 := uy_add_three (e - 1)
    rw [show e - 1 + 3 = e + 2 by ring] at c1 c2
    have n2 : B.Γ.D M ≠ e + 2 := fun q => by
      rw [q] at m1 m2
      exact B.Γ.simple M (l + 1) (by omega) (by omega) (Prod.ext (by omega) (by omega))
    have tip : B.Γ.D (M + 1) ≠ B.Γ.D M → B.Γ.D M ≠ e ∧ B.Γ.D M ≠ e - 1 := fun q => by
      have f := F.ends_ M (by omega) (by omega) q
      refine ⟨fun z => f l ln.le (by unfold Walk.fin; rw [z]; exact he), fun z => f (l + 1) (by omega) ?_⟩
      unfold Walk.fin
      rw [z]
      refine Prod.ext ?_ ?_
      · change _ = (B.Γ.p (M + 1)).1 + ux (e - 1); omega
      · change _ = (B.Γ.p (M + 1)).2 + uy (e - 1); omega
    have dM : B.Γ.D M = e + 1 := by
      by_cases q : B.Γ.D (M + 1) = B.Γ.D M
      · omega
      · have := tip q; omega
    rw [dM] at m1 m2
    have hp : B.Γ.p (l + 1) = B.Γ.p M + u e := by
      refine Prod.ext ?_ ?_
      · change _ = (B.Γ.p M).1 + ux e; omega
      · change _ = (B.Γ.p M).2 + uy e; omega
    rcases Nat.lt_or_ge (l + 1) B.n with h | h
    · rcases B.right l ol h with q | q
      · refine ih M (l + 1) e (by omega) (by omega) (by omega) h hp (by omega) (fun aM => ?_) (by omega)
        obtain ⟨K, rfl⟩ : ∃ K, M = K + 1 := ⟨M - 1, by omega⟩
        have := turn4 F (k := K) (by omega) (by omega)
        rw [Nat.add_sub_cancel]
        omega
      · obtain ⟨k1, k2⟩ := B.Γ.pt h
        rw [show B.Γ.D (l + 1) = e - 3 by omega] at k1 k2
        have d1 := ux_add_three (e - 3)
        have d2 := uy_add_three (e - 3)
        rw [sub_add_cancel] at d1 d2
        have p1 : (B.Γ.p (l + 1)).1 = (B.Γ.p M).1 + ux e := congrArg Prod.fst hp
        have p2 : (B.Γ.p (l + 1)).2 = (B.Γ.p M).2 + uy e := congrArg Prod.snd hp
        exact B.Γ.simple M (l + 1 + 1) (by omega) (by omega) (Prod.ext (by omega) (by omega))
    · have ln1 : l + 1 = B.n := by omega
      have gl := B.last l ln1
      have ta := B.target M (by omega)
      rw [show B.Γ.p B.n = B.Γ.p (l + 1) from congrArg B.Γ.p ln1.symm, hp] at ta
      unfold advance at ta
      change adv B.g (B.Γ.p M).1 (B.Γ.p M).2 < adv B.g ((B.Γ.p M).1 + ux e) ((B.Γ.p M).2 + uy e) at ta
      rw [adv_add, show e = B.g + 2 by omega, (adv_two _).1] at ta
      omega

/-- what a right chord says about the directions at its second end -/
theorem chord_numbers {m l : ℕ} {e : ℤ} (am : B.a ≤ m) (ml : m + 1 < l) (ln : l < B.n) (he : B.Γ.p l = B.Γ.p m + u e) (e1 : B.Γ.D (m - 1) - 3 < e) (e2 : e < B.Γ.D m) :
    1 ≤ e - B.Γ.D (l - 1) ∧ e - B.Γ.D (l - 1) ≤ 5 ∧ -2 ≤ B.Γ.D l - e ∧ B.Γ.D l - e ≤ 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
  have ap := B.a_pos
  have tu := B.Γ.turn (m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega] at tu
  obtain ⟨κ, k1, ⟨k2, k3⟩, k⟩ := hit_numbers (P := B.Γ) (g := B.g) (B.Γ.take m (by omega)) (i := m) (j := j) (by omega) le_rfl (by omega) ln.le B.base B.target' (fun _ _ => rfl) (fun _ _ => rfl)
    (fun k a b => by omega) (fun k a => B.base k (by omega)) (fun k a => B.target' k (by omega)) (e := e) he
  change -2 ≤ e + κ - B.Γ.D (m - 1) at k2
  change e + κ - B.Γ.D (m - 1) ≤ 2 at k3
  obtain rfl : κ = 0 := by omega
  rw [if_neg (lt_irrefl m)] at k
  obtain ⟨-, c2, c3⟩ := k (by omega)
  have c2 := c2 (by omega)
  have c3 := c3 ln
  rw [Nat.add_sub_cancel]
  omega

/-- **Lemma S: a right chord that ends at the front or behind it ends at the front, and there is a left corner** -/
theorem strand (F : B.Fine) (low : B.Low) {m l : ℕ} {e : ℤ} (am : B.a ≤ m) (ml : m + 1 < l) (ol : B.o ≤ l) (ln : l < B.n) (he : B.Γ.p l = B.Γ.p m + u e)
    (e1 : B.Γ.D (m - 1) - 3 < e) (e2 : e < B.Γ.D m) : l = B.o ∧ B.Γ.D (B.o - 1) < B.Γ.D B.o := by
  by_contra no
  obtain ⟨n1, -, n3, -⟩ := chord_numbers am ml ln he e1 e2
  have ap := B.a_pos
  obtain ⟨L, rfl⟩ : ∃ L, l = L + 1 := ⟨l - 1, by omega⟩
  rw [Nat.add_sub_cancel] at n1
  have dl : B.Γ.D (L + 1) ≤ B.Γ.D L := by
    rcases ol.lt_or_eq with h | h
    · rcases B.right L (by omega) ln with q | q <;> omega
    · by_contra q
      refine no ⟨h.symm, ?_⟩
      rw [h, Nat.add_sub_cancel]; omega
  have e3 : B.Γ.D (L + 1) = e - 2 ∨ B.Γ.D (L + 1) = e - 1 := by omega
  rcases e3 with e3 | e3
  · exact parallel F low (m - B.a) m (L + 1) e (by omega) ml ol ln he e2 (fun _ => by omega) e3
  have e4 : B.Γ.D L = e - 1 := by omega
  obtain ⟨l1, l2⟩ := B.Γ.pt (i := L) (by omega)
  rw [e4] at l1 l2
  have h1 : (B.Γ.p (L + 1)).1 = (B.Γ.p m).1 + ux e := congrArg Prod.fst he
  have h2 : (B.Γ.p (L + 1)).2 = (B.Γ.p m).2 + uy e := congrArg Prod.snd he
  obtain ⟨b1, b2⟩ := u_sum (e + 1)
  rw [show e + 1 - 2 = e - 1 by ring, show e + 1 - 1 = e by ring] at b1 b2
  have hL : B.Γ.p L = B.Γ.p m + u (e + 1) := by
    refine Prod.ext ?_ ?_
    · change _ = (B.Γ.p m).1 + ux (e + 1); omega
    · change _ = (B.Γ.p m).2 + uy (e + 1); omega
  have n5 : B.Γ.D m ≠ e + 1 := fun q => by
    have s := B.Γ.step m (by omega)
    rw [q, ← hL] at s
    have : m + 1 = L := by
      by_contra z
      exact B.Γ.simple (m + 1) L (by omega) (by omega) s
    have := turn4 F (k := m) am (by omega)
    subst L
    omega
  rcases am.eq_or_lt with h | h
  · have := g_le ol ln
    unfold Low at low
    rw [h] at low
    omega
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at e1
  have t := turn4 F (k := M) (by omega) (by omega)
  have dM : B.Γ.D M = e + 2 := by
    by_cases q : B.Γ.D (M + 1) = B.Γ.D M
    · omega
    · have f := F.ends_ M (by omega) (by omega) q
      have f1 : B.Γ.D M ≠ e := fun z => f (L + 1) ln.le (by unfold Walk.fin; rw [z]; exact he)
      have f2 : B.Γ.D M ≠ e + 1 := fun z => f L (by omega) (by unfold Walk.fin; rw [z]; exact hL)
      omega
  obtain ⟨m1, m2⟩ := B.Γ.pt (i := M) (by omega)
  rw [dM] at m1 m2
  have c1 := ux_add_three (e - 1)
  have c2 := uy_add_three (e - 1)
  rw [show e - 1 + 3 = e + 2 by ring] at c1 c2
  refine parallel F low (M - B.a) M (L + 1) (e + 1) (by omega) (by omega) ol ln (Prod.ext ?_ ?_) (by omega) (fun aM => ?_) (by omega)
  · change _ = (B.Γ.p M).1 + ux (e + 1); omega
  · change _ = (B.Γ.p M).2 + uy (e + 1); omega
  · obtain ⟨K, rfl⟩ : ∃ K, M = K + 1 := ⟨M - 1, by omega⟩
    have := turn4 F (k := K) (by omega) (by omega)
    rw [Nat.add_sub_cancel]
    omega

end Board

variable {B t : Board} {o' σ y : ℕ} {Dead : ℤ × ℤ → Prop}

/-- a renewal keeps the premise -/
theorem Bk.NewPath.low (h : Bk.NewPath B t o' σ Dead y) (low : B.Low) : t.Low := by
  unfold Board.Low at low ⊢
  have a := h.full.a_lt
  rw [h.g, h.renew.a, h.full.same_D _ a]
  exact low

/-- the second end of a right chord is not a node of the new plan** -/
theorem Bk.NewPath.no_later (h : Bk.NewPath B t o' σ Dead y) (F : t.Fine) (low : B.Low) {m l : ℕ} {e : ℤ} (am : t.a ≤ m) (ml : m + 1 < l) (yl : y < l) (ln : l < t.n)
    (he : t.Γ.p l = t.Γ.p m + u e) (e1 : t.Γ.D (m - 1) - 3 < e) (e2 : e < t.Γ.D m) : False := by
  have R := h.renew
  obtain ⟨q1, q2⟩ := Board.strand F (h.low low) am ml (by have := R.o_le; omega) ln he e1 e2
  rcases h.start with ⟨s, -⟩ | ⟨s, s1, s2⟩
  · omega
  · rw [s, Nat.add_sub_cancel, s2] at q2
    exact lt_irrefl _ q2

end KagomeFront
#print axioms KagomeFront.Board.strand
#print axioms KagomeFront.Bk.NewPath.no_later
