/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Moves

/-! # Lemma 7.4: what the replacements keep

`Lost`: the dead nodes after the loss at the front, and the ends of the older lines at the corners of the chain.  `Reach q`: the dead node `q` is joined to the front by dead nodes that do not lie on the chain;
a dead node that is not reached lies behind a cut line of the chain (the shield).  `Full`: a plan `w` with no reached node and no end of an older line at a left corner; `reach_right`: all reached nodes lie on
the right side of the plan.  This is the invariant of Section 7 for the new lost cell.  `Full.shift`, `Full.push`: the operation keeps it. -/

namespace KagomeFront

/-- the end of the older line at the corner `p (k+1)` of the chain; at a right corner this is the tip -/
def Walk.fin {n : ℕ} (P : Walk n) (k : ℕ) : ℤ × ℤ := P.p (k + 1) + u (P.D k)

/-- what is known of the chain and of the dead nodes -/
structure Lost {n : ℕ} (P : Walk n) (g : ℤ) (a o : ℕ) (Dead : ℤ × ℤ → Prop) : Prop extends Chain P g a o where
  /-- the end of an older line is not a node of the chain -/
  ends_ : ∀ k, a ≤ k → k + 1 ≤ o → P.D (k + 1) ≠ P.D k → ∀ i, i ≤ o → P.p i ≠ P.fin k
  /-- and the ends are different -/
  ends_ne : ∀ k k', a ≤ k → k < k' → k' + 1 ≤ o → P.D (k + 1) ≠ P.D k → P.D (k' + 1) ≠ P.D k' → P.fin k ≠ P.fin k'
  /-- rays between two right corners have at least two edges -/
  two : ∀ k, a ≤ k → k + 2 ≤ o → P.D (k + 1) = P.D k - 1 → P.D (k + 2) ≠ P.D (k + 1) - 1
  low : ∀ q, Dead q → advance g (P.p 0) ≤ advance g q
  high : ∀ q, Dead q → advance g q + 2 ≤ advance g (P.p n)
  /-- the end of the lost edge is dead, and its neighbour on the left -/
  one : Dead (P.p o + u (P.D o))
  left_ : Dead (P.p o + u (P.D o + 1))

/-- dead nodes that are joined to the front without crossing the chain -/
inductive Reach {n : ℕ} (P : Walk n) (o : ℕ) (Dead : ℤ × ℤ → Prop) : ℤ × ℤ → Prop
  | first (e : ℤ) : Dead (P.p o + u e) → Reach P o Dead (P.p o + u e)
  | next (q : ℤ × ℤ) (e : ℤ) : Reach P o Dead q → (∀ i, i ≤ o → P.p i ≠ q) → Dead (q + u e) → Reach P o Dead (q + u e)

/-- a plan that keeps the invariant -/
structure Full {n : ℕ} (P : Walk n) (g : ℤ) (a o : ℕ) (Dead : ℤ × ℤ → Prop) (σ : ℕ) {m : ℕ} (w : Walk m) (y : ℕ) : Prop extends St P g a o σ w y where
  alive : ∀ j, y < j → j ≤ m → ¬ Reach P o Dead (w.p j)
  /-- a plan that starts at the front itself has the dead neighbours of the front on its right side -/
  rim : y = o → ∀ e, Dead (P.p o + u e) → (∃ i, i ≤ o ∧ P.p i = P.p o + u e) ∨ ∃ e', u e' = u e ∧ -2 ≤ e' - P.D (o - 1) ∧ e' - P.D (o - 1) ≤ 2 ∧ e' < w.D o
  /-- the ends of older lines at left corners are not met -/
  stub : ∀ k, a ≤ k → k + 1 ≤ o → P.D k < P.D (k + 1) → ∀ j, y < j → j ≤ m → w.p j ≠ P.fin k
  /-- nor the tip of the corner where the plan starts, if it does not go straight on -/
  own : P.D (y - 1) < w.D y → P.D y = P.D (y - 1) - 1 → ∀ j, y < j → j ≤ m → w.p j ≠ P.fin (y - 1)

variable {n a o σ m y : ℕ} {P : Walk n} {g : ℤ} {w : Walk m} {Dead : ℤ × ℤ → Prop}

/-- one edge to the right -/
theorem OnRight.edge (C : Chain P g a o) (S : St P g a o σ w y) {k : ℕ} {e : ℤ} (hk : 1 ≤ k) (hky : k ≤ y) (t : -2 ≤ e - P.D (k - 1) ∧ e - P.D (k - 1) ≤ 2) (r : e < w.D k)
    (off : ∀ j, j ≤ m → w.p j ≠ P.p k + u e) (low : advance g (P.p 0) ≤ advance g (P.p k + u e)) (high : advance g (P.p k + u e) ≤ advance g (P.p n)) : OnRight w g k (P.p k + u e) := by
  have ho := C.o_lt; have hy := S.y_le; have hm := S.lt
  have new : ∀ i, i ≤ k → (P.take k (by omega)).p i ≠ P.p k + u e := fun i hi => by
    change P.p i ≠ _; rw [← S.same_p i (by omega)]; exact off i (by omega)
  have tt : ∀ i, i + 1 = k → -2 ≤ e - (P.take k (by omega)).D i ∧ e - (P.take k (by omega)).D i ≤ 2 := fun i hi => by
    change -2 ≤ e - P.D i ∧ e - P.D i ≤ 2; rw [show i = k - 1 by omega]; exact t
  have pe : ∀ i, i ≤ k → ((P.take k (by omega)).grow (P.p k + u e) e rfl new tt).p i = P.p i := fun i hi => Walk.grow_p _ _ _ _ _ _ hi
  have pn : ((P.take k (by omega)).grow (P.p k + u e) e rfl new tt).p (k + 1) = P.p k + u e := Walk.grow_end _ _ _ _ _ _
  have De : ∀ i, i < k → ((P.take k (by omega)).grow (P.p k + u e) e rfl new tt).D i = P.D i := fun i hi => Walk.grow_D _ _ _ _ _ _ hi
  have Dn : ((P.take k (by omega)).grow (P.p k + u e) e rfl new tt).D k = e := Walk.grow_last _ _ _ _ _ _
  refine ⟨k + 1, (P.take k (by omega)).grow (P.p k + u e) e rfl new tt, ⟨by omega, fun i hi => ?_, fun i hi => ?_, ?_, pn, fun i i1 i2 j hj => ?_, fun i hi => ?_, fun i hi => ?_⟩⟩
  · rw [pe i hi]; exact (S.same_p i (by omega)).symm
  · rw [De i hi]; exact (S.same_D i (by omega)).symm
  · rw [Dn]; exact r
  · rw [show i = k + 1 by omega, pn]; exact off j hj
  · rw [S.p0 C]
    rcases Nat.lt_or_ge k i with h | h
    · rw [show i = k + 1 by omega, pn]; exact low
    · rw [pe i h]; exact C.base i (by omega)
  · rw [S.goal]
    rcases Nat.lt_or_ge k i with h | h
    · rw [show i = k + 1 by omega, pn]; exact high
    · rw [pe i h]; exact C.target i (by omega)

namespace Full

variable (L : Lost P g a o Dead) (F : Full P g a o Dead σ w y)
include L F

theorem fin_bounds {k : ℕ} (h1 : a ≤ k) (h2 : k + 1 ≤ o) : advance g (P.p 0) ≤ advance g (P.fin k) ∧ advance g (P.fin k) + 7 ≤ advance g (P.p n) := by
  have b := L.deep (k + 1) (by omega) (by have := L.o_lt; omega)
  have f := L.far (k + 1) h2
  have x1 := adv_ge g (P.D k); have x2 := adv_le_one g (P.D k)
  unfold Walk.fin; rw [advance_u]; constructor <;> omega

/-- **All reached dead nodes lie on the right side of the plan.** -/
theorem reach_right {q : ℤ × ℤ} (h : Reach P o Dead q) : (∃ i, i ≤ o ∧ P.p i = q) ∨ OnRight w g y q := by
  have C := L.toChain; have S := F.toSt
  have hy := S.y_le; have ha := S.a_lt
  have offN : ∀ q, Reach P o Dead q → (¬ ∃ i, i ≤ o ∧ P.p i = q) → ∀ j, j ≤ m → w.p j ≠ q := by
    intro q hq hc j hj e
    rcases Nat.lt_or_ge y j with h | h
    · exact F.alive j h hj (e ▸ hq)
    · exact hc ⟨j, by omega, by rw [← S.same_p j h]; exact e⟩
  induction h with
  | first e hd =>
    by_cases hc : ∃ i, i ≤ o ∧ P.p i = P.p o + u e
    · exact Or.inl hc
    · right
      have off := offN _ (Reach.first e hd) hc
      have lo := L.low _ hd; have hi := L.high _ hd
      rcases Nat.lt_or_ge y o with h | h
      · exact (S.young C h le_rfl).next S.lt.le e off (by rw [S.p0 C]; exact lo) (by rw [S.goal]; omega)
      · obtain rfl : y = o := by omega
        rcases F.rim rfl e hd with r | ⟨e', r1, r2, r3, r4⟩
        · exact absurd r hc
        · rw [← r1] at off lo hi ⊢
          exact OnRight.edge C S (by omega) le_rfl ⟨r2, r3⟩ r4 off lo (by omega)
  | next q e hq hc hd ih =>
    by_cases hc' : ∃ i, i ≤ o ∧ P.p i = q + u e
    · exact Or.inl hc'
    · right
      have off := offN _ (Reach.next q e hq hc hd) hc'
      have lo := L.low _ hd; have hi := L.high _ hd
      rcases ih with ⟨i, i1, i2⟩ | r
      · exact absurd i2 (hc i i1)
      · exact r.next S.lt.le e off (by rw [S.p0 C]; exact lo) (by rw [S.goal]; omega)

theorem reach_dead {q : ℤ × ℤ} (h : Reach P o Dead q) : Dead q := by cases h <;> assumption

/-- **No reached node lies beside the plan on its left**, unless it is a node of the chain -/
theorem beside_alive {ε : ℤ} {j : ℕ} (h1 : y ≤ j) (h2 : j < m) (lo : ∀ h : j + 1 < m, w.D (j + 1) + 1 ≤ ε) (hi : ε ≤ w.D j + 2) (hc : ∀ i, i ≤ o → P.p i ≠ w.p (j + 1) + u ε) :
    ¬ Reach P o Dead (w.p (j + 1) + u ε) := by
  intro h
  have C := L.toChain; have S := F.toSt
  rcases Nat.lt_or_ge (j + 1) m with hj | hj
  · rcases F.reach_right L h with ⟨i, i1, i2⟩ | r
    · exact hc i i1 i2
    · exact r.barrier (by have := S.a_lt; omega) (S.base C) (S.target C) h1 hj rfl (lo hj) hi
  · have := L.high _ (reach_dead L F h)
    rw [advance_u, show j + 1 = m by omega, S.goal] at this
    have := adv_ge g ε
    omega

/-- the end of an older line on the right side: at a left corner, at a corner behind `y`, or at `y` itself -/
theorem fin_right {k : ℕ} (h1 : a ≤ k) (h2 : k + 1 ≤ o) (hc : P.D (k + 1) ≠ P.D k) (hr : P.D k < w.D (k + 1) ∨ y < k + 1) (off : ∀ j, y < j → j ≤ m → w.p j ≠ P.fin k) :
    ∃ y₀, 1 ≤ y₀ ∧ y₀ ≤ y ∧ OnRight w g y₀ (P.fin k) := by
  have C := L.toChain; have S := F.toSt
  have hy := S.y_le; have ha := S.a_lt; have ho := C.o_lt
  obtain ⟨b1, b2⟩ := F.fin_bounds L h1 h2
  have off' : ∀ j, j ≤ m → w.p j ≠ P.fin k := by
    intro j hj
    rcases Nat.lt_or_ge y j with h | h
    · exact off j h hj
    · rw [S.same_p j h]; exact L.ends_ k h1 h2 hc j (by omega)
  rcases Nat.lt_or_ge y (k + 1) with h | h
  · exact ⟨y, by omega, le_rfl, (S.young C h h2).next S.lt.le (P.D k) off' (by rw [S.p0 C]; exact b1) (by rw [S.goal]; unfold Walk.fin at b2; omega)⟩
  · exact ⟨k + 1, by omega, h, OnRight.edge C S (by omega) h (by rw [Nat.add_sub_cancel]; omega) (by omega) off' b1 (by unfold Walk.fin at b2; omega)⟩

/-- such an end does not lie beside the plan on its left -/
theorem fin_beside {k j : ℕ} {ε : ℤ} (h1 : a ≤ k) (h2 : k + 1 ≤ o) (hc : P.D (k + 1) ≠ P.D k) (hr : P.D k < w.D (k + 1) ∨ y < k + 1) (off : ∀ j, y < j → j ≤ m → w.p j ≠ P.fin k)
    (j1 : y ≤ j) (j2 : j < m) (lo : ∀ h : j + 1 < m, w.D (j + 1) + 1 ≤ ε) (hi : ε ≤ w.D j + 2) : P.fin k ≠ w.p (j + 1) + u ε := by
  intro e
  have C := L.toChain; have S := F.toSt
  rcases Nat.lt_or_ge (j + 1) m with hj | hj
  · obtain ⟨y₀, y1, y2, r⟩ := F.fin_right L h1 h2 hc hr off
    exact r.barrier y1 (S.base C) (S.target C) (by omega) hj e (lo hj) hi
  · obtain ⟨b1, b2⟩ := F.fin_bounds L h1 h2
    rw [e, advance_u, show j + 1 = m by omega, S.goal] at b2
    have := adv_ge g ε
    omega

/-- left corners: the direction in which the plan or the chain leaves is larger -/
theorem stub_dir {k : ℕ} (h : k + 1 ≤ o) (hs : P.D k < P.D (k + 1)) : P.D k < w.D (k + 1) ∨ y < k + 1 := by
  rcases Nat.lt_trichotomy (k + 1) y with h' | h' | h'
  · left; rw [F.same_D _ h']; exact hs
  · left; rw [h'] at hs ⊢; exact lt_trans hs F.left
  · right; exact h'

theorem stub_beside {k j : ℕ} {ε : ℤ} (h1 : a ≤ k) (h2 : k + 1 ≤ o) (hs : P.D k < P.D (k + 1)) (j1 : y ≤ j) (j2 : j < m) (lo : ∀ h : j + 1 < m, w.D (j + 1) + 1 ≤ ε) (hi : ε ≤ w.D j + 2) :
    P.fin k ≠ w.p (j + 1) + u ε :=
  F.fin_beside L h1 h2 (by omega) (F.stub_dir L h2 hs) (F.stub k h1 h2 hs) j1 j2 lo hi

/-- **The operation keeps the invariant.**  `later`: behind the corner `j₁` the plan does not meet the tip of the corner at which the new plan starts. -/
theorem shift_start {t₀ j₁ : ℕ} {d : ℤ} (R : Ray g w y t₀ j₁ d) (hit : ∃ r, t₀ ≤ r ∧ r < j₁ ∧ ∃ k, k ≤ o ∧ P.p k = w.p (r + 1) + u (d + 2))
    (later : ∀ y' i, a < y' → y' < y → t₀ ≤ i → i < j₁ → P.p y' = w.p (i + 1) + u (d + 2) → P.D y' = P.D (y' - 1) - 1 → ∀ t, j₁ ≤ t → t ≤ m → w.p t ≠ P.fin (y' - 1)) :
    ∃ i y', t₀ ≤ i ∧ i < j₁ ∧ i + 1 < m ∧ y' < y ∧ ∃ w' : Walk (y' + (m - i)), Full P g a o Dead σ w' y' ∧ P.D (y' - 1) < w'.D y' ∧
      (∀ r, r < m - i → w'.D (y' + r) = if i + r + 1 < j₁ then d else if i + r + 1 = j₁ then (if j₁ < m then d - 1 else g) else w.D (i + r)) := by
  have C := L.toChain; have S := F.toSt
  obtain ⟨i, y', i1, i2, i3, y1, ey, imax, w', S', p', D', st⟩ := R.shift C S hit
  have hs := R.start; have hj := R.le; have hy := S.y_le
  have st' : P.D (y' - 1) < w'.D y' := by
    rcases st with h | ⟨h1, h2, h3, h4, -⟩
    · exact h
    · exfalso
      have a1 := S'.a_lt
      refine later y' i a1 y1 i1 i2 ey h3 j₁ le_rfl h2.le ?_
      unfold Walk.fin; rw [show y' - 1 + 1 = y' by omega]; exact h4
  have lo : ∀ r, i ≤ r → r < j₁ → ∀ h : r + 1 < m, w.D (r + 1) + 1 ≤ d + 2 := fun r r1 r2 h => by rcases R.next (by omega) r2 h with e | e <;> omega
  have hi : ∀ r, i ≤ r → r < j₁ → d + 2 ≤ w.D r + 2 := fun r r1 r2 => by rcases R.at_ (by omega) r2 with e | e <;> omega
  -- the nodes of the new plan
  have cases : ∀ j, y' < j → j ≤ y' + (m - i) → (∃ r, i < r ∧ r < j₁ ∧ j = y' + (r - i) ∧ w'.p j = w.p (r + 1) + u (d + 2)) ∨ (∃ t, j₁ ≤ t ∧ y < t ∧ t ≤ m ∧ w'.p j = w.p t) ∨ w'.p j = w.p m + u (g + 1) := by
    intro j h1 h2
    obtain ⟨r, rfl⟩ : ∃ r, j = y' + r := ⟨j - y', by omega⟩
    rw [p' r (by omega)]
    split_ifs with c1 c2
    · exact Or.inl ⟨i + r, by omega, c1, by omega, rfl⟩
    · exact Or.inr (Or.inl ⟨i + r, by omega, by omega, by omega, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  have top1 : advance g (w.p m + u (g + 1)) = advance g (P.p n) := by rw [advance_u, (adv_two g).2, S.goal]; ring
  refine ⟨i, y', i1, i2, i3, y1, w', ⟨S', ?_, fun h => by omega, ?_, ?_⟩, st', D'⟩
  · intro j h1 h2
    rcases cases j h1 h2 with ⟨r, r1, r2, -, e⟩ | ⟨t, t0, t1, t2, e⟩ | e <;> rw [e]
    · exact F.beside_alive L (by omega) (by omega) (lo r r1.le r2) (hi r r1.le r2) (imax r r1 r2)
    · exact F.alive t t1 t2
    · intro h; have := L.high _ (reach_dead L F h); omega
  · intro k k1 k2 k3 j h1 h2
    rcases cases j h1 h2 with ⟨r, r1, r2, -, e⟩ | ⟨t, t0, t1, t2, e⟩ | e <;> rw [e]
    · exact (F.stub_beside L k1 k2 k3 (by omega) (by omega) (lo r r1.le r2) (hi r r1.le r2)).symm
    · exact F.stub k k1 k2 k3 t t1 t2
    · intro h; have := (F.fin_bounds L k1 k2).2; rw [← h] at this; omega
  · intro h3 h4 j h1 h2
    have a1 := S'.a_lt
    rcases cases j h1 h2 with ⟨r, r1, r2, r3, e⟩ | ⟨t, t0, t1, t2, e⟩ | e
    · -- on the first ray
      intro h
      obtain ⟨s, rfl⟩ : ∃ s, r = i + s := ⟨r - i, by omega⟩
      rw [show i + s - i = s by omega] at r3
      subst r3
      have D0 : ∀ v, v < s → w'.D (y' + v) = d := fun v hv => by rw [D' v (by omega), if_pos (by omega)]
      obtain ⟨q1, q2⟩ := w'.ray_adv (g := d) y' s (by omega) (fun v v1 v2 => by have := D0 (v - y') (by omega); rwa [show y' + (v - y') = v by omega] at this)
      have t := w'.turn (y' - 1) (by omega)
      rw [show y' - 1 + 1 = y' by omega, S'.same_D (y' - 1) (by omega)] at t
      have d0 := D0 0 (by omega)
      rw [Nat.add_zero] at d0
      rw [d0] at t h3
      rw [h, S'.same_p y' le_rfl] at q1 q2
      unfold Walk.fin at q1 q2
      rw [show y' - 1 + 1 = y' by omega, advance_u] at q1 q2
      rcases (by omega : P.D (y' - 1) = d - 1 ∨ P.D (y' - 1) = d - 2) with c | c <;> rw [c] at q1 q2
      · rw [adv_u_self (d - 1) (d - 1) rfl] at q2; omega
      · have : adv d (ux (d - 2)) (uy (d - 2)) = 0 := by
          rcases adv_cases d (ux (d - 2)) (uy (d - 2)) with k | k | k | k | k | k <;> rcases u_cases (d - 2) with h | h | h | h | h | h <;> omega
        omega
    · rw [e]; exact later y' i a1 y1 i1 i2 ey h4 t t0 t2
    · rw [e]; intro h; have := (F.fin_bounds L (show a ≤ y' - 1 by omega) (by omega)).2; rw [← h] at this; omega

/-- the same with a stronger hypothesis: no tip at all behind `j₁` -/
theorem shift {t₀ j₁ : ℕ} {d : ℤ} (R : Ray g w y t₀ j₁ d) (hit : ∃ r, t₀ ≤ r ∧ r < j₁ ∧ ∃ k, k ≤ o ∧ P.p k = w.p (r + 1) + u (d + 2))
    (later : ∀ t, j₁ ≤ t → t ≤ m → ∀ k, a ≤ k → k + 1 ≤ o → P.D (k + 1) = P.D k - 1 → w.p t ≠ P.fin k) :
    ∃ i y', t₀ ≤ i ∧ i < j₁ ∧ i + 1 < m ∧ y' < y ∧ ∃ w' : Walk (y' + (m - i)), Full P g a o Dead σ w' y' ∧ P.D (y' - 1) < w'.D y' ∧
      (∀ r, r < m - i → w'.D (y' + r) = if i + r + 1 < j₁ then d else if i + r + 1 = j₁ then (if j₁ < m then d - 1 else g) else w.D (i + r)) :=
  F.shift_start L R hit fun y' _ h1 h2 _ _ _ h3 t t1 t2 => later t t1 t2 (y' - 1) (by omega) (by have := F.y_le; omega) (by rw [show y' - 1 + 1 = y' by omega]; exact h3)

end Full

end KagomeFront
