/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LeftPlan
import KagomeFront.LegalStuck

/-! # The procedure of Lemmas 7.3, 7.4 with the old right side among the reached nodes

  `Lf.Reach`: a node is reached if it is joined to the front by dead nodes, as before, **or if it lies on the right side of the old path**.
`Lf.Full`: a plan without reached nodes.  `reach_right`: reached nodes lie on the right side of the plan; so no step of the procedure, which moves rays to the LEFT, can put a node of the plan on a reached node (`beside_alive`, `top_alive`).  The other proofs are the old ones. -/

namespace KagomeFront.Lf

open Cost

/-- the reached nodes: the dead nodes joined to the front, and the right side of the old path `P` -/
inductive Reach {n : ℕ} (P : Walk n) (g : ℤ) (a o : ℕ) (Dead : ℤ × ℤ → Prop) : ℤ × ℤ → Prop
  | first (e : ℤ) : Dead (P.p o + u e) → Reach P g a o Dead (P.p o + u e)
  | next (q : ℤ × ℤ) (e : ℤ) : Reach P g a o Dead q → (∀ i, i ≤ o → P.p i ≠ q) → Dead (q + u e) → Reach P g a o Dead (q + u e)
  | side (z : ℕ) (q : ℤ × ℤ) : a ≤ z → z ≤ o → OnRight P g z q → Reach P g a o Dead q

/-- a plan without reached nodes (`KagomeFront.Full` with the larger `Reach`) -/
structure Full {n : ℕ} (P : Walk n) (g : ℤ) (a o : ℕ) (Dead : ℤ × ℤ → Prop) (σ : ℕ) {m : ℕ} (w : Walk m) (y : ℕ) : Prop extends St P g a o σ w y where
  alive : ∀ j, y < j → j ≤ m → ¬ Reach P g a o Dead (w.p j)
  rim : y = o → ∀ e, Dead (P.p o + u e) → (∃ i, i ≤ o ∧ P.p i = P.p o + u e) ∨ ∃ e', u e' = u e ∧ -2 ≤ e' - P.D (o - 1) ∧ e' - P.D (o - 1) ≤ 2 ∧ e' < w.D o
  stub : ∀ k, a ≤ k → k + 1 ≤ o → P.D k < P.D (k + 1) → ∀ j, y < j → j ≤ m → w.p j ≠ P.fin k
  own : P.D (y - 1) < w.D y → P.D y = P.D (y - 1) - 1 → ∀ j, y < j → j ≤ m → w.p j ≠ P.fin (y - 1)

variable {n a o σ m y : ℕ} {P : Walk n} {g : ℤ} {w : Walk m} {Dead : ℤ × ℤ → Prop}

theorem Reach.split {q : ℤ × ℤ} (h : Reach P g a o Dead q) : Dead q ∨ ∃ z, a ≤ z ∧ z ≤ o ∧ OnRight P g z q := by
  cases h with
  | first e h => exact Or.inl h
  | next q e h1 h2 h3 => exact Or.inl h3
  | side z _ h1 h2 h => exact Or.inr ⟨z, h1, h2, h⟩

theorem Reach.of {q : ℤ × ℤ} (h : KagomeFront.Reach P o Dead q) : Reach P g a o Dead q := by
  induction h with
  | first e h => exact Reach.first e h
  | next q e _ h2 h3 ih => exact Reach.next q e ih h2 h3

theorem Full.old (F : Full P g a o Dead σ w y) : KagomeFront.Full P g a o Dead σ w y :=
  { toSt := F.toSt, alive := fun j j1 j2 h => F.alive j j1 j2 (Reach.of h), rim := F.rim, stub := F.stub, own := F.own }

theorem Full.up (F : KagomeFront.Full P g a o Dead σ w y) (h : ∀ j, y < j → j ≤ m → ¬ Reach P g a o Dead (w.p j)) : Full P g a o Dead σ w y :=
  { toSt := F.toSt, alive := h, rim := F.rim, stub := F.stub, own := F.own }

namespace Full

variable (L : Lost P g a o Dead) (F : Full P g a o Dead σ w y)
include L F

theorem fin_bounds {k : ℕ} (h1 : a ≤ k) (h2 : k + 1 ≤ o) : advance g (P.p 0) ≤ advance g (P.fin k) ∧ advance g (P.fin k) + 7 ≤ advance g (P.p n) := by
  have b := L.deep (k + 1) (by omega) (by have := L.o_lt; omega)
  have f := L.far (k + 1) h2
  have x1 := adv_ge g (P.D k); have x2 := adv_le_one g (P.D k)
  unfold Walk.fin; rw [advance_u]; constructor <;> omega

/-- **All reached nodes lie on the right side of the plan**: the dead ones, and the whole old right side. -/
theorem reach_right {q : ℤ × ℤ} (h : Reach P g a o Dead q) : (∃ i, i ≤ o ∧ P.p i = q) ∨ ∃ z, 1 ≤ z ∧ z ≤ y ∧ OnRight w g z q := by
  have C := L.toChain; have S := F.toSt
  have hy := S.y_le; have ha := S.a_lt; have hon := C.o_lt; have a0 := C.a_pos
  have offN : ∀ q, Reach P g a o Dead q → (¬ ∃ i, i ≤ o ∧ P.p i = q) → ∀ j, j ≤ m → w.p j ≠ q := by
    intro q hq hc j hj e
    rcases Nat.lt_or_ge y j with h | h
    · exact F.alive j h hj (e ▸ hq)
    · exact hc ⟨j, by omega, by rw [← S.same_p j h]; exact e⟩
  induction h with
  | first e hd =>
    by_cases hc : ∃ i, i ≤ o ∧ P.p i = P.p o + u e
    · exact Or.inl hc
    · refine Or.inr ⟨y, by omega, le_rfl, ?_⟩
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
    · have off := offN _ (Reach.next q e hq hc hd) hc'
      have lo := L.low _ hd; have hi := L.high _ hd
      rcases ih with ⟨i, i1, i2⟩ | ⟨z, z1, z2, r⟩
      · exact absurd i2 (hc i i1)
      · exact Or.inr ⟨z, z1, z2, r.next (z2.trans S.lt.le) e off (by rw [S.p0 C]; exact lo) (by rw [S.goal]; omega)⟩
  | side z q z1 z2 h =>
    right
    obtain ⟨M, W, Fl⟩ := h
    have off : ∀ i, z < i → i ≤ M → ∀ j, j ≤ m → w.p j ≠ W.p i := fun i i1 i2 => offN _ (Reach.side z _ z1 z2 (Fl.take i1 i2)) (by rintro ⟨k, k1, k2⟩; exact Fl.off i i1 i2 k (by omega) k2)
    have lo : ∀ i, i ≤ M → advance g (w.p 0) ≤ advance g (W.p i) := fun i hi => by rw [S.p0 C]; exact Fl.low i hi
    have hi : ∀ i, i ≤ M → advance g (W.p i) ≤ advance g (w.p m) := fun i hi => by rw [S.goal]; exact Fl.high i hi
    have lt := Fl.lt
    have key : ∀ i, z + 1 ≤ i → i ≤ M → ∃ z', 1 ≤ z' ∧ z' ≤ y ∧ OnRight w g z' (W.p i) := by
      intro i i1
      induction i, i1 using Nat.le_induction with
      | base =>
        intro i2
        have st := W.step z (by omega)
        rw [Fl.same_p z le_rfl] at st
        have t1 := W.turn (z - 1) (by omega)
        rw [show z - 1 + 1 = z by omega, Fl.same_D (z - 1) (by omega)] at t1
        have rt := Fl.right
        have o' := off (z + 1) (by omega) i2
        have l' := lo (z + 1) i2
        have h' := hi (z + 1) i2
        rw [st] at o' l' h' ⊢
        rcases Nat.lt_or_ge y z with c | c
        · exact ⟨y, by omega, le_rfl, (S.young C c z2).next S.lt.le _ o' l' h'⟩
        · rw [S.p0 C] at l'
          rw [S.goal] at h'
          refine ⟨z, by omega, c, OnRight.edge C S (by omega) c t1 ?_ o' l' h'⟩
          rcases c.lt_or_eq with c | c
          · rw [S.same_D z c]; exact rt
          · have l := S.left; rw [← c] at l; exact rt.trans l
      | succ i i1 ih =>
        intro i2
        obtain ⟨z', z3, z4, r⟩ := ih (by omega)
        have st := W.step i (by omega)
        have o' := off (i + 1) (by omega) i2
        have l' := lo (i + 1) i2
        have h' := hi (i + 1) i2
        rw [st] at o' l' h' ⊢
        exact ⟨z', z3, z4, r.next (z4.trans S.lt.le) _ o' l' h'⟩
    rw [← Fl.ends]; exact key M lt le_rfl

/-- **No reached node lies beside the plan on its left**, unless it is a node of the chain; `top`: at the last node on the left of the line of the last ray -/
theorem beside_alive {ε : ℤ} {j : ℕ} (h1 : y ≤ j) (h2 : j < m) (lo : ∀ h : j + 1 < m, w.D (j + 1) + 1 ≤ ε) (hi : ε ≤ w.D j + 2) (hc : ∀ i, i ≤ o → P.p i ≠ w.p (j + 1) + u ε)
    (top : j + 1 = m → g + 1 ≤ ε) : ¬ Reach P g a o Dead (w.p (j + 1) + u ε) := by
  intro h
  have C := L.toChain; have S := F.toSt
  rcases F.reach_right L h with ⟨i, i1, i2⟩ | ⟨z, z1, z2, r⟩
  · exact hc i i1 i2
  · rcases Nat.lt_or_ge (j + 1) m with hj | hj
    · exact r.barrier z1 (S.base C) (S.target C) (z2.trans h1) hj rfl (lo hj) hi
    · have jm : j + 1 = m := by omega
      rw [S.last j jm] at hi
      exact r.barrier_end z1 (lt_of_le_of_lt z2 S.lt) (S.base C) S.high S.last (by rw [jm]) (top jm) hi

/-- the node on the left of the last node is not reached -/
theorem top_alive : ¬ Reach P g a o Dead (w.p m + u (g + 1)) := by
  have S := F.toSt
  have hm := S.lt
  have e : m - 1 + 1 = m := by omega
  have := F.beside_alive L (j := m - 1) (ε := g + 1) (by omega) (by omega) (fun h => by omega) (by rw [S.last _ e]; omega) (fun i i1 h => by
    have f := L.far i i1
    rw [h, advance_u, e, S.goal] at f
    have := adv_ge g (g + 1); omega) (fun _ => le_rfl)
  rwa [e] at this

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
    · exact F.beside_alive L (by omega) (by omega) (lo r r1.le r2) (hi r r1.le r2) (imax r r1 r2) (fun h => by rcases R.corner with ⟨c, -⟩ | ⟨-, c⟩ <;> omega)
    · exact F.alive t t1 t2
    · exact F.top_alive L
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

namespace Full

variable (L : Lost P g a o Dead)
include L

/-- **The ray behind the corner `t`, of at least two edges, is moved to the left; the ray before it is longer by one edge.** -/
theorem push (F : Full P g a o Dead (σ + 1) w y) {t j₁ : ℕ} {d : ℤ} (yt : y < t) (R : Ray g w y t j₁ d) (c1 : w.D (t - 1) = d + 1) (c2 : w.D t = d) (long : t + 1 < j₁)
    (free : ∀ r, t ≤ r → r < j₁ → ∀ k, k ≤ o → P.p k ≠ w.p (r + 1) + u (d + 2)) :
    ∃ w' : Walk (y + (m + 1 - y)), Full P g a o Dead σ w' y ∧
      (∀ r, r ≤ m + 1 - y → w'.p (y + r) = if y + r ≤ t then w.p (y + r) else if y + r ≤ j₁ then w.p (y + r) + u (d + 2) else if j₁ < m then w.p (y + r - 1) else w.p m + u (g + 1)) ∧
      (∀ r, r < m + 1 - y → w'.D (y + r) = if y + r < t then w.D (y + r) else if y + r = t then d + 1 else if y + r < j₁ then d else if y + r = j₁ then (if j₁ < m then d - 1 else g) else w.D (y + r - 1)) := by
  have C := L.toChain; have S := F.toSt
  have hj := R.le; have hR := R.lt; have hy := S.y_le; have on := C.o_lt
  let q : ℕ → ℤ × ℤ := fun r => if y + r ≤ t then w.p (y + r) else if y + r ≤ j₁ then w.p (y + r) + u (d + 2) else if j₁ < m then w.p (y + r - 1) else w.p m + u (g + 1)
  let E : ℕ → ℤ := fun r => if y + r < t then w.D (y + r) else if y + r = t then d + 1 else if y + r < j₁ then d else if y + r = j₁ then (if j₁ < m then d - 1 else g) else w.D (y + r - 1)
  have qe : ∀ r, q r = if y + r ≤ t then w.p (y + r) else if y + r ≤ j₁ then w.p (y + r) + u (d + 2) else if j₁ < m then w.p (y + r - 1) else w.p m + u (g + 1) := fun _ => rfl
  have Ee : ∀ r, E r = if y + r < t then w.D (y + r) else if y + r = t then d + 1 else if y + r < j₁ then d else if y + r = j₁ then (if j₁ < m then d - 1 else g) else w.D (y + r - 1) := fun _ => rfl
  have qa : ∀ r, y + r ≤ t → q r = w.p (y + r) := fun r h => by rw [qe, if_pos h]
  have qb : ∀ r, t < y + r → y + r ≤ j₁ → q r = w.p (y + r) + u (d + 2) := fun r h h' => by rw [qe, if_neg (by omega), if_pos h']
  have qc : ∀ r, j₁ < y + r → j₁ < m → q r = w.p (y + r - 1) := fun r h h' => by rw [qe, if_neg (by omega), if_neg (by omega), if_pos h']
  have qd : ∀ r, j₁ < y + r → j₁ = m → q r = w.p m + u (g + 1) := fun r h h' => by rw [qe, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have Ea : ∀ r, y + r < t → E r = w.D (y + r) := fun r h => by rw [Ee, if_pos h]
  have Eb : ∀ r, y + r = t → E r = d + 1 := fun r h => by rw [Ee, if_neg (by omega), if_pos h]
  have Ec : ∀ r, t < y + r → y + r < j₁ → E r = d := fun r h h' => by rw [Ee, if_neg (by omega), if_neg (by omega), if_pos h']
  have Ed : ∀ r, y + r = j₁ → j₁ < m → E r = d - 1 := fun r h h' => by rw [Ee, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h, if_pos h']
  have Ef : ∀ r, y + r = j₁ → j₁ = m → E r = g := fun r h h' => by rw [Ee, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h, if_neg (by omega)]
  have Eg : ∀ r, j₁ < y + r → E r = w.D (y + r - 1) := fun r h => by rw [Ee, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have top1 : advance g (w.p m + u (g + 1)) = advance g (P.p n) := by rw [advance_u, (adv_two g).2, S.goal]; ring
  have E0 : E 0 = w.D y := by have := Ea 0 (by omega); rwa [Nat.add_zero] at this
  have tn := w.turn (y - 1) (by have := S.a_lt; have := S.lt; omega)
  rw [show y - 1 + 1 = y by have := S.a_lt; omega, S.same_D (y - 1) (by have := S.a_lt; omega)] at tn
  -- a node beside the ray: number `s = y + r`, `t < s ≤ j₁`
  have bs : ∀ s, t < s → s ≤ j₁ → ∀ v, y ≤ v → v ≤ m → w.p v ≠ w.p s + u (d + 2) := fun s s1 s2 v v1 v2 => by
    have := S.beside_off C (r := s - 1) (d := d) (by omega) (by omega) (R.at_ (by omega) (by omega)) (R.next (by omega) (by omega)) v1 v2
    rwa [show s - 1 + 1 = s by omega] at this
  have hb : ∀ s, t < s → s ≤ j₁ → advance g (w.p s + u (d + 2)) < advance g (P.p n) := fun s s1 s2 => by
    have := R.high C S (r := s - 1) (by omega) (by omega)
    rwa [show s - 1 + 1 = s by omega] at this
  have fr : ∀ s, t < s → s ≤ j₁ → ∀ k, k ≤ o → P.p k ≠ w.p s + u (d + 2) := fun s s1 s2 k hk => by
    have := free (s - 1) (by omega) (by omega) k hk
    rwa [show s - 1 + 1 = s by omega] at this
  obtain ⟨w', S', p', D'⟩ := St.make (σ := σ) C (y' := y) (l := m + 1 - y) S.a_lt hy (by omega) q E (by rw [qa 0 (by omega)]; exact S.same_p y le_rfl)
    (by
      intro r hr
      rcases Nat.lt_trichotomy (y + r) t with h | h | h
      · rw [qa r (by omega), qa (r + 1) (by omega), Ea r h]; exact w.step (y + r) (by omega)
      · rw [qa r (by omega), qb (r + 1) (by omega) (by omega), Eb r h, show y + (r + 1) = y + r + 1 by omega, w.step _ (by omega), h, c2]
        exact (u_mid _ d).1
      · rcases Nat.lt_trichotomy (y + r) j₁ with h' | h' | h'
        · rw [qb r h (by omega), qb (r + 1) (by omega) (by omega), Ec r h h', show y + (r + 1) = y + r + 1 by omega, w.step _ (by omega), R.dir _ h h', add_right_comm]
        · rcases R.corner with ⟨c, _⟩ | ⟨c, dg⟩
          · rw [qb r h (by omega), qc (r + 1) (by omega) c, Ed r h' c, show y + (r + 1) - 1 = y + r by omega]
            exact (u_opp (by omega)).symm
          · rw [qb r h (by omega), qd (r + 1) (by omega) c, Ef r h' c, h', c, dg]
            exact (u_mid _ g).2.symm
        · rcases R.corner with ⟨c, _⟩ | ⟨c, _⟩
          · rw [qc r h' c, qc (r + 1) (by omega) c, Eg r h', show y + (r + 1) - 1 = y + r - 1 + 1 by omega]; exact w.step (y + r - 1) (by omega)
          · omega)
    (by
      have key : ∀ r s, 1 ≤ r → r < s → s ≤ m + 1 - y → q r ≠ q s := by
        intro r s r1 rs sl
        rcases Nat.lt_or_ge t (y + s) with h | h
        · rcases Nat.lt_or_ge j₁ (y + s) with h' | h'
          · rcases R.corner with ⟨c, _⟩ | ⟨c, _⟩
            · rw [qc s h' c]
              rcases Nat.lt_or_ge t (y + r) with h2 | h2
              · rcases Nat.lt_or_ge j₁ (y + r) with h3 | h3
                · rw [qc r h3 c]; exact w.simple _ _ (by omega) (by omega)
                · rw [qb r h2 h3]; exact (bs _ h2 h3 _ (by omega) (by omega)).symm
              · rw [qa r h2]; exact w.simple _ _ (by omega) (by omega)
            · rw [qd s h' c]
              intro e
              have : advance g (q r) < advance g (P.p n) := by
                rcases Nat.lt_or_ge t (y + r) with h2 | h2
                · rw [qb r h2 (by omega)]; exact hb _ h2 (by omega)
                · rw [qa r h2, ← S.goal]; exact S.high _ (by omega)
              rw [e, top1] at this; omega
          · rw [qb s h h']
            rcases Nat.lt_or_ge t (y + r) with h2 | h2
            · rw [qb r h2 (by omega)]; intro e; exact w.simple _ _ (by omega) (by omega) (add_right_cancel e)
            · rw [qa r h2]; exact bs _ h h' _ (by omega) (by omega)
        · rw [qa r (by omega), qa s h]; exact w.simple _ _ (by omega) (by omega)
      exact key)
    (by
      intro k r hk r1 rl
      rcases Nat.lt_or_ge t (y + r) with h | h
      · rcases Nat.lt_or_ge j₁ (y + r) with h' | h'
        · rcases R.corner with ⟨c, _⟩ | ⟨c, _⟩
          · rw [qc r h' c]; exact S.off k _ hk (by omega) (by omega)
          · rw [qd r h' c]; intro e; have := C.far k hk; rw [e, top1] at this; omega
        · rw [qb r h h']; exact fr _ h h' k hk
      · rw [qa r h]; exact S.off k _ hk (by omega) (by omega))
    (by rw [E0]; exact tn) (by rw [E0]; exact S.left)
    (by
      intro r hr
      rcases Nat.lt_trichotomy (y + r) t with h | h | h
      · rcases Nat.lt_or_ge (y + r + 1) t with h' | h'
        · rw [Ea r h, Ea (r + 1) (by omega)]; exact S.right (y + r) (by omega) (by omega)
        · rw [Ea r h, Eb (r + 1) (by omega), show y + r = t - 1 by omega, c1]; exact Or.inl rfl
      · rw [Eb r h]
        rw [Ec (r + 1) (by omega) (by omega)]; right; ring
      · rcases Nat.lt_trichotomy (y + r) j₁ with h' | h' | h'
        · rw [Ec r h h']
          rcases Nat.lt_or_ge (y + r + 1) j₁ with h2 | h2
          · rw [Ec (r + 1) (by omega) (by omega)]; exact Or.inl rfl
          · rcases R.corner with ⟨c, c'⟩ | ⟨c, c'⟩
            · rw [Ed (r + 1) (by omega) c]; exact Or.inr rfl
            · rw [Ef (r + 1) (by omega) c, ← c']; exact Or.inl rfl
        · rcases R.corner with ⟨c, c'⟩ | ⟨c, c'⟩
          · rw [Ed r h' c, Eg (r + 1) (by omega), show y + (r + 1) - 1 = j₁ by omega, c']; exact Or.inl rfl
          · omega
        · rw [Eg r h', Eg (r + 1) (by omega), show y + (r + 1) - 1 = y + r - 1 + 1 by omega]; exact S.right _ (by omega) (by omega))
    (by
      intro r hr
      rcases R.corner with ⟨c, _⟩ | ⟨c, _⟩
      · rw [Eg r (by omega)]; exact S.last _ (by omega)
      · exact Ef r (by omega) c)
    (by
      intro r hr
      rcases Nat.lt_or_ge t (y + r) with h | h
      · rcases Nat.lt_or_ge j₁ (y + r) with h' | h'
        · rw [qc r h' (by omega), ← S.goal]; exact S.high _ (by omega)
        · rw [qb r h h']; exact hb _ h h'
      · rw [qa r h, ← S.goal]; exact S.high _ (by omega))
    (by
      rcases R.corner with ⟨c, _⟩ | ⟨c, _⟩
      · rw [qc _ (by omega) c, show y + (m + 1 - y) - 1 = m by omega]; exact S.goal
      · rw [qd _ (by omega) c]; exact top1)
    (by have := S.short; push_cast [Nat.cast_sub (show y ≤ m + 1 by omega)] at *; linarith)
    (by
      have ym := S.lt
      rcases R.corner with ⟨c, _⟩ | ⟨c, _⟩
      · rw [qc _ (by omega) c, show y + (m + 1 - y) - 1 = m by omega]; exact S.side
      · rw [qd _ (by omega) c, advance_u]; have := adv_side g; have := S.side; omega)
  have cases : ∀ j, y < j → j ≤ y + (m + 1 - y) → (∃ s, t < s ∧ s ≤ j₁ ∧ w'.p j = w.p s + u (d + 2)) ∨ (∃ s, y < s ∧ s ≤ m ∧ w'.p j = w.p s) ∨ w'.p j = w.p m + u (g + 1) := by
    intro j h1 h2
    obtain ⟨r, rfl⟩ : ∃ r, j = y + r := ⟨j - y, by omega⟩
    rw [p' r (by omega), qe]
    split_ifs with c1 c2 c3
    · exact Or.inr (Or.inl ⟨y + r, by omega, by omega, rfl⟩)
    · exact Or.inl ⟨y + r, by omega, c2, rfl⟩
    · exact Or.inr (Or.inl ⟨y + r - 1, by omega, by omega, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  have lo : ∀ s, t < s → s ≤ j₁ → ∀ h : s - 1 + 1 < m, w.D (s - 1 + 1) + 1 ≤ d + 2 := fun s s1 s2 h => by rcases R.next (r := s - 1) (by omega) (by omega) h with e | e <;> omega
  have hi : ∀ s, t < s → s ≤ j₁ → d + 2 ≤ w.D (s - 1) + 2 := fun s s1 s2 => by rcases R.at_ (r := s - 1) (by omega) (by omega) with e | e <;> omega
  have Dy : w'.D y = w.D y := by have q0 : w'.D y = E 0 := D' 0 (by omega); rw [q0, E0]
  refine ⟨w', ⟨S', ?_, ?_, ?_, ?_⟩, p', D'⟩
  · intro j h1 h2
    rcases cases j h1 h2 with ⟨s, s1, s2, e⟩ | ⟨s, s1, s2, e⟩ | e <;> rw [e]
    · have := F.beside_alive L (j := s - 1) (ε := d + 2) (by omega) (by omega) (lo s s1 s2) (hi s s1 s2) (by rw [show s - 1 + 1 = s by omega]; exact fr s s1 s2) (fun h => by rcases R.corner with ⟨c, -⟩ | ⟨-, c⟩ <;> omega)
      rwa [show s - 1 + 1 = s by omega] at this
    · exact F.alive s s1 s2
    · exact F.top_alive L
  · intro h; have := F.rim h; rw [← h] at this ⊢; rw [Dy]; exact this
  · intro k k1 k2 k3 j h1 h2
    rcases cases j h1 h2 with ⟨s, s1, s2, e⟩ | ⟨s, s1, s2, e⟩ | e <;> rw [e]
    · have := F.stub_beside L k1 k2 k3 (j := s - 1) (ε := d + 2) (by omega) (by omega) (lo s s1 s2) (hi s s1 s2)
      rw [show s - 1 + 1 = s by omega] at this; exact this.symm
    · exact F.stub k k1 k2 k3 s s1 s2
    · intro h; have := (F.fin_bounds L k1 k2).2; rw [← h] at this; omega
  · intro h3 h4 j h1 h2
    rw [Dy] at h3
    have a1 := S.a_lt
    rcases cases j h1 h2 with ⟨s, s1, s2, e⟩ | ⟨s, s1, s2, e⟩ | e <;> rw [e]
    · have := F.fin_beside L (k := y - 1) (j := s - 1) (ε := d + 2) (by omega) (by omega) (by rw [show y - 1 + 1 = y by omega]; omega) (by left; rw [show y - 1 + 1 = y by omega]; exact h3)
        (F.own h3 h4) (by omega) (by omega) (lo s s1 s2) (hi s s1 s2)
      rw [show s - 1 + 1 = s by omega] at this; exact this.symm
    · exact F.own h3 h4 s s1 s2
    · intro h; have := (F.fin_bounds L (show a ≤ y - 1 by omega) (by omega)).2; rw [← h] at this; omega

variable (F : Full P g a o Dead σ w y)
include F

/-- **A tip of a corner before `y` on the plan**: the numbers of the plan there, and the node of the chain beside it. -/
theorem old_tip {t k : ℕ} (yt : y < t) (tm : t < m) (k1 : a ≤ k) (k2 : k + 1 < y) (kc : P.D (k + 1) = P.D k - 1) (e : w.p t = P.fin k) :
    (w.D t = P.D k ∧ w.D (t - 1) = P.D k + 1 ∧ t = y + 1 ∧ y = k + 2) ∨ (w.D t = P.D k + 1 ∧ P.p (k + 1) = w.p t + u (w.D t + 2) ∧ (w.D (t - 1) = w.D t ∨ w.D (t - 1) = w.D t + 1)) ∨
      (w.D t = P.D k + 2 ∧ P.p (k + 1) = w.p (t + 1) + u (w.D t + 2) ∧ (w.D (t - 1) = w.D t ∨ w.D (t - 1) = w.D t + 1)) := by
  have C := L.toChain; have S := F.toSt
  have hy := S.y_le; have ha := C.a_pos
  have e1 : w.p (t - 1 + 1) = w.p (k + 1) + u (P.D k) := by rw [show t - 1 + 1 = t by omega, e, S.same_p (k + 1) k2.le]; rfl
  obtain ⟨κ, x1, ⟨x2, x3⟩, x4⟩ := hit_numbers (P := w) (g := g) (i := k + 1) (j := t - 1) (w.take (k + 1) (by omega)) (by omega) le_rfl (by omega) (by omega) (S.base C) (S.target C) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun s s1 s2 => by omega) (fun s hs => S.base C s (by omega)) (fun s hs => S.target C s (by omega)) e1
  rw [if_neg (lt_irrefl _)] at x4
  have dk : (w.take (k + 1) (by omega)).D (k + 1 - 1) = P.D k := by change w.D (k + 1 - 1) = _; rw [Nat.add_sub_cancel]; exact S.same_D k (by omega)
  rw [dk] at x2 x3
  have k0 : κ = 0 := by omega
  subst k0
  have dk1 : w.D (k + 1) = P.D k - 1 := by rw [S.same_D (k + 1) k2, kc]
  obtain ⟨x5, -, x6⟩ := x4 (by omega)
  have x5 := x5 (by omega)
  have x6 := x6 (by omega)
  rw [show t - 1 + 1 = t by omega] at x6
  have r := S.right (t - 1) (by omega) (by omega)
  rw [show t - 1 + 1 = t by omega] at r
  have h3 : w.D t = P.D k + 1 → P.p (k + 1) = w.p t + u (w.D t + 2) := fun h => by rw [h, e]; exact (u_opp (by omega)).symm
  have h4 : w.D t = P.D k + 2 → P.p (k + 1) = w.p (t + 1) + u (w.D t + 2) := fun h => by
    rw [w.step t tm, (u_mid _ _).1, h, e]; exact (u_opp (by omega)).symm
  by_cases h0 : w.D t = P.D k
  · left
    have q1 : w.D (t - 1) = P.D k + 1 := by omega
    have s1 := w.step (t - 1) (by omega)
    rw [show t - 1 + 1 = t by omega, e, q1] at s1
    have s2 := P.step (k + 1) (by have := C.o_lt; omega)
    have v := u_mid (P.p (k + 1)) (P.D k - 1)
    have e3 : w.p (t - 1) = P.p (k + 1 + 1) := by
      rw [s2, kc]
      have v2 := v.1
      rw [show P.D k - 1 + 2 = P.D k + 1 by ring, show P.D k - 1 + 1 = P.D k by ring] at v2
      have : P.fin k = P.p (k + 1) + u (P.D k) := rfl
      rw [this, ← v2] at s1
      exact (add_right_cancel s1).symm
    rcases Nat.lt_or_ge y (t - 1) with h | h
    · exact absurd e3.symm (S.off _ _ (by omega) h (by omega))
    · have ty : t - 1 = y := by omega
      rw [ty, S.same_p y le_rfl] at e3
      have := P.index_eq (by have := C.o_lt; omega) (by have := C.o_lt; omega) e3
      exact ⟨h0, q1, by omega, by omega⟩
  · by_cases h1 : w.D t = P.D k + 1
    · right; left; exact ⟨h1, h3 h1, by omega⟩
    · right; right; exact ⟨by omega, h4 (by omega), by omega⟩

/-- **Straight on at the tip** -/
theorem straight {k : ℕ} (hy : y = k + 2) (k1 : a ≤ k) (kc : P.D (k + 1) = P.D k - 1) (tm : y + 1 < m) (e : w.p (y + 1) = P.fin k) (hd : w.D (y + 1) = P.D k) :
    ∃ w' : Walk (k + 1 + (m - y)), Full P g a o Dead σ w' (k + 1) ∧ ∀ r, r < m - y → w'.D (k + 1 + r) = if r = 0 then P.D k else w.D (y + r) := by
  have C := L.toChain; have S := F.toSt
  have hyo := S.y_le; have on := C.o_lt; have ha := C.a_pos
  obtain ⟨w', S', p', D'⟩ := St.make (σ := σ) C (y' := k + 1) (l := m - y) (by omega) (by omega) (by omega) (fun r => if r = 0 then P.p (k + 1) else w.p (y + r)) (fun r => if r = 0 then P.D k else w.D (y + r)) rfl
    (by
      intro r hr
      change (if r + 1 = 0 then _ else _) = (if r = 0 then _ else _) + u (if r = 0 then _ else _)
      rw [if_neg (by omega)]
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h; rw [if_pos rfl, if_pos rfl]; exact e
      · rw [if_neg (by omega), if_neg (by omega)]; exact w.step (y + r) (by omega))
    (by
      intro r s r1 rs sl
      change (if r = 0 then _ else _) ≠ (if s = 0 then _ else _)
      rw [if_neg (by omega), if_neg (by omega)]; exact w.simple _ _ (by omega) (by omega))
    (by
      intro i r hi r1 rl
      change _ ≠ (if r = 0 then _ else _)
      rw [if_neg (by omega)]; exact S.off i _ hi (by omega) (by omega))
    (by change -2 ≤ P.D k - P.D (k + 1 - 1) ∧ P.D k - P.D (k + 1 - 1) ≤ 2; rw [Nat.add_sub_cancel]; omega) (by change P.D (k + 1) < P.D k; omega)
    (by
      intro r hr
      change (if r + 1 = 0 then _ else _) = (if r = 0 then _ else _) ∨ (if r + 1 = 0 then _ else _) = (if r = 0 then _ else _) - 1
      rw [if_neg (by omega)]
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h; rw [if_pos rfl]; exact Or.inl hd
      · rw [if_neg (by omega)]; exact S.right (y + r) (by omega) (by omega))
    (by
      intro r hr
      change (if r = 0 then _ else _) = _
      rw [if_neg (by omega)]; exact S.last _ (by omega))
    (by
      intro r hr
      change advance g (if r = 0 then _ else _) < _
      split_ifs
      · have := C.far (k + 1) (by omega); omega
      · rw [← S.goal]; exact S.high _ (by omega))
    (by
      change advance g (if m - y = 0 then _ else _) = _
      rw [if_neg (by omega), show y + (m - y) = m by omega]; exact S.goal)
    (by have := S.short; push_cast [Nat.cast_sub S.lt.le]; linarith)
    (by
      change _ ≤ advance (g + 2) (if m - y = 0 then _ else _)
      rw [if_neg (by omega), show y + (m - y) = m by omega]; exact S.side)
  have nd : ∀ j, k + 1 < j → j ≤ k + 1 + (m - y) → ∃ s, y < s ∧ s ≤ m ∧ w'.p j = w.p s := by
    intro j h1 h2
    obtain ⟨r, rfl⟩ : ∃ r, j = k + 1 + r := ⟨j - (k + 1), by omega⟩
    exact ⟨y + r, by omega, by omega, by rw [p' r (by omega)]; exact if_neg (by omega)⟩
  refine ⟨w', ⟨S', fun j h1 h2 => ?_, fun h => by omega, fun q q1 q2 q3 j h1 h2 => ?_, fun h3 => ?_⟩, D'⟩
  · obtain ⟨s, s1, s2, s3⟩ := nd j h1 h2; rw [s3]; exact F.alive s s1 s2
  · obtain ⟨s, s1, s2, s3⟩ := nd j h1 h2; rw [s3]; exact F.stub q q1 q2 q3 s s1 s2
  · exfalso
    have q0 : w'.D (k + 1) = P.D k := D' 0 (by omega)
    rw [q0, Nat.add_sub_cancel] at h3; omega

end Full

end KagomeFront.Lf
