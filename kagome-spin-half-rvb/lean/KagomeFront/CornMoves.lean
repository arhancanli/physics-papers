/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LeftFront

/-! # No start by 120 degrees at the old front of a straight chain, 1: the moves

The procedure of Lemmas 7.3, 7.4 with one more field `back`. The reason: a ray that is moved to the left and then starts at the node `f` of the chain by 120 degrees went through the node
between the two directions before, and that node is reached (dead). -/

namespace KagomeFront.Bc

open Cost

/-- a plan without reached nodes that does not start by 120 degrees at a dead node inside a ray or at a right corner of the chain, when the node `X` between the two directions is reached.
At a right corner `X` itself has to be dead. -/
structure Full {n : ℕ} (P : Walk n) (g : ℤ) (a o : ℕ) (Dead : ℤ × ℤ → Prop) (σ : ℕ) {m : ℕ} (w : Walk m) (y : ℕ) : Prop extends Lf.Full P g a o Dead σ w y where
  back : P.D y = P.D (y - 1) ∨ P.D y = P.D (y - 1) - 1 ∧ Dead (P.p y + u (P.D (y - 1) + 1)) → Dead (P.p y) → Lf.Reach P g a o Dead (P.p y + u (P.D (y - 1) + 1)) →
    (y + 1 = o ∨ ∀ j, j ≤ o → P.p j ≠ P.p y + u (P.D (y - 1) + 1)) → y < o → w.D y ≠ P.D (y - 1) + 2

variable {n a o σ m y : ℕ} {P : Walk n} {g : ℤ} {w : Walk m} {Dead : ℤ × ℤ → Prop}

/-- a plan has right corners only -/
theorem down (S : St P g a o σ w y) : ∀ k, y + k < m → w.D (y + k) ≤ w.D y
  | 0, _ => le_rfl
  | k + 1, h => by
    have := down S k (by omega)
    rcases S.right (y + k) (by omega) (by omega) with e | e <;> (rw [show y + (k + 1) = y + k + 1 by omega]; omega)

namespace Full

section
variable (L : Lost P g a o Dead) (F : Full P g a o Dead σ w y)
include L F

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
  refine ⟨i, y', i1, i2, i3, y1, w', ⟨⟨S', ?_, fun h => by omega, ?_, ?_⟩, ?_⟩, st', D'⟩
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
  · intro sf _ rd nb _ e2
    have sf := sf.imp_right And.left
    have D0 := D' 0 (by omega)
    simp only [Nat.add_zero] at D0
    by_cases c : i + 1 < j₁
    · rw [if_pos c] at D0
      refine F.alive (i + 1) (by omega) (by omega) ?_
      have v : w.p (i + 1) + u (d + 2) + u (P.D (y' - 1) + 1) = w.p (i + 1) := u_opp (by omega)
      rw [← ey] at v
      rw [← v]; exact rd
    · rw [if_neg c, if_pos (by omega), if_pos (by omega)] at D0
      rcases nb with o1 | nb
      · have di : d ≤ w.D i := by rcases R.at_ i1 i2 with e | e <;> omega
        have dn := down S (i - y) (by omega)
        rw [show y + (i - y) = i by omega] at dn
        have tn := w.turn (y - 1) (by have := S.lt; omega)
        rw [show y - 1 + 1 = y by omega, S.same_D (y - 1) (by omega), show y - 1 = y' by omega] at tn
        omega
      · -- the ray has one edge only: the node between is the node `i` of the old plan
        have di : w.D i = d := by
          have a1 := S.right i (by omega) (by omega)
          rcases R.at_ i1 i2 with e | e
          · exact e
          · rcases R.corner with ⟨k1, k2⟩ | ⟨k1, k2⟩
            · rw [show i + 1 = j₁ by omega] at a1; omega
            · omega
        have v : P.p y' + u (P.D (y' - 1) + 1) = w.p i := by
          rw [ey, w.step i (by omega), di, show P.D (y' - 1) + 1 = d - 2 by omega, (u_mid (w.p i) d).1]
          exact u_opp (by omega)
        rcases Nat.lt_or_ge y i with h | h
        · exact F.alive i h (by omega) (by rw [← v]; exact rd)
        · refine nb y hy ?_
          rw [v, ← S.same_p y le_rfl, show i = y by omega]

/-- the same with a stronger hypothesis: no tip at all behind `j₁` -/
theorem shift {t₀ j₁ : ℕ} {d : ℤ} (R : Ray g w y t₀ j₁ d) (hit : ∃ r, t₀ ≤ r ∧ r < j₁ ∧ ∃ k, k ≤ o ∧ P.p k = w.p (r + 1) + u (d + 2))
    (later : ∀ t, j₁ ≤ t → t ≤ m → ∀ k, a ≤ k → k + 1 ≤ o → P.D (k + 1) = P.D k - 1 → w.p t ≠ P.fin k) :
    ∃ i y', t₀ ≤ i ∧ i < j₁ ∧ i + 1 < m ∧ y' < y ∧ ∃ w' : Walk (y' + (m - i)), Full P g a o Dead σ w' y' ∧ P.D (y' - 1) < w'.D y' ∧
      (∀ r, r < m - i → w'.D (y' + r) = if i + r + 1 < j₁ then d else if i + r + 1 = j₁ then (if j₁ < m then d - 1 else g) else w.D (i + r)) :=
  F.shift_start L R hit fun y' _ h1 h2 _ _ _ h3 t t1 t2 => later t t1 t2 (y' - 1) (by omega) (by have := F.y_le; omega) (by rw [show y' - 1 + 1 = y' by omega]; exact h3)

theorem straight {k : ℕ} (hy : y = k + 2) (k1 : a ≤ k) (kc : P.D (k + 1) = P.D k - 1) (tm : y + 1 < m) (e : w.p (y + 1) = P.fin k) (hd : w.D (y + 1) = P.D k) :
    ∃ w' : Walk (k + 1 + (m - y)), Full P g a o Dead σ w' (k + 1) ∧ ∀ r, r < m - y → w'.D (k + 1 + r) = if r = 0 then P.D k else w.D (y + r) := by
  obtain ⟨w', F', D'⟩ := F.toFull.straight L hy k1 kc tm e hd
  refine ⟨w', ⟨F', fun _ _ _ _ _ q => ?_⟩, D'⟩
  have D0 : w'.D (k + 1) = P.D k := D' 0 (by omega)
  rw [Nat.add_sub_cancel] at q; omega

theorem ahead_tip {t k : ℕ} (yt : y < t) (tm : t ≤ m) (k0 : y < k + 1) (k1 : a ≤ k) (k2 : k + 1 ≤ o) (kc : P.D (k + 1) = P.D k - 1) (e : w.p t = P.fin k) :
    ∃ w' : Walk (k + 2 + (m - t)), Full P g a o Dead σ w' (k + 2) ∧ ∀ r, r < m - t → w'.D (k + 2 + r) = if r = 0 then P.D k else w.D (t + r) := by
  have far := F.toFull.tip_far L tm k1 k2 e
  obtain ⟨w', F', D'⟩ := F.toFull.ahead_tip L yt tm k0 k1 k2 kc e
  refine ⟨w', ⟨F', fun _ _ _ _ _ q => ?_⟩, D'⟩
  have q : w'.D (k + 2) = P.D (k + 1) + 2 := q
  have D0 : w'.D (k + 2) = P.D k := D' 0 (by omega)
  omega

end

section
variable (L : Lost P g a o Dead)
include L

theorem push (F : Full P g a o Dead (σ + 1) w y) {t j₁ : ℕ} {d : ℤ} (yt : y < t) (R : Ray g w y t j₁ d) (c1 : w.D (t - 1) = d + 1) (c2 : w.D t = d) (long : t + 1 < j₁)
    (free : ∀ r, t ≤ r → r < j₁ → ∀ k, k ≤ o → P.p k ≠ w.p (r + 1) + u (d + 2)) :
    ∃ w' : Walk (y + (m + 1 - y)), Full P g a o Dead σ w' y ∧
      (∀ r, r ≤ m + 1 - y → w'.p (y + r) = if y + r ≤ t then w.p (y + r) else if y + r ≤ j₁ then w.p (y + r) + u (d + 2) else if j₁ < m then w.p (y + r - 1) else w.p m + u (g + 1)) ∧
      (∀ r, r < m + 1 - y → w'.D (y + r) = if y + r < t then w.D (y + r) else if y + r = t then d + 1 else if y + r < j₁ then d else if y + r = j₁ then (if j₁ < m then d - 1 else g) else w.D (y + r - 1)) := by
  obtain ⟨w', F', p', D'⟩ := F.toFull.push L yt R c1 c2 long free
  refine ⟨w', ⟨F', fun st => ?_⟩, p', D'⟩
  have D0 := D' 0 (by have := F.lt; omega)
  simp only [Nat.add_zero, if_pos yt] at D0
  rw [D0]; exact F.back st

/-- **The operation `shift` on the lengths of the rays** -/
theorem slid (F : Full P g a o Dead σ w y) {s q t₀ : ℕ} {d : ℤ} {l : List ℕ} (A : Strokes w s d (q :: l)) (h1 : y ≤ t₀) (h2 : s ≤ t₀ + 1) (h3 : t₀ < s + q)
    (hd : w.D t₀ = d ∨ w.D t₀ = d + 1) (hit : ∃ r, t₀ ≤ r ∧ r < s + q ∧ ∃ k, k ≤ o ∧ P.p k = w.p (r + 1) + u (d + 2))
    (later : ∀ y' i, a < y' → y' < y → t₀ ≤ i → i < s + q → P.p y' = w.p (i + 1) + u (d + 2) → P.D y' = P.D (y' - 1) - 1 → ∀ t, s + q ≤ t → t ≤ m → w.p t ≠ P.fin (y' - 1)) :
    ∃ m', ∃ w' : Walk m', ∃ y' l₂, Full P g a o Dead σ w' y' ∧ y' < y ∧ P.D (y' - 1) < w'.D y' ∧ m' + t₀ ≤ y' + m ∧ Strokes w' y' (w'.D y') l₂ ∧ Slid (s + q - t₀) l l₂ := by
  have R := A.ray F.toSt h1 h2 h3 hd
  obtain ⟨i, y', i1, i2, i3, y1, w', F', left, D'⟩ := F.shift_start L R hit later
  have b := A.2.2.sum
  have q1 := A.1
  have Dk : ∀ k, k < m - i → ∀ r, r = y' + k → w'.D r = if i + k + 1 < s + q then d else if i + k + 1 = s + q then (if s + q < m then d - 1 else g) else w.D (i + k) :=
    fun k hk r hr => by rw [hr]; exact D' k hk
  cases l with
  | nil =>
    have e : s + q = m := A.2.2
    have dg : d = g := by
      have e1 := A.2.1 (s + q - 1) (by omega) (by omega)
      have e2 := F.last (s + q - 1) (by omega)
      omega
    have all : ∀ r, y' ≤ r → r < y' + (m - i) → w'.D r = g := fun r r1 r2 => by
      rw [Dk (r - y') (by omega) r (by omega)]
      split_ifs <;> omega
    exact ⟨_, w', y', [m - i], F', y1, left, by omega, ⟨by omega, fun r r1 r2 => by rw [all r r1 r2, all y' le_rfl (by omega)], rfl⟩,
      Or.inl ⟨m - i, 0, by omega, by omega, Or.inl rfl, rfl⟩⟩
  | cons q₂ l =>
    have p1 := A.2.2.1
    have A2 := A.2.2.2.2
    have b2 := A2.sum
    have jm : s + q < m := by omega
    have Dk' : ∀ k, k < m - i → ∀ r, r = y' + k → w'.D r = if i + k + 1 < s + q then d else if i + k + 1 = s + q then d - 1 else w.D (i + k) :=
      fun k hk r hr => by rw [Dk k hk r hr, if_pos jm]
    have nx : ∀ k, s + q ≤ i + k + 1 → i + k < s + q + q₂ → ∀ r, r = y' + k → w'.D r = d - 1 := fun k k1 k2 r hr => by
      rw [Dk' k (by omega) r hr, if_neg (by omega)]
      split_ifs with c2
      · rfl
      · exact A.2.2.2.1 _ (by omega) (by omega)
    have tl : ∀ s1, s1 + i = y' + (s + q + q₂) → Strokes w' s1 (d - 1 - 1) l := fun s1 hs => by
      refine A2.move (by omega) (fun k hk => ?_)
      rw [Dk' (s + q + q₂ - i + k) (by omega) _ (by omega), if_neg (by omega), if_neg (by omega), show i + (s + q + q₂ - i + k) = s + q + q₂ + k by omega]
    rcases Nat.lt_or_ge (i + 1) (s + q) with hb | hb
    · have e0 : w'.D y' = d := by rw [Dk' 0 (by omega) y' rfl, if_pos (by omega)]
      refine ⟨_, w', y', (s + q - 1 - i) :: (q₂ + 1) :: l, F', y1, left, by omega, ?_, Or.inl ⟨s + q - 1 - i, 1, by omega, by omega, Or.inr le_rfl, rfl⟩⟩
      rw [e0]
      refine ⟨by omega, fun r r1 r2 => ?_, by omega, fun r r1 r2 => ?_, tl _ (by omega)⟩
      · rw [Dk' (r - y') (by omega) r (by omega), if_pos (by omega)]
      · exact nx (r - y') (by omega) (by omega) r (by omega)
    · have e0 : w'.D y' = d - 1 := nx 0 (by omega) (by omega) y' rfl
      refine ⟨_, w', y', (q₂ + 1) :: l, F', y1, left, by omega, ?_, Or.inr ⟨q₂, l, 1, rfl, le_rfl, by omega, rfl⟩⟩
      rw [e0]
      exact ⟨by omega, fun r r1 r2 => nx (r - y') (by omega) (by omega) r (by omega), tl _ (by omega)⟩

end

section
variable (L : Lost P g a o Dead) (F : Full P g a o Dead σ w y)
include L F

/-- the same with the lengths of the rays: at least three edges behind the tip, if no other tip is on the plan behind it -/
theorem dent {t k s q : ℕ} {l : List ℕ} (yt : y < t) (tm : t ≤ m) (k0 : y < k + 1) (k1 : a ≤ k) (k2 : k + 1 ≤ o) (kc : P.D (k + 1) = P.D k - 1) (e : w.p t = P.fin k)
    (no : ∀ s, t < s → s ≤ m → ∀ k', a ≤ k' → k' + 1 ≤ o → P.D (k' + 1) = P.D k' - 1 → w.p s ≠ P.fin k')
    (A : Strokes w s (w.D (t - 1)) (q :: l)) (s1 : s ≤ t - 1) (s2 : t - 1 < s + q) :
    ∃ m', ∃ w' : Walk m', ∃ y' K, Full P g a o Dead σ w' y' ∧ P.D (y' - 1) < w'.D y' ∧ Strokes w' y' (w'.D y') (1 :: K :: l) ∧ 2 ≤ K ∧ K + t + 1 = s + q := by
  have C := L.toChain; have S := F.toSt
  have on := C.o_lt; have ay := S.a_lt
  have far := F.tip_far L tm k1 k2 e
  obtain ⟨D1, D2, k3, D3, D4, e1⟩ := F.ahead_dir L yt tm k0 k1 k2 kc e
  obtain ⟨w', F', D'⟩ := F.ahead_tip L yt tm k0 k1 k2 kc e
  have D5 : w.D (t + 1 + 1) = P.D k - 1 := by
    rcases S.right (t + 1) (by omega) (by omega) with r | r
    · omega
    · exfalso
      have a1 := w.step (t + 1) (by omega)
      have a2 := w.step (t + 1 + 1) (by omega)
      have a3 := P.step (k + 2) (by omega)
      rw [D4, e1] at a1
      rw [D3] at a3
      have e3 : w.p (t + 1 + 1) = P.p (k + 2 + 1) + u (P.D k) := by rw [a1, a3]; exact add_right_comm _ _ _
      have e4 : w.p (t + 1) = P.p (k + 2 + 1) + u (P.D k + 1) := by
        have v := (u_mid (P.p (k + 2)) (P.D k - 1)).1
        rw [show P.D k - 1 + 2 = P.D k + 1 by ring, show P.D k - 1 + 1 = P.D k by ring, ← a3] at v
        rw [e1]; exact v.symm
      have v := (u_mid (P.p (k + 2 + 1)) (P.D k - 2)).2
      rw [show P.D k - 2 + 2 = P.D k by ring, show P.D k - 2 + 1 = P.D k - 1 by ring] at v
      rw [r, D4, e3, show P.D k - 1 - 1 = P.D k - 2 by ring, v] at a2
      rcases F.pace L (κ := k + 2 + 1) (s := t + 1 + 1) (c := P.D k) (by omega) k3 D3 (by omega) (by omega) e3 e4 with ⟨h, h'⟩ | h
      · have a4 := P.step (k + 2 + 1) (by omega)
        rw [h, ← a2] at a4
        exact S.off _ _ h' (by omega) (by omega) a4
      · refine no (t + 1 + 1 + 1) (by omega) (by omega) (k + 2) (by omega) k3 (by rw [h, D3]; ring) ?_
        rw [a2, ← D3]; rfl
  have x1 := A.same (r := t) (by omega) (by omega) (by omega)
  have x2 := A.same (r := t + 1) (by omega) (by omega) (by omega)
  have x3 := A.same (r := t + 1 + 1) (by omega) (by omega) (by omega)
  have b := A.2.2.sum
  have e0 : w'.D (k + 2) = P.D k := D' 0 (by omega)
  have Dr : ∀ r, 1 ≤ r → r < m - t → w'.D (k + 2 + r) = w.D (t + r) := fun r r1 r2 => by rw [D' r r2, if_neg (by omega)]
  have A2 := A.2.2
  rw [D1] at A2
  refine ⟨_, w', k + 2, s + q - t - 1, F', by rw [e0]; change P.D (k + 1) < _; omega, ?_, by omega, by omega⟩
  rw [e0]
  refine ⟨le_rfl, fun r r1 r2 => ?_, by omega, fun r r1 r2 => ?_, A2.move (by omega) (fun κ hκ => ?_)⟩
  · rw [show r = k + 2 by omega]; exact e0
  · have := Dr (r - (k + 2)) (by omega) (by omega)
    rw [show k + 2 + (r - (k + 2)) = r by omega] at this
    rw [this, A.2.1 _ (by omega) (by omega), D1]
  · have := Dr (s + q - t + κ) (by omega) (by omega)
    rw [show k + 2 + (s + q - t + κ) = k + 2 + 1 + (s + q - t - 1) + κ by omega, show t + (s + q - t + κ) = s + q + κ by omega] at this
    exact this

/-- **Straight on at the last contact**: the new plan has no contact, and the procedure ends. -/
theorem finish {l : List ℕ} (A : Strokes w y (w.D y) l) {k : ℕ} (hy : y = k + 2) (k1 : a ≤ k) (kc : P.D (k + 1) = P.D k - 1) (tm : y + 1 < m) (e : w.p (y + 1) = P.fin k)
    (h1 : w.D (y + 1) = P.D k) (h0 : w.D y = P.D k + 1) (last : ∀ s, y + 1 < s → ¬ TipAt P a o w y s ∧ ¬ OverAt P a o w y s) :
    ∃ m', ∃ w' : Walk m', ∃ y' q r, Full P g a o Dead σ w' y' ∧ P.D (y' - 1) = w'.D y' ∧ Strokes w' y' (w'.D y') ((q + 1) :: r) ∧ Clean P a o w' y' ∧ l = 1 :: q :: r := by
  have C := L.toChain; have S := F.toSt
  have yo := S.y_le
  obtain ⟨w', F', D'⟩ := F.straight L hy k1 kc tm e h1
  have e0 : w'.D (k + 1) = P.D k := D' 0 (by omega)
  have Dr : ∀ r, 1 ≤ r → r < m - y → w'.D (k + 1 + r) = w.D (y + r) := fun r r1 r2 => by rw [D' r r2, if_neg (by omega)]
  have pr : ∀ r, 1 ≤ r → r ≤ m - y → w'.p (k + 1 + r) = w.p (y + r) := by
    intro r r1
    induction r, r1 using Nat.le_induction with
    | base => intro _; rw [w'.step (k + 1) (by omega), F'.same_p _ le_rfl, e0, e]; rfl
    | succ r h ih =>
      intro r2
      rw [show k + 1 + (r + 1) = k + 1 + r + 1 by omega, w'.step _ (by omega), ih (by omega), Dr r h (by omega), show y + (r + 1) = y + r + 1 by omega, w.step _ (by omega)]
  have cl : Clean P a o w' (k + 1) := by
    intro t'
    constructor
    · rintro ⟨a1, a2, k', b1, b2, b3, b4, b5⟩
      obtain ⟨r, rfl⟩ : ∃ r, t' = k + 1 + r := ⟨t' - (k + 1), by omega⟩
      rw [pr r (by omega) (by omega)] at b4
      by_cases hr : r = 1
      · subst hr
        rw [e] at b4
        by_cases hk : k' = k
        · subst hk; have := b5 rfl rfl; omega
        · rcases Nat.lt_or_ge k k' with h | h
          · exact L.ends_ne k k' k1 h b2 (by omega) (by omega) b4
          · exact L.ends_ne k' k b1 (by omega) (by omega) (by omega) (by omega) b4.symm
      · exact (last (y + r) (by omega)).1 ⟨by omega, by omega, k', b1, b2, b3, b4, fun h => by omega⟩
    · rintro ⟨a1, a2, b1, b2⟩
      obtain ⟨r, rfl⟩ : ∃ r, t' = k + 1 + r := ⟨t' - (k + 1), by omega⟩
      have z1 := Dr r (by omega) (by omega)
      by_cases hr : r = 1
      · subst hr
        rw [z1, h1, show k + 1 + 1 - 1 = k + 1 by omega, e0] at b1; omega
      · have z2 := Dr (r - 1) (by omega) (by omega)
        rw [show k + 1 + (r - 1) = k + 1 + r - 1 by omega, show y + (r - 1) = y + r - 1 by omega] at z2
        rw [z1, z2] at b1
        rw [z2, pr r (by omega) (by omega)] at b2
        exact (last (y + r) (by omega)).2 ⟨by omega, by omega, b1, b2⟩
  cases l with
  | nil => have h : y = m := A; omega
  | cons q₀ l =>
    obtain rfl : q₀ = 1 := by
      have := A.1
      by_contra h
      have := A.2.1 (y + 1) (by omega) (by omega); omega
    cases l with
    | nil => have h : y + 1 = m := A.2.2; omega
    | cons q r =>
      have B := A.2.2
      have b := B.2.2.sum
      have B1 := B.1
      refine ⟨_, w', k + 1, q, r, F', by rw [e0]; rfl, ⟨by omega, fun ρ r1 r2 => ?_, ?_⟩, cl, rfl⟩
      · rcases Nat.eq_or_lt_of_le r1 with h | h
        · rw [← h]
        · have := Dr (ρ - (k + 1)) (by omega) (by omega)
          rw [show k + 1 + (ρ - (k + 1)) = ρ by omega, B.2.1 _ (by omega) (by omega)] at this
          omega
      · have B2 := B.2.2
        rw [show w.D y - 1 - 1 = w'.D (k + 1) - 1 by omega] at B2
        refine B2.move (by omega) (fun κ hκ => ?_)
        have := Dr (q + 1 + κ) (by omega) (by omega)
        rwa [show k + 1 + (q + 1 + κ) = k + 1 + (q + 1) + κ by omega, show y + (q + 1 + κ) = y + 1 + q + κ by omega] at this

end

end Full

/-- what the removal of the last contact gives; `ex = 1` if the plan starts straight on at a tip (then its first edge, up to the tip, is not counted) -/
def Turned {n : ℕ} (P : Walk n) (g : ℤ) (a o : ℕ) (Dead : ℤ × ℤ → Prop) (σ y ex : ℕ) (l : List ℕ) : Prop :=
  (∃ m', ∃ w' : Walk m', ∃ y' l₂, Full P g a o Dead σ w' y' ∧ P.D (y' - 1) < w'.D y' ∧ Strokes w' y' (w'.D y') l₂ ∧
    ∃ pre q l' κ, l = pre ++ q :: l' ∧ (pre = [] → κ + ex ≤ q) ∧ κ ≤ q + 1 ∧ ((y' < y ∧ Slid κ l' l₂) ∨ Dented κ l' l₂)) ∨
  (∃ m', ∃ w' : Walk m', ∃ y' q r, Full P g a o Dead σ w' y' ∧ P.D (y' - 1) = w'.D y' ∧ Strokes w' y' (w'.D y') ((q + 1) :: r) ∧ Clean P a o w' y' ∧ l = 1 :: q :: r)

namespace Full

section
variable (L : Lost P g a o Dead) (F : Full P g a o Dead σ w y)
include L F

/-- **The last contact is a tip.** -/
theorem tip_out {l : List ℕ} (A : Strokes w y (w.D y) l) {ex : ℕ} (hz : ex = 0 ∨ ex = 1 ∧ P.D (y - 1) = w.D y ∧ ∀ k, y ≤ k → k + 1 ≤ o → P.D (k + 1) = P.D k - 1 → w.p (y + 2) ≠ P.fin k) {t : ℕ} (T : TipAt P a o w y t)
    (last : ∀ s, t < s → ¬ TipAt P a o w y s ∧ ¬ OverAt P a o w y s) : Turned P g a o Dead σ y ex l := by
  have C := L.toChain; have S := F.toSt
  have on := C.o_lt; have yo := S.y_le; have ay := S.a_lt
  have T0 := T
  obtain ⟨yt, tm, k, k1, k2, kc, e, nt⟩ := T
  have far := F.tip_far L tm k1 k2 e
  have no : ∀ s, t < s → s ≤ m → ∀ k', a ≤ k' → k' + 1 ≤ o → P.D (k' + 1) = P.D k' - 1 → w.p s ≠ P.fin k' :=
    fun s h1 h2 k' a1 a2 a3 a4 => (last s h1).1 ⟨by omega, h2, k', a1, a2, a3, a4, fun h => by omega⟩
  have later : ∀ j, t < j → ∀ y', a < y' → y' < y → P.D y' = P.D (y' - 1) - 1 → ∀ r, j ≤ r → r ≤ m → w.p r ≠ P.fin (y' - 1) :=
    fun j hj y' h1 h2 h3 r r1 r2 => no r (by omega) r2 (y' - 1) (by omega) (by omega) (by rw [show y' - 1 + 1 = y' by omega]; exact h3)
  have ct := C.turns (y - 1) (by omega) (by omega)
  rw [show y - 1 + 1 = y by omega] at ct
  have lf := S.left
  have sy := w.step y (by omega)
  rw [S.same_p y le_rfl] at sy
  -- the first node behind a start at a tip is this tip and no other one
  have own1 : P.D (y - 1) = w.D y → t = y + 1 → False := by
    intro z1 ty
    rw [← z1] at sy
    have cy : P.D (y - 1 + 1) = P.D (y - 1) - 1 := by rw [show y - 1 + 1 = y by omega]; omega
    have e' : P.fin (y - 1) = P.fin k := by
      rw [← e, ty, sy]; unfold Walk.fin; rw [show y - 1 + 1 = y by omega]
    by_cases hk : k = y - 1
    · have := nt ty (by omega); rw [hk] at this; omega
    · rcases Nat.lt_or_ge k (y - 1) with h | h
      · exact L.ends_ne k (y - 1) k1 h (by omega) (by omega) (by omega) e'.symm
      · exact L.ends_ne (y - 1) k (by omega) (by omega) k2 (by omega) (by omega) e'
  have ex2 : y + 1 + ex ≤ t := by
    rcases hz with h | ⟨h, h1, -⟩
    · omega
    · by_contra h'; exact own1 h1 (by omega)
  rcases Nat.lt_trichotomy (k + 1) y with h | h | h
  · obtain ⟨pre, q, l', el, s1, s2, As⟩ := A.at_ t yt.le (by omega)
    have s0 : pre = [] → pre.sum = 0 := fun hp => by rw [hp]; rfl
    rcases F.old_tip L yt (by omega) k1 h kc e with ⟨o1, o2, o3, o4⟩ | ⟨o1, o2, o3⟩ | ⟨o1, o2, o3⟩
    · right
      subst o3
      exact F.finish L A o4 k1 kc (by omega) e o1 (by rw [Nat.add_sub_cancel] at o2; exact o2) last
    · left
      obtain ⟨m', w', y', l₂, F', y1, lf', -, A', sl⟩ := F.slid L (t₀ := t - 1) As (by omega) (by omega) (by omega) o3
        ⟨t - 1, le_rfl, by omega, k + 1, by omega, by rw [show t - 1 + 1 = t by omega]; exact o2⟩ (fun y' i h1 h2 _ _ _ h3 => later _ s2 y' h1 h2 h3)
      exact ⟨m', w', y', l₂, F', lf', A', pre, q, l', _, el, fun hp => by have := s0 hp; omega, by omega, Or.inl ⟨y1, sl⟩⟩
    · left
      obtain ⟨m', w', y', l₂, F', y1, lf', -, A', sl⟩ := F.slid L (t₀ := t) As (by omega) (by omega) (by omega) (Or.inl rfl)
        ⟨t, le_rfl, s2, k + 1, by omega, o2⟩ (fun y' i h1 h2 _ _ _ h3 => later _ s2 y' h1 h2 h3)
      exact ⟨m', w', y', l₂, F', lf', A', pre, q, l', _, el, fun hp => by have := s0 hp; omega, by omega, Or.inl ⟨y1, sl⟩⟩
  · exfalso
    subst h
    rcases lt_or_ge (P.D k) (w.D (k + 1)) with h' | h'
    · exact F.own h' kc t yt tm e
    · have h2 : w.D (k + 1) = P.D k := by omega
      rw [h2] at sy
      have := w.index_eq tm (by omega) (e.trans sy.symm)
      have := nt this rfl
      omega
  · left
    obtain ⟨D1, D2, k3, D3, D4, e1⟩ := F.ahead_dir L yt tm h k1 k2 kc e
    rcases Nat.eq_or_lt_of_le (show y + 1 ≤ t from yt) with ty | ty
    · -- one edge before the tip: the plan starts one node earlier
      have ex0 : ex = 0 := by omega
      subst ty
      rw [Nat.add_sub_cancel] at D1
      cases l with
      | nil => have h : y = m := A; omega
      | cons q l =>
        have q1 := A.1
        have yq := A.same (r := y + 1) (by omega) (by omega) (by omega)
        have tn := w.turn (y - 1) (by omega)
        rw [show y - 1 + 1 = y by omega, S.same_D (y - 1) (by omega)] at tn
        rw [D1] at sy
        have sy' := sy.symm.trans e
        change P.p y + u (P.D k - 1) = P.p (k + 1) + u (P.D k) at sy'
        have hit : P.p (y - 1) = w.p (y + 1) + u (w.D y + 2) := by
          have c3 : P.D (y - 1) = P.D k - 1 ∨ P.D (y - 1) = P.D k - 2 ∨ P.D (y - 1) = P.D k - 3 := by omega
          rcases c3 with c | c | c
          · exact absurd (own1 (by omega) rfl) not_false
          · exfalso
            -- the edge of the older line leads to the corner
            have v := (u_mid (P.p y) (P.D k - 2)).1
            rw [show P.D k - 2 + 2 = P.D k by ring, show P.D k - 2 + 1 = P.D k - 1 by ring, sy'] at v
            have v' : P.p y + u (P.D k - 2) = P.p (k + 1) := add_right_cancel v
            by_cases hc : P.D y = P.D (y - 1)
            · have s3 := P.step y (by omega)
              rw [hc, c, v'] at s3
              have := P.index_eq (by omega) (by omega) s3
              rw [show y = k by omega] at hc c
              omega
            · refine L.ends_ (y - 1) (by omega) (by omega) (by rw [show y - 1 + 1 = y by omega]; exact hc) (k + 1) k2 ?_
              unfold Walk.fin; rw [show y - 1 + 1 = y by omega, c]; exact v'.symm
          · have s3 := P.step (y - 1) (by omega)
            rw [show y - 1 + 1 = y by omega, c] at s3
            have v := (u_mid (P.p y) (P.D k - 1)).1
            rw [show P.D k - 1 + 1 = P.D k by ring] at v
            rw [sy, D1, v, s3]; exact (u_opp (by omega)).symm
        obtain ⟨m', w', y', l₂, F', y1, lf', -, A', sl⟩ := F.slid L (t₀ := y) A le_rfl (by omega) (by omega) (Or.inl rfl)
          ⟨y, le_rfl, by omega, y - 1, by omega, hit⟩ (fun y' i h1 h2 _ _ _ h3 => later _ yq y' h1 h2 h3)
        exact ⟨m', w', y', l₂, F', lf', A', [], q, l, _, rfl, fun _ => by omega, by omega, Or.inl ⟨y1, sl⟩⟩
    · obtain ⟨pre, q, l', el, s1, s2, As⟩ := A.at_ (t - 1) (by omega) (by omega)
      have s0 : pre = [] → pre.sum = 0 := fun hp => by rw [hp]; rfl
      obtain ⟨m', w', y', K, F', lf', A', K2, K3⟩ := F.dent L yt tm h k1 k2 kc e no As s1 s2
      have ex3 : y + 2 + ex ≤ t := by
        rcases hz with h' | ⟨h', -, h1⟩
        · omega
        · by_contra h''
          exact h1 k (by omega) k2 kc (by rw [show y + 2 = t by omega]; exact e)
      exact ⟨m', w', y', _, F', lf', A', pre, q, l', K + 3, el, fun hp => by have := s0 hp; omega, by omega, Or.inr ⟨K, K2, le_rfl, rfl⟩⟩

end

end Full

end KagomeFront.Bc
