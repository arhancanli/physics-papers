/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.StrandUse
import KagomeFront.WallTools

/-! # The left side of a path, and that it is disjoint from the right side

`OnLeft P g y q`: the mirror image of `OnRight` (Region.lean).  **`side_left_right`**: no node is on both sides, whatever the two nodes at which the walks leave the path.  **`Board.left_out`**: a neighbour of a node of the path that lies
between the edge that leaves and the edge that arrives, on the left, is not right of the path.  This removes the restriction `y ≤ j` of `OnRight.barrier`. -/

namespace KagomeFront

/-- the walk `W` leaves `P` at the node number `y` to the left, does not meet `P` again and ends at `q` -/
structure FloodL {n : ℕ} (P : Walk n) (g : ℤ) (y : ℕ) (q : ℤ × ℤ) (m : ℕ) (W : Walk m) : Prop where
  lt : y < m
  same_p : ∀ i, i ≤ y → W.p i = P.p i
  same_D : ∀ i, i < y → W.D i = P.D i
  left : P.D y < W.D y
  ends : W.p m = q
  off : ∀ i, y < i → i ≤ m → ∀ j, j ≤ n → P.p j ≠ W.p i
  low : ∀ i, i ≤ m → advance g (P.p 0) ≤ advance g (W.p i)
  high : ∀ i, i ≤ m → advance g (W.p i) ≤ advance g (P.p n)

def OnLeft {n : ℕ} (P : Walk n) (g : ℤ) (y : ℕ) (q : ℤ × ℤ) : Prop := ∃ m, ∃ W : Walk m, FloodL P g y q m W

variable {n y : ℕ} {P : Walk n} {g : ℤ}

theorem OnLeft.next {q : ℤ × ℤ} (h : OnLeft P g y q) (hy : y ≤ n) (e : ℤ) (off : ∀ j, j ≤ n → P.p j ≠ q + u e)
    (low : advance g (P.p 0) ≤ advance g (q + u e)) (high : advance g (q + u e) ≤ advance g (P.p n)) : OnLeft P g y (q + u e) := by
  obtain ⟨m, W, F⟩ := h
  by_cases hit : ∃ i, y < i ∧ i ≤ m ∧ W.p i = q + u e
  · obtain ⟨i, h1, h2, h3⟩ := hit
    exact ⟨i, W.take i h2, ⟨h1, F.same_p, F.same_D, F.left, h3, fun k a b => F.off k a (by omega), fun k a => F.low k (by omega), fun k a => F.high k (by omega)⟩⟩
  · push_neg at hit
    have new : ∀ i, i ≤ m → W.p i ≠ q + u e := by
      intro i hi
      rcases Nat.lt_or_ge y i with h | h
      · exact hit i h hi
      · rw [F.same_p i h]; exact off i (by omega)
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := F.lt; omega⟩
    have hq : q + u e = W.p (m' + 1) + u e := by rw [F.ends]
    obtain ⟨κ, k1, k2, k3⟩ := W.prolong (q + u e) e hq new
    have hq' : q + u e = W.p (m' + 1) + u (e + κ) := by rw [u_add _ _ k1]; exact hq
    have t : ∀ i, i + 1 = m' + 1 → -2 ≤ e + κ - W.D i ∧ e + κ - W.D i ≤ 2 := fun i hi => by rw [show i = m' by omega]; exact ⟨k2, k3⟩
    have lt := F.lt
    have cases : ∀ i, i ≤ m' + 1 + 1 → (i ≤ m' + 1 ∧ (W.grow (q + u e) (e + κ) hq' new t).p i = W.p i) ∨ (i = m' + 1 + 1 ∧ (W.grow (q + u e) (e + κ) hq' new t).p i = q + u e) := by
      intro i hi
      rcases Nat.lt_or_ge (m' + 1) i with h | h
      · obtain rfl : i = m' + 1 + 1 := by omega
        exact Or.inr ⟨rfl, W.grow_end _ _ _ _ _⟩
      · exact Or.inl ⟨h, W.grow_p _ _ _ _ _ h⟩
    refine ⟨m' + 1 + 1, W.grow (q + u e) (e + κ) hq' new t, ⟨by omega, fun i hi => ?_, fun i hi => ?_, ?_, W.grow_end _ _ _ _ _, fun i h1 h2 j hj => ?_, fun i hi => ?_, fun i hi => ?_⟩⟩
    · rw [W.grow_p _ _ _ _ _ (by omega)]; exact F.same_p i hi
    · rw [W.grow_D _ _ _ _ _ (by omega)]; exact F.same_D i hi
    · rw [W.grow_D _ _ _ _ _ (by omega)]; exact F.left
    · rcases cases i h2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b]
      · exact F.off i h1 a j hj
      · exact off j hj
    · rcases cases i hi with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b]
      · exact F.low i a
      · exact low
    · rcases cases i hi with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b]
      · exact F.high i a
      · exact high

theorem OnLeft.start {k : ℕ} {e : ℤ} (base : ∀ i, i ≤ n → advance g (P.p 0) ≤ advance g (P.p i)) (target : ∀ i, i ≤ n → advance g (P.p i) ≤ advance g (P.p n)) (hk : 1 ≤ k) (hkn : k ≤ n)
    (t : -2 ≤ e - P.D (k - 1) ∧ e - P.D (k - 1) ≤ 2) (r : P.D k < e) (off : ∀ j, j ≤ n → P.p j ≠ P.p k + u e) (low : advance g (P.p 0) ≤ advance g (P.p k + u e))
    (high : advance g (P.p k + u e) ≤ advance g (P.p n)) : OnLeft P g k (P.p k + u e) := by
  have new : ∀ i, i ≤ k → (P.take k hkn).p i ≠ P.p k + u e := fun i hi => off i (by omega)
  have tt : ∀ i, i + 1 = k → -2 ≤ e - (P.take k hkn).D i ∧ e - (P.take k hkn).D i ≤ 2 := fun i hi => by
    change -2 ≤ e - P.D i ∧ e - P.D i ≤ 2; rw [show i = k - 1 by omega]; exact t
  have pe : ∀ i, i ≤ k → ((P.take k hkn).grow (P.p k + u e) e rfl new tt).p i = P.p i := fun i hi => Walk.grow_p _ _ _ _ _ _ hi
  have pn : ((P.take k hkn).grow (P.p k + u e) e rfl new tt).p (k + 1) = P.p k + u e := Walk.grow_end _ _ _ _ _ _
  have De : ∀ i, i < k → ((P.take k hkn).grow (P.p k + u e) e rfl new tt).D i = P.D i := fun i hi => Walk.grow_D _ _ _ _ _ _ hi
  have Dn : ((P.take k hkn).grow (P.p k + u e) e rfl new tt).D k = e := Walk.grow_last _ _ _ _ _ _
  refine ⟨k + 1, (P.take k hkn).grow (P.p k + u e) e rfl new tt, ⟨by omega, pe, De, by rw [Dn]; exact r, pn, fun i i1 i2 j hj => ?_, fun i hi => ?_, fun i hi => ?_⟩⟩
  · rw [show i = k + 1 by omega, pn]; exact off j hj
  · rcases Nat.lt_or_ge k i with h | h
    · rw [show i = k + 1 by omega, pn]; exact low
    · rw [pe i h]; exact base i (by omega)
  · rcases Nat.lt_or_ge k i with h | h
    · rw [show i = k + 1 by omega, pn]; exact high
    · rw [pe i h]; exact target i (by omega)

variable {k z : ℕ} {q : ℤ × ℤ}

theorem back_step {m : ℕ} (W : Walk m) {i : ℕ} (h : i < m) : W.p (i + 1) + u (W.D i + 3) = W.p i := by rw [W.step i h]; exact u_opp (by omega)

/-- a walk on the right side that ends on the left side is on the left side as a whole -/
theorem OnLeft.along {m : ℕ} {W : Walk m} (kn : k ≤ n) (F : Flood P g z q m W) (L : OnLeft P g k q) : ∀ d i, z < i → i + d = m → OnLeft P g k (W.p i)
  | 0, i, _, h => by obtain rfl : i = m := by omega
                     rw [F.ends]; exact L
  | d + 1, i, zi, h => by
    have e := back_step W (i := i) (by omega)
    have r := (OnLeft.along kn F L d (i + 1) (by omega) (by omega)).next kn (W.D i + 3) (fun j hj => by rw [e]; exact F.off i zi (by omega) j hj) (by rw [e]; exact F.low i (by omega)) (by rw [e]; exact F.high i (by omega))
    rw [e] at r; exact r

theorem OnRight.along {m : ℕ} {W : Walk m} (kn : k ≤ n) (F : FloodL P g z q m W) (L : OnRight P g k q) : ∀ d i, z < i → i + d = m → OnRight P g k (W.p i)
  | 0, i, _, h => by obtain rfl : i = m := by omega
                     rw [F.ends]; exact L
  | d + 1, i, zi, h => by
    have e := back_step W (i := i) (by omega)
    have r := (OnRight.along kn F L d (i + 1) (by omega) (by omega)).next kn (W.D i + 3) (fun j hj => by rw [e]; exact F.off i zi (by omega) j hj) (by rw [e]; exact F.low i (by omega)) (by rw [e]; exact F.high i (by omega))
    rw [e] at r; exact r

section
variable (base : ∀ i, i ≤ n → advance g (P.p 0) ≤ advance g (P.p i)) (target : ∀ i, i ≤ n → advance g (P.p i) ≤ advance g (P.p n))
include base target

theorem cross_gt (k1 : 1 ≤ k) (kz : k < z) (zn : z < n) (L : OnLeft P g k q) (R : OnRight P g z q) : False := by
  obtain ⟨m, W, F⟩ := R
  have lt := F.lt
  obtain ⟨m', V, G⟩ := OnLeft.along (by omega) F L (m - (z + 1)) (z + 1) (by omega) (by omega)
  have e1 : z - 1 + 1 = z := by omega
  have he : P.p (z - 1 + 1) = V.p m' + u (W.D z + 3) := by rw [e1, G.ends, back_step W lt, F.same_p z le_rfl]
  obtain ⟨κ, k0, -, h⟩ := hit_numbers V k1 G.lt.le (by omega : k < z - 1 + 1) (by omega) base target G.same_p G.same_D G.off G.low G.high he
  rw [if_pos G.lt] at h
  have l := G.left
  obtain ⟨c1, -, c3⟩ := h (by omega)
  have c1 := c1 l
  have c3 := c3 (by omega)
  have tu := W.turn (z - 1) (by omega)
  rw [e1, F.same_D (z - 1) (by omega)] at tu
  rw [e1] at c3
  have r := F.right
  omega

theorem cross_lt (z1 : 1 ≤ z) (kz : z < k) (kn : k < n) (L : OnLeft P g k q) (R : OnRight P g z q) : False := by
  obtain ⟨m, W, F⟩ := L
  have lt := F.lt
  obtain ⟨m', V, G⟩ := OnRight.along (by omega) F R (m - (k + 1)) (k + 1) (by omega) (by omega)
  have e1 : k - 1 + 1 = k := by omega
  have he : P.p (k - 1 + 1) = V.p m' + u (W.D k + 3) := by rw [e1, G.ends, back_step W lt, F.same_p k le_rfl]
  obtain ⟨κ, k0, -, h⟩ := hit_numbers V z1 G.lt.le (by omega : z < k - 1 + 1) (by omega) base target G.same_p G.same_D G.off G.low G.high he
  rw [if_pos G.lt] at h
  have l := G.right
  obtain ⟨-, c2, c3⟩ := h (by omega)
  have c2 := c2 l
  have c3 := c3 (by omega)
  have tu := W.turn (k - 1) (by omega)
  rw [e1, F.same_D (k - 1) (by omega)] at tu
  rw [e1] at c3
  have r := F.left
  omega

/-- `Board.pair` for a path -/
theorem pairW {j l : ℕ} {f : ℤ} (j1 : 1 ≤ j) (jl : j + 1 < l) (ln : l < n) (h : P.p l = P.p j + u f) :
    ∃ f', (f' - f) % 6 = 0 ∧ f' ≠ P.D j ∧ -2 ≤ f' - P.D (j - 1) ∧ f' - P.D (j - 1) ≤ 2 ∧ (f' < P.D j → 1 ≤ f' - P.D (l - 1) ∧ f' - P.D (l - 1) ≤ 5) ∧
      (P.D j < f' → 1 ≤ P.D (l - 1) - f' ∧ P.D (l - 1) - f' ≤ 5) ∧ -2 ≤ P.D l - f' ∧ P.D l - f' ≤ 2 := by
  obtain ⟨L, rfl⟩ : ∃ L, l = L + 1 := ⟨l - 1, by omega⟩
  obtain ⟨κ, k1, ⟨k2, k3⟩, k⟩ := hit_numbers (P := P) (g := g) (P.take j (by omega)) (i := j) (j := L) (by omega) le_rfl (by omega) ln.le base target (fun _ _ => rfl) (fun _ _ => rfl)
    (fun k a b => by omega) (fun k a => base k (by omega)) (fun k a => target k (by omega)) (e := f) h
  change -2 ≤ f + κ - P.D (j - 1) at k2
  change f + κ - P.D (j - 1) ≤ 2 at k3
  have ne : P.D j ≠ f + κ := fun q => by
    have s := P.step j (by omega)
    rw [q, u_congr (show (f + κ - f) % 6 = 0 by omega), ← h] at s
    exact P.simple (j + 1) (L + 1) (by omega) ln.le s
  rw [if_neg (lt_irrefl j)] at k
  obtain ⟨c1, c2, c3⟩ := k ne
  have c3 := c3 ln
  rw [Nat.add_sub_cancel]
  exact ⟨f + κ, by omega, ne.symm, k2, k3, c2, c1, c3⟩

/-- **the node at which a walk leaves to the left can be changed** -/
theorem OnLeft.shift (k1 : 1 ≤ k) (kn : k + 1 < n) (d0 : advance g (P.p 0) + 2 ≤ advance g (P.p k)) (d1 : advance g (P.p k) + 2 ≤ advance g (P.p n)) (L : OnLeft P g k q) :
    ∃ k', k' ≠ k ∧ 1 ≤ k' ∧ k' < n ∧ OnLeft P g k' q := by
  obtain ⟨m, V, F⟩ := L
  have lt := F.lt
  have tv := V.turn (k - 1) (by omega)
  have tp := P.turn (k - 1) (by omega)
  have e1 : k - 1 + 1 = k := by omega
  rw [e1, F.same_D (k - 1) (by omega)] at tv
  rw [e1] at tp
  have near : ∀ f : ℤ, advance g (P.p 0) ≤ advance g (P.p k + u f) ∧ advance g (P.p k + u f) ≤ advance g (P.p n) := fun f => by have := Board.adv_nb g (P.p k) f; omega
  have key : ∀ c : ℕ, ∀ f : ℤ, f = P.D k + 1 + c → f ≤ V.D k → (∀ j, j ≤ n → P.p j ≠ P.p k + u f) → (∀ k', k' ≤ n → OnLeft P g k' (P.p k + u f) → OnLeft P g k' q) →
      ∃ k', k' ≠ k ∧ 1 ≤ k' ∧ k' < n ∧ OnLeft P g k' q := by
    intro c
    induction c with
    | zero =>
      intro f hf fv off H
      have hf : P.D k = f - 1 := by push_cast at hf; omega
      have e : P.p (k + 1) + u (f + 1) = P.p k + u f := by rw [P.step k (by omega), hf, (u_base f).1]; abel
      have t := P.turn k (by omega)
      have b : P.D (k + 1) < f + 1 := by
        rcases lt_or_ge (P.D (k + 1)) (f + 1) with h | h
        · exact h
        · exact (off (k + 1 + 1) (by omega) (by rw [P.step (k + 1) (by omega), show P.D (k + 1) = f + 1 by omega, e])).elim
      have r := OnLeft.start (k := k + 1) (e := f + 1) base target (by omega) (by omega) (by rw [Nat.add_sub_cancel]; omega) b (fun j hj => by rw [e]; exact off j hj) (by rw [e]; exact (near f).1) (by rw [e]; exact (near f).2)
      rw [e] at r
      exact ⟨k + 1, by omega, by omega, by omega, H _ (by omega) r⟩
    | succ c ih =>
      intro f hf fv off H
      push_cast at hf
      have e : (P.p k + u (f - 1)) + u (f + 1) = P.p k + u f := by rw [(u_base f).1]; abel
      by_cases on : ∃ l, l ≤ n ∧ P.p l = P.p k + u (f - 1)
      swap
      · push_neg at on
        refine ih (f - 1) (by omega) (by omega) on fun k' hk r => H k' hk ?_
        have r := r.next hk (f + 1) (fun j hj => by rw [e]; exact off j hj) (by rw [e]; exact (near f).1) (by rw [e]; exact (near f).2)
        rw [e] at r; exact r
      obtain ⟨l, ln, hl⟩ := on
      have nb := Board.adv_nb g (P.p k) (f - 1)
      rw [← hl] at nb
      have l0 : 1 ≤ l := by
        by_contra h
        obtain rfl : l = 0 := by omega
        omega
      have l1 : l < n := by
        rcases ln.lt_or_eq with h | h
        · exact h
        · rw [h] at nb; omega
      have sl := P.step l l1
      have sb := back_step P (i := l - 1) (by omega)
      rw [show l - 1 + 1 = l by omega] at sb
      rcases lt_trichotomy k l with c1 | c1 | c1
      · have kl : k + 1 < l := by
          by_contra h
          obtain rfl : l = k + 1 := by omega
          have s := P.step k (by omega)
          rw [hl] at s
          exact u_ne (by omega) (add_left_cancel s)
        obtain ⟨f', p1, p2, p3, p4, p5, p6, p7, p8⟩ := pairW base target k1 kl l1 hl
        obtain rfl : f' = f - 1 := by omega
        have p6 := p6 (by omega)
        have e2 : P.p l + u (f + 1) = P.p k + u f := by rw [hl, e]
        have n1 : P.D l ≠ f + 1 := fun h => off (l + 1) (by omega) (by rw [sl, h, e2])
        have n2 : P.D (l - 1) ≠ f + 4 := fun h => off (l - 1) (by omega) (by rw [← sb, h, ← e2, u_congr (show (f + 4 + 3 - (f + 1)) % 6 = 0 by omega)])
        have r := OnLeft.start (k := l) (e := f + 1) base target l0 ln (by omega) (by omega) (fun j hj => by rw [e2]; exact off j hj) (by rw [e2]; exact (near f).1) (by rw [e2]; exact (near f).2)
        rw [e2] at r
        exact ⟨l, by omega, l0, l1, H l ln r⟩
      · subst c1
        exact (u_zero (left_eq_add.1 hl)).elim
      · have hl' : P.p k = P.p l + u (f + 2) := by rw [hl, (u_base f).2.1]; abel
        have lk : l + 1 < k := by
          by_contra h
          obtain rfl : k = l + 1 := by omega
          rw [Nat.add_sub_cancel] at tv tp
          rw [sl] at hl'
          exact u_ne (by omega) (add_left_cancel hl')
        obtain ⟨f', p1, p2, p3, p4, p5, p6, p7, p8⟩ := pairW base target l0 lk (by omega) hl'
        obtain rfl : f' = f - 4 := by omega
        have e2 : P.p l + u (f - 5) = P.p k + u f := by rw [hl, (u_base f).2.2.2.2.2.2]; abel
        have n1 : P.D l ≠ f - 5 := fun h => off (l + 1) (by omega) (by rw [sl, h, e2])
        have n2 : P.D (l - 1) ≠ f - 2 := fun h => off (l - 1) (by omega) (by rw [← sb, h, ← e2, u_congr (show (f - 2 + 3 - (f - 5)) % 6 = 0 by omega)])
        have p5' : P.D l < f - 4 := by
          by_contra h
          have := p5 (by omega); omega
        have r := OnLeft.start (k := l) (e := f - 5) base target l0 ln (by omega) (by omega) (fun j hj => by rw [e2]; exact off j hj) (by rw [e2]; exact (near f).1) (by rw [e2]; exact (near f).2)
        rw [e2] at r
        exact ⟨l, by omega, l0, l1, H l ln r⟩
  have s : V.p (k + 1) = P.p k + u (V.D k) := by rw [V.step k lt, F.same_p k le_rfl]
  have l := F.left
  refine key (V.D k - P.D k - 1).toNat (V.D k) (by omega) le_rfl (fun j hj => by rw [← s]; exact F.off (k + 1) (by omega) (by omega) j hj) fun k' hk r => ?_
  have all : ∀ d, k + 1 + d ≤ m → OnLeft P g k' (V.p (k + 1 + d)) := by
    intro d
    induction d with
    | zero => intro _; rw [Nat.add_zero, s]; exact r
    | succ d ih =>
      intro h
      have v := V.step (k + 1 + d) (by omega)
      have r := (ih (by omega)).next hk (V.D (k + 1 + d)) (fun j hj => by rw [← v]; exact F.off _ (by omega) (by omega) j hj) (by rw [← v]; exact F.low _ (by omega)) (by rw [← v]; exact F.high _ (by omega))
      rw [← v] at r; exact r
  have r := all (m - (k + 1)) (by omega)
  rw [show k + 1 + (m - (k + 1)) = m by omega, F.ends] at r
  exact r

/-- **no node is on both sides** -/
theorem side_left_right (k1 : 1 ≤ k) (kn : k + 1 < n) (d0 : advance g (P.p 0) + 2 ≤ advance g (P.p k)) (d1 : advance g (P.p k) + 2 ≤ advance g (P.p n)) (z1 : 1 ≤ z) (zn : z < n)
    (L : OnLeft P g k q) (R : OnRight P g z q) : False := by
  rcases lt_trichotomy k z with c | c | c
  · exact cross_gt base target k1 c zn L R
  · obtain ⟨k', a1, a2, a3, L'⟩ := L.shift base target k1 kn d0 d1
    rcases lt_or_gt_of_ne (show k' ≠ z by omega) with c' | c'
    · exact cross_gt base target a2 c' zn L' R
    · exact cross_lt base target z1 c' a3 L' R
  · exact cross_lt base target z1 c (by omega) L R
end

/-- **a neighbour on the left side is not right of the path** -/
theorem Board.left_out {B : Board} {m : ℕ} {e : ℤ} (am : B.a ≤ m) (mn : m + 1 < B.n) (d0 : advance B.g (B.Γ.p 0) + 2 ≤ advance B.g (B.Γ.p m)) (d1 : advance B.g (B.Γ.p m) + 2 ≤ advance B.g (B.Γ.p B.n))
    (e1 : B.Γ.D m < e) (e2 : e < B.Γ.D (m - 1) + 3) : ¬ B.Right (B.Γ.p m + u e) := by
  rintro ⟨z, z1, z2, R⟩
  have ap := B.a_pos
  have on := B.o_lt
  have tu := B.Γ.turn (m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega] at tu
  have nb := Board.adv_nb B.g (B.Γ.p m) e
  have off : ∀ j, j ≤ B.n → B.Γ.p j ≠ B.Γ.p m + u e := by
    obtain ⟨M, W, F⟩ := R
    exact fun j hj h => F.off M F.lt le_rfl j hj (h.trans F.ends.symm)
  exact side_left_right B.base B.target' (by omega) mn d0 d1 (by omega) (by omega) (OnLeft.start B.base B.target' (by omega) (by omega) (by omega) e1 off (by omega) (by omega)) R

end KagomeFront
#print axioms KagomeFront.side_left_right
#print axioms KagomeFront.Board.left_out
