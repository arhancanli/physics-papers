/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Raise4Val

/-! # The raise to 4: the whole invariant on the new board

The chain is cut at its LAST node `p a'` on the column `x = 0`; the part before it is the memory `A'`.  `Raised3` lists what the boards and the memory satisfy.  Elementary facts of the construction: all fields but the last three.
`grow`, `tip`, `mem` are the geometry: the right side passes to the new board on `x ≤ -1` and at the ends of the new chain on the column, and the memory is free of the hanging points on the left. -/

set_option maxHeartbeats 3200000

namespace KagomeFront

open Finset Win Pic Cost

structure Raised3 (x : ℕ → ℤ) (n : ℝ) (B t : Board) (A' : Past) (a' m : ℕ) : Prop where
  g : B.g = 3
  fine : B.Fine
  d0 : 0 ≤ B.Γ.D 0 ∧ B.Γ.D 0 ≤ 4
  back : ∀ i, i < B.a → B.Γ.D i = 1 ∨ B.Γ.D i = 2
  foot : ∃ j : ℕ, 1 ≤ j ∧ B.Γ.p B.a = kn x j
  le : B.a ≤ a'
  col : (B.Γ.p a').1 = 0 ∧ 1 ≤ (B.Γ.p a').2
  west : ∀ i, a' < i → i ≤ B.n → (B.Γ.p i).1 ≤ -1
  wide : ∀ v : ℤ × ℤ, (∀ j, av j v ≤ n + 1) → (B.Γ.p B.n).1 < v.1
  gt : t.g = 4
  fineT : t.Fine
  base : ∀ i, i < t.a → t.Γ.D i = 4
  len : t.o = t.a + m ∧ a' + m ≤ B.o
  chain : ∀ i, i ≤ m → t.Γ.p (t.a + i) = B.Γ.p (a' + i)
  ends : ∀ k, t.a ≤ k → k < t.o → t.Γ.D (k + 1) ≠ t.Γ.D k → (∃ k', a' < k' ∧ k' ≤ B.o ∧ t.Γ.fin k = B.Γ.p k') ∨ ∃ k', a' ≤ k' ∧ k' < B.o ∧ B.Γ.D (k' + 1) ≠ B.Γ.D k' ∧ t.Γ.fin k = B.Γ.fin k'
  e : A'.e = a' - B.a
  p : ∀ i, i ≤ A'.e → A'.p i = B.Γ.p (B.a + i)
  tg : ∀ i, i ≤ A'.e → A'.t i ≤ 2
  sec : ∀ i, i ≤ A'.e → InSec (A'.t i) (A'.p i)
  grow : ∀ v, (∀ j, av j v ≤ n + 1) → v.1 ≤ -1 → B.Right v → t.Right v
  tip : ∀ k, t.a ≤ k → k < t.o → t.Γ.D (k + 1) ≠ t.Γ.D k → (t.Γ.fin k).1 = 0 → B.Right (t.Γ.fin k) → t.Right (t.Γ.fin k)
  mem : ∀ V y, B.Right V → t.Right V → Star V y → ¬ PtFar n y → 0 < y.2 → y.1 ≤ -1 → MemFree A' y

/-- **the memory is a simple path** -/
theorem memS_raise_four {B : Board} {A' : Past} {a' : ℕ} (le : B.a ≤ a') (an : a' ≤ B.n) (e : A'.e = a' - B.a) (p : ∀ i, i ≤ A'.e → A'.p i = B.Γ.p (B.a + i)) : ∀ i j, i < j → j ≤ A'.e → A'.p i ≠ A'.p j := fun i j ij hj => by
  rw [p i (by omega), p j hj]; exact B.Γ.simple _ _ (by omega) (by omega)

section
variable {x : ℕ → ℤ} {w : ℤ}

/-- a sum in three pieces -/
theorem sum_split (f : ℕ → ℤ) {a b c n : ℕ} (h : n = a + (b + c)) : ∑ i ∈ range n, f i = ∑ i ∈ range a, f i + (∑ i ∈ range b, f (a + i) + ∑ i ∈ range c, f (a + (b + i))) := by
  subst h; rw [sum_range_add, sum_range_add]

theorem kf0 (x : ℕ → ℤ) (q : ℕ) : kf x (3 * q) = 3 * x q := by unfold kf; rw [show 3 * q / 3 = q by omega, show 3 * q % 3 = 0 by omega]; push_cast; ring
theorem kf1 (x : ℕ → ℤ) (q : ℕ) : kf x (3 * q + 1) = 2 * x q + x (q + 1) := by unfold kf; rw [show (3 * q + 1) / 3 = q by omega, show (3 * q + 1) % 3 = 1 by omega]; push_cast; ring
theorem kf2 (x : ℕ → ℤ) (q : ℕ) : kf x (3 * q + 2) = x q + 2 * x (q + 1) := by unfold kf; rw [show (3 * q + 2) / 3 = q by omega, show (3 * q + 2) % 3 = 2 by omega]; push_cast; ring

theorem kf_le (k : KLine x w) (m : ℕ) : kf x m ≤ kf x (m + 1) := by
  obtain ⟨q, s, hs, rfl⟩ : ∃ q s, s < 3 ∧ m = 3 * q + s := ⟨m / 3, m % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  have st := k.step q
  interval_cases s
  · rw [Nat.add_zero, kf0, kf1]; omega
  · rw [kf1, show 3 * q + 1 + 1 = 3 * q + 2 by rfl, kf2]; omega
  · rw [show 3 * q + 2 + 1 = 3 * (q + 1) by ring, kf2, kf0]; omega

theorem kf_add (k : KLine x w) {m : ℕ} : ∀ d, kf x m ≤ kf x (m + d)
  | 0 => le_rfl
  | d + 1 => (kf_add k d).trans (kf_le k (m + d))

theorem line_pos (k : KLine x w) : ∀ j, 0 ≤ x j
  | 0 => k.zero.ge
  | j + 1 => by have a := line_pos k j; have b := k.step j; omega

/-- a fine point on an edge whose ends are not right of `K'` is not right of `K'`; so it is neither `y` nor above it, if `y` is right of `K'` -/
theorem left_fine (k : KLine x w) {y v v' : ℤ × ℤ} (R : PtRight x y) (nb : Nb v v') (h0 : v.2 ≤ 0) (h0' : v'.2 ≤ 0) (l : y.2 ≤ 3 * v.2 + 3 → ∀ j : ℕ, v.2 = -(j : ℤ) → v.1 ≤ x j) (l' : y.2 ≤ 3 * v'.2 + 3 → ∀ j : ℕ, v'.2 = -(j : ℤ) → v'.1 ≤ x j) :
    ∀ r : ℤ, 0 ≤ r → r ≤ 3 → ¬ ((third v v' r).1 = y.1 ∧ y.2 ≤ (third v v' r).2) := by
  rintro r r0 r3 ⟨h1, h2⟩
  have nb := nb_cases nb
  have fr : (third v v' r).2 ≤ 3 * v.2 + 3 ∧ (third v v' r).2 ≤ 3 * v'.2 + 3 := by unfold third; dsimp only; interval_cases r <;> omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, v.2 = -(j : ℤ) := ⟨(-v.2).toNat, by omega⟩
  obtain ⟨j', hj'⟩ : ∃ j : ℕ, v'.2 = -(j : ℤ) := ⟨(-v'.2).toNat, by omega⟩
  have a := l (by omega) j hj
  have b := l' (by omega) j' hj'
  have key : ∃ m : ℕ, (third v v' r).2 = -(m : ℤ) ∧ (third v v' r).1 ≤ kf x m := by
    unfold third; dsimp only
    rcases (by omega : j' = j ∨ j = j' + 1 ∨ j' = j + 1) with q | q | q
    · subst q; refine ⟨3 * j', ?_, ?_⟩
      · interval_cases r <;> push_cast <;> omega
      · rw [kf0]; interval_cases r <;> omega
    · subst q; interval_cases r
      · exact ⟨3 * (j' + 1), by push_cast; push_cast at hj; omega, by rw [kf0]; omega⟩
      · exact ⟨3 * j' + 2, by push_cast; push_cast at hj; omega, by rw [kf2]; omega⟩
      · exact ⟨3 * j' + 1, by push_cast; push_cast at hj; omega, by rw [kf1]; omega⟩
      · exact ⟨3 * j', by push_cast; push_cast at hj; omega, by rw [kf0]; omega⟩
    · subst q; interval_cases r
      · exact ⟨3 * j, by push_cast; push_cast at hj'; omega, by rw [kf0]; omega⟩
      · exact ⟨3 * j + 1, by push_cast; push_cast at hj'; omega, by rw [kf1]; omega⟩
      · exact ⟨3 * j + 2, by push_cast; push_cast at hj'; omega, by rw [kf2]; omega⟩
      · exact ⟨3 * (j + 1), by push_cast; push_cast at hj'; omega, by rw [kf0]; omega⟩
  obtain ⟨m, e1, e2⟩ := key
  have q := R (m + ((-y.2).toNat - m)) (by omega)
  have := kf_add k (m := m) ((-y.2).toNat - m)
  omega

theorem star_end {V a b : ℤ × ℤ} (nb : Nb a b) (ha : a ≠ V) (hb : b ≠ V) {r : ℤ} (r0 : 0 ≤ r) (r3 : r ≤ 3) (s : Star V (third a b r)) : False := by
  have ha := ne_pair ha
  have hb := ne_pair hb
  have q := nb_cases nb
  unfold Star third at s
  dsimp only at s
  clear nb
  interval_cases r <;> omega

theorem star_near {n : ℝ} {V y : ℤ × ℤ} (far : ¬ PtFar n y) (s : Star V y) : ∀ j, av j V ≤ n + 1 := fun j => by
  have q : av j y ≤ 3 * n := by by_contra c; exact far ⟨j, not_le.1 c⟩
  have a : 3 * advance j V ≤ advance j y + 2 := by unfold Star at s; unfold advance adv; split_ifs <;> omega
  unfold av at q ⊢
  have a' : 3 * ((advance j V : ℤ) : ℝ) ≤ ((advance j y : ℤ) : ℝ) + 2 := by exact_mod_cast a
  linarith

theorem base_rows {B : Board} (back : ∀ i, i < B.a → B.Γ.D i = 1 ∨ B.Γ.D i = 2) : ∀ d, d ≤ B.a → (B.Γ.p (B.a - d)).2 = (B.Γ.p B.a).2 - d
  | 0, _ => by simp
  | d + 1, h => by
    have ih := base_rows back d (by omega)
    have st := B.Γ.step (B.a - (d + 1)) (by have := B.a_le; have := B.o_lt; omega)
    rw [show B.a - (d + 1) + 1 = B.a - d by omega] at st
    rw [st, Prod.snd_add] at ih
    have : (u (B.Γ.D (B.a - (d + 1)))).2 = 1 := by rcases back (B.a - (d + 1)) (by omega) with e | e <;> rw [e] <;> decide
    push_cast; omega

variable {n : ℝ} {A A' : Past} {B t : Board} {L : Set (ℤ × ℤ)} {a' m : ℕ}

/-- **no later circuit goes round a point that hangs on the old right side and has `x ≥ -2/3`** -/
theorem noCurve_raise (k : KLine x w) (n1 : 2097152 ≤ n) (inv : InvW x n 3 A B L) (R : Raised3 x n B t A' a' m) {V y : ℤ × ℤ} (rV : B.Right V) (s : Star V y) (nf : ¬ PtFar n y) (pr : PtRight x y) (y2 : -2 ≤ y.1)
    (nofin : ∀ k, t.a ≤ k → k < t.o → t.Γ.D (k + 1) ≠ t.Γ.D k → ∀ r : ℤ, 0 ≤ r → r ≤ 3 → third (t.Γ.p (k + 1)) (t.Γ.fin k) r ≠ y) : NoCurve x n A' t y := by
  classical
  have on := B.o_lt
  have ton := t.o_lt
  have al := R.fineT.a_lt
  have le := R.le
  obtain ⟨ln1, ln2⟩ := R.len
  have offV : ∀ j, j ≤ B.n → B.Γ.p j ≠ V := by
    obtain ⟨y₀, -, -, m₀, W, F⟩ := rV
    exact fun j hj e => F.off m₀ F.lt le_rfl j hj (e.trans F.ends.symm)
  have offP : OffP B.Γ y := star_off offV s
  obtain ⟨jA, jA1, hA⟩ := R.foot
  have rowA : (B.Γ.p B.a).2 ≤ -1 := by rw [hA]; change -(jA : ℤ) ≤ -1; omega
  have y5 : -(y.2 : ℝ) ≤ 3 * n := by
    by_contra c
    refine nf ⟨5, ?_⟩
    unfold av; rw [(adv_xy y).2.2.2.2.2]; push_cast; exact not_le.1 c
  have free0 : ∀ a b : ℤ × ℤ, (∀ r : ℤ, 0 ≤ r → r ≤ 3 → ¬ ((third a b r).1 = y.1 ∧ y.2 ≤ (third a b r).2)) → eu y a b = 0 := fun a b h => eu_zero fun r r0 r3 e => by by_contra c; exact h r r0 r3 ⟨e, by omega⟩
  have west0 : ∀ a b : ℤ × ℤ, a.1 ≤ -1 → b.1 ≤ -1 → ∀ r : ℤ, 0 ≤ r → r ≤ 3 → ¬ ((third a b r).1 = y.1 ∧ y.2 ≤ (third a b r).2) := fun a b ha hb r r0 r3 h => by
    have h := h.1; unfold third at h; dsimp only at h; interval_cases r <;> omega
  -- the base path
  have base0 : ∀ i, i < B.a → ∀ r : ℤ, 0 ≤ r → r ≤ 3 → ¬ ((third (B.Γ.p i) (B.Γ.p (i + 1)) r).1 = y.1 ∧ y.2 ≤ (third (B.Γ.p i) (B.Γ.p (i + 1)) r).2) := fun i hi => by
    have rw1 : ∀ i, i ≤ B.a → (B.Γ.p i).2 ≤ 0 := fun i hi => by have := base_rows R.back (B.a - i) (by omega); rw [show B.a - (B.a - i) = i by omega] at this; omega
    have lf : ∀ i, i ≤ B.a → y.2 ≤ 3 * (B.Γ.p i).2 + 3 → ∀ j : ℕ, (B.Γ.p i).2 = -(j : ℤ) → (B.Γ.p i).1 ≤ x j := fun i hi h j hj => by
      refine inv.base (by norm_num) le_rfl i hi j hj ?_
      have h' : 3 * (j : ℤ) ≤ -y.2 + 3 := by omega
      have h' : 3 * (j : ℝ) ≤ -(y.2 : ℝ) + 3 := by exact_mod_cast h'
      linarith
    exact left_fine k pr (B.Γ.nb (by omega)) (rw1 i hi.le) (rw1 (i + 1) hi) (lf i hi.le) (lf (i + 1) hi)
  have tot : ∑ i ∈ range B.n, eu y (B.Γ.p i) (B.Γ.p (i + 1)) = 0 := up_sum R.g R.d0 rV s (R.wide V (star_near nf s)) fun e => by
    by_contra c
    refine base0 0 (by have := B.a_pos; omega) 0 le_rfl (by norm_num) ⟨?_, ?_⟩ <;> unfold third <;> dsimp only <;> omega
  let c : ℕ → ℤ × ℤ := fun i => B.Γ.p (B.a + i)
  let Sg : ℕ → ℤ := fun j => ∑ i ∈ range j, eu y (c i) (c (i + 1))
  obtain ⟨N, hN⟩ : ∃ N, N = a' - B.a := ⟨_, rfl⟩
  have eN : A'.e = N := by rw [R.e, hN]
  have cN : c N = B.Γ.p a' := by change B.Γ.p (B.a + N) = _; rw [show B.a + N = a' by omega]
  have cN1 : c (N + 1) = B.Γ.p (a' + 1) := by change B.Γ.p (B.a + (N + 1)) = _; rw [show B.a + (N + 1) = a' + 1 by omega]
  have S0 : Sg 0 = 0 := by simp [Sg]
  have Ss : ∀ j, Sg (j + 1) = Sg j + eu y (c j) (c (j + 1)) := fun j => by change ∑ i ∈ range (j + 1), _ = _; rw [sum_range_succ]
  have S1 : Sg (N + 1) = 0 := by
    have sp := sum_split (fun i => eu y (B.Γ.p i) (B.Γ.p (i + 1))) (a := B.a) (b := N + 1) (c := B.n - a' - 1) (n := B.n) (by omega)
    beta_reduce at sp
    have z' : ∑ i ∈ range B.a, eu y (B.Γ.p i) (B.Γ.p (i + 1)) = 0 := sum_eq_zero fun i hi => free0 _ _ (base0 i (mem_range.1 hi))
    have z : ∑ i ∈ range (B.n - a' - 1), eu y (B.Γ.p (B.a + (N + 1 + i))) (B.Γ.p (B.a + (N + 1 + i) + 1)) = 0 := sum_eq_zero fun i hi => by
      have hi := mem_range.1 hi
      exact free0 _ _ (west0 _ _ (R.west _ (by omega) (by omega)) (R.west _ (by omega) (by omega)))
    change ∑ i ∈ range (N + 1), eu y (B.Γ.p (B.a + i)) (B.Γ.p (B.a + i + 1)) = 0
    linarith
  have rt : ∀ i, 1 ≤ i → i ≤ N → NodeRight x (c i) := fun i i1 hi => inv.right le_rfl _ (Or.inl ⟨B.a + i, by omega, by omega, rfl⟩)
  let Cn : ℕ → Prop := fun k => t.a ≤ k ∧ k < t.o ∧ t.Γ.D (k + 1) ≠ t.Γ.D k
  have finR : ∀ k, Cn k → NodeRight x (t.Γ.fin k) := fun k ⟨h1, h2, h3⟩ => by
    rcases R.ends k h1 h2 h3 with ⟨k', q1, q2, e⟩ | ⟨k', q1, q2, q3, e⟩ <;> rw [e]
    · exact inv.right le_rfl _ (Or.inl ⟨k', by omega, q2, rfl⟩)
    · exact inv.right le_rfl _ (Or.inr ⟨k', by omega, q2, q3, rfl⟩)
  have finC : ∀ k, Cn k → ∀ i, i ≤ N → t.Γ.fin k ≠ c i := fun k ⟨h1, h2, h3⟩ i hi => by
    rcases R.ends k h1 h2 h3 with ⟨k', q1, q2, e⟩ | ⟨k', q1, q2, q3, e⟩ <;> rw [e]
    · exact (B.Γ.simple _ _ (by omega) (by omega)).symm
    · exact (R.fine.ends_ k' (by omega) (by omega) q3 _ (by omega)).symm
  have finP : ∀ k, Cn k → ∀ i, i ≤ t.n → t.Γ.p i ≠ t.Γ.fin k := fun k ⟨h1, h2, h3⟩ i hi => R.fineT.ends_ k h1 (by omega) h3 i hi
  have finU : ∀ k k', Cn k → Cn k' → t.Γ.fin k = t.Γ.fin k' → k = k' := fun k k' ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩ e => by
    rcases lt_trichotomy k k' with q | q | q
    · exact absurd e (R.fineT.ends_ne k k' h1 q (by omega) h3 h3')
    · exact q
    · exact absurd e.symm (R.fineT.ends_ne k' k h1' q (by omega) h3' h3)
  let Φ : ℤ × ℤ → ℤ := fun v => if h : ∃ i, i ≤ N ∧ v = c i then Sg h.choose else if h : ∃ k, Cn k ∧ v = t.Γ.fin k then eu y (t.Γ.p (h.choose + 1)) v else 0
  have Φc : ∀ i, i ≤ N → Φ (c i) = Sg i := fun i hi => by
    have h : ∃ j, j ≤ N ∧ c i = c j := ⟨i, hi, rfl⟩
    have e : B.a + i = B.a + h.choose := p_ne (by omega) (by have := h.choose_spec.1; omega) h.choose_spec.2
    change (if h : ∃ j, j ≤ N ∧ c i = c j then Sg h.choose else _) = _
    rw [dif_pos h, show h.choose = i by omega]
  have Φf : ∀ k, Cn k → Φ (t.Γ.fin k) = eu y (t.Γ.p (k + 1)) (t.Γ.fin k) := fun k hk => by
    have h1 : ¬ ∃ i, i ≤ N ∧ t.Γ.fin k = c i := fun ⟨i, hi, e⟩ => finC k hk i hi e
    have h : ∃ k', Cn k' ∧ t.Γ.fin k = t.Γ.fin k' := ⟨k, hk, rfl⟩
    have e := finU _ _ hk h.choose_spec.1 h.choose_spec.2
    change (if h : ∃ i, i ≤ N ∧ t.Γ.fin k = c i then Sg h.choose else if h : ∃ k', Cn k' ∧ t.Γ.fin k = t.Γ.fin k' then eu y (t.Γ.p (h.choose + 1)) (t.Γ.fin k) else 0) = _
    rw [dif_neg h1, dif_pos h, ← e]
  have Φ0 : ∀ v, (∀ i, i ≤ N → v ≠ c i) → (∀ k, Cn k → v ≠ t.Γ.fin k) → Φ v = 0 := fun v h1 h2 => by
    change (if h : ∃ i, i ≤ N ∧ v = c i then Sg h.choose else if h : ∃ k', Cn k' ∧ v = t.Γ.fin k' then eu y (t.Γ.p (h.choose + 1)) v else 0) = _
    rw [dif_neg (fun ⟨i, hi, e⟩ => h1 i hi e), dif_neg (fun ⟨k, hk, e⟩ => h2 k hk e)]
  have Φch : ∀ i, 1 ≤ i → i ≤ m → Φ (t.Γ.p (t.a + i)) = 0 := fun i i1 hi => Φ0 _ (fun j hj e => by
    rw [R.chain i hi] at e; exact B.Γ.simple (B.a + j) (a' + i) (by omega) (by omega) e.symm) fun k hk => finP k hk _ (by omega)
  -- a node that is not right of `K'`
  have Φl : ∀ v, ¬ NodeRight x v → Φ v = 0 := fun v h => by
    by_cases q : ∃ i, i ≤ N ∧ v = c i
    · obtain ⟨i, hi, rfl⟩ := q
      rcases Nat.eq_zero_or_pos i with rfl | i1
      · rw [Φc 0 hi, S0]
      · exact absurd (rt i i1 hi) h
    · exact Φ0 v (fun i hi e => q ⟨i, hi, e⟩) fun k hk e => h (by rw [e]; exact finR k hk)
  have knN : ∀ j, ¬ NodeRight x (kn x j) := fun j h => lt_irrefl _ (h j rfl)
  have z1 : (1 : ℝ) ≤ n / 2097152 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have lateC : ∀ v, LateZ x n v → (v.1 ≤ -1 ∧ v.1 + v.2 ≤ -1) ∨ v ∈ NearK x := fun v h => by
    rcases h with ⟨h1, h2⟩ | ⟨-, h⟩
    · left
      have q1 := z1.trans h1; have q2 := z1.trans h2
      unfold av at q1 q2; rw [(adv_xy v).2.2.2.1] at q1; rw [(adv_xy v).2.2.2.2.1] at q2
      have q1 : (1 : ℤ) ≤ -v.1 := by exact_mod_cast q1
      have q2 : (1 : ℤ) ≤ -v.1 - v.2 := by exact_mod_cast q2
      omega
    · exact Or.inr h
  have nearL : ∀ v, v ∈ NearK x → v.2 ≤ -1 ∧ ∀ j : ℕ, v.2 = -(j : ℤ) → v.1 ≤ x j := fun v ⟨h1, h⟩ => ⟨h1, fun j hj => by
    rcases h with h | ⟨b, rfl⟩
    · exact (h j hj).le
    · obtain rfl : b = j := by have hj : -(b : ℤ) = -(j : ℤ) := hj; omega
      exact le_rfl⟩
  have Φz : ∀ v, LateZ x n v → Φ v = 0 := fun v h => by
    rcases lateC v h with ⟨q1, q2⟩ | q
    · by_cases h : ∃ i, i ≤ N ∧ v = c i
      · exfalso
        obtain ⟨i, hi, rfl⟩ := h
        have sc := insec_xy (R.sec i (by omega))
        have tg := R.tg i (by omega)
        rw [R.p i (by omega)] at sc
        change (c i).1 ≤ -1 at q1
        change (A'.t i = 0 ∧ 1 ≤ (c i).1 ∧ (c i).2 ≤ -1) ∨ (A'.t i = 1 ∧ 1 ≤ (c i).1 ∧ 1 ≤ (c i).1 + (c i).2) ∨ (A'.t i = 2 ∧ 1 ≤ (c i).1 + (c i).2 ∧ 1 ≤ (c i).2) ∨ (A'.t i = 3 ∧ _) ∨ _ at sc
        rcases sc with sc | sc | sc | sc | sc <;> omega
      · by_cases h' : ∃ k, Cn k ∧ v = t.Γ.fin k
        · obtain ⟨k, hk, rfl⟩ := h'
          obtain ⟨i, hi⟩ : ∃ i, k = t.a + i := ⟨k - t.a, by have := hk.1; omega⟩
          have k2 := hk.2.1
          rw [Φf k hk]
          refine free0 _ _ (west0 _ _ ?_ q1)
          rw [hi, show t.a + i + 1 = t.a + (i + 1) by ring, R.chain (i + 1) (by omega)]
          exact R.west _ (by omega) (by omega)
        · exact Φ0 v (fun i hi e => h ⟨i, hi, e⟩) fun k hk e => h' ⟨k, hk, e⟩
    · refine Φl v fun nr => ?_
      obtain ⟨h1, h2⟩ := nearL v q
      have a := nr (-v.2).toNat (by omega)
      have b := h2 (-v.2).toNat (by omega)
      omega
  have all : ∀ a b, cutZ x n A' t a b → Nb a b ∧ Φ b = Φ a + eu y a b ∧ ∀ r : ℤ, 0 ≤ r → r ≤ 3 → third a b r ≠ y := by
    have low : ∀ a b, Nb a b → Φ a = 0 → Φ b = 0 → (∀ r : ℤ, 0 ≤ r → r ≤ 3 → ¬ ((third a b r).1 = y.1 ∧ y.2 ≤ (third a b r).2)) → Nb a b ∧ Φ b = Φ a + eu y a b ∧ ∀ r : ℤ, 0 ≤ r → r ≤ 3 → third a b r ≠ y := fun a b nb f1 f2 h =>
      ⟨nb, by rw [f1, f2, free0 a b h]; rfl, fun r r0 r3 e => h r r0 r3 (by rw [e]; exact ⟨rfl, le_rfl⟩)⟩
    rintro a b ((⟨j, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩) | ⟨k₀, k1, k2, h⟩ | ⟨nb, la, lb⟩)
    · have nb : Nb (kn x (j + 1)) (kn x j) := nb_of (by have := k.step j; unfold kn; dsimp only; push_cast; omega)
      have lk : ∀ i, ∀ j' : ℕ, (kn x i).2 = -(j' : ℤ) → (kn x i).1 ≤ x j' := fun i j' e => by
        obtain rfl : i = j' := by have e : -(i : ℤ) = -(j' : ℤ) := e; omega
        exact le_rfl
      exact low _ _ nb (Φl _ (knN _)) (Φl _ (knN _)) (left_fine k pr nb (by change -((j + 1 : ℕ) : ℤ) ≤ 0; push_cast; omega) (by change -(j : ℤ) ≤ 0; omega) (fun _ => lk _) fun _ => lk _)
    · rw [R.p i hi.le, R.p (i + 1) hi]
      refine ⟨B.Γ.nb (by omega), ?_, fun r r0 r3 => offP _ (by omega) r r0 r3⟩
      change Φ (c (i + 1)) = Φ (c i) + eu y (c i) (c (i + 1))
      rw [Φc i (by omega), Φc (i + 1) (by omega)]; exact Ss i
    · obtain ⟨i, rfl⟩ : ∃ i, k₀ = t.a + i := ⟨k₀ - t.a, by omega⟩
      have f1 := Φch (i + 1) (by omega) (by omega)
      have w1 : (t.Γ.p (t.a + i + 1)).1 ≤ -1 := by rw [show t.a + i + 1 = t.a + (i + 1) by ring, R.chain (i + 1) (by omega)]; exact R.west _ (by omega) (by omega)
      rcases h with ⟨rfl, rfl⟩ | ⟨ne, rfl, rfl⟩
      · refine ⟨t.Γ.nb (by omega), ?_, fun r r0 r3 => ?_⟩
        · rw [show t.a + i + 1 = t.a + (i + 1) by ring, f1]
          rcases Nat.eq_zero_or_pos i with rfl | i1
          · rw [R.chain 0 (by omega), R.chain (0 + 1) (by omega), Nat.add_zero, ← cN, show a' + (0 + 1) = a' + 1 by ring, ← cN1, Φc N le_rfl, ← Ss, S1]
          · have w0 : (t.Γ.p (t.a + i)).1 ≤ -1 := by rw [R.chain i (by omega)]; exact R.west _ (by omega) (by omega)
            have z := free0 _ _ (west0 _ _ w0 w1)
            rw [show t.a + i + 1 = t.a + (i + 1) by ring] at z
            rw [Φch i i1 (by omega), z]; rfl
        · rw [show t.a + i + 1 = t.a + (i + 1) by ring, R.chain i (by omega), R.chain (i + 1) (by omega)]; exact offP (a' + i) (by omega) r r0 r3
      · refine ⟨⟨t.Γ.D (t.a + i), rfl⟩, ?_, fun r r0 r3 => nofin _ k1 k2 ne r r0 r3⟩
        rw [Φf _ ⟨k1, k2, ne⟩, show t.a + i + 1 = t.a + (i + 1) by ring, f1, zero_add]
    · refine low a b nb (Φz a la) (Φz b lb) ?_
      have nb' := nb_cases nb
      have side : ∀ v, (v.1 ≤ -1 ∧ v.1 + v.2 ≤ -1) ∨ v ∈ NearK x → ∀ j : ℕ, v.2 = -(j : ℤ) → v.1 ≤ x j := fun v h j hj => by
        rcases h with h | h
        · have := line_pos k j; omega
        · exact (nearL v h).2 j hj
      rcases lateC a la with p1 | p1 <;> rcases lateC b lb with p2 | p2
      · exact west0 a b p1.1 p2.1
      · have := (nearL b p2).1
        exact left_fine k pr nb (by omega) (by omega) (fun _ => side a (Or.inl p1)) fun _ => side b (Or.inr p2)
      · have := (nearL a p1).1
        exact left_fine k pr nb (by omega) (by omega) (fun _ => side a (Or.inr p1)) fun _ => side b (Or.inl p2)
      · exact left_fine k pr nb (by have := (nearL a p1).1; omega) (by have := (nearL b p2).1; omega) (fun _ => side a (Or.inr p1)) fun _ => side b (Or.inr p2)
  intro M q M1 cl E
  exact pot_cu (Φ := Φ) (fun a b h => ⟨(all a b h).1, (all a b h).2.1⟩) (fun a b h => (all a b h).2.2) M1 cl E

/-- **the raise to 4: the whole invariant** -/
theorem inv_raise_three (k : KLine x w) (n1 : 2097152 ≤ n) (inv : InvW x n 3 A B L) (R : Raised3 x n B t A' a' m) (mo : MemOut x A') : InvW x n 4 A' t L := by
  have on := B.o_lt
  have ton := t.o_lt
  have al := R.fineT.a_lt
  have le := R.le
  have a1 := t.a_pos
  obtain ⟨ln1, ln2⟩ := R.len
  have eN := R.e
  refine ⟨?_, fun q => absurd q (by norm_num), fun q => absurd q (by norm_num), fun _ q => absurd q (by norm_num), fun q => absurd q (by norm_num), fun _ => ?_, fun _ => R.tg, fun _ i i1 hi => ?_, fun _ => mo, fun _ i hi v hv => ?_, fun _ y hy => ?_⟩
  · have a := t.Γ.turn (t.a - 1) (by omega)
    rw [show t.a - 1 + 1 = t.a by omega, R.base (t.a - 1) (by omega)] at a
    unfold Board.Low; rw [R.gt]; omega
  · have := R.chain 0 (Nat.zero_le _)
    rw [Nat.add_zero, Nat.add_zero] at this; rw [this]; exact R.col
  · rw [R.p i hi]; exact inv.right le_rfl _ (Or.inl ⟨B.a + i, by omega, by omega, rfl⟩)
  · rw [R.p i hi]
    rcases hv with ⟨j, j1, j2, rfl⟩ | ⟨j, j1, j2, ne, rfl⟩
    · obtain ⟨i', rfl⟩ : ∃ i', j = t.a + i' := ⟨j - t.a, by omega⟩
      rw [R.chain i' (by omega)]; exact B.Γ.simple _ _ (by omega) (by omega)
    · rcases R.ends j j1 j2 ne with ⟨k', q1, q2, e⟩ | ⟨k', q1, q2, q3, e⟩ <;> rw [e]
      · exact B.Γ.simple _ _ (by omega) (by omega)
      · exact R.fine.ends_ k' (by omega) (by omega) q3 _ (by omega)
  · by_cases nf : PtFar n y
    · exact Or.inl nf
    rcases inv.lostR le_rfl y hy with q | ⟨pr, hh⟩
    · exact Or.inl q
    refine Or.inr ?_
    have pos : y.2 ≤ 0 → 1 ≤ y.1 := fun h => by
      have a := pr (-y.2).toNat (by omega)
      have b := kf_add k (m := 0) (-y.2).toNat
      rw [Nat.zero_add, show kf x 0 = 3 * x 0 from kf0 x 0, k.zero] at b; omega
    obtain ⟨V, rV, sV, ht⟩ : ∃ V, B.Right V ∧ Star V y ∧ (y.2 < 0 ∨ ∃ (X : ℤ × ℤ) (e : ℤ), V = X + u e ∧ (y = third X (X + u e) 1 ∨ y = third X (X + u e) 2)) := by
      rcases hh with ⟨X, e, r, a⟩ | ⟨h0, X, r, a⟩
      · exact ⟨_, r, star_edge a, Or.inr ⟨X, e, rfl, a⟩⟩
      · exact ⟨X, r, star_star a, Or.inl h0⟩
    have offV : ∀ j, j ≤ B.n → B.Γ.p j ≠ V := by
      obtain ⟨y₀, -, -, m₀, W, F⟩ := rV
      exact fun j hj e => F.off m₀ F.lt le_rfl j hj (e.trans F.ends.symm)
    have finW : ∀ j, t.a ≤ j → j < t.o → (t.Γ.p (j + 1)).1 ≤ -1 ∧ (t.Γ.fin j).1 ≤ 0 ∧ t.Γ.p (j + 1) ≠ V := fun j j1 j2 => by
      obtain ⟨i, rfl⟩ : ∃ i, j = t.a + i := ⟨j - t.a, by omega⟩
      have e := R.chain (i + 1) (by omega)
      rw [show t.a + (i + 1) = t.a + i + 1 by ring] at e
      have a := R.west (a' + (i + 1)) (by omega) (by omega)
      have b := u_cmp (t.Γ.D (t.a + i))
      refine ⟨by rw [e]; exact a, ?_, by rw [e]; exact offV _ (by omega)⟩
      unfold Walk.fin; rw [Prod.fst_add, e]; omega
    rcases lt_or_ge y.1 0 with neg | nn
    · have y2 : 0 < y.2 := by by_contra c; have := pos (by omega); omega
      obtain ⟨X, e, rfl, a⟩ := ht.resolve_left (by omega)
      have left : t.Right (X + u e) → NoCurve x n A' t y ∨ PtLeftM A' x y ∧ (HangR 4 t y ∨ 4 = 6 ∧ y.2 < 3 * (t.Γ.p t.n).2) := fun r =>
        Or.inr ⟨Or.inr ⟨y2, by omega, R.mem _ y rV r sV nf y2 (by omega)⟩, Or.inl ⟨X, e, r, fun h => absurd h (by norm_num), a⟩⟩
      by_cases w1 : (X + u e).1 ≤ -1
      · exact left (R.grow _ (star_near nf sV) w1 rV)
      have v0 : (X + u e).1 = 0 := by unfold Star at sV; omega
      by_cases f : ∃ j, t.a ≤ j ∧ j < t.o ∧ t.Γ.D (j + 1) ≠ t.Γ.D j ∧ ∃ r : ℤ, 0 ≤ r ∧ r ≤ 3 ∧ third (t.Γ.p (j + 1)) (t.Γ.fin j) r = y
      · obtain ⟨j, j1, j2, ne, r, r0, r3, ey⟩ := f
        have eV : t.Γ.fin j = X + u e := by
          by_contra c
          exact star_end (show Nb (t.Γ.p (j + 1)) (t.Γ.fin j) from ⟨t.Γ.D j, rfl⟩) (finW j j1 j2).2.2 c r0 r3 (by rw [ey]; exact sV)
        refine left ?_
        rw [← eV]; exact R.tip j j1 j2 ne (by rw [eV]; exact v0) (by rw [eV]; exact rV)
      · exact Or.inl (noCurve_raise k n1 inv R rV sV nf pr (by unfold Star at sV; omega) fun j j1 j2 ne r r0 r3 ey => f ⟨j, j1, j2, ne, r, r0, r3, ey⟩)
    · refine Or.inl (noCurve_raise k n1 inv R rV sV nf pr (by omega) fun j j1 j2 ne r r0 r3 ey => ?_)
      obtain ⟨w1, w2, -⟩ := finW j j1 j2
      have e1 := congrArg Prod.fst ey
      have e2 := congrArg Prod.snd ey
      unfold third at e1 e2; dsimp only at e1 e2
      have r3' : r = 3 := by by_contra c; interval_cases r <;> omega
      subst r3'
      rcases ht with h | ⟨X, e, rfl, a⟩
      · have := pos h.le; omega
      · have q := u_cmp e
        rcases a with rfl | rfl <;> unfold third at e1 e2 nn <;> simp only [Prod.fst_add, Prod.snd_add] at e1 e2 nn <;> omega
end

end KagomeFront

#print axioms KagomeFront.memS_raise_four
#print axioms KagomeFront.noCurve_raise
#print axioms KagomeFront.inv_raise_three
