/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.RegPhase
import KagomeFront.LastState
import KagomeFront.SeesArmLeft
import KagomeFront.NotLegalMain
import KagomeFront.LegalFirst
import KagomeFront.FrontUnit
import KagomeFront.LeftPlan

/-! # Step (f): `LastGeo`

The new path is the old one, cut off where it meets the new target line; behind it the old plan runs straight down.  `CutOff.right`: what was on the right and is not below the line stays on the right: where the way goes below the line, a piece of the line replaces it
(the part of the line west of the path: `west`, `along`).  **`last_geo`**: `LastGeo`, for every invariant that survives the cut (`hI`).  `lastK_stateD`: `lastK_state` (LastState.lean) with two more conclusions. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

section state
variable {c : Params} {K Kf : ℝ} {Λ Λ' : Law} {x : ℕ → ℤ} {w W : ℤ} {ι : Type} [Fintype ι] {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ}

theorem lastK_stateD (Rm : Room c K Kf) (P : Fare f η) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (k : KLine x w) (hW : w + 6 ≤ W) (w2 : 27 + (w : ℝ) ≤ c.K₂) (b1 : K / c.η + 1 ≤ c.n / 1048576) (b2 : 9 + c.K₂ + w ≤ c.n / 4)
    {C : Coins (State c K Kf (lawK c K Kf (lawF f c.n) x W)) ι} (s : State c K Kf (lawK c K Kf (lawF f c.n) x W)) (p5 : s.ph = 5) (ns : ¬ s.start) (tn : s.turn) (sf : (ruleOf C).safe c s) (S : (ruleOf C).Sector c s) (d : Due s) :
    ∃ t : State c K Kf (lawK c K Kf (lawF f c.n) x W), LastMove s t ∧ t.mark.past = s.mark.past ∧ t.mark.lost = s.mark.lost ∧ t.clock = s.clock ∧ t.tag = s.tag ∧ (∀ i, t.B.Γ.p i = s.B.Γ.p i) ∧ t.B.n ≤ s.B.n ∧
      ∃ T : ℕ, 9 ≤ T ∧ (t.B.Γ.p t.B.n).2 = -(T : ℤ) ∧ x (T - 9) + 9 ≤ (t.B.Γ.p t.B.n).1 ∧ (∀ i, t.B.Γ.D i = s.B.Γ.D i) ∧ ∀ i, t.B.n ≤ i + 1 → i < s.B.n → s.B.Γ.D i = 5 := by
  have hη0 := Rm.η
  have on := s.B.o_lt
  have ao := s.B.a_le
  obtain ⟨L1, -, L3, L4, L5, -, -⟩ := s.legal
  obtain ⟨m1, -, m3, m4, m5, m6, -⟩ := L1 (by omega)
  obtain ⟨t1, -, t3, -⟩ := L5 ns p5
  have far := L4 ns (by omega)
  have g5 : s.B.g = 5 := by rw [s.dir_eq, if_pos (by omega), p5]; rfl
  have w0 : 0 ≤ w := by have := (k.mid 0).1; rw [k.zero] at this; push_cast at this; omega
  have w0' : (0 : ℝ) ≤ w := by exact_mod_cast w0
  obtain ⟨V, hV0, hV1, near⟩ : ∃ V : ℤ, 0 ≤ V ∧ (V : ℝ) ≤ c.K₂ ∧ -2 * (s.B.Γ.p s.B.o).1 - (s.B.Γ.p s.B.o).2 ≤ V :=
    ⟨⌊c.K₂⌋, Int.le_floor.2 (by push_cast; linarith), Int.floor_le _, Int.le_floor.2 (t3 (t1.1 tn))⟩
  have a5 : ∀ v : ℤ × ℤ, advance 5 v = -v.2 := fun v => by simp [advance, adv]
  -- the excess of the plan over its last ray
  have cost := s.cost_ge ns (by omega)
  have ln0 := (s.B.Γ.lip 5 s.B.o (s.B.n - s.B.o) (by omega)).2
  rw [show s.B.o + (s.B.n - s.B.o) = s.B.n by omega, Nat.cast_sub on.le] at ln0
  have tp := s.B.le_top ao le_rfl
  rw [g5] at tp
  have rd : s.B.rr = advance 5 (s.B.Γ.p s.B.n) - s.B.top := by rw [← g5]; rfl
  have rn : ((s.B.rr : ℤ) : ℝ) ≤ (s.B.n : ℝ) - s.B.o := by
    have : s.B.rr ≤ (s.B.n : ℤ) - s.B.o := by omega
    exact_mod_cast this
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = s.V - c.η * ((s.B.rr : ℤ) : ℝ) := ⟨_, rfl⟩
  have XK : 0 ≤ X + K := by have := mul_le_mul_of_nonneg_left rn hη0.le; linarith
  obtain ⟨R, hR1, hR2⟩ : ∃ R : ℕ, (X + K) / c.η ≤ R ∧ (R : ℝ) ≤ (X + K) / c.η + 1 := ⟨⌈(X + K) / c.η⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (div_nonneg XK hη0.le)).le⟩
  have few : (s.B.n : ℤ) - s.B.o - s.B.rr ≤ R := by
    have : (s.B.n : ℝ) - s.B.o - ((s.B.rr : ℤ) : ℝ) ≤ (X + K) / c.η := by rw [le_div_iff₀ hη0]; linarith
    exact_mod_cast this.trans hR1
  have K0 := div_nonneg Rm.K0 hη0.le
  have Rn : (R : ℝ) ≤ c.n / 524288 := by
    have q : X / c.η ≤ c.n / 2097152 := by rw [div_le_iff₀ hη0]; have := d.1; rw [← hX] at this; linarith
    rw [add_div] at hR2
    linarith
  have deep : (s.B.Γ.p s.B.o).2 ≤ -(R : ℤ) := by
    have q := (S (by change s.ph ≤ 5; omega)).2
    rw [dir_g, g5] at q
    have q := Rn.trans q
    change (R : ℝ) ≤ ((advance 5 (s.B.Γ.p s.B.o) : ℤ) : ℝ) at q
    rw [a5] at q
    have q : (R : ℤ) ≤ -(s.B.Γ.p s.B.o).2 := by exact_mod_cast q
    omega
  have room : 9 + V + w + 3 * R ≤ s.B.rr := by
    have fr := (abs_le.1 (sf.2.1 5)).2
    change ((advance 5 (s.B.Γ.p s.B.o) : ℤ) : ℝ) ≤ c.n / 2 at fr
    rw [g5] at far
    change c.n ≤ ((advance 5 (s.B.Γ.p s.B.n) : ℤ) : ℝ) at far
    have ln : ((advance 5 (s.B.Γ.p s.B.n) : ℤ) : ℝ) ≤ ((advance 5 (s.B.Γ.p s.B.o) : ℤ) : ℝ) + ((s.B.n : ℝ) - s.B.o) := by exact_mod_cast ln0
    have few' : (s.B.n : ℝ) - s.B.o - ((s.B.rr : ℤ) : ℝ) ≤ R := by exact_mod_cast few
    have fin : ((9 + V + w + 3 * R : ℤ) : ℝ) ≤ ((s.B.rr : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast fin
  obtain ⟨B', z, T₀, ⟨e1, e2, e3, e4, e5, e6, e7⟩, ⟨r1, -, r3⟩, ⟨z1, z2, z3, z4⟩, T9, gT, xT⟩ := Board.line_behind k g5 (by omega) near few deep room
  -- the plan as the law of the line sees it
  have ml := s.mark.low.legal.2 (fun h => ns (m3.1 h)) (by omega)
  rw [m5, m6] at ml
  obtain ⟨q1, q2, q3, -, l, T, N, So, -⟩ := ml
  obtain ⟨l', S', len, -⟩ := Board.cut_sound So (by rw [e1, g5]) e2 e3 e4 e5 e6 e7 r1 z1 (by omega) z4
  have q2' := q2.same e2 (fun i _ => e5 i)
  have lgF : (lawF f c.n).legal 6 s.clock False False False ((f l' T N : ℕ) : ℝ) B' s.tag () := by
    refine ⟨fun h => h.elim False.elim (fun h => absurd h (by norm_num)), fun _ _ => ⟨fun i h1 h2 => ?_, ⟨fun h => absurd h (by norm_num), fun _ h => absurd h (by norm_num), fun _ => q2'.2.2 (by omega)⟩, ⟨fun i h1 h2 j => ?_, fun j => ?_⟩, ⟨False.elim, fun h => h.1⟩, l', T, N, S', rfl⟩⟩
    · rw [e5]; exact q1 i (by omega) (by omega)
    · rw [e4]; exact q3.chain i (by omega) (by omega) j
    · rw [e3, e4]; exact q3.front j
  have F := (L3 ns (by omega)).1
  have lgK : (lawK c K Kf (lawF f c.n) x W).legal 6 s.clock False False False ((f l' T N : ℕ) : ℝ) B' s.tag ⟨lastState (Λ := lawF f c.n) P hη hK s p5 e1 e2 e3 e4 S' () lgF, s.mark.past, s.mark.lost⟩ := by
    refine ⟨fun _ => ⟨rfl, rfl, Iff.rfl, rfl, rfl, rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩, fun h => h.elim, fun _ _ => ⟨⟨F.foot, F.zero, by rw [e2, e4]; exact F.last, by rw [e2]; exact F.tag, F.step, F.sec, F.size⟩, fun i h1 h2 j => ?_⟩, fun _ h => absurd h (by norm_num), fun _ h => absurd h (by norm_num),
      fun _ _ => ⟨fun i h1 h2 => ⟨?_, fun h => ?_⟩, r1, T₀, T9, gT, xT⟩, fun h => absurd h (by norm_num)⟩
    · rw [e4]; exact (L3 ns (by omega)).2 i (by omega) (by omega) j
    · rw [e4]; exact lawK_left k hW s ns p5 (by omega) (by omega)
    · have := s.tag_le i (by omega) (by omega); omega
  refine ⟨lastState (Λ := lawK c K Kf (lawF f c.n) x W) P hη hK s p5 e1 e2 e3 e4 S' _ lgK, ⟨tn, p5, rfl, fun h => h, e2, e3, fun i _ _ => ⟨e4 i, rfl⟩, ?_, ?_⟩, rfl, rfl, rfl, rfl, e4, e6, T₀, T9, gT, xT, e5, fun i (a : B'.n ≤ i + 1) b => (z4 i (by omega) b).trans g5⟩
  · change s.B.top ≤ advance 5 (B'.Γ.p B'.n)
    have : B'.rr = advance B'.g (B'.Γ.p B'.n) - B'.top := rfl
    rw [e1, e7] at this
    omega
  · change ((f l' T N : ℕ) : ℝ) ≤ c.K₂ * (1 + (s.V - c.η * ((s.B.rr : ℤ) : ℝ)) + c.K₁)
    rw [← hX]
    have a := P.real_le S'
    rw [← hη] at a
    have u1 : ((l'.length : ℕ) : ℝ) ≤ R + 1 := by
      have : l'.length ≤ R + 1 := by omega
      exact_mod_cast this
    have u2 : (B'.n : ℝ) - B'.o ≤ 9 + V + w + 6 * R := by
      have : (B'.n : ℤ) - B'.o ≤ 9 + V + w + 6 * R := by omega
      exact_mod_cast this
    have u3 := mul_le_mul_of_nonneg_left u1 (by linarith : 0 ≤ 6 * c.η)
    have u4 := mul_le_mul_of_nonneg_left (u2.trans (by linarith : (9 : ℝ) + V + w + 6 * R ≤ 9 + c.K₂ + w + 6 * R)) hη0.le
    have u5 : c.η * R ≤ X + K + c.η := by
      have := mul_le_mul_of_nonneg_left hR2 hη0.le
      rwa [mul_add, mul_div_cancel₀ _ hη0.ne', mul_one] at this
    have u6 := mul_le_mul_of_nonneg_left w2 hη0.le
    have K2 : 0 ≤ c.K₂ := by linarith
    have u7 : 12 * (X + K) ≤ c.K₂ * (X + K) := mul_le_mul_of_nonneg_right (by linarith) XK
    have u8 := mul_le_mul_of_nonneg_left Rm.K₁ K2
    have u9 := mul_nonneg K2 Rm.J
    linarith

end state

open Win Pic Cost

theorem advFive (v : ℤ × ℤ) : advance 5 v = -v.2 := by simp [advance, adv]
theorem advFive_step (v : ℤ × ℤ) (e : ℤ) : v.2 - 1 ≤ (v + u e).2 ∧ (v + u e).2 ≤ v.2 + 1 := by
  rw [u_dir6]
  obtain ⟨-, -, h1, h2⟩ := U_small _ (dir6_lt e)
  change v.2 - 1 ≤ v.2 + (U (dir6 e)).2 ∧ v.2 + (U (dir6 e)).2 ≤ v.2 + 1
  omega
theorem uZero : u 0 = (1, 0) := by rw [u_dir6]; decide
theorem uSix : u 6 = (1, 0) := by rw [u_dir6]; decide
theorem uThree : u 3 = (-1, 0) := by rw [u_dir6]; decide

theorem Board.Right.step {B : Board} {v : ℤ × ℤ} (h : B.Right v) (e : ℤ) (off : ∀ j, j ≤ B.n → B.Γ.p j ≠ v + u e) (high : advance B.g (v + u e) ≤ advance B.g (B.Γ.p B.n)) (low : advance B.g (B.Γ.p 0) ≤ advance B.g (v + u e)) : B.Right (v + u e) := by
  obtain ⟨y, y1, y2, h⟩ := h
  exact ⟨y, y1, y2, h.next (by have := B.o_lt; omega) e off low high⟩

/-- the same path with the same chain, cut off on its last straight piece -/
structure CutOff (B t : Board) : Prop where
  g : B.g = 5
  g' : t.g = 5
  a : t.a = B.a
  o : t.o = B.o
  p : ∀ i, t.Γ.p i = B.Γ.p i
  D : ∀ i, t.Γ.D i = B.Γ.D i
  le : t.n ≤ B.n
  ray : ∀ i, t.n ≤ i + 1 → i < B.n → B.Γ.D i = 5

namespace CutOff
variable {B t : Board}

/-- the path meets the new target line once -/
theorem row (h : CutOff B t) {j : ℕ} (hj : j ≤ B.n) (e : (B.Γ.p j).2 = (B.Γ.p t.n).2) : j = t.n := by
  rcases lt_trichotomy j t.n with q | q | q
  · have := t.target j q
    rw [h.g', h.p, h.p, advFive, advFive] at this; omega
  · exact q
  · obtain ⟨m, rfl⟩ : ∃ m, j = t.n + m := ⟨j - t.n, by omega⟩
    have := (B.Γ.ray_adv (g := 5) t.n m hj (fun k a b => h.ray k (by omega) (by omega))).1
    rw [advFive, advFive] at this; omega

theorem ends (h : CutOff B t) : (B.Γ.p B.n).2 ≤ (B.Γ.p t.n).2 ∧ (B.Γ.p t.n).2 ≤ (B.Γ.p 0).2 := by
  have a := B.target' t.n h.le
  have b := B.base t.n h.le
  rw [h.g, advFive, advFive] at a b
  omega

/-- a node of the line on the right of the old path lies west of the path -/
theorem west (h : CutOff B t) (lt : t.n < B.n) {v : ℤ × ℤ} (r : B.Right v) (e : v.2 = (B.Γ.p t.n).2) : v.1 < (B.Γ.p t.n).1 := by
  obtain ⟨T1, T0⟩ := h.ends
  have key : ∀ m : ℕ, ¬ B.Right ((B.Γ.p t.n).1 + (m : ℤ), (B.Γ.p t.n).2) := by
    intro m
    induction m with
    | zero => exact fun r => r.off h.le (Prod.ext (by simp) rfl)
    | succ m ih =>
      intro r
      rcases Nat.eq_zero_or_pos m with rfl | mp
      · obtain ⟨k, hk⟩ : ∃ k, t.n = k + 1 := ⟨t.n - 1, by have := t.o_lt; omega⟩
        have d1 := h.ray (k + 1) (by omega) (by omega)
        have d0 := h.ray k (by omega) (by omega)
        refine B.left_fan (k := k) (δ := 6) (by have := t.o_lt; have := h.o; omega) (by omega) (by omega) (by omega) ?_
        rw [uSix, ← hk]
        convert r using 1
        exact Prod.ext (by simp) (by simp)
      · refine ih ?_
        have E : (((B.Γ.p t.n).1 + ((m + 1 : ℕ) : ℤ), (B.Γ.p t.n).2) : ℤ × ℤ) + u 3 = ((B.Γ.p t.n).1 + (m : ℤ), (B.Γ.p t.n).2) := by
          rw [uThree]; exact Prod.ext (by push_cast; simp; ring) (by simp)
        have q := r.step 3
        rw [E] at q
        refine q (fun j hj e => ?_) ?_ ?_
        · have := h.row hj (by rw [e])
          subst this
          have := congrArg Prod.fst e
          change (B.Γ.p t.n).1 = (B.Γ.p t.n).1 + (m : ℤ) at this
          omega
        · rw [h.g, advFive, advFive]; change -(B.Γ.p t.n).2 ≤ _; omega
        · rw [h.g, advFive, advFive]; change _ ≤ -(B.Γ.p t.n).2; omega
  by_contra c
  obtain ⟨m, hm⟩ : ∃ m : ℕ, v.1 = (B.Γ.p t.n).1 + m := ⟨(v.1 - (B.Γ.p t.n).1).toNat, by omega⟩
  exact key m (by rw [← hm, ← e]; exact r)

theorem stepRow (h : CutOff B t) {v z : ℤ × ℤ} (r : t.Right v) (e : ℤ) (hz : v + u e = z) (e2 : z.2 = (B.Γ.p t.n).2) (l : z.1 < (B.Γ.p t.n).1) : t.Right z := by
  have q := r.step e
  rw [hz] at q
  have T0 := h.ends.2
  refine q (fun j hj e' => ?_) ?_ ?_
  · rw [h.p] at e'
    have := h.row (hj.trans h.le) (by rw [e', e2])
    subst this
    rw [e'] at l; exact lt_irrefl _ l
  · rw [h.g', h.p, advFive, advFive]; omega
  · rw [h.g', h.p, advFive, advFive]; omega

/-- along the line, west of the path -/
theorem along (h : CutOff B t) : ∀ (m : ℕ) (z z' : ℤ × ℤ), t.Right z → z.2 = (B.Γ.p t.n).2 → z.1 < (B.Γ.p t.n).1 → z'.2 = (B.Γ.p t.n).2 → z'.1 < (B.Γ.p t.n).1 → (z'.1 - z.1 = m ∨ z.1 - z'.1 = m) → t.Right z'
  | 0, z, z', r, a, b, c, d, e => by
    have : z' = z := Prod.ext (by simp at e; omega) (by omega)
    rwa [this]
  | m + 1, z, z', r, a, b, c, d, e => by
    push_cast at e
    rcases e with e | e
    · have l : z.1 + 1 < (B.Γ.p t.n).1 := by omega
      exact along h m (z.1 + 1, z.2) z' (h.stepRow r 0 (by rw [uZero]; exact Prod.ext rfl (by simp)) a l) a l c d (Or.inl (by change z'.1 - (z.1 + 1) = _; omega))
    · have l : z.1 - 1 < (B.Γ.p t.n).1 := by omega
      exact along h m (z.1 - 1, z.2) z' (h.stepRow r 3 (by rw [uThree]; exact Prod.ext (by simp; ring) (by simp)) a l) a l c d (Or.inr (by change z.1 - 1 - z'.1 = _; omega))

/-- **what was on the right and is not below the new line stays on the right** -/
theorem right (h : CutOff B t) {v : ℤ × ℤ} (r : B.Right v) (T : (B.Γ.p t.n).2 ≤ v.2) : t.Right v := by
  obtain ⟨y, y1, y2, m, W, F⟩ := r
  have o1 := t.o_lt; have o2 := h.o; have o3 := h.a; have hle := h.le; have a1 := B.a_pos
  have lt := F.lt
  have R : ∀ i, y < i → i ≤ m → B.Right (W.p i) := fun i a b => ⟨y, y1, y2, F.take a b⟩
  have below : ∀ i, i ≤ m → (W.p i).2 < (B.Γ.p t.n).2 → t.n < B.n := fun i hi c => by
    have q := F.high i hi
    rw [h.g, advFive, advFive] at q
    rcases Nat.lt_or_ge t.n B.n with l | l
    · exact l
    · rw [show t.n = B.n by omega] at c; omega
  obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
  have key : ∀ k, y' + 1 + 1 + k ≤ m → ((B.Γ.p t.n).2 ≤ (W.p (y' + 1 + 1 + k)).2 → t.Right (W.p (y' + 1 + 1 + k))) ∧ ((W.p (y' + 1 + 1 + k)).2 < (B.Γ.p t.n).2 → ∃ z : ℤ × ℤ, z.2 = (B.Γ.p t.n).2 ∧ z.1 < (B.Γ.p t.n).1 ∧ t.Right z) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [Nat.add_zero] at hk ⊢
      have st : W.p (y' + 1 + 1) = t.Γ.p (y' + 1) + u (W.D (y' + 1)) := by rw [W.step (y' + 1) lt, F.same_p (y' + 1) le_rfl, h.p]
      have ty := t.target (y' + 1) (by omega)
      rw [h.g', advFive, advFive, h.p t.n] at ty
      have s1 := advFive_step (t.Γ.p (y' + 1)) (W.D (y' + 1))
      rw [← st] at s1
      have up : (B.Γ.p t.n).2 ≤ (W.p (y' + 1 + 1)).2 := by omega
      refine ⟨fun _ => ⟨y' + 1, by omega, by omega, ?_⟩, fun c => absurd up (not_le.2 c)⟩
      have tr := W.turn y' (by omega)
      rw [F.same_D y' (by omega), ← h.D] at tr
      rw [st]
      refine OnRight.start (fun i hi => t.base i hi) (fun i hi => t.target' i hi) (by omega) (by omega) tr (by rw [h.D]; exact F.right) (fun j hj => ?_) ?_ ?_
      · rw [← st, h.p]; exact F.off _ (by omega) hk j (hj.trans hle)
      · have q := F.low _ hk
        rw [h.g] at q
        rw [← st, h.g', h.p]; exact q
      · rw [← st, h.g', h.p, advFive, advFive]; omega
    | succ k ih =>
      intro hk
      have i1 := ih (by omega)
      have st := W.step (y' + 1 + 1 + k) (by omega)
      have s1 := advFive_step (W.p (y' + 1 + 1 + k)) (W.D (y' + 1 + 1 + k))
      rw [← st] at s1
      have rb := R (y' + 1 + 1 + k + 1) (by omega) hk
      have ro := R (y' + 1 + 1 + k) (by omega) (by omega)
      rw [← Nat.add_assoc (y' + 1 + 1) k 1]
      by_cases d : (B.Γ.p t.n).2 ≤ (W.p (y' + 1 + 1 + k)).2
      · refine ⟨fun c => ?_, fun c => ?_⟩
        · have q := (i1.1 d).step (W.D (y' + 1 + 1 + k))
          rw [← st] at q
          refine q (fun j hj => ?_) ?_ ?_
          · rw [h.p]; exact F.off _ (by omega) hk j (hj.trans hle)
          · rw [h.g', h.p, advFive, advFive]; omega
          · have q := F.low _ hk
            rw [h.g] at q
            rw [h.g', h.p]; exact q
        · exact ⟨_, by omega, h.west (below _ hk c) ro (by omega), i1.1 d⟩
      · refine ⟨fun c => ?_, fun _ => i1.2 (by omega)⟩
        obtain ⟨z, z1, z2, z3⟩ := i1.2 (by omega)
        have e : (W.p (y' + 1 + 1 + k + 1)).2 = (B.Γ.p t.n).2 := by omega
        have w1 := h.west (below (y' + 1 + 1 + k) (by omega) (by omega)) rb e
        exact h.along (((W.p (y' + 1 + 1 + k + 1)).1 - z.1).toNat + (z.1 - (W.p (y' + 1 + 1 + k + 1)).1).toNat) z _ z3 z1 z2 e w1 (by omega)
  have q := (key (m - (y' + 1 + 1)) (by omega)).1
  rw [show y' + 1 + 1 + (m - (y' + 1 + 1)) = m by omega, F.ends] at q
  exact q T

/-- **the two boards of step (f)**, on nodes that are not below the new line -/
theorem geo (h : CutOff B t) {Ω : Set (ℤ × ℤ)} (hΩ : ∀ X ∈ Ω, (B.Γ.p t.n).2 ≤ X.2) : GeoQ Ω B t := by
  have cc : t.chainCut = B.chainCut := by unfold Board.chainCut; simp only [h.a, h.o, h.p, h.D]
  have ce : ∀ X d, t.ChainEdge X d ↔ B.ChainEdge X d := fun X d => by unfold Board.ChainEdge; simp only [h.a, h.o, h.p, h.D]
  have rr : ∀ X ∈ Ω, B.Right X → t.Right X := fun X a r => h.right r (hΩ X a)
  have os : ∀ X ∈ Ω, B.OnSide X → t.OnSide X := fun X a => Or.imp (rr X a) (fun ⟨k, q1, q2, q3⟩ => ⟨k, by rw [h.a]; exact q1, by rw [h.p]; exact q2, by rw [h.o, h.D, h.D]; exact q3⟩)
  have inj : ∀ i j, i ≤ B.n → j ≤ B.n → B.Γ.p i = B.Γ.p j → i = j := fun i j hi hj e => by
    rcases lt_trichotomy i j with q | q | q
    exacts [absurd e (B.Γ.simple i j q hj), q, absurd e.symm (B.Γ.simple j i q hi)]
  have notp : ∀ j, j ≤ B.n → ¬ B.Right (B.Γ.p j) := fun j hj r => r.off hj rfl
  refine ⟨fun s k => by rw [← cc]; exact k, fun X d d6 o1 o2 s hf => Or.imp (fun k => by rw [cc]; exact k) ?_, fun _ => ⟨by rw [h.p, h.o], by rw [h.D, h.o], by rw [h.D, h.o]⟩, ?_, fun X d d6 o1 o2 => Or.imp (rr X o1) (Or.imp (rr _ o2) (ce X d).2)⟩
  · rintro ⟨Y, e, e6, hY, on, rt⟩
    have M : Y ∈ Ω ∧ Y + U e ∈ Ω := by
      rcases fine_ends d6 e6 hf hY with ⟨a, b⟩ | ⟨a, b⟩
      · rw [← b, ← a]; exact ⟨o1, o2⟩
      · rw [← b] at a ⊢; rw [← a]; exact ⟨o2, o1⟩
    exact ⟨Y, e, e6, hY, os Y M.1 on, rr _ M.2 rt⟩
  · rintro X d ⟨k, k1, k2, hd, pos⟩ - -
    have hle := h.le
    have k1' : B.o ≤ k := by rw [← h.o]; exact k1
    have s1 := B.Γ.step k (by omega)
    rw [h.D] at hd
    rcases pos with rfl | ⟨k3, ne, rfl⟩
    · rw [h.p]
      have e1 : B.Γ.p k + U d = B.Γ.p (k + 1) := by rw [hd, ← u_dir6, ← s1]
      refine ⟨notp k (by omega), by rw [e1]; exact notp (k + 1) (by omega), ?_⟩
      rintro ⟨k', c1, c2, ⟨p1, -⟩ | ⟨p1, p2⟩⟩
      · have := inj _ _ (by omega) (by omega) p1; omega
      · have e := inj _ _ (by omega) (by omega) p1
        have b : B.Γ.p (k + 1) = B.Γ.p k' := by rw [← e1, p2, ← u_dir6, p1, B.Γ.step k' (by omega), add_assoc, u_rev, add_zero]
        have := inj _ _ (by omega) (by omega) b
        omega
    · rw [h.D, h.D] at ne
      rw [h.p]
      refine ⟨notp (k + 1) (by omega), ?_, ?_⟩
      · rw [hd, ← u_dir6]
        have := B.right k k1' (by omega)
        exact B.left_fan k1' (by omega) (by rcases this with q | q <;> omega) (by omega)
      · rintro ⟨k', c1, c2, ⟨p1, -⟩ | ⟨p1, -⟩⟩ <;>
        · have := inj _ _ (by omega) (by omega) p1
          omega

end CutOff

section
variable {c : Params} {K Kf : ℝ} {x : ℕ → ℤ} {w W : ℤ} {I : Inv} {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ} {R : ℤ}

/-- **`LastGeo`**, for every invariant `I` that survives the cut of the plan behind the chain (`hI`) -/
theorem last_geo (Rm : Room c K Kf) (P : Fare f η) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (k : KLine x w) (hW : w + 6 ≤ W) (w2 : 27 + (w : ℝ) ≤ c.K₂) (b1 : K / c.η + 1 ≤ c.n / 1048576) (b2 : 9 + c.K₂ + w ≤ c.n / 4) (N : ℕ)
    (hI : ∀ (A : Past) (B B' : Board) (L : Set (ℤ × ℤ)), I 5 A B L → CutOff B B' → I 6 A B' L) : LastGeo R (kSteps x N) c K Kf (lawF f c.n) x W I := by
  intro C s p5 ns tn sf _ S d
  obtain ⟨t, M, e1, e2, -, -, e5, e6, T, -, -, -, e7, e8⟩ := lastK_stateD (C := Coins.still _) Rm P hη hK k hW w2 b1 b2 s.toL p5 ns tn ((sameL s).safe sf) ((sameL s).sector S) d
  have p6 : t.ph = 6 := M.ph
  have gs : s.B.g = 5 := by rw [s.dir_eq, if_pos (by omega), p5]; rfl
  have gt : t.B.g = 5 := by rw [t.dir_eq, if_neg (by omega)]
  have ct : CutOff s.B t.B := ⟨gs, gt, M.a, M.o, e5, e7, e6, e8⟩
  have i0 : I 5 s.mark.past s.B s.mark.lost := by have q := s.legal.2.2.1 ns (by omega); rwa [p5] at q
  have i : I t.ph t.mark.past t.B t.mark.lost := by rw [p6, e1, e2]; exact hI _ _ _ _ i0 ct
  have h7 : t.ph ≠ 7 := by omega
  refine ⟨t.toI (I := I) (fun h => absurd h M.start) (fun _ _ => i) h7, M.toI _ _ _, ?_, ?_, ?_, ?_⟩
  · change GeoQ _ s.B t.B
    refine ct.geo fun X hX => ?_
    rcases hX.2.2 with q | ⟨-, q, -⟩ | ⟨q, -⟩ | ⟨q, -⟩ | ⟨-, -, q⟩
    · have q : t.ph = 0 := q; omega
    · have q : t.ph ≤ 3 := q; omega
    · have q : t.ph = 4 := q; omega
    · have q : t.ph = 5 := q; omega
    · have q : advance 5 X ≤ advance 5 (t.B.Γ.p t.B.n) := q
      rw [ct.p, advFive, advFive] at q; omega
  · intro _ s' hs hK
    have hs : s' ∈ fine (t.B.Γ.p t.B.o) (dir6 (t.B.Γ.D t.B.o - 1)) := hs
    rw [ct.p, ct.o] at hs
    have L : LeftK x (s.B.Γ.p s.B.o) := lawK_left k hW s.toL ns p5 s.B.a_le le_rfl
    have key : ∀ b : ℕ, s.B.Γ.p s.B.o ≠ kn x b := fun b e => by
      have := L b (by rw [e]; rfl)
      rw [e] at this; exact lt_irrefl _ this
    obtain ⟨j, d', -, d6, st, hk⟩ := hK
    rcases fine_ends (dir6_lt _) d6 hs hk with ⟨a, -⟩ | ⟨a, -⟩
    · exact key (j + 1) a
    · exact key j (a.trans st)
  · exact le_of_eq e2.symm
  · intro i hi
    have e1 : t.mark.past = s.mark.past := e1
    change i < t.mark.past.e at hi
    rw [e1] at hi
    refine Or.inl ⟨hi, ?_, ?_⟩
    · change t.mark.past.p i = _; rw [e1]
    · change t.mark.past.p (i + 1) = _; rw [e1]

end

end KagomeFront

#print axioms KagomeFront.CutOff.right
#print axioms KagomeFront.CutOff.geo
#print axioms KagomeFront.last_geo
