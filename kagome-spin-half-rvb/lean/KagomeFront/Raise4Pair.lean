/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Raise4Col
import KagomeFront.Raise4Mem

/-! # The raise 3 to 4: from a list of checkable facts on two boards to `Raised4` and `GeoQ`

`Half4 N B t q₀ f z`: the facts that do not speak of the form of the new plan; `Pair4 … c`: with the plan, straight (`c = 0`) or with one edge `u(5)` in front (`c = 1`, the way out).  Nothing topological is assumed: `Pair4.col4` gives `Col4`, so `grow`, `tip`, `GeoQ`.
`Form4.pair_old`, for the way out: an older node has `x ≥ 2` or `x + y ≥ 2` (sectors 0, 1, 2), a node of the new plan has `x ≤ -1` and `x + y ≤ -3` (third part of `Due`).  For the straight plan the same comes from `ray_base`, `ray_chain`, `tip_off` (Raise4Make.lean).
`Long B B' M`: the old board with its last ray prolonged by `M` edges.  Reason: `Raised4.wide` asks the old target line to lie strictly behind every node that counts, the law of the old state says only `n ≤ A_3(p_n)`.  What is right of `B` is right of `B'`, and the invariant of the phase 3 goes over to `B'` (`Long.inv`); `Raised4` is used for `B'`. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

structure Half4 (N : ℤ) (B t : Board) (q₀ f z : ℕ) : Prop where
  g3 : B.g = 3
  F : B.Fine
  Ft : t.Fine
  ab : B.a < q₀
  af : q₀ < f
  fo : f ≤ B.o
  oo : B.o ≤ f + 1
  fz : f ≤ z
  zn : z + 3 ≤ B.n
  fzo : f < z → B.o = f
  zg : ∀ k, z ≤ k → k < B.n → B.Γ.D k = B.g
  lo : B.g ≤ B.Γ.D (z - 1)
  hi : B.Γ.D (z - 1) ≤ B.g + 1
  corner : f < z → B.Γ.D (z - 1) = B.g + 1
  atF : B.o = z → B.Γ.D (z - 1) = B.g + 1
  x0 : (B.Γ.p q₀).1 = 0
  y1 : 1 ≤ (B.Γ.p q₀).2
  west : ∀ i, q₀ < i → i ≤ B.n → (B.Γ.p i).1 ≤ -1
  foot : ∀ i, i ≤ B.a → 2 ≤ (B.Γ.p i).1
  up : ∀ i, B.a ≤ i → i < B.o → (B.Γ.p i).1 ≤ 0 ∨ (B.Γ.p (i + 1)).1 ≤ 0 → 2 ≤ B.Γ.D i
  dir : B.Γ.D q₀ ≤ 3
  side : ∀ s, s ≤ 2 → ∀ j, j < z → B.Γ.p j ≠ B.Γ.p (z + s) + u (B.g + 1)
  gt : t.g = 4
  o : t.o = t.a + (f - q₀)
  Zn : t.a + (z - q₀) + 2 ≤ t.n
  long : t.a + (z - q₀) + z ≤ t.n
  p : ∀ j, j ≤ z - q₀ → t.Γ.p (t.a + j) = B.Γ.p (q₀ + j)
  D : ∀ j, j < z - q₀ → t.Γ.D (t.a + j) = B.Γ.D (q₀ + j)
  q : ∀ i, i ≤ t.a → t.Γ.p i = ((0 : ℤ), (B.Γ.p q₀).2 + ((t.a : ℤ) - i))
  Dt : ∀ i, i < t.a → t.Γ.D i = 4
  strip : ∀ v, Bd N v → advance t.g (t.Γ.p 0) ≤ advance t.g v ∧ advance t.g v ≤ advance t.g (t.Γ.p t.n)
  tall : N + 2 ≤ t.a
  size : ∀ i, B.a ≤ i → i ≤ B.o → Bd (N - 1) (B.Γ.p i)

/-- the same with the form of the new plan -/
structure Form4 (N : ℤ) (B t : Board) (q₀ f z c : ℕ) : Prop where
  h : Half4 N B t q₀ f z
  wc : (c = 1 ∧ f = z ∧ B.Γ.D (z - 1) = B.g + 1 ∧ (B.Γ.p z).1 ≤ -2) ∨ (c = 0 ∧ (f = z → B.Γ.D (z - 1) = B.g))
  D0 : t.Γ.D (t.a + (z - q₀)) = B.g + 1 + c
  D1 : ∀ i, 1 ≤ i → t.a + (z - q₀) + i < t.n → t.Γ.D (t.a + (z - q₀) + i) = B.g + 1

/-- the same, and the new plan is off the erased nodes and off the ends of their older lines -/
structure Pair4 (N : ℤ) (B t : Board) (q₀ f z c : ℕ) : Prop where
  m : Form4 N B t q₀ f z c
  newo : ∀ i, 1 ≤ i → t.a + (z - q₀) + i ≤ t.n → ∀ j, j < q₀ → B.Γ.p j ≠ t.Γ.p (t.a + (z - q₀) + i)
  tips : ∀ k, B.a ≤ k → k + 1 < q₀ → B.Γ.D (k + 1) ≠ B.Γ.D k → ∀ i, 1 ≤ i → t.a + (z - q₀) + i ≤ t.n → t.Γ.p (t.a + (z - q₀) + i) ≠ B.Γ.fin k

theorem u5xy : u 5 = ((1 : ℤ), (-1 : ℤ)) := by rw [u_dir6]; decide

/-- a straight run to the left -/
theorem Walk.west_run {n : ℕ} (w : Walk n) (z : ℕ) : ∀ j : ℕ, z + j ≤ n → (∀ k, z ≤ k → k < z + j → w.D k = 3) → w.p (z + j) = ((w.p z).1 - (j : ℤ), (w.p z).2)
  | 0, _, _ => Prod.ext (by change (w.p (z + 0)).1 = (w.p z).1 - ((0 : ℕ) : ℤ); simp) rfl
  | j + 1, h, d => by
    rw [show z + (j + 1) = z + j + 1 by omega, w.step _ (by omega), w.west_run z j (by omega) (fun k a b => d k a (by omega)), d _ (by omega) (by omega), u3xy]
    exact Prod.ext (by change (w.p z).1 - (j : ℤ) + -1 = (w.p z).1 - ((j + 1 : ℕ) : ℤ); push_cast; ring) (by change (w.p z).2 + 0 = (w.p z).2; ring)

namespace Form4
variable {N : ℤ} {B t : Board} {q₀ f z c : ℕ}

theorem c1 (H : Form4 N B t q₀ f z c) : (c : ℤ) ≤ 1 ∧ (B.Γ.p z).1 + c ≤ -1 := by
  have a := H.h.af; have b := H.h.fz; have e := H.h.zn
  have w := H.h.west z (by omega) (by omega)
  rcases H.wc with ⟨e1, -, -, x⟩ | ⟨e0, -⟩
  · rw [e1]; exact ⟨by norm_num, by push_cast; linarith⟩
  · rw [e0]; exact ⟨by norm_num, by push_cast; linarith⟩

theorem ray (H : Form4 N B t q₀ f z c) {j : ℕ} (h : z + j ≤ B.n) : B.Γ.p (z + j) = ((B.Γ.p z).1 - (j : ℤ), (B.Γ.p z).2) :=
  B.Γ.west_run z j h fun k a b => (H.h.zg k a (by omega)).trans H.h.g3

theorem g4 (H : Form4 N B t q₀ f z c) : B.g + 1 = 4 := by rw [H.h.g3]; norm_num

/-- the nodes of the new plan -/
theorem plan (H : Form4 N B t q₀ f z c) : ∀ i : ℕ, t.a + (z - q₀) + (i + 1) ≤ t.n → t.Γ.p (t.a + (z - q₀) + (i + 1)) = ((B.Γ.p z).1 + c, (B.Γ.p z).2 - ((i + 1 : ℕ) : ℤ))
  | 0, h => by
    have a := H.h.af; have b := H.h.fz
    have pz := H.h.p (z - q₀) le_rfl
    rw [show q₀ + (z - q₀) = z by omega] at pz
    rw [show t.a + (z - q₀) + (0 + 1) = t.a + (z - q₀) + 1 by omega, t.Γ.step _ (by omega), pz, H.D0, H.g4]
    rcases H.wc with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [show (4 : ℤ) + ((1 : ℕ) : ℤ) = 5 by norm_num, u5xy]; exact Prod.ext (by change (B.Γ.p z).1 + 1 = (B.Γ.p z).1 + ((1 : ℕ) : ℤ); push_cast; ring) (by change (B.Γ.p z).2 + -1 = (B.Γ.p z).2 - ((0 + 1 : ℕ) : ℤ); push_cast; ring)
    · rw [show (4 : ℤ) + ((0 : ℕ) : ℤ) = 4 by norm_num, u4xy]; exact Prod.ext (by change (B.Γ.p z).1 + 0 = (B.Γ.p z).1 + ((0 : ℕ) : ℤ); push_cast; ring) (by change (B.Γ.p z).2 + -1 = (B.Γ.p z).2 - ((0 + 1 : ℕ) : ℤ); push_cast; ring)
  | i + 1, h => by
    rw [show t.a + (z - q₀) + (i + 1 + 1) = t.a + (z - q₀) + (i + 1) + 1 by omega, t.Γ.step _ (by omega), plan H i (by omega), H.D1 _ (by omega) (by omega), H.g4, u4xy]
    exact Prod.ext (by change (B.Γ.p z).1 + (c : ℤ) + 0 = (B.Γ.p z).1 + (c : ℤ); ring) (by change (B.Γ.p z).2 - ((i + 1 : ℕ) : ℤ) + -1 = (B.Γ.p z).2 - ((i + 1 + 1 : ℕ) : ℤ); push_cast; ring)

/-- **the way out is off the erased part**: the older nodes lie in the sectors 0, 1, 2, the start of the new plan on the side of the sector 4 -/
theorem pair_old (H : Form4 N B t q₀ f z c) (old : ∀ j, j < q₀ → 2 ≤ (B.Γ.p j).1 ∨ 2 ≤ (B.Γ.p j).1 + (B.Γ.p j).2) (hz : (B.Γ.p z).1 + (B.Γ.p z).2 ≤ -3) : Pair4 N B t q₀ f z c := by
  obtain ⟨d1, d2⟩ := H.c1
  refine ⟨H, fun i i1 i2 j q e => ?_, fun k k1 k2 ne i i1 i2 e => ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [H.plan i i2] at e
    have e1 : (B.Γ.p j).1 = (B.Γ.p z).1 + c := congrArg Prod.fst e
    have e2 : (B.Γ.p j).2 = (B.Γ.p z).2 - ((i + 1 : ℕ) : ℤ) := congrArg Prod.snd e
    push_cast at e2
    rcases old j q with o | o <;> omega
  · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [H.plan i i2] at e
    have e1 : (B.Γ.p z).1 + c = (B.Γ.p (k + 1)).1 + (u (B.Γ.D k)).1 := congrArg Prod.fst e
    have e2 : (B.Γ.p z).2 - ((i + 1 : ℕ) : ℤ) = (B.Γ.p (k + 1)).2 + (u (B.Γ.D k)).2 := congrArg Prod.snd e
    push_cast at e2
    rcases old (k + 1) k2 with o | o <;> rcases uBox (B.Γ.D k) with q | q | q | q | q | q <;> rw [q] at e1 e2 <;> dsimp only at e1 e2 <;> omega

end Form4

namespace Pair4
variable {N : ℤ} {B t : Board} {q₀ f z c : ℕ}

theorem new (H : Pair4 N B t q₀ f z c) (i : ℕ) (i1 : 1 ≤ i) (i2 : t.a + (z - q₀) + i ≤ t.n) (j : ℕ) (hj : j ≤ B.n) : B.Γ.p j ≠ t.Γ.p (t.a + (z - q₀) + i) := fun e => by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have pl := H.m.plan i i2
  obtain ⟨d1, d2⟩ := H.m.c1
  have a := H.m.h.af; have b := H.m.h.fz
  rcases Nat.lt_or_ge j q₀ with q | q
  · exact H.newo (i + 1) i1 i2 j q e
  rcases Nat.lt_or_ge z j with r | r
  · have y := H.m.ray (j := j - z) (by omega)
    rw [show z + (j - z) = j by omega] at y
    rw [pl, y] at e
    have e2 : (B.Γ.p z).2 = (B.Γ.p z).2 - ((i + 1 : ℕ) : ℤ) := congrArg Prod.snd e
    push_cast at e2; omega
  · have y := H.m.h.p (j - q₀) (by omega)
    rw [show q₀ + (j - q₀) = j by omega] at y
    rw [← y] at e
    exact t.Γ.simple _ _ (by omega) i2 e

/-- **the facts of the list give `Col4`** -/
theorem col4 (H : Pair4 N B t q₀ f z c) : Col4 N B t q₀ f z c (t.a + (z - q₀)) := by
  have h := H.m.h
  refine ⟨⟨by rw [h.gt, h.g3]; norm_num, h.ab, h.F.deep, h.af, h.fo, h.oo, h.fz, h.zn, h.fzo, h.o, rfl, h.Zn, h.p, h.D, h.zg, h.lo, h.hi, h.corner, h.atF, H.m.wc.imp (fun q => ⟨q.1, q.2.1, q.2.2.1⟩) id, H.m.D0, H.m.D1, H.new, fun s hs j hj => ?_⟩,
    h.g3, h.F, h.Ft, h.x0, h.y1, h.west, h.foot, h.up, h.dir, h.q, h.Dt, h.strip, h.tall, h.size⟩
  have zn := h.zn; have a := h.af; have b := h.fz
  rcases Nat.lt_or_ge j z with r | r
  · exact h.side s hs j r
  · have y := H.m.ray (j := j - z) (by omega)
    rw [show z + (j - z) = j by omega] at y
    rw [y, H.m.ray (by omega), H.m.g4, u4xy]; intro e
    have e2 : (B.Γ.p z).2 = (B.Γ.p z).2 + -1 := congrArg Prod.snd e
    omega

/-- **`GeoQ`** -/
theorem geoQ (H : Pair4 N B t q₀ f z c) {Ω : Set (ℤ × ℤ)} (west : ∀ v ∈ Ω, v.1 ≤ -1) (near : ∀ v ∈ Ω, B.Right v → B.RightN N v) : GeoQ Ω B t := H.col4.geo west near H.tips

/-- **`Raised4`** from the list, for an old board that is long enough (`wide`) -/
theorem raised (H : Pair4 N B t q₀ f z c) {x : ℕ → ℤ} {n : ℝ} {A' : Past} (n0 : 0 ≤ n) (hN : n + 2 ≤ (N : ℝ)) (back : ∀ i, i < B.a → B.Γ.D i = 1 ∨ B.Γ.D i = 2) (foot : ∃ j : ℕ, 1 ≤ j ∧ B.Γ.p B.a = kn x j)
    (wide : ∀ v : ℤ × ℤ, (∀ j, av j v ≤ n + 1) → (B.Γ.p B.n).1 < v.1) (near : ∀ v, (∀ j, av j v ≤ n + 1) → B.Right v → B.RightN N v)
    (e : A'.e = q₀ - B.a) (p : ∀ i, i ≤ A'.e → A'.p i = B.Γ.p (B.a + i)) (tg : ∀ i, i ≤ A'.e → A'.t i ≤ 2) (sec : ∀ i, i ≤ A'.e → InSec (A'.t i) (A'.p i)) : Raised4 x n B t A' q₀ (f - q₀) z ((B.Γ.p z).1 + c) := by
  have h := H.m.h
  have C := H.col4
  have ab := h.ab; have af := h.af; have fo := h.fo; have fz := h.fz; have zn := h.zn; have a0 := B.a_pos; have on := B.o_lt; have hl := h.long
  have N0 : 0 ≤ N := by have : (0 : ℝ) ≤ (N : ℝ) := by linarith
                        exact_mod_cast this
  have bdN : ∀ v, (∀ j, av j v ≤ n + 1) → Bd (N - 1) v := fun v hv j => by
    have a := hv j
    unfold av at a
    have a : ((advance j v : ℤ) : ℝ) ≤ ((N - 1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast a
  have box : ∀ y : ℤ, -N ≤ y → y ≤ N → Bd N ((0 : ℤ), y) := fun y h1 h2 j => by unfold advance adv; dsimp only; split_ifs <;> omega
  have dd := back 0 a0
  have finB : ∀ k, t.a ≤ k → k < t.o → t.Γ.D (k + 1) ≠ t.Γ.D k → (t.Γ.fin k).2 ≤ N := fun k k1 k2 ne => by
    have two : ∀ v, Bd N v → v.2 ≤ N := fun v b => by have := b 2; rwa [(adv_xy v).2.2.1] at this
    rcases C.up4.ends (v := t.Γ.fin k) (Or.inr ⟨k, k1, k2, ne, rfl⟩) with ⟨k', q1, q2, q⟩ | ⟨k', q1, q2, -, q⟩
    · rw [q]; exact two _ (C.bd (by omega) q2)
    · rw [q]; refine two _ fun j => ?_
      have a := h.size (k' + 1) (by omega) (by omega) j
      have a' := Board.adv_nb j (B.Γ.p (k' + 1)) (B.Γ.D k')
      change advance j (B.Γ.p (k' + 1) + u (B.Γ.D k')) ≤ N
      omega
  refine { g := h.g3, fine := h.F, d0 := by omega, back := back, foot := foot, le := ab.le, col := ⟨h.x0, h.y1⟩, west := h.west, wide := wide, gt := h.gt, fineT := h.Ft, base := h.Dt, len := ⟨h.o, by omega⟩,
           chain := fun i hi => h.p i (by omega), ends := fun k k1 k2 ne => C.up4.ends (v := t.Γ.fin k) (Or.inr ⟨k, k1, k2, ne, rfl⟩), e := e, p := p, tg := tg, sec := sec,
           grow := fun v hv vx r => (C.grow (near v hv r)).resolve_left (by omega), tip := fun k k1 k2 ne x r => absurd r (C.tip k1 k2 ne x (finB k k1 k2 ne)), plan := ?_ }
  refine ⟨by omega, by omega, fun j hj => H.m.ray hj, fun i hi => h.p i (by omega), fun j j1 j2 => ?_, by omega, ?_, H.m.c1.2, fun i hi Y hY e => ?_, fun v hv => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact H.m.plan j j2
  · rcases H.m.wc with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · right; push_cast; ring
    · left; push_cast; ring
  · have e2 : (B.Γ.p i).2 = Y := congrArg Prod.snd e
    have l := (B.Γ.lip 2 i (z - i) (by omega)).1
    have l' := (B.Γ.lip 2 i (z - i) (by omega)).2
    rw [show i + (z - i) = z by omega, (adv_xy _).2.2.1, (adv_xy _).2.2.1] at l l'
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ((k + 1 : ℕ) : ℤ) = (B.Γ.p z).2 - Y := ⟨((B.Γ.p z).2 - Y - 1).toNat, by push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring⟩
    have kz : k + 1 ≤ z := by omega
    refine H.new (k + 1) (by omega) (by omega) i (by omega) ?_
    rw [H.m.plan k (by omega), e]; exact Prod.ext rfl (by change Y = (B.Γ.p z).2 - ((k + 1 : ℕ) : ℤ); omega)
  · have b := bdN v hv
    have b1 := b 1; have b4 := b 4
    have s1 := (h.strip _ (box N (by omega) le_rfl)).1
    have s2 := (h.strip _ (box (-N) le_rfl (by omega))).2
    rw [(adv_xy v).2.1] at b1; rw [Col4.A4] at b4
    rw [h.gt, Col4.A4, Col4.A4] at s1 s2
    dsimp only at s1 s2
    constructor <;> omega

end Pair4

/-! ## The old board, prolonged -/

structure Long (B B' : Board) (M : ℕ) : Prop where
  g : B'.g = B.g
  a : B'.a = B.a
  o : B'.o = B.o
  n : B'.n = B.n + M
  p : ∀ i, i ≤ B.n → B'.Γ.p i = B.Γ.p i
  D : ∀ i, i < B.n → B'.Γ.D i = B.Γ.D i
  r : ∀ j, B'.Γ.p (B.n + j) = B.Γ.p B.n + ku j B.g
  E : ∀ i, B.n ≤ i → B'.Γ.D i = B.g
  F : B'.Fine

theorem Board.prolong (B : Board) (F : B.Fine) (M : ℕ) : ∃ B', Long B B' M := by
  have on := B.o_lt; have al := F.a_lt; have a0 := B.a_pos
  have Ak : ∀ j : ℕ, advance B.g (B.Γ.p B.n + ku j B.g) = advance B.g (B.Γ.p B.n) + j := fun j => (adv_ku_self B.g (B.Γ.p B.n) j).1
  have la := B.last (B.n - 1) (by omega)
  obtain ⟨V, V1, V2, V3, V4⟩ := B.Γ.run (by omega) B.g (by rw [la]; omega) M (fun j j1 _ i hi e => by
    have := Ak j; rw [← e] at this; have := B.target' i hi; omega)
  have V4' : ∀ i, B.n ≤ i → V.D i = B.g := fun i hi => by have := V4 (i - B.n); rwa [show B.n + (i - B.n) = i by omega] at this
  have An : ∀ i, B.n ≤ i → advance B.g (V.p i) = advance B.g (B.Γ.p B.n) + ((i : ℤ) - B.n) := fun i hi => by
    have := V3 (i - B.n)
    rw [show B.n + (i - B.n) = i by omega] at this
    rw [this, Ak, Nat.cast_sub hi]
  have fo : ∀ k, k + 1 < B.n → V.fin k = B.Γ.fin k := fun k h => by
    change V.p (k + 1) + u (V.D k) = B.Γ.p (k + 1) + u (B.Γ.D k); rw [V1 _ h.le, V2 _ (by omega)]
  have cor : ∀ k, V.D (k + 1) ≠ V.D k → k + 1 < B.n ∧ B.Γ.D (k + 1) ≠ B.Γ.D k := fun k h => by
    have kn : k + 1 < B.n := by
      by_contra q
      refine h ?_
      rw [V4' _ (by omega)]
      rcases Nat.lt_or_ge k B.n with r | r
      · rw [V2 _ r]; exact (B.last k (by omega)).symm
      · rw [V4' _ r]
    exact ⟨kn, by rwa [V2 _ kn, V2 _ (by omega)] at h⟩
  refine ⟨⟨B.g, B.n + M, B.a, B.o, V, a0, B.a_le, by omega, fun k k1 k2 => ?_, fun k hk => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩, ⟨rfl, rfl, rfl, rfl, V1, V2, V3, V4', ?_⟩⟩
  · by_cases q : V.D (k + 1) = V.D k
    · exact Or.inl q
    · obtain ⟨q1, -⟩ := cor k q
      rw [V2 _ q1, V2 _ (by omega)]; exact B.right k k1 q1
  · rcases Nat.lt_or_ge k B.n with r | r
    · rw [V2 _ r]; exact B.last k (by omega)
    · exact V4' _ r
  · rw [An (B.n + M) (by omega)]
    rcases Nat.lt_or_ge i B.n with r | r
    · rw [V1 _ r.le]; have := B.target i r; push_cast; omega
    · rw [An _ r]; push_cast; omega
  · rw [V1 _ (by omega)]
    rcases Nat.lt_or_ge i B.n with r | r
    · rw [V1 _ r.le]; exact B.base i r.le
    · rw [An _ r]; have := B.base B.n le_rfl; omega
  · rw [V1 _ (by omega), V1 _ (by omega)]; exact B.slit i hi
  · refine ⟨al, fun i i1 i2 => ?_, fun i hi => ?_, fun k k1 k2 => ?_, fun k k1 k2 e => ?_, fun k k1 k2 tu i hi => ?_, fun k k' k1 k2 k3 tu tu' => ?_⟩
    · change advance B.g (V.p 0) + 1 ≤ advance B.g (V.p i)
      rw [V1 _ (by omega)]
      rcases Nat.lt_or_ge i B.n with r | r
      · rw [V1 _ r.le]; exact F.deep i i1 r.le
      · rw [An _ r]; have := F.deep B.n (by omega) le_rfl; omega
    · change i < B.o at hi
      change advance B.g (V.p i) + 8 ≤ advance B.g (V.p (B.n + M))
      rw [V1 _ (by omega), An _ (by omega)]; have := F.far i hi; push_cast; omega
    · change B.a ≤ k at k1; change k + 1 ≤ B.o at k2
      change V.D (k + 1) = V.D k ∨ V.D (k + 1) = V.D k - 1 ∨ V.D (k + 1) = V.D k + 1 ∨ V.D (k + 1) = V.D k + 2
      rw [V2 _ (by omega), V2 _ (by omega)]; exact F.turns k k1 k2
    · change B.a ≤ k at k1
      change V.D (k + 1) = V.D k - 1 at e; change V.D (k + 2) ≠ V.D (k + 1) - 1
      intro e'
      obtain ⟨q1, -⟩ := cor (k + 1) (by change V.D (k + 2) ≠ _; omega)
      rw [V2 _ (by omega), V2 _ (by omega)] at e e'
      exact F.two k k1 q1 e e'
    · change B.a ≤ k at k1
      obtain ⟨q1, q2⟩ := cor k tu
      change V.p i ≠ V.fin k
      rw [fo k q1]
      rcases Nat.lt_or_ge B.n i with r | r
      · intro e
        have h1 := An i r.le
        rw [e] at h1
        have h2 := Board.adv_nb B.g (B.Γ.p (k + 1)) (B.Γ.D k)
        have h3 := B.target (k + 1) q1
        change advance B.g (B.Γ.p (k + 1) + u (B.Γ.D k)) = _ at h1
        omega
      · rw [V1 _ r]; exact F.ends_ k k1 q1 q2 i r
    · change B.a ≤ k at k1
      obtain ⟨q1, q2⟩ := cor k tu
      obtain ⟨q3, q4⟩ := cor k' tu'
      change V.fin k ≠ V.fin k'
      rw [fo k q1, fo k' q3]; exact F.ends_ne k k' k1 k2 q3 q2 q4

namespace Long
variable {B B' : Board} {M : ℕ}

theorem right (L : Long B B' M) {v : ℤ × ℤ} (h : B.Right v) : B'.Right v := by
  obtain ⟨y, y1, y2, m, W, F⟩ := h
  have on := B.o_lt
  have Ak : ∀ j : ℕ, advance B.g (B'.Γ.p (B.n + j)) = advance B.g (B.Γ.p B.n) + j := fun j => by rw [L.r]; exact (adv_ku_self B.g (B.Γ.p B.n) j).1
  refine ⟨y, by rw [L.a]; exact y1, by rw [L.o]; exact y2, m, W, ⟨F.lt, fun i hi => by rw [L.p i (by omega)]; exact F.same_p i hi, fun i hi => by rw [L.D i (by omega)]; exact F.same_D i hi, by rw [L.D y (by omega)]; exact F.right, F.ends, fun i i1 i2 j hj => ?_, fun i hi => ?_, fun i hi => ?_⟩⟩
  · rcases Nat.lt_or_ge B.n j with r | r
    · intro e
      have a := Ak (j - B.n)
      rw [show B.n + (j - B.n) = j by omega, e] at a
      have := F.high i i2; omega
    · rw [L.p j r]; exact F.off i i1 i2 j r
  · rw [L.g, L.p 0 (Nat.zero_le _)]; exact F.low i hi
  · have a := Ak M
    rw [← L.n] at a
    rw [L.g, a]; have := F.high i hi; omega

/-- the invariant of the phase 3 goes over to the prolonged board -/
theorem inv (L : Long B B' M) {x : ℕ → ℤ} {n : ℝ} {A : Past} {S : Set (ℤ × ℤ)} (I : InvW x n 3 A B S) : InvW x n 3 A B' S := by
  have on := B.o_lt; have al := B.a_le
  refine ⟨?_, I.mem0, fun p v hv => I.right p v ?_, fun h1 h3 i hi j e j1 => ?_, fun p y hy => ?_, fun q => absurd q (by norm_num), fun q => absurd q (by norm_num), fun q => absurd q (by norm_num), fun q => absurd q (by norm_num), fun q => absurd q (by norm_num), fun q => absurd q (by norm_num)⟩
  · have a := I.low
    unfold Board.Low at a ⊢
    rw [L.a, L.g, L.D _ (by omega)]; exact a
  · rcases hv with ⟨k, k1, k2, rfl⟩ | ⟨k, k1, k2, ne, rfl⟩
    · rw [L.a] at k1; rw [L.o] at k2
      exact Or.inl ⟨k, k1, k2, L.p k (by omega)⟩
    · rw [L.a] at k1; rw [L.o] at k2
      rw [L.D _ (by omega), L.D _ (by omega)] at ne
      refine Or.inr ⟨k, k1, k2, ne, ?_⟩
      change B'.Γ.p (k + 1) + u (B'.Γ.D k) = B.Γ.p (k + 1) + u (B.Γ.D k)
      rw [L.p _ (by omega), L.D _ (by omega)]
  · rw [L.a] at hi
    rw [L.p i (by omega)] at e ⊢
    exact I.base h1 h3 i hi j e j1
  · exact (I.lostR p y hy).imp id fun q => ⟨q.1, q.2.imp (fun h => h.grow fun v => L.right) fun h => ⟨h.1, h.2.grow fun v => L.right⟩⟩

/-- the list goes over to the prolonged board -/
theorem half (L : Long B B' M) {N : ℤ} {t : Board} {q₀ f z : ℕ} (h : Half4 N B t q₀ f z) : Half4 N B' t q₀ f z := by
  have ab := h.ab; have af := h.af; have fo := h.fo; have fz := h.fz; have zn := h.zn; have on := B.o_lt
  have p0 := L.p q₀ (by omega); have pz := L.p z (by omega); have Dz := L.D (z - 1) (by omega)
  refine { g3 := by rw [L.g]; exact h.g3, F := L.F, Ft := h.Ft, ab := by rw [L.a]; exact ab, af := af, fo := by rw [L.o]; exact fo, oo := by rw [L.o]; exact h.oo, fz := fz, zn := by rw [L.n]; omega, fzo := by rw [L.o]; exact h.fzo,
           zg := fun k k1 k2 => ?_, lo := by rw [L.g, Dz]; exact h.lo, hi := by rw [L.g, Dz]; exact h.hi, corner := by rw [L.g, Dz]; exact h.corner, atF := by rw [L.g, Dz, L.o]; exact h.atF, x0 := by rw [p0]; exact h.x0, y1 := by rw [p0]; exact h.y1,
           west := fun i i1 i2 => ?_, foot := fun i hi => ?_, up := fun i i1 i2 => ?_, dir := by rw [L.D _ (by omega)]; exact h.dir, 
           side := fun s hs j j2 => by rw [L.g, L.p j (by omega), L.p (z + s) (by omega)]; exact h.side s hs j j2, gt := h.gt, o := h.o, Zn := h.Zn, long := h.long, p := fun j hj => by rw [L.p _ (by omega)]; exact h.p j hj, D := fun j hj => by rw [L.D _ (by omega)]; exact h.D j hj,
           q := by rw [p0]; exact h.q, Dt := h.Dt, strip := h.strip, tall := h.tall, size := fun i i1 i2 => ?_ }
  · rcases Nat.lt_or_ge k B.n with r | r
    · rw [L.D _ r, L.g]; exact h.zg k k1 r
    · rw [L.E _ r, L.g]
  · rcases Nat.lt_or_ge B.n i with r | r
    · have a := L.r (i - B.n)
      rw [show B.n + (i - B.n) = i by omega] at a
      have b := (adv_ku_self B.g (B.Γ.p B.n) (i - B.n)).1
      rw [← a, h.g3, Col4.A3, Col4.A3] at b
      have := h.west B.n (by omega) le_rfl; omega
    · rw [L.p i r]; exact h.west i i1 r
  · rw [L.a] at hi; rw [L.p i (by omega)]; exact h.foot i hi
  · rw [L.a] at i1; rw [L.o] at i2
    rw [L.p i (by omega), L.p (i + 1) (by omega), L.D i (by omega)]; exact h.up i i1 i2
  · rw [L.a] at i1; rw [L.o] at i2
    rw [L.p i (by omega)]; exact h.size i i1 i2

theorem pair (L : Long B B' M) {N : ℤ} {t : Board} {q₀ f z c : ℕ} (H : Pair4 N B t q₀ f z c) : Pair4 N B' t q₀ f z c := by
  have zn := H.m.h.zn; have af := H.m.h.af; have fz := H.m.h.fz; have fo := H.m.h.fo; have on := B.o_lt
  refine ⟨⟨L.half H.m.h, by rw [L.g, L.D (z - 1) (by omega), L.p z (by omega)]; exact H.m.wc, by rw [L.g]; exact H.m.D0, by rw [L.g]; exact H.m.D1⟩, fun i i1 i2 j hj => by rw [L.p j (by omega)]; exact H.newo i i1 i2 j hj, fun k k1 k2 ne i i1 i2 => ?_⟩
  rw [L.a] at k1
  rw [L.D _ (by omega), L.D _ (by omega)] at ne
  change _ ≠ B'.Γ.p (k + 1) + u (B'.Γ.D k)
  rw [L.p _ (by omega), L.D _ (by omega)]; exact H.tips k k1 k2 ne i i1 i2

end Long

end KagomeFront

#print axioms KagomeFront.Form4.pair_old
#print axioms KagomeFront.Pair4.col4
#print axioms KagomeFront.Pair4.geoQ
#print axioms KagomeFront.Pair4.raised
#print axioms KagomeFront.Board.prolong
#print axioms KagomeFront.Long.inv
#print axioms KagomeFront.Long.pair
