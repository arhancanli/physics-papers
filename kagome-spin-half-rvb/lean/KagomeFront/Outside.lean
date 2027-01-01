/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LastState

/-! # Step (d), second half: "all lost cells are outside", as an invariant

Text: "By the invariant all lost cells lie on the right of the arm, those of failed tries on the right of its first ray.  So they are outside."  `lawK` asks this only of a state with `ph = 7`; nothing is said before.
`OutK`: follow the arm and THE PLAN up to the first node on `K'`, then go back along `K'`; this closed curve has winding number `0` round every lost point and does not meet it (written as a sum of crossings; `Loop.out`: it is the winding number, whatever the way back along `K'`).  Tested on walks after every loss, raise and new target line:
Proved: a successful unit keeps it (`OutK.ahead`), a lost step keeps it if a LOCAL condition holds (`OutK.renew`: no older lost point between the old and the new plan, the new lost point outside), step (f) keeps it (`OutK.cut`, `lastO`), and with it the edge that ends on `K'` closes the circuit in the sense of `Surrounds` (`closeO`).
NOT proved: the local condition of `OutK.renew` for the legal plans of Lemma 7.4, and the phases `g ≤ 4`, where the plan ends on the target line and the curve has to be closed outside. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Finset

variable {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {w W : ℤ} {ι : Type} [Fintype ι] {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ} {A : Past} {lost : Set (ℤ × ℤ)}

/-- the memory and the path of the board (the chain, then the plan) as one path -/
def Past.way (A : Past) (B : Board) (i : ℕ) : ℤ × ℤ := if i ≤ A.e then A.p i else B.Γ.p (B.a + (i - A.e))

/-- `q` follows the arm and the plan up to the node number `z` and goes back along `K'` to the first node of the arm -/
structure Loop (x : ℕ → ℤ) (A : Past) (B : Board) (z M : ℕ) (q : ℕ → ℤ × ℤ) : Prop where
  len : A.e + (z - B.a) ≤ M
  arm : ∀ i, i ≤ A.e + (z - B.a) → q i = A.way B i
  back : ∀ i, A.e + (z - B.a) ≤ i → i ≤ M → ∃ j, 1 ≤ j ∧ q i = kn x j
  nb : ∀ i, i < M → Nb (q i) (q (i + 1))
  closed : q M = q 0

/-- signed number of crossings of the coarse edge `v w`, taken as three steps, with the half-row to the right of `y` -/
def fc (y v w : ℤ × ℤ) : ℤ := cross y (third v w 0) (third v w 1) + cross y (third v w 1) (third v w 2) + cross y (third v w 2) (third v w 3)

/-- `y` is not on the coarse edge `v w` -/
def OffE (y v w : ℤ × ℤ) : Prop := ∀ r : ℤ, 0 ≤ r → r ≤ 3 → third v w r ≠ y

/-- the crossings of `K'` from `e_0` down to the row `-j` -/
def kG (x : ℕ → ℤ) (y : ℤ × ℤ) (j : ℕ) : ℤ := ∑ i ∈ range j, fc y (kn x i) (kn x (i + 1))

/-- the arm, the plan up to the node number `z` (on `K'`, row `-b`) and `K'` back to the row `-a` go round `y` zero times and do not meet it -/
def OutAt (x : ℕ → ℤ) (A : Past) (B : Board) (z a b : ℕ) (y : ℤ × ℤ) : Prop :=
  ∑ i ∈ range (A.e + (z - B.a)), fc y (A.way B i) (A.way B (i + 1)) + kG x y a - kG x y b = 0 ∧ (∀ i, i < A.e + (z - B.a) → OffE y (A.way B i) (A.way B (i + 1))) ∧ ∀ j, OffE y (kn x j) (kn x (j + 1))

/-- **the lost cells are on the right of the arm and of the plan** (phases 5 and 6); `lost`: the ends of lost steps that are no coarse nodes, on the lattice of steps -/
def OutK (x : ℕ → ℤ) (A : Past) (B : Board) (lost : Set (ℤ × ℤ)) : Prop := ∃ z b a : ℕ, B.o < z ∧ z ≤ B.n ∧ 1 ≤ b ∧ B.Γ.p z = kn x b ∧ (∀ i, B.o ≤ i → i < z → LeftK x (B.Γ.p i)) ∧ A.p 0 = kn x a ∧ ∀ y ∈ lost, OutAt x A B z a b y

theorem not_left (x : ℕ → ℤ) (b : ℕ) : ¬ LeftK x (kn x b) := fun h => lt_irrefl _ (h b rfl)

theorem kn_row {x : ℕ → ℤ} {j j' : ℕ} (h : kn x j = kn x j') : j = j' := by
  have := congrArg Prod.snd h
  simp only [kn] at this
  omega

theorem cross_swap (y v w : ℤ × ℤ) : cross y w v = -cross y v w := by simp only [cross]; ring

theorem third_swap (v w : ℤ × ℤ) (r : ℤ) : third w v r = third v w (3 - r) := by unfold third; apply Prod.ext <;> simp only <;> ring

theorem fc_swap (y v w : ℤ × ℤ) : fc y w v = -fc y v w := by
  unfold fc
  rw [third_swap v w 0, third_swap v w 1, third_swap v w 2, third_swap v w 3, cross_swap y (third v w (3 - 1)) (third v w (3 - 0)), cross_swap y (third v w (3 - 2)) (third v w (3 - 1)), cross_swap y (third v w (3 - 3)) (third v w (3 - 2))]
  norm_num
  ring

theorem OffE.swap {y v w : ℤ × ℤ} (h : OffE y v w) : OffE y w v := fun r h0 h3 => by rw [third_swap]; exact h (3 - r) (by omega) (by omega)

theorem fine_sum (y : ℤ × ℤ) (q : ℕ → ℤ × ℤ) : ∀ M : ℕ, wind y (fineP q) (3 * M) = ∑ i ∈ range M, fc y (q i) (q (i + 1))
  | 0 => by simp [wind]
  | M + 1 => by
    have a := fine_sum y q M
    have e : ∀ r : ℕ, r ≤ 3 → fineP q (3 * M + r) = third (q M) (q (M + 1)) r := fun r hr => fineP_at q M r hr
    have e0 := e 0 (by omega); have e1 := e 1 (by omega); have e2 := e 2 (by omega); have e3 := e 3 le_rfl
    push_cast at e0 e1 e2 e3
    rw [Nat.add_zero] at e0
    unfold wind at a ⊢
    rw [show 3 * (M + 1) = 3 * M + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, a, sum_range_succ]
    rw [show 3 * M + 1 + 1 = 3 * M + 2 by ring, show 3 * M + 2 + 1 = 3 * M + 3 by ring, e0, e1, e2, e3]
    unfold fc
    ring

/-- two neighbours on `K'` -/
theorem kn_nb {x : ℕ → ℤ} {j j' : ℕ} (h : Nb (kn x j) (kn x j')) : j' = j + 1 ∨ j = j' + 1 := by
  have nn := nb_cases h
  simp only [kn] at nn
  by_cases e : j = j'
  · subst e; omega
  · omega

/-- **The number does not depend on the way back along `K'`.** -/
theorem Loop.out {B : Board} {z M a b : ℕ} {q : ℕ → ℤ × ℤ} (L : Loop x A B z M q) (za : B.a < z) (pa : A.p 0 = kn x a) (pb : A.way B (A.e + (z - B.a)) = kn x b) {y : ℤ × ℤ} (O : OutAt x A B z a b y) :
    wind y (fineP q) (3 * M) = 0 ∧ ∀ i, i ≤ 3 * M → fineP q i ≠ y := by
  obtain ⟨o1, o2, o3⟩ := O
  obtain ⟨m, hm⟩ : ∃ m, m = A.e + (z - B.a) := ⟨_, rfl⟩
  have Ln := L.len; have La := L.arm; have Lb := L.back
  rw [← hm] at o1 o2 Ln La Lb pb
  have q0 : q 0 = kn x a := by rw [La 0 (Nat.zero_le _), ← pa]; exact if_pos (Nat.zero_le _)
  have back : ∀ l, m + l ≤ M → ∀ j, q (m + l) = kn x j → ∑ i ∈ range l, fc y (q (m + i)) (q (m + i + 1)) = kG x y j - kG x y b := by
    intro l
    induction l with
    | zero =>
      intro _ j hj
      rw [Nat.add_zero, La m le_rfl, pb] at hj
      rw [← kn_row hj, sum_range_zero, sub_self]
    | succ l ih =>
      intro hl j hj
      obtain ⟨j', -, e'⟩ := Lb (m + l) (by omega) (by omega)
      have hj : q (m + l + 1) = kn x j := hj
      have nn := L.nb (m + l) (by omega)
      rw [sum_range_succ, ih (by omega) j' e', e', hj]
      rw [e', hj] at nn
      rcases kn_nb nn with rfl | rfl
      · unfold kG; rw [sum_range_succ]; ring
      · rw [fc_swap y (kn x j) (kn x (j + 1))]; unfold kG; rw [sum_range_succ]; ring
  refine ⟨?_, fun i hi => ?_⟩
  · rw [fine_sum]
    obtain ⟨l, rfl⟩ : ∃ l, M = m + l := ⟨M - m, by omega⟩
    rw [sum_range_add, back l le_rfl a (by rw [L.closed, q0])]
    rw [sum_congr rfl (fun i hi => by rw [La i (mem_range.1 hi).le, La (i + 1) (mem_range.1 hi)])]
    linarith
  · have edge : ∀ i, i < M → OffE y (q i) (q (i + 1)) := fun i hi => by
      rcases Nat.lt_or_ge i m with c | c
      · rw [La i c.le, La (i + 1) c]; exact o2 i c
      · obtain ⟨j, -, e⟩ := Lb i c hi.le
        obtain ⟨j', -, e'⟩ := Lb (i + 1) (by omega) hi
        have nn := L.nb i hi
        rw [e, e'] at nn ⊢
        rcases kn_nb nn with rfl | rfl
        · exact o3 j
        · exact (o3 j').swap
    have M0 : 0 < M := by omega
    rcases Nat.lt_or_ge i (3 * M) with c | c
    · exact edge (i / 3) (by omega) ((i % 3 : ℕ) : ℤ) (by omega) (by omega)
    · obtain rfl : i = 3 * M := by omega
      have e := fineP_at q M 0 (by omega)
      rw [Nat.add_zero] at e
      have t0 : ∀ v w w' : ℤ × ℤ, third v w ((0 : ℕ) : ℤ) = third v w' 0 := fun v w w' => by unfold third; simp
      rw [e, L.closed, t0 (q 0) (q (M + 1)) (q 1)]
      exact edge 0 M0 0 le_rfl (by omega)

theorem way_congr {B B' : Board} (ea : B'.a = B.a) {N : ℕ} (hN : B.a ≤ N) (h : ∀ i, i ≤ N → B'.Γ.p i = B.Γ.p i) {i : ℕ} (hi : i ≤ A.e + (N - B.a)) : A.way B' i = A.way B i := by
  unfold Past.way
  split_ifs with c
  · rfl
  · rw [ea, h _ (by omega)]

theorem OutAt.congr {B B' : Board} (ea : B'.a = B.a) {z a b : ℕ} (hz : B.a ≤ z) (h : ∀ i, i ≤ z → B'.Γ.p i = B.Γ.p i) {y : ℤ × ℤ} (O : OutAt x A B z a b y) : OutAt x A B' z a b y := by
  obtain ⟨o1, o2, o3⟩ := O
  refine ⟨?_, fun i hi => ?_, o3⟩
  · rw [ea, sum_congr rfl (fun i hi => by rw [way_congr ea hz h (mem_range.1 hi).le, way_congr ea hz h (mem_range.1 hi)])]; exact o1
  · rw [ea] at hi; rw [way_congr ea hz h hi.le, way_congr ea hz h hi]; exact o2 i hi

/-- a successful unit that does not touch `K'` -/
theorem OutK.ahead {s t : Board} (H : Ahead s t) (O : OutK x A s lost) (l : ∀ i, s.o ≤ i → i ≤ t.o → LeftK x (s.Γ.p i)) : OutK x A t lost := by
  obtain ⟨z, b, a, h1, h2, h3, h4, h5, h7, h6⟩ := O
  have e1 := H.n; have e3 := H.lt; have al := s.a_le
  have z1 : t.o < z := by
    by_contra c
    have q := l z h1.le (by omega)
    rw [h4] at q
    exact not_left x b q
  exact ⟨z, b, a, z1, by omega, h3, by rw [H.p z h2]; exact h4, fun i i1 i2 => by rw [H.p i (by omega)]; exact h5 i (by omega) i2, h7, fun y hy => (h6 y hy).congr H.a (by omega) (fun i hi => H.p i (by omega))⟩

/-- the target line is put anew behind `K'` (step (f)) -/
theorem OutK.cut {B B' : Board} (k : KLine x w) (e2 : B'.a = B.a) (e3 : B'.o = B.o) (e4 : ∀ i, B'.Γ.p i = B.Γ.p i) {T : ℕ} (T9 : 9 ≤ T) (gT : (B'.Γ.p B'.n).2 = -(T : ℤ)) (xT : x (T - 9) + 9 ≤ (B'.Γ.p B'.n).1)
    (O : OutK x A B lost) : OutK x A B' lost := by
  obtain ⟨z, b, a, h1, h2, h3, h4, h5, h7, h6⟩ := O
  have on := B'.o_lt
  have ao := B.a_le
  have zn : z ≤ B'.n := by
    by_contra c
    have q := h5 B'.n (by omega) (by omega)
    rw [← e4] at q
    have a := q T gT
    have b := (k.lip (T - 9) 9).2
    rw [Nat.sub_add_cancel T9] at b
    push_cast at b
    omega
  exact ⟨z, b, a, by omega, zn, h3, by rw [e4]; exact h4, fun i i1 i2 => by rw [e4]; exact h5 i (by omega) i2, h7, fun y hy => (h6 y hy).congr e2 (by omega) (fun i _ => e4 i)⟩

/-- the part of the plan from the node number `y₀` to `K'`, and `K'` from there up to `e_0` -/
def planSum (x : ℕ → ℤ) (B : Board) (y₀ z b : ℕ) (y : ℤ × ℤ) : ℤ := ∑ i ∈ range (z - y₀), fc y (B.Γ.p (y₀ + i)) (B.Γ.p (y₀ + i + 1)) - kG x y b

/-- **A lost step.**  What is left is LOCAL: for every older lost point the new plan counts as the old one (`old`: it is not between them), and the new lost points are outside (`new`). -/
theorem OutK.renew {s t : Board} {y₀ zt bt : ℕ} (H : RenewAt s t y₀) (last : A.p A.e = s.Γ.p s.a) (O : OutK x A s lost) (z1 : t.o < zt) (z2 : zt ≤ t.n) (b1 : 1 ≤ bt) (pz : t.Γ.p zt = kn x bt) (l : ∀ i, t.o ≤ i → i < zt → LeftK x (t.Γ.p i)) {fresh : Set (ℤ × ℤ)}
    (old : ∀ zs bs, s.o < zs → zs ≤ s.n → s.Γ.p zs = kn x bs → (∀ i, s.o ≤ i → i < zs → LeftK x (s.Γ.p i)) → ∀ y ∈ lost, planSum x t y₀ zt bt y = planSum x s y₀ zs bs y ∧ ∀ i, y₀ ≤ i → i < zt → OffE y (t.Γ.p i) (t.Γ.p (i + 1)))
    (new : ∀ a, A.p 0 = kn x a → ∀ y ∈ fresh, OutAt x A t zt a bt y) : OutK x A t (lost ∪ fresh) := by
  obtain ⟨z, b, a, h1, h2, h3, h4, h5, h7, h6⟩ := O
  have e1 := H.y_le; have e2 := H.a; have e3 := H.o_ge; have e5 := H.a_le
  have way : ∀ B : Board, A.p A.e = B.Γ.p B.a → ∀ i, A.way B (A.e + i) = B.Γ.p (B.a + i) := fun B hB i => by
    unfold Past.way
    split_ifs with c
    · obtain rfl : i = 0 := by omega
      exact hB
    · rw [show A.e + i - A.e = i by omega]
  have last' : A.p A.e = t.Γ.p t.a := by rw [e2, H.p s.a e5]; exact last
  have split : ∀ (B : Board) (z : ℕ), A.p A.e = B.Γ.p B.a → B.a ≤ y₀ → y₀ ≤ z → ∀ y, ∑ i ∈ range (A.e + (z - B.a)), fc y (A.way B i) (A.way B (i + 1)) =
      ∑ i ∈ range (A.e + (y₀ - B.a)), fc y (A.way B i) (A.way B (i + 1)) + ∑ i ∈ range (z - y₀), fc y (B.Γ.p (y₀ + i)) (B.Γ.p (y₀ + i + 1)) := fun B z hB c1 c2 y => by
    rw [show A.e + (z - B.a) = A.e + (y₀ - B.a) + (z - y₀) by omega, sum_range_add]
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    rw [show A.e + (y₀ - B.a) + i = A.e + (y₀ - B.a + i) by ring, way B hB, show A.e + (y₀ - B.a + i) + 1 = A.e + (y₀ - B.a + i + 1) by ring, way B hB, show B.a + (y₀ - B.a + i) = y₀ + i by omega, show B.a + (y₀ - B.a + i + 1) = y₀ + i + 1 by omega]
  refine ⟨zt, bt, a, z1, z2, b1, pz, l, h7, fun y hy => ?_⟩
  rcases hy with hy | hy
  · obtain ⟨o1, o2, o3⟩ := h6 y hy
    obtain ⟨d1, d2⟩ := old z b h1 h2 h4 h5 y hy
    have same : ∀ i, i ≤ A.e + (y₀ - s.a) → A.way t i = A.way s i := fun i hi => way_congr e2 e5 H.p hi
    refine ⟨?_, fun i hi => ?_, o3⟩
    · rw [split s z last e5 (by omega)] at o1
      rw [split t zt last' (by omega) (by omega), e2, sum_congr rfl (fun i hi => by rw [same i (mem_range.1 hi).le, same (i + 1) (mem_range.1 hi)])]
      unfold planSum at d1
      linarith
    · rw [e2] at hi
      rcases Nat.lt_or_ge i (A.e + (y₀ - s.a)) with c | c
      · rw [same i c.le, same (i + 1) c]; exact o2 i (by omega)
      · obtain ⟨m, rfl⟩ : ∃ m, i = A.e + m := ⟨i - A.e, by omega⟩
        rw [show A.e + m + 1 = A.e + (m + 1) by ring, way t last', way t last', e2]
        exact d2 (s.a + m) (by omega) (by omega)
  · exact new a h7 y hy

/-- **`lawK` with the invariant of the lost cells** in the phases 5 and 6 -/
def lawO (c : Params) (K Kf : ℝ) (Λ : Law) (x : ℕ → ℤ) (W : ℤ) : Law where
  Mark := Mem c K Kf Λ
  legal ph clock start late turn V B tag mk := (lawK c K Kf Λ x W).legal ph clock start late turn V B tag mk ∧ (¬ start → 5 ≤ ph → ph ≤ 6 → OutK x mk.past B mk.lost)

def State.toK (s : State c K Kf (lawO c K Kf Λ x W)) : State c K Kf (lawK c K Kf Λ x W) :=
  ⟨s.ph, s.clock, s.start, s.late, s.turn, s.V, s.B, s.tag, s.dir_eq, s.below, s.above, s.cost_ge, s.cost_last, s.late_of, s.turn_late, s.tag_le, s.tag_mono, s.mark, s.legal.1, s.fresh⟩

def State.toO (t : State c K Kf (lawK c K Kf Λ x W)) (h : ¬ t.start → 5 ≤ t.ph → t.ph ≤ 6 → OutK x t.mark.past t.B t.mark.lost) : State c K Kf (lawO c K Kf Λ x W) :=
  ⟨t.ph, t.clock, t.start, t.late, t.turn, t.V, t.B, t.tag, t.dir_eq, t.below, t.above, t.cost_ge, t.cost_last, t.late_of, t.turn_late, t.tag_le, t.tag_mono, t.mark, ⟨t.legal, h⟩, t.fresh⟩

/-- **Step (f) with the lost cells**: `LastK` for `lawO` -/
theorem lastO (Rm : Room c K Kf) (P : Fare f η) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (k : KLine x w) (hW : w + 6 ≤ W) (w2 : 27 + (w : ℝ) ≤ c.K₂) (b1 : K / c.η + 1 ≤ c.n / 1048576) (b2 : 9 + c.K₂ + w ≤ c.n / 4)
    (C : Coins (State c K Kf (lawO c K Kf (lawF f c.n) x W)) ι) (s : State c K Kf (lawO c K Kf (lawF f c.n) x W)) (p5 : s.ph = 5) (ns : ¬ s.start) (tn : s.turn) (sf : (ruleOf C).safe c s) (S : (ruleOf C).Sector c s) (d : Due s) :
    ∃ D : Coins (State c K Kf (lawO c K Kf (lawF f c.n) x W)) ι, ∀ i, LastMove s (D.next s i) ∧ (D.next s i).mark.lost = s.mark.lost := by
  let C' : Coins (State c K Kf (lawK c K Kf (lawF f c.n) x W)) ι := ⟨fun _ i => C.p s i, fun t _ => t, fun _ i => C.p_nonneg s i, fun _ => C.p_sum s⟩
  obtain ⟨t, M, h1, h2, -, -, h6, -, T, T9, gT, xT⟩ := lastK_state (C := C') Rm P hη hK k hW w2 b1 b2 s.toK p5 ns tn sf S d
  have O : OutK x s.mark.past s.B s.mark.lost := s.legal.2 ns (by omega) (by omega)
  have O' : OutK x t.mark.past t.B t.mark.lost := by rw [h1, h2]; exact O.cut k M.a M.o h6 T9 gT xT
  exact ⟨{ C with next := fun _ _ => t.toO (fun _ _ _ => O') }, fun _ => ⟨⟨M.turn, M.low, M.ph, M.start, M.a, M.o, M.chain, M.below, M.cost⟩, h2⟩⟩

/-- **Step (d).**  In phase 6 let the next edge of the plan end on `K'` and be cut.  Then there is the state with a closed circuit (`Surrounds`), with the SAME lost cells, all outside. -/
theorem closeO (Rm : Room c K Kf) (k : KLine x w) (hn : 1048576 ≤ c.n) (s : State c K Kf (lawO c K Kf Λ x W)) (p6 : s.ph = 6) (ns : ¬ s.start) (R : Round s) (fr : ∀ j, av j (s.B.Γ.p s.B.o) ≤ c.n / 2) {b' : ℕ} (v : s.B.Γ.p (s.B.o + 1) = kn x b') :
    ∃ t : State c K Kf (lawO c K Kf Λ x W), t.ph = 7 ∧ ¬ t.start ∧ t.V = s.V ∧ t.B = s.B ∧ t.mark = s.mark ∧
      ∃ (P : ℕ → ℤ × ℤ) (m M : ℕ) (q : ℕ → ℤ × ℤ), Surrounds (fineCut (cutBy x P m)) t.mark.lost (3 * c.n) M q := by
  obtain ⟨-, -, L3, -, -, L6, -⟩ := s.legal.1
  obtain ⟨F, sz⟩ := L3 ns (by omega)
  obtain ⟨le, -⟩ := L6 ns p6
  obtain ⟨z, b, a, h1, h2, h3, h4, h5, h7, h6⟩ := s.legal.2 ns (by omega) (by omega)
  have ao := s.B.a_le
  have on := s.B.o_lt
  have zo : z = s.B.o + 1 := by
    by_contra c
    have q := h5 (s.B.o + 1) (by omega) (by omega)
    rw [v] at q
    exact not_left x b' q
  subst zo
  have sv : ∀ j, av j (s.B.Γ.p (s.B.o + 1)) ≤ c.n := fun j => by
    have a := (abs_le.1 (s.B.Γ.near j (m := 1) (Nat.le_succ s.B.o) le_rfl h2)).2
    push_cast at a
    linarith [fr j]
  obtain ⟨M, q, c1, c2, c3, c4⟩ := Past.closed Rm k (s := s.toK) hn p6 R F sz (fun i i1 i2 t6 => (le i i1 i2).2 t6) (v := s.B.Γ.p (s.B.o + 1)) (s.B.Γ.nb on) sv h3 h4
  have H := c4 ∅ (fun z hz => hz.elim)
  change s.mark.past.len s.B ≤ M at c1
  change ∀ i, i ≤ s.mark.past.len s.B → q i = s.mark.past.arm s.B (s.B.Γ.p (s.B.o + 1)) i at c2
  change ∀ i, s.mark.past.len s.B ≤ i → i ≤ M → ∃ j, 1 ≤ j ∧ q i = kn x j at c3
  unfold Past.len at c1 c2 c3
  have loop : Loop x s.mark.past s.B (s.B.o + 1) M q := by
    refine ⟨by omega, fun i hi => ?_, fun i hi => c3 i (by omega), fun i hi => (H.edge i hi).1, H.closed⟩
    rw [c2 i (by omega)]
    unfold Past.arm Past.way
    split_ifs with a1 a2
    · rfl
    · rfl
    · rw [show s.B.a + (i - s.mark.past.e) = s.B.o + 1 by omega]
  have pb : s.mark.past.way s.B (s.mark.past.e + (s.B.o + 1 - s.B.a)) = kn x b := by
    unfold Past.way
    rw [if_neg (by omega), show s.B.a + (s.mark.past.e + (s.B.o + 1 - s.B.a) - s.mark.past.e) = s.B.o + 1 by omega]
    exact h4
  have Sd := fine_surrounds H (fun y hy => loop.out (by omega) h7 pb (h6 y hy))
  refine ⟨⟨7, s.clock, False, False, False, s.V, s.B, s.tag, ?_, fun h => absurd h (by norm_num), fun _ h => absurd h (by norm_num), fun _ h => absurd h (by norm_num), fun _ h => absurd h (by norm_num), fun h => absurd h (by norm_num), fun h => h,
    fun i h1 h2 => ?_, s.tag_mono, s.mark, ⟨⟨fun h => absurd h (by norm_num), fun h => h.elim, fun _ h => absurd h (by norm_num), fun _ h => absurd h (by norm_num), fun _ h => absurd h (by norm_num), fun _ h => absurd h (by norm_num), fun _ => ⟨_, _, _, _, Sd⟩⟩,
      fun _ _ h => absurd h (by norm_num)⟩, fun h => absurd h (by norm_num)⟩, rfl, fun h => h, rfl, rfl, rfl, _, _, _, _, Sd⟩
  · rw [s.dir_eq, if_neg (by omega), if_neg (by norm_num)]
  · have := s.tag_le i h1 h2; omega

end KagomeFront
