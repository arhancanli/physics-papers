/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.SeesArmUnit
import KagomeFront.CloseParts

/-! # The invariant of the recorded points: a path into the open

**`FreeI`**: every recorded point has a path of steps to the far region that meets no point of `K'` (the whole half line), of the memory, of the chain, of the plan up to its first node on `K'` and of the overshoots of the plan up to there.
**`hold6_of_free`**: `Hold6` for ANY result of a unit (new board `t`, recorded points `L`) from `FreeI` for `t`, `L`.  `bars_go`: a completed unit keeps `FreeI`.  `touch_first`, `touch_second`: the two `OutC` of `SeesEnd`.
**`MemOut`**: every step of the memory has a side that is not on the left of `K'` below the row 0; `arm_kept`: then no try that begins on the left of `K'` loses a step of the memory.
Left open: `FreeI` after a loss (the new plan lies on the left of the old one), and its start. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win

variable {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {w W : ℤ} {n : ℝ} {A : Past} {B t : Board} {L : Set (ℤ × ℤ)}

/-- no node of the plan with a number in `(o, i]` lies on `K'` -/
def Before (x : ℕ → ℤ) (B : Board) (i : ℕ) : Prop := ∀ i', B.o < i' → i' ≤ i → ∀ b : ℕ, B.Γ.p i' ≠ kn x b

/-- the edges that the path of a recorded point avoids -/
inductive Bars (x : ℕ → ℤ) (A : Past) (B : Board) : ℤ × ℤ → ℤ × ℤ → Prop
  | line (j : ℕ) : Bars x A B (kn x (j + 1)) (kn x j)
  | memory (i : ℕ) (h : i < A.e) : Bars x A B (A.p i) (A.p (i + 1))
  | path (i : ℕ) (h1 : B.a ≤ i) (h2 : i < B.n) (h : Before x B i) : Bars x A B (B.Γ.p i) (B.Γ.p (i + 1))
  | tip (i : ℕ) (h1 : B.o ≤ i) (h2 : i + 1 < B.n) (h3 : B.Γ.D (i + 1) ≠ B.Γ.D i) (h : Before x B (i + 1)) : Bars x A B (B.Γ.p (i + 1)) (B.Γ.fin i)

/-- **the invariant** -/
def FreeI (x : ℕ → ℤ) (n : ℝ) (A : Past) (B : Board) (L : Set (ℤ × ℤ)) : Prop := ∀ y ∈ L, ∃ (k : ℕ) (r : ℕ → ℤ × ℤ), r 0 = y ∧ (∀ i, i < k → Nb (r i) (r (i + 1))) ∧ (∃ j, 3 * n < av j (r k)) ∧
  ∀ i, i ≤ k → ∀ (a b : ℤ × ℤ) (ρ : ℤ), Bars x A B a b → 0 ≤ ρ → ρ ≤ 3 → r i ≠ third a b ρ

theorem freeI_empty : FreeI x n A B ∅ := fun _ h => h.elim

/-- fewer edges, fewer points -/
theorem FreeI.sub (F : FreeI x n A B L) {A' : Past} {B' : Board} {L' : Set (ℤ × ℤ)} (l : L' ⊆ L) (h : ∀ a b, Bars x A' B' a b → Bars x A B a b) : FreeI x n A' B' L' := fun y hy => by
  obtain ⟨k, r, h0, h1, h2, h3⟩ := F y (l hy)
  exact ⟨k, r, h0, h1, h2, fun i hi a b ρ e => h3 i hi a b ρ (h a b e)⟩

theorem FreeI.out (F : FreeI x n A B L) {P : ℕ → ℤ × ℤ} {e : ℕ} (h : ∀ a b, cutBy x P e a b → Bars x A B a b) : OutC x n P e L := outC_of_free fun y hy => by
  obtain ⟨k, r, h0, h1, h2, h3⟩ := F y hy
  exact ⟨k, r, h0, h1, h2, fun i hi a b ρ e => h3 i hi a b ρ (h a b e)⟩

/-- an arm made of the memory, the nodes of `B` up to the number `B'.o` and one more edge -/
theorem arm_bars {B' : Board} (last : A.p A.e = B.Γ.p B.a) (ea : B'.a = B.a) (no : Before x B B'.o) (on : B'.o ≤ B.n) (ep : ∀ i, B.a ≤ i → i ≤ B'.o → B'.Γ.p i = B.Γ.p i) {v : ℤ × ℤ} (ev : Bars x A B (B.Γ.p B'.o) v) {a b : ℤ × ℤ}
    (h : cutBy x (A.arm B' v) (A.len B') a b) : Bars x A B a b := by
  have ab := B'.a_le
  rcases h with ⟨j, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
  · exact .line j
  · unfold Past.len at hi
    rcases Nat.lt_or_ge i A.e with q | q
    · have e1 : A.arm B' v i = A.p i := by unfold Past.arm; rw [if_pos (by omega)]
      have e2 : A.arm B' v (i + 1) = A.p (i + 1) := by unfold Past.arm; rw [if_pos (by omega)]
      rw [e1, e2]; exact .memory i q
    · have e1 : A.arm B' v i = B.Γ.p (B.a + (i - A.e)) := by
        unfold Past.arm
        rcases Nat.lt_or_ge A.e i with r | r
        · rw [if_neg (by omega), if_pos (by omega), ea]; exact ep _ (by omega) (by omega)
        · obtain rfl : i = A.e := by omega
          rw [if_pos le_rfl, last, Nat.sub_self, Nat.add_zero]
      rcases Nat.lt_or_ge i (A.e + (B'.o - B'.a)) with r | r
      · have e2 : A.arm B' v (i + 1) = B.Γ.p (B.a + (i - A.e) + 1) := by
          unfold Past.arm
          rw [if_neg (by omega), if_pos (by omega), ea, show B.a + (i + 1 - A.e) = B.a + (i - A.e) + 1 by omega]
          exact ep _ (by omega) (by omega)
        rw [e1, e2]
        exact .path _ (by omega) (by omega) fun i' h1 h2 => no i' h1 (by omega)
      · have e2 : A.arm B' v (i + 1) = v := by unfold Past.arm; rw [if_neg (by omega), if_neg (by omega)]
        rw [e1, e2, show B.a + (i - A.e) = B'.o by omega]; exact ev

/-- a completed unit: no new edge has to be avoided -/
theorem bars_go {j : ℕ} {h : B.o + j < B.n} (no : Before x B (B.o + j)) {a b : ℤ × ℤ} (q : Bars x A (B.go j h) a b) : Bars x A B a b := by
  have ex : ∀ i, Before x (B.go j h) i → Before x B i := fun i f i' h1 h2 => by
    rcases Nat.lt_or_ge (B.o + j) i' with r | r
    · exact f i' r h2
    · exact no i' h1 r
  cases q with
  | line j => exact .line j
  | memory i h => exact .memory i h
  | path i h1 h2 f => exact .path i h1 h2 (ex _ f)
  | tip i h1 h2 h3 f => exact .tip i (le_trans (Nat.le_add_right _ _) h1) h2 h3 (ex _ f)

/-- the memory keeps away from the region on the left of `K'` -/
def MemOut (x : ℕ → ℤ) (A : Past) : Prop := ∀ q ∈ armSteps A.p A.e, ∃ T, q ∈ sides T ∧ ¬ LeftTri x T

/-- the field `arm` of `UnitSix` (proof as `unit_keep`) -/
theorem arm_kept (k : KLine x w) (mo : MemOut x A) {N : ℕ} {z : Cell} (inK : ∀ q ∈ kSteps x N, q ∈ z.M) {i : ℕ} (lf : LeftK x (B.beg i)) (deep : (B.beg i).2 ≤ -6) (big : -(N : ℤ) + 6 ≤ (B.beg i).2) :
    ∀ q ∈ armSteps A.p A.e, (z.cuts (B.steps i)).Kept (B.stepAt i) q := fun q hq => by
  obtain ⟨T, h, n⟩ := mo q hq
  have t3 : i % 3 < 3 := Nat.mod_lt _ (by norm_num)
  refine ⟨T, h, fun hT => n ?_⟩
  have o2 : (org (B.beg i) (dir6 (B.Γ.D B.o)) (i % 3)).2 = 3 * (B.beg i).2 + ((i % 3 : ℕ) : ℤ) * (U (dir6 (B.Γ.D B.o))).2 := by simp [Win.org, Win.go]
  refine win_left k (M := (z.cuts (B.steps i)).M) (fun q hq => (Cell.mem_cuts _ _).2 (Or.inl (inK q hq))) (dir6_lt (B.Γ.D B.o)) ?_ ?_ (edge_left k (dir6_lt _) lf (by omega) t3) hT
  · rw [o2]; rcases U_val (dir6_lt (B.Γ.D B.o)) with ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ <;> rw [b] <;> omega
  · rw [o2]; rcases U_val (dir6_lt (B.Γ.D B.o)) with ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ <;> rw [b] <;> omega

/-- **the one invariant**: `FreeI` in every phase, `MemOut` from phase 5 on -/
def InvO (x : ℕ → ℤ) (n : ℝ) : Inv := fun ph A B L => FreeI x n A B L ∧ (5 ≤ ph → MemOut x A)

/-- **`Hold6` for any result of a unit** -/
theorem hold6_of_free {s : State c K Kf (lawI c K Kf Λ x W (InvO x c.n))} (F : FreeI x c.n s.mark.past t L) (mo : MemOut x s.mark.past) (last : s.mark.past.p s.mark.past.e = t.Γ.p t.a) : Hold6 s t L where
  keep := fun t' _ e1 e2 e3 => by rw [e1, e2, e3]; exact ⟨F, fun _ => mo⟩
  out := fun B' ea ob ep => by
    have a1 := B'.a_le
    have a2 := t.o_lt
    refine F.out fun a b h => arm_bars (B := t) last ea.symm (fun i' h1 h2 => by omega) (by omega) (fun i _ h2 => ep i (by omega)) ?_ h
    rw [ep _ le_rfl]
    exact .path _ (by omega) (by omega) fun i' h1 h2 => by omega

/-- the first edge of the unit ends on `K'` -/
theorem touch_first (F : FreeI x n A B L) (last : A.p A.e = B.Γ.p B.a) : OutC x n (A.arm (B.upTo B.o le_rfl B.o_lt) (B.Γ.p (B.o + 1))) (A.len (B.upTo B.o le_rfl B.o_lt)) L :=
  F.out fun _ _ h => arm_bars (B := B) (B' := B.upTo B.o le_rfl B.o_lt) last rfl (fun i' h1 h2 => absurd h2 (not_le.2 h1)) B.o_lt.le (fun _ _ _ => rfl) (.path _ B.a_le B.o_lt fun i' h1 h2 => absurd h2 (not_le.2 h1)) h

/-- the second edge or the overshoot ends on `K'` -/
theorem touch_second (F : FreeI x n A B L) (last : A.p A.e = B.Γ.p B.a) (h : B.o + 1 < B.n) (no : ∀ b : ℕ, B.Γ.p (B.o + 1) ≠ kn x b) :
    OutC x n (A.arm (B.upTo (B.o + 1) (Nat.le_succ _) h) (B.Γ.fin B.o)) (A.len (B.upTo (B.o + 1) (Nat.le_succ _) h)) L := by
  have ao := B.a_le
  have bf : Before x B (B.o + 1) := fun i' h1 h2 => by
    obtain rfl : i' = B.o + 1 := by omega
    exact no
  refine F.out fun _ _ q => arm_bars (B := B) (B' := B.upTo (B.o + 1) (Nat.le_succ _) h) last rfl bf h.le (fun _ _ _ => rfl) ?_ q
  change Bars x A B (B.Γ.p (B.o + 1)) (B.Γ.fin B.o)
  by_cases e : B.Γ.D (B.o + 1) = B.Γ.D B.o
  · have f : B.Γ.fin B.o = B.Γ.p (B.o + 1 + 1) := by rw [B.Γ.step (B.o + 1) h, e]; rfl
    rw [f]; exact .path _ (by omega) h bf
  · exact .tip _ le_rfl h e bf

end KagomeFront

#print axioms KagomeFront.hold6_of_free
#print axioms KagomeFront.touch_second
#print axioms KagomeFront.bars_go
#print axioms KagomeFront.arm_kept
