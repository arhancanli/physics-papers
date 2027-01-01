/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.SeesArmFree

/-! # The region of phase 6 ends at the target line

Step (f) puts the target line nine rows below the CHAIN; cells lost earlier may lie below it, and there `Board.Right` is false.  So `FitsInZ` must not be asked on all of `NearK`.
**`NearB x r`**: `NearK` above the row `r` of the target line.  `unit_band`, **`unitSix_band`**: `unit_line`, `unitSix_line` from fields on `NearB` only, the field `arm` from `MemOut`.  `nearB_move`: a unit does not change the region. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win

variable {x : ℕ → ℤ} {w : ℤ}

/-- **the region of phase 6** -/
def NearB (x : ℕ → ℤ) (r : ℤ) : Set (ℤ × ℤ) := {v | v ∈ NearK x ∧ r ≤ v.2}

theorem row_near {X : ℤ × ℤ} {d : ℕ} (d6 : d < 6) {s : Win.Step} (hs : s ∈ fine X d) {T : Tri} (sT : s ∈ sides T) : T.1.2 ≤ 3 * X.2 + 3 ∧ T.1.2 ≤ 3 * (X + U d).2 + 3 ∧ 3 * X.2 - 4 ≤ T.1.2 := by
  obtain ⟨r, r3, rfl⟩ := fine_iff.1 hs
  obtain ⟨⟨a, b⟩, β⟩ := T
  cases β <;> simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at sT <;> rcases sT with h | h | h <;> (have e := congrArg (fun q : Win.Step => q.1.2) h) <;> interval_cases d <;> simp [Win.stp, Win.org, Win.go, Win.U] at e ⊢ <;> omega

theorem stp_row {p : ℤ × ℤ} {d : ℕ} (d6 : d < 6) {T : Tri} (sT : Win.stp p d ∈ sides T) : p.2 - 2 ≤ T.1.2 := by
  obtain ⟨⟨a, b⟩, β⟩ := T
  cases β <;> simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at sT <;> rcases sT with h | h | h <;> (have e := congrArg (fun q : Win.Step => q.1.2) h) <;> interval_cases d <;> simp [Win.stp, Win.go, Win.U] at e ⊢ <;> omega

/-- the cell without what lies behind `K'` or below the region -/
def lidB (x : ℕ → ℤ) (N : ℕ) (r : ℤ) (B : Board) (z : Cell) : Cell := ⟨∅, {q | q ∈ z.M ∧ (q ∈ B.chainCut ∨ q ∈ kSteps x N ∨ ∃ T, LeftTri x T ∧ 3 * r + 3 ≤ T.1.2 ∧ q ∈ sides T)}⟩

theorem rowU {e : ℕ} (e6 : e < 6) (v : ℤ × ℤ) : v.2 - 1 ≤ (v + U e).2 ∧ (v + U e).2 ≤ v.2 + 1 := by
  rw [Prod.snd_add]; rcases U_val e6 with ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ <;> rw [b] <;> constructor <;> omega

theorem lidB_seen (k : KLine x w) {N : ℕ} {r : ℤ} {B : Board} {z : Cell} (F : Seen (NearB x r) (kSteps x N) B z) (l : LeftK x (B.Γ.p B.o)) (deep : (B.Γ.p B.o).2 ≤ -2) (low : r + 7 ≤ (B.Γ.p B.o).2) : Seen (NearK x) (kSteps x N) B (lidB x N r B z) where
  chain s hs := ⟨F.chain s hs, Or.inl hs⟩
  only X d d6 x1 x2 s hs h := by
    obtain ⟨hM, a | a | ⟨T, -, hr, sT⟩⟩ := h
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · obtain ⟨y1, y2, -⟩ := row_near d6 hs sT
      exact F.only X d d6 ⟨x1, by omega⟩ ⟨x2, by omega⟩ s hs hM
  whole _ _ hD := by
    obtain ⟨n1, n2⟩ := near_fan k l deep
    have d6 := dir6_lt (B.Γ.D B.o - 1)
    have ur := rowU d6 (B.Γ.p B.o)
    rcases F.whole ⟨n1, by omega⟩ ⟨n2 _ d6, by omega⟩ hD with h | h
    · refine Or.inl fun s hs => ⟨h s hs, Or.inr (Or.inr ?_)⟩
      obtain ⟨T, hT⟩ : ∃ T, s ∈ sides T := by obtain ⟨t, t3, rfl⟩ := fine_iff.1 hs; exact some_side _ _ d6
      have q := (row_near d6 hs hT).2.2
      refine ⟨T, ?_, by omega, hT⟩
      obtain ⟨t, t3, rfl⟩ := fine_iff.1 hs
      exact seed_left k d6 (edge_left k d6 l deep t3) hT
    · exact Or.inr fun s hs q => h s hs q.1

/-- `unit_line` on the smaller region -/
theorem unit_band (k : KLine x w) {N : ℕ} {r : ℤ} {B : Board} {z : Cell} (F : Seen (NearB x r) (kSteps x N) B z) (hF : B.Fine) (co : z.Coarse) (inK : ∀ q ∈ kSteps x N, q ∈ z.M) {len : ℕ} (l6 : len ≤ 6) (o2 : B.o + 1 < B.n)
    (l : LeftK x (B.Γ.p B.o)) (l' : 3 < len → LeftK x (B.Γ.p (B.o + 1))) (deep : (B.Γ.p B.o).2 ≤ -8) (big : -(N : ℤ) + 7 ≤ (B.Γ.p B.o).2) (low : r + 7 ≤ (B.Γ.p B.o).2) :
    ∀ i, i < len → Win.stp (B.stepAt i).1 (B.stepAt i).2 ∉ (z.cuts (B.steps i)).M ∧ ∃ A C j, LooksWideW A C j (z.cuts (B.steps i)) (B.stepAt i) := fun i hi => by
  have d6 := dir6_lt (B.Γ.D B.o)
  have inK' : ∀ q ∈ kSteps x N, q ∈ (lidB x N r B z).M := fun q hq => ⟨inK q hq, Or.inr (Or.inl hq)⟩
  have co' : (lidB x N r B z).Coarse := fun s hs => co s hs.1
  have r1 := next_near k l (by omega)
  have bg : LeftK x (B.beg i) ∧ (B.beg i).2 ≤ -7 ∧ -(N : ℤ) + 6 ≤ (B.beg i).2 ∧ r + 6 ≤ (B.beg i).2 := by
    by_cases c : i < 3
    · have e : B.beg i = B.Γ.p B.o := by unfold Board.beg; rw [if_pos (by omega), add_zero]
      rw [e]; exact ⟨l, by omega, by omega, by omega⟩
    · have e : B.beg i = B.Γ.p (B.o + 1) := by unfold Board.beg; rw [if_neg (by omega), ← B.Γ.step B.o B.o_lt]
      rw [e]; exact ⟨l' (by omega), by omega, by omega, by omega⟩
  have t3 : i % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have o3 := org_snd (B.beg i) (dir6 (B.Γ.D B.o)) (i % 3)
  have o4 : 3 * (B.beg i).2 - 2 ≤ (org (B.beg i) (dir6 (B.Γ.D B.o)) (i % 3)).2 ∧ (org (B.beg i) (dir6 (B.Γ.D B.o)) (i % 3)).2 ≤ 3 * (B.beg i).2 + 2 := by
    rw [o3]; rcases U_val d6 with ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ <;> rw [b] <;> constructor <;> omega
  have up : ∀ q, q ∈ ((lidB x N r B z).cuts (B.steps i)).M → q ∈ (z.cuts (B.steps i)).M := fun q h => (Cell.mem_cuts _ _).2 (((Cell.mem_cuts _ _).1 h).imp (fun a => a.1) id)
  have down : ∀ q T, LeftTri x T → 3 * r + 3 ≤ T.1.2 → q ∈ sides T → q ∈ (z.cuts (B.steps i)).M → q ∈ ((lidB x N r B z).cuts (B.steps i)).M := fun q T hT hr sT h => (Cell.mem_cuts _ _).2 (((Cell.mem_cuts _ _).1 h).imp (fun a => ⟨a, Or.inr (Or.inr ⟨T, hT, hr, sT⟩)⟩) id)
  have left : ∀ T, T ∈ ((lidB x N r B z).cuts (B.steps i)).win (B.stepAt i) → LeftTri x T := fun T hT =>
    win_left k (M := ((lidB x N r B z).cuts (B.steps i)).M) (fun q hq => (Cell.mem_cuts _ _).2 (Or.inl (inK' q hq))) d6 (by omega) (by omega) (edge_left k d6 bg.1 (by omega) t3) hT
  obtain ⟨new, A, C, j, ok, s1, s2⟩ := unit_line k (lidB_seen k F l (by omega) low) hF co' inK' l6 o2 l l' deep big i hi
  constructor
  · intro h
    obtain ⟨T, sT⟩ := some_side (org (B.beg i) (dir6 (B.Γ.D B.o)) (i % 3)) _ d6
    have q := stp_row d6 sT
    exact new (down _ T (seed_left k d6 (edge_left k d6 bg.1 (by omega) t3) sT) (by omega) sT h)
  · have sw := SameWin.win (z := (lidB x N r B z).cuts (B.steps i)) ⟨s1, s2⟩
    refine ⟨A, C, j, ok, fun s hs => up _ (s1 s hs), fun T T' s a b c d e f => s2 T T' s a b c d e (down s T (left T ?_) ?_ b f)⟩
    · first
        | exact (Set.ext_iff.1 sw T).2 a
        | exact (Set.ext_iff.1 sw T).1 a
        | exact (sw T).2 a
        | exact (sw T).1 a
    · have nr : Near (B.stepAt i).1 (B.stepAt i).2 T := by cases a <;> assumption
      have q := (patch_rows _ d6 _ nr).1
      have q : -9 ≤ T.1.2 - (org (B.beg i) (dir6 (B.Γ.D B.o)) (i % 3)).2 := q
      omega

/-- **`UnitSix` in phase 6** on the smaller region; `arm` from `MemOut` -/
theorem unitSix_band (k : KLine x w) {Ω₀ : Set (ℤ × ℤ)} {N : ℕ} {r : ℤ} {m : Model} (e0 : m.e₀ = ((0, 0), 1)) {Z : Set Cell} {A : Past} {B : Board} {fs : List ℝ} {Rs : Fin 7 → Board} (sub : NearB x r ⊆ Ω₀)
    (hZ : ∀ u ∈ Z, Seen (NearB x r) (kSteps x N) B u ∧ u.Coarse ∧ ∀ q ∈ kSteps x N, q ∈ u.M) (hF : B.Fine) (l6 : fs.length ≤ 6) (o2 : B.o + 1 < B.n) (l : LeftK x (B.Γ.p B.o)) (l' : 3 < fs.length → LeftK x (B.Γ.p (B.o + 1)))
    (deep : (B.Γ.p B.o).2 ≤ -8) (big : -(N : ℤ) + 7 ≤ (B.Γ.p B.o).2) (low : r + 7 ≤ (B.Γ.p B.o).2) (num : ∀ u ∈ Z, ∀ i (h : i < fs.length), m.Num (u.cuts (B.steps i)) (B.stepAt i) fs[i]) (loss : ∀ i : Fin 7, (i : ℕ) < fs.length → Geo B (Rs i) i)
    (off : ∀ i : Fin 7, (i : ℕ) < fs.length → LeftK x ((Rs i).Γ.p (Rs i).o)) (mo : MemOut x A) : UnitSix Ω₀ (kSteps x N) m Z A B fs Rs := by
  have d6 := dir6_lt (B.Γ.D B.o)
  have r1 := next_near k l (by omega)
  have bg : ∀ i, i < fs.length → LeftK x (B.beg i) ∧ (B.beg i).2 ≤ -7 ∧ -(N : ℤ) + 6 ≤ (B.beg i).2 ∧ r + 6 ≤ (B.beg i).2 := fun i hi => by
    by_cases c : i < 3
    · have e : B.beg i = B.Γ.p B.o := by unfold Board.beg; rw [if_pos (by omega), add_zero]
      rw [e]; exact ⟨l, by omega, by omega, by omega⟩
    · have e : B.beg i = B.Γ.p (B.o + 1) := by unfold Board.beg; rw [if_neg (by omega), ← B.Γ.step B.o B.o_lt]
      rw [e]; exact ⟨l' (by omega), by omega, by omega, by omega⟩
  refine ⟨l6, fun _ => o2, fun i hi => ?_, fun u hu i hi => ?_, fun u hu i hi => ?_, fun u hu i hi => ?_, num, loss, fun i hi => off_left (off i hi), fun u hu i hi => ?_⟩
  · obtain ⟨b1, b2, -, b4⟩ := bg i hi
    have q := near_fan k b1 (by omega)
    have ur := rowU d6 (B.beg i)
    exact ⟨sub ⟨q.1, by omega⟩, sub ⟨q.2 _ d6, by omega⟩⟩
  · obtain ⟨F, co, inK⟩ := hZ u hu
    exact (unit_band k F hF co inK l6 o2 l l' deep big low i hi).1
  · obtain ⟨b1, b2, -⟩ := bg i hi
    rw [e0]
    refine far_deep fun T hT => ?_
    have q := win_rows_up (M := (u.cuts (B.steps i)).M) d6 hT
    have t3 : i % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have o3 := org_snd (B.beg i) (dir6 (B.Γ.D B.o)) (i % 3)
    have o4 : (org (B.beg i) (dir6 (B.Γ.D B.o)) (i % 3)).2 ≤ 3 * (B.beg i).2 + 2 := by
      rw [o3]; rcases U_val d6 with ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ <;> rw [b] <;> omega
    have q : T.1.2 ≤ (org (B.beg i) (dir6 (B.Γ.D B.o)) (i % 3)).2 + 9 := q
    omega
  · obtain ⟨b1, b2, b3, -⟩ := bg i hi
    exact unit_keep k (hZ u hu).2.2 b1 (by omega) (by omega)
  · obtain ⟨b1, b2, b3, -⟩ := bg i hi
    exact arm_kept k mo (hZ u hu).2.2 b1 (by omega) (by omega)

/-- a unit of phase 6 does not move the target line -/
theorem nearB_move {B t : Board} (g : B.g = 5) (h : Ahead B t ∨ Renew B t) : NearB x (t.Γ.p t.n).2 = NearB x (B.Γ.p B.n).2 := by
  have e : (t.Γ.p t.n).2 = (B.Γ.p B.n).2 := by
    rcases h with h | ⟨y, h⟩
    · rw [congrArg t.Γ.p h.n, h.p _ le_rfl]
    · have q := h.goal
      rw [g, adv_five, adv_five] at q; omega
  rw [e]

/-- the first node of the chain stays -/
theorem last_way {B t : Board} (h : Ahead B t ∨ Renew B t) : t.Γ.p t.a = B.Γ.p B.a := by
  have a1 := B.a_le
  have a2 := B.o_lt
  rcases h with h | ⟨y, h⟩
  · rw [h.a]; exact h.p _ (by omega)
  · rw [h.a]; exact h.p _ h.a_le

end KagomeFront

#print axioms KagomeFront.unit_band
#print axioms KagomeFront.unitSix_band
#print axioms KagomeFront.nearB_move
