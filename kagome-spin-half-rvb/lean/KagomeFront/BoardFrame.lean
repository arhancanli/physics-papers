/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WindowTurn
import KagomeFront.WindowSame
import KagomeFront.FitsIn
import KagomeFront.HolesIn
import KagomeFront.LineB.Allowed

/-! # The frame of the lost edge, for every board

`Board.move`: the motion that takes the edge of the step `i` of the unit to `((0,0), 0)`.  **`Board.apart_frame`**: `Allowed` in the frame gives `Apart` on the board.  `Board.cut_frame`: the steps `cutSteps` of the turned board are cut on
the board.  **`Board.apart_alive`**: an edge without a dead end (table of the class of the chain) is not touched by the new lost cell. -/

namespace KagomeFront

open Win

namespace WinMove

theorem s_lt (μ : WinMove) (x : Win.Step) (h : x.2 < 3) : (μ.s x).2 < 3 := by
  obtain ⟨p, b⟩ := x
  have : ∃ T, (p, b) ∈ sides T := by
    have h : b < 3 := h
    interval_cases b
    · exact ⟨(p, true), by simp [sides]⟩
    · exact ⟨(p, true), by simp [sides]⟩
    · exact ⟨(p, false), by simp [sides]⟩
  obtain ⟨T, t⟩ := this
  exact side_lt (μ.side _ _ t)

/-- `k` times 60 degrees to the left -/
def turns : ℕ → WinMove
  | 0 => shift (0, 0)
  | k + 1 => comp (turns k) turn (turns k).s_lt

theorem turns_κ : ∀ k, (turns k).κ = k
  | 0 => rfl
  | k + 1 => by change (turns k).κ + 1 = k + 1; rw [turns_κ k]

theorem turns_c (D : ℤ) (q : ℤ × ℤ) : (turns ((6 - dir6 D) % 6)).c q = turnV D q := by
  obtain ⟨x, y⟩ := q
  rcases (show D % 6 = 0 ∨ D % 6 = 1 ∨ D % 6 = 2 ∨ D % 6 = 3 ∨ D % 6 = 4 ∨ D % 6 = 5 by omega) with h | h | h | h | h | h
  · rw [show (6 - dir6 D) % 6 = 0 by unfold dir6; omega]
    have h' : (D + 2) % 6 = 2 := by omega
    change (x, y) + (0, 0) = _
    refine Prod.ext ?_ ?_ <;> simp [rot, turnV, advance, adv, h, h'] <;> omega
  · rw [show (6 - dir6 D) % 6 = 5 by unfold dir6; omega]
    have h' : (D + 2) % 6 = 3 := by omega
    change rot (rot (rot (rot (rot ((x, y) + (0, 0)))))) = _
    refine Prod.ext ?_ ?_ <;> simp [rot, turnV, advance, adv, h, h'] <;> omega
  · rw [show (6 - dir6 D) % 6 = 4 by unfold dir6; omega]
    have h' : (D + 2) % 6 = 4 := by omega
    change rot (rot (rot (rot ((x, y) + (0, 0))))) = _
    refine Prod.ext ?_ ?_ <;> simp [rot, turnV, advance, adv, h, h'] <;> omega
  · rw [show (6 - dir6 D) % 6 = 3 by unfold dir6; omega]
    have h' : (D + 2) % 6 = 5 := by omega
    change rot (rot (rot ((x, y) + (0, 0)))) = _
    refine Prod.ext ?_ ?_ <;> simp [rot, turnV, advance, adv, h, h'] <;> omega
  · rw [show (6 - dir6 D) % 6 = 2 by unfold dir6; omega]
    have h' : (D + 2) % 6 = 0 := by omega
    change rot (rot ((x, y) + (0, 0))) = _
    refine Prod.ext ?_ ?_ <;> simp [rot, turnV, advance, adv, h, h'] <;> omega
  · rw [show (6 - dir6 D) % 6 = 1 by unfold dir6; omega]
    have h' : (D + 2) % 6 = 1 := by omega
    change rot ((x, y) + (0, 0)) = _
    refine Prod.ext ?_ ?_ <;> simp [rot, turnV, advance, adv, h, h'] <;> omega

/-- the edge at `Y` in the direction `D` goes to `((0,0), 0)` -/
def frame (D : ℤ) (Y : ℤ × ℤ) : WinMove := comp (shift (-Y)) (turns ((6 - dir6 D) % 6)) (shift (-Y)).s_lt

theorem frame_c (D : ℤ) (Y X : ℤ × ℤ) : (frame D Y).c X = turnV D (X - Y) := by
  change (turns ((6 - dir6 D) % 6)).c (X + -Y) = _
  rw [turns_c, ← sub_eq_add_neg]

theorem frame_d (D δ : ℤ) (Y : ℤ × ℤ) : (dir6 δ + (frame D Y).κ) % 6 = dir6 (δ - D) := by
  have e : (frame D Y).κ = (6 - dir6 D) % 6 := by
    change 0 + (turns ((6 - dir6 D) % 6)).κ = _
    rw [turns_κ, Nat.zero_add]
  rw [e]; unfold dir6; omega

end WinMove

namespace Board

variable (B : Board)

/-- the motion to the frame of the edge of the step `i` -/
def move (i : ℕ) : WinMove := WinMove.frame (B.Γ.D B.o) (B.beg i)

theorem move_c {i : ℕ} (i6 : i < 6) (X : ℤ × ℤ) : (B.move i).c X = rel (i / 3) (turnV (B.Γ.D B.o) (X - B.Γ.p B.o)) := by
  unfold move
  rw [WinMove.frame_c]
  rcases (show i / 3 = 0 ∨ i / 3 = 1 by omega) with h | h
  · have e : B.beg i = B.Γ.p B.o := by unfold beg; rw [if_pos h, add_zero]
    rw [e, h]; unfold rel
    exact Prod.ext (by simp) rfl
  · have e : B.beg i = B.Γ.p B.o + u (B.Γ.D B.o) := by unfold beg; rw [if_neg (by omega)]
    have s : X - B.Γ.p B.o = (X - B.beg i) + u (B.Γ.D B.o) := by rw [e]; abel
    rw [s, turnV_add, turnV_u, sub_self, h]
    have u0 : u 0 = ((1 : ℤ), (0 : ℤ)) := by decide
    rw [u0]; unfold rel
    exact Prod.ext (by simp) (by simp)

theorem move_d (i : ℕ) (δ : ℤ) : (dir6 δ + (B.move i).κ) % 6 = dir6 (δ - B.Γ.D B.o) := WinMove.frame_d _ _ _

theorem stepAt_eq (i : ℕ) : B.stepAt i = (Win.org (B.beg i) (dir6 (B.Γ.D B.o)) (i % 3), dir6 (B.Γ.D B.o)) := rfl

/-- the steps of the unit before the step `i`, on its own edge, are tried -/
theorem tried_mem {i r : ℕ} (hr : r < i % 3) : Win.stp (Win.org (B.beg i) (dir6 (B.Γ.D B.o)) r) (dir6 (B.Γ.D B.o)) ∈ (B.bare i).M := by
  refine Or.inr ⟨B.stepAt (3 * (i / 3) + r), List.mem_map.2 ⟨3 * (i / 3) + r, List.mem_range.2 (by omega), rfl⟩, ?_⟩
  rw [stepAt_eq, show (3 * (i / 3) + r) % 3 = r by omega]
  unfold beg
  rw [show (3 * (i / 3) + r) / 3 = i / 3 by omega]

/-- **`Allowed` in the frame of the lost edge gives `Apart` on the board** -/
theorem apart_frame {i : ℕ} (i6 : i < 6) {X : ℤ × ℤ} {d : ℕ} (d6 : d < 6) {M : List Win.Step} (hM : ∀ x ∈ M, x ∈ ((B.move i).cell (B.bare i)).M)
    (A : Allowed M (i % 3) (rel (i / 3) (turnV (B.Γ.D B.o) (X - B.Γ.p B.o))) (dir6 ((d : ℤ) - B.Γ.D B.o))) : ∀ j, j < 3 → (B.bare i).Apart (B.stepAt i) (own X d j) (Win.org X d j, d) := by
  intro j j3
  have dd : dir6 (d : ℤ) = d := by unfold dir6; omega
  refine (B.move i).apart_of_allowed (Y := B.beg i) (e := dir6 (B.Γ.D B.o)) (j := i % 3) d6 (dir6_lt _) ?_ ?_ ?_ j3 hM ?_
  · unfold move; rw [WinMove.frame_c, sub_self]; exact turnV_zero _
  · rw [B.move_d, sub_self]; decide
  · rw [B.move_c i6]
    have := B.move_d i (d : ℤ)
    rw [dd] at this
    rw [this]; exact A
  · intro x hx
    obtain ⟨r, r1, rfl⟩ := fine_take (Nat.mod_lt i (by decide)) hx
    exact B.tried_mem r1

/-- a cut edge of the board is cut in the frame -/
theorem fine_frame {i : ℕ} (i6 : i < 6) {Z : ℤ × ℤ} {δ : ℤ} (h : ∀ x ∈ Win.fine Z (dir6 δ), x ∈ (B.bare i).M) :
    ∀ x ∈ Win.fine (rel (i / 3) (turnV (B.Γ.D B.o) (Z - B.Γ.p B.o))) (dir6 (δ - B.Γ.D B.o)), x ∈ ((B.move i).cell (B.bare i)).M := by
  intro x hx
  rw [← B.move_c i6, ← B.move_d i, (B.move i).fine_eq (dir6_lt _)] at hx
  obtain ⟨x', h1, h2⟩ := List.mem_map.1 hx
  exact ⟨x', h x' h1, WinMove.fine_lt (dir6_lt _) h1, h2⟩

/-- **the steps that the tables use are cut on the board** -/
theorem cut_frame {i : ℕ} (i6 : i < 6) : ∀ x ∈ B.turned.cutSteps B.a B.o (i / 3), x ∈ ((B.move i).cell (B.bare i)).M := by
  intro x hx
  unfold Walk.cutSteps at hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨t, t1, t2⟩ := List.mem_flatMap.1 hx
    have t1 := List.mem_range.1 t1
    obtain rfl : t = 0 := by omega
    have i3 : i / 3 = 1 := by omega
    refine B.fine_frame i6 (Z := B.Γ.p B.o) (δ := B.Γ.D B.o) (fun y hy => ?_) x ?_
    · obtain ⟨r, r3, rfl⟩ := fine_step hy
      refine Or.inr ⟨B.stepAt r, List.mem_map.2 ⟨r, List.mem_range.2 (by omega), rfl⟩, ?_⟩
      rw [stepAt_eq, Nat.mod_eq_of_lt r3]
      unfold beg
      rw [if_pos (by omega), add_zero]
    · rw [sub_self, sub_self, show turnV (B.Γ.D B.o) 0 = (0, 0) from turnV_zero _, i3, show rel 1 (0, 0) = (-((0 : ℕ) : ℤ) - 1, 0) by decide, show dir6 0 = 0 by decide]
      exact t2
  · obtain ⟨j, j1, j2⟩ := List.mem_flatMap.1 hx
    have j1 := List.mem_range.1 j1
    rcases List.mem_append.1 j2 with j2 | j2
    · exact B.fine_frame i6 (Z := B.Γ.p (B.a + j)) (δ := B.Γ.D (B.a + j)) (fun y hy => Or.inl ⟨B.a + j, by omega, by omega, Or.inl hy⟩) x j2
    · split_ifs at j2 with c
      · exact absurd j2 List.not_mem_nil
      · refine B.fine_frame i6 (Z := B.Γ.p (B.a + j + 1)) (δ := B.Γ.D (B.a + j)) (fun y hy => Or.inl ⟨B.a + j, by omega, by omega, Or.inr ⟨fun e => c ?_, hy⟩⟩) x j2
        change B.Γ.D (B.a + j) - B.Γ.D B.o = B.Γ.D (B.a + j + 1) - B.Γ.D B.o
        rw [e]

/-- **An edge without a dead end is not touched by the new lost cell** -/
theorem apart_alive {B : Board} {l : List ℕ} {r T N : ℕ} (h : B.Room l r T N) {i : ℕ} (i6 : i < 6) {X : ℤ × ℤ} {d : ℕ} (d6 : d < 6) (a1 : ¬ B.dead T N i X) (a2 : ¬ B.dead T N i (X + U d)) :
    ∀ j, j < 3 → (B.bare i).Apart (B.stepAt i) (own X d j) (Win.org X d j, d) := by
  have dd : dir6 (d : ℤ) = d := by unfold dir6; omega
  refine B.apart_frame i6 d6 (B.cut_frame i6) (alive_allowedR h i6 (Bool.eq_false_iff.2 a1) (Bool.eq_false_iff.2 fun k => a2 ?_))
  have e : turnV (B.Γ.D B.o) (X - B.Γ.p B.o) + u ((d : ℤ) - B.Γ.D B.o) = turnV (B.Γ.D B.o) (X + U d - B.Γ.p B.o) := by
    have v : U d = u (d : ℤ) := by rw [u_dir6, dd]
    rw [v, ← turnV_u, ← turnV_add]; congr 1; abel
  rw [e] at k
  exact k

end Board

end KagomeFront

#print axioms KagomeFront.Board.apart_frame
#print axioms KagomeFront.Board.apart_alive
