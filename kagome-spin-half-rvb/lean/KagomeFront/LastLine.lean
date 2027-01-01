/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.KLine
import KagomeFront.Success
import KagomeFront.Starts

/-! # Step (f): the target line is put anew, behind the place where the plan crosses `K'`

The front is a constant distance `W` before `K'` (`near`), and the plan has at most `R` edges more than its last ray needs (`few`; `R` is `(X + K) / η`).  **`Board.line_behind`**: there is a new target line, nine steps below every node of the chain AND nine steps below the place where the last ray has
passed `K'`; the plan is the old one, cut at this line, and has at most `9 + W + w + 6 R` edges.  **`Board.cut_sound`**: the new board is `Sound` again (`Fine`, rays, class, parity); chain and base path are untouched.  No number of a line enters. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

variable {x : ℕ → ℤ} {w : ℤ}

theorem Board.line_behind {B : Board} (k : KLine x w) (g5 : B.g = 5) {W : ℤ} {R : ℕ} (hW : 0 ≤ W + w) (near : -2 * (B.Γ.p B.o).1 - (B.Γ.p B.o).2 ≤ W) (few : (B.n : ℤ) - B.o - B.rr ≤ R)
    (deep : (B.Γ.p B.o).2 ≤ -(R : ℤ)) (room : 9 + W + w + 3 * R ≤ B.rr) :
    ∃ (B' : Board) (z T : ℕ), (B'.g = 5 ∧ B'.a = B.a ∧ B'.o = B.o ∧ (∀ i, B'.Γ.p i = B.Γ.p i) ∧ (∀ i, B'.Γ.D i = B.Γ.D i) ∧ B'.n ≤ B.n ∧ B'.top = B.top) ∧ (9 ≤ B'.rr ∧ B'.rr ≤ 9 + W + w + 3 * R ∧ (B'.n : ℤ) ≤ B.o + 9 + W + w + 6 * R) ∧
      (B.o ≤ z ∧ z ≤ B.o + R ∧ z + 9 ≤ B'.n ∧ ∀ i, z ≤ i → i < B.n → B.Γ.D i = B.g) ∧ 9 ≤ T ∧ (B'.Γ.p B'.n).2 = -(T : ℤ) ∧ x (T - 9) + 9 ≤ (B'.Γ.p B'.n).1 := by
  obtain ⟨z, z1, z2, z3, z4, z5⟩ := B.corner
  have on := B.o_lt
  have rd : B.rr = advance 5 (B.Γ.p B.n) - B.top := by rw [← g5]; rfl
  have a5 : ∀ v : ℤ × ℤ, advance 5 v = -v.2 := fun v => by simp [advance, adv]
  have a3 : ∀ v : ℤ × ℤ, advance 3 v = -v.1 := fun v => by simp [advance, adv]
  have a4 : ∀ v : ℤ × ℤ, advance 4 v = -v.1 - v.2 := fun v => by simp [advance, adv]
  -- the last corner is near the front
  have oz : B.o + (z - B.o) = z := by omega
  have l5 := B.Γ.lip 5 B.o (z - B.o) (by omega)
  have l3 := B.Γ.lip 3 B.o (z - B.o) (by omega)
  have l4 := B.Γ.lip 4 B.o (z - B.o) (by omega)
  have ln := B.Γ.lip 5 B.o (B.n - B.o) (by omega)
  rw [oz] at l5 l3 l4
  rw [show B.o + (B.n - B.o) = B.n by omega] at ln
  have tf := B.le_top B.a_le le_rfl
  rw [g5] at tf
  simp only [a5, a3, a4] at l5 l3 l4 ln tf rd
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (B.Γ.p z).2 = -(j : ℤ) := ⟨(-(B.Γ.p z).2).toNat, by omega⟩
  -- the last ray
  have ray : ∀ i : ℕ, z + i ≤ B.n → B.Γ.p (z + i) = ((B.Γ.p z).1 + i, (B.Γ.p z).2 - i) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have s := B.Γ.step (z + i) (by omega)
      rw [z3 (z + i) (by omega) (by omega), g5, ih (by omega)] at s
      rw [← Nat.add_assoc, s]
      have u5 : u 5 = ((1 : ℤ), (-1 : ℤ)) := by decide
      rw [u5]
      apply Prod.ext
      · change (B.Γ.p z).1 + (i : ℤ) + 1 = (B.Γ.p z).1 + ((i + 1 : ℕ) : ℤ); push_cast; ring
      · change (B.Γ.p z).2 - (i : ℤ) + -1 = (B.Γ.p z).2 - ((i + 1 : ℕ) : ℤ); push_cast; ring
  obtain ⟨mm, m1, m2, m3⟩ : ∃ mm : ℤ, 0 ≤ mm ∧ -2 * (B.Γ.p z).1 - (B.Γ.p z).2 + w ≤ mm ∧ (mm ≤ 0 ∨ mm ≤ -2 * (B.Γ.p z).1 - (B.Γ.p z).2 + w) := ⟨max 0 (-2 * (B.Γ.p z).1 - (B.Γ.p z).2 + w), le_max_left _ _, le_max_right _ _, by omega⟩
  obtain ⟨T', t1, t2, t3⟩ : ∃ T' : ℤ, B.top ≤ T' ∧ (j : ℤ) + mm ≤ T' ∧ (T' ≤ B.top ∨ T' ≤ (j : ℤ) + mm) := ⟨max B.top (j + mm), le_max_left _ _, le_max_right _ _, by omega⟩
  obtain ⟨B', -, e1, e2, e3, e4, e5, e6, -⟩ := B.cut (l := T' + 9) (by omega) (by rw [g5, a5]; omega)
  rw [g5] at e1
  rw [g5, a5] at e6
  have nn : B'.n ≤ B.n := by
    by_contra q
    have t := B'.target B.n (by omega)
    rw [e1, e4, e4, a5, a5, e6] at t
    omega
  have n1 := B'.o_lt
  have zn : z < B'.n := by
    have q := z5 (B'.n - 1) (by omega) (by omega) (by rw [show B'.n - 1 + 1 = B'.n by omega, g5, a5, e6]; omega)
    omega
  have en := ray (B'.n - z) (by omega)
  rw [show z + (B'.n - z) = B'.n by omega] at en
  have en1 : (B.Γ.p B'.n).1 = (B.Γ.p z).1 + ((B'.n - z : ℕ) : ℤ) := by rw [en]
  have en2 : (B.Γ.p B'.n).2 = (B.Γ.p z).2 - ((B'.n - z : ℕ) : ℤ) := by rw [en]
  have top : B'.top = B.top := by
    obtain ⟨i, i1, i2, i3⟩ := B'.top_at
    obtain ⟨j, j1, j2, j3⟩ := B.top_at
    have q1 := B'.le_top (i := j) (by omega) (by omega)
    have q2 := B.le_top (i := i) (by omega) (by omega)
    rw [e1, e4] at i3 q1
    rw [g5] at j3 q2
    omega
  have rr : B'.rr = T' + 9 - B.top := by
    have : B'.rr = advance B'.g (B'.Γ.p B'.n) - B'.top := rfl
    rw [this, e1, e4, a5, e6, top]
  refine ⟨B', z, (T' + 9).toNat, ⟨e1, e2, e3, e4, e5, nn, top⟩, ⟨by omega, by omega, by omega⟩, ⟨z1, by omega, by omega, z3⟩, by omega, by rw [e4]; omega, ?_⟩
  have me := k.meets (v := B.Γ.p z) (j := j) (m := B'.n - z - 9) hj (by omega)
  rw [e4, en1, show (T' + 9).toNat - 9 = j + (B'.n - z - 9) by omega]
  omega

/-- the board that is cut at a nearer target line is `Sound` -/
theorem Board.cut_sound {B B' : Board} {l : List ℕ} {T N z : ℕ} (S : B.Sound l T N) (e1 : B'.g = B.g) (e2 : B'.a = B.a) (e3 : B'.o = B.o) (e4 : ∀ i, B'.Γ.p i = B.Γ.p i) (e5 : ∀ i, B'.Γ.D i = B.Γ.D i) (nn : B'.n ≤ B.n)
    (top : B'.top = B.top) (rm : 9 ≤ B'.rr) (z1 : B.o ≤ z) (z2 : z + 2 ≤ B'.n) (z3 : ∀ i, z ≤ i → i < B.n → B.Γ.D i = B.g) :
    ∃ l' : List ℕ, B'.Sound l' T N ∧ l'.length ≤ z - B.o + 1 ∧ l'.sum = B'.n - B'.o := by
  have on := B.o_lt
  have F := S.fine
  have fin : ∀ k, B'.Γ.fin k = B.Γ.fin k := fun k => by unfold Walk.fin; rw [e4, e5]
  have rr : B'.rr = advance B.g (B.Γ.p B'.n) - B.top := by
    have : B'.rr = advance B'.g (B'.Γ.p B'.n) - B'.top := rfl
    rw [this, e1, e4, top]
  have fine : B'.Fine := by
    refine ⟨by rw [e2, e3]; exact F.a_lt, fun i h1 h2 => ?_, fun i hi => ?_, fun i h1 h2 => ?_, fun i h1 h2 h3 => ?_, fun i h1 h2 h3 i' h4 => ?_, fun i i' h1 h2 h3 h4 h5 => ?_⟩
    · rw [e1, e4, e4]; exact F.deep i (by omega) (by omega)
    · rw [e1, e4, e4]
      have t : advance B.g (B.Γ.p i) ≤ B.top := by
        rcases Nat.le_total i B.a with c | c
        · exact (B.slit i c).trans (B.le_top le_rfl B.a_le)
        · exact B.le_top c (by omega)
      omega
    · rw [e5, e5]; exact F.turns i (by omega) (by omega)
    · rw [e5, e5] at h3 ⊢; exact F.two i (by omega) (by omega) h3
    · rw [e5, e5] at h3; rw [e4, fin]; exact F.ends_ i (by omega) (by omega) h3 i' (by omega)
    · rw [e5, e5] at h4 h5; rw [fin, fin]; exact F.ends_ne i i' (by omega) h2 (by omega) h4 h5
  have back : B'.back = B.back := funext fun j => by unfold Board.back; rw [e5, e5, e3]
  have kind : B'.Kind T N := by unfold Board.Kind; rw [back, e2, e3]; exact S.kind
  obtain ⟨r1, r2⟩ := S.rays
  rw [dirs_sum] at r1
  have ne : l ≠ [] := by rintro rfl; rw [List.sum_nil] at r1; omega
  obtain ⟨r, L, rfl⟩ : ∃ (r : List ℕ) (L : ℕ), l = r ++ [L] := ⟨l.dropLast, l.getLast ne, (List.dropLast_append_getLast ne).symm⟩
  rw [List.sum_append, List.sum_singleton] at r1
  have L1 : 1 ≤ L := S.pos L (List.mem_append_right _ (List.mem_singleton.2 rfl))
  -- the rays before the last one end before `z`
  have g : B.g = B.Γ.D B.o - r.length := by
    have f := dirs_last (r ++ [L]) 0 (by simp) S.pos
    rw [dirs_sum, List.sum_append, List.sum_singleton, List.length_append, List.length_singleton] at f
    have e := r2 (B.n - B.o - 1) (by omega)
    rw [show r.sum + L - 1 = B.n - B.o - 1 by omega] at f
    rw [f, show B.o + (B.n - B.o - 1) = B.n - 1 by omega, B.last (B.n - 1) (by omega)] at e
    push_cast at e; linarith
  have rz : r.sum ≤ z - B.o := by
    by_contra q
    have a := r2 (r.sum - 1) (by omega)
    have b := dirs_gt r 0 (r.sum - 1) (by rw [dirs_sum]; omega)
    rw [dirs_append, List.getD_append _ _ _ _ (by rw [dirs_sum]; omega), z3 _ (by omega) (by omega)] at a
    omega
  obtain ⟨L', hL⟩ : ∃ L' : ℕ, r.sum + L' = B'.n - B'.o := ⟨B'.n - B'.o - r.sum, by omega⟩
  have L2 : 2 ≤ L' := by omega
  refine ⟨r ++ [L'], ⟨fine, ⟨by rw [dirs_sum, List.sum_append, List.sum_singleton, hL], fun t ht => ?_⟩, fun q hq => ?_, fun q hq => ?_, kind, fun h1 h2 => ?_⟩, ?_, by rw [List.sum_append, List.sum_singleton, hL]⟩
  · have a := r2 t (by omega)
    rw [e3, e5, e5, a]
    congr 1
    rw [dirs_append, dirs_append]
    rcases Nat.lt_or_ge t r.sum with c | c
    · rw [List.getD_append _ _ _ _ (by rw [dirs_sum]; exact c), List.getD_append _ _ _ _ (by rw [dirs_sum]; exact c)]
    · rw [List.getD_append_right _ _ _ _ (by rw [dirs_sum]; exact c), List.getD_append_right _ _ _ _ (by rw [dirs_sum]; exact c), dirs_sum, dirs_short (by simp) _ _ (by rw [dirs_sum, List.sum_singleton]; omega),
        dirs_short (by simp) _ _ (by rw [dirs_sum, List.sum_singleton]; omega)]
  · rcases List.mem_append.1 hq with c | c
    · exact S.pos q (List.mem_append_left _ c)
    · rw [List.mem_singleton.1 c]; omega
  · rcases r with _ | ⟨a, r⟩
    · simp at hq
    · have hq : q ∈ r ++ [L'] := hq
      rcases List.mem_append.1 hq with c | c
      · exact S.pos' q (List.mem_append_left _ c)
      · rw [List.mem_singleton.1 c]; exact L2
  · rcases r with _ | ⟨a, r⟩
    · exact absurd rfl h2
    · exact S.odd h1 (by simp)
  · have := List.length_le_sum_of_one_le r fun i hi => S.pos i (List.mem_append_left _ hi)
    rw [List.length_append, List.length_singleton]; omega

end KagomeFront
