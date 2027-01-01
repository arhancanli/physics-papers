/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.FinAround
import KagomeFront.LossBase

/-! # `Board.Around` is a theorem

`Board.around_dead`, `Board.around_deadB`: if `T` lies beside the lost window over a side that is not cut, all corners of the coarse triangle of `T` are dead, for both tables of dead nodes.  Premise `aw`: the front is at least 8 units ahead of `p_a`; without it the statement fails for a
chain of one edge without a corner.  Proof: the finite check `fin_around` in the frame of the lost edge, and the steps of `CorE`, `RoofE` and of the fence are cut on the board (`cor_frame`, `cut_pic`). -/

namespace KagomeFront

open Win Pic

/-! ## Corners, back from the frame -/

theorem at_rot' {T : Tri} {v : ℤ × ℤ} (h : CornerAt (WinMove.rotT T) (WinMove.rot v)) : CornerAt T v := by
  obtain ⟨⟨x, y⟩, b⟩ := T
  obtain ⟨v1, v2⟩ := v
  cases b
  · change CornerAt ((-y - 1, x + y), true) (-v2, v1 + v2) at h
    rw [at_up] at h; rw [at_down]; dsimp only at h ⊢; omega
  · change CornerAt ((-y, x + y), false) (-v2, v1 + v2) at h
    rw [at_down] at h; rw [at_up]; dsimp only at h ⊢; omega

theorem at_shift' {T : Tri} {v : ℤ × ℤ} (Z : ℤ × ℤ) (h : CornerAt ((WinMove.shift Z).t T) ((WinMove.shift Z).c v)) : CornerAt T v := by
  obtain ⟨⟨x, y⟩, b⟩ := T
  obtain ⟨v1, v2⟩ := v
  obtain ⟨z1, z2⟩ := Z
  change CornerAt ((x + 3 * z1, y + 3 * z2), b) (v1 + z1, v2 + z2) at h
  cases b
  · rw [at_down] at h ⊢; dsimp only at h ⊢; omega
  · rw [at_up] at h ⊢; dsimp only at h ⊢; omega

theorem at_turns' {T : Tri} {v : ℤ × ℤ} : ∀ k, CornerAt ((WinMove.turns k).t T) ((WinMove.turns k).c v) → CornerAt T v
  | 0, h => at_shift' _ h
  | k + 1, h => at_turns' k (at_rot' h)

theorem rel_add (E : ℕ) (P v : ℤ × ℤ) : rel E (P + v) = rel E P + v := by
  refine Prod.ext ?_ rfl
  change P.1 + v.1 - E = P.1 - E + v.1
  ring
theorem rel_sub (E : ℕ) (P v : ℤ × ℤ) : rel E (P - v) = rel E P - v := by
  refine Prod.ext ?_ rfl
  change P.1 - v.1 - E = P.1 - E - v.1
  ring
theorem rel_back (E : ℕ) (Z : ℤ × ℤ) : ((rel E Z).1 + (E : ℤ), (rel E Z).2) = Z := Prod.ext (sub_add_cancel _ _) rfl

namespace Board

variable {B : Board}

/-- the cut steps in the frame of the lost edge -/
abbrev FM (B : Board) (i : ℕ) : Set Win.Step := ((B.move i).cell (B.bare i)).M
/-- a node in the frame of the lost edge -/
abbrev FC (B : Board) (i : ℕ) (v : ℤ × ℤ) : ℤ × ℤ := rel (i / 3) (turnV (B.Γ.D B.o) (v - B.Γ.p B.o))

theorem frame_near {i : ℕ} {T' : Tri} (h : T' ∈ (B.bare i).win (B.stepAt i)) : ∃ P ∈ patch 0, (B.move i).t T' = sh (i % 3) P := by
  have k : Near (Win.org (B.beg i) (dir6 (B.Γ.D B.o)) (i % 3)) (dir6 (B.Γ.D B.o)) T' := inWin_near h
  have n := (B.move i).near _ _ _ (dir6_lt _) k
  have e1 : (dir6 (B.Γ.D B.o) + (B.move i).κ) % 6 = 0 := by rw [B.move_d, sub_self]; decide
  have c0 : (B.move i).c (B.beg i) = (0, 0) := by unfold move; rw [WinMove.frame_c, sub_self]; exact turnV_zero _
  rw [(B.move i).org _ _ _ (dir6_lt _), c0, e1] at n
  have o1 : (Win.org (0, 0) 0 (i % 3)).1 = ((i % 3 : ℕ) : ℤ) := by change 3 * (0 : ℤ) + ((i % 3 : ℕ) : ℤ) * 1 = _; omega
  have o2 : (Win.org (0, 0) 0 (i % 3)).2 = 0 := by change 3 * (0 : ℤ) + ((i % 3 : ℕ) : ℤ) * 0 = _; omega
  refine ⟨_, n, Prod.ext (Prod.ext ?_ ?_) rfl⟩
  · change _ = _ - (Win.org (0, 0) 0 (i % 3)).1 + _
    rw [o1, sub_add_cancel]
  · change _ = _ - (Win.org (0, 0) 0 (i % 3)).2
    rw [o2, sub_zero]

theorem frame_corner {i : ℕ} (i6 : i < 6) {T : Tri} {v : ℤ × ℤ} (k : CornerAt T v) : CornerAt ((B.move i).t T) (B.FC i v) := by
  have h := at_frame (B.Γ.D B.o) (B.beg i) k
  have c := B.move_c i6 v
  change (WinMove.frame (B.Γ.D B.o) (B.beg i)).c v = _ at c
  rw [c] at h; exact h
theorem frame_corner' {i : ℕ} (i6 : i < 6) {T : Tri} {v : ℤ × ℤ} (k : CornerAt ((B.move i).t T) (B.FC i v)) : CornerAt T v := by
  have c := B.move_c i6 v
  change (WinMove.frame (B.Γ.D B.o) (B.beg i)).c v = _ at c
  have k : CornerAt ((WinMove.frame (B.Γ.D B.o) (B.beg i)).t T) (rel (i / 3) (turnV (B.Γ.D B.o) (v - B.Γ.p B.o))) := k
  rw [← c] at k
  exact at_shift' _ (at_turns' _ k)

/-! ## The edges of the chain in the frame -/

theorem back_at {j : ℕ} : B.back j = B.Γ.D (B.o - (j + 1)) - B.Γ.D B.o := by
  have e : B.o - 1 - j = B.o - (j + 1) := by omega
  rw [← e]; rfl

theorem frame_edge {i j : ℕ} (i6 : i < 6) (hj : j < B.o - B.a) : ∀ x ∈ fine (rel (i / 3) (Pic.nd B.back (j + 1))) (dir6 (B.back j)), x ∈ B.FM i := by
  rw [Board.nd_turned B (j + 1) (by omega), back_at]
  exact B.fine_frame i6 (Z := B.Γ.p (B.o - (j + 1))) (δ := B.Γ.D (B.o - (j + 1))) (fun y hy => Or.inl ⟨B.o - (j + 1), by omega, by omega, Or.inl hy⟩)

theorem frame_over {i j : ℕ} (i6 : i < 6) (hj : j < B.o - B.a) (ne : B.back j ≠ Pic.out B.back j) : ∀ x ∈ fine (rel (i / 3) (Pic.nd B.back j)) (dir6 (B.back j)), x ∈ B.FM i := by
  have o1 : B.o - (j + 1) + 1 = B.o - j := by omega
  have ne' : B.Γ.D (B.o - j) ≠ B.Γ.D (B.o - (j + 1)) := by
    intro z
    apply ne
    rw [back_at, ← z]
    cases j with
    | zero => rw [Nat.sub_zero, sub_self]; rfl
    | succ j' => change _ = B.back j'; rw [back_at]
  rw [Board.nd_turned B j (by omega), back_at]
  exact B.fine_frame i6 (Z := B.Γ.p (B.o - j)) (δ := B.Γ.D (B.o - (j + 1))) (fun y hy => Or.inl ⟨B.o - (j + 1), by omega, by omega, Or.inr (by rw [o1]; exact ⟨ne', hy⟩)⟩)

/-- **an edge that is cut in the pictures is cut in the frame** -/
theorem cut_pic {i d : ℕ} (i6 : i < 6) (d6 : d < 6) {P Q : ℤ × ℤ} (h : Pic.Cut B.back (B.o - B.a) P Q) (e : Q = P + U d) {x : Win.Step} (hx : x ∈ fine (rel (i / 3) P) d) : x ∈ B.FM i := by
  have dd : dir6 (d : ℤ) = d := by unfold dir6; omega
  have ud : U d = u (d : ℤ) := by rw [u_dir6, dd]
  have same : ∀ {b : ℤ}, u b = u (d : ℤ) → dir6 b = d := fun {b} z => by
    have := same_dir (X := 0) (a := b) (b := (d : ℤ)) (by rw [z])
    unfold dir6; omega
  obtain ⟨j, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩⟩ := h
  · have n : Pic.nd B.back (j + 1) = Pic.nd B.back j - u (B.back j) := rfl
    have c := frame_edge i6 hj
    rw [h1, h2, e, ud] at n
    have z := same (add_left_cancel (eq_sub_iff_add_eq.1 n))
    rw [h1, z] at c; exact c x hx
  · have n : Pic.nd B.back (j + 1) = Pic.nd B.back j - u (B.back j) := rfl
    have c := frame_edge i6 hj
    have y := edge_sym d6 hx
    rw [← rel_add, ← e] at y
    rw [h1, h2, e, ud] at n
    have n' := eq_sub_iff_add_eq.1 n
    have o := u_opp (P := P) (d := (d : ℤ) + 3) (d' := (d : ℤ)) (by omega)
    have z := same_dir (add_left_cancel (n'.trans o.symm) ▸ rfl : P + u (B.back j) = P + u ((d : ℤ) + 3))
    have z : dir6 (B.back j) = (d + 3) % 6 := by unfold dir6; omega
    rw [h1, z] at c; exact c x y
  · have c := frame_over i6 hj h1
    rw [h2, e, ud] at h3
    rw [h2, same (add_left_cancel h3)] at c; exact c x hx

/-- the edge that arrives at the corner where the present ray begins, and the overshoot there -/
theorem cor_frame {i r : ℕ} (i6 : i < 6) (hr : r < B.o - B.a) (st : ∀ j, j < r → B.back j = 0) (c : B.back r ≠ 0) {x : Win.Step} (hx : x ∈ CorE (r + i / 3) (B.back r)) : x ∈ B.FM i := by
  have nd0 : ∀ j, j ≤ r → Pic.nd B.back j = (-(j : ℤ), 0) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro h
      change Pic.nd B.back j - u (B.back j) = _
      rw [ih (by omega), st j (by omega), show u 0 = ((1 : ℤ), (0 : ℤ)) by decide]
      refine Prod.ext ?_ rfl
      change -(j : ℤ) - 1 = -((j + 1 : ℕ) : ℤ)
      push_cast; ring
  have rl : rel (i / 3) (Pic.nd B.back r) = (-((r + i / 3 : ℕ) : ℤ), 0) := by
    rw [nd0 r le_rfl]
    refine Prod.ext ?_ rfl
    change -(r : ℤ) - ((i / 3 : ℕ) : ℤ) = -((r + i / 3 : ℕ) : ℤ)
    push_cast; ring
  have ot : Pic.out B.back r = 0 := by
    cases r with
    | zero => rfl
    | succ r' => exact st r' (by omega)
  rcases List.mem_append.1 hx with h | h
  · have f := frame_edge i6 hr x
    rw [show Pic.nd B.back (r + 1) = Pic.nd B.back r - u (B.back r) from rfl, rel_sub, rl] at f
    exact f h
  · have f := frame_over i6 hr (by rw [ot]; exact c) x
    rw [rl] at f; exact f h

theorem turn_val (F : B.Fine) {r : ℕ} (hr : r < B.o - B.a) (st : ∀ j, j < r → B.back j = 0) (c : B.back r ≠ 0) : B.back r = 1 ∨ B.back r = -1 ∨ B.back r = -2 := by
  have ft := F.turns (B.o - (r + 1)) (by omega) (by omega)
  have z : B.Γ.D (B.o - (r + 1) + 1) = B.Γ.D B.o := by
    rw [show B.o - (r + 1) + 1 = B.o - r by omega]
    cases r with
    | zero => rfl
    | succ r' =>
      have s := st r' (by omega)
      rw [back_at] at s; omega
  rw [z] at ft
  have b := back_at (B := B) (j := r)
  omega

theorem long_chain (F : B.Fine) (aw : advance B.g (B.Γ.p B.a) + 8 ≤ advance B.g (B.Γ.p B.o)) : 8 ≤ B.o - B.a := by
  have al := F.a_lt
  have on := B.o_lt
  have w : ∀ k : ℕ, B.a + k ≤ B.o → advance B.g (B.Γ.p (B.a + k)) ≤ advance B.g (B.Γ.p B.a) + k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro h
      have s := B.Γ.step (B.a + k) (by omega)
      have n := (Board.adv_nb B.g (B.Γ.p (B.a + k)) (B.Γ.D (B.a + k))).2
      rw [← s] at n
      have := ih (by omega)
      change advance B.g (B.Γ.p (B.a + k + 1)) ≤ _
      push_cast; omega
  have h := w (B.o - B.a) (by omega)
  rw [show B.a + (B.o - B.a) = B.o by omega] at h
  omega

/-- a corner at the front: the window stays on one side -/
theorem side_frame (F : B.Fine) {i r : ℕ} (r0 : r + i / 3 = 0) (hr : r < B.o - B.a) (st : ∀ j, j < r → B.back j = 0) (c : B.back r ≠ 0) {T' : Tri} (h : T' ∈ (B.bare i).win (B.stepAt i)) : SideOK (B.back r) ((B.move i).t T') := by
  have ab := turn_val F hr st c
  obtain rfl : r = 0 := by omega
  have i3 : i < 3 := by omega
  have bb : B.back 0 = B.Γ.D (B.o - 1) - B.Γ.D B.o := rfl
  have p1 : (0 : ℤ) ≤ (Win.org (0, 0) 0 (i % 3)).1 := by change (0 : ℤ) ≤ 3 * 0 + ((i % 3 : ℕ) : ℤ) * 1; omega
  have p2 : (Win.org (0, 0) 0 (i % 3)).2 = 0 := by change 3 * (0 : ℤ) + ((i % 3 : ℕ) : ℤ) * 0 = 0; omega
  have w := frame_win i3 h
  obtain ⟨l1, l2, l3, l4⟩ := line_same
  unfold SideOK
  rcases ab with a | a | a
  · rw [if_neg (by omega)]; exact win_right_corner F.a_lt (by omega) i3 h
  · obtain ⟨f1, f2⟩ := frame_cut F.a_lt i3 (a := -1) (by norm_num) (by omega)
    rw [if_pos a]; exact win_half2 (fun x hx => f1 x (l3 x hx)) (fun x hx => f2 x (l4 x hx)) p1 p2 w
  · obtain ⟨f1, f2⟩ := frame_cut F.a_lt i3 (a := -2) (by norm_num) (by omega)
    rw [if_neg (by omega)]; exact win_half (fun x hx => f2 x (l1 x hx)) (fun x hx => f1 x (l2 x hx)) p1 p2 w

/-! ## The two tables -/

theorem around_fin {i : ℕ} (i6 : i < 6) {T T' : Tri} {s : Win.Step} (h : T' ∈ (B.bare i).win (B.stepAt i)) (h1 : s ∈ sides T) (h2 : s ∈ sides T') {x : ℤ × ℤ} (hx : x ∈ corners (co T)) (nx : ¬ CornerAt T' x) :
    FinQ i ((B.move i).t T') ((B.move i).t T) ((B.move i).s s) (B.FC i x) := by
  obtain ⟨P, hP, e⟩ := frame_near h
  have s1 := (B.move i).side s T h1
  have s2 := (B.move i).side s T' h2
  have kx := frame_corner (B := B) i6 (co_at hx)
  have nq : ¬ CornerAt ((B.move i).t T') (B.FC i x) := fun z => nx (frame_corner' i6 z)
  have ne : co ((B.move i).t T) ≠ co ((B.move i).t T') := fun z => nq (co_at (by rw [← z]; exact at_co kx))
  have cs : Crs ((B.move i).s s) := by
    rcases co_pass s1 s2 with q | ⟨X, d, d3, fs, -, -⟩
    · exact absurd q ne
    · exact crs_of d3 fs
  have f := fin_around i6 P (patch_sub P hP)
  rw [← e] at f
  exact ((f _ s2 cs _ (two_mem s1).1).resolve_left (fun z => ne (by rw [z])) _ (cl_mem (at_co kx))).resolve_left nq

theorem on_lt (F : B.Fine) : B.o + 1 < B.n := by
  have f := Board.far7 F (le_refl B.o)
  obtain ⟨q1, q2, -, -⟩ := B.plan_num
  omega

/-- **`Around` for the dead nodes of Lemma 6.1** -/
theorem around_dead (F : B.Fine) {r T N i : ℕ} (i6 : i < 6) (C : B.Cls r T N) (aw : advance B.g (B.Γ.p B.a) + 8 ≤ advance B.g (B.Γ.p B.o)) : B.Around i (B.dead T N i) := by
  intro A T' s hT' h1 h2 cut ne x hx
  by_cases k : CornerAt T' x
  · exact (win_reach' F i6 (on_lt F) (nearD_dead F i6 C) hT' k).1
  have f := around_fin i6 hT' h1 h2 hx k
  have cutF : (B.move i).s s ∉ B.FM i := fun z => cut ((B.move i).cell_back s (two_mem h1).2 z)
  obtain ⟨f3, -, -, fc⟩ := f
  rw [rel_back] at f3
  have hN : N = min r 3 := by
    rcases C with ⟨-, C⟩ | ⟨-, -, -, C⟩
    exacts [C.N, C]
  unfold Board.dead
  by_cases c3 : (if T = 1 then N else 3) = 3
  · rw [c3]; exact f3
  have T1 : T = 1 := by by_contra n; exact c3 (if_neg n)
  rw [if_pos T1] at c3 ⊢
  have rl := long_chain F aw
  rcases C with ⟨hr, C⟩ | ⟨C, -⟩
  swap
  · omega
  have a1 : B.back r = 1 := by
    have t := C.T
    rw [T1] at t
    by_contra n
    rw [if_neg n] at t; omega
  rw [show N = r by omega]
  rcases fc r (by omega) 1 (by simp) with ⟨g, -⟩ | g | ⟨g1, g2⟩
  rotate_left
  · exact (cutF (cor_frame i6 hr C.straight C.corner (by rw [a1]; exact g))).elim
  · have sd := side_frame F g1 hr C.straight C.corner hT'
    rw [a1] at sd; exact (g2 sd).elim
  · have g := g rfl
    rw [rel_back] at g; exact g

/-- **`Around` for the dead nodes that count for whole plans** -/
theorem around_deadB (F : B.Fine) {r T N K i : ℕ} (i6 : i < 6) (C : B.Cls r T N) (aw : advance B.g (B.Γ.p B.a) + 8 ≤ advance B.g (B.Γ.p B.o)) : B.Around i (B.deadB r K i) := by
  intro A T' s hT' h1 h2 cut ne x hx
  have ND : B.NearD i (B.deadB r K i) := nearD_deadB F i6 C
  by_cases k : CornerAt T' x
  · exact (win_reach' F i6 (on_lt F) ND hT' k).1
  have f := around_fin i6 hT' h1 h2 hx k
  have cutF : (B.move i).s s ∉ B.FM i := fun z => cut ((B.move i).cell_back s (two_mem h1).2 z)
  obtain ⟨f3, ri, ⟨l1, l2, l3⟩, fc⟩ := f
  rw [rel_back] at f3
  obtain ⟨v, w, v1, w1, v2, w2, S1, -⟩ := pass_side h1 h2 ne
  have dv := (win_reach' F i6 (on_lt F) ND hT' (co_at v2)).1
  have dw := (win_reach' F i6 (on_lt F) ND hT' (co_at w2)).1
  obtain ⟨-, -, v3, v4⟩ := dv
  obtain ⟨-, -, w3, w4⟩ := dw
  have vw : B.FC i v ≠ B.FC i w := by
    obtain ⟨e, rfl, -⟩ := S1
    intro z
    have q := B.frame v (e - B.Γ.D B.o)
    rw [add_sub_cancel] at q
    change rel _ _ = rel _ _ at z
    rw [q, rel_add] at z
    exact u_zero (add_eq_left.1 z.symm)
  have oth : ∀ (R : ℤ × ℤ → Prop), Oth ((B.move i).t A) (B.FC i x) R → R (B.FC i v) ∨ R (B.FC i w) := fun R o => by
    rcases o _ (cl_mem (at_co (frame_corner i6 (co_at v1)))) _ (cl_mem (at_co (frame_corner i6 (co_at w1)))) with z | z | z | z | z
    · exact (k (frame_corner' i6 (by rw [← z]; exact frame_corner i6 (co_at v2)))).elim
    · exact (k (frame_corner' i6 (by rw [← z]; exact frame_corner i6 (co_at w2)))).elim
    · exact (vw z).elim
    · exact .inl z
    · exact .inr z
  obtain ⟨lo, hlo, nb, up⟩ : ∃ lo : ℤ, lo = min ((r : ℤ) + ((i / 3 : ℕ) : ℤ)) 2 ∧ ¬ Behind (B.back r) ((r : ℤ) + ((i / 3 : ℕ) : ℤ)) (B.FC i x) ∧ UpOK lo ((B.move i).t A) ((B.move i).s s) (B.FC i x) := by
    have rl := long_chain F aw
    by_cases r3 : r < 3
    · rcases C with ⟨hr, C⟩ | ⟨C, -⟩
      swap
      · omega
      have ab := turn_val F hr C.straight C.corner
      rcases fc r r3 (B.back r) (by rcases ab with h | h | h <;> rw [h] <;> simp) with ⟨-, g3, g4⟩ | g | ⟨g1, g2⟩
      rotate_left
      · exact (cutF (cor_frame i6 hr C.straight C.corner g)).elim
      · exact (g2 (side_frame F g1 hr C.straight C.corner hT')).elim
      · exact ⟨_, by omega, g3, g4⟩
    · refine ⟨2, by omega, fun z => ?_, l3⟩
      unfold Behind at z l1 l2
      rw [if_pos rfl] at l1
      rw [if_neg (by norm_num)] at l2
      by_cases a1 : B.back r = -1
      · rw [if_pos a1] at z; omega
      · rw [if_neg a1] at z; omega
  refine ⟨f3, nb, ?_, ?_⟩
  · rintro ⟨g2, R⟩
    rcases up with u1 | ⟨y, ym, y1, y2⟩ | o
    · exact absurd u1 (not_lt.2 g2)
    · have y3 : y ≤ 1 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ym; omega
      have R' := R y (by omega) (by split_ifs <;> omega)
      refine cutF (cut_pic i6 (d := 3) (by norm_num) R' (Prod.ext ?_ ?_) ?_)
      · change ((i / 3 : ℕ) : ℤ) + y - 1 = ((i / 3 : ℕ) : ℤ) + y + -1; ring
      · change (1 : ℤ) = 1 + 0; norm_num
      · rw [show rel (i / 3) (((i / 3 : ℕ) : ℤ) + y, 1) = (y, 1) from Prod.ext (add_sub_cancel_left _ _) rfl]; exact y2
    · rcases oth _ o with z | z
      · exact v3 ⟨z, R⟩
      · exact w3 ⟨z, R⟩
  · rintro ⟨g1, g2, R⟩
    rcases ri with u1 | y2 | o
    · exact absurd u1 (not_lt.2 g2)
    · refine cutF (cut_pic i6 (d := 2) (by norm_num) R (Prod.ext ?_ ?_) ?_)
      · change ((i / 3 : ℕ) : ℤ) + 1 = ((i / 3 : ℕ) : ℤ) + 2 + -1; ring
      · change (1 : ℤ) = 0 + 1; norm_num
      · rw [show rel (i / 3) (((i / 3 : ℕ) : ℤ) + 2, 0) = (2, 0) from Prod.ext (add_sub_cancel_left _ _) rfl]; exact y2
    · rcases oth _ o with z | z
      · exact v4 ⟨g1, z, R⟩
      · exact w4 ⟨g1, z, R⟩

end Board

end KagomeFront
#print axioms KagomeFront.Board.around_dead
#print axioms KagomeFront.Board.around_deadB
