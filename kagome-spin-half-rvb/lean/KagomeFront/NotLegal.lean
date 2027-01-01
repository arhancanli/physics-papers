/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Cells

/-! # The first definition of a fitting state was too strong: `¬ Legalises (QFitWas K₀)`

`FitsWas` is the definition that stood in Cells.lean until 1 January 2027, 03:0x: every cut step outside of the chain and of `K'` lies on a coarse edge with BOTH ends strictly on the right of the path.
But a new plan may begin at a corner of the old chain; the old ray leaves the chain there, its first step stays cut, and it begins ON the path.
`not_legalises`: no choice of the new plan helps, for no constant `J`.  The boards: a chain with a corner at every node (directions `0, 1, 0, 1, …`), a plan of nine edges, the loss of the first step.
This concerns the LEAN statement only.  The text (Section 7) allows such edges: "except behind a complete cut line of `C`", and the windows `W_j` ("if another cut edge leaves `O` at 60 degrees on the right"). -/

namespace KagomeFront

open Win Pic

/-- the first definition (too strong) -/
structure FitsWas (K₀ : Set Win.Step) (B : Board) (z : Cell) : Prop where
  chain : ∀ s ∈ B.chainCut, s ∈ z.M
  only : ∀ s ∈ z.M, s ∈ B.chainCut ∨ s ∈ K₀ ∨ ∃ X d, d < 6 ∧ s ∈ fine X d ∧ B.Right X ∧ B.Right (X + U d)
  clear : ∀ X d, B.Plans X d → z.Open X d
  right : ∀ X d, d < 6 → ¬ z.Open X d → B.Right X ∨ B.Right (X + U d)

def QFitWas (K₀ : Set Win.Step) (B : Board) (_ : List ℕ) (_ i : ℕ) (t : Board) (_ : List ℕ) : Prop := ∀ z, FitsWas K₀ B z → FitsWas K₀ t ((z.cuts (B.steps i)).lose (B.stepAt i))

namespace Zig

def P (M i : ℕ) : ℤ × ℤ := if i ≤ 2 * M then ((((i + 1) / 2 : ℕ) : ℤ), ((i / 2 : ℕ) : ℤ)) else ((i : ℤ) - M, (M : ℤ))
def D (M i : ℕ) : ℤ := if i < 2 * M ∧ i % 2 = 1 then 1 else 0

variable {M : ℕ}

theorem u0 : u 0 = ((1 : ℤ), (0 : ℤ)) := by decide
theorem u1 : u 1 = ((0 : ℤ), (1 : ℤ)) := by decide
theorem adv0 (v : ℤ × ℤ) : advance 0 v = v.1 := by simp [advance, adv]

theorem D_or (i : ℕ) : D M i = 0 ∨ D M i = 1 := by unfold D; split_ifs <;> simp
theorem D_at (i : ℕ) : (D M i = 1 ∧ i < 2 * M ∧ i % 2 = 1) ∨ (D M i = 0 ∧ ¬ (i < 2 * M ∧ i % 2 = 1)) := by
  unfold D; split_ifs with h
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr ⟨rfl, h⟩
/-- the coordinates, for `omega` -/
theorem P_at (i : ℕ) : (i ≤ 2 * M ∧ 2 * (P M i).1 = i + i % 2 ∧ 2 * (P M i).2 = i - i % 2) ∨ (2 * M < i ∧ (P M i).1 = i - M ∧ (P M i).2 = M) := by
  unfold P; split_ifs with h
  · left; refine ⟨h, ?_, ?_⟩ <;> dsimp only <;> omega
  · right; refine ⟨by omega, rfl, rfl⟩
theorem sum (i : ℕ) : (P M i).1 + (P M i).2 = i := by have := P_at (M := M) i; omega

theorem step (i : ℕ) : P M (i + 1) = P M i + u (D M i) := by
  have a := P_at (M := M) i; have b := P_at (M := M) (i + 1)
  rcases D_at (M := M) i with ⟨h, c⟩ | ⟨h, c⟩ <;> rw [h]
  · rw [u1]; apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
  · rw [u0]; apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega

/-- chain from the node 1 to the node `2 M + 1`, plan of nine edges in the direction 0 -/
def board (M : ℕ) : Board where
  g := 0
  n := 2 * M + 10
  a := 1
  o := 2 * M + 1
  Γ :=
    { p := P M
      D := D M
      step := fun i _ => step i
      simple := fun i j hij _ e => by
        have a := sum (M := M) i; have b := sum (M := M) j; rw [e] at a; omega
      turn := fun i _ => by have a := D_or (M := M) i; have b := D_or (M := M) (i + 1); omega }
  a_pos := le_rfl
  a_le := by omega
  o_lt := by omega
  right := fun k hk _ => Or.inl (by show D M (k + 1) = D M k; have a := D_at (M := M) k; have b := D_at (M := M) (k + 1); omega)
  last := fun k hk => by have a := D_at (M := M) k; show D M k = 0; omega
  target := fun i hi => by
    rw [adv0, adv0]; have a := P_at (M := M) i; have b := P_at (M := M) (2 * M + 10); show (P M i).1 < (P M (2 * M + 10)).1; omega
  base := fun i _ => by
    rw [adv0, adv0]; have a := P_at (M := M) i; have b := P_at (M := M) 0; show (P M 0).1 ≤ (P M i).1; omega
  slit := fun i hi => by
    rw [adv0, adv0]; have a := P_at (M := M) i; have b := P_at (M := M) 1; show (P M i).1 ≤ (P M 1).1; omega

theorem fine (hM : 1 ≤ M) : (board M).Fine where
  a_lt := by show 1 < 2 * M + 1; omega
  deep := fun i h _ => by
    change 1 ≤ i at h
    change advance 0 (P M 0) + 1 ≤ advance 0 (P M i)
    rw [adv0, adv0]; have a := P_at (M := M) i; have b := P_at (M := M) 0; omega
  far := fun i h => by
    change i < 2 * M + 1 at h
    change advance 0 (P M i) + 8 ≤ advance 0 (P M (2 * M + 10))
    rw [adv0, adv0]; have a := P_at (M := M) i; have b := P_at (M := M) (2 * M + 10); omega
  turns := fun k _ _ => by
    change D M (k + 1) = D M k ∨ D M (k + 1) = D M k - 1 ∨ D M (k + 1) = D M k + 1 ∨ D M (k + 1) = D M k + 2
    have a := D_or (M := M) k; have b := D_or (M := M) (k + 1); omega
  two := fun k _ _ h1 h2 => by
    change D M (k + 1) = D M k - 1 at h1; change D M (k + 2) = D M (k + 1) - 1 at h2
    have a := D_or (M := M) k; have b := D_or (M := M) (k + 1); have c := D_or (M := M) (k + 2); omega
  ends_ := fun k _ _ h i _ e => by
    change D M (k + 1) ≠ D M k at h
    change P M i = P M (k + 1) + u (D M k) at e
    have a := P_at (M := M) i; have b := P_at (M := M) (k + 1); have s := sum (M := M) i; have s' := sum (M := M) (k + 1)
    have c := D_at (M := M) k; have d := D_at (M := M) (k + 1)
    have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
    rcases D_or (M := M) k with q | q <;> rw [q] at e1 e2 <;> simp only [u0, u1, Prod.fst_add, Prod.snd_add] at e1 e2 <;> omega
  ends_ne := fun k k' _ h _ _ _ e => by
    change P M (k + 1) + u (D M k) = P M (k' + 1) + u (D M k') at e
    have s := sum (M := M) (k + 1); have s' := sum (M := M) (k' + 1)
    have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
    rcases D_or (M := M) k with q | q <;> rcases D_or (M := M) k' with q' | q' <;> rw [q, q'] at e1 e2 <;> simp only [u0, u1, Prod.fst_add, Prod.snd_add] at e1 e2 <;> omega

/-! ## The premises of `Legalises` -/

theorem back_at (j : ℕ) (hj : j < 2 * M) : (board M).back j = ((j % 2 : ℕ) : ℤ) := by
  change D M (2 * M + 1 - 1 - j) - D M (2 * M + 1) = _
  have a := D_at (M := M) (2 * M + 1 - 1 - j); have b := D_at (M := M) (2 * M + 1); omega

theorem nd_at {A : ℕ → ℤ} : ∀ m : ℕ, (∀ j, j < m → A j = ((j % 2 : ℕ) : ℤ)) → 2 * (nd A m).1 = -(m : ℤ) - m % 2 ∧ 2 * (nd A m).2 = -(m : ℤ) + m % 2
  | 0, _ => by simp [nd]
  | m + 1, h => by
    have ih := nd_at m fun j hj => h j (by omega)
    have e := h m (by omega)
    change 2 * (nd A m - u (A m)).1 = _ ∧ 2 * (nd A m - u (A m)).2 = _
    rcases Nat.mod_two_eq_zero_or_one m with q | q <;> rw [e, q] <;> simp only [Nat.cast_zero, Nat.cast_one, u0, u1, Prod.fst_sub, Prod.snd_sub] <;> omega

def beg : Beg := ⟨true, [9], 0⟩

theorem known_at : ∀ q ∈ beg.known, q.2 = 0 ∧ 0 ≤ q.1 := by decide +kernel

theorem out_at {A : ℕ → ℤ} {m : ℕ} (h : ∀ j, j ≤ m → A j = ((j % 2 : ℕ) : ℤ)) {j : ℕ} (hj : j ≤ m) : (j = 0 ∧ out A j = 0) ∨ (1 ≤ j ∧ out A j = (((j + 1) % 2 : ℕ) : ℤ)) := by
  cases j with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | succ j => exact Or.inr ⟨by omega, by change A j = _; rw [h j (by omega)]; omega⟩

/-- nothing of the chain is met again -/
theorem unknown {A : ℕ → ℤ} {m : ℕ} (h : ∀ j, j ≤ m → A j = ((j % 2 : ℕ) : ℤ)) {q : ℤ × ℤ} (h1 : q.1 < 0 ∨ q.2 ≠ 0) (h2 : ∀ j : ℕ, j ≤ m → q ≠ nd A j) (h3 : ∀ j : ℕ, j < m → q.1 + q.2 ≠ 1 - j) : ¬ Known beg A m q := by
  rintro (k | ⟨j, j1, j2⟩ | ⟨j, j1, -, j2⟩)
  · have := known_at q k; omega
  · exact h2 j j1 j2
  · have a := nd_at j fun i hi => h i (by omega)
    have e := h j (by omega)
    apply h3 j j1
    rw [j2]
    rcases Nat.mod_two_eq_zero_or_one j with r | r <;> rw [e, r] <;> simp only [Nat.cast_zero, Nat.cast_one, u0, u1, Prod.fst_add, Prod.snd_add] <;> omega

theorem far_at {A : ℕ → ℤ} {m : ℕ} (h : ∀ j, j ≤ m → A j = ((j % 2 : ℕ) : ℤ)) : Far beg A m where
  turn := by have a := h m le_rfl; have b := out_at h le_rfl; omega
  free := by
    have a := nd_at (m + 1) fun j hj => h j (by omega)
    refine unknown h (by omega) (fun j hj e => ?_) fun j hj => by omega
    have b := nd_at j fun i hi => h i (by omega)
    rw [← e] at b; omega
  line := fun _ => by
    have a := nd_at m fun j hj => h j (by omega)
    have e := h m le_rfl
    have key : (nd A m + u (A m)).1 + (nd A m + u (A m)).2 = 1 - m ∧ ((nd A m + u (A m)).1 < 0 ∨ (nd A m + u (A m)).2 ≠ 0 ∨ m = 0) ∧ (1 ≤ m → 2 * (nd A m + u (A m)).1 ≠ 1 - (m : ℤ) - (m + 1) % 2) := by
      rcases Nat.mod_two_eq_zero_or_one m with r | r <;> rw [e, r] <;> simp only [Nat.cast_zero, Nat.cast_one, u0, u1, Prod.fst_add, Prod.snd_add] <;> omega
    rcases Nat.eq_zero_or_pos m with rfl | m1
    · rename_i c; exact absurd (by rw [e]; rfl) c
    · refine unknown h (by omega) (fun j hj e' => ?_) fun j hj => by omega
      have b := nd_at j fun i hi => h i (by omega)
      rw [← e'] at b; omega
  two := fun t => by
    have a := h m le_rfl; have b := out_at h le_rfl
    refine ⟨fun m0 => by omega, fun j hj c => ?_⟩
    have a' := h j (by omega); have b' := out_at h (show j ≤ m by omega); omega
  open_ := by
    have a := nd_at (m + 1) fun j hj => h j (by omega)
    rintro (⟨-, k⟩ | ⟨k, -⟩)
    · have e : (lastNode (0, 0) (dirs 0 beg.l)) = (9, 0) := by decide
      have g0 : beg.g = 0 := by decide
      rw [g0, adv0, adv0, e] at k; dsimp only at k; omega
    · exact k rfl

theorem good (J : ℕ) (hM : J + 60 ≤ M) : (board M).Good [9] 1 1 1 J where
  rays := by
    refine ⟨by change _ = 2 * M + 10 - (2 * M + 1); rw [show 2 * M + 10 - (2 * M + 1) = 9 by omega]; decide, fun t ht => ?_⟩
    change t < 2 * M + 10 - (2 * M + 1) at ht
    change D M (2 * M + 1 + t) = D M (2 * M + 1) + _
    have a := D_at (M := M) (2 * M + 1 + t); have b := D_at (M := M) (2 * M + 1)
    have c : (dirs 0 [9]).getD t 0 = 0 := by have t9 : t < 9 := by omega
                                             interval_cases t <;> decide
    rw [c]; omega
  tips := (fine (by omega)).tips
  lengths := by show 8 ≤ 9; omega
  far := by show 1 + 34 ≤ 2 * M + 1; omega
  legal := fun j hj => by
    have F := far_at (A := (board M).back) (m := j) fun i hi => back_at i (by omega)
    exact ⟨F.turn, F.free, F.line, F.two, fun _ => by rw [back_at j (by omega)]; have : (beg.g) = 0 := by decide
                                                      change beg.g - 1 ≤ _; omega, F.open_⟩
  chain := fun j hj => far_at fun i hi => back_at i (by change j < 2 * M + 1 - 1 at hj; omega)
  cls := Or.inl ⟨by show 1 < 2 * M + 1 - 1; omega, ⟨fun j hj => by rw [back_at j (by omega)]; omega, by rw [back_at 1 (by omega)]; decide, by decide, by rw [back_at 1 (by omega)]; decide⟩⟩
  cheap := by
    have c : oldCost ⟨true, [9], 0⟩ 1 1 ≤ 60 * 616177 := by decide +kernel
    change _ ≤ 616177 * (advance 0 (P M (2 * M + 10)) - advance 0 (P M 1))
    rw [adv0, adv0]; have a := P_at (M := M) (2 * M + 10); have b := P_at (M := M) 1; push_cast; omega

/-- a new plan after the loss of the first step: from the corner one edge before the front to the left -/
def cost : ℕ := newCost 2 true 0 [1, 2, 11]
theorem cost_le : cost ≤ 60 * 616177 := by decide +kernel

theorem plan (hM : 1 ≤ M) : (board M).PlanW [9] 1 1 1 0 cost := by
  refine Or.inl ⟨1, 2, (-1, 0), 2, [1, 2, 11], by show 1 ≤ 2 * M + 1 - 1; omega, ⟨fits_sound (by decide +kernel), by decide, by decide, rfl, fun h => absurd rfl h, ?_, by decide +kernel⟩⟩
  refine Or.inr (Or.inr ⟨rfl, rfl, by decide, le_rfl, ?_, Or.inl rfl, Or.inl (by decide)⟩)
  change ((-1 : ℤ), (0 : ℤ)) = (0, 0) - u ((board M).back 0)
  rw [back_at 0 (by omega)]; decide

theorem room : 9 ≤ (board M).rr := by
  obtain ⟨i, h1, h2, h3⟩ := (board M).top_at
  change i ≤ 2 * M + 1 at h2
  change advance 0 (P M i) = _ at h3
  unfold Board.rr
  change 9 ≤ advance 0 (P M (2 * M + 10)) - _
  rw [← h3, adv0, adv0]; have a := P_at (M := M) i; have b := P_at (M := M) (2 * M + 10); omega

end Zig
end KagomeFront
