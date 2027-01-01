/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.UnitRest
import KagomeFront.WindowSame

/-! # Every step of a unit is new on a fine board

`fine_ends`: two coarse edges with a common fine step are the same edge, in one of its two directions.  **`Board.Fine.fresh`**: `Board.Fresh` for `i < 6` from `Fine`, but for `K'`: the end `p (o + 1)` of the first edge of the
plan is an end of the edge of the step, and it is no node of the chain, no end of an older line and not on the right side.  So the field `fresh` of `UnitRest` is the statement "the unit does not run along `K'`" only. -/

namespace KagomeFront

open Win

theorem fine_ends {X Y : ℤ × ℤ} {d e : ℕ} (d6 : d < 6) (e6 : e < 6) {s : Win.Step} (h : s ∈ fine X d) (h' : s ∈ fine Y e) : (X = Y ∧ X + U d = Y + U e) ∨ (X = Y + U e ∧ X + U d = Y) := by
  obtain ⟨r, r3, e1⟩ := fine_step h
  obtain ⟨r', r3', e2⟩ := fine_step h'
  rw [e1] at e2
  have a : (Win.stp (Win.org X d r) d).1.1 = (Win.stp (Win.org Y e r') e).1.1 := congrArg (fun s : Win.Step => s.1.1) e2
  have b : (Win.stp (Win.org X d r) d).1.2 = (Win.stp (Win.org Y e r') e).1.2 := congrArg (fun s : Win.Step => s.1.2) e2
  have c : (Win.stp (Win.org X d r) d).2 = (Win.stp (Win.org Y e r') e).2 := congrArg (fun s : Win.Step => s.2) e2
  clear e2 e1 h h'
  obtain ⟨x, y⟩ := X
  obtain ⟨x', y'⟩ := Y
  interval_cases d <;> interval_cases e <;> simp [Win.stp, Win.org, Win.go, Win.U] at a b c ⊢ <;> omega

/-- the edge of the step `i` ends or begins at the node after the front -/
theorem Board.beg_end (B : Board) (i : ℕ) : B.Γ.p (B.o + 1) = B.beg i ∨ B.Γ.p (B.o + 1) = B.beg i + U (dir6 (B.Γ.D B.o)) := by
  unfold Board.beg
  split_ifs
  · right; rw [add_zero, ← u_dir6]; exact B.Γ.step B.o B.o_lt
  · left; exact B.Γ.step B.o B.o_lt

theorem Board.stepAt_mem (B : Board) (i : ℕ) : Win.stp (B.stepAt i).1 (B.stepAt i).2 ∈ fine (B.beg i) (dir6 (B.Γ.D B.o)) := mem_fine (Nat.mod_lt i (by decide))

/-- the steps of the unit are different -/
theorem Board.stepAt_ne (B : Board) {i j : ℕ} (i6 : i < 6) (ji : j < i) : Win.stp (B.stepAt i).1 (B.stepAt i).2 ≠ Win.stp (B.stepAt j).1 (B.stepAt j).2 := by
  have pt : ∀ k : ℕ, k < 6 → (B.stepAt k).1 = (3 * (B.Γ.p B.o).1 + (k : ℤ) * (U (dir6 (B.Γ.D B.o))).1, 3 * (B.Γ.p B.o).2 + (k : ℤ) * (U (dir6 (B.Γ.D B.o))).2) := by
    intro k k6
    unfold Board.stepAt
    rw [u_dir6]
    interval_cases k <;> refine Prod.ext ?_ ?_ <;> simp [Win.org, Win.go] <;> ring
  intro e
  have d6 := dir6_lt (B.Γ.D B.o)
  have a := congrArg (fun s : Win.Step => s.1.1) e
  have b := congrArg (fun s : Win.Step => s.1.2) e
  change (Win.stp (B.stepAt i).1 (dir6 (B.Γ.D B.o))).1.1 = (Win.stp (B.stepAt j).1 (dir6 (B.Γ.D B.o))).1.1 at a
  change (Win.stp (B.stepAt i).1 (dir6 (B.Γ.D B.o))).1.2 = (Win.stp (B.stepAt j).1 (dir6 (B.Γ.D B.o))).1.2 at b
  rw [pt i i6, pt j (by omega)] at a b
  clear e pt
  generalize dir6 (B.Γ.D B.o) = d at a b d6
  interval_cases d <;> simp [Win.stp, Win.go, Win.U] at a b <;> omega

/-- **The step `i` of the unit is new on a fine board**, if it is not on `K'` -/
theorem Board.Fine.fresh {B : Board} (F : B.Fine) {K₀ : Set Win.Step} {i : ℕ} (i6 : i < 6) (line : Win.stp (B.stepAt i).1 (B.stepAt i).2 ∉ K₀) : B.Fresh K₀ i := by
  have on := B.o_lt
  have d6 := dir6_lt (B.Γ.D B.o)
  have key : ∀ X e, e < 6 → Win.stp (B.stepAt i).1 (B.stepAt i).2 ∈ fine X e → B.Γ.p (B.o + 1) = X ∨ B.Γ.p (B.o + 1) = X + U e := by
    intro X e e6 h
    rcases fine_ends d6 e6 (B.stepAt_mem i) h with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases B.beg_end i with c | c
    · exact Or.inl (c.trans a)
    · exact Or.inr (c.trans b)
    · exact Or.inr (c.trans a)
    · exact Or.inl (c.trans b)
  have no : ∀ k, k ≤ B.o → B.Γ.p (B.o + 1) ≠ B.Γ.p k := fun k hk e => B.Γ.simple k (B.o + 1) (by omega) (by omega) e.symm
  have notRight : ¬ B.Right (B.Γ.p (B.o + 1)) := by
    rintro ⟨y, y1, y2, m, W, f⟩
    exact f.off m f.lt le_rfl (B.o + 1) (by omega) f.ends.symm
  refine ⟨?_, line, ?_, ?_⟩
  · rintro ⟨k, k1, k2, h | ⟨c, h⟩⟩
    · rcases key _ _ (dir6_lt _) h with e | e
      · exact no k k2.le e
      · rw [← u_dir6, ← B.Γ.step k (by omega)] at e
        exact no (k + 1) (by omega) e
    · rcases key _ _ (dir6_lt _) h with e | e
      · exact no (k + 1) (by omega) e
      · rw [← u_dir6] at e
        exact F.ends_ k k1 (by omega) c (B.o + 1) (by omega) e
  · rintro ⟨X, e, e6, h, o, r⟩
    rcases key X e e6 h with c | c
    · rw [← c] at o
      rcases o with o | ⟨k, k1, k2, k3⟩
      · exact notRight o
      · exact no k (by omega) k2
    · rw [← c] at r; exact notRight r
  · intro v hv
    obtain ⟨j, j1, rfl⟩ := List.mem_map.1 hv
    exact B.stepAt_ne i6 (List.mem_range.1 j1)

end KagomeFront

#print axioms KagomeFront.fine_ends
#print axioms KagomeFront.Board.Fine.fresh
