import KagomeGap.CoreSet
import KagomeFront.OscState

/-! **`CoreHeld`**: the core is not lost, and in the core exactly the steps of `K'` are cut. To replace `Held`, which allows ratios without a bound
(HeldNot.lean). It is kept by every try whose window does not meet the core. -/

namespace KagomeFront
open Win

/-- `K₀` = the steps of `K'` below the node `(0,0)`, in the files `kSteps x N` -/
structure Cell.CoreHeld (K₀ : Set Win.Step) (z : Cell) : Prop where
  kept : ∀ T ∈ core, T ∉ z.U
  cuts : ∀ T ∈ core, ∀ s ∈ sides T, s ∈ z.M ↔ s ∈ K₀

/-- a triangle at the step that is tried lies in the window -/
theorem seed_win {M : Set Win.Step} {p : ℤ × ℤ} {d : ℕ} {T : Tri} (h : Win.stp p d ∈ sides T) : InWin M p d T := by
  refine .seed T ?_ h
  obtain ⟨⟨a, b⟩, u⟩ := T
  obtain ⟨x, y⟩ := p
  have key : ∀ d < 6, ∀ i ∈ ([-1, 0, 1] : List ℤ), ∀ j ∈ ([-1, 0, 1] : List ℤ), ∀ u : Bool, Win.stp (0, 0) d ∈ sides ((i, j), u) → ((i, j), u) ∈ patch d := by
    intro d hd; interval_cases d <;> decide
  have main : d < 6 ∧ (a - x = -1 ∨ a - x = 0 ∨ a - x = 1) ∧ (b - y = -1 ∨ b - y = 0 ∨ b - y = 1) ∧ Win.stp (0, 0) d ∈ sides ((a - x, b - y), u) := by
    by_cases d6 : d < 6
    · refine ⟨d6, ?_⟩
      interval_cases d <;> cases u <;> simp [Win.stp, go, Win.U, sides] at h ⊢ <;> omega
    · exfalso
      have e : (Win.stp (x, y) d).2 = d - 3 := by unfold Win.stp; rw [if_neg (by omega)]
      have f : ∀ s ∈ sides ((a, b), u), s.2 < 3 := by
        intro s hs
        cases u <;> simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at hs <;> rcases hs with rfl | rfl | rfl <;> simp
      have := f _ h
      omega
  obtain ⟨d6, hi, hj, m⟩ := main
  exact key d d6 (a - x) (by simpa using hi) (b - y) (by simpa using hj) u m

namespace Cell.CoreHeld
variable {K₀ : Set Win.Step} {z : Cell} {w : Try}

theorem cut (h : z.CoreHeld K₀) (o : OffCore (z.win w)) : (z.cut w).CoreHeld K₀ where
  kept := h.kept
  cuts T hT s hs := by
    change s ∈ insert (Win.stp w.1 w.2) z.M ↔ _
    rw [Set.mem_insert_iff]
    constructor
    · rintro (e | e)
      · subst e; exact absurd (seed_win hs) (o T hT)
      · exact (h.cuts T hT s hs).1 e
    · exact fun e => Or.inr ((h.cuts T hT s hs).2 e)

theorem lose (h : z.CoreHeld K₀) (o : OffCore (z.win w)) : (z.lose w).CoreHeld K₀ where
  kept T hT := by
    rintro (e | e)
    · exact h.kept T hT e
    · exact o T hT e
  cuts T hT s hs := ⟨fun e => (h.cuts T hT s hs).1 e.1, fun e => ⟨(h.cuts T hT s hs).2 e, T, hs, o T hT⟩⟩

theorem cuts_list : ∀ (ws : List Try) {z : Cell}, z.CoreHeld K₀ → (∀ i (h : i < ws.length), OffCore ((z.cuts (ws.take i)).win ws[i])) → (z.cuts ws).CoreHeld K₀
  | [], _, h, _ => h
  | w :: ws, z, h, o => cuts_list ws (h.cut (o 0 (Nat.succ_pos _))) fun i hi => o (i + 1) (Nat.succ_lt_succ hi)

theorem at_core {s : Win.Step} (hs : s = ((0, -1), 1) ∨ s = ((1, -1), 2) ∨ s = ((0, 0), 1)) {T : Tri} (h : s ∈ sides T) : T ∈ core := by
  obtain ⟨⟨a, b⟩, u⟩ := T
  have box : (-2 ≤ a ∧ a ≤ 1) ∧ -2 ≤ b ∧ b ≤ 0 := by
    rcases hs with rfl | rfl | rfl <;> cases u <;> simp [sides] at h <;> omega
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := box
  interval_cases a <;> interval_cases b <;> cases u <;> (rcases hs with rfl | rfl | rfl <;> revert h <;> decide)

/-- the old condition follows: lemmas that use `Held` can stay -/
theorem held (h : z.CoreHeld K₀) (a : ((0, -1), 1) ∈ K₀ ∨ ((1, -1), 2) ∈ K₀) : Cell.Held ((0, 0), 1) z := by
  rcases a with a | a
  · have i : (((0, -1), 1) : Win.Step) ∈ sides ((0, -1), true) := by decide
    exact ⟨((0, -1), 1), (h.cuts _ (at_core (Or.inl rfl) i) _ i).2 a, by decide, ⟨(0, 0), by decide, by decide⟩, ⟨_, i⟩, fun T hT =>
      h.kept T (hT.elim (at_core (Or.inl rfl)) (at_core (Or.inr (Or.inr rfl))))⟩
  · have i : (((1, -1), 2) : Win.Step) ∈ sides ((1, -1), false) := by decide
    exact ⟨((1, -1), 2), (h.cuts _ (at_core (Or.inr (Or.inl rfl)) i) _ i).2 a, by decide, ⟨(0, 0), by decide, by decide⟩, ⟨_, i⟩, fun T hT =>
      h.kept T (hT.elim (at_core (Or.inr (Or.inl rfl))) (at_core (Or.inr (Or.inr rfl))))⟩

/-- the definition is met: nothing lost, only `K'` cut -/
example : (⟨∅, {((0, -1), 1), ((0, -2), 1)}⟩ : Cell).CoreHeld {((0, -1), 1), ((0, -2), 1)} := ⟨fun _ _ h => h, fun _ _ _ _ => Iff.rfl⟩
/-- and not met by the state of the counterexample: only the two triangles at `e₀` and the two at `((0,-1), 1)` are left -/
example : ¬(⟨{T | T ∉ [((0, 0), true), ((0, 0), false), ((0, -1), true), ((0, -1), false)]}, {((0, -1), 1)}⟩ : Cell).CoreHeld {((0, -1), 1)} := fun h =>
  h.kept ((0, 3), true) (by decide) (by simp)
end Cell.CoreHeld
#print axioms seed_win
#print axioms Cell.CoreHeld.lose
#print axioms Cell.CoreHeld.held
end KagomeFront
