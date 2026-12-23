import PGModelB
import PGModelT
import PGCount

/-!
# Control: without flux the mirror form does not exist

`noFlux`: the system of `PGTorus` on the torus with all signs `s_b = 1`.  In `d ≥ 2` dimensions no choice of the gauge gives a pair of planes with the same left half and the
same crossing bonds (the hypotheses `Mir` of the theorem fail on a square that meets the planes).  That the inequality itself becomes false for wrong signs is shown by exact
integers for two blocks: 96 against 48.
-/

open GD Finset

noncomputable section

namespace PG

variable {d : ℕ} {n : Fin d → ℕ} [hn : ∀ μ, NeZero (n μ)]

/-- The system on the torus with all signs `1`. -/
def noFlux {A K : Type} (e : A → ℝ) (e_sq : ∀ a, e a * e a = 1) (ω : K → A → ℝ) (ty : K → Bool) (g : K → ℝ) (g_nonneg : ∀ k, 0 ≤ g k)
    (G : K → Bil A) (top : GD.Poly (Blk n × A)) : Sys (Blk n) (Bnd n) A K :=
  { torus n e e_sq ω ty g g_nonneg G top with s := fun _ => 1 }

theorem no_mirror_without_flux {A K : Type} (e : A → ℝ) (e_sq : ∀ a, e a * e a = 1) (ω : K → A → ℝ) (ty : K → Bool) (g : K → ℝ) (g_nonneg : ∀ k, 0 ≤ g k)
    (G : K → Bil A) (top : GD.Poly (Blk n × A)) {μ ν : Fin d} (hν : ν ≠ μ) (j : ZMod (2 * n μ)) :
    ¬ ∃ M : Mir (noFlux (n := n) e e_sq ω ty g g_nonneg G top), M.left = leftT μ j ∧ M.R.side = sideT μ j := by
  rintro ⟨M, hl, hs⟩
  have hpos : 0 < n μ := Nat.pos_of_ne_zero (NeZero.ne (n μ))
  let B : Blk n := upd (fun κ => (0 : ZMod (2 * n κ))) μ (j + 1 + ((n μ - 1 : ℕ) : ZMod (2 * n μ)))
  have hy : (yT μ j B).val = n μ - 1 := by
    have h1 : yT μ j B = ((n μ - 1 : ℕ) : ZMod (2 * n μ)) := by
      show B μ - (j + 1) = _
      rw [show B μ = j + 1 + ((n μ - 1 : ℕ) : ZMod (2 * n μ)) from Function.update_self (β := fun κ => ZMod (2 * n κ)) μ _ _]; ring
    rw [h1, ZMod.val_natCast_of_lt (by omega)]
  have hyC : (yT μ j (shift B ν)).val = n μ - 1 := by rw [yT_shift_ne μ j B hν]; exact hy
  have left_of : ∀ X : Blk n, (yT μ j X).val = n μ - 1 → M.left X = true := fun X hX => by
    rw [hl]; unfold leftT; rw [hX]; exact decide_eq_true (by omega)
  have side0 : ∀ X : Blk n, (yT μ j X).val = n μ - 1 → M.R.side ⟨X, μ⟩ = 0 := fun X hX => by
    rw [hs]; unfold sideT; simp [hX]
  have sideL : M.R.side ⟨B, ν⟩ = -1 := by
    rw [hs]; unfold sideT
    rw [ite_eq_right hν, ite_eq_left (by rw [hy]; omega)]
  have hev := evT_shift B ν
  have g3 := M.gauge_left ⟨B, ν⟩ sideL
  have pdef : ∀ b : Bnd n, (noFlux (n := n) e e_sq ω ty g g_nonneg G top).p b = pT b := fun _ => rfl
  have qdef : ∀ b : Bnd n, (noFlux (n := n) e e_sq ω ty g g_nonneg G top).q b = qT b := fun _ => rfl
  have sdef : ∀ b : Bnd n, (noFlux (n := n) e e_sq ω ty g g_nonneg G top).s b = 1 := fun _ => rfl
  rw [pdef, qdef, sdef, sdef] at g3
  cases hB : evT B
  · rw [hB] at hev
    have p1 : pT (⟨shift B ν, μ⟩ : Bnd n) = shift B ν := by unfold pT; simp [hev]
    have q1 : qT (⟨B, μ⟩ : Bnd n) = B := by unfold qT; simp [hB]
    have p2 : pT (⟨B, ν⟩ : Bnd n) = shift B ν := by unfold pT; simp [hB]
    have q2 : qT (⟨B, ν⟩ : Bnd n) = B := by unfold qT; simp [hB]
    have g1 := M.gauge_p ⟨shift B ν, μ⟩ (side0 _ hyC) (by rw [pdef, p1]; exact left_of _ hyC)
    have g2 := M.gauge_q ⟨B, μ⟩ (side0 _ hy) (by rw [qdef, q1]; exact left_of _ hy)
    rw [pdef, sdef, p1] at g1; rw [qdef, sdef, q1] at g2; rw [p2, q2] at g3
    rw [one_mul] at g1 g2; rw [g1, g2] at g3; norm_num at g3
  · rw [hB] at hev
    have p1 : pT (⟨B, μ⟩ : Bnd n) = B := by unfold pT; simp [hB]
    have q1 : qT (⟨shift B ν, μ⟩ : Bnd n) = shift B ν := by unfold qT; simp [hev]
    have p2 : pT (⟨B, ν⟩ : Bnd n) = B := by unfold pT; simp [hB]
    have q2 : qT (⟨B, ν⟩ : Bnd n) = shift B ν := by unfold qT; simp [hB]
    have g1 := M.gauge_p ⟨B, μ⟩ (side0 _ hy) (by rw [pdef, p1]; exact left_of _ hy)
    have g2 := M.gauge_q ⟨shift B ν, μ⟩ (side0 _ hyC) (by rw [qdef, q1]; exact left_of _ hyC)
    rw [pdef, sdef, p1] at g1; rw [qdef, sdef, q1] at g2; rw [p2, q2] at g3
    rw [one_mul] at g1 g2; rw [g1, g2] at g3; norm_num at g3

/-- With the flux signs of the papers the mirror form exists for the same planes: the control is not empty. -/
theorem mirror_with_flux {A K : Type} (e : A → ℝ) (e_sq : ∀ a, e a * e a = 1) (ω : K → A → ℝ) (ty : K → Bool) (g : K → ℝ) (g_nonneg : ∀ k, 0 ≤ g k)
    (G : K → Bil A) (top : GD.Poly (Blk n × A)) (μ : Fin d) (j : ZMod (2 * n μ)) :
    ∃ M : Mir (torus n e e_sq ω ty g g_nonneg G top), M.left = leftT μ j ∧ M.R.side = sideT μ j := ⟨mirT e e_sq ω ty g g_nonneg G top μ j, rfl, rfl⟩

end PG
