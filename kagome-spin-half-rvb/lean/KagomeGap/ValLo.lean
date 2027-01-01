import KagomeGap.GapLT

/-! **The weight `r` of the paper, and the premise `lo` of the other half.** In this folder the singlets have the entries `±1`, a cut end that is used has
the weight 1, one that is not used `r` for each of the two values of its spin. In the paper the singlets are divided by `√2` and `ω` acts on the own label of
the end: not used 1, used 67/64. Up to one factor per cut step and a factor that depends on the label of the legs only (a change of `x`) this is
`r = 64 / (67 √2)` here (NOT a theorem in Lean). -/

namespace KagomeGap.Kagome
open Finset
set_option maxRecDepth 4000

/-- premise `lo` of `KagomeFront.plain_half_Z` with `a₀ = r/2` -/
theorem val_lo {l : ℕ} {r : ℝ} (hr : 0 < r) (p : Place) : ∀ ρ ∈ val l r p, r / 2 ≤ ρ := by
  rintro ρ ⟨⟨h1, h2, h3, -⟩, x, hx, rfl⟩
  have iB : Inj p.B := inj_board (by omega) (by omega)
  have inn : ∀ s ∈ p.K l, s ∈ sites p.B ∧ deg p.B s = 2 := fun s hs => ⟨(mem_filter.1 hs).1, (mem_filter.1 hs).2.1⟩
  have mK : ∀ s ∈ p.M l, s ∈ p.K l := fun s hs => by unfold Place.M at hs; exact (mem_filter.1 hs).1
  have eM : p.e ∉ p.M l := fun q => by unfold Place.M at q; exact lt_irrefl _ (mem_filter.1 q).2
  have pos : 0 < Z r p.B (p.M l) x := Z_pos hr iB hx fun s hs => inn s (mK s hs)
  exact (le_div_iff₀ pos).2 (Z_split hr.le (inn _ h3).1 eM (inn _ h3).2 x)

/-- the weight 67/64 of the paper in the conventions of this folder -/
noncomputable def rPaper : ℝ := 64 / (67 * √2)
/-- **Theorem 2.1 (i) from (LT) with the weight of the paper** -/
theorem gap_paper {l : ℕ} (hl : 1 ≤ l) (H : LT l rPaper) : GapOnParallelograms := gap_of_LT_tensors hl (by unfold rPaper; positivity) H
#print axioms val_lo
#print axioms gap_paper
end KagomeGap.Kagome
