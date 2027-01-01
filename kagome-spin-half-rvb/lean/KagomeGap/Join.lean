import KagomeGap.Core
import KagomeGap.Small
import KagomeFront.ModelThree
import KagomeFront.FitsSome

/-! **THE JOIN J of the two halves, as exact statements**. `RatZ r t z`: all ratios `τ(ρ^(M + e₀)) / τ(ρ^M)` of positive functionals `τ` of the state `z`, for the
three positions `t` of `e₀` on the coarse edge; `M` = the cut steps of `z` and `behind t`. `MainPart`: what the main part (KagomeFront, after the change to the core) has to
give, for any sets of ratios. `join`: `MainPart` and the three statements `LocalC`, `ShutC`, `StartC` about the tensors give the gap. `osc_core`: the fourth one is proved. -/

namespace KagomeGap.Join
open KagomeFront Finset

def ofT (t : Kagome.Tri) : Win.Tri := ((t.x, t.y), t.up)
def ofS (s : Kagome.Site) : Win.Step := ((s.x, s.y), s.d.val)
/-- the step `e₀` at its position `t` -/
def eS (t : Fin 3) : Kagome.Site := ⟨0, (t.1 : ℤ), 1⟩

/-- the two descriptions of the lattice agree -/
theorem sides_of (t : Kagome.Tri) (s : Kagome.Site) : ofS s ∈ Win.sides (ofT t) ↔ ∃ k, t.side k = s := by
  obtain ⟨x, y, u⟩ := t
  obtain ⟨a, b, d⟩ := s
  cases u <;> fin_cases d <;> simp [ofS, ofT, Win.sides, Kagome.Tri.side, Fin.exists_fin_succ, Kagome.Site.mk.injEq, Prod.ext_iff] <;> omega
theorem core_of : ∀ t ∈ Kagome.coreF, ofT t ∈ core := by decide +kernel
theorem eS_core (t : Fin 3) : ofS (eS t) = e₀At t := rfl

/-- a functional of the state: the triangles `B` that are not lost, the cut steps `M`, and `τ = ∑ |x_k⟩⟨x_k|` on the labels of `B` -/
structure Fun (t : Fin 3) (z : Cell) where
  B : Finset Kagome.Tri
  hB : ∀ s, s ∈ B ↔ ofT s ∉ z.U
  M : Finset Kagome.Site
  hM : ∀ s, s ∈ M ↔ s ∈ Kagome.sites B ∧ (ofS s ∈ z.M ∨ ofS s ∈ behind t)
  n : ℕ
  x : Fin n → Kagome.All B → ℂ
/-- at a cut leg the label is the own label of the end, so nothing is left there -/
def Fun.lab {t : Fin 3} {z : Cell} (F : Fun t z) (μ : Kagome.All F.B) : Kagome.Label := fun s => if s ∈ F.M then none else Kagome.ex μ s
noncomputable def Fun.val {t : Fin 3} {z : Cell} (F : Fun t z) (r : ℝ) (M' : Finset Kagome.Site) : ℝ := ∑ k, Kagome.Zg r F.B M' F.lab (F.x k)
/-- **the ratios `R_t(z)`** -/
def RatZ (r : ℝ) (t : Fin 3) (z : Cell) : Set ℝ := {ρ | ∃ F : Fun t z, 0 < F.val r F.M ∧ ρ = F.val r (insert (eS t) F.M) / F.val r F.M}

/-- `K'` comes to `(0,0)` with the middle step of one of the two possible coarse edges, and all its steps begin below the row of `(0,0)` -/
def Comes (K₀ : Set Win.Step) : Prop := ((((0, -2), 1) : Win.Step) ∈ K₀ ∨ (((2, -2), 2) : Win.Step) ∈ K₀) ∧ ∀ s ∈ K₀, s.1.2 < 0

section
variable (R : Fin 3 → Cell → Set ℝ)
open Classical in
/-- Lemma 3.1 for the windows that do not meet the core, in a state that holds the core; or the try changes nothing (direction `≥ 6`) -/
def LocalC : Prop := ∀ t K₀, (∀ z w k, z.CoreHeld K₀ → OffCore (z.win w) → z.Free ((0, 0), 1) w → LooksW k z w →
    (∀ x ∈ R t z, x ∈ R t (z.cut w) ∧ x ∈ R t (z.lose w)) ∨ ∃ X, IsWin k X ∧ Local (R t) z w (form X (std k false (0, 0) 0) (std k false (0, 0) 0)) (form X (std k false (0, 0) 0) (Win.stp (0, 0) 0 :: std k false (0, 0) 0))) ∧
  ∀ z w A B j, z.CoreHeld K₀ → OffCore (z.win w) → z.Free ((0, 0), 1) w → LooksWideW A B j z w →
    (∀ x ∈ R t z, x ∈ R t (z.cut w) ∧ x ∈ R t (z.lose w)) ∨ ∃ X, IsWide A B j X ∧ Local (R t) z w (form X (wide A B j (0, 0) 0) (wide A B j (0, 0) 0)) (form X (wide A B j (0, 0) 0) (Win.stp (0, 0) 0 :: wide A B j (0, 0) 0))
/-- bounded without a circuit -/
def OscC (h : ℝ) : Prop := ∀ t K₀ z, z.CoreHeld K₀ → Comes K₀ → ∀ a ∈ R t z, ∀ b ∈ R t z, |a - b| ≤ h
/-- a closed circuit fixes the ratio -/
def ShutC : Prop := ∀ t K₀ z, z.CoreHeld K₀ → Comes K₀ → Cell.Closed ((0, 0), 1) z → ∀ a ∈ R t z, ∀ b ∈ R t z, a = b
/-- the values belong to the start cell: the region of radius `3 R + 12` (fine steps) is kept and `K'` is cut in it, so `N ≥ R + 5` rows -/
def StartC {P : Type} (dep : P → ℝ) (val : P → Set ℝ) (w : ℤ) : Prop := ∀ p, ∃ (t : Fin 3) (x : ℕ → ℤ), KLine x w ∧
  ∀ (Q : ℤ) (N : ℕ), 0 ≤ Q → (Q : ℝ) + 1 ≤ dep p → Q + 5 ≤ N → val p ⊆ R t ⟨outside Q, kSteps x N⟩
end

/-- **what the main part has to give** (from trees, `Certificate`, `Ears`), for any sets of ratios -/
def MainPart : Prop := ∀ (P : Type) (dep : P → ℝ) (val : P → Set ℝ) (h a₀ : ℝ) (w : ℤ) (R : Fin 3 → Cell → Set ℝ), 0 ≤ h → 0 < a₀ →
  (∀ p, ∀ a ∈ val p, a₀ ≤ a) → (∀ p, ∀ a ∈ val p, ∀ b ∈ val p, |a - b| ≤ h) → LocalC R → OscC R h → ShutC R → StartC R dep val w → LogRatios dep val

/-- the depth in coarse steps -/
noncomputable def depC (p : Kagome.Place) : ℝ := (Kagome.dep p - 20) / 3

theorem LT_of_coarse {l : ℕ} {r : ℝ} (H : LogRatios depC (Kagome.val l r)) : Kagome.LT l r := by
  obtain ⟨C, κ, k0, H⟩ := H
  refine ⟨C * Real.exp (κ * 20 / 3), κ / 3, by positivity, fun p s hs t ht => (H p s hs t ht).trans (le_of_eq ?_)⟩
  rw [mul_assoc, ← Real.exp_add]; congr 2; unfold depC; ring

/-- **`osc` for the concrete ratios** -/
theorem osc_core {r : ℝ} (hr : 0 < r) : ∃ h, 0 ≤ h ∧ OscC (RatZ r) h := by
  obtain ⟨h, h0, H⟩ := Kagome.core_bound hr
  have Z0 : ∀ {ι : Type} [Fintype ι] (B M L) (x : ι → ℂ), 0 ≤ Kagome.Zg r B M L x := fun B M L x => sum_nonneg fun q _ => sum_nonneg fun σ _ => by
    split_ifs
    · exact mul_nonneg (Kagome.wgt_nonneg hr.le q) (sq_nonneg _)
    · exact le_rfl
  have bd : ∀ t K₀ z, z.CoreHeld K₀ → Comes K₀ → ∀ a ∈ RatZ r t z, 0 ≤ a ∧ a ≤ h := by
    rintro t K₀ z ch co a ⟨F, pos, rfl⟩
    have sub : Kagome.coreF ⊆ F.B := fun s hs => (F.hB s).2 (ch.kept _ (core_of s hs))
    have cut : ∀ s : Kagome.Site, ofS s ∈ K₀ → (∃ T ∈ Kagome.coreF, ∃ k, T.side k = s) → s ∈ F.M := by
      rintro s hs ⟨T, hT, k, hk⟩
      refine (F.hM s).2 ⟨?_, Or.inl ((ch.cuts _ (core_of T hT) _ ((sides_of T s).2 ⟨k, hk⟩)).2 hs)⟩
      exact mem_biUnion.2 ⟨T, sub hT, mem_image.2 ⟨k, mem_univ _, hk⟩⟩
    have leg : ⟨0, -2, 1⟩ ∈ F.M ∨ ⟨2, -2, 2⟩ ∈ F.M := by
      refine co.1.imp (fun c => cut _ c ?_) fun c => cut _ c ?_ <;> decide +kernel
    have hL : ∀ (μ : Kagome.All F.B) s, s ∈ F.M ∨ s ∉ Kagome.legs F.B → F.lab μ s = none := fun μ s q => by
      unfold Fun.lab
      by_cases k : s ∈ F.M
      · exact if_pos k
      · rw [if_neg k]; exact Kagome.put_out (q.resolve_left k)
    have one : ∀ k, Kagome.Zg r F.B (insert (eS t) F.M) F.lab (F.x k) ≤ h * Kagome.Zg r F.B F.M F.lab (F.x k) := by
      have e : F.B \ Kagome.coreF ∪ Kagome.coreF = F.B := sdiff_union_of_subset sub
      intro k
      have := H (F.B \ Kagome.coreF) sdiff_disjoint (Kagome.All F.B) F.lab F.M (by rw [e]; exact hL) leg t (F.x k)
      rwa [e] at this
    refine ⟨div_nonneg (sum_nonneg fun k _ => Z0 _ _ _ _) pos.le, (div_le_iff₀ pos).2 ?_⟩
    unfold Fun.val; rw [mul_sum]; exact sum_le_sum fun k _ => one k
  refine ⟨h, h0, fun t K₀ z ch co a ha b hb => ?_⟩
  obtain ⟨a1, a2⟩ := bd t K₀ z ch co a ha
  obtain ⟨b1, b2⟩ := bd t K₀ z ch co b hb
  rw [abs_le]; constructor <;> linarith

/-- **THE JOIN J**: three statements about the tensors and the main part give Theorem 2.1 (i). `l` and the width `w` of `K'` are free. -/
theorem join {l : ℕ} {w : ℤ} (hl : 1 ≤ l) (main : MainPart) (loc : LocalC (RatZ Kagome.rPaper)) (shut : ShutC (RatZ Kagome.rPaper))
    (start : StartC (RatZ Kagome.rPaper) depC (Kagome.val l Kagome.rPaper) w) : Kagome.GapOnParallelograms := by
  have hr : 0 < Kagome.rPaper := by unfold Kagome.rPaper; positivity
  obtain ⟨h, h0, small⟩ := Kagome.val_small hl hr
  obtain ⟨h', h0', osc⟩ := osc_core hr
  refine Kagome.gap_paper hl (LT_of_coarse (main _ depC _ (max h h') (Kagome.rPaper / 2) w _ (h0.trans (le_max_left _ _)) (by positivity) (Kagome.val_lo hr)
    (fun p a ha b hb => (small p a ha b hb).trans (le_max_left _ _)) loc (fun t K z a b c d e f => (osc t K z a b c d e f).trans (le_max_right _ _)) shut start))
#print axioms osc_core
#print axioms join
end KagomeGap.Join
