import KagomeGap.Shut
import KagomeGap.RawStep

/-! **THE JOIN with the functionals of the text**. `RatZ` (Join.lean) gives the spins of the open steps between `B'` and the lost part to `B'` and sums over them; the text (l. 277) gives
them to the lost part. `RatRaw`: the second reading. It is the larger one for two triangles, and the one that the proof of Lemma 4.1 (l. 285, "sigma is an arbitrary positive form") gives.
Every open leg of `B'` leads to a lost triangle here, because the triangles outside of the region belong to `z.U` from the beginning. -/

namespace KagomeGap.Kagome
open Finset
/-- **the ratio is bounded when no open step of the core leads to a lost triangle**: `core_bound` for `Zr` -/
theorem core_bound_raw {r : ℝ} (hr : 0 < r) : ∃ h₁, 0 ≤ h₁ ∧ ∀ (C : Finset Tri), Disjoint C coreF → ∀ (ι : Type) [Fintype ι] (o : ι → Label) (M W : Finset Site), (∀ s ∈ W, s ∉ sites coreF) →
    (⟨0, -2, 1⟩ ∈ M ∨ ⟨2, -2, 2⟩ ∈ M) → ∀ (t : Fin 3) (x : ι → ℂ), Zr r (C ∪ coreF) (insert ⟨0, (t.1 : ℤ), 1⟩ M) W o x ≤ h₁ * Zr r (C ∪ coreF) M W o x := by
  obtain ⟨C₀, c0, hC⟩ := injC_of_inj inj_core
  refine ⟨_, mul_nonneg (HH_nonneg hr C₀ coreF.card (sites coreF).card) (by positivity : 0 ≤ (1 + 2 / r) ^ (sites coreF).card), fun C d ι _ o M W hW hM t x => ?_⟩
  refine Z_step_raw d hr c0 hC hW (fun b => ?_) ?_ x
  · revert t b; decide +kernel
  · have l1 : (⟨0, -2, 1⟩ : Site) ∈ legs coreF ∧ (⟨2, -2, 2⟩ : Site) ∈ legs coreF := by decide +kernel
    rcases hM with h | h
    · exact ⟨_, h, l1.1⟩
    · exact ⟨_, h, l1.2⟩
end KagomeGap.Kagome

namespace KagomeGap.Join
open KagomeFront Finset

/-- the open steps between `B'` and the lost part -/
def Fun.W {t : Fin 3} {z : Cell} (F : Fun t z) : Finset Kagome.Site := Kagome.legs F.B \ F.M
/-- the functional sees the END of `B'` at these steps: `none` = not used by `B'`, `some v` = used with the value `v` -/
noncomputable def Fun.raw {t : Fin 3} {z : Cell} (F : Fun t z) (r : ℝ) (M' : Finset Kagome.Site) : ℝ := ∑ k, Kagome.Zr r F.B M' F.W (fun μ : Kagome.All F.B => Kagome.ex μ) (F.x k)
/-- **the ratios `R_t(z)` of the text, l. 277** -/
def RatRaw (r : ℝ) (t : Fin 3) (z : Cell) : Set ℝ := {ρ | ∃ F : Fun t z, 0 < F.raw r F.M ∧ ρ = F.raw r (insert (eS t) F.M) / F.raw r F.M}

/-- both triangles at every step of the five tiles lie in the core with its ring -/
theorem core_ring : ∀ s ∈ Kagome.sites Kagome.coreF, ∀ b, ofT (Kagome.nb s b) ∈ core := by decide +kernel

/-- **`osc` for `RatRaw`** -/
theorem osc_raw {r : ℝ} (hr : 0 < r) : ∃ h, 0 ≤ h ∧ OscC (RatRaw r) h := by
  obtain ⟨h, h0, H⟩ := Kagome.core_bound_raw hr
  have bd : ∀ t K₀ z, z.CoreHeld K₀ → Comes K₀ → ∀ a ∈ RatRaw r t z, 0 ≤ a ∧ a ≤ h := by
    rintro t K₀ z ch co a ⟨F, pos, rfl⟩
    have sub : Kagome.coreF ⊆ F.B := fun s hs => (F.hB s).2 (ch.kept _ (core_of s hs))
    have cut : ∀ s : Kagome.Site, ofS s ∈ K₀ → (∃ T ∈ Kagome.coreF, ∃ k, T.side k = s) → s ∈ F.M := by
      rintro s hs ⟨T, hT, k, hk⟩
      refine (F.hM s).2 ⟨?_, Or.inl ((ch.cuts _ (core_of T hT) _ ((sides_of T s).2 ⟨k, hk⟩)).2 hs)⟩
      exact mem_biUnion.2 ⟨T, sub hT, mem_image.2 ⟨k, mem_univ _, hk⟩⟩
    have leg : ⟨0, -2, 1⟩ ∈ F.M ∨ ⟨2, -2, 2⟩ ∈ F.M := by
      refine co.1.imp (fun c => cut _ c ?_) fun c => cut _ c ?_ <;> decide +kernel
    have hW : ∀ s ∈ F.W, s ∉ Kagome.sites Kagome.coreF := fun s hs k =>
      Kagome.not_leg (fun b => (F.hB _).2 (ch.kept _ (core_ring s k b))) (mem_sdiff.1 hs).1
    have one : ∀ k, Kagome.Zr r F.B (insert (eS t) F.M) F.W (fun μ : Kagome.All F.B => Kagome.ex μ) (F.x k) ≤ h * Kagome.Zr r F.B F.M F.W (fun μ : Kagome.All F.B => Kagome.ex μ) (F.x k) := by
      have e : F.B \ Kagome.coreF ∪ Kagome.coreF = F.B := sdiff_union_of_subset sub
      intro k
      have := H (F.B \ Kagome.coreF) sdiff_disjoint (Kagome.All F.B) (fun μ => Kagome.ex μ) F.M F.W hW leg t (F.x k)
      rwa [e] at this
    refine ⟨div_nonneg (sum_nonneg fun k _ => Kagome.Zr_nonneg hr.le _ _ _ _ _) pos.le, (div_le_iff₀ pos).2 ?_⟩
    unfold Fun.raw; rw [mul_sum]; exact sum_le_sum fun k _ => one k
  refine ⟨h, h0, fun t K₀ z ch co a ha b hb => ?_⟩
  obtain ⟨a1, a2⟩ := bd t K₀ z ch co a ha
  obtain ⟨b1, b2⟩ := bd t K₀ z ch co b hb
  rw [abs_le]; constructor <;> linarith

/-- **`shut` for the concrete ratios** -/
theorem shut_raw {r : ℝ} (hr : 0 < r) : ShutC (RatRaw r) := by
  classical
  rintro t K₀ z ch co cl a ⟨F, pos, rfl⟩ b ⟨G, pos', rfl⟩
  obtain ⟨B, hB, M, hM, n, x⟩ := F
  obtain ⟨B', hB', M', hM', n', x'⟩ := G
  obtain rfl : B = B' := by ext s; rw [hB, hB']
  obtain rfl : M = M' := by ext s; rw [hM, hM']
  obtain ⟨I, hI⟩ : ∃ I, I = B.filter fun s => Cell.Inside ((0, 0), 1) z (ofT s) := ⟨_, rfl⟩
  have mI : ∀ {s}, s ∈ I ↔ Cell.Inside ((0, 0), 1) z (ofT s) := fun {s} => by
    rw [hI, mem_filter]; exact ⟨fun q => q.2, fun q => ⟨(hB s).2 (cl _ q), q⟩⟩
  have IB : I ⊆ B := by rw [hI]; exact filter_subset _ _
  have two : ∀ s ∈ Kagome.sites I, s ∉ M → ∀ b, Kagome.nb s b ∈ I := fun s hs' k b => by
    have k' : ofS s ∉ z.M := fun q => k ((hM s).2 ⟨Kagome.sites_mono IB hs', Or.inl q⟩)
    have all : ∀ β β', Kagome.nb s β ∈ I → Kagome.nb s β' ∈ I := fun β β' q =>
      mI.2 (.pass _ _ (ofS s) (mI.1 q) (nb_sides s β) k' (nb_sides s β'))
    rcases Kagome.mem_sites'.1 hs' with q | q
    · exact all _ b q
    · exact all _ b q
  have hleg : ∀ s ∈ Kagome.legs I, s ∈ M := fun s hs => by
    by_contra k
    exact Kagome.not_leg (two s (mem_filter.1 hs).1 k) hs
  have hW : ∀ s ∈ Kagome.legs B \ M, s ∉ Kagome.sites I := fun s hs q =>
    Kagome.not_leg (fun b => IB (two s q (mem_sdiff.1 hs).2 b)) (mem_sdiff.1 hs).1
  have he : ∀ b, Kagome.nb (eS t) b ∈ I := fun b => mI.2 (reach ch co t b)
  obtain ⟨P, hP⟩ : ∃ P, P = Kagome.ZT r I (M ∪ (Kagome.legs B \ M)) (fun μ => if μ = fun _ => none then 1 else 0) := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P', P' = Kagome.ZT r I (insert (eS t) (M ∪ (Kagome.legs B \ M))) (fun μ => if μ = fun _ => none then 1 else 0) := ⟨_, rfl⟩
  have val : ∀ (n : ℕ) (x : Fin n → Kagome.All B → ℂ), ∃ A : ℝ, (Fun.mk (t := t) (z := z) B hB M hM n x).raw r M = A * P ∧
      (Fun.mk (t := t) (z := z) B hB M hM n x).raw r (insert (eS t) M) = A * P' := fun n x => by
    choose A h1 h2 using fun k => Kagome.closed_form_raw IB hW hleg he hr.le (fun μ : Kagome.All B => Kagome.ex μ) (x k)
    refine ⟨∑ k, A k, ?_, ?_⟩
    · rw [hP, sum_mul]; exact sum_congr rfl fun k _ => h1 k
    · rw [hP', sum_mul]; exact sum_congr rfl fun k _ => h2 k
  obtain ⟨A, h1, h2⟩ := val n x
  obtain ⟨A', h1', h2'⟩ := val n' x'
  dsimp only at pos pos' ⊢
  rw [h1] at pos ⊢
  rw [h1'] at pos' ⊢
  rw [h2, h2', mul_div_mul_left _ _ (left_ne_zero_of_mul pos.ne'), mul_div_mul_left _ _ (left_ne_zero_of_mul pos'.ne')]

/-- **THE JOIN for `RatRaw`**: left are `MainPart`, `LocalC` and `StartC` -/
theorem join_raw {l : ℕ} {w : ℤ} (hl : 1 ≤ l) (main : MainPart) (loc : LocalC (RatRaw Kagome.rPaper))
    (start : StartC (RatRaw Kagome.rPaper) depC (Kagome.val l Kagome.rPaper) w) : Kagome.GapOnParallelograms := by
  have hr : 0 < Kagome.rPaper := by unfold Kagome.rPaper; positivity
  obtain ⟨h, h0, small⟩ := Kagome.val_small hl hr
  obtain ⟨h', h0', osc⟩ := osc_raw hr
  refine Kagome.gap_paper hl (LT_of_coarse (main _ depC _ (max h h') (Kagome.rPaper / 2) w _ (h0.trans (le_max_left _ _)) (by positivity) (Kagome.val_lo hr)
    (fun p a ha b hb => (small p a ha b hb).trans (le_max_left _ _)) loc (fun t K z a b c d e f => (osc t K z a b c d e f).trans (le_max_right _ _)) (shut_raw hr) start))
#print axioms osc_raw
#print axioms shut_raw
#print axioms join_raw
end KagomeGap.Join
