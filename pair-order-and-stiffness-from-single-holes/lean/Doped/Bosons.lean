import HardCore.Main

/-!
# Hard-core bosons: energies for different numbers of bosons, the symmetry between occupied and empty sites

`E N` changes by at most `6` when `N` changes by one (`lip`). `sector`: a function that mixes different numbers of bosons.
-/

open Finset BoseHubbard
open scoped ComplexConjugate InnerProductSpace

namespace Doped

section General
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (M : HB Λ)

theorem en_HB (f : Hc Λ) : en M.H f = -∑ x, ∑ y, M.t x y * (⟪cB x f, cB y f⟫_ℂ).re := by
  rw [en, M.H_inner, Complex.neg_re, Complex.re_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [Complex.re_sum]
  exact sum_congr rfl fun y _ => Complex.re_ofReal_mul _ _

theorem norm_cd (x : Λ) (f : Hc Λ) : ‖cB x f‖ ^ 2 + ‖dB x f‖ ^ 2 = ‖f‖ ^ 2 := by
  have h : ⟪f, (cB x * dB x + dB x * cB x : Module.End ℂ (Hc Λ)) f⟫_ℂ = ⟪f, f⟫_ℂ := by rw [anti]; rfl
  rw [LinearMap.add_apply, inner_add_right, Module.End.mul_apply, Module.End.mul_apply, ← hadj, ← hadj' x f (cB x f), hc_self, hc_self, hc_self] at h
  have : ‖dB x f‖ ^ 2 + ‖cB x f‖ ^ 2 = ‖f‖ ^ 2 := by exact_mod_cast h
  linarith

theorem inner_cd {x y : Λ} (h : x ≠ y) (f : Hc Λ) : ⟪cB x f, cB y f⟫_ℂ = ⟪dB y f, dB x f⟫_ℂ := by
  rw [hadj', hadj, ← Module.End.mul_apply, ← Module.End.mul_apply, cd_comm h.symm]

theorem re_inner_le_half {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (a b : E) : (⟪a, b⟫_ℂ).re ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
  have h1 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) a b)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- Parts with different numbers of bosons do not interfere. -/
theorem sector (h : Hc Λ) : ∑ S : Finset Λ, M.E #S * ‖h S‖ ^ 2 ≤ en M.H h := by
  set pr : ℕ → Hc Λ := fun N => WithLp.toLp 2 fun s => if #s = N then h s else 0 with hpr
  have ap : ∀ N s, pr N s = if #s = N then h s else 0 := fun _ _ => rfl
  have e1 : en M.H h = ∑ N ∈ range (Fintype.card Λ + 1), en M.H (pr N) := by
    simp only [en_HB]
    have sw : ∑ N ∈ range (Fintype.card Λ + 1), ∑ x, ∑ y, M.t x y * (⟪cB x (pr N), cB y (pr N)⟫_ℂ).re
        = ∑ x, ∑ y, ∑ N ∈ range (Fintype.card Λ + 1), M.t x y * (⟪cB x (pr N), cB y (pr N)⟫_ℂ).re := by
      rw [sum_comm]; exact sum_congr rfl fun x _ => sum_comm
    rw [sum_neg_distrib, sw]
    congr 1
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have rs : ∀ g : ℕ → ℂ, ∑ N ∈ range (Fintype.card Λ + 1), (g N).re = (∑ N ∈ range (Fintype.card Λ + 1), g N).re := fun g => (Complex.re_sum _ _).symm
    rw [← mul_sum, rs]
    congr 2
    simp only [hc_inner]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    simp only [cB_ap]
    by_cases hx : x ∈ s
    · simp [hx]
    by_cases hy : y ∈ s
    · simp [hy]
    have hc : #(insert x s) ∈ range (Fintype.card Λ + 1) := mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
    rw [sum_eq_single_of_mem _ hc]
    · rw [if_neg hx, if_neg hy, if_neg hx, if_neg hy, ap, ap, if_pos rfl, if_pos (by rw [card_insert_of_notMem hx, card_insert_of_notMem hy])]
    · intro N _ hN
      rw [if_neg hx, if_neg hy, ap, if_neg (Ne.symm hN)]; simp
  have e2 : ∑ S : Finset Λ, M.E #S * ‖h S‖ ^ 2 = ∑ N ∈ range (Fintype.card Λ + 1), M.E N * ‖pr N‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    have hc : #s ∈ range (Fintype.card Λ + 1) := mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
    rw [sum_eq_single_of_mem _ hc]
    · rw [ap, if_pos rfl]
    · intro N _ hN
      rw [ap, if_neg (Ne.symm hN)]; simp
  rw [e1, e2]
  refine sum_le_sum fun N hN => M.E_le (Nat.lt_succ_iff.mp (mem_range.mp hN)) _ fun s hs => ?_
  rw [ap, if_neg hs]

/-- The complement, as a permutation of the configurations. -/
def cpl : Equiv.Perm (Finset Λ) := ⟨compl, compl, compl_compl, compl_compl⟩
theorem cpl_ap (S : Finset Λ) : cpl S = Sᶜ := rfl

/-- Occupied and empty sites exchanged. -/
noncomputable def co (f : Hc Λ) : Hc Λ := WithLp.toLp 2 fun s => f sᶜ
theorem co_ap (f : Hc Λ) (s : Finset Λ) : co f s = f sᶜ := rfl
theorem co_co (f : Hc Λ) : co (co f) = f := hc_ext fun s => by rw [co_ap, co_ap, compl_compl]
theorem co_inner (f g : Hc Λ) : ⟪co f, co g⟫_ℂ = ⟪f, g⟫_ℂ := by
  rw [hc_inner, hc_inner]
  exact Equiv.sum_comp cpl fun s => conj (f s) * g s
theorem co_norm (f : Hc Λ) : ‖co f‖ = ‖f‖ := by
  have h := co_inner f f
  rw [hc_self, hc_self] at h
  have h2 : ‖co f‖ ^ 2 = ‖f‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2
theorem cB_co (x : Λ) (f : Hc Λ) : cB x (co f) = co (dB x f) := hc_ext fun s => by
  rw [cB_ap, co_ap, co_ap, dB_ap]
  by_cases h : x ∈ s
  · rw [if_pos h, if_neg (by simpa using h)]
  · rw [if_neg h, if_pos (by simpa using h), compl_insert]
theorem co_en (f : Hc Λ) : en M.H (co f) = en M.H f := by
  rw [en_HB, en_HB, sum_comm]
  congr 1
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases h : x = y
  · rw [h, M.diag]; ring
  · rw [cB_co, cB_co, co_inner, inner_cd (Ne.symm h), M.symm x y]
theorem co_mem {N : ℕ} (hN : N ≤ Fintype.card Λ) {f : Hc Λ} (hf : f ∈ hs Λ N) : co f ∈ hs Λ (Fintype.card Λ - N) := fun s h => by
  refine hf _ fun h2 => h ?_
  rw [card_compl] at h2
  have := card_le_univ s
  omega

theorem gs_of {N : ℕ} (hN : N ≤ Fintype.card Λ) {f : Hc Λ} (h1 : f ∈ hs Λ N) (h2 : ‖f‖ = 1) (h3 : ∀ s, (f s).im = 0 ∧ 0 ≤ (f s).re)
    (h4 : en M.H f ≤ M.E N) : M.GS N f where
  mem := h1
  norm := h2
  eig := (M.inv N).eig_of_min (M.E_le hN) h1 (by rw [h2]; simpa using h4)
  nonneg := h3

theorem gs_co [Nonempty Λ] {N : ℕ} (hN : N ≤ Fintype.card Λ) {f : Hc Λ} (h : M.GS N f) : M.GS (Fintype.card Λ - N) (co f) := by
  refine gs_of M (Nat.sub_le _ _) (co_mem hN h.mem) (by rw [co_norm, h.norm]) (fun s => h.nonneg _) ?_
  obtain ⟨g, -, -, -, -, hg, -⟩ := M.limit (N := Fintype.card Λ - N) (Nat.sub_le _ _)
  have h1 := co_mem (Nat.sub_le _ _) hg.mem
  rw [Nat.sub_sub_self hN] at h1
  have h2 := M.E_le hN _ h1
  rw [co_norm, hg.norm, co_en, en_eig hg.eig, hg.norm] at h2
  rw [co_en, en_eig h.eig, h.norm]
  linarith
end General

variable {L : ℕ} [NeZero L] {hL : 3 ≤ L}

theorem E_low {N : ℕ} (hN : N ≤ Fintype.card (Tor 3 L)) :
    -(6 * (N : ℝ)) ≤ (xy hL).E N ∧ -(6 * ((Fintype.card (Tor 3 L) : ℝ) - N)) ≤ (xy hL).E N ∧ (xy hL).E N ≤ 0 := by
  haveI : Nonempty (Tor 3 L) := ⟨0⟩
  obtain ⟨ψ, -, -, -, -, h, -⟩ := (xy hL).limit hN
  have hV := Vol_pos (d := 3) (L := L)
  have g0 := G_nonneg hN h
  have d0 := dens hN h 0
  have d1 := dens hN h (ev 0)
  have e0 := norm_cd 0 ψ
  have e1 := norm_cd (ev 0) ψ
  have g1 : Gb ψ ≤ N / Vol 3 L := (re_inner_le_half _ _).trans (by rw [d0, d1]; linarith)
  have g2 : Gb ψ ≤ 1 - N / Vol 3 L := by
    rw [Gb, inner_cd (Ne.symm (ev_ne hL 0))]
    refine (re_inner_le_half _ _).trans ?_
    rw [h.norm] at e0 e1
    linarith
  have g3 : Vol 3 L * Gb ψ ≤ N := by rwa [le_div_iff₀ hV, mul_comm] at g1
  have g4 : Vol 3 L * Gb ψ ≤ Vol 3 L - N := by
    have := mul_le_mul_of_nonneg_left g2 hV.le
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ hV.ne'] at this
  rw [E_bond hN h]
  refine ⟨by linarith, ?_, by have := mul_nonneg hV.le g0; linarith⟩
  change _ ≤ _; rw [show (Fintype.card (Tor 3 L) : ℝ) = Vol 3 L from rfl]; linarith

theorem slope_lo : ∀ N : ℕ, N + 1 ≤ Fintype.card (Tor 3 L) → -6 ≤ (xy hL).E (N + 1) - (xy hL).E N
  | 0, h => by
    have h1 := (E_low (hL := hL) h).1
    have h2 := (E_low (hL := hL) (Nat.zero_le _)).2.2
    push_cast at h1; linarith
  | N + 1, h => by
    haveI : Nonempty (Tor 3 L) := ⟨0⟩
    have h1 := slope_lo N (by omega)
    have h2 := (xy hL).convex (N := N + 1) (by omega) h
    rw [Nat.add_sub_cancel] at h2
    linarith

theorem slope_hi : ∀ k N : ℕ, N + 1 + k = Fintype.card (Tor 3 L) → (xy hL).E (N + 1) - (xy hL).E N ≤ 6
  | 0, N, h => by
    have h1 := (E_low (hL := hL) (N := N) (by omega)).2.1
    have h2 := (E_low (hL := hL) (N := N + 1) (by omega)).2.2
    have h3 : (Fintype.card (Tor 3 L) : ℝ) = N + 1 := by rw [← h]; push_cast; ring
    rw [h3] at h1; linarith
  | k + 1, N, h => by
    haveI : Nonempty (Tor 3 L) := ⟨0⟩
    have h1 := slope_hi k (N + 1) (by omega)
    have h2 := (xy hL).convex (N := N + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at h2
    linarith

theorem lip_add (N : ℕ) : ∀ k : ℕ, N + k ≤ Fintype.card (Tor 3 L) → |(xy hL).E (N + k) - (xy hL).E N| ≤ 6 * k
  | 0, _ => by simp
  | k + 1, h => by
    have h1 := lip_add N k (by omega)
    have h2 := slope_lo (hL := hL) (N + k) (by omega)
    have h3 := slope_hi (hL := hL) (Fintype.card (Tor 3 L) - (N + k + 1)) (N + k) (by omega)
    rw [abs_le] at h1 ⊢
    rw [← add_assoc]; push_cast
    constructor <;> linarith [h1.1, h1.2]

/-- The energy changes by at most `6` for each boson. -/
theorem lip {N M : ℕ} (hN : N ≤ Fintype.card (Tor 3 L)) (hM : M ≤ Fintype.card (Tor 3 L)) :
    (xy hL).E N - 6 * |(N : ℝ) - M| ≤ (xy hL).E M := by
  rcases le_total N M with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 := (abs_le.mp (lip_add (hL := hL) N k hM)).1
    rw [show (N : ℝ) - (N + k : ℕ) = -(k : ℝ) by push_cast; ring, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
    linarith
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 := (abs_le.mp (lip_add (hL := hL) M k hN)).2
    rw [show ((M + k : ℕ) : ℝ) - M = (k : ℝ) by push_cast; ring, abs_of_nonneg (Nat.cast_nonneg k)]
    linarith

theorem isGround_of_gs {N : ℕ} (hN : N ≤ Fintype.card (Tor 3 L)) {f : Hc (Tor 3 L)} (h : (xy hL).GS N f) :
    HardCore.IsGround N (fun s => f s) where
  has s hs := by_contra fun h0 => hs (h.mem s h0)
  norm := by
    rw [HardCore.ip_vec]; show ⟪f, f⟫_ℂ = 1
    rw [hc_self, h.norm]; norm_num
  least g hg hn := by
    rw [HardCore.ip_vec, HardCore.ip_vec, HardCore.ham_vec hL, HardCore.ham_vec hL]
    show en (xy hL).H f ≤ en (xy hL).H (HardCore.vec g)
    have h1 := (xy hL).E_le hN (HardCore.vec g) fun s hs => by_contra fun h0 => hs (hg s h0)
    rw [HardCore.ip_vec, hc_self] at hn
    have h2 : ‖HardCore.vec g‖ ^ 2 = 1 := by exact_mod_cast hn
    rw [en_eig h.eig, h.norm]
    rw [h2] at h1; linarith

/-- The input, in the form in which it is used. -/
theorem condensate {δ : ℝ} (hδ : 0 < δ) : ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L] (hL : 3 ≤ L), L₀ ≤ L → ∀ N : ℕ, N ≤ Fintype.card (Tor 3 L) →
    δ ≤ N / Vol 3 L * (1 - N / Vol 3 L) → ∀ f, (xy hL).GS N f →
    δ / 100 ≤ (∑ x, ∑ y, ⟪cB x f, cB y f⟫_ℂ).re / Vol 3 L ^ 2 := by
  obtain ⟨L₀, h⟩ := HardCore.everyDensity δ hδ
  refine ⟨L₀, fun L _ hL hL₀ N hN hd f hf => ?_⟩
  rw [Vol_eq] at hd ⊢
  have h1 := h L hL₀ N hd _ (isGround_of_gs hN hf)
  have h2 : HardCore.cond (fun s => f s) = (∑ x, ∑ y, ⟪cB x f, cB y f⟫_ℂ).re / ((L : ℝ) ^ 3) ^ 2 := by
    rw [HardCore.cond]
    congr 2
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [HardCore.ip_vec, HardCore.hop_vec, ← hadj']; rfl
  rw [← h2]
  refine le_trans ?_ h1
  linarith

end Doped
