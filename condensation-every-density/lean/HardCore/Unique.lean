/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import HardCore.Limit

/-!
# The ground state of hard-core bosons is unique, positive and symmetric

A nonnegative eigenvector that vanishes on one configuration vanishes on all configurations reached by one hop, hence, the graph being connected, on
all configurations with the same number of bosons (`HB.zero_all`). Consequences: the ground state is unique up to a phase (`HB.gs_phase`) and
invariant under the symmetries of the hopping (`HB.gs_sym`).
-/

namespace BoseHubbard
open Finset
open scoped ComplexConjugate InnerProductSpace

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (M : HB Λ)

section zero
variable {f : Hc Λ} {e : ℝ} (h0 : ∀ s, (f s).im = 0 ∧ 0 ≤ (f s).re) (hE : M.H f = (e : ℂ) • f)
include h0 hE

theorem HB.zero_hop {s : Finset Λ} (hs : f s = 0) {x y : Λ} (hx : x ∈ s) (hy : y ∉ s) (ht : 0 < M.t x y) :
    f (insert y (s.erase x)) = 0 := by
  have h1 : (∑ a, ∑ b, (M.t a b : ℂ) • dB a (cB b f)) s = 0 := by
    have := congrArg (fun g : Hc Λ => g s) hE
    simp only [M.H_ap, PiLp.neg_apply, PiLp.smul_apply, hs, smul_zero, neg_eq_zero] at this
    exact this
  have h2 : ∀ a b, ((M.t a b : ℂ) • dB a (cB b f)) s = ((M.t a b * if a ∈ s then (if b ∈ s.erase a then 0 else (f (insert b (s.erase a))).re) else 0 : ℝ) : ℂ) := by
    intro a b
    rw [PiLp.smul_apply, dB_ap, cB_ap, smul_eq_mul]
    have h3 : ∀ s', f s' = ((f s').re : ℂ) := fun s' => Complex.ext (by simp) (by simp [(h0 s').1])
    push_cast
    split_ifs
    · simp
    · rw [← h3]
    · simp
  simp only [WithLp.ofLp_sum, Finset.sum_apply, h2] at h1
  have h4 : ∀ a b, 0 ≤ (M.t a b * if a ∈ s then (if b ∈ s.erase a then 0 else (f (insert b (s.erase a))).re) else 0 : ℝ) := fun a b => by
    refine mul_nonneg (M.nonneg a b) ?_
    split_ifs
    · exact le_rfl
    · exact (h0 _).2
    · exact le_rfl
  have h5 : (∑ a, ∑ b, (M.t a b * if a ∈ s then (if b ∈ s.erase a then 0 else (f (insert b (s.erase a))).re) else 0 : ℝ)) = 0 := by
    exact_mod_cast h1
  have h6 := (sum_eq_zero_iff_of_nonneg fun a _ => sum_nonneg fun b _ => h4 a b).mp h5 x (mem_univ x)
  have h7 := (sum_eq_zero_iff_of_nonneg fun b _ => h4 x b).mp h6 y (mem_univ y)
  rw [if_pos hx, if_neg fun h => hy (mem_of_mem_erase h)] at h7
  have h8 := (mul_eq_zero.mp h7).resolve_left ht.ne'
  exact Complex.ext h8 (h0 _).1

theorem HB.zero_swap (x y : Λ) : ∀ s, f s = 0 → f (s.image (Equiv.swap x y)) = 0 := by
  have h1 : ∀ a b, 0 < M.t a b → ∀ s, f s = 0 → a ∈ s → b ∉ s → f (s.image (Equiv.swap a b)) = 0 := fun a b hab s hs ha hb => by
    have : s.image (Equiv.swap a b) = insert b (s.erase a) := by
      ext z; simp only [mem_image, mem_insert, mem_erase]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rcases eq_or_ne w a with rfl | hwa
        · left; simp
        · right; rw [Equiv.swap_apply_of_ne_of_ne hwa fun h : w = b => hb (h ▸ hw)]; exact ⟨hwa, hw⟩
      · rintro (rfl | ⟨hz, hz'⟩)
        · exact ⟨a, ha, by simp⟩
        · exact ⟨z, hz', Equiv.swap_apply_of_ne_of_ne hz fun h => hb (h ▸ hz')⟩
    rw [this]; exact M.zero_hop h0 hE hs ha hb hab
  have h2 : ∀ a b, 0 < M.t a b → ∀ s, f s = 0 → f (s.image (Equiv.swap a b)) = 0 := fun a b hab s hs => by
    by_cases ha : a ∈ s
    · by_cases hb : b ∈ s
      · have : s.image (Equiv.swap a b) = s := by
          refine eq_of_subset_of_card_le (fun z hz => ?_) (by rw [card_image_of_injective _ (Equiv.injective _)])
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
          rw [Equiv.swap_apply_def]; split_ifs <;> assumption
        rwa [this]
      · exact h1 a b hab s hs ha hb
    · by_cases hb : b ∈ s
      · rw [Equiv.swap_comm]; exact h1 b a (by rwa [M.symm]) s hs hb ha
      · have : s.image (Equiv.swap a b) = s := by
          refine (image_congr fun w hw => ?_).trans image_id
          have hw' : w ∈ s := hw
          exact Equiv.swap_apply_of_ne_of_ne (fun h => ha (by rwa [← h])) fun h => hb (by rwa [← h])
        rwa [this]
  have h3 : ∀ a b, Relation.ReflTransGen (fun a b => 0 < M.t a b) a b → ∀ s, f s = 0 → f (s.image (Equiv.swap a b)) = 0 := by
    intro a b hab
    induction hab with
    | refl => intro s hs; simpa using hs
    | @tail b c _ hbc ih =>
      intro s hs
      rcases eq_or_ne a c with rfl | hac
      · simpa using hs
      rcases eq_or_ne a b with rfl | hb
      · exact h2 _ _ hbc s hs
      · have h4 := h2 b c hbc _ (ih _ (h2 b c hbc s hs))
        rw [image_image, image_image] at h4
        have h5 : (Equiv.swap b c ∘ Equiv.swap a b) ∘ Equiv.swap b c = Equiv.swap a c := by
          have h6 : b ≠ c := fun h => by subst h; rw [M.diag] at hbc; exact lt_irrefl _ hbc
          funext z
          simp only [Function.comp, Equiv.swap_apply_def]
          split_ifs <;> simp_all
        rwa [h5] at h4
  exact h3 x y (M.conn x y)

/-- One zero makes all amplitudes with the same number of bosons zero. -/
theorem HB.zero_all {s s' : Finset Λ} (hs : f s = 0) (hc : #s = #s') : f s' = 0 := by
  have h1 : ∀ σ : Equiv.Perm Λ, ∀ s, f s = 0 → f (s.image σ) = 0 := fun σ => by
    induction σ using Equiv.Perm.swap_induction_on with
    | one => intro s hs; simpa using hs
    | swap_mul g x y _ ih =>
      intro s hs
      have := M.zero_swap h0 hE x y _ (ih s hs)
      rwa [image_image] at this
  let e : {x // x ∈ s} ≃ {x // x ∈ s'} := Finset.equivOfCardEq hc
  have h2 := h1 e.extendSubtype s hs
  have h3 : s.image e.extendSubtype = s' := by
    refine eq_of_subset_of_card_le (fun z hz => ?_) (by rw [card_image_of_injective _ (Equiv.injective _), hc])
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    exact e.extendSubtype_mem w hw
  rwa [h3] at h2
end zero

/-- The moduli of the amplitudes. -/
noncomputable def abh (f : Hc Λ) : Hc Λ := WithLp.toLp 2 fun s => (‖f s‖ : ℂ)
omit [Fintype Λ] [DecidableEq Λ] in
theorem abh_ap (f : Hc Λ) (s : Finset Λ) : abh f s = (‖f s‖ : ℂ) := rfl
omit [DecidableEq Λ] in
theorem abh_norm (f : Hc Λ) : ‖abh f‖ = ‖f‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp only [abh_ap, Complex.norm_real, norm_norm]
omit [Fintype Λ] [DecidableEq Λ] in
theorem abh_mem {N : ℕ} {f : Hc Λ} (hf : f ∈ hs Λ N) : abh f ∈ hs Λ N := fun s h => by rw [abh_ap, hf s h, norm_zero]; rfl

theorem abh_en (f : Hc Λ) : en M.H (abh f) ≤ en M.H f := by
  rw [en, en, M.H_inner, M.H_inner, Complex.neg_re, Complex.neg_re, neg_le_neg_iff, Complex.re_sum, Complex.re_sum]
  refine sum_le_sum fun x _ => ?_
  rw [Complex.re_sum, Complex.re_sum]
  refine sum_le_sum fun y _ => ?_
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  refine mul_le_mul_of_nonneg_left ?_ (M.nonneg x y)
  rw [hc_inner, hc_inner, Complex.re_sum, Complex.re_sum]
  refine sum_le_sum fun s _ => ?_
  rw [cB_ap, cB_ap, cB_ap, cB_ap]
  split_ifs
  · simp
  · simp
  · simp
  · rw [abh_ap, abh_ap, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj]

section unique
variable {N : ℕ} (hN : N ≤ Fintype.card Λ)
include hN

theorem HB.ne_zero {f : Hc Λ} (hf : f ∈ hs Λ N) (h0 : f ≠ 0) (hE : M.H f = (M.E N : ℂ) • f) {s : Finset Λ} (hs : #s = N) : f s ≠ 0 := by
  have h1 : M.H (abh f) = (M.E N : ℂ) • abh f := (M.inv N).eig_of_min (M.E_le hN) (abh_mem hf) (by
    rw [abh_norm, ← en_eig hE]; exact abh_en M f)
  intro h2
  refine h0 (hc_ext fun s' => ?_)
  by_cases h3 : #s' = N
  · have h4 := M.zero_all (f := abh f) (fun s => by rw [abh_ap]; simp) h1 (s := s) (s' := s') (by rw [abh_ap, h2]; simp) (hs.trans h3.symm)
    rw [abh_ap] at h4
    simpa using h4
  · exact hf s' h3

theorem HB.gs_unique {f g : Hc Λ} (hf : f ∈ hs Λ N) (hg : g ∈ hs Λ N) (h0 : g ≠ 0) (hE : M.H f = (M.E N : ℂ) • f)
    (hE' : M.H g = (M.E N : ℂ) • g) : ∃ r : ℂ, f = r • g := by
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset Λ)) (n := N) (by simpa using hN)
  have h1 := M.ne_zero hN hg h0 hE' hs
  refine ⟨f s / g s, ?_⟩
  by_contra h
  refine M.ne_zero hN (f := f - (f s / g s) • g) ((_root_.BoseHubbard.hs Λ N).sub_mem hf ((_root_.BoseHubbard.hs Λ N).smul_mem _ hg)) (sub_ne_zero.mpr h) ?_ hs ?_
  · rw [map_sub, map_smul, hE, hE', smul_sub, smul_comm]
  · rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h1, sub_self]

theorem HB.gs_phase {f ψ : Hc Λ} (h : M.GS N ψ) (hf : f ∈ hs Λ N) (hn : ‖f‖ = 1) (hE : M.H f = (M.E N : ℂ) • f) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ f = r • ψ := by
  obtain ⟨r, hr⟩ := M.gs_unique hN hf h.mem (norm_ne_zero_iff.mp (by rw [h.norm]; exact one_ne_zero)) hE h.eig
  refine ⟨r, ?_, hr⟩
  rw [hr, norm_smul, h.norm, mul_one] at hn; exact hn

theorem HB.gs_eq {f ψ : Hc Λ} (h : M.GS N ψ) (h' : M.GS N f) : f = ψ := by
  obtain ⟨r, hr, h1⟩ := M.gs_phase hN h h'.mem h'.norm h'.eig
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset Λ)) (n := N) (by simpa using hN)
  have h2 := M.ne_zero hN h.mem (norm_ne_zero_iff.mp (by rw [h.norm]; exact one_ne_zero)) h.eig hs
  have a := h.nonneg s
  have b := h'.nonneg s
  have a' : ψ s = ((ψ s).re : ℂ) := Complex.ext (by simp) (by simp [a.1])
  have a2 : 0 < (ψ s).re := lt_of_le_of_ne a.2 fun h3 => h2 (by rw [a', ← h3]; simp)
  rw [h1, PiLp.smul_apply, smul_eq_mul, a', Complex.re_mul_ofReal, Complex.im_mul_ofReal] at b
  have r1 : r.im = 0 := (mul_eq_zero.mp b.1).resolve_right a2.ne'
  have r2 : 0 ≤ r.re := nonneg_of_mul_nonneg_left b.2 a2
  have r3 : r = 1 := by
    have h4 : r = (r.re : ℂ) := Complex.ext (by simp) (by simp [r1])
    rw [h4, Complex.norm_real, Real.norm_of_nonneg r2] at hr
    rw [h4, hr]; simp
  rw [h1, r3, one_smul]
end unique

/-! ### Symmetries -/

/-- The action of a permutation of the sites: `(R π f) s = f (π s)`. -/
noncomputable def R (π : Equiv.Perm Λ) : Module.End ℂ (Hc Λ) where
  toFun f := WithLp.toLp 2 fun s => f (s.map π.toEmbedding)
  map_add' f g := rfl
  map_smul' c f := rfl
omit [Fintype Λ] [DecidableEq Λ] in
theorem R_ap (π : Equiv.Perm Λ) (f : Hc Λ) (s : Finset Λ) : R π f s = f (s.map π.toEmbedding) := rfl
omit [Fintype Λ] in
theorem R_c (π : Equiv.Perm Λ) (x : Λ) (f : Hc Λ) : R π (cB (π x) f) = cB x (R π f) := hc_ext fun s => by
  rw [R_ap, cB_ap, cB_ap, R_ap, map_insert]
  have : π x ∈ s.map π.toEmbedding ↔ x ∈ s := mem_map' _
  simp only [this]; rfl
omit [Fintype Λ] in
theorem R_d (π : Equiv.Perm Λ) (x : Λ) (f : Hc Λ) : R π (dB (π x) f) = dB x (R π f) := hc_ext fun s => by
  rw [R_ap, dB_ap, dB_ap, R_ap, map_erase]
  have : π x ∈ s.map π.toEmbedding ↔ x ∈ s := mem_map' _
  simp only [this]; rfl
omit [DecidableEq Λ] in
theorem R_inner (π : Equiv.Perm Λ) (f g : Hc Λ) : ⟪R π f, R π g⟫_ℂ = ⟪f, g⟫_ℂ := by
  rw [hc_inner, hc_inner]
  exact Equiv.sum_comp π.finsetCongr fun s => conj (f s) * g s
theorem R_H {π : Equiv.Perm Λ} (h : ∀ x y, M.t (π x) (π y) = M.t x y) (f : Hc Λ) : R π (M.H f) = M.H (R π f) := by
  rw [M.H_ap, M.H_ap, map_neg, map_sum, ← Equiv.sum_comp π]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [map_sum, ← Equiv.sum_comp π]
  exact sum_congr rfl fun y _ => by rw [map_smul, R_d, R_c, h]

theorem HB.gs_sym {N : ℕ} (hN : N ≤ Fintype.card Λ) {ψ : Hc Λ} (h : M.GS N ψ) {π : Equiv.Perm Λ} (hπ : ∀ x y, M.t (π x) (π y) = M.t x y) :
    R π ψ = ψ := by
  refine M.gs_eq hN h ⟨fun s hs => h.mem _ (by rwa [card_map]), ?_, ?_, fun s => h.nonneg _⟩
  · rw [@norm_eq_sqrt_re_inner ℂ, R_inner, ← @norm_eq_sqrt_re_inner ℂ, h.norm]
  · rw [← R_H M hπ, h.eig, map_smul]

/-- Expectation values are invariant under the symmetries. -/
theorem HB.sym_inv {N : ℕ} (hN : N ≤ Fintype.card Λ) {ψ : Hc Λ} (h : M.GS N ψ) {π : Equiv.Perm Λ} (hπ : ∀ x y, M.t (π x) (π y) = M.t x y)
    {X Y X' Y' : Module.End ℂ (Hc Λ)} (hX : ∀ f, R π (X' f) = X (R π f)) (hY : ∀ f, R π (Y' f) = Y (R π f)) :
    ⟪X' ψ, Y' ψ⟫_ℂ = ⟪X ψ, Y ψ⟫_ℂ := by
  rw [← R_inner π, hX, hY, M.gs_sym hN h hπ]
end BoseHubbard
