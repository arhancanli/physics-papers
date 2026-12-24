/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Repulsion.Decay
import Repulsion.DataChecks
import Repulsion.DataSmall
import Repulsion.Data14
import Repulsion.Data15
import Repulsion.Data20
import Repulsion.Data21

/-!
# The five-site block with repulsion is an easy-plane block: `J₀ ≥ 13`, `0 ≤ an ≤ 1/4`
All numbers come from the kernel checks of `Repulsion.DataSmall`, `Repulsion.Data14` ... `Repulsion.Data21` (gap) and `Repulsion.DataChecks` (coupling, anisotropy).
-/

open Matrix Finset GD EF MeasureTheory
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace RB
open OpIneq (kf)

section near
variable {n : Type} [Fintype n] [DecidableEq n]
/-- **A trial vector with small residual is near the state of least energy.** -/
theorem near {K : Matrix n n ℂ} (hK : Kᴴ = K) {E₀ μ Et r ε G c : ℝ} {f w : n → ℂ} (u : star f ⬝ᵥ f = 1) (k : K *ᵥ f = (E₀ : ℂ) • f) (hc : star f ⬝ᵥ w = (c : ℂ)) (c0 : 0 < c)
    (gap : μ * (star (w - (c : ℂ) • f) ⬝ᵥ (w - (c : ℂ) • f)).re ≤ (star (w - (c : ℂ) • f) ⬝ᵥ (K *ᵥ (w - (c : ℂ) • f))).re)
    (hr : nm (K *ᵥ w - (Et : ℂ) • w) ≤ r) (hε : |nm w ^ 2 - 1| ≤ ε) (G0 : 0 < G) (hG : Et + G ≤ μ) :
    nm (f - w) ≤ ε + (r / G) ^ 2 + r / G ∧ |E₀ - Et| * c ≤ r ∧ 1 - ε - (r / G) ^ 2 ≤ c ^ 2 := by
  obtain ⟨z, hz⟩ : ∃ z, z = w - (c : ℂ) • f := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = K *ᵥ w - (Et : ℂ) • w := ⟨_, rfl⟩
  rw [← hz] at gap; rw [← hv] at hr
  have fz : star f ⬝ᵥ z = 0 := by rw [hz, dotProduct_sub, hc, dotProduct_smul, u]; simp
  have zf : star z ⬝ᵥ f = 0 := by rw [star_dotProduct, fz, star_zero]
  have r0 : 0 ≤ r := (nm_nonneg v).trans hr
  have w1 : w = z + (c : ℂ) • f := by rw [hz]; abel
  have e1 : star z ⬝ᵥ (K *ᵥ z) = star z ⬝ᵥ v + (Et : ℂ) * (star z ⬝ᵥ z) := by
    have h1 : K *ᵥ z = v + (Et : ℂ) • z + ((Et * c - c * E₀ : ℝ) : ℂ) • f := by
      rw [hz, mulVec_sub, mulVec_smul, k, hv]; push_cast; module
    rw [h1, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, zf]; simp
  have e2 := (abs_le.1 (nm_cs_re z v)).2
  have zn := nm_nonneg z
  have e3 : nm z ≤ r / G := by
    rw [le_div_iff₀ G0]
    rw [e1, Complex.add_re, Complex.re_ofReal_mul, ← nm_sq] at gap
    have h2 := mul_le_mul_of_nonneg_left hr zn
    have h3 := mul_le_mul_of_nonneg_right hG (sq_nonneg (nm z))
    by_contra h; push Not at h
    have h4 : 0 < nm z := lt_of_le_of_ne zn fun e => by rw [← e, zero_mul] at h; linarith
    nlinarith [mul_lt_mul_of_pos_left h h4]
  have e4 : nm w ^ 2 = nm z ^ 2 + c ^ 2 := by
    have h1 : star w ⬝ᵥ w = star z ⬝ᵥ z + ((c * c : ℝ) : ℂ) := by
      rw [w1, star_add, star_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, zf, fz, u, RCLike.star_def, Complex.conj_ofReal]
      simp only [smul_zero, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]; push_cast; ring
    rw [nm_sq, nm_sq, h1, Complex.add_re, Complex.ofReal_re]; ring
  have e5 : nm z ^ 2 ≤ (r / G) ^ 2 := pow_le_pow_left₀ zn e3 2
  obtain ⟨a1, a2⟩ := abs_le.1 hε
  have e6 : |1 - c| ≤ ε + (r / G) ^ 2 := by
    have h1 : (1 - c) * (1 + c) = 1 - c ^ 2 := by ring
    rw [abs_le]
    have := sq_nonneg (nm z)
    constructor
    · by_contra h; push Not at h; nlinarith
    · by_contra h; push Not at h; nlinarith [sq_nonneg (r / G)]
  refine ⟨?_, ?_, by linarith⟩
  · have h1 : f - w = ((1 - c : ℝ) : ℂ) • f - z := by rw [hz]; push_cast; module
    have h2 : nm f = 1 := by have := nm_sq f; rw [u, Complex.one_re] at this; nlinarith [nm_nonneg f]
    rw [h1]
    refine (nm_sub _ _).trans ?_
    rw [nm_smul, h2, mul_one, Complex.norm_real, Real.norm_eq_abs]; linarith
  · have h1 : star f ⬝ᵥ v = (((E₀ - Et) * c : ℝ) : ℂ) := by
      rw [hv, dotProduct_sub, dot_H, hK, k, star_smul, smul_dotProduct, dotProduct_smul, hc, RCLike.star_def, Complex.conj_ofReal]; simp only [smul_eq_mul]; push_cast; ring
    have h2 : nm f = 1 := by have := nm_sq f; rw [u, Complex.one_re] at this; nlinarith [nm_nonneg f]
    have h3 := nm_cs f v
    rw [h1, h2, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos c0] at h3; exact h3.trans hr
/-- The gap as an inequality between matrices. -/
theorem gap_op {K : Matrix n n ℂ} (hK : Kᴴ = K) {E₀ μ g : ℝ} {f₁ f₂ : n → ℂ} (u₁ : star f₁ ⬝ᵥ f₁ = 1) (u₂ : star f₂ ⬝ᵥ f₂ = 1) (o₁ : star f₁ ⬝ᵥ f₂ = 0) (k₁ : K *ᵥ f₁ = (E₀ : ℂ) • f₁) (k₂ : K *ᵥ f₂ = (E₀ : ℂ) • f₂)
    (gap : ∀ χ, star f₁ ⬝ᵥ χ = 0 → star f₂ ⬝ᵥ χ = 0 → μ * (star χ ⬝ᵥ χ).re ≤ (star χ ⬝ᵥ (K *ᵥ χ)).re) (hg : g ≤ μ - E₀) : (g : ℂ) • (1 - (kb f₁ f₁ + kb f₂ f₂)) ≤ K - (E₀ : ℂ) • 1 := by
  have o₂ : star f₂ ⬝ᵥ f₁ = 0 := by rw [star_dotProduct, o₁, star_zero]
  obtain ⟨M, hM⟩ : ∃ M, M = K - (E₀ : ℂ) • 1 - (g : ℂ) • (1 - (kb f₁ f₁ + kb f₂ f₂)) := ⟨_, rfl⟩
  have MH : Mᴴ = M := by
    rw [hM]; simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_add, conjTranspose_one, kb_H, hK, RCLike.star_def, Complex.conj_ofReal]
  have act : ∀ x, M *ᵥ x = K *ᵥ x - (E₀ : ℂ) • x - (g : ℂ) • (x - ((star f₁ ⬝ᵥ x) • f₁ + (star f₂ ⬝ᵥ x) • f₂)) := fun x => by
    rw [hM, sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, sub_mulVec, add_mulVec, kb_vec, kb_vec, one_mulVec]
  have m1 : M *ᵥ f₁ = 0 := by rw [act, k₁, u₁, o₂]; simp
  have m2 : M *ᵥ f₂ = 0 := by rw [act, k₂, u₂, o₁]; simp
  refine Matrix.le_iff.2 ?_
  rw [← hM]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg MH fun x => ?_
  obtain ⟨χ, hχ⟩ : ∃ χ, χ = x - (star f₁ ⬝ᵥ x) • f₁ - (star f₂ ⬝ᵥ x) • f₂ := ⟨_, rfl⟩
  have c1 : star f₁ ⬝ᵥ χ = 0 := by rw [hχ, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, u₁, o₁]; simp
  have c2 : star f₂ ⬝ᵥ χ = 0 := by rw [hχ, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, u₂, o₂]; simp
  have hx : x = χ + (star f₁ ⬝ᵥ x) • f₁ + (star f₂ ⬝ᵥ x) • f₂ := by rw [hχ]; abel
  have e1 : M *ᵥ x = M *ᵥ χ := by nth_rewrite 1 [hx]; rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, m1, m2]; simp
  have e2 : star x ⬝ᵥ (M *ᵥ x) = star χ ⬝ᵥ (M *ᵥ χ) := by rw [e1, dot_H, MH, e1, ← MH, ← dot_H, MH]
  have e3 : (star χ ⬝ᵥ (M *ᵥ χ)).re = (star χ ⬝ᵥ (K *ᵥ χ)).re - (E₀ + g) * (star χ ⬝ᵥ χ).re := by
    rw [act, c1, c2]; simp only [zero_smul, add_zero, sub_zero, dotProduct_sub, dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul]; ring
  have e4 : (star χ ⬝ᵥ (M *ᵥ χ)).im = 0 := by
    have h1 : star (star χ ⬝ᵥ (M *ᵥ χ)) = star χ ⬝ᵥ (M *ᵥ χ) := by rw [← star_dotProduct, dot_H, MH]
    exact Complex.conj_eq_iff_im.1 h1
  rw [e2, Complex.le_def]
  refine ⟨?_, by rw [e4]; rfl⟩
  rw [e3, Complex.zero_re]
  have h1 := gap χ c1 c2
  have h2 : 0 ≤ (star χ ⬝ᵥ χ).re := by rw [← nm_sq]; positivity
  nlinarith
end near

/-! ### Lists -/
/-- `∫₀^∞ F²` against the integer sums. -/
theorem list_int {L : List (ℤ × ℤ)} (hL : ∀ a ∈ L, 0 < a.2) (s : ℝ) {F : ℝ → ℝ} (hF : IntegrableOn (fun u => F u ^ 2) (Set.Ioi 0)) {D g : ℝ} (hg : 0 < g)
    (h : ∀ u : ℝ, 0 ≤ u → |F u - (L.map fun a => s * (a.1 : ℝ) / 2 ^ 74 * Real.exp (-((a.2 : ℝ) / 2 ^ 34 * u))).sum| ≤ D * Real.exp (-(g * u) / 2)) :
    s ^ 2 * (flS L : ℝ) / 2 ^ 114 / 2 - D ^ 2 / g ≤ ∫ u in Set.Ioi (0 : ℝ), F u ^ 2 ∧
      ∫ u in Set.Ioi (0 : ℝ), F u ^ 2 ≤ 2 * (s ^ 2 * ((flS L : ℝ) + (L.length : ℝ) * L.length) / 2 ^ 114) + 2 * (D ^ 2 / g) := by
  let c : Fin L.length → ℝ := fun i => s * (L[i.1].1 : ℝ) / 2 ^ 74
  let e : Fin L.length → ℝ := fun i => (L[i.1].2 : ℝ) / 2 ^ 34
  have hs : ∀ u : ℝ, (L.map fun a => s * (a.1 : ℝ) / 2 ^ 74 * Real.exp (-((a.2 : ℝ) / 2 ^ 34 * u))).sum = ∑ i, c i * Real.exp (-(e i * u)) := fun u =>
    (Fin.sum_univ_fun_getElem L fun a => s * (a.1 : ℝ) / 2 ^ 74 * Real.exp (-((a.2 : ℝ) / 2 ^ 34 * u))).symm
  have he : ∀ i ∈ (univ : Finset (Fin L.length)), 0 < e i := fun i _ => div_pos (by exact_mod_cast hL _ (List.getElem_mem i.2)) (by positivity)
  have hI : Iq univ c e = s ^ 2 * (L.map fun a => (L.map fun b => (a.1 : ℝ) * b.1 / (a.2 + b.2)).sum).sum / 2 ^ 114 := by
    unfold Iq
    rw [← Fin.sum_univ_fun_getElem L fun a => (L.map fun b => (a.1 : ℝ) * b.1 / (a.2 + b.2)).sum, mul_sum, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_fun_getElem L fun b => (L[i.1].1 : ℝ) * b.1 / (L[i.1].2 + b.2), mul_sum, sum_div]
    refine sum_congr rfl fun j _ => ?_
    have h1 := he i (mem_univ _); have h2 := he j (mem_univ _)
    have h3 : (0 : ℝ) < L[i.1].2 := by exact_mod_cast hL _ (List.getElem_mem i.2)
    have h4 : (0 : ℝ) < L[j.1].2 := by exact_mod_cast hL _ (List.getElem_mem j.2)
    show s * (L[i.1].1 : ℝ) / 2 ^ 74 * (s * (L[j.1].1 : ℝ) / 2 ^ 74) / ((L[i.1].2 : ℝ) / 2 ^ 34 + (L[j.1].2 : ℝ) / 2 ^ 34) = _
    rw [← add_div]; field_simp
  obtain ⟨f1, f2⟩ := flS_low hL
  have h' : ∀ u : ℝ, 0 ≤ u → |F u - ∑ i, c i * Real.exp (-(e i * u))| ≤ D * Real.exp (-(g * u) / 2) := fun u hu => by rw [← hs]; exact h u hu
  have a1 := int_low univ c e hF he hg h'
  have a2 := int_up univ c e hF he hg h'
  rw [hI] at a1 a2
  have g1 : s ^ 2 * (flS L : ℝ) / 2 ^ 114 ≤ s ^ 2 * (L.map fun a => (L.map fun b => (a.1 : ℝ) * b.1 / (a.2 + b.2)).sum).sum / 2 ^ 114 := by gcongr
  have g2 : s ^ 2 * (L.map fun a => (L.map fun b => (a.1 : ℝ) * b.1 / (a.2 + b.2)).sum).sum / 2 ^ 114 ≤ s ^ 2 * ((flS L : ℝ) + (L.length : ℝ) * L.length) / 2 ^ 114 := by gcongr
  exact ⟨by linarith, by linarith⟩

/-! ### The trial vectors -/
/-- `2^-d` times an integer vector. -/
def sv (d : ℕ) (f : ℕ → ℤ) : Finset Orb5 → ℂ := (((2 ^ d : ℝ)⁻¹ : ℝ) : ℂ) • Vi f
def Et : ℝ := (EN : ℝ) / 2 ^ 34
theorem sv_real (d : ℕ) (f : ℕ → ℤ) (S : Finset Orb5) : conj (sv d f S) = sv d f S := by
  unfold sv; rw [Pi.smul_apply, smul_eq_mul, map_mul, Vi_real, Complex.conj_ofReal]
theorem sv_dot (d d' : ℕ) (f g : ℕ → ℤ) : star (sv d f) ⬝ᵥ sv d' g = (((∑ i ∈ range 1024, f i * g i : ℤ) : ℝ) / (2 ^ d * 2 ^ d') : ℝ) := by
  unfold sv; rw [star_smul, smul_dotProduct, dotProduct_smul, dot_Vi, RCLike.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul]; push_cast; field_simp
theorem sv_nm {d : ℕ} {f : ℕ → ℤ} {k : ℕ} {cs : List ℕ} (hc : codesOK k cs = true) (hf : ∀ i < 1024, ky i ≠ k → f i = 0) : nm (sv d f) ^ 2 = ((cs.map fun i => sq1 (f i)).sum : ℤ) / (2 ^ d * 2 ^ d) := by
  rw [nm_sq, sv_dot, Complex.ofReal_re, sum_cs hc fun i hi hk => by rw [hf i hi hk]; rfl]; simp only [sq1_eq]
theorem sv_res (d : ℕ) (f : ℕ → ℤ) (e : ℤ) : (kk (kf blockV) : Mat Orb5) *ᵥ sv d f - (((e : ℝ) / 2 ^ 34 : ℝ) : ℂ) • sv d f = sv (d + 34) fun i => 2 ^ 34 * KfZ f i - e * f i := by
  unfold sv; rw [mulVec_smul, K_Vi]
  have h := Vi_lin (univ : Finset (Fin 1)) (2 ^ 34) (KfZ f) (fun _ => -e) (fun _ => f)
  have h2 : (fun i => 2 ^ 34 * KfZ f i - e * f i) = fun i => 2 ^ 34 * KfZ f i + ∑ _j : Fin 1, -e * f i := by funext i; simp; ring
  rw [h2, h]; simp only [univ_unique, sum_singleton]
  funext S; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; rw [pow_add]; field_simp; ring
theorem w_facts {RT W k : ℕ} {cs : List ℕ} (hs : supOK RT k = true) (hc : codesOK k cs = true) (h : wOK RT W cs = true) :
    nm (kk (kf blockV) *ᵥ sv 40 (vk RT W) - (Et : ℂ) • sv 40 (vk RT W)) ≤ (2 ^ 31)⁻¹ ∧ |nm (sv 40 (vk RT W)) ^ 2 - 1| ≤ (2 ^ 36)⁻¹ := by
  unfold wOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have s0 := vk_sup hs W
  constructor
  · have h4 : nm (kk (kf blockV) *ᵥ sv 40 (vk RT W) - (Et : ℂ) • sv 40 (vk RT W)) ^ 2 ≤ ((2 ^ 31 : ℝ)⁻¹) ^ 2 := by
      unfold Et; rw [sv_res, sv_nm hc fun i hi hk => by rw [KfZ_sup s0 i hi hk, s0 i hi hk]; ring, div_le_iff₀ (by positivity)]
      have : (((cs.map fun i => sq1 (2 ^ 34 * KfZ (vk RT W) i - EN * vk RT W i)).sum : ℤ) : ℝ) ≤ 2 ^ 86 := by exact_mod_cast h1
      refine this.trans (le_of_eq ?_); norm_num
    exact (abs_le_of_sq_le_sq' h4 (by positivity)).2
  · rw [sv_nm hc s0]
    have a2 : (2 : ℝ) ^ 80 - 2 ^ 44 ≤ (((cs.map fun i => sq1 (vk RT W i)).sum : ℤ) : ℝ) := by exact_mod_cast h2
    have a3 : (((cs.map fun i => sq1 (vk RT W i)).sum : ℤ) : ℝ) ≤ 2 ^ 80 + 2 ^ 44 := by exact_mod_cast h3
    rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> norm_num at a2 a3 ⊢ <;> linarith
theorem b_facts {RT k : ℕ} {cs : List ℕ} (hs : supOK RT k = true) (hc : codesOK k cs = true) {L : List (ℕ × ℤ)} (h : bOK RT cs L = true) {q : ℕ × ℤ} (hq : q ∈ L) :
    nm (kk (kf blockV) *ᵥ sv 34 (vk RT q.1) - ((Et + (q.2 : ℝ) / 2 ^ 34 : ℝ) : ℂ) • sv 34 (vk RT q.1)) ≤ (2 ^ 24)⁻¹ ∧ nm (sv 34 (vk RT q.1)) ≤ 2 ^ 5 ∧ (39 / 500 : ℝ) ≤ (q.2 : ℝ) / 2 ^ 34 := by
  have h := List.all_eq_true.1 h q hq
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have s0 := vk_sup hs q.1
  refine ⟨?_, ?_, ?_⟩
  · have h4 : nm (kk (kf blockV) *ᵥ sv 34 (vk RT q.1) - ((Et + (q.2 : ℝ) / 2 ^ 34 : ℝ) : ℂ) • sv 34 (vk RT q.1)) ^ 2 ≤ ((2 ^ 24 : ℝ)⁻¹) ^ 2 := by
      have e1 : Et + (q.2 : ℝ) / 2 ^ 34 = ((EN + q.2 : ℤ) : ℝ) / 2 ^ 34 := by unfold Et; push_cast; ring
      rw [e1, sv_res, sv_nm hc fun i hi hk => by rw [KfZ_sup s0 i hi hk, s0 i hi hk]; ring, div_le_iff₀ (by positivity)]
      have : (((cs.map fun i => sq1 (2 ^ 34 * KfZ (vk RT q.1) i - (EN + q.2) * vk RT q.1 i)).sum : ℤ) : ℝ) ≤ 2 ^ 88 := by exact_mod_cast h1
      refine this.trans (le_of_eq ?_); norm_num
    exact (abs_le_of_sq_le_sq' h4 (by positivity)).2
  · have h4 : nm (sv 34 (vk RT q.1)) ^ 2 ≤ ((2 : ℝ) ^ 5) ^ 2 := by
      rw [sv_nm hc s0, div_le_iff₀ (by positivity)]
      have : (((cs.map fun i => sq1 (vk RT q.1 i)).sum : ℤ) : ℝ) ≤ 2 ^ 78 := by exact_mod_cast h2
      refine this.trans (le_of_eq ?_); norm_num
    exact (abs_le_of_sq_le_sq' h4 (by positivity)).2
  · have : (1357209665 : ℝ) ≤ q.2 := by exact_mod_cast h3
    rw [le_div_iff₀ (by positivity)]; norm_num; linarith
end RB
