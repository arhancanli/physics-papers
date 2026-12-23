import Mathlib
import Laws.Correlation

/-!
# Four sites: between the determinant and the permanent

`⟨a*_x a*_x' a_y a_y'⟩` lies between `|γ_xy γ_x'y' - γ_xy' γ_x'y|` and `γ_xy γ_x'y' + γ_xy' γ_x'y`, `γ_xy = ⟨a*_x a_y⟩`. The operators `P*_x P*_x' M_y M_y'`
and `P*_x M*_x' M_y' P_y` have nonnegative matrix elements, so their means in `ψ ⊗ ψ` are nonnegative.
-/

namespace BoseHubbard
open Finset Sum
open scoped ComplexConjugate InnerProductSpace

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The inner product of two states with nonnegative amplitudes is real and nonnegative. -/
theorem inner_dom {ι : Type*} [Fintype ι] [DecidableEq ι] {f g : Fock ι} (hf : Dom 0 f) (hg : Dom 0 g) :
    (⟪f, g⟫_ℂ).im = 0 ∧ 0 ≤ (⟪f, g⟫_ℂ).re := by
  have r : ∀ {h : Fock ι}, Dom 0 h → ∀ m, co m h = ((co m h).re : ℂ) ∧ 0 ≤ (co m h).re := fun {h} hh m =>
    ⟨Complex.ext (by simp) (by rw [(hh m).1]; simp), (norm_nonneg _).trans (hh m).2⟩
  have e : ⟪f, g⟫_ℂ = ((∑ m ∈ sup f, (co m f).re * (co m g).re * wt m : ℝ) : ℂ) := by
    rw [inner_eq f g (s := sup f) fun m hm => notMem_sup.mp hm]
    push_cast
    refine sum_congr rfl fun m _ => ?_
    rw [← (r hg m).1]
    congr 2
    rw [(r hf m).1, Complex.conj_ofReal, Complex.ofReal_re]
  rw [e, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, sum_nonneg fun m _ => mul_nonneg (mul_nonneg (r hf m).2 (r hg m).2) (wt_pos m).le⟩

theorem dom_ab0 {ι : Type*} [DecidableEq ι] (f : Fock ι) : Dom 0 (ab f) := fun m => by rw [co_ab]; simp

/-- The mean of an operator with nonnegative elements in a state that is nonnegative up to a phase. -/
theorem mean_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Fock ι} {r : ℂ} (hr : ‖r‖ = 1) (h : ab f = r • f)
    {A : Module.End ℂ (Fock ι)} (hA : Maj A A) : (⟪f, A f⟫_ℂ).im = 0 ∧ 0 ≤ (⟪f, A f⟫_ℂ).re := by
  have h3 : ⟪ab f, A (ab f)⟫_ℂ = ⟪f, A f⟫_ℂ := by
    rw [h, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', hr]
    simp
  have h1 : Dom 0 (A (ab f)) := by simpa using hA _ _ (dom_ab0 f)
  rw [← h3]
  exact inner_dom (dom_ab0 f) h1

theorem fold_P (x : Λ) (f g : Fock Λ) : cF (inl x) (rot (tens f g)) = sq2 • (rot (tens (cF x f) g) + rot (tens f (cF x g))) := by
  have hs : (2 : ℂ) * (sq2 * sq2) = 1 := by rw [sq2_mul]; norm_num
  rw [tens_c1, tens_c2, rot_c, rot_c]
  simp only [rc, rt, Sum.elim_inl, Sum.elim_inr, Function.comp, LinearMap.smul_apply, LinearMap.add_apply]
  match_scalars <;> first | ring1 | linear_combination -hs

theorem fold_M (x : Λ) (f g : Fock Λ) :
    cF (inr x) (rot (tens f g)) = (-Complex.I * sq2) • (rot (tens (cF x f) g) - rot (tens f (cF x g))) := by
  have hs : (2 : ℂ) * (sq2 * sq2) = 1 := by rw [sq2_mul]; norm_num
  rw [tens_c1, tens_c2, rot_c, rot_c]
  simp only [rc, rt, Sum.elim_inl, Sum.elim_inr, Function.comp, LinearMap.smul_apply, LinearMap.add_apply]
  match_scalars <;> first | ring1 | linear_combination -hs + 2 * sq2 ^ 2 * Complex.I_mul_I

theorem fold_PP (a b : Λ) (f g : Fock Λ) : cF (inl a) (cF (inl b) (rot (tens f g)))
    = (1 / 2 : ℂ) • rot (tens (cF a (cF b f)) g + tens (cF b f) (cF a g) + tens (cF a f) (cF b g) + tens f (cF a (cF b g))) := by
  rw [fold_P, map_smul, map_add, fold_P, fold_P]
  simp only [map_add, ← sq2_mul]
  module

theorem fold_MM (a b : Λ) (f g : Fock Λ) : cF (inr a) (cF (inr b) (rot (tens f g)))
    = (-1 / 2 : ℂ) • rot (tens (cF a (cF b f)) g - tens (cF b f) (cF a g) - tens (cF a f) (cF b g) + tens f (cF a (cF b g))) := by
  have e : (-1 / 2 : ℂ) = (-Complex.I * sq2) * (-Complex.I * sq2) := by
    linear_combination -(Complex.I * Complex.I) * sq2_mul - (1 / 2 : ℂ) * Complex.I_mul_I
  rw [fold_M, map_smul, map_sub, fold_M, fold_M, e]
  simp only [map_add, map_sub]
  module

theorem fold_MP (a b : Λ) (f g : Fock Λ) : cF (inr a) (cF (inl b) (rot (tens f g)))
    = (-Complex.I / 2 : ℂ) • rot (tens (cF a (cF b f)) g - tens (cF b f) (cF a g) + tens (cF a f) (cF b g) - tens f (cF a (cF b g))) := by
  have e : (-Complex.I / 2 : ℂ) = sq2 * (-Complex.I * sq2) := by linear_combination Complex.I * sq2_mul
  rw [fold_P, map_smul, map_add, fold_M, fold_M, e]
  simp only [map_add, map_sub]
  module

section Means
variable {N : ℕ} {ψ : Fock Λ} (hψ : ψ ∈ particles Λ N) (h1 : ⟪ψ, ψ⟫_ℂ = 1)
include hψ

theorem means_zero : (∀ a, ⟪cF a ψ, ψ⟫_ℂ = 0 ∧ ⟪ψ, cF a ψ⟫_ℂ = 0) ∧ (∀ a b, ⟪cF a (cF b ψ), ψ⟫_ℂ = 0 ∧ ⟪ψ, cF a (cF b ψ)⟫_ℂ = 0) ∧
    ∀ a b c, ⟪cF a (cF b ψ), cF c ψ⟫_ℂ = 0 ∧ ⟪cF c ψ, cF a (cF b ψ)⟫_ℂ = 0 := by
  rw [particles_eq] at hψ
  have m1 : ∀ a, cF a ψ ∈ sec {m | ch (fun _ : Λ => (1 : ℤ)) m = N + -1} := fun a => ((sh_c a).congr (congrArg Neg.neg (ch_single _ a))).mem hψ
  have m2 : ∀ a b, cF a (cF b ψ) ∈ sec {m | ch (fun _ : Λ => (1 : ℤ)) m = N + -1 + -1} := fun a b =>
    ((sh_c a).congr (congrArg Neg.neg (ch_single _ a))).mem (m1 b)
  exact ⟨fun a => ⟨inner_sec_zero (by omega) (m1 a) hψ, inner_sec_zero (by omega) hψ (m1 a)⟩,
    fun a b => ⟨inner_sec_zero (by omega) (m2 a b) hψ, inner_sec_zero (by omega) hψ (m2 a b)⟩,
    fun a b c => ⟨inner_sec_zero (by omega) (m2 a b) (m1 c), inner_sec_zero (by omega) (m1 c) (m2 a b)⟩⟩

include h1

/-- `⟨P*_x P*_x' M_y M_y'⟩`. -/
theorem mean_up (x x' y y' : Λ) : ⟪cF (inl x') (cF (inl x) (rot (tens ψ ψ))), cF (inr y) (cF (inr y') (rot (tens ψ ψ)))⟫_ℂ
    = (1 / 2 : ℂ) * (⟪cF x ψ, cF y ψ⟫_ℂ * ⟪cF x' ψ, cF y' ψ⟫_ℂ + ⟪cF x ψ, cF y' ψ⟫_ℂ * ⟪cF x' ψ, cF y ψ⟫_ℂ
        - ⟪cF x' (cF x ψ), cF y (cF y' ψ)⟫_ℂ) := by
  obtain ⟨z1, z2, z3⟩ := means_zero hψ
  rw [fold_PP, fold_MM, inner_smul_left, inner_smul_right, rot_inner]
  simp only [inner_add_left, inner_add_right, inner_sub_right, tens_inner, h1, (z1 _).1, (z1 _).2, (z2 _ _).1, (z2 _ _).2, (z3 _ _ _).1, (z3 _ _ _).2]
  have c : conj (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
  rw [c]
  ring

/-- `⟨P*_x M*_x' M_y' P_y⟩`. -/
theorem mean_down (x x' y y' : Λ) : ⟪cF (inr x') (cF (inl x) (rot (tens ψ ψ))), cF (inr y') (cF (inl y) (rot (tens ψ ψ)))⟫_ℂ
    = (1 / 2 : ℂ) * (⟪cF x' (cF x ψ), cF y' (cF y ψ)⟫_ℂ + ⟪cF x ψ, cF y ψ⟫_ℂ * ⟪cF x' ψ, cF y' ψ⟫_ℂ
        - ⟪cF x ψ, cF y' ψ⟫_ℂ * ⟪cF x' ψ, cF y ψ⟫_ℂ) := by
  obtain ⟨z1, z2, z3⟩ := means_zero hψ
  rw [fold_MP, fold_MP, inner_smul_left, inner_smul_right, rot_inner]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, tens_inner, h1, (z1 _).1, (z1 _).2, (z2 _ _).1, (z2 _ _).2,
    (z3 _ _ _).1, (z3 _ _ _).2]
  have c : conj (-Complex.I / 2 : ℂ) = Complex.I / 2 := by rw [map_div₀, map_neg, Complex.conj_I, neg_neg, map_ofNat]
  rw [c, ← mul_assoc, show Complex.I / 2 * (-Complex.I / 2) = (1 / 4 : ℂ) by linear_combination -(1 / 4 : ℂ) * Complex.I_mul_I]
  ring
end Means

variable (M : BH Λ)

/-- A normalised ground state has nonnegative amplitudes, up to one common phase. -/
theorem BH.ground_phase [Nonempty Λ] {N : ℕ} {ψ : Fock Λ} (hψ : ψ ∈ particles Λ N) (h0 : ψ ≠ 0) (hE : M.H ψ = (M.E N : ℂ) • ψ) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ ab ψ = r • ψ := by
  have hB : Maj M.hop M.hop := Maj.sum fun x _ => Maj.sum fun y _ => maj_dc _ (M.t_nonneg x y) _ _
  have h2 := (zero_of_min (M.inv N) M.split hB (M.E_le N) hψ (en_eig hE).le).1
  obtain ⟨r, hr⟩ := M.ground_unique (ab_mem hψ) hψ h0 h2 hE
  refine ⟨r, ?_, hr⟩
  have hn : ‖ab ψ‖ = ‖ψ‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_ab ψ)
  rw [hr, norm_smul] at hn
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr h0) (hn.trans (one_mul _).symm)

theorem half_re (z : ℂ) : ((1 / 2 : ℂ) * z).re = z.re / 2 := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]; ring

theorem re_up {a b c d e : ℂ} (ha : a.im = 0) (hc : c.im = 0) (h : 0 ≤ ((1 / 2 : ℂ) * (a * b + c * d - e)).re) :
    e.re ≤ a.re * b.re + c.re * d.re := by
  rw [half_re, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_re, ha, hc] at h
  linarith

theorem re_down {a b c d e : ℂ} (ha : a.im = 0) (hc : c.im = 0) (h : 0 ≤ ((1 / 2 : ℂ) * (e + a * b - c * d)).re) :
    c.re * d.re - a.re * b.re ≤ e.re := by
  rw [half_re, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_re, ha, hc] at h
  linarith

section Final
variable [Nonempty Λ] {N : ℕ} {ψ : Fock Λ} (hψ : ψ ∈ particles Λ N) (h1 : ⟪ψ, ψ⟫_ℂ = 1) (hE : M.H ψ = (M.E N : ℂ) • ψ)
include hψ hE

theorem BH.gam_real (h1 : ⟪ψ, ψ⟫_ℂ = 1) (a b : Λ) : (⟪cF a ψ, cF b ψ⟫_ℂ).im = 0 ∧ 0 ≤ (⟪cF a ψ, cF b ψ⟫_ℂ).re := by
  have h0 : ψ ≠ 0 := by rintro rfl; simp at h1
  obtain ⟨r, hr, h⟩ := M.ground_phase hψ h0 hE
  have h2 := mean_nonneg hr h (A := dF a * cF b) ((maj_d a).mul (maj_c b))
  rw [adj_c]; exact h2

theorem BH.gam4_real (h1 : ⟪ψ, ψ⟫_ℂ = 1) (x x' y y' : Λ) : (⟪cF x' (cF x ψ), cF y (cF y' ψ)⟫_ℂ).im = 0 := by
  have h0 : ψ ≠ 0 := by rintro rfl; simp at h1
  obtain ⟨r, hr, h⟩ := M.ground_phase hψ h0 hE
  have h2 := (mean_nonneg hr h (A := dF x * (dF x' * (cF y * cF y'))) ((maj_d x).mul ((maj_d x').mul ((maj_c y).mul (maj_c y'))))).1
  rw [adj_c, adj_c]; exact h2

include h1

theorem BH.up (x x' y y' : Λ) : (⟪cF x' (cF x ψ), cF y (cF y' ψ)⟫_ℂ).re
    ≤ (⟪cF x ψ, cF y ψ⟫_ℂ).re * (⟪cF x' ψ, cF y' ψ⟫_ℂ).re + (⟪cF x ψ, cF y' ψ⟫_ℂ).re * (⟪cF x' ψ, cF y ψ⟫_ℂ).re := by
  obtain ⟨s, hs, hG⟩ := M.nonneg_any hψ hE
  refine re_up (M.gam_real hψ hE h1 x y).1 (M.gam_real hψ hE h1 x y').1 ?_
  rw [← mean_up hψ h1 x x' y y', adj_c, adj_c]
  exact (mean_nonneg hs hG (A := dF (inl x) * (dF (inl x') * (cF (inr y) * cF (inr y'))))
    ((maj_d _).mul ((maj_d _).mul ((maj_c _).mul (maj_c _))))).2

theorem BH.down (x x' y y' : Λ) : (⟪cF x ψ, cF y' ψ⟫_ℂ).re * (⟪cF x' ψ, cF y ψ⟫_ℂ).re - (⟪cF x ψ, cF y ψ⟫_ℂ).re * (⟪cF x' ψ, cF y' ψ⟫_ℂ).re
    ≤ (⟪cF x' (cF x ψ), cF y' (cF y ψ)⟫_ℂ).re := by
  obtain ⟨s, hs, hG⟩ := M.nonneg_any hψ hE
  refine re_down (M.gam_real hψ hE h1 x y).1 (M.gam_real hψ hE h1 x y').1 ?_
  rw [← mean_down hψ h1 x x' y y', adj_c, adj_c]
  exact (mean_nonneg hs hG (A := dF (inl x) * (dF (inr x') * (cF (inr y') * cF (inl y))))
    ((maj_d _).mul ((maj_d _).mul ((maj_c _).mul (maj_c _))))).2

/-- **Between the determinant and the permanent**, in the notation of the library. -/
theorem BH.four_point (x x' y y' : Λ) :
    ((⟪ψ, dF x (cF y ψ)⟫_ℂ).im = 0 ∧ 0 ≤ (⟪ψ, dF x (cF y ψ)⟫_ℂ).re ∧ (⟪ψ, dF x (dF x' (cF y (cF y' ψ)))⟫_ℂ).im = 0) ∧
    |(⟪ψ, dF x (cF y ψ)⟫_ℂ).re * (⟪ψ, dF x' (cF y' ψ)⟫_ℂ).re - (⟪ψ, dF x (cF y' ψ)⟫_ℂ).re * (⟪ψ, dF x' (cF y ψ)⟫_ℂ).re|
      ≤ (⟪ψ, dF x (dF x' (cF y (cF y' ψ)))⟫_ℂ).re ∧
    (⟪ψ, dF x (dF x' (cF y (cF y' ψ)))⟫_ℂ).re
      ≤ (⟪ψ, dF x (cF y ψ)⟫_ℂ).re * (⟪ψ, dF x' (cF y' ψ)⟫_ℂ).re + (⟪ψ, dF x (cF y' ψ)⟫_ℂ).re * (⟪ψ, dF x' (cF y ψ)⟫_ℂ).re := by
  have cc : cF y' (cF y ψ) = cF y (cF y' ψ) := congrArg (fun A : Module.End ℂ (Fock Λ) => A ψ) (fock_ccr.cc y' y)
  have u := M.up hψ h1 hE x x' y y'
  have v1 := M.down hψ h1 hE x x' y y'
  have v2 := M.down hψ h1 hE x x' y' y
  have g := M.gam_real hψ hE h1 x y
  have g4 := M.gam4_real hψ hE h1 x x' y y'
  rw [cc] at v1
  simp only [adj_c] at u v1 v2 g g4
  exact ⟨⟨g.1, g.2, g4⟩, abs_le.mpr ⟨by linarith, by linarith⟩, u⟩
end Final

end BoseHubbard
