/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.Convexity
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The second-order inequality

`Ψ = ψ ⊗ ψ` with the ground state `ψ` of `N` particles, and `W_φ` is the term of first order in `φ` of the folded Hamiltonian with opposite phases.
For every complex antisymmetric `φ` and every state `η` of `2N` particles
`2 Re⟨η, W_φ Ψ⟩ - ⟨η, (K_0 - 2E_N) η⟩ ≤ ∑_{x,y} t_xy |φ_xy|² Re⟨a_x ψ, a_y ψ⟩` (`BH.second`).
For real `φ` this is the term of second order in the inequality `K_φ ≥ 2 E_N`; the complex case follows because `Ψ` is real.
-/

namespace BoseHubbard
open Finset Sum Filter Topology
open scoped ComplexConjugate InnerProductSpace

/-! ### Real states -/
section Real
variable {ι : Type*}

/-- All amplitudes are real. -/
def Rl (f : Fock ι) : Prop := ∀ m, (co m f).im = 0

/-- Complex conjugation of the amplitudes. -/
noncomputable def Cj (f : Fock ι) : Fock ι := (MvPolynomial.map (starRingEnd ℂ) (show MvPolynomial ι ℂ from f) : MvPolynomial ι ℂ)
theorem co_Cj (m) (f : Fock ι) : co m (Cj f) = conj (co m f) :=
  MvPolynomial.coeff_map (starRingEnd ℂ) (show MvPolynomial ι ℂ from f) m
theorem rl_iff {f : Fock ι} : Rl f ↔ Cj f = f :=
  ⟨fun h => ext_co fun m => by rw [co_Cj]; exact Complex.conj_eq_iff_im.mpr (h m),
   fun h m => Complex.conj_eq_iff_im.mp (by rw [← co_Cj, h])⟩

theorem Rl.add {f g : Fock ι} (hf : Rl f) (hg : Rl g) : Rl (f + g) := fun m => by rw [map_add, Complex.add_im, hf, hg, add_zero]
theorem Rl.neg {f : Fock ι} (hf : Rl f) : Rl (-f) := fun m => by rw [map_neg, Complex.neg_im, hf, neg_zero]
theorem Rl.smul (r : ℝ) {f : Fock ι} (hf : Rl f) : Rl ((r : ℂ) • f) := fun m => by
  rw [map_smul, smul_eq_mul, Complex.im_ofReal_mul, hf, mul_zero]
theorem Rl.sum {κ : Type*} {s : Finset κ} {f : κ → Fock ι} (h : ∀ k ∈ s, Rl (f k)) : Rl (∑ k ∈ s, f k) := fun m => by
  rw [map_sum, Complex.im_sum]; exact sum_eq_zero fun k hk => h k hk m

variable [Fintype ι] [DecidableEq ι]
theorem Rl.d (i : ι) {f : Fock ι} (hf : Rl f) : Rl (dF i f) := fun m => by
  rw [co_d]; split_ifs
  · simp
  · exact hf _
theorem Rl.c (i : ι) {f : Fock ι} (hf : Rl f) : Rl (cF i f) := fun m => by
  rw [co_c, show ((m i : ℂ) + 1) = (((m i : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul, hf, mul_zero]
omit [DecidableEq ι] in
theorem Rl.inner_im {f g : Fock ι} (hf : Rl f) (hg : Rl g) : (⟪f, g⟫_ℂ).im = 0 := by
  rw [inner_eq f g (s := sup f) fun m hm => notMem_sup.mp hm, Complex.im_sum]
  refine sum_eq_zero fun m _ => ?_
  rw [Complex.im_mul_ofReal, Complex.mul_im, Complex.conj_re, Complex.conj_im, hf, hg]; simp

/-- Every state is `f' + i f''` with real `f'`, `f''`. -/
theorem split_rl {S : Set (ι →₀ ℕ)} {f : Fock ι} (hf : f ∈ sec S) :
    ∃ p ∈ sec S, ∃ q ∈ sec S, Rl p ∧ Rl q ∧ f = p + Complex.I • q := by
  have h1 : ∀ m, co m ((1 / 2 : ℂ) • (f + Cj f)) = ((co m f).re : ℂ) := fun m => by
    rw [map_smul, map_add, co_Cj, smul_eq_mul, Complex.re_eq_add_conj]; ring
  have h2 : ∀ m, co m ((-Complex.I / 2 : ℂ) • (f - Cj f)) = ((co m f).im : ℂ) := fun m => by
    rw [map_smul, map_sub, co_Cj, smul_eq_mul, Complex.im_eq_sub_conj, div_eq_mul_inv (co m f - _), mul_inv, Complex.inv_I]; ring
  refine ⟨(1 / 2 : ℂ) • (f + Cj f), fun m hm => ?_, (-Complex.I / 2 : ℂ) • (f - Cj f), fun m hm => ?_, fun m => ?_, fun m => ?_,
    ext_co fun m => ?_⟩
  · rw [h1, hf m hm]; simp
  · rw [h2, hf m hm]; simp
  · rw [h1, Complex.ofReal_im]
  · rw [h2, Complex.ofReal_im]
  · rw [map_add, h1, map_smul, h2, smul_eq_mul, mul_comm Complex.I]; exact (Complex.re_add_im _).symm
end Real

variable {Λ : Type*}
theorem Rl.tens {f g : Fock Λ} (hf : Rl f) (hg : Rl g) : Rl (tens f g) := by
  rw [rl_iff] at hf hg ⊢
  have h : Cj (BoseHubbard.tens f g) = BoseHubbard.tens (Cj f) (Cj g) := by
    show MvPolynomial.map _ (MvPolynomial.rename inl (show MvPolynomial Λ ℂ from f) * MvPolynomial.rename inr (show MvPolynomial Λ ℂ from g)) = _
    rw [map_mul, MvPolynomial.map_rename, MvPolynomial.map_rename]; rfl
  rw [h, hf, hg]

variable [Fintype Λ] [DecidableEq Λ]

/-- `a_{1x}^* a_{1y} + a_{2x}^* a_{2y}` and `J_{xy} = a_{1x}^* a_{2y} + a_{2x}^* a_{1y}`. -/
noncomputable def Tb (x y : Λ) : Module.End ℂ (Two Λ) := dF (inl x) * cF (inl y) + dF (inr x) * cF (inr y)
noncomputable def Jb (x y : Λ) : Module.End ℂ (Two Λ) := dF (inl x) * cF (inr y) + dF (inr x) * cF (inl y)

theorem rot_Tb (x y : Λ) (f : Two Λ) : rot (Tb x y f) = (dF (inl x) * cF (inl y) + dF (inr x) * cF (inr y) : Module.End ℂ (Two Λ)) (rot f) := by
  rw [← show rd (inl x) * rc (inl y) + rd (inr x) * rc (inr y) = (dF (inl x) * cF (inl y) + dF (inr x) * cF (inr y) : Module.End ℂ (Two Λ))
    from fold_hop (cF ∘ inl) (cF ∘ inr) (dF ∘ inl) (dF ∘ inr) x y]
  simp only [Tb, LinearMap.add_apply, Module.End.mul_apply, map_add, rot_d, rot_c]
theorem rot_Jb (x y : Λ) (f : Two Λ) : rot (Jb x y f) = (dF (inl x) * cF (inl y) - dF (inr x) * cF (inr y) : Module.End ℂ (Two Λ)) (rot f) := by
  rw [← show rd (inl x) * rc (inr y) + rd (inr x) * rc (inl y) = (dF (inl x) * cF (inl y) - dF (inr x) * cF (inr y) : Module.End ℂ (Two Λ))
    from fold_cross (cF ∘ inl) (cF ∘ inr) (dF ∘ inl) (dF ∘ inr) x y]
  simp only [Jb, LinearMap.add_apply, Module.End.mul_apply, map_add, rot_d, rot_c]

variable (M : BH Λ)

/-- `K_φ` in the operators of the two copies. -/
noncomputable def BH.Kp (z : Λ → Λ → ℂ) : Module.End ℂ (Two Λ) :=
  M.K + ∑ x, ∑ y, ((M.t x y * (1 - (z x y).re) : ℝ) : ℂ) • Tb x y - ∑ x, ∑ y, ((M.t x y * (z x y).im : ℝ) : ℂ) • (Complex.I • Jb x y)

theorem phase_term {A : Type*} [AddCommGroup A] [Module ℂ A] (t : ℝ) (z : ℂ) (P Q : A) :
    (t : ℂ) • ((1 : ℂ) • P + conj (1 : ℂ) • Q) - (t : ℂ) • (z • P + conj z • Q)
      = ((t * (1 - z.re) : ℝ) : ℂ) • (P + Q) - ((t * z.im : ℝ) : ℂ) • (Complex.I • (P - Q)) := by
  have h : ∀ a b : ℝ, (t : ℂ) • ((1 : ℂ) • P + (1 : ℂ) • Q) - (t : ℂ) • (((a : ℂ) + b * Complex.I) • P + ((a : ℂ) - b * Complex.I) • Q)
      = ((t * (1 - a) : ℝ) : ℂ) • (P + Q) - ((t * b : ℝ) : ℂ) • (Complex.I • (P - Q)) := fun a b => by push_cast; module
  have h2 : conj z = (z.re : ℂ) - z.im * Complex.I := by apply Complex.ext <;> simp
  rw [← h, map_one, h2, Complex.re_add_im]

theorem BH.rot_Kp (z : Λ → Λ → ℂ) (f : Two Λ) : rot (M.Kp z f) = M.Kz z (rot f) := by
  have h : M.Kz z = M.Kz (fun _ _ => 1)
      + (∑ x, ∑ y, ((M.t x y * (1 - (z x y).re) : ℝ) : ℂ) • (dF (inl x) * cF (inl y) + dF (inr x) * cF (inr y))
      - ∑ x, ∑ y, ((M.t x y * (z x y).im : ℝ) : ℂ) • (Complex.I • (dF (inl x) * cF (inl y) - dF (inr x) * cF (inr y)))) := by
    simp only [← sum_sub_distrib, ← phase_term]
    rw [sum_congr rfl fun x _ => sum_sub_distrib _ _, sum_sub_distrib]
    simp only [BH.Kz, FB, Function.comp]
    abel
  rw [h, BH.Kp, add_sub_assoc, LinearMap.add_apply, LinearMap.add_apply, map_add, M.rot_K]
  congr 1
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sub, map_sum, map_smul, rot_Tb, rot_Jb]

/-- The phase bound in the operators of the two copies. -/
theorem BH.Kp_ge [Nonempty Λ] (hu : ∃ x, 0 < M.u x) {z : Λ → Λ → ℂ} (hz : ∀ x y, ‖z x y‖ ≤ 1) (N : ℕ) {f : Two Λ}
    (hf : f ∈ sec (T2 N)) : 2 * M.E N * ‖f‖ ^ 2 ≤ en (M.Kp z) f := by
  have h := M.phase hu hz N (rot_T2 hf)
  rwa [norm_rot, en, ← M.rot_Kp, rot_inner] at h

section en
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem en_sub_smul (B : Module.End ℂ E) (f g : E) (s : ℝ) :
    en B (f - (s : ℂ) • g) = en B f - s * ((⟪f, B g⟫_ℂ).re + (⟪g, B f⟫_ℂ).re) + s ^ 2 * en B g := by
  simp only [en, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.sub_re,
    Complex.conj_ofReal, Complex.re_ofReal_mul]
  ring
theorem en_one (f : E) : en (1 : Module.End ℂ E) f = ‖f‖ ^ 2 := by
  rw [en, Module.End.one_apply, inner_self_eq_norm_sq_to_K]; norm_cast
end en

theorem BH.en_Kp (z : Λ → Λ → ℂ) (f : Two Λ) : en (M.Kp z) f = en M.K f
    + ∑ x, ∑ y, (M.t x y * (1 - (z x y).re) * en (Tb x y) f - M.t x y * (z x y).im * en (Complex.I • Jb x y) f) := by
  simp only [BH.Kp, en, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, inner_add_right,
    inner_sub_right, inner_sum, inner_smul_right, Complex.add_re, Complex.sub_re, Complex.re_sum, Complex.re_ofReal_mul,
    sum_sub_distrib]
  ring

/-- A unit complex number with angle about `2θ`. -/
noncomputable def zz (θ : ℝ) : ℂ := ⟨1 - 2 * θ ^ 2 * (1 + θ ^ 2)⁻¹, 2 * θ * (1 + θ ^ 2)⁻¹⟩
theorem zz_norm (θ : ℝ) : ‖zz θ‖ ≤ 1 := by
  have h : ‖zz θ‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h1 : (1 + θ ^ 2) * (1 + θ ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    show (1 - 2 * θ ^ 2 * (1 + θ ^ 2)⁻¹) * (1 - 2 * θ ^ 2 * (1 + θ ^ 2)⁻¹) + 2 * θ * (1 + θ ^ 2)⁻¹ * (2 * θ * (1 + θ ^ 2)⁻¹) = 1
    linear_combination 4 * θ ^ 2 * (1 + θ ^ 2)⁻¹ * h1
  nlinarith [norm_nonneg (zz θ)]

theorem orth {ι : Type*} [Fintype ι] {S S' : Set (ι →₀ ℕ)} (hS : ∀ m, m ∈ S → m ∉ S') {f g : Fock ι} (hf : f ∈ sec S)
    (hg : g ∈ sec S') : ⟪f, g⟫_ℂ = 0 := by
  rw [inner_eq f g (s := sup f) fun m hm => notMem_sup.mp hm]
  refine sum_eq_zero fun m _ => ?_
  by_cases h : m ∈ S
  · rw [hg m (hS m h)]; simp
  · rw [hf m h]; simp

theorem c_orth {N : ℕ} {ψ : Fock Λ} (hψ : ψ ∈ particles Λ N) (y : Λ) : ⟪ψ, cF y ψ⟫_ℂ = 0 := by
  rw [particles_eq] at hψ
  exact orth (fun m (h : _ = _) (h' : _ = _) => by rw [h, ch_single] at h'; omega) hψ ((sh_c y).mem hψ)

/-- The current operator `W_φ = -i ∑_{x,y} t_xy φ_xy J_xy` (ordered pairs; `φ` antisymmetric, so this is `-i ∑_b φ_b (J_b - J_b^*)`). -/
noncomputable def BH.W (φ : Λ → Λ → ℂ) : Module.End ℂ (Two Λ) := (-Complex.I) • ∑ x, ∑ y, ((M.t x y : ℂ) * φ x y) • Jb x y

theorem Jb_tens (x y : Λ) (f g : Fock Λ) : Jb x y (tens f g) = tens (dF x f) (cF y g) + tens (cF y f) (dF x g) := by
  rw [Jb, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, ← tens_c2, ← tens_c1, ← tens_d1, ← tens_d2]
theorem Tb_en (x y : Λ) {ψ : Fock Λ} (h1 : ‖ψ‖ = 1) : en (Tb x y) (tens ψ ψ) = 2 * (⟪cF x ψ, cF y ψ⟫_ℂ).re := by
  have h2 : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h1]; norm_num
  rw [en, Tb, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, inner_add_right, ← adj_c, ← adj_c, ← tens_c1, ← tens_c1,
    ← tens_c2, ← tens_c2, tens_inner, tens_inner, h2, mul_one, one_mul, Complex.add_re, two_mul]
theorem Jb_adj (x y : Λ) (f g : Two Λ) : ⟪f, Jb x y g⟫_ℂ = ⟪Jb y x f, g⟫_ℂ := by
  simp only [Jb, LinearMap.add_apply, Module.End.mul_apply, inner_add_left, inner_add_right, adj_d, adj_c]
  exact add_comm _ _

theorem BH.K_psi {N : ℕ} {ψ : Fock Λ} (hE : M.H ψ = (M.E N : ℂ) • ψ) : M.K (tens ψ ψ) = ((2 * M.E N : ℝ) : ℂ) • tens ψ ψ := by
  rw [M.K_tens, hE]
  show tensB ((M.E N : ℂ) • ψ) ψ + tensB ψ ((M.E N : ℂ) • ψ) = _ • tensB ψ ψ
  rw [map_smul, map_smul, LinearMap.smul_apply]; push_cast; module

theorem psi_mem {N : ℕ} {ψ : Fock Λ} (hψ : ψ ∈ particles Λ N) : tens ψ ψ ∈ sec (T2 N) := fun m hm =>
  tens_mem hψ hψ m fun h => hm (by rw [T2, Set.mem_setOf_eq, h.1, h.2, two_mul])

/-- **The second-order inequality for real `φ`.** -/
theorem BH.second_real [Nonempty Λ] (hu : ∃ x, 0 < M.u x) {N : ℕ} {ψ : Fock Λ} (hψ : ψ ∈ particles Λ N) (h1 : ‖ψ‖ = 1)
    (hE : M.H ψ = (M.E N : ℂ) • ψ) {φ : Λ → Λ → ℝ} (hφ : ∀ x y, φ y x = -φ x y) {η : Two Λ} (hη : η ∈ sec (T2 N)) :
    2 * (⟪η, M.W (fun x y => (φ x y : ℂ)) (tens ψ ψ)⟫_ℂ).re - (en M.K η - 2 * M.E N * ‖η‖ ^ 2)
      ≤ ∑ x, ∑ y, M.t x y * φ x y ^ 2 * (⟪cF x ψ, cF y ψ⟫_ℂ).re := by
  set Ψ := tens ψ ψ with hΨ
  have hK := M.K_psi hE
  rw [← hΨ] at hK
  let j : Λ → Λ → ℝ := fun x y => (⟪η, Jb x y Ψ⟫_ℂ).im
  let g : Λ → Λ → ℝ := fun x y => (⟪cF x ψ, cF y ψ⟫_ℂ).re
  let k : Λ → Λ → ℝ → ℝ := fun x y s => (1 + (s * φ x y / 2) ^ 2)⁻¹
  let T1 : Λ → Λ → ℝ := fun x y => (⟪Ψ, Tb x y η⟫_ℂ).re + (⟪η, Tb x y Ψ⟫_ℂ).re
  let G : ℝ → ℝ := fun s => (en M.K η - 2 * M.E N * ‖η‖ ^ 2) + ∑ x, ∑ y, M.t x y *
    ((φ x y ^ 2 / 2 * k x y s) * (2 * g x y - s * T1 x y + s ^ 2 * en (Tb x y) η)
      + (φ x y * k x y s) * ((j y x - j x y) - s * en (Complex.I • Jb x y) η))
  have hJ0 : ∀ x y, en (Complex.I • Jb x y) Ψ = 0 := fun x y => by
    rw [en, LinearMap.smul_apply, inner_smul_right, hΨ, Jb_tens, inner_add_right, tens_inner, tens_inner, c_orth hψ]; simp
  have hJ1 : ∀ x y, (⟪Ψ, (Complex.I • Jb x y) η⟫_ℂ).re + (⟪η, (Complex.I • Jb x y) Ψ⟫_ℂ).re = j y x - j x y := fun x y => by
    have e : ⟪Ψ, Jb x y η⟫_ℂ = conj ⟪η, Jb y x Ψ⟫_ℂ := by rw [Jb_adj, inner_conj_symm]
    rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_right, inner_smul_right, e]
    show (Complex.I * conj ⟪η, Jb y x Ψ⟫_ℂ).re + (Complex.I * ⟪η, Jb x y Ψ⟫_ℂ).re = (⟪η, Jb y x Ψ⟫_ℂ).im - (⟪η, Jb x y Ψ⟫_ℂ).im
    generalize ⟪η, Jb y x Ψ⟫_ℂ = w1
    generalize ⟪η, Jb x y Ψ⟫_ℂ = w2
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]; ring
  have key : ∀ s : ℝ, 0 ≤ s ^ 2 * G s := by
    intro s
    have h2 := M.Kp_ge hu (z := fun x y => zz (s * φ x y / 2)) (fun x y => zz_norm _) N
      ((sec (T2 N)).sub_mem (psi_mem hψ) ((sec (T2 N)).smul_mem (s : ℂ) hη))
    rw [← hΨ, M.en_Kp, ← en_one, en_sub_smul, en_sub_smul, en_eig hK, hK, ← M.K_sym, hK, inner_smul_left, inner_smul_right, en_one, en_one,
      Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Module.End.one_apply, Module.End.one_apply] at h2
    have h3 : ∑ x, ∑ y, (M.t x y * (1 - (zz (s * φ x y / 2)).re) * en (Tb x y) (Ψ - (s : ℂ) • η)
        - M.t x y * (zz (s * φ x y / 2)).im * en (Complex.I • Jb x y) (Ψ - (s : ℂ) • η))
        = s ^ 2 * ∑ x, ∑ y, M.t x y * ((φ x y ^ 2 / 2 * k x y s) * (2 * g x y - s * T1 x y + s ^ 2 * en (Tb x y) η)
          + (φ x y * k x y s) * ((j y x - j x y) - s * en (Complex.I • Jb x y) η)) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [en_sub_smul, en_sub_smul, hJ0, hJ1, hΨ, Tb_en x y h1, ← hΨ]
      show M.t x y * (1 - (1 - 2 * (s * φ x y / 2) ^ 2 * k x y s)) * (2 * g x y - s * T1 x y + s ^ 2 * en (Tb x y) η)
        - M.t x y * (2 * (s * φ x y / 2) * k x y s) * (0 - s * (j y x - j x y) + s ^ 2 * en (Complex.I • Jb x y) η) = _
      ring
    rw [h3] at h2
    show 0 ≤ s ^ 2 * (_ + _)
    linarith
  have hc : Continuous G := by
    refine continuous_const.add (continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun y _ => ?_)
    have hk : Continuous (k x y) := Continuous.inv₀ (by fun_prop) (fun s => by positivity)
    exact continuous_const.mul (((continuous_const.mul hk).mul (by fun_prop)).add ((continuous_const.mul hk).mul (by fun_prop)))
  have hG0 : 0 ≤ G 0 := by
    refine ge_of_tendsto ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s ^ 2 := by have : s ≠ 0 := hs; positivity
    exact nonneg_of_mul_nonneg_right (key s) hs'
  have hk0 : ∀ x y, k x y 0 = 1 := fun x y => by simp [k]
  have hG0' : G 0 = (en M.K η - 2 * M.E N * ‖η‖ ^ 2) + (∑ x, ∑ y, M.t x y * φ x y ^ 2 * g x y
      + (∑ x, ∑ y, M.t x y * φ x y * j y x - ∑ x, ∑ y, M.t x y * φ x y * j x y)) := by
    simp only [G, hk0, ← sum_add_distrib, ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have hsw : ∑ x, ∑ y, M.t x y * φ x y * j y x = -∑ x, ∑ y, M.t x y * φ x y * j x y := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun y _ => by rw [M.t_symm y x, hφ x y]; ring
  have hW : (⟪η, M.W (fun x y => (φ x y : ℂ)) Ψ⟫_ℂ).re = ∑ x, ∑ y, M.t x y * φ x y * j x y := by
    simp only [BH.W, LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_right, inner_sum]
    have e : ∀ c : ℂ, (-Complex.I * c).re = c.im := fun c => by simp
    rw [e, Complex.im_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Complex.im_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← Complex.ofReal_mul, Complex.im_ofReal_mul]
  rw [hG0', hsw] at hG0
  rw [hW]
  show _ ≤ ∑ x, ∑ y, M.t x y * φ x y ^ 2 * g x y
  linarith

/-- The normalised ground state of `N` bosons with non-negative amplitudes (`BH.exists_gs`, `BH.gs_unique`). -/
structure BH.GS (N : ℕ) (ψ : Fock Λ) : Prop where
  mem : ψ ∈ particles Λ N
  norm : ‖ψ‖ = 1
  eig : M.H ψ = (M.E N : ℂ) • ψ
  nonneg : ∀ m, (co m ψ).im = 0 ∧ 0 ≤ (co m ψ).re

theorem BH.exists_gs [Nonempty Λ] (N : ℕ) : ∃ ψ, M.GS N ψ := by
  obtain ⟨ψ, h1, h2, h3, h4⟩ := M.exists_pos_ground N
  exact ⟨ψ, h1, h2, h3, fun m => ⟨(h4 m).1, (h4 m).2.1⟩⟩

/-- Every normalised ground state is a phase times this one. -/
theorem BH.gs_phase [Nonempty Λ] {N : ℕ} {ψ f : Fock Λ} (h : M.GS N ψ) (hf : f ∈ particles Λ N) (hn : ‖f‖ = 1)
    (hE : M.H f = (M.E N : ℂ) • f) : ∃ r : ℂ, ‖r‖ = 1 ∧ f = r • ψ := by
  obtain ⟨r, hr⟩ := M.ground_unique hf h.mem (norm_ne_zero_iff.mp (by rw [h.norm]; exact one_ne_zero)) hE h.eig
  refine ⟨r, ?_, hr⟩
  rw [hr, norm_smul, h.norm, mul_one] at hn; exact hn

theorem rl_Ham {κ : Type*} [Fintype κ] [DecidableEq κ] (j : Λ → κ) {f : Fock κ} (hf : Rl f) :
    Rl (Ham M.t M.u M.w (cF ∘ j) (dF ∘ j) f) := by
  simp only [Ham, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
    Function.comp]
  exact ((Rl.sum fun x _ => Rl.sum fun y _ => ((hf.c _).d _).smul _).neg.add
    (Rl.sum fun x _ => ((((hf.c _).c _).d _).d _).smul _)).add (Rl.sum fun x _ => ((hf.c _).d _).smul _)

theorem en_add_I {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (K : Module.End ℂ E) {p q : E}
    (h1 : (⟪p, K q⟫_ℂ).im = 0) (h2 : (⟪q, K p⟫_ℂ).im = 0) : en K (p + Complex.I • q) = en K p + en K q := by
  simp only [en, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.add_re,
    Complex.mul_re, Complex.conj_I, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im, h1, h2]
  ring
theorem en_smul_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (K : Module.End ℂ E) {c : ℂ} (hc : conj c * c = 1)
    (p : E) : en K (c • p) = en K p := by
  rw [en, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, hc, one_mul, en]

/-- `∑_{x,y} t_xy f_xy J_xy Ψ` for real `f`. -/
noncomputable def BH.JR (f : Λ → Λ → ℝ) (Ψ : Two Λ) : Two Λ := ∑ x, ∑ y, ((M.t x y * f x y : ℝ) : ℂ) • Jb x y Ψ
theorem Jb_rl (x y : Λ) {Ψ : Two Λ} (h : Rl Ψ) : Rl (Jb x y Ψ) := by
  rw [Jb, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply]
  exact ((h.c _).d _).add ((h.c _).d _)
theorem BH.JR_rl (f : Λ → Λ → ℝ) {Ψ : Two Λ} (h : Rl Ψ) : Rl (M.JR f Ψ) := by
  rw [BH.JR]
  exact Rl.sum fun x _ => Rl.sum fun y _ => Rl.smul _ (Jb_rl x y h)
theorem BH.W_real (f : Λ → Λ → ℝ) (Ψ : Two Λ) : M.W (fun x y => (f x y : ℂ)) Ψ = (-Complex.I) • M.JR f Ψ := by
  simp only [BH.W, BH.JR, LinearMap.smul_apply, LinearMap.sum_apply, Complex.ofReal_mul]
theorem BH.W_split (φ : Λ → Λ → ℂ) (Ψ : Two Λ) :
    M.W φ Ψ = (-Complex.I) • M.JR (fun x y => (φ x y).re) Ψ + M.JR (fun x y => (φ x y).im) Ψ := by
  have e : ∑ x, ∑ y, ((M.t x y : ℂ) * φ x y) • Jb x y Ψ
      = M.JR (fun x y => (φ x y).re) Ψ + Complex.I • M.JR (fun x y => (φ x y).im) Ψ := by
    simp only [BH.JR, smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [smul_smul, ← add_smul]
    congr 1
    conv_lhs => rw [← Complex.re_add_im (φ x y)]
    push_cast; ring
  simp only [BH.W, LinearMap.smul_apply, LinearMap.sum_apply]
  rw [e, smul_add, smul_smul, nII, one_smul]
theorem BH.K_rl {f : Two Λ} (hf : Rl f) : Rl (M.K f) := (rl_Ham M inl hf).add (rl_Ham M inr hf)

section alg
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {p q a b : E}
theorem cross1 (i1 : (⟪p, a⟫_ℂ).im = 0) (i2 : (⟪q, b⟫_ℂ).im = 0) :
    (⟪p + Complex.I • q, (-Complex.I) • a + b⟫_ℂ).re = (⟪p, b⟫_ℂ).re - (⟪q, a⟫_ℂ).re := by
  rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_I, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.mul_im, i1, i2]
  ring
theorem cross2 : (⟪Complex.I • q, (-Complex.I) • a⟫_ℂ).re = -(⟪q, a⟫_ℂ).re := by
  rw [inner_smul_left, inner_smul_right]
  simp only [Complex.mul_re, Complex.conj_I, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.mul_im]
  ring
theorem cross3 : (⟪(-Complex.I) • p, (-Complex.I) • b⟫_ℂ).re = (⟪p, b⟫_ℂ).re := by
  rw [inner_smul_left, inner_smul_right]
  simp only [Complex.mul_re, map_neg, Complex.conj_I, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.mul_im]
  ring
theorem norm_add_I (h1 : (⟪p, q⟫_ℂ).im = 0) (h2 : (⟪q, p⟫_ℂ).im = 0) : ‖p + Complex.I • q‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
  have := en_add_I (1 : Module.End ℂ E) (p := p) (q := q) h1 h2
  rwa [en_one, en_one, en_one] at this
end alg

/-- **The second-order inequality**: for every complex antisymmetric `φ` and every state `η` of `2N` particles,
`2 Re⟨η, W_φ Ψ⟩ - ⟨η, (K_0 - 2 E_N) η⟩ ≤ ∑_{x,y} t_xy |φ_xy|² Re⟨a_x ψ, a_y ψ⟩` (sum over ordered pairs). -/
theorem BH.second [Nonempty Λ] (hu : ∃ x, 0 < M.u x) {N : ℕ} {ψ : Fock Λ} (hψ : M.GS N ψ) {φ : Λ → Λ → ℂ}
    (hφ : ∀ x y, φ y x = -φ x y) {η : Two Λ} (hη : η ∈ sec (T2 N)) :
    2 * (⟪η, M.W φ (tens ψ ψ)⟫_ℂ).re - (en M.K η - 2 * M.E N * ‖η‖ ^ 2)
      ≤ ∑ x, ∑ y, M.t x y * ‖φ x y‖ ^ 2 * (⟪cF x ψ, cF y ψ⟫_ℂ).re := by
  obtain ⟨p, hp, q, hq, rp, rq, rfl⟩ := split_rl hη
  have rΨ : Rl (tens ψ ψ) := Rl.tens (fun m => (hψ.nonneg m).1) (fun m => (hψ.nonneg m).1)
  have h1 := M.second_real hu hψ.mem hψ.norm hψ.eig (φ := fun x y => (φ x y).re) (fun x y => by rw [hφ x y, Complex.neg_re])
    ((sec (T2 N)).smul_mem Complex.I hq)
  have h2 := M.second_real hu hψ.mem hψ.norm hψ.eig (φ := fun x y => (φ x y).im) (fun x y => by rw [hφ x y, Complex.neg_im])
    ((sec (T2 N)).smul_mem (-Complex.I) hp)
  rw [M.W_real, en_smul_unit _ (by simp), norm_smul, Complex.norm_I, one_mul, cross2] at h1
  rw [M.W_real, en_smul_unit _ (by simp), norm_smul, norm_neg, Complex.norm_I, one_mul, cross3] at h2
  have e4 : ∑ x, ∑ y, M.t x y * ‖φ x y‖ ^ 2 * (⟪cF x ψ, cF y ψ⟫_ℂ).re
      = ∑ x, ∑ y, M.t x y * (φ x y).re ^ 2 * (⟪cF x ψ, cF y ψ⟫_ℂ).re
        + ∑ x, ∑ y, M.t x y * (φ x y).im ^ 2 * (⟪cF x ψ, cF y ψ⟫_ℂ).re := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [M.W_split, norm_add_I (rp.inner_im rq) (rq.inner_im rp), en_add_I _ (rp.inner_im (M.K_rl rq)) (rq.inner_im (M.K_rl rp)),
    cross1 (rp.inner_im (M.JR_rl _ rΨ)) (rq.inner_im (M.JR_rl _ rΨ)), e4]
  linarith

end BoseHubbard
