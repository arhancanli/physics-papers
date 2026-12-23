/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VZero.Square

/-! The Gram matrix of the vectors `F_(a,D) = ∑_k d(R_k)^a m_(k,D)` in normal order. -/

namespace VZero
open Finset Matrix
open scoped ComplexConjugate InnerProductSpace
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The direction of `l` relative to the triple `i, j, k`. -/
def Qv (i j k l : ι) : ι → ℝ := Pi.single i 1 + Pi.single j 1 + Pi.single k 1 + (-3 : ℝ) • Pi.single l 1
/-- The relative direction of `k` and `l`. -/
def Ev (k l : ι) : ι → ℝ := Pi.single k 1 + (-1 : ℝ) • Pi.single l 1

theorem Rv_dot (i j k : ι) (w : ι → ℝ) : Rv i j k ⬝ᵥ w = w i + w j - 2 * w k := by
  rw [Rv, add_dotProduct, add_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct, single_dotProduct]
  simp only [smul_eq_mul]; ring
theorem Qv_dot (i j k l : ι) (w : ι → ℝ) : Qv i j k l ⬝ᵥ w = w i + w j + w k - 3 * w l := by
  rw [Qv, add_dotProduct, add_dotProduct, add_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct, single_dotProduct,
    single_dotProduct]
  simp only [smul_eq_mul]; ring
theorem Ev_dot (k l : ι) (w : ι → ℝ) : Ev k l ⬝ᵥ w = w k - w l := by
  rw [Ev, add_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct]
  simp only [smul_eq_mul]; ring

omit [Fintype ι] in
theorem Rv_l (i j k l : ι) : Rv i j l = (1/3 : ℝ) • Rv i j k + (2/3 : ℝ) • Qv i j k l := by
  ext x; simp only [Rv, Qv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
omit [Fintype ι] in
theorem Qv_l (i j k l : ι) : Qv i j l k = (4/3 : ℝ) • Rv i j k + (-1/3 : ℝ) • Qv i j k l := by
  ext x; simp only [Rv, Qv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
omit [Fintype ι] in
theorem Ev_l (i j k l : ι) : Ev k l = (-1/3 : ℝ) • Rv i j k + (1/3 : ℝ) • Qv i j k l := by
  ext x; simp only [Rv, Qv, Ev, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem Ev_sq {k l : ι} (h : k ≠ l) : Ev k l ⬝ᵥ Ev k l = 2 := by
  rw [Ev_dot]; simp [Ev, Pi.single_apply, h, h.symm]; norm_num

/-- `m_(k,D)`. -/
noncomputable def mm (i j : ι) (Φ : Fock ι) (k : ι) (D : ℕ) : Fock ι := P0 (Rv i j k) ((cV (Rv i j k) ^ D) Φ)
/-- `v_(d,e)` for the ordered pair `k, l`. -/
noncomputable def vv (i j : ι) (Φ : Fock ι) (k l : ι) (d e : ℕ) : Fock ι :=
  P0 (Qv i j k l) ((cV (Qv i j k l) ^ e) (mm i j Φ k d))

/-- Four different particles. -/
structure Dist4 (i j k l : ι) : Prop where
  ij : i ≠ j
  ki : k ≠ i
  kj : k ≠ j
  li : l ≠ i
  lj : l ≠ j
  kl : k ≠ l

theorem Dist4.symm {i j k l : ι} (h : Dist4 i j k l) : Dist4 i j l k := ⟨h.ij, h.li, h.lj, h.ki, h.kj, h.kl.symm⟩

namespace Dist4
variable {i j k l : ι} (h : Dist4 i j k l)
include h

theorem dots : Rv i j k ⬝ᵥ Rv i j k = 6 ∧ Qv i j k l ⬝ᵥ Qv i j k l = 12 ∧ Rv i j k ⬝ᵥ Qv i j k l = 0 ∧ Rv i j l ⬝ᵥ Rv i j k = 2
    ∧ Rv i j l ⬝ᵥ Qv i j k l = 8 ∧ Qv i j l k ⬝ᵥ Rv i j k = 8 ∧ Qv i j l k ⬝ᵥ Qv i j k l = -4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Rv_dot, Qv_dot] <;>
    simp [Rv, Qv, Pi.single_apply, h1, h2, h3, h4, h5, h6, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm] <;> norm_num

theorem R0 : Rv i j k ⬝ᵥ Rv i j k ≠ 0 := by rw [h.dots.1]; norm_num
theorem Q0 : Qv i j k l ⬝ᵥ Qv i j k l ≠ 0 := by rw [h.dots.2.1]; norm_num
theorem E0 : Ev k l ⬝ᵥ Ev k l ≠ 0 := by rw [Ev_sq h.kl]; norm_num

theorem refl_R : scM (Ev k l) (-1) *ᵥ Rv i j k = Rv i j l := by
  rw [refl_mulVec h.E0, Ev_sq h.kl, Ev_dot]
  have a : Rv i j k k = -2 := (Rv_vals h.ij h.ki h.kj).2.2.1
  have b : Rv i j k l = 0 := (Rv_vals h.ij h.ki h.kj).2.2.2 l h.li h.lj h.kl.symm
  rw [a, b]; ext x; simp only [Rv, Ev, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem refl_Q : scM (Ev k l) (-1) *ᵥ Qv i j k l = Qv i j l k := by
  rw [refl_mulVec h.E0, Ev_sq h.kl, Ev_dot]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have a : Qv i j k l k = 1 := by simp [Qv, Pi.single_apply, h2, h3, h6]
  have b : Qv i j k l l = -3 := by simp [Qv, Pi.single_apply, h4, h5, h6.symm]
  rw [a, b]; ext x; simp only [Qv, Ev, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem cR_vv (Φ : Fock ι) (d e : ℕ) : cV (Rv i j k) (vv i j Φ k l d e) = 0 := by
  have o : Qv i j k l ⬝ᵥ Rv i j k = 0 := by rw [dotProduct_comm]; exact h.dots.2.2.1
  have : ∀ (n : ℕ) (f : Fock ι), cV (Rv i j k) ((cV (Qv i j k l) ^ n) f) = (cV (Qv i j k l) ^ n) (cV (Rv i j k) f) := fun n => by
    induction n with
    | zero => intro f; rfl
    | succ n ih => intro f; rw [pow_succ, Module.End.mul_apply, ih, Module.End.mul_apply, cV_comm]
  rw [vv, cV_P0_orth h.Q0 o, this, mm, cV_P0 h.R0, map_zero, map_zero]
theorem cQ_vv (Φ : Fock ι) (d e : ℕ) : cV (Qv i j k l) (vv i j Φ k l d e) = 0 := cV_P0 h.Q0 _
theorem cE_vv (Φ : Fock ι) (d e : ℕ) : cV (Ev k l) (vv i j Φ k l d e) = 0 := by
  rw [Ev_l i j k l, cV_add, cV_smul, cV_smul, h.cR_vv, h.cQ_vv, smul_zero, smul_zero, add_zero]

/-- The exchange of `k` and `l` on `m` and `v`. -/
theorem refl_mm {Φ : Fock ι} (hs : Sc (Ev k l) (-1) Φ = Φ) (D : ℕ) : Sc (Ev k l) (-1) (mm i j Φ k D) = mm i j Φ l D := by
  rw [mm, refl_P0 h.E0 h.R0, refl_cV_pow h.E0, h.refl_R, hs, mm]

theorem taylor_mm {Φ : Fock ι} {N : ℕ} (hN : Deg N Φ) (D : ℕ) : mm i j Φ k D
    = ∑ e ∈ range N, (((1 / 12) ^ e / e.factorial : ℝ) : ℂ) • (dV (Qv i j k l) ^ e) (vv i j Φ k l D e) := by
  have hd : Deg N (mm i j Φ k D) := Deg.sb _ _ (Deg.pow _ D (hN.mono (Nat.le_add_right N D)))
  have := taylor_one h.Q0 hd
  rwa [h.dots.2.1] at this

/-- **Four-body terms.** -/
theorem cross {Φ : Fock ι} {N : ℕ} (hN : Deg N Φ) (hs : Sc (Ev k l) (-1) Φ = Φ) (a D b D' : ℕ) :
    ⟪(dV (Rv i j k) ^ a) (mm i j Φ k D), (dV (Rv i j l) ^ b) (mm i j Φ l D')⟫_ℂ
      = ∑ e' ∈ range N, ((if a ≤ b + e' then a.factorial * 6 ^ a / (e'.factorial * 12 ^ e') * (cz b e' a / 3 ^ (b + e')) else 0 : ℝ) : ℂ)
          * ⟪vv i j Φ k l D (b + e' - a), vv i j Φ k l D' e'⟫_ℂ := by
  obtain ⟨-, -, -, r1, r2, r3, r4⟩ := h.dots
  have e1 : (dV (Rv i j l) ^ b) (mm i j Φ l D')
      = ∑ e' ∈ range N, (((1 / 12) ^ e' / e'.factorial : ℝ) : ℂ) • (dV (Rv i j l) ^ b) ((dV (Qv i j l k) ^ e') (vv i j Φ k l D' e')) := by
    rw [← h.refl_mm hs, h.taylor_mm hN, map_sum, map_sum]
    refine sum_congr rfl fun e' _ => ?_
    rw [map_smul, map_smul, refl_dV_pow, h.refl_Q, Sc_ker h.E0 (h.cE_vv Φ _ _)]
  have k1 : ∀ d e, cV (Rv i j l) (vv i j Φ k l d e) = 0 := fun d e => by
    rw [Rv_l i j k l, cV_add, cV_smul, cV_smul, h.cR_vv, h.cQ_vv, smul_zero, smul_zero, add_zero]
  have k2 : ∀ d e, cV (Qv i j l k) (vv i j Φ k l d e) = 0 := fun d e => by
    rw [Qv_l i j k l, cV_add, cV_smul, cV_smul, h.cR_vv, h.cQ_vv, smul_zero, smul_zero, add_zero]
  have hz : ∀ d e, N ≤ e → vv i j Φ k l d e = 0 := fun d e he => by
    have hd : Deg N (mm i j Φ k d) := Deg.sb _ _ (Deg.pow _ d (hN.mono (Nat.le_add_right N d)))
    rw [vv, hd.eq_zero he, map_zero]
  rw [e1, inner_sum]
  refine sum_congr rfl fun e' _ => ?_
  rw [h.taylor_mm hN, map_sum, inner_smul_right, sum_inner, mul_sum]
  have t : ∀ e, ((((1 / 12) ^ e' / e'.factorial : ℝ) : ℂ)) * ⟪(dV (Rv i j k) ^ a) ((((1 / 12) ^ e / e.factorial : ℝ) : ℂ)
        • (dV (Qv i j k l) ^ e) (vv i j Φ k l D e)), (dV (Rv i j l) ^ b) ((dV (Qv i j l k) ^ e') (vv i j Φ k l D' e'))⟫_ℂ
      = if a + e = b + e' then ((a.factorial * 6 ^ a / (e'.factorial * 12 ^ e') * (cz b e' a / 3 ^ (b + e')) : ℝ) : ℂ)
          * ⟪vv i j Φ k l D e, vv i j Φ k l D' e'⟫_ℂ else 0 := fun e => by
    rw [map_smul, inner_smul_left, Complex.conj_ofReal, two_frames r1 r2 r3 r4 (k1 _ _) (k2 _ _) (h.cR_vv _ _ _) (h.cQ_vv _ _ _)]
    split_ifs with q
    · rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 2
      have h3 : (e.factorial : ℝ) ≠ 0 := by positivity
      have h4 : (e'.factorial : ℝ) ≠ 0 := by positivity
      simp only [one_div, inv_pow]
      field_simp
    · simp
  rw [sum_congr rfl fun e _ => t e]
  by_cases q : a ≤ b + e'
  · rw [if_pos q]
    have q2 : ∀ e, (a + e = b + e') ↔ (b + e' - a = e) := fun e => by omega
    simp only [q2]
    rw [sum_ite_eq]
    split_ifs with q3
    · rfl
    · rw [hz D _ (not_lt.1 fun h => q3 (mem_range.2 h)), inner_zero_left, mul_zero]
  · rw [if_neg q, Complex.ofReal_zero, zero_mul]
    exact sum_eq_zero fun e _ => if_neg (by omega)

theorem vv_zero {Φ : Fock ι} {N : ℕ} (hN : Deg N Φ) {d e : ℕ} (he : N ≤ d + e) : vv i j Φ k l d e = 0 := by
  have h1 : Deg (N - d) (mm i j Φ k d) := Deg.sb _ _ (Deg.pow _ d (hN.mono (by omega)))
  rw [vv, h1.eq_zero (by omega), map_zero]

/-- The four-body terms ordered by the total relative degree `n`. -/
theorem cross_n {Φ : Fock ι} {N : ℕ} (hN : Deg N Φ) (hs : Sc (Ev k l) (-1) Φ = Φ) {a D b D' : ℕ} (hab : D + b = D' + a) :
    ⟪(dV (Rv i j k) ^ a) (mm i j Φ k D), (dV (Rv i j l) ^ b) (mm i j Φ l D')⟫_ℂ
      = ∑ n ∈ range N, ((if D ≤ n ∧ D' ≤ n then a.factorial * 6 ^ a / ((n - D').factorial * 12 ^ (n - D'))
          * (cz b (n - D') a / 3 ^ (b + (n - D'))) else 0 : ℝ) : ℂ) * ⟪vv i j Φ k l D (n - D), vv i j Φ k l D' (n - D')⟫_ℂ := by
  rw [h.cross hN hs]
  set f : ℕ → ℂ := fun e' => ((if a ≤ b + e' then a.factorial * 6 ^ a / (e'.factorial * 12 ^ e') * (cz b e' a / 3 ^ (b + e')) else 0 : ℝ) : ℂ)
          * ⟪vv i j Φ k l D (b + e' - a), vv i j Φ k l D' e'⟫_ℂ with hf
  have e1 : ∀ n, ((if D ≤ n ∧ D' ≤ n then a.factorial * 6 ^ a / ((n - D').factorial * 12 ^ (n - D'))
          * (cz b (n - D') a / 3 ^ (b + (n - D'))) else 0 : ℝ) : ℂ) * ⟪vv i j Φ k l D (n - D), vv i j Φ k l D' (n - D')⟫_ℂ
      = if D' ≤ n then f (n - D') else 0 := fun n => by
    by_cases q1 : D' ≤ n
    · rw [if_pos q1, hf]
      by_cases q2 : D ≤ n
      · have q3 : b + (n - D') - a = n - D := by omega
        simp only
        rw [if_pos ⟨q2, q1⟩, if_pos (by omega), q3]
      · simp only
        rw [if_neg (fun q => q2 q.1), if_neg (by omega), Complex.ofReal_zero, zero_mul, zero_mul]
    · rw [if_neg q1, if_neg (fun q => q1 q.2), Complex.ofReal_zero, zero_mul]
  rw [sum_congr rfl fun n _ => e1 n]
  have hz : ∀ e', N ≤ D' + e' → f e' = 0 := fun e' he => by rw [hf]; simp only; rw [h.vv_zero hN he, inner_zero_right, mul_zero]
  have e2 : ∑ n ∈ range (N + D'), (if D' ≤ n then f (n - D') else 0) = ∑ e' ∈ range N, f e' := by
    rw [add_comm, sum_range_add, sum_eq_zero fun n hn => if_neg (by have := mem_range.1 hn; omega), zero_add]
    exact sum_congr rfl fun e' _ => by rw [if_pos (by omega), Nat.add_sub_cancel_left]
  rw [← e2]
  symm
  refine sum_subset (fun x hx => mem_range.2 (lt_of_lt_of_le (mem_range.1 hx) (Nat.le_add_right _ _))) fun n _ hn => ?_
  have hn' : N ≤ n := not_lt.1 fun h => hn (mem_range.2 h)
  split_ifs with q
  · exact hz _ (by omega)
  · rfl
end Dist4

/-! ### The Gram matrix -/
theorem dist4 {i j k l : ι} (hij : i ≠ j) (hk : k ∈ rest i j) (hl : l ∈ (rest i j).erase k) : Dist4 i j k l := by
  obtain ⟨h1, h2⟩ := mem_rest.1 hk
  obtain ⟨h3, h4⟩ := mem_erase.1 hl
  obtain ⟨h5, h6⟩ := mem_rest.1 h4
  exact ⟨hij, h2, h1, h6, h5, h3.symm⟩

/-- `F_(a,D) = ∑_k d(R_k)^a m_(k,D)`. -/
noncomputable def FF (i j : ι) (Φ : Fock ι) (a D : ℕ) : Fock ι := ∑ k ∈ rest i j, (dV (Rv i j k) ^ a) (mm i j Φ k D)
/-- The weight of relative degree `D`, not normalised. -/
noncomputable def S3 (i j : ι) (Φ : Fock ι) (D : ℕ) : ℝ := ∑ k ∈ rest i j, ‖mm i j Φ k D‖ ^ 2
/-- Gram matrix of the `v_(d,n-d)`. -/
noncomputable def gg (i j : ι) (Φ : Fock ι) (k l : ι) (n d d' : ℕ) : ℝ := (⟪vv i j Φ k l d (n - d), vv i j Φ k l d' (n - d')⟫_ℂ).re
/-- Coefficients of the four-body terms. -/
noncomputable def tc (a D b D' n : ℕ) : ℝ := if D ≤ n ∧ D' ≤ n then a.factorial * 6 ^ a / ((n - D').factorial * 12 ^ (n - D'))
          * (cz b (n - D') a / 3 ^ (b + (n - D'))) else 0

theorem gram_T {i j : ι} (hij : i ≠ j) (Φ : Fock ι) (D : ℕ) : (⟪Φ, FF i j Φ D D⟫_ℂ).re = S3 i j Φ D := by
  rw [FF, inner_sum, Complex.re_sum, S3]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨h1, h2⟩ := mem_rest.1 hk
  have h0 : Rv i j k ⬝ᵥ Rv i j k ≠ 0 := by rw [Rv_sq hij h2 h1]; norm_num
  rw [← inner_conj_symm, pow_adj, inner_conj_symm, mm, P0_norm h0, Complex.ofReal_re]

theorem gram_F {i j : ι} (hij : i ≠ j) {Φ : Fock ι} {N : ℕ} (hN : Deg N Φ)
    (hs : ∀ k l, Dist4 i j k l → Sc (Ev k l) (-1) Φ = Φ) {a D b D' : ℕ} (hab : D + b = D' + a) :
    (⟪FF i j Φ a D, FF i j Φ b D'⟫_ℂ).re = (if a = b then a.factorial * 6 ^ a * S3 i j Φ D else 0)
      + ∑ k ∈ rest i j, ∑ l ∈ (rest i j).erase k, ∑ n ∈ range N, tc a D b D' n * gg i j Φ k l n D D' := by
  rw [FF, FF, sum_inner, Complex.re_sum]
  have e1 : (if a = b then a.factorial * 6 ^ a * S3 i j Φ D else 0) = ∑ k ∈ rest i j, if a = b then a.factorial * 6 ^ a * ‖mm i j Φ k D‖ ^ 2 else 0 := by
    split_ifs
    · rw [S3, mul_sum]
    · rw [sum_const_zero]
  rw [e1, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨h1, h2⟩ := mem_rest.1 hk
  have h6 := Rv_sq hij h2 h1
  have h0 : Rv i j k ⬝ᵥ Rv i j k ≠ 0 := by rw [h6]; norm_num
  rw [inner_sum, Complex.re_sum, ← add_sum_erase _ _ hk]
  congr 1
  · rw [mm, mm, mode_orth (cV_P0 h0 _) (cV_P0 h0 _), h6, ← mm]
    split_ifs with q
    · have : D = D' := by omega
      subst this
      rw [Complex.re_ofReal_mul]; congr 1
      exact inner_self_eq_norm_sq (𝕜 := ℂ) _
    · rfl
  · refine sum_congr rfl fun l hl => ?_
    have h := dist4 hij hk hl
    rw [h.cross_n hN (hs k l h) hab, Complex.re_sum]
    exact sum_congr rfl fun n _ => by rw [Complex.re_ofReal_mul]; rfl

/-! ### Exchange and contact of a pair in terms of `e_k - e_l` -/
theorem lf_Ev (k l : ι) : lf (Ev k l) = MvPolynomial.X k - MvPolynomial.X l := by
  rw [Ev, lf_add, lf_smul, lf_single, lf_single]; push_cast; rw [map_neg, map_one]; ring

theorem swap_hom {k l : ι} (h : k ≠ l) :
    (MvPolynomial.rename (Equiv.swap k l) : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ) = sbH (scM (Ev k l) (-1)) 0 := by
  refine MvPolynomial.algHom_ext fun x => ?_
  rw [MvPolynomial.rename_X, sbH_X, lf_scM, Ev_sq h, lf_Ev]
  by_cases a : x = k
  · subst a; rw [Equiv.swap_apply_left]; simp [Ev, Pi.single_apply, h]
  · by_cases b : x = l
    · subst b; rw [Equiv.swap_apply_right]; simp [Ev, Pi.single_apply, h.symm]
    · rw [Equiv.swap_apply_of_ne_of_ne a b]; simp [Ev, Pi.single_apply, a, b]

theorem Pr_P0 {k l : ι} (h : k ≠ l) : (Pr k l : Module.End ℂ (Fock ι)) = P0 (Ev k l) := by
  have : (prH k l : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ) = sbH (scM (Ev k l) 0) 0 := by
    refine MvPolynomial.algHom_ext fun x => ?_
    have h2 : (MvPolynomial.C (1/2 : ℂ) : MvPolynomial ι ℂ) * 2 = 1 := by
      rw [show (2 : MvPolynomial ι ℂ) = MvPolynomial.C 2 from rfl, ← MvPolynomial.C_mul, ← MvPolynomial.C_1]; norm_num
    rw [prH, MvPolynomial.aeval_X, sbH_X, lf_scM, Ev_sq h, lf_Ev]
    by_cases a : x = k
    · subst a
      have : (((1 - 0) / 2 * Ev x l x : ℝ) : ℂ) = 1/2 := by simp [Ev, Pi.single_apply, h]
      rw [if_pos (Or.inl rfl), this]; linear_combination (MvPolynomial.X x : MvPolynomial ι ℂ) * h2
    · by_cases b : x = l
      · subst b
        have : (((1 - 0) / 2 * Ev k x x : ℝ) : ℂ) = -(1/2) := by simp [Ev, Pi.single_apply, h.symm]
        rw [if_pos (Or.inr rfl), this, map_neg]; linear_combination (MvPolynomial.X x : MvPolynomial ι ℂ) * h2
      · rw [if_neg (by simp [a, b])]; simp [Ev, Pi.single_apply, a, b]
  rw [Pr, this, P0, Sc, Sb]
end

/-- For symmetric `ψ` the state `Φ = P_ij ψ` is unchanged when two other particles are exchanged. -/
theorem Boson.refl {N : ℕ} {ψ : Fock (Fin N)} (hψ : Boson ψ) {i j k l : Fin N} (h : Dist4 i j k l) :
    Sc (Ev k l) (-1) (Pr i j ψ) = Pr i j ψ := by
  have e := rename_prH (Equiv.swap k l) i j (show MvPolynomial (Fin N) ℂ from ψ)
  rw [Equiv.swap_apply_of_ne_of_ne h.ki.symm h.li.symm, Equiv.swap_apply_of_ne_of_ne h.kj.symm h.lj.symm, hψ (Equiv.swap k l),
    swap_hom h.kl] at e
  exact e
end VZero
