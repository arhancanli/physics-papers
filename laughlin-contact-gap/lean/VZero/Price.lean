/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VZero.Gauss

/-! Prices.  At a point `y` the number of particles in the coherent state is at most `1 +` the contacts (`P1`), two points: `P2`.
Averages over the position of the pair (translation invariance of Lebesgue measure) and over the relative coordinates (Gaussian weights)
give `price3` and `price4`: the weights of three and four particles are bounded by `|Φ|²` and the contacts of the other particles. -/

namespace VZero
open Finset Matrix MeasureTheory Real
open scoped ComplexConjugate InnerProductSpace

section abs
variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [DecidableEq κ]

theorem sum_sq (s : Finset κ) (x : κ → E) :
    ‖∑ k ∈ s, x k‖ ^ 2 = ∑ k ∈ s, ‖x k‖ ^ 2 + ∑ k ∈ s, ∑ l ∈ s.erase k, (⟪x k, x l⟫_ℂ).re := by
  have h : ‖∑ k ∈ s, x k‖ ^ 2 = (⟪∑ k ∈ s, x k, ∑ k ∈ s, x k⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  rw [h, sum_inner, Complex.re_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [inner_sum, Complex.re_sum, ← add_sum_erase _ _ hk]
  congr 1
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

/-- From `|∑ x_k - p|² ≥ 0`. -/
theorem price_one (s : Finset κ) (x : κ → E) (p : E) (n : κ → ℝ) (c : κ → κ → ℝ) (h1 : ∀ k ∈ s, ‖x k‖ ^ 2 ≤ n k)
    (h2 : ∀ k ∈ s, (⟪x k, p⟫_ℂ).re = n k) (h3 : ∀ k ∈ s, ∀ l ∈ s.erase k, (⟪x k, x l⟫_ℂ).re ≤ c k l) :
    ∑ k ∈ s, n k ≤ ‖p‖ ^ 2 + ∑ k ∈ s, ∑ l ∈ s.erase k, c k l := by
  have a := norm_sub_sq (𝕜 := ℂ) (∑ k ∈ s, x k) p
  have b : RCLike.re ⟪∑ k ∈ s, x k, p⟫_ℂ = ∑ k ∈ s, n k := by
    rw [sum_inner]; show Complex.re _ = _; rw [Complex.re_sum]; exact sum_congr rfl h2
  have c1 : ∑ k ∈ s, ‖x k‖ ^ 2 ≤ ∑ k ∈ s, n k := sum_le_sum h1
  have c2 : ∑ k ∈ s, ∑ l ∈ s.erase k, (⟪x k, x l⟫_ℂ).re ≤ ∑ k ∈ s, ∑ l ∈ s.erase k, c k l :=
    sum_le_sum fun k hk => sum_le_sum (h3 k hk)
  rw [b, sum_sq] at a
  nlinarith [sq_nonneg ‖∑ k ∈ s, x k - p‖]

/-- From `|∑ (x_k - y_k)|² ≥ 0`. -/
theorem price_two (s : Finset κ) (x y : κ → E) (p : E) (n m : κ → ℝ) (c : κ → κ → ℝ) (h1 : ∀ k ∈ s, ‖x k‖ ^ 2 ≤ n k)
    (h2 : ∀ k ∈ s, (⟪x k, p⟫_ℂ).re = n k) (h3 : ∀ k ∈ s, ∀ l ∈ s.erase k, (⟪x k, x l⟫_ℂ).re ≤ c k l) (h1' : ∀ k ∈ s, ‖y k‖ ^ 2 ≤ m k)
    (h2' : ∀ k ∈ s, (⟪y k, p⟫_ℂ).re = m k) (h3' : ∀ k ∈ s, ∀ l ∈ s.erase k, (⟪y k, y l⟫_ℂ).re ≤ c k l) :
    ∑ k ∈ s, ∑ l ∈ s.erase k, (⟪x k, y l⟫_ℂ).re ≤ 2 * ‖p‖ ^ 2 + 3 * ∑ k ∈ s, ∑ l ∈ s.erase k, c k l := by
  have a := price_one s x p n c h1 h2 h3
  have b := price_one s y p m c h1' h2' h3'
  have d := sum_sq s (fun k => x k - y k)
  have d0 : 0 ≤ ‖∑ k ∈ s, (x k - y k)‖ ^ 2 := sq_nonneg _
  have e1 : ∑ k ∈ s, ‖x k - y k‖ ^ 2 ≤ 2 * ∑ k ∈ s, n k + 2 * ∑ k ∈ s, m k := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun k hk => ?_
    have := parallelogram_law_with_norm ℂ (x k) (y k)
    nlinarith [h1 k hk, h1' k hk, mul_self_nonneg ‖x k + y k‖]
  have sw : ∑ k ∈ s, ∑ l ∈ s.erase k, (⟪y k, x l⟫_ℂ).re = ∑ k ∈ s, ∑ l ∈ s.erase k, (⟪x k, y l⟫_ℂ).re := by
    rw [sum_comm' (t' := s) (s' := fun l => s.erase l) (by intro a b; simp only [mem_erase]; tauto)]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [← inner_conj_symm, Complex.conj_re]
  have e2 : ∑ k ∈ s, ∑ l ∈ s.erase k, (⟪x k - y k, x l - y l⟫_ℂ).re = ∑ k ∈ s, ∑ l ∈ s.erase k, (⟪x k, x l⟫_ℂ).re
      + ∑ k ∈ s, ∑ l ∈ s.erase k, (⟪y k, y l⟫_ℂ).re - ∑ k ∈ s, ∑ l ∈ s.erase k, (⟪y k, x l⟫_ℂ).re
      - ∑ k ∈ s, ∑ l ∈ s.erase k, (⟪x k, y l⟫_ℂ).re := by
    simp only [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [inner_sub_left, inner_sub_right, inner_sub_right]; simp only [Complex.sub_re]; ring
  have c2 : ∑ k ∈ s, ∑ l ∈ s.erase k, (⟪x k, x l⟫_ℂ).re ≤ ∑ k ∈ s, ∑ l ∈ s.erase k, c k l :=
    sum_le_sum fun k hk => sum_le_sum (h3 k hk)
  have c3 : ∑ k ∈ s, ∑ l ∈ s.erase k, (⟪y k, y l⟫_ℂ).re ≤ ∑ k ∈ s, ∑ l ∈ s.erase k, c k l :=
    sum_le_sum fun k hk => sum_le_sum (h3' k hk)
  rw [e2, sw] at d
  linarith

/-- Comparison of integrals after a translation. -/
theorem shift_int {L G : ℂ → ℝ} (hL : Integrable L) (hG : Integrable G) (r : ℂ) (h : ∀ t, L t ≤ G (t + r)) : ∫ t, L t ≤ ∫ t, G t :=
  (integral_mono hL (hG.comp_add_right r) h).trans_eq (integral_add_right_eq_self G r)
end abs

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Several evaluations in orthogonal directions -/
/-- The projection on `v`. -/
noncomputable def Kk (v : ι → ℝ) : Matrix ι ι ℝ := (1 / (v ⬝ᵥ v)) • vecMulVec v v
omit [DecidableEq ι] in
theorem Kk_apply (v : ι → ℝ) (x y : ι) : Kk v x y = 1 / (v ⬝ᵥ v) * (v x * v y) := by
  rw [Kk, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
theorem scM_zero (v : ι → ℝ) : scM v 0 = 1 - Kk v := by rw [scM, sub_zero]; rfl
omit [DecidableEq ι] in
theorem Kk_mulVec {v w : ι → ℝ} (h : v ⬝ᵥ w = 0) : Kk v *ᵥ w = 0 := by
  ext x
  rw [mulVec, dotProduct]
  have : ∀ y, Kk v x y * w y = 1 / (v ⬝ᵥ v) * v x * (v y * w y) := fun y => by rw [Kk_apply]; ring
  rw [sum_congr rfl fun y _ => this y, ← mul_sum]
  rw [show ∑ y, v y * w y = 0 from h, mul_zero]; rfl
omit [DecidableEq ι] in
theorem Kk_mul {v w : ι → ℝ} (h : v ⬝ᵥ w = 0) : Kk v * Kk w = 0 := by
  ext x y
  rw [Matrix.mul_apply]
  have : ∀ z, Kk v x z * Kk w z y = 1 / (v ⬝ᵥ v) * v x * (1 / (w ⬝ᵥ w)) * w y * (v z * w z) := fun z => by rw [Kk_apply, Kk_apply]; ring
  rw [sum_congr rfl fun z _ => this z, ← mul_sum]
  rw [show ∑ y, v y * w y = 0 from h, mul_zero]; rfl

theorem ev_ev {v u : ι → ℝ} (h : v ⬝ᵥ u = 0) (t r : ℂ) (f : Fock ι) :
    ev v t (ev u r f) = Sb (1 - (Kk v + Kk u)) (fun x => t * v x + r * u x) f := by
  have h' : u ⬝ᵥ v = 0 := by rw [dotProduct_comm]; exact h
  have e : scM u 0 * scM v 0 = 1 - (Kk v + Kk u) := by
    rw [scM_zero, scM_zero, sub_mul, mul_sub, mul_sub, Kk_mul h', one_mul, one_mul, mul_one, sub_zero]; abel
  have e2 : scM u 0 *ᵥ v = v := by rw [scM_zero, Matrix.sub_mulVec, one_mulVec, Kk_mulVec h', sub_zero]
  rw [ev, ev, Sb_Sb, e]; congr 2; funext x; rw [shift, e2]
theorem ev_ev_ev {w v u : ι → ℝ} (h1 : w ⬝ᵥ v = 0) (h2 : w ⬝ᵥ u = 0) (h3 : v ⬝ᵥ u = 0) (p t r : ℂ) (f : Fock ι) :
    ev w p (ev v t (ev u r f)) = Sb (1 - (Kk w + Kk v + Kk u)) (fun x => p * w x + t * v x + r * u x) f := by
  have h1' : v ⬝ᵥ w = 0 := by rw [dotProduct_comm]; exact h1
  have h2' : u ⬝ᵥ w = 0 := by rw [dotProduct_comm]; exact h2
  have e0 : (Kk v + Kk u) * Kk w = 0 := by rw [add_mul, Kk_mul h1', Kk_mul h2', add_zero]
  have e : (1 - (Kk v + Kk u)) * scM w 0 = 1 - (Kk w + Kk v + Kk u) := by
    rw [scM_zero, sub_mul, mul_sub, mul_sub, e0, one_mul, one_mul, mul_one, sub_zero]; abel
  have e2 : (1 - (Kk v + Kk u)) *ᵥ w = w := by
    rw [Matrix.sub_mulVec, one_mulVec, Matrix.add_mulVec, Kk_mulVec h1', Kk_mulVec h2', add_zero, sub_zero]
  rw [ev_ev h3, ev, Sb_Sb, e]; congr 2; funext x; rw [shift, e2]; ring

theorem ev_comm {v u : ι → ℝ} (h : v ⬝ᵥ u = 0) (t r : ℂ) (f : Fock ι) : ev v t (ev u r f) = ev u r (ev v t f) := by
  rw [ev_ev h, ev_ev (by rw [dotProduct_comm]; exact h), add_comm (Kk v)]; congr 2; funext x; ring

theorem cV_pow_ev {v w : ι → ℝ} (hv : v ⬝ᵥ v ≠ 0) (h : v ⬝ᵥ w = 0) (t : ℂ) (m : ℕ) (f : Fock ι) :
    (cV w ^ m) (ev v t f) = ev v t ((cV w ^ m) f) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => rw [pow_succ, Module.End.mul_apply, cV_ev_orth hv h, ih, Module.End.mul_apply]
theorem dV_pow_ev {v w : ι → ℝ} (hv : v ⬝ᵥ v ≠ 0) (h : v ⬝ᵥ w = 0) (t : ℂ) (m : ℕ) (f : Fock ι) :
    ev v t ((dV w ^ m) f) = (dV w ^ m) (ev v t f) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => rw [pow_succ, Module.End.mul_apply, ih, ev_dV_orth hv h, Module.End.mul_apply]
theorem cV_dV_pow_orth {v w : ι → ℝ} (h : v ⬝ᵥ w = 0) (m : ℕ) (f : Fock ι) : cV v ((dV w ^ m) f) = (dV w ^ m) (cV v f) := by
  cases m with
  | zero => rfl
  | succ m => rw [cV_dV_pow, h]; simp
theorem cV_pow_comm (v w : ι → ℝ) (a b : ℕ) (f : Fock ι) : (cV v ^ a) ((cV w ^ b) f) = (cV w ^ b) ((cV v ^ a) f) := by
  have h : Commute (cV v) (cV w) := LinearMap.ext fun f => cV_comm v w f
  exact LinearMap.congr_fun (h.pow_pow a b).eq f

/-! ### Coherent projectors of two particles -/
theorem ev_qv {u v : ι → ℝ} (hu : u ⬝ᵥ u ≠ 0) (h : u ⬝ᵥ v = 0) (y w : ℂ) (M : ℕ) (f : Fock ι) :
    ev u y (qv v w M f) = qv v w M (ev u y f) := by
  rw [qv, qv, map_smul, map_sum]
  congr 1
  exact sum_congr rfl fun m _ => by rw [map_smul, dV_pow_ev hu h, ev_comm h]
theorem cV_qv {u v : ι → ℝ} (hv : v ⬝ᵥ v ≠ 0) (h : u ⬝ᵥ v = 0) (w : ℂ) (M m : ℕ) (f : Fock ι) :
    (cV u ^ m) (qv v w M f) = qv v w M ((cV u ^ m) f) := by
  have h' : v ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact h
  have e : ∀ f, cV u (qv v w M f) = qv v w M (cV u f) := fun f => by
    rw [qv, qv, map_smul, map_sum]
    congr 1
    exact sum_congr rfl fun m _ => by rw [map_smul, cV_dV_pow_orth h, cV_ev_orth hv h']
  induction m generalizing f with
  | zero => rfl
  | succ m ih => rw [pow_succ, Module.End.mul_apply, e, ih, Module.End.mul_apply]

theorem qv_cross {u v : ι → ℝ} (hu : u ⬝ᵥ u ≠ 0) (hv : v ⬝ᵥ v ≠ 0) (h : u ⬝ᵥ v = 0) {M : ℕ} {f : Fock ι} (hM : Deg M f) (y w : ℂ) :
    (⟪qv u y M f, qv v w M f⟫_ℂ).re
      = Real.exp (-(u ⬝ᵥ u) * ‖y‖ ^ 2) * Real.exp (-(v ⬝ᵥ v) * ‖w‖ ^ 2) * ‖ev v w (ev u y f)‖ ^ 2 := by
  have hk : ∀ m, M ≤ m → (cV u ^ m) (qv v w M f) = 0 := fun m hm => by rw [cV_qv hv h, hM.eq_zero hm]; simp [qv]
  have hd : Deg M (ev u y f) := Deg.sb _ _ hM
  have e1 : ⟪ev v w (ev u y f), ev v w (ev u y f)⟫_ℂ = ((‖ev v w (ev u y f)‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [qv_inner hu hk, ev_qv hu h, ← inner_conj_symm, qv_inner hv (fun m hm => hd.eq_zero hm v), e1, ← Complex.ofReal_mul,
    Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- The direction of the particle `k`. -/
def sg (k : ι) : ι → ℝ := Pi.single k 1
omit [Fintype ι] in
theorem sg_apply (k x : ι) : sg k x = if x = k then 1 else 0 := by rw [sg, Pi.single_apply]
theorem sg_dot (k : ι) (w : ι → ℝ) : sg k ⬝ᵥ w = w k := by rw [sg, single_dotProduct, one_mul]
omit [Fintype ι] in
theorem Ev_val (k l x : ι) : Ev k l x = sg k x - sg l x := by simp only [Ev, sg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
omit [Fintype ι] in
theorem Rv_val (i j k x : ι) : Rv i j k x = sg i x + sg j x - 2 * sg k x := by
  simp only [Rv, sg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
omit [Fintype ι] in
theorem Qv_val (i j k l x : ι) : Qv i j k l x = sg i x + sg j x + sg k x - 3 * sg l x := by
  simp only [Qv, sg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem sg_sq (k : ι) : sg k ⬝ᵥ sg k = 1 := by rw [sg_dot, sg_apply, if_pos rfl]
theorem sg_ne (k : ι) : sg k ⬝ᵥ sg k ≠ 0 := by rw [sg_sq]; exact one_ne_zero
theorem sg_orth {k l : ι} (h : k ≠ l) : sg k ⬝ᵥ sg l = 0 := by rw [sg_dot, sg_apply, if_neg h]

/-- Both particles at the same point `y`: this lies in the contact state of the pair. -/
theorem contact_ev {k l : ι} (h : k ≠ l) (y : ℂ) (f : Fock ι) : ev (sg l) y (ev (sg k) y f) = ev (sg k + sg l) y (Pr k l f) := by
  have o : (sg k + sg l) ⬝ᵥ Ev k l = 0 := by
    rw [add_dotProduct, sg_dot, sg_dot, Ev_val, Ev_val, sg_apply, sg_apply, sg_apply, sg_apply]; simp [h, h.symm]
  have n2 : (sg k + sg l) ⬝ᵥ (sg k + sg l) = 2 := by
    rw [add_dotProduct, sg_dot, sg_dot, Pi.add_apply, Pi.add_apply, sg_apply, sg_apply, sg_apply, sg_apply]; simp [h, h.symm]; norm_num
  rw [Pr_P0 h, ← ev_zero, ev_ev (sg_orth h.symm), ev_ev o]
  have e : Kk (sg l) + Kk (sg k) = Kk (sg k + sg l) + Kk (Ev k l) := by
    ext x z
    simp only [Matrix.add_apply, Kk_apply, sg_sq, n2, Ev_sq h, Pi.add_apply, Ev_val]; ring
  rw [e]; congr 2; funext x; simp only [Pi.add_apply]; push_cast; ring

theorem contact_le {k l : ι} (h : k ≠ l) (y : ℂ) (f : Fock ι) :
    Real.exp (-1 * ‖y‖ ^ 2) * Real.exp (-1 * ‖y‖ ^ 2) * ‖ev (sg l) y (ev (sg k) y f)‖ ^ 2 ≤ ‖Pr k l f‖ ^ 2 := by
  have n2 : (sg k + sg l) ⬝ᵥ (sg k + sg l) = 2 := by
    rw [add_dotProduct, sg_dot, sg_dot, Pi.add_apply, Pi.add_apply, sg_apply, sg_apply, sg_apply, sg_apply]; simp [h, h.symm]; norm_num
  have := ev_norm_le (v := sg k + sg l) (by rw [n2]; norm_num) y (Pr k l f)
  rw [n2] at this
  rw [contact_ev h, ← Real.exp_add, show -1 * ‖y‖ ^ 2 + -1 * ‖y‖ ^ 2 = -2 * ‖y‖ ^ 2 by ring]
  exact this

theorem P1_data (s : Finset ι) {M : ℕ} {p : Fock ι} (hM : Deg M p) (y : ℂ) :
    (∀ k ∈ s, ‖qv (sg k) y M p‖ ^ 2 ≤ Real.exp (-1 * ‖y‖ ^ 2) * ‖ev (sg k) y p‖ ^ 2)
    ∧ (∀ k ∈ s, (⟪qv (sg k) y M p, p⟫_ℂ).re = Real.exp (-1 * ‖y‖ ^ 2) * ‖ev (sg k) y p‖ ^ 2)
    ∧ ∀ k ∈ s, ∀ l ∈ s.erase k, (⟪qv (sg k) y M p, qv (sg l) y M p⟫_ℂ).re ≤ ‖Pr k l p‖ ^ 2 := by
  refine ⟨fun k _ => ?_, fun k _ => ?_, fun k _ l hl => ?_⟩
  · have := qv_norm (v := sg k) (by rw [sg_sq]; exact one_pos) M y p
    rwa [sg_sq] at this
  · rw [qv_inner (sg_ne k) (fun m hm => hM.eq_zero hm _), sg_sq, Complex.re_ofReal_mul]
    congr 1; exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  · have h := (mem_erase.1 hl).1.symm
    rw [qv_cross (sg_ne k) (sg_ne l) (sg_orth h) hM, sg_sq, sg_sq]
    exact contact_le h y p

/-- **One point:** the density at `y` is at most `1 +` contacts. -/
theorem P1 (s : Finset ι) (p : Fock ι) (y : ℂ) :
    ∑ k ∈ s, Real.exp (-1 * ‖y‖ ^ 2) * ‖ev (sg k) y p‖ ^ 2 ≤ ‖p‖ ^ 2 + ∑ k ∈ s, ∑ l ∈ s.erase k, ‖Pr k l p‖ ^ 2 := by
  obtain ⟨M, hM⟩ := exists_deg p
  obtain ⟨h1, h2, h3⟩ := P1_data s hM y
  exact price_one s _ p _ _ h1 h2 h3

/-- **Two points.** -/
theorem P2 (s : Finset ι) (p : Fock ι) (y w : ℂ) :
    ∑ k ∈ s, ∑ l ∈ s.erase k, Real.exp (-1 * ‖y‖ ^ 2) * Real.exp (-1 * ‖w‖ ^ 2) * ‖ev (sg l) w (ev (sg k) y p)‖ ^ 2
      ≤ 2 * ‖p‖ ^ 2 + 3 * ∑ k ∈ s, ∑ l ∈ s.erase k, ‖Pr k l p‖ ^ 2 := by
  obtain ⟨M, hM⟩ := exists_deg p
  obtain ⟨h1, h2, h3⟩ := P1_data s hM y
  obtain ⟨h1', h2', h3'⟩ := P1_data s hM w
  refine le_trans (le_of_eq ?_) (price_two s _ _ p _ _ _ h1 h2 h3 h1' h2' h3')
  refine sum_congr rfl fun k _ => sum_congr rfl fun l hl => ?_
  rw [qv_cross (sg_ne k) (sg_ne l) (sg_orth (mem_erase.1 hl).1.symm) hM, sg_sq, sg_sq]
end
end VZero
