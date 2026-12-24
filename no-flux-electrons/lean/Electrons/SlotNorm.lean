/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.ManySlots
import Electrons.SourceDomination
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The trace over electrons and storage of `m` slots is `Tr (Wop ^ m)`, and the bound for the slot operator

* `trace_slots`; `pow_domination`: `|Tr W(d)^m| ≤ exp (m Ω/2 ∑ |h|²) |Tr W(1,0)^m|` for every `m`;
* `slot_norm`: if `W(d)` is self-adjoint, then `‖W(d)‖ ≤ exp (Ω/2 ∑ |h|²) ‖W(1,0)‖` (operator norm): paper, equation (5.3), with `N` steps.
-/

open Matrix Finset
open scoped ComplexConjugate

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section trace
variable {Λ A₀ U B : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A₀] [LinearOrder A₀] [Fintype U] [Fintype B]
  (g : U → ℝ) (w : U → U → ℝ) (p q' : B → Λ) (s : B → ℝ) (κ : FreeAlgebra ℝ (Ext A₀ U × Ext A₀ U)) (d : B → ℂ × ℂ)

/-- The weights of `m` slots: words do not couple different slots. -/
def gm (m : ℕ) : Fin m × U → ℝ := fun k => g k.2
def wm (m : ℕ) : Fin m × U → Fin m × U → ℝ := fun k l => if k.1 = l.1 then w k.2 l.2 else 0

theorem sum_wm {E : Type} [AddCommMonoid E] [Module ℂ E] (m : ℕ) (F : Fin m × U → Fin m × U → E) :
    ∑ k, ∑ l, (wm w m k l : ℂ) • F k l = ∑ j, ∑ k, ∑ l, (w k l : ℂ) • F (j, k) (j, l) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type, sum_eq_single j]
  · refine sum_congr rfl fun l _ => ?_
    unfold wm; rw [ite_eq_left rfl]
  · intro j' _ hj; exact sum_eq_zero fun l _ => by unfold wm; rw [ite_eq_right (Ne.symm hj), Complex.ofReal_zero, zero_smul]
  · intro h; exact absurd (mem_univ _) h

theorem Sk_slots (m : ℕ) (x y : Λ) (s : ℝ) (v : ℂ × ℂ) : Sk (st (A₀ := A₀)) (gm g m) (wm w m) x y s v = ∑ j : Fin m, Sk (fun k τ => st (fj j k) τ) g w x y s v := by
  have h1 : hh (st (A₀ := A₀)) (gm g m) v.1 x y = ∑ j : Fin m, hh (fun k τ => st (fj j k) τ) g v.1 x y := by
    unfold hh; rw [Fintype.sum_prod_type]; rfl
  have h2 : ∀ x : Λ, Dm (st (A₀ := A₀)) (wm w m) x = ∑ j : Fin m, Dm (fun k τ => st (fj j k) τ) w x := fun x => by
    unfold Dm; rw [sum_wm, smul_sum]; rfl
  have h3 : ∀ x : Λ, Dp (st (A₀ := A₀)) (wm w m) x = ∑ j : Fin m, Dp (fun k τ => st (fj j k) τ) w x := fun x => by
    unfold Dp; rw [sum_wm, smul_sum, ← sum_neg_distrib]; rfl
  unfold Sk src
  rw [h1, h2, h2, h3, h3]
  simp only [smul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_neg_distrib]

/-- **The trace over electrons and storage is a trace over the electrons.** -/
theorem trace_slots (m : ℕ) : SS st (gm g m) (wm w m) p q' s (κs κ m * filA A₀ (Fin m × U)) d = trace (Wop g w p q' s κ d ^ m) := by
  rw [← slots]
  unfold SS TT
  have h1 : ∑ i, Sk (st (A₀ := A₀)) (gm g m) (wm w m) (p i) (q' i) (s i) (d i) = Ss g w p q' s d m := by
    unfold Ss; rw [sum_comm]; exact sum_congr rfl fun i _ => Sk_slots g w m _ _ _ _
  rw [h1, Rho_mul, rho_fil, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (jE _ _ _)ᴴ]

theorem Om_gm (m : ℕ) : Om (gm g m) (wm w m) = m * Om g w := by
  unfold Om
  rw [Fintype.sum_prod_type]
  have h1 : ∀ j : Fin m, ∑ k, ∑ l : Fin m × U, wm w m (j, k) l ^ 2 / (gm g m (j, k) * gm g m l) = ∑ k, ∑ l, w k l ^ 2 / (g k * g l) := fun j => by
    refine sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type, sum_eq_single j]
    · refine sum_congr rfl fun l _ => ?_
      unfold wm gm; rw [ite_eq_left rfl]
    · intro j' _ hj; exact sum_eq_zero fun l _ => by unfold wm; rw [ite_eq_right (Ne.symm hj)]; simp
    · intro h; exact absurd (mem_univ _) h
  rw [sum_congr rfl fun j _ => h1 j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

variable {g w κ d} [Nonempty A₀]
theorem pow_domination (hg : ∀ k, 0 < g k) (hw : ∀ k l, w l k = -w k l) {R : Matrix A₀ A₀ ℝ} (hR : R * Rᵀ = 1) (hph : PHsym (RE R) κ)
    {ι : Type} (K : ι → Cut p q' s) (cov : ∀ i, ∃ k, (K k).C.side i = 0) (hd : ∀ i, Complex.normSq (d i).1 = 1) (m : ℕ) :
    ‖trace (Wop g w p q' s κ d ^ m)‖ ≤ Real.exp (m * (Om g w / 2 * ∑ i, Complex.normSq (d i).2)) * ‖trace (Wop g w p q' s κ (fun _ => (1, 0)) ^ m)‖ := by
  haveI : Nonempty (Ext A₀ (Fin m × U)) := ‹Nonempty A₀›.map el
  have h1 := source_domination (Λ := Λ) (m := st) (g := gm g m) (w := wm w m) (κ := κs κ m * filA A₀ (Fin m × U)) (fun k => hg _)
    (fun k l => by unfold wm; by_cases h : k.1 = l.1
                   · rw [ite_eq_left h, ite_eq_left h.symm, hw]
                   · rw [ite_eq_right h, ite_eq_right (Ne.symm h), neg_zero]) (fun k l => st_ne (by simp)) (hRE R) (RE_orth hR)
    ((PHsym.list _ fun j => PHsym_Fr (fun a b h => (Prod.mk.inj h).2) hph).mul (PHsym.list _ fun k => ph_fil k)) K cov hd
  rw [trace_slots, trace_slots, Om_gm] at h1
  rw [show (m : ℝ) * (Om g w / 2 * ∑ i, Complex.normSq (d i).2) = m * Om g w / 2 * ∑ i, Complex.normSq (d i).2 by ring]
  exact h1
end trace

/-! ### From traces of powers to the operator norm -/
section norm
open scoped Matrix.Norms.L2Operator
variable {n : Type} [Fintype n] [DecidableEq n]

theorem ev_le_norm (A : Matrix n n ℂ) (ψ : n → ℂ) : (ev (A *ᵥ ψ) 1).re ≤ ‖A‖ ^ 2 * (ev ψ 1).re := by
  have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 ψ)
  have e : ∀ φ : n → ℂ, (ev φ 1).re = ‖(WithLp.toLp 2 φ : EuclideanSpace ℂ n)‖ ^ 2 := fun φ => by
    rw [ev_one, EuclideanSpace.norm_sq_eq]; exact sum_congr rfl fun i _ => Complex.normSq_eq_norm_sq _
  rw [e, e, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem norm_le_of_ev {A : Matrix n n ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ ψ : n → ℂ, (ev (A *ᵥ ψ) 1).re ≤ c ^ 2 * (ev ψ 1).re) : ‖A‖ ≤ c := by
  have e : ∀ φ : n → ℂ, (ev φ 1).re = ‖(WithLp.toLp 2 φ : EuclideanSpace ℂ n)‖ ^ 2 := fun φ => by
    rw [ev_one, EuclideanSpace.norm_sq_eq]; exact sum_congr rfl fun i _ => Complex.normSq_eq_norm_sq _
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  have h1 := h (WithLp.ofLp x)
  rw [e, e, ← mul_pow] at h1
  exact le_of_sq_le_sq h1 (mul_nonneg hc (norm_nonneg _))

/-- The operator norm is at most the Hilbert-Schmidt norm. -/
theorem norm_sq_le_trace (A : Matrix n n ℂ) : ‖A‖ ^ 2 ≤ (trace (Aᴴ * A)).re := by
  have h0 : 0 ≤ (trace (Aᴴ * A)).re := by
    unfold trace; rw [Complex.re_sum]
    exact sum_nonneg fun i _ => by
      have h := ev_sq_nonneg (Pi.single i (1 : ℂ) : n → ℂ) A
      have e : ev (Pi.single i 1 : n → ℂ) (Aᴴ * A) = (Aᴴ * A) i i := by
        unfold ev
        rw [show (star (Pi.single i 1 : n → ℂ)) = Pi.single i 1 by
          funext j; by_cases hj : j = i
          · subst hj; simp
          · simp [hj], single_one_dotProduct, mulVec_single_one]; rfl
      rwa [e] at h
  have h1 : ‖A‖ ≤ Real.sqrt (trace (Aᴴ * A)).re := by
    refine norm_le_of_ev (Real.sqrt_nonneg _) fun ψ => ?_
    rw [Real.sq_sqrt h0, ev_one]
    have h2 : (trace (Aᴴ * A)).re = ∑ i, ∑ j, Complex.normSq (A i j) := by
      unfold trace; rw [Complex.re_sum, sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [diag_apply, mul_apply, Complex.re_sum]
      exact sum_congr rfl fun i _ => by rw [conjTranspose_apply, ← Complex.ofReal_re (Complex.normSq (A i j)), Complex.normSq_eq_conj_mul_self]; rfl
    rw [h2, sum_mul]
    refine sum_le_sum fun i _ => ?_
    have h3 := cs (fun j => star (A i j)) ψ
    have h4 : star (fun j => star (A i j)) ⬝ᵥ ψ = (A *ᵥ ψ) i := by unfold mulVec dotProduct; exact sum_congr rfl fun j _ => by simp
    rw [h4, ev_one] at h3
    simpa using h3
  calc ‖A‖ ^ 2 ≤ Real.sqrt (trace (Aᴴ * A)).re ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = _ := Real.sq_sqrt h0

theorem trace_le_norm (A : Matrix n n ℂ) : ‖trace A‖ ≤ Fintype.card n * ‖A‖ := by
  unfold trace
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ i, ‖A i i‖ ≤ ‖A‖ := fun i => by
    have h1 := ev_le_norm A (Pi.single i 1)
    rw [ev_one, ev_one] at h1
    have h2 : Complex.normSq (A i i) ≤ ∑ j, Complex.normSq ((A *ᵥ Pi.single i 1) j) := by
      have := single_le_sum (f := fun j => Complex.normSq ((A *ᵥ Pi.single i 1) j)) (fun j _ => Complex.normSq_nonneg _) (mem_univ i)
      simpa [mulVec_single_one] using this
    have h3 : ∑ j, Complex.normSq ((Pi.single i 1 : n → ℂ) j) = 1 := by
      rw [sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (mem_univ _) h
    rw [h3, mul_one] at h1
    rw [Complex.normSq_eq_norm_sq] at h2
    exact le_of_sq_le_sq (h2.trans h1) (norm_nonneg _)
  calc ∑ i, ‖A.diag i‖ ≤ ∑ _i : n, ‖A‖ := sum_le_sum fun i _ => h i
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- If `|Tr A^m| ≤ e^{m c} |Tr B^m|` for all `m` and `A` is self-adjoint, then `‖A‖ ≤ e^c ‖B‖`. -/
theorem norm_of_traces {A C : Matrix n n ℂ} (hA : A.IsHermitian) {c : ℝ} (h : ∀ m : ℕ, ‖trace (A ^ m)‖ ≤ Real.exp (m * c) * ‖trace (C ^ m)‖) :
    ‖A‖ ≤ Real.exp c * ‖C‖ := by
  by_contra hlt
  rw [not_le] at hlt
  set b := Real.exp c * ‖C‖ with hb
  have hb0 : 0 ≤ b := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hA0 : 0 < ‖A‖ := lt_of_le_of_lt hb0 hlt
  have key : ∀ k : ℕ, ‖A‖ ^ 2 ^ (k + 1) ≤ Fintype.card n * b ^ 2 ^ (k + 1) := fun k => by
    have h1 : ‖A ^ 2 ^ k‖ = ‖A‖ ^ 2 ^ k := by
      have := IsSelfAdjoint.nnnorm_pow_two_pow (x := A) hA k
      exact congrArg NNReal.toReal this
    have h2 := norm_sq_le_trace (A ^ 2 ^ k)
    have h3 : (A ^ 2 ^ k)ᴴ * A ^ 2 ^ k = A ^ 2 ^ (k + 1) := by rw [conjTranspose_pow, hA.eq, ← pow_add, pow_succ]; congr 1; ring
    rw [h3, h1, ← pow_mul, ← pow_succ] at h2
    calc ‖A‖ ^ 2 ^ (k + 1) ≤ (trace (A ^ 2 ^ (k + 1))).re := h2
      _ ≤ ‖trace (A ^ 2 ^ (k + 1))‖ := Complex.re_le_norm _
      _ ≤ Real.exp ((2 ^ (k + 1) : ℕ) * c) * ‖trace (C ^ 2 ^ (k + 1))‖ := h _
      _ ≤ Real.exp ((2 ^ (k + 1) : ℕ) * c) * (Fintype.card n * ‖C‖ ^ 2 ^ (k + 1)) := by
          refine mul_le_mul_of_nonneg_left ((trace_le_norm _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))) (Real.exp_pos _).le
          exact norm_pow_le' C (by positivity)
      _ = _ := by rw [hb, mul_pow, ← Real.exp_nat_mul]; ring
  by_cases hb1 : b = 0
  · have := key 0
    rw [hb1, zero_pow (by positivity), mul_zero] at this
    exact absurd this (not_le.2 (pow_pos hA0 _))
  · have hbp : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb1)
    have hr : 1 < ‖A‖ / b := (one_lt_div hbp).2 hlt
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (Fintype.card n : ℝ) hr
    have h1 := key N
    have h2 : (‖A‖ / b) ^ 2 ^ (N + 1) ≤ Fintype.card n := by rw [div_pow, div_le_iff₀ (pow_pos hbp _)]; exact h1
    have h3 : (‖A‖ / b) ^ N ≤ (‖A‖ / b) ^ 2 ^ (N + 1) := pow_le_pow_right₀ hr.le ((Nat.lt_two_pow_self (n := N)).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ N)))
    linarith

variable {Λ A₀ U B : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A₀] [LinearOrder A₀] [Fintype U] [Fintype B] [Nonempty A₀]
  {g : U → ℝ} {w : U → U → ℝ} {p q' : B → Λ} {s : B → ℝ} {κ : FreeAlgebra ℝ (Ext A₀ U × Ext A₀ U)} {d : B → ℂ × ℂ}
/-- **The bound for one slot** (paper, equation (5.3)): the operator norm with sources in any gauge field is at most `exp (Ω/2 ∑ |h|²)` times the
norm WITHOUT field and sources. -/
theorem slot_norm (hg : ∀ k, 0 < g k) (hw : ∀ k l, w l k = -w k l) {R : Matrix A₀ A₀ ℝ} (hR : R * Rᵀ = 1) (hph : PHsym (RE R) κ)
    {ι : Type} (K : ι → Cut p q' s) (cov : ∀ i, ∃ k, (K k).C.side i = 0) (hd : ∀ i, Complex.normSq (d i).1 = 1) (hsa : (Wop g w p q' s κ d).IsHermitian) :
    ‖Wop g w p q' s κ d‖ ≤ Real.exp (Om g w / 2 * ∑ i, Complex.normSq (d i).2) * ‖Wop g w p q' s κ fun _ => (1, 0)‖ :=
  norm_of_traces hsa fun m => pow_domination p q' s hg hw hR hph K cov hd m
end norm
end EF
