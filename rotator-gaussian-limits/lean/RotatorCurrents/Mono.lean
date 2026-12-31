/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Spin
import RotatorCurrents.Ginibre
import RotatorCurrents.Ends

/-! # The means increase with the couplings

Expand only the exponential of the added couplings `c`: the sum over currents for `b + c` is a sum over multigraphs with weights `c` of sums over currents for `b`
with shifted charges. With `r` and `-r` taken together the comparison is Ginibre's inequality. -/

set_option linter.unusedSectionVars false

open Finset MeasureTheory
open scoped Classical Nat

namespace RotatorCurrents

noncomputable section

variable {V E₀ : Type*} [Fintype V] [Fintype E₀] {src tgt : E₀ → V} {b c : E₀ → ℝ}

/-- `Z_s` for the couplings `b + c` through `Z` for the couplings `b`. -/
theorem added_couplings (b c : E₀ → ℝ) (s : V → ℤ) :
    HasSum (fun n => ∑ g : Fin n → E₀, wt c g * ∑ a : Fin n → Bool, Zc src tgt b (s - div (posOf src tgt g) a)) (Zc src tgt (fun e => b e + c e) s) := by
  let X : (E₀ → ℝ) → (V → ℝ) → ℝ := fun b θ => ∑ e, b e * Real.cos (θ (src e) - θ (tgt e))
  let u : (V → ℤ) → (V → ℝ) → ℂ := fun s θ => ((Real.exp (X b θ) : ℝ) : ℂ) * Complex.exp (Complex.I * ∑ v, (s v : ℂ) * (θ v : ℂ))
  let F : ℕ → (V → ℝ) → ℂ := fun n θ => (X c θ : ℂ) ^ n / (n !) * u s θ
  let B : ℝ := Real.exp (∑ e, |b e|)
  let C : ℕ → ℝ := fun n => (∑ e, |c e|) ^ n / (n !) * B
  have hX : ∀ b θ, |X b θ| ≤ ∑ e, |b e| := fun b θ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  have hu : ∀ s θ, ‖u s θ‖ ≤ B := fun s θ => by
    have : Complex.I * ∑ v, (s v : ℂ) * (θ v : ℂ) = ((∑ v, (s v : ℝ) * θ v : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [u]; rw [norm_mul, this, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hX b θ))
  have hF : ∀ n θ, ‖F n θ‖ ≤ C n := fun n θ => by
    simp only [F, C]
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs]
    exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hX c θ) n) (by positivity)) (hu s θ) (norm_nonneg _) (by positivity)
  have cX : ∀ b, Continuous (X b) := fun b => by fun_prop
  have cu : ∀ s, Continuous (u s) := fun s => by fun_prop
  have hI : ∀ n, Integrable (F n) (angles V) := fun n =>
    Integrable.of_bound (by fun_prop : Continuous (F n)).aestronglyMeasurable (C n) (ae_of_all _ (hF n))
  have hS : Summable fun n => ∫ θ, ‖F n θ‖ ∂(angles V) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun θ => norm_nonneg _) (fun n => ?_)
      (((Real.summable_pow_div_factorial (∑ e, |c e|)).mul_right B).mul_left ((angles V).real Set.univ))
    refine (integral_mono (hI n).norm (integrable_const (C n)) (hF n)).trans (le_of_eq ?_)
    rw [integral_const, smul_eq_mul]
  have h1 := hasSum_integral_of_summable_integral_norm hI hS
  have h2 : spinZ src tgt (fun e => b e + c e) s = ∫ θ, ∑' n, F n θ ∂(angles V) := by
    unfold spinZ
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp only [F, u, tsum_mul_right]
    have e1 : ∑ e, (b e + c e) * Real.cos (θ (src e) - θ (tgt e)) = X c θ + X b θ := by
      simp only [X, ← sum_add_distrib]; exact sum_congr rfl fun e _ => by ring
    have e2 : Complex.exp (X c θ : ℂ) = ∑' n : ℕ, (X c θ : ℂ) ^ n / (n !) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    rw [e1, Real.exp_add, Complex.ofReal_mul, Complex.ofReal_exp (X c θ), e2, mul_assoc]
  have h3 : ∀ n, ∫ θ, F n θ ∂(angles V) = ((2 * Real.pi : ℝ) : ℂ) ^ Fintype.card V
      * ((∑ g : Fin n → E₀, wt c g * ∑ a : Fin n → Bool, Zc src tgt b (s - div (posOf src tgt g) a) : ℝ) : ℂ) := by
    intro n
    have e1 : ∀ θ, F n θ = ∑ f : Fin n → E₀, ∑ a : Fin n → Bool, ((wt c f : ℝ) : ℂ) * u (s - div (posOf src tgt f) a) θ := by
      intro θ
      simp only [F, X, u]
      rw [energy_pow, Finset.sum_div, sum_mul]
      refine sum_congr rfl fun f _ => ?_
      rw [Finset.sum_div, sum_mul]
      refine sum_congr rfl fun a _ => ?_
      have e3 : Complex.exp (Complex.I * ∑ v, ((s - div (posOf src tgt f) a) v : ℂ) * (θ v : ℂ))
          = Complex.exp (-(Complex.I * ∑ v, (div (posOf src tgt f) a v : ℂ) * (θ v : ℂ))) * Complex.exp (Complex.I * ∑ v, (s v : ℂ) * (θ v : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        simp only [Pi.sub_apply, Int.cast_sub, sub_mul, sum_sub_distrib]
        ring
      rw [e3, wt]
      push_cast; ring
    have ci : ∀ (k : V → ℤ) (r : ℂ), Integrable (fun θ : V → ℝ => r * u k θ) (angles V) := fun k r =>
      (Integrable.of_bound (cu k).aestronglyMeasurable B (ae_of_all _ (hu k))).const_mul r
    simp only [e1]
    rw [integral_finsetSum _ fun f _ => integrable_finsetSum _ fun a _ => ci _ _]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [integral_finsetSum _ fun a _ => ci _ _, mul_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [integral_const_mul]
    have e4 : ∫ θ, u (s - div (posOf src tgt f) a) θ ∂(angles V) = spinZ src tgt b (s - div (posOf src tgt f) a) := rfl
    rw [e4, spin_integral]
    push_cast; ring
  rw [← h2, spin_integral] at h1
  simp only [h3] at h1
  have h4 : ((2 * Real.pi : ℝ) : ℂ) ^ Fintype.card V ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0))
  rw [hasSum_mul_left_iff h4] at h1
  exact Complex.hasSum_ofReal.1 h1

lemma ginibre_Z (hb : ∀ e, 0 ≤ b e) (s r : V → ℤ) :
    2 * (Zc src tgt b s * Zc src tgt b r) ≤ (Zc src tgt b (s + r) + Zc src tgt b (s - r)) * Zc src tgt b 0 := by
  have h0 := Zc_zero_pos (src := src) (tgt := tgt) hb
  have g := ginibre (src := src) (tgt := tgt) hb s r
  unfold corr at g
  rw [div_mul_div_comm, ← add_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) h0] at g
  refine le_of_mul_le_mul_right (a := Zc src tgt b 0) ?_ h0
  calc _ ≤ _ := g
    _ = _ := by ring

lemma Zc_neg (s : V → ℤ) : Zc src tgt b (-s) = Zc src tgt b s := by unfold Zc; simp only [card_orient_neg]

/-- **All means increase with the couplings.** -/
theorem corr_mono {b' : E₀ → ℝ} (hb : ∀ e, 0 ≤ b e) (h : ∀ e, b e ≤ b' e) (s : V → ℤ) : corr src tgt b s ≤ corr src tgt b' s := by
  have hb' : ∀ e, 0 ≤ b' e := fun e => (hb e).trans (h e)
  have e0 : (fun e => b e + (b' e - b e)) = b' := funext fun e => by ring
  have H1 := (added_couplings (src := src) (tgt := tgt) b (fun e => b' e - b e) s).mul_right (Zc src tgt b 0)
  have H2 := (added_couplings (src := src) (tgt := tgt) b (fun e => b' e - b e) 0).mul_left (Zc src tgt b s)
  rw [e0] at H1 H2
  unfold corr
  rw [div_le_div_iff₀ (Zc_zero_pos hb) (Zc_zero_pos hb')]
  refine hasSum_le (fun n => ?_) H2 H1
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun g _ => ?_
  have h1 : ∑ a : Fin n → Bool, Zc src tgt b s * Zc src tgt b (0 - div (posOf src tgt g) a) ≤ ∑ a : Fin n → Bool, Zc src tgt b (s - div (posOf src tgt g) a) * Zc src tgt b 0 := by
    have sw : ∑ a : Fin n → Bool, Zc src tgt b (s - div (posOf src tgt g) a) * Zc src tgt b 0 = ∑ a : Fin n → Bool, Zc src tgt b (s + div (posOf src tgt g) a) * Zc src tgt b 0 := by
      refine sum_nbij' (fun a e => !a e) (fun a e => !a e) (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (fun a _ => by simp) (fun a _ => by simp) fun a _ => ?_
      rw [div_not, ← sub_eq_add_neg]
    have h2 : 2 * ∑ a : Fin n → Bool, Zc src tgt b s * Zc src tgt b (0 - div (posOf src tgt g) a)
        ≤ ∑ a : Fin n → Bool, Zc src tgt b (s - div (posOf src tgt g) a) * Zc src tgt b 0 + ∑ a : Fin n → Bool, Zc src tgt b (s + div (posOf src tgt g) a) * Zc src tgt b 0 := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun a _ => ?_
      rw [zero_sub, Zc_neg]
      have := ginibre_Z (src := src) (tgt := tgt) hb s (div (posOf src tgt g) a)
      linarith
    rw [← sw] at h2; linarith
  have h3 := mul_le_mul_of_nonneg_left h1 (wt_nonneg (b := fun e => b' e - b e) (fun e => sub_nonneg.2 (h e)) g)
  rw [← mul_sum, ← sum_mul] at h3
  calc _ = _ := by ring
    _ ≤ _ := h3
    _ = _ := by ring

end

end RotatorCurrents
