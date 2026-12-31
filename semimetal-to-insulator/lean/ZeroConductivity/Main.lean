/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroConductivity.Cuts

/-!
# Zero conductivity at strong coupling

`sigma_bound` is part (a) of Theorem 2 of the paper (`sigma_sharp`: the same with smaller numbers), `conductivity_eps` and `conductivity_zero` are part (b) in two forms.
-/

open Matrix Finset MeasureTheory Filter Topology
open scoped Kronecker ComplexOrder

namespace ZeroConductivity

section Fixed
variable {L : ℕ} [NeZero L] {e t U κ β p : ℝ}

/-- The integral of the frequency-dependent part. -/
theorem freq_int (hL : 2 ≤ L) (ht : 0 < t) (hβ : 0 < β) (hU : (1 + √2) * (3 * t) < U / 2) (hp : ∃ j : ℤ, p * β = 2 * Real.pi * j)
    (l m : Fin 2) :
    ‖∫ τ in (0 : ℝ)..β, (Complex.exp (Complex.I * p * τ) - 1) * corr (ham L t U) β τ (curJ L e t l) (curJ L e t m)‖
      ≤ 12 * e ^ 2 * t ^ 2 * L ^ 2 * Cw U (3 * t) ^ 2 * p ^ 2 / (Dl U (3 * t) ^ 3 * (1 - Real.exp (-Dl U (3 * t) * β)) ^ 2) := by
  obtain ⟨d0, _⟩ := Dl_facts (by positivity : 0 < 3 * t) hU
  set d := Dl U (3 * t)
  set C := Cw U (3 * t)
  set c : ℝ → ℂ := fun τ => corr (ham L t U) β τ (curJ L e t l) (curJ L e t m) with hc
  have cc' : Continuous c := corr_continuous _ _ _ _
  have cu : Continuous fun τ : ℝ => Complex.exp (Complex.I * p * τ) - 1 := by fun_prop
  obtain ⟨j, hj⟩ := hp
  set I := ∫ τ in (0 : ℝ)..β, (Complex.exp (Complex.I * p * τ) - 1) * c τ with hI
  -- reflect the time
  have h1 : I = ∫ τ in (0 : ℝ)..β, (Complex.exp (Complex.I * p * ((β - τ : ℝ) : ℂ)) - 1) * c τ := by
    have h2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := β)
      (fun τ : ℝ => (Complex.exp (Complex.I * p * τ) - 1) * c τ) β
    simp only [sub_self, sub_zero] at h2
    rw [hI, ← h2]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [hc]
    rw [corr_reflect]
  have h2 : 2 * I = ∫ τ in (0 : ℝ)..β, ((2 * Real.cos (p * τ) - 2 : ℝ) : ℂ) * c τ := by
    have h3 : 2 * I = I + ∫ τ in (0 : ℝ)..β, (Complex.exp (Complex.I * p * ((β - τ : ℝ) : ℂ)) - 1) * c τ := by rw [← h1]; ring
    have i1 : IntervalIntegrable (fun τ : ℝ => (Complex.exp (Complex.I * p * τ) - 1) * c τ) volume 0 β :=
      (cu.mul cc').intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun τ : ℝ => (Complex.exp (Complex.I * p * ((β - τ : ℝ) : ℂ)) - 1) * c τ) volume 0 β :=
      ((by fun_prop : Continuous fun τ : ℝ => Complex.exp (Complex.I * p * ((β - τ : ℝ) : ℂ)) - 1).mul cc').intervalIntegrable _ _
    rw [h3, hI, ← intervalIntegral.integral_add i1 i2]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    change (Complex.exp (Complex.I * p * τ) - 1) * c τ + (Complex.exp (Complex.I * p * ((β - τ : ℝ) : ℂ)) - 1) * c τ
      = ((2 * Real.cos (p * τ) - 2 : ℝ) : ℂ) * c τ
    have e1 : Complex.exp (Complex.I * p * ((β - τ : ℝ) : ℂ)) = Complex.exp (-(p * τ : ℝ) * Complex.I) := by
      have h4 : Complex.I * p * ((β - τ : ℝ) : ℂ) = -(p * τ : ℝ) * Complex.I + j * (2 * Real.pi * Complex.I) := by
        have h5 : (p : ℂ) * β = 2 * Real.pi * j := by exact_mod_cast hj
        push_cast; linear_combination Complex.I * h5
      rw [h4, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have e2 : Complex.exp (Complex.I * p * τ) = Complex.exp ((p * τ : ℝ) * Complex.I) := by congr 1; push_cast; ring
    have e3 : ((2 * Real.cos (p * τ) - 2 : ℝ) : ℂ) = Complex.exp ((p * τ : ℝ) * Complex.I) + Complex.exp (-(p * τ : ℝ) * Complex.I) - 2 := by
      rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_ofNat, Complex.two_cos]
    rw [e1, e2, e3]; ring
  have h3 : ‖2 * I‖ ≤ ∫ τ in (0 : ℝ)..β, 24 * e ^ 2 * t ^ 2 * L ^ 2 * C ^ 2 * p ^ 2 * (min τ (β - τ) ^ 2 * gw d β τ ^ 2) := by
    rw [h2]
    refine intervalIntegral.norm_integral_le_of_norm_le hβ.le (Eventually.of_forall fun τ hτ => ?_) ?_
    · have hτ' : τ ∈ Set.Icc 0 β := ⟨hτ.1.le, hτ.2⟩
      have b1 := corr_bound (e := e) hL ht hβ hτ' hU l m
      have b2 : ∀ x : ℝ, Real.cos x = Real.cos (p * τ) → |2 * Real.cos (p * τ) - 2| ≤ x ^ 2 := fun x hx => by
        have := Real.one_sub_sq_div_two_le_cos (x := x)
        rw [hx] at this
        rw [abs_le]; constructor <;> linarith [Real.cos_le_one (p * τ), sq_nonneg x]
      have b3 := b2 (p * τ) rfl
      have b4 := b2 (p * (β - τ)) (by
        rw [mul_sub, hj, show 2 * Real.pi * (j : ℝ) - p * τ = (j : ℝ) * (2 * Real.pi) - p * τ by ring, Real.cos_int_mul_two_pi_sub])
      have b5 : |2 * Real.cos (p * τ) - 2| ≤ p ^ 2 * min τ (β - τ) ^ 2 := by
        rcases min_choice τ (β - τ) with h | h <;> rw [h, ← mul_pow] <;> assumption
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ p ^ 2 * min τ (β - τ) ^ 2 * (24 * e ^ 2 * t ^ 2 * L ^ 2 * (C * gw d β τ) ^ 2) :=
            mul_le_mul b5 b1 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · exact (((((continuous_id.min (continuous_const.sub continuous_id)).pow 2).mul ((gw_continuous d β).pow 2)).const_mul _).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_left (int_min_gw d0 hβ) (by positivity))
  rw [norm_mul, Complex.norm_ofNat] at h4
  have h5 : 24 * e ^ 2 * t ^ 2 * L ^ 2 * C ^ 2 * p ^ 2 * (1 / (d ^ 3 * (1 - Real.exp (-d * β)) ^ 2))
      = 2 * (12 * e ^ 2 * t ^ 2 * L ^ 2 * C ^ 2 * p ^ 2 / (d ^ 3 * (1 - Real.exp (-d * β)) ^ 2)) := by ring
  rw [h5] at h4
  exact le_of_mul_le_mul_left h4 two_pos

/-- The static part of the formula of Kubo. -/
theorem static_eq (l m : Fin 2) : ∫ τ in (0 : ℝ)..β, corr (ham L t U) β τ (curJ L e t l) (curJ L e t m)
    = (e ^ 2 * t : ℂ) * ∑ q : ZMod L × ZMod L, ∑ k, ((del k l * del k m : ℝ) : ℂ) * mean (ham L t U) β (bondD cE dE (aS q) (nb q k))
      - (e : ℂ) ^ 2 * Q (L := L) t U β (fun b => ((del b.2 l : ℝ) : ℂ)) (fun b => ((del b.2 m : ℝ) : ℂ)) := by
  classical
  have h1 : ∫ τ in (0 : ℝ)..β, corr (ham L t U) β τ (curJ L e t l) (curJ L e t m)
      = (e * t : ℂ) ^ 2 * ∑ b : Bd L, ∑ b' : Bd L, ((del b.2 l : ℝ) : ℂ) * ((del b'.2 m : ℝ) : ℂ) * cc t U β b b' := by
    simp only [curJ_eq, corr_smul, corr_sum]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum fun b _ =>
      (continuous_finset_sum _ fun b' _ => (corr_continuous (ham L t U) (jb b) (jb b') β).const_mul _).intervalIntegrable _ _]
    push_cast
    rw [← pow_two]
    congr 1
    refine sum_congr rfl fun b _ => ?_
    rw [intervalIntegral.integral_finset_sum fun b' _ => ((corr_continuous (ham L t U) (jb b) (jb b') β).const_mul _).intervalIntegrable _ _]
    exact sum_congr rfl fun b' _ => intervalIntegral.integral_const_mul _ _
  have h2 : Q (L := L) t U β (fun b => ((del b.2 l : ℝ) : ℂ)) (fun b => ((del b.2 m : ℝ) : ℂ))
      = t * ∑ b : Bd L, ((del b.2 l * del b.2 m : ℝ) : ℂ) * Dm t U β b
        - (t : ℂ) ^ 2 * ∑ b : Bd L, ∑ b' : Bd L, ((del b.2 l : ℝ) : ℂ) * ((del b'.2 m : ℝ) : ℂ) * cc t U β b b' := by
    unfold Q
    simp only [mm, mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    · refine sum_congr rfl fun b _ => ?_
      rw [sum_eq_single b]
      · rw [if_pos rfl]; push_cast; ring
      · intro b' _ hb'; rw [if_neg (Ne.symm hb'), mul_zero]
      · simp
    · exact sum_congr rfl fun b _ => sum_congr rfl fun b' _ => by ring
  have h3 : ∑ b : Bd L, ((del b.2 l * del b.2 m : ℝ) : ℂ) * Dm t U β b
      = ∑ q : ZMod L × ZMod L, ∑ k, ((del k l * del k m : ℝ) : ℂ) * mean (ham L t U) β (bondD cE dE (aS q) (nb q k)) :=
    Fintype.sum_prod_type _
  rw [h1, h2, h3]
  ring

theorem Dl_mono {w w' : ℝ} (h0 : 0 ≤ w) (h : w ≤ w') (hU : w' ≤ U / 2) : Dl U w' ≤ Dl U w := by
  unfold Dl
  refine Real.sqrt_le_sqrt ?_
  nlinarith

/-- The formula of Kubo, divided into the frequency-dependent part and the static part. -/
theorem kub_split (l m : Fin 2) :
    kub L e t U β p l m - (e ^ 2 * t : ℂ) / (L : ℂ) ^ 2 * ∑ q : ZMod L × ZMod L, ∑ k, ((del k l * del k m : ℝ) : ℂ)
        * mean (ham L t U) β (bondD cE dE (aS q) (nb q k))
      = 1 / (L : ℂ) ^ 2 * ((∫ τ in (0 : ℝ)..β, (Complex.exp (Complex.I * p * τ) - 1) * corr (ham L t U) β τ (curJ L e t l) (curJ L e t m))
        - (e : ℂ) ^ 2 * Q (L := L) t U β (fun b => ((del b.2 l : ℝ) : ℂ)) (fun b => ((del b.2 m : ℝ) : ℂ))) := by
  have i1 : IntervalIntegrable (fun τ : ℝ => Complex.exp (Complex.I * p * τ) * corr (ham L t U) β τ (curJ L e t l) (curJ L e t m)) volume 0 β :=
    (((by fun_prop : Continuous fun τ : ℝ => Complex.exp (Complex.I * p * τ))).mul (corr_continuous _ _ _ _)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun τ : ℝ => corr (ham L t U) β τ (curJ L e t l) (curJ L e t m)) volume 0 β :=
    (corr_continuous _ _ _ _).intervalIntegrable _ _
  have h1 : ∫ τ in (0 : ℝ)..β, (Complex.exp (Complex.I * p * τ) - 1) * corr (ham L t U) β τ (curJ L e t l) (curJ L e t m)
      = (∫ τ in (0 : ℝ)..β, Complex.exp (Complex.I * p * τ) * corr (ham L t U) β τ (curJ L e t l) (curJ L e t m))
        - ∫ τ in (0 : ℝ)..β, corr (ham L t U) β τ (curJ L e t l) (curJ L e t m) := by
    rw [← intervalIntegral.integral_sub i1 i2]
    exact intervalIntegral.integral_congr fun τ _ => sub_one_mul _ _
  rw [h1, static_eq, kub]
  generalize (∫ τ in (0 : ℝ)..β, Complex.exp (Complex.I * p * τ) * corr (ham L t U) β τ (curJ L e t l) (curJ L e t m)) = a
  generalize (∑ q : ZMod L × ZMod L, ∑ k, ((del k l * del k m : ℝ) : ℂ) * mean (ham L t U) β (bondD cE dE (aS q) (nb q k))) = b
  generalize Q (L := L) t U β (fun b => ((del b.2 l : ℝ) : ℂ)) (fun b => ((del b.2 m : ℝ) : ℂ)) = c
  ring

/-- The absolute value of the prefactor. -/
theorem norm_pref (hp0 : 0 < p) (Z : ℂ) :
    ‖-((2 / (3 * √3) : ℝ) : ℂ) * (1 / p) * (1 / (L : ℂ) ^ 2 * Z)‖ = 2 / (3 * √3) * (1 / p) * (1 / (L : ℝ) ^ 2 * ‖Z‖) := by
  have h1 : ‖-((2 / (3 * √3) : ℝ) : ℂ)‖ = 2 / (3 * √3) := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2 : ‖(1 / p : ℂ)‖ = 1 / p := by rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hp0.le]
  have h3 : ‖(1 / (L : ℂ) ^ 2)‖ = 1 / (L : ℝ) ^ 2 := by rw [norm_div, norm_one, norm_pow, Complex.norm_natCast]
  rw [norm_mul, norm_mul, norm_mul, h1, h2, h3]

/-- The arithmetic of the two terms. -/
theorem pack {e t K C Ck d dk nk p X : ℝ} (hK : 0 < K) (hd : 0 < d) (hdk : 0 < dk) (hnk : 0 < nk) (hp : 0 < p) :
    2 / (3 * √3) * (1 / p) * (1 / K ^ 2 * (12 * e ^ 2 * t ^ 2 * K ^ 2 * C ^ 2 * p ^ 2 / (d ^ 3 * nk)
        + e ^ 2 * (60 * t ^ 2 * K ^ 3 * X * Ck ^ 2 / (dk * nk))))
      = e ^ 2 / nk * (8 / √3 * (t ^ 2 * C ^ 2 / d ^ 3) * p + 40 / √3 * (t ^ 2 * Ck ^ 2 / dk) * (K * X / p)) := by
  have q30 : 0 < √3 := by positivity
  field_simp; ring

/-- The bound of Theorem 2 (a) with smaller numbers than in the paper: `8/√3` for `8√3` and `40/√3` for `24√3`. -/
theorem sigma_sharp (hL : 2 ≤ L) (ht : 0 < t) (hκ : 0 ≤ κ) (hβ : 0 < β) (hp0 : 0 < p) (hp : ∃ j : ℤ, p * β = 2 * Real.pi * j)
    (hU : (1 + √2) * (3 * t * Real.exp κ) < U / 2) (l m : Fin 2) :
    ‖sigma L e t U β p l m‖ ≤ e ^ 2 / (1 - Real.exp (-Dl U (3 * t * Real.exp κ) * β)) ^ 2
      * (8 / √3 * (t ^ 2 * Cw U (3 * t) ^ 2 / Dl U (3 * t) ^ 3) * p
        + 40 / √3 * (t ^ 2 * Cw U (3 * t * Real.exp κ) ^ 2 / Dl U (3 * t * Real.exp κ)) * (L * Real.exp (-(2 * κ * (L - 1))) / p)) := by
  have hw : 0 < 3 * t * Real.exp κ := by positivity
  have hE : 1 ≤ Real.exp κ := Real.one_le_exp hκ
  have hww : 3 * t ≤ 3 * t * Real.exp κ := le_mul_of_one_le_right (by positivity) hE
  have s2 : 0 < √2 := by positivity
  have hU0 : (1 + √2) * (3 * t) < U / 2 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hww (by positivity)) hU
  obtain ⟨dk0, _⟩ := Dl_facts hw hU
  obtain ⟨d0, _⟩ := Dl_facts (by positivity : 0 < 3 * t) hU0
  have hmono : Dl U (3 * t * Real.exp κ) ≤ Dl U (3 * t) := Dl_mono (by positivity) hww (by nlinarith)
  have f1 := freq_int (e := e) hL ht hβ hU0 hp l m
  have f2 := static_bound hL ht hκ hβ hU l m
  rw [sigma, kub_split, norm_pref hp0]
  generalize (∫ τ in (0 : ℝ)..β, (Complex.exp (Complex.I * p * τ) - 1) * corr (ham L t U) β τ (curJ L e t l) (curJ L e t m)) = I1 at f1 ⊢
  generalize Q (L := L) t U β (fun b => ((del b.2 l : ℝ) : ℂ)) (fun b => ((del b.2 m : ℝ) : ℂ)) = Q1 at f2 ⊢
  generalize Dl U (3 * t * Real.exp κ) = dk at *
  generalize Cw U (3 * t * Real.exp κ) = Ck at *
  generalize Dl U (3 * t) = d at *
  generalize Cw U (3 * t) = C at *
  have hX0 : 0 < Real.exp (-(2 * κ * ((L : ℝ) - 1))) := Real.exp_pos _
  generalize Real.exp (-(2 * κ * ((L : ℝ) - 1))) = X at *
  have k1 : Real.exp (-dk * β) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have k2 : Real.exp (-d * β) ≤ Real.exp (-dk * β) := Real.exp_le_exp.2 (by nlinarith)
  have nk0 : 0 < (1 - Real.exp (-dk * β)) ^ 2 := pow_pos (by linarith) 2
  have nk1 : (1 - Real.exp (-dk * β)) ^ 2 ≤ (1 - Real.exp (-d * β)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  generalize (1 - Real.exp (-dk * β)) ^ 2 = nk at *
  have L0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have g1 : ‖I1 - (e : ℂ) ^ 2 * Q1‖
      ≤ 12 * e ^ 2 * t ^ 2 * L ^ 2 * C ^ 2 * p ^ 2 / (d ^ 3 * nk) + e ^ 2 * (60 * t ^ 2 * L ^ 3 * X * Ck ^ 2 / (dk * nk)) := by
    refine (norm_sub_le _ _).trans (add_le_add (f1.trans ?_) ?_)
    · exact div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left nk1 (by positivity))
    · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_left f2 (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g1 (by positivity)) (by positivity)).trans_eq (pack L0 d0 dk0 nk0 hp0)

/-- **Theorem 2 (a)**, the bound on the finite torus: `Δ = Dl U (3t)`, `C = Cw U (3t)`, and `Δ_κ`, `C_κ` with `3 t e^κ` instead of `3t`. -/
theorem sigma_bound (hL : 2 ≤ L) (ht : 0 < t) (hκ : 0 ≤ κ) (hβ : 0 < β) (hp0 : 0 < p) (hp : ∃ j : ℤ, p * β = 2 * Real.pi * j)
    (hU : (1 + √2) * (3 * t * Real.exp κ) < U / 2) (l m : Fin 2) :
    ‖sigma L e t U β p l m‖ ≤ e ^ 2 / (1 - Real.exp (-Dl U (3 * t * Real.exp κ) * β)) ^ 2
      * (8 * √3 * (t ^ 2 * Cw U (3 * t) ^ 2 / Dl U (3 * t) ^ 3) * p
        + 24 * √3 * (t ^ 2 * Cw U (3 * t * Real.exp κ) ^ 2 / Dl U (3 * t * Real.exp κ)) * (L * Real.exp (-(2 * κ * (L - 1))) / p)) := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have q3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have q30 : 0 < √3 := by positivity
  have d0 : 0 ≤ Dl U (3 * t) := Real.sqrt_nonneg _
  have d1 : 0 ≤ Dl U (3 * t * Real.exp κ) := Real.sqrt_nonneg _
  have i1 : 8 / √3 ≤ 8 * √3 := by rw [div_le_iff₀ q30]; linarith
  have i2 : 40 / √3 ≤ 24 * √3 := by rw [div_le_iff₀ q30]; linarith
  refine (sigma_sharp hL ht hκ hβ hp0 hp hU l m).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right i1 (by positivity)) hp0.le
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right i2 (by positivity)) (by positivity)

end Fixed

/-! ### The three limits -/

/-- The inverse temperatures for which `p` is a frequency of Matsubara. -/
def Mats (p : ℝ) : Set ℝ := {β | ∃ j : ℤ, p * β = 2 * Real.pi * j}

/-- A number `κ > 0` with room. -/
theorem exists_kappa {t U : ℝ} (hU : 6 * (1 + √2) * t < U) : ∃ κ > 0, (1 + √2) * (3 * t * Real.exp κ) < U / 2 := by
  have c : Continuous fun κ : ℝ => (1 + √2) * (3 * t * Real.exp κ) := by fun_prop
  have h : ∀ᶠ κ in 𝓝[>] (0 : ℝ), (1 + √2) * (3 * t * Real.exp κ) < U / 2 :=
    ((c.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simp only [Real.exp_zero, mul_one]; linarith))
  obtain ⟨κ, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨κ, h2, h1⟩

/-- For large tori the conductivity is at most a constant times the frequency, uniformly in the temperature. -/
theorem sigma_limsup {t U : ℝ} (e : ℝ) (ht : 0 < t) (hU : 6 * (1 + √2) * t < U) :
    ∃ A > 0, ∃ β0 > 0, ∀ p > 0, ∀ β ≥ β0, β ∈ Mats p → ∀ᶠ L in atTop, ∀ [NeZero L], ∀ l m, ‖sigma L e t U β p l m‖ ≤ A * p := by
  obtain ⟨κ, hκ, hUκ⟩ := exists_kappa hU
  have hw : 0 < 3 * t * Real.exp κ := by positivity
  obtain ⟨dk0, _⟩ := Dl_facts hw hUκ
  set dk := Dl U (3 * t * Real.exp κ)
  set a := 8 * √3 * (t ^ 2 * Cw U (3 * t) ^ 2 / Dl U (3 * t) ^ 3)
  set b := 24 * √3 * (t ^ 2 * Cw U (3 * t * Real.exp κ) ^ 2 / dk)
  have hd : 0 ≤ Dl U (3 * t) := Real.sqrt_nonneg _
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  set n1 := (1 - Real.exp (-1)) ^ 2 with hn1
  have e1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have n10 : 0 < n1 := pow_pos (by linarith) 2
  refine ⟨e ^ 2 / n1 * (a + 1) + 1, by positivity, 1 / dk, by positivity, fun p hp β hβ hM => ?_⟩
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  -- the second term vanishes for `L → ∞`
  have lim : Tendsto (fun L : ℕ => b * ((L : ℝ) * Real.exp (-(2 * κ * (L - 1))) / p)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℕ => (L : ℝ) * Real.exp (-(2 * κ) * L)) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
        (by positivity : 0 < 2 * κ))
      have h2 := this.const_mul (1 / (2 * κ))
      rw [mul_zero] at h2
      refine h2.congr fun L => ?_
      simp only [Function.comp, pow_one]
      field_simp
    have h3 := h1.const_mul (b * Real.exp (2 * κ) / p)
    rw [mul_zero] at h3
    refine h3.congr fun L => ?_
    rw [show -(2 * κ * ((L : ℝ) - 1)) = 2 * κ + -(2 * κ) * L by ring, Real.exp_add]; ring
  filter_upwards [lim.eventually (ge_mem_nhds hp), eventually_ge_atTop 2] with L h1 hL _ l m
  refine (sigma_bound hL ht hκ.le hβ0 hp hM hUκ l m).trans ?_
  have hn : n1 ≤ (1 - Real.exp (-dk * β)) ^ 2 := by
    have : Real.exp (-dk * β) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by
      have h2 := mul_le_mul_of_nonneg_left hβ dk0.le
      rw [mul_one_div_cancel dk0.ne'] at h2; linarith)
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2 : e ^ 2 / (1 - Real.exp (-dk * β)) ^ 2 ≤ e ^ 2 / n1 := div_le_div_of_nonneg_left (sq_nonneg _) n10 hn
  have h3 : a * p + b * ((L : ℝ) * Real.exp (-(2 * κ * (L - 1))) / p) ≤ (a + 1) * p := by linarith
  have h4 : 0 ≤ a * p + b * ((L : ℝ) * Real.exp (-(2 * κ * (L - 1))) / p) := by positivity
  calc _ ≤ e ^ 2 / n1 * ((a + 1) * p) := mul_le_mul h2 h3 h4 (by positivity)
    _ ≤ _ := by nlinarith

/-- **Theorem 2 (b), first form.**  Let `U > 6 (1 + √2) t`.  For every `ε > 0` the conductivity of the honeycomb Hubbard model at density
one is at most `ε`, if first the frequency is small enough, then the inverse temperature large enough, then the torus large enough. -/
theorem conductivity_eps {t U : ℝ} (e : ℝ) (ht : 0 < t) (hU : 6 * (1 + √2) * t < U) :
    ∀ ε > 0, ∃ p0 > 0, ∀ p, 0 < p → p < p0 → ∃ β0, ∀ β ≥ β0, β ∈ Mats p → ∃ L0, ∀ L ≥ L0, ∀ [NeZero L], ∀ l m,
      ‖sigma L e t U β p l m‖ ≤ ε := by
  intro ε hε
  obtain ⟨A, hA, β0, _, h⟩ := sigma_limsup e ht hU
  refine ⟨ε / A, by positivity, fun p hp hp0 => ⟨β0, fun β hβ hM => ?_⟩⟩
  obtain ⟨L0, h1⟩ := eventually_atTop.1 (h p hp β hβ hM)
  refine ⟨L0, fun L hL _ l m => (h1 L hL l m).trans ?_⟩
  rw [lt_div_iff₀ hA] at hp0
  linarith

/-- **Theorem 2 (b), second form.**  Let `U > 6 (1 + √2) t`.  Take the upper limit of `|σ_{lm}|` for tori of growing size, then the upper
limit for the temperature going to zero (through the temperatures for which `p` is a Matsubara frequency), then let the frequency go to
zero from above: the result is exactly zero.  (`‖·‖ₑ` is the absolute value as an element of `[0, ∞]`; the torus has `n + 1` cells in both
directions.) -/
theorem conductivity_zero {t U : ℝ} (e : ℝ) (ht : 0 < t) (hU : 6 * (1 + √2) * t < U) (l m : Fin 2) :
    Tendsto (fun p : ℝ => limsup (fun β : ℝ => limsup (fun n : ℕ => ‖sigma (n + 1) e t U β p l m‖ₑ) atTop) (atTop ⊓ 𝓟 (Mats p)))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A, hA, β0, _, h⟩ := sigma_limsup e ht hU
  have up : ∀ p > 0, limsup (fun β : ℝ => limsup (fun n : ℕ => ‖sigma (n + 1) e t U β p l m‖ₑ) atTop) (atTop ⊓ 𝓟 (Mats p))
      ≤ ENNReal.ofReal (A * p) := by
    intro p hp
    refine limsup_le_of_le (by isBoundedDefault) ?_
    rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop β0] with β hβ hM
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (h p hp β hβ hM)] with n hn
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hn l m)
  have lim : Tendsto (fun p : ℝ => ENNReal.ofReal (A * p)) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous fun p : ℝ => ENNReal.ofReal (A * p) := ENNReal.continuous_ofReal.comp (by fun_prop)
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with p hp using up p hp

/-- **Theorem 2 (b), third form.**  If the limits "size to infinity", then "temperature to zero", then "frequency to zero" of the
conductivity exist, the last one is zero. -/
theorem conductivity_limits {t U : ℝ} (e : ℝ) (ht : 0 < t) (hU : 6 * (1 + √2) * t < U) (l m : Fin 2) {s1 : ℝ → ℝ → ℂ} {s2 : ℝ → ℂ} {s : ℂ}
    (h1 : ∀ p > 0, ∀ β > 0, β ∈ Mats p → Tendsto (fun n : ℕ => sigma (n + 1) e t U β p l m) atTop (𝓝 (s1 p β)))
    (h2 : ∀ p > 0, Tendsto (s1 p) (atTop ⊓ 𝓟 (Mats p)) (𝓝 (s2 p))) (h3 : Tendsto s2 (𝓝[>] 0) (𝓝 s)) : s = 0 := by
  obtain ⟨A, hA, β0, hβ0, h⟩ := sigma_limsup e ht hU
  have k1 : ∀ p > 0, ∀ β ≥ β0, β ∈ Mats p → ‖s1 p β‖ ≤ A * p := fun p hp β hβ hM =>
    le_of_tendsto (h1 p hp β (lt_of_lt_of_le hβ0 hβ) hM).norm
      (((tendsto_add_atTop_nat 1).eventually (h p hp β hβ hM)).mono fun n hn => hn l m)
  have k2 : ∀ p > 0, ‖s2 p‖ ≤ A * p := fun p hp => by
    haveI : (atTop ⊓ 𝓟 (Mats p)).NeBot := by
      rw [inf_principal_neBot_iff]
      intro S hS
      obtain ⟨b, hb⟩ := mem_atTop_sets.1 hS
      obtain ⟨j, hj⟩ := exists_nat_ge (b * p / (2 * Real.pi))
      refine ⟨2 * Real.pi * j / p, hb _ ?_, ⟨j, by push_cast; field_simp⟩⟩
      rw [le_div_iff₀ hp]
      rw [div_le_iff₀ (by positivity)] at hj
      linarith
    refine le_of_tendsto (h2 p hp).norm ?_
    rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop β0] with β hβ hM using k1 p hp β hβ hM
  have k3 : ‖s‖ ≤ 0 := by
    have lim : Tendsto (fun p : ℝ => A * p) (𝓝[>] 0) (𝓝 0) := by
      have c : Continuous fun p : ℝ => A * p := by fun_prop
      have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    refine le_of_tendsto_of_tendsto h3.norm lim ?_
    filter_upwards [self_mem_nhdsWithin] with p hp using k2 p hp
  exact norm_le_zero_iff.1 k3

end ZeroConductivity
