/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pairs.PairWord

/-!
# `kappa = ℓ J₀ (1 - eta)`, and the operator inequality for a function on the blocks (paper, equations (kappa) and (op2))

`sq_double`: `∬ f(t - t') dt dt'` over the square of the slot is `2 ∫₀^ℓ ∫₀^s f(u) du ds` for even `f`.
`kap_bounds`: `ℓ J₀ - Ck ≤ kap ℓ rho ≤ ℓ J₀` with a number `Ck` of the block.
`op2`: (op) with `h_b = lam (f_x - e^{iA} f_y)`, divided by `ℓ`.
-/

open Matrix Finset GD MeasureTheory
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section double
variable {f : ℝ → ℝ} (hf : Continuous f)
include hf

theorem ii (a b : ℝ) : IntervalIntegrable f volume a b := hf.intervalIntegrable a b
theorem prim_cont : Continuous fun s : ℝ => ∫ u in (0 : ℝ)..s, f u := intervalIntegral.continuous_primitive (fun a b => ii hf a b) 0
/-- The double integral over the square of the slot. -/
theorem sq_double (he : ∀ u, f (-u) = f u) {ℓ : ℝ} (hℓ : 0 < ℓ) : ∫ p in Sq ℓ, f (p.1 - p.2) = 2 * ∫ s in (0 : ℝ)..ℓ, ∫ u in (0 : ℝ)..s, f u := by
  have hl : -(ℓ / 2) ≤ ℓ / 2 := by linarith
  have hint : IntegrableOn (fun p : ℝ × ℝ => f (p.1 - p.2)) (Set.Ioo (-(ℓ / 2)) (ℓ / 2) ×ˢ Set.Ioo (-(ℓ / 2)) (ℓ / 2)) (volume.prod volume) := by
    refine ((hf.comp (continuous_fst.sub continuous_snd)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hodd : ∀ t : ℝ, ∫ u in (0 : ℝ)..(-t), f u = -∫ u in (0 : ℝ)..t, f u := fun t => by
    have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := t) f
    simp only [he, neg_zero] at h1
    rw [h1, intervalIntegral.integral_symm]
  have inner : ∀ x : ℝ, ∫ y in Set.Ioo (-(ℓ / 2)) (ℓ / 2), f (x - y) = (∫ u in (0 : ℝ)..(x + ℓ / 2), f u) + ∫ u in (0 : ℝ)..(ℓ / 2 - x), f u := fun x => by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hl, intervalIntegral.integral_comp_sub_left, sub_neg_eq_add,
      ← intervalIntegral.integral_interval_sub_left (ii hf 0 (x + ℓ / 2)) (ii hf 0 (x - ℓ / 2)), show x - ℓ / 2 = -(ℓ / 2 - x) by ring, hodd, sub_neg_eq_add]
  unfold Sq
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint]
  simp only [inner]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hl]
  have hc := prim_cont hf
  have i1 : IntervalIntegrable (fun x : ℝ => ∫ u in (0 : ℝ)..(x + ℓ / 2), f u) volume (-(ℓ / 2)) (ℓ / 2) := (hc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x : ℝ => ∫ u in (0 : ℝ)..(ℓ / 2 - x), f u) volume (-(ℓ / 2)) (ℓ / 2) := (hc.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_comp_add_right fun s => ∫ u in (0 : ℝ)..s, f u,
    intervalIntegral.integral_comp_sub_left fun s => ∫ u in (0 : ℝ)..s, f u]
  rw [show -(ℓ / 2) + ℓ / 2 = 0 by ring, show ℓ / 2 + ℓ / 2 = ℓ by ring, show ℓ / 2 - ℓ / 2 = 0 by ring, show ℓ / 2 - -(ℓ / 2) = ℓ by ring, two_mul]

/-- What is missing in a finite slot. -/
theorem slot_loss (h0 : ∀ u, 0 ≤ f u) {N b : ℝ} (hN : 0 ≤ N) (hb : 0 < b) (h1 : ∀ u, 0 ≤ u → f u ≤ N * Real.exp (-b * u)) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ℓ * (∫ u in Set.Ioi (0 : ℝ), f u) - N / b ^ 2 ≤ ∫ s in (0 : ℝ)..ℓ, ∫ u in (0 : ℝ)..s, f u ∧ ∫ s in (0 : ℝ)..ℓ, ∫ u in (0 : ℝ)..s, f u ≤ ℓ * ∫ u in Set.Ioi (0 : ℝ), f u := by
  have hexp : ∀ s : ℝ, IntegrableOn (fun u => N * Real.exp (-b * u)) (Set.Ioi s) := fun s => (exp_neg_integrableOn_Ioi s hb).const_mul _
  have hfi : IntegrableOn f (Set.Ioi 0) := by
    refine (hexp 0).mono' hf.aestronglyMeasurable.restrict ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun u hu => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 u)]; exact h1 u (le_of_lt hu)
  have key : ∀ s, 0 ≤ s → (∫ u in Set.Ioi (0 : ℝ), f u) - N / b * Real.exp (-b * s) ≤ ∫ u in (0 : ℝ)..s, f u ∧ ∫ u in (0 : ℝ)..s, f u ≤ ∫ u in Set.Ioi (0 : ℝ), f u := fun s hs => by
    have h2 := intervalIntegral.integral_interval_add_Ioi hfi (hfi.mono_set (Set.Ioi_subset_Ioi hs))
    have h3 : 0 ≤ ∫ u in Set.Ioi s, f u := integral_nonneg fun u => h0 u
    have h4 : ∫ u in Set.Ioi s, f u ≤ ∫ u in Set.Ioi s, N * Real.exp (-b * u) :=
      setIntegral_mono_on (hfi.mono_set (Set.Ioi_subset_Ioi hs)) (hexp s) measurableSet_Ioi fun u hu => h1 u (hs.trans (le_of_lt hu))
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -b < 0)] at h4
    have h5 : N * (-Real.exp (-b * s) / -b) = N / b * Real.exp (-b * s) := by rw [neg_div_neg_eq]; ring
    rw [h5] at h4
    constructor <;> linarith
  have hc := prim_cont hf
  set I := ∫ u in Set.Ioi (0 : ℝ), f u
  constructor
  · have h2 : ∫ s in (0 : ℝ)..ℓ, (I - N / b * Real.exp (-b * s)) ≤ ∫ s in (0 : ℝ)..ℓ, ∫ u in (0 : ℝ)..s, f u :=
      intervalIntegral.integral_mono_on hℓ.le (Continuous.intervalIntegrable (by fun_prop) _ _) (hc.intervalIntegrable _ _) fun s hs => (key s hs.1).1
    have h3 : ∫ s in (0 : ℝ)..ℓ, Real.exp (-b * s) ≤ 1 / b := by
      rw [intervalIntegral.integral_of_le hℓ.le]
      have h4 : ∫ s in Set.Ioc 0 ℓ, Real.exp (-b * s) ≤ ∫ s in Set.Ioi (0 : ℝ), Real.exp (-b * s) :=
        setIntegral_mono_set (exp_neg_integrableOn_Ioi 0 hb) (Filter.Eventually.of_forall fun s => (Real.exp_pos _).le) (Set.Ioc_subset_Ioi_self).eventuallyLE
      rw [integral_exp_mul_Ioi (by linarith : -b < 0), mul_zero, Real.exp_zero, neg_div_neg_eq] at h4
      exact h4
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul] at h2
    have h5 : N / b * ∫ s in (0 : ℝ)..ℓ, Real.exp (-b * s) ≤ N / b ^ 2 := by
      calc _ ≤ N / b * (1 / b) := mul_le_mul_of_nonneg_left h3 (div_nonneg hN hb.le)
        _ = _ := by field_simp
    linarith
  · have h2 : ∫ s in (0 : ℝ)..ℓ, ∫ u in (0 : ℝ)..s, f u ≤ ∫ _s in (0 : ℝ)..ℓ, I :=
      intervalIntegral.integral_mono_on hℓ.le (hc.intervalIntegrable _ _) intervalIntegrable_const fun s hs => (key s hs.1).2
    rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2
end double

namespace PB
variable {A J : Type} [Fintype A] [LinearOrder A] [Fintype J] {κ : FreeAlgebra ℝ (A × A)} {ω : J → A → ℝ} (B : PB κ ω)

/-- The loss at the ends of a slot: a number of the block. -/
def Ck : ℝ := 2 * (Fintype.card J * (Fintype.card J * (qq ω ^ 4 / (2 * B.g) ^ 2)))
/-- **`ℓ J₀ - Ck ≤ kap ≤ ℓ J₀`** (paper: `kappa = ℓ J₀ (1 - eta)`, `0 ≤ eta ≤ C/ℓ`). -/
theorem kap_bounds {ℓ : ℝ} (hℓ : 0 < ℓ) : ℓ * B.J0 - B.Ck ≤ kap ℓ B.rho ∧ kap ℓ B.rho ≤ ℓ * B.J0 := by
  have hb : 0 < 2 * B.g := by have := B.g_pos; linarith
  have key : ∀ i j, 2 * (ℓ * (∫ u in Set.Ioi (0 : ℝ), B.rho i j u ^ 2) - qq ω ^ 4 / (2 * B.g) ^ 2) ≤ ∫ p in Sq ℓ, B.rho i j (p.1 - p.2) ^ 2 ∧
      ∫ p in Sq ℓ, B.rho i j (p.1 - p.2) ^ 2 ≤ 2 * (ℓ * ∫ u in Set.Ioi (0 : ℝ), B.rho i j u ^ 2) := fun i j => by
    have hc : Continuous fun u => B.rho i j u ^ 2 := (B.rho_cont i j).pow 2
    have h1 := sq_double hc (fun u => by rw [B.rho_neg]) hℓ
    have h2 := slot_loss hc (fun u => sq_nonneg _) (N := qq ω ^ 4) (by positivity) hb (fun u hu => by
      rw [← abs_of_nonneg (sq_nonneg (B.rho i j u)), abs_pow]
      calc _ ≤ (qq ω ^ 2 * Real.exp (-(B.g * |u|))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (B.rho_le i j u) 2
        _ = _ := by rw [mul_pow, abs_of_nonneg hu, ← Real.exp_nat_mul, ← pow_mul]; congr 2; push_cast; ring) hℓ
    rw [h1]; exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  unfold kap J0 Ck
  have e1 : ∀ c : ℝ, (Fintype.card J : ℝ) * (Fintype.card J * c) = ∑ _i : J, ∑ _j : J, c := fun c => by simp [sum_const, nsmul_eq_mul]
  rw [e1]
  constructor
  · calc _ = ∑ i, ∑ j, 2 * (ℓ * (∫ u in Set.Ioi (0 : ℝ), B.rho i j u ^ 2) - qq ω ^ 4 / (2 * B.g) ^ 2) := by
          simp only [mul_sum, sum_sub_distrib, mul_sub]; congr 1; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      _ ≤ _ := sum_le_sum fun i _ => sum_le_sum fun j _ => (key i j).1
  · calc _ ≤ ∑ i, ∑ j, 2 * (ℓ * ∫ u in Set.Ioi (0 : ℝ), B.rho i j u ^ 2) := sum_le_sum fun i _ => sum_le_sum fun j _ => (key i j).2
      _ = _ := by simp only [mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
theorem kap_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (hJ : 0 < B.J0) (h : 2 * B.Ck / B.J0 ≤ ℓ) : ℓ * B.J0 / 2 ≤ kap ℓ B.rho := by
  have h1 := (B.kap_bounds hℓ).1
  rw [div_le_iff₀ hJ] at h; linarith
end PB

section op2
variable {A J : Type} [Fintype A] [LinearOrder A] [Fintype J] [LinearOrder J] {κ : FreeAlgebra ℝ (A × A)} {ω : J → A → ℝ}

theorem bt_smul {n : Type} (r : ℝ) (h : ℂ) (X : Matrix n n ℂ) : bt ((r : ℂ) * h) X = (r : ℂ) • bt h X := by
  unfold bt; rw [map_mul, Complex.conj_ofReal, smul_add, smul_smul, smul_smul]
theorem bt_smul' {n : Type} (r : ℝ) (h : ℂ) (X : Matrix n n ℂ) : bt h ((r : ℂ) • X) = (r : ℂ) • bt h X := by
  unfold bt; rw [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, smul_add, smul_comm _ (r : ℂ), smul_comm _ (r : ℂ)]

/-- The word `D_x` in units of the kernel: `𝔇_x = (2/(lam kap)) D_x`. -/
def Dn (B : PB κ ω) {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)] (ℓ lam : ℝ) (𝒜 : Bnd L → ℝ) (x : Blk L) : Mat (Blk L ×ₗ A) :=
  ((2 / (lam * kap ℓ B.rho) : ℝ) : ℂ) • Dw (HA κ ω (fun _ => lam) 𝒜) ℓ lam B.rho (orb ω x)

/-- **(op2)**: `H_A - E(0) ≥ J_ℓ [ 2 Re ⟨f, Δ 𝔇⟩ - (1 + C lam²) ⟨f, Δ f⟩ ]` for all functions `f` on the blocks, `J_ℓ = lam² kap/(2ℓ)`, `⟨f, Δ g⟩ = ∑_b conj(f_x - e^{iA} f_y)(g_x - e^{iA} g_y)`. -/
theorem op2 [Nonempty A] (B : PB κ ω) (hJ : 0 < B.J0) (d : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : 2 * B.Ck / B.J0 ≤ ℓ) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] (𝒜 : Bnd L → ℝ) (f : Blk L → ℂ) (E : ℝ),
      (E : ℂ) • (1 : Mat (Blk L ×ₗ A)) ≤ HA κ ω (fun _ => lam) 0 →
      ((lam ^ 2 * kap ℓ B.rho / (2 * ℓ) : ℝ) : ℂ) • ((∑ β, bt (f β.1 - Complex.exp (Complex.I * 𝒜 β) * f (nx β)) (Dn B ℓ lam 𝒜 β.1 - Complex.exp (Complex.I * 𝒜 β) • Dn B ℓ lam 𝒜 (nx β)))
          - (((1 + C * lam ^ 2) * ∑ β, Complex.normSq (f β.1 - Complex.exp (Complex.I * 𝒜 β) * f (nx β)) : ℝ) : ℂ) • 1)
        ≤ HA κ ω (fun _ => lam) 𝒜 - (E : ℂ) • 1 := by
  have hk := B.kap_pos hℓ hJ hℓ'
  have hk0 : 0 < ℓ * B.J0 / 2 := by positivity
  have hkap : 0 < kap ℓ B.rho := hk0.trans_le hk
  obtain ⟨lam₀, h0, C, hC, H⟩ := op_all (J := J) d B.herm B.orth B.ph B.fix hℓ (ρ₀ := PB.qq ω ^ 2) (by positivity) hk0
  refine ⟨lam₀, h0, 2 * C / (ℓ * B.J0 / 2), by positivity, fun lam l0 l1 L _ 𝒜 f E hE => ?_⟩
  have h1 := H lam l0 l1 B.rho B.rho_cont B.rho_anti B.rho_neg (fun i j u _ => (B.rho_le i j u).trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by
    have := mul_nonneg B.g_pos.le (abs_nonneg u); linarith)))) hk L 𝒜 (fun β => (lam : ℂ) * (f β.1 - Complex.exp (Complex.I * 𝒜 β) * f (nx β))) E hE
  set F : Bnd L → ℂ := fun β => f β.1 - Complex.exp (Complex.I * 𝒜 β) * f (nx β) with hF
  set S := ∑ β, Complex.normSq (F β) with hS
  have hS0 : 0 ≤ S := sum_nonneg fun β _ => Complex.normSq_nonneg _
  set T := ∑ β, bt (F β) (Dn B ℓ lam 𝒜 β.1 - Complex.exp (Complex.I * 𝒜 β) • Dn B ℓ lam 𝒜 (nx β)) with hT
  set k := kap ℓ B.rho
  have e1 : ∑ β, bt ((lam : ℂ) * F β) (Dw (HA κ ω (fun _ => lam) 𝒜) ℓ lam B.rho (orb ω β.1) - Complex.exp (Complex.I * 𝒜 β) • Dw (HA κ ω (fun _ => lam) 𝒜) ℓ lam B.rho (orb ω (shift β.1 β.2)))
      = ((lam ^ 2 * k / 2 : ℝ) : ℂ) • T := by
    rw [hT, smul_sum]
    refine sum_congr rfl fun β _ => ?_
    have e2 : Dn B ℓ lam 𝒜 β.1 - Complex.exp (Complex.I * 𝒜 β) • Dn B ℓ lam 𝒜 (nx β) = ((2 / (lam * k) : ℝ) : ℂ) •
        (Dw (HA κ ω (fun _ => lam) 𝒜) ℓ lam B.rho (orb ω β.1) - Complex.exp (Complex.I * 𝒜 β) • Dw (HA κ ω (fun _ => lam) 𝒜) ℓ lam B.rho (orb ω (shift β.1 β.2))) := by
      unfold Dn; rw [smul_sub, smul_comm (Complex.exp _)]
    rw [e2, bt_smul', bt_smul, smul_smul, ← Complex.ofReal_mul]; congr 2
    field_simp
  have e2 : ∑ β, Complex.normSq ((lam : ℂ) * F β) = lam ^ 2 * S := by
    rw [hS, mul_sum]; exact sum_congr rfl fun β _ => by rw [Complex.normSq_mul, Complex.normSq_ofReal]; ring
  rw [e1, e2] at h1
  -- divide by `ℓ`
  have h2 := (Matrix.le_iff.1 h1).smul (a := ((1 / ℓ : ℝ) : ℂ)) (Complex.zero_le_real.2 (by positivity))
  have hc : lam ^ 2 * k / (2 * ℓ) * ((1 + 2 * C / (ℓ * B.J0 / 2) * lam ^ 2) * S) ≥ (k / 2 + C * lam ^ 2) * (lam ^ 2 * S) / ℓ := by
    have h3 : C ≤ C / (ℓ * B.J0 / 2) * k := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hk0]; exact mul_le_mul_of_nonneg_left hk hC
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ lam ^ 4 * S / ℓ by positivity)
    have e3 : lam ^ 2 * k / (2 * ℓ) * ((1 + 2 * C / (ℓ * B.J0 / 2) * lam ^ 2) * S) - (k / 2 + C * lam ^ 2) * (lam ^ 2 * S) / ℓ = C / (ℓ * B.J0 / 2) * k * (lam ^ 4 * S / ℓ) - C * (lam ^ 4 * S / ℓ) := by
      field_simp; ring
    linarith
  have h5 := (Matrix.PosSemidef.one (n := Finset (Blk L ×ₗ A)) (R := ℂ)).smul (a := ((lam ^ 2 * k / (2 * ℓ) * ((1 + 2 * C / (ℓ * B.J0 / 2) * lam ^ 2) * S) - (k / 2 + C * lam ^ 2) * (lam ^ 2 * S) / ℓ : ℝ) : ℂ))
    (Complex.zero_le_real.2 (sub_nonneg.2 hc))
  refine Matrix.le_iff.2 ?_
  convert h2.add h5 using 1
  have e4 : 1 / ℓ * (-(ℓ * E) + (k / 2 + C * lam ^ 2) * (lam ^ 2 * S)) = -E + (k / 2 + C * lam ^ 2) * (lam ^ 2 * S) / ℓ := by field_simp
  have e5 : 1 / ℓ * ℓ = 1 := by field_simp
  have e6 : 1 / ℓ * (lam ^ 2 * k / 2) = lam ^ 2 * k / (2 * ℓ) := by field_simp
  have s1 : ∀ H T : Mat (Blk L ×ₗ A), ((1 / ℓ : ℝ) : ℂ) • (((-(ℓ * E) + (k / 2 + C * lam ^ 2) * (lam ^ 2 * S) : ℝ) : ℂ) • 1 + (ℓ : ℂ) • H - ((lam ^ 2 * k / 2 : ℝ) : ℂ) • T)
      = ((-E + (k / 2 + C * lam ^ 2) * (lam ^ 2 * S) / ℓ : ℝ) : ℂ) • 1 + H - ((lam ^ 2 * k / (2 * ℓ) : ℝ) : ℂ) • T := fun H T => by
    rw [smul_sub, smul_add, smul_smul, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, e4, e5, e6, Complex.ofReal_one, one_smul]
  rw [s1]
  generalize lam ^ 2 * k / (2 * ℓ) = c1
  generalize (1 + 2 * C / (ℓ * B.J0 / 2) * lam ^ 2) * S = c2
  generalize (k / 2 + C * lam ^ 2) * (lam ^ 2 * S) / ℓ = c3
  push_cast
  module
end op2
end EF

#print axioms EF.PB.kap_bounds
#print axioms EF.op2
