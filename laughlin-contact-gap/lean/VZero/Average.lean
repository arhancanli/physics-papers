/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VZero.Price

/-! Averages of the prices `P1`, `P2` over the position of the pair and over the relative coordinates. -/

namespace VZero
open Finset Matrix MeasureTheory Real
open scoped ComplexConjugate InnerProductSpace
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `∑_{k≠l} |P_kl Φ|²` over the particles outside the pair. -/
noncomputable def cc (i j : ι) (Φ : Fock ι) : ℝ := ∑ k ∈ rest i j, ∑ l ∈ (rest i j).erase k, ‖Pr k l Φ‖ ^ 2

omit [Fintype ι] in
theorem norm3 (t r : ℂ) : 2 * ‖t + r‖ ^ 2 + ‖t - 2 * r‖ ^ 2 = 3 * ‖t‖ ^ 2 + 6 * ‖r‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]; ring
omit [Fintype ι] in
theorem norm4 (t r p : ℂ) : 2 * ‖t + (r + p)‖ ^ 2 + ‖t - 2 * r + p‖ ^ 2 + ‖t - 3 * p‖ ^ 2 = 4 * ‖t‖ ^ 2 + 6 * ‖r‖ ^ 2 + 12 * ‖p‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]; ring

/-- Scalar products of the directions of three particles. -/
theorem dots3 {i j k : ι} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) : (sg i + sg j) ⬝ᵥ (sg i + sg j) = 2 ∧ sg k ⬝ᵥ (sg i + sg j) = 0
    ∧ (sg i + sg j + sg k) ⬝ᵥ (sg i + sg j + sg k) = 3 ∧ (sg i + sg j + sg k) ⬝ᵥ Rv i j k = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [add_dotProduct, sg_dot, Pi.add_apply, Rv_val, sg_apply] <;>
    simp [hij, hki, hkj, hij.symm, hki.symm, hkj.symm] <;> norm_num

theorem dots4 {i j k l : ι} (h : Dist4 i j k l) : (sg i + sg j + sg k + sg l) ⬝ᵥ (sg i + sg j + sg k + sg l) = 4
    ∧ (sg i + sg j + sg k + sg l) ⬝ᵥ Qv i j k l = 0 ∧ (sg i + sg j + sg k + sg l) ⬝ᵥ Rv i j k = 0 ∧ Ev k l ⬝ᵥ (sg i + sg j) = 0
    ∧ sg l ⬝ᵥ (sg i + sg j) = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [add_dotProduct, Ev_dot, sg_dot, Pi.add_apply, Rv_val, Qv_val, sg_apply] <;>
    simp [h1, h2, h3, h4, h5, h6, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm] <;> norm_num

theorem ev_three {i j k : ι} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (t r : ℂ) (f : Fock ι) :
    ev (sg k) (t - 2 * r) (ev (sg i + sg j) (t + r) f) = ev (sg i + sg j + sg k) t (ev (Rv i j k) r f) := by
  obtain ⟨d1, d2, d3, d4⟩ := dots3 hij hki hkj
  rw [ev_ev d2, ev_ev d4]
  have e : Kk (sg k) + Kk (sg i + sg j) = Kk (sg i + sg j + sg k) + Kk (Rv i j k) := by
    ext x z
    simp only [Matrix.add_apply, Kk_apply, sg_sq, d1, d3, Rv_sq hij hki hkj, Pi.add_apply, Rv_val]; ring
  rw [e]; congr 2; funext x; simp only [Pi.add_apply, Rv_val]; push_cast; ring

theorem ev_four {i j k l : ι} (h : Dist4 i j k l) (t r p : ℂ) (f : Fock ι) :
    ev (sg l) (t - 3 * p) (ev (sg k) (t - 2 * r + p) (ev (sg i + sg j) (t + (r + p)) f))
      = ev (sg i + sg j + sg k + sg l) t (ev (Qv i j k l) p (ev (Rv i j k) r f)) := by
  obtain ⟨d1, d2, d3, -⟩ := dots3 h.ij h.ki h.kj
  obtain ⟨f1, f2, f3, -, f5⟩ := dots4 h
  have o : Qv i j k l ⬝ᵥ Rv i j k = 0 := by rw [dotProduct_comm]; exact h.dots.2.2.1
  rw [ev_ev_ev (sg_orth h.kl.symm) f5 d2, ev_ev_ev f2 f3 o]
  have e : Kk (sg l) + Kk (sg k) + Kk (sg i + sg j) = Kk (sg i + sg j + sg k + sg l) + Kk (Qv i j k l) + Kk (Rv i j k) := by
    ext x z
    simp only [Matrix.add_apply, Kk_apply, sg_sq, d1, f1, h.dots.1, h.dots.2.1, Pi.add_apply, Rv_val, Qv_val]; ring
  rw [e]; congr 2; funext x; simp only [Pi.add_apply, Rv_val, Qv_val]; push_cast; ring

theorem Pr_ev {i j k l : ι} (h : Dist4 i j k l) (a : ℂ) (f : Fock ι) : Pr k l (ev (sg i + sg j) a f) = ev (sg i + sg j) a (Pr k l f) := by
  rw [Pr_P0 h.kl, ← ev_zero, ev_comm (dots4 h).2.2.2.1]

/-- The right side of the prices, integrated over the position of the pair. -/
theorem pair_int {i j : ι} (hij : i ≠ j) (Φ : Fock ι) (α β : ℝ) :
    Integrable (fun a : ℂ => Real.exp (-2 * ‖a‖ ^ 2) * (α * ‖ev (sg i + sg j) a Φ‖ ^ 2
        + β * ∑ k ∈ rest i j, ∑ l ∈ (rest i j).erase k, ‖Pr k l (ev (sg i + sg j) a Φ)‖ ^ 2))
    ∧ ∫ a : ℂ, Real.exp (-2 * ‖a‖ ^ 2) * (α * ‖ev (sg i + sg j) a Φ‖ ^ 2
        + β * ∑ k ∈ rest i j, ∑ l ∈ (rest i j).erase k, ‖Pr k l (ev (sg i + sg j) a Φ)‖ ^ 2) = π / 2 * (α * ‖Φ‖ ^ 2 + β * cc i j Φ) := by
  have n2 : (sg i + sg j) ⬝ᵥ (sg i + sg j) = 2 := by
    simp only [add_dotProduct, sg_dot, Pi.add_apply, sg_apply]; simp [hij, hij.symm]; norm_num
  have h0 : ∀ f : Fock ι, _ := fun f => ev_int_norm (v := sg i + sg j) (by rw [n2]; norm_num) f
  rw [n2] at h0
  have e : ∀ a : ℂ, Real.exp (-2 * ‖a‖ ^ 2) * (α * ‖ev (sg i + sg j) a Φ‖ ^ 2
        + β * ∑ k ∈ rest i j, ∑ l ∈ (rest i j).erase k, ‖Pr k l (ev (sg i + sg j) a Φ)‖ ^ 2)
      = α * (Real.exp (-2 * ‖a‖ ^ 2) * ‖ev (sg i + sg j) a Φ‖ ^ 2)
        + β * ∑ k ∈ rest i j, ∑ l ∈ (rest i j).erase k, Real.exp (-2 * ‖a‖ ^ 2) * ‖ev (sg i + sg j) a (Pr k l Φ)‖ ^ 2 := fun a => by
    rw [mul_add]; congr 1
    · ring
    · rw [mul_left_comm, mul_sum]; congr 1
      refine sum_congr rfl fun k hk => ?_
      rw [mul_sum]
      exact sum_congr rfl fun l hl => by rw [Pr_ev (dist4 hij hk hl)]
  simp only [e]
  have i1 : ∀ k ∈ rest i j, Integrable fun a : ℂ => ∑ l ∈ (rest i j).erase k, Real.exp (-2 * ‖a‖ ^ 2) * ‖ev (sg i + sg j) a (Pr k l Φ)‖ ^ 2 :=
    fun k _ => integrable_finset_sum _ fun l _ => (h0 _).1
  have i2 := integrable_finset_sum _ i1
  refine ⟨((h0 Φ).1.const_mul α).add (i2.const_mul β), ?_⟩
  rw [integral_add ((h0 Φ).1.const_mul α) (i2.const_mul β), integral_const_mul, integral_const_mul, (h0 Φ).2, integral_finset_sum _ i1, cc]
  have : ∀ k ∈ rest i j, ∫ a : ℂ, ∑ l ∈ (rest i j).erase k, Real.exp (-2 * ‖a‖ ^ 2) * ‖ev (sg i + sg j) a (Pr k l Φ)‖ ^ 2
      = ∑ l ∈ (rest i j).erase k, π / 2 * ‖Pr k l Φ‖ ^ 2 := fun k _ => by
    rw [integral_finset_sum _ fun l _ => (h0 _).1]; exact sum_congr rfl fun l _ => (h0 _).2
  rw [sum_congr rfl this, sum_congr rfl fun k _ => (mul_sum _ _ _).symm, ← mul_sum]; ring

/-- **Density of third particles** at the relative position `r`, for every `r`. -/
theorem P3r {i j : ι} (hij : i ≠ j) (Φ : Fock ι) (r : ℂ) :
    ∑ k ∈ rest i j, Real.exp (-6 * ‖r‖ ^ 2) * ‖ev (Rv i j k) r Φ‖ ^ 2 ≤ 3 / 2 * (‖Φ‖ ^ 2 + cc i j Φ) := by
  have hG := pair_int hij Φ 1 1
  have h3 : ∀ k ∈ rest i j, Integrable (fun t : ℂ => Real.exp (-3 * ‖t‖ ^ 2) * ‖ev (sg i + sg j + sg k) t (ev (Rv i j k) r Φ)‖ ^ 2)
      ∧ ∫ t : ℂ, Real.exp (-3 * ‖t‖ ^ 2) * ‖ev (sg i + sg j + sg k) t (ev (Rv i j k) r Φ)‖ ^ 2 = π / 3 * ‖ev (Rv i j k) r Φ‖ ^ 2 := fun k hk => by
    obtain ⟨h1, h2⟩ := mem_rest.1 hk
    have n3 := (dots3 hij h2 h1).2.2.1
    have := ev_int_norm (v := sg i + sg j + sg k) (by rw [n3]; norm_num) (ev (Rv i j k) r Φ)
    rwa [n3] at this
  have hL := integrable_finset_sum (rest i j) fun k hk => (h3 k hk).1.const_mul (Real.exp (-6 * ‖r‖ ^ 2))
  have key := shift_int hL hG.1 r fun t => by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (P1 (rest i j) (ev (sg i + sg j) (t + r) Φ) (t - 2 * r))
      (Real.exp_pos (-2 * ‖t + r‖ ^ 2)).le |>.trans (le_of_eq (by ring)))
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨h1, h2⟩ := mem_rest.1 hk
    rw [ev_three hij h2 h1, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2; linear_combination norm3 t r
  rw [hG.2, integral_finset_sum _ fun k hk => (h3 k hk).1.const_mul _,
    sum_congr rfl fun k hk => by rw [integral_const_mul, (h3 k hk).2]] at key
  have e : ∑ k ∈ rest i j, Real.exp (-6 * ‖r‖ ^ 2) * (π / 3 * ‖ev (Rv i j k) r Φ‖ ^ 2)
      = π / 3 * ∑ k ∈ rest i j, Real.exp (-6 * ‖r‖ ^ 2) * ‖ev (Rv i j k) r Φ‖ ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
  rw [e] at key
  have hp := Real.pi_pos
  have : π * (∑ k ∈ rest i j, Real.exp (-6 * ‖r‖ ^ 2) * ‖ev (Rv i j k) r Φ‖ ^ 2) ≤ π * (3 / 2 * (‖Φ‖ ^ 2 + cc i j Φ)) := by linarith
  exact le_of_mul_le_mul_left this hp

/-- **Density of two further particles.** -/
theorem P4rp {i j : ι} (hij : i ≠ j) (Φ : Fock ι) (r p : ℂ) :
    ∑ k ∈ rest i j, ∑ l ∈ (rest i j).erase k, Real.exp (-6 * ‖r‖ ^ 2) * Real.exp (-12 * ‖p‖ ^ 2)
      * ‖ev (Qv i j k l) p (ev (Rv i j k) r Φ)‖ ^ 2 ≤ 4 * ‖Φ‖ ^ 2 + 6 * cc i j Φ := by
  have hG := pair_int hij Φ 2 3
  have h4 : ∀ k ∈ rest i j, ∀ l ∈ (rest i j).erase k,
      Integrable (fun t : ℂ => Real.exp (-4 * ‖t‖ ^ 2) * ‖ev (sg i + sg j + sg k + sg l) t (ev (Qv i j k l) p (ev (Rv i j k) r Φ))‖ ^ 2)
      ∧ ∫ t : ℂ, Real.exp (-4 * ‖t‖ ^ 2) * ‖ev (sg i + sg j + sg k + sg l) t (ev (Qv i j k l) p (ev (Rv i j k) r Φ))‖ ^ 2
        = π / 4 * ‖ev (Qv i j k l) p (ev (Rv i j k) r Φ)‖ ^ 2 := fun k hk l hl => by
    have n4 := (dots4 (dist4 hij hk hl)).1
    have := ev_int_norm (v := sg i + sg j + sg k + sg l) (by rw [n4]; norm_num) (ev (Qv i j k l) p (ev (Rv i j k) r Φ))
    rwa [n4] at this
  set c := Real.exp (-6 * ‖r‖ ^ 2) * Real.exp (-12 * ‖p‖ ^ 2) with hc
  have hL1 : ∀ k ∈ rest i j, _ := fun k hk => integrable_finset_sum ((rest i j).erase k) fun l hl => (h4 k hk l hl).1.const_mul c
  have hL := integrable_finset_sum (rest i j) hL1
  have key := shift_int hL hG.1 (r + p) fun t => by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (P2 (rest i j) (ev (sg i + sg j) (t + (r + p)) Φ) (t - 2 * r + p) (t - 3 * p))
      (Real.exp_pos (-2 * ‖t + (r + p)‖ ^ 2)).le)
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l hl => ?_
    rw [ev_four (dist4 hij hk hl), ← mul_assoc, ← mul_assoc, ← mul_assoc, hc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 2; linear_combination norm4 t r p
  rw [hG.2, integral_finset_sum _ hL1, sum_congr rfl fun k hk => by
    rw [integral_finset_sum _ fun l hl => (h4 k hk l hl).1.const_mul c, sum_congr rfl fun l hl => by
      rw [integral_const_mul, (h4 k hk l hl).2]]] at key
  have e : ∑ k ∈ rest i j, ∑ l ∈ (rest i j).erase k, c * (π / 4 * ‖ev (Qv i j k l) p (ev (Rv i j k) r Φ)‖ ^ 2)
      = π / 4 * ∑ k ∈ rest i j, ∑ l ∈ (rest i j).erase k, c * ‖ev (Qv i j k l) p (ev (Rv i j k) r Φ)‖ ^ 2 := by
    rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
  rw [e] at key
  have hp := Real.pi_pos
  have : π * (∑ k ∈ rest i j, ∑ l ∈ (rest i j).erase k, c * ‖ev (Qv i j k l) p (ev (Rv i j k) r Φ)‖ ^ 2)
      ≤ π * (4 * ‖Φ‖ ^ 2 + 6 * cc i j Φ) := by linarith
  exact le_of_mul_le_mul_left this hp

/-! ### Geometric weights -/
theorem gauss_const {s : ℝ} (hs : 0 < s) (C : ℝ) : Integrable (fun t : ℂ => Real.exp (-s * ‖t‖ ^ 2) * C)
    ∧ ∫ t : ℂ, Real.exp (-s * ‖t‖ ^ 2) * C = π / s * C := by
  have h1 := gauss_integrable 0 hs
  have h2 := gauss_pow 0 hs
  simp only [mul_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one] at h1 h2
  exact ⟨h1.mul_const C, by rw [integral_mul_const, h2]; ring⟩

/-- **Price of the three-particle weights:** `(1-q) ∑_D q^D S_D ≤ (3/2)(|Φ|² + contacts)`. -/
theorem price3 {i j : ι} (hij : i ≠ j) {Φ : Fock ι} {N : ℕ} (hN : Deg N Φ) {q : ℝ} (q0 : 0 < q) (q1 : q < 1) :
    ∑ D ∈ range N, (1 - q) * q ^ D / (D.factorial * 6 ^ D) * S3 i j Φ D ≤ 3 / 2 * (‖Φ‖ ^ 2 + cc i j Φ) := by
  have hs : 0 < 6 * (1 - q) / q := by have : 0 < 1 - q := by linarith
                                      positivity
  have h6 : 0 < 6 / q := by positivity
  have hG := gauss_const hs (3 / 2 * (‖Φ‖ ^ 2 + cc i j Φ))
  have h3 : ∀ k ∈ rest i j, _ := fun k hk => ev_int (v := Rv i j k) (f := Φ) (M := N)
    (by rw [Rv_sq hij (mem_rest.1 hk).2 (mem_rest.1 hk).1]; norm_num) (fun m hm => hN.eq_zero hm _) h6
  have key := integral_mono (integrable_finset_sum (rest i j) fun k hk => (h3 k hk).1) hG.1 fun r => by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (P3r hij Φ r) (Real.exp_pos _).le)
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; field_simp; ring
  rw [hG.2, integral_finset_sum _ fun k hk => (h3 k hk).1, sum_congr rfl fun k hk => (h3 k hk).2, ← mul_sum, sum_comm] at key
  have hp := Real.pi_pos
  have e : ∑ D ∈ range N, (1 - q) * q ^ D / (D.factorial * 6 ^ D) * S3 i j Φ D = (6 * (1 - q) / q) / π *
      (π * ∑ D ∈ range N, ∑ k ∈ rest i j, 1 / (D.factorial * (6 / q) ^ (D + 1)) * ‖P0 (Rv i j k) ((cV (Rv i j k) ^ D) Φ)‖ ^ 2) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hp.ne', mul_sum]
    refine sum_congr rfl fun D _ => ?_
    rw [← mul_sum, ← mul_assoc]; congr 1
    have : (D.factorial : ℝ) ≠ 0 := by positivity
    rw [div_pow, pow_succ, pow_succ]; field_simp
  rw [e]
  calc _ ≤ (6 * (1 - q) / q) / π * (π / (6 * (1 - q) / q) * (3 / 2 * (‖Φ‖ ^ 2 + cc i j Φ))) := by
        refine mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by field_simp

/-- The order of the operations in `v_(d,e)` does not matter. -/
theorem vv_comm {i j k l : ι} (h : Dist4 i j k l) (Φ : Fock ι) (d e : ℕ) :
    P0 (Rv i j k) ((cV (Rv i j k) ^ d) (P0 (Qv i j k l) ((cV (Qv i j k l) ^ e) Φ))) = vv i j Φ k l d e := by
  have o := h.dots.2.2.1
  have o' : Qv i j k l ⬝ᵥ Rv i j k = 0 := by rw [dotProduct_comm]; exact o
  rw [vv, mm, ← ev_zero, ← ev_zero, cV_pow_ev h.Q0 o', cV_pow_ev h.R0 o, ev_comm o, cV_pow_comm]

/-- Integrals of double sums. -/
theorem int_sum2 {s : Finset ι} {t : ι → Finset ι} {f : ι → ι → ℂ → ℝ} {c : ι → ι → ℝ}
    (h : ∀ k ∈ s, ∀ l ∈ t k, Integrable (f k l) ∧ ∫ x, f k l x = c k l) :
    Integrable (fun x => ∑ k ∈ s, ∑ l ∈ t k, f k l x) ∧ ∫ x, ∑ k ∈ s, ∑ l ∈ t k, f k l x = ∑ k ∈ s, ∑ l ∈ t k, c k l := by
  have h1 : ∀ k ∈ s, Integrable fun x => ∑ l ∈ t k, f k l x := fun k hk => integrable_finset_sum _ fun l hl => (h k hk l hl).1
  refine ⟨integrable_finset_sum _ h1, ?_⟩
  rw [integral_finset_sum _ h1]
  refine sum_congr rfl fun k hk => ?_
  rw [integral_finset_sum _ fun l hl => (h k hk l hl).1]
  exact sum_congr rfl fun l hl => (h k hk l hl).2

/-- `P0(Q) c(Q)^e Φ`. -/
noncomputable def wQ (i j : ι) (Φ : Fock ι) (k l : ι) (e : ℕ) : Fock ι := P0 (Qv i j k l) ((cV (Qv i j k l) ^ e) Φ)

theorem Deg.ev (v : ι → ℝ) (t : ℂ) {n : ℕ} {f : Fock ι} (h : Deg n f) : Deg n (ev v t f) := Deg.sb _ _ h
theorem Deg.P0 (v : ι → ℝ) {n : ℕ} {f : Fock ι} (h : Deg n f) : Deg n (P0 v f) := Deg.sb _ _ h

theorem ev_wQ {i j k l : ι} (h : Dist4 i j k l) (Φ : Fock ι) (r : ℂ) (e : ℕ) :
    VZero.P0 (Qv i j k l) ((cV (Qv i j k l) ^ e) (VZero.ev (Rv i j k) r Φ)) = VZero.ev (Rv i j k) r (wQ i j Φ k l e) := by
  have o : Qv i j k l ⬝ᵥ Rv i j k = 0 := by rw [dotProduct_comm]; exact h.dots.2.2.1
  rw [cV_pow_ev h.R0 h.dots.2.2.1, wQ, ← ev_zero (Qv i j k l)]
  exact ev_comm o 0 r _

theorem int_l {i j k l : ι} (h : Dist4 i j k l) {Φ : Fock ι} {N : ℕ} (hN : Deg N Φ) {s : ℝ} (hs : 0 < s) (r : ℂ) :
    Integrable (fun p : ℂ => Real.exp (-s * ‖p‖ ^ 2) * ‖VZero.ev (Qv i j k l) p (VZero.ev (Rv i j k) r Φ)‖ ^ 2)
    ∧ ∫ p : ℂ, Real.exp (-s * ‖p‖ ^ 2) * ‖VZero.ev (Qv i j k l) p (VZero.ev (Rv i j k) r Φ)‖ ^ 2
      = π * ∑ e ∈ range N, 1 / (e.factorial * s ^ (e + 1)) * ‖VZero.ev (Rv i j k) r (wQ i j Φ k l e)‖ ^ 2 := by
  have hd : Deg N (VZero.ev (Rv i j k) r Φ) := hN.ev _ _
  have hz : ∀ m, N ≤ m → (cV (Qv i j k l) ^ m) (VZero.ev (Rv i j k) r Φ) = 0 := fun m hm => hd.eq_zero hm _
  have a := ev_int h.Q0 hz hs
  simp only [ev_wQ h] at a
  exact a

theorem int_k {i j k l : ι} (h : Dist4 i j k l) {Φ : Fock ι} {N : ℕ} (hN : Deg N Φ) {s : ℝ} (hs : 0 < s) (e : ℕ) :
    Integrable (fun r : ℂ => Real.exp (-s * ‖r‖ ^ 2) * ‖VZero.ev (Rv i j k) r (wQ i j Φ k l e)‖ ^ 2)
    ∧ ∫ r : ℂ, Real.exp (-s * ‖r‖ ^ 2) * ‖VZero.ev (Rv i j k) r (wQ i j Φ k l e)‖ ^ 2
      = π * ∑ d ∈ range N, 1 / (d.factorial * s ^ (d + 1)) * ‖vv i j Φ k l d e‖ ^ 2 := by
  have h1 : Deg N ((cV (Qv i j k l) ^ e) Φ) := Deg.pow _ e (hN.mono (Nat.le_add_right N e))
  have hd : Deg N (wQ i j Φ k l e) := h1.P0 _
  have hz : ∀ m, N ≤ m → (cV (Rv i j k) ^ m) (wQ i j Φ k l e) = 0 := fun m hm => hd.eq_zero hm _
  have a := ev_int h.R0 hz hs
  have b : ∀ d, VZero.P0 (Rv i j k) ((cV (Rv i j k) ^ d) (wQ i j Φ k l e)) = vv i j Φ k l d e := fun d => vv_comm h Φ d e
  simp only [b] at a
  exact a

/-- First the coordinate of `l`. -/
theorem price4_a {i j : ι} (hij : i ≠ j) {Φ : Fock ι} {N : ℕ} (hN : Deg N Φ) {q : ℝ} (q0 : 0 < q) (q1 : q < 1) (r : ℂ) :
    ∑ k ∈ rest i j, ∑ l ∈ (rest i j).erase k, Real.exp (-6 * ‖r‖ ^ 2) * (π * ∑ e ∈ range N, 1 / (e.factorial * (12 / q) ^ (e + 1))
      * ‖ev (Rv i j k) r (wQ i j Φ k l e)‖ ^ 2) ≤ π / (12 * (1 - q) / q) * (4 * ‖Φ‖ ^ 2 + 6 * cc i j Φ) := by
  have hq : 0 < 1 - q := by linarith
  have hs' : 0 < 12 * (1 - q) / q := by positivity
  have h12 : 0 < 12 / q := by positivity
  have hG := gauss_const hs' (4 * ‖Φ‖ ^ 2 + 6 * cc i j Φ)
  have h4 : ∀ k ∈ rest i j, ∀ l ∈ (rest i j).erase k,
      Integrable (fun p : ℂ => Real.exp (-6 * ‖r‖ ^ 2) * (Real.exp (-(12 / q) * ‖p‖ ^ 2) * ‖ev (Qv i j k l) p (ev (Rv i j k) r Φ)‖ ^ 2))
      ∧ ∫ p : ℂ, Real.exp (-6 * ‖r‖ ^ 2) * (Real.exp (-(12 / q) * ‖p‖ ^ 2) * ‖ev (Qv i j k l) p (ev (Rv i j k) r Φ)‖ ^ 2)
        = Real.exp (-6 * ‖r‖ ^ 2) * (π * ∑ e ∈ range N, 1 / (e.factorial * (12 / q) ^ (e + 1))
          * ‖ev (Rv i j k) r (wQ i j Φ k l e)‖ ^ 2) := fun k hk l hl => by
    have h := dist4 hij hk hl
    have a := int_l h hN h12 r
    exact ⟨a.1.const_mul _, by rw [integral_const_mul, a.2]⟩
  have hL := int_sum2 h4
  have key := integral_mono hL.1 hG.1 fun p => by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (P4rp hij Φ r p) (Real.exp_pos _).le)
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    have : Real.exp (-(12 / q) * ‖p‖ ^ 2) = Real.exp (-(12 * (1 - q) / q) * ‖p‖ ^ 2) * Real.exp (-12 * ‖p‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    rw [this]; ring
  rw [hG.2, hL.2] at key
  exact key

/-- **Price of the four-particle weights.** -/
theorem price4 {i j : ι} (hij : i ≠ j) {Φ : Fock ι} {N : ℕ} (hN : Deg N Φ) {q : ℝ} (q0 : 0 < q) (q1 : q < 1) :
    ∑ k ∈ rest i j, ∑ l ∈ (rest i j).erase k, ∑ e ∈ range N, ∑ d ∈ range N,
      (1 - q) ^ 2 * q ^ (d + e) / (d.factorial * 6 ^ d * (e.factorial * 12 ^ e)) * ‖vv i j Φ k l d e‖ ^ 2 ≤ 4 * ‖Φ‖ ^ 2 + 6 * cc i j Φ := by
  have hq : 0 < 1 - q := by linarith
  have hs : 0 < 6 * (1 - q) / q := by positivity
  have h6 : 0 < 6 / q := by positivity
  have hp := Real.pi_pos
  have hG := gauss_const hs (π / (12 * (1 - q) / q) * (4 * ‖Φ‖ ^ 2 + 6 * cc i j Φ))
  have h3 : ∀ k ∈ rest i j, ∀ l ∈ (rest i j).erase k,
      Integrable (fun r : ℂ => ∑ e ∈ range N, (π * (1 / (e.factorial * (12 / q) ^ (e + 1))))
        * (Real.exp (-(6 / q) * ‖r‖ ^ 2) * ‖ev (Rv i j k) r (wQ i j Φ k l e)‖ ^ 2))
      ∧ ∫ r : ℂ, ∑ e ∈ range N, (π * (1 / (e.factorial * (12 / q) ^ (e + 1))))
        * (Real.exp (-(6 / q) * ‖r‖ ^ 2) * ‖ev (Rv i j k) r (wQ i j Φ k l e)‖ ^ 2)
        = ∑ e ∈ range N, (π * (1 / (e.factorial * (12 / q) ^ (e + 1)))) * (π * ∑ d ∈ range N, 1 / (d.factorial * (6 / q) ^ (d + 1))
          * ‖vv i j Φ k l d e‖ ^ 2) := fun k hk l hl => by
    have h := dist4 hij hk hl
    have a := fun e => int_k h hN h6 e
    refine ⟨integrable_finset_sum _ fun e _ => (a e).1.const_mul _, ?_⟩
    rw [integral_finset_sum _ fun e _ => (a e).1.const_mul _]
    exact sum_congr rfl fun e _ => by rw [integral_const_mul, (a e).2]
  have hL := int_sum2 h3
  have key := integral_mono hL.1 hG.1 fun r => by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (price4_a hij hN q0 q1 r) (Real.exp_pos _).le)
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    have : Real.exp (-(6 / q) * ‖r‖ ^ 2) = Real.exp (-(6 * (1 - q) / q) * ‖r‖ ^ 2) * Real.exp (-6 * ‖r‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    rw [this, mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun e _ => by ring
  rw [hG.2, hL.2] at key
  have e : ∀ k l, ∑ e ∈ range N, ∑ d ∈ range N,
      (1 - q) ^ 2 * q ^ (d + e) / (d.factorial * 6 ^ d * (e.factorial * 12 ^ e)) * ‖vv i j Φ k l d e‖ ^ 2
      = (6 * (1 - q) / q) / π * ((12 * (1 - q) / q) / π) * ∑ e ∈ range N, (π * (1 / (e.factorial * (12 / q) ^ (e + 1))))
        * (π * ∑ d ∈ range N, 1 / (d.factorial * (6 / q) ^ (d + 1)) * ‖vv i j Φ k l d e‖ ^ 2) := fun k l => by
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    have f1 : (d.factorial : ℝ) ≠ 0 := by positivity
    have f2 : (e.factorial : ℝ) ≠ 0 := by positivity
    generalize ‖vv i j Φ k l d e‖ ^ 2 = X
    simp only [div_pow, pow_succ, pow_add]; field_simp
  rw [sum_congr rfl fun k _ => sum_congr rfl fun l _ => e k l, sum_congr rfl fun k _ => (mul_sum _ _ _).symm, ← mul_sum]
  calc _ ≤ (6 * (1 - q) / q) / π * ((12 * (1 - q) / q) / π) * (π / (6 * (1 - q) / q) * (π / (12 * (1 - q) / q) * (4 * ‖Φ‖ ^ 2 + 6 * cc i j Φ))) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by field_simp
end
end VZero
