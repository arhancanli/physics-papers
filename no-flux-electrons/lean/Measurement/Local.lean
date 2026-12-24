/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Measurement.Electrons
import Measurement.GapCosts

/-!
# Electrons: the local inequality, and no magnetic flux below an explicit field

**`electrons_local`**: for a block that binds a pair (`PB κ ω`) with `J₀ > 0` and anisotropy `0 ≤ an ≤ 2/5` there is `lam₀ > 0` so that for `0 < lam ≤ lam₀` there are `a > 0`, `C` with
`E(𝒜) - E(0) ≥ a M(𝒜) - C` for every gauge field on every torus `(ℤ/2n)³`, `2n ≥ 10¹⁰`.
-/

open Matrix Finset
open GD hiding ev
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EM
open EF
open XYT (Bond Site tip Lap)

/-- The numbers at the end. -/
theorem final_num {g₀ q c J K μ e₁ s r2 d T sW X : ℝ} (hg : 0 < g₀) (hq : 0 < q) (hqg : q * (5063 / 10000) = 1 - g₀) (hc : c = 1 / (2 * q)) (hJ : 0 ≤ J) (hK : K = J * μ) (hs : 0 ≤ s)
    (hT0 : 0 ≤ T) (hT : T ≤ 5063 / 10000 * sW + 152) (hsW : 0 ≤ sW) (h1 : 5 / 2 * c * s + s ≤ g₀ / 8) (h2 : r2 + d ≤ g₀ / 8) (h3 : (1 + e₁) * q / 4 + μ / (2 * q) ≤ q / 2 + g₀ / 16)
    (hX : s * (1 / 2 * J * (1 - 5 / 2 * c * s - r2 - d - s) * sW - J * (1 + e₁) / (8 * c) * T - K * (c * (T + 1))) ≤ X) :
    s * J * (g₀ / 4) * sW - s * J * ((q / 2 + g₀ / 16) * 152 + μ / (2 * q)) ≤ X := by
  refine le_trans ?_ hX
  have e1 : J * (1 + e₁) / (8 * c) = J * ((1 + e₁) * q / 4) := by rw [hc]; field_simp; ring
  have e2 : K * (c * (T + 1)) = J * (μ / (2 * q) * T + μ / (2 * q)) := by rw [hK, hc]; field_simp
  rw [e1, e2]
  have h4 : 1 / 2 * (1 - 5 / 2 * c * s - r2 - d - s) * sW - (1 + e₁) * q / 4 * T - (μ / (2 * q) * T + μ / (2 * q)) ≥ g₀ / 4 * sW - ((q / 2 + g₀ / 16) * 152 + μ / (2 * q)) := by
    have k1 : (1 - g₀ / 4) * sW ≤ (1 - 5 / 2 * c * s - r2 - d - s) * sW := mul_le_mul_of_nonneg_right (by linarith) hsW
    have k2 := mul_le_mul_of_nonneg_right h3 hT0
    have k3 : (q / 2 + g₀ / 16) * T ≤ (q / 2 + g₀ / 16) * (5063 / 10000 * sW + 152) := mul_le_mul_of_nonneg_left hT (by positivity)
    have k4 : (q / 2 + g₀ / 16) * (5063 / 10000 * sW) = ((1 - g₀) / 2 + g₀ / 16 * (5063 / 10000)) * sW := by rw [← hqg]; ring
    have k5 : 0 ≤ g₀ * sW := by positivity
    nlinarith
  have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hs hJ)
  linarith

theorem num1 {c g₀ : ℝ} (hg : 0 ≤ g₀) (hc : c ≤ 1) : 5 / 2 * c * (g₀ / 28) + g₀ / 28 ≤ g₀ / 8 := by
  have := mul_le_mul_of_nonneg_right hc hg
  linarith
theorem num2 {Cr c₁ Ce lam g₀ : ℝ} (hl : lam ≤ 1) (hl0 : 0 ≤ lam) (h : lam * (8 * (Cr ^ 2 + 4 * c₁ * Cr + 4 * Ce)) ≤ g₀) :
    (Cr * lam) ^ 2 + (4 * c₁ * (Cr * lam) + 4 * (Ce * lam)) ≤ g₀ / 8 := by
  have h1 : lam ^ 2 ≤ lam := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg Cr)
  linarith
theorem num3 {q J₀ ℓ k μ CK lam Ca g₀ : ℝ} (q1 : 1 ≤ q) (q2 : q ≤ 2) (hk : 0 < k) (hk2 : ℓ * J₀ ≤ (1 + g₀ / 64) * k) (hμ : μ = ℓ * J₀ / k * (q ^ 2 / 2) + CK * (2 * ℓ * lam / k)) (hl : lam ≤ 1)
    (hl0 : 0 ≤ lam) (hCa : 0 ≤ Ca) (hCK : 0 ≤ CK * ℓ / k) (hg : 0 ≤ g₀) (h1 : lam * (32 * Ca) ≤ g₀) (h2 : lam * (64 * (CK * ℓ / k)) ≤ g₀) :
    (1 + Ca * lam ^ 2) * q / 4 + μ / (2 * q) ≤ q / 2 + g₀ / 16 := by
  have qp : 0 < q := by linarith
  have k1 : μ / (2 * q) = ℓ * J₀ / k * (q / 4) + CK * ℓ / k * lam / q := by rw [hμ]; field_simp; ring
  have k2 : ℓ * J₀ / k ≤ 1 + g₀ / 64 := by rw [div_le_iff₀ hk]; exact hk2
  have k3 : ℓ * J₀ / k * (q / 4) ≤ (1 + g₀ / 64) * (q / 4) := mul_le_mul_of_nonneg_right k2 (by positivity)
  have k4 : CK * ℓ / k * lam / q ≤ CK * ℓ / k * lam := div_le_self (mul_nonneg hCK hl0) q1
  have k5 : Ca * lam ^ 2 ≤ Ca * lam := mul_le_mul_of_nonneg_left (by nlinarith) hCa
  have k6 : Ca * lam ^ 2 * q ≤ Ca * lam * 2 := mul_le_mul k5 q2 qp.le (mul_nonneg hCa hl0)
  have k7 : g₀ * q ≤ g₀ * 2 := mul_le_mul_of_nonneg_left q2 hg
  generalize CK * ℓ / k = w at *
  rw [k1]
  linarith

section vec
variable {m : Type} [Fintype m] [DecidableEq m]
theorem uni_norm {U : Matrix m m ℂ} (h : Uᴴ * U = 1) : ‖U‖ ≤ 1 := norm_le_of_ev zero_le_one fun φ => by rw [← ev_sq, h, one_pow, one_mul]
theorem conj_norm {U : Matrix m m ℂ} (h : Uᴴ * U = 1) (X : Matrix m m ℂ) : ‖Uᴴ * X * U‖ ≤ ‖X‖ := by
  have u1 := uni_norm h
  have u2 : ‖Uᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) u1).trans ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) u2)))
/-- A rare projection stays rare in the dressed state. -/
theorem rare_conj {U Q : Matrix m m ℂ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) {δ q : ℝ} (hd : ‖Uᴴ * Q * U - Q‖ ≤ δ) {ψ : m → ℂ} (h1 : (ev ψ 1).re = 1) (hq : (ev ψ Q).re ≤ q) :
    (ev (Uᴴ *ᵥ ψ) Q).re ≤ 2 * q + 2 * δ ^ 2 := by
  obtain ⟨D, hD⟩ : ∃ D, D = U * Q * Uᴴ - Q := ⟨_, rfl⟩
  have e0 : D = U * (-(Uᴴ * Q * U - Q)) * Uᴴ := by
    rw [hD]
    have : U * (-(Uᴴ * Q * U - Q)) * Uᴴ = U * Q * Uᴴ - (U * Uᴴ) * Q * (U * Uᴴ) := by noncomm_ring
    rw [this, hU', one_mul, mul_one]
  have nD : ‖D‖ ≤ δ := by
    have h := conj_norm (U := Uᴴ) (by rw [conjTranspose_conjTranspose]; exact hU') (-(Uᴴ * Q * U - Q))
    rw [conjTranspose_conjTranspose, ← e0, norm_neg] at h; exact h.trans hd
  have dH : Dᴴ = D := by rw [hD, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hQ, mul_assoc]
  have e1 : ev (Uᴴ *ᵥ ψ) Q = ev ψ (Q + D) := by rw [ev_sand, conjTranspose_conjTranspose, hD]; congr 1; abel
  have QD : (Q + D) * (Q + D) = Q + D := by
    have : Q + D = U * Q * Uᴴ := by rw [hD]; abel
    rw [this]
    calc U * Q * Uᴴ * (U * Q * Uᴴ) = U * Q * (Uᴴ * U) * Q * Uᴴ := by simp only [mul_assoc]
      _ = _ := by rw [hU, mul_one, mul_assoc U Q Q, hQQ]
  have h2 := ev_sq_nonneg ψ (Q - D)
  have e2 : (Q - D)ᴴ * (Q - D) = (2 : ℂ) • Q + (2 : ℂ) • (Dᴴ * D) - (Q + D) := by
    have k : Q + D = Q * Q + Q * D + D * Q + D * D := QD.symm.trans (by noncomm_ring)
    rw [conjTranspose_sub, hQ, dH, k, sub_mul, mul_sub, mul_sub, hQQ]; module
  have h3 : (ev ψ (Dᴴ * D)).re ≤ δ ^ 2 := by
    rw [ev_sq]; refine (ev_le_norm D ψ).trans ?_
    rw [h1, mul_one]; exact pow_le_pow_left₀ (norm_nonneg _) nD 2
  have re2 : ∀ z : ℂ, ((2 : ℂ) * z).re = 2 * z.re := fun z => by simp
  rw [e2, ev_sub, ev_add, ev_smul, ev_smul, Complex.sub_re, Complex.add_re, re2, re2] at h2
  rw [e1]; linarith
theorem unit_vec {K : Matrix m m ℂ} {E : ℝ} (h : ∃ v : m → ℂ, v ≠ 0 ∧ K *ᵥ v = (E : ℂ) • v) : ∃ ψ : m → ℂ, K *ᵥ ψ = (E : ℂ) • ψ ∧ star ψ ⬝ᵥ ψ = 1 := by
  obtain ⟨v, hv, hv'⟩ := h
  have hp := ev_one_pos hv
  have hr : ev v 1 = ((ev v 1).re : ℂ) := (Complex.conj_eq_iff_re.1 (by rw [← ev_H, conjTranspose_one])).symm
  refine ⟨(((Real.sqrt (ev v 1).re)⁻¹ : ℝ) : ℂ) • v, by rw [mulVec_smul, hv', smul_comm], ?_⟩
  have e : star v ⬝ᵥ v = ((ev v 1).re : ℂ) := by rw [← hr]; unfold ev; rw [one_mulVec]
  rw [star_smul, smul_dotProduct, dotProduct_smul, e, smul_eq_mul, smul_eq_mul, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
  congr 1
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
end vec

variable {A J : Type} [Fintype A] [LinearOrder A] [Nonempty A] [Fintype J] [LinearOrder J] {κ : FreeAlgebra ℝ (A × A)} {ω : J → A → ℝ} (B : PB κ ω)

/-- The word of one block in units of the kernel; its norm does not depend on `lam`. -/
def d0 (ℓ lam : ℝ) : Mat A := ((2 / (lam * kap ℓ B.rho) : ℝ) : ℂ) • Dw (kk κ) ℓ lam B.rho (oo ω)
omit [Nonempty A] in
theorem d0_norm {ℓ lam : ℝ} (hk : 0 < kap ℓ B.rho) (hl : 0 < lam) : ‖d0 B ℓ lam‖ = 2 / kap ℓ B.rho * ‖Dw (kk κ) ℓ 1 B.rho (oo ω)‖ := by
  have e : Dw (kk κ) ℓ lam B.rho (oo ω) = (lam : ℂ) • Dw (kk κ) ℓ 1 B.rho (oo ω) := by unfold Dw; rw [Complex.ofReal_one, one_smul]
  unfold d0
  rw [e, smul_smul, ← Complex.ofReal_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; congr 1; field_simp
omit [Nonempty A] in
theorem d0_ker {ℓ lam : ℝ} (hk : 0 < kap ℓ B.rho) (hl : 0 < lam) : B.p * d0 B ℓ lam * B.p = B.Sm := by
  unfold d0
  rw [mul_smul_comm, smul_mul_assoc, word_ker, smul_smul, ← Complex.ofReal_mul]
  have : 2 / (lam * kap ℓ B.rho) * (lam * kap ℓ B.rho / 2) = 1 := by field_simp
  rw [this, Complex.ofReal_one, one_smul]

set_option maxHeartbeats 3200000 in
/-- **The local inequality for electrons.** -/
theorem electrons_local (hJ : 0 < B.J0) (ha : 0 ≤ B.an) (ha' : B.an ≤ 2 / 5) : ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∃ a : ℝ, 0 < a ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n], 10000000000 ≤ 2 * n → NoFlux.LocalMatter (Eel (n := n) κ ω lam) a C := by
  -- the numbers that depend on the anisotropy
  obtain ⟨q, hqd⟩ : ∃ q : ℝ, q = Real.sqrt (B.an + 7 / 2) := ⟨_, rfl⟩
  have q2 : q ^ 2 = B.an + 7 / 2 := by rw [hqd, Real.sq_sqrt (by linarith)]
  have qp : 0 < q := by rw [hqd]; exact Real.sqrt_pos.2 (by linarith)
  have q1 : 1 ≤ q := by nlinarith
  have q3 : q ≤ 19749 / 10000 := by nlinarith
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : ℝ, g₀ = 1 - q * (5063 / 10000) := ⟨_, rfl⟩
  have g0 : 0 < g₀ := by rw [hg₀]; linarith
  have g1 : g₀ ≤ 1 := by rw [hg₀]; linarith
  -- the length of the slot
  have hCk : 0 ≤ B.Ck := by unfold PB.Ck; positivity
  obtain ⟨ℓ, hℓd⟩ : ∃ ℓ : ℝ, ℓ = max (2 * B.Ck / B.J0) ((1 + g₀ / 64) * B.Ck / (g₀ / 64 * B.J0)) + 1 := ⟨_, rfl⟩
  have l1 : 2 * B.Ck / B.J0 ≤ ℓ := by rw [hℓd]; exact (le_max_left _ _).trans (by linarith)
  have l2 : (1 + g₀ / 64) * B.Ck / (g₀ / 64 * B.J0) ≤ ℓ := by rw [hℓd]; exact (le_max_right _ _).trans (by linarith)
  have l0 : 0 < ℓ := by rw [hℓd]; exact add_pos_of_nonneg_of_pos ((div_nonneg (by linarith) hJ.le).trans (le_max_left _ _)) one_pos
  obtain ⟨k, hkd⟩ : ∃ k : ℝ, k = kap ℓ B.rho := ⟨_, rfl⟩
  have hk : 0 < k := hkd ▸ lt_of_lt_of_le (by positivity) (B.kap_pos l0 hJ l1)
  have hk2 : ℓ * B.J0 ≤ (1 + g₀ / 64) * k := by
    have h1 := (B.kap_bounds l0).1
    rw [← hkd] at h1
    rw [div_le_iff₀ (by positivity)] at l2
    nlinarith
  -- the constants of the dressing
  obtain ⟨la, la0, Ca, Ca0, Hop⟩ := op2 B hJ 3 l0 l1
  obtain ⟨lb, lb0, Cb, Cb0, Hrare⟩ := few_broken B 3
  obtain ⟨lc, lc0, Cc, Cc0, Hdr⟩ := dressing_pb B 3
  obtain ⟨ld, ld0, Cd, Cd0, Hw⟩ := dress_word B 3 l0
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = 2 / k * ‖Dw (kk κ) ℓ 1 B.rho (oo ω)‖ + 1 := ⟨_, rfl⟩
  have c10 : 0 < c₁ := by rw [hc₁]; positivity
  obtain ⟨Ce, hCe⟩ : ∃ Ce : ℝ, Ce = 2 * Cd / k + Cc * c₁ + 1 := ⟨_, rfl⟩
  have Ce0 : 0 < Ce := by rw [hCe]; positivity
  obtain ⟨Cr, hCr⟩ : ∃ Cr : ℝ, Cr = 2 * Cb + 2 * Cc ^ 2 + 1 := ⟨_, rfl⟩
  have Cr1 : 1 ≤ Cr := by rw [hCr]; linarith [sq_nonneg Cc]
  have N0 := NT_nonneg ω
  have Nv0 : 0 ≤ Nv B := by unfold Nv; have := Cy_nonneg B; positivity
  obtain ⟨CK, hCK⟩ : ∃ CK : ℝ, CK = 96 * NT ω * Cr ^ 2 + 4608 * Nv B * Cr + 2 * Cc := ⟨_, rfl⟩
  have CK0 : 0 ≤ CK := by rw [hCK]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + 32 * Ca + 64 * (CK * ℓ / k) + 8 * (Cr ^ 2 + 4 * c₁ * Cr + 4 * Ce) + Cr := ⟨_, rfl⟩
  have x1 : 0 ≤ CK * ℓ / k := by positivity
  have x2 : 0 ≤ Cr ^ 2 + 4 * c₁ * Cr + 4 * Ce := by positivity
  have M0 : 0 < M := by rw [hM]; positivity
  refine ⟨min (min la lb) (min (min lc ld) (g₀ / M)), by positivity, fun lam p0 p1 => ?_⟩
  have pa : lam ≤ la := p1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have pb : lam ≤ lb := p1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have pc : lam ≤ lc := p1.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have pd : lam ≤ ld := p1.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have pM : lam * M ≤ g₀ := (le_div_iff₀ M0).1 (p1.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have pM' : lam * 1 + lam * (32 * Ca) + lam * (64 * (CK * ℓ / k)) + lam * (8 * (Cr ^ 2 + 4 * c₁ * Cr + 4 * Ce)) + lam * Cr ≤ g₀ := le_trans (le_of_eq (by rw [hM]; ring)) pM
  have y1 : 0 ≤ lam * (32 * Ca) := by positivity
  have y2 : 0 ≤ lam * (64 * (CK * ℓ / k)) := by positivity
  have y3 : 0 ≤ lam * (8 * (Cr ^ 2 + 4 * c₁ * Cr + 4 * Ce)) := by positivity
  have y4 : 0 ≤ lam * Cr := by positivity
  have lam1 : lam ≤ 1 := by linarith
  -- the coupling of the pairs, the time of the measurement
  obtain ⟨Jl, hJl⟩ : ∃ Jl : ℝ, Jl = lam ^ 2 * k / (2 * ℓ) := ⟨_, rfl⟩
  have Jl0 : 0 < Jl := by rw [hJl]; positivity
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = ℓ * B.J0 / k * (q ^ 2 / 2) + CK * (2 * ℓ * lam / k) := ⟨_, rfl⟩
  have μ0 : 0 ≤ μ := by rw [hμ]; positivity
  have hs0 : 0 < g₀ / 28 := by positivity
  refine ⟨g₀ / 28 * Jl * (g₀ / 4), by positivity, g₀ / 28 * Jl * ((q / 2 + g₀ / 16) * 152 + μ / (2 * q)), by positivity, fun n _ hn => ?_⟩
  have hpos : (0 : ℝ) ≤ g₀ / 28 * Jl * ((q / 2 + g₀ / 16) * 152 + μ / (2 * q)) := by positivity
  refine ⟨Eel_zero_le B.herm B.orth B.ph B.fix p0.le, fun 𝒜 => (NoFlux.local_iff (by positivity) 𝒜).2 fun W hW => ?_⟩
  haveI : NeZero (2 * n) := ⟨by have := NeZero.ne n; omega⟩
  have hL : Even (2 * n) := even_two_mul n
  have hE0le := Eel_zero_le (n := n) B.herm B.orth B.ph B.fix p0.le 𝒜
  have hWD : (Lap (𝒜 : Bond 3 (2 * n) → ℝ) - diagonal fun x => (W x : ℂ)).PosSemidef := (XYT.weight_iff _ W).2 hW.2
  have hW0 : ∀ x, 0 ≤ W x := hW.1
  by_cases hA : (Lap (𝒜 : Bond 3 (2 * n) → ℝ)).PosDef
  swap
  · have hz : ∑ x, W x = 0 := sum_eq_zero fun x _ => XYT.weight_zero _ hA hW0 hWD x
    have hz' : (∑ x : NoFlux.Site (2 * n), W x) = 0 := hz
    rw [hz', mul_zero]; linarith
  -- the ground state and the dressing
  have hsp := Eel_spec (n := n) B.herm ω lam 𝒜
  have hsp0 := Eel_spec (n := n) B.herm ω lam (0 : NoFlux.Bond (2 * n) → ℝ)
  obtain ⟨E, hE⟩ : ∃ E, E = Eel (n := n) κ ω lam 𝒜 := ⟨_, rfl⟩
  obtain ⟨E₀, hE₀⟩ : ∃ E₀, E₀ = Eel (n := n) κ ω lam 0 := ⟨_, rfl⟩
  rw [← hE] at hsp ⊢; rw [← hE₀] at hsp0 ⊢
  obtain ⟨ψ0, hψ0, hψ1⟩ := unit_vec hsp.1
  have h10 : (ev ψ0 1).re = 1 := by unfold ev; rw [one_mulVec, hψ1, Complex.one_re]
  have hrare := Hrare lam p0 pb (fun _ => n) (toBnd 𝒜) E ψ0 hsp hψ0 hψ1
  obtain ⟨U, -, U1, U2, ⟨ι, iι, Z, tr, z1, z2, z3⟩, U3⟩ := Hdr lam p0 pc (fun _ => n) (toBnd 𝒜)
  have hw := Hw lam p0 pd (fun _ => n) (toBnd 𝒜)
  have hS := spin_el (n := n) B
  -- the words
  let X1 : Site 3 (2 * n) → Mat (Bl n ×ₗ A) := fun x => emB (st x) (d0 B ℓ lam)
  let DU : Site 3 (2 * n) → Mat (Bl n ×ₗ A) := fun x => Uᴴ * Dn B ℓ lam (toBnd 𝒜) (st x) * U
  have nX1 : ∀ x, ‖X1 x‖ ≤ c₁ := fun x => by
    show ‖(emB (st x) (d0 B ℓ lam) : Mat (Bl n ×ₗ A))‖ ≤ c₁
    rw [emB_norm, d0_norm B (hkd ▸ hk) p0, ← hkd, hc₁]; linarith
  have nP : ∀ x, ‖Pe (n := n) B x‖ ≤ 1 := fun x => by unfold Pe; rw [emB_norm]; exact B.p_norm
  have nR2 : ∀ x, ‖DU x - X1 x‖ ≤ Ce * lam := fun x => by
    have e1 : DU x - X1 x = Uᴴ * (Dn B ℓ lam (toBnd 𝒜) (st x) - X1 x) * U + (Uᴴ * X1 x * U - X1 x) := by simp only [DU]; noncomm_ring
    have e2 : Dn B ℓ lam (toBnd 𝒜) (st x) - X1 x = ((2 / (lam * k) : ℝ) : ℂ) • (Dw (HA κ ω (fun _ => lam) (toBnd 𝒜)) ℓ lam B.rho (orb ω (st x)) - emB (st x) (Dw (kk κ) ℓ lam B.rho (oo ω))) := by
      simp only [X1]; unfold Dn d0; rw [map_smul, ← smul_sub, hkd]
    have n1 : ‖Dn B ℓ lam (toBnd 𝒜) (st x) - X1 x‖ ≤ 2 * Cd / k * lam := by
      rw [e2, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc _ ≤ 2 / (lam * k) * (Cd * lam ^ 2) := mul_le_mul_of_nonneg_left (hw (st x)) (by positivity)
        _ = _ := by field_simp
    have n2 : ‖Uᴴ * X1 x * U - X1 x‖ ≤ Cc * lam * c₁ := (U3 (st x) (d0 B ℓ lam)).trans (mul_le_mul_of_nonneg_left (by have := nX1 x; simp only [X1] at this; rwa [emB_norm] at this) (by positivity))
    rw [e1]
    refine (norm_add_le _ _).trans ((add_le_add ((conj_norm U1 _).trans n1) n2).trans ?_)
    rw [hCe]; nlinarith
  have hRd : ∀ x, DU x - Se (n := n) B x = (1 - Pe B x) * X1 x + Pe B x * X1 x * (1 - Pe B x) + (DU x - X1 x) := fun x => by
    have e : Pe (n := n) B x * X1 x * Pe B x = Se B x := by simp only [X1]; unfold Pe Se; rw [← map_mul, ← map_mul, d0_ker B (hkd ▸ hk) p0]
    rw [← e]; noncomm_ring
  -- the operator inequality in the dressed frame
  have hE0m : (E₀ : ℂ) • (1 : Mat (Bl n ×ₗ A)) ≤ HA κ ω (fun _ => lam) 0 := by
    refine Matrix.le_iff.2 (XYT.psd_of_br ?_ fun u => ?_)
    · refine (HA_herm (L := fun _ : Fin 3 => n) B.herm ω (fun _ => lam) 0).sub ?_
      unfold IsHermitian; rw [conjTranspose_smul, conjTranspose_one, RCLike.star_def, Complex.conj_ofReal]
    · have h := lowest_le (HA_herm (L := fun _ : Fin 3 => n) B.herm ω (fun _ => lam) 0) hsp0 u
      show 0 ≤ (ev u (HA κ ω (fun _ => lam) 0 - (E₀ : ℂ) • 1)).re
      rw [ev_sub, ev_smul, Complex.sub_re, Complex.re_ofReal_mul]; linarith
  have hop : ∀ (f : Site 3 (2 * n) → ℂ) (φ : Finset (Bl n ×ₗ A) → ℂ), Jl * (2 * (∑ b : Bond 3 (2 * n), conj (f b.1 - Complex.exp (Complex.I * 𝒜 b) * f (tip b)) *
        (ev φ (Se B b.1 + (DU b.1 - Se B b.1)) - Complex.exp (Complex.I * 𝒜 b) * ev φ (Se B (tip b) + (DU (tip b) - Se B (tip b))))).re
      - (1 + Ca * lam ^ 2) * (∑ b : Bond 3 (2 * n), Complex.normSq (f b.1 - Complex.exp (Complex.I * 𝒜 b) * f (tip b))) * (ev φ 1).re)
      ≤ (ev φ (Uᴴ * HA κ ω (fun _ => lam) (toBnd 𝒜) * U)).re - E₀ * (ev φ 1).re := fun f φ => by
    have h1 := Hop lam p0 pa (fun _ => n) (toBnd 𝒜) (fun x : Bl n => f x) E₀ hE0m
    have h2 := (Complex.le_def.1 ((Matrix.le_iff.1 h1).dotProduct_mulVec_nonneg (U *ᵥ φ))).1
    change (0 : ℂ).re ≤ (ev (U *ᵥ φ) _).re at h2
    have u1 : ev (U *ᵥ φ) 1 = ev φ 1 := by rw [ev_sand, mul_one, U1]
    have hb : ∀ (h : ℂ) (X : Mat (Bl n ×ₗ A)), (ev (U *ᵥ φ) (bt h X)).re = 2 * (conj h * ev (U *ᵥ φ) X).re := fun h X => by
      unfold bt; rw [ev_add, ev_smul, ev_smul, ev_H, Complex.add_re]
      have : (h * conj (ev (U *ᵥ φ) X)).re = (conj h * ev (U *ᵥ φ) X).re := by rw [← Complex.conj_re, map_mul, Complex.conj_conj]
      rw [this]; ring
    rw [ev_sub, ev_sub, ev_smul, ev_smul, ev_sub, ev_smul, ev_sum, u1, Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum,
      Complex.zero_re] at h2
    simp only [hb] at h2
    rw [← mul_sum, ← Equiv.sum_comp (bE (n := n)), ← Equiv.sum_comp (bE (n := n)) (fun β => Complex.normSq _), ← Complex.re_sum, ← hkd, ← hJl] at h2
    have e1 : ∀ x, ev φ (Se B x + (DU x - Se B x)) = ev (U *ᵥ φ) (Dn B ℓ lam (toBnd 𝒜) (st x)) := fun x => by rw [add_sub_cancel, ev_sand]
    simp only [e1]
    rw [ev_sand (M := U) (HA κ ω (fun _ => lam) (toBnd 𝒜)) φ] at h2
    refine le_trans (le_of_eq ?_) (sub_nonneg.1 h2)
    refine congrArg (fun z : ℝ => Jl * z) (congrArg₂ (fun u v : ℝ => u - v) ?_ ?_)
    · refine congrArg (fun z : ℂ => 2 * z.re) (sum_congr rfl fun b _ => ?_)
      rw [ev_sub, ev_smul, bE_nx, bE_fst]; rfl
    · refine congrArg (fun z : ℝ => (1 + Ca * lam ^ 2) * z * (ev φ 1).re) (sum_congr rfl fun b _ => ?_)
      rw [bE_nx, bE_fst]; rfl
  -- broken pairs are rare in the dressed ground state
  have hq : ∀ x, (ev (Uᴴ *ᵥ ψ0) (1 - Pe (n := n) B x)).re ≤ (Cr * lam) ^ 2 := fun x => by
    have e : (1 : Mat (Bl n ×ₗ A)) - Pe B x = emB (st x) (1 - B.p) := by unfold Pe; rw [map_sub, map_one]
    have h2 : ‖Uᴴ * (1 - Pe B x) * U - (1 - Pe B x)‖ ≤ Cc * lam := by
      rw [e]; exact (U3 (st x) (1 - B.p)).trans (mul_le_of_le_one_right (by positivity) B.q_norm)
    have h3 := rare_conj U1 U2 (hS.QH x) (hS.QQ x) h2 h10 (q := Cb * lam ^ 2) (by rw [e]; exact hrare (st x))
    refine h3.trans ?_
    have h4 : (2 * Cb + 2 * Cc ^ 2) * lam ^ 2 ≤ Cr ^ 2 * lam ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    nlinarith
  have h1ψ : (ev (Uᴴ *ᵥ ψ0) 1).re = 1 := by rw [ev_sand, conjTranspose_conjTranspose, mul_one, U2, h10]
  -- the destroyed energy
  have hdest : ∀ a t : Site 3 (2 * n) → Site 3 (2 * n) → ℂ, Bi a t → (∀ x, ∑ m, t m x * a m x = 1 / 2) → (∀ b : Bond 3 (2 * n), Gam a b.1 (tip b) = 0 ∧ Gam a (tip b) b.1 = 0) →
      ∀ τ, 0 ≤ τ → (ev (Uᴴ *ᵥ ψ0) (fl (Gen a (Se B)) τ (Gen a (Se B) (Uᴴ * HA κ ω (fun _ => lam) (toBnd 𝒜) * U)))).re ≤ Jl * μ * ∑ x, (Gam a x x).re := fun a t hb hb' hΓ τ hτ => by
    have eH : Uᴴ * HA κ ω (fun _ => lam) (toBnd 𝒜) * U = (∑ x : Bl n, emB x (kk κ)) + (lam : ℂ) • ∑ b : Bond 3 (2 * n), (1 - PP2 (Pe B) b) * Tb ω (toBnd 𝒜) (bE b) * (1 - PP2 (Pe B) b)
        + ((lam ^ 2 : ℝ) : ℂ) • ∑ b : Bond 3 (2 * n), ∑ b' : Bond 3 (2 * n), V2 B (toBnd 𝒜) (bE b) (bE b') + ((lam ^ 3 : ℝ) : ℂ) • ∑ i, tr i := by
      rw [z3]
      congr 3
      · congr 1
        rw [← Equiv.sum_comp (bE (n := n))]; exact sum_congr rfl fun b _ => by unfold Gj; rw [PP2_el]
      · rw [← Equiv.sum_comp (bE (n := n))]; exact sum_congr rfl fun b _ => (Equiv.sum_comp (bE (n := n)) _).symm
    have nmem : ∀ {x : Site 3 (2 * n)} {b : Bond 3 (2 * n)}, x ≠ b.1 → x ≠ tip b → st x ∉ ({(bE b).1, nx (bE b)} : Finset (Bl n)) := fun {x b} h1 h2 => by
      rw [mem_insert, mem_singleton, not_or, bE_nx, bE_fst]; exact ⟨h1, h2⟩
    have hra := rate_all (n := Finset (Bl n ×ₗ A)) (Z := fun i => (Z i : Finset (Site 3 (2 * n)))) hS (by omega) hb hb' hΓ hτ h1ψ (show 0 < Cr * lam by positivity) hq p0.le N0 Nv0 hJ.le ha (by linarith) 𝒜
      (C := Cc) (J₀ := B.J0) (α := B.an) (c₀ := B.c0) (N := NT ω) (N' := Nv B) eH (kk_comm B)
      (fun b x hx => by
        rw [mem_insert, mem_singleton, not_or] at hx
        exact lc_of_loc B (Tb_loc ω (toBnd 𝒜) (bE b)) (nmem hx.1 hx.2))
      (fun b => Tb_norm ω (toBnd 𝒜) (bE b))
      (fun b b' x hx => by
        rw [mem_union, not_or, mem_insert, mem_singleton, not_or, mem_insert, mem_singleton, not_or] at hx
        have hz : st x ∉ ({(bE b).1, nx (bE b)} ∪ {(bE b').1, nx (bE b')} : Finset (Bl n)) := by rw [mem_union, not_or]; exact ⟨nmem hx.1.1 hx.1.2, nmem hx.2.1 hx.2.2⟩
        refine lc_of_loc B (Z := {(bE b).1, nx (bE b)} ∪ {(bE b').1, nx (bE b')}) ?_ hz
        have k1 : Loc ({(bE b).1, nx (bE b)} ∪ {(bE b').1, nx (bE b')} : Finset (Bl n)) (Tb ω (toBnd 𝒜) (bE b) + Gj B (toBnd 𝒜) (bE b)) :=
          ((Tb_loc ω (toBnd 𝒜) (bE b)).add (Gb_loc B (toBnd 𝒜) (bE b))).mono subset_union_left
        have k2 : Loc ({(bE b).1, nx (bE b)} ∪ {(bE b').1, nx (bE b')} : Finset (Bl n)) (yb B (toBnd 𝒜) (bE b') - (yb B (toBnd 𝒜) (bE b'))ᴴ) :=
          ((yb_loc B (toBnd 𝒜) (bE b')).sub (yb_loc B (toBnd 𝒜) (bE b')).H).mono subset_union_right
        unfold V2; exact ((k1.mul k2).sub (k2.mul k1)).smul _)
      (fun b b' => V2_norm B (toBnd 𝒜) (bE b) (bE b'))
      (fun b b' hm => by
        refine V2_far B (toBnd 𝒜) ?_
        rw [bE_nx, bE_nx, bE_fst, bE_fst]
        have hm' : b'.1 ≠ b.1 ∧ tip b' ≠ b.1 ∧ b'.1 ≠ tip b ∧ tip b' ≠ tip b := by
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
          · unfold meet at hm; rw [if_pos h] at hm
            have p : ∀ (c : Prop) [Decidable c], (0 : ℝ) ≤ if c then 1 else 0 := fun c _ => by split_ifs <;> norm_num
            linarith [p (b'.1 = b.1), p (tip b' = b.1), p (b'.1 = tip b), p (tip b' = tip b)]
        rw [disjoint_left]
        intro z h1 h2
        rw [mem_insert, mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact hm'.1 (h2.symm.trans h1)
        · exact hm'.2.1 (h2.symm.trans h1)
        · exact hm'.2.2.1 (h2.symm.trans h1)
        · exact hm'.2.2.2 (h2.symm.trans h1))
      (fun b b' h => by
        obtain ⟨z, -, hz⟩ := V2_off B (toBnd 𝒜) (fun _ => by omega) (β := bE b) (β' := bE b') (fun e => h (bE.injective e))
        exact ⟨(z : Site 3 (2 * n)), hz⟩)
      (fun b => mag_el B hJ.ne' 𝒜 b)
      (fun i x hx => lc_of_loc B (z1 i) hx)
      (fun x => by
        refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (z2 x)
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd h1 h2
        · exact absurd h2 h1
        · rfl)
    refine hra.trans (le_of_eq ?_)
    congr 1
    rw [hJl, hμ, q2, hCK]; field_simp; ring
  -- the theorem on the feedback
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / (2 * q) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  have c1 : c ≤ 1 := by rw [hc, div_le_one (by positivity)]; linarith
  have hfeed := feed (n := Finset (Bl n ×ₗ A)) hL hS hA hW0 hWD Jl0.le (show 0 ≤ Ca * lam ^ 2 by positivity) (by nlinarith) (mul_nonneg Jl0.le μ0) c10 (show 0 < Ce * lam by positivity)
    (show 0 < Cr * lam by positivity) (by linarith) c0 hs0.le hRd nX1 (fun x => (norm_mul_le _ _).trans ((mul_le_mul (nP x) (nX1 x) (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _)))) nR2 hop h1ψ hq hdest
  have hT := sqrtR_three hL hn 𝒜 hA hW0 hWD
  have hEψ : (ev (Uᴴ *ᵥ ψ0) (Uᴴ * HA κ ω (fun _ => lam) (toBnd 𝒜) * U)).re = E := by
    have e1 : U * (Uᴴ * HA κ ω (fun _ => lam) (toBnd 𝒜) * U) * Uᴴ = HA κ ω (fun _ => lam) (toBnd 𝒜) := by
      calc _ = (U * Uᴴ) * HA κ ω (fun _ => lam) (toBnd 𝒜) * (U * Uᴴ) := by simp only [mul_assoc]
        _ = _ := by rw [U2, one_mul, mul_one]
    rw [ev_sand, conjTranspose_conjTranspose, e1]
    unfold ev; rw [hψ0, dotProduct_smul, hψ1, smul_eq_mul, mul_one, Complex.ofReal_re]
  rw [hEψ] at hfeed
  have hsW : 0 ≤ ∑ x, W x := sum_nonneg fun x _ => hW0 x
  refine final_num (T := ∑ x, W x * Real.sqrt (Rx 𝒜 x)) (K := Jl * μ) (e₁ := Ca * lam ^ 2) (r2 := (Cr * lam) ^ 2) (d := 4 * c₁ * (Cr * lam) + 4 * (Ce * lam)) g0 qp (by rw [hg₀]; ring) hc Jl0.le rfl hs0.le
    (sum_nonneg fun x _ => mul_nonneg (hW0 x) (Real.sqrt_nonneg _)) hT hsW ?_ ?_ ?_ hfeed
  · exact num1 g0.le c1
  · exact num2 lam1 p0.le (by linarith)
  · exact num3 q1 (by linarith) hk hk2 hμ lam1 p0.le Ca0 x1 g0.le (by linarith) (by linarith)
end EM

#print axioms EM.electrons_local
