/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYLocal.Three

/-!
# The diagonal of `R = ½ ((Lap A)⁻¹ + (4d - Lap A)⁻¹)`, weighted with `W`

`kernelR`: `∑ W_x R_xx ≤ (s_N / 2d) ∑ W + V p_{2N}` for every gauge field: the first part of the proof of `XYT.kernel` (`XYLocal/Kernel.lean`), copied.
`sqrtR_three`: in `d = 3`, even `L ≥ 10¹⁰`: `∑ W_x R_xx^{1/2} ≤ 0.5063 ∑ W + 152`.
-/

open Matrix Finset
open scoped ComplexConjugate ComplexOrder MatrixOrder

noncomputable section

namespace EM
open XYT
variable {d L : ℕ} [NeZero L]

/-- The diagonal of `R`. -/
def Rx (A : Bond d L → ℝ) (x : Site d L) : ℝ :=
  (((Lap A)⁻¹ x x).re + ((((4 * d : ℝ) : ℂ) • (1 : Matrix (Site d L) (Site d L) ℂ) - Lap A)⁻¹ x x).re) / 2

theorem kernelR (hd : 0 < d) (hL : Even L) (A : Bond d L → ℝ) (hA : (Lap A).PosDef) {W : Site d L → ℝ} (hW : ∀ x, 0 ≤ W x)
    (hWD : (Lap A - diagonal fun x => (W x : ℂ)).PosSemidef) (N : ℕ) :
    ∑ x, W x * Rx A x ≤ (∑ n ∈ range N, pn d L (2 * n)) / (2 * d) * ∑ x, W x + Fintype.card (Site d L) * pn d L (2 * N) := by
  unfold Rx
  have hdr : (0 : ℝ) < 2 * d := mul_pos two_pos (by exact_mod_cast hd)
  have hD' := flip_pos hL A hA
  have hWD' := flip_weight hL A hWD
  have hWp : (diagonal fun x => (W x : ℂ)).PosSemidef := posSemidef_diagonal_iff.2 fun x => by rw [Complex.le_def]; simpa using hW x
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ((2 * d : ℝ) : ℂ) := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by rw [hc]; exact_mod_cast hdr.ne'
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Site d L) (Site d L) ℂ, T = c⁻¹ • hm A := ⟨_, rfl⟩
  have eT : c • T = hm A := by rw [hT, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  have hTH : Tᴴ = T := by
    rw [hT]; unfold hm
    rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, (Lap_psd A).1.eq, hc]
    simp only [RCLike.star_def, map_inv₀, Complex.conj_ofReal]
  have eD : Lap A = c • (1 - T) := by rw [smul_sub, eT]; unfold hm; rw [← hc]; abel
  have eD' : ((4 * d : ℝ) : ℂ) • (1 : Matrix (Site d L) (Site d L) ℂ) - Lap A = c • (1 + T) := by
    rw [smul_add, eT]; unfold hm; rw [← hc, show ((4 * d : ℝ) : ℂ) = c + c by rw [hc]; push_cast; ring, add_smul]; abel
  rw [eD'] at hD' hWD' ⊢
  rw [eD] at hA hWD ⊢
  have hRp := (half_pos hA hD').posSemidef
  generalize hDi : (c • (1 - T))⁻¹ = I1 at *
  generalize hDi' : (c • (1 + T))⁻¹ = I2 at *
  have i1 : I1 * (1 - T) = c⁻¹ • (1 : Matrix (Site d L) (Site d L) ℂ) := by
    have h := pd_inv_mul hA
    rw [hDi, mul_smul_comm] at h
    have h2 := congrArg (fun M => c⁻¹ • M) h
    simp only [smul_smul, inv_mul_cancel₀ hc0, one_smul] at h2
    exact h2
  have i2 : I2 * (1 + T) = c⁻¹ • (1 : Matrix (Site d L) (Site d L) ℂ) := by
    have h := pd_inv_mul hD'
    rw [hDi', mul_smul_comm] at h
    have h2 := congrArg (fun M => c⁻¹ • M) h
    simp only [smul_smul, inv_mul_cancel₀ hc0, one_smul] at h2
    exact h2
  have k1 : T * I1 = I1 * T := by
    rw [← hDi]; exact comm_inv hA (by rw [mul_smul_comm, smul_mul_assoc]; congr 1; noncomm_ring)
  have k2 : T * I2 = I2 * T := by
    rw [← hDi']; exact comm_inv hD' (by rw [mul_smul_comm, smul_mul_assoc]; congr 1; noncomm_ring)
  obtain ⟨R, hR⟩ : ∃ R, R = (1 / 2 : ℂ) • (I1 + I2) := ⟨_, rfl⟩
  rw [← hR] at hRp
  have kR : Commute T R := by
    show T * R = R * T
    rw [hR, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, k1, k2]
  have r1 : R * (1 - T * T) = c⁻¹ • (1 : Matrix (Site d L) (Site d L) ℂ) := by
    have e : (I1 + I2) * (1 - T * T) = (I1 * (1 - T)) * (1 + T) + (I2 * (1 + T)) * (1 - T) := by noncomm_ring
    rw [hR, smul_mul_assoc, e, i1, i2, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul]; module
  obtain ⟨X, hX⟩ : ∃ X, X = T ^ N := ⟨_, rfl⟩
  have hXX : (T * T) ^ N = X * X := by rw [hX]; exact (Commute.refl T).mul_pow N
  have hXH : Xᴴ = X := by rw [hX, conjTranspose_pow, hTH]
  have kX : R * (X * X) = X * R * X := by
    have : X * R = R * X := by rw [hX]; exact (kR.pow_left N).eq
    rw [this, mul_assoc]
  have r2 : R = c⁻¹ • ∑ n ∈ range N, (T * T) ^ n + X * R * X := by
    have h1 : R * (1 - (T * T) ^ N) = c⁻¹ • ∑ n ∈ range N, (T * T) ^ n := by
      rw [← mul_neg_geom_sum, ← mul_assoc, r1, smul_mul_assoc, one_mul]
    rw [← h1, hXX, mul_sub, mul_one, kX]; abel
  -- `W ≤ 2d (1 - T²)`
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Site d L) (Site d L) ℂ, B = c • (1 - T * T) := ⟨_, rfl⟩
  have hBW : (B - diagonal fun x => (W x : ℂ)).PosSemidef := by
    generalize (diagonal fun x => (W x : ℂ)) = w at *
    have a1 : (1 + T) * (1 - T) * (1 + T) + (1 - T) * (1 + T) * (1 - T) = (1 - T * T) + (1 - T * T) := by noncomm_ring
    have a2 : (1 + T) * w * (1 + T) + (1 - T) * w * (1 - T) = (w + w) + (T * w * T + T * w * T) := by noncomm_ring
    have b1 : (1 + T) * (c • (1 - T) - w) * (1 + T) = c • ((1 + T) * (1 - T) * (1 + T)) - (1 + T) * w * (1 + T) := by
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    have b2 : (1 - T) * (c • (1 + T) - w) * (1 - T) = c • ((1 - T) * (1 + T) * (1 - T)) - (1 - T) * w * (1 - T) := by
      rw [mul_sub (1 - T) (c • (1 + T)) w, sub_mul ((1 - T) * (c • (1 + T))) ((1 - T) * w) (1 - T), mul_smul_comm, smul_mul_assoc]
    have e : B - w = (1 / 2 : ℂ) • ((1 + T) * (c • (1 - T) - w) * (1 + T) + (1 - T) * (c • (1 + T) - w) * (1 - T)) + T * w * T := by
      have : (1 + T) * (c • (1 - T) - w) * (1 + T) + (1 - T) * (c • (1 + T) - w) * (1 - T)
          = c • ((1 + T) * (1 - T) * (1 + T) + (1 - T) * (1 + T) * (1 - T)) - ((1 + T) * w * (1 + T) + (1 - T) * w * (1 - T)) := by rw [b1, b2]; module
      rw [this, a1, a2, hB]; module
    have p1 := hWD.mul_mul_conjTranspose_same (1 + T)
    have p2 := hWD'.mul_mul_conjTranspose_same (1 - T)
    have p3 := hWp.mul_mul_conjTranspose_same T
    rw [conjTranspose_add, conjTranspose_one, hTH] at p1
    rw [conjTranspose_sub, conjTranspose_one, hTH] at p2
    rw [hTH] at p3
    rw [e]
    exact ((p1.add p2).smul (by rw [Complex.le_def]; norm_num)).add p3
  have hXRX : (X * R * X).PosSemidef := by
    have := hRp.mul_mul_conjTranspose_same X
    rwa [hXH] at this
  have t1 : (trace (diagonal (fun x => (W x : ℂ)) * (X * R * X))).re ≤ (trace (X * X)).re := by
    have h1 := (Complex.le_def.1 (trace_mul_psd hBW hXRX)).1
    have h2 : B * (X * R * X) = X * X := by
      have kTX : Commute T X := by rw [hX]; exact (Commute.refl T).pow_right N
      have c1 : (1 - T * T) * X = X * (1 - T * T) := ((Commute.one_left X).sub_left (kTX.mul_left kTX)).eq
      have c2 : (1 - T * T) * R = R * (1 - T * T) := ((Commute.one_left R).sub_left (kR.mul_left kR)).eq
      calc B * (X * R * X) = c • (((1 - T * T) * X) * R * X) := by rw [hB]; simp only [smul_mul_assoc, mul_assoc]
        _ = c • (X * ((1 - T * T) * R) * X) := by rw [c1]; simp only [mul_assoc]
        _ = _ := by rw [c2, r1, mul_smul_comm, smul_mul_assoc, mul_one, smul_smul, mul_inv_cancel₀ hc0, one_smul]
    rw [sub_mul, trace_sub, h2, Complex.sub_re, Complex.zero_re] at h1
    linarith
  -- the entries of the powers
  have hp : ∀ n x, ((T ^ (2 * n)) x x).re ≤ pn d L (2 * n) := fun n x => by
    have h1 := (Complex.re_le_norm _).trans (hm_pow_norm A (2 * n) x x)
    rw [adj_pow_diag hd] at h1
    have h2 : (hm A ^ (2 * n)) x x = (((2 * d : ℝ) ^ (2 * n) : ℝ) : ℂ) * (T ^ (2 * n)) x x := by
      rw [← eT, smul_pow, Matrix.smul_apply, smul_eq_mul, hc]; push_cast; ring
    rw [h2, Complex.re_ofReal_mul] at h1
    exact le_of_mul_le_mul_left h1 (pow_pos hdr _)
  have hsq : ∀ n, (T * T) ^ n = T ^ (2 * n) := fun n => by rw [← sq, ← pow_mul]
  have dg : ∀ M : Matrix (Site d L) (Site d L) ℂ, (trace (diagonal (fun x => (W x : ℂ)) * M)).re = ∑ x, W x * (M x x).re := fun M => by
    simp only [trace, diag_apply, diagonal_mul, Complex.re_sum, Complex.re_ofReal_mul]
  have t2 : (trace (X * X)).re ≤ Fintype.card (Site d L) * pn d L (2 * N) := by
    rw [← hXX, hsq]
    simp only [trace, diag_apply, Complex.re_sum]
    refine (sum_le_sum fun x _ => hp N x).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
  have t3 : (trace (diagonal (fun x => (W x : ℂ)) * R)).re
      ≤ (∑ n ∈ range N, pn d L (2 * n)) / (2 * d) * ∑ x, W x + Fintype.card (Site d L) * pn d L (2 * N) := by
    rw [r2, mul_add, trace_add, Complex.add_re]
    refine add_le_add ?_ (t1.trans t2)
    have hci : c⁻¹ = (((2 * d : ℝ)⁻¹ : ℝ) : ℂ) := by rw [hc]; push_cast; rfl
    rw [mul_smul_comm, trace_smul, smul_eq_mul, hci, Complex.re_ofReal_mul, Finset.mul_sum (range N) (fun n => (T * T) ^ n), trace_sum, Complex.re_sum, div_eq_inv_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hdr).le
    rw [sum_mul]
    refine sum_le_sum fun n _ => ?_
    rw [dg, mul_sum]
    exact sum_le_sum fun x _ => by
      rw [hsq]; exact (mul_le_mul_of_nonneg_left (hp n x) (hW x)).trans (le_of_eq (mul_comm _ _))
  refine le_trans (le_of_eq ?_) t3
  rw [dg, hR]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.add_re]; ring

theorem Rx_nonneg (hL : Even L) (A : Bond d L → ℝ) (hA : (Lap A).PosDef) (x : Site d L) : 0 ≤ Rx A x := by
  have h1 := (Complex.le_def.1 (hA.inv.posSemidef.diag_nonneg (i := x))).1
  have h2 := (Complex.le_def.1 ((flip_pos hL A hA).inv.posSemidef.diag_nonneg (i := x))).1
  have h1' : 0 ≤ ((Lap A)⁻¹ x x).re := h1
  have h2' : 0 ≤ ((((4 * d : ℝ) : ℂ) • (1 : Matrix (Site d L) (Site d L) ℂ) - Lap A)⁻¹ x x).re := h2
  unfold Rx; linarith

theorem sqrtR_three {L : ℕ} [NeZero L] (hL : Even L) (h10 : 10000000000 ≤ L) (A : Bond 3 L → ℝ) (hA : (Lap A).PosDef) {W : Site 3 L → ℝ} (hW : ∀ x, 0 ≤ W x)
    (hWD : (Lap A - diagonal fun x => (W x : ℂ)).PosSemidef) : ∑ x, W x * Real.sqrt (Rx A x) ≤ 5063 / 10000 * ∑ x, W x + 152 := by
  obtain ⟨n, rfl⟩ : ∃ n, L = 2 * n := by obtain ⟨n, hn⟩ := hL; exact ⟨n, by omega⟩
  haveI : NeZero n := ⟨by rintro rfl; omega⟩
  have hsharp := Potts.LS.green_le_sharp (h := n) (by omega)
  have hG : ∑ q ∈ univ.erase (0 : Site 3 (2 * n)), 1 / lq q ≤ 25287 / 100000 * ((2 * n : ℕ) : ℝ) ^ 3 := by
    refine le_trans (le_of_eq (sum_congr rfl fun q _ => by rw [lq_eps])) hsharp
  have hcard : (Fintype.card (Site 3 (2 * n)) : ℝ) = ((2 * n : ℕ) : ℝ) ^ 3 := by simp [Site, ZMod.card]
  obtain ⟨V, hVd⟩ : ∃ V : ℝ, V = ((2 * n : ℕ) : ℝ) ^ 3 := ⟨_, rfl⟩
  have hV : (10 : ℝ) ^ 30 ≤ V := by
    have : (10 : ℝ) ^ 10 ≤ ((2 * n : ℕ) : ℝ) := by norm_num; exact_mod_cast h10
    rw [hVd]
    calc (10 : ℝ) ^ 30 = (10 ^ 10) ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) this 3
  have hV0 : 0 < V := lt_of_lt_of_le (by norm_num) hV
  -- `N` close to `V/100`
  let N : ℕ := ⌈V / 100⌉₊
  have hN1 : V / 100 ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) < V / 100 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN1
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ∑ k ∈ range N, pn 3 (2 * n) (2 * k) := ⟨_, rfl⟩
  have hs : σ ≤ 153723 / 100000 := by
    have h1 := sN_le (d := 3) (L := 2 * n) (by norm_num) N
    rw [hcard, ← hVd, ← hσ] at h1
    rw [← hVd] at hG
    refine h1.trans ?_
    rw [inv_mul_le_iff₀ hV0]
    have h30 : (10 : ℝ) ^ 30 = 1000000000000000000000000000000 := by norm_num
    rw [h30] at hV
    push_cast
    first
      | linarith
      | nlinarith
  have hk := kernelR (d := 3) (by norm_num) hL A hA hW hWD N
  have hdec := pn_decay (d := 3) (L := 2 * n) (by norm_num) N
  rw [← hσ] at hk hdec
  rw [hcard, ← hVd] at hk
  have hpn := pn_nonneg (d := 3) (L := 2 * n) (by norm_num) (2 * N)
  have hVp : V * pn 3 (2 * n) (2 * N) ≤ 153723 / 1000 := by
    have h1 : V * pn 3 (2 * n) (2 * N) ≤ 100 * (N * pn 3 (2 * n) (2 * N)) := by
      have := mul_le_mul_of_nonneg_right hN1 hpn
      linarith
    linarith
  have hW0 : 0 ≤ ∑ x, W x := sum_nonneg fun x _ => hW x
  have h1 : ∀ x, W x * Real.sqrt (Rx A x) ≤ W x * (5063 / 20000) + W x * Rx A x * (10000 / 10126) := fun x => by
    have r0 := Rx_nonneg hL A hA x
    have h2 := Real.sq_sqrt r0
    have h3 : Real.sqrt (Rx A x) ≤ 5063 / 20000 + Rx A x * (10000 / 10126) := by nlinarith [sq_nonneg (Real.sqrt (Rx A x) - 5063 / 10000)]
    calc _ ≤ W x * (5063 / 20000 + Rx A x * (10000 / 10126)) := mul_le_mul_of_nonneg_left h3 (hW x)
      _ = _ := by ring
  refine (sum_le_sum fun x _ => h1 x).trans ?_
  rw [sum_add_distrib, ← sum_mul, ← sum_mul]
  have c1 : σ / (2 * ((3 : ℕ) : ℝ)) * ∑ x, W x ≤ 25621 / 100000 * ∑ x, W x := by
    refine mul_le_mul_of_nonneg_right ?_ hW0
    rw [div_le_iff₀ (by norm_num)]; push_cast; linarith
  have h4 := mul_le_mul_of_nonneg_right (hk.trans (add_le_add c1 hVp)) (show (0 : ℝ) ≤ 10000 / 10126 by norm_num)
  linarith
end EM
