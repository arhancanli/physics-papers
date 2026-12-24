/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYLocal.Kernel
import PT2Number

/-!
# `d = 3`: the local inequality with numbers

`trW_three`: `Tr W phi(Δ_A) ≤ 0.5063 Σ W + 152` for even `L ≥ 10¹⁰`, every gauge field, every `0 ≤ W ≤ Δ_A`  (`(d(d+1))^{1/4} · 0.5063 = 0.9424 < 1`).
`local_bound_three`: `E(A) - E(0) ≥ Σ W / 3000 - 4`.
-/

open Matrix Finset
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace XYT

theorem lq_eps {L : ℕ} [NeZero L] (q : Site 3 L) : lq q = Potts.LS.eps q := by
  unfold lq Potts.LS.eps; rw [mul_sum]; exact sum_congr rfl fun μ _ => by ring

theorem trW_three {L : ℕ} [NeZero L] (hL : Even L) (h10 : 10000000000 ≤ L) (A : Bond 3 L → ℝ) (hA : (Lap A).PosDef) {W : Site 3 L → ℝ} (hW : ∀ x, 0 ≤ W x)
    (hWD : (Lap A - diagonal fun x => (W x : ℂ)).PosSemidef) : trW A W ≤ 5063 / 10000 * ∑ x, W x + 152 := by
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
  have hk := kernel (d := 3) (by norm_num) hL A hA hW hWD (lam := 5063 / 10000) (by norm_num) N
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
  refine hk.trans ?_
  have c1 : (5063 / 10000 : ℝ) / 2 + σ / (2 * ((3 : ℕ) : ℝ)) / (2 * (5063 / 10000)) ≤ 5063 / 10000 := by
    have e : σ / (2 * ((3 : ℕ) : ℝ)) / (2 * (5063 / 10000)) = σ * (10000 / 60756) := by push_cast; ring
    rw [e]; linarith
  have c2 : V * pn 3 (2 * n) (2 * N) / (2 * (5063 / 10000 : ℝ)) ≤ 152 := by
    rw [div_le_iff₀ (by norm_num)]; linarith
  exact add_le_add (mul_le_mul_of_nonneg_right c1 hW0) c2

/-- **The local bound in three dimensions**: every gauge field, every multiplication operator `0 ≤ W ≤ Δ_A`, even `L ≥ 10¹⁰`. -/
theorem local_bound_three {L : ℕ} [NeZero L] (hL : Even L) (h10 : 10000000000 ≤ L) {E₀ E : ℝ} (h₀ : IsLowest (H (d := 3) (L := L) 0) E₀)
    (A : Bond 3 L → ℝ) (hE : IsLowest (H A) E) {W : Site 3 L → ℝ} (hW : ∀ x, 0 ≤ W x)
    (hWD : (Lap A - diagonal fun x => (W x : ℂ)).PosSemidef) : 1 / 3000 * ∑ x, W x - 4 ≤ E - E₀ := by
  by_cases hA : (Lap A).PosDef
  swap
  · have hz : ∑ x, W x = 0 := sum_eq_zero fun x _ => weight_zero A hA hW hWD x
    have := diamagnetic hL h₀ A hE
    rw [hz]; linarith
  have hk := trW_three hL h10 A hA hW hWD
  have hloc := local_inequality (d := 3) (by norm_num) hL (by omega) h₀ A hE hW hWD (s := 1 / 40) (by norm_num) (by norm_num)
  have hW0 : 0 ≤ ∑ x, W x := sum_nonneg fun x _ => hW x
  -- the numbers
  have j1 : jd 3 ≤ 346411 / 100000 := by
    unfold jd; rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have j2 : 346407 / 100000 ≤ jd 3 := by
    unfold jd; refine Real.le_sqrt_of_sq_le ?_; norm_num
  have j3 : Real.sqrt (jd 3 / (1 - 1 / 40)) ≤ 188493 / 100000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    calc jd 3 / (1 - 1 / 40) ≤ (346411 / 100000) / (1 - 1 / 40) := div_le_div_of_nonneg_right j1 (by norm_num)
      _ ≤ _ := by norm_num
  have j4 : 18612 / 10000 ≤ Real.sqrt (jd 3) := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ j2); norm_num
  have j5 : Real.sqrt (2 * ((3 : ℕ) : ℝ)) ≤ 24495 / 10000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have j6 : kap 3 ≤ 6581 / 10000 := by
    unfold kap
    rw [div_le_iff₀ (by linarith)]
    linarith
  have j7 := kap_nonneg 3
  have j8 : 9838 / 10000 * ∑ x, W x ≤ (∑ x, W x) / (1 + kap 3 * (1 / 40)) := by
    rw [le_div_iff₀ (by linarith)]
    have : 9838 / 10000 * (1 + kap 3 * (1 / 40)) ≤ 1 := by linarith
    calc _ = (∑ x, W x) * (9838 / 10000 * (1 + kap 3 * (1 / 40))) := by ring
      _ ≤ (∑ x, W x) * 1 := mul_le_mul_of_nonneg_left this hW0
      _ = _ := mul_one _
  have j9 : Real.sqrt (jd 3 / (1 - 1 / 40)) * trW A W ≤ 188493 / 100000 * (5063 / 10000 * ∑ x, W x + 152) :=
    (mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg _)).trans (mul_le_mul_of_nonneg_right j3 (by linarith))
  linarith
end XYT
