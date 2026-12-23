/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.Continuity
import BoseHubbard.LatticeSum

/-!
# The value `γ_0 = 0.35 N` is impossible for `0 < U ≤ 4`

`d = 3`, one particle per site, `L ≥ 30000`. This is the argument of the subsection "The excluded value" of the paper with a rational certificate in
place of the integrals. Suppose `γ_0 = s N`. The infrared bound and the bounds on `M_0` give `ε_q (2γ_q + 1)² ≤ K (ε_q + m)` for all `q ≠ 0`, with
`K = G/(s - 1/10000)` and `m = 2U_0 - 6(1 - G)`; the term `1/10000` absorbs the error of the finite volume (`facts`). Hence `(Θ - ε_q) γ_q` is at most
a constant times `1/ε_q` plus a constant. Summed over `q ≠ 0` with the sum rules and `green_le` this is a contradiction, for each interval of `G`
with its own rational constants (`excluded`).
-/

namespace BoseHubbard
open Finset Sum
open scoped ComplexConjugate InnerProductSpace

/-- One momentum.  The infrared bound `ε (2γ+1)² ≤ K (ε + m)` gives `(Θ - ε) γ ≤ c/ε + P`. -/
theorem point {ε γ K m l T κ A c P : ℝ} (hε : 0 < ε) (hγ : 0 ≤ γ) (hl : 0 < l) (h : ε * (2 * γ + 1) ^ 2 ≤ K * (ε + m))
    (hA : A = 1 / (16 * l) - 1 / 2 + l * K) (hA0 : 0 ≤ A) (hc : T * l * K * m + A * κ ^ 2 ≤ c) (hc0 : 0 ≤ c)
    (hP : T * A - l * K * m - 2 * A * κ ≤ P) (hP0 : 0 ≤ P) : (T - ε) * γ ≤ c * (1 / ε) + P := by
  rcases le_total T ε with h1 | h1
  · have h2 : (T - ε) * γ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hγ
    have h3 : 0 ≤ c * (1 / ε) := by positivity
    linarith
  · have h2 : γ ≤ l * (2 * γ + 1) ^ 2 + 1 / (16 * l) - 1 / 2 := by
      have e : l * (2 * γ + 1) ^ 2 + 1 / (16 * l) - 1 / 2 - γ = (4 * l * (2 * γ + 1) - 1) ^ 2 / (16 * l) := by field_simp; ring
      have : 0 ≤ (4 * l * (2 * γ + 1) - 1) ^ 2 / (16 * l) := by positivity
      linarith
    have h3 : ε * γ ≤ ε * A + l * K * m := by
      rw [hA]
      have a1 := mul_le_mul_of_nonneg_left h hl.le
      have a2 := mul_le_mul_of_nonneg_left h2 hε.le
      linear_combination a1 + a2
    have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr h1)
    have h5 : ε * ((T - ε) * γ) ≤ c + P * ε := by
      have b1 := mul_nonneg hA0 (sq_nonneg (ε - κ))
      have b2 := mul_le_mul_of_nonneg_left hP hε.le
      linear_combination h4 + b1 + b2 + hc
    have h6 : c * (1 / ε) + P = (c + P * ε) / ε := by field_simp
    rw [h6, le_div_iff₀ hε]; linarith

/-- The finite-volume error of the infrared bound is absorbed in `s`: `s → s - 1/10000`. -/
theorem absorb {ε γ G V M0 L s U0 : ℝ} (hs : 1 / 4 ≤ s) (hU6 : U0 ≤ 6) (hL : 30000 ≤ L) (hV : V = L ^ 3) (hε : 16 / L ^ 2 ≤ ε) (hγ : 0 ≤ γ)
    (hG0 : 0 ≤ G) (hG1 : G ≤ 1) (hM0 : 0 ≤ M0) (hM1 : M0 ≤ 2 * U0 - 6 * (1 - G))
    (h : ε * (s * V) * (2 * γ + 1) ^ 2 ≤ G * V * ((ε + M0) + (γ + 1) * (M0 / (s * V)))) :
    ε * (2 * γ + 1) ^ 2 ≤ G / (s - 1 / 10000) * (ε + (2 * U0 - 6 * (1 - G))) := by
  have hL0 : 0 < L := by linarith
  have hs0 : 0 < s := by linarith
  have hV0 : 0 < V := by rw [hV]; positivity
  set y := (2 * γ + 1) ^ 2 with hy
  have hy1 : γ + 1 ≤ y := by rw [hy]; nlinarith
  have hy0 : 0 ≤ y := sq_nonneg _
  have e1 : G * V * ((ε + M0) + (γ + 1) * (M0 / (s * V))) = G * V * (ε + M0) + G * ((γ + 1) * M0) / s := by
    field_simp
  have h1 : G * ((γ + 1) * M0) ≤ 1 * (y * 12) :=
    mul_le_mul hG1 (mul_le_mul hy1 (by linarith) hM0 hy0) (by positivity) (by norm_num)
  have h1' : G * ((γ + 1) * M0) / s ≤ 48 * y := by rw [div_le_iff₀ hs0]; nlinarith
  have h2 : 480000 ≤ V * ε := by
    have : V * (16 / L ^ 2) ≤ V * ε := mul_le_mul_of_nonneg_left hε hV0.le
    have e : V * (16 / L ^ 2) = 16 * L := by rw [hV]; field_simp
    linarith
  have h3 : G * V * (ε + M0) ≤ G * V * (ε + (2 * U0 - 6 * (1 - G))) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : 480000 * y ≤ V * ε * y := mul_le_mul_of_nonneg_right h2 hy0
  rw [e1] at h
  have h5 : V * ((s - 1 / 10000) * (ε * y)) ≤ V * (G * (ε + (2 * U0 - 6 * (1 - G)))) := by
    linear_combination h + h1' + h3 + h4 * (1 / 10000)
  have h6 := le_of_mul_le_mul_left h5 hV0
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith

variable {L : ℕ} [NeZero L] {U : ℝ} {hU : 0 ≤ U} {ψ : Fock (Tor 3 L)}

/-- What a ground state with `γ_0 = s N` would satisfy (`G` = bond expectation `⟨a_x^* a_{x+e_j}⟩`, `N = L³`). -/
theorem facts {s U0 : ℝ} (hs : 1 / 4 ≤ s) (hU6 : U0 ≤ 6) (hL : 30000 ≤ L) (hUp : 0 < U) (hU4 : U ≤ U0)
    (hψ : (torus 3 L U hU).GS (L ^ 3) ψ) (hg : gam ψ 0 = s * ((L ^ 3 : ℕ) : ℝ)) :
    ∃ G : ℝ, 0 ≤ G ∧ G ≤ 1 ∧ 0 ≤ 2 * U0 - 6 * (1 - G)
      ∧ (∀ q : Tor 3 L, q ≠ 0 → eps q * (2 * gam ψ q + 1) ^ 2 ≤ G / (s - 1 / 10000) * (eps q + (2 * U0 - 6 * (1 - G))))
      ∧ ∑ q ∈ univ.erase (0 : Tor 3 L), gam ψ q = (L : ℝ) ^ 3 - s * (L : ℝ) ^ 3
      ∧ ∑ q ∈ univ.erase (0 : Tor 3 L), eps q * gam ψ q = 6 * (L : ℝ) ^ 3 - 6 * (L : ℝ) ^ 3 * G := by
  have hL' : (30000 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := Lpos
  have hN : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ (NeZero.pos L)
  have hNV : ((L ^ 3 : ℕ) : ℝ) = (L : ℝ) ^ 3 := by push_cast; rfl
  have hVol : Vol 3 L = (L : ℝ) ^ 3 := Vol_eq
  obtain ⟨m0, m1⟩ := M0_bounds hUp hN hψ 0 0
  have hkin := sum_kin hψ 0 0
  have hgam := sum_gam hψ
  have hG0 := bond_nonneg hψ 0 (0 + ev 0)
  have hir := fun q (hq : q ≠ 0) => infrared hUp hN hψ (μ := (torus 3 L U hU).E (L ^ 3) - (torus 3 L U hU).E (L ^ 3 - 1)) le_rfl
    (by have : 2 * (torus 3 L U hU).E (L ^ 3) < (torus 3 L U hU).E (L ^ 3 + 1) + (torus 3 L U hU).E (L ^ 3 - 1) :=
          BH.convex _ ⟨0, hUp⟩ le_rfl hN
        linarith) hq 0 0
  generalize (⟪cF 0 ψ, cF (0 + ev 0) ψ⟫_ℂ).re = G at *
  generalize (torus 3 L U hU).E (L ^ 3) - (torus 3 L U hU).E (L ^ 3 - 1) = μ at *
  simp only [hNV, hVol, eps_zero] at m0 m1 hkin hgam hg hir
  have hV0 : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
  generalize hV : (L : ℝ) ^ 3 = V at *
  have h33 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [div_self hV0.ne', h33] at m0 m1
  rw [h33] at hkin
  simp only [div_self hV0.ne', h33, hg] at hir
  have hG1 : G ≤ 1 := by
    have h0 : 0 ≤ ∑ p : Tor 3 L, eps p * gam ψ p := sum_nonneg fun p _ => mul_nonneg (eps_nonneg p) (gam_nonneg p)
    rw [hkin] at h0
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.mp hc) hV0
    linarith
  have hM1 : 2 * U * 1 - 2 * 3 - μ ≤ 2 * U0 - 6 * (1 - G) := by
    have h1 : V * (2 * U * 1 - 2 * 3 - μ) ≤ V * (2 * U * 1 - 2 * 3 + 6 * G) := by linear_combination m1
    have h2 := le_of_mul_le_mul_left h1 hV0
    linarith
  refine ⟨G, hG0, hG1, m0.trans hM1, fun q hq => ?_, ?_, ?_⟩
  · refine absorb (M0 := 2 * U * 1 - 2 * 3 - μ) hs hU6 hL' hV.symm (eps_low hq) (gam_nonneg q) hG0 hG1 m0 hM1 ?_
    have h := hir q hq
    rw [show eps q + 2 * U * 1 - 2 * 3 - μ = eps q + (2 * U * 1 - 2 * 3 - μ) by ring,
      show 0 + 2 * U * 1 - 2 * 3 - μ = 2 * U * 1 - 2 * 3 - μ by ring] at h
    exact h
  · rw [← add_sum_erase _ _ (mem_univ (0 : Tor 3 L)), hg] at hgam; linarith
  · rw [← add_sum_erase _ _ (mem_univ (0 : Tor 3 L)), eps_zero] at hkin; linarith

theorem card_erase_le : (#(univ.erase (0 : Tor 3 L)) : ℝ) ≤ (L : ℝ) ^ 3 := by
  have h1 : (#(univ.erase (0 : Tor 3 L)) : ℝ) ≤ Vol 3 L := by rw [Vol]; exact_mod_cast card_le_univ _
  rwa [Vol_eq] at h1

/-- The certificate for one interval of `G`: `K = G/(s - 1/10000)`, `m = 2U_0 - 6(1-G)`, `A = 1/(16 l) - 1/2 + l K`. -/
theorem kill {γ : Tor 3 L → ℝ} {s G K m A : ℝ} (hL : 30000 ≤ L) (hγ : ∀ q, 0 ≤ γ q)
    (hE : ∀ q : Tor 3 L, q ≠ 0 → eps q * (2 * γ q + 1) ^ 2 ≤ K * (eps q + m))
    (s1 : ∑ q ∈ univ.erase (0 : Tor 3 L), γ q = (L : ℝ) ^ 3 - s * (L : ℝ) ^ 3)
    (s2 : ∑ q ∈ univ.erase (0 : Tor 3 L), eps q * γ q = 6 * (L : ℝ) ^ 3 - 6 * (L : ℝ) ^ 3 * G)
    (l T κ : ℝ) (hl : 0 < l) (hA : A = 1 / (16 * l) - 1 / 2 + l * K) (hA0 : 0 ≤ A) (hc0 : 0 ≤ T * l * K * m + A * κ ^ 2)
    (k1 : 295 / 1000 * (T * l * K * m + A * κ ^ 2) + 6 * (1 - G) < (1 - s) * T)
    (k2 : 295 / 1000 * (T * l * K * m + A * κ ^ 2) + (T * A - l * K * m - 2 * A * κ) + 6 * (1 - G) < (1 - s) * T) : False := by
  have hV0 : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos Lpos 3
  have hgreen := green_le hL
  have hcard := card_erase_le (L := L)
  generalize (L : ℝ) ^ 3 = V at *
  set c := T * l * K * m + A * κ ^ 2 with hc
  set P := max (T * A - l * K * m - 2 * A * κ) 0 with hP
  have h1 : ∑ q ∈ univ.erase (0 : Tor 3 L), (T - eps q) * γ q ≤ ∑ q ∈ univ.erase (0 : Tor 3 L), (c * (1 / eps q) + P) :=
    sum_le_sum fun q hq => point (eps_pos (ne_of_mem_erase hq)) (hγ q) hl (hE q (ne_of_mem_erase hq)) hA hA0 le_rfl hc0
      (le_max_left _ _) (le_max_right _ _)
  have h2 : ∑ q ∈ univ.erase (0 : Tor 3 L), (T - eps q) * γ q = T * (V - s * V) - (6 * V - 6 * V * G) := by
    rw [← s1, ← s2, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun q _ => by ring
  rw [h2, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h1
  have h3 := mul_le_mul_of_nonneg_left hgreen hc0
  have h4 : (#(univ.erase (0 : Tor 3 L)) : ℝ) * P ≤ V * P := mul_le_mul_of_nonneg_right hcard (le_max_right _ _)
  have h5 : 295 / 1000 * c + P + 6 * (1 - G) < (1 - s) * T := by
    rcases max_choice (T * A - l * K * m - 2 * A * κ) 0 with h | h
    · rw [hP, h]; exact k2
    · rw [hP, h]; linarith
  have h6 := mul_lt_mul_of_pos_left h5 hV0
  linarith

/-- **The excluded value.** -/
theorem excluded (hL : 30000 ≤ L) (hUp : 0 < U) (hU4 : U ≤ 4) (hψ : (torus 3 L U hU).GS (L ^ 3) ψ) :
    gam ψ 0 ≠ 35 / 100 * ((L ^ 3 : ℕ) : ℝ) := by
  intro hg
  obtain ⟨G, hG0, hG1, -, hE, s1, s2⟩ := facts (s := 35 / 100) (U0 := 4) (by norm_num) (by norm_num) hL hUp hU4 hψ hg
  rw [show G / ((35 / 100 : ℝ) - 1 / 10000) = 10000 / 3499 * G by ring] at hE
  -- every interval: a quadratic polynomial in `G`, bounded by its chord (`hp`) or by `G ≥ 0`
  rcases le_total (774 / 1000) G with h1 | h1
  · have hp := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hG1)
    refine kill hL gam_nonneg hE s1 s2 (80 / 1000) (67 / 10) (21 / 10) (by norm_num) rfl ?_ ?_ ?_ ?_
    · linear_combination (800 / 3499) * h1
    · linear_combination (32160 / 3499) * mul_self_nonneg G + (14248 / 3499) * hG0
    · linear_combination (47436 / 17495) * hp + (24658 / 2186875) * hG1
    · linear_combination (23436 / 17495) * hp + (5047342 / 2186875) * h1
  rcases le_total (750 / 1000) G with h2 | h2
  · have hp := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h1)
    refine kill hL gam_nonneg hE s1 s2 (88 / 1000) (79 / 10) (24 / 10) (by norm_num) rfl ?_ ?_ ?_ ?_
    · linear_combination (880 / 3499) * h2
    · linear_combination (41712 / 3499) * mul_self_nonneg G + (94864 / 17495) * hG0
    · linear_combination (307626 / 87475) * hp + (10487053 / 10934375) * h1
    · linear_combination (175626 / 87475) * hp + (11633947 / 10934375) * h2
  rcases le_total (709 / 1000) G with h3 | h3
  · have hp := mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h2)
    refine kill hL gam_nonneg hE s1 s2 (935 / 10000) (875 / 100) (26 / 10) (by norm_num) rfl ?_ ?_ ?_ ?_
    · linear_combination (935 / 3499) * h3
    · linear_combination (98175 / 6998) * mul_self_nonneg G + (226831 / 34990) * hG0
    · linear_combination (231693 / 55984) * hp + (109200319 / 55984000) * h2
    · linear_combination (141933 / 55984) * hp + (1428479 / 55984000) * h2
  · have hp := mul_nonneg (sub_nonneg.mpr hG0) (sub_nonneg.mpr h3)
    refine kill hL gam_nonneg hE s1 s2 (104 / 1000) (105 / 10) (31 / 10) (by norm_num) rfl ?_ ?_ ?_ ?_
    · linear_combination (1040 / 3499) * hG0
    · linear_combination (65520 / 3499) * mul_self_nonneg G + (159172 / 17495) * hG0
    · linear_combination (96642 / 17495) * hp + (5252459 / 8747500) * h3
    · linear_combination (65442 / 17495) * hp + (172059 / 8747500) * h3
end BoseHubbard
