/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PT2Number

/-!
# The series `T_K(x) = ∑_{n<K} b_n xⁿ`, `b_n = C(2n,n)/4ⁿ` (the first terms of `(1-x)^{-1/2}`)

`conv`: `∑_{i≤n} b_i b_{n-i} = 1`.  So `T_K² ≥ 1 + x + … + x^{K-1}` (`T_sq`) and `1/((1-x) T_K) ≤ T_K (1 + 2 x^K)` (`inv_T`).
`b3_sum`: `∑_{n<400} b_n³ ≤ 1.3752396074`, evaluated by the kernel in integers.  `poly`: the inequality of the two polynomials of the measurement.
-/

open Finset

namespace XYT

noncomputable def bb (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4 ^ n
theorem bb_zero : bb 0 = 1 := by simp [bb]
theorem bb_pos (n : ℕ) : 0 < bb n := div_pos (by exact_mod_cast Nat.centralBinom_pos n) (by positivity)
theorem bb_succ (n : ℕ) : ((n : ℝ) + 1) * bb (n + 1) = ((n : ℝ) + 1 / 2) * bb n := by
  have h : ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ) = 2 * (2 * n + 1) * n.centralBinom := by exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold bb; rw [pow_succ]; field_simp; linarith
theorem bb_sq (n : ℕ) : bb n ^ 2 * (3 * n + 1) ≤ 1 := by
  induction n with
  | zero => simp [bb]
  | succ n ih =>
    have h := bb_succ n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : bb (n + 1) = ((n : ℝ) + 1 / 2) * bb n / (n + 1) := by field_simp; linarith
    push_cast
    rw [h1, div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
    have h2 : (((n : ℝ) + 1 / 2) * bb n) ^ 2 * (3 * (n + 1) + 1) * (3 * n + 1) ≤ (n + 1) ^ 2 * (3 * n + 1) := by
      have h3 : ((n : ℝ) + 1 / 2) ^ 2 * (3 * (n + 1) + 1) ≤ (n + 1) ^ 2 * (3 * n + 1) := by nlinarith
      calc _ = (bb n ^ 2 * (3 * n + 1)) * (((n : ℝ) + 1 / 2) ^ 2 * (3 * (n + 1) + 1)) := by ring
        _ ≤ 1 * (((n : ℝ) + 1 / 2) ^ 2 * (3 * (n + 1) + 1)) := mul_le_mul_of_nonneg_right ih (by positivity)
        _ ≤ _ := by linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
theorem bb_le_one (n : ℕ) : bb n ≤ 1 := by
  have h := bb_sq n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [bb_pos n, sq_nonneg (bb n), mul_nonneg (sq_nonneg (bb n)) hn]
theorem bb_le {n : ℕ} (hn : 1 ≤ n) : bb n ≤ 57736 / 100000 * (1 / √(n : ℝ)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have e : (1 / √(n : ℝ)) ^ 2 = 1 / n := by rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
  rw [mul_pow, e]
  have h := bb_sq n
  have h2 : bb n ^ 2 * (3 * n) ≤ 1 := by nlinarith [sq_nonneg (bb n)]
  rw [mul_one_div, le_div_iff₀ (by linarith)]
  nlinarith

theorem conv (n : ℕ) : ∑ i ∈ range (n + 1), bb i * bb (n - i) = 1 := by
  let c : ℕ → ℝ := fun n => ∑ i ∈ range (n + 1), bb i * bb (n - i)
  let s : ℕ → ℝ := fun n => ∑ i ∈ range (n + 1), (i : ℝ) * (bb i * bb (n - i))
  have h1 : ∀ n, 2 * s n = n * c n := by
    intro n
    have h := sum_range_reflect (fun i => (i : ℝ) * (bb i * bb (n - i))) (n + 1)
    have h2 : s n = ∑ i ∈ range (n + 1), ((n : ℝ) - i) * (bb i * bb (n - i)) := by
      show ∑ i ∈ range (n + 1), (i : ℝ) * (bb i * bb (n - i)) = _
      rw [← h]; refine sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
      rw [show n + 1 - 1 - i = n - i by omega, Nat.sub_sub_self hi', Nat.cast_sub hi']; ring
    calc 2 * s n = s n + s n := two_mul _
      _ = ∑ i ∈ range (n + 1), (i : ℝ) * (bb i * bb (n - i)) + ∑ i ∈ range (n + 1), ((n : ℝ) - i) * (bb i * bb (n - i)) := by rw [← h2]
      _ = _ := by rw [← sum_add_distrib, mul_sum]; exact sum_congr rfl fun i _ => by ring
  have h2 : ∀ n, s (n + 1) = s n + 1 / 2 * c n := by
    intro n
    show ∑ i ∈ range (n + 1 + 1), (i : ℝ) * (bb i * bb (n + 1 - i)) = _
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, s, c, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show n + 1 - (i + 1) = n - i by omega]
    have := bb_succ i
    push_cast; linear_combination bb (n - i) * this
  show c n = 1
  induction n with
  | zero => simp [c, bb_zero]
  | succ n ih =>
    have a := h1 (n + 1)
    rw [h2, mul_add, h1, ih] at a
    push_cast at a
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have : ((n : ℝ) + 1) * c (n + 1) = ((n : ℝ) + 1) * 1 := by linarith
    exact mul_left_cancel₀ hn.ne' this

noncomputable def TT (K : ℕ) (x : ℝ) : ℝ := ∑ n ∈ range K, bb n * x ^ n

theorem TT_nonneg (K : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ TT K x := sum_nonneg fun n _ => mul_nonneg (bb_pos n).le (pow_nonneg hx n)
theorem TT_mono {K M : ℕ} (h : M ≤ K) {x : ℝ} (hx : 0 ≤ x) : TT M x ≤ TT K x :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun n _ _ => mul_nonneg (bb_pos n).le (pow_nonneg hx n)
theorem TT_one_le {K : ℕ} (h : 1 ≤ K) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ TT K x := by
  refine le_trans (le_of_eq ?_) (TT_mono h hx); simp [TT, bb_zero]

theorem T_sq (K : ℕ) {x : ℝ} (hx : 0 ≤ x) : ∑ n ∈ range K, x ^ n ≤ TT K x ^ 2 := by
  have h1 : TT K x ^ 2 = ∑ p ∈ range K ×ˢ range K, bb p.1 * x ^ p.1 * (bb p.2 * x ^ p.2) := by rw [pow_two, TT, sum_mul_sum, sum_product]
  have h2 : ∑ n ∈ range K, x ^ n = ∑ p ∈ (range K ×ˢ range K).filter fun p => p.1 + p.2 < K, bb p.1 * x ^ p.1 * (bb p.2 * x ^ p.2) := by
    have h3 : ∑ n ∈ range K, x ^ n = ∑ n ∈ range K, ∑ i ∈ range (n + 1), bb i * x ^ i * (bb (n - i) * x ^ (n - i)) := by
      refine sum_congr rfl fun n _ => ?_
      rw [← one_mul (x ^ n), ← conv n, sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
      have : x ^ n = x ^ i * x ^ (n - i) := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    rw [h3, sum_sigma']
    refine sum_nbij' (fun q => (q.2, q.1 - q.2)) (fun p => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨n, i⟩ h; simp only [mem_sigma, mem_range, mem_filter, mem_product] at h ⊢; omega
    · rintro ⟨i, j⟩ h; simp only [mem_sigma, mem_range, mem_filter, mem_product] at h ⊢; omega
    · rintro ⟨n, i⟩ h; simp only [mem_sigma, mem_range] at h
      simp only [Sigma.mk.injEq, heq_eq_eq, and_true]; omega
    · rintro ⟨i, j⟩ h; simp
    · rintro ⟨n, i⟩ h; rfl
  rw [h1, h2]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ =>
    mul_nonneg (mul_nonneg (bb_pos _).le (pow_nonneg hx _)) (mul_nonneg (bb_pos _).le (pow_nonneg hx _))

theorem T_sq' (K : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : 1 - x ^ K ≤ (1 - x) * TT K x ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (T_sq K hx) (sub_nonneg.2 hx1)
  rwa [mul_comm (1 - x) (∑ n ∈ range K, x ^ n), geom_sum_mul_neg] at h

theorem inv_T {K : ℕ} (hK : 1 ≤ K) {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (h : x ^ K ≤ 1 / 2) : 1 / ((1 - x) * TT K x) ≤ TT K x * (1 + 2 * x ^ K) := by
  have h1 := TT_one_le hK hx
  have hs : 0 < 1 - x := by linarith
  rw [div_le_iff₀ (mul_pos hs (by linarith))]
  have h2 := T_sq' K hx hx1.le
  have h3 : 0 ≤ x ^ K := pow_nonneg hx K
  have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1 + 2 * x ^ K by linarith)
  nlinarith

/-- The two polynomials: `κ = 55/128 = 4β - 8β²` for `β = 5/32`. -/
theorem poly {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    1 / 2 - 55 / 128 * s ≤ (1 / 2 - 141 / 1000 * s - 467 / 2500 * s ^ 3) * (1 - 72 / 125 * s) := by
  have h : 0 ≤ s * (11 / 16000 + 10152 / 125000 * s - 467 / 2500 * s ^ 2 + 33624 / 312500 * s ^ 3) := by
    refine mul_nonneg h0 ?_
    nlinarith [mul_nonneg h0 (sq_nonneg (s - 433 / 500)), sq_nonneg (s - 433 / 500)]
  nlinarith

/-! ### `∑ b_n³` in the kernel -/
noncomputable def vgo (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ → ℕ → ℕ → ℕ) (fun _ _ _ acc => acc)
    (fun _ ih n cb pw acc => Potts.LS.frc (Nat.add acc (Nat.add (Nat.div (Nat.mul 100000000000000000000 (Nat.mul cb (Nat.mul cb cb))) pw) 1)) fun acc' =>
      Potts.LS.frc (Nat.div (Nat.mul cb (Nat.mul 2 (Nat.add (Nat.mul 2 n) 1))) (Nat.add n 1)) fun cb' =>
        Potts.LS.frc (Nat.mul pw 64) fun pw' => Potts.LS.frc (Nat.add n 1) fun n' => ih n' cb' pw' acc') fuel

theorem vgo_succ (f n cb pw acc : ℕ) : vgo (f + 1) n cb pw acc = vgo f (n + 1) (cb * (2 * (2 * n + 1)) / (n + 1)) (pw * 64)
    (acc + (100000000000000000000 * (cb * (cb * cb)) / pw + 1)) := by
  have h : vgo (f + 1) n cb pw acc = Potts.LS.frc (acc + (100000000000000000000 * (cb * (cb * cb)) / pw + 1)) fun acc' =>
      Potts.LS.frc (cb * (2 * (2 * n + 1)) / (n + 1)) fun cb' => Potts.LS.frc (pw * 64) fun pw' => Potts.LS.frc (n + 1) fun n' => vgo f n' cb' pw' acc' := rfl
  rw [h, Potts.LS.frc_eq, Potts.LS.frc_eq, Potts.LS.frc_eq, Potts.LS.frc_eq]

theorem vgo_ge (f : ℕ) : ∀ n acc : ℕ, (acc : ℝ) + 100000000000000000000 * ∑ i ∈ range f, bb (n + i) ^ 3 ≤ (vgo f n n.centralBinom (64 ^ n) acc : ℕ) := by
  induction f with
  | zero => intro n acc; simp [vgo]
  | succ f ih =>
    intro n acc
    have h1 : n.centralBinom * (2 * (2 * n + 1)) / (n + 1) = (n + 1).centralBinom :=
      Nat.div_eq_of_eq_mul_left (Nat.succ_pos n) (by have := Nat.succ_mul_centralBinom_succ n; rw [mul_comm _ (n + 1), this]; ring)
    rw [vgo_succ, h1, ← pow_succ]
    refine le_trans ?_ (ih (n + 1) _)
    have h3 : (100000000000000000000 : ℝ) * bb n ^ 3
        ≤ ((100000000000000000000 * (n.centralBinom * (n.centralBinom * n.centralBinom)) / 64 ^ n + 1 : ℕ) : ℝ) := by
      have e : bb n ^ 3 = ((n.centralBinom * (n.centralBinom * n.centralBinom) : ℕ) : ℝ) / 64 ^ n := by
        unfold bb; rw [div_pow, ← pow_mul, mul_comm n 3, pow_mul]; push_cast; norm_num; ring
      rw [e, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have := (Nat.lt_div_mul_add (a := 100000000000000000000 * (n.centralBinom * (n.centralBinom * n.centralBinom))) (show 0 < 64 ^ n by positivity)).le
      have h4 : 100000000000000000000 * (n.centralBinom * (n.centralBinom * n.centralBinom))
          ≤ (100000000000000000000 * (n.centralBinom * (n.centralBinom * n.centralBinom)) / 64 ^ n + 1) * 64 ^ n := by rw [add_mul, one_mul]; exact this
      exact_mod_cast h4
    rw [sum_range_succ', add_zero, mul_add, sum_congr rfl fun i _ => by rw [show n + (i + 1) = n + 1 + i by ring]]
    push_cast at h3 ⊢
    linarith

theorem vgo_le : vgo 400 0 1 1 0 ≤ 137523960740000000000 := by decide +kernel

theorem b3_sum : ∑ n ∈ range 400, bb n ^ 3 ≤ 13752396074 / 10000000000 := by
  have h := vgo_ge 400 0 0
  simp only [zero_add, Nat.cast_zero, pow_zero, Nat.centralBinom_zero] at h
  have h2 : ((vgo 400 0 1 1 0 : ℕ) : ℝ) ≤ 137523960740000000000 := by exact_mod_cast vgo_le
  linarith
end XYT
