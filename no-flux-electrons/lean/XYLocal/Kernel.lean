/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYLocal.Local
import XYTwist.Plane

/-!
# The kernel bound: `Tr W phi(Δ_A) ≤ y Σ W + C'` for every gauge field

`T = (2d - Δ_A)/(2d)`, the hopping of the lattice walk with phases.  `pn n` is the return probability of the walk without phases on the torus.
* `hm_pow_norm`: entries of `hopⁿ` with a gauge field are at most those without (diamagnetic inequality).
* `kernel`: `Tr W phi ≤ (λ/2 + s_N/(4dλ)) Σ W + V pn(2N)/(2λ)`, `s_N = Σ_{n<N} pn(2n)`, all `λ > 0`, `N`.  Only finite sums.
-/

open Matrix Finset
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace XYT
variable {d L : ℕ} [NeZero L]

/-- The number of bonds between two sites. -/
noncomputable def adj (d L : ℕ) [NeZero L] : Matrix (Site d L) (Site d L) ℝ := Matrix.of fun x y => ∑ b : Bond d L,
  ((if x = b.1 then 1 else 0) * (if y = tip b then 1 else 0) + (if x = tip b then 1 else 0) * (if y = b.1 then 1 else 0))
/-- The covariant hopping `2d - Δ_A`. -/
noncomputable def hm (A : Bond d L → ℝ) : Matrix (Site d L) (Site d L) ℂ := ((2 * d : ℝ) : ℂ) • (1 : Matrix (Site d L) (Site d L) ℂ) - Lap A

theorem hm_apply (A : Bond d L → ℝ) (x y : Site d L) : hm A x y = ∑ b : Bond d L,
    (Complex.exp (Complex.I * A b) * ((if x = b.1 then 1 else 0) * (if y = tip b then 1 else 0))
      + conj (Complex.exp (Complex.I * A b)) * ((if x = tip b then 1 else 0) * (if y = b.1 then 1 else 0))) := by
  have dd : ∀ u : Site d L, (if x = u then (1 : ℂ) else 0) * (if y = u then 1 else 0) = if x = y then (if x = u then 1 else 0) else 0 := fun u => by
    by_cases h1 : x = u <;> by_cases h2 : y = u <;> by_cases h3 : x = y <;> simp_all
  have ci : ∀ u : Site d L, conj (if x = u then (1 : ℂ) else 0) = if x = u then 1 else 0 := fun u => by split_ifs <;> simp
  have e : Lap A x y = ∑ b, conj (nab A b x) * nab A b y := by unfold Lap; rw [mul_apply]; rfl
  have h : ∀ b : Bond d L, conj (nab A b x) * nab A b y = (if x = y then (if x = b.1 then (1 : ℂ) else 0) else 0) + (if x = y then (if x = tip b then (1 : ℂ) else 0) else 0)
      - (Complex.exp (Complex.I * A b) * ((if x = b.1 then 1 else 0) * (if y = tip b then 1 else 0))
      + conj (Complex.exp (Complex.I * A b)) * ((if x = tip b then 1 else 0) * (if y = b.1 then 1 else 0))) := fun b => by
    have q3 : conj (Complex.exp (Complex.I * A b)) * Complex.exp (Complex.I * A b) = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, exp_unit]; simp
    rw [← dd, ← dd]
    simp only [nab, of_apply, map_sub, map_mul, ci]
    linear_combination ((if x = tip b then (1 : ℂ) else 0) * (if y = tip b then 1 else 0)) * q3
  unfold hm
  rw [Matrix.sub_apply, Matrix.smul_apply, one_apply, e, sum_congr rfl fun b _ => h b, sum_sub_distrib, sum_add_distrib]
  by_cases hxy : x = y
  · simp only [if_pos hxy, count_fst, count_tip]; push_cast; rw [smul_eq_mul]; ring
  · simp only [if_neg hxy, sum_const_zero, smul_zero]; ring

theorem hm_norm (A : Bond d L → ℝ) (x y : Site d L) : ‖hm A x y‖ ≤ adj d L x y := by
  rw [hm_apply]; unfold adj; rw [of_apply]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => (norm_add_le _ _).trans (le_of_eq ?_))
  have h1 : ‖Complex.exp (Complex.I * A b)‖ = 1 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖conj (Complex.exp (Complex.I * A b))‖ = 1 := by rw [RCLike.norm_conj, h1]
  have h3 : ∀ p q : Prop, ∀ [Decidable p] [Decidable q], ‖(if p then (1 : ℂ) else 0) * (if q then 1 else 0)‖ = (if p then (1 : ℝ) else 0) * (if q then 1 else 0) := by
    intro p q _ _; split_ifs <;> simp
  rw [norm_mul (Complex.exp _), norm_mul (conj _), h1, h2, one_mul, one_mul, h3, h3]

/-- **Diamagnetic inequality for the powers of the hopping.** -/
theorem hm_pow_norm (A : Bond d L → ℝ) (n : ℕ) : ∀ x y : Site d L, ‖(hm A ^ n) x y‖ ≤ (adj d L ^ n) x y := by
  induction n with
  | zero => intro x y; rw [pow_zero, pow_zero, one_apply, one_apply]; split_ifs <;> simp
  | succ n ih =>
    intro x y
    rw [pow_succ, pow_succ, mul_apply, mul_apply]
    refine (norm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)
    rw [norm_mul]
    exact mul_le_mul (ih x z) (hm_norm A z y) (norm_nonneg _) ((norm_nonneg _).trans (ih x z))
theorem adj_pow_nonneg (n : ℕ) (x y : Site d L) : 0 ≤ (adj d L ^ n) x y := (norm_nonneg _).trans (hm_pow_norm 0 n x y)

/-! ### The walk without phases -/
/-- The eigenvalue of `Δ_0` at the momentum `q`. -/
noncomputable def lq (q : Site d L) : ℝ := ∑ μ, (2 - 2 * Real.cos (2 * Real.pi * (q μ).val / L))
/-- The return probability after `n` steps. -/
noncomputable def pn (d L : ℕ) [NeZero L] (n : ℕ) : ℝ := (Fintype.card (Site d L) : ℝ)⁻¹ * ∑ q : Site d L, (1 - lq q / (2 * d)) ^ n

theorem hm_zero (x y : Site d L) : hm (0 : Bond d L → ℝ) x y = ((adj d L x y : ℝ) : ℂ) := by
  rw [hm_apply]; unfold adj; rw [of_apply, Complex.ofReal_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, map_one, one_mul]
  split_ifs <;> simp

/-- `U_xq = e^{2πi q·x/L}/√V`. -/
noncomputable def Uf (d L : ℕ) [NeZero L] : Matrix (Site d L) (Site d L) ℂ := Matrix.of fun x q => nv d L * wv q x
theorem Uf_left : (Uf d L)ᴴ * Uf d L = 1 := by
  ext p q; rw [mul_apply, one_apply]; exact pw_orth p q
theorem Uf_right : Uf d L * (Uf d L)ᴴ = 1 := by
  ext x y; rw [mul_apply, one_apply]; exact pw_comp x y

theorem hm_zero_diag : hm (0 : Bond d L → ℝ) = Uf d L * diagonal (fun q => ((2 * d - lq q : ℝ) : ℂ)) * (Uf d L)ᴴ := by
  have h1 : Lap (0 : Bond d L → ℝ) = Uf d L * diagonal (fun q => ((lq q : ℝ) : ℂ)) * (Uf d L)ᴴ := by
    ext x y
    have h := (plane (d := d) (L := L) fun _ => 0).lap x y
    have e : Lap (0 : Bond d L → ℝ) x y = ∑ b, conj (nab (0 : Bond d L → ℝ) b x) * nab (0 : Bond d L → ℝ) b y := by unfold Lap; rw [mul_apply]; rfl
    rw [e, mul_apply]
    refine Eq.trans h.symm (sum_congr rfl fun q _ => ?_)
    rw [mul_diagonal, conjTranspose_apply]
    show ((∑ μ, (2 - 2 * Real.cos (0 + 2 * Real.pi * (q μ).val / L)) : ℝ) : ℂ) * ((nv d L * wv q x) * conj (nv d L * wv q y))
      = (nv d L * wv q x) * ((lq q : ℝ) : ℂ) * conj (nv d L * wv q y)
    unfold lq; simp only [zero_add]; ring
  have h2 : diagonal (fun q : Site d L => ((2 * d - lq q : ℝ) : ℂ)) = ((2 * d : ℝ) : ℂ) • (1 : Matrix (Site d L) (Site d L) ℂ) - diagonal fun q => ((lq q : ℝ) : ℂ) := by
    rw [smul_one_eq_diagonal, diagonal_sub]; congr 1; funext q; push_cast; rfl
  unfold hm; rw [h1, h2, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, Uf_right]

theorem adj_pow_diag (hd : 0 < d) (n : ℕ) (x : Site d L) : (adj d L ^ n) x x = (2 * d) ^ n * pn d L n := by
  have hdr : (0 : ℝ) < 2 * d := mul_pos two_pos (by exact_mod_cast hd)
  have h1 : hm (0 : Bond d L → ℝ) = Complex.ofRealHom.mapMatrix (adj d L) := by ext x y; rw [hm_zero]; rfl
  have h2 : ∀ n : ℕ, hm (0 : Bond d L → ℝ) ^ n = Uf d L * diagonal (fun q => (((2 * d - lq q) ^ n : ℝ) : ℂ)) * (Uf d L)ᴴ := fun n => by
    induction n with
    | zero => simp only [pow_zero, Complex.ofReal_one, diagonal_one, mul_one, Uf_right]
    | succ n ih =>
      rw [pow_succ, ih, hm_zero_diag]
      calc _ = Uf d L * diagonal (fun q => (((2 * d - lq q) ^ n : ℝ) : ℂ)) * ((Uf d L)ᴴ * Uf d L) * diagonal (fun q => ((2 * d - lq q : ℝ) : ℂ)) * (Uf d L)ᴴ := by
            simp only [mul_assoc]
        _ = _ := by
            rw [Uf_left, mul_one, mul_assoc (Uf d L), diagonal_mul_diagonal]
            congr 3; funext q; rw [pow_succ]; push_cast; ring
  have h3 : (((adj d L ^ n) x x : ℝ) : ℂ) = (((2 * d) ^ n * pn d L n : ℝ) : ℂ) := by
    have e1 : (((adj d L ^ n) x x : ℝ) : ℂ) = (hm (0 : Bond d L → ℝ) ^ n) x x := by rw [h1, ← map_pow]; rfl
    rw [e1, h2, mul_apply]
    have hV : (Fintype.card (Site d L) : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := Site d L)).ne'
    have e2 : ∀ q : Site d L, Uf d L x q * conj (Uf d L x q) = ((Fintype.card (Site d L) : ℝ)⁻¹ : ℝ) := fun q => by
      have a := nv_sq (d := d) (L := L)
      have b := wv_unit q x
      show nv d L * wv q x * conj (nv d L * wv q x) = _
      push_cast
      refine eq_inv_of_mul_eq_one_left ?_
      rw [map_mul]
      linear_combination (conj (wv q x) * wv q x) * a + b
    calc _ = ∑ q, (((2 * d - lq q) ^ n : ℝ) : ℂ) * (((Fintype.card (Site d L) : ℝ)⁻¹ : ℝ) : ℂ) := sum_congr rfl fun q _ => by
          rw [mul_diagonal, conjTranspose_apply, RCLike.star_def, ← e2 q]; ring
      _ = _ := by
          rw [← sum_mul]; unfold pn; push_cast
          rw [mul_left_comm, mul_sum, mul_comm]
          congr 1
          refine sum_congr rfl fun q _ => ?_
          rw [← mul_pow]; congr 1
          have : (2 * (d : ℂ)) ≠ 0 := by exact_mod_cast hdr.ne'
          field_simp
  exact_mod_cast h3

theorem pn_nonneg (hd : 0 < d) (n : ℕ) : 0 ≤ pn d L n := by
  have h := adj_pow_nonneg (d := d) (L := L) n 0 0
  rw [adj_pow_diag hd] at h
  have : (0 : ℝ) < (2 * d) ^ n := pow_pos (mul_pos two_pos (by exact_mod_cast hd)) n
  exact nonneg_of_mul_nonneg_right h this

theorem lq_zero : lq (0 : Site d L) = 0 := by simp [lq]
theorem lq_nonneg (q : Site d L) : 0 ≤ lq q := sum_nonneg fun μ _ => by linarith [Real.cos_le_one (2 * Real.pi * (q μ).val / L)]
theorem lq_le (q : Site d L) : lq q ≤ 4 * d := by
  have h : lq q ≤ ∑ _μ : Fin d, (4 : ℝ) := sum_le_sum fun μ _ => by linarith [Real.neg_one_le_cos (2 * Real.pi * (q μ).val / L)]
  refine h.trans (le_of_eq ?_); simp [mul_comm]
theorem lq_pos {q : Site d L} (hq : q ≠ 0) : 0 < lq q := by
  obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hq
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hp := Real.pi_pos
  have h1 : (0 : ℝ) < (q μ).val := by exact_mod_cast Nat.pos_of_ne_zero fun e => hμ ((ZMod.val_eq_zero _).1 e)
  have h2 : ((q μ).val : ℝ) < L := by exact_mod_cast ZMod.val_lt _
  have h3 : 0 < 2 * Real.pi * (q μ).val / L := by positivity
  have h4 : 2 * Real.pi * (q μ).val / L < 2 * Real.pi := by rw [div_lt_iff₀ hL]; nlinarith
  have h5 : Real.cos (2 * Real.pi * (q μ).val / L) ≠ 1 := fun e => h3.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) h4).1 e)
  have h6 := lt_of_le_of_ne (Real.cos_le_one _) h5
  refine lt_of_lt_of_le (show 0 < 2 - 2 * Real.cos (2 * Real.pi * (q μ).val / L) by linarith) ?_
  exact single_le_sum (f := fun μ => 2 - 2 * Real.cos (2 * Real.pi * (q μ).val / L)) (fun ν _ => by
    linarith [Real.cos_le_one (2 * Real.pi * (q ν).val / L)]) (mem_univ μ)

/-- `Σ_{n<N} pn(2n) ≤ (2N + 2d Σ_{q≠0} 1/l_q)/V`. -/
theorem sN_le (hd : 0 < d) (N : ℕ) : ∑ n ∈ range N, pn d L (2 * n)
    ≤ (Fintype.card (Site d L) : ℝ)⁻¹ * (2 * N + 2 * d * ∑ q ∈ univ.erase (0 : Site d L), 1 / lq q) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ∑ n ∈ range N, pn d L (2 * n) ≤ ∑ m ∈ range (2 * N), pn d L m := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ]
      linarith [pn_nonneg (L := L) hd (2 * N + 1)]
  refine h1.trans ?_
  unfold pn
  rw [← mul_sum, sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← add_sum_erase univ _ (mem_univ (0 : Site d L)), mul_sum]
  refine add_le_add (le_of_eq ?_) (sum_le_sum fun q hq => ?_)
  · rw [lq_zero]; simp
  · have h2 := lq_pos (ne_of_mem_erase hq)
    have h3 : 1 - lq q / (2 * d) ≠ 1 := by
      have : 0 < lq q / (2 * d) := by positivity
      linarith
    rw [geom_sum_eq h3, show 1 - lq q / (2 * d) - 1 = -(lq q / (2 * d)) by ring, div_neg, ← neg_div, neg_sub]
    have h4 : 0 ≤ (1 - lq q / (2 * d)) ^ (2 * N) := by rw [pow_mul]; positivity
    calc (1 - (1 - lq q / (2 * d)) ^ (2 * N)) / (lq q / (2 * d)) ≤ 1 / (lq q / (2 * d)) := by gcongr; linarith
      _ = _ := by field_simp

/-- `N pn(2N) ≤ Σ_{n<N} pn(2n)`. -/
theorem pn_decay (hd : 0 < d) (N : ℕ) : (N : ℝ) * pn d L (2 * N) ≤ ∑ n ∈ range N, pn d L (2 * n) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have h : ∀ n ∈ range N, pn d L (2 * N) ≤ pn d L (2 * n) := fun n hn => by
    unfold pn
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => ?_) (by positivity)
    rw [pow_mul, pow_mul]
    refine pow_le_pow_of_le_one (sq_nonneg _) ?_ (mem_range.1 hn).le
    have h1 : lq q / (2 * d) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith [lq_le q]
    have h2 : 0 ≤ lq q / (2 * d) := div_nonneg (lq_nonneg q) (by positivity)
    nlinarith
  have h2 := sum_le_sum h
  rwa [sum_const, card_range, nsmul_eq_mul] at h2

/-! ### The bound -/
theorem flip_pos (hL : Even L) (A : Bond d L → ℝ) (hA : (Lap A).PosDef) :
    (((4 * d : ℝ) : ℂ) • (1 : Matrix (Site d L) (Site d L) ℂ) - Lap A).PosDef := by
  have hflip := Lap_flip hL A
  have hEE : diagonal (fun x => (sg hL x : ℂ)) * diagonal (fun x => (sg hL x : ℂ)) = (1 : Matrix (Site d L) (Site d L) ℂ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext x; exact_mod_cast sg_sq hL x
  have hEH : (diagonal fun x : Site d L => (sg hL x : ℂ))ᴴ = diagonal fun x : Site d L => (sg hL x : ℂ) := by
    rw [diagonal_conjTranspose]; congr 1; funext x; simp
  have h1 := (Lap_psd A).mul_mul_conjTranspose_same (diagonal fun x : Site d L => (sg hL x : ℂ))
  rw [hEH, hflip] at h1
  refine h1.posDef_iff_isUnit.2 ?_
  have u : IsUnit (diagonal fun x : Site d L => (sg hL x : ℂ)) := IsUnit.of_mul_eq_one _ hEE
  rw [← hflip]; exact (u.mul hA.isUnit).mul u

theorem flip_weight (hL : Even L) (A : Bond d L → ℝ) {W : Site d L → ℝ} (hWD : (Lap A - diagonal fun x => (W x : ℂ)).PosSemidef) :
    (((4 * d : ℝ) : ℂ) • (1 : Matrix (Site d L) (Site d L) ℂ) - Lap A - diagonal fun x => (W x : ℂ)).PosSemidef := by
  have hEH : (diagonal fun x : Site d L => (sg hL x : ℂ))ᴴ = diagonal fun x : Site d L => (sg hL x : ℂ) := by
    rw [diagonal_conjTranspose]; congr 1; funext x; simp
  have h1 := hWD.mul_mul_conjTranspose_same (diagonal fun x : Site d L => (sg hL x : ℂ))
  have hWE : diagonal (fun x : Site d L => (sg hL x : ℂ)) * diagonal (fun x => (W x : ℂ)) * diagonal (fun x => (sg hL x : ℂ)) = diagonal fun x => (W x : ℂ) := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext x
    have h2 : (sg hL x : ℂ) * sg hL x = 1 := by exact_mod_cast sg_sq hL x
    calc (sg hL x : ℂ) * W x * sg hL x = (sg hL x * sg hL x) * W x := by ring
      _ = _ := by rw [h2, one_mul]
  rwa [hEH, mul_sub, sub_mul, Lap_flip hL A, hWE] at h1

theorem comm_inv {n : Type} [Fintype n] [DecidableEq n] {D X : Matrix n n ℂ} (hD : D.PosDef) (h : X * D = D * X) : X * D⁻¹ = D⁻¹ * X := by
  calc X * D⁻¹ = (D⁻¹ * D) * X * D⁻¹ := by rw [pd_inv_mul hD, one_mul]
    _ = D⁻¹ * (X * D) * D⁻¹ := by rw [h]; simp only [mul_assoc]
    _ = D⁻¹ * X * (D * D⁻¹) := by simp only [mul_assoc]
    _ = _ := by rw [pd_mul_inv hD, mul_one]

/-- **The kernel bound.** -/
theorem kernel (hd : 0 < d) (hL : Even L) (A : Bond d L → ℝ) (hA : (Lap A).PosDef) {W : Site d L → ℝ} (hW : ∀ x, 0 ≤ W x)
    (hWD : (Lap A - diagonal fun x => (W x : ℂ)).PosSemidef) {lam : ℝ} (hl : 0 < lam) (N : ℕ) :
    trW A W ≤ (lam / 2 + (∑ n ∈ range N, pn d L (2 * n)) / (2 * d) / (2 * lam)) * ∑ x, W x + Fintype.card (Site d L) * pn d L (2 * N) / (2 * lam) := by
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
  unfold trW phiA
  rw [eD'] at hD' hWD' ⊢
  rw [eD] at hA hWD ⊢
  have hP2 := phiM_sq hA hD'
  have hPp := (phiM_pos hA hD').posSemidef
  have hRp := (half_pos hA hD').posSemidef
  generalize phiM (c • (1 - T)) (c • (1 + T)) = P at *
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
  rw [← hR] at hP2 hRp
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
  -- `(P - λ)² ≥ 0`
  have t4 : 0 ≤ (trace (diagonal (fun x => (W x : ℂ)) * R)).re - 2 * lam * (trace (diagonal (fun x => (W x : ℂ)) * P)).re + lam ^ 2 * ∑ x, W x := by
    have hs := posSemidef_self_mul_conjTranspose (P - (lam : ℂ) • (1 : Matrix (Site d L) (Site d L) ℂ))
    have h1 := (Complex.le_def.1 (trace_mul_psd hWp hs)).1
    have e : (P - (lam : ℂ) • (1 : Matrix (Site d L) (Site d L) ℂ)) * (P - (lam : ℂ) • (1 : Matrix (Site d L) (Site d L) ℂ))ᴴ
        = R - ((2 * lam : ℝ) : ℂ) • P + ((lam ^ 2 : ℝ) : ℂ) • (1 : Matrix (Site d L) (Site d L) ℂ) := by
      rw [conjTranspose_sub, hPp.1.eq, conjTranspose_smul, conjTranspose_one, RCLike.star_def, Complex.conj_ofReal]
      simp only [mul_sub, sub_mul, hP2, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_smul]
      push_cast; module
    have hW1 : (trace (diagonal (fun x => (W x : ℂ)) * (1 : Matrix (Site d L) (Site d L) ℂ))).re = ∑ x, W x := by rw [dg]; simp
    rw [e, mul_add, mul_sub, trace_add, trace_sub, mul_smul_comm, mul_smul_comm, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.sub_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, hW1, Complex.zero_re] at h1
    exact h1
  have t5 : 2 * lam * (trace (diagonal (fun x => (W x : ℂ)) * P)).re ≤ lam ^ 2 * ∑ x, W x
      + ((∑ n ∈ range N, pn d L (2 * n)) / (2 * d) * ∑ x, W x + Fintype.card (Site d L) * pn d L (2 * N)) := by linarith
  have h2l : 0 < 2 * lam := by linarith
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  refine le_of_mul_le_mul_left (t5.trans (le_of_eq ?_)) h2l
  first
    | (field_simp; done)
    | (field_simp; ring)
end XYT
