/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoChargedOrder.Order

/-!
# Charge-`4e`, triplet and `d`-wave order

`quartet_order_general`, `triplet_order_general`, `shaped_pair_order_general` are three special cases of `no_order_general`: groups of two on-site pairs on a site and
its neighbour, pairs of two up electrons on a site and its neighbour, pairs of an up and a down electron with any shape `φ` (extended
`s`-wave, `d`-wave, opposite-spin triplet).  The neighbours are given by injective maps of the set of sites, for example translations of a torus.
-/

open Matrix Finset Filter Topology
open scoped ComplexConjugate Kronecker ComplexOrder Matrix.Norms.L2Operator

namespace NoChargedOrder

section
variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

theorem type_c (x : Λ) : HasType (cE x .up) 1 0 ∧ HasType (cE x .dn) 0 1 := by
  have e : ∀ t : Spin, lin (fun y : Λ => cE y t) (Pi.single x 1) = cE x t := fun t => by simp [lin_apply, Pi.single_apply]
  have k : ∀ s t : Spin, Nop s * cE x t - cE x t * Nop s = if s = t then -cE x t else 0 := fun s t => by
    have := hop_c (car (Λ := Λ)) s t 1 (Pi.single x 1)
    rw [transpose_one, one_mulVec, map_neg, e, ← Nop_hop] at this
    rw [this, add_sub_cancel_left]
  constructor
  · exact ⟨by rw [k]; simp, by rw [k]; simp⟩
  · exact ⟨by rw [k]; simp, by rw [k]; simp⟩

theorem HasType.mul {X Y : Matrix (Conf Λ) (Conf Λ) ℂ} {p q p' q' : ℤ} (hX : HasType X p q) (hY : HasType Y p' q') : HasType (X * Y) (p + p') (q + q') := by
  have k : ∀ (N : Matrix (Conf Λ) (Conf Λ) ℂ) (a a' : ℤ), N * X - X * N = -(a : ℂ) • X → N * Y - Y * N = -(a' : ℂ) • Y →
      N * (X * Y) - X * Y * N = -((a + a' : ℤ) : ℂ) • (X * Y) := by
    intro N a a' h1 h2
    calc N * (X * Y) - X * Y * N = (N * X - X * N) * Y + X * (N * Y - Y * N) := by noncomm_ring
      _ = _ := by rw [h1, h2, smul_mul_assoc, mul_smul_comm, ← add_smul]; congr 1; push_cast; ring
  exact ⟨k _ _ _ hX.1 hY.1, k _ _ _ hX.2 hY.2⟩

theorem HasType.smul {X : Matrix (Conf Λ) (Conf Λ) ℂ} {p q : ℤ} (hX : HasType X p q) (r : ℂ) : HasType (r • X) p q := by
  constructor
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hX.1, smul_comm]
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hX.2, smul_comm]

theorem HasType.sum {ι : Type} (s : Finset ι) (X : ι → Matrix (Conf Λ) (Conf Λ) ℂ) {p q : ℤ} (hX : ∀ i, HasType (X i) p q) :
    HasType (∑ i ∈ s, X i) p q := by
  constructor
  · rw [mul_sum, sum_mul, ← sum_sub_distrib, smul_sum]; exact sum_congr rfl fun i _ => (hX i).1
  · rw [mul_sum, sum_mul, ← sum_sub_distrib, smul_sum]; exact sum_congr rfl fun i _ => (hX i).2

theorem type_b (x : Λ) : HasType (b x) 1 1 := by simpa [b] using (type_c x).2.mul (type_c x).1

theorem local_c {R : Finset Λ} {x : Λ} (hx : x ∈ R) (s : Spin) : cE x s ∈ LocalAlg R := Algebra.subset_adjoin ⟨x, hx, s, Or.inl rfl⟩

theorem local_b {R : Finset Λ} {x : Λ} (hx : x ∈ R) : b x ∈ LocalAlg R := Subalgebra.mul_mem _ (local_c hx _) (local_c hx _)

theorem num_diag (x : Λ) (s : Spin) : num x s = diagonal fun S : Conf Λ => match s with
    | .up => if x ∈ S.1 then (1 : ℂ) else 0
    | .dn => if x ∈ S.2 then (1 : ℂ) else 0 := by
  cases s
  · rw [num, ← dE, dE_up, cE, ← mul_kronecker_mul, one_mul, fc_fa_diag, ← diagonal_one, diagonal_kronecker_diagonal]; simp
  · rw [num, ← dE, dE_dn, cE, ← mul_kronecker_mul, par_sq, fc_fa_diag, ← diagonal_one, diagonal_kronecker_diagonal]; simp

/-- `‖c_{xσ}‖ ≤ 1`. -/
theorem norm_c (x : Λ) (s : Spin) : ‖cE x s‖ ≤ 1 := by
  have h1 : ‖num x s‖ ≤ 1 := by
    rw [num_diag, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro S; cases s
    all_goals simp only; split_ifs <;> simp
  rw [num, l2_opNorm_conjTranspose_mul_self] at h1
  nlinarith [norm_nonneg (cE x s)]

theorem norm_b (x : Λ) : ‖b x‖ ≤ 1 :=
  (l2_opNorm_mul _ _).trans (mul_le_one₀ (norm_c x _) (norm_nonneg _) (norm_c x _))

/-- A site belongs to at most `k + 1` of the sets `{x, s₁ x, …, s_k x}` if the maps `s_i` are injective. -/
theorem region_count {ι : Type} [Fintype ι] (s : ι → Λ → Λ) (hs : ∀ i, Function.Injective (s i)) (z : Λ) :
    (univ.filter fun x => z ∈ insert x (univ.image fun i => s i x)).card ≤ Fintype.card ι + 1 := by
  classical
  have h1 : (univ.filter fun x => z ∈ insert x (univ.image fun i => s i x)) ⊆ insert z (univ.biUnion fun i => univ.filter fun x => s i x = z) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image, mem_biUnion] at hx ⊢
    rcases hx with h | h
    · exact Or.inl h.symm
    · exact Or.inr h
  refine (card_le_card h1).trans ((card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1))
  refine card_biUnion_le.trans ?_
  calc _ ≤ ∑ _i : ι, 1 := sum_le_sum fun i _ => card_le_one.2 fun a ha c hc => by
        simp only [mem_filter, mem_univ, true_and] at ha hc
        exact hs i (ha.trans hc.symm)
    _ = _ := by simp

theorem region_card {ι : Type} [Fintype ι] (s : ι → Λ → Λ) (x : Λ) : (insert x (univ.image fun i => s i x)).card ≤ Fintype.card ι + 1 := by
  classical
  exact (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)

end

section
variable (Λ : ℕ → Type) [∀ n, LinearOrder (Λ n)] [∀ n, Fintype (Λ n)] (ρ : ∀ n, Matrix (Conf (Λ n)) (Conf (Λ n)) ℂ) (h : ∀ n, PairState (ρ n))
    (hV : Tendsto (fun n => Fintype.card (Λ n)) atTop atTop)
    (hpair : Tendsto (fun n => (∑ x, ∑ y, G (ρ n) y x) / (Fintype.card (Λ n) : ℝ) ^ 2) atTop (𝓝 0))
include h hV hpair

/-- **No charge-`4e` order without order of on-site pairs**: the quartets `b_x b_{s(x)}`, `s` injective (for example `s(x)` a neighbour of `x`). -/
theorem quartet_order_general (s : ∀ n, Λ n → Λ n) (hs : ∀ n, Function.Injective (s n)) :
    Tendsto (fun n => (∑ x, ∑ y, ‖avg (ρ n) ((b y * b (s n y))ᴴ * (b x * b (s n x)))‖) / (Fintype.card (Λ n) : ℝ) ^ 2) atTop (𝓝 0) := by
  refine no_order_general Λ ρ h hV 2 2 2 (by simp) (fun n x => insert x (univ.image fun _ : Unit => s n x))
    (fun n x => by simpa using region_card (fun _ : Unit => s n) x) (fun n z => by simpa using region_count (fun _ : Unit => s n) (fun _ => hs n) z)
    (fun n x => b x * b (s n x)) (fun n x => Subalgebra.mul_mem _ (local_b (by simp)) (local_b (by simp))) (fun n x => ?_) (fun n x => ?_) hpair
  · exact (type_b x).mul (type_b _)
  · exact (l2_opNorm_mul _ _).trans (mul_le_one₀ (norm_b x) (norm_nonneg _) (norm_b _))

/-- **No triplet order without order of on-site pairs**: the pairs `c_{s(x)↑} c_{x↑}` of two up electrons. -/
theorem triplet_order_general (s : ∀ n, Λ n → Λ n) (hs : ∀ n, Function.Injective (s n)) :
    Tendsto (fun n => (∑ x, ∑ y, ‖avg (ρ n) ((cE (s n y) .up * cE y .up)ᴴ * (cE (s n x) .up * cE x .up))‖)
      / (Fintype.card (Λ n) : ℝ) ^ 2) atTop (𝓝 0) := by
  refine no_order_general Λ ρ h hV 2 2 0 (by simp) (fun n x => insert x (univ.image fun _ : Unit => s n x))
    (fun n x => by simpa using region_card (fun _ : Unit => s n) x) (fun n z => by simpa using region_count (fun _ : Unit => s n) (fun _ => hs n) z)
    (fun n x => cE (s n x) .up * cE x .up) (fun n x => Subalgebra.mul_mem _ (local_c (by simp) _) (local_c (by simp) _)) (fun n x => ?_) (fun n x => ?_) hpair
  · exact (type_c _).1.mul (type_c x).1
  · exact (l2_opNorm_mul _ _).trans (mul_le_one₀ (norm_c _ _) (norm_nonneg _) (norm_c _ _))

/-- **No order of pairs of any shape without order of on-site pairs**: `∑_δ φ(δ) c_{x+δ,↓} c_{x↑}` with `∑ |φ(δ)| ≤ 1`, where `x + δ` stands for `s δ x`, with injective
maps `s δ`.  On the square lattice `φ = (1/4, 1/4, -1/4, -1/4)` on the four neighbours is the `d`-wave pair. -/
theorem shaped_pair_order_general (ι : Type) [Fintype ι] (φ : ι → ℂ) (hφ : ∑ i, ‖φ i‖ ≤ 1) (s : ∀ n, ι → Λ n → Λ n) (hs : ∀ n i, Function.Injective (s n i)) :
    Tendsto (fun n => (∑ x, ∑ y, ‖avg (ρ n) ((∑ i, φ i • (cE (s n i y) .dn * cE y .up))ᴴ * ∑ i, φ i • (cE (s n i x) .dn * cE x .up))‖)
      / (Fintype.card (Λ n) : ℝ) ^ 2) atTop (𝓝 0) := by
  refine no_order_general Λ ρ h hV (Fintype.card ι + 1) 1 1 (by simp) (fun n x => insert x (univ.image fun i => s n i x))
    (fun n x => region_card (s n) x) (fun n z => region_count (s n) (hs n) z)
    (fun n x => ∑ i, φ i • (cE (s n i x) .dn * cE x .up)) (fun n x => ?_) (fun n x => ?_) (fun n x => ?_) hpair
  · exact Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (local_c (by simp) _) (local_c (by simp) _)) _
  · refine HasType.sum _ _ fun i => HasType.smul ?_ _
    simpa using (type_c (s n i x)).2.mul (type_c x).1
  · refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => ?_).trans hφ)
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((l2_opNorm_mul _ _).trans (mul_le_one₀ (norm_c _ _) (norm_nonneg _) (norm_c _ _)))

end

end NoChargedOrder
