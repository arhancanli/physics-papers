/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TwoCopies.State

/-!
# The reference state on the torus

`ψ` is a ground state with `N` particles, `𝕊 = ∑_x S_x`.  The reference state is the mean over all translations of the pure state
`(ψ + 𝕊ψ/|𝕊ψ|)/√2`.  Its energy is estimated with the double commutator `[𝕊*, [H, 𝕊]] ≤ (12 + |μ|) L³`.
-/

open Matrix Finset Function
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace TwoCopies

section abstract
variable {R : Type} [Ring R]
theorem lie_mul_l (a b c : R) : ⁅a * b, c⁆ = a * ⁅b, c⁆ + ⁅a, c⁆ * b := by simp only [Ring.lie_def]; noncomm_ring
theorem lie_mul_r (a b c : R) : ⁅a, b * c⁆ = ⁅a, b⁆ * c + b * ⁅a, c⁆ := by simp only [Ring.lie_def]; noncomm_ring
theorem alg_Z [Algebra ℂ R] {a a' : R} (h1 : a * a' + a' * a = 1) (h2 : a' * a' = 0) :
    a' * (a' * a - a * a') - (a' * a - a * a') * a' = -(2 : ℂ) • a' := by
  have e : a' * a * a' = a' := by
    rw [mul_assoc, eq_sub_of_add_eq h1, mul_sub, mul_one, ← mul_assoc, h2, zero_mul, sub_zero]
  have e2 : a' * (a' * a - a * a') - (a' * a - a * a') * a' = (a' * a') * a + a * (a' * a') - (a' * a * a' + a' * a * a') := by
    noncomm_ring
  rw [e2, h2, e]; simp only [zero_mul, mul_zero, zero_add, zero_sub]; module
theorem br_sum_r {ι : Type} (s : Finset ι) (f : ι → R) (a : R) : ⁅a, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅a, f i⁆ := by
  simp only [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
theorem br_sum_l {ι : Type} (s : Finset ι) (f : ι → R) (a : R) : ⁅∑ i ∈ s, f i, a⁆ = ∑ i ∈ s, ⁅f i, a⁆ := by
  simp only [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
theorem br_neg_r (a b : R) : ⁅a, -b⁆ = -⁅a, b⁆ := by simp only [Ring.lie_def]; noncomm_ring
theorem br_neg_l (a b : R) : ⁅-a, b⁆ = -⁅a, b⁆ := by simp only [Ring.lie_def]; noncomm_ring
theorem br_add_r (a b c : R) : ⁅a, b + c⁆ = ⁅a, b⁆ + ⁅a, c⁆ := by simp only [Ring.lie_def]; noncomm_ring
theorem br_add_l (a b c : R) : ⁅a + b, c⁆ = ⁅a, c⁆ + ⁅b, c⁆ := by simp only [Ring.lie_def]; noncomm_ring
theorem br_sub_r (a b c : R) : ⁅a, b - c⁆ = ⁅a, b⁆ - ⁅a, c⁆ := by simp only [Ring.lie_def]; noncomm_ring
theorem br_sub_l (a b c : R) : ⁅a - b, c⁆ = ⁅a, c⁆ - ⁅b, c⁆ := by simp only [Ring.lie_def]; noncomm_ring
theorem br_smul_r [Algebra ℂ R] (z : ℂ) (a b : R) : ⁅a, z • b⁆ = z • ⁅a, b⁆ := by
  simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]
theorem br_smul_l [Algebra ℂ R] (z : ℂ) (a b : R) : ⁅z • a, b⁆ = z • ⁅a, b⁆ := by
  simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]
theorem alg_dc (a b c : R) : a * (b * c - c * b) - (b * c - c * b) * a = a * (b * c) - a * (c * b) - b * (c * a) + c * (b * a) := by
  noncomm_ring
theorem alg_bond [Algebra ℂ R] (p q u v : R) : -((p - (2 : ℂ) • u) + (q - (2 : ℂ) • v)) = (2 : ℂ) • (u + v) - p - q := by module
end abstract

section algebra
variable {W : Type} [Fintype W] [DecidableEq W]

/-- `S*S - SS*`, the diagonal matrix with the entries `1` (occupied) and `-1` (empty). -/
def Z (x : W) : Matrix (W → Bool) (W → Bool) ℂ := diagonal fun σ => if σ x = true then 1 else -1

theorem Z_eq (x : W) : Z x = (S x)ᴴ * S x - S x * (S x)ᴴ := ext_vec fun f => funext fun σ => by
  have h : S x * (S x)ᴴ = 1 - (S x)ᴴ * S x := eq_sub_of_add_eq (S_anti x)
  rw [h, sub_mulVec, sub_mulVec, one_mulVec, Pi.sub_apply, Pi.sub_apply, number_act, Z, mulVec_diagonal]
  split_ifs <;> simp

theorem S_sq (x : W) : S x * S x = 0 := ext_vec fun f => funext fun m => by
  rw [← mulVec_mulVec, S_act, zero_mulVec]
  split_ifs with h
  · rfl
  · rw [S_act, ite_eq_left (update_self ..)]; rfl
theorem SH_sq (x : W) : (S x)ᴴ * (S x)ᴴ = 0 := by rw [← conjTranspose_mul, S_sq, conjTranspose_zero]
theorem S_comm_all (x y : W) : S x * S y = S y * S x := by
  by_cases h : x = y
  · rw [h]
  · exact S_comm h
theorem lie_SS (x y : W) : ⁅S x, S y⁆ = 0 := by rw [Ring.lie_def, S_comm_all, sub_self]
theorem lie_SHS (x y : W) : ⁅(S x)ᴴ, S y⁆ = if x = y then Z x else 0 := by
  rw [Ring.lie_def]
  split_ifs with h
  · rw [h, Z_eq]
  · rw [← S_comm' (Ne.symm h), sub_self]
theorem lie_SHZ (y x : W) : ⁅(S y)ᴴ, Z x⁆ = if y = x then -(2 : ℂ) • (S x)ᴴ else 0 := by
  rw [Ring.lie_def, Z_eq]
  split_ifs with h
  · subst h; exact alg_Z (S_anti y) (SH_sq y)
  · have c1 : Commute (S y)ᴴ (S x) := (S_comm' (Ne.symm h)).symm
    have c2 : Commute (S y)ᴴ (S x)ᴴ := by
      show (S y)ᴴ * (S x)ᴴ = (S x)ᴴ * (S y)ᴴ
      rw [← conjTranspose_mul, ← conjTranspose_mul, S_comm h]
    exact sub_eq_zero.2 ((c2.mul_right c1).sub_right (c1.mul_right c2)).eq

/-- `𝕊 = ∑_x S_x`. -/
def T : Matrix (W → Bool) (W → Bool) ℂ := ∑ x : W, S x
theorem TH : (T (W := W))ᴴ = ∑ x : W, (S x)ᴴ := conjTranspose_sum _ _

theorem lie_T (x y : W) : ⁅(S x)ᴴ * S y, T (W := W)⁆ = Z x * S y := by
  rw [T, br_sum_r]
  simp only [lie_mul_l, lie_SS, lie_SHS, mul_zero, zero_add, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, if_true]
theorem lie_TH_S (y : W) : ⁅(T (W := W))ᴴ, S y⁆ = Z y := by
  rw [TH, br_sum_l]; simp [lie_SHS]
theorem lie_TH_Z (x : W) : ⁅(T (W := W))ᴴ, Z x⁆ = -(2 : ℂ) • (S x)ᴴ := by
  rw [TH, br_sum_l]; simp [lie_SHZ]
/-- The double commutator of one hop. -/
theorem lie_lie (x y : W) : ⁅(T (W := W))ᴴ, ⁅(S x)ᴴ * S y, T (W := W)⁆⁆ = Z x * Z y - (2 : ℂ) • ((S x)ᴴ * S y) := by
  rw [lie_T, lie_mul_r, lie_TH_S, lie_TH_Z, neg_smul, neg_mul, smul_mul]; abel
theorem lie_number (x : W) : ⁅(S x)ᴴ * S x, T (W := W)⁆ = -S x := by
  rw [lie_T, Z_eq, sub_mul, mul_assoc, S_sq, mul_zero, zero_sub, mul_assoc, eq_sub_of_add_eq' (S_anti x), mul_sub, mul_one, ← mul_assoc,
    S_sq, zero_mul, sub_zero]
theorem lie_lie_number (x : W) : ⁅(T (W := W))ᴴ, ⁅(S x)ᴴ * S x, T (W := W)⁆⁆ = -Z x := by rw [lie_number, br_neg_r, lie_TH_S]

variable {ρ : Matrix (W → Bool) (W → Bool) ℂ}
theorem ZZ_ge (hρ : IsState ρ) (x y : W) : -1 ≤ (val ρ (Z x * Z y)).re := by
  have h : (1 + Z x * Z y).PosSemidef := by
    rw [Z, Z, diagonal_mul_diagonal, ← diagonal_one, diagonal_add]
    refine .diagonal fun σ => ?_
    by_cases h1 : σ x = true <;> by_cases h2 : σ y = true <;> simp [h1, h2] <;> norm_num
  have := val_nonneg hρ h
  rw [map_add, val_one hρ, Complex.add_re, Complex.one_re] at this
  linarith
theorem Z_abs (hρ : IsState ρ) (x : W) : |(val ρ (Z x)).re| ≤ 1 := by
  have h1 : (1 + Z x).PosSemidef := by
    rw [Z, ← diagonal_one, diagonal_add]
    refine .diagonal fun σ => ?_
    by_cases h1 : σ x = true <;> simp [h1] <;> norm_num
  have h2 : (1 - Z x).PosSemidef := by
    rw [Z, ← diagonal_one, diagonal_sub]
    refine .diagonal fun σ => ?_
    by_cases h1 : σ x = true <;> simp [h1] <;> norm_num
  have h1 := val_nonneg hρ h1
  have h2 := val_nonneg hρ h2
  rw [map_add, val_one hρ, Complex.add_re, Complex.one_re] at h1
  rw [map_sub, val_one hρ, Complex.sub_re, Complex.one_re] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `ρ([𝕊*, [H(0), 𝕊]]) ≤ 4 |B| + |μ| |V|`. -/
theorem dc_le {B : Type} [Fintype B] {s t : B → W} (hst : ∀ b, s b ≠ t b) (μ : ℝ) (hρ : IsState ρ) :
    (val ρ ⁅(T (W := W))ᴴ, ⁅H s t (fun _ => μ) 0, T (W := W)⁆⁆).re ≤ 4 * Fintype.card B + |μ| * Fintype.card W := by
  have e : H s t (fun _ => μ) 0 = -∑ b, ((S (s b))ᴴ * S (t b) + (S (t b))ᴴ * S (s b)) - ∑ x : W, (μ : ℂ) • ((S x)ᴴ * S x) := by simp [H]
  have e2 : ⁅(T (W := W))ᴴ, ⁅H s t (fun _ => μ) 0, T (W := W)⁆⁆ =
      ∑ b, ((2 : ℂ) • ((S (s b))ᴴ * S (t b) + (S (t b))ᴴ * S (s b)) - Z (s b) * Z (t b) - Z (t b) * Z (s b)) + ∑ x : W, (μ : ℂ) • Z x := by
    have d1 : ∀ b, ⁅(T (W := W))ᴴ, ⁅(S (s b))ᴴ * S (t b) + (S (t b))ᴴ * S (s b), T (W := W)⁆⁆ =
        (Z (s b) * Z (t b) - (2 : ℂ) • ((S (s b))ᴴ * S (t b))) + (Z (t b) * Z (s b) - (2 : ℂ) • ((S (t b))ᴴ * S (s b))) := fun b => by
      rw [br_add_l, br_add_r, lie_lie, lie_lie]
    have d2 : ∀ x : W, ⁅(T (W := W))ᴴ, ⁅(μ : ℂ) • ((S x)ᴴ * S x), T (W := W)⁆⁆ = -((μ : ℂ) • Z x) := fun x => by
      rw [br_smul_l, br_smul_r, lie_lie_number, smul_neg]
    rw [e, br_sub_l, br_neg_l, br_sum_l, br_sum_l, br_sub_r, br_neg_r, br_sum_r, br_sum_r, sum_congr rfl fun b _ => d1 b,
      sum_congr rfl fun x _ => d2 x, sum_neg_distrib, sub_neg_eq_add, ← sum_neg_distrib]
    exact congrArg₂ HAdd.hAdd (sum_congr rfl fun b _ => alg_bond _ _ _ _) rfl
  rw [e2]
  simp only [map_add, map_sub, map_sum, map_smul, smul_eq_mul, Complex.add_re, Complex.re_sum, Complex.sub_re]
  have h1 : ∀ b, (2 * (val ρ ((S (s b))ᴴ * S (t b)) + val ρ ((S (t b))ᴴ * S (s b)))).re - (val ρ (Z (s b) * Z (t b))).re
      - (val ρ (Z (t b) * Z (s b))).re ≤ 4 := fun b => by
    have a1 := hop_le_one hρ (hst b) (e := 1) (by simp)
    rw [star_one, one_smul, one_smul, map_add] at a1
    have a2 := ZZ_ge hρ (s b) (t b)
    have a3 := ZZ_ge hρ (t b) (s b)
    have e3 : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z => by simp
    rw [e3]; linarith
  have h2 : ∀ x : W, ((μ : ℂ) * val ρ (Z x)).re ≤ |μ| := fun x => by
    rw [Complex.re_ofReal_mul]
    calc μ * (val ρ (Z x)).re ≤ |μ * (val ρ (Z x)).re| := le_abs_self _
      _ ≤ |μ| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Z_abs hρ x)
  refine (add_le_add (sum_le_sum fun b _ => h1 b) (sum_le_sum fun x _ => h2 x)).trans (le_of_eq ?_)
  simp only [sum_const, card_univ, nsmul_eq_mul]; ring
end algebra

section vectors
variable {n : Type} [Fintype n] [DecidableEq n]

theorem star_mulVec_dot (A : Matrix n n ℂ) (v w : n → ℂ) : star (A *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (Aᴴ *ᵥ w) := by
  rw [star_mulVec, ← dotProduct_mulVec]
theorem val_pure (v : n → ℂ) (Y : Matrix n n ℂ) : val (vecMulVec v (star v)) Y = star v ⬝ᵥ (Y *ᵥ v) := by
  rw [val_apply, trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
theorem pure_state {v : n → ℂ} (h : star v ⬝ᵥ v = 1) : IsState (vecMulVec v (star v)) :=
  ⟨posSemidef_vecMulVec_self_star v, by rw [trace_vecMulVec, dotProduct_comm, h]⟩

/-- A state that is averaged over permutations of the basis. -/
theorem mean_state {G : Type} [Fintype G] [Nonempty G] (p : G → n ≃ n) {P : Matrix n n ℂ} (h : IsState P) :
    IsState (((Fintype.card G : ℝ)⁻¹ : ℂ) • ∑ g, P.submatrix (p g) (p g)) := by
  constructor
  · refine PosSemidef.smul (posSemidef_sum _ fun g _ => h.1.submatrix _) ?_
    have : (0 : ℝ) ≤ (Fintype.card G : ℝ)⁻¹ := by positivity
    exact_mod_cast this
  · have e : ∀ g, (P.submatrix (p g) (p g)).trace = 1 := fun g => by
      rw [← h.2]; exact Fintype.sum_equiv (p g) _ _ fun _ => rfl
    have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [trace_smul, trace_sum, sum_congr rfl fun g _ => e g]
    simp [hG]
theorem val_mean {G : Type} [Fintype G] (p : G → n ≃ n) (P Y : Matrix n n ℂ) :
    val (((Fintype.card G : ℝ)⁻¹ : ℂ) • ∑ g, P.submatrix (p g) (p g)) Y =
      ((Fintype.card G : ℝ)⁻¹ : ℂ) * ∑ g, val P (reindexAlgEquiv ℂ ℂ (p g) Y) := by
  rw [val_apply, smul_mul, trace_smul, smul_eq_mul, Finset.sum_mul, trace_sum]
  congr 1
  refine sum_congr rfl fun g _ => ?_
  have e : P.submatrix (p g) (p g) * Y = (P * reindexAlgEquiv ℂ ℂ (p g) Y).submatrix (p g) (p g) := by
    rw [← submatrix_mul_equiv _ _ _ (p g)]
    congr 1
    ext i j; simp
  rw [e, val_apply]
  exact Fintype.sum_equiv (p g) _ _ fun _ => rfl
end vectors

section torus
variable {L : ℕ} [NeZero L]

/-- The translation of configurations. -/
def shift (a : Site L) : (Site L → Bool) ≃ (Site L → Bool) := Equiv.arrowCongr (Equiv.subRight a) (Equiv.refl Bool)
theorem shift_apply (a : Site L) (σ : Site L → Bool) (x : Site L) : shift a σ x = σ (x + a) := by
  simp [shift, Equiv.arrowCongr]
theorem shift_symm (a : Site L) (σ : Site L → Bool) (x : Site L) : (shift a).symm σ x = σ (x - a) := by
  simp [shift, Equiv.arrowCongr]

theorem shift_S (a x : Site L) : reindexAlgEquiv ℂ ℂ (shift a) (S x) = S (x - a) := by
  ext m n
  rw [reindexAlgEquiv_apply, reindex_apply, submatrix_apply]
  simp only [S, of_apply, shift_symm]
  refine if_congr (and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩) rfl rfl
  · funext z
    have := congrFun h (z + a)
    rw [shift_symm, add_sub_cancel_right] at this
    rw [this]
    by_cases hz : z = x - a
    · subst hz; simp
    · rw [update_of_ne hz, update_of_ne (fun e => hz (eq_sub_of_add_eq e)), shift_symm, add_sub_cancel_right]
  · funext z
    have := congrFun h (z - a)
    rw [shift_symm, this]
    by_cases hz : z = x
    · subst hz; simp
    · rw [update_of_ne hz, update_of_ne (fun e => hz (sub_left_injective e)), shift_symm]
theorem shift_SH (a x : Site L) : reindexAlgEquiv ℂ ℂ (shift a) (S x)ᴴ = (S (x - a))ᴴ := by
  rw [← shift_S]; ext m n; simp

theorem shift_H (a : Site L) (μ : ℝ) : reindexAlgEquiv ℂ ℂ (shift a) (H (Prod.fst : Bond L → Site L) tip (fun _ => μ) 0) =
    H (Prod.fst : Bond L → Site L) tip (fun _ => μ) 0 := by
  have e : H (Prod.fst : Bond L → Site L) tip (fun _ => μ) 0 =
      -∑ b : Bond L, ((S b.1)ᴴ * S (tip b) + (S (tip b))ᴴ * S b.1) - ∑ x : Site L, (μ : ℂ) • ((S x)ᴴ * S x) := by simp [H]
  rw [e]
  simp only [map_sub, map_neg, map_sum, map_add, map_mul, map_smul, shift_S, shift_SH]
  refine congrArg₂ HSub.hSub (congrArg Neg.neg ?_) ?_
  · refine Fintype.sum_equiv ((Equiv.subRight a).prodCongr (Equiv.refl (Fin 3))) _ _ fun b => ?_
    have : tip ((Equiv.subRight a).prodCongr (Equiv.refl (Fin 3)) b) = tip b - a := by
      simp only [tip, Equiv.prodCongr_apply, Prod.map, Equiv.subRight_apply, Equiv.refl_apply]; abel
    rw [this]; rfl
  · exact Fintype.sum_equiv (Equiv.subRight a) _ _ fun x => rfl

theorem tip_ne (hL : 2 ≤ L) (b : Bond L) : b.1 ≠ tip b := by
  haveI : Fact (1 < L) := ⟨hL⟩
  intro h
  have h2 : (Pi.single b.2 1 : Site L) = 0 := by
    unfold tip at h; exact left_eq_add.1 h
  have := congrFun h2 b.2
  rw [Pi.single_eq_same, Pi.zero_apply] at this
  exact one_ne_zero this

/-- **The reference state.** -/
theorem reference (hL : 2 ≤ L) (μ : ℝ) (N : ℕ) {ψ : (Site L → Bool) → ℂ} (h1 : star ψ ⬝ᵥ ψ = 1)
    (hψ : H Prod.fst tip (fun _ => μ) 0 *ᵥ ψ = (E (H (Prod.fst : Bond L → Site L) tip (fun _ => μ) 0) : ℂ) • ψ)
    (hN : (∑ x, (S x)ᴴ * S x) *ᵥ ψ = (N : ℂ) • ψ) (h0 : 0 < order ψ) :
    ∃ (φ : Matrix (Site L → Bool) (Site L → Bool) ℂ) (m : ℝ), IsState φ ∧ (∀ x, (φ * S x).trace = (m : ℂ)) ∧
      m ^ 2 / 2 = order ψ / (8 * L ^ 3) ∧
      (φ * H (Prod.fst : Bond L → Site L) tip (fun _ => μ) 0).trace.re - E (H (Prod.fst : Bond L → Site L) tip (fun _ => μ) 0) ≤
        (12 + |μ|) / (2 * order ψ) := by
  set M := H (Prod.fst : Bond L → Site L) tip (fun _ => μ) 0 with hM
  have hMh : M.IsHermitian := H_herm _ _ _ _
  set X := M - (E M : ℂ) • 1 with hX
  have hXh : X.PosSemidef := psd_sub_E hMh
  have hXψ : X *ᵥ ψ = 0 := by rw [hX, sub_mulVec, hψ, smul_mulVec, one_mulVec, sub_self]
  have hV : (0 : ℝ) < (L : ℝ) ^ 3 := by have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
                                        positivity
  have hcard : (Fintype.card (Site L) : ℝ) = L ^ 3 := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; try rfl
  set u := T (W := Site L) *ᵥ ψ with hu
  set a : ℝ := L ^ 3 * order ψ with ha
  have ha0 : 0 < a := mul_pos hV h0
  -- `|u|² = a`
  have huu : star u ⬝ᵥ u = (a : ℂ) := by
    have e1 : star u ⬝ᵥ u = star ψ ⬝ᵥ (∑ x, ∑ y, (S x)ᴴ * S y) *ᵥ ψ := by
      rw [hu, star_mulVec_dot, mulVec_mulVec, TH, T, sum_mul_sum]
    have e2 : (star u ⬝ᵥ u).im = 0 := by
      have : (0 : ℂ) ≤ star u ⬝ᵥ u := dotProduct_star_self_nonneg u
      exact (Complex.le_def.1 this).2.symm
    refine Complex.ext ?_ (by rw [e2, Complex.ofReal_im])
    rw [Complex.ofReal_re, ha, order, e1]; field_simp
  -- different numbers of particles
  set Nn : Matrix (Site L → Bool) (Site L → Bool) ℂ := ∑ x, (S x)ᴴ * S x with hNn
  have hNh : Nnᴴ = Nn := by rw [hNn, conjTranspose_sum]; exact sum_congr rfl fun x _ => by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hNT : Nn * T = T * Nn - T := by
    have e : ⁅Nn, T (W := Site L)⁆ = -T := by rw [hNn, br_sum_l]; simp only [lie_number, sum_neg_distrib]; rfl
    rw [Ring.lie_def] at e; rw [sub_eq_iff_eq_add] at e; rw [e]; abel
  have hNu : Nn *ᵥ u = ((N - 1 : ℝ) : ℂ) • u := by
    rw [hu, mulVec_mulVec, hNT, sub_mulVec, ← mulVec_mulVec, hN, mulVec_smul]; push_cast; rw [sub_smul, one_smul]
  have hsel : ∀ {v w : (Site L → Bool) → ℂ} {p q : ℝ}, Nn *ᵥ v = (p : ℂ) • v → Nn *ᵥ w = (q : ℂ) • w → p ≠ q - 1 →
      star v ⬝ᵥ (T *ᵥ w) = 0 := by
    intro v w p q hv hw hpq
    have e1 : star (Nn *ᵥ v) ⬝ᵥ (T *ᵥ w) = star v ⬝ᵥ (Nn *ᵥ (T *ᵥ w)) := by rw [star_mulVec_dot, hNh]
    rw [hv, mulVec_mulVec, hNT, sub_mulVec, ← mulVec_mulVec, hw, mulVec_smul, star_smul, smul_dotProduct, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal] at e1
    have e2 : ((p - (q - 1) : ℝ) : ℂ) * (star v ⬝ᵥ (T *ᵥ w)) = 0 := by push_cast; linear_combination e1
    exact (mul_eq_zero.1 e2).resolve_left (by exact_mod_cast sub_ne_zero.2 hpq)
  have hN' : Nn *ᵥ ψ = ((N : ℝ) : ℂ) • ψ := by rw [hN]; push_cast; try rfl
  have s1 : star ψ ⬝ᵥ (T *ᵥ ψ) = 0 := hsel hN' hN' (by linarith)
  have s2 : star ψ ⬝ᵥ (T *ᵥ u) = 0 := hsel hN' hNu (by linarith)
  have s3 : star u ⬝ᵥ (T *ᵥ u) = 0 := hsel hNu hNu (by linarith)
  have s4 : star u ⬝ᵥ (T *ᵥ ψ) = a := huu
  have s5 : star ψ ⬝ᵥ u = 0 := s1
  have s6 : star u ⬝ᵥ ψ = 0 := by
    rw [star_dotProduct, s5, star_zero]
  -- the vector `(ψ + u/√a)/√2`
  set r : ℝ := (√a)⁻¹ with hr
  have hr2 : r ^ 2 * a = 1 := by rw [hr, inv_pow, Real.sq_sqrt ha0.le]; field_simp
  have hq2 : (√2 : ℝ)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  set q : ℝ := (√2)⁻¹ with hq
  set w : (Site L → Bool) → ℂ := (q : ℂ) • (ψ + (r : ℂ) • u) with hw
  have hww : ∀ Y : Matrix (Site L → Bool) (Site L → Bool) ℂ, star w ⬝ᵥ (Y *ᵥ w) = (1 / 2 : ℂ) * (star ψ ⬝ᵥ (Y *ᵥ ψ) + r * star ψ ⬝ᵥ (Y *ᵥ u) +
      r * star u ⬝ᵥ (Y *ᵥ ψ) + r ^ 2 * star u ⬝ᵥ (Y *ᵥ u)) := fun Y => by
    have hq2' : (q : ℂ) * q = 1 / 2 := by rw [← sq, ← Complex.ofReal_pow, hq2]; norm_num
    rw [hw, star_smul, star_add, star_smul, mulVec_smul, mulVec_add, mulVec_smul]
    simp only [smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    rw [← hq2']; ring
  have hw1 : star w ⬝ᵥ w = 1 := by
    have := hww 1
    simp only [one_mulVec] at this
    rw [this, h1, s5, s6, huu]
    have : (r : ℂ) ^ 2 * a = 1 := by exact_mod_cast hr2
    rw [this]; ring
  have hPw := pure_state hw1
  refine ⟨_, q ^ 2 * r * a / L ^ 3, mean_state (G := Site L) shift hPw, fun x => ?_, ?_, ?_⟩
  · rw [← val_apply, val_mean]
    simp only [shift_S]
    have e1 : ∑ g : Site L, val (vecMulVec w (star w)) (S (x - g)) = val (vecMulVec w (star w)) T := by
      rw [T, map_sum]
      exact Fintype.sum_equiv (Equiv.subLeft x) _ _ fun g => rfl
    rw [e1, val_pure, hww, s1, s2, s3, s4, hcard, hq2]
    push_cast; field_simp; ring
  · have : (q ^ 2 * r * a / L ^ 3) ^ 2 / 2 = (q ^ 2) ^ 2 * (r ^ 2 * a) * a / (L ^ 3) ^ 2 / 2 := by ring
    rw [this, hr2, hq2, ha]; field_simp; norm_num
  · rw [← val_apply, val_mean]
    have hsh : ∀ g, reindexAlgEquiv ℂ ℂ (shift g) M = M := fun g => shift_H g μ
    simp only [hsh]
    have e0 : val (vecMulVec w (star w)) M = val (vecMulVec w (star w)) X + E M := by
      rw [hX, map_sub, map_smul, val_one hPw, smul_eq_mul, mul_one]; ring
    have hc0 : (L : ℝ) ^ 3 ≠ 0 := hV.ne'
    have hstar : ∀ v : (Site L → Bool) → ℂ, star ψ ⬝ᵥ (X *ᵥ v) = 0 := fun v => by
      have : star (X *ᵥ ψ) ⬝ᵥ v = star ψ ⬝ᵥ (Xᴴ *ᵥ v) := star_mulVec_dot _ _ _
      rw [hXψ, hXh.1.eq, star_zero, zero_dotProduct] at this
      exact this.symm
    have e1 : val (vecMulVec w (star w)) X = (1 / 2 : ℂ) * (r ^ 2 * star u ⬝ᵥ (X *ᵥ u)) := by
      rw [val_pure, hww, hXψ, hstar, dotProduct_zero, dotProduct_zero]; ring
    -- the double commutator
    have e2 : val (vecMulVec ψ (star ψ)) ⁅(T (W := Site L))ᴴ, ⁅M, T (W := Site L)⁆⁆ =
        star u ⬝ᵥ (X *ᵥ u) + star (Tᴴ *ᵥ ψ) ⬝ᵥ (X *ᵥ (Tᴴ *ᵥ ψ)) := by
      have e3 : ⁅(T (W := Site L))ᴴ, ⁅M, T (W := Site L)⁆⁆ = Tᴴ * (X * T) - Tᴴ * (T * X) - X * (T * Tᴴ) + T * (X * Tᴴ) := by
        have : M = X + (E M : ℂ) • 1 := by rw [hX]; abel
        have e4 : ⁅M, T (W := Site L)⁆ = X * T - T * X := by
          rw [Ring.lie_def, this, add_mul, mul_add, smul_mul, mul_smul_comm, one_mul, mul_one]; abel
        rw [e4, Ring.lie_def]; exact alg_dc _ _ _
      rw [e3, val_pure]
      simp only [add_mulVec, sub_mulVec, ← mulVec_mulVec, hXψ, mulVec_zero, dotProduct_add, dotProduct_sub, dotProduct_zero, hstar, sub_zero]
      rw [hu, star_mulVec_dot, star_mulVec_dot, conjTranspose_conjTranspose]
    have e5 := dc_le (tip_ne hL) μ (pure_state h1)
    rw [← hM, e2, Complex.add_re] at e5
    have e6 : 0 ≤ (star (Tᴴ *ᵥ ψ) ⬝ᵥ (X *ᵥ (Tᴴ *ᵥ ψ))).re := (Complex.le_def.1 ((posSemidef_iff_dotProduct_mulVec.1 hXh).2 _)).1
    have hcardB : (Fintype.card (Bond L) : ℝ) = 3 * L ^ 3 := by
      rw [Fintype.card_prod, Nat.cast_mul, hcard, Fintype.card_fin]; push_cast; ring
    rw [hcard, hcardB] at e5
    have e7 : (star u ⬝ᵥ (X *ᵥ u)).re ≤ (12 + |μ|) * L ^ 3 := by linarith
    have e8 : (((Fintype.card (Site L) : ℝ)⁻¹ : ℂ) * ∑ _g : Site L, val (vecMulVec w (star w)) M) = val (vecMulVec w (star w)) M := by
      have hG : (Fintype.card (Site L) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      rw [sum_const, card_univ, nsmul_eq_mul]; push_cast; field_simp
    rw [e8, e0, Complex.add_re, Complex.ofReal_re, add_sub_cancel_right, e1]
    have e9 : ((1 / 2 : ℂ) * (r ^ 2 * star u ⬝ᵥ (X *ᵥ u))).re = r ^ 2 / 2 * (star u ⬝ᵥ (X *ᵥ u)).re := by
      have : ((1 / 2 : ℂ) * (r ^ 2 * star u ⬝ᵥ (X *ᵥ u))) = ((r ^ 2 / 2 : ℝ) : ℂ) * star u ⬝ᵥ (X *ᵥ u) := by push_cast; ring
      rw [this, Complex.re_ofReal_mul]
    rw [e9]
    have hr3 : r ^ 2 = 1 / a := by field_simp; exact hr2
    calc r ^ 2 / 2 * (star u ⬝ᵥ (X *ᵥ u)).re ≤ r ^ 2 / 2 * ((12 + |μ|) * L ^ 3) := mul_le_mul_of_nonneg_left e7 (by positivity)
      _ = (12 + |μ|) / (2 * order ψ) := by rw [hr3, ha]; field_simp

/-- **The comparison inequality on the cubic torus.** -/
theorem torus_inequality : TorusInequality := by
  intro L _ μ N ψ A ρ hL h1 hψ hN h0 hρ
  obtain ⟨φ, m, hφ, hm, e1, e2⟩ := reference hL μ N h1 hψ hN h0
  have h := state_inequality (Site L) (Bond L) Prod.fst tip (fun _ => μ) A ρ φ m (tip_ne hL) hρ hφ hm
  rw [e1] at h
  linarith
end torus
end TwoCopies
