/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.SlotPositive
import Electrons.Units

/-!
# The operator inequality (op) on the torus, with `N` symmetric time steps

Torus `∏_μ ℤ/(2 n_μ)`, any dimension `d`; any block `κ` that is Hermitian and particle-hole symmetric; any contact orbitals `ω_j` that the symmetry fixes.
One slot of length `ℓ`, `N` steps of length `ℓ/N`; hopping `lam` in any gauge field `𝒜`, pair sources `h` with complex values on the bonds, a real
antisymmetric weight `ρ` that is symmetric under the reversal of time.

`op_torus`: there are `lam₀ > 0`, `C`, `N₀` that depend on the block, on `ℓ` and on the bound for `ρ` ONLY, such that for all `N ≥ N₀`, `0 < lam ≤ lam₀`,
every size of the torus, every gauge field and every source with `|h_β| ≤ 1`
`H ≥ X - log ‖W(0, 0)‖ - (κ_ρ/2 + C lam²) ∑_β |h_β|²`,
`e^{-H} = W(𝒜, 0)` the evolution of the electrons through the slot, `e^{-H/2} X e^{-H/2}` the part of `W(𝒜, h)` that is linear in the source, `κ_ρ = ∑ δ² ρ²`.
`-log ‖W(0, 0)‖` is the energy WITHOUT field.  This is (op) of the paper before the limit `N → ∞`.
-/

open Matrix Finset GD
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

/-! ### Norms of block operators, the time step -/
section step
variable {A : Type} [Fintype A] [LinearOrder A]

theorem one_norm {n : Type} [Fintype n] [DecidableEq n] : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := norm_le_of_ev zero_le_one fun ψ => by rw [one_mulVec, one_pow, one_mul]

/-- A block operator has a norm that does not depend on the lattice. -/
theorem blk_bdd (κ : FreeAlgebra ℝ (A × A)) : ∃ k : ℝ, 0 ≤ k ∧ ∀ (Λ : Type) [Fintype Λ] [LinearOrder Λ] (x : Λ), ‖(blk (cB x) κ : Mat (Λ ×ₗ A))‖ ≤ k := by
  induction κ using FreeAlgebra.induction with
  | grade0 t =>
    refine ⟨|t|, abs_nonneg t, fun Λ _ _ x => ?_⟩
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, coe_smul', norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) one_norm
  | grade1 p =>
    refine ⟨1, zero_le_one, fun Λ _ _ x => ?_⟩
    unfold blk; rw [FreeAlgebra.lift_ι_apply]
    show ‖(a (toLex (x, p.1)) : Mat (Λ ×ₗ A))ᴴ * a (toLex (x, p.2))‖ ≤ 1
    refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul ?_ (a_norm _) (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul 1)))
    rw [Matrix.l2_opNorm_conjTranspose]; exact a_norm _
  | mul κ κ' h h' =>
    obtain ⟨k, h0, h1⟩ := h
    obtain ⟨k', h0', h1'⟩ := h'
    exact ⟨k * k', mul_nonneg h0 h0', fun Λ _ _ x => by
      rw [map_mul]; exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (h1 Λ x) (h1' Λ x) (norm_nonneg _) h0)⟩
  | add κ κ' h h' =>
    obtain ⟨k, h0, h1⟩ := h
    obtain ⟨k', h0', h1'⟩ := h'
    exact ⟨k + k', add_nonneg h0 h0', fun Λ _ _ x => by rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (h1 Λ x) (h1' Λ x))⟩

theorem inv_bd {n : Type} [Fintype n] [DecidableEq n] {t : Matrix n n ℂ} {y : ℝ} (ht : ‖t‖ ≤ y) (hy : y ≤ 1 / 2) :
    ∃ R : Matrix n n ℂ, (1 - t) * R = 1 ∧ R * (1 - t) = 1 ∧ ‖R‖ ≤ 1 + 2 * y := by
  have h1 : ‖t‖ < 1 := by linarith
  have h2 : (Units.oneSub t h1 : Matrix n n ℂ) = 1 - t := Units.val_oneSub t h1
  have e1 : (1 - t) * (↑(Units.oneSub t h1)⁻¹ : Matrix n n ℂ) = 1 := by rw [← h2]; exact Units.mul_inv _
  have e2 : (↑(Units.oneSub t h1)⁻¹ : Matrix n n ℂ) * (1 - t) = 1 := by rw [← h2]; exact Units.inv_mul _
  refine ⟨_, e1, e2, ?_⟩
  set R := (↑(Units.oneSub t h1)⁻¹ : Matrix n n ℂ)
  have e3 : R = 1 + t * R := by rw [sub_mul, one_mul] at e1; rw [← e1, sub_add_cancel]
  have h3 : ‖R‖ ≤ 1 + y * ‖R‖ := by
    calc ‖R‖ = ‖1 + t * R‖ := by rw [← e3]
      _ ≤ ‖(1 : Matrix n n ℂ)‖ + ‖t * R‖ := norm_add_le _ _
      _ ≤ 1 + y * ‖R‖ := add_le_add one_norm ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _)))
  have hy0 : 0 ≤ y := (norm_nonneg t).trans ht
  by_contra hc
  rw [not_le] at hc
  have h4 : (1 - y) * (1 + 2 * y) ≤ (1 - y) * ‖R‖ := mul_le_mul_of_nonneg_left hc.le (by linarith)
  have h5 : (1 - y) * (1 + 2 * y) < (1 - y) * ‖R‖ := mul_lt_mul_of_pos_left hc (by linarith)
  nlinarith [mul_nonneg hy0 (sub_nonneg.2 hy)]

/-- One time step of one block, `1 - r κ`. -/
def cst (κ : FreeAlgebra ℝ (A × A)) (r : ℝ) : FreeAlgebra ℝ (A × A) := 1 - r • κ
theorem cst_herm {κ : FreeAlgebra ℝ (A × A)} (h : Herm κ) (r : ℝ) : Herm (cst κ r) := fun m _ _ c hc => by
  unfold cst
  rw [map_sub, map_one, map_smul, coe_smul', conjTranspose_sub, conjTranspose_one, conjTranspose_smul, h m c hc, RCLike.star_def, Complex.conj_ofReal]
theorem cst_ph {κ : FreeAlgebra ℝ (A × A)} {R : Matrix A A ℝ} (h : PHsym R κ) (r : ℝ) : PHsym R (cst κ r) := fun m _ _ c hc => by
  unfold cst
  rw [map_sub, map_sub, map_one, map_one, map_smul, map_smul, h m c hc]

theorem cst_Sl {J : Type} [Fintype J] {ω : J → A → ℝ} {κ : FreeAlgebra ℝ (A × A)} {k q r : ℝ}
    (hk : ∀ (Λ : Type) [Fintype Λ] [LinearOrder Λ] (x : Λ), ‖(blk (cB x) κ : Mat (Λ ×ₗ A))‖ ≤ k) (hr : 0 ≤ r) (hrk : r * k ≤ 1 / 2) (hq0 : 0 < q)
    (hq : ∀ j, ∑ α, |ω j α| ≤ q) (Λ : Type) [Fintype Λ] [LinearOrder Λ] [Nonempty Λ] : ∃ ri : Λ → Mat (Λ ×ₗ A), Sl ω (cst κ r) ri (1 + 2 * (r * k)) q := by
  have e : ∀ x : Λ, (gE (cst κ r) x : Mat (Λ ×ₗ A)) = 1 - (r : ℂ) • blk (cB x) κ := fun x => by
    unfold gE cst; rw [map_sub, map_one, map_smul, coe_smul']
  have ht : ∀ x : Λ, ‖(r : ℂ) • (blk (cB x) κ : Mat (Λ ×ₗ A))‖ ≤ r * k := fun x => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]; exact mul_le_mul_of_nonneg_left (hk Λ x) hr
  have h0 : 0 ≤ r * k := (norm_nonneg _).trans (ht (Classical.arbitrary Λ))
  choose ri r1 r2 r3 using fun x : Λ => inv_bd (ht x) hrk
  refine ⟨ri, ⟨fun x => by rw [e]; exact r1 x, fun x => by rw [e]; exact r2 x, by linarith, fun x => ?_, r3, hq0, hq⟩⟩
  rw [e]
  calc _ ≤ ‖(1 : Mat (Λ ×ₗ A))‖ + ‖(r : ℂ) • (blk (cB x) κ : Mat (Λ ×ₗ A))‖ := norm_sub_le _ _
    _ ≤ 1 + r * k := add_le_add one_norm (ht x)
    _ ≤ _ := by linarith
end step

/-! ### Counting on the torus -/
section torus
variable {d : ℕ} {L : Fin d → ℕ} [hn : ∀ μ, NeZero (L μ)]

theorem shift_iff (B C : Blk L) (μ : Fin d) : shift B μ = C ↔ B = upd C μ (C μ - 1) := by
  constructor
  · rintro rfl
    funext ν
    by_cases h : ν = μ
    · subst h; unfold shift; rw [upd_same, upd_same, add_sub_cancel_right]
    · unfold shift; rw [upd_ne _ h, upd_ne _ h]
  · rintro rfl
    funext ν
    by_cases h : ν = μ
    · subst h; unfold shift; rw [upd_same, upd_same, sub_add_cancel]
    · unfold shift; rw [upd_ne _ h, upd_ne _ h]

theorem sum_Bnd {M : Type} [AddCommMonoid M] (f : Bnd L → M) : ∑ β, f β = ∑ B : Blk L, ∑ μ, f ⟨B, μ⟩ := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun β : Bnd L => (β.1, β.2), fun p => ⟨p.1, p.2⟩, fun β => rfl, fun p => rfl⟩ _ _ fun β => rfl

/-- How often the point `x` is an end of the bond `β`. -/
def nn (β : Bnd L) (x : Blk L) : ℕ := (if β.1 = x then 1 else 0) + (if shift β.1 β.2 = x then 1 else 0)
theorem sum_nn_x (β : Bnd L) : ∑ x, nn β x = 2 := by
  unfold nn; rw [sum_add_distrib, sum_ite_eq, sum_ite_eq, if_pos (mem_univ _), if_pos (mem_univ _)]
theorem sum_nn_b (x : Blk L) : ∑ β, nn β x = 2 * d := by
  have h1 : ∑ β : Bnd L, (if β.1 = x then 1 else 0) = d := by
    rw [sum_Bnd, sum_comm]
    have : ∀ μ : Fin d, ∑ B : Blk L, (if B = x then 1 else 0) = 1 := fun μ => by rw [sum_ite_eq', if_pos (mem_univ _)]
    rw [sum_congr rfl fun μ _ => this μ]; simp
  have h2 : ∑ β : Bnd L, (if shift β.1 β.2 = x then 1 else 0) = d := by
    rw [sum_Bnd, sum_comm]
    have : ∀ μ : Fin d, ∑ B : Blk L, (if shift B μ = x then 1 else 0) = 1 := fun μ => by
      simp only [shift_iff]; rw [sum_ite_eq', if_pos (mem_univ _)]
    rw [sum_congr rfl fun μ _ => this μ]; simp
  unfold nn; rw [sum_add_distrib, h1, h2]; ring

theorem deg_T (x : Blk L) : (univ.filter fun i : Bnd L ⊕ Blk L => x ∈ sp (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) i).card ≤ 2 * d + 1 := by
  rw [card_filter, Fintype.sum_sum_type]
  refine Nat.add_le_add ?_ ?_
  · rw [← sum_nn_b x]
    refine sum_le_sum fun β _ => ?_
    show (if x ∈ ({β.1, shift β.1 β.2} : Finset (Blk L)) then 1 else 0) ≤ nn β x
    unfold nn
    split_ifs with h h1 h2 h2 <;> try omega
    exfalso
    rcases mem_insert.1 h with e | e
    · exact h1 e.symm
    · exact h2 (mem_singleton.1 e).symm
  · have : ∀ y : Blk L, (if x ∈ sp (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) (Sum.inr y) then 1 else 0) = if x = y then 1 else 0 := fun y =>
      if_congr mem_singleton rfl rfl
    rw [sum_congr rfl fun y _ => this y, sum_ite_eq, if_pos (mem_univ _)]

variable (𝒜 : Bnd L → ℝ) (h : Bnd L → ℂ)
theorem dat_norm (β : Bnd L) : ‖(dat 𝒜 h β).1‖ = 1 := by
  have h1 := exp_unit (𝒜 β / 2)
  rw [Complex.normSq_eq_norm_sq] at h1
  have h2 := norm_nonneg (Complex.exp (Complex.I * ((𝒜 β / 2 : ℝ) : ℂ)))
  show ‖Complex.exp (Complex.I * ((𝒜 β / 2 : ℝ) : ℂ))‖ = 1
  nlinarith

theorem vsum_le (x : Blk L) : ‖vsum (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) (dat 𝒜 h) x‖ ≤ ∑ β, (nn β x : ℝ) * ‖h β‖ := by
  unfold vsum
  refine (norm_sum_le _ _).trans (sum_le_sum fun β _ => ?_)
  refine (norm_sub_le _ _).trans ?_
  unfold nn
  rw [Nat.cast_add, add_mul]
  refine add_le_add ?_ ?_
  · split_ifs
    · rw [Nat.cast_one, one_mul]; exact le_refl _
    · simp
  · split_ifs
    · rw [norm_mul, norm_pow, Complex.norm_conj, dat_norm, one_pow, Nat.cast_one]; exact le_refl _
    · simp

theorem vsum_sup (hh1 : ∀ β, ‖h β‖ ≤ 1) (x : Blk L) : ‖vsum (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) (dat 𝒜 h) x‖ ≤ 2 * d := by
  refine (vsum_le 𝒜 h x).trans ?_
  calc _ ≤ ∑ β, (nn β x : ℝ) := sum_le_sum fun β _ => mul_le_of_le_one_right (Nat.cast_nonneg _) (hh1 β)
    _ = _ := by rw [← Nat.cast_sum, sum_nn_b]; push_cast; rfl

theorem vsum_sq : ∑ x, ‖vsum (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) (dat 𝒜 h) x‖ ^ 2 ≤ 4 * d * ∑ β, Complex.normSq (h β) := by
  have h1 : ∀ x, ‖vsum (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) (dat 𝒜 h) x‖ ^ 2 ≤ 2 * d * ∑ β, (nn β x : ℝ) * ‖h β‖ ^ 2 := fun x => by
    have a1 := pow_le_pow_left₀ (norm_nonneg _) (vsum_le 𝒜 h x) 2
    have a2 := sum_mul_sq_le_sq_mul_sq univ (fun β => Real.sqrt (nn β x : ℝ)) fun β => Real.sqrt (nn β x : ℝ) * ‖h β‖
    have a3 : ∀ β, Real.sqrt (nn β x : ℝ) * (Real.sqrt (nn β x : ℝ) * ‖h β‖) = (nn β x : ℝ) * ‖h β‖ := fun β => by
      rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    have a4 : ∀ β, (Real.sqrt (nn β x : ℝ) * ‖h β‖) ^ 2 = (nn β x : ℝ) * ‖h β‖ ^ 2 := fun β => by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have a5 : ∑ β, Real.sqrt (nn β x : ℝ) ^ 2 = 2 * d := by
      rw [sum_congr rfl fun β _ => Real.sq_sqrt (Nat.cast_nonneg (nn β x)), ← Nat.cast_sum, sum_nn_b]; push_cast; rfl
    simp only [a3, a4] at a2
    rw [a5] at a2
    exact a1.trans a2
  calc _ ≤ ∑ x, 2 * d * ∑ β, (nn β x : ℝ) * ‖h β‖ ^ 2 := sum_le_sum fun x _ => h1 x
    _ = 2 * d * ∑ β, (∑ x, (nn β x : ℝ)) * ‖h β‖ ^ 2 := by
        rw [← mul_sum, sum_comm]; congr 1; exact sum_congr rfl fun β _ => by rw [sum_mul]
    _ = 2 * d * ∑ β, 2 * Complex.normSq (h β) := by
        congr 1; refine sum_congr rfl fun β _ => ?_
        rw [← Nat.cast_sum, sum_nn_x, Complex.normSq_eq_norm_sq]; push_cast; rfl
    _ = _ := by rw [← mul_sum]; ring
end torus

theorem smul_one_mono {n : Type} [Fintype n] [DecidableEq n] {r r' : ℝ} (h : r' ≤ r) (H : Matrix n n ℂ) :
    (r' : ℂ) • (1 : Matrix n n ℂ) + H ≤ (r : ℂ) • (1 : Matrix n n ℂ) + H := by
  have h2 := (Matrix.PosSemidef.one (n := n) (R := ℂ)).smul (a := ((r - r' : ℝ) : ℂ)) (Complex.zero_le_real.2 (sub_nonneg.2 h))
  refine Matrix.le_iff.2 ?_
  have e2 : (r : ℂ) • (1 : Matrix n n ℂ) + H - ((r' : ℂ) • (1 : Matrix n n ℂ) + H) = ((r - r' : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    rw [Complex.ofReal_sub, sub_smul]; abel
  rwa [e2]

section main
variable {A₀ J : Type} [Fintype A₀] [LinearOrder A₀] [Fintype J] [LinearOrder J]

/-- **The evolution of the electrons through one slot** of length `ℓ` with `N` symmetric time steps `(1 - δκ/2)(1 + …)(1 - δκ/2)`, `δ = ℓ/N`, hopping `lam`,
gauge field `𝒜`, sources `h`, weight `ρ`. -/
def Wslot (κ : FreeAlgebra ℝ (A₀ × A₀)) (ω : J → A₀ → ℝ) (N : ℕ) (ℓ lam : ℝ) (ρ : Fin N × J → Fin N × J → ℝ) {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
    (𝒜 : Bnd L → ℝ) (h : Bnd L → ℂ) : Mat (Blk L ×ₗ A₀) :=
  Wop (fun _ : Fin N × J => ℓ / N * lam) (fun k l => (ℓ / N) ^ 2 * lam * ρ k l) (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) sT
    (κsl ω (cst κ (ℓ / N / 2)) N) (dat 𝒜 h)

/-- **The operator inequality (op) on the torus with `N` time steps; all constants uniform in the volume, the gauge field, the source and `N`.** -/
theorem op_torus [Nonempty A₀] (d : ℕ) {κ : FreeAlgebra ℝ (A₀ × A₀)} (hκ : Herm κ) {R : Matrix A₀ A₀ ℝ} (hR : R * Rᵀ = 1) (hph : PHsym R κ)
    {ω : J → A₀ → ℝ} (hω : ∀ j β, ∑ α, ω j α * R α β = ω j β) {ℓ ρ₀ : ℝ} (hℓ : 0 < ℓ) (hρ₀ : 0 ≤ ρ₀) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
      ∀ ρ : Fin N × J → Fin N × J → ℝ, (∀ k l, ρ l k = -ρ k l) → (∀ k l, ρ (rk k) (rk l) = ρ k l) → (∀ k l, |ρ k l| ≤ ρ₀) →
      ∀ (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] (𝒜 : Bnd L → ℝ) (h : Bnd L → ℂ), (∀ β, ‖h β‖ ≤ 1) →
      ∃ H X : Mat (Blk L ×ₗ A₀), H.IsHermitian ∧ X.IsHermitian ∧ NormedSpace.exp (-H) = Wslot κ ω N ℓ lam ρ 𝒜 0 ∧
        HasDerivAt (fun τ : ℝ => Wslot κ ω N ℓ lam ρ 𝒜 fun β => (τ : ℂ) * h β)
          (NormedSpace.exp (-((1 / 2 : ℂ) • H)) * X * NormedSpace.exp (-((1 / 2 : ℂ) • H))) 0 ∧
        X ≤ ((Real.log ‖Wslot κ ω N ℓ lam ρ (0 : Bnd L → ℝ) 0‖ + ((∑ k, ∑ l, (ℓ / N) ^ 2 * ρ k l ^ 2) / 2 + C * lam ^ 2) * ∑ β, Complex.normSq (h β) : ℝ) : ℂ)
          • (1 : Mat (Blk L ×ₗ A₀)) + H := by
  obtain ⟨k, k0, hk⟩ := blk_bdd κ
  obtain ⟨q, q0, hq⟩ : ∃ q : ℝ, 0 < q ∧ ∀ j, ∑ α, |ω j α| ≤ q := by
    have h0 : ∀ j, 0 ≤ ∑ α, |ω j α| := fun j => sum_nonneg fun α _ => abs_nonneg _
    refine ⟨∑ j, ∑ α, |ω j α| + 1, by have := sum_nonneg fun j (_ : j ∈ univ) => h0 j; linarith, fun j => ?_⟩
    have := single_le_sum (f := fun j => ∑ α, |ω j α|) (fun j _ => h0 j) (mem_univ j)
    linarith
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = 2 * d + 1 := ⟨_, rfl⟩
  obtain ⟨Bb, hBb⟩ : ∃ Bb : ℝ, Bb = Real.exp (4 * ℓ * k) := ⟨_, rfl⟩
  have Bb0 : 0 < Bb := by rw [hBb]; exact Real.exp_pos _
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℝ, m₀ = (12 * (1 + 4 * (D : ℝ)) * ((Bb * Real.exp 1) ^ 2 * 4 ^ (2 * D)))⁻¹ := ⟨_, rfl⟩
  have m0 : 0 < m₀ := by rw [hm₀]; positivity
  obtain ⟨κb, hκb⟩ : ∃ κb : ℝ, κb = q ^ 2 * (ℓ ^ 2 * (Fintype.card J : ℝ) ^ 2 * ρ₀) + 1 := ⟨_, rfl⟩
  have κb0 : 0 < κb := by rw [hκb]; positivity
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : ℝ, g₀ = 4 * q ^ 2 * (ℓ * Fintype.card J) + 1 := ⟨_, rfl⟩
  have g00 : 0 < g₀ := by rw [hg₀]; positivity
  obtain ⟨v₁, hv₁⟩ : ∃ v₁ : ℝ, v₁ = 2 * (2 * d) * κb + 1 := ⟨_, rfl⟩
  have v10 : 0 < v₁ := by rw [hv₁]; positivity
  refine ⟨min (m₀ / g₀) (m₀ / v₁), lt_min (div_pos m0 g00) (div_pos m0 v10), 2 * (4 * κb ^ 2 * (Bb * Real.exp 1 * 4 ^ D) / m₀) * (4 * d), by positivity,
    ⌈ℓ * k⌉₊ + 1, fun N hN lam l0 l1 ρ ρ1 ρ2 ρ3 L _ 𝒜 h h1 => ?_⟩
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le (Nat.succ_pos _) hN
  have hNk : ℓ * k ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hN)
  set δ := ℓ / N with hδ
  have δ0 : 0 < δ := div_pos hℓ hN0
  have δN : (N : ℝ) * δ = ℓ := by rw [hδ]; field_simp
  have δk : δ * k ≤ 1 := by rw [hδ, div_mul_eq_mul_div, div_le_one hN0]; exact hNk
  haveI : Nonempty (Blk L) := ⟨fun _ => 0⟩
  obtain ⟨ri, hs⟩ := cst_Sl (ω := ω) (κ := κ) hk (r := δ / 2) (by positivity) (by linarith) q0 hq (Blk L)
  set b := 1 + 2 * (δ / 2 * k) with hb
  have b1 : 1 ≤ b := hs.b1
  have bN : (b ^ 4) ^ N ≤ Bb := by
    have e1 : b ≤ Real.exp (δ * k) := by rw [hb]; linarith [Real.add_one_le_exp (δ * k)]
    calc (b ^ 4) ^ N = b ^ (4 * N) := (pow_mul _ _ _).symm
      _ ≤ Real.exp (δ * k) ^ (4 * N) := pow_le_pow_left₀ (by linarith) e1 _
      _ = Bb := by rw [hBb, ← Real.exp_nat_mul]; congr 1; push_cast; rw [← δN]; ring
  have bN0 : 0 ≤ (b ^ 4) ^ N := by positivity
  have hmm : m₀ ≤ mm b N D := by
    rw [hm₀]; unfold mm
    refine inv_anti₀ (by positivity) ?_
    gcongr
  have cardN : ∀ c : ℝ, ∑ _k : Fin N × J, c = N * Fintype.card J * c := fun c => by
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have lg : lam * g₀ ≤ m₀ := (le_div_iff₀ g00).1 (l1.trans (min_le_left _ _))
  have lv : lam * v₁ ≤ m₀ := (le_div_iff₀ v10).1 (l1.trans (min_le_right _ _))
  have hSm : Sm (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) sT (dat 𝒜 h) (fun _ : Fin N × J => δ * lam) (fun k l => δ ^ 2 * lam * ρ k l) b q (κb * lam) (2 * d) D := by
    refine ⟨by omega, fun x => by rw [hD]; exact deg_T x, fun β => ?_, fun β => dat_norm 𝒜 h β, ?_, mul_pos κb0 l0, ?_, vsum_sup 𝒜 h h1, ?_⟩
    · exact abs_le_one_iff_mul_self_le_one.2 (le_of_eq (sT_sq β))
    · refine le_trans ?_ (lg.trans hmm)
      rw [cardN, abs_of_nonneg (mul_nonneg δ0.le l0.le)]
      calc 4 * q ^ 2 * (N * Fintype.card J * (δ * lam)) = lam * (4 * q ^ 2 * (N * δ * Fintype.card J)) := by ring
        _ ≤ lam * g₀ := by rw [δN, hg₀]; exact mul_le_mul_of_nonneg_left (by linarith) l0.le
    · have e1 : ∑ k, ∑ l, |δ ^ 2 * lam * ρ k l| ≤ ℓ ^ 2 * (Fintype.card J : ℝ) ^ 2 * ρ₀ * lam := by
        calc _ ≤ ∑ _k : Fin N × J, ∑ _l : Fin N × J, δ ^ 2 * lam * ρ₀ := sum_le_sum fun k _ => sum_le_sum fun l _ => by
              rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left (ρ3 k l) (by positivity)
          _ = (N * δ) ^ 2 * (Fintype.card J : ℝ) ^ 2 * ρ₀ * lam := by rw [cardN, cardN]; ring
          _ = _ := by rw [δN]
      calc _ ≤ q ^ 2 * (ℓ ^ 2 * (Fintype.card J : ℝ) ^ 2 * ρ₀ * lam) := mul_le_mul_of_nonneg_left e1 (by positivity)
        _ = (q ^ 2 * (ℓ ^ 2 * (Fintype.card J : ℝ) ^ 2 * ρ₀)) * lam := by ring
        _ ≤ κb * lam := by rw [hκb]; exact mul_le_mul_of_nonneg_right (by linarith) l0.le
    · refine le_trans ?_ (lv.trans hmm)
      calc 2 * (2 * d) * (κb * lam) = lam * (2 * (2 * d) * κb) := by ring
        _ ≤ lam * v₁ := by rw [hv₁]; exact mul_le_mul_of_nonneg_left (by linarith) l0.le
  obtain ⟨H, X, o1, o2, o3, o4, o5⟩ := op_slot hs hSm (cst_herm hκ _) hR (cst_ph hph _) hω (fun _ => mul_pos δ0 l0) (fun _ => rfl)
    (fun k l => by rw [ρ1]; ring) (fun k l => by rw [ρ2]) (fun k : Σ μ : Fin d, ZMod (2 * L μ) => cutT k.1 k.2) cutT_cov
  have d0 : dt (dat 𝒜 h) 0 = dat 𝒜 0 := funext fun β => by unfold dt dat; simp
  have d1 : ∀ τ : ℝ, dt (dat 𝒜 h) τ = dat 𝒜 fun β => (τ : ℂ) * h β := fun τ => rfl
  have d2 : (fun _ : Bnd L => ((1 : ℂ), (0 : ℂ))) = dat 0 0 := by funext β; simp [dat]
  rw [d0] at o3
  simp only [d1] at o4
  rw [d2, Om_scaled δ0 l0] at o5
  refine ⟨H, X, o1, o2, o3, o4, o5.trans (smul_one_mono ?_ H)⟩
  have hv := vsum_sq 𝒜 h
  have hCC : CC b (κb * lam) N D ≤ 4 * κb ^ 2 * (Bb * Real.exp 1 * 4 ^ D) / m₀ * lam ^ 2 := by
    unfold CC
    calc 4 * (κb * lam) ^ 2 * ((b ^ 4) ^ N * Real.exp 1 * 4 ^ D) / mm b N D ≤ 4 * (κb * lam) ^ 2 * (Bb * Real.exp 1 * 4 ^ D) / m₀ := by gcongr
      _ = _ := by ring
  have hCC0 : 0 ≤ CC b (κb * lam) N D := by have := mm_pos b1 N D; unfold CC; positivity
  have e3 : CC b (κb * lam) N D * ∑ x, ‖vsum (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) (dat 𝒜 h) x‖ ^ 2
      ≤ 4 * κb ^ 2 * (Bb * Real.exp 1 * 4 ^ D) / m₀ * lam ^ 2 * (4 * d * ∑ β, Complex.normSq (h β)) :=
    mul_le_mul hCC hv (sum_nonneg fun x _ => by positivity) (hCC0.trans hCC)
  have e4 : ∑ β, Complex.normSq (dat 𝒜 h β).2 = ∑ β, Complex.normSq (h β) := rfl
  rw [e4]
  have e5 : ∀ a b c n : ℝ, (a + 2 * b * (4 * d) * c) * n = a * n + 2 * (b * c * (4 * d * n)) := fun a b c n => by ring
  show Real.log ‖Wslot κ ω N ℓ lam ρ (0 : Bnd L → ℝ) 0‖ + _ + _ ≤ _
  rw [e5]
  linarith
end main
end EF
