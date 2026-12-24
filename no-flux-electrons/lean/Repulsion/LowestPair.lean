/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pairs.Mirror
import BlockTwo.Coupling

/-!
# Two states of least energy from ONE inequality
`exists_pair`: `K` = real Hermitian matrix of a block that keeps the number of electrons and has a mirror symmetry; `v₁`, `v₂` = real trial vectors with `n₀`, `n₀ + 2` electrons, `n₀ + (n₀ + 2)` = number of modes.
If `K + C (|v₁⟩⟨v₁| + |v₂⟩⟨v₂|) ≥ μ` and `⟨v₁, K v₁⟩ < μ ⟨v₁, v₁⟩`, then `K` has exactly two states below `μ`, with the same energy `E₀`, one with `n₀` and one with `n₀ + 2` electrons.
The certificates need only the inequality, with rough trial vectors; the states themselves are never computed.
-/

open Matrix Finset GD EF
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace RB

section gen
variable {A : Type} [Fintype A] [LinearOrder A]

/-- The part of `ψ` with `m` electrons. -/
def cut (m : ℕ) (ψ : Finset A → ℂ) : Finset A → ℂ := fun S => if S.card = m then ψ S else 0
theorem cut_num (m : ℕ) (ψ : Finset A → ℂ) (S : Finset A) (h : cut m ψ S ≠ 0) : S.card = m := by
  by_contra e; exact h (by unfold cut; rw [if_neg e])
theorem ent_zero {K : Mat A} (h : Num 0 K) {S T : Finset A} (hST : S.card ≠ T.card) : K S T = 0 := by
  have h1 := congrFun (congrFun h S) T
  unfold Nd at h1
  rw [Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, Complex.ofReal_zero, zero_smul, add_zero] at h1
  have h2 : ((S.card : ℂ) - T.card) * K S T = 0 := by linear_combination h1
  exact (mul_eq_zero.1 h2).resolve_left fun e => hST (by have := sub_eq_zero.1 e; exact_mod_cast this)
theorem cut_eig {K : Mat A} (h : Num 0 K) {ψ : Finset A → ℂ} {E : ℂ} (he : K *ᵥ ψ = E • ψ) (m : ℕ) : K *ᵥ cut m ψ = E • cut m ψ := by
  funext S
  by_cases hS : S.card = m
  · have h1 : (K *ᵥ cut m ψ) S = (K *ᵥ ψ) S := by
      simp only [mulVec, dotProduct]; refine sum_congr rfl fun T _ => ?_
      by_cases hT : T.card = m
      · unfold cut; rw [if_pos hT]
      · rw [ent_zero h (fun e => hT (e ▸ hS)), zero_mul, zero_mul]
    rw [h1, he]; simp [cut, hS]
  · have h1 : (K *ᵥ cut m ψ) S = 0 := by
      simp only [mulVec, dotProduct]; refine sum_eq_zero fun T _ => ?_
      by_cases hT : T.card = m
      · rw [ent_zero h (fun e => hS (e.trans hT)), zero_mul]
      · unfold cut; rw [if_neg hT, mul_zero]
    rw [h1]; simp [cut, hS]

def rePart (ψ : Finset A → ℂ) : Finset A → ℂ := fun S => ((ψ S).re : ℂ)
theorem re_eig {K : Mat A} (hR : Rl K) {ψ : Finset A → ℂ} {E : ℝ} (he : K *ᵥ ψ = (E : ℂ) • ψ) : K *ᵥ rePart ψ = (E : ℂ) • rePart ψ := by
  have hX : ∀ S T, K S T = ((K S T).re : ℂ) := fun S T => (Complex.conj_eq_iff_re.1 (congrFun (congrFun hR T) S)).symm
  funext S
  have h1 := congrArg Complex.re (congrFun he S)
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul] at h1 ⊢
  have h2 : ∀ T, K S T * rePart ψ T = (((K S T * ψ T).re : ℝ) : ℂ) := fun T => by
    rw [hX S T, Complex.re_ofReal_mul]; unfold rePart; push_cast; rfl
  rw [sum_congr rfl fun T _ => h2 T, ← Complex.ofReal_sum, h1]; unfold rePart; push_cast; rfl
theorem dot_real {v w : Finset A → ℂ} (hv : ∀ S, conj (v S) = v S) (hw : ∀ S, conj (w S) = w S) : ((star v ⬝ᵥ w).re : ℂ) = star v ⬝ᵥ w := by
  refine Complex.conj_eq_iff_re.1 ?_
  simp only [dotProduct, map_sum, map_mul, Pi.star_apply, RCLike.star_def, Complex.conj_conj, hv, hw]
theorem self_pos {v : Finset A → ℂ} (hv : v ≠ 0) : ∃ N : ℝ, 0 < N ∧ star v ⬝ᵥ v = (N : ℂ) := by
  have h1 : 0 < star v ⬝ᵥ v := (dotProduct_star_self_pos_iff).2 hv
  have h2 := Complex.lt_def.1 h1
  exact ⟨(star v ⬝ᵥ v).re, h2.1, Complex.ext rfl (by rw [← h2.2]; simp)⟩
/-- A real unit eigenvector from any eigenvector with `m` electrons. -/
theorem real_unit {K : Mat A} (hR : Rl K) {ψ : Finset A → ℂ} {E : ℝ} (he : K *ᵥ ψ = (E : ℂ) • ψ) (h0 : ψ ≠ 0) {m : ℕ} (hm : ∀ S, ψ S ≠ 0 → S.card = m) :
    ∃ f : Finset A → ℂ, (∀ S, conj (f S) = f S) ∧ (∀ S, f S ≠ 0 → S.card = m) ∧ star f ⬝ᵥ f = 1 ∧ K *ᵥ f = (E : ℂ) • f := by
  obtain ⟨φ, h1, h2, h3, h4⟩ : ∃ φ : Finset A → ℂ, (∀ S, conj (φ S) = φ S) ∧ (∀ S, φ S ≠ 0 → S.card = m) ∧ φ ≠ 0 ∧ K *ᵥ φ = (E : ℂ) • φ := by
    by_cases hr : rePart ψ = 0
    · have hi : K *ᵥ ((-Complex.I) • ψ) = (E : ℂ) • ((-Complex.I) • ψ) := by rw [mulVec_smul, he, smul_comm]
      refine ⟨rePart ((-Complex.I) • ψ), fun S => Complex.conj_ofReal _, fun S hS => hm S fun e => hS (by simp [rePart, e]), fun e => h0 ?_, re_eig hR hi⟩
      funext S
      have e1 := congrFun hr S; have e2 := congrFun e S
      simp only [rePart, Pi.zero_apply, Complex.ofReal_eq_zero, Pi.smul_apply, smul_eq_mul, neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, neg_neg] at e1 e2
      exact Complex.ext e1 e2
    · exact ⟨rePart ψ, fun S => Complex.conj_ofReal _, fun S hS => hm S fun e => hS (by simp [rePart, e]), hr, re_eig hR he⟩
  obtain ⟨N, hN, h5⟩ := self_pos h3
  refine ⟨(((√N)⁻¹ : ℝ) : ℂ) • φ, fun S => ?_, fun S hS => h2 S fun e => hS (by simp [e]), ?_, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, map_mul, h1, Complex.conj_ofReal]
  · rw [star_smul, smul_dotProduct, dotProduct_smul, h5, smul_eq_mul, smul_eq_mul, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
    congr 1
    have := Real.mul_self_sqrt hN.le
    have hs : √N ≠ 0 := (Real.sqrt_pos.2 hN).ne'
    field_simp; nlinarith
  · rw [mulVec_smul, h4, smul_comm]

/-! ### The mirror symmetry -/
def hl (R : Matrix A A ℝ) (α : A) : Mat A := ∑ β, (R α β : ℂ) • (a β)ᴴ
theorem hl_P (R : Matrix A A ℝ) (α β : A) : (hl R α * P)ᴴ * (hl R β * P) = (hl R α)ᴴ * hl R β := by
  have o : ∀ α, Oz (hl R α) := fun α => Oz.sum _ fun β => (Od_a β).H.smul _
  have h1 : Ez ((hl R α)ᴴ * hl R β) := (o α).H.mul (o β)
  rw [conjTranspose_mul, P_H]
  calc _ = P * ((hl R α)ᴴ * hl R β) * P := by simp only [mul_assoc]
    _ = _ := h1
/-- The mirror symmetry is a unitary matrix that commutes with the block and maps `m` electrons to `|A| - m`. -/
theorem exists_mirror {R : Matrix A A ℝ} (hR : R * Rᵀ = 1) {κ : FreeAlgebra ℝ (A × A)} (hκ : PHsym R κ) : ∃ V : Mat A, Vᴴ * V = 1 ∧ V * kk κ = kk κ * V ∧
    ∀ (f : Finset A → ℂ) (m : ℕ), (∀ S, f S ≠ 0 → S.card = m) → ∀ S, (V *ᵥ f) S ≠ 0 → S.card + m = Fintype.card A := by
  obtain ⟨V, h1, h2, h3⟩ := exists_ph hR
  have h4 : ∀ α, V * a α * Vᴴ = hl R α * P := fun α => by rw [h3 α, mul_assoc _ V Vᴴ, h2, mul_one]; rfl
  have h5 : ∀ α, V * (a α)ᴴ * Vᴴ = (hl R α * P)ᴴ := fun α => by
    rw [← h4 α, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
  have h6 : ∀ X Y : Mat A, V * (X * Y) * Vᴴ = (V * X * Vᴴ) * (V * Y * Vᴴ) := fun X Y => by
    calc _ = V * X * 1 * Y * Vᴴ := by simp only [mul_one, mul_assoc]
      _ = _ := by rw [← h1]; simp only [mul_assoc]
  have h7 : ∀ κ' : FreeAlgebra ℝ (A × A), V * blk a κ' * Vᴴ = blk (hl R) κ' := fun κ' => by
    induction κ' using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, h2]
    | grade1 p =>
      unfold blk; rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, h6, h5, h4, hl_P]
    | mul X Y hX hY => rw [map_mul, map_mul, h6, hX, hY]
    | add X Y hX hY => rw [map_add, map_add, mul_add, add_mul, hX, hY]
  refine ⟨V, h1, ?_, ?_⟩
  · have h8 := h7 κ
    rw [show blk (hl R) κ = kk κ from hκ _ _ car_a] at h8
    calc V * kk κ = V * blk a κ * Vᴴ * V := by rw [mul_assoc _ Vᴴ V, h1, mul_one]; rfl
      _ = _ := by rw [h8]
  have hN : V * Nd * Vᴴ = (Fintype.card A : ℂ) • 1 - Nd := by
    have e2 : ∀ α, V * ((a α)ᴴ * a α) * Vᴴ = (hl R α)ᴴ * hl R α := fun α => by
      rw [← hl_P, ← h4 α, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      calc _ = V * (a α)ᴴ * 1 * a α * Vᴴ := by simp only [mul_one, mul_assoc]
        _ = _ := by rw [← h1]; simp only [mul_assoc]
    have hRR : Rᵀ * R = 1 := mul_eq_one_comm.1 hR
    have e3 : ∑ α, (hl R α)ᴴ * hl R α = ∑ β, a β * (a β)ᴴ := by
      unfold hl
      simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_conjTranspose, RCLike.star_def, Complex.conj_ofReal, sum_mul_sum, smul_mul_smul_comm]
      rw [sum_comm]
      refine sum_congr rfl fun β _ => ?_
      rw [sum_comm, sum_eq_single β]
      · rw [← sum_smul]
        have := congrFun (congrFun hRR β) β
        rw [mul_apply, one_apply_eq] at this
        have h' : ∑ α, ((R α β : ℂ) * (R α β : ℂ)) = 1 := by rw [← Complex.ofReal_one, ← this]; push_cast <;> rfl
        rw [h', one_smul]
      · intro γ _ hγ
        rw [← sum_smul]
        have := congrFun (congrFun hRR β) γ
        rw [mul_apply, one_apply_ne (Ne.symm hγ)] at this
        have h' : ∑ α, ((R α β : ℂ) * (R α γ : ℂ)) = 0 := by rw [← Complex.ofReal_zero, ← this]; push_cast <;> rfl
        rw [h', zero_smul]
      · intro h; exact absurd (mem_univ _) h
    calc V * Nd * Vᴴ = ∑ α, V * ((a α)ᴴ * a α) * Vᴴ := by rw [Nd_sum, mul_sum, sum_mul]
      _ = ∑ β, a β * (a β)ᴴ := by rw [sum_congr rfl fun α _ => e2 α, e3]
      _ = ∑ β : A, (1 - (a β)ᴴ * a β) := sum_congr rfl fun β _ => by rw [a_aH, if_pos rfl]
      _ = _ := by rw [sum_sub_distrib, ← Nd_sum, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  intro f m hf S hS
  have hNV : Nd * V = V * ((Fintype.card A : ℂ) • 1 - Nd) := by
    have h6 : V * Nd = ((Fintype.card A : ℂ) • 1 - Nd) * V := by rw [← hN, mul_assoc _ Vᴴ V, h1, mul_one]
    rw [mul_sub, h6, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]; abel
  have num : Nd *ᵥ (V *ᵥ f) = ((Fintype.card A : ℂ) - m) • (V *ᵥ f) := by
    rw [mulVec_mulVec, hNV, ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec, Nd_vec hf, ← sub_smul, mulVec_smul]
  have h9 := congrFun num S
  unfold Nd at h9; rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h9
  have h10 := mul_right_cancel₀ hS h9
  have h11 : ((S.card + m : ℕ) : ℂ) = (Fintype.card A : ℂ) := by push_cast; rw [h10]; ring
  exact_mod_cast h11
theorem V_unit {V : Mat A} (h1 : Vᴴ * V = 1) (f : Finset A → ℂ) : star (V *ᵥ f) ⬝ᵥ (V *ᵥ f) = star f ⬝ᵥ f := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, h1, vecMul_one]

theorem num_ne {v f : Finset A → ℂ} {m k : ℕ} (hv : ∀ S, v S ≠ 0 → S.card = m) (hf : ∀ S, f S ≠ 0 → S.card = k) (h : m ≠ k) : star v ⬝ᵥ f = 0 := by
  have := num_zero (Num.one (I := A)) hv hf (by push_cast; rw [add_zero]; exact_mod_cast h); rwa [one_mulVec] at this

/-- **The two states of least energy.** -/
theorem exists_pair [Nonempty A] {R : Matrix A A ℝ} (hR : R * Rᵀ = 1) {κ : FreeAlgebra ℝ (A × A)} (hκ : PHsym R κ) (hH : Herm κ) {n₀ : ℕ} (hn : n₀ + (n₀ + 2) = Fintype.card A)
    {v₁ v₂ : Finset A → ℂ} (r₁ : ∀ S, conj (v₁ S) = v₁ S) (r₂ : ∀ S, conj (v₂ S) = v₂ S) (hv₁ : ∀ S, v₁ S ≠ 0 → S.card = n₀) (hv₂ : ∀ S, v₂ S ≠ 0 → S.card = n₀ + 2) {C μ : ℝ}
    (hM : ∀ ψ : Finset A → ℂ, μ * (star ψ ⬝ᵥ ψ).re ≤ (star ψ ⬝ᵥ (kk κ *ᵥ ψ)).re + C * (Complex.normSq (star v₁ ⬝ᵥ ψ) + Complex.normSq (star v₂ ⬝ᵥ ψ)))
    {w : Finset A → ℂ} (hE : (star w ⬝ᵥ (kk κ *ᵥ w)).re < μ * (star w ⬝ᵥ w).re) :
    ∃ (E₀ : ℝ) (f₁ f₂ : Finset A → ℂ), E₀ < μ ∧ (∀ w : Finset A → ℂ, E₀ * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (kk κ *ᵥ w)).re) ∧ (∀ S, conj (f₁ S) = f₁ S) ∧ (∀ S, conj (f₂ S) = f₂ S) ∧ (∀ S, f₁ S ≠ 0 → S.card = n₀) ∧ (∀ S, f₂ S ≠ 0 → S.card = n₀ + 2) ∧
      star f₁ ⬝ᵥ f₁ = 1 ∧ star f₂ ⬝ᵥ f₂ = 1 ∧ kk κ *ᵥ f₁ = (E₀ : ℂ) • f₁ ∧ kk κ *ᵥ f₂ = (E₀ : ℂ) • f₂ ∧ 0 < (star v₁ ⬝ᵥ f₁).re ∧ 0 < (star v₂ ⬝ᵥ f₂).re ∧
      ∀ χ : Finset A → ℂ, star f₁ ⬝ᵥ χ = 0 → star f₂ ⬝ᵥ χ = 0 → μ * (star χ ⬝ᵥ χ).re ≤ (star χ ⬝ᵥ (kk κ *ᵥ χ)).re := by
  have hK : (kk κ : Mat A)ᴴ = kk κ := hH _ _ car_a
  have hN : Num 0 (kk κ : Mat A) := Num_blk κ
  have hRl : Rl (kk κ : Mat A) := Rl_blk κ
  obtain ⟨E₀, ⟨ψ, hψ, hψE⟩, hpos⟩ := XYT.exists_lowest (K := (kk κ : Mat A)) hK
  have ray : ∀ w : Finset A → ℂ, E₀ * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (kk κ *ᵥ w)).re := fun w => by
    have := (Complex.le_def.1 (hpos.dotProduct_mulVec_nonneg w)).1
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, Complex.zero_re] at this; linarith
  have v0 : w ≠ 0 := fun h => by rw [h] at hE; simp at hE
  obtain ⟨N₁, hN₁, eN₁⟩ := self_pos v0
  have lt : E₀ < μ := by
    have ray := ray w
    rw [eN₁, Complex.ofReal_re] at hE ray; exact lt_of_mul_lt_mul_right (ray.trans_lt hE) hN₁.le
  -- an eigenvector below `μ` is not orthogonal to both trial vectors
  have key : ∀ f : Finset A → ℂ, f ≠ 0 → kk κ *ᵥ f = (E₀ : ℂ) • f → star v₁ ⬝ᵥ f = 0 → star v₂ ⬝ᵥ f = 0 → False := fun f f0 hf h1 h2 => by
    have h3 := hM f
    obtain ⟨N, hN', eN⟩ := self_pos f0
    rw [h1, h2, hf, dotProduct_smul, smul_eq_mul, eN, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re, map_zero, add_zero, mul_zero, add_zero] at h3
    nlinarith
  obtain ⟨V, V1, V2, V3⟩ := exists_mirror hR hκ
  have hV : ∀ f : Finset A → ℂ, kk κ *ᵥ f = (E₀ : ℂ) • f → kk κ *ᵥ (V *ᵥ f) = (E₀ : ℂ) • (V *ᵥ f) := fun f hf => by
    rw [mulVec_mulVec, ← V2, ← mulVec_mulVec, hf, mulVec_smul]
  have hV0 : ∀ f : Finset A → ℂ, f ≠ 0 → V *ᵥ f ≠ 0 := fun f f0 e => by
    have := V_unit V1 f; rw [e] at this; obtain ⟨N, hN', eN⟩ := self_pos f0
    rw [eN, star_zero, zero_dotProduct] at this; exact hN'.ne' (by exact_mod_cast this.symm)
  -- an eigenvector with `n₀` electrons
  obtain ⟨φ, φ0, φE, φn⟩ : ∃ φ : Finset A → ℂ, φ ≠ 0 ∧ kk κ *ᵥ φ = (E₀ : ℂ) • φ ∧ ∀ S, φ S ≠ 0 → S.card = n₀ := by
    obtain ⟨S, hS⟩ : ∃ S, ψ S ≠ 0 := by by_contra h; push Not at h; exact hψ (funext h)
    have c0 : cut S.card ψ ≠ 0 := fun e => hS (by have := congrFun e S; simpa [cut] using this)
    have cE := cut_eig hN hψE S.card
    by_cases h1 : S.card = n₀
    · exact ⟨_, c0, cE, fun T hT => (cut_num _ _ T hT).trans h1⟩
    by_cases h2 : S.card = n₀ + 2
    · refine ⟨V *ᵥ cut S.card ψ, hV0 _ c0, hV _ cE, fun T hT => ?_⟩
      have := V3 _ _ (cut_num S.card ψ) T hT; omega
    · exact (key _ c0 cE (num_ne hv₁ (cut_num _ _) (Ne.symm h1)) (num_ne hv₂ (cut_num _ _) (Ne.symm h2))).elim
  obtain ⟨f₁, a1, a2, a3, a4⟩ := real_unit hRl φE φ0 φn
  obtain ⟨f₂, b1, b2, b3, b4⟩ := real_unit hRl (hV _ φE) (hV0 _ φ0) (m := n₀ + 2) fun T hT => by have := V3 _ _ φn T hT; omega
  have ne0 : ∀ {f : Finset A → ℂ}, star f ⬝ᵥ f = 1 → f ≠ 0 := fun h e => by rw [e] at h; simp at h
  -- signs
  have sg : ∀ (v f : Finset A → ℂ) (m : ℕ), (∀ S, conj (v S) = v S) → (∀ S, conj (f S) = f S) → (∀ S, f S ≠ 0 → S.card = m) → star f ⬝ᵥ f = 1 → kk κ *ᵥ f = (E₀ : ℂ) • f → star v ⬝ᵥ f ≠ 0 →
      ∃ g : Finset A → ℂ, (∀ S, conj (g S) = g S) ∧ (∀ S, g S ≠ 0 → S.card = m) ∧ star g ⬝ᵥ g = 1 ∧ kk κ *ᵥ g = (E₀ : ℂ) • g ∧ 0 < (star v ⬝ᵥ g).re := fun v f m rv h1 h2 h3 h4 h5 => by
    have h6 := dot_real rv h1
    have h7 : (star v ⬝ᵥ f).re ≠ 0 := fun e => h5 (by rw [← h6, e, Complex.ofReal_zero])
    rcases lt_or_gt_of_ne h7 with h | h
    · exact ⟨-f, fun S => by rw [Pi.neg_apply, map_neg, h1], fun S hS => h2 S fun e => hS (by simp [e]), by rw [star_neg, neg_dotProduct, dotProduct_neg, neg_neg, h3], by rw [mulVec_neg, h4, smul_neg],
        by rw [dotProduct_neg, Complex.neg_re]; linarith⟩
    · exact ⟨f, h1, h2, h3, h4, h⟩
  obtain ⟨g₁, a1, a2, a3, a4, a5⟩ := sg v₁ f₁ _ r₁ a1 a2 a3 a4 fun e => key f₁ (ne0 a3) a4 e (num_ne hv₂ a2 (by omega))
  obtain ⟨g₂, b1, b2, b3, b4, b5⟩ := sg v₂ f₂ _ r₂ b1 b2 b3 b4 fun e => key f₂ (ne0 b3) b4 (num_ne hv₁ b2 (by omega)) e
  refine ⟨E₀, g₁, g₂, lt, ray, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, fun χ c1 c2 => ?_⟩
  -- three states and two conditions
  have d1 : star v₁ ⬝ᵥ g₂ = 0 := num_ne hv₁ b2 (by omega)
  have d2 : star v₂ ⬝ᵥ g₁ = 0 := num_ne hv₂ a2 (by omega)
  have d3 : star g₁ ⬝ᵥ g₂ = 0 := num_ne a2 b2 (by omega)
  have d4 : star g₂ ⬝ᵥ g₁ = 0 := num_ne b2 a2 (by omega)
  have w1 : star v₁ ⬝ᵥ g₁ ≠ 0 := fun e => by rw [e] at a5; simp at a5
  have w2 : star v₂ ⬝ᵥ g₂ ≠ 0 := fun e => by rw [e] at b5; simp at b5
  obtain ⟨x, hx⟩ : ∃ x : ℂ, x = -(star v₁ ⬝ᵥ χ) / (star v₁ ⬝ᵥ g₁) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℂ, y = -(star v₂ ⬝ᵥ χ) / (star v₂ ⬝ᵥ g₂) := ⟨_, rfl⟩
  have hx' : star v₁ ⬝ᵥ χ + x * (star v₁ ⬝ᵥ g₁) = 0 := by rw [hx]; field_simp; ring
  have hy' : star v₂ ⬝ᵥ χ + y * (star v₂ ⬝ᵥ g₂) = 0 := by rw [hy]; field_simp; ring
  have c1' : star χ ⬝ᵥ g₁ = 0 := by rw [star_dotProduct, c1, star_zero]
  have c2' : star χ ⬝ᵥ g₂ = 0 := by rw [star_dotProduct, c2, star_zero]
  have h1 := hM (χ + x • g₁ + y • g₂)
  have o1 : star v₁ ⬝ᵥ (χ + x • g₁ + y • g₂) = 0 := by simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, d1, mul_zero, add_zero]; exact hx'
  have o2 : star v₂ ⬝ᵥ (χ + x • g₁ + y • g₂) = 0 := by simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, d2, mul_zero, add_zero]; exact hy'
  have e1 : star (χ + x • g₁ + y • g₂) ⬝ᵥ (χ + x • g₁ + y • g₂) = star χ ⬝ᵥ χ + ((Complex.normSq x + Complex.normSq y : ℝ) : ℂ) := by
    simp only [star_add, star_smul, add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, c1, c2, c1', c2', d3, d4, a3, b3, RCLike.star_def, mul_zero, add_zero, zero_add, mul_one]
    push_cast; rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]; ring
  have k1 : star g₁ ⬝ᵥ (kk κ *ᵥ χ) = 0 := by rw [dot_H, hK, a4, star_smul, smul_dotProduct, c1, smul_zero]
  have k2 : star g₂ ⬝ᵥ (kk κ *ᵥ χ) = 0 := by rw [dot_H, hK, b4, star_smul, smul_dotProduct, c2, smul_zero]
  have e2 : star (χ + x • g₁ + y • g₂) ⬝ᵥ (kk κ *ᵥ (χ + x • g₁ + y • g₂)) = star χ ⬝ᵥ (kk κ *ᵥ χ) + ((E₀ * (Complex.normSq x + Complex.normSq y) : ℝ) : ℂ) := by
    simp only [mulVec_add, mulVec_smul, a4, b4, star_add, star_smul, add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, k1, k2, c1', c2', d3, d4, a3, b3, RCLike.star_def, mul_zero, add_zero, zero_add, mul_one]
    push_cast; rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]; ring
  rw [o1, o2, e1, e2, map_zero, add_zero, mul_zero, add_zero, Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re] at h1
  have h2 : 0 ≤ Complex.normSq x + Complex.normSq y := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  nlinarith
/-- The same with the signs chosen by two better trial vectors `w₁`, `w₂`, and the property of a pair of states used later. -/
theorem exists_pair_sign [Nonempty A] {R : Matrix A A ℝ} (hR : R * Rᵀ = 1) {κ : FreeAlgebra ℝ (A × A)} (hκ : PHsym R κ) (hH : Herm κ) {n₀ : ℕ} (hn : n₀ + (n₀ + 2) = Fintype.card A)
    {v₁ v₂ : Finset A → ℂ} (r₁ : ∀ S, conj (v₁ S) = v₁ S) (r₂ : ∀ S, conj (v₂ S) = v₂ S) (hv₁ : ∀ S, v₁ S ≠ 0 → S.card = n₀) (hv₂ : ∀ S, v₂ S ≠ 0 → S.card = n₀ + 2) {C μ : ℝ}
    (hM : ∀ ψ : Finset A → ℂ, μ * (star ψ ⬝ᵥ ψ).re ≤ (star ψ ⬝ᵥ (kk κ *ᵥ ψ)).re + C * (Complex.normSq (star v₁ ⬝ᵥ ψ) + Complex.normSq (star v₂ ⬝ᵥ ψ)))
    {w₁ w₂ : Finset A → ℂ} (t₁ : ∀ S, conj (w₁ S) = w₁ S) (t₂ : ∀ S, conj (w₂ S) = w₂ S) (hw₁ : ∀ S, w₁ S ≠ 0 → S.card = n₀) (hw₂ : ∀ S, w₂ S ≠ 0 → S.card = n₀ + 2)
    (hE₁ : (star w₁ ⬝ᵥ (kk κ *ᵥ w₁)).re < μ * (star w₁ ⬝ᵥ w₁).re) (hE₂ : (star w₂ ⬝ᵥ (kk κ *ᵥ w₂)).re < μ * (star w₂ ⬝ᵥ w₂).re) :
    ∃ (E₀ : ℝ) (f₁ f₂ : Finset A → ℂ), E₀ < μ ∧ (∀ w : Finset A → ℂ, E₀ * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (kk κ *ᵥ w)).re) ∧ (∀ S, conj (f₁ S) = f₁ S) ∧ (∀ S, conj (f₂ S) = f₂ S) ∧ (∀ S, f₁ S ≠ 0 → S.card = n₀) ∧ (∀ S, f₂ S ≠ 0 → S.card = n₀ + 2) ∧
      star f₁ ⬝ᵥ f₁ = 1 ∧ star f₂ ⬝ᵥ f₂ = 1 ∧ kk κ *ᵥ f₁ = (E₀ : ℂ) • f₁ ∧ kk κ *ᵥ f₂ = (E₀ : ℂ) • f₂ ∧ 0 < (star f₁ ⬝ᵥ w₁).re ∧ 0 < (star f₂ ⬝ᵥ w₂).re ∧
      ∀ χ : Finset A → ℂ, star f₁ ⬝ᵥ χ = 0 → star f₂ ⬝ᵥ χ = 0 → μ * (star χ ⬝ᵥ χ).re ≤ (star χ ⬝ᵥ (kk κ *ᵥ χ)).re := by
  obtain ⟨E₀, f₁, f₂, lt, ray, a1, b1, a2, b2, a3, b3, a4, b4, -, -, gap⟩ := exists_pair hR hκ hH hn r₁ r₂ hv₁ hv₂ hM hE₁
  have n1 : star f₁ ⬝ᵥ w₁ ≠ 0 := fun e => absurd (gap w₁ e (num_ne b2 hw₁ (by omega))) (not_le.2 hE₁)
  have n2 : star f₂ ⬝ᵥ w₂ ≠ 0 := fun e => absurd (gap w₂ (num_ne a2 hw₂ (by omega)) e) (not_le.2 hE₂)
  have sg : ∀ (f w : Finset A → ℂ), (∀ S, conj (f S) = f S) → (∀ S, conj (w S) = w S) → star f ⬝ᵥ w ≠ 0 → ∃ s : ℝ, s * s = 1 ∧ 0 < (star ((s : ℂ) • f) ⬝ᵥ w).re := fun f w h1 h2 h => by
    have h6 := dot_real h1 h2
    have h7 : (star f ⬝ᵥ w).re ≠ 0 := fun e => h (by rw [← h6, e, Complex.ofReal_zero])
    rcases lt_or_gt_of_ne h7 with h | h
    · exact ⟨-1, by norm_num, by rw [star_smul, smul_dotProduct, RCLike.star_def, Complex.conj_ofReal, smul_eq_mul, Complex.re_ofReal_mul]; linarith⟩
    · exact ⟨1, by norm_num, by rw [star_smul, smul_dotProduct, RCLike.star_def, Complex.conj_ofReal, smul_eq_mul, Complex.re_ofReal_mul]; linarith⟩
  obtain ⟨s, s1, s2⟩ := sg _ _ a1 t₁ n1
  obtain ⟨t, u1, u2⟩ := sg _ _ b1 t₂ n2
  have sc : ∀ {s : ℝ}, s * s = 1 → (s : ℂ) * s = 1 := fun h => by exact_mod_cast h
  have un : ∀ {s : ℝ} {f : Finset A → ℂ}, s * s = 1 → star f ⬝ᵥ f = 1 → star ((s : ℂ) • f) ⬝ᵥ ((s : ℂ) • f) = 1 := fun h h' => by
    rw [star_smul, smul_dotProduct, dotProduct_smul, h', RCLike.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, mul_one, sc h]
  have or : ∀ {s : ℝ} {f χ : Finset A → ℂ}, s * s = 1 → star ((s : ℂ) • f) ⬝ᵥ χ = 0 → star f ⬝ᵥ χ = 0 := fun {s f χ} h h' => by
    rw [star_smul, smul_dotProduct, RCLike.star_def, Complex.conj_ofReal, smul_eq_mul] at h'
    exact (mul_eq_zero.1 h').resolve_left fun e => by have := sc h; rw [e, zero_mul] at this; exact zero_ne_one this
  exact ⟨E₀, (s : ℂ) • f₁, (t : ℂ) • f₂, lt, ray, fun S => by rw [Pi.smul_apply, smul_eq_mul, map_mul, a1, Complex.conj_ofReal], fun S => by rw [Pi.smul_apply, smul_eq_mul, map_mul, b1, Complex.conj_ofReal],
    fun S hS => a2 S fun e => hS (by simp [e]), fun S hS => b2 S fun e => hS (by simp [e]), un s1 a3, un u1 b3, by rw [mulVec_smul, a4, smul_comm], by rw [mulVec_smul, b4, smul_comm], s2, u2,
    fun χ c1 c2 => gap χ (or s1 c1) (or u1 c2)⟩
end gen
end RB
#print axioms RB.exists_pair_sign
