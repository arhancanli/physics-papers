/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pairs.PairWord

/-!
# The mirror symmetry (P1) of one block as a unitary matrix, and its consequence for the kernel

`exists_ph`: a unitary `V` on the Fock space of one block with `V c_α V* = ∑_β R_αβ c*_β (-1)^N`.  It commutes with `k` and exchanges the two states of the
kernel up to a factor of modulus one (`V_fm`; the number of electrons decides: `|A| = 2 n₀ + 2`, half filling lies between the two states).
`mup_op'`: `p a_i e^{-uk} a_j* p` is diagonal with the two numbers of `mup_op` exchanged (paper, equation (mixed)).
-/

open Matrix Finset GD
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section ph
variable {I : Type} [Fintype I] [LinearOrder I]

theorem exists_ph {O : Matrix I I ℝ} (hO : O * Oᵀ = 1) : ∃ V : Mat I, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ ∀ i, V * a i = (∑ j, (O i j : ℂ) • (a j)ᴴ) * P * V := by
  let C : I → Matrix (Finset I) (Finset I) ℝ := fun i => (∑ j, O i j • GD.dM j) * PM
  let D : I → Matrix (Finset I) (Finset I) ℝ := fun i => PM * ∑ j, O i j • GD.cM j
  have hPd : ∀ i, PM * (∑ j, O i j • GD.dM j) = -((∑ j, O i j • GD.dM j) * PM : Matrix (Finset I) (Finset I) ℝ) := fun i => by
    rw [mul_sum, sum_mul, ← sum_neg_distrib]; exact sum_congr rfl fun j _ => by rw [mul_smul_comm, smul_mul_assoc, PM_d, smul_neg]
  have hPc : ∀ i, PM * (∑ j, O i j • GD.cM j) = -((∑ j, O i j • GD.cM j) * PM : Matrix (Finset I) (Finset I) ℝ) := fun i => by
    rw [mul_sum, sum_mul, ← sum_neg_distrib]; exact sum_congr rfl fun j _ => by rw [mul_smul_comm, smul_mul_assoc, PM_c, smul_neg]
  have bil : ∀ (X Y : I → Matrix (Finset I) (Finset I) ℝ) (i i' : I), (∑ j, O i j • X j) * (∑ k, O i' k • Y k) + (∑ k, O i' k • Y k) * (∑ j, O i j • X j)
      = ∑ j, ∑ k, (O i j * O i' k) • (X j * Y k + Y k * X j) := fun X Y i i' => by
    rw [sum_mul_sum, sum_mul_sum, sum_comm (s := univ) (t := univ) (f := fun k j => (O i' k • Y k) * (O i j • X j)), ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (O i' k), smul_add]
  have h2 : ∀ i i', (∑ j, O i j * O i' j) = if i = i' then 1 else 0 := fun i i' => by
    have := congrFun (congrFun hO i) i'
    rw [mul_apply, one_apply] at this; exact this
  have mid : ∀ X Y : Matrix (Finset I) (Finset I) ℝ, PM * Y = -(Y * PM) → X * PM * (Y * PM) = -(X * Y) := fun X Y h => by
    rw [show X * PM * (Y * PM) = X * (PM * Y) * PM by simp only [mul_assoc], h, mul_neg, neg_mul, ← mul_assoc, mul_assoc, PM_sq, mul_one]
  have hcar : GD.CAR C D := by
    refine ⟨fun i i' => ?_, fun i i' => ?_, fun i i' => ?_⟩
    · show (∑ j, O i j • GD.dM j) * PM * ((∑ j, O i' j • GD.dM j) * PM) + (∑ j, O i' j • GD.dM j) * PM * ((∑ j, O i j • GD.dM j) * PM) = 0
      rw [mid _ _ (hPd i'), mid _ _ (hPd i), ← neg_add, neg_eq_zero]
      refine (bil GD.dM GD.dM i i').trans (sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_)
      rw [GD.CAR_M.dd, smul_zero]
    · show PM * (∑ j, O i j • GD.cM j) * (PM * ∑ j, O i' j • GD.cM j) + PM * (∑ j, O i' j • GD.cM j) * (PM * ∑ j, O i j • GD.cM j) = 0
      rw [hPc i, hPc i', neg_mul_neg, neg_mul_neg, mid _ _ (hPc i'), mid _ _ (hPc i), ← neg_add, neg_eq_zero]
      refine (bil GD.cM GD.cM i i').trans (sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_)
      rw [GD.CAR_M.cc, smul_zero]
    · show (∑ j, O i j • GD.dM j) * PM * (PM * ∑ j, O i' j • GD.cM j) + PM * (∑ j, O i' j • GD.cM j) * ((∑ j, O i j • GD.dM j) * PM) = _
      have e1 : (∑ j, O i j • GD.dM j) * PM * (PM * ∑ j, O i' j • GD.cM j) = (∑ j, O i j • GD.dM j) * ∑ j, O i' j • GD.cM j := by
        rw [show (∑ j, O i j • GD.dM j) * PM * (PM * ∑ j, O i' j • GD.cM j) = (∑ j, O i j • GD.dM j) * (PM * PM) * ∑ j, O i' j • GD.cM j by simp only [mul_assoc], PM_sq, mul_one]
      rw [e1, hPc i', neg_mul, mid _ _ (hPd i), neg_neg]
      refine (bil GD.dM GD.cM i i').trans ?_
      have e2 : ∀ j, ∑ k, (O i j * O i' k) • (GD.dM j * GD.cM k + GD.cM k * GD.dM j) = (O i j * O i' j) • (1 : Matrix (Finset I) (Finset I) ℝ) := fun j => by
        rw [sum_eq_single j]
        · rw [add_comm, GD.CAR_M.cd, if_pos rfl]
        · intro k _ hk; rw [add_comm, GD.CAR_M.cd, if_neg hk, smul_zero]
        · intro h; exact absurd (mem_univ _) h
      rw [sum_congr rfl fun j _ => e2 j, ← sum_smul, h2]
      split_ifs
      · exact one_smul _ _
      · exact zero_smul _ _
  have ht : ∀ i, (C i)ᵀ = D i := fun i => by
    show ((∑ j, O i j • GD.dM j) * PM)ᵀ = PM * ∑ j, O i j • GD.cM j
    rw [transpose_mul, PM_transpose, transpose_sum]; congr 1
    exact sum_congr rfl fun j _ => by rw [transpose_smul, dM_transpose]
  obtain ⟨U, hU1, hU2, hUc, -⟩ := PG.car_orthogonal hcar ht cM_transpose
  refine ⟨cx U, by rw [cx_H, ← map_mul, hU2, map_one], by rw [cx_H, ← map_mul, hU1, map_one], fun i => ?_⟩
  have h1 : cx (C i) = (∑ j, (O i j : ℂ) • (a j)ᴴ) * P := by
    show cx ((∑ j, O i j • GD.dM j) * PM) = _
    rw [map_mul, map_sum]; congr 1
    exact sum_congr rfl fun j _ => by rw [cx_smul, a_H]
  rw [← h1]; unfold a; rw [← map_mul, ← map_mul, hUc]
end ph

namespace PB
variable {A J : Type} [Fintype A] [LinearOrder A] [Fintype J] {κ : FreeAlgebra ℝ (A × A)} {ω : J → A → ℝ} (B : PB κ ω)

/-- The holes of the mirror image. -/
def hole (α : A) : Mat A := ∑ β, (B.R α β : ℂ) • (a β)ᴴ
theorem Od_hole (α : A) : Oz (B.hole α) := Oz.sum _ fun β => (Od_a β).H.smul _
theorem hole_P (α β : A) : (B.hole α * P)ᴴ * (B.hole β * P) = (B.hole α)ᴴ * B.hole β := by
  have h1 : Ez ((B.hole α)ᴴ * B.hole β) := (B.Od_hole α).H.mul (B.Od_hole β)
  rw [conjTranspose_mul, P_H]
  calc _ = P * ((B.hole α)ᴴ * B.hole β) * P := by simp only [mul_assoc]
    _ = _ := h1

/-- The mirror symmetry as a unitary matrix `V` that commutes with `k`. -/
theorem exists_V : ∃ V : Mat A, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ (∀ α, V * a α * Vᴴ = B.hole α * P) ∧ V * kk κ = kk κ * V ∧ ∀ j, V * oo ω j * Vᴴ = (oo ω j)ᴴ * P := by
  obtain ⟨V, h1, h2, h3⟩ := exists_ph B.orth
  have h4 : ∀ α, V * a α * Vᴴ = B.hole α * P := fun α => by
    rw [h3 α, mul_assoc _ V Vᴴ, h2, mul_one]; rfl
  have h5 : ∀ α, V * (a α)ᴴ * Vᴴ = (B.hole α * P)ᴴ := fun α => by
    rw [← h4 α, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
  have h6 : ∀ X Y : Mat A, V * (X * Y) * Vᴴ = (V * X * Vᴴ) * (V * Y * Vᴴ) := fun X Y => by
    calc _ = V * X * 1 * Y * Vᴴ := by simp only [mul_one, mul_assoc]
      _ = _ := by rw [← h1]; simp only [mul_assoc]
  have h7 : ∀ κ' : FreeAlgebra ℝ (A × A), V * blk a κ' * Vᴴ = blk B.hole κ' := fun κ' => by
    induction κ' using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, h2]
    | grade1 p =>
      unfold blk; rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, h6, h5, h4, B.hole_P]
    | mul X Y hX hY => rw [map_mul, map_mul, h6, hX, hY]
    | add X Y hX hY => rw [map_add, map_add, mul_add, add_mul, hX, hY]
  refine ⟨V, h1, h2, h4, ?_, fun j => ?_⟩
  · have h8 := h7 κ
    rw [show blk B.hole κ = kk κ from B.ph _ _ car_a] at h8
    calc V * kk κ = V * blk a κ * Vᴴ * V := by rw [mul_assoc _ Vᴴ V, h1, mul_one]; rfl
      _ = _ := by rw [h8]
  · have h9 : V * oo ω j * Vᴴ = ∑ α, (ω j α : ℂ) • (B.hole α * P) := by
      unfold oo; rw [mul_sum, sum_mul]; exact sum_congr rfl fun α _ => by rw [mul_smul_comm, smul_mul_assoc, h4]
    rw [h9]
    unfold oo hole
    rw [conjTranspose_sum, sum_mul]
    simp only [sum_mul, smul_sum, smul_mul_assoc, smul_smul, conjTranspose_smul]
    rw [sum_comm]
    refine sum_congr rfl fun β _ => ?_
    rw [← sum_smul]; congr 1
    rw [RCLike.star_def, Complex.conj_ofReal, ← B.fix j β]; push_cast <;> rfl

/-- Vectors in the kernel of `k` are combinations of `f₋`, `f₊`. -/
theorem ker_mem {v : Finset A → ℂ} (h : kk κ *ᵥ v = 0) : B.p *ᵥ v = v := by
  have h1 : ((B.g : ℂ) • (1 - B.p)).PosSemidef := by
    have h0 : (1 - B.p).PosSemidef := by
      have := posSemidef_conjTranspose_mul_self (1 - B.p); rwa [B.q_H, B.q_sq] at this
    exact h0.smul (Complex.zero_le_real.2 B.g_pos.le)
  have h2 := (Matrix.le_iff.1 B.gap).dotProduct_mulVec_nonneg v
  rw [sub_mulVec, h, zero_sub, dotProduct_neg] at h2
  have h3 := h1.dotProduct_mulVec_nonneg v
  have h4 : star v ⬝ᵥ (((B.g : ℂ) • (1 - B.p)) *ᵥ v) = 0 := le_antisymm (neg_nonneg.1 h2) h3
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h4
  have h5 := (mul_eq_zero.1 h4).resolve_left (by exact_mod_cast B.g_pos.ne')
  rw [← B.q_sq, ← mulVec_mulVec, dot_H, B.q_H] at h5
  have h6 := dotProduct_star_self_eq_zero.1 h5
  rw [sub_mulVec, one_mulVec] at h6
  exact (sub_eq_zero.1 h6).symm

/-- `V` exchanges the two states of the kernel. -/
theorem V_ker {V : Mat A} (h1 : Vᴴ * V = 1) (h2 : V * Vᴴ = 1) (h4 : ∀ α, V * a α * Vᴴ = B.hole α * P) (h5 : V * kk κ = kk κ * V) :
    ∃ z w : ℂ, conj z * z = 1 ∧ conj w * w = 1 ∧ V *ᵥ B.fm = z • B.fp ∧ V *ᵥ B.fp = w • B.fm := by
  -- `V` turns particles into holes
  have hN : V * Nd * Vᴴ = (Fintype.card A : ℂ) • 1 - Nd := by
    have e1 : (Nd : Mat A) = ∑ α, (a α)ᴴ * a α := by
      ext S T
      have : ∀ α, ((a α)ᴴ * a α : Mat A) S T = if S = T then (if α ∈ S then 1 else 0) else 0 := fun α => by
        rw [mul_apply]
        simp only [conjTranspose_apply, a_ens]
        by_cases hS : α ∈ S
        · rw [sum_eq_single (S.erase α)]
          · rw [if_neg (notMem_erase α S), if_neg (notMem_erase α S), insert_erase hS, if_pos rfl]
            by_cases hST : S = T
            · subst hST; simp [hS, ← mul_pow]
            · simp [hST]
          · intro R _ hR
            by_cases hα : α ∈ R
            · simp [hα]
            · have : insert α R ≠ S := fun e => hR (by rw [← e, erase_insert hα])
              simp [hα, this]
          · intro h; exact absurd (mem_univ _) h
        · rw [sum_eq_zero, if_neg hS, ite_self]
          intro R _
          by_cases hα : α ∈ R
          · simp [hα]
          · have : insert α R ≠ S := fun e => hS (e ▸ mem_insert_self α R)
            simp [hα, this]
      rw [Matrix.sum_apply]; simp only [this]
      unfold Nd; rw [diagonal_apply]
      by_cases hST : S = T
      · simp [hST]
      · simp [hST]
    have e2 : ∀ α, V * ((a α)ᴴ * a α) * Vᴴ = (B.hole α)ᴴ * B.hole α := fun α => by
      rw [← B.hole_P, ← h4 α, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      calc _ = V * (a α)ᴴ * 1 * a α * Vᴴ := by simp only [mul_one, mul_assoc]
        _ = _ := by rw [← h1]; simp only [mul_assoc]
    have hRR : B.Rᵀ * B.R = 1 := mul_eq_one_comm.1 B.orth
    have e3 : ∑ α, (B.hole α)ᴴ * B.hole α = ∑ β, a β * (a β)ᴴ := by
      unfold hole
      simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_conjTranspose, RCLike.star_def, Complex.conj_ofReal, sum_mul_sum, smul_mul_smul_comm]
      rw [sum_comm]
      refine sum_congr rfl fun β _ => ?_
      rw [sum_comm, sum_eq_single β]
      · rw [← sum_smul]
        have := congrFun (congrFun hRR β) β
        rw [mul_apply, one_apply_eq] at this
        have h' : ∑ α, ((B.R α β : ℂ) * (B.R α β : ℂ)) = 1 := by rw [← Complex.ofReal_one, ← this]; push_cast <;> rfl
        rw [h', one_smul]
      · intro γ _ hγ
        rw [← sum_smul]
        have := congrFun (congrFun hRR β) γ
        rw [mul_apply, one_apply_ne (Ne.symm hγ)] at this
        have h' : ∑ α, ((B.R α β : ℂ) * (B.R α γ : ℂ)) = 0 := by rw [← Complex.ofReal_zero, ← this]; push_cast <;> rfl
        rw [h', zero_smul]
      · intro h; exact absurd (mem_univ _) h
    calc V * Nd * Vᴴ = ∑ α, V * ((a α)ᴴ * a α) * Vᴴ := by rw [e1, mul_sum, sum_mul]
      _ = ∑ β, a β * (a β)ᴴ := by rw [sum_congr rfl fun α _ => e2 α, e3]
      _ = ∑ β : A, (1 - (a β)ᴴ * a β) := sum_congr rfl fun β _ => by rw [a_aH, if_pos rfl]
      _ = _ := by rw [sum_sub_distrib, ← e1, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  have hNV : Nd * V = V * ((Fintype.card A : ℂ) • 1 - Nd) := by
    have h6 : V * Nd = ((Fintype.card A : ℂ) • 1 - Nd) * V := by rw [← hN, mul_assoc _ Vᴴ V, h1, mul_one]
    rw [mul_sub, h6, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]; abel
  -- numbers of electrons of the images
  have num : ∀ {f : Finset A → ℂ} {n : ℕ}, (∀ S, f S ≠ 0 → S.card = n) → Nd *ᵥ (V *ᵥ f) = ((Fintype.card A : ℂ) - n) • (V *ᵥ f) := fun {f n} hf => by
    rw [mulVec_mulVec, hNV, ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec, Nd_vec hf, ← sub_smul, mulVec_smul]
  have kerV : ∀ {f : Finset A → ℂ}, kk κ *ᵥ f = 0 → B.p *ᵥ (V *ᵥ f) = V *ᵥ f := fun {f} hf => B.ker_mem (by rw [mulVec_mulVec, ← h5, ← mulVec_mulVec, hf, mulVec_zero])
  have unitV : ∀ {f : Finset A → ℂ}, star f ⬝ᵥ f = 1 → star (V *ᵥ f) ⬝ᵥ (V *ᵥ f) = 1 := fun {f} hf => by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, h1, vecMul_one, hf]
  have exp : ∀ v : Finset A → ℂ, B.p *ᵥ v = (star B.fm ⬝ᵥ v) • B.fm + (star B.fp ⬝ᵥ v) • B.fp := fun v => by unfold p; rw [add_mulVec, kb_vec, kb_vec]
  have mel : ∀ {f f' : Finset A → ℂ} {n : ℕ} {c : ℂ}, (∀ S, f S ≠ 0 → S.card = n) → Nd *ᵥ f' = c • f' → ((n : ℂ) - c) * (star f ⬝ᵥ f') = 0 := fun {f f' n c} hf hf' => by
    have e1 : star f ⬝ᵥ (Nd *ᵥ f') = (n : ℂ) * (star f ⬝ᵥ f') := by rw [dot_H, Nd_H, Nd_vec hf, star_smul, smul_dotProduct, smul_eq_mul]; simp
    rw [hf', dotProduct_smul, smul_eq_mul] at e1
    rw [sub_mul, ← e1, sub_self]
  set N : ℂ := (Fintype.card A : ℂ)
  -- the four matrix elements
  have m1 := mel B.num_m (num B.num_m); have m2 := mel B.num_p (num B.num_m); have m3 := mel B.num_m (num B.num_p); have m4 := mel B.num_p (num B.num_p)
  have x1 := exp (V *ᵥ B.fm); rw [kerV B.ker_m] at x1
  have x2 := exp (V *ᵥ B.fp); rw [kerV B.ker_p] at x2
  have hcard : N = 2 * B.n₀ + 2 := by
    by_contra hne
    push_cast at m1 m2 m3 m4
    have y2 : star B.fp ⬝ᵥ V *ᵥ B.fm = 0 := (mul_eq_zero.1 m2).resolve_left fun h => hne (by linear_combination -h)
    have y3 : star B.fm ⬝ᵥ V *ᵥ B.fp = 0 := (mul_eq_zero.1 m3).resolve_left fun h => hne (by linear_combination -h)
    rw [y2, zero_smul, add_zero] at x1
    rw [y3, zero_smul, zero_add] at x2
    have u1 := unitV B.unit_m; have u2 := unitV B.unit_p
    have z1 : star B.fm ⬝ᵥ V *ᵥ B.fm ≠ 0 := fun h => by rw [x1, h, zero_smul] at u1; simp at u1
    have z2 : star B.fp ⬝ᵥ V *ᵥ B.fp ≠ 0 := fun h => by rw [x2, h, zero_smul] at u2; simp at u2
    have w1 := (mul_eq_zero.1 m1).resolve_right z1
    have w2 := (mul_eq_zero.1 m4).resolve_right z2
    have : (4 : ℂ) = 0 := by linear_combination w2 - w1
    norm_num at this
  have y1 : star B.fm ⬝ᵥ V *ᵥ B.fm = 0 := (mul_eq_zero.1 m1).resolve_left fun h => by
    rw [hcard] at h; have : (2 : ℂ) = 0 := by linear_combination -h
    norm_num at this
  have y4 : star B.fp ⬝ᵥ V *ᵥ B.fp = 0 := (mul_eq_zero.1 m4).resolve_left fun h => by
    rw [hcard] at h; push_cast at h; have : (2 : ℂ) = 0 := by linear_combination h
    norm_num at this
  rw [y1, zero_smul, zero_add] at x1
  rw [y4, zero_smul, add_zero] at x2
  refine ⟨_, _, ?_, ?_, x1, x2⟩
  · have := unitV B.unit_m; rw [x1, star_smul, smul_dotProduct, dotProduct_smul, B.unit_p, smul_eq_mul, smul_eq_mul, mul_one] at this; exact this
  · have := unitV B.unit_p; rw [x2, star_smul, smul_dotProduct, dotProduct_smul, B.unit_m, smul_eq_mul, smul_eq_mul, mul_one] at this; exact this

/-- **`p a_i e^{-|u|k} a_j* p`**: the mirror image of `mup_op`, the numbers of `f₋` and `f₊` are exchanged. -/
theorem mup_op' (i j : J) (u : ℝ) : B.p * (oo ω i * ee (kk κ) (-|u|) * (oo ω j)ᴴ) * B.p = (B.mup i j u : ℂ) • kb B.fm B.fm + (B.mum i j u : ℂ) • kb B.fp B.fp := by
  have hN : Num 0 (oo ω i * ee (kk κ) (-|u|) * (oo ω j)ᴴ) := by
    have := ((Num_oo ω i).mul ((Num_blk κ).ee (-|u|))).mul (Num_oo ω j).H
    rwa [show (-1 : ℝ) + 0 + -(-1) = 0 by norm_num] at this
  rw [B.sand, num_zero hN B.num_m B.num_p (by push_cast; linarith), num_zero hN B.num_p B.num_m (by push_cast; linarith), zero_smul, zero_smul, add_zero, add_zero]
  obtain ⟨V, h1, h2, h4, h5, h6⟩ := B.exists_V
  obtain ⟨z, w, hz, hw, hm, hp⟩ := B.V_ker h1 h2 h4 h5
  have hE : V * ee (kk κ) (-|u|) * Vᴴ = ee (kk κ) (-|u|) := by
    have hc : Commute V (ee (kk κ) (-|u|)) := (Commute.smul_right (show Commute V (kk κ) from h5) ((-|u| : ℝ) : ℂ)).exp_right
    rw [hc.eq, mul_assoc, h2, mul_one]
  have hEv : Ez (oo ω i * ee (kk κ) (-|u|) * (oo ω j)ᴴ) := ((Od_oo ω i).mulE ((Ev_blk κ).ee _)).mul (Od_oo ω j).H
  have h6' : V * (oo ω i)ᴴ * Vᴴ = P * oo ω i := by
    have := congrArg conjTranspose (h6 i)
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose, P_H, ← mul_assoc] at this
  -- the conjugate of `a_i* e a_j` by `V`
  have key : V * ((oo ω i)ᴴ * ee (kk κ) (-|u|) * oo ω j) * Vᴴ = oo ω i * ee (kk κ) (-|u|) * (oo ω j)ᴴ := by
    calc _ = V * (oo ω i)ᴴ * 1 * ee (kk κ) (-|u|) * 1 * oo ω j * Vᴴ := by simp only [mul_one, mul_assoc]
      _ = (V * (oo ω i)ᴴ * Vᴴ) * (V * ee (kk κ) (-|u|) * Vᴴ) * (V * oo ω j * Vᴴ) := by rw [← h1]; simp only [mul_assoc]
      _ = P * (oo ω i * ee (kk κ) (-|u|) * (oo ω j)ᴴ) * P := by rw [h6', hE, h6]; simp only [mul_assoc]
      _ = _ := hEv
  have hVm : Vᴴ *ᵥ B.fm = conj w • B.fp := by
    have h7 : B.fm = conj w • (V *ᵥ B.fp) := by rw [hp, smul_smul, hw, one_smul]
    rw [h7, mulVec_smul, mulVec_mulVec, h1, one_mulVec]
  have hVp : Vᴴ *ᵥ B.fp = conj z • B.fm := by
    have h7 : B.fp = conj z • (V *ᵥ B.fm) := by rw [hm, smul_smul, hz, one_smul]
    rw [h7, mulVec_smul, mulVec_mulVec, h1, one_mulVec]
  have hR : Rl ((oo ω i)ᴴ * ee (kk κ) (-|u|) * oo ω j) := ((Rl_oo ω i).H.mul ((Rl_blk κ).ee _)).mul (Rl_oo ω j)
  have fin : ∀ {f f' : Finset A → ℂ} {c : ℂ}, Vᴴ *ᵥ f = conj c • f' → conj c * c = 1 →
      star f ⬝ᵥ ((oo ω i * ee (kk κ) (-|u|) * (oo ω j)ᴴ) *ᵥ f) = star f' ⬝ᵥ (((oo ω i)ᴴ * ee (kk κ) (-|u|) * oo ω j) *ᵥ f') := fun {f f' c} hf hc => by
    rw [← key, ← mulVec_mulVec, ← mulVec_mulVec, dot_H, hf, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      RCLike.star_def, Complex.conj_conj, mul_comm c, hc, one_mul]
  congr 2
  · rw [fin hVm hw]; exact (Rl.dot hR B.real_p B.real_p).symm
  · rw [fin hVp hz]; exact (Rl.dot hR B.real_m B.real_m).symm
end PB
end EF

#print axioms EF.PB.mup_op'
