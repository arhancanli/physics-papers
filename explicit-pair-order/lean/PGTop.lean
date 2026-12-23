import PGDiscrete
import Mathlib.LinearAlgebra.Lagrange

/-! # The two operators `P_*` of the papers: a fixed number of particles, and a constraint in every block

* `Sys.proj r`: the projection onto the states with `r` particles, as a polynomial in the number operator;
* `Sys.all q`: the product over the blocks of `(β^{|B|} q)_B` for one even operator `q` of a block (the constraint). -/

open Finset Matrix GD
open scoped Kronecker

noncomputable section

namespace PG

theorem aeval_diagonal {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℝ) (p : Polynomial ℝ) :
    Polynomial.aeval (diagonal v) p = diagonal fun i => p.eval (v i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, diagonal_add]; congr 1; funext i; simp
  | monomial k a =>
    rw [Polynomial.aeval_monomial, diagonal_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ← diagonal_smul]
    congr 1; funext i; simp

section Diag
variable {L : Type} [Fintype L] [LinearOrder L]

theorem toM_diag (T : Module.End ℝ (Fock L)) (v : Finset L → ℝ) (h : ∀ f ξ, T f ξ = v ξ * f ξ) : toM T = diagonal v := by
  ext ξ η
  have e : toM T ξ η = T (Pi.single η 1) ξ := LinearMap.toMatrixAlgEquiv'_apply T ξ η
  rw [e, h, diagonal_apply, Pi.single_apply]
  by_cases hx : ξ = η <;> simp [hx]

theorem dM_cM (y : L) : dM y * cM y = diagonal fun ξ : Finset L => if y ∈ ξ then (1 : ℝ) else 0 := by
  unfold dM cM
  rw [← map_mul]
  refine toM_diag _ _ fun f ξ => ?_
  show cr y (an y f) ξ = _
  rw [cr_apply]
  by_cases h : y ∈ ξ
  · rw [if_pos h, if_pos h, an_apply, if_neg (notMem_erase y ξ), insert_erase h, sg_erase' h, ← mul_assoc, sg_sq]
  · rw [if_neg h, if_neg h, zero_mul]
where
  sg_erase' {ξ : Finset L} {y : L} (h : y ∈ ξ) : sg y (ξ.erase y) = sg y ξ := by
    unfold sg below
    congr 2
    ext x
    simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne, h.1⟩, h.2⟩⟩

theorem cM_dM (y : L) : cM y * dM y = diagonal fun ξ : Finset L => 1 - if y ∈ ξ then (1 : ℝ) else 0 := by
  have h := (CAR_M (L := L)).cd y y
  rw [if_pos rfl, dM_cM] at h
  rw [eq_sub_of_add_eq h, ← diagonal_one, diagonal_sub]

theorem PM_diag : (PM : Matrix (Finset L) (Finset L) ℝ) = diagonal fun ξ => (-1) ^ ξ.card := toM_diag _ _ fun _ _ => rfl

theorem sum_dM_cM : ∑ y, dM y * cM y = diagonal fun ξ : Finset L => (ξ.card : ℝ) := by
  simp only [dM_cM]
  ext ξ η
  rw [Matrix.sum_apply]
  by_cases h : ξ = η
  · subst h; simp [diagonal_apply]
  · simp [diagonal_apply, h]

theorem sum_cM_dM : ∑ y, cM y * dM y = diagonal fun ξ : Finset L => (Fintype.card L : ℝ) - (ξ.card : ℝ) := by
  simp only [cM_dM]
  ext ξ η
  rw [Matrix.sum_apply]
  by_cases h : ξ = η
  · subst h; simp [diagonal_apply]
  · simp [diagonal_apply, h]

/-- The projection of the Fock space onto the states with `r` particles. -/
def cardP (r : ℕ) : Matrix (Finset L) (Finset L) ℝ := diagonal fun ξ => if ξ.card = r then 1 else 0

theorem PM_cardP (r : ℕ) : PM * (cardP r : Matrix (Finset L) (Finset L) ℝ) = cardP r * PM := by
  rw [PM_diag, cardP, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; funext ξ; exact mul_comm _ _

end Diag

namespace Sys
variable {Bl Bd A K : Type} [Fintype Bl] [LinearOrder Bl] [Fintype Bd] [LinearOrder Bd] [Fintype A] [LinearOrder A]
  [Fintype K] [LinearOrder K]

/-- The number of particles. -/
def Num (Bl A : Type) [Fintype Bl] [Fintype A] : Poly (Bl × A) :=
  ∑ i : Bl × A, FreeAlgebra.ι ℝ (i, true) * FreeAlgebra.ι ℝ (i, false)

/-- The polynomial that is `1` at `r` and `0` at the other possible numbers of particles. -/
def lag (m r : ℕ) : Polynomial ℝ := Lagrange.basis (range (m + 1)) (fun j => (j : ℝ)) r

theorem lag_eval {m r j : ℕ} (hr : r ≤ m) (hj : j ≤ m) : (lag m r).eval (j : ℝ) = if j = r then 1 else 0 := by
  unfold lag
  split_ifs with h
  · subst h
    exact Lagrange.eval_basis_self (fun a _ b _ h => Nat.cast_injective h) (mem_range.2 (Nat.lt_succ_of_le hr))
  · exact Lagrange.eval_basis_of_ne (Ne.symm h) (mem_range.2 (Nat.lt_succ_of_le hj))

/-- The projection onto the states with `r` particles, as an element of the algebra of the fermion operators. -/
def proj (Bl A : Type) [Fintype Bl] [Fintype A] (r : ℕ) : Poly (Bl × A) :=
  Polynomial.aeval (Num Bl A) (lag (Fintype.card (Bl × A)) r)

/-- `∏_B (β^{|B|} q)_B`. -/
def all (S : Sys Bl Bd A K) (q : Bil A) : Poly (Bl × A) := ((univ : Finset Bl).toList.map fun B => S.plc B q).prod

/-- In the Fock space of all modes `proj r` is the projection onto the states with `r` particles. -/
theorem proj_matrix {r : ℕ} (hr : r ≤ Fintype.card (Bl × A)) :
    toM (GD.ev (fun i => an (toLex i)) (fun i => cr (toLex i)) (proj Bl A r)) = (cardP r : Matrix (Finset (Bl ×ₗ A)) (Finset (Bl ×ₗ A)) ℝ) := by
  have h1 : toM (GD.ev (fun i => an (toLex i)) (fun i => cr (toLex i)) (Num Bl A))
      = diagonal fun ξ : Finset (Bl ×ₗ A) => (ξ.card : ℝ) := by
    rw [← sum_dM_cM]
    unfold Num
    rw [map_sum, map_sum, ← Equiv.sum_comp (toLex : Bl × A ≃ Bl ×ₗ A)]
    refine sum_congr rfl fun i _ => ?_
    simp [GD.ev, dM, cM]
  unfold proj
  have h2 : toM (GD.ev (fun i => an (toLex i)) (fun i => cr (toLex i)) (Polynomial.aeval (Num Bl A) (lag (Fintype.card (Bl × A)) r)))
      = Polynomial.aeval (toM (GD.ev (fun i => an (toLex i)) (fun i => cr (toLex i)) (Num Bl A))) (lag (Fintype.card (Bl × A)) r) := by
    exact (Polynomial.aeval_algHom_apply ((toM (L := Bl ×ₗ A)).toAlgHom.comp
      (GD.ev (fun i => an (toLex i)) (fun i => cr (toLex i)))) (Num Bl A) _).symm
  rw [h2, h1, aeval_diagonal, cardP]
  congr 1; funext ξ
  exact lag_eval hr ((card_le_univ ξ).trans (le_of_eq (Fintype.card_congr ofLex)))

end Sys

namespace Mir
variable {Bl Bd A K : Type} [Fintype Bl] [LinearOrder Bl] [Fintype Bd] [LinearOrder Bd] [Fintype A] [LinearOrder A]
  [Fintype K] [LinearOrder K] {S : Sys Bl Bd A K} (M : Mir S)

/-- `N ↦ N̂ ⊗ 1 - 1 ⊗ N̂ + (half of all modes)`. -/
theorem im_Num : M.im (Sys.Num Bl A)
    = diagonal fun x : Finset M.L × Finset M.L => ((x.1.card + (Fintype.card M.L - x.2.card) : ℕ) : ℝ) := by
  have h1 : M.im (Sys.Num Bl A) = ∑ x : M.L ⊕ M.L, md cM dM PM M.e' x * mc cM dM PM M.e' x := by
    unfold Sys.Num
    rw [map_sum, ← Equiv.sum_comp (M.φ.trans ofLex).symm]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul]
    simp only [im, GD.ev, FreeAlgebra.lift_ι_apply, ite_true, Bool.false_eq_true, ite_false]
    rfl
  have hr : ∀ y : M.L, md cM dM PM M.e' (.inr y) * mc cM dM PM M.e' (.inr y) = (1 : M.Mat) ⊗ₖ (cM y * dM y) := by
    intro y
    show (M.e' y • (PM ⊗ₖ (PM * cM y))) * (M.e' y • (PM ⊗ₖ (dM y * PM))) = _
    rw [smul_mul_smul_comm, M.e'_sq, one_smul, ← mul_kronecker_mul, PM_sq]
    congr 1
    calc PM * cM y * (dM y * PM) = (PM * cM y) * dM y * PM := by simp only [mul_assoc]
      _ = cM y * dM y * (PM * PM) := by
          rw [PM_c]; simp only [neg_mul, mul_assoc]
          rw [← mul_assoc PM, PM_d]; simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
      _ = _ := by rw [PM_sq, mul_one]
  have hl : ∀ y : M.L, md cM dM PM M.e' (.inl y) * mc cM dM PM M.e' (.inl y) = (dM y * cM y) ⊗ₖ (1 : M.Mat) := by
    intro y
    show (dM y ⊗ₖ (1 : M.Mat)) * (cM y ⊗ₖ (1 : M.Mat)) = _
    rw [← mul_kronecker_mul, mul_one]
  rw [h1, Fintype.sum_sum_type]
  simp only [hl, hr]
  rw [← sum_kron, ← kron_sum, sum_dM_cM, sum_cM_dM]
  ext ⟨x, x'⟩ ⟨y, y'⟩
  have hc := card_le_univ x'
  have hcast : ((x.card + (Fintype.card M.L - x'.card) : ℕ) : ℝ) = (x.card : ℝ) + ((Fintype.card M.L : ℝ) - (x'.card : ℝ)) := by
    rw [Nat.cast_add, Nat.cast_sub hc]
  rw [Matrix.add_apply, kroneckerMap_apply, kroneckerMap_apply]
  simp only [diagonal_apply, one_apply, Prod.mk.injEq]
  by_cases h : x = y
  · by_cases h' : x' = y'
    · subst h; subst h'; simp only [ite_true, and_self, mul_one, one_mul]; exact hcast.symm
    · simp [h']
  · simp [h]

/-- **The projection onto half filling is reflection symmetric**: `P ↦ ∑_m P̂_m ⊗ P̂_m`. -/
theorem im_proj {r : ℕ} (hr : Fintype.card (Bl × A) = 2 * r) :
    M.im (Sys.proj Bl A r) = ∑ m : Fin (Fintype.card M.L + 1), cardP (m : ℕ) ⊗ₖ cardP (m : ℕ) := by
  have hc : Fintype.card M.L = r := by
    have := Fintype.card_congr M.φ
    rw [Fintype.card_sum, Fintype.card_congr (ofLex : Bl ×ₗ A ≃ Bl × A)] at this; omega
  unfold Sys.proj
  rw [← Polynomial.aeval_algHom_apply, M.im_Num, aeval_diagonal]
  ext ⟨x, x'⟩ ⟨y, y'⟩
  have h1 := card_le_univ x
  have h2 := card_le_univ x'
  rw [Matrix.sum_apply, diagonal_apply]
  simp only [kroneckerMap_apply, cardP, diagonal_apply]
  rw [Sys.lag_eval (by omega) (by omega)]
  by_cases h : x = y
  · by_cases h' : x' = y'
    · subst h; subst h'
      simp only [ite_true]
      by_cases h3 : x.card = x'.card
      · rw [if_pos (by omega), sum_eq_single ⟨x.card, by omega⟩]
        · simp [h3]
        · intro m _ hm
          have : x.card ≠ m := fun h4 => hm (Fin.ext h4.symm)
          simp [this]
        · simp
      · rw [if_neg (by omega)]
        symm; refine sum_eq_zero fun m _ => ?_
        by_cases h4 : x.card = m
        · have : x'.card ≠ m := fun h5 => h3 (h4.trans h5.symm)
          simp [this]
        · simp [h4]
    · simp [h']
  · simp [h]

/-- The product of the constraints of the blocks of the left half. -/
def hall (q : Bil A) : M.Mat := (M.leftB.map fun B => M.hplc B q).prod

theorem PM_hall (q : Bil A) : PM * M.hall q = M.hall q * PM := by
  show Commute PM (M.hall q)
  refine Commute.list_prod_right _ _ fun y hy => ?_
  obtain ⟨B, _, rfl⟩ := List.mem_map.1 hy
  exact M.PM_hplc B _

/-- **The constraint is reflection symmetric**: `∏_B q_B ↦ q̂ ⊗ q̂`. -/
theorem im_all (q : Bil A) : M.im (S.all q) = M.hall q ⊗ₖ M.hall q := by
  let S' : Sys Bl Bd A K := { S with G := fun _ => q }
  by_cases hK : Nonempty K
  · obtain ⟨k⟩ := hK
    let M' : Mir S' := { M with }
    exact M'.im_Gk k
  · let S1 : Sys Bl Bd A Unit := { S with ω := fun _ _ => 0, ty := fun _ => true, g := fun _ => 0, g_nonneg := fun _ => le_rfl, G := fun _ => q }
    let M1 : Mir S1 := { M with }
    exact M1.im_Gk ()

/-- No operator at the far left. -/
def topOne (h : S.top = 1) : Top M where
  ι := Unit
  Y _ := 1
  par _ := by simp
  im_top := by rw [h, map_one]; simp

/-- The constraint alone (all numbers of particles). -/
def topAll (q : Bil A) (h : S.top = S.all q) : Top M where
  ι := Unit
  Y _ := M.hall q
  par _ := M.PM_hall q
  im_top := by rw [h, M.im_all]; simp

/-- The constraint and the projection onto half filling. -/
def topHalf (q : Bil A) {r : ℕ} (hr : Fintype.card (Bl × A) = 2 * r) (h : S.top = S.all q * Sys.proj Bl A r) : Top M where
  ι := Fin (Fintype.card M.L + 1)
  Y m := M.hall q * cardP (m : ℕ)
  par m := by rw [← mul_assoc, M.PM_hall, mul_assoc, PM_cardP, mul_assoc]
  im_top := by
    rw [h, map_mul, M.im_all, M.im_proj hr, mul_sum]
    exact sum_congr rfl fun m _ => (mul_kronecker_mul _ _ _ _).symm

end Mir

end PG
