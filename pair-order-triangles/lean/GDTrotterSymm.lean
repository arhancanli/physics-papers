import GDTrotter

/-!
# Continuous time, part 7: the Hamiltonian is symmetric

If the block operators are symmetric matrices and the two letter types of a mode have the same weight, `H` is symmetric.
-/

open Finset

noncomputable section

namespace GD

section Transpose
variable {L : Type} [Fintype L] [LinearOrder L]

/-- Creation is the transpose of annihilation. -/
theorem toM_cr_transpose (u : L) : (toM (cr u)).transpose = toM (an u) := by
  have e : ∀ (T : Module.End ℝ (Fock L)) (a b : Finset L), toM T a b = T (Pi.single b 1) a := fun T a b =>
    LinearMap.toMatrixAlgEquiv'_apply T a b
  ext η ξ
  rw [Matrix.transpose_apply, e, e, cr_apply, an_apply]
  by_cases hξ : u ∈ ξ
  · by_cases hη : u ∈ η
    · have h : ξ.erase u ≠ η := fun h => by rw [← h] at hη; simp at hη
      simp [hξ, hη, Pi.single_apply, h]
    · by_cases h : ξ.erase u = η
      · subst h
        have h2 : below u (ξ.erase u) = below u ξ := by
          unfold below
          congr 1
          ext x
          simp only [mem_filter, mem_erase]
          constructor
          · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
          · rintro ⟨h, h'⟩; exact ⟨⟨h'.ne, h⟩, h'⟩
        have h3 : sg u (ξ.erase u) = sg u ξ := by unfold sg; rw [h2]
        first
          | (rw [if_pos hξ, if_neg hη, insert_erase hξ, h3, Pi.single_eq_same, Pi.single_eq_same]; done)
          | simp [hξ, insert_erase hξ, h3]
      · have h3 : insert u η ≠ ξ := fun h' => h (by rw [← h', erase_insert hη])
        simp [hξ, hη, Pi.single_apply, h, h3]
  · have h : insert u η ≠ ξ := fun h => hξ (by rw [← h]; exact mem_insert_self _ _)
    simp [hξ, Pi.single_apply, h]

end Transpose

namespace Sys
variable {Bl Bd A I : Type} [Fintype Bl] [LinearOrder Bl] [Fintype Bd] [LinearOrder Bd] [Fintype A] [LinearOrder A]
  [Fintype I] [LinearOrder I] (S : Sys Bl Bd A I)

theorem op_gn (B : Bl) (a : A) (t : Bool) :
    op (gn B (a, t)) = toM (if t = true then cr (toLex (B, a)) else an (toLex (B, a))) := by
  have h := FreeAlgebra.lift_ι_apply (R := ℝ) (fun i : (Bl × A) × Bool =>
    if i.2 = true then (cr (toLex i.1) : Module.End ℝ (Fock (Bl ×ₗ A))) else an (toLex i.1)) ((B, a), t)
  exact congrArg toM h

theorem op_gn_true (B : Bl) (a : A) : op (gn B (a, true)) = toM (cr (toLex (B, a))) :=
  (op_gn B a true).trans (by simp)

theorem op_gn_false (B : Bl) (a : A) : op (gn B (a, false)) = toM (an (toLex (B, a))) :=
  (op_gn B a false).trans (by simp)

theorem op_gn_transpose (B : Bl) (a : A) (t : Bool) : (op (gn B (a, t))).transpose = op (gn B (a, !t)) := by
  cases t
  · rw [op_gn_false, Bool.not_false, op_gn_true, ← toM_cr_transpose, Matrix.transpose_transpose]
  · rw [op_gn_true, Bool.not_true, op_gn_false, toM_cr_transpose]

/-- Operators of different blocks anticommute: `c_p c⁺_q = - c⁺_q c_p`. -/
theorem op_anti {B B' : Bl} (h : B ≠ B') (a a' : A) :
    op (gn B (a, false)) * op (gn B' (a', true)) = - (op (gn B' (a', true)) * op (gn B (a, false))) := by
  rw [op_gn_false, op_gn_true, ← map_mul, ← map_mul, ← map_neg]
  refine congrArg toM ?_
  have hne : toLex (B, a) ≠ toLex (B', a') := fun h2 => h (congrArg (fun x => (ofLex x).1) h2)
  have h1 := fock_CAR.cd (toLex (B, a)) (toLex (B', a'))
  rw [if_neg hne] at h1
  exact eq_neg_of_add_eq_zero_left h1

/-- The transpose exchanges the two halves of the contact hopping. -/
theorem op_hop_transpose {ρ : I → I} (ha : ∀ i, S.a (ρ i) = S.a i) (hty : ∀ i, S.ty (ρ i) = !S.ty i) (b : Bd) (i : I) :
    (op (S.psi (S.p b) i * S.psi (S.q b) i)).transpose = op (S.psi (S.p b) (ρ i) * S.psi (S.q b) (ρ i)) := by
  have hpq : S.p b ≠ S.q b := fun h => by have h1 := S.hp b; rw [h, S.hq b] at h1; exact absurd h1 (by simp)
  have e1 : ∀ i, S.psi (S.p b) i = gn (S.p b) (S.a i, S.ty i) := fun i => by simp [Sys.psi, S.hp b]
  have e2 : ∀ i, S.psi (S.q b) i = if S.ty i then S.e (S.a i) • gn (S.q b) (S.a i, false)
      else - (S.e (S.a i) • gn (S.q b) (S.a i, true)) := fun i => by simp [Sys.psi, S.hq b]
  have q1 := op_anti (Ne.symm hpq) (S.a i) (S.a i)
  have q2 := op_anti hpq (S.a i) (S.a i)
  rw [e1, e2, e1, e2, ha, hty]
  simp only [map_mul, Matrix.transpose_mul]
  cases S.ty i
  · simp [op_gn_transpose, q1]
  · simp [op_gn_transpose, q2]

/-- **`H` is symmetric.** -/
theorem Ham_isSymm {κ : Bil A} (hκ : ∀ B, (op (S.plc B κ)).IsSymm) (ρ : Equiv.Perm I) (ha : ∀ i, S.a (ρ i) = S.a i)
    (hty : ∀ i, S.ty (ρ i) = !S.ty i) (hg : ∀ i, S.g (ρ i) = S.g i) : (op (S.Ham κ)).IsSymm := by
  unfold Matrix.IsSymm Ham
  simp only [map_sub, map_sum, map_smul, Matrix.transpose_sub, Matrix.transpose_sum, Matrix.transpose_smul]
  congr 1
  · exact sum_congr rfl fun B _ => hκ B
  · refine sum_congr rfl fun b _ => ?_
    refine (sum_congr rfl fun i _ => ?_).trans
      (Equiv.sum_comp ρ fun i => (S.g i * S.s b) • op (S.psi (S.p b) i * S.psi (S.q b) i))
    show (S.g i * S.s b) • (op (S.psi (S.p b) i * S.psi (S.q b) i)).transpose
      = (S.g (ρ i) * S.s b) • op (S.psi (S.p b) (ρ i) * S.psi (S.q b) (ρ i))
    rw [S.op_hop_transpose (ρ := ρ) ha hty b i, hg]

end Sys

open MeasureTheory in
/-- **Gaussian domination for the model (5.1)**: symmetric block operators, hopping `J (a, +) = J (a, -)`.  Then `H` is a symmetric
matrix, `Tr e^{-βH} > 0` and `⟨T K_h²⟩ ≤ (1/2) |w|² ∑ h_b²`. -/
theorem theorem_GD_model {d : ℕ} {n : Fin d → ℕ} [∀ μ, NeZero (n μ)] [NeZero d] {A : Type} [Fintype A] [LinearOrder A]
    [Nonempty A] (e : A → ℝ) (e_sq : ∀ a, e a * e a = 1) (κ : Bil A) (J : A ×ₗ Bool → ℝ) (hJ : ∀ i, 0 ≤ J i)
    (hκ : ∀ B, (Sys.op ((model n e e_sq J hJ).plc B κ)).IsSymm) (hJs : ∀ a, J (toLex (a, true)) = J (toLex (a, false)))
    {β : ℝ} (hβ : 0 < β) (w : A ×ₗ Bool → A ×ₗ Bool → ℝ → ℝ → ℝ) (hw : ∀ i j t t', w i j t t' = - w j i t' t)
    {c : ℝ} (hc : ∀ i j t t', |w i j t t'| ≤ c)
    (hwc : ∀ i j, ∀ᵐ p : ℝ × ℝ, p ∈ Set.Ioc 0 β ×ˢ Set.Ioc 0 β → ContinuousAt (fun p : ℝ × ℝ => w i j p.1 p.2) p)
    (h : Bnd n → ℝ) :
    (Sys.op ((model n e e_sq J hJ).Ham κ)).IsSymm ∧ 0 < (model n e e_sq J hJ).Zc κ β ∧
      TKc (model n e e_sq J hJ) κ β w h / (model n e e_sq J hJ).Zc κ β
        ≤ (1 / 2 : ℝ) * (model n e e_sq J hJ).wnc β w * ∑ b, h b ^ 2 := by
  let ρ : Equiv.Perm (A ×ₗ Bool) :=
    { toFun := fun i => toLex ((ofLex i).1, !(ofLex i).2)
      invFun := fun i => toLex ((ofLex i).1, !(ofLex i).2)
      left_inv := fun i => by
        obtain ⟨⟨a, t⟩, rfl⟩ := toLex.surjective i
        cases t <;> rfl
      right_inv := fun i => by
        obtain ⟨⟨a, t⟩, rfl⟩ := toLex.surjective i
        cases t <;> rfl }
  have hH := (model n e e_sq J hJ).Ham_isSymm hκ ρ (fun _ => rfl) (fun _ => rfl) (fun i => by
    obtain ⟨⟨a, t⟩, rfl⟩ := toLex.surjective i
    cases t
    · exact hJs a
    · exact (hJs a).symm)
  exact ⟨hH, theorem_GD_symm e e_sq κ J hJ hH hβ w hw hc hwc h⟩

end GD
