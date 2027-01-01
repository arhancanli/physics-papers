/-
Copyright (c) 2027 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BPModel

/-!
# Time reversal

`Theta` is a real orthogonal matrix on the states of one layer that exchanges the two spins, with signs.  The antiautomorphism
`tw B = Θ* Bᵀ Θ` (time reversal followed by the adjoint) gives `tw c_{x↑} = - c*_{x↓}`, `tw c_{x↓} = c*_{x↑}`.  So it leaves the densities
and the Hamiltonian of a layer unchanged (`tw_dens`, `tw_layerHam`) and reverses the spin (`tw_spin`).
-/

open Matrix Finset
open scoped ComplexConjugate Kronecker

namespace Bilayer
open NoChargedOrder

section general
variable {m : Type} [Fintype m]

theorem tw_add (Θ A B : Matrix m m ℂ) : tw Θ (A + B) = tw Θ A + tw Θ B := by simp [tw, mul_add, add_mul]
theorem tw_smul (Θ : Matrix m m ℂ) (c : ℂ) (A : Matrix m m ℂ) : tw Θ (c • A) = c • tw Θ A := by simp [tw]
/-- `tw` as a linear map. -/
def twL (Θ : Matrix m m ℂ) : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ :=
  { toFun := tw Θ, map_add' := tw_add Θ, map_smul' := tw_smul Θ }
theorem tw_sum (Θ : Matrix m m ℂ) {ι : Type} (s : Finset ι) (f : ι → Matrix m m ℂ) : tw Θ (∑ i ∈ s, f i) = ∑ i ∈ s, tw Θ (f i) :=
  map_sum (twL Θ) f s
theorem tw_sub (Θ A B : Matrix m m ℂ) : tw Θ (A - B) = tw Θ A - tw Θ B := map_sub (twL Θ) A B
theorem tw_mul [DecidableEq m] {Θ : Matrix m m ℂ} (hΘ : Θᴴ * Θ = 1) (A B : Matrix m m ℂ) : tw Θ (A * B) = tw Θ B * tw Θ A := by
  have h := mul_eq_one_comm.mp hΘ
  rw [tw, tw, tw, transpose_mul]
  calc Θᴴ * (Bᵀ * Aᵀ) * Θ = Θᴴ * Bᵀ * (1 * (Aᵀ * Θ)) := by simp only [one_mul, mul_assoc]
    _ = _ := by rw [← h]; simp only [mul_assoc]
theorem tw_star (Θ B : Matrix m m ℂ) : tw Θ Bᴴ = (tw Θ B)ᴴ := by
  have e : Bᴴᵀ = Bᵀᴴ := rfl
  rw [tw, tw, e, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
end general

theorem sum_spin {M : Type*} [AddCommMonoid M] (f : Spin → M) : ∑ s, f s = f .up + f .dn := by
  change ∑ s ∈ ({.up, .dn} : Finset Spin), f s = _
  rw [sum_pair (by decide)]

variable {Λ : Type} [LinearOrder Λ]

/-- The sign in the time reversal. -/
def tau (p : Conf Λ) : ℂ := (-1) ^ (p.1.card + p.1.card * p.2.card)

omit [LinearOrder Λ] in
theorem tau_star (p : Conf Λ) : star (tau p) = tau p := by simp [tau]
omit [LinearOrder Λ] in
theorem tau_sq (p : Conf Λ) : tau p * tau p = 1 := by rw [tau, ← mul_pow]; simp

/-- The matrix of time reversal (to be combined with complex conjugation). -/
def Theta : Matrix (Conf Λ) (Conf Λ) ℂ := Matrix.of fun p q => if p = q.swap then tau p else 0

theorem fc_fa_entry (u : Λ) (S T : Finset Λ) : fc u S T = fa u T S := by
  rw [← fa_star, conjTranspose_apply]; exact congrFun (congrFun (fa_real u) T) S

theorem fa_card {u : Λ} {S T : Finset Λ} (h : fa u S T ≠ 0) : T.card = S.card + 1 := by
  have : u ∈ T ∧ S = T.erase u := by
    by_contra c
    exact h (by change (if u ∈ T ∧ S = T.erase u then sg u T else 0) = 0; exact if_neg c)
  obtain ⟨a, rfl⟩ := this
  exact (card_erase_add_one a).symm

variable [Fintype Λ]

theorem tw_Theta (B : Matrix (Conf Λ) (Conf Λ) ℂ) (p q : Conf Λ) :
    tw Theta B p q = tau p.swap * B q.swap p.swap * tau q.swap := by
  have h1 : ∀ r, ((Theta : Matrix (Conf Λ) (Conf Λ) ℂ)ᴴ * Bᵀ) p r = tau p.swap * B r p.swap := by
    intro r
    rw [mul_apply, sum_eq_single p.swap]
    · rw [conjTranspose_apply, Theta, of_apply, if_pos rfl, tau_star, transpose_apply]
    · intro b _ hb; rw [conjTranspose_apply, Theta, of_apply, if_neg hb, star_zero, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  rw [tw, mul_apply, sum_eq_single q.swap]
  · rw [h1, Theta, of_apply, if_pos rfl]
  · intro b _ hb; rw [Theta, of_apply, if_neg hb, mul_zero]
  · intro h; exact absurd (mem_univ _) h

theorem Theta_unit : (Theta : Matrix (Conf Λ) (Conf Λ) ℂ)ᴴ * Theta = 1 := by
  have h : tw Theta (1 : Matrix (Conf Λ) (Conf Λ) ℂ) = Thetaᴴ * Theta := by rw [tw, transpose_one, mul_one]
  rw [← h]; ext p q; rw [tw_Theta]
  by_cases e : p = q
  · subst e; rw [one_apply_eq, one_apply_eq, mul_one, tau_sq]
  · rw [one_apply_ne e, one_apply_ne fun h => e (Prod.swap_injective h).symm, mul_zero, zero_mul]

theorem tw_up (x : Λ) : tw Theta (cE x .up) = -(cE x .dn)ᴴ := by
  have e : (cE x .dn : Matrix (Conf Λ) (Conf Λ) ℂ)ᴴ = par ⊗ₖ fc x := dE_dn x
  rw [e]; ext ⟨S, T⟩ ⟨S', T'⟩
  rw [tw_Theta, neg_apply, cE]
  simp only [kroneckerMap_apply, fc_fa_entry, Prod.swap]
  by_cases hS : S = S'
  · subst hS
    by_cases hf : fa x T' T = 0
    · rw [hf]; simp
    · have hc := fa_card hf
      rw [one_apply_eq, par, diagonal_apply_eq, tau, tau]
      dsimp only
      rw [hc]
      have s : (-1 : ℂ) ^ (T'.card + 1 + (T'.card + 1) * S.card) * (-1) ^ (T'.card + T'.card * S.card) = -(-1) ^ S.card := by
        rw [← pow_add, show T'.card + 1 + (T'.card + 1) * S.card + (T'.card + T'.card * S.card)
          = S.card + 1 + 2 * (T'.card + T'.card * S.card) by ring, pow_add, pow_mul]
        simp [pow_succ]
      linear_combination (fa x T' T) * s
  · rw [one_apply_ne (Ne.symm hS), par, diagonal_apply_ne _ hS]; simp

theorem tw_dn (x : Λ) : tw Theta (cE x .dn) = (cE x .up)ᴴ := by
  have e : (cE x .up : Matrix (Conf Λ) (Conf Λ) ℂ)ᴴ = fc x ⊗ₖ 1 := dE_up x
  rw [e]; ext ⟨S, T⟩ ⟨S', T'⟩
  rw [tw_Theta, cE]
  simp only [kroneckerMap_apply, fc_fa_entry, Prod.swap]
  by_cases hT : T = T'
  · subst hT
    by_cases hf : fa x S' S = 0
    · rw [hf]; simp
    · have hc := fa_card hf
      rw [one_apply_eq, par, diagonal_apply_eq, tau, tau]
      dsimp only
      rw [hc]
      have s : (-1 : ℂ) ^ (T.card + T.card * (S'.card + 1)) * (-1) ^ T.card * (-1) ^ (T.card + T.card * S'.card) = 1 := by
        rw [← pow_add, ← pow_add, show T.card + T.card * (S'.card + 1) + T.card + (T.card + T.card * S'.card)
          = 2 * (2 * T.card + T.card * S'.card) by ring, pow_mul]
        simp
      linear_combination (fa x S' S) * s
  · rw [one_apply_ne hT, par, diagonal_apply_ne _ (Ne.symm hT)]; simp

/-- The other spin. -/
def fl : Spin → Spin
  | .up => .dn
  | .dn => .up

/-- The sign of time reversal. -/
def eps : Spin → ℂ
  | .up => -1
  | .dn => 1

theorem tw_cE (x : Λ) (s : Spin) : tw Theta (cE x s) = eps s • (cE x (fl s))ᴴ := by
  cases s
  · rw [tw_up, eps, fl, neg_one_smul]
  · rw [tw_dn, eps, fl, one_smul]

theorem tw_bil (x : Λ) (s : Spin) (y : Λ) (t : Spin) :
    tw Theta (bil cE x s y t) = (eps s * eps t) • bil cE y (fl t) x (fl s) := by
  rw [bil, tw_mul Theta_unit, tw_star, tw_cE, tw_cE, conjTranspose_smul, conjTranspose_conjTranspose, smul_mul_smul_comm, bil]
  congr 1; cases s <;> cases t <;> simp [eps]

theorem tw_dens (x : Λ) : tw Theta (dens (bil cE) x) = dens (bil cE) x := by
  simp only [dens, sum_spin, tw_add, tw_bil, eps, fl]; module

theorem tw_docc (x : Λ) : tw Theta (docc (bil cE) x) = docc (bil cE) x := by
  rw [docc, tw_mul Theta_unit, tw_bil, tw_bil]; simp [eps, fl]

theorem pauli_flip (a : Fin 3) (s t : Spin) : pauli a s t * (eps s * eps t) = -pauli a (fl t) (fl s) := by
  fin_cases a <;> cases s <;> cases t <;> simp [pauli, eps, fl]

/-- **Time reversal changes the sign of the spin.** -/
theorem tw_spin (a : Fin 3) (x : Λ) : tw Theta (spin (bil cE) a x) = -spin (bil cE) a x := by
  simp only [spin, sum_spin, tw_smul, tw_add, tw_bil, smul_smul, pauli_flip, fl]; module

/-- **The Hamiltonian of a layer is invariant.** -/
theorem tw_layerHam {p : Params Λ} (hp : p.Good) : tw Theta (layerHam p (bil cE)) = layerHam p (bil cE) := by
  have a : ∀ x y : Λ, tw Theta (∑ s, bil cE x s y s) = ∑ s, bil cE y s x s := by
    intro x y; simp only [sum_spin, tw_add, tw_bil, eps, fl]; module
  have b : ∀ x y : Λ, tw Theta (∑ a, spin (bil cE) a x * spin (bil cE) a y) = ∑ a, spin (bil cE) a y * spin (bil cE) a x := by
    intro x y; simp only [tw_sum, tw_mul Theta_unit, tw_spin, neg_mul_neg]
  have c : ∀ x y : Λ, tw Theta (dens (bil cE) x * dens (bil cE) y) = dens (bil cE) y * dens (bil cE) x := by
    intro x y; rw [tw_mul Theta_unit, tw_dens, tw_dens]
  have e1 : ∑ x, ∑ y, (p.A x y : ℂ) • ∑ s, bil (cE : Λ → _) y s x s = ∑ x, ∑ y, (p.A x y : ℂ) • ∑ s, bil cE x s y s := by
    rw [sum_comm]; exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [hp.A_symm x y]
  have e2 : ∑ x, ∑ y, (p.K x y : ℂ) • ∑ a, spin (bil (cE : Λ → _)) a y * spin (bil cE) a x
      = ∑ x, ∑ y, (p.K x y : ℂ) • ∑ a, spin (bil cE) a x * spin (bil cE) a y := by
    rw [sum_comm]; exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [hp.K_symm x y]
  have e3 : ∑ x, ∑ y, (p.V x y : ℂ) • (dens (bil (cE : Λ → _)) y * dens (bil cE) x)
      = ∑ x, ∑ y, (p.V x y : ℂ) • (dens (bil cE) x * dens (bil cE) y) := by
    rw [sum_comm]; exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [hp.V_symm x y]
  have t : ∀ (g : Λ → Λ → ℝ) (F : Λ → Λ → Matrix (Conf Λ) (Conf Λ) ℂ), tw Theta (∑ x, ∑ y, (g x y : ℂ) • F x y)
      = ∑ x, ∑ y, (g x y : ℂ) • tw Theta (F x y) := by
    intro g F
    rw [tw_sum]; refine sum_congr rfl fun x _ => ?_
    rw [tw_sum]; exact sum_congr rfl fun y _ => tw_smul _ _ _
  have u : tw Theta (∑ x, (p.U x : ℂ) • docc (bil cE) x) = ∑ x, (p.U x : ℂ) • docc (bil cE) x := by
    rw [tw_sum]; exact sum_congr rfl fun x _ => by rw [tw_smul, tw_docc]
  rw [layerHam, tw_add, tw_add, tw_add, t, t, t, u]
  simp only [a, b, c]
  rw [e1, e2, e3]

end Bilayer
