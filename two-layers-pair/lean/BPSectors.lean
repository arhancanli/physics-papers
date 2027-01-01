/-
Copyright (c) 2027 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BPReversal

/-!
# The sectors, and the operators as Hermitian matrices

The number operators are diagonal, so the sectors with `N₁, N₂ ≤ 2|Λ|` electrons (without double occupancy: `≤ |Λ|`) are not empty.
`Ham_isHermitian`: the Hamiltonian is Hermitian.
-/

open Matrix Finset
open scoped ComplexConjugate Kronecker

namespace Bilayer
open NoChargedOrder

variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

/-! ## Hermitian operators -/

section herm
variable {n : Type} [Fintype n]

omit [LinearOrder Λ] [Fintype Λ] in
theorem bil_star (c : Λ → Spin → Matrix n n ℂ) (x : Λ) (s : Spin) (y : Λ) (t : Spin) : (bil c x s y t)ᴴ = bil c y t x s := by
  rw [bil, conjTranspose_mul, conjTranspose_conjTranspose, bil]

omit [LinearOrder Λ] [Fintype Λ] in
theorem dens_star (c : Λ → Spin → Matrix n n ℂ) (x : Λ) : (dens (bil c) x)ᴴ = dens (bil c) x := by
  simp only [dens, conjTranspose_sum, bil_star]

theorem pauli_star (a : Fin 3) (s t : Spin) : star (pauli a s t) = pauli a t s := by
  fin_cases a <;> cases s <;> cases t <;> simp [pauli]

omit [LinearOrder Λ] [Fintype Λ] in
theorem spin_star (c : Λ → Spin → Matrix n n ℂ) (a : Fin 3) (x : Λ) : (spin (bil c) a x)ᴴ = spin (bil c) a x := by
  have h : star (1 / 2 : ℂ) = 1 / 2 := by simp
  simp only [spin, sum_spin, conjTranspose_smul, conjTranspose_add, bil_star, pauli_star, h]; module

omit [LinearOrder Λ] in
theorem layerHam_star {p : Params Λ} (hp : p.Good) (c : Λ → Spin → Matrix n n ℂ)
    (hd : ∀ x, (docc (bil c) x)ᴴ = docc (bil c) x) : (layerHam p (bil c))ᴴ = layerHam p (bil c) := by
  have r : ∀ t : ℝ, star (t : ℂ) = t := fun t => Complex.conj_ofReal t
  have e1 : ∑ x, ∑ y, (p.A x y : ℂ) • ∑ s, bil c y s x s = ∑ x, ∑ y, (p.A x y : ℂ) • ∑ s, bil c x s y s := by
    rw [sum_comm]; exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [hp.A_symm x y]
  have e2 : ∑ x, ∑ y, (p.K x y : ℂ) • ∑ a, spin (bil c) a y * spin (bil c) a x
      = ∑ x, ∑ y, (p.K x y : ℂ) • ∑ a, spin (bil c) a x * spin (bil c) a y := by
    rw [sum_comm]; exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [hp.K_symm x y]
  have e3 : ∑ x, ∑ y, (p.V x y : ℂ) • (dens (bil c) y * dens (bil c) x)
      = ∑ x, ∑ y, (p.V x y : ℂ) • (dens (bil c) x * dens (bil c) y) := by
    rw [sum_comm]; exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [hp.V_symm x y]
  simp only [layerHam, conjTranspose_add, conjTranspose_sum, conjTranspose_smul, conjTranspose_mul, r, hd, bil_star, spin_star,
    dens_star]
  rw [e1, e2, e3]

end herm

/-! ## Diagonal operators -/

theorem fc_mul_fa (x : Λ) : fc x * fa x = diagonal fun S : Finset Λ => if x ∈ S then (1 : ℂ) else 0 := by
  ext S T
  rw [fc_mul, diagonal_apply]
  by_cases h : x ∈ S
  · rw [if_pos h, fa_entry, if_neg (notMem_erase x S), insert_erase h, sg_erase h, if_neg (lt_irrefl x), ← mul_assoc, sg_sq,
      one_mul, dl, if_pos h, one_apply]
  · rw [if_neg h, if_neg h, ite_self]

theorem bil_up (x : Λ) : bil cE x .up x .up = (fc x * fa x) ⊗ₖ (1 : Matrix (Finset Λ) (Finset Λ) ℂ) := by
  rw [bil, show (cE x .up : Matrix (Conf Λ) (Conf Λ) ℂ)ᴴ = fc x ⊗ₖ 1 from dE_up x, cE, ← mul_kronecker_mul, one_mul]
theorem bil_dn (x : Λ) : bil cE x .dn x .dn = (1 : Matrix (Finset Λ) (Finset Λ) ℂ) ⊗ₖ (fc x * fa x) := by
  rw [bil, show (cE x .dn : Matrix (Conf Λ) (Conf Λ) ℂ)ᴴ = par ⊗ₖ fc x from dE_dn x, cE, ← mul_kronecker_mul, par_sq]

theorem dens_diag (x : Λ) : dens (bil cE) x =
    diagonal fun p : Conf Λ => (if x ∈ p.1 then (1 : ℂ) else 0) + if x ∈ p.2 then 1 else 0 := by
  rw [dens, sum_spin, bil_up, bil_dn, fc_mul_fa]
  ext ⟨S, T⟩ ⟨S', T'⟩
  simp only [Matrix.add_apply, kroneckerMap_apply, diagonal_apply, one_apply, Prod.mk.injEq]
  by_cases h1 : S = S' <;> by_cases h2 : T = T' <;> simp [h1, h2]

theorem docc_diag (x : Λ) : docc (bil cE) x = diagonal fun p : Conf Λ => if x ∈ p.1 ∧ x ∈ p.2 then (1 : ℂ) else 0 := by
  rw [docc, bil_up, bil_dn, ← mul_kronecker_mul, mul_one, one_mul, fc_mul_fa]
  ext ⟨S, T⟩ ⟨S', T'⟩
  simp only [kroneckerMap_apply, diagonal_apply, Prod.mk.injEq]
  by_cases h1 : S = S'
  · subst h1
    by_cases h2 : T = T'
    · subst h2; by_cases h3 : x ∈ S <;> by_cases h4 : x ∈ T <;> simp [h3, h4]
    · simp [h2]
  · simp [h1]

theorem docc_star (x : Λ) : (docc (bil cE) x)ᴴ = docc (bil cE) x := by
  rw [docc_diag, diagonal_conjTranspose]; congr 1; funext p
  change star (if x ∈ p.1 ∧ x ∈ p.2 then (1 : ℂ) else 0) = _
  split_ifs <;> simp

/-- The number of electrons of one layer. -/
def num : Matrix (Conf Λ) (Conf Λ) ℂ := ∑ x, dens (bil cE) x

theorem num_diag : (num : Matrix (Conf Λ) (Conf Λ) ℂ) = diagonal fun p => ((p.1.card + p.2.card : ℕ) : ℂ) := by
  rw [num]; simp only [dens_diag]
  ext p q; rw [Matrix.sum_apply]
  by_cases h : p = q
  · subst h; simp only [diagonal_apply_eq, sum_add_distrib, sum_boole]; simp
  · simp [diagonal_apply_ne _ h]

theorem cOp_star (i : Λ × Option (Fin 3)) : (cOp i)ᴴ = cOp i := by
  rcases i with ⟨x, _ | a⟩
  · exact dens_star _ _
  · exact spin_star _ _ _

/-- **The Hamiltonian is Hermitian.** -/
theorem Ham_isHermitian {p : Params Λ} (hp : p.Good) : (Ham p).IsHermitian := by
  have h := layerHam_star hp cE docc_star
  rw [Matrix.IsHermitian, Ham_eq, H2, conjTranspose_add, conjTranspose_add, conjTranspose_sum, conjTranspose_kronecker,
    conjTranspose_kronecker, h, conjTranspose_one]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [conjTranspose_smul, conjTranspose_kronecker, cOp_star, Complex.star_def, Complex.conj_ofReal]

/-! ## The sectors as kernels -/

/-- The constraint "`N` electrons". -/
def con (N : ℕ) : Unit → Matrix (Conf Λ) (Conf Λ) ℂ := fun _ => num - (N : ℂ) • 1

/-- The constraints "`N` electrons, no site doubly occupied". -/
def conTJ (N : ℕ) : Option Λ → Matrix (Conf Λ) (Conf Λ) ℂ
  | none => num - (N : ℂ) • 1
  | some x => docc (bil cE) x

theorem num_con_star (N : ℕ) : (num - (N : ℂ) • 1 : Matrix (Conf Λ) (Conf Λ) ℂ)ᴴ = num - (N : ℂ) • 1 := by
  rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, num, conjTranspose_sum]
  simp only [dens_star]; simp
theorem num_con_tw (N : ℕ) : tw Theta (num - (N : ℂ) • 1 : Matrix (Conf Λ) (Conf Λ) ℂ) = num - (N : ℂ) • 1 := by
  rw [tw_sub, tw_smul, tw_one Theta_unit, num, tw_sum]; simp only [tw_dens]

theorem conTJ_star (N : ℕ) (k : Option Λ) : (conTJ N k)ᴴ = conTJ N k := by
  cases k
  · exact num_con_star N
  · exact docc_star _
theorem conTJ_tw (N : ℕ) (k : Option Λ) : tw Theta (conTJ N k) = conTJ N k := by
  cases k
  · exact num_con_tw N
  · exact tw_docc _

theorem sub_mulVec_zero {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (c : ℂ) (ψ : n → ℂ) :
    (A - c • 1) *ᵥ ψ = 0 ↔ A *ᵥ ψ = c • ψ := by rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]

theorem con_one (N : ℕ) (ψ : Conf Λ × Conf Λ → ℂ) :
    ((num - (N : ℂ) • 1 : Matrix (Conf Λ) (Conf Λ) ℂ) ⊗ₖ (1 : Matrix (Conf Λ) (Conf Λ) ℂ)) *ᵥ ψ = 0
      ↔ number .one *ᵥ ψ = (N : ℂ) • ψ := by
  rw [← kl_apply, map_sub, map_smul, map_one, sub_mulVec_zero, number_one, kl_apply, num]
theorem con_two (N : ℕ) (ψ : Conf Λ × Conf Λ → ℂ) :
    ((1 : Matrix (Conf Λ) (Conf Λ) ℂ) ⊗ₖ (num - (N : ℂ) • 1 : Matrix (Conf Λ) (Conf Λ) ℂ)) *ᵥ ψ = 0
      ↔ number .two *ᵥ ψ = (N : ℂ) • ψ := by
  rw [← kr_apply, map_sub, map_smul, map_one, sub_mulVec_zero, number_two, kr_apply, num]

theorem docc_one (x : Λ) : docc (bil (cc .one)) x = docc (bil cE) x ⊗ₖ 1 := by rw [bil_one, docc_map, kl_apply]
theorem docc_two (x : Λ) : docc (bil (cc .two)) x = 1 ⊗ₖ docc (bil cE) x := by rw [bil_two, docc_map, kr_apply]

theorem Sector_eq (N₁ N₂ : ℕ) : Sector Λ N₁ N₂ = VSec (con N₁) (con N₂) := by
  ext ψ
  simp only [Sector, VSec, con, Set.mem_setOf_eq, forall_const, con_one, con_two]

theorem SectorTJ_eq (N₁ N₂ : ℕ) : SectorTJ Λ N₁ N₂ = VSec (conTJ N₁) (conTJ N₂) := by
  ext ψ
  simp only [SectorTJ, Sector, VSec, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨a, b, c⟩, d⟩
    refine ⟨?_, ?_, c⟩
    · rintro (_ | x)
      · exact (con_one N₁ ψ).mpr a
      · have := d .one x; rwa [docc_one] at this
    · rintro (_ | x)
      · exact (con_two N₂ ψ).mpr b
      · have := d .two x; rwa [docc_two] at this
  · rintro ⟨a, b, c⟩
    refine ⟨⟨(con_one N₁ ψ).mp (a none), (con_two N₂ ψ).mp (b none), c⟩, ?_⟩
    rintro (_ | _) x
    · rw [docc_one]; exact a (some x)
    · rw [docc_two]; exact b (some x)

/-! ## The sectors are not empty -/

theorem VSec_nonempty {m κ : Type} [Fintype m] [DecidableEq m] {X Y : κ → Matrix m m ℂ} (p q : m)
    (hX : ∀ k, ∃ d : m → ℂ, X k = diagonal d ∧ d p = 0) (hY : ∀ k, ∃ d : m → ℂ, Y k = diagonal d ∧ d q = 0) :
    (VSec X Y).Nonempty := by
  refine ⟨vc (Matrix.single p q 1), fun k => ?_, fun k => ?_, ?_⟩
  · obtain ⟨d, hd, h0⟩ := hX k
    rw [kron_vc, vc_eq_zero, hd, transpose_one, mul_one]
    ext i j; rw [diagonal_mul]
    by_cases h : p = i
    · subst h; simp [h0]
    · simp [Matrix.single_apply, h]
  · obtain ⟨d, hd, h0⟩ := hY k
    rw [kron_vc, vc_eq_zero, hd, one_mul, diagonal_transpose]
    ext i j; rw [mul_diagonal]
    by_cases h : q = j
    · subst h; simp [h0]
    · simp [Matrix.single_apply, h]
  · rw [dot_vc, conjTranspose_single, star_one, single_mul_single_same, trace_single_eq_same, one_mul]

theorem num_con_diag (N : ℕ) (p : Conf Λ) (hp : p.1.card + p.2.card = N) :
    ∃ d : Conf Λ → ℂ, (num - (N : ℂ) • 1 : Matrix (Conf Λ) (Conf Λ) ℂ) = diagonal d ∧ d p = 0 := by
  refine ⟨fun q => ((q.1.card + q.2.card : ℕ) : ℂ) - N, ?_, by change ((p.1.card + p.2.card : ℕ) : ℂ) - N = 0; rw [hp, sub_self]⟩
  rw [num_diag]; ext q r
  by_cases h : q = r
  · subst h; simp
  · simp [h]

theorem exists_conf {N : ℕ} (h : N ≤ 2 * Fintype.card Λ) : ∃ p : Conf Λ, p.1.card + p.2.card = N := by
  rcases le_total N (Fintype.card Λ) with h1 | h1
  · obtain ⟨t, _, ht⟩ := exists_subset_card_eq (s := (univ : Finset Λ)) (n := N) (by rwa [card_univ])
    exact ⟨(t, ∅), by simp [ht]⟩
  · obtain ⟨t, _, ht⟩ := exists_subset_card_eq (s := (univ : Finset Λ)) (n := N - Fintype.card Λ) (by rw [card_univ]; omega)
    exact ⟨(univ, t), by rw [ht, card_univ]; omega⟩

theorem Sector_nonempty {N₁ N₂ : ℕ} (h₁ : N₁ ≤ 2 * Fintype.card Λ) (h₂ : N₂ ≤ 2 * Fintype.card Λ) : (Sector Λ N₁ N₂).Nonempty := by
  obtain ⟨p, hp⟩ := exists_conf h₁
  obtain ⟨q, hq⟩ := exists_conf h₂
  rw [Sector_eq]
  exact VSec_nonempty p q (fun _ => num_con_diag N₁ p hp) (fun _ => num_con_diag N₂ q hq)

theorem SectorTJ_nonempty {N₁ N₂ : ℕ} (h₁ : N₁ ≤ Fintype.card Λ) (h₂ : N₂ ≤ Fintype.card Λ) : (SectorTJ Λ N₁ N₂).Nonempty := by
  obtain ⟨S, _, hS⟩ := exists_subset_card_eq (s := (univ : Finset Λ)) (n := N₁) (by rwa [card_univ])
  obtain ⟨T, _, hT⟩ := exists_subset_card_eq (s := (univ : Finset Λ)) (n := N₂) (by rwa [card_univ])
  rw [SectorTJ_eq]
  refine VSec_nonempty (S, ∅) (T, ∅) ?_ ?_ <;> rintro (_ | x)
  · exact num_con_diag N₁ _ (by simp [hS])
  · exact ⟨_, docc_diag x, by simp⟩
  · exact num_con_diag N₂ _ (by simp [hT])
  · exact ⟨_, docc_diag x, by simp⟩

end Bilayer
