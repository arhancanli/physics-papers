/-
Copyright (c) 2027 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BPFock
import BPMirror

/-!
# Two layers of electrons

Everything is defined from the annihilation operators `cc l x s` (layer `l`, site `x`, spin `s`); `cc_car` proves that all of them, in
both layers, satisfy the canonical anticommutation relations.  `Ham` is the Hamiltonian

`h(layer 1) + h(layer 2) + ∑_x (J_x S_x1·S_x2 + W_x n_x1 n_x2)`,
`h = ∑ A_xy c*_xs c_ys + ∑ U_x n_x↑ n_x↓ + ∑ K_xy S_x·S_y + ∑ V_xy n_x n_y`.

No electron moves between the layers.  `Ham_eq` writes it on the tensor product of the two layers.
-/

open Matrix Finset
open scoped ComplexConjugate Kronecker

namespace Bilayer
open NoChargedOrder

section operators
variable {Λ n : Type} [Fintype n]

/-- Families of operators `c*_{xs} c_{yt}`. -/
abbrev Bil (Λ n : Type) := Λ → Spin → Λ → Spin → Matrix n n ℂ

/-- `c*_{xs} c_{yt}`. -/
def bil (c : Λ → Spin → Matrix n n ℂ) : Bil Λ n := fun x s y t => (c x s)ᴴ * c y t

/-- The number of electrons at the site `x`. -/
def dens (B : Bil Λ n) (x : Λ) : Matrix n n ℂ := ∑ s, B x s x s

/-- `n_{x↑} n_{x↓}`. -/
def docc (B : Bil Λ n) (x : Λ) : Matrix n n ℂ := B x .up x .up * B x .dn x .dn

/-- The Pauli matrices. -/
def pauli : Fin 3 → Spin → Spin → ℂ
  | 0, .up, .dn => 1
  | 0, .dn, .up => 1
  | 1, .up, .dn => -Complex.I
  | 1, .dn, .up => Complex.I
  | 2, .up, .up => 1
  | 2, .dn, .dn => -1
  | _, _, _ => 0

/-- The component `a` of the spin at the site `x`: `1/2 ∑ σ^a_{st} c*_{xs} c_{xt}`. -/
noncomputable def spin (B : Bil Λ n) (a : Fin 3) (x : Λ) : Matrix n n ℂ := (1 / 2 : ℂ) • ∑ s, ∑ t, pauli a s t • B x s x t

/-- The coupling constants. -/
structure Params (Λ : Type) where
  /-- hopping amplitudes; the diagonal is a site energy -/
  A : Λ → Λ → ℝ
  /-- on-site interaction, any sign -/
  U : Λ → ℝ
  /-- exchange inside a layer, any sign -/
  K : Λ → Λ → ℝ
  /-- density interaction inside a layer, any sign -/
  V : Λ → Λ → ℝ
  /-- exchange between the layers -/
  J : Λ → ℝ
  /-- density interaction between the layers -/
  W : Λ → ℝ

/-- Real symmetric couplings in the layers; antiferromagnetic exchange and no repulsion between them. -/
structure Params.Good (p : Params Λ) : Prop where
  A_symm : ∀ x y, p.A x y = p.A y x
  K_symm : ∀ x y, p.K x y = p.K y x
  V_symm : ∀ x y, p.V x y = p.V y x
  J_nonneg : ∀ x, 0 ≤ p.J x
  W_nonpos : ∀ x, p.W x ≤ 0

variable [Fintype Λ]

/-- The Hamiltonian of one layer. -/
noncomputable def layerHam (p : Params Λ) (B : Bil Λ n) : Matrix n n ℂ :=
  (∑ x, ∑ y, (p.A x y : ℂ) • ∑ s, B x s y s) + (∑ x, (p.U x : ℂ) • docc B x)
    + (∑ x, ∑ y, (p.K x y : ℂ) • ∑ a, spin B a x * spin B a y) + ∑ x, ∑ y, (p.V x y : ℂ) • (dens B x * dens B y)

end operators

section maps
variable {Λ m n : Type} [Fintype Λ] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem dens_map (f : Matrix m m ℂ →ₐ[ℂ] Matrix n n ℂ) (B : Bil Λ m) (x : Λ) :
    dens (fun x s y t => f (B x s y t)) x = f (dens B x) := by simp [dens, map_sum]
theorem docc_map (f : Matrix m m ℂ →ₐ[ℂ] Matrix n n ℂ) (B : Bil Λ m) (x : Λ) :
    docc (fun x s y t => f (B x s y t)) x = f (docc B x) := by simp [docc]
theorem spin_map (f : Matrix m m ℂ →ₐ[ℂ] Matrix n n ℂ) (B : Bil Λ m) (a : Fin 3) (x : Λ) :
    spin (fun x s y t => f (B x s y t)) a x = f (spin B a x) := by simp only [spin, map_smul, map_sum]
theorem layerHam_map (f : Matrix m m ℂ →ₐ[ℂ] Matrix n n ℂ) (p : Params Λ) (B : Bil Λ m) :
    layerHam p (fun x s y t => f (B x s y t)) = f (layerHam p B) := by
  simp only [layerHam, dens_map, docc_map, spin_map, map_add, map_sum, map_smul, map_mul]

/-- `A ↦ A ⊗ 1`. -/
def kl : Matrix m m ℂ →ₐ[ℂ] Matrix (m × m) (m × m) ℂ :=
  AlgHom.ofLinearMap { toFun := fun A => A ⊗ₖ 1, map_add' := fun A B => add_kronecker A B 1, map_smul' := fun r A => smul_kronecker r A 1 }
    one_kronecker_one (fun A B => by change (A * B) ⊗ₖ 1 = A ⊗ₖ 1 * B ⊗ₖ 1; rw [← mul_kronecker_mul, one_mul])

/-- `B ↦ 1 ⊗ B`. -/
def kr : Matrix m m ℂ →ₐ[ℂ] Matrix (m × m) (m × m) ℂ :=
  AlgHom.ofLinearMap { toFun := fun A => 1 ⊗ₖ A, map_add' := fun A B => kronecker_add 1 A B, map_smul' := fun r A => kronecker_smul r 1 A }
    one_kronecker_one (fun A B => by change 1 ⊗ₖ (A * B) = 1 ⊗ₖ A * 1 ⊗ₖ B; rw [← mul_kronecker_mul, one_mul])

theorem kl_apply (A : Matrix m m ℂ) : kl A = A ⊗ₖ 1 := rfl
theorem kr_apply (A : Matrix m m ℂ) : kr A = 1 ⊗ₖ A := rfl
theorem kl_mul_kr (A B : Matrix m m ℂ) : kl A * kr B = A ⊗ₖ B := by rw [kl_apply, kr_apply, ← mul_kronecker_mul, one_mul, mul_one]

end maps

variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

/-- The two layers. -/
inductive Layer | one | two
  deriving DecidableEq

/-- `(-1)^(number of electrons)` of one layer. -/
def Par : Matrix (Conf Λ) (Conf Λ) ℂ := par ⊗ₖ par

/-- The annihilation operators of the electrons of the two layers. -/
def cc : Layer → Λ → Spin → Matrix (Conf Λ × Conf Λ) (Conf Λ × Conf Λ) ℂ
  | .one => fun x s => cE x s ⊗ₖ 1
  | .two => fun x s => Par ⊗ₖ cE x s

theorem Par_star : (Par : Matrix (Conf Λ) (Conf Λ) ℂ)ᴴ = Par := by rw [Par, conjTranspose_kronecker, par_star]
theorem Par_sq : (Par : Matrix (Conf Λ) (Conf Λ) ℂ) * Par = 1 := by rw [Par, ← mul_kronecker_mul, par_sq, one_kronecker_one]

theorem Par_cE (x : Λ) (s : Spin) : cE x s * Par + Par * cE x s = 0 := by
  have h := par_fa x
  cases s
  · rw [cE, Par, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, ← add_kronecker, add_comm, h, zero_kronecker]
  · rw [cE, Par, ← mul_kronecker_mul, ← mul_kronecker_mul, ← kronecker_add, add_comm, h, kronecker_zero]

theorem Par_cE_star (x : Λ) (s : Spin) : (cE x s)ᴴ * Par + Par * (cE x s)ᴴ = 0 := by
  have := congrArg conjTranspose (Par_cE x s)
  rwa [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, Par_star, conjTranspose_zero, add_comm] at this

/-- **All electrons of the two layers satisfy the canonical anticommutation relations.** -/
theorem cc_car [DecidableEq (Λ × Layer)] :
    CAR (fun (z : Λ × Layer) s => cc z.2 z.1 s) (fun (z : Λ × Layer) s => (cc z.2 z.1 s)ᴴ) := by
  have h := (car : CAR (cE : Λ → Spin → Matrix (Conf Λ) (Conf Λ) ℂ) dE)
  have hP : ∀ {a b : Matrix (Conf Λ) (Conf Λ) ℂ}, a * Par + Par * a = 0 →
      (a ⊗ₖ (1 : Matrix (Conf Λ) (Conf Λ) ℂ)) * (Par ⊗ₖ b) + (Par ⊗ₖ b) * (a ⊗ₖ 1) = 0 := fun h => by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, ← add_kronecker, h, zero_kronecker]
  have s1 : ∀ (x : Λ) s, (cc .one x s)ᴴ = (cE x s)ᴴ ⊗ₖ 1 := fun x s => by
    rw [cc, conjTranspose_kronecker, conjTranspose_one]
  have s2 : ∀ (x : Λ) s, (cc .two x s)ᴴ = Par ⊗ₖ (cE x s)ᴴ := fun x s => by rw [cc, conjTranspose_kronecker, Par_star]
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨x, l⟩ s ⟨y, k⟩ t <;> cases l <;> cases k <;> dsimp only
  · rw [cc, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, ← add_kronecker, h.cc, zero_kronecker]
  · exact hP (Par_cE x s)
  · rw [add_comm]; exact hP (Par_cE y t)
  · rw [cc, ← mul_kronecker_mul, ← mul_kronecker_mul, Par_sq, ← kronecker_add, h.cc, kronecker_zero]
  · rw [s1, s1, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, ← add_kronecker]
    exact (congrArg (· ⊗ₖ 1) (h.dd x s y t)).trans (zero_kronecker _)
  · rw [s1, s2]; exact hP (Par_cE_star x s)
  · rw [s1, s2, add_comm]; exact hP (Par_cE_star y t)
  · rw [s2, s2, ← mul_kronecker_mul, ← mul_kronecker_mul, Par_sq, ← kronecker_add]
    exact (congrArg (1 ⊗ₖ ·) (h.dd x s y t)).trans (kronecker_zero _)
  · rw [s1, cc, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, ← add_kronecker]
    refine (congrArg (· ⊗ₖ 1) (h.cd x s y t)).trans ?_
    by_cases e : x = y ∧ s = t <;> simp [e]
  · rw [s2, show cc Layer.one x s = cE x s ⊗ₖ 1 from rfl, hP (Par_cE x s)]; simp
  · rw [s1, show cc Layer.two x s = Par ⊗ₖ cE x s from rfl, add_comm, hP (Par_cE_star y t)]; simp
  · rw [s2, cc, ← mul_kronecker_mul, ← mul_kronecker_mul, Par_sq, ← kronecker_add]
    refine (congrArg (1 ⊗ₖ ·) (h.cd x s y t)).trans ?_
    by_cases e : x = y ∧ s = t <;> simp [e]

/-- The Hamiltonian of the two layers. -/
noncomputable def Ham (p : Params Λ) : Matrix (Conf Λ × Conf Λ) (Conf Λ × Conf Λ) ℂ :=
  layerHam p (bil (cc .one)) + layerHam p (bil (cc .two))
    + ∑ x, ((p.J x : ℂ) • (∑ a, spin (bil (cc .one)) a x * spin (bil (cc .two)) a x)
        + (p.W x : ℂ) • (dens (bil (cc .one)) x * dens (bil (cc .two)) x))

/-- The number of electrons in the layer `l`. -/
def number (l : Layer) : Matrix (Conf Λ × Conf Λ) (Conf Λ × Conf Λ) ℂ := ∑ x : Λ, dens (bil (cc l)) x

/-- Normalised states with `N₁` electrons in layer 1 and `N₂` in layer 2. -/
def Sector (Λ : Type) [LinearOrder Λ] [Fintype Λ] (N₁ N₂ : ℕ) : Set (Conf Λ × Conf Λ → ℂ) :=
  {ψ | number .one *ᵥ ψ = (N₁ : ℂ) • ψ ∧ number .two *ᵥ ψ = (N₂ : ℂ) • ψ ∧ star ψ ⬝ᵥ ψ = 1}

/-- The same without doubly occupied sites (the states of `t-J` layers). -/
def SectorTJ (Λ : Type) [LinearOrder Λ] [Fintype Λ] (N₁ N₂ : ℕ) : Set (Conf Λ × Conf Λ → ℂ) :=
  {ψ | ψ ∈ Sector Λ N₁ N₂ ∧ ∀ (l : Layer) (x : Λ), docc (bil (cc l)) x *ᵥ ψ = 0}

/-- **The lowest energy with `N₁` and `N₂` electrons in the two layers.** -/
noncomputable def energy (p : Params Λ) (N₁ N₂ : ℕ) : ℝ := lowest (Ham p) (Sector Λ N₁ N₂)

/-- The lowest energy without doubly occupied sites. -/
noncomputable def energyTJ (p : Params Λ) (N₁ N₂ : ℕ) : ℝ := lowest (Ham p) (SectorTJ Λ N₁ N₂)

/-! ## The tensor form -/

theorem bil_one : bil (cc .one : Λ → Spin → _) = fun x s y t => kl (bil cE x s y t) := by
  funext x s y t
  rw [bil, cc, conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, one_mul, kl_apply, bil]

theorem bil_two : bil (cc .two : Λ → Spin → _) = fun x s y t => kr (bil cE x s y t) := by
  funext x s y t
  rw [bil, cc, conjTranspose_kronecker, ← mul_kronecker_mul, Par_star, Par_sq, kr_apply, bil]

/-- Coupled operators: `none` is the density, `some a` a component of the spin. -/
noncomputable def cOp : Λ × Option (Fin 3) → Matrix (Conf Λ) (Conf Λ) ℂ
  | (x, none) => dens (bil cE) x
  | (x, some a) => spin (bil cE) a x

/-- Their coupling constants. -/
def cConst (p : Params Λ) : Λ × Option (Fin 3) → ℝ
  | (x, none) => p.W x
  | (x, some _) => p.J x

theorem Ham_eq (p : Params Λ) : Ham p = H2 (layerHam p (bil cE)) (cConst p) cOp := by
  rw [Ham, H2, bil_one, bil_two, layerHam_map, layerHam_map, kl_apply, kr_apply, Fintype.sum_prod_type]
  refine congrArg _ (sum_congr rfl fun x _ => ?_)
  simp only [Fintype.sum_option, cConst, cOp, spin_map, dens_map, kl_mul_kr, smul_sum]
  rw [add_comm]

theorem number_one : (number .one : Matrix (Conf Λ × Conf Λ) _ ℂ) = (∑ x, dens (bil cE) x) ⊗ₖ 1 := by
  rw [number, bil_one, ← kl_apply, map_sum]; simp only [dens_map]
theorem number_two : (number .two : Matrix (Conf Λ × Conf Λ) _ ℂ) = 1 ⊗ₖ (∑ x, dens (bil cE) x) := by
  rw [number, bil_two, ← kr_apply, map_sum]; simp only [dens_map]

end Bilayer
