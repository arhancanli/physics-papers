/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.BlockTorus

/-!
# Block (III) of the paper: five orbitals in a pentagon at every lattice point, hopping and on-site attraction only

Orbitals `i ∈ ℤ/5`, spin `s`; hopping `t σ_ij` inside a point, `σ = +1` on the sides, `-1` on the diagonals; attraction `U`; contact orbital
`a_s = ∑_i c_{i,s}`; hopping `lam` between the points with the reference signs.  `x ↦ 2x` reverses `σ`, so the block is particle-hole symmetric.
`modelA_diamagnetic`: no gauge field lowers the energy, for all real `t, U`, all `lam ≥ 0`, every even torus.
-/

open Matrix Finset
open scoped ComplexConjugate

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF.ModelA

abbrev Orb := Fin 5 ×ₗ Bool
/-- `σ_ij`: `1` on the sides of the pentagon, `-1` on the diagonals, `0` for `i = j`. -/
def sgI (i j : Fin 5) : ℤ := if j = i + 1 ∨ i = j + 1 then 1 else if i = j then 0 else -1
theorem sgI_two : ∀ i j, sgI (2 * i) (2 * j) = - sgI i j := by decide
theorem sgI_symm : ∀ i j, sgI j i = sgI i j := by decide
theorem sgI_self : ∀ i, sgI i i = 0 := by decide

/-- The block operator `-t ∑_{s,i,j} σ_ij c*_{i,s} c_{j,s} - U ∑_i (n_{i,up} - 1/2)(n_{i,dn} - 1/2)`. -/
def κA (t U : ℝ) : FreeAlgebra ℝ (Orb × Orb) :=
  -(t • ∑ s, ∑ i, ∑ j, (sgI i j : ℝ) • FreeAlgebra.ι ℝ ((toLex (i, s), toLex (j, s)) : Orb × Orb))
    - U • ∑ i, (FreeAlgebra.ι ℝ ((toLex (i, true), toLex (i, true)) : Orb × Orb) - (1 / 2 : ℝ) • 1)
        * (FreeAlgebra.ι ℝ ((toLex (i, false), toLex (i, false)) : Orb × Orb) - (1 / 2 : ℝ) • 1)

/-- The renaming `(i, s) ↦ (2 i, s)`. -/
def f (α : Orb) : Orb := toLex (2 * (ofLex α).1, (ofLex α).2)
def g (α : Orb) : Orb := toLex (3 * (ofLex α).1, (ofLex α).2)
theorem fg (α : Orb) : f (g α) = α := by
  obtain ⟨i, s⟩ := α
  exact congrArg (fun k => toLex (k, s)) ((by decide : ∀ i : Fin 5, 2 * (3 * i) = i) i)
theorem gf (α : Orb) : g (f α) = α := by
  obtain ⟨i, s⟩ := α
  exact congrArg (fun k => toLex (k, s)) ((by decide : ∀ i : Fin 5, 3 * (2 * i) = i) i)
theorem f_iff (α β : Orb) : β = f α ↔ α = g β := ⟨fun h => by rw [h, gf], fun h => by rw [h, fg]⟩
def RA : Matrix Orb Orb ℝ := Matrix.of fun α β => if β = f α then 1 else 0
def ωA (τ : Bool) (α : Orb) : ℝ := if (ofLex α).2 = τ then 1 else 0

theorem RA_orth : RA * RAᵀ = 1 := by
  ext α β
  rw [mul_apply, sum_eq_single (f α)]
  · by_cases h : α = β
    · subst h; simp [RA]
    · have h1 : f α ≠ f β := fun e => h (by rw [← gf α, e, gf])
      simp [RA, h, h1]
  · intro γ _ hγ; simp [RA, hγ]
  · intro h; exact absurd (mem_univ _) h
theorem ωA_fix (τ : Bool) (β : Orb) : ∑ α, ωA τ α * RA α β = ωA τ β := by
  rw [sum_eq_single (g β)]
  · have h1 : β = f (g β) := (fg β).symm
    have h2 : RA (g β) β = 1 := by unfold RA; rw [of_apply, ite_eq_left h1]
    rw [h2, mul_one]; rfl
  · intro γ _ hγ
    have h2 : RA γ β = 0 := by unfold RA; rw [of_apply, ite_eq_right fun e => hγ ((f_iff _ _).1 e)]
    rw [h2, mul_zero]
  · intro h; exact absurd (mem_univ _) h

section rep
variable {m : Type} [Fintype m] [DecidableEq m]

theorem blk_κA (t U : ℝ) (c : Orb → Matrix m m ℂ) : blk c (κA t U)
    = -(t • ∑ s, ∑ i, ∑ j, (sgI i j : ℝ) • ((c (toLex (i, s)))ᴴ * c (toLex (j, s))))
      - U • ∑ i, ((c (toLex (i, true)))ᴴ * c (toLex (i, true)) - (1 / 2 : ℝ) • 1) * ((c (toLex (i, false)))ᴴ * c (toLex (i, false)) - (1 / 2 : ℝ) • 1) := by
  unfold κA blk
  simp only [map_sub, map_neg, map_smul, map_sum, map_mul, map_one, FreeAlgebra.lift_ι_apply]

variable {c : Orb → Matrix m m ℂ}
theorem num_comm (h : CARf c) {α β : Orb} (hαβ : α ≠ β) : Commute ((c α)ᴴ * c α) ((c β)ᴴ * c β) := by
  have h1 : c α * (c β)ᴴ = -((c β)ᴴ * c α) := eq_neg_of_add_eq_zero_left (by rw [h.cd, ite_eq_right hαβ])
  have h1' : c β * (c α)ᴴ = -((c α)ᴴ * c β) := eq_neg_of_add_eq_zero_left (by rw [h.cd, ite_eq_right hαβ.symm])
  have h2 : (c α)ᴴ * (c β)ᴴ = -((c β)ᴴ * (c α)ᴴ) := by
    have := congrArg conjTranspose (h.cc β α)
    rwa [conjTranspose_neg, conjTranspose_mul, conjTranspose_mul] at this
  exact Commute.mul_right (comm_of_anti h2 h1) (comm_of_anti (by rw [h1', neg_neg]) (h.cc α β))

theorem κA_herm (t U : ℝ) : Herm (κA t U) := by
  intro m _ _ c h
  rw [blk_κA, conjTranspose_sub, conjTranspose_neg, conjTranspose_smul, conjTranspose_smul, star_trivial, star_trivial, conjTranspose_sum,
    conjTranspose_sum]
  congr 2
  · congr 1
    refine sum_congr rfl fun s _ => ?_
    rw [conjTranspose_sum, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [conjTranspose_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, star_trivial, sgI_symm]
  · refine sum_congr rfl fun i _ => ?_
    have hn : ∀ s, ((c (toLex (i, s)))ᴴ * c (toLex (i, s)) - (1 / 2 : ℝ) • (1 : Matrix m m ℂ))ᴴ = (c (toLex (i, s)))ᴴ * c (toLex (i, s)) - (1 / 2 : ℝ) • 1 :=
      fun s => by rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul, conjTranspose_one, star_trivial]
    rw [conjTranspose_mul, hn, hn]
    have h1 := num_comm h (α := toLex (i, false)) (β := toLex (i, true)) (by simp)
    exact ((h1.sub_right ((Commute.one_right _).smul_right _)).sub_left (((Commute.one_left _).smul_left _))).eq

theorem κA_ph (t U : ℝ) : PHsym RA (κA t U) := by
  intro m _ _ c h
  have e1 : (fun α => ∑ β, (RA α β : ℂ) • (c β)ᴴ) = fun α => (c (f α))ᴴ := funext fun α => by
    rw [sum_eq_single (f α)]
    · simp [RA]
    · intro β _ hβ; simp [RA, hβ]
    · intro h; exact absurd (mem_univ _) h
  let two : Fin 5 ≃ Fin 5 := ⟨fun i => 2 * i, fun i => 3 * i, by decide, by decide⟩
  rw [e1, blk_κA, blk_κA]
  simp only [conjTranspose_conjTranspose]
  congr 2
  · congr 1
    refine sum_congr rfl fun s _ => ?_
    have e2 : ∀ i j : Fin 5, (sgI i j : ℝ) • (c (f (toLex (i, s))) * (c (f (toLex (j, s))))ᴴ)
        = (sgI (two j) (two i) : ℝ) • ((c (toLex (two j, s)))ᴴ * c (toLex (two i, s))) := fun i j => by
      show (sgI i j : ℝ) • (c (toLex (2 * i, s)) * (c (toLex (2 * j, s)))ᴴ) = (sgI (2 * j) (2 * i) : ℝ) • ((c (toLex (2 * j, s)))ᴴ * c (toLex (2 * i, s)))
      by_cases hij : i = j
      · subst hij; rw [sgI_self, sgI_self]; simp
      · have h3 : (toLex (2 * i, s) : Orb) ≠ toLex (2 * j, s) := fun e => hij (two.injective (congrArg (fun z => (ofLex z).1) e))
        have h4 : c (toLex (2 * i, s)) * (c (toLex (2 * j, s)))ᴴ = -((c (toLex (2 * j, s)))ᴴ * c (toLex (2 * i, s))) :=
          eq_neg_of_add_eq_zero_left (by rw [h.cd, ite_eq_right h3])
        rw [h4, sgI_two, sgI_symm, smul_neg, Int.cast_neg, neg_smul]
    simp only [e2]
    rw [sum_comm, Equiv.sum_comp two fun j => ∑ i, (sgI j (two i) : ℝ) • ((c (toLex (j, s)))ᴴ * c (toLex (two i, s)))]
    exact sum_congr rfl fun j _ => Equiv.sum_comp two fun i => (sgI j i : ℝ) • ((c (toLex (j, s)))ᴴ * c (toLex (i, s)))
  · have e3 : ∀ (i : Fin 5) (s : Bool), c (f (toLex (i, s))) * (c (f (toLex (i, s))))ᴴ - (1 / 2 : ℝ) • (1 : Matrix m m ℂ)
        = -((c (toLex (two i, s)))ᴴ * c (toLex (two i, s)) - (1 / 2 : ℝ) • 1) := fun i s => by
      have h5 := h.cd (toLex (2 * i, s)) (toLex (2 * i, s))
      rw [ite_eq_left rfl] at h5
      have h6 : (1 : Matrix m m ℂ) = (1 / 2 : ℝ) • 1 + (1 / 2 : ℝ) • 1 := by rw [← add_smul]; norm_num
      show c (toLex (2 * i, s)) * (c (toLex (2 * i, s)))ᴴ - _ = -((c (toLex (2 * i, s)))ᴴ * c (toLex (2 * i, s)) - _)
      rw [eq_sub_of_add_eq h5]
      nth_rewrite 1 [h6]; abel
    simp only [e3, neg_mul_neg]
    exact Equiv.sum_comp two fun i => ((c (toLex (i, true)))ᴴ * c (toLex (i, true)) - (1 / 2 : ℝ) • 1) * ((c (toLex (i, false)))ᴴ * c (toLex (i, false)) - (1 / 2 : ℝ) • 1)
end rep

open GD in
/-- **Model A: no gauge field lowers the energy.** -/
theorem modelA_diamagnetic {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)] (t U : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (𝒜 : Bnd L → ℝ) {E₀ E : ℝ}
    (h₀ : XYT.IsLowest (HA (L := L) (κA t U) ωA (fun _ => lam) 0) E₀) (h : XYT.IsLowest (HA (κA t U) ωA (fun _ => lam) 𝒜) E) : E₀ ≤ E :=
  block_diamagnetic (κA_herm t U) RA_orth (κA_ph t U) ωA_fix (fun _ => hlam) 𝒜 h₀ h
end EF.ModelA
