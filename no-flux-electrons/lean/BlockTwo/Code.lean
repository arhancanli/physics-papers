/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pairs.PairWord

/-!
# The code of the Fock space of three orbitals: sets of occupied modes as numbers below 64

A = `Fin 3 ×ₗ Bool` (orbital, spin); the mode `(i, s)` is the bit `2i + s`.  `scN n` is the set of the modes whose bit is set in `n`.  The matrix elements of
`a*_α a_β` are given by integer functions of the codes (`hop_code`), so that identities between 64 × 64 matrices can be decided by the kernel of Lean.
-/

open Matrix Finset GD
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section gen
variable {I : Type} [Fintype I] [LinearOrder I]
/-- The matrix elements of `a*_α a_β`. -/
theorem hop_ent (α β : I) (S T : Finset I) : ((a α)ᴴ * a β : Mat I) S T = if α ∈ S ∧ β ∈ T ∧ S.erase α = T.erase β then
    (-1) ^ ((S.erase α).filter (· < α)).card * (-1) ^ ((S.erase α).filter (· < β)).card else 0 := by
  rw [mul_apply]
  simp only [conjTranspose_apply, a_ens]
  by_cases hS : α ∈ S
  · rw [sum_eq_single (S.erase α)]
    · rw [if_neg (notMem_erase α S), insert_erase hS, if_pos rfl]
      by_cases hT : β ∈ T ∧ S.erase α = T.erase β
      · have h1 : β ∉ S.erase α := by rw [hT.2]; exact notMem_erase β T
        have h2 : insert β (S.erase α) = T := by rw [hT.2, insert_erase hT.1]
        rw [if_neg h1, if_pos h2, if_pos ⟨hS, hT⟩]; simp
      · rw [if_neg (show ¬(α ∈ S ∧ β ∈ T ∧ S.erase α = T.erase β) from fun h => hT h.2)]
        by_cases h1 : β ∈ S.erase α
        · rw [if_pos h1, mul_zero]
        · have h2 : insert β (S.erase α) ≠ T := fun e => hT ⟨e ▸ mem_insert_self _ _, by rw [← e, erase_insert h1]⟩
          rw [if_neg h1, if_neg h2, mul_zero, mul_zero]
    · intro R _ hR
      by_cases hα : α ∈ R
      · simp [hα]
      · have : insert α R ≠ S := fun e => hR (by rw [← e, erase_insert hα])
        simp [hα, this]
    · intro h; exact absurd (mem_univ _) h
  · rw [if_neg (show ¬(α ∈ S ∧ β ∈ T ∧ S.erase α = T.erase β) from fun h => hS h.1)]
    refine sum_eq_zero fun R _ => ?_
    by_cases hα : α ∈ R
    · simp [hα]
    · have : insert α R ≠ S := fun e => hS (e ▸ mem_insert_self α R)
      simp [hα, this]
end gen

abbrev Orb3 := Fin 3 ×ₗ Bool
/-- The bit of the mode. -/
def ps (α : Orb3) : ℕ := 2 * (ofLex α).1.val + (if (ofLex α).2 = true then 1 else 0)
def scN (n : ℕ) : Finset Orb3 := univ.filter fun α => n.testBit (ps α) = true
def csN (S : Finset Orb3) : ℕ := ∑ α ∈ S, 2 ^ ps α
/-- The number of bits. -/
def pc (n : ℕ) : ℕ := (List.range 6).foldr (fun p s => (if n.testBit p = true then 1 else 0) + s) 0

theorem csN_lt : ∀ S : Finset Orb3, csN S < 64 := by decide +kernel
theorem scN_csN : ∀ S : Finset Orb3, scN (csN S) = S := by decide +kernel
theorem csN_scN : ∀ i : Fin 64, csN (scN i.val) = i.val := by decide +kernel
/-- The sets of occupied modes are the numbers below 64. -/
def eS : Fin 64 ≃ Finset Orb3 where
  toFun i := scN i.val
  invFun S := ⟨csN S, csN_lt S⟩
  left_inv i := Fin.ext (csN_scN i)
  right_inv S := scN_csN S
theorem mem_scN (i : ℕ) (α : Orb3) : α ∈ scN i ↔ i.testBit (ps α) = true := by simp [scN]
theorem scN_erase : ∀ (i : Fin 64) (α : Orb3), i.val.testBit (ps α) = true → i.val - 2 ^ ps α < 64 ∧ (scN i.val).erase α = scN (i.val - 2 ^ ps α) := by decide +kernel
theorem scN_card : ∀ (i : Fin 64) (α : Orb3), ((scN i.val).filter (· < α)).card = pc (i.val % 2 ^ ps α) := by decide +kernel
theorem scN_inj {i j : ℕ} (hi : i < 64) (hj : j < 64) : scN i = scN j ↔ i = j := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg csN h; rwa [csN_scN ⟨i, hi⟩, csN_scN ⟨j, hj⟩] at this

/-- The matrix elements of `a*_α a_β` in the code, `p, q` the bits of `α, β`. -/
def Hz (p q i j : ℕ) : ℤ := if i.testBit p = true then (if j.testBit q = true then (if i - 2 ^ p = j - 2 ^ q then (-1) ^ (pc ((i - 2 ^ p) % 2 ^ p) + pc ((i - 2 ^ p) % 2 ^ q)) else 0) else 0) else 0
theorem hop_code (α β : Orb3) (i j : Fin 64) : ((a α)ᴴ * a β : Mat Orb3) (eS i) (eS j) = (Hz (ps α) (ps β) i.val j.val : ℂ) := by
  show ((a α)ᴴ * a β : Mat Orb3) (scN i.val) (scN j.val) = _
  rw [hop_ent]; unfold Hz
  by_cases h1 : i.val.testBit (ps α) = true
  · by_cases h2 : j.val.testBit (ps β) = true
    · obtain ⟨l1, e1⟩ := scN_erase i α h1; obtain ⟨l2, e2⟩ := scN_erase j β h2
      have cα : ((scN (i.val - 2 ^ ps α)).filter (· < α)).card = pc ((i.val - 2 ^ ps α) % 2 ^ ps α) := scN_card ⟨_, l1⟩ α
      have cβ : ((scN (i.val - 2 ^ ps α)).filter (· < β)).card = pc ((i.val - 2 ^ ps α) % 2 ^ ps β) := scN_card ⟨_, l1⟩ β
      rw [if_pos h1, if_pos h2]
      by_cases h3 : i.val - 2 ^ ps α = j.val - 2 ^ ps β
      · have c : α ∈ scN i.val ∧ β ∈ scN j.val ∧ (scN i.val).erase α = (scN j.val).erase β := ⟨(mem_scN _ _).2 h1, (mem_scN _ _).2 h2, by rw [e1, e2, h3]⟩
        rw [if_pos c, if_pos h3, e1, cα, cβ]; push_cast; rw [pow_add]
      · have c : ¬(α ∈ scN i.val ∧ β ∈ scN j.val ∧ (scN i.val).erase α = (scN j.val).erase β) := fun h => h3 ((scN_inj l1 l2).1 (by rw [← e1, ← e2]; exact h.2.2))
        rw [if_neg c, if_neg h3]; simp
    · have c : ¬(α ∈ scN i.val ∧ β ∈ scN j.val ∧ (scN i.val).erase α = (scN j.val).erase β) := fun h => h2 ((mem_scN _ _).1 h.2.1)
      rw [if_pos h1, if_neg h2, if_neg c]; simp
  · have c : ¬(α ∈ scN i.val ∧ β ∈ scN j.val ∧ (scN i.val).erase α = (scN j.val).erase β) := fun h => h1 ((mem_scN _ _).1 h.1)
    rw [if_neg h1, if_neg c]; simp

/-- A vector with integer (or rational) components in the code. -/
def Ve (f : ℕ → ℚ) : Finset Orb3 → ℂ := fun S => ((f (csN S) : ℚ) : ℂ)
theorem Ve_eS (f : ℕ → ℚ) (i : Fin 64) : Ve f (eS i) = ((f i.val : ℚ) : ℂ) := by unfold Ve; rw [show csN (eS i) = i.val from csN_scN i]
theorem sum_eS {M : Type} [AddCommMonoid M] (F : Finset Orb3 → M) : ∑ S, F S = ∑ i : Fin 64, F (eS i) := (Equiv.sum_comp eS F).symm
theorem Ve_dot (f g : ℕ → ℚ) : star (Ve f) ⬝ᵥ Ve g = ((∑ i : Fin 64, f i.val * g i.val : ℚ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply]; rw [sum_eS]
  simp only [Ve_eS]; push_cast
  exact sum_congr rfl fun i _ => by rw [RCLike.star_def]; simp

/-- The action of a letter in the code. -/
def az (p : ℕ) (f : ℕ → ℚ) (i : ℕ) : ℚ := if i.testBit p = true then 0 else (-1) ^ pc (i % 2 ^ p) * f (i + 2 ^ p)
theorem csN_ins : ∀ (i : Fin 64) (α : Orb3), i.val.testBit (ps α) = false → csN (insert α (scN i.val)) = i.val + 2 ^ ps α := by decide +kernel
theorem a_Ve (α : Orb3) (f : ℕ → ℚ) : a α *ᵥ Ve f = Ve (az (ps α) f) := by
  funext S
  obtain ⟨i, rfl⟩ := eS.surjective S
  rw [Ve_eS, a_act]
  show (if α ∈ scN i.val then (0 : ℂ) else (-1) ^ ((scN i.val).filter (· < α)).card * Ve f (insert α (scN i.val))) = _
  rw [scN_card]; unfold az
  by_cases h : i.val.testBit (ps α) = true
  · rw [if_pos (show α ∈ scN i.val from (mem_scN _ _).2 h), if_pos h]; simp
  · rw [if_neg (show ¬ α ∈ scN i.val from fun e => h ((mem_scN _ _).1 e)), if_neg h]; unfold Ve; rw [csN_ins i α (by simpa using h)]; push_cast <;> rfl
end EF
