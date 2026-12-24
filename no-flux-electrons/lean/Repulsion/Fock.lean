/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pairs.Mirror
import BlockTwo.Integrals
import BlockTwo.Block

/-!
# The states of a block with five sites as numbers below 1024
The bit `2 i + s` of the number is the mode (site `i`, spin `s`; `s = 1`: up).  `Hz p q i j`: matrix elements of `c*_p c_q`; `az p f`: the action of `c_p`; `hz p q f`: the action of `c*_p c_q`.
-/

open Matrix Finset GD EF
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace RB

abbrev Orb5 := Fin 5 ×ₗ Bool
/-- The bit of the mode. -/
def ps (α : Orb5) : ℕ := 2 * (ofLex α).1.val + (if (ofLex α).2 = true then 1 else 0)
def scN (n : ℕ) : Finset Orb5 := univ.filter fun α => n.testBit (ps α) = true
def csN (S : Finset Orb5) : ℕ := ∑ α ∈ S, 2 ^ ps α
/-- The number of bits. -/
def pc (n : ℕ) : ℕ := (List.range 10).foldr (fun p s => (if n.testBit p = true then 1 else 0) + s) 0

theorem ps_lt (α : Orb5) : ps α < 10 := by revert α; decide +kernel
theorem ps_inj : ∀ α β : Orb5, ps α = ps β → α = β := by decide +kernel
theorem csN_scN : ∀ i : Fin 1024, csN (scN i.val) = i.val := by decide +kernel
theorem scN_bij : Function.Bijective fun i : Fin 1024 => scN i.val := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j h => Fin.ext ?_, ?_⟩
  · have := congrArg csN h; dsimp only at this; rwa [csN_scN, csN_scN] at this
  · rw [Fintype.card_finset]; simp [Orb5]
theorem scN_csN (S : Finset Orb5) : scN (csN S) = S := by
  obtain ⟨i, rfl⟩ := scN_bij.2 S; dsimp only; rw [csN_scN]
theorem csN_lt (S : Finset Orb5) : csN S < 1024 := by
  obtain ⟨i, rfl⟩ := scN_bij.2 S; dsimp only; rw [csN_scN]; exact i.isLt
/-- The sets of occupied modes are the numbers below 1024. -/
def eS : Fin 1024 ≃ Finset Orb5 where
  toFun i := scN i.val
  invFun S := ⟨csN S, csN_lt S⟩
  left_inv i := Fin.ext (csN_scN i)
  right_inv S := scN_csN S
theorem mem_scN (i : ℕ) (α : Orb5) : α ∈ scN i ↔ i.testBit (ps α) = true := by simp [scN]
theorem bit_sub : ∀ (i : Fin 1024) (p : Fin 10), i.val.testBit p.val = true → i.val - 2 ^ p.val < 1024 ∧ ∀ q : Fin 10, (i.val - 2 ^ p.val).testBit q.val = if q = p then false else i.val.testBit q.val := by decide +kernel
theorem bit_add : ∀ (i : Fin 1024) (p : Fin 10), i.val.testBit p.val = false → i.val + 2 ^ p.val < 1024 ∧ ∀ q : Fin 10, (i.val + 2 ^ p.val).testBit q.val = if q = p then true else i.val.testBit q.val := by decide +kernel
theorem scN_erase (i : Fin 1024) (α : Orb5) (h : i.val.testBit (ps α) = true) : i.val - 2 ^ ps α < 1024 ∧ (scN i.val).erase α = scN (i.val - 2 ^ ps α) := by
  have h1 := bit_sub i ⟨ps α, ps_lt α⟩ h
  refine ⟨h1.1, ?_⟩
  ext β
  have h2 := h1.2 ⟨ps β, ps_lt β⟩
  dsimp only at h2
  rw [mem_erase, mem_scN, mem_scN, h2]
  by_cases e : β = α
  · subst e; simp
  · have : ¬ (⟨ps β, ps_lt β⟩ : Fin 10) = ⟨ps α, ps_lt α⟩ := fun e' => e (ps_inj _ _ (congrArg Fin.val e'))
    rw [if_neg this]; simp [e]
theorem scN_ins (i : Fin 1024) (α : Orb5) (h : i.val.testBit (ps α) = false) : i.val + 2 ^ ps α < 1024 ∧ insert α (scN i.val) = scN (i.val + 2 ^ ps α) := by
  have h1 := bit_add i ⟨ps α, ps_lt α⟩ h
  refine ⟨h1.1, ?_⟩
  ext β
  have h2 := h1.2 ⟨ps β, ps_lt β⟩
  dsimp only at h2
  rw [mem_insert, mem_scN, mem_scN, h2]
  by_cases e : β = α
  · subst e; simp
  · have : ¬ (⟨ps β, ps_lt β⟩ : Fin 10) = ⟨ps α, ps_lt α⟩ := fun e' => e (ps_inj _ _ (congrArg Fin.val e'))
    rw [if_neg this]; simp [e]
theorem card_scN : ∀ i : Fin 1024, (scN i.val).card = pc i.val := by decide +kernel
theorem scN_card : ∀ (i : Fin 1024) (α : Orb5), ((scN i.val).filter (· < α)).card = pc (i.val % 2 ^ ps α) := by decide +kernel
theorem scN_inj {i j : ℕ} (hi : i < 1024) (hj : j < 1024) : scN i = scN j ↔ i = j := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg csN h; rwa [csN_scN ⟨i, hi⟩, csN_scN ⟨j, hj⟩] at this

/-- The matrix elements of `a*_α a_β` in the code, `p, q` the bits of `α, β`. -/
def Hz (p q i j : ℕ) : ℤ := if i.testBit p = true then (if j.testBit q = true then (if i - 2 ^ p = j - 2 ^ q then (-1) ^ (pc ((i - 2 ^ p) % 2 ^ p) + pc ((i - 2 ^ p) % 2 ^ q)) else 0) else 0) else 0
theorem hop_code (α β : Orb5) (i j : Fin 1024) : ((a α)ᴴ * a β : Mat Orb5) (eS i) (eS j) = (Hz (ps α) (ps β) i.val j.val : ℂ) := by
  show ((a α)ᴴ * a β : Mat Orb5) (scN i.val) (scN j.val) = _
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
def Ve (f : ℕ → ℚ) : Finset Orb5 → ℂ := fun S => ((f (csN S) : ℚ) : ℂ)
theorem Ve_eS (f : ℕ → ℚ) (i : Fin 1024) : Ve f (eS i) = ((f i.val : ℚ) : ℂ) := by unfold Ve; rw [show csN (eS i) = i.val from csN_scN i]
theorem sum_eS {M : Type} [AddCommMonoid M] (F : Finset Orb5 → M) : ∑ S, F S = ∑ i : Fin 1024, F (eS i) := (Equiv.sum_comp eS F).symm
theorem Ve_dot (f g : ℕ → ℚ) : star (Ve f) ⬝ᵥ Ve g = ((∑ i : Fin 1024, f i.val * g i.val : ℚ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply]; rw [sum_eS]
  simp only [Ve_eS]; push_cast
  exact sum_congr rfl fun i _ => by rw [RCLike.star_def]; simp

/-- The action of a letter in the code. -/
def az (p : ℕ) (f : ℕ → ℚ) (i : ℕ) : ℚ := if i.testBit p = true then 0 else (-1) ^ pc (i % 2 ^ p) * f (i + 2 ^ p)
theorem a_Ve (α : Orb5) (f : ℕ → ℚ) : a α *ᵥ Ve f = Ve (az (ps α) f) := by
  funext S
  obtain ⟨i, rfl⟩ := eS.surjective S
  rw [Ve_eS, a_act]
  show (if α ∈ scN i.val then (0 : ℂ) else (-1) ^ ((scN i.val).filter (· < α)).card * Ve f (insert α (scN i.val))) = _
  rw [scN_card]; unfold az
  by_cases h : i.val.testBit (ps α) = true
  · rw [if_pos (show α ∈ scN i.val from (mem_scN _ _).2 h), if_pos h]; simp
  · obtain ⟨l1, e1⟩ := scN_ins i α (by simpa using h)
    rw [if_neg (show ¬ α ∈ scN i.val from fun e => h ((mem_scN _ _).1 e)), if_neg h, e1]
    have := Ve_eS f ⟨_, l1⟩
    rw [show Ve f (scN (i.val + 2 ^ ps α)) = _ from this]; push_cast <;> rfl
/-- The action of `c*_p`. -/
def adz (p : ℕ) (f : ℕ → ℚ) (i : ℕ) : ℚ := if i.testBit p = true then (-1) ^ pc ((i - 2 ^ p) % 2 ^ p) * f (i - 2 ^ p) else 0
theorem ad_Ve (α : Orb5) (f : ℕ → ℚ) : (a α)ᴴ *ᵥ Ve f = Ve (adz (ps α) f) := by
  funext S
  obtain ⟨i, rfl⟩ := eS.surjective S
  rw [Ve_eS]
  simp only [mulVec, dotProduct, conjTranspose_apply, a_ens]
  have key : ∀ T : Finset Orb5, star (if α ∈ T then (0 : ℂ) else (-1) ^ (T.filter (· < α)).card * if insert α T = eS i then 1 else 0) * Ve f T
      = if α ∈ eS i ∧ T = (eS i).erase α then (-1) ^ (T.filter (· < α)).card * Ve f T else 0 := fun T => by
    by_cases h1 : α ∈ T
    · have : ¬(α ∈ eS i ∧ T = (eS i).erase α) := fun h => by rw [h.2] at h1; exact notMem_erase _ _ h1
      rw [if_pos h1, if_neg this]; simp
    · by_cases h2 : insert α T = eS i
      · have : α ∈ eS i ∧ T = (eS i).erase α := ⟨h2 ▸ mem_insert_self _ _, by rw [← h2, erase_insert h1]⟩
        rw [if_neg h1, if_pos h2, if_pos this]; simp
      · have : ¬(α ∈ eS i ∧ T = (eS i).erase α) := fun h => h2 (by rw [h.2, insert_erase h.1])
        rw [if_neg h1, if_neg h2, if_neg this]; simp
  unfold adz
  by_cases h : i.val.testBit (ps α) = true
  · obtain ⟨l1, e1⟩ := scN_erase i α h
    have h3 : α ∈ eS i := (mem_scN _ _).2 h
    rw [if_pos h, sum_eq_single ((eS i).erase α)]
    · rw [key, if_pos ⟨h3, rfl⟩, show (eS i).erase α = eS ⟨_, l1⟩ from e1, Ve_eS]
      show (-1) ^ ((scN (i.val - 2 ^ ps α)).filter (· < α)).card * _ = _
      rw [scN_card ⟨_, l1⟩]; push_cast <;> rfl
    · intro T _ hT; rw [key, if_neg fun e => hT e.2]
    · intro h4; exact absurd (mem_univ _) h4
  · have h3 : α ∉ eS i := fun e => h ((mem_scN _ _).1 e)
    rw [if_neg h, sum_eq_zero fun T _ => by rw [key, if_neg fun e => h3 e.1]]; simp
theorem num_Ve (α : Orb5) (f : ℕ → ℚ) : ((a α)ᴴ * a α) *ᵥ Ve f = Ve fun i => if i.testBit (ps α) = true then f i else 0 := by
  rw [num_diag]; funext S
  obtain ⟨i, rfl⟩ := eS.surjective S
  rw [mulVec_diagonal, Ve_eS, Ve_eS]
  have : α ∈ eS i ↔ i.val.testBit (ps α) = true := mem_scN _ _
  by_cases h : i.val.testBit (ps α) = true
  · rw [if_pos (this.2 h), if_pos h, one_mul]
  · rw [if_neg fun e => h (this.1 e), if_neg h]; simp
theorem Ve_add (f g : ℕ → ℚ) : Ve f + Ve g = Ve fun i => f i + g i := by funext S; simp [Ve]
theorem Ve_smul (c : ℚ) (f : ℕ → ℚ) : (c : ℂ) • Ve f = Ve fun i => c * f i := by funext S; simp [Ve]
end RB
