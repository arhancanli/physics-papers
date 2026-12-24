/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Repulsion.Fock
import OperatorInequality

/-!
# A block of five sites with the same on-site repulsion on every site
Hopping (coefficient of `c*_i c_j`) `t01 = 6, t02 = -6, t03 = 11, t04 = -11, t13 = -4, t24 = 4, t14 = 1, t23 = -1`, site energies `0, -22, 22, 8, -8`, repulsion `40` on EVERY site,
contact orbital `30 c_0 - 5 (c_1 + c_2) - 6 (c_3 + c_4)`.  The mirror map exchanges `1, 2` and `3, 4`.  No term is an attraction between electrons; the site energies `-22, 22` are larger than half the repulsion.
`k_code`: the matrix of the block in the code of `Repulsion.Fock`; `K_Ve`: its action on a vector.
-/

open Matrix Finset GD EF
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace RB
open OpIneq (Block kf blk_kf)

def tz : Fin 5 → Fin 5 → ℤ := ![![0, 6, -6, 11, -11], ![6, -22, 0, -4, 1], ![-6, 0, 22, -1, 4], ![11, -4, -1, 8, 0], ![-11, 1, 4, 0, -8]]
def cz : Fin 5 → ℤ := ![30, -5, -5, -6, -6]
/-- **The block with repulsion.** -/
def blockV : Block 5 := ⟨fun i j => (tz i j : ℝ), 40, fun i => (cz i : ℝ)⟩
theorem blockV_mirror : blockV.Mirror := by
  have h1 : ∀ i j, tz j i = tz i j := by decide +kernel
  have h2 : ∀ i j, tz ((Equiv.swap (1 : Fin 5) 2 * Equiv.swap (3 : Fin 5) 4) i) ((Equiv.swap (1 : Fin 5) 2 * Equiv.swap (3 : Fin 5) 4) j) = -tz i j := by decide +kernel
  have h3 : ∀ i, cz ((Equiv.swap (1 : Fin 5) 2 * Equiv.swap (3 : Fin 5) 4) i) = cz i := by decide +kernel
  refine ⟨fun i j => by simp only [blockV]; rw [h1], Equiv.swap (1 : Fin 5) 2 * Equiv.swap (3 : Fin 5) 4, fun _ => 1, fun _ => Or.inl rfl, fun i j => ?_, fun i => ?_⟩
  · simp only [blockV]; rw [h2]; push_cast; ring
  · simp only [blockV]; rw [h3]; ring

/-- The hopping terms `(p, q, t)`: `t c*_p c_q`; for `p = q` the site energies. -/
def hops : List (ℕ × ℕ × ℤ) := [(0, 2, 6), (1, 3, 6), (0, 4, -6), (1, 5, -6), (0, 6, 11), (1, 7, 11), (0, 8, -11), (1, 9, -11), (2, 6, -4), (3, 7, -4), (4, 8, 4), (5, 9, 4), (2, 8, 1), (3, 9, 1), (4, 6, -1), (5, 7, -1),
  (2, 0, 6), (3, 1, 6), (4, 0, -6), (5, 1, -6), (6, 0, 11), (7, 1, 11), (8, 0, -11), (9, 1, -11), (6, 2, -4), (7, 3, -4), (8, 4, 4), (9, 5, 4), (8, 2, 1), (9, 3, 1), (6, 4, -1), (7, 5, -1),
  (2, 2, -22), (3, 3, -22), (4, 4, 22), (5, 5, 22), (6, 6, 8), (7, 7, 8), (8, 8, -8), (9, 9, -8)]
/-- The repulsion `40 (n_up - 1/2)(n_down - 1/2) = ± 10` of one site. -/
def u1 (o i : ℕ) : ℤ := if i.testBit (2 * o) = i.testBit (2 * o + 1) then 10 else -10
def ud (i : ℕ) : ℤ := u1 0 i + u1 1 i + u1 2 i + u1 3 i + u1 4 i
/-- The matrix of the block. -/
def Kz (i j : ℕ) : ℤ := hops.foldr (fun h s => h.2.2 * Hz h.1 h.2.1 i j + s) (if i = j then ud i else 0)
/-- Its action on a vector. -/
def Kf (f : ℕ → ℚ) (i : ℕ) : ℚ := hops.foldr (fun h s => h.2.2 * adz h.1 (az h.2.1 f) i + s) (ud i * f i)

theorem num_half (α : Orb5) : ((a α)ᴴ * a α - (1 / 2 : ℝ) • 1 : Mat Orb5) = diagonal fun S : Finset Orb5 => (if α ∈ S then (1 : ℂ) else 0) - 1 / 2 := by
  rw [num_diag]; ext S T; rw [Matrix.sub_apply, Matrix.smul_apply, one_apply, diagonal_apply, diagonal_apply]
  by_cases h : S = T
  · simp [h]
  · simp [h]
theorem rep_code (o : Fin 5) (i : Fin 1024) : (40 : ℂ) * (((if toLex (o, true) ∈ eS i then (1 : ℂ) else 0) - 1 / 2) * ((if toLex (o, false) ∈ eS i then (1 : ℂ) else 0) - 1 / 2)) = (u1 o.val i.val : ℂ) := by
  have b1 : (toLex (o, true) : Orb5) ∈ eS i ↔ i.val.testBit (2 * o.val + 1) = true := mem_scN _ _
  have b2 : (toLex (o, false) : Orb5) ∈ eS i ↔ i.val.testBit (2 * o.val) = true := mem_scN _ _
  unfold u1
  by_cases c1 : i.val.testBit (2 * o.val) = true <;> by_cases c2 : i.val.testBit (2 * o.val + 1) = true <;> simp only [b1, b2, c1, c2] <;> norm_num
theorem rep_diag : ((40 : ℝ) • ∑ o : Fin 5, (((a (toLex (o, true)))ᴴ * a (toLex (o, true)) - (1 / 2 : ℝ) • 1) * ((a (toLex (o, false)))ᴴ * a (toLex (o, false)) - (1 / 2 : ℝ) • 1) : Mat Orb5))
    = diagonal fun S : Finset Orb5 => (ud (csN S) : ℂ) := by
  simp only [num_half, diagonal_mul_diagonal]
  ext S T
  rw [Matrix.smul_apply, Matrix.sum_apply, diagonal_apply]
  simp only [diagonal_apply]
  by_cases h : S = T
  · subst h; obtain ⟨i, rfl⟩ := eS.surjective S
    simp only [if_true]
    rw [← Complex.coe_smul, smul_eq_mul, mul_sum]; push_cast
    simp only [rep_code, Fin.sum_univ_five]
    rw [show csN (eS i) = i.val from csN_scN i]; unfold ud; push_cast; simp
  · simp [h]
theorem kk_eq : (kk (kf blockV) : Mat Orb5) = (∑ s, ∑ i, ∑ j, ((tz i j : ℝ)) • ((a (toLex (i, s)))ᴴ * a (toLex (j, s)))) + diagonal fun S : Finset Orb5 => (ud (csN S) : ℂ) := by
  unfold kk; rw [blk_kf, ← rep_diag]; rfl

theorem ps_t (i : Fin 5) : ps (toLex (i, true)) = 2 * i.val + 1 := rfl
theorem ps_f (i : Fin 5) : ps (toLex (i, false)) = 2 * i.val := rfl
/-- **The matrix of the block.** -/
theorem k_code (i j : Fin 1024) : kk (kf blockV) (eS i) (eS j) = ((Kz i.val j.val : ℤ) : ℂ) := by
  have hd : (diagonal (fun S : Finset Orb5 => (ud (csN S) : ℂ)) : Mat Orb5) (eS i) (eS j) = ((if i.val = j.val then ud i.val else 0 : ℤ) : ℂ) := by
    rw [diagonal_apply, show csN (eS i) = i.val from csN_scN i]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg fun e => h (eS.injective e), if_neg fun e => h (Fin.ext e)]; simp
  have e : (∑ s, ∑ x, ∑ y, ((tz x y : ℝ)) • ((a (toLex (x, s)))ᴴ * a (toLex (y, s))) : Mat Orb5) (eS i) (eS j)
      = ∑ s, ∑ x, ∑ y, ((tz x y : ℤ) : ℂ) * (Hz (ps (toLex (x, s))) (ps (toLex (y, s))) i.val j.val : ℂ) := by
    rw [Matrix.sum_apply]; refine sum_congr rfl fun s _ => ?_
    rw [Matrix.sum_apply]; refine sum_congr rfl fun x _ => ?_
    rw [Matrix.sum_apply]; refine sum_congr rfl fun y _ => ?_
    rw [Matrix.smul_apply, hop_code, Complex.real_smul]; push_cast; rfl
  rw [kk_eq, Matrix.add_apply, hd, e]
  simp only [Fintype.sum_bool, Fin.sum_univ_five, ps_t, ps_f]
  unfold Kz hops
  simp only [List.foldr, tz, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val, show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl]
  push_cast; ring
/-- **The action of the block.** -/
theorem K_Ve (f : ℕ → ℚ) : (kk (kf blockV) : Mat Orb5) *ᵥ Ve f = Ve (Kf f) := by
  rw [kk_eq, add_mulVec]
  funext S; obtain ⟨i, rfl⟩ := eS.surjective S
  have hd : ((diagonal (fun S : Finset Orb5 => (ud (csN S) : ℂ)) : Mat Orb5) *ᵥ Ve f) (eS i) = ((ud i.val * f i.val : ℚ) : ℂ) := by
    rw [mulVec_diagonal, show csN (eS i) = i.val from csN_scN i, Ve_eS]; push_cast; rfl
  have hh : ∀ α β : Orb5, (((a α)ᴴ * a β : Mat Orb5) *ᵥ Ve f) (eS i) = ((adz (ps α) (az (ps β) f) i.val : ℚ) : ℂ) := fun α β => by
    rw [← mulVec_mulVec, a_Ve, ad_Ve, Ve_eS]
  have e : ((∑ s, ∑ x, ∑ y, ((tz x y : ℝ)) • ((a (toLex (x, s)))ᴴ * a (toLex (y, s))) : Mat Orb5) *ᵥ Ve f) (eS i)
      = ∑ s, ∑ x, ∑ y, ((tz x y : ℤ) : ℂ) * ((adz (ps (toLex (x, s))) (az (ps (toLex (y, s))) f) i.val : ℚ) : ℂ) := by
    rw [sum_mulVec, Finset.sum_apply]; refine sum_congr rfl fun s _ => ?_
    rw [sum_mulVec, Finset.sum_apply]; refine sum_congr rfl fun x _ => ?_
    rw [sum_mulVec, Finset.sum_apply]; refine sum_congr rfl fun y _ => ?_
    rw [smul_mulVec, Pi.smul_apply, hh, Complex.real_smul]; push_cast; rfl
  rw [Pi.add_apply, hd, e]
  simp only [Fintype.sum_bool, Fin.sum_univ_five, ps_t, ps_f]
  rw [Ve_eS]; unfold Kf hops
  simp only [List.foldr, tz, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val, show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl]
  push_cast; ring
end RB
#print axioms RB.k_code
#print axioms RB.K_Ve
#print axioms RB.blockV_mirror
