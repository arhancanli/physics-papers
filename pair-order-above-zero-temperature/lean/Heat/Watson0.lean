import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The function `ε_p` of the lattice sum

Cut out of our file `LatticeSum/PTNumber.lean` of the paper `no-flux-electrons`: only the definitions and the lemmas that `Watson1` to `Watson3` and `Fourier` use.
-/

namespace Potts.LS
open Finset

/-- The torus with side `L`. -/
abbrev Tr (L : ℕ) := Fin 3 → ZMod L
/-- `ε_p = 2 ∑_j (1 - cos p_j)`. -/
noncomputable def eps {L : ℕ} (p : Tr L) : ℝ := 2 * ∑ j, (1 - Real.cos (2 * Real.pi * (p j).val / L))

section one
variable {L : ℕ} [NeZero L]

/-- Distance of `k` to `0` in `ℤ/L`. -/
def dz (k : ZMod L) : ℕ := k.valMinAbs.natAbs
/-- `ε` in one dimension. -/
noncomputable def ep1 (k : ZMod L) : ℝ := 2 - 2 * Real.cos (2 * Real.pi * k.val / L)

theorem rd_le (k : ZMod L) : 2 * dz k ≤ L := by have := k.natAbs_valMinAbs_le; rw [dz]; omega
omit [NeZero L] in
theorem Lpos [NeZero L] : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L

theorem e1_rd (k : ZMod L) : ep1 k = 2 - 2 * Real.cos (2 * Real.pi * dz k / L) := by
  have hL : (L : ℝ) ≠ 0 := Lpos.ne'
  rw [ep1, dz, ZMod.valMinAbs_natAbs_eq_min]
  rcases min_choice k.val (L - k.val) with h | h
  · rw [h]
  · rw [h, Nat.cast_sub k.val_lt.le, show 2 * Real.pi * ((L : ℝ) - k.val) / L = 2 * Real.pi - 2 * Real.pi * k.val / L by field_simp,
      Real.cos_two_pi_sub]

theorem e1_ge (k : ZMod L) : 16 * (dz k : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤ ep1 k := by
  have hL : (0 : ℝ) < L := Lpos
  have hp := Real.pi_pos
  have h1 : (2 : ℝ) * dz k ≤ L := by exact_mod_cast rd_le k
  have hx : 0 ≤ Real.pi * dz k / L := by positivity
  have hx' : Real.pi * dz k / L ≤ Real.pi / 2 := by rw [div_le_iff₀ hL]; nlinarith
  have h2 := Real.mul_le_sin hx hx'
  have h3 : 2 / Real.pi * (Real.pi * dz k / L) = 2 * dz k / L := by field_simp
  have h4 : Real.cos (2 * Real.pi * dz k / L) = 1 - 2 * Real.sin (Real.pi * dz k / L) ^ 2 := by
    rw [show 2 * Real.pi * dz k / L = 2 * (Real.pi * dz k / L) by ring, Real.cos_two_mul, Real.cos_sq']; ring
  rw [e1_rd, h4]; rw [h3] at h2
  have h5 : 0 ≤ 2 * (dz k : ℝ) / L := by positivity
  have h6 := mul_self_le_mul_self h5 h2
  have h7 : 16 * (dz k : ℝ) ^ 2 / (L : ℝ) ^ 2 = 4 * ((2 * dz k / L) * (2 * dz k / L)) := by field_simp; ring
  rw [h7]; nlinarith

end one

section three
variable {L : ℕ} [NeZero L]
theorem eps_e1 (p : Tr L) : eps p = ep1 (p 0) + ep1 (p 1) + ep1 (p 2) := by
  rw [eps, Fin.sum_univ_three]; simp only [ep1]; ring

/-- Largest distance of the three components to `0`. -/
def mxd (p : Tr L) : ℕ := max (dz (p 0)) (max (dz (p 1)) (dz (p 2)))
theorem mx_le (p : Tr L) (r : ℕ) : mxd p ≤ r ↔ ∀ j, dz (p j) ≤ r := by
  rw [mxd, max_le_iff, max_le_iff, Fin.forall_fin_succ, Fin.forall_fin_two]; rfl
theorem eps_mx (p : Tr L) : 16 * (mxd p : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤ eps p := by
  have h0 : ∀ k : ZMod L, 0 ≤ ep1 k := fun k => le_trans (by positivity) (e1_ge k)
  have h1 := e1_ge (p 0); have h2 := e1_ge (p 1); have h3 := e1_ge (p 2)
  have p0 := h0 (p 0); have p1 := h0 (p 1); have p2 := h0 (p 2)
  rw [eps_e1, mxd]
  rcases max_choice (dz (p 0)) (max (dz (p 1)) (dz (p 2))) with h | h
  · rw [h]; linarith
  · rcases max_choice (dz (p 1)) (dz (p 2)) with h' | h'
    · rw [h, h']; linarith
    · rw [h, h']; linarith

/-- Every `q ≠ 0` has `ε_q ≥ 16/L²`. -/
theorem mx_pos {q : Tr L} (hq : q ≠ 0) : 1 ≤ mxd q := by
  by_contra h
  have h1 := (mx_le q 0).mp (by omega)
  exact hq (funext fun j => (ZMod.valMinAbs_eq_zero _).mp (Int.natAbs_eq_zero.mp (Nat.le_zero.mp (h1 j))))
theorem eps_low {q : Tr L} (hq : q ≠ 0) : 16 / (L : ℝ) ^ 2 ≤ eps q := by
  have h1 : (1 : ℝ) ≤ mxd q := by exact_mod_cast mx_pos hq
  refine le_trans ?_ (eps_mx q)
  have hL : (0 : ℝ) < L := Lpos
  rw [div_le_div_iff_of_pos_right (by positivity)]; nlinarith

end three
end Potts.LS
