/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYTwist.Textbook
import XYTwist.Sharp
import XYTwist.Two

/-!
# Textbook definitions, second part: the textbook definitions in every dimension `d`, and the theorems for `d = 2` and for `d = 3`, `L ≥ 10⁶`

`HX d L θ = -2 ∑_x ∑_j (S¹_x S¹_y' + S²_x S²_y')`, `y = x + e_j`, the spin at `y` turned about the 3-axis by `θ x j`.  One-spin matrices, `bond`, `low` (lowest eigenvalue), the gauge unitary: from `XYTwist/Textbook.lean`.
Written by an AI system that had not taken part in the proof, while it checked the proof.
-/

open Matrix Finset
open scoped ComplexConjugate

namespace Textbook.D
abbrev Sd (d L : ℕ) := Fin d → ZMod L
section model
variable (d L : ℕ) [NeZero L]
/-- The quantum XY model on `(ℤ/L)^d` with a prescribed angle on every bond. -/
noncomputable def HX (θ : (Fin d → ZMod L) → Fin d → ℝ) : Matrix ((Fin d → ZMod L) → Bool) ((Fin d → ZMod L) → Bool) ℂ :=
  -(2 : ℂ) • ∑ x, ∑ j, bond (θ x j) x (x + Pi.single j 1)
variable [NeZero d]
/-- The twisted boundary condition at one plane. -/
noncomputable def plane (φ : ℝ) : (Fin d → ZMod L) → Fin d → ℝ := fun x j => if j = 0 ∧ x 0 = -1 then φ else 0
noncomputable def uniform (φ : ℝ) : (Fin d → ZMod L) → Fin d → ℝ := fun _ j => if j = 0 then φ / L else 0
end model
/-- The square (`d = 2`) or cubic lattice with period `L`. -/
def lattice (d L : ℕ) : SimpleGraph (Fin d → ZMod L) := SimpleGraph.fromRel fun x y => ∃ j, y = x + Pi.single j 1

section torus
variable {d L : ℕ} [NeZero L]
theorem three (θ : St L → Fin 3 → ℝ) : HX 3 L θ = HXY L θ := rfl

/-- The Hamiltonian `XYT.H` of the proof is the textbook Hamiltonian. -/
theorem H_eq (hL : Even L) (θ : Sd d L → Fin d → ℝ) : HX d L θ = XYT.H (d := d) (L := L) fun b => θ b.1 b.2 := by
  unfold HX XYT.H
  rw [neg_smul, smul_sum, Fintype.sum_prod_type]; congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [smul_sum]
  exact sum_congr rfl fun j _ => (bond_eq (XYT.tip_ne hL (x, j)) (θ x j)).symm

/-- For `L ≥ 3` and no angle the Hamiltonian is `-2 ∑ (S¹S¹ + S²S²)` over the EDGES of the lattice, every edge once. -/
theorem graph (hL : 3 ≤ L) [Fintype (lattice d L).edgeSet] : HX d L 0 = -(2 : ℂ) • ∑ e ∈ (lattice d L).edgeFinset, pair e := by
  have : Fact (1 < L) := ⟨by omega⟩
  have h2 : (1 : ZMod L) + 1 ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod L) = 0 := by push_cast; rw [← one_add_one_eq_two]; exact h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  have hne : ∀ (x : Sd d L) j, x ≠ x + Pi.single j 1 := fun x j h => by have := congrFun h j; simp at this
  unfold HX
  rw [← Fintype.sum_prod_type']
  congr 1
  refine sum_nbij (fun b : Sd d L × Fin d => s(b.1, b.1 + Pi.single b.2 1)) (fun b _ => ?_) ?_ ?_ fun b _ => ?_
  · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, lattice, SimpleGraph.fromRel_adj]
    exact ⟨hne _ _, Or.inl ⟨_, rfl⟩⟩
  · rintro ⟨x, j⟩ - ⟨y, k⟩ - h
    simp only [Sym2.eq_iff] at h
    rcases h with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · subst h1
      have h4 := congrFun (add_left_cancel h3) j
      by_cases e : j = k
      · rw [e]
      · rw [Pi.single_eq_same, Pi.single_eq_of_ne e] at h4; exact absurd h4 one_ne_zero
    · exfalso
      rw [h1, add_assoc] at h3
      have h4 := congrFun (add_eq_left.1 h3) j
      by_cases e : j = k
      · subst e; simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at h4; exact h2 h4
      · simp [Pi.single_eq_of_ne e] at h4
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, lattice, SimpleGraph.fromRel_adj] at he
      rcases he.2 with ⟨j, h⟩ | ⟨j, h⟩
      · exact ⟨(x, j), by simp, by rw [h]⟩
      · exact ⟨(y, j), by simp, by rw [h]; exact Sym2.eq_swap⟩
  · simp only [Pi.zero_apply, bond, Real.cos_zero, Real.sin_zero, pair, Sym2.lift_mk]
    simp

theorem low_spec (A : XYT.Bond d L → ℝ) : XYT.IsLowest (XYT.H A) (low (XYT.H A)) := by
  obtain ⟨E, hE⟩ := XYT.lowest_exists A
  have : low (XYT.H A) = E := hE.csInf_eq
  rw [this]; exact hE

/-- `low` is an eigenvalue, and no expectation is lower. -/
theorem low_eigen (hL : Even L) (θ : Sd d L → Fin d → ℝ) : (∃ v : (Sd d L → Bool) → ℂ, v ≠ 0 ∧ HX d L θ *ᵥ v = (low (HX d L θ) : ℂ) • v) ∧
    ∀ v : (Sd d L → Bool) → ℂ, star v ⬝ᵥ v = 1 → low (HX d L θ) ≤ (star v ⬝ᵥ (HX d L θ *ᵥ v)).re := by
  rw [H_eq hL]
  refine ⟨(low_spec _).1, fun v hv => ?_⟩
  have h1 := XYT.lowest_le (XYT.H_herm fun b => θ b.1 b.2) (low_spec fun b => θ b.1 b.2) v
  have h2 : XYT.nrm v = 1 := by
    have := XYT.ev_one v; unfold XYT.ev at this; rw [one_mulVec, hv] at this; exact_mod_cast this.symm
  rw [h2, mul_one] at h1; exact h1

theorem H_transpose (A : XYT.Bond d L → ℝ) : (XYT.H A)ᵀ = XYT.H (-A) := by
  unfold XYT.H; rw [transpose_neg, transpose_sum]; congr 1
  refine sum_congr rfl fun b _ => ?_
  unfold XYT.hop
  rw [transpose_add, transpose_smul, transpose_smul, transpose_mul, transpose_mul, (S_real _).1, (S_real _).2, (S_real _).1, (S_real _).2, add_comm]
  simp only [Pi.neg_apply, Complex.ofReal_neg, mul_neg, neg_neg]
theorem hop_le (hL : Even L) (b : XYT.Bond d L) (ψ : XYT.Cfg (Sd d L) → ℂ) : (XYT.ev ψ (XYT.hop 0 b)).re ≤ XYT.nrm ψ := by
  set D : XYT.Op (Sd d L) := XYT.S b.1 - XYT.S (XYT.tip b) with hD
  have hne := XYT.tip_ne hL b
  have e : Dᴴ * D + Dᴴᴴ * Dᴴ = (2 : ℂ) • (1 : XYT.Op (Sd d L)) - (2 : ℂ) • XYT.hop 0 b := by
    have a1 := XYT.S_anti b.1; have a2 := XYT.S_anti (XYT.tip b)
    have c1 := XYT.S_comm' hne; have c2 := XYT.S_comm' hne.symm
    rw [conjTranspose_conjTranspose, hD, conjTranspose_sub, XYT.hop]
    simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_smul, sub_mul, mul_sub, c1, c2, two_smul]
    nth_rewrite 1 [← a1]; rw [← a2]; abel
  have h1 := XYT.Modes.nrm_mulVec D ψ; have h2 := XYT.Modes.nrm_mulVec Dᴴ ψ
  have h3 := congrArg (XYT.ev ψ) e
  rw [XYT.ev_add, ← h1, ← h2, XYT.ev_sub, XYT.ev_smul, XYT.ev_smul, XYT.ev_one] at h3
  have h4 := congrArg Complex.re h3
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at h4
  linarith [XYT.nrm_nonneg (D *ᵥ ψ), XYT.nrm_nonneg (Dᴴ *ᵥ ψ)]

/-- The ground state without field as a trial state: `E(A) ≤ E(0) + ∑_b (1 - cos A_b)`, every real `A`. -/
theorem upper (hL : Even L) (A : XYT.Bond d L → ℝ) : low (XYT.H A) ≤ low (XYT.H (d := d) (L := L) 0) + ∑ b, (1 - Real.cos (A b)) := by
  obtain ⟨ψ, hψ, hE⟩ := (low_spec (L := L) 0).1
  have hp := XYT.nrm_pos hψ
  have h1 := XYT.lowest_le (XYT.H_herm A) (low_spec A) ψ
  have h2 := XYT.lowest_le (XYT.H_herm (-A)) (low_spec (-A)) ψ
  have h3 : low (XYT.H (-A)) = low (XYT.H A) := by rw [← H_transpose, low_transpose (XYT.H_herm A)]
  have h4 : XYT.ev ψ (XYT.H 0) = ((low (XYT.H (d := d) (L := L) 0) * XYT.nrm ψ : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← XYT.ev_one, ← XYT.ev_smul]; unfold XYT.ev; rw [hE, smul_mulVec, one_mulVec]
  have h5 : XYT.H A + XYT.H (-A) = (2 : ℂ) • XYT.H (d := d) (L := L) 0 + ∑ b, ((2 * (1 - Real.cos (A b)) : ℝ) : ℂ) • XYT.hop 0 b := by
    unfold XYT.H
    rw [smul_neg, smul_sum, ← neg_add, ← sum_add_distrib, neg_add_eq_sub, ← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun b _ => ?_
    unfold XYT.hop
    have e1 : ∀ t : ℝ, Complex.exp (Complex.I * t) = Real.cos t + Real.sin t * Complex.I := fun t => by rw [mul_comm, Complex.exp_mul_I]; push_cast; rfl
    have e2 : ∀ t : ℝ, Complex.exp (-(Complex.I * t)) = Real.cos t - Real.sin t * Complex.I := fun t => by
      rw [show -(Complex.I * t) = Complex.I * ((-t : ℝ) : ℂ) by push_cast; ring, e1, Real.cos_neg, Real.sin_neg]; push_cast; ring
    simp only [e1, e2, Pi.neg_apply, Pi.zero_apply, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero]
    push_cast; module
  have h6 := congrArg (fun X => (XYT.ev ψ X).re) h5
  simp only [XYT.ev_add, XYT.ev_smul, XYT.ev_sum, h4, Complex.add_re, Complex.re_sum, Complex.re_ofReal_mul] at h6
  rw [show ((2 : ℂ) * ((low (XYT.H (d := d) (L := L) 0) * XYT.nrm ψ : ℝ) : ℂ)).re = 2 * (low (XYT.H (d := d) (L := L) 0) * XYT.nrm ψ) by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]] at h6
  have h7 : ∑ b, 2 * (1 - Real.cos (A b)) * (XYT.ev ψ (XYT.hop 0 b)).re ≤ ∑ b, 2 * (1 - Real.cos (A b)) * XYT.nrm ψ :=
    sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hop_le hL b ψ) (by linarith [Real.cos_le_one (A b)])
  rw [← sum_mul, ← mul_sum] at h7
  rw [h3] at h2
  refine le_of_mul_le_mul_right ?_ hp
  rw [add_mul]; linarith

theorem gauge (A : XYT.Bond d L → ℝ) (θ : Sd d L → ℝ) : (U θ)ᴴ * XYT.H A * U θ = XYT.H fun b => A b + θ (XYT.tip b) - θ b.1 := by
  unfold XYT.H
  rw [mul_neg, neg_mul, mul_sum, sum_mul]; congr 1
  refine sum_congr rfl fun b _ => ?_
  unfold XYT.hop
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, U_hop, U_hop, smul_smul, smul_smul, ← Complex.exp_add, ← Complex.exp_add]
  congr 3 <;> push_cast <;> ring

variable [NeZero d]
/-- The twisted boundary condition at one plane and the evenly spread twist have the same lowest energy (all even `L`, all real `φ`). -/
theorem plane_eq_uniform (hL : Even L) (φ : ℝ) : low (HX d L (plane d L φ)) = low (HX d L (uniform d L φ)) := by
  rw [H_eq hL, H_eq hL]
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hval : ∀ t : ZMod L, t ≠ -1 → (t + 1).val = t.val + 1 := fun t ht => by
    have h1 := ZMod.val_lt t
    have h2 : t + 1 = ((t.val + 1 : ℕ) : ZMod L) := by push_cast; rw [ZMod.natCast_zmod_val]
    have h3 : t.val + 1 ≠ L := fun h => ht (by rw [eq_neg_iff_add_eq_zero, h2, h, ZMod.natCast_self])
    rw [h2, ZMod.val_natCast_of_lt (by omega)]
  have hlast : ((-1 : ZMod L).val : ℝ) = L - 1 := by
    have h1 : (-1 : ZMod L) = ((L - 1 : ℕ) : ZMod L) := by rw [Nat.cast_sub NeZero.one_le, ZMod.natCast_self]; simp
    rw [h1, ZMod.val_natCast_of_lt (by have := NeZero.pos L; omega), Nat.cast_sub NeZero.one_le]; simp
  have h := gauge (L := L) (fun b => plane d L φ b.1 b.2) fun x => φ / L * ((x 0).val : ℝ)
  rw [← low_conj (XYT.H fun b => plane d L φ b.1 b.2) _ _ (UU fun x : Sd d L => φ / L * ((x 0).val : ℝ)).1 (UU _).2, h]
  congr 2; funext b
  obtain ⟨x, j⟩ := b
  simp only [plane, uniform, XYT.tip, Pi.add_apply]
  by_cases hj : j = 0
  · subst hj
    rw [Pi.single_eq_same]
    by_cases hx : x 0 = -1
    · rw [ite_eq_left ⟨rfl, hx⟩, ite_eq_left rfl, hx, neg_add_cancel, ZMod.val_zero, hlast]; field_simp; push_cast; ring
    · rw [ite_eq_right (fun h => hx h.2), ite_eq_left rfl, hval _ hx]; push_cast; ring
  · rw [ite_eq_right (fun h => hj h.1), ite_eq_right hj, Pi.single_eq_of_ne (Ne.symm hj)]; simp


theorem uniform_upper (hL : Even L) (φ : ℝ) : low (HX d L (uniform d L φ)) ≤ low (HX d L 0) + φ ^ 2 / 2 * ((L : ℝ) ^ d / L ^ 2) := by
  rw [H_eq hL, H_eq hL]
  refine (upper hL _).trans (add_le_add_right ?_ _)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  rw [Fintype.sum_prod_type]
  have h1 : ∀ x : Sd d L, ∑ j, (1 - Real.cos (uniform d L φ x j)) ≤ φ ^ 2 / (2 * L ^ 2) := fun x => by
    rw [sum_eq_single 0 (fun j _ hj => by simp [uniform, hj]) (by simp)]; simp only [uniform, ite_true]
    have := Real.one_sub_sq_div_two_le_cos (x := φ / L)
    rw [div_pow] at this; rw [show φ ^ 2 / (2 * (L : ℝ) ^ 2) = φ ^ 2 / L ^ 2 / 2 by field_simp]; linarith
  refine (sum_le_sum fun x _ => h1 x).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp
end torus

/-! ### Two dimensions -/
section two
variable {L : ℕ} [NeZero L]
theorem two_uniform (hL : Even L) (hL₀ : 10 ^ 8 ≤ L) (φ : ℝ) (hφ : |φ| ≤ Real.pi) :
    low (HX 2 L 0) + φ ^ 2 / 5000 - 1 / (40 * L) ≤ low (HX 2 L (uniform 2 L φ)) := by
  rw [H_eq hL, H_eq hL]
  exact XYT.twist_cost_two L hL (by omega) φ hφ _ _ (low_spec 0) (low_spec (XYT.twist 2 L φ))
/-- **`d = 2`, twisted boundary condition at one line of bonds.** -/
theorem two_plane (hL : Even L) (hL₀ : 10 ^ 8 ≤ L) (φ : ℝ) (hφ : |φ| ≤ Real.pi) :
    low (HX 2 L 0) + φ ^ 2 / 5000 - 1 / (40 * L) ≤ low (HX 2 L (plane 2 L φ)) := by
  rw [plane_eq_uniform hL]; exact two_uniform hL hL₀ φ hφ
theorem two_upper (hL : Even L) (φ : ℝ) : low (HX 2 L (plane 2 L φ)) ≤ low (HX 2 L 0) + φ ^ 2 / 2 := by
  rw [plane_eq_uniform hL]
  have h := uniform_upper (d := 2) hL φ
  have hL0 : (L : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast NeZero.ne L)
  rwa [div_self hL0, mul_one] at h
end two

/-- Control: any constant above `1/2` in the place of `1/5000` is false, for every additive term `C/L` and every smallest size. -/
theorem two_too_large (c C : ℝ) (hc : 1 / 2 < c) (L₀ : ℕ) : ¬ ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L → ∀ φ : ℝ, |φ| ≤ Real.pi →
    low (HX 2 L 0) + c * φ ^ 2 - C / L ≤ low (HX 2 L (plane 2 L φ)) := by
  intro h
  obtain ⟨L, _, h1, h2, h3⟩ := big (c - 1 / 2) C (by linarith) L₀
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have h4 := h L h1 h2 1 (by rw [abs_one]; linarith [Real.pi_gt_three])
  have h5 := two_upper h1 1
  have h6 : C / L < c - 1 / 2 := by rw [div_lt_iff₀ hL0]; exact h3
  linarith
/-- Control: the two energies exchanged. -/
theorem two_wrong_sign (c C : ℝ) (hc : 0 < c) (L₀ : ℕ) : ¬ ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L → ∀ φ : ℝ, |φ| ≤ Real.pi →
    low (HX 2 L (plane 2 L φ)) + c * φ ^ 2 - C / L ≤ low (HX 2 L 0) := by
  intro h
  obtain ⟨L, _, h1, h2, h3⟩ := big c C hc L₀
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have h4 := h L h1 h2 1 (by rw [abs_one]; linarith [Real.pi_gt_three])
  rw [plane_eq_uniform h1, H_eq h1, H_eq h1] at h4
  have h5 := XYT.diamagnetic h1 (low_spec (d := 2) (L := L) 0) _ (low_spec fun b => uniform 2 L 1 b.1 b.2)
  change _ ≤ low (XYT.H fun b : XYT.Bond 2 L => (0 : Sd 2 L → Fin 2 → ℝ) b.1 b.2) at h4
  change low (XYT.H fun b : XYT.Bond 2 L => (0 : Sd 2 L → Fin 2 → ℝ) b.1 b.2) ≤ _ at h5
  have h6 : C / L < c := by rw [div_lt_iff₀ hL0]; exact h3
  linarith
/-- Control: without hopping. -/
theorem two_no_hopping (C : ℝ) (L₀ : ℕ) : ¬ ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L → ∀ φ : ℝ, |φ| ≤ Real.pi → ∀ E₀ E : ℝ,
    XYT.IsLowest (0 : XYT.Op (Sd 2 L)) E₀ → XYT.IsLowest (0 : XYT.Op (Sd 2 L)) E → E₀ + φ ^ 2 / 5000 - C / L ≤ E := by
  intro h
  obtain ⟨L, _, h1, h2, h3⟩ := big (1 / 5000) C (by norm_num) L₀
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have h0 : XYT.IsLowest (0 : XYT.Op (Sd 2 L)) 0 := by
    refine ⟨⟨fun _ => 1, fun h => one_ne_zero (congrFun h fun _ => true), by simp⟩, ?_⟩
    rintro e ⟨v, hv, hv'⟩
    rw [zero_mulVec, eq_comm, smul_eq_zero] at hv'
    exact le_of_eq (by exact_mod_cast (hv'.resolve_right hv).symm)
  have h4 := h L h1 h2 1 (by rw [abs_one]; linarith [Real.pi_gt_three]) 0 0 h0 h0
  have h6 : C / L < 1 / 5000 := by rw [div_lt_iff₀ hL0]; exact h3
  linarith
/-- Large `L`, uniformly in `φ`: `φ²/5000 - ε ≤ E(φ) - E(0) ≤ φ²/2`. -/
theorem two_limit (ε : ℝ) (hε : 0 < ε) : ∃ L₁ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₁ ≤ L → ∀ φ : ℝ, |φ| ≤ Real.pi →
    φ ^ 2 / 5000 - ε ≤ low (HX 2 L (plane 2 L φ)) - low (HX 2 L 0) ∧ low (HX 2 L (plane 2 L φ)) - low (HX 2 L 0) ≤ φ ^ 2 / 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / 40 / ε)
  refine ⟨max n (10 ^ 8), fun L _ hL hL1 φ hφ => ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have h1 := two_plane hL ((le_max_right _ _).trans hL1) φ hφ
  have h2 := two_upper hL φ
  have h3 : 1 / (40 * (L : ℝ)) ≤ ε := by
    rw [div_lt_iff₀ hε] at hn
    have : (n : ℝ) ≤ L := by exact_mod_cast (le_max_left _ _).trans hL1
    rw [div_le_iff₀ (by positivity)]; nlinarith
  constructor <;> linarith
/-- The bound is positive exactly for `φ² > 125/L`; at `φ = π`, `L = 10⁸` it exceeds `0.0017`. -/
theorem two_not_empty : (17 / 10000 : ℝ) ≤ Real.pi ^ 2 / 5000 - 1 / (40 * ((10 ^ 8 : ℕ) : ℝ)) := by
  have := Real.pi_gt_three; push_cast; norm_num; nlinarith [Real.pi_gt_d2]

/-! ### Three dimensions, `L ≥ 10⁶` -/
section three
variable {L : ℕ} [NeZero L]
theorem three_uniform (hL : Even L) (hL₀ : 10 ^ 6 ≤ L) (φ : ℝ) (hφ : |φ| ≤ Real.pi) :
    low (HX 3 L 0) + φ ^ 2 * L / 400 - 7 / 20 ≤ low (HX 3 L (uniform 3 L φ)) := by
  rw [H_eq hL, H_eq hL]
  have h := XYT.twist_cost_million L hL (by omega) φ hφ _ _ (low_spec 0) (low_spec (XYT.twist 3 L φ))
  have e : (fun b : XYT.Bond 3 L => (0 : Sd 3 L → Fin 3 → ℝ) b.1 b.2) = 0 := rfl
  have e' : (fun b : XYT.Bond 3 L => uniform 3 L φ b.1 b.2) = XYT.twist 3 L φ := rfl
  rw [e, e']; linarith
/-- **`d = 3`, twisted boundary condition at one plane.** -/
theorem three_plane (hL : Even L) (hL₀ : 10 ^ 6 ≤ L) (φ : ℝ) (hφ : |φ| ≤ Real.pi) :
    low (HX 3 L 0) + φ ^ 2 * L / 400 - 7 / 20 ≤ low (HX 3 L (plane 3 L φ)) := by
  rw [plane_eq_uniform hL]; exact three_uniform hL hL₀ φ hφ
end three
end Textbook.D
