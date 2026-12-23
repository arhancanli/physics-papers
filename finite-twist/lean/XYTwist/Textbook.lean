/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYTwist.Line

/-!
# Textbook definitions of the twist, and the proof that `XYT.twist_cost` is about them

Written by an AI system that had not taken part in the proof, while it checked the proof.

Part 1 uses Mathlib only: the matrices of one spin 1/2, the matrix of a spin at a site, the XY Hamiltonian `-2 ∑ (S¹S¹ + S²S²)` over the bonds of the torus
`(ℤ/L)³` in which the second spin of every bond is turned about the 3-axis by an angle, the lowest eigenvalue as an infimum over the spectrum.
`plane φ`: the usual twisted boundary condition, angle `φ` on the bonds that cross ONE plane.  `uniform φ`: angle `φ/L` on every bond in the direction 0.
-/

open Matrix Finset
open scoped ComplexConjugate

namespace Textbook

/-! ### 1. Definitions -/
/-- The spin matrices; `true` = up = occupied. -/
noncomputable def s1 : Matrix Bool Bool ℂ := Matrix.of fun a b => if a = b then 0 else 1 / 2
noncomputable def s2 : Matrix Bool Bool ℂ := Matrix.of fun a b => if a = b then 0 else if a = true then -Complex.I / 2 else Complex.I / 2
noncomputable def s3 : Matrix Bool Bool ℂ := Matrix.of fun a b => if a = b then (if a = true then 1 / 2 else -1 / 2) else 0

section defs
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]
/-- The one-spin matrix `A` at the site `x`: `⟨m|A_x|n⟩ = A (m x) (n x)` if `m = n` at all other sites, otherwise `0`. -/
def at' (x : Λ) (A : Matrix Bool Bool ℂ) : Matrix (Λ → Bool) (Λ → Bool) ℂ := Matrix.of fun m n => if ∀ y, y ≠ x → m y = n y then A (m x) (n x) else 0
/-- `S¹_x S¹_y' + S²_x S²_y'`, where `S_y'` is the spin at `y` turned about the 3-axis by `θ`. -/
noncomputable def bond (θ : ℝ) (x y : Λ) : Matrix (Λ → Bool) (Λ → Bool) ℂ :=
  at' x s1 * ((Real.cos θ : ℂ) • at' y s1 + (Real.sin θ : ℂ) • at' y s2) + at' x s2 * (-(Real.sin θ : ℂ) • at' y s1 + (Real.cos θ : ℂ) • at' y s2)
/-- The lowest eigenvalue: the infimum of the set of real eigenvalues. -/
noncomputable def low (K : Matrix (Λ → Bool) (Λ → Bool) ℂ) : ℝ := sInf {e : ℝ | ∃ v : (Λ → Bool) → ℂ, v ≠ 0 ∧ K *ᵥ v = (e : ℂ) • v}
end defs

section model
variable (L : ℕ) [NeZero L]
/-- The quantum XY model with a prescribed angle on every bond `x → x + e_j`. -/
noncomputable def HXY (θ : (Fin 3 → ZMod L) → Fin 3 → ℝ) : Matrix ((Fin 3 → ZMod L) → Bool) ((Fin 3 → ZMod L) → Bool) ℂ :=
  -(2 : ℂ) • ∑ x, ∑ j, bond (θ x j) x (x + Pi.single j 1)
/-- The twisted boundary condition: angle `φ` on the bonds from the last plane `x₀ = L - 1` to the first plane `x₀ = 0`, no angle elsewhere. -/
noncomputable def plane (φ : ℝ) : (Fin 3 → ZMod L) → Fin 3 → ℝ := fun x j => if j = 0 ∧ x 0 = -1 then φ else 0
/-- The same angle spread evenly. -/
noncomputable def uniform (φ : ℝ) : (Fin 3 → ZMod L) → Fin 3 → ℝ := fun _ j => if j = 0 then φ / L else 0
/-- The graph of the cubic lattice with period `L`. -/
def cubic : SimpleGraph (Fin 3 → ZMod L) := SimpleGraph.fromRel fun x y => ∃ j, y = x + Pi.single j 1
end model

/-! ### 2. The operators -/
theorem spin_half : s1 * s2 - s2 * s1 = Complex.I • s3 ∧ s2 * s3 - s3 * s2 = Complex.I • s1 ∧ s3 * s1 - s1 * s3 = Complex.I • s2 ∧
    s1 * s1 + s2 * s2 + s3 * s3 = (3 / 4 : ℂ) • (1 : Matrix Bool Bool ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [s1, s2, s3, mul_apply] <;> ring_nf <;> simp <;> norm_num

section ops
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

theorem at_tp (x : Λ) (A : Matrix Bool Bool ℂ) : at' x A = XYT.tp fun z => if z = x then A else 1 := by
  ext m n
  simp only [at', XYT.tp, of_apply]
  by_cases h : ∀ y, y ≠ x → m y = n y
  · rw [ite_eq_left h, prod_eq_single x (fun z _ hz => by rw [ite_eq_right hz, h z hz, one_apply_eq]) (by simp), ite_eq_left rfl]
  · rw [ite_eq_right h]; push Not at h; obtain ⟨y, hy, hy'⟩ := h
    exact (prod_eq_zero (mem_univ y) (by rw [ite_eq_right hy, one_apply_ne hy'])).symm
theorem at_comm {x y : Λ} (h : x ≠ y) (A B : Matrix Bool Bool ℂ) : at' y B * at' x A = at' x A * at' y B := by
  rw [at_tp, at_tp, XYT.tp_mul, XYT.tp_mul]; congr 1; funext z
  by_cases hx : z = x
  · subst hx; simp [h]
  · by_cases hy : z = y <;> simp [hx]
/-- The matrix `XYT.S x` of the proof is `S⁻ = S¹ - i S²` at the site `x`. -/
theorem S_eq (x : Λ) : XYT.S x = at' x s1 - Complex.I • at' x s2 := by
  have e : XYT.s1 = s1 - Complex.I • s2 := by ext i j; fin_cases i <;> fin_cases j <;> simp [XYT.s1, s1, s2] <;> ring_nf <;> simp <;> norm_num
  rw [XYT.S_tp, e, ← at_tp]; ext m n; simp only [at', of_apply, Matrix.sub_apply, Matrix.smul_apply]; split_ifs <;> simp
theorem SH_eq (x : Λ) : (XYT.S x)ᴴ = at' x s1 + Complex.I • at' x s2 := by
  have e : XYT.s1ᴴ = s1 + Complex.I • s2 := by ext i j; fin_cases i <;> fin_cases j <;> simp [XYT.s1, s1, s2] <;> ring_nf <;> simp <;> norm_num
  have h : (fun z => (if z = x then XYT.s1 else 1)ᴴ) = fun z => if z = x then XYT.s1ᴴ else (1 : Matrix Bool Bool ℂ) := by funext z; split_ifs <;> simp
  rw [XYT.S_tp, XYT.tpH, h, e, ← at_tp]; ext m n; simp only [at', of_apply, Matrix.add_apply, Matrix.smul_apply]; split_ifs <;> simp

theorem bond_eq {x y : Λ} (h : x ≠ y) (θ : ℝ) : Complex.exp (Complex.I * θ) • ((XYT.S x)ᴴ * XYT.S y) + Complex.exp (-(Complex.I * θ)) • ((XYT.S y)ᴴ * XYT.S x)
    = (2 : ℂ) • bond θ x y := by
  have e1 : Complex.exp (Complex.I * θ) = Real.cos θ + Real.sin θ * Complex.I := by rw [mul_comm, Complex.exp_mul_I]; push_cast; rfl
  have e2 : Complex.exp (-(Complex.I * θ)) = Real.cos θ - Real.sin θ * Complex.I := by
    rw [show -(Complex.I * θ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]; push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  rw [e1, e2, SH_eq, SH_eq, S_eq, S_eq, bond]
  generalize (Real.cos θ : ℂ) = c; generalize (Real.sin θ : ℂ) = s
  simp only [add_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, at_comm h, smul_add, smul_sub, smul_smul]
  have hI := Complex.I_mul_I
  match_scalars
  · ring
  · linear_combination (2 * s) * hI
  · linear_combination (-2 * s) * hI
  · linear_combination (-2 * c) * hI
end ops

section torus
variable {L : ℕ} [NeZero L]
abbrev St (L : ℕ) := Fin 3 → ZMod L

/-- The Hamiltonian `XYT.H` of the proof is the textbook Hamiltonian. -/
theorem H_eq (hL : Even L) (θ : St L → Fin 3 → ℝ) : HXY L θ = XYT.H (d := 3) (L := L) fun b => θ b.1 b.2 := by
  unfold HXY XYT.H
  rw [neg_smul, smul_sum, Fintype.sum_prod_type]; congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [smul_sum]
  exact sum_congr rfl fun j _ => (bond_eq (XYT.tip_ne hL (x, j)) (θ x j)).symm

/-- `S¹_x S¹_y + S²_x S²_y`, a function of the unordered pair. -/
noncomputable def pair {Λ : Type} [Fintype Λ] [DecidableEq Λ] : Sym2 Λ → Matrix (Λ → Bool) (Λ → Bool) ℂ :=
  Sym2.lift ⟨fun x y => at' x s1 * at' y s1 + at' x s2 * at' y s2, fun x y => by
    by_cases h : x = y
    · rw [h]
    · show at' x s1 * at' y s1 + at' x s2 * at' y s2 = at' y s1 * at' x s1 + at' y s2 * at' x s2
      rw [at_comm h s1 s1, at_comm h s2 s2]⟩
/-- For `L ≥ 3` and no angle the Hamiltonian is `-2 ∑ (S¹S¹ + S²S²)` over the EDGES of the cubic lattice, every edge once. -/
theorem graph (hL : 3 ≤ L) [Fintype (cubic L).edgeSet] : HXY L 0 = -(2 : ℂ) • ∑ e ∈ (cubic L).edgeFinset, pair e := by
  have : Fact (1 < L) := ⟨by omega⟩
  have h2 : (1 : ZMod L) + 1 ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod L) = 0 := by push_cast; rw [← one_add_one_eq_two]; exact h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  have hne : ∀ (x : St L) j, x ≠ x + Pi.single j 1 := fun x j h => by have := congrFun h j; simp at this
  unfold HXY
  rw [← Fintype.sum_prod_type']
  congr 1
  refine sum_nbij (fun b : St L × Fin 3 => s(b.1, b.1 + Pi.single b.2 1)) (fun b _ => ?_) ?_ ?_ fun b _ => ?_
  · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, cubic, SimpleGraph.fromRel_adj]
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
      rw [mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, cubic, SimpleGraph.fromRel_adj] at he
      rcases he.2 with ⟨j, h⟩ | ⟨j, h⟩
      · exact ⟨(x, j), by simp, by rw [h]⟩
      · exact ⟨(y, j), by simp, by rw [h]; exact Sym2.eq_swap⟩
  · simp only [Pi.zero_apply, bond, Real.cos_zero, Real.sin_zero, pair, Sym2.lift_mk]
    simp

/-! ### 3. The lowest eigenvalue, and the theorem for the evenly spread twist -/
theorem low_spec (A : XYT.Bond 3 L → ℝ) : XYT.IsLowest (XYT.H A) (low (XYT.H A)) := by
  obtain ⟨E, hE⟩ := XYT.lowest_exists A
  have : low (XYT.H A) = E := hE.csInf_eq
  rw [this]; exact hE

/-- `low` is an eigenvalue, and no expectation is lower. -/
theorem low_eigen (hL : Even L) (θ : St L → Fin 3 → ℝ) : (∃ v : (St L → Bool) → ℂ, v ≠ 0 ∧ HXY L θ *ᵥ v = (low (HXY L θ) : ℂ) • v) ∧
    ∀ v : (St L → Bool) → ℂ, star v ⬝ᵥ v = 1 → low (HXY L θ) ≤ (star v ⬝ᵥ (HXY L θ *ᵥ v)).re := by
  rw [H_eq hL]
  refine ⟨(low_spec _).1, fun v hv => ?_⟩
  have h1 := XYT.lowest_le (XYT.H_herm fun b => θ b.1 b.2) (low_spec fun b => θ b.1 b.2) v
  have h2 : XYT.nrm v = 1 := by
    have := XYT.ev_one v; unfold XYT.ev at this; rw [one_mulVec, hv] at this; exact_mod_cast this.symm
  rw [h2, mul_one] at h1; exact h1

theorem uniform_twist (hL : Even L) (hL₀ : 10 ^ 10 ≤ L) (φ : ℝ) (hφ : |φ| ≤ Real.pi) :
    low (HXY L 0) + φ ^ 2 * L / 500 - 5 / 2 ≤ low (HXY L (uniform L φ)) := by
  rw [H_eq hL, H_eq hL]
  have h := XYT.twist_cost L hL (by omega) φ hφ _ _ (low_spec 0) (low_spec (XYT.twist 3 L φ))
  have e : (fun b : XYT.Bond 3 L => (0 : St L → Fin 3 → ℝ) b.1 b.2) = 0 := rfl
  have e' : (fun b : XYT.Bond 3 L => uniform L φ b.1 b.2) = XYT.twist 3 L φ := rfl
  rw [e, e']; linarith

/-! ### 4. Gauge equivalence: the twist at one plane -/
section gauge
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]
noncomputable def ph (θ : Λ → ℝ) (m : Λ → Bool) : ℝ := ∑ x, if m x = true then θ x else 0
/-- The unitary `exp(i ∑ θ_x n_x)`: every spin is turned about the 3-axis by its own angle. -/
noncomputable def U (θ : Λ → ℝ) : XYT.Op Λ := diagonal fun m => Complex.exp (Complex.I * ph θ m)
theorem UH (θ : Λ → ℝ) : (U θ)ᴴ = diagonal fun m => Complex.exp (-(Complex.I * ph θ m)) := by
  unfold U; rw [diagonal_conjTranspose]; congr 1; funext m; exact XYT.conj_exp _
theorem UU (θ : Λ → ℝ) : (U θ)ᴴ * U θ = 1 ∧ U θ * (U θ)ᴴ = 1 := by
  rw [UH, U, diagonal_mul_diagonal, diagonal_mul_diagonal]
  constructor <;> rw [← diagonal_one] <;> congr 1 <;> funext m <;> rw [← Complex.exp_add] <;> simp
theorem U_S (θ : Λ → ℝ) (x : Λ) : (U θ)ᴴ * XYT.S x * U θ = Complex.exp (Complex.I * θ x) • XYT.S x := by
  ext m n
  rw [UH, U, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  simp only [XYT.S, of_apply]
  split_ifs with h
  · have e : ph θ n - ph θ m = θ x := by
      unfold ph; rw [← sum_sub_distrib, sum_eq_single x]
      · rw [h.1, h.2]; simp
      · intro y _ hy; rw [h.2, Function.update_of_ne hy, sub_self]
      · simp
    rw [mul_one, mul_one, ← Complex.exp_add, ← e]; congr 1; push_cast; ring
  · simp
theorem U_hop (θ : Λ → ℝ) (x y : Λ) : (U θ)ᴴ * ((XYT.S x)ᴴ * XYT.S y) * U θ = Complex.exp (Complex.I * (θ y - θ x)) • ((XYT.S x)ᴴ * XYT.S y) := by
  have h1 : (U θ)ᴴ * ((XYT.S x)ᴴ * XYT.S y) * U θ = ((U θ)ᴴ * XYT.S x * U θ)ᴴ * ((U θ)ᴴ * XYT.S y * U θ) := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
    rw [← mul_assoc (U θ) (U θ)ᴴ, (UU θ).2, one_mul]
  rw [h1, U_S, U_S, conjTranspose_smul, smul_mul_smul_comm, RCLike.star_def, XYT.conj_exp, ← Complex.exp_add]; congr 2; ring
/-- Equal spectra. -/
theorem low_conj (K V W : XYT.Op Λ) (h : W * V = 1) (h' : V * W = 1) : low (W * K * V) = low K := by
  have key : ∀ (K V W : XYT.Op Λ), W * V = 1 → V * W = 1 → {e : ℝ | ∃ v : (Λ → Bool) → ℂ, v ≠ 0 ∧ (W * K * V) *ᵥ v = (e : ℂ) • v} ⊆
      {e : ℝ | ∃ v : (Λ → Bool) → ℂ, v ≠ 0 ∧ K *ᵥ v = (e : ℂ) • v} := by
    rintro K V W h h' e ⟨v, hv, hv'⟩
    refine ⟨V *ᵥ v, fun h0 => hv ?_, ?_⟩
    · rw [← one_mulVec v, ← h, ← mulVec_mulVec, h0, mulVec_zero]
    · have : V *ᵥ ((W * K * V) *ᵥ v) = K *ᵥ (V *ᵥ v) := by
        rw [mulVec_mulVec, mulVec_mulVec, ← mul_assoc, ← mul_assoc, h', one_mul]
      rw [← this, hv', mulVec_smul]
  unfold low; congr 1
  refine Set.Subset.antisymm (key K V W h h') ?_
  have h2 := key (W * K * V) W V h' h
  rwa [show V * (W * K * V) * W = K by rw [mul_assoc V, mul_assoc (W * K), h', mul_one, ← mul_assoc, h', one_mul]] at h2
end gauge

theorem gauge (A : XYT.Bond 3 L → ℝ) (θ : St L → ℝ) : (U θ)ᴴ * XYT.H A * U θ = XYT.H fun b => A b + θ (XYT.tip b) - θ b.1 := by
  unfold XYT.H
  rw [mul_neg, neg_mul, mul_sum, sum_mul]; congr 1
  refine sum_congr rfl fun b _ => ?_
  unfold XYT.hop
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, U_hop, U_hop, smul_smul, smul_smul, ← Complex.exp_add, ← Complex.exp_add]
  congr 3 <;> push_cast <;> ring

/-- The twisted boundary condition at one plane and the evenly spread twist have the same lowest energy (all even `L`, all real `φ`). -/
theorem plane_eq_uniform (hL : Even L) (φ : ℝ) : low (HXY L (plane L φ)) = low (HXY L (uniform L φ)) := by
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
  have h := gauge (L := L) (fun b => plane L φ b.1 b.2) fun x => φ / L * ((x 0).val : ℝ)
  rw [← low_conj (XYT.H fun b => plane L φ b.1 b.2) _ _ (UU fun x : St L => φ / L * ((x 0).val : ℝ)).1 (UU _).2, h]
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

/-- **The theorem for the twisted boundary condition.** -/
theorem plane_twist (hL : Even L) (hL₀ : 10 ^ 10 ≤ L) (φ : ℝ) (hφ : |φ| ≤ Real.pi) :
    low (HXY L 0) + φ ^ 2 * L / 500 - 5 / 2 ≤ low (HXY L (plane L φ)) := by
  rw [plane_eq_uniform hL]; exact uniform_twist hL hL₀ φ hφ

/-! ### 5. An upper bound, and the controls -/
theorem low_transpose {Λ : Type} [Fintype Λ] [DecidableEq Λ] {K : XYT.Op Λ} (hK : K.IsHermitian) : low Kᵀ = low K := by
  have key : ∀ K : XYT.Op Λ, K.IsHermitian → {e : ℝ | ∃ v : (Λ → Bool) → ℂ, v ≠ 0 ∧ K *ᵥ v = (e : ℂ) • v} ⊆ {e : ℝ | ∃ v : (Λ → Bool) → ℂ, v ≠ 0 ∧ Kᵀ *ᵥ v = (e : ℂ) • v} := by
    rintro K hK e ⟨v, hv, hv'⟩
    refine ⟨star v, fun h => hv (star_eq_zero.1 h), ?_⟩
    have h1 : Kᵀ *ᵥ star v = star (K *ᵥ v) := by rw [star_mulVec, hK.eq, mulVec_transpose]
    rw [h1, hv', star_smul]; simp
  unfold low; congr 1
  exact Set.Subset.antisymm (by have := key Kᵀ hK.transpose; rwa [transpose_transpose] at this) (key K hK)
theorem S_real {Λ : Type} [Fintype Λ] [DecidableEq Λ] (x : Λ) : (XYT.S x)ᵀ = (XYT.S x)ᴴ ∧ (XYT.S x)ᴴᵀ = XYT.S x := by
  constructor <;> ext m n <;> simp only [transpose_apply, conjTranspose_apply, XYT.S, of_apply] <;> split_ifs <;> simp
theorem H_transpose (A : XYT.Bond 3 L → ℝ) : (XYT.H A)ᵀ = XYT.H (-A) := by
  unfold XYT.H; rw [transpose_neg, transpose_sum]; congr 1
  refine sum_congr rfl fun b _ => ?_
  unfold XYT.hop
  rw [transpose_add, transpose_smul, transpose_smul, transpose_mul, transpose_mul, (S_real _).1, (S_real _).2, (S_real _).1, (S_real _).2, add_comm]
  simp only [Pi.neg_apply, Complex.ofReal_neg, mul_neg, neg_neg]
theorem hop_le (hL : Even L) (b : XYT.Bond 3 L) (ψ : XYT.Cfg (St L) → ℂ) : (XYT.ev ψ (XYT.hop 0 b)).re ≤ XYT.nrm ψ := by
  set D : XYT.Op (St L) := XYT.S b.1 - XYT.S (XYT.tip b) with hD
  have hne := XYT.tip_ne hL b
  have e : Dᴴ * D + Dᴴᴴ * Dᴴ = (2 : ℂ) • (1 : XYT.Op (St L)) - (2 : ℂ) • XYT.hop 0 b := by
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
theorem upper (hL : Even L) (A : XYT.Bond 3 L → ℝ) : low (XYT.H A) ≤ low (XYT.H (d := 3) (L := L) 0) + ∑ b, (1 - Real.cos (A b)) := by
  obtain ⟨ψ, hψ, hE⟩ := (low_spec (L := L) 0).1
  have hp := XYT.nrm_pos hψ
  have h1 := XYT.lowest_le (XYT.H_herm A) (low_spec A) ψ
  have h2 := XYT.lowest_le (XYT.H_herm (-A)) (low_spec (-A)) ψ
  have h3 : low (XYT.H (-A)) = low (XYT.H A) := by rw [← H_transpose, low_transpose (XYT.H_herm A)]
  have h4 : XYT.ev ψ (XYT.H 0) = ((low (XYT.H (d := 3) (L := L) 0) * XYT.nrm ψ : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← XYT.ev_one, ← XYT.ev_smul]; unfold XYT.ev; rw [hE, smul_mulVec, one_mulVec]
  have h5 : XYT.H A + XYT.H (-A) = (2 : ℂ) • XYT.H (d := 3) (L := L) 0 + ∑ b, ((2 * (1 - Real.cos (A b)) : ℝ) : ℂ) • XYT.hop 0 b := by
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
  rw [show ((2 : ℂ) * ((low (XYT.H (d := 3) (L := L) 0) * XYT.nrm ψ : ℝ) : ℂ)).re = 2 * (low (XYT.H (d := 3) (L := L) 0) * XYT.nrm ψ) by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]] at h6
  have h7 : ∑ b, 2 * (1 - Real.cos (A b)) * (XYT.ev ψ (XYT.hop 0 b)).re ≤ ∑ b, 2 * (1 - Real.cos (A b)) * XYT.nrm ψ :=
    sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hop_le hL b ψ) (by linarith [Real.cos_le_one (A b)])
  rw [← sum_mul, ← mul_sum] at h7
  rw [h3] at h2
  refine le_of_mul_le_mul_right ?_ hp
  rw [add_mul]; linarith

theorem uniform_upper (hL : Even L) (φ : ℝ) : low (HXY L (uniform L φ)) ≤ low (HXY L 0) + φ ^ 2 * L / 2 := by
  rw [H_eq hL, H_eq hL]
  refine (upper hL _).trans (add_le_add_right ?_ _)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  rw [Fintype.sum_prod_type]
  have h1 : ∀ x : St L, ∑ j, (1 - Real.cos (uniform L φ x j)) ≤ φ ^ 2 / (2 * L ^ 2) := fun x => by
    rw [Fin.sum_univ_three]; simp only [uniform, ite_true, Fin.reduceEq, ite_false, Real.cos_zero, sub_self, add_zero]
    have := Real.one_sub_sq_div_two_le_cos (x := φ / L)
    rw [div_pow] at this; rw [show φ ^ 2 / (2 * (L : ℝ) ^ 2) = φ ^ 2 / L ^ 2 / 2 by field_simp]; linarith
  refine (sum_le_sum fun x _ => h1 x).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp

theorem big (c C : ℝ) (hc : 0 < c) (L₀ : ℕ) : ∃ L : ℕ, ∃ _ : NeZero L, Even L ∧ L₀ ≤ L ∧ C < c * L := by
  obtain ⟨n, hn⟩ := exists_nat_gt (C / c)
  refine ⟨2 * (n + L₀ + 1), ⟨by omega⟩, even_two_mul _, by omega, ?_⟩
  rw [div_lt_iff₀ hc] at hn
  have : (0 : ℝ) ≤ L₀ := Nat.cast_nonneg _
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  push_cast; nlinarith
/-- Control 1: with any constant above `1/2` in the place of `1/500` the statement of `XYT.twist_cost` is false, whatever the additive constant and the smallest size. -/
theorem too_large (c C : ℝ) (hc : 1 / 2 < c) (L₀ : ℕ) : ¬ XYT.TwistCost c C L₀ := by
  intro h
  obtain ⟨L, _, h1, h2, h3⟩ := big (c - 1 / 2) C (by linarith) L₀
  have h4 := h L h1 h2 1 (by rw [abs_one]; linarith [Real.pi_gt_three]) _ _ (low_spec 0) (low_spec (XYT.twist 3 L 1))
  have h5 := uniform_upper h1 1
  rw [H_eq h1, H_eq h1] at h5
  change low (XYT.H (XYT.twist 3 L 1)) ≤ low (XYT.H 0) + _ at h5
  linarith
/-- Control 2: with the two energies exchanged it is false for every positive constant. -/
theorem wrong_sign (c C : ℝ) (hc : 0 < c) (L₀ : ℕ) : ¬ ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L → ∀ φ : ℝ, |φ| ≤ Real.pi →
    low (HXY L (plane L φ)) + c * φ ^ 2 * L - C ≤ low (HXY L 0) := by
  intro h
  obtain ⟨L, _, h1, h2, h3⟩ := big c C hc L₀
  have h4 := h L h1 h2 1 (by rw [abs_one]; linarith [Real.pi_gt_three])
  rw [plane_eq_uniform h1, H_eq h1, H_eq h1] at h4
  have h5 := XYT.diamagnetic h1 (low_spec (L := L) 0) _ (low_spec fun b => uniform L 1 b.1 b.2)
  change _ ≤ low (XYT.H fun b : XYT.Bond 3 L => (0 : St L → Fin 3 → ℝ) b.1 b.2) at h4
  change low (XYT.H fun b : XYT.Bond 3 L => (0 : St L → Fin 3 → ℝ) b.1 b.2) ≤ _ at h5
  linarith
/-- Control 3: without hopping it is false. -/
theorem no_hopping (C : ℝ) (L₀ : ℕ) : ¬ ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L → ∀ φ : ℝ, |φ| ≤ Real.pi → ∀ E₀ E : ℝ,
    XYT.IsLowest (0 : XYT.Op (St L)) E₀ → XYT.IsLowest (0 : XYT.Op (St L)) E → E₀ + φ ^ 2 * L / 500 - C ≤ E := by
  intro h
  obtain ⟨L, _, h1, h2, h3⟩ := big (1 / 500) C (by norm_num) L₀
  have h0 : XYT.IsLowest (0 : XYT.Op (St L)) 0 := by
    refine ⟨⟨fun _ => 1, fun h => one_ne_zero (congrFun h fun _ => true), by simp⟩, ?_⟩
    rintro e ⟨v, hv, hv'⟩
    rw [zero_mulVec, eq_comm, smul_eq_zero] at hv'
    exact le_of_eq (by exact_mod_cast (hv'.resolve_right hv).symm)
  have h4 := h L h1 h2 1 (by rw [abs_one]; linarith [Real.pi_gt_three]) 0 0 h0 h0
  linarith

/-! ### 6. What it says for large `L` -/
/-- For every `ε > 0` and all large even `L`, uniformly in `|φ| ≤ π`: `φ²/500 - ε ≤ [E(φ) - E(0)]/L ≤ φ²/2`. -/
theorem per_length (ε : ℝ) (hε : 0 < ε) : ∃ L₁ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₁ ≤ L → ∀ φ : ℝ, |φ| ≤ Real.pi →
    φ ^ 2 / 500 - ε ≤ (low (HXY L (plane L φ)) - low (HXY L 0)) / L ∧ (low (HXY L (plane L φ)) - low (HXY L 0)) / L ≤ φ ^ 2 / 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (5 / 2 / ε)
  refine ⟨max n (10 ^ 10), fun L _ hL hL1 φ hφ => ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have h1 := plane_twist hL ((le_max_right _ _).trans hL1) φ hφ
  have h2 := uniform_upper hL φ
  have h3 : (5 / 2 : ℝ) ≤ ε * L := by
    rw [div_lt_iff₀ hε] at hn
    have : (n : ℝ) ≤ L := by exact_mod_cast (le_max_left _ _).trans hL1
    nlinarith
  constructor
  · rw [le_div_iff₀ hL0]; linarith
  · rw [div_le_iff₀ hL0, plane_eq_uniform hL]; linarith
/-- The bound is positive: at `L = 10¹⁰`, `φ = π` it is above `10⁸`. -/
theorem not_empty : (10 : ℝ) ^ 8 ≤ Real.pi ^ 2 * ((10 ^ 10 : ℕ) : ℝ) / 500 - 5 / 2 := by
  have := Real.pi_gt_three; push_cast; nlinarith
end torus
end Textbook
