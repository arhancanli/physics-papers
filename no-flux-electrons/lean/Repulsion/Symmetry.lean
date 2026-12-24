/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Repulsion.Sectors
import BlockTwo.Anisotropy

/-!
# The symmetries of the five-site block: the pair is a singlet, the anisotropy has one component
The kernel states `f₁`, `f₂` are not known explicitly; `Pre` lists what `Repulsion.LowestPair` gives about them.
-/

open Matrix Finset GD EF MeasureTheory
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace RB
open OpIneq (kf blk_kf om)

/-- The block with its lowest energy subtracted. -/
def κV (E₀ : ℝ) : FreeAlgebra ℝ (Orb5 × Orb5) := kf blockV + (-E₀) • 1
def ωV : Bool → Orb5 → ℝ := om blockV
theorem blk_κV (E₀ : ℝ) {m : Type} [Fintype m] [DecidableEq m] (c : Orb5 → Matrix m m ℂ) : blk c (κV E₀) = blk c (kf blockV) + (-E₀) • 1 := by
  unfold κV; rw [map_add, map_smul, map_one]
theorem kk_κV (E₀ : ℝ) : (kk (κV E₀) : Mat Orb5) = kk (kf blockV) - (E₀ : ℂ) • 1 := by
  unfold kk; rw [blk_κV, ← Complex.coe_smul]; push_cast; rw [neg_smul, sub_eq_add_neg]
theorem κV_herm (E₀ : ℝ) : Herm (κV E₀) := fun m _ _ c h => by
  rw [blk_κV, conjTranspose_add, blockV_mirror.data.1 m c h, conjTranspose_smul, conjTranspose_one, star_trivial]

/-- What is known about the two states of least energy. -/
structure Pre (E₀ g : ℝ) (f₁ f₂ : Finset Orb5 → ℂ) : Prop where
  gpos : 0 < g
  r₁ : ∀ S, conj (f₁ S) = f₁ S
  r₂ : ∀ S, conj (f₂ S) = f₂ S
  n₁ : ∀ S, f₁ S ≠ 0 → S.card = 4
  n₂ : ∀ S, f₂ S ≠ 0 → S.card = 6
  u₁ : star f₁ ⬝ᵥ f₁ = 1
  u₂ : star f₂ ⬝ᵥ f₂ = 1
  k₁ : kk (κV E₀) *ᵥ f₁ = 0
  k₂ : kk (κV E₀) *ᵥ f₂ = 0
  gap : (g : ℂ) • (1 - (kb f₁ f₁ + kb f₂ f₂)) ≤ kk (κV E₀)

section sym
variable {E₀ g : ℝ} {f₁ f₂ : Finset Orb5 → ℂ}
theorem Pre.o₁₂ (H : Pre E₀ g f₁ f₂) : star f₁ ⬝ᵥ f₂ = 0 := num_ne H.n₁ H.n₂ (by norm_num)
theorem Pre.o₂₁ (H : Pre E₀ g f₁ f₂) : star f₂ ⬝ᵥ f₁ = 0 := num_ne H.n₂ H.n₁ (by norm_num)

/-- Pair correlations. -/
def Wc (_ : Pre E₀ g f₁ f₂) (X Y : Mat Orb5) (u : ℝ) : ℂ := star f₁ ⬝ᵥ ((X * ee (kk (κV E₀)) (-u) * Y) *ᵥ f₂)
/-- **A signed renaming of the modes that leaves `k` unchanged acts on the kernel by phases.** -/
theorem lamT (H : Pre E₀ g f₁ f₂) {φ : Orb5 → Orb5} {e : Orb5 → ℝ} (hφ : ∀ α, φ (φ α) = α) (he : ∀ α, e α * e α = 1) (hκ : blk (fun α => (e α : ℂ) • a (φ α)) (κV E₀) = blk a (κV E₀)) :
    ∃ lam : ℂ, ∀ {X Y X' Y' : Mat Orb5}, (∃ x y : Orb5 → ℝ, X = ∑ α, (x α : ℂ) • a α ∧ X' = ∑ α, (x α : ℂ) • ((e α : ℂ) • a (φ α)) ∧ Y = ∑ α, (y α : ℂ) • a α ∧ Y' = ∑ α, (y α : ℂ) • ((e α : ℂ) • a (φ α))) →
      ∀ u, Wc H X Y u = lam * Wc H X' Y' u ∧ (∀ f, f = f₁ ∨ f = f₂ → star f ⬝ᵥ ((Xᴴ * ee (kk (κV E₀)) (-u) * Y) *ᵥ f) = star f ⬝ᵥ ((X'ᴴ * ee (kk (κV E₀)) (-u) * Y') *ᵥ f)) := by
  let O : Matrix Orb5 Orb5 ℝ := Matrix.of fun α β => if β = φ α then e α else 0
  have hO : O * Oᵀ = 1 := by
    ext α β
    rw [mul_apply, sum_eq_single (φ α)]
    · by_cases h : α = β
      · subst h; simp [O, he]
      · have h1 : φ α ≠ φ β := fun e' => h (by rw [← hφ α, e', hφ])
        simp [O, h, h1]
    · intro γ _ hγ; simp [O, hγ]
    · intro h; exact absurd (mem_univ _) h
  have hOa : ∀ α, ∑ β, (O α β : ℂ) • (a β : Mat Orb5) = (e α : ℂ) • a (φ α) := fun α => by
    rw [sum_eq_single (φ α)]
    · simp [O]
    · intro β _ hβ; simp [O, hβ]
    · intro h; exact absurd (mem_univ _) h
  obtain ⟨U, u1, u2, u3⟩ := car_unitary hO
  have h1 : Uᴴ * U = 1 := mat_one fun ψ => by rw [← mulVec_mulVec]; exact u1 ψ
  have h2 : U * Uᴴ = 1 := mat_one fun ψ => by rw [← mulVec_mulVec]; exact u2 ψ
  have h3 : ∀ α, U * a α * Uᴴ = (e α : ℂ) • a (φ α) := fun α => by rw [u3 α, hOa, mul_assoc, h2, mul_one]
  have hk : U * kk (κV E₀) = kk (κV E₀) * U := by
    have h8 := conj_blk h1 h2 h3 (κV E₀)
    rw [hκ] at h8
    calc U * kk (κV E₀) = U * blk a (κV E₀) * Uᴴ * U := by rw [mul_assoc _ Uᴴ U, h1, mul_one]; rfl
      _ = _ := by rw [h8]; rfl
  have hconj : ∀ X Y : Mat Orb5, U * (X * Y) * Uᴴ = (U * X * Uᴴ) * (U * Y * Uᴴ) := fun X Y => by
    calc _ = U * X * 1 * Y * Uᴴ := by simp only [mul_one, mul_assoc]
      _ = _ := by rw [← h1]; simp only [mul_assoc]
  have hN : U * Nd = Nd * U := by
    have h4 : U * Nd * Uᴴ = Nd := by
      rw [Nd_sum, mul_sum, sum_mul]
      have h5 : ∀ α, U * ((a α)ᴴ * a α) * Uᴴ = (a (φ α))ᴴ * a (φ α) := fun α => by
        have h6 : U * (a α)ᴴ * Uᴴ = (e α : ℂ) • (a (φ α))ᴴ := by
          have := congrArg conjTranspose (h3 α)
          rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal] at this
          rw [mul_assoc]; exact this
        rw [hconj, h6, h3, smul_mul_smul_comm, ← Complex.ofReal_mul, he, Complex.ofReal_one, one_smul]
      rw [sum_congr rfl fun α _ => h5 α]
      exact Equiv.sum_comp (⟨φ, φ, hφ, hφ⟩ : Orb5 ≃ Orb5) fun α => (a α : Mat Orb5)ᴴ * a α
    calc U * Nd = U * Nd * Uᴴ * U := by rw [mul_assoc _ Uᴴ U, h1, mul_one]
      _ = _ := by rw [h4]
  -- the action on the kernel
  have p_H : (kb f₁ f₁ + kb f₂ f₂)ᴴ = kb f₁ f₁ + kb f₂ f₂ := by rw [conjTranspose_add, kb_H, kb_H]
  have p_sq : (kb f₁ f₁ + kb f₂ f₂) * (kb f₁ f₁ + kb f₂ f₂) = kb f₁ f₁ + kb f₂ f₂ := by
    rw [add_mul, mul_add, mul_add, kb_kb, kb_kb, kb_kb, kb_kb, H.u₁, H.u₂, H.o₁₂, H.o₂₁]; simp
  have hker : ∀ {f : Finset Orb5 → ℂ}, kk (κV E₀) *ᵥ f = 0 → U *ᵥ f = (star f₁ ⬝ᵥ (U *ᵥ f)) • f₁ + (star f₂ ⬝ᵥ (U *ᵥ f)) • f₂ := fun {f} hf => by
    have h4 := ker_mem_gen H.gpos p_H p_sq H.gap (v := U *ᵥ f) (by rw [mulVec_mulVec, ← hk, ← mulVec_mulVec, hf, mulVec_zero])
    rw [add_mulVec, kb_vec, kb_vec] at h4; exact h4.symm
  have hU0 : EF.Num 0 U := by unfold EF.Num; rw [Complex.ofReal_zero, zero_smul, add_zero]; exact hN.symm
  have x1 := hker H.k₁; have x2 := hker H.k₂
  rw [num_zero hU0 H.n₂ H.n₁ (by norm_num), zero_smul, add_zero] at x1
  rw [num_zero hU0 H.n₁ H.n₂ (by norm_num), zero_smul, zero_add] at x2
  set z := star f₁ ⬝ᵥ (U *ᵥ f₁); set w := star f₂ ⬝ᵥ (U *ᵥ f₂)
  have unitU : ∀ {f : Finset Orb5 → ℂ}, star f ⬝ᵥ f = 1 → star (U *ᵥ f) ⬝ᵥ (U *ᵥ f) = 1 := fun {f} hf => by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, h1, vecMul_one, hf]
  have hz : conj z * z = 1 := by
    have := unitU H.u₁; rw [x1, star_smul, smul_dotProduct, dotProduct_smul, H.u₁, smul_eq_mul, smul_eq_mul, mul_one] at this; exact this
  have hw : conj w * w = 1 := by
    have := unitU H.u₂; rw [x2, star_smul, smul_dotProduct, dotProduct_smul, H.u₂, smul_eq_mul, smul_eq_mul, mul_one] at this; exact this
  have hE : ∀ t, U * ee (kk (κV E₀)) t * Uᴴ = ee (kk (κV E₀)) t := fun t => by
    have hc : Commute U (ee (kk (κV E₀)) t) := (Commute.smul_right (show Commute U (kk (κV E₀)) from hk) (t : ℂ)).exp_right
    rw [hc.eq, mul_assoc, h2, mul_one]
  have move : ∀ (f f' : Finset Orb5 → ℂ) (M : Mat Orb5), star f ⬝ᵥ (M *ᵥ f') = star (U *ᵥ f) ⬝ᵥ ((U * M * Uᴴ) *ᵥ (U *ᵥ f')) := fun f f' M => by
    have e1 : (U * M * Uᴴ) *ᵥ (U *ᵥ f') = U *ᵥ (M *ᵥ f') := by rw [mulVec_mulVec, mul_assoc _ Uᴴ U, h1, mul_one, ← mulVec_mulVec]
    rw [e1, dot_H U, mulVec_mulVec, h1, one_mulVec]
  refine ⟨conj z * w, fun {X Y X' Y'} hXY u => ?_⟩
  obtain ⟨x, y, eX, eX', eY, eY'⟩ := hXY
  have hX : U * X * Uᴴ = X' := by
    rw [eX, eX', mul_sum, sum_mul]; exact sum_congr rfl fun α _ => by rw [mul_smul_comm, smul_mul_assoc, h3]
  have hY : U * Y * Uᴴ = Y' := by
    rw [eY, eY', mul_sum, sum_mul]; exact sum_congr rfl fun α _ => by rw [mul_smul_comm, smul_mul_assoc, h3]
  have hXH : U * Xᴴ * Uᴴ = X'ᴴ := by rw [← hX, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
  constructor
  · unfold Wc
    rw [move, hconj, hconj, hX, hY, hE, x1, x2, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc] <;> rfl
  · rintro f (rfl | rfl)
    · rw [move, hconj, hconj, hXH, hY, hE, x1, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, RCLike.star_def, hz, one_mul]
    · rw [move, hconj, hconj, hXH, hY, hE, x2, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, RCLike.star_def, hw, one_mul]


def oT (i : Fin 5) (s : Bool) : Orb5 := toLex (i, s)
theorem oT_ne {i j : Fin 5} {s s' : Bool} (h : ¬(i = j ∧ s = s')) : oT i s ≠ oT j s' := fun e => h ⟨congrArg (fun z => (ofLex z).1) e, congrArg (fun z => (ofLex z).2) e⟩
theorem sum_orb {M : Type} [AddCommMonoid M] (F : Orb5 → M) : ∑ α, F α = ∑ i, ∑ s, F (oT i s) := by
  rw [← Equiv.sum_comp (toLex : Fin 5 × Bool ≃ Orb5) F]; exact Fintype.sum_prod_type (fun x : Fin 5 × Bool => F (toLex x))
def φr (α : Orb5) : Orb5 := toLex ((ofLex α).1, !(ofLex α).2)
def er (α : Orb5) : ℝ := if (ofLex α).2 = true then 1 else -1
def esg (α : Orb5) : ℝ := if (ofLex α).2 = true then -1 else 1
theorem rot_κ (E₀ : ℝ) : blk (fun α => (er α : ℂ) • a (φr α)) (κV E₀) = (blk a (κV E₀) : Mat Orb5) := by
  have h0 : ∀ i j s, ((fun α => (er α : ℂ) • (a (φr α) : Mat Orb5)) (toLex (i, s)))ᴴ * (fun α => (er α : ℂ) • (a (φr α) : Mat Orb5)) (toLex (j, s)) = (a (toLex (i, !s)))ᴴ * a (toLex (j, !s)) := fun i j s => by
    show ((er (oT i s) : ℂ) • (a (oT i (!s)) : Mat Orb5))ᴴ * ((er (oT j s) : ℂ) • a (oT j (!s))) = _
    have : er (oT i s) * er (oT j s) = 1 := by unfold er oT; cases s <;> simp
    rw [conjTranspose_smul, smul_mul_smul_comm, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, this, Complex.ofReal_one, one_smul]; rfl
  rw [blk_κV, blk_κV, blk_kf, blk_kf]
  simp only [h0, Fintype.sum_bool, Bool.not_true, Bool.not_false]
  have hc : ∑ i : Fin 5, ((a (toLex (i, false)))ᴴ * a (toLex (i, false)) - (1 / 2 : ℝ) • (1 : Mat Orb5)) * ((a (toLex (i, true)))ᴴ * a (toLex (i, true)) - (1 / 2 : ℝ) • 1)
      = ∑ i : Fin 5, ((a (toLex (i, true)))ᴴ * a (toLex (i, true)) - (1 / 2 : ℝ) • (1 : Mat Orb5)) * ((a (toLex (i, false)))ᴴ * a (toLex (i, false)) - (1 / 2 : ℝ) • 1) := sum_congr rfl fun i _ =>
    (((OpIneq.number_comm car_a (α := (toLex (i, false) : Orb5)) (β := toLex (i, true)) (oT_ne (i := i) (j := i) (s := false) (s' := true) (by simp))).sub_right ((Commute.one_right _).smul_right _)).sub_left ((Commute.one_left _).smul_left _)).eq
  rw [hc, add_comm (∑ i, ∑ j, blockV.t i j • ((a (toLex (i, false)))ᴴ * a (toLex (j, false)) : Mat Orb5))]
theorem ref_κ (E₀ : ℝ) : blk (fun α => (esg α : ℂ) • a α) (κV E₀) = (blk a (κV E₀) : Mat Orb5) := by
  have h0 : ∀ i j s, ((fun α => (esg α : ℂ) • (a α : Mat Orb5)) (toLex (i, s)))ᴴ * (fun α => (esg α : ℂ) • (a α : Mat Orb5)) (toLex (j, s)) = (a (toLex (i, s)))ᴴ * a (toLex (j, s)) := fun i j s => by
    show ((esg (oT i s) : ℂ) • (a (oT i s) : Mat Orb5))ᴴ * ((esg (oT j s) : ℂ) • a (oT j s)) = _
    have : esg (oT i s) * esg (oT j s) = 1 := by unfold esg oT; cases s <;> simp
    rw [conjTranspose_smul, smul_mul_smul_comm, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, this, Complex.ofReal_one, one_smul]; rfl
  rw [blk_κV, blk_κV, blk_kf, blk_kf]; simp only [h0]
theorem ωV_oT (s s' : Bool) (i : Fin 5) : ωV s (oT i s') = if s' = s then (cz i : ℝ) else 0 := rfl
theorem oo_ref (s : Bool) : ∑ α, (ωV s α : ℂ) • ((esg α : ℂ) • (a α : Mat Orb5)) = ((if s = true then -1 else 1 : ℝ) : ℂ) • oo ωV s := by
  unfold oo; rw [sum_orb, sum_orb, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h3 : ∀ s', esg (oT i s') = if s' = true then -1 else 1 := fun s' => rfl
  simp only [Fintype.sum_bool, ωV_oT, h3]
  cases s <;> simp
theorem oo_rot (s : Bool) : ∑ α, (ωV s α : ℂ) • ((er α : ℂ) • (a (φr α) : Mat Orb5)) = ((if s = true then 1 else -1 : ℝ) : ℂ) • oo ωV (!s) := by
  unfold oo; rw [sum_orb, sum_orb, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h1 : ∀ s' : Bool, φr (oT i s') = oT i (!s') := fun s' => rfl
  have h3 : ∀ s', er (oT i s') = if s' = true then 1 else -1 := fun s' => rfl
  simp only [Fintype.sum_bool, h1, Bool.not_true, Bool.not_false, ωV_oT, h3]
  cases s <;> simp
/-- The action of the contact orbital in the code. -/
def oz (s : Bool) (f : ℕ → ℚ) (i : ℕ) : ℚ := let e := if s = true then 1 else 0; 30 * az e f i - 5 * az (2 + e) f i - 5 * az (4 + e) f i - 6 * az (6 + e) f i - 6 * az (8 + e) f i
theorem oo_Ve (s : Bool) (f : ℕ → ℚ) : oo ωV s *ᵥ Ve f = Ve (oz s f) := by
  unfold oo; rw [sum_mulVec, sum_orb, Fin.sum_univ_five]
  simp only [Fintype.sum_bool, smul_mulVec, a_Ve, ωV_oT]
  funext S
  cases s <;> simp [Ve, oz, cz, ps, oT] <;> ring
theorem Wc_smul (H : Pre E₀ g f₁ f₂) (x y : ℝ) (X Y : Mat Orb5) (u : ℝ) : Wc H ((x : ℂ) • X) ((y : ℂ) • Y) u = ((x * y : ℝ) : ℂ) * Wc H X Y u := by
  unfold Wc; rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.ofReal_mul]
/-- **The pair is a singlet**: the correlation is antisymmetric in the spins, at every time. -/
theorem antiT (H : Pre E₀ g f₁ f₂) (n0 : Wc H (oo ωV true) (oo ωV false) 0 ≠ 0) (i j : Bool) (u : ℝ) : Wc H (oo ωV j) (oo ωV i) u = -Wc H (oo ωV i) (oo ωV j) u := by
  obtain ⟨l1, h1⟩ := lamT H (φ := φr) (e := er) (fun α => by unfold φr; simp) (fun α => by unfold er; split_ifs <;> norm_num) (rot_κ E₀)
  obtain ⟨l2, h2⟩ := lamT H (φ := id) (e := esg) (fun α => rfl) (fun α => by unfold esg; split_ifs <;> norm_num) (ref_κ E₀)
  have hr : ∀ i j : Bool, ∀ u, Wc H (oo ωV i) (oo ωV j) u = l1 * Wc H (((if i = true then 1 else -1 : ℝ) : ℂ) • oo ωV (!i)) (((if j = true then 1 else -1 : ℝ) : ℂ) • oo ωV (!j)) u := fun i j u =>
    (h1 ⟨ωV i, ωV j, rfl, (oo_rot i).symm, rfl, (oo_rot j).symm⟩ u).1
  have hs : ∀ i j : Bool, ∀ u, Wc H (oo ωV i) (oo ωV j) u = l2 * Wc H (((if i = true then -1 else 1 : ℝ) : ℂ) • oo ωV i) (((if j = true then -1 else 1 : ℝ) : ℂ) • oo ωV j) u := fun i j u =>
    (h2 ⟨ωV i, ωV j, rfl, (oo_ref i).symm, rfl, (oo_ref j).symm⟩ u).1
  simp only [Wc_smul H] at hr hs
  have a0 : Wc H (oo ωV false) (oo ωV true) 0 = -Wc H (oo ωV true) (oo ωV false) 0 := by
    have hc : ∀ s s' : Bool, (oo ωV s * oo ωV s' : Mat Orb5) = -(oo ωV s' * oo ωV s) := fun s s' => by
      unfold oo; rw [sum_mul_sum, sum_mul_sum, sum_comm, ← sum_neg_distrib]
      refine sum_congr rfl fun α _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun β _ => by rw [smul_mul_smul_comm, smul_mul_smul_comm, a_a, smul_neg, mul_comm]
    unfold Wc; rw [neg_zero, ee_zero, mul_one, mul_one, hc, neg_mulVec, dotProduct_neg]
  have v1 : l1 = 1 := by
    have := hr true false 0
    simp only [Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false, a0] at this
    have h3 : (l1 - 1) * Wc H (oo ωV true) (oo ωV false) 0 = 0 := by push_cast at this; linear_combination -this
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right n0)
  have v2 : l2 = -1 := by
    have := hs true false 0
    simp only [if_true, Bool.false_eq_true, if_false] at this
    have h3 : (l2 + 1) * Wc H (oo ωV true) (oo ωV false) 0 = 0 := by push_cast at this; linear_combination this
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 h3).resolve_right n0)
  have d0 : ∀ s : Bool, Wc H (oo ωV s) (oo ωV s) u = 0 := fun s => by
    have := hs s s u; rw [v2] at this
    have h4 : ((if s = true then -1 else 1 : ℝ) * (if s = true then -1 else 1)) = 1 := by cases s <;> norm_num
    rw [h4] at this; push_cast at this
    have h5 : (2 : ℂ) * Wc H (oo ωV s) (oo ωV s) u = 0 := by linear_combination this
    exact (mul_eq_zero.1 h5).resolve_left two_ne_zero
  have tf := hr true false u
  rw [v1] at tf
  simp only [Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false] at tf
  push_cast at tf
  cases i <;> cases j
  · rw [d0, neg_zero]
  · linear_combination tf
  · linear_combination tf
  · rw [d0, neg_zero]


/-- **The five-site block with repulsion satisfies (P1) and (P2)**, if `Pre` holds and the pair amplitude at time 0 does not vanish. -/
def blk5 (H : Pre E₀ g f₁ f₂) (n0 : Wc H (oo ωV true) (oo ωV false) 0 ≠ 0) : PB (κV E₀) ωV where
  R := blockV_mirror.data.2.choose
  herm := κV_herm E₀
  orth := blockV_mirror.data.2.choose_spec.1
  ph := fun m _ _ c h => by rw [blk_κV, blk_κV]; congr 1; exact blockV_mirror.data.2.choose_spec.2.1 m c h
  fix := blockV_mirror.data.2.choose_spec.2.2
  fm := f₁
  fp := f₂
  n₀ := 4
  n₀_even := by decide
  num_m := H.n₁
  num_p := H.n₂
  real_m := H.r₁
  real_p := H.r₂
  unit_m := H.u₁
  unit_p := H.u₂
  ker_m := H.k₁
  ker_p := H.k₂
  g := g
  g_pos := H.gpos
  gap := H.gap
  anti := fun i j u _ => antiT H n0 i j u
theorem xi_comp (H : Pre E₀ g f₁ f₂) (n0 : Wc H (oo ωV true) (oo ωV false) 0 ≠ 0) (u : ℝ) : (blk5 H n0).xi true false u = 0 ∧ (blk5 H n0).xi false true u = 0 ∧ (blk5 H n0).xi false false u = (blk5 H n0).xi true true u := by
  obtain ⟨l1, h1⟩ := lamT H (φ := φr) (e := er) (fun α => by unfold φr; simp) (fun α => by unfold er; split_ifs <;> norm_num) (rot_κ E₀)
  obtain ⟨l2, h2⟩ := lamT H (φ := id) (e := esg) (fun α => rfl) (fun α => by unfold esg; split_ifs <;> norm_num) (ref_κ E₀)
  have hr : ∀ f, (f = f₁ ∨ f = f₂) → star f ⬝ᵥ (((oo ωV true)ᴴ * ee (kk (κV E₀)) (-|u|) * oo ωV true) *ᵥ f)
      = star f ⬝ᵥ (((((if true = true then 1 else -1 : ℝ) : ℂ) • oo ωV (!true))ᴴ * ee (kk (κV E₀)) (-|u|) * (((if true = true then 1 else -1 : ℝ) : ℂ) • oo ωV (!true))) *ᵥ f) := fun f hf =>
    (h1 ⟨ωV true, ωV true, rfl, (oo_rot true).symm, rfl, (oo_rot true).symm⟩ |u|).2 f hf
  have hs : ∀ (i j : Bool) f, (f = f₁ ∨ f = f₂) → star f ⬝ᵥ (((oo ωV i)ᴴ * ee (kk (κV E₀)) (-|u|) * oo ωV j) *ᵥ f)
      = star f ⬝ᵥ (((((if i = true then -1 else 1 : ℝ) : ℂ) • oo ωV i)ᴴ * ee (kk (κV E₀)) (-|u|) * (((if j = true then -1 else 1 : ℝ) : ℂ) • oo ωV j)) *ᵥ f) := fun i j f hf =>
    (h2 ⟨ωV i, ωV j, rfl, (oo_ref i).symm, rfl, (oo_ref j).symm⟩ |u|).2 f hf
  have z : ∀ i j : Bool, i ≠ j → ∀ f, f = f₁ ∨ f = f₂ → star f ⬝ᵥ (((oo ωV i)ᴴ * ee (kk (κV E₀)) (-|u|) * oo ωV j) *ᵥ f) = 0 := fun i j hij f hf => by
    have := hs i j f hf
    rw [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, ← Complex.ofReal_mul] at this
    have h4 : ((if i = true then -1 else 1 : ℝ) * (if j = true then -1 else 1)) = -1 := by cases i <;> cases j <;> simp at hij ⊢
    rw [h4] at this; push_cast at this
    have h5 : (2 : ℂ) * (star f ⬝ᵥ (((oo ωV i)ᴴ * ee (kk (κV E₀)) (-|u|) * oo ωV j) *ᵥ f)) = 0 := by linear_combination this
    exact (mul_eq_zero.1 h5).resolve_left two_ne_zero
  have x0 : ∀ i j : Bool, i ≠ j → (blk5 H n0).xi i j u = 0 := fun i j hij => by
    show ((star f₂ ⬝ᵥ (((oo ωV i)ᴴ * ee (kk (κV E₀)) (-|u|) * oo ωV j) *ᵥ f₂)).re - (star f₁ ⬝ᵥ (((oo ωV i)ᴴ * ee (kk (κV E₀)) (-|u|) * oo ωV j) *ᵥ f₁)).re) / 2 = 0
    rw [z i j hij _ (Or.inr rfl), z i j hij _ (Or.inl rfl)]; simp
  refine ⟨x0 _ _ (by simp), x0 _ _ (by simp), ?_⟩
  show ((star f₂ ⬝ᵥ (((oo ωV false)ᴴ * ee (kk (κV E₀)) (-|u|) * oo ωV false) *ᵥ f₂)).re - (star f₁ ⬝ᵥ (((oo ωV false)ᴴ * ee (kk (κV E₀)) (-|u|) * oo ωV false) *ᵥ f₁)).re) / 2
    = ((star f₂ ⬝ᵥ (((oo ωV true)ᴴ * ee (kk (κV E₀)) (-|u|) * oo ωV true) *ᵥ f₂)).re - (star f₁ ⬝ᵥ (((oo ωV true)ᴴ * ee (kk (κV E₀)) (-|u|) * oo ωV true) *ᵥ f₁)).re) / 2
  rw [hr f₂ (Or.inr rfl), hr f₁ (Or.inl rfl)]; simp

end sym
end RB
#print axioms RB.blk5
#print axioms RB.xi_comp
