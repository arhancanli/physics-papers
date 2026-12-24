/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TwoCopies.Torus

/-!
# The assumptions of the comparison inequality on the torus can be satisfied

For `μ > -6` there is a normalised ground state of `H(0)` with a sharp number of particles and `order ψ > 0`: take the part of any
ground state with a fixed particle number, and then the absolute values of its entries.
-/

open Matrix Finset Function
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace TwoCopies

section general
variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B]

/-- The number of particles. -/
def cnt (σ : V → Bool) : ℕ := (univ.filter fun x => σ x = true).card

theorem cnt_hop {σ : V → Bool} {x y : V} (h1 : σ x = true) (h2 : σ y = false) : cnt (update (update σ x false) y true) = cnt σ := by
  have hxy : x ≠ y := fun e => by rw [e, h2] at h1; exact absurd h1 (by decide)
  have e : (univ.filter fun z => update (update σ x false) y true z = true) = insert y ((univ.filter fun z => σ z = true).erase x) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase]
    by_cases hy : z = y
    · subst hy; simp
    · by_cases hx : z = x
      · subst hx; simp [hy]
      · simp [hy, hx]
  have hx : x ∈ univ.filter fun z => σ z = true := by simp [h1]
  unfold cnt
  rw [e, card_insert_of_notMem (by simp [h2]), card_erase_of_mem hx]
  exact Nat.sub_add_cancel (card_pos.2 ⟨x, hx⟩)

theorem number_total (f : (V → Bool) → ℂ) (σ : V → Bool) : ((∑ x, (S x)ᴴ * S x) *ᵥ f) σ = cnt σ * f σ := by
  rw [sum_mulVec, Finset.sum_apply]
  simp only [number_act]
  rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl

theorem H_act {s t : B → V} (hst : ∀ b, s b ≠ t b) (μ : V → ℝ) (f : (V → Bool) → ℂ) (σ : V → Bool) : (H s t μ 0 *ᵥ f) σ =
    -∑ b, ((if σ (s b) = true ∧ σ (t b) = false then f (update (update σ (s b) false) (t b) true) else 0) +
      if σ (t b) = true ∧ σ (s b) = false then f (update (update σ (t b) false) (s b) true) else 0)
    - ∑ x, (μ x : ℂ) * if σ x = true then f σ else 0 := by
  have e : H s t μ 0 = -∑ b, ((S (s b))ᴴ * S (t b) + (S (t b))ᴴ * S (s b)) - ∑ x : V, (μ x : ℂ) • ((S x)ᴴ * S x) := by simp [H]
  rw [e, sub_mulVec, neg_mulVec, sum_mulVec, sum_mulVec, Pi.sub_apply, Pi.neg_apply, Finset.sum_apply, Finset.sum_apply]
  refine congrArg₂ HSub.hSub (congrArg Neg.neg (sum_congr rfl fun b _ => ?_)) (sum_congr rfl fun x _ => ?_)
  · rw [add_mulVec, Pi.add_apply, SHS_act (hst b), SHS_act (hst b).symm]
  · rw [smul_mulVec, Pi.smul_apply, number_act, smul_eq_mul]

/-- The part with `N` particles. -/
theorem H_sector {s t : B → V} (hst : ∀ b, s b ≠ t b) (μ : V → ℝ) (f : (V → Bool) → ℂ) (N : ℕ) :
    H s t μ 0 *ᵥ (fun σ => if cnt σ = N then f σ else 0) = fun σ => if cnt σ = N then (H s t μ 0 *ᵥ f) σ else 0 := by
  funext σ
  rw [H_act hst, H_act hst]
  by_cases h : cnt σ = N
  · rw [ite_eq_left h, ite_eq_left h]
    refine congrArg₂ HSub.hSub (congrArg Neg.neg (sum_congr rfl fun b _ => ?_)) rfl
    · refine congrArg₂ HAdd.hAdd ?_ ?_
      · by_cases h1 : σ (s b) = true ∧ σ (t b) = false
        · rw [ite_eq_left h1, ite_eq_left h1, cnt_hop h1.1 h1.2, ite_eq_left h]
        · rw [ite_eq_right h1, ite_eq_right h1]
      · by_cases h1 : σ (t b) = true ∧ σ (s b) = false
        · rw [ite_eq_left h1, ite_eq_left h1, cnt_hop h1.1 h1.2, ite_eq_left h]
        · rw [ite_eq_right h1, ite_eq_right h1]
  · rw [ite_eq_right h]
    have e1 : ∀ b, (if σ (s b) = true ∧ σ (t b) = false then
        (if cnt (update (update σ (s b) false) (t b) true) = N then f (update (update σ (s b) false) (t b) true) else 0) else 0) = 0 := fun b => by
      by_cases h1 : σ (s b) = true ∧ σ (t b) = false
      · rw [ite_eq_left h1, cnt_hop h1.1 h1.2, ite_eq_right h]
      · rw [ite_eq_right h1]
    have e2 : ∀ b, (if σ (t b) = true ∧ σ (s b) = false then
        (if cnt (update (update σ (t b) false) (s b) true) = N then f (update (update σ (t b) false) (s b) true) else 0) else 0) = 0 := fun b => by
      by_cases h1 : σ (t b) = true ∧ σ (s b) = false
      · rw [ite_eq_left h1, cnt_hop h1.1 h1.2, ite_eq_right h]
      · rw [ite_eq_right h1]
    simp [e1, e2, h]

/-- The absolute values have at most the same energy. -/
theorem abs_energy {s t : B → V} (hst : ∀ b, s b ≠ t b) (μ : V → ℝ) (f : (V → Bool) → ℂ) :
    (star (fun σ => (‖f σ‖ : ℂ)) ⬝ᵥ (H s t μ 0 *ᵥ fun σ => (‖f σ‖ : ℂ))).re ≤ (star f ⬝ᵥ (H s t μ 0 *ᵥ f)).re := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply]
  refine sum_le_sum fun σ _ => ?_
  rw [H_act hst, H_act hst]
  have h1 : ∀ (p : Prop) [Decidable p] (τ : V → Bool), (star (f σ) * if p then f τ else 0).re ≤
      (star (‖f σ‖ : ℂ) * if p then (‖f τ‖ : ℂ) else 0).re := fun p _ τ => by
    split_ifs
    · refine (Complex.re_le_norm _).trans (le_of_eq ?_)
      rw [norm_mul, norm_star, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    · simp
  have h2 : ∀ x, (star (f σ) * ((μ x : ℂ) * if σ x = true then f σ else 0)).re =
      (star (‖f σ‖ : ℂ) * ((μ x : ℂ) * if σ x = true then (‖f σ‖ : ℂ) else 0)).re := fun x => by
    split_ifs
    · have e : star (f σ) * f σ = star (‖f σ‖ : ℂ) * (‖f σ‖ : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.conj_ofReal]; ring
      rw [mul_left_comm, e, mul_left_comm]
    · simp
  simp only [mul_sub, mul_neg, mul_sum, mul_add, Complex.sub_re, Complex.neg_re, Complex.re_sum, Complex.add_re]
  rw [sum_congr rfl fun x _ => h2 x]
  refine sub_le_sub_right (neg_le_neg (sum_le_sum fun b _ => add_le_add (h1 _ _) (h1 _ _))) _

/-- If the ground state energy is negative, there is a ground state with a sharp number of particles that is not annihilated by `∑ S_x`. -/
theorem exists_positive {s t : B → V} (hst : ∀ b, s b ≠ t b) (μ : V → ℝ) (hE : E (H s t μ 0) < 0) : ∃ (N : ℕ) (g : (V → Bool) → ℂ),
    g ≠ 0 ∧ H s t μ 0 *ᵥ g = (E (H s t μ 0) : ℂ) • g ∧ (∑ x, (S x)ᴴ * S x) *ᵥ g = (N : ℂ) • g ∧ T *ᵥ g ≠ 0 := by
  have hh := H_herm s t μ 0
  obtain ⟨f, hf, h1⟩ := (E_isLeast hh).1
  obtain ⟨σ₀, hσ⟩ := Function.ne_iff.1 hf
  set N := cnt σ₀
  set k : (V → Bool) → ℂ := fun σ => if cnt σ = N then f σ else 0 with hk
  have hk1 : H s t μ 0 *ᵥ k = (E (H s t μ 0) : ℂ) • k := by
    rw [hk, H_sector hst, h1]; funext σ
    simp only [Pi.smul_apply]; split_ifs <;> simp
  set g : (V → Bool) → ℂ := fun σ => (‖k σ‖ : ℂ) with hg
  have hg0 : g σ₀ ≠ 0 := by simp only [hg, hk, N, if_true]; exact_mod_cast norm_ne_zero_iff.2 hσ
  have hgg : star g ⬝ᵥ g = star k ⬝ᵥ k := by
    simp only [dotProduct, Pi.star_apply, hg]
    refine sum_congr rfl fun σ _ => ?_
    rw [Complex.star_def, Complex.conj_ofReal, Complex.conj_mul']; ring
  have hX := psd_sub_E hh
  have hzero : (H s t μ 0 - (E (H s t μ 0) : ℂ) • 1) *ᵥ g = 0 := by
    refine hX.dotProduct_mulVec_zero_iff.1 ?_
    have h2 := (posSemidef_iff_dotProduct_mulVec.1 hX).2 g
    refine le_antisymm ?_ h2
    refine Complex.le_def.2 ⟨?_, (Complex.le_def.1 h2).2.symm⟩
    have h3 := abs_energy hst μ k
    rw [hk1, dotProduct_smul, ← hgg] at h3
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re, Complex.zero_re]
    linarith
  have hg1 : H s t μ 0 *ᵥ g = (E (H s t μ 0) : ℂ) • g := by
    rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hzero
  refine ⟨N, g, fun h => hg0 (by rw [h]; rfl), hg1, ?_, fun hT => ?_⟩
  · funext σ
    rw [number_total, Pi.smul_apply, smul_eq_mul]
    by_cases h : cnt σ = N
    · rw [h]
    · simp [hg, hk, h]
  · -- `∑ S_x g = 0` would mean that only the empty configuration occurs, and its energy is `0`
    have h4 : ∀ (σ : V → Bool) (x : V), σ x = true → g σ = 0 := by
      intro σ x hx
      have h5 := congrFun hT (update σ x false)
      rw [T, sum_mulVec, Finset.sum_apply, Pi.zero_apply] at h5
      have h6 : ∀ y ∈ univ, 0 ≤ ((S y *ᵥ g) (update σ x false)) := fun y _ => by
        rw [S_act]; split_ifs
        · exact le_rfl
        · simp only [hg]; exact_mod_cast norm_nonneg _
      have h7 := (sum_eq_zero_iff_of_nonneg h6).1 h5 x (mem_univ x)
      rwa [S_act, update_self, ite_eq_right (by decide), update_idem, ← hx, update_eq_self] at h7
    have h8 : ∀ x, σ₀ x = false := fun x => by
      by_contra hc; exact hg0 (h4 σ₀ x (by simpa using hc))
    have h9 := congrFun hg1 σ₀
    rw [H_act hst, Pi.smul_apply, smul_eq_mul] at h9
    simp only [h8, Bool.false_eq_true, false_and, if_false, mul_zero, add_zero, sum_const_zero, neg_zero, sub_zero] at h9
    rcases mul_eq_zero.1 h9.symm with h10 | h10
    · exact hE.ne (by exact_mod_cast h10)
    · exact hg0 h10
end general

section torus
variable {L : ℕ} [NeZero L]

/-- One particle: the energy is negative for `μ > -6`. -/
theorem E_neg (hL : 2 ≤ L) {μ : ℝ} (hμ : -6 < μ) : E (H (Prod.fst : Bond L → Site L) tip (fun _ => μ) 0) < 0 := by
  let f : (Site L → Bool) → ℂ := fun σ => if cnt σ = 1 then 1 else 0
  have key : H (Prod.fst : Bond L → Site L) tip (fun _ => μ) 0 *ᵥ f = ((-(6 + μ) : ℝ) : ℂ) • f := by
    funext σ
    have h0 : f = fun σ => if cnt σ = 1 then (fun _ => (1 : ℂ)) σ else 0 := rfl
    rw [h0, H_sector (tip_ne hL)]
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases h : cnt σ = 1
    · rw [ite_eq_left h, ite_eq_left h, H_act (tip_ne hL), mul_one]
      obtain ⟨z, hz⟩ := card_eq_one.1 h
      have hz' : ∀ x, σ x = true ↔ x = z := fun x => by
        have := congrArg (x ∈ ·) hz; simpa using this
      have hz2 : ∀ x, σ x = false ↔ x ≠ z := fun x => by rw [← Bool.not_eq_true, hz']
      have e1 : ∀ b : Bond L, ((if σ b.1 = true ∧ σ (tip b) = false then (1 : ℂ) else 0) +
          if σ (tip b) = true ∧ σ b.1 = false then (1 : ℂ) else 0) = (if b.1 = z then 1 else 0) + if tip b = z then 1 else 0 := fun b => by
        have hb := tip_ne hL b
        simp only [hz', hz2]
        by_cases h1 : b.1 = z
        · have h2 : tip b ≠ z := fun h2 => hb (h1.trans h2.symm)
          simp [h1, h2]
        · by_cases h2 : tip b = z <;> simp [h1, h2]
      rw [sum_congr rfl fun b _ => e1 b, sum_add_distrib, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
      have e2 : ∀ i : Fin 3, ∑ x : Site L, (if tip (x, i) = z then (1 : ℂ) else 0) = 1 := fun i => by
        have : ∀ x : Site L, tip (x, i) = z ↔ x = z - Pi.single i 1 := fun x => by
          show x + Pi.single i 1 = z ↔ _
          exact eq_sub_iff_add_eq.symm
        simp [this]
      simp only [e2, hz', Finset.sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, mul_ite, mul_one, mul_zero]
      push_cast; ring
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  have hf : f ≠ 0 := fun h => by
    have h1 := congrFun h fun x => decide (x = 0)
    have h2 : cnt (fun x : Site L => decide (x = 0)) = 1 := by
      unfold cnt; rw [card_eq_one]; exact ⟨0, by ext x; simp⟩
    simp only [f, h2, if_true, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have := (E_isLeast (H_herm (Prod.fst : Bond L → Site L) tip (fun _ => μ) 0)).2 ⟨f, hf, key⟩
  linarith

/-- The assumptions on `ψ` in `TorusInequality` can be satisfied for every `μ > -6`. -/
theorem exists_ordered_ground (hL : 2 ≤ L) {μ : ℝ} (hμ : -6 < μ) : ∃ (N : ℕ) (ψ : (Site L → Bool) → ℂ), star ψ ⬝ᵥ ψ = 1 ∧
    H Prod.fst tip (fun _ => μ) 0 *ᵥ ψ = (E (H (Prod.fst : Bond L → Site L) tip (fun _ => μ) 0) : ℂ) • ψ ∧
    (∑ x, (S x)ᴴ * S x) *ᵥ ψ = (N : ℂ) • ψ ∧ 0 < order ψ := by
  obtain ⟨N, g, hg, h1, h2, h3⟩ := exists_positive (tip_ne hL) (fun _ : Site L => μ) (E_neg hL hμ)
  have hp : 0 < star g ⬝ᵥ g := dotProduct_star_self_pos_iff.2 hg
  obtain ⟨r, hr⟩ : ∃ r : ℝ, star g ⬝ᵥ g = r := ⟨(star g ⬝ᵥ g).re, Complex.ext rfl (by simpa using (Complex.lt_def.1 hp).2.symm)⟩
  have hr0 : 0 < r := by rw [hr] at hp; exact_mod_cast hp
  set c : ℂ := (((√r)⁻¹ : ℝ) : ℂ) with hc
  have hc0 : c ≠ 0 := by rw [hc]; exact_mod_cast (inv_pos.2 (Real.sqrt_pos.2 hr0)).ne'
  refine ⟨N, c • g, ?_, by rw [mulVec_smul, h1, smul_comm], by rw [mulVec_smul, h2, smul_comm], ?_⟩
  · have hs : ((√r)⁻¹ : ℝ) * (√r)⁻¹ * r = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt hr0.le]; exact inv_mul_cancel₀ hr0.ne'
    rw [star_smul, smul_dotProduct, dotProduct_smul, hr, hc, Complex.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    exact_mod_cast hs
  · have hu : T *ᵥ (c • g) ≠ 0 := by rw [mulVec_smul]; exact smul_ne_zero hc0 h3
    have e1 : star (T *ᵥ (c • g)) ⬝ᵥ (T *ᵥ (c • g)) = star (c • g) ⬝ᵥ (∑ x, ∑ y, (S x)ᴴ * S y) *ᵥ (c • g) := by
      rw [star_mulVec_dot, mulVec_mulVec, TH, T, sum_mul_sum]
    have h5 : 0 < star (T *ᵥ (c • g)) ⬝ᵥ (T *ᵥ (c • g)) := dotProduct_star_self_pos_iff.2 hu
    rw [e1] at h5
    unfold order
    have hV : (0 : ℝ) < (L : ℝ) ^ 3 := by have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
                                          positivity
    exact div_pos (Complex.lt_def.1 h5).1 hV
end torus
end TwoCopies
