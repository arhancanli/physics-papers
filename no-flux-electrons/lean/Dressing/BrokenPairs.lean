/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Dressing.Kraus
import Dressing.Dress

/-!
# Theorem B: broken pairs are rare in the ground state, in every block, uniformly in the volume and the phases

`rare`: if `H ψ = E ψ`, `H ≥ E`, `H = K + λT`, then `⟨1 - P_x⟩ ≤ (C λ)² ‖ψ‖²`.  `rare_dressed`: the same for `e^{λV} ψ`.  No tensor products: the comparison state is made with the operators of `kraus`.
-/

open Matrix Finset
open scoped ComplexConjugate Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section vec
variable {n : Type} [Fintype n] [DecidableEq n]

theorem ev_mulVec (U X : Matrix n n ℂ) (ψ : n → ℂ) : ev (U *ᵥ ψ) X = ev ψ (Uᴴ * X * U) := by
  unfold ev; rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mul_assoc]

theorem ev_im {X : Matrix n n ℂ} (h : Xᴴ = X) (ψ : n → ℂ) : (ev ψ X).im = 0 := by
  have := ev_H ψ X; rw [h] at this; exact Complex.conj_eq_iff_im.1 this.symm

theorem ev_norm_le (X : Matrix n n ℂ) (ψ : n → ℂ) : (ev ψ (Xᴴ * X)).re ≤ ‖X‖ ^ 2 * (ev ψ 1).re := by rw [ev_sq]; exact ev_le_norm X ψ

/-- An operator without a part between the states of `1 - Q`. -/
theorem odd_bound {Q T : Matrix n n ℂ} (QH : Qᴴ = Q) (QQ : Q * Q = Q) (Qn : ‖Q‖ ≤ 1) (TH : Tᴴ = T) (h : (1 - Q) * T * (1 - Q) = 0) {τ s : ℝ} (hτ : ‖T‖ ≤ τ) (hs : 0 < s) (ψ : n → ℂ) :
    -(ev ψ T).re ≤ s * (ev ψ Q).re + s⁻¹ * (9 / 4 * τ ^ 2) * (ev ψ 1).re := by
  set Z := T - ((1 / 2 : ℝ) : ℂ) • (T * Q) with hZ
  have ZH : Zᴴ = T - ((1 / 2 : ℝ) : ℂ) • (Q * T) := by rw [hZ, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, TH, QH, RCLike.star_def, Complex.conj_ofReal]
  have e0 : T = Q * T + T * Q - Q * T * Q := by
    have : (1 - Q) * T * (1 - Q) = T - (Q * T + T * Q - Q * T * Q) := by noncomm_ring
    rw [this] at h; exact sub_eq_zero.1 h
  have e1 : Q * Z + Zᴴ * Q = T := by
    calc Q * Z + Zᴴ * Q = Q * T + T * Q - Q * T * Q := by
          rw [ZH, hZ]; simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc]; push_cast; module
      _ = T := e0.symm
  have Zn : ‖Z‖ ≤ 3 / 2 * τ := by
    have τ0 : 0 ≤ τ := (norm_nonneg _).trans hτ
    calc _ ≤ ‖T‖ + ‖((1 / 2 : ℝ) : ℂ) • (T * Q)‖ := norm_sub_le _ _
      _ ≤ τ + 1 / 2 * (τ * 1) := by
          refine add_le_add hτ ?_
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
          exact mul_le_mul_of_nonneg_left ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hτ Qn (norm_nonneg _) τ0)) (by norm_num)
      _ = _ := by ring
  have h1 := ev_sq_nonneg ψ ((s : ℂ) • Q + Z)
  have e2 : ((s : ℂ) • Q + Z)ᴴ * ((s : ℂ) • Q + Z) = ((s ^ 2 : ℝ) : ℂ) • Q + (s : ℂ) • (Q * Z + Zᴴ * Q) + Zᴴ * Z := by
    rw [conjTranspose_add, conjTranspose_smul, QH, RCLike.star_def, Complex.conj_ofReal]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, QQ]
    push_cast; module
  rw [e2, e1, ev_add, ev_add, ev_smul, ev_smul, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h1
  have h2 := ev_norm_le Z ψ
  have N0 := ev_one_nonneg ψ
  have h3 : ‖Z‖ ^ 2 ≤ 9 / 4 * τ ^ 2 := by
    calc _ ≤ (3 / 2 * τ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) Zn 2
      _ = _ := by ring
  have h4 := mul_le_mul_of_nonneg_right h3 N0
  have h5 : 0 ≤ s ^ 2 * (ev ψ Q).re + s * (ev ψ T).re + 9 / 4 * τ ^ 2 * (ev ψ 1).re := by linarith
  have h6 := mul_nonneg (inv_pos.2 hs).le h5
  have h7 : s⁻¹ * (s ^ 2 * (ev ψ Q).re + s * (ev ψ T).re + 9 / 4 * τ ^ 2 * (ev ψ 1).re) = s * (ev ψ Q).re + (ev ψ T).re + s⁻¹ * (9 / 4 * τ ^ 2) * (ev ψ 1).re := by field_simp
  rw [h7] at h6; linarith
end vec

section rare
variable {Λ A B : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A] [LinearOrder A] [Fintype B] {k pr : Λ → Mat (Λ ×ₗ A)} {T : B → Mat (Λ ×ₗ A)} {p q : B → Λ} {g τ κ₁ D c : ℝ}
  {y : B → Mat (Λ ×ₗ A)}

/-- **The energy of one block in the ground state**: `⟨k_x⟩ ≤ -λ ⟨T_{∂x}⟩`. -/
theorem reset (S : Sys k pr T p q g τ κ₁ D) {x : Λ} (p0 : pr x ≠ 0) {lam E : ℝ} {ψ : Finset (Λ ×ₗ A) → ℂ} (hψ : (∑ x, k x + (lam : ℂ) • ∑ b, T b) *ᵥ ψ = (E : ℂ) • ψ)
    (hE : ∀ φ, E * (ev φ 1).re ≤ (ev φ (∑ x, k x + (lam : ℂ) • ∑ b, T b)).re) : (ev ψ (k x)).re ≤ lam * ∑ b, (if x ∈ ({p b, q b} : Finset Λ) then -(ev ψ (T b)).re else 0) := by
  set H := ∑ x, k x + (lam : ℂ) • ∑ b, T b with hH
  obtain ⟨κ, i1, K, c, c0, k1, k2⟩ := kraus x (S.ploc x) (S.pH x) (S.pp x) p0
  -- what touches `x`, and the rest
  set Tx := ∑ b, (if x ∈ ({p b, q b} : Finset Λ) then T b else 0) with hTx
  set H' := ∑ z ∈ univ.erase x, k z + (lam : ℂ) • ∑ b, (if x ∈ ({p b, q b} : Finset Λ) then 0 else T b) with hH'
  have e1 : H = k x + (lam : ℂ) • Tx + H' := by
    have a1 : ∑ z, k z = k x + ∑ z ∈ univ.erase x, k z := (add_sum_erase _ _ (mem_univ x)).symm
    have a2 : ∑ b, T b = Tx + ∑ b, (if x ∈ ({p b, q b} : Finset Λ) then 0 else T b) := by
      rw [hTx, ← sum_add_distrib]; exact sum_congr rfl fun b _ => by split_ifs <;> simp
    rw [hH, a1, a2, hH', smul_add]; abel
  -- the rest commutes with everything at `x`
  have cH' : ∀ F : Mat (Λ ×ₗ A), LocO {x} F → Commute F H' := fun F hF => by
    refine (Commute.sum_right _ _ _ fun z hz => ?_).add_right ((Commute.sum_right _ _ _ fun b _ => ?_).smul_right _)
    · exact hF {z} _ (disjoint_singleton.2 (ne_of_mem_erase hz).symm) (S.kloc z)
    · split_ifs with hx
      · exact Commute.zero_right _
      · exact hF _ _ (disjoint_singleton_left.2 hx) (S.tloc b)
  have pTp : pr x * Tx * pr x = 0 := by
    rw [hTx, mul_sum, sum_mul]
    refine sum_eq_zero fun b _ => ?_
    split_ifs with hx
    · rcases mem_insert.1 hx with e | e
      · rw [e]; exact S.odd1 b
      · rw [mem_singleton.1 e]; exact S.odd2 b
    · rw [mul_zero, zero_mul]
  set X := H' - (E : ℂ) • (1 : Mat (Λ ×ₗ A)) with hX
  have cX : ∀ F : Mat (Λ ×ₗ A), LocO {x} F → Commute F X := fun F hF => (cH' F hF).sub_right ((Commute.one_right _).smul_right _)
  have e2 : ∀ s, (pr x * K s)ᴴ * (H - (E : ℂ) • 1) * (pr x * K s) = (K s)ᴴ * pr x * K s * X := fun s => by
    have a1 : H - (E : ℂ) • 1 = k x + (lam : ℂ) • Tx + X := by rw [e1, hX]; abel
    have a2 : pr x * (H - (E : ℂ) • 1) * pr x = pr x * X := by
      rw [a1, mul_add, mul_add, add_mul, add_mul, S.pk, zero_mul, mul_smul_comm, smul_mul_assoc, pTp, smul_zero, zero_add, zero_add, mul_assoc, ← (cX _ (S.ploc x).toO).eq, ← mul_assoc, S.pp]
    calc _ = (K s)ᴴ * (pr x * (H - (E : ℂ) • 1) * pr x) * K s := by rw [conjTranspose_mul, S.pH]; noncomm_ring
      _ = (K s)ᴴ * pr x * (X * K s) := by rw [a2]; noncomm_ring
      _ = _ := by rw [← (cX _ (k1 s)).eq]; noncomm_ring
  have e3 : ∑ s, (pr x * K s)ᴴ * (H - (E : ℂ) • 1) * (pr x * K s) = c • X := by
    rw [sum_congr rfl fun s _ => e2 s, ← sum_mul, k2, smul_mul_assoc, one_mul]
  have h1 : 0 ≤ (ev ψ (c • X)).re := by
    rw [← e3, ev_sum, Complex.re_sum]
    refine sum_nonneg fun s _ => ?_
    rw [← ev_mulVec, ev_sub, ev_smul, Complex.sub_re, Complex.re_ofReal_mul]
    linarith [hE ((pr x * K s) *ᵥ ψ)]
  -- the value in the ground state
  have h2 : ev ψ H = E * ev ψ 1 := by rw [← ev_smul]; unfold ev; rw [hψ, smul_mulVec, one_mulVec]
  have TxH : Txᴴ = Tx := by
    rw [hTx, conjTranspose_sum]; exact sum_congr rfl fun b _ => by split_ifs; exacts [S.tH b, conjTranspose_zero]
  have h3 : ev ψ X = -(ev ψ (k x) + lam * ev ψ Tx) := by
    have a1 : X = H - (E : ℂ) • 1 - (k x + (lam : ℂ) • Tx) := by rw [e1, hX]; abel
    rw [a1, ev_sub, ev_sub, ev_smul, h2, ev_add, ev_smul]; ring
  have im : (ev ψ (k x) + lam * ev ψ Tx).im = 0 := by rw [Complex.add_im, Complex.im_ofReal_mul, ev_im (S.kH x), ev_im TxH, mul_zero, add_zero]
  rw [ev_smul, h3, Complex.mul_re, Complex.neg_re, Complex.neg_im, im, neg_zero, mul_zero, sub_zero] at h1
  have h4 : (ev ψ (k x) + lam * ev ψ Tx).re ≤ 0 := by
    by_contra hneg
    have := mul_pos c0 (not_le.1 hneg)
    linarith
  rw [Complex.add_re, Complex.re_ofReal_mul] at h4
  have h5 : (ev ψ Tx).re = -∑ b, (if x ∈ ({p b, q b} : Finset Λ) then -(ev ψ (T b)).re else 0) := by
    rw [hTx, ev_sum, Complex.re_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun b _ => ?_
    split_ifs
    · rw [neg_neg]
    · unfold ev; simp
  rw [h5] at h4; linarith

/-- **Theorem B.**  Broken pairs are rare. -/
theorem rare (S : Sys k pr T p q g τ κ₁ D) {x : Λ} (p0 : pr x ≠ 0) {lam E : ℝ} (l0 : 0 < lam) {ψ : Finset (Λ ×ₗ A) → ℂ} (hψ : (∑ x, k x + (lam : ℂ) • ∑ b, T b) *ᵥ ψ = (E : ℂ) • ψ)
    (hE : ∀ φ, E * (ev φ 1).re ≤ (ev φ (∑ x, k x + (lam : ℂ) • ∑ b, T b)).re) : (ev ψ (1 - pr x)).re ≤ (3 * (D + 1) * τ / g * lam) ^ 2 * (ev ψ 1).re := by
  have h1 := reset S p0 hψ hE
  have g0 := S.g0
  have D0 := S.D0
  have N0 := ev_one_nonneg ψ
  have QH : (1 - pr x)ᴴ = 1 - pr x := by rw [conjTranspose_sub, conjTranspose_one, S.pH]
  have QQ : (1 - pr x) * (1 - pr x) = 1 - pr x := by rw [sub_mul, one_mul, mul_sub, mul_one, S.pp, sub_self, sub_zero]
  have q0 := ev_proj QH QQ ψ
  have Qn : ‖1 - pr x‖ ≤ 1 := norm_le_of_ev zero_le_one fun φ => by
    rw [← ev_sq, QH, QQ, one_pow, one_mul, ev_sub, Complex.sub_re]
    linarith [ev_proj (S.pH x) (S.pp x) φ]
  set s := g / (2 * lam * (D + 1)) with hs
  have s0 : 0 < s := by rw [hs]; positivity
  have g' : g ≠ 0 := g0.ne'
  have l' : lam ≠ 0 := l0.ne'
  have D' : D + 1 ≠ 0 := by linarith
  set R := s * (ev ψ (1 - pr x)).re + s⁻¹ * (9 / 4 * τ ^ 2) * (ev ψ 1).re with hR
  have R0 : 0 ≤ R := by rw [hR]; have := S.τ0; positivity
  have h2 : ∑ b, (if x ∈ ({p b, q b} : Finset Λ) then -(ev ψ (T b)).re else 0) ≤ D * R := by
    calc _ ≤ ∑ b, (if x ∈ ({p b, q b} : Finset Λ) then (1 : ℝ) else 0) * R := sum_le_sum fun b _ => by
          split_ifs with hx
          · rw [one_mul]
            refine odd_bound QH QQ Qn (S.tH b) ?_ (S.tn b) s0 ψ
            rw [sub_sub_cancel]
            rcases mem_insert.1 hx with e | e
            · rw [e]; exact S.odd1 b
            · rw [mem_singleton.1 e]; exact S.odd2 b
          · rw [zero_mul]
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (S.deg x) R0
  have h3 : D * R ≤ (D + 1) * R := mul_le_mul_of_nonneg_right (by linarith) R0
  have h4 : g * (ev ψ (1 - pr x)).re ≤ lam * ((D + 1) * R) := (S.gap x ψ).trans (h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) l0.le))
  have e1 : lam * ((D + 1) * R) = g / 2 * (ev ψ (1 - pr x)).re + g / 2 * ((3 * (D + 1) * τ / g * lam) ^ 2 * (ev ψ 1).re) := by
    rw [hR, hs]; field_simp; ring
  rw [e1] at h4
  have h5 : g / 2 * (ev ψ (1 - pr x)).re ≤ g / 2 * ((3 * (D + 1) * τ / g * lam) ^ 2 * (ev ψ 1).re) := by linarith
  exact le_of_mul_le_mul_left h5 (by linarith)

/-- **Theorem B in the dressed frame**: `ψ̃ = e^{λV} ψ`. -/
theorem rare_dressed (S : Sys k pr T p q g τ κ₁ D) (h : Gen k pr T p q c y) (hc : 0 ≤ c) {x : Λ} (p0 : pr x ≠ 0) {lam E : ℝ} (l0 : 0 < lam) {ψ : Finset (Λ ×ₗ A) → ℂ}
    (hψ : (∑ x, k x + (lam : ℂ) • ∑ b, T b) *ᵥ ψ = (E : ℂ) • ψ) (hE : ∀ φ, E * (ev φ 1).re ≤ (ev φ (∑ x, k x + (lam : ℂ) • ∑ b, T b)).re) :
    (ev (ee (Vv y) lam *ᵥ ψ) (1 - pr x)).re ≤ (2 * (3 * (D + 1) * τ / g) ^ 2 + 2 * (D * (4 * c)) ^ 2) * lam ^ 2 * (ev ψ 1).re := by
  have QH : (1 - pr x)ᴴ = 1 - pr x := by rw [conjTranspose_sub, conjTranspose_one, S.pH]
  have QQ : (1 - pr x) * (1 - pr x) = 1 - pr x := by rw [sub_mul, one_mul, mul_sub, mul_one, S.pp, sub_self, sub_zero]
  have D0 := S.D0
  have Qn : ‖1 - pr x‖ ≤ 1 := norm_le_of_ev zero_le_one fun φ => by
    rw [← ev_sq, QH, QQ, one_pow, one_mul, ev_sub, Complex.sub_re]
    linarith [ev_proj (S.pH x) (S.pp x) φ]
  set Q := 1 - pr x with hQ
  have hQl : LocO {x} Q := ((Loc.one _).sub (S.ploc x)).toO
  set Q' := At (Vv y) (-lam) Q with hQ'
  have e1 : ev (ee (Vv y) lam *ᵥ ψ) Q = ev ψ Q' := by rw [ev_mulVec, ee_uni (Vv_H y), hQ']; unfold At; rw [neg_neg]
  have Q'H : Q'ᴴ = Q' := by
    rw [hQ']; unfold At; rw [conjTranspose_mul, conjTranspose_mul, ee_uni (Vv_H y), ee_uni (Vv_H y), QH, neg_neg, mul_assoc]
  have Q'Q : Q' * Q' = Q' := by rw [hQ', ← At_mul, QQ]
  have inv : At (Vv y) (-lam) (At (Vv y) lam Q) = Q := by
    unfold At; rw [neg_neg]
    calc _ = (ee (Vv y) (-lam) * ee (Vv y) lam) * Q * (ee (Vv y) (-lam) * ee (Vv y) lam) := by noncomm_ring
      _ = _ := by rw [ee_add, neg_add_cancel, ee_zero, one_mul, mul_one]
  have dn : ‖Q' - Q‖ ≤ D * (4 * c) * lam := by
    have a1 : Q' - Q = At (Vv y) (-lam) (Q - At (Vv y) lam Q) := by rw [At_sub, inv]
    rw [a1]
    refine (At_uni_norm (Vv_H y) _ _).trans ?_
    rw [norm_sub_rev]
    refine (At_near S h hc hQl l0.le).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) Qn) l0.le
  have N0 := ev_one_nonneg ψ
  have h1 := rare S p0 l0 hψ hE
  have h2 := ev_sq_nonneg ψ (Q - (Q' - Q))
  have e2 : (Q - (Q' - Q))ᴴ * (Q - (Q' - Q)) = (2 : ℂ) • Q + (2 : ℂ) • ((Q' - Q)ᴴ * (Q' - Q)) - Q' := by
    have a1 : (Q - (Q' - Q))ᴴ = Q - (Q' - Q) := by rw [conjTranspose_sub Q (Q' - Q), conjTranspose_sub Q' Q, QH, Q'H]
    have a2 : (Q' - Q)ᴴ = Q' - Q := by rw [conjTranspose_sub, QH, Q'H]
    have a3 : (Q - (Q' - Q)) * (Q - (Q' - Q)) = (2 : ℂ) • (Q * Q) + (2 : ℂ) • ((Q' - Q) * (Q' - Q)) - Q' * Q' := by
      simp only [sub_mul, mul_sub]; module
    rw [a1, a2, a3, QQ, Q'Q]
  rw [e2, ev_sub, ev_add, ev_smul, ev_smul] at h2
  have re2 : ∀ z : ℂ, ((2 : ℂ) * z).re = 2 * z.re := fun z => by simp
  rw [Complex.sub_re, Complex.add_re, re2, re2] at h2
  have h3 := ev_norm_le (Q' - Q) ψ
  have h4 : ‖Q' - Q‖ ^ 2 ≤ (D * (4 * c) * lam) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) dn 2
  have h5 := mul_le_mul_of_nonneg_right h4 N0
  rw [e1]
  calc (ev ψ Q').re ≤ 2 * ((3 * (D + 1) * τ / g * lam) ^ 2 * (ev ψ 1).re) + 2 * ((D * (4 * c) * lam) ^ 2 * (ev ψ 1).re) := by linarith
    _ = _ := by ring
end rare
end EF
