/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Field.Electrons
import Pairs.PairWord
import BlockTwo.Integrals
import XYLocal.Var

/-!
# Exactly half filling: the lowest energy without field is attained there

`half_ground`: for the reference data (no gauge field) there is a state of least energy with exactly as many electrons as holes.  Proof as in the paper (Lemma halffilling): reflect a ground state `ψ`; the new ground state has the
matrix `(ψψ*)^{1/2} ≥ 0`; its trace is positive, and the trace vanishes on every state that is not half filled.
`Eh` = lowest energy among the states with exactly half filling.  `Eh_zero`: `Eh(0) = Eel(0)`; `Eel ≤ Eh`; so every local inequality for `Eel` holds for `Eh` (`half_local`), and with it "no flux below `H₁`".
-/

open Matrix Finset
open scoped ComplexConjugate ComplexOrder MatrixOrder

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section one
variable {A : Type} [Fintype A] [LinearOrder A]
variable (A) in
/-- The number of electrons of one block, as an element of the free algebra. -/
def κN : FreeAlgebra ℝ (A × A) := ∑ α, FreeAlgebra.ι ℝ ((α, α) : A × A)
theorem blk_κN {m : Type} [Fintype m] [DecidableEq m] (c : A → Matrix m m ℂ) : blk c (κN A) = ∑ α, (c α)ᴴ * c α := by
  unfold κN blk; rw [map_sum]; exact sum_congr rfl fun α _ => FreeAlgebra.lift_ι_apply _ _
theorem blk_κN_H {m : Type} [Fintype m] [DecidableEq m] (c : A → Matrix m m ℂ) : (blk c (κN A))ᴴ = blk c (κN A) := by
  rw [blk_κN, conjTranspose_sum]; exact sum_congr rfl fun α _ => by rw [conjTranspose_mul, conjTranspose_conjTranspose]
/-- The mirror map turns electrons into holes. -/
theorem blk_κN_ph {m : Type} [Fintype m] [DecidableEq m] {R : Matrix A A ℝ} (hR : R * Rᵀ = 1) {c : A → Matrix m m ℂ} (h : CARf c) :
    blk (fun α => ∑ β, (R α β : ℂ) • (c β)ᴴ) (κN A) = (Fintype.card A : ℂ) • 1 - blk c (κN A) := by
  have hR' : ∀ β γ, ∑ α, R α β * R α γ = if β = γ then 1 else 0 := fun β γ => by
    have h1 : Rᵀ * R = 1 := mul_eq_one_comm.1 hR
    have h2 := congrFun (congrFun h1 β) γ
    rw [mul_apply, one_apply] at h2
    exact h2
  rw [blk_κN, blk_κN]
  have e1 : ∀ α, (∑ β, (R α β : ℂ) • (c β)ᴴ)ᴴ * (∑ γ, (R α γ : ℂ) • (c γ)ᴴ) = ∑ β, ∑ γ, ((R α β * R α γ : ℝ) : ℂ) • (c β * (c γ)ᴴ) := fun α => by
    rw [conjTranspose_sum, sum_mul_sum]
    refine sum_congr rfl fun β _ => sum_congr rfl fun γ _ => ?_
    rw [conjTranspose_smul, conjTranspose_conjTranspose, RCLike.star_def, Complex.conj_ofReal, smul_mul_smul_comm, Complex.ofReal_mul]
  rw [sum_congr rfl fun α _ => e1 α, sum_comm]
  have e2 : ∀ β, ∑ α, ∑ γ, ((R α β * R α γ : ℝ) : ℂ) • (c β * (c γ)ᴴ) = c β * (c β)ᴴ := fun β => by
    rw [sum_comm, sum_eq_single β]
    · rw [← sum_smul, ← Complex.ofReal_sum, hR', if_pos rfl, Complex.ofReal_one, one_smul]
    · intro γ _ hγ; rw [← sum_smul, ← Complex.ofReal_sum, hR', if_neg (Ne.symm hγ), Complex.ofReal_zero, zero_smul]
    · intro h; exact absurd (mem_univ _) h
  have e3 : ∀ β, c β * (c β)ᴴ = 1 - (c β)ᴴ * c β := fun β => by have h4 := h.cd β β; rw [if_pos rfl] at h4; exact eq_sub_of_add_eq h4
  rw [sum_congr rfl fun β _ => (e2 β).trans (e3 β), sum_sub_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
end one

section act
variable {Λ Λ' A : Type} [Fintype Λ] [LinearOrder Λ] [Fintype Λ'] [LinearOrder Λ'] [Fintype A] [LinearOrder A] {r : Λ → Λ} {e : Λ → ℝ} {R : Matrix A A ℝ} {W : Fb Λ Λ' A r e R}
/-- A block and its mirror image contribute together the number of orbitals of one block to the trace. -/
theorem pair_N (he : ∀ x, e x * e x = 1) (hR : R * Rᵀ = 1) (x : Λ') (v : Finset (Λ ×ₗ A) → ℂ) :
    trace (W.F (blk (cB (W.ι x)) (κN A) *ᵥ v)) + trace (W.F (blk (cB (r (W.ι x))) (κN A) *ᵥ v)) = (Fintype.card A : ℂ) * trace (W.F v) := by
  have h1 := blk_l (W := W) (κN A) x v
  have h2 := blk_r_aux (W := W) he (κN A) x v
  have e0 : ((Fintype.card A : ℂ) • (1 : Mat (Λ' ×ₗ A)) - blk (cB x) (κN A))ᴴ = (Fintype.card A : ℂ) • 1 - blk (cB x) (κN A) := by
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, blk_κN_H]; simp
  rw [blk_κN_ph hR (car_cB x), e0] at h2
  rw [h1, h2, mul_one, one_mul, mul_sub, mul_smul_comm, mul_one, trace_sub, trace_smul, smul_eq_mul, trace_mul_comm (W.F v)]; ring
end act

section model
variable {Λ A σ : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A] [LinearOrder A] [Fintype σ] {B : Type} [Fintype B] {p q' : B → Λ} {s : B → ℝ}

/-- **One reflection**: `halving_b` of `Electrons/BlockTorus.lean` (same proof, copied), and what is known in addition of the first new state `φ`: its matrix is `(ψψ*)^{1/2} ≥ 0`, so its trace `τ` is not `0`, and `τ` sees only half filling. -/
theorem halving_n {κ : FreeAlgebra ℝ (A × A)} (hκ : Herm κ) {R : Matrix A A ℝ} (hR : R * Rᵀ = 1) (hph : PHsym R κ) {ω : σ → A → ℝ}
    (hω : ∀ τ β, ∑ α, ω τ α * R α β = ω τ β) {J : σ → ℝ} (hJ : ∀ τ, 0 ≤ J τ) (hpq : ∀ i, p i ≠ q' i) (K : Cut p q' s) {d : B → ℂ}
    (hd : ∀ i, Complex.normSq (d i) = 1) (ψ : Finset (Λ ×ₗ A) → ℂ) :
    ∃ φ χ : Finset (Λ ×ₗ A) → ℂ, (ev φ 1).re = (ev ψ 1).re ∧ (ev χ 1).re = (ev ψ 1).re ∧
      (ev φ (Hb κ ω J p q' s (K.C.dL 1 conj d))).re + (ev χ (Hb κ ω J p q' s (K.C.dR 1 conj d))).re ≤ 2 * (ev ψ (Hb κ ω J p q' s d)).re ∧
      ∃ τ : (Finset (Λ ×ₗ A) → ℂ) →ₗ[ℂ] ℂ, (ψ ≠ 0 → τ φ ≠ 0) ∧ ∀ w, 2 * ∑ x : Λ, τ (blk (cB x) (κN A) *ᵥ w) = (Fintype.card Λ * Fintype.card A : ℂ) * τ w := by
  obtain ⟨Λ', i1, i2, W, hW⟩ := exists_fb K.R K.e K.he hR
  obtain ⟨L, Q, hL, hQ, h1, h2, hP⟩ := XYT.polar (W.F ψ)
  have kL : W.F (W.G L) * (W.F (W.G L))ᴴ = W.F ψ * (W.F ψ)ᴴ := by rw [W.FG, hL.eq, h1]
  have kL' : (W.F (W.G L))ᴴ * W.F (W.G L) = W.F ψ * (W.F ψ)ᴴ := by rw [W.FG, hL.eq, h1]
  have kQ : W.F (W.G Q) * (W.F (W.G Q))ᴴ = (W.F ψ)ᴴ * W.F ψ := by rw [W.FG, hQ.eq, h2]
  have kQ' : (W.F (W.G Q))ᴴ * W.F (W.G Q) = (W.F ψ)ᴴ * W.F ψ := by rw [W.FG, hQ.eq, h2]
  have left : ∀ i {x y : Λ'} (_ : W.ι x = p i) (_ : W.ι y = q' i) (v : ℂ) (χ : Finset (Λ ×ₗ A) → ℂ),
      (ev χ (Kb ω J (p i) (q' i) (s i) v)).re = (trace (W.F χ * (W.F χ)ᴴ * Kb ω J x y (s i) v)).re := fun i x y hx hy v χ => by
    rw [← hx, ← hy, (Kb_l (W := W) ω J x y (s i) v).evL χ]
  have right : ∀ i (_ : K.C.side i = -1) {x y : Λ'} (_ : W.ι x = p i) (_ : W.ι y = q' i) (v : ℂ) (χ : Finset (Λ ×ₗ A) → ℂ),
      (ev χ (Kb ω J (p (K.C.θ i)) (q' (K.C.θ i)) (s (K.C.θ i)) v)).re
        = (trace ((W.F χ)ᴴ * W.F χ * Kb ω J x y (s i) (K.C.tw conj i v))).re := fun i hs x y hx hy v χ => by
    have h1 := K.ends i
    have h2 := K.gl i hs
    have hne : x ≠ y := fun h => hpq i (by rw [← hx, ← hy, h])
    rw [← hx, ← hy] at h1 h2
    unfold BRefl.tw
    split_ifs at h1 ⊢
    · have k := (Kb_r (W := W) hω J hne.symm (s (K.C.θ i)) v).evR χ
      rw [h1.1, h1.2, k, mul_comm (K.e _) (K.e _), ← h2, ← Kb_flip ω J x y (s i) (conj v), Complex.conj_conj]
    · have k := (Kb_r (W := W) hω J hne (s (K.C.θ i)) v).evR χ
      rw [h1.1, h1.2, k, ← h2]
  have cross : ∀ (i : B) (x : Λ') (_ : s i * K.e (W.ι x) = 1) (v : ℂ) (_ : Complex.normSq v = 1),
      (ev (W.G L) (Kb ω J (W.ι x) (K.R.r (W.ι x)) (s i) 1)).re + (ev (W.G Q) (Kb ω J (W.ι x) (K.R.r (W.ι x)) (s i) 1)).re
        ≤ 2 * (ev ψ (Kb ω J (W.ι x) (K.R.r (W.ι x)) (s i) v)).re := fun i x hs v hv => by
    rw [ev_x hω J x hs, ev_x hω J x hs, ev_x hω J x hs, W.FG, W.FG, hL.eq, hQ.eq, ← neg_add, mul_neg, neg_le_neg_iff, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun τ _ => ?_
    have k := mul_le_mul_of_nonneg_left (hop_cross hP ((orb ω x τ)ᴴ * P) hv) (hJ τ)
    simp only [one_mul]
    linarith
  have htw : ∀ i (v : ℂ), K.C.tw conj (K.C.θ i) (K.C.tw conj i v) = v := fun i v => by
    unfold BRefl.tw; rw [K.C.rev_θ]; split_ifs
    · exact Complex.conj_conj v
    · rfl
  have bonds : ∀ i, (ev (W.G L) (Kb ω J (p i) (q' i) (s i) (K.C.dL 1 conj d i))).re + (ev (W.G Q) (Kb ω J (p i) (q' i) (s i) (K.C.dR 1 conj d i))).re
      ≤ (ev ψ (Kb ω J (p i) (q' i) (s i) (d i))).re + (ev ψ (Kb ω J (p (K.C.θ i)) (q' (K.C.θ i)) (s (K.C.θ i)) (d (K.C.θ i)))).re := by
    intro i
    rcases K.C.tri i with hs | hs | hs
    · obtain ⟨x, hx⟩ := (hW _).1 (K.sl i hs).1
      obtain ⟨y, hy⟩ := (hW _).1 (K.sl i hs).2
      rw [BRefl.dL_l hs, BRefl.dR_l hs, right i hs hx hy, left i hx hy, left i hx hy, left i hx hy, kL, kQ]
    · rw [BRefl.dL_0 hs, BRefl.dR_0 hs]
      obtain ⟨e1, e2⟩ := K.sz i hs
      rw [e2, ← two_mul]
      by_cases hl : K.R.left (p i) = true
      · obtain ⟨x, hx⟩ := (hW _).1 hl
        have := cross i x (by rw [hx]; exact K.gz i hs _ (Or.inl rfl) hl) (d i) (hd i)
        rwa [hx, ← e1] at this
      · have hl' : K.R.left (q' i) = true := by rw [e1]; exact K.R.r_left hl
        have e4 : p i = K.R.r (q' i) := by rw [e1, K.R.rr]
        obtain ⟨x, hx⟩ := (hW _).1 hl'
        have := cross i x (by rw [hx]; exact K.gz i hs _ (Or.inr rfl) hl') (conj (d i)) (cu (hd i))
        rw [hx, ← e4, Kb_flip] at this
        have f1 : Kb ω J (q' i) (p i) (s i) 1 = Kb ω J (p i) (q' i) (s i) 1 := by rw [← Kb_flip ω J (p i) (q' i), map_one]
        rwa [f1] at this
    · obtain ⟨i0, rfl⟩ : ∃ i0, i = K.C.θ i0 := ⟨K.C.θ i, (K.C.θθ i).symm⟩
      have hs0 : K.C.side i0 = -1 := by rw [K.C.side_θ] at hs; rw [← neg_neg (K.C.side i0), hs]
      obtain ⟨x, hx⟩ := (hW _).1 (K.sl i0 hs0).1
      obtain ⟨y, hy⟩ := (hW _).1 (K.sl i0 hs0).2
      have t1 := htw (K.C.θ i0) (d i0)
      rw [K.C.θθ] at t1
      rw [BRefl.dL_r hs, BRefl.dR_r hs, K.C.θθ, right i0 hs0 hx hy, right i0 hs0 hx hy, right i0 hs0 hx hy, t1, kL', kQ', left i0 hx hy, add_comm]
  have sites : ∀ x : Λ, (ev (W.G L) (blk (cB x) κ)).re + (ev (W.G Q) (blk (cB x) κ)).re
      = (ev ψ (blk (cB x) κ)).re + (ev ψ (blk (cB (K.R.r x)) κ)).re := by
    intro x
    by_cases hl : K.R.left x = true
    · obtain ⟨x', rfl⟩ := (hW _).1 hl
      rw [(blk_l (W := W) κ x').evL, (blk_l (W := W) κ x').evL, (blk_l (W := W) κ x').evL, (blk_r (W := W) K.he hκ hph x').evR, kL, kQ]
    · obtain ⟨x', hx⟩ := (hW _).1 (K.R.r_left hl)
      have e1 : x = K.R.r (W.ι x') := by rw [hx, K.R.rr]
      rw [e1, K.R.rr, (blk_r (W := W) K.he hκ hph x').evR, (blk_r (W := W) K.he hκ hph x').evR, (blk_r (W := W) K.he hκ hph x').evR,
        (blk_l (W := W) κ x').evL, kL', kQ', add_comm]
  refine ⟨W.G L, W.G Q, ?_, ?_, ?_, (Matrix.traceLinearMap _ ℂ ℂ).comp W.F, fun hψ h0 => ?_, fun w => ?_⟩
  · rw [(Act.one (W := W)).evL, (Act.one (W := W)).evL, kL]
  · rw [(Act.one (W := W)).evL, (Act.one (W := W)).evR, kQ]
  · have tot : ∀ (χ : Finset (Λ ×ₗ A) → ℂ) (d' : B → ℂ), (ev χ (Hb κ ω J p q' s d')).re
        = ∑ i, (ev χ (Kb ω J (p i) (q' i) (s i) (d' i))).re + ∑ x, (ev χ (blk (cB x) κ)).re := fun χ d' => by
      unfold Hb; rw [ev_add, ev_sum, ev_sum, Complex.add_re, Complex.re_sum, Complex.re_sum]
    have b1 := sum_le_sum fun i (_ : i ∈ univ) => bonds i
    have s1 := sum_congr rfl fun x (_ : x ∈ (univ : Finset Λ)) => sites x
    have b2 : ∑ i, (ev ψ (Kb ω J (p (K.C.θ i)) (q' (K.C.θ i)) (s (K.C.θ i)) (d (K.C.θ i)))).re = ∑ i, (ev ψ (Kb ω J (p i) (q' i) (s i) (d i))).re :=
      Equiv.sum_comp (Function.Involutive.toPerm K.C.θ K.C.θθ) fun i => (ev ψ (Kb ω J (p i) (q' i) (s i) (d i))).re
    have s2 : ∑ x, (ev ψ (blk (cB (K.R.r x)) κ)).re = ∑ x, (ev ψ (blk (cB x) κ)).re :=
      Equiv.sum_comp (Function.Involutive.toPerm K.R.r K.R.rr) fun x => (ev ψ (blk (cB x) κ)).re
    rw [sum_add_distrib, sum_add_distrib, b2] at b1
    rw [sum_add_distrib, sum_add_distrib, s2] at s1
    rw [tot, tot, tot]
    linarith
  · change trace (W.F (W.G L)) = 0 at h0
    rw [W.FG] at h0
    have pL : L.PosSemidef := hP.submatrix (Sum.inl : Finset (Λ' ×ₗ A) → _)
    rw [pL.trace_eq_zero_iff] at h0
    have k := (Act.one (W := W)).evL ψ
    rw [← h1, h0, mul_zero, zero_mul, trace_zero] at k
    have k2 := ev_one_pos hψ
    rw [k, Complex.zero_re] at k2
    exact absurd k2 (lt_irrefl _)
  · change 2 * ∑ x : Λ, trace (W.F (blk (cB x) (κN A) *ᵥ w)) = (Fintype.card Λ * Fintype.card A : ℂ) * trace (W.F w)
    have pr : ∀ x : Λ, trace (W.F (blk (cB x) (κN A) *ᵥ w)) + trace (W.F (blk (cB (K.R.r x)) (κN A) *ᵥ w)) = (Fintype.card A : ℂ) * trace (W.F w) := fun x => by
      by_cases hl : K.R.left x = true
      · obtain ⟨x', rfl⟩ := (hW _).1 hl
        exact pair_N K.he hR x' w
      · obtain ⟨x', hx⟩ := (hW _).1 (K.R.r_left hl)
        have e1 : x = K.R.r (W.ι x') := by rw [hx, K.R.rr]
        rw [e1, K.R.rr, add_comm]
        exact pair_N K.he hR x' w
    have s2 : ∑ x, trace (W.F (blk (cB (K.R.r x)) (κN A) *ᵥ w)) = ∑ x, trace (W.F (blk (cB x) (κN A) *ᵥ w)) :=
      Equiv.sum_comp (Function.Involutive.toPerm K.R.r K.R.rr) fun x => trace (W.F (blk (cB x) (κN A) *ᵥ w))
    have s3 := sum_congr rfl fun x (_ : x ∈ (univ : Finset Λ)) => pr x
    rw [sum_add_distrib, s2, sum_const, card_univ, nsmul_eq_mul] at s3
    rw [two_mul, s3]; ring

/-- All blocks together: the number of electrons. -/
theorem sum_N : ∑ x : Λ, blk (cB x : A → Mat (Λ ×ₗ A)) (κN A) = Nd := by
  have e : ∑ x : Λ, ∑ α : A, (a (toLex (x, α)))ᴴ * a (toLex (x, α)) = ∑ i : Λ ×ₗ A, (a i)ᴴ * (a i : Mat (Λ ×ₗ A)) := by
    rw [← Equiv.sum_comp (toLex : Λ × A ≃ Λ ×ₗ A), Fintype.sum_prod_type]
  simp only [blk_κN]
  refine e.trans ?_
  simp only [num_diag]
  ext S T
  unfold Nd
  rw [Matrix.sum_apply]
  by_cases h : S = T
  · subst h; simp only [diagonal_apply_eq]; simp
  · simp only [diagonal_apply_ne _ h, sum_const_zero]
theorem card_modes : Fintype.card (Λ ×ₗ A) = Fintype.card Λ * Fintype.card A := by rw [← Fintype.card_prod]; exact Fintype.card_congr ofLex
/-- The trace sees only half filling. -/
theorem tau_half {τ : (Finset (Λ ×ₗ A) → ℂ) →ₗ[ℂ] ℂ} (hτ : ∀ w, 2 * ∑ x : Λ, τ (blk (cB x) (κN A) *ᵥ w) = (Fintype.card Λ * Fintype.card A : ℂ) * τ w) {v : Finset (Λ ×ₗ A) → ℂ}
    (hv : ∀ S, v S ≠ 0 → 2 * S.card ≠ Fintype.card (Λ ×ₗ A)) : τ v = 0 := by
  obtain ⟨w, hw⟩ : ∃ w : Finset (Λ ×ₗ A) → ℂ, w = fun S => v S / (2 * S.card - Fintype.card (Λ ×ₗ A)) := ⟨_, rfl⟩
  have e1 : v = (2 : ℂ) • ((Nd : Mat (Λ ×ₗ A)) *ᵥ w) - (Fintype.card (Λ ×ₗ A) : ℂ) • w := by
    funext S
    rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    unfold Nd; rw [mulVec_diagonal, hw]
    simp only
    by_cases h0 : v S = 0
    · rw [h0]; simp
    · have h1 : (2 * S.card - Fintype.card (Λ ×ₗ A) : ℂ) ≠ 0 := fun h2 => hv S h0 (by have h3 := sub_eq_zero.1 h2; exact_mod_cast h3)
      rw [← mul_assoc, ← sub_mul, mul_div_cancel₀ _ h1]
  have e2 := hτ w
  rw [← map_sum, ← sum_mulVec, sum_N] at e2
  rw [congrArg τ e1, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, e2, card_modes]
  push_cast; ring

/-! ### Operators that keep the number of electrons -/
section num
variable {I : Type} [Fintype I] [LinearOrder I]
theorem num_el {X : Mat I} (h : Num 0 X) {S T : Finset I} (hST : S.card ≠ T.card) : X S T = 0 := by
  have h1 := congrFun (congrFun h S) T
  unfold Nd at h1
  rw [diagonal_mul, Matrix.add_apply, mul_diagonal, Matrix.smul_apply, Complex.ofReal_zero, zero_smul, add_zero] at h1
  have h2 : ((S.card : ℂ) - T.card) * X S T = 0 := by linear_combination h1
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (by exact_mod_cast hST))
/-- The part of an eigenvector with a given number of electrons is an eigenvector or `0`. -/
theorem sector_eig {X : Mat I} (h : Num 0 X) {φ : Finset I → ℂ} {z : ℂ} (hφ : X *ᵥ φ = z • φ) (N : ℕ) :
    X *ᵥ (fun S => if 2 * S.card = N then φ S else 0) = z • fun S => if 2 * S.card = N then φ S else 0 := by
  funext S
  have h1 : ∑ T, X S T * φ T = z * φ S := congrFun hφ S
  show ∑ T, X S T * (if 2 * T.card = N then φ T else 0) = z * (if 2 * S.card = N then φ S else 0)
  by_cases hS : 2 * S.card = N
  · rw [if_pos hS, ← h1]
    refine sum_congr rfl fun T _ => ?_
    by_cases hT : 2 * T.card = N
    · rw [if_pos hT]
    · rw [num_el h fun e => hT (by rw [← e]; exact hS), zero_mul, zero_mul]
  · rw [if_neg hS, mul_zero]
    refine sum_eq_zero fun T _ => ?_
    by_cases hT : 2 * T.card = N
    · rw [num_el h fun e => hS (by rw [e]; exact hT), zero_mul]
    · rw [if_neg hT, mul_zero]
/-- In every sector there is an eigenvector. -/
theorem sector_exists {X : Mat I} (hX : X.IsHermitian) (h : Num 0 X) {N : ℕ} (hN : ∃ S : Finset I, 2 * S.card = N) :
    ∃ (e : ℝ) (v : Finset I → ℂ), v ≠ 0 ∧ (∀ S, v S ≠ 0 → 2 * S.card = N) ∧ X *ᵥ v = (e : ℂ) • v := by
  obtain ⟨S₀, h0⟩ := hN
  haveI : Nonempty {S : Finset I // 2 * S.card = N} := ⟨⟨S₀, h0⟩⟩
  obtain ⟨e, ⟨v, hv, h1⟩, -⟩ := XYT.exists_lowest (K := X.submatrix (Subtype.val : {S : Finset I // 2 * S.card = N} → _) Subtype.val) (hX.submatrix _)
  obtain ⟨u, hu⟩ : ∃ u : Finset I → ℂ, u = fun S => if h : 2 * S.card = N then v ⟨S, h⟩ else 0 := ⟨_, rfl⟩
  have uv : ∀ T : {S : Finset I // 2 * S.card = N}, u T.1 = v T := fun T => by rw [hu]; exact dif_pos T.2
  have u0 : ∀ S, ¬ 2 * S.card = N → u S = 0 := fun S hS => by rw [hu]; exact dif_neg hS
  refine ⟨e, u, fun h2 => hv (funext fun T => by rw [← uv, h2]; rfl), fun S hS => by_contra fun hc => hS (u0 S hc), funext fun S => ?_⟩
  have s1 : (X *ᵥ u) S = ∑ T : {S : Finset I // 2 * S.card = N}, X S T.1 * v T := by
    show ∑ T, X S T * u T = _
    rw [← Finset.sum_filter_of_ne (p := fun T : Finset I => 2 * T.card = N) (fun T _ hT => by_contra fun hc => hT (by rw [u0 T hc, mul_zero])),
      Finset.sum_subtype (p := fun T : Finset I => 2 * T.card = N) _ (fun T => by simp) fun T => X S T * u T]
    exact sum_congr rfl fun T _ => by rw [uv]
  by_cases hS : 2 * S.card = N
  · rw [s1]
    refine (congrFun h1 ⟨S, hS⟩).trans ?_
    show (e : ℂ) * v ⟨S, hS⟩ = (e : ℂ) * u S
    rw [← uv ⟨S, hS⟩]
  · rw [s1, sum_eq_zero fun T _ => by rw [num_el h fun e' => hS (by rw [e']; exact T.2), zero_mul]]
    show 0 = (e : ℂ) * u S
    rw [u0 S hS, mul_zero]
theorem Num_blkc {A' : Type} (κ : FreeAlgebra ℝ (A' × A')) {c : A' → Mat I} (hc : ∀ α, Num (-1) (c α)) : Num 0 (blk c κ : Mat I) := by
  induction κ using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, coe_smul']; exact Num.one.smul _
  | grade1 p =>
    unfold blk; rw [FreeAlgebra.lift_ι_apply]
    have := (hc p.1).H.mul (hc p.2); rwa [neg_neg, add_neg_cancel] at this
  | mul X Y hX hY => rw [map_mul]; have := hX.mul hY; rwa [add_zero] at this
  | add X Y hX hY => rw [map_add]; exact hX.add hY
end num
/-- The Hamiltonian keeps the number of electrons. -/
theorem Num_Hb (κ : FreeAlgebra ℝ (A × A)) (ω : σ → A → ℝ) (J : σ → ℝ) (d : B → ℂ) : Num 0 (Hb κ ω J p q' s d) := by
  have ho : ∀ (x : Λ) (τ : σ), Num (-1) (orb ω x τ) := fun x τ => Num.sum _ fun α => (Num_a _).smul _
  have hh : ∀ x y : Λ, Num 0 (hB ω J x y) := fun x y => Num.sum _ fun τ => by
    have := ((ho x τ).H.mul (ho y τ)).smul (J τ : ℂ); rwa [neg_neg, add_neg_cancel] at this
  have hk : ∀ i, Num 0 (Kb ω J (p i) (q' i) (s i) (d i)) := fun i => by
    unfold Kb; rw [← neg_one_smul ℂ]
    have h1 := (hh (p i) (q' i)).smul (d i)
    have h2 := h1.H; rw [neg_zero] at h2
    exact ((h1.add h2).smul _).smul _
  unfold Hb
  exact (Num.sum _ hk).add (Num.sum _ fun x => Num_blkc κ fun α => Num_a _)
/-- A state whose mean energy is the lowest eigenvalue is an eigenvector. -/
theorem min_eig {m : Type} [Fintype m] [DecidableEq m] [Nonempty m] {K : Matrix m m ℂ} (hK : K.IsHermitian) {E : ℝ} (h : XYT.IsLowest K E) {φ : m → ℂ} (h3 : (ev φ K).re = E * (ev φ 1).re) :
    K *ᵥ φ = (E : ℂ) • φ := by
  have hp : (K - (E : ℂ) • 1).PosSemidef := by
    refine XYT.psd_of_br ?_ fun u => ?_
    · refine hK.sub ?_
      unfold IsHermitian; rw [conjTranspose_smul, conjTranspose_one, RCLike.star_def, Complex.conj_ofReal]
    · have h1 := lowest_le hK h u
      show 0 ≤ (ev u (K - (E : ℂ) • 1)).re
      rw [ev_sub, ev_smul, Complex.sub_re, Complex.re_ofReal_mul]; linarith
  have h4 := hp.dotProduct_mulVec_nonneg φ
  have h5 : star φ ⬝ᵥ ((K - (E : ℂ) • 1) *ᵥ φ) = 0 := Complex.ext (by
    show (ev φ (K - (E : ℂ) • 1)).re = 0
    rw [ev_sub, ev_smul, Complex.sub_re, Complex.re_ofReal_mul, h3, sub_self]) (Complex.le_def.1 h4).2.symm
  have h6 := hp.dotProduct_mulVec_zero_iff.1 h5
  rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h6

/-- **Without field a ground state exists at exactly half filling.** -/
theorem half_ground {κ : FreeAlgebra ℝ (A × A)} (hκ : Herm κ) {R : Matrix A A ℝ} (hR : R * Rᵀ = 1) (hph : PHsym R κ) {ω : σ → A → ℝ}
    (hω : ∀ τ β, ∑ α, ω τ α * R α β = ω τ β) {J : σ → ℝ} (hJ : ∀ τ, 0 ≤ J τ) (hpq : ∀ i, p i ≠ q' i) (K : Cut p q' s) {E : ℝ}
    (h : XYT.IsLowest (Hb κ ω J p q' s fun _ => 1) E) :
    ∃ v : Finset (Λ ×ₗ A) → ℂ, v ≠ 0 ∧ (∀ S, v S ≠ 0 → 2 * S.card = Fintype.card (Λ ×ₗ A)) ∧ Hb κ ω J p q' s (fun _ => 1) *ᵥ v = (E : ℂ) • v := by
  have hH := Hb_H (p := p) (q' := q') (s := s) hκ ω J fun _ => 1
  obtain ⟨ψ, h1, h2⟩ := h.1
  obtain ⟨φ, χ, n1, n2, h3, τ, h4, h5⟩ := halving_n hκ hR hph hω hJ hpq K (d := fun _ => 1) (fun _ => by simp) ψ
  have dl : K.C.dL 1 conj (fun _ : B => (1 : ℂ)) = fun _ => 1 := funext fun i => by unfold BRefl.dL BRefl.tw; split_ifs <;> simp
  have dr : K.C.dR 1 conj (fun _ : B => (1 : ℂ)) = fun _ => 1 := funext fun i => by unfold BRefl.dR BRefl.tw; split_ifs <;> simp
  rw [dl, dr] at h3
  have a1 := lowest_le hH h φ
  have a2 := lowest_le hH h χ
  have e0 : (ev ψ (Hb κ ω J p q' s fun _ => 1)).re = E * (ev ψ 1).re := by
    have : ev ψ (Hb κ ω J p q' s fun _ => 1) = E * ev ψ 1 := by rw [← ev_smul]; unfold ev; rw [h2, smul_mulVec, one_mulVec]
    rw [this, Complex.re_ofReal_mul]
  rw [n2] at a2; rw [e0] at h3
  have a3 : (ev φ (Hb κ ω J p q' s fun _ => 1)).re = E * (ev φ 1).re := by rw [n1] at a1 ⊢; linarith
  have h6 := min_eig hH h a3
  obtain ⟨v, hv⟩ : ∃ v : Finset (Λ ×ₗ A) → ℂ, v = fun S => if 2 * S.card = Fintype.card (Λ ×ₗ A) then φ S else 0 := ⟨_, rfl⟩
  refine ⟨v, fun h7 => h4 h1 ?_, fun S hS => by_contra fun hc => hS (by rw [hv]; exact if_neg hc), by rw [hv]; exact sector_eig (Num_Hb κ ω J _) h6 _⟩
  have h8 := tau_half h5 (v := φ - v) fun S hS he => hS (by rw [Pi.sub_apply, hv]; simp only; rw [if_pos he, sub_self])
  rwa [h7, sub_zero] at h8
end model

section torus
open GD
open NoFlux (LocalMatter)
variable {A J : Type} [Fintype A] [LinearOrder A] [Fintype J] {n : ℕ} [NeZero n]
/-- The lowest energy of the electrons in the gauge field `𝒜` at exactly half filling (as many electrons as holes). -/
def Eh (κ : FreeAlgebra ℝ (A × A)) (ω : J → A → ℝ) (lam : ℝ) (𝒜 : NoFlux.Bond (2 * n) → ℝ) : ℝ :=
  sInf {e : ℝ | ∃ v : Finset (Blk (fun _ : Fin 3 => n) ×ₗ A) → ℂ, v ≠ 0 ∧ (∀ S, v S ≠ 0 → 2 * S.card = Fintype.card (Blk (fun _ : Fin 3 => n) ×ₗ A)) ∧
    HA (L := fun _ : Fin 3 => n) κ ω (fun _ => lam) (toBnd 𝒜) *ᵥ v = (e : ℂ) • v}

variable {κ : FreeAlgebra ℝ (A × A)} (hκ : Herm κ) {R : Matrix A A ℝ} (hR : R * Rᵀ = 1) (hph : PHsym R κ) {ω : J → A → ℝ} (hω : ∀ j β, ∑ α, ω j α * R α β = ω j β) {lam : ℝ} (hlam : 0 ≤ lam)
include hκ hR hph hω hlam in
theorem half_zero : ∃ v : Finset (Blk (fun _ : Fin 3 => n) ×ₗ A) → ℂ, v ≠ 0 ∧ (∀ S, v S ≠ 0 → 2 * S.card = Fintype.card (Blk (fun _ : Fin 3 => n) ×ₗ A)) ∧
    HA (L := fun _ : Fin 3 => n) κ ω (fun _ => lam) (toBnd 0) *ᵥ v = (Eel (n := n) κ ω lam 0 : ℂ) • v := by
  have e1 := Hb_eq (L := fun _ : Fin 3 => n) κ ω (fun _ => lam) 0
  simp only [Pi.zero_apply, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at e1
  have h := Eel_spec (n := n) hκ ω lam 0
  rw [toBnd_zero, ← e1] at h
  rw [toBnd_zero, ← e1]
  exact half_ground hκ hR hph hω (fun _ => hlam) shift_ne' (cutT 0 0) h
include hκ hR hph hω hlam in
theorem Eel_le_Eh (𝒜 : NoFlux.Bond (2 * n) → ℝ) : Eel (n := n) κ ω lam 𝒜 ≤ Eh (n := n) κ ω lam 𝒜 := by
  obtain ⟨v, hv, h1, -⟩ := half_zero (n := n) hκ hR hph hω hlam
  obtain ⟨S, hS⟩ : ∃ S, v S ≠ 0 := by by_contra hc; push_neg at hc; exact hv (funext hc)
  have hN : Num 0 (HA (L := fun _ : Fin 3 => n) κ ω (fun _ => lam) (toBnd 𝒜)) := by rw [← Hb_eq]; exact Num_Hb κ ω _ _
  obtain ⟨e, u, hu, h2, h3⟩ := sector_exists (HA_herm (L := fun _ : Fin 3 => n) hκ ω (fun _ => lam) (toBnd 𝒜)) hN ⟨S, h1 S hS⟩
  exact le_csInf ⟨e, u, hu, h2, h3⟩ fun e' ⟨u', hu', _, h4⟩ => (Eel_spec hκ ω lam 𝒜).2 ⟨u', hu', h4⟩
include hκ hR hph hω hlam in
/-- **Without field the lowest energy is attained at exactly half filling.** -/
theorem Eh_zero : Eh (n := n) κ ω lam 0 = Eel (n := n) κ ω lam 0 := by
  refine le_antisymm (csInf_le ⟨Eel (n := n) κ ω lam 0, ?_⟩ (half_zero (n := n) hκ hR hph hω hlam)) (Eel_le_Eh hκ hR hph hω hlam 0)
  rintro e' ⟨u', hu', -, h4⟩
  exact (Eel_spec hκ ω lam 0).2 ⟨u', hu', h4⟩
include hκ hR hph hω hlam in
/-- **The local inequality at exactly half filling follows from the one for all numbers of electrons.** -/
theorem half_local {a C : ℝ} (h : LocalMatter (Eel (n := n) κ ω lam) a C) : LocalMatter (Eh (n := n) κ ω lam) a C := by
  have h0 := Eh_zero (n := n) hκ hR hph hω hlam
  refine ⟨fun 𝒜 => ?_, fun 𝒜 => ?_⟩
  · rw [h0]; exact (h.1 𝒜).trans (Eel_le_Eh hκ hR hph hω hlam 𝒜)
  · rw [h0]; have h1 := h.2 𝒜; have h2 := Eel_le_Eh (n := n) hκ hR hph hω hlam 𝒜; linarith
end torus
end EF

#print axioms EF.half_ground
#print axioms EF.half_local
