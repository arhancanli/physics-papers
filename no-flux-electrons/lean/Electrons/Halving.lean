/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.OneOrbital
import Electrons.FewestBonds
import XYTwist.Cut

/-!
# One reflection halves the energy, and the reference data have the lowest energy

`Cut p q s`: a pair of planes for the bonds `p b → q b` with the reference signs `s b = ±1`.  The signs enter through `gl` (a bond of the left half and
its mirror image) and `gz` (a bond that crosses): on the torus this needs the product `-1` around every square.
`halving`: from a state `ψ` two states with the reflected data and together at most twice the energy.
`ground_min`: the lowest energy with any phases `u_b` and any sources `h_b` is at least the lowest energy with `u = 1`, `h = 0`.
The trace inequality is `XYT.rp` (`XYTwist/Def.lean`).
-/

open Matrix Finset
open scoped ComplexConjugate ComplexOrder MatrixOrder

noncomputable section

namespace EF

/-! ### Expectations -/
section ev
variable {m : Type} [Fintype m] [DecidableEq m] (ψ : m → ℂ)
omit [DecidableEq m] in
theorem ev_H (X : Matrix m m ℂ) : ev ψ Xᴴ = conj (ev ψ X) := by
  unfold ev
  rw [starRingEnd_apply, ← star_dotProduct_star, star_star, star_mulVec, dotProduct_mulVec, dotProduct_comm]
omit [DecidableEq m] in
theorem ev_add (X Y : Matrix m m ℂ) : ev ψ (X + Y) = ev ψ X + ev ψ Y := by simp [ev, add_mulVec]
omit [DecidableEq m] in
theorem ev_sub (X Y : Matrix m m ℂ) : ev ψ (X - Y) = ev ψ X - ev ψ Y := by simp [ev, sub_mulVec]
omit [DecidableEq m] in
theorem ev_neg (X : Matrix m m ℂ) : ev ψ (-X) = - ev ψ X := by simp [ev, neg_mulVec]
omit [DecidableEq m] in
theorem ev_smul (z : ℂ) (X : Matrix m m ℂ) : ev ψ (z • X) = z * ev ψ X := by simp [ev, smul_mulVec]
omit [DecidableEq m] in
theorem ev_sum {ι : Type} (s : Finset ι) (X : ι → Matrix m m ℂ) : ev ψ (∑ i ∈ s, X i) = ∑ i ∈ s, ev ψ (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ev]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, ev_add, ih]
theorem ev_one : (ev ψ 1).re = ∑ i, Complex.normSq (ψ i) := by
  simp only [ev, one_mulVec, dotProduct, Pi.star_apply, Complex.re_sum]
  exact sum_congr rfl fun i _ => by rw [← Complex.ofReal_re (Complex.normSq (ψ i)), Complex.normSq_eq_conj_mul_self]; rfl
theorem ev_one_nonneg : 0 ≤ (ev ψ 1).re := by rw [ev_one]; exact sum_nonneg fun _ _ => Complex.normSq_nonneg _
theorem ev_one_pos {ψ : m → ℂ} (h : ψ ≠ 0) : 0 < (ev ψ 1).re := by
  rw [ev_one]; obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨i, mem_univ _, Complex.normSq_pos.2 hi⟩

theorem exists_low [Nonempty m] {K : Matrix m m ℂ} (hK : K.IsHermitian) :
    ∃ e : ℝ, (∀ ψ, e * (ev ψ 1).re ≤ (ev ψ K).re) ∧ ∃ ψ, ψ ≠ 0 ∧ (ev ψ K).re = e * (ev ψ 1).re := by
  obtain ⟨e, ⟨v, hv, hv'⟩, h2⟩ := XYT.exists_lowest hK
  refine ⟨e, fun ψ => ?_, v, hv, ?_⟩
  · have h3 := (Complex.le_def.1 (h2.dotProduct_mulVec_nonneg ψ)).1
    change (0 : ℂ).re ≤ (ev ψ (K - (e : ℂ) • 1)).re at h3
    rw [ev_sub, ev_smul, Complex.sub_re, Complex.re_ofReal_mul, Complex.zero_re] at h3
    linarith
  · have h3 : ev v K = e * ev v 1 := by rw [← ev_smul]; unfold ev; rw [hv', smul_mulVec, one_mulVec]
    rw [h3, Complex.re_ofReal_mul]
end ev

/-! ### Terms across the plane -/
section cross
variable {m : Type} [Fintype m] [DecidableEq m] {L Ψ R : Matrix m m ℂ}

theorem hop_cross (hP : (fromBlocks L Ψ Ψᴴ R).PosSemidef) (D : Matrix m m ℂ) {u : ℂ} (hu : Complex.normSq u = 1) :
    2 * (u * trace (Ψᴴ * D * Ψ * Dᴴ)).re ≤ (trace (L * D * L * Dᴴ)).re + (trace (R * D * R * Dᴴ)).re := by
  have key := XYT.rp hP D (conj u • D)
  have h2 : u * conj u = 1 := by rw [Complex.mul_conj, hu]; rfl
  have e2 : trace (R * (conj u • D) * R * (conj u • D)ᴴ) = trace (R * D * R * Dᴴ) := by
    simp only [conjTranspose_smul, RCLike.star_def, Complex.conj_conj, mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul]
    linear_combination (trace (R * D * R * Dᴴ)) * h2
  have e3 : trace (Ψᴴ * D * Ψ * (conj u • D)ᴴ) = u * trace (Ψᴴ * D * Ψ * Dᴴ) := by
    simp only [conjTranspose_smul, RCLike.star_def, Complex.conj_conj, mul_smul_comm, trace_smul, smul_eq_mul]
  rwa [e2, e3] at key

theorem pair_cross (hL : L.IsHermitian) (h1 : L * L = Ψ * Ψᴴ) (hP : (fromBlocks L Ψ Ψᴴ R).PosSemidef) (S : Matrix m m ℂ) {w : ℂ}
    (hw : Complex.normSq w = 1) (g : ℂ) :
    2 * (w * trace (Ψᴴ * Sᴴ * Ψ * S)).re + 2 * (conj g * trace (Ψ * Ψᴴ * S)).re - 2 * (conj g * w * trace (Ψᴴ * Ψ * S)).re
      - Complex.normSq g * (trace (Ψ * Ψᴴ)).re ≤ (trace (L * Sᴴ * L * S)).re + (trace (R * Sᴴ * R * S)).re := by
  have key := XYT.rp hP (Sᴴ - conj g • (1 : Matrix m m ℂ)) (conj w • Sᴴ)
  have h2 : w * conj w = 1 := by rw [Complex.mul_conj, hw]; rfl
  have hc : trace (L * Sᴴ * L) = conj (trace (L * L * S)) := by
    have h3 : trace (L * Sᴴ * L) = trace (Sᴴ * (L * L)) := by rw [trace_mul_comm, ← mul_assoc, trace_mul_comm]
    rw [h3, starRingEnd_apply, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, hL.eq]
  have e1 : trace (L * (Sᴴ - conj g • (1 : Matrix m m ℂ)) * L * (Sᴴ - conj g • (1 : Matrix m m ℂ))ᴴ)
      = trace (L * Sᴴ * L * S) - g * conj (trace (L * L * S)) - conj g * trace (L * L * S) + conj g * g * trace (L * L) := by
    rw [← hc]
    simp only [conjTranspose_sub, conjTranspose_conjTranspose, conjTranspose_smul, conjTranspose_one, RCLike.star_def, Complex.conj_conj,
      mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, trace_sub, trace_smul, smul_eq_mul]
    ring
  have e2 : trace (R * (conj w • Sᴴ) * R * (conj w • Sᴴ)ᴴ) = trace (R * Sᴴ * R * S) := by
    simp only [conjTranspose_conjTranspose, conjTranspose_smul, RCLike.star_def, Complex.conj_conj, mul_smul_comm, smul_mul_assoc, trace_smul,
      smul_eq_mul]
    linear_combination (trace (R * Sᴴ * R * S)) * h2
  have e3 : trace (Ψᴴ * (Sᴴ - conj g • (1 : Matrix m m ℂ)) * Ψ * (conj w • Sᴴ)ᴴ)
      = w * trace (Ψᴴ * Sᴴ * Ψ * S) - conj g * w * trace (Ψᴴ * Ψ * S) := by
    simp only [conjTranspose_conjTranspose, conjTranspose_smul, RCLike.star_def, Complex.conj_conj, mul_sub, sub_mul, mul_smul_comm,
      smul_mul_assoc, mul_one, trace_smul, trace_sub, smul_eq_mul]
    ring
  rw [e1, e2, e3, h1] at key
  have e4 : (g * conj (trace (Ψ * Ψᴴ * S))).re = (conj g * trace (Ψ * Ψᴴ * S)).re := by
    rw [← Complex.conj_re, map_mul, Complex.conj_conj]
  have e5 : (conj g * g * trace (Ψ * Ψᴴ)).re = Complex.normSq g * (trace (Ψ * Ψᴴ)).re := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.re_ofReal_mul]
  simp only [Complex.add_re, Complex.sub_re, e4, e5] at key
  linarith
end cross

section model
variable {Λ : Type} [Fintype Λ] [LinearOrder Λ]

/-- The energy of one bond. -/
def en (t J V : ℝ) (ψ : Finset (Md Λ) → ℂ) (x y : Λ) (s : ℝ) (v : ℂ × ℂ) : ℝ := (ev ψ (KB t J V x y s v)).re

theorem en_expand (t J V : ℝ) (ψ : Finset (Md Λ) → ℂ) (x y : Λ) (s : ℝ) (v : ℂ × ℂ) : en t J V ψ x y s v
    = -(t * s) * (2 * (v.1 * ev ψ (hp x y)).re) - J * (2 * (v.1 ^ 2 * ev ψ ((b x)ᴴ * b y)).re) + V * (ev ψ (q x * q y)).re
      - J * (2 * (conj v.2 * ev ψ (b x)).re - 2 * (conj v.2 * v.1 ^ 2 * ev ψ (b y)).re) + J * Complex.normSq v.2 * (ev ψ 1).re := by
  unfold en KB
  simp only [ev_add, ev_sub, ev_neg, ev_smul, ev_H, Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.re_ofReal_mul, Complex.conj_re,
    mul_sub, ← mul_assoc (conj v.2)]
  ring

theorem en_flip (t J V : ℝ) (ψ : Finset (Md Λ) → ℂ) (x y : Λ) (s : ℝ) {v : ℂ × ℂ} (hv : Complex.normSq v.1 = 1) :
    en t J V ψ y x s (fl v) = en t J V ψ x y s v := by unfold en; rw [KB_flip t J V x y s hv]

variable {Λ' : Type} [Fintype Λ'] [LinearOrder Λ'] {r : Λ → Λ} {e : Λ → ℝ} {W : Fd Λ Λ' r e}

theorem ev_LR {X Y : Mat (Md Λ)} {X' Y' : Mat (Md Λ')} (h : IsL W X X') (k : IsR W Y Y') (ψ : Finset (Md Λ) → ℂ) :
    ev ψ (X * Y) = trace ((W.F ψ)ᴴ * X' * W.F ψ * Y') := by
  unfold ev; rw [W.inner, ← mulVec_mulVec, h, k]; simp only [mul_assoc]

theorem ev_hop (x : Λ') (s : Bool) (ψ : Finset (Md Λ) → ℂ) : ev ψ ((c (W.ι x) s)ᴴ * c (r (W.ι x)) s)
    = e (W.ι x) * trace ((W.F ψ)ᴴ * ((c x s)ᴴ * P) * W.F ψ * ((c x s)ᴴ * P)ᴴ) := by
  unfold ev; rw [W.inner, ← mulVec_mulVec, (L_c x s).H, W.fr, conjTranspose_mul, conjTranspose_conjTranspose, P_H]
  simp only [mul_smul_comm, trace_smul, smul_eq_mul, mul_assoc]

/-- **A bond that crosses the plane**, written from its left end, with `s e_x = 1`: the phase and the source disappear. -/
theorem en_cross {t J V : ℝ} (ht : 0 ≤ t) (hJ : 0 ≤ J) (hV : 0 ≤ V) (he : ∀ x, e x * e x = 1) (ψ : Finset (Md Λ) → ℂ) {L Q : Mat (Md Λ')}
    (hL : L.IsHermitian) (hQ : Q.IsHermitian) (h1 : L * L = W.F ψ * (W.F ψ)ᴴ)
    (hP : (fromBlocks L (W.F ψ) (W.F ψ)ᴴ Q).PosSemidef) (x : Λ') {s : ℝ} (hs : s * e (W.ι x) = 1) {v : ℂ × ℂ} (hv : Complex.normSq v.1 = 1) :
    en t J V (W.G L) (W.ι x) (r (W.ι x)) s (1, 0) + en t J V (W.G Q) (W.ι x) (r (W.ι x)) s (1, 0) ≤ 2 * en t J V ψ (W.ι x) (r (W.ι x)) s v := by
  have k1 : ∀ σ, _ := fun σ => hop_cross hP ((c x σ)ᴴ * P) hv
  have hv2 : Complex.normSq (v.1 ^ 2) = 1 := by rw [map_pow, hv, one_pow]
  have k2 := pair_cross hL h1 hP (b x) hv2 v.2
  have k3 := hop_cross hP (q x) (u := 1) (by simp)
  have hop : ∀ (χ : Finset (Md Λ) → ℂ) (u : ℂ), (t * s) * (2 * (u * ev χ (hp (W.ι x) (r (W.ι x)))).re)
      = t * (2 * (u * trace ((W.F χ)ᴴ * ((c x true)ᴴ * P) * W.F χ * ((c x true)ᴴ * P)ᴴ)).re
        + 2 * (u * trace ((W.F χ)ᴴ * ((c x false)ᴴ * P) * W.F χ * ((c x false)ᴴ * P)ᴴ)).re) := fun χ u => by
    unfold hp
    rw [ev_sum, Fintype.sum_bool, ev_hop (W := W), ev_hop (W := W)]
    generalize trace ((W.F χ)ᴴ * ((c x true)ᴴ * P) * W.F χ * ((c x true)ᴴ * P)ᴴ) = z1
    generalize trace ((W.F χ)ᴴ * ((c x false)ᴴ * P) * W.F χ * ((c x false)ᴴ * P)ᴴ) = z2
    rw [show u * ((e (W.ι x) : ℂ) * z1 + (e (W.ι x) : ℂ) * z2) = (e (W.ι x) : ℂ) * (u * z1 + u * z2) by ring, Complex.re_ofReal_mul, Complex.add_re]
    linear_combination (2 * t * ((u * z1).re + (u * z2).re)) * hs
  have hN : ev ψ 1 = trace (W.F ψ * (W.F ψ)ᴴ) := by rw [(IsL.one (W := W)).ev, mul_one]
  rw [en_expand, en_expand, en_expand, neg_mul, neg_mul, neg_mul, hop, hop, hop, ev_LR (L_b x).H (R_b he x), ev_LR (L_b x).H (R_b he x), ev_LR (L_b x).H (R_b he x),
    ev_LR (L_q x) (R_q he x), ev_LR (L_q x) (R_q he x), ev_LR (L_q x) (R_q he x), (L_b (W := W) x).ev ψ, (R_b (W := W) he x).ev ψ, W.FG, W.FG, hL.eq, hQ.eq, hN]
  rw [q_H] at k3
  simp only [map_zero, zero_mul, Complex.zero_re, mul_zero, one_mul, one_pow, mul_neg, trace_neg, Complex.neg_re, sub_zero, add_zero] at k3 ⊢
  have j1 := mul_le_mul_of_nonneg_left (add_le_add (k1 true) (k1 false)) ht
  have j2 := mul_le_mul_of_nonneg_left k2 hJ
  have j3 := mul_le_mul_of_nonneg_left k3 hV
  linarith

/-- A pair of planes for bonds `p b → q b` with reference signs `s b`. -/
structure Cut {B : Type} (p q : B → Λ) (s : B → ℝ) where
  R : SRefl Λ
  C : BRefl B
  e : Λ → ℝ
  he : ∀ x, e x * e x = 1
  ends : ∀ i, if C.rev i = true then p (C.θ i) = R.r (q i) ∧ q (C.θ i) = R.r (p i) else p (C.θ i) = R.r (p i) ∧ q (C.θ i) = R.r (q i)
  sl : ∀ i, C.side i = -1 → R.left (p i) = true ∧ R.left (q i) = true
  sz : ∀ i, C.side i = 0 → q i = R.r (p i) ∧ C.θ i = i
  gl : ∀ i, C.side i = -1 → s i = -(e (p i) * e (q i)) * s (C.θ i)
  gz : ∀ i, C.side i = 0 → ∀ x, (x = p i ∨ x = q i) → R.left x = true → s i * e x = 1

/-- With all reference signs reversed the planes are the same. -/
def Cut.neg {B : Type} {p q : B → Λ} {s : B → ℝ} (K : Cut p q s) : Cut p q (fun i => - s i) where
  R := K.R
  C := K.C
  e x := - K.e x
  he x := by rw [neg_mul_neg]; exact K.he x
  ends := K.ends
  sl := K.sl
  sz := K.sz
  gl i h := by rw [K.gl i h]; ring
  gz i h x hx hl := by rw [neg_mul_neg]; exact K.gz i h x hx hl

variable {B : Type} [Fintype B] {p q' : B → Λ} {s : B → ℝ}

/-- The Hamiltonian with the data `d b = (u_b, h_b)`, sources included. -/
def HB (t J U V : ℝ) (p q' : B → Λ) (s : B → ℝ) (d : B → ℂ × ℂ) : Mat (Md Λ) :=
  ∑ i, KB t J V (p i) (q' i) (s i) (d i) - (U : ℂ) • ∑ x, att x

omit [Fintype B] in
theorem bond_right (K : Cut p q' s) (W : Fd Λ Λ' K.R.r K.e) (hpq : ∀ i, p i ≠ q' i) (t J V : ℝ) (i : B)
    (hs : K.C.side i = -1) {x y : Λ'} (hx : W.ι x = p i) (hy : W.ι y = q' i) {v : ℂ × ℂ} (hv : Complex.normSq v.1 = 1) (ψ : Finset (Md Λ) → ℂ) :
    en t J V ψ (p (K.C.θ i)) (q' (K.C.θ i)) (s (K.C.θ i)) v = (trace ((W.F ψ)ᴴ * W.F ψ * KB t J V x y (s i) (K.C.tw fl i v))).re := by
  have h1 := K.ends i
  have h2 := K.gl i hs
  have hne : x ≠ y := fun h => hpq i (by rw [← hx, ← hy, h])
  rw [← hx, ← hy] at h1 h2
  unfold BRefl.tw en
  split_ifs at h1 ⊢
  · have k := (KB_right (W := W) K.he t J V hne.symm (s (K.C.θ i)) v).ev ψ
    rw [h1.1, h1.2, k, mul_comm (K.e _) (K.e _), ← h2, ← KB_flip t J V _ _ _ (fl_unit hv), fl_fl hv]
  · have k := (KB_right (W := W) K.he t J V hne (s (K.C.θ i)) v).ev ψ
    rw [h1.1, h1.2, k, ← h2]

omit [Fintype B] in
theorem bond_left (W : Fd Λ Λ' r e) (t J V : ℝ) (i : B) {x y : Λ'} (hx : W.ι x = p i) (hy : W.ι y = q' i) (v : ℂ × ℂ) (ψ : Finset (Md Λ) → ℂ) :
    en t J V ψ (p i) (q' i) (s i) v = (trace (W.F ψ * (W.F ψ)ᴴ * KB t J V x y (s i) v)).re := by
  unfold en; rw [← hx, ← hy, (KB_left (W := W) t J V x y (s i) v).ev ψ]

/-- **One reflection.**  Two states with the reflected data have together at most twice the energy. -/
theorem halving {t J V : ℝ} (U : ℝ) (ht : 0 ≤ t) (hJ : 0 ≤ J) (hV : 0 ≤ V) (hpq : ∀ i, p i ≠ q' i) (K : Cut p q' s) {d : B → ℂ × ℂ}
    (hd : ∀ i, Complex.normSq (d i).1 = 1) (ψ : Finset (Md Λ) → ℂ) :
    ∃ φ χ : Finset (Md Λ) → ℂ, (ev φ 1).re = (ev ψ 1).re ∧ (ev χ 1).re = (ev ψ 1).re ∧
      (ev φ (HB t J U V p q' s (K.C.dL (1, 0) fl d))).re + (ev χ (HB t J U V p q' s (K.C.dR (1, 0) fl d))).re
        ≤ 2 * (ev ψ (HB t J U V p q' s d)).re := by
  obtain ⟨Λ', i1, i2, W, hW⟩ := exists_fd K.R K.e K.he
  obtain ⟨L, Q, hL, hQ, h1, h2, hP⟩ := XYT.polar (W.F ψ)
  have kL : W.F (W.G L) * (W.F (W.G L))ᴴ = W.F ψ * (W.F ψ)ᴴ := by rw [W.FG, hL.eq, h1]
  have kL' : (W.F (W.G L))ᴴ * W.F (W.G L) = W.F ψ * (W.F ψ)ᴴ := by rw [W.FG, hL.eq, h1]
  have kQ : W.F (W.G Q) * (W.F (W.G Q))ᴴ = (W.F ψ)ᴴ * W.F ψ := by rw [W.FG, hQ.eq, h2]
  have kQ' : (W.F (W.G Q))ᴴ * W.F (W.G Q) = (W.F ψ)ᴴ * W.F ψ := by rw [W.FG, hQ.eq, h2]
  have htw : ∀ i (v : ℂ × ℂ), Complex.normSq v.1 = 1 → K.C.tw fl (K.C.θ i) (K.C.tw fl i v) = v ∧ Complex.normSq (K.C.tw fl i v).1 = 1 :=
    fun i v hv => by
      unfold BRefl.tw; rw [K.C.rev_θ]; split_ifs
      · exact ⟨fl_fl hv, fl_unit hv⟩
      · exact ⟨rfl, hv⟩
  -- bonds
  have bonds : ∀ i, en t J V (W.G L) (p i) (q' i) (s i) (K.C.dL (1, 0) fl d i) + en t J V (W.G Q) (p i) (q' i) (s i) (K.C.dR (1, 0) fl d i)
      ≤ en t J V ψ (p i) (q' i) (s i) (d i) + en t J V ψ (p (K.C.θ i)) (q' (K.C.θ i)) (s (K.C.θ i)) (d (K.C.θ i)) := by
    intro i
    rcases K.C.tri i with hs | hs | hs
    · obtain ⟨x, hx⟩ := (hW _).1 (K.sl i hs).1
      obtain ⟨y, hy⟩ := (hW _).1 (K.sl i hs).2
      rw [BRefl.dL_l hs, BRefl.dR_l hs, bond_right K W hpq t J V i hs hx hy (hd _) ψ, bond_left W t J V i hx hy, bond_left W t J V i hx hy,
        bond_left W t J V i hx hy, kL, kQ]
    · rw [BRefl.dL_0 hs, BRefl.dR_0 hs]
      obtain ⟨e1, e2⟩ := K.sz i hs
      rw [e2, ← two_mul]
      by_cases hl : K.R.left (p i) = true
      · obtain ⟨x, hx⟩ := (hW _).1 hl
        have := en_cross (W := W) ht hJ hV K.he ψ hL hQ h1 hP x (by rw [hx]; exact K.gz i hs _ (Or.inl rfl) hl) (hd i)
        rwa [hx, ← e1] at this
      · have hl' : K.R.left (q' i) = true := by rw [e1]; exact K.R.r_left hl
        have e4 : p i = K.R.r (q' i) := by rw [e1, K.R.rr]
        obtain ⟨x, hx⟩ := (hW _).1 hl'
        have := en_cross (W := W) ht hJ hV K.he ψ hL hQ h1 hP x (by rw [hx]; exact K.gz i hs _ (Or.inr rfl) hl') (fl_unit (hd i))
        rw [hx, ← e4, en_flip t J V _ _ _ _ (hd i)] at this
        have f1 : ∀ χ, en t J V χ (q' i) (p i) (s i) (1, 0) = en t J V χ (p i) (q' i) (s i) (1, 0) := fun χ => by
          rw [← en_flip t J V χ (p i) (q' i) (s i) (v := (1, 0)) (by simp), fl_zero]
        rwa [f1, f1] at this
    · obtain ⟨i0, rfl⟩ : ∃ i0, i = K.C.θ i0 := ⟨K.C.θ i, (K.C.θθ i).symm⟩
      have hs0 : K.C.side i0 = -1 := by rw [K.C.side_θ] at hs; rw [← neg_neg (K.C.side i0), hs]
      obtain ⟨x, hx⟩ := (hW _).1 (K.sl i0 hs0).1
      obtain ⟨y, hy⟩ := (hW _).1 (K.sl i0 hs0).2
      obtain ⟨t1, t2⟩ := htw (K.C.θ i0) (d i0) (hd _)
      rw [K.C.θθ] at t1
      rw [BRefl.dL_r hs, BRefl.dR_r hs, K.C.θθ, bond_right K W hpq t J V i0 hs0 hx hy t2, bond_right K W hpq t J V i0 hs0 hx hy (hd _),
        bond_right K W hpq t J V i0 hs0 hx hy (hd _), t1, kL', kQ', bond_left W t J V i0 hx hy, add_comm]
  -- sites
  have sites : ∀ x : Λ, (ev (W.G L) (att x)).re + (ev (W.G Q) (att x)).re = (ev ψ (att x)).re + (ev ψ (att (K.R.r x))).re := by
    intro x
    by_cases hl : K.R.left x = true
    · obtain ⟨x', rfl⟩ := (hW _).1 hl
      rw [(L_att (W := W) x').ev, (L_att (W := W) x').ev, (L_att (W := W) x').ev, (R_att (W := W) K.he x').ev, kL, kQ]
    · obtain ⟨x', hx⟩ := (hW _).1 (K.R.r_left hl)
      have e1 : x = K.R.r (W.ι x') := by rw [hx, K.R.rr]
      rw [e1, K.R.rr, (R_att (W := W) K.he x').ev, (R_att (W := W) K.he x').ev, (R_att (W := W) K.he x').ev, (L_att (W := W) x').ev, kL', kQ', add_comm]
  refine ⟨W.G L, W.G Q, ?_, ?_, ?_⟩
  · rw [(IsL.one (W := W)).ev, (IsL.one (W := W)).ev, kL]
  · rw [(IsL.one (W := W)).ev, (IsR.one (W := W)).ev, kQ]
  · have tot : ∀ (χ : Finset (Md Λ) → ℂ) (d' : B → ℂ × ℂ), (ev χ (HB t J U V p q' s d')).re
        = ∑ i, en t J V χ (p i) (q' i) (s i) (d' i) - U * ∑ x, (ev χ (att x)).re := fun χ d' => by
      unfold HB en; rw [ev_sub, ev_sum, ev_smul, ev_sum, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum, Complex.re_sum]
    have b1 := sum_le_sum fun i (_ : i ∈ univ) => bonds i
    have s1 := sum_congr rfl fun x (_ : x ∈ (univ : Finset Λ)) => sites x
    have b2 : ∑ i, en t J V ψ (p (K.C.θ i)) (q' (K.C.θ i)) (s (K.C.θ i)) (d (K.C.θ i)) = ∑ i, en t J V ψ (p i) (q' i) (s i) (d i) :=
      Equiv.sum_comp (Function.Involutive.toPerm K.C.θ K.C.θθ) fun i => en t J V ψ (p i) (q' i) (s i) (d i)
    have s2 : ∑ x, (ev ψ (att (K.R.r x))).re = ∑ x, (ev ψ (att x)).re :=
      Equiv.sum_comp (Function.Involutive.toPerm K.R.r K.R.rr) fun x => (ev ψ (att x)).re
    rw [sum_add_distrib, sum_add_distrib, b2] at b1
    rw [sum_add_distrib, sum_add_distrib, s2] at s1
    rw [tot, tot, tot]
    have s3 := congrArg (fun z => U * z) s1
    simp only [mul_add] at s3
    linarith

theorem KB_H (t J V : ℝ) (x y : Λ) (s : ℝ) (v : ℂ × ℂ) : (KB t J V x y s v).IsHermitian := by
  have h1 : ∀ (r : ℝ) (X : Mat (Md Λ)), ((r : ℂ) • (X + Xᴴ))ᴴ = (r : ℂ) • (X + Xᴴ) := fun r X => by
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, RCLike.star_def, Complex.conj_ofReal, add_comm]
  have h2 : ((V : ℂ) • (q x * q y))ᴴ = (V : ℂ) • (q x * q y) := by
    rw [conjTranspose_smul, conjTranspose_mul, q_H, q_H, (q_comm y x).eq, RCLike.star_def, Complex.conj_ofReal]
  have h3 : ((((J * Complex.normSq v.2 : ℝ) : ℂ)) • (1 : Mat (Md Λ)))ᴴ = ((J * Complex.normSq v.2 : ℝ) : ℂ) • 1 := by
    rw [conjTranspose_smul, conjTranspose_one, RCLike.star_def, Complex.conj_ofReal]
  unfold IsHermitian KB
  rw [conjTranspose_add, conjTranspose_sub, conjTranspose_add, conjTranspose_sub, conjTranspose_neg, h1, h1, h1, h2, h3]
theorem att_H (x : Λ) : (att x)ᴴ = att x := by
  have h : ∀ s, (n x s - (1 / 2 : ℂ) • (1 : Mat (Md Λ)))ᴴ = n x s - (1 / 2 : ℂ) • 1 := fun s => by
    rw [conjTranspose_sub, n_H, conjTranspose_smul, conjTranspose_one]; simp
  unfold att; rw [conjTranspose_mul, h, h]
  have h1 : Commute (n x false) (n x true) := n_comm (by simp)
  exact ((h1.sub_right ((Commute.one_right _).smul_right _)).sub_left (((Commute.one_left _).smul_left _))).eq
theorem HB_H (t J U V : ℝ) (p q' : B → Λ) (s : B → ℝ) (d : B → ℂ × ℂ) : (HB t J U V p q' s d).IsHermitian := by
  unfold IsHermitian HB
  rw [conjTranspose_sub, conjTranspose_sum, conjTranspose_smul, conjTranspose_sum, RCLike.star_def, Complex.conj_ofReal,
    sum_congr rfl fun i _ => (KB_H t J V (p i) (q' i) (s i) (d i)).eq, sum_congr rfl fun x _ => att_H x]

/-- **The lowest energy is smallest for the reference data**, `t ≥ 0`. -/
theorem ground_min {t J V : ℝ} (U : ℝ) (ht : 0 ≤ t) (hJ : 0 ≤ J) (hV : 0 ≤ V) (hpq : ∀ i, p i ≠ q' i) {ι : Type} (K : ι → Cut p q' s)
    (cov : ∀ i, ∃ k, (K k).C.side i = 0) (d : B → ℂ × ℂ) (hd : ∀ i, Complex.normSq (d i).1 = 1) {E₀ : ℝ}
    (h₀ : ∀ ψ, E₀ * (ev ψ 1).re ≤ (ev ψ (HB t J U V p q' s fun _ => (1, 0))).re) (ψ : Finset (Md Λ) → ℂ) :
    E₀ * (ev ψ 1).re ≤ (ev ψ (HB t J U V p q' s d)).re := by
  choose E hE hE' using fun d' : B → ℂ × ℂ => exists_low (HB_H t J U V p q' s d')
  have key := fewest (fun k => (K k).C) ((1, 0) : ℂ × ℂ) fl (fun v => Complex.normSq v.1 = 1) (by simp) fl_zero (fun v hv => fl_unit hv)
    (fun v hv => fl_fl hv) cov E (fun k d' hd' => by
      obtain ⟨χ, hχ, hχ'⟩ := hE' d'
      obtain ⟨φ₁, φ₂, n1, n2, h3⟩ := halving U ht hJ hV hpq (K k) hd' χ
      have a1 := hE ((K k).C.dL (1, 0) fl d') φ₁
      have a2 := hE ((K k).C.dR (1, 0) fl d') φ₂
      rw [n1] at a1; rw [n2] at a2; rw [hχ'] at h3
      have := ev_one_pos hχ
      refine le_of_mul_le_mul_right ?_ this
      linarith) d hd
  obtain ⟨χ, hχ, hχ'⟩ := hE' fun _ => (1, 0)
  have a1 := h₀ χ
  rw [hχ'] at a1
  have a2 := le_of_mul_le_mul_right a1 (ev_one_pos hχ)
  exact le_trans (mul_le_mul_of_nonneg_right (a2.trans key) (ev_one_nonneg ψ)) (hE d ψ)
end model
end EF
