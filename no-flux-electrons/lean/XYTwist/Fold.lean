/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYTwist.Def

/-!
# Folding: a state on all sites is a matrix between the two halves

`Fold`: a reflection `r` that exchanges a left and a right half.  The state `ψ` becomes the matrix `Ψ(u, v)`, `u` = configuration of the left half,
`v` = configuration of the right half with particles and holes EXCHANGED.  Then `S⁻_x` acts as `S Ψ` for `x` on the left and as `Ψ S` for `x` on the
right: no transposes, no rotation of a sublattice.  For the two states `L = |Ψᴴ|`, `R = |Ψ|`:
`bond_same`: bonds inside a half have the same expectation in `L` (or `R`) as in `Ψ`;  `bond_mirror`: `L`, `R` are symmetric under `r`;
`bond_cross`: for a bond that crosses, `en₀(L) + en₀(R) ≤ 2 en(Ψ)`, where `en₀` has no gauge field and no `h`.
-/

open Matrix Finset
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace XYT

/-- A reflection that exchanges two halves of the set of sites. -/
structure Fold (Λ : Type) where
  r : Λ → Λ
  rr : ∀ x, r (r x) = x
  left : Λ → Bool
  left_r : ∀ x, left (r x) = !left x

namespace Fold
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] (F : Fold Λ)

abbrev Half : Type := {x : Λ // F.left x = true}

def half (x : Λ) : F.Half := if h : F.left x = true then ⟨x, h⟩ else ⟨F.r x, by rw [F.left_r]; simpa using h⟩

omit [Fintype Λ] [DecidableEq Λ] in
theorem half_left {x : Λ} (h : F.left x = true) : F.half x = ⟨x, h⟩ := by unfold half; rw [dif_pos h]
omit [Fintype Λ] [DecidableEq Λ] in
theorem half_right {x : Λ} (h : ¬ F.left x = true) : F.half x = ⟨F.r x, by rw [F.left_r]; simpa using h⟩ := by unfold half; rw [dif_neg h]
omit [Fintype Λ] [DecidableEq Λ] in
theorem half_r (x : Λ) : F.half (F.r x) = F.half x := by
  by_cases h : F.left x = true
  · rw [F.half_left h, F.half_right (by rw [F.left_r, h]; decide)]; exact Subtype.ext (F.rr x)
  · rw [F.half_right h, F.half_left (by rw [F.left_r]; simpa using h)]
omit [Fintype Λ] [DecidableEq Λ] in
theorem half_inj {x y : Λ} (h : F.left x = F.left y) (e : F.half x = F.half y) : x = y := by
  by_cases h1 : F.left x = true
  · rw [F.half_left h1, F.half_left (h ▸ h1)] at e; exact congrArg Subtype.val e
  · rw [F.half_right h1, F.half_right (h ▸ h1)] at e
    have := congrArg (fun z : F.Half => F.r z.1) e
    simpa only [F.rr] using this

/-- A configuration is a pair: the left half, and the right half with particles and holes exchanged. -/
def join : Cfg F.Half × Cfg F.Half ≃ Cfg Λ where
  toFun w := fun x => if F.left x = true then w.1 (F.half x) else !(w.2 (F.half x))
  invFun m := (fun x => m x.1, fun x => !(m (F.r x.1)))
  left_inv w := by
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · show (if F.left x.1 = true then w.1 (F.half x.1) else _) = _
      rw [if_pos x.2, F.half_left x.2]
    · show (!(if F.left (F.r x.1) = true then _ else !(w.2 (F.half (F.r x.1))))) = _
      rw [if_neg (by rw [F.left_r, x.2]; decide), F.half_r, F.half_left x.2, Bool.not_not]
  right_inv m := funext fun x => by
    show (if F.left x = true then m (F.half x).1 else !(!(m (F.r (F.half x).1)))) = m x
    by_cases h : F.left x = true
    · rw [if_pos h, F.half_left h]
    · rw [if_neg h, F.half_right h, Bool.not_not]; exact congrArg m (F.rr x)

omit [Fintype Λ] [DecidableEq Λ] in
theorem join_left {x : Λ} (h : F.left x = true) (u v : Cfg F.Half) : F.join (u, v) x = u (F.half x) := if_pos h
omit [Fintype Λ] [DecidableEq Λ] in
theorem join_right {x : Λ} (h : ¬ F.left x = true) (u v : Cfg F.Half) : F.join (u, v) x = !(v (F.half x)) := if_neg h

omit [Fintype Λ] in
theorem update_left {x : Λ} (h : F.left x = true) (u v : Cfg F.Half) (c : Bool) :
    Function.update (F.join (u, v)) x c = F.join (Function.update u (F.half x) c, v) := funext fun y => by
  by_cases hy : y = x
  · subst hy; rw [Function.update_self, F.join_left h, Function.update_self]
  · rw [Function.update_of_ne hy]
    by_cases h1 : F.left y = true
    · rw [F.join_left h1, F.join_left h1, Function.update_of_ne fun e => hy (F.half_inj (h1.trans h.symm) e)]
    · rw [F.join_right h1, F.join_right h1]
omit [Fintype Λ] in
theorem update_right {x : Λ} (h : ¬ F.left x = true) (u v : Cfg F.Half) (c : Bool) :
    Function.update (F.join (u, v)) x (!c) = F.join (u, Function.update v (F.half x) c) := funext fun y => by
  by_cases hy : y = x
  · subst hy; rw [Function.update_self, F.join_right h, Function.update_self]
  · rw [Function.update_of_ne hy]
    by_cases h1 : F.left y = true
    · rw [F.join_left h1, F.join_left h1]
    · rw [F.join_right h1, F.join_right h1, Function.update_of_ne fun e => hy (F.half_inj (by simp_all) e)]

/-- The state as a matrix between the two halves. -/
def fold (ψ : Cfg Λ → ℂ) : Matrix (Cfg F.Half) (Cfg F.Half) ℂ := Matrix.of fun u v => ψ (F.join (u, v))
def unfold (Ψ : Matrix (Cfg F.Half) (Cfg F.Half) ℂ) : Cfg Λ → ℂ := fun m => Ψ (F.join.symm m).1 (F.join.symm m).2
omit [Fintype Λ] [DecidableEq Λ] in
theorem fold_unfold (Ψ : Matrix (Cfg F.Half) (Cfg F.Half) ℂ) : F.fold (F.unfold Ψ) = Ψ := by
  ext u v; simp only [fold, unfold, of_apply, Equiv.symm_apply_apply]

theorem fold_left {x : Λ} (h : F.left x = true) (ψ : Cfg Λ → ℂ) : F.fold (S x *ᵥ ψ) = S (F.half x) * F.fold ψ := by
  ext u v
  show (S x *ᵥ ψ) (F.join (u, v)) = (S (F.half x) *ᵥ fun u' => F.fold ψ u' v) u
  rw [S_act, S_act, F.join_left h, F.update_left h]; rfl
theorem foldH_left {x : Λ} (h : F.left x = true) (ψ : Cfg Λ → ℂ) : F.fold ((S x)ᴴ *ᵥ ψ) = (S (F.half x))ᴴ * F.fold ψ := by
  ext u v
  show ((S x)ᴴ *ᵥ ψ) (F.join (u, v)) = ((S (F.half x))ᴴ *ᵥ fun u' => F.fold ψ u' v) u
  rw [SH_act, SH_act, F.join_left h, F.update_left h]; rfl
theorem fold_right {x : Λ} (h : ¬ F.left x = true) (ψ : Cfg Λ → ℂ) : F.fold (S x *ᵥ ψ) = F.fold ψ * S (F.half x) := by
  ext u v
  rw [mul_S]
  show (S x *ᵥ ψ) (F.join (u, v)) = _
  have k : Function.update (F.join (u, v)) x true = F.join (u, Function.update v (F.half x) false) := F.update_right h u v false
  rw [S_act, F.join_right h, k]
  cases h1 : v (F.half x) <;> simp [fold]
theorem foldH_right {x : Λ} (h : ¬ F.left x = true) (ψ : Cfg Λ → ℂ) : F.fold ((S x)ᴴ *ᵥ ψ) = F.fold ψ * (S (F.half x))ᴴ := by
  ext u v
  have e : (F.fold ψ * (S (F.half x))ᴴ) u v = conj (((S (F.half x)) *ᵥ fun v' => conj (F.fold ψ u v')) v) := by
    simp only [mul_apply, mulVec, dotProduct, map_sum, map_mul, conjTranspose_apply, RCLike.star_def, Complex.conj_conj]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [e, S_act]
  show ((S x)ᴴ *ᵥ ψ) (F.join (u, v)) = _
  have k : Function.update (F.join (u, v)) x false = F.join (u, Function.update v (F.half x) true) := F.update_right h u v true
  rw [SH_act, F.join_right h, k]
  cases h1 : v (F.half x) <;> simp [fold]

theorem inner_fold (φ χ : Cfg Λ → ℂ) : star φ ⬝ᵥ χ = trace ((F.fold φ)ᴴ * F.fold χ) := by
  simp only [dotProduct, trace, diag_apply, mul_apply, conjTranspose_apply, fold, of_apply, Pi.star_apply]
  rw [← Equiv.sum_comp F.join, Fintype.sum_prod_type, sum_comm]

theorem nrm_fold (ψ : Cfg Λ → ℂ) : (nrm ψ : ℂ) = trace ((F.fold ψ)ᴴ * F.fold ψ) := by
  rw [← ev_one, ev, one_mulVec, F.inner_fold]

theorem ev_left {x : Λ} (h : F.left x = true) (ψ : Cfg Λ → ℂ) : ev ψ (S x) = trace (F.fold ψ * (F.fold ψ)ᴴ * S (F.half x)) := by
  rw [ev, F.inner_fold, F.fold_left h, ← mul_assoc, trace_mul_comm, ← mul_assoc]
theorem ev_right {x : Λ} (h : ¬ F.left x = true) (ψ : Cfg Λ → ℂ) : ev ψ (S x) = trace ((F.fold ψ)ᴴ * F.fold ψ * S (F.half x)) := by
  rw [ev, F.inner_fold, F.fold_right h, ← mul_assoc]
theorem hop_left {x y : Λ} (h : F.left x = true) (h' : F.left y = true) (ψ : Cfg Λ → ℂ) :
    ev ψ ((S x)ᴴ * S y) = trace (F.fold ψ * (F.fold ψ)ᴴ * ((S (F.half x))ᴴ * S (F.half y))) := by
  rw [ev, ← mulVec_mulVec, F.inner_fold, F.foldH_left h, F.fold_left h', trace_mul_comm]
  simp only [mul_assoc]
  rw [trace_mul_comm]; simp only [mul_assoc]
  rw [trace_mul_comm]; simp only [mul_assoc]
theorem hop_right {x y : Λ} (h : ¬ F.left x = true) (h' : ¬ F.left y = true) (hxy : x ≠ y) (ψ : Cfg Λ → ℂ) :
    ev ψ ((S x)ᴴ * S y) = trace ((F.fold ψ)ᴴ * F.fold ψ * ((S (F.half x))ᴴ * S (F.half y))) := by
  rw [ev, ← mulVec_mulVec, F.inner_fold, F.foldH_right h, F.fold_right h', mul_assoc,
    S_comm' (fun e => hxy (F.half_inj (by simp_all) e.symm)), ← mul_assoc]
theorem hop_cross {x y : Λ} (h : F.left x = true) (h' : ¬ F.left y = true) (ψ : Cfg Λ → ℂ) :
    ev ψ ((S x)ᴴ * S y) = trace ((F.fold ψ)ᴴ * (S (F.half x))ᴴ * F.fold ψ * S (F.half y)) := by
  rw [ev, ← mulVec_mulVec, F.inner_fold, F.foldH_left h, F.fold_right h']; simp only [mul_assoc]
end Fold

/-- The energy of one bond: `v = (w, g)` with `|w| = 1` the phase of the hopping and `g` the number `h` of the bond.
`en = ⟨ - (w S⁺_p S⁻_q + h.c.) - (ḡ D + g D*) + |g|² ⟩`, `D = S⁻_p - w S⁻_q`. -/
noncomputable def en {Λ : Type} [Fintype Λ] [DecidableEq Λ] (ψ : Cfg Λ → ℂ) (p q : Λ) (v : ℂ × ℂ) : ℝ :=
  -2 * (v.1 * ev ψ ((S p)ᴴ * S q)).re - 2 * (conj v.2 * ev ψ (S p)).re + 2 * (conj v.2 * v.1 * ev ψ (S q)).re + Complex.normSq v.2 * nrm ψ

/-- The same bond with the other orientation. -/
noncomputable def flip (v : ℂ × ℂ) : ℂ × ℂ := (conj v.1, -(v.2 * conj v.1))

theorem en_flip {Λ : Type} [Fintype Λ] [DecidableEq Λ] (ψ : Cfg Λ → ℂ) (p q : Λ) {v : ℂ × ℂ} (hv : Complex.normSq v.1 = 1) :
    en ψ q p (flip v) = en ψ p q v := by
  have h1 : ev ψ ((S q)ᴴ * S p) = conj (ev ψ ((S p)ᴴ * S q)) := by
    rw [← ev_conj, conjTranspose_mul, conjTranspose_conjTranspose]
  have h2 : v.1 * conj v.1 = 1 := by rw [Complex.mul_conj, hv]; rfl
  unfold en flip
  simp only [h1, map_neg, map_mul, Complex.conj_conj]
  have e1 : (conj v.1 * conj (ev ψ ((S p)ᴴ * S q))).re = (v.1 * ev ψ ((S p)ᴴ * S q)).re := by rw [← map_mul, Complex.conj_re]
  have e2 : -(conj v.2 * v.1) * conj v.1 * ev ψ (S p) = -(conj v.2 * ev ψ (S p)) := by
    linear_combination (-(conj v.2 * ev ψ (S p))) * h2
  rw [e1, e2, Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_conj, hv]
  simp only [neg_mul, Complex.neg_re]; ring

namespace Fold
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] (F : Fold Λ) {ψ φ : Cfg Λ → ℂ}

/-- Bonds in the left half: `φ` with `φφᴴ = ψψᴴ` has the same energy. -/
theorem same_left (h : F.fold φ * (F.fold φ)ᴴ = F.fold ψ * (F.fold ψ)ᴴ) {p q : Λ} (hp : F.left p = true) (hq : F.left q = true) (v : ℂ × ℂ) :
    en φ p q v = en ψ p q v := by
  have hn : nrm φ = nrm ψ := by
    have : (nrm φ : ℂ) = nrm ψ := by rw [F.nrm_fold, F.nrm_fold, trace_mul_comm, h, trace_mul_comm]
    exact_mod_cast this
  unfold en
  rw [F.ev_left hp, F.ev_left hq, F.hop_left hp hq, F.ev_left hp, F.ev_left hq, F.hop_left hp hq, h, hn]
theorem same_right (h : (F.fold φ)ᴴ * F.fold φ = (F.fold ψ)ᴴ * F.fold ψ) {p q : Λ} (hp : ¬ F.left p = true) (hq : ¬ F.left q = true)
    (hpq : p ≠ q) (v : ℂ × ℂ) : en φ p q v = en ψ p q v := by
  have hn : nrm φ = nrm ψ := by
    have : (nrm φ : ℂ) = nrm ψ := by rw [F.nrm_fold, F.nrm_fold, h]
    exact_mod_cast this
  unfold en
  rw [F.ev_right hp, F.ev_right hq, F.hop_right hp hq hpq, F.ev_right hp, F.ev_right hq, F.hop_right hp hq hpq, h, hn]

/-- A state with a Hermitian matrix is symmetric under the reflection. -/
theorem mirror (h : (F.fold φ).IsHermitian) {p q : Λ} (hpq : p ≠ q) (hs : F.left p = F.left q) (v : ℂ × ℂ) :
    en φ (F.r p) (F.r q) v = en φ p q v := by
  have hr : F.r p ≠ F.r q := fun e => hpq (by rw [← F.rr p, e, F.rr])
  unfold en
  by_cases hp : F.left p = true
  · have hq : F.left q = true := hs ▸ hp
    have hp' : ¬ F.left (F.r p) = true := by rw [F.left_r, hp]; decide
    have hq' : ¬ F.left (F.r q) = true := by rw [F.left_r, hq]; decide
    rw [F.ev_left hp, F.ev_left hq, F.hop_left hp hq, F.ev_right hp', F.ev_right hq', F.hop_right hp' hq' hr, F.half_r, F.half_r, h.eq]
  · have hq : ¬ F.left q = true := hs ▸ hp
    have hp' : F.left (F.r p) = true := by rw [F.left_r]; simpa using hp
    have hq' : F.left (F.r q) = true := by rw [F.left_r]; simpa using hq
    rw [F.ev_right hp, F.ev_right hq, F.hop_right hp hq hpq, F.ev_left hp', F.ev_left hq', F.hop_left hp' hq', F.half_r, F.half_r, h.eq]

/-- A bond that crosses, with the left end first. -/
theorem cross_aux {L R : Matrix (Cfg F.Half) (Cfg F.Half) ℂ} (hL : L.IsHermitian) (hR : R.IsHermitian)
    (h1 : L * L = F.fold ψ * (F.fold ψ)ᴴ) (hP : (fromBlocks L (F.fold ψ) (F.fold ψ)ᴴ R).PosSemidef)
    {p : Λ} (hp : F.left p = true) {v : ℂ × ℂ} (hv : Complex.normSq v.1 = 1) :
    en (F.unfold L) p (F.r p) (1, 0) + en (F.unfold R) p (F.r p) (1, 0) ≤ 2 * en ψ p (F.r p) v := by
  have hq : ¬ F.left (F.r p) = true := by rw [F.left_r, hp]; decide
  have key := rp hP ((S (F.half p))ᴴ - conj v.2 • (1 : Op F.Half)) (conj v.1 • (S (F.half p))ᴴ)
  have h2 : v.1 * conj v.1 = 1 := by rw [Complex.mul_conj, hv]; rfl
  have hN : trace (L * L) = (nrm ψ : ℂ) := by rw [h1, F.nrm_fold, trace_mul_comm]
  have hc : trace (L * (S (F.half p))ᴴ * L) = conj (trace (L * L * S (F.half p))) := by
    have h3 : trace (L * (S (F.half p))ᴴ * L) = trace ((S (F.half p))ᴴ * (L * L)) := by rw [trace_mul_comm, ← mul_assoc, trace_mul_comm]
    rw [h3, starRingEnd_apply, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, hL.eq]
  have e1 : trace (L * ((S (F.half p))ᴴ - conj v.2 • (1 : Op F.Half)) * L * ((S (F.half p))ᴴ - conj v.2 • (1 : Op F.Half))ᴴ)
      = trace (L * (S (F.half p))ᴴ * L * S (F.half p)) - v.2 * conj (trace (L * L * S (F.half p)))
        - conj v.2 * trace (L * L * S (F.half p)) + conj v.2 * v.2 * nrm ψ := by
    rw [← hc, ← hN]
    simp only [conjTranspose_sub, conjTranspose_conjTranspose, conjTranspose_smul, conjTranspose_one, RCLike.star_def, Complex.conj_conj,
      mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, trace_sub, trace_smul, smul_eq_mul]
    ring
  have e2 : trace (R * (conj v.1 • (S (F.half p))ᴴ) * R * (conj v.1 • (S (F.half p))ᴴ)ᴴ) = trace (R * (S (F.half p))ᴴ * R * S (F.half p)) := by
    simp only [conjTranspose_conjTranspose, conjTranspose_smul, RCLike.star_def, Complex.conj_conj, mul_smul_comm, smul_mul_assoc, trace_smul,
      smul_eq_mul]
    linear_combination (trace (R * (S (F.half p))ᴴ * R * S (F.half p))) * h2
  have e3 : trace ((F.fold ψ)ᴴ * ((S (F.half p))ᴴ - conj v.2 • (1 : Op F.Half)) * F.fold ψ * (conj v.1 • (S (F.half p))ᴴ)ᴴ)
      = v.1 * trace ((F.fold ψ)ᴴ * (S (F.half p))ᴴ * F.fold ψ * S (F.half p)) - conj v.2 * v.1 * trace ((F.fold ψ)ᴴ * F.fold ψ * S (F.half p)) := by
    simp only [conjTranspose_conjTranspose, conjTranspose_smul, RCLike.star_def, Complex.conj_conj, mul_sub, sub_mul, mul_smul_comm,
      smul_mul_assoc, mul_one, trace_smul, trace_sub, smul_eq_mul]
    ring
  rw [e1, e2, e3, h1] at key
  unfold en
  rw [F.hop_cross hp hq, F.hop_cross hp hq, F.hop_cross hp hq, F.fold_unfold, F.fold_unfold, F.half_r, F.ev_left hp ψ, F.ev_right hq ψ, F.half_r,
    hL.eq, hR.eq]
  have e4 : (v.2 * conj (trace (F.fold ψ * (F.fold ψ)ᴴ * S (F.half p)))).re = (conj v.2 * trace (F.fold ψ * (F.fold ψ)ᴴ * S (F.half p))).re := by
    rw [← Complex.conj_re, map_mul, Complex.conj_conj]
  have e5 : (conj v.2 * v.2 * (nrm ψ : ℂ)).re = Complex.normSq v.2 * nrm ψ := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [Complex.add_re, Complex.sub_re, e4, e5] at key
  simp only [map_zero, zero_mul, Complex.zero_re, mul_zero, one_mul]
  linarith
end Fold
end XYT
