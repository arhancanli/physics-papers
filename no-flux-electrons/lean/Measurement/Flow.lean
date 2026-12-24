/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.ImaginaryTime

/-!
# Semigroups that keep a closed convex set

`Tan 𝒞 L`: `L` is the derivative at `0` of a family of maps that keep `𝒞`.  `Tan.add`, `Tan.sum`: sums; `Tan.flow`: then `exp (t L)`, `t ≥ 0`, keeps `𝒞`.
`fl L t = exp (t L)`: `fl_deriv`, `fl_along` (the derivative of `exp ((s - t) L) w(t)`), `fl_inter` (a map that intertwines the generators intertwines the semigroups).
-/

open Matrix Finset Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace EM
section general
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `L` is tangent to the set `𝒞`. -/
def Tan (𝒞 : Set E) (L : E →L[ℝ] E) : Prop := ∃ f : ℝ → (E →L[ℝ] E), f 0 = 1 ∧ HasDerivAt f L 0 ∧ ∀ δ, 0 ≤ δ → ∀ v ∈ 𝒞, f δ v ∈ 𝒞

theorem Tan.zero (𝒞 : Set E) : Tan 𝒞 (0 : E →L[ℝ] E) := ⟨fun _ => 1, rfl, hasDerivAt_const _ _, fun _ _ v hv => hv⟩

theorem Tan.add {𝒞 : Set E} (hc : ∀ v ∈ 𝒞, ∀ w ∈ 𝒞, (1 / 2 : ℝ) • (v + w) ∈ 𝒞) {L L' : E →L[ℝ] E} (h : Tan 𝒞 L) (h' : Tan 𝒞 L') : Tan 𝒞 (L + L') := by
  obtain ⟨f, f0, f1, f2⟩ := h
  obtain ⟨g, g0, g1, g2⟩ := h'
  have key : ∀ {f : ℝ → (E →L[ℝ] E)} {L : E →L[ℝ] E}, HasDerivAt f L 0 → HasDerivAt (fun δ : ℝ => f (2 * δ)) ((2 : ℝ) • L) 0 := fun {f L} hf => by
    have h1 : HasDerivAt (fun δ : ℝ => 2 * δ) 2 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    have h2 : HasDerivAt f L (2 * 0) := by rwa [mul_zero]
    exact h2.scomp (0 : ℝ) h1
  refine ⟨fun δ => (1 / 2 : ℝ) • (f (2 * δ) + g (2 * δ)), ?_, ?_, fun δ hδ v hv => ?_⟩
  · show (1 / 2 : ℝ) • (f (2 * 0) + g (2 * 0)) = 1
    rw [mul_zero, f0, g0, ← two_smul ℝ (1 : E →L[ℝ] E), smul_smul]; norm_num
  · refine (((key f1).add (key g1)).const_smul (1 / 2 : ℝ)).congr_deriv ?_
    rw [← smul_add, smul_smul]; norm_num
  · exact hc _ (f2 _ (by linarith) v hv) _ (g2 _ (by linarith) v hv)

theorem Tan.sum {𝒞 : Set E} (hc : ∀ v ∈ 𝒞, ∀ w ∈ 𝒞, (1 / 2 : ℝ) • (v + w) ∈ 𝒞) {ι : Type} (s : Finset ι) {L : ι → (E →L[ℝ] E)} (h : ∀ i, Tan 𝒞 (L i)) :
    Tan 𝒞 (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Tan.zero 𝒞
  | insert i s hi ih => rw [sum_insert hi]; exact (h i).add hc ih

/-- A tangent map from a polynomial family. -/
theorem Tan.poly {𝒞 : Set E} {L L2 L3 : E →L[ℝ] E} (h : ∀ δ : ℝ, 0 ≤ δ → ∀ v ∈ 𝒞, v + δ • L v + δ ^ 2 • L2 v + δ ^ 3 • L3 v ∈ 𝒞) : Tan 𝒞 L := by
  refine ⟨fun δ => 1 + δ • L + δ ^ 2 • L2 + δ ^ 3 • L3, by simp, ?_, fun δ hδ v hv => h δ hδ v hv⟩
  have h1 : HasDerivAt (fun δ : ℝ => δ • L) ((1 : ℝ) • L) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const L
  have h2 : HasDerivAt (fun δ : ℝ => δ ^ 2 • L2) ((0 : ℝ) • L2) 0 := by simpa using (hasDerivAt_pow 2 (0 : ℝ)).smul_const L2
  have h3 : HasDerivAt (fun δ : ℝ => δ ^ 3 • L3) ((0 : ℝ) • L3) 0 := by simpa using (hasDerivAt_pow 3 (0 : ℝ)).smul_const L3
  refine (((h1.const_add (1 : E →L[ℝ] E)).add h2).add h3).congr_deriv ?_
  rw [one_smul, zero_smul, zero_smul, add_zero, add_zero]

/-- The semigroup. -/
def fl (L : E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E := NormedSpace.exp (t • L)
theorem fl_zero (L : E →L[ℝ] E) (v : E) : fl L 0 v = v := by unfold fl; rw [zero_smul, NormedSpace.exp_zero]; rfl

/-- **A closed set stays invariant** under the semigroup of a tangent generator. -/
theorem Tan.flow [CompleteSpace E] [Nontrivial E] {𝒞 : Set E} (hcl : IsClosed 𝒞) {L : E →L[ℝ] E} (h : Tan 𝒞 L) {t : ℝ} (ht : 0 ≤ t) {v : E} (hv : v ∈ 𝒞) :
    fl L t v ∈ 𝒞 := by
  rcases ht.eq_or_lt with rfl | ht
  · rwa [fl_zero]
  obtain ⟨f, f0, f1, f2⟩ := h
  have h1 := GD.chernoff (𝔸 := E →L[ℝ] E) f0 f1 (EF.dl_pos ht) (EF.dl_lim (ℓ := t)) (a := fun N => N + 1) (s := t)
    (tendsto_const_nhds.congr fun N => by push_cast; exact (EF.dl_mul ht N).symm)
  have h2 := ((ContinuousLinearMap.apply ℝ E v).continuous.tendsto _).comp h1
  refine hcl.mem_of_tendsto h2 (Eventually.of_forall fun N => ?_)
  show (f (t / ((N : ℝ) + 1)) ^ (N + 1)) v ∈ 𝒞
  have h3 : ∀ k : ℕ, (f (t / ((N : ℝ) + 1)) ^ k) v ∈ 𝒞 := fun k => by
    induction k with
    | zero => rw [pow_zero]; exact hv
    | succ k ih => rw [pow_succ']; exact f2 _ (EF.dl_pos ht N).le _ ih
  exact h3 _

variable [CompleteSpace E]
theorem fl_deriv (L : E →L[ℝ] E) (t : ℝ) : HasDerivAt (fl L) (fl L t * L) t := hasDerivAt_exp_smul_const (𝕂 := ℝ) L t
omit [CompleteSpace E] in
theorem fl_comm (L : E →L[ℝ] E) (t : ℝ) (v : E) : fl L t (L v) = L (fl L t v) := by
  have h : Commute (fl L t) L := ((Commute.refl L).smul_left t).exp_left
  exact congrArg (fun M : E →L[ℝ] E => M v) h.eq

theorem fl_path (L : E →L[ℝ] E) (v : E) (t : ℝ) : HasDerivAt (fun t => fl L t v) (L (fl L t v)) t := by
  have h := (fl_deriv L t).clm_apply (hasDerivAt_const t v)
  refine h.congr_deriv ?_
  rw [map_zero, add_zero]; exact fl_comm L t v

/-- Variation of constants, as a derivative. -/
theorem fl_along (L : E →L[ℝ] E) (s : ℝ) {w : ℝ → E} {w' : E} {t : ℝ} (hw : HasDerivAt w w' t) :
    HasDerivAt (fun τ => fl L (s - τ) (w τ)) (fl L (s - t) (w' - L (w t))) t := by
  have h1 : HasDerivAt (fun τ : ℝ => fl L (s - τ)) (-(fl L (s - t) * L)) t :=
    ((fl_deriv L (s - t)).scomp (h := fun τ : ℝ => s - τ) t ((hasDerivAt_id t).const_sub s)).congr_deriv (by rw [neg_one_smul])
  refine (h1.clm_apply hw).congr_deriv ?_
  rw [map_sub]
  show -(fl L (s - t) (L (w t))) + _ = _
  abel

/-- A solution of `w' = L w` is the semigroup applied to its value at `0`. -/
theorem fl_unique (L : E →L[ℝ] E) {w : ℝ → E} (hw : ∀ t, HasDerivAt w (L (w t)) t) (s : ℝ) : w s = fl L s (w 0) := by
  have h1 : ∀ τ, HasDerivAt (fun τ => fl L (s - τ) (w τ)) 0 τ := fun τ => (fl_along L s (hw τ)).congr_deriv (by rw [sub_self, map_zero])
  have h2 := is_const_of_deriv_eq_zero (fun τ => (h1 τ).differentiableAt) (fun τ => (h1 τ).deriv) s 0
  simp only [sub_self, sub_zero, fl_zero] at h2
  exact h2

/-- Intertwined generators have intertwined semigroups. -/
theorem fl_inter {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {L : E →L[ℝ] E} {M : F →L[ℝ] F} {π : E →L[ℝ] F}
    (h : ∀ v, π (L v) = M (π v)) (t : ℝ) (v : E) : π (fl L t v) = fl M t (π v) := by
  have h1 : ∀ t, HasDerivAt (fun t => π (fl L t v)) (M (π (fl L t v))) t := fun t => by
    rw [← h]; exact (π.hasFDerivAt.comp_hasDerivAt t (fl_path L v t))
  have h2 := fl_unique M h1 t
  rw [fl_zero] at h2; exact h2
/-- An eigenvector of the generator. -/
theorem fl_eigen {L : E →L[ℝ] E} {v : E} {c : ℝ} (h : L v = c • v) (t : ℝ) : fl L t v = Real.exp (t * c) • v := by
  have h1 : ∀ t, HasDerivAt (fun t : ℝ => Real.exp (t * c) • v) (L (Real.exp (t * c) • v)) t := fun t => by
    have h2 := (((hasDerivAt_id t).mul_const c).exp).smul_const v
    refine h2.congr_deriv ?_
    rw [map_smul, h, smul_smul]; simp
  have h2 := fl_unique L h1 t
  rw [zero_mul, Real.exp_zero, one_smul] at h2; exact h2.symm
end general
end EM
