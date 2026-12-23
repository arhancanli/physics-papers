/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.FixedPoint
import BoseHubbard.Model

/-!
# The insulator, part 4: the charge gap on a finite graph

`e^v`, with the solution `v` of part 3, is an eigenvector with one particle per site; this bounds the ground-state energy from above (`energy`). Conjugated
with `e^v`, the Hamiltonian is the diagonal energy plus a perturbation that is small relative to it in the sum norm (`conj_H`, `Rm_bd`). So every eigenvalue of
the Hamiltonian on states with `N` particles, `N` different from the number of sites, is at least `E + (U/2)(N - |Λ|) + U/2 - 14.112 κ`, where `E` is the ground-state
energy with one particle per site (`gap`). First for functions of the configurations, then for the Bose-Hubbard model on any finite connected graph.
-/

namespace BoseHubbard.Mott
open Finset
open scoped ENNReal ComplexConjugate InnerProductSpace

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The hopping term `∑_{x,y} t_xy T_xy`. -/
noncomputable def Hop (t : Λ → Λ → NNReal) : Alg Λ →ₗ[ℂ] Alg Λ := ∑ x, ∑ y, ((t x y : ℝ) : ℂ) • Alg.T x y
/-- The diagonal energy `(U/2) ∑_z (m_z - 1)²`. -/
noncomputable def eD (U : ℝ) (m : Λ → ℕ) : ℂ := ((U / 2 * (lsq m : ℝ) : ℝ) : ℂ)

theorem lsq_split (B : Finset Λ) (m : Λ → ℕ) : lsq (er B m) + lsq (rs B m) = lsq m := by
  rw [lsq, lsq, lsq, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : z ∈ B <;> simp [er, rs, h, sq]
theorem eD_add (U : ℝ) (B : Finset Λ) (m : Λ → ℕ) : eD U (er B m) + eD U (rs B m) = eD U m := by
  rw [eD, eD, eD, ← lsq_split B m]; push_cast; ring

theorem Hop_ap (t : Λ → Λ → NNReal) (φ : Alg Λ) : Hop t φ = ∑ x, ∑ y, ((t x y : ℝ) : ℂ) • Alg.T x y φ := by
  simp only [Hop, LinearMap.sum_apply, LinearMap.smul_apply]

/-- The perturbation in the conjugated Hamiltonian. -/
noncomputable def Rm (t : Λ → Λ → NNReal) (v φ : Alg Λ) : Alg Λ :=
  ∑ x, ∑ y, ((t x y : ℝ) : ℂ) • (Alg.cj x y v φ - Alg.cj x y v 1 * φ)

section
variable {t : Λ → Λ → NNReal} {U : ℝ} {κ : NNReal} {v : Alg Λ}

open IsNilpotent in
/-- **The conjugated Hamiltonian.** -/
theorem conj_H (hd : ∀ x, t x x = 0) (hv : v 1 = 0) (hF : Alg.dg (eD U) v = F t v - (F t v 1) • (1 : Alg Λ)) (φ : Alg Λ) :
    Alg.dg (eD U) (exp v * φ) - Hop t (exp v * φ) = exp v * (Alg.dg (eD U) φ - (F t v 1) • φ - Rm t v φ) := by
  have h1 : Hop t (exp v * φ) = exp v * ∑ x, ∑ y, ((t x y : ℝ) : ℂ) • Alg.cj x y v φ := by
    rw [Hop_ap, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases hxy : x = y
    · subst hxy; rw [hd]; simp
    · rw [Alg.T_conj hxy hv, Alg.mul_smul']
  have h2 : Rm t v φ = ∑ x, ∑ y, ((t x y : ℝ) : ℂ) • Alg.cj x y v φ - F t v * φ := by
    simp only [Rm, F, smul_sub, sum_sub_distrib, sum_mul, Alg.smul_mul]
  rw [h1, h2, Alg.dg_mul (eD_add U), Alg.dg_exp (eD_add U) hv, hF]
  have h3 : ((F t v 1) • (1 : Alg Λ)) * φ = (F t v 1) • φ := by rw [Alg.smul_mul, one_mul]
  linear_combination (-(exp v)) * h3

/-- The part of `φ` that touches the bond. -/
def on (x y : Λ) (φ : Alg Λ) : Alg Λ := fun m => if m x = 1 ∧ m y = 1 then 0 else φ m

theorem cj_on {x y : Λ} (hxy : x ≠ y) (v φ : Alg Λ) : Alg.cj x y v φ - Alg.cj x y v 1 * φ = Alg.cj x y v (on x y φ) - Alg.cj x y v 1 * on x y φ := by
  let φ0 : Alg Λ := fun m => if m x = 1 ∧ m y = 1 then φ m else 0
  have e : φ = on x y φ + 1 * φ0 := by
    rw [one_mul]; funext m; show φ m = on x y φ m + φ0 m
    simp only [on, φ0]; split_ifs <;> simp
  have h0 : Alg.Off x y φ0 := fun m hm => by by_contra h; exact hm (if_neg h)
  conv_lhs => rw [e]
  rw [Alg.cj_add, Alg.cj_off hxy v 1 h0]; ring

theorem on_enorm (x y : Λ) (φ : Alg Λ) (m : Λ → ℕ) : ‖on x y φ m‖ₑ = tch x y m * ‖φ m‖ₑ := by
  rw [on, tch]; split_ifs <;> simp

/-- **One bond**: `ℓ¹` bound of the perturbation. -/
theorem cj_bd {ν : ℝ≥0∞} (h : Bd ν (fun m => ‖v m‖ₑ)) {x y : Λ} (hxy : x ≠ y) (φ : Alg Λ) :
    S (fun m => ‖(Alg.cj x y v φ - Alg.cj x y v 1 * φ) m‖ₑ)
      ≤ (1 + ν) ^ 2 * (1 + 2 * ν) ^ 2 * S (fun m => ((2 : ℕ) * (sq (m x) : ℝ≥0∞) + (3 : ℕ) * (sq (m y) : ℝ≥0∞)) * ‖φ m‖ₑ) := by
  rw [cj_on hxy]
  set a : (Λ → ℕ) → ℝ≥0∞ := fun m => ‖v m‖ₑ
  set f : (Λ → ℕ) → ℝ≥0∞ := fun m => ‖on x y φ m‖ₑ with hf
  have qv : Q v v a a := Q.diag fun _ => le_rfl
  have qf : Q (on x y φ) (on x y φ) f f := Q.diag fun _ => le_rfl
  have h1 : ∀ m, ‖(Alg.cj x y v (on x y φ) - Alg.cj x y v 1 * on x y φ) m‖ₑ ≤ cM x y a f m + cv (cM x y a dl) f m :=
    ((qv.cj x y qf).sub ((qv.cj x y Q.dl).cv qf)).left
  have h2 : S (cv (cM x y a dl) f) ≤ (1 + ν) ^ 2 * (1 + 2 * ν) ^ 2 * S f := by
    have h3 := S_cv mw_one (cM x y a dl) f
    simp only [one_mul] at h3
    refine h3.trans (mul_le_mul_left ((cM_f hxy h dl).trans (le_of_eq ?_)) _)
    rw [S_dl]; simp
  calc _ ≤ S (cM x y a f) + S (cv (cM x y a dl) f) := by rw [← S_add]; exact S_mono h1
    _ ≤ (1 + ν) ^ 2 * (1 + 2 * ν) ^ 2 * S (fun m => (m y : ℝ≥0∞) * f m) + (1 + ν) ^ 2 * (1 + 2 * ν) ^ 2 * S f := add_le_add (cM_f hxy h f) h2
    _ = (1 + ν) ^ 2 * (1 + 2 * ν) ^ 2 * S (fun m => (m y : ℝ≥0∞) * f m + f m) := by rw [S_add, mul_add]
    _ ≤ _ := by
        refine mul_le_mul_right (S_mono fun m => ?_) _
        have h0 : ∀ x, ∑ y, (0 : Λ → Λ → ℝ≥0∞) x y ≤ 0 := fun x => by simp
        have h4 := add_le_add (tch_occ (t := 0) (κ := 0) h0 h0 x y m) (tch_le (t := 0) (κ := 0) h0 h0 x y m)
        simp only [hf, on_enorm]
        calc _ = ((m y : ℝ≥0∞) * tch x y m + tch x y m) * ‖φ m‖ₑ := by ring
          _ ≤ _ := by
              refine mul_le_mul_left (h4.trans (le_of_eq ?_)) _; push_cast; ring

/-- **All bonds.** -/
theorem Rm_bd (hd : ∀ x, t x x = 0) (h1 : ∀ x, ∑ y, t x y ≤ κ) (h2 : ∀ y, ∑ x, t x y ≤ κ) (h : Bd (1 / 5 : NNReal) (fun m => ‖v m‖ₑ)) (φ : Alg Λ) :
    S (fun m => ‖Rm t v φ m‖ₑ) ≤ S (fun m => ((14112 / 1000 * κ * lsq m : NNReal) : ℝ≥0∞) * ‖φ m‖ₑ) := by
  have e1 : ∀ m, Rm t v φ m = ∑ x, ∑ y, ((t x y : ℝ) : ℂ) * (Alg.cj x y v φ - Alg.cj x y v 1 * φ) m := fun m => by
    have : ∀ (s : Finset Λ) (w : Λ → Alg Λ), (∑ x ∈ s, w x) m = ∑ x ∈ s, w x m := fun s w => Finset.sum_apply m s w
    rw [Rm, this]; exact sum_congr rfl fun x _ => this _ _
  have h1' : ∀ x, ∑ y, (t x y : ℝ≥0∞) ≤ κ := fun x => by exact_mod_cast h1 x
  have h2' : ∀ y, ∑ x, (t x y : ℝ≥0∞) ≤ κ := fun y => by exact_mod_cast h2 y
  set C : ℝ≥0∞ := (1 + ((1 / 5 : NNReal) : ℝ≥0∞)) ^ 2 * (1 + 2 * ((1 / 5 : NNReal) : ℝ≥0∞)) ^ 2 with hC
  calc _ ≤ S (fun m => ∑ x, ∑ y, (t x y : ℝ≥0∞) * ‖(Alg.cj x y v φ - Alg.cj x y v 1 * φ) m‖ₑ) := by
        refine S_mono fun m => ?_
        rw [e1]
        refine (enorm_sum_le _ _).trans (sum_le_sum fun x _ => (enorm_sum_le _ _).trans (sum_le_sum fun y _ => ?_))
        rw [enorm_mul, enorm_nn]
    _ = ∑ x, ∑ y, (t x y : ℝ≥0∞) * S (fun m => ‖(Alg.cj x y v φ - Alg.cj x y v 1 * φ) m‖ₑ) := by simp only [S_sum, S_mul]
    _ ≤ ∑ x, ∑ y, (t x y : ℝ≥0∞) * (C * S (fun m => ((2 : ℕ) * (sq (m x) : ℝ≥0∞) + (3 : ℕ) * (sq (m y) : ℝ≥0∞)) * ‖φ m‖ₑ)) := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        by_cases hxy : x = y
        · subst hxy; simp [hd]
        · exact mul_le_mul_right (cj_bd h hxy φ) _
    _ = S (fun m => C * ((∑ x, ∑ y, (t x y : ℝ≥0∞) * ((2 : ℕ) * (sq (m x) : ℝ≥0∞) + (3 : ℕ) * (sq (m y) : ℝ≥0∞))) * ‖φ m‖ₑ)) := by
        simp only [← S_mul, ← S_sum]; congr 1; funext m; simp only [mul_sum, sum_mul]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    _ ≤ _ := by
        refine S_mono fun m => ?_
        calc _ ≤ C * ((((2 : ℕ) + (3 : ℕ)) * κ * lsq m) * ‖φ m‖ₑ) := by gcongr; exact bonds h1' h2' 2 3 m
          _ = _ := by
              have : C * (((2 : ℕ) + (3 : ℕ)) * κ * lsq m) = ((14112 / 1000 * κ * lsq m : NNReal) : ℝ≥0∞) := by
                have h3 : ((1 + 1 / 5) ^ 2 * (1 + 2 * (1 / 5)) ^ 2 * (((2 : ℕ) + (3 : ℕ)) * κ * lsq m) : NNReal) = 14112 / 1000 * κ * lsq m := by
                  rw [← NNReal.coe_inj]; push_cast; ring
                rw [← h3, hC]; push_cast; ring
              rw [← this]; ring

/-- **The gap for functions**: an eigenvalue `lam` of `D - Hop` with an eigenvector `e^v φ`, `φ(1) = 0`, satisfies `Re lam + Re c ≥ U/2 - 14.112 κ`. -/
theorem gap_alg (hd : ∀ x, t x x = 0) (h1 : ∀ x, ∑ y, t x y ≤ κ) (h2 : ∀ y, ∑ x, t x y ≤ κ) (hU : 14112 / 1000 * (κ : ℝ) ≤ U / 2)
    (hv : v 1 = 0) (hF : Alg.dg (eD U) v = F t v - (F t v 1) • (1 : Alg Λ)) (h : Bd (1 / 5 : NNReal) (fun m => ‖v m‖ₑ))
    {φ : Alg Λ} (h0 : φ ≠ 0) (hvac : φ 1 = 0) (hfin : S (fun m => (lsq m : ℝ≥0∞) * ‖φ m‖ₑ) ≠ ∞) {lam : ℂ}
    (hE : Alg.dg (eD U) (IsNilpotent.exp v * φ) - Hop t (IsNilpotent.exp v * φ) = lam • (IsNilpotent.exp v * φ)) :
    U / 2 - 14112 / 1000 * κ ≤ (lam + F t v 1).re := by
  by_contra hlt
  push Not at hlt
  rw [conj_H hd hv hF, ← Alg.mul_smul'] at hE
  have hE' : Alg.dg (eD U) φ - (F t v 1) • φ - Rm t v φ = lam • φ := by
    have := congrArg (fun w => IsNilpotent.exp (-v) * w) hE
    simpa only [← mul_assoc, IsNilpotent.exp_neg_mul_exp_self ⟨_, Alg.nil hv⟩, one_mul] using this
  have hpt : ∀ m, Rm t v φ m = (eD U m - (lam + F t v 1)) * φ m := fun m => by
    have h3 : eD U m * φ m - F t v 1 * φ m - Rm t v φ m = lam * φ m := congrFun hE' m
    linear_combination (-1 : ℂ) * h3
  have hbig : ∀ m, φ m ≠ 0 → 14112 / 1000 * (κ : ℝ) * lsq m < ‖eD U m - (lam + F t v 1)‖ := fun m hm => by
    obtain ⟨z, hz⟩ := Function.ne_iff.mp (show m ≠ 1 by rintro rfl; exact hm hvac)
    have h3 : (1 : ℝ) ≤ lsq m := by exact_mod_cast one_le_lsq hz
    have h4 : (eD U m - (lam + F t v 1)).re = U / 2 * lsq m - (lam + F t v 1).re := by rw [Complex.sub_re, eD, Complex.ofReal_re]
    have h5 := Complex.re_le_norm (eD U m - (lam + F t v 1))
    rw [h4] at h5
    nlinarith [mul_nonneg (sub_nonneg.mpr hU) (sub_nonneg.mpr h3)]
  have hle : ∀ m, ((14112 / 1000 * κ * lsq m : NNReal) : ℝ≥0∞) * ‖φ m‖ₑ ≤ ‖Rm t v φ m‖ₑ := fun m => by
    by_cases hm : φ m = 0
    · simp [hm]
    · rw [hpt, enorm_mul, enorm_eq_nnnorm (eD U m - _)]
      gcongr
      rw [← NNReal.coe_le_coe]; push_cast; exact (hbig m hm).le
  obtain ⟨m, hm⟩ := Function.ne_iff.mp h0
  have hm' : φ m ≠ 0 := hm
  have hlt' : ((14112 / 1000 * κ * lsq m : NNReal) : ℝ≥0∞) * ‖φ m‖ₑ < ‖Rm t v φ m‖ₑ := by
    refine lt_of_le_of_ne (hle m) fun he => ?_
    rw [hpt, enorm_mul, enorm_eq_nnnorm (eD U m - _), enorm_eq_nnnorm (φ m), ← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_inj,
      ← NNReal.coe_inj] at he
    push_cast at he
    exact absurd (mul_right_cancel₀ (norm_ne_zero_iff.mpr hm') he) (hbig m hm').ne
  refine absurd (Rm_bd hd h1 h2 h φ) (not_le.mpr (ENNReal.tsum_lt_tsum ?_ hle hlt'))
  have e : ∀ m, ((14112 / 1000 * κ * lsq m : NNReal) : ℝ≥0∞) * ‖φ m‖ₑ = ((14112 / 1000 * κ : NNReal) : ℝ≥0∞) * ((lsq m : ℝ≥0∞) * ‖φ m‖ₑ) := fun m => by
    push_cast; ring
  simp only [e]
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top hfin
end

/-! ### The Fock space -/
/-- The amplitudes of a state in the basis of monomials. -/
noncomputable def cf (f : Fock Λ) : Alg Λ := fun m => co (Finsupp.equivFunOnFinite.symm m) f

omit [DecidableEq Λ] in
theorem cf_inj {f g : Fock Λ} (h : cf f = cf g) : f = g := ext_co fun m => by
  have := congrFun h (m : Λ → ℕ); simpa [cf] using this
theorem cf_smul (c : ℂ) (f : Fock Λ) : cf (c • f) = c • cf f := by funext m; show co _ (c • f) = c * co _ f; rw [map_smul, smul_eq_mul]
theorem cf_neu {N : ℕ} {f : Fock Λ} (hf : f ∈ particles Λ N) : Neu N (cf f) := fun m hm => by
  by_contra h; exact hm (hf _ (by simpa using h))

theorem cf_hop {x y : Λ} (hxy : x ≠ y) (f : Fock Λ) : cf (dF x (cF y f)) = Alg.T x y (cf f) := by
  funext m
  show co _ (dF x (cF y f)) = if m x = 0 then (0 : ℂ) else ((m y : ℂ) + 1) * cf f (mv x y m)
  rw [co_d]
  have e0 : (Finsupp.equivFunOnFinite.symm m : Λ →₀ ℕ) x = m x := rfl
  rw [e0]
  split_ifs with h
  · rfl
  · rw [co_c]
    have e1 : (Finsupp.equivFunOnFinite.symm m - Finsupp.single x 1 : Λ →₀ ℕ) y = m y := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hxy.symm]; rfl
    have e2 : (Finsupp.equivFunOnFinite.symm m - Finsupp.single x 1 + Finsupp.single y 1 : Λ →₀ ℕ) = Finsupp.equivFunOnFinite.symm (mv x y m) := by
      ext z
      show m z - (Finsupp.single x 1 : Λ →₀ ℕ) z + (Finsupp.single y 1 : Λ →₀ ℕ) z = mv x y m z
      rw [mv, Finsupp.single_apply, Finsupp.single_apply]
      by_cases h1 : z = x
      · subst h1; simp [hxy.symm]
      · by_cases h2 : z = y
        · subst h2; simp [Ne.symm h1, h1]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    rw [e1, e2]; rfl

theorem sq_cast (k : ℕ) : ((sq k : ℕ) : ℝ) = ((k : ℝ) - 1) ^ 2 := by
  rw [sq, Nat.cast_pow, Nat.cast_natAbs]; push_cast; rw [sq_abs]

/-- The model with constant repulsion, no potential, no self-hopping, hopping sum at most `κ`. -/
structure Unif (M : BH Λ) (U : ℝ) (κ : NNReal) : Prop where
  u : ∀ x, M.u x = U
  w : ∀ x, M.w x = 0
  diag : ∀ x, M.t x x = 0
  out : ∀ x, ∑ y, M.t x y ≤ κ

/-- The hopping amplitudes as non-negative numbers. -/
def tN (M : BH Λ) (x y : Λ) : NNReal := ⟨M.t x y, M.t_nonneg x y⟩

section Model
variable {M : BH Λ} {U : ℝ} {κ : NNReal} (hM : Unif M U κ)
include hM

/-- On the states with `N` particles `H` is `D - Hop + (U/2)(N - |Λ|)`. -/
theorem cf_H {N : ℕ} {f : Fock Λ} (hf : f ∈ particles Λ N) :
    cf (M.H f) = Alg.dg (eD U) (cf f) - Hop (tN M) (cf f) + ((U / 2 * ((N : ℝ) - Fintype.card Λ) : ℝ) : ℂ) • cf f := by
  have h1 : cf (M.hop f) = Hop (tN M) (cf f) := by
    rw [Hop_ap]
    funext m
    have : ∀ (s : Finset Λ) (w : Λ → Alg Λ), (∑ x ∈ s, w x) m = ∑ x ∈ s, w x m := fun s w => Finset.sum_apply m s w
    rw [this]
    show co _ (M.hop f) = _
    rw [BH.hop, LinearMap.sum_apply, map_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [this, LinearMap.sum_apply, map_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [LinearMap.smul_apply, map_smul, Module.End.mul_apply, Alg.smul_ap, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy
      have h0 : ((tN M x x : ℝ) : ℂ) = 0 := by rw [show (tN M x x : ℝ) = M.t x x from rfl, hM.diag, Complex.ofReal_zero]
      rw [h0, hM.diag, Complex.ofReal_zero, zero_mul, zero_mul]
    · rw [← cf_hop hxy]; rfl
  funext m
  show co _ (M.H f) = eD U m * cf f m - Hop (tN M) (cf f) m + _ * cf f m
  rw [M.split, ← h1]
  show _ - cf (M.hop f) m = _
  by_cases h0 : cf f m = 0
  · rw [show co (Finsupp.equivFunOnFinite.symm m) f = 0 from h0, h0]; ring
  · have hN := cf_neu hf m h0
    have h2 : ∑ x, (M.u x / 2 * (((Finsupp.equivFunOnFinite.symm m : Λ →₀ ℕ) x : ℝ) * (((Finsupp.equivFunOnFinite.symm m : Λ →₀ ℕ) x : ℝ) - 1))
        + M.w x * ((Finsupp.equivFunOnFinite.symm m : Λ →₀ ℕ) x : ℝ)) = U / 2 * (lsq m : ℝ) + U / 2 * ((N : ℝ) - Fintype.card Λ) := by
      have h3 : ((N : ℝ) - Fintype.card Λ) = ∑ x, ((m x : ℝ) - 1) := by
        rw [sum_sub_distrib, ← hN]; push_cast; simp
      rw [h3, lsq, Nat.cast_sum, ← mul_add, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [hM.u, hM.w, sq_cast]
      show U / 2 * ((m x : ℝ) * ((m x : ℝ) - 1)) + 0 * (m x : ℝ) = _
      ring
    refine (congrArg (fun r : ℝ => (r : ℂ) * cf f m - cf (M.hop f) m) h2).trans ?_
    show ((U / 2 * (lsq m : ℝ) + U / 2 * ((N : ℝ) - Fintype.card Λ) : ℝ) : ℂ) * cf f m - cf (M.hop f) m = _
    rw [eD]; push_cast; ring

/-- The data of the ansatz `e^v`. -/
structure Ans (M : BH Λ) (U : ℝ) (κ : NNReal) (v : Alg Λ) : Prop where
  hd : ∀ x, tN M x x = 0
  ho : ∀ x, ∑ y, tN M x y ≤ κ
  hi : ∀ y, ∑ x, tN M x y ≤ κ
  hv : v 1 = 0
  hF : Alg.dg (eD U) v = F (tN M) v - (F (tN M) v 1) • (1 : Alg Λ)
  hneu : Neu (Fintype.card Λ) v
  hbd : Bd (1 / 5 : NNReal) (fun m => ‖v m‖ₑ)

theorem ansatz (hU : 78 * (κ : ℝ) ≤ U) (hU0 : 0 < U) : ∃ v, Ans M U κ v := by
  let g : NNReal := ⟨2 / U, by positivity⟩
  have hd : ∀ x, tN M x x = 0 := fun x => NNReal.coe_injective (hM.diag x)
  have ho : ∀ x, ∑ y, tN M x y ≤ κ := fun x => by
    rw [← NNReal.coe_le_coe]; push_cast; exact hM.out x
  have hi : ∀ y, ∑ x, tN M x y ≤ κ := fun y => by
    rw [← NNReal.coe_le_coe]; push_cast
    calc ∑ x, M.t x y = ∑ x, M.t y x := sum_congr rfl fun x _ => M.t_symm x y
      _ ≤ κ := hM.out y
  have H : Small (tN M) g κ := ⟨hd, ho, hi, by
    rw [← NNReal.coe_le_coe]; push_cast
    show 39 * (2 / U * (κ : ℝ)) ≤ 1
    rw [show 39 * (2 / U * (κ : ℝ)) = 78 * κ / U by ring, div_le_one hU0]; exact hU⟩
  obtain ⟨v, hv, hG, hneu, hbd⟩ := exists_v H
  refine ⟨v, hd, ho, hi, hv, ?_, hneu, hbd⟩
  funext m
  show eD U m * v m = F (tN M) v m - F (tN M) v 1 * dl m
  by_cases hm : m = 1
  · subst hm; rw [dl, if_pos rfl, hv]; ring
  · obtain ⟨z, hz⟩ := Function.ne_iff.mp hm
    have h1 : ((lsq m : ℕ) : ℂ) ≠ 0 := by
      have := one_le_lsq hz; exact_mod_cast (by omega : lsq m ≠ 0)
    have h2 : (((g * (lsq m : NNReal)⁻¹ : NNReal) : ℝ) : ℂ) * F (tN M) v m = v m := congrFun hG m
    have h3 : (U : ℂ) ≠ 0 := by exact_mod_cast hU0.ne'
    have h4 : (((g * (lsq m : NNReal)⁻¹ : NNReal) : ℝ) : ℂ) = 2 / U * ((lsq m : ℕ) : ℂ)⁻¹ := by
      have hg : (g : ℝ) = 2 / U := rfl
      rw [NNReal.coe_mul, Complex.ofReal_mul, hg]; simp
    rw [dl, if_neg hm, ← h2, h4, eD]; push_cast; field_simp; ring
/-- `e^v` is an eigenstate with one particle per site; so `E_{|Λ|} ≤ -Re c`, `c = F(v)(1)`. -/
theorem energy [Nonempty Λ] {v : Alg Λ} (A : Ans M U κ v) : M.E (Fintype.card Λ) ≤ -(F (tN M) v 1).re := by
  obtain ⟨hd, ho, hi, hv, hF, hneu, hbd⟩ := A
  set V := Fintype.card Λ with hV
  set c := F (tN M) v 1 with hc
  have nilv : IsNilpotent v := ⟨_, Alg.nil hv⟩
  have hWneu := hneu.exp hv
  let Sg := (finite_total (ι := Λ) V).toFinset
  let ψ : Fock Λ := ∑ k ∈ Sg, (IsNilpotent.exp v (k : Λ → ℕ)) • mon k
  have h1 : cf ψ = IsNilpotent.exp v := by
    funext m
    show co _ (∑ k ∈ Sg, _) = _
    rw [map_sum]
    simp only [map_smul, co_mon, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq']
    split_ifs with h
    · rfl
    · by_contra h2
      exact h ((finite_total (ι := Λ) V).mem_toFinset.mpr (by simpa using hWneu m (Ne.symm h2)))
  have h2 : ψ ∈ particles Λ V := Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ fun m hm => by
    rw [co_mon, if_neg]; rintro rfl; exact hm ((finite_total (ι := Λ) V).mem_toFinset.mp hk)
  have h3 : ψ ≠ 0 := by
    intro h
    have h4 : IsNilpotent.exp v = 0 := by rw [← h1, h]; funext m; exact map_zero _
    have h5 := IsNilpotent.exp_mul_exp_neg_self nilv
    rw [h4, zero_mul] at h5
    have h6 : (0 : ℂ) = dl (Λ := Λ) 1 := congrFun h5 1
    rw [dl, if_pos rfl] at h6; exact zero_ne_one h6
  have h4 : M.H ψ = (-c) • ψ := by
    apply cf_inj
    rw [cf_H hM h2, cf_smul, h1, ← hV, sub_self, mul_zero, Complex.ofReal_zero, zero_smul, add_zero]
    have h5 := conj_H hd hv hF 1
    have h6 : Alg.dg (eD U) (1 : Alg Λ) = 0 := by
      funext m; show eD U m * dl m = 0
      by_cases hm : m = 1
      · subst hm; simp [eD, lsq, sq]
      · rw [dl, if_neg hm, mul_zero]
    have h7 : Rm (tN M) v 1 = 0 := by simp only [Rm, mul_one, sub_self, smul_zero, sum_const_zero]
    rw [mul_one, h6, h7] at h5
    rw [h5, ← hc, zero_sub, sub_zero, ← neg_smul, Alg.mul_smul', mul_one]
  have h5 := M.E_le V ψ h2
  have h6 : en M.H ψ = -c.re * ‖ψ‖ ^ 2 := by
    rw [en, h4, inner_smul_right, inner_self_eq_norm_sq_to_K]
    have : ((‖ψ‖ : ℂ)) ^ 2 = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    erw [this]; rw [Complex.re_mul_ofReal, Complex.neg_re]
  rw [h6] at h5
  exact le_of_mul_le_mul_right h5 (by have := norm_pos_iff.mpr h3; positivity)

/-- An eigenstate `f` of `H` with `N` particles, conjugated: `φ = e^{-v} f`. -/
theorem pull {v : Alg Λ} (A : Ans M U κ v) {N : ℕ} {f : Fock Λ} (hf : f ∈ particles Λ N) (hf0 : f ≠ 0) {e : ℝ} (hE : M.H f = (e : ℂ) • f) :
    ∃ φ : Alg Λ, IsNilpotent.exp v * φ = cf f ∧ Neu N φ ∧ φ ≠ 0 ∧ S (fun m => (lsq m : ℝ≥0∞) * ‖φ m‖ₑ) ≠ ∞ ∧
      Alg.dg (eD U) (IsNilpotent.exp v * φ) - Hop (tN M) (IsNilpotent.exp v * φ)
        = ((e - U / 2 * ((N : ℝ) - Fintype.card Λ) : ℝ) : ℂ) • (IsNilpotent.exp v * φ) := by
  obtain ⟨hd, ho, hi, hv, hF, hneu, hbd⟩ := A
  set V := Fintype.card Λ with hV
  have nilv : IsNilpotent v := ⟨_, Alg.nil hv⟩
  set φ : Alg Λ := IsNilpotent.exp (-v) * cf f with hφ
  have hback : IsNilpotent.exp v * φ = cf f := by rw [hφ, ← mul_assoc, IsNilpotent.exp_mul_exp_neg_self nilv, one_mul]
  have hnv : Neu V (IsNilpotent.exp (-v)) := by
    refine Neu.exp ?_ (by show -(v 1) = 0; rw [hv, neg_zero])
    have := hneu.smul (-1); rwa [neg_one_smul] at this
  have hφN : Neu N φ := hnv.mul (cf_neu hf)
  have h0 : φ ≠ 0 := fun h => hf0 (cf_inj (by rw [← hback, h, mul_zero]; funext m; exact (map_zero _).symm))
  have hfin : S (fun m => (lsq m : ℝ≥0∞) * ‖φ m‖ₑ) ≠ ∞ := by
    have hs : ({m : Λ → ℕ | ∑ z, m z = N}).Finite :=
      ((finite_total (ι := Λ) N).image (fun k : Λ →₀ ℕ => (k : Λ → ℕ))).subset fun m hm => ⟨Finsupp.equivFunOnFinite.symm m, by simpa using hm, rfl⟩
    rw [S, tsum_eq_sum (s := hs.toFinset) fun m hm => by
      have : φ m = 0 := by by_contra h; exact hm (hs.mem_toFinset.mpr (hφN m h))
      rw [this]; simp]
    exact ENNReal.sum_ne_top.mpr fun m _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp)
  refine ⟨φ, hback, hφN, h0, hfin, ?_⟩
  rw [hback]
  have h1 := cf_H hM hf
  rw [hE, cf_smul] at h1
  push_cast at h1 ⊢
  rw [sub_smul, h1, ← hV]; push_cast; abel

/-- **The charge gap on a finite connected graph** with hopping sums at most `κ` (degree at most `κ` for amplitude 1): if `U ≥ 78 κ`, then for every
particle number `N` different from the number of sites, `E_N ≥ E_{|Λ|} + (U/2)(N - |Λ|) + U/2 - 14.112 κ`. -/
theorem gap [Nonempty Λ] (hU : 78 * (κ : ℝ) ≤ U) (hU0 : 0 < U) {N : ℕ} (hN : N ≠ Fintype.card Λ) :
    M.E (Fintype.card Λ) + U / 2 * ((N : ℝ) - Fintype.card Λ) + (U / 2 - 14112 / 1000 * κ) ≤ M.E N := by
  set V := Fintype.card Λ with hV
  obtain ⟨v, A⟩ := ansatz hM hU hU0
  have hEV := energy hM A
  obtain ⟨f, hf, hf0, hE⟩ := (M.E_least N).1
  obtain ⟨φ, -, hφN, h0, hfin, hE2⟩ := pull hM A hf hf0 hE
  have hvac : φ 1 = 0 := by
    by_contra h; have := hφN 1 h; simp at this; exact hN (this.symm.trans hV.symm)
  have hU2 : 14112 / 1000 * (κ : ℝ) ≤ U / 2 := by have h : (0 : ℝ) ≤ κ := κ.2; linarith
  have key := gap_alg A.hd A.ho A.hi hU2 A.hv A.hF A.hbd h0 hvac hfin hE2
  rw [Complex.add_re, Complex.ofReal_re] at key
  linarith
end Model
end BoseHubbard.Mott
