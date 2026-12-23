/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VZero.Average
import VZero.Defs

/-! The four-body vectors `v_(d,n-d)` in the basis adapted to the exchange of `k` and `l`: `3^n v_(d,n-d) = ∑_j V_n(d)_j y_j` with
`y_j = P0(Q)P0(R) c(Z)^(2j) c(U)^(n-2j) Φ`, `U = 2R+Q`, `Z = Q-R`; odd powers of `c(Z)` vanish.  The contact of `k, l` is `y_0`. -/

namespace VZero
open Finset Matrix Cert
open scoped ComplexConjugate InnerProductSpace
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem norm_deg {v : ι → ℝ} (hv : v ⬝ᵥ v ≠ 0) {N : ℕ} {f : Fock ι} (hf : Deg N f) :
    ‖f‖ ^ 2 = ∑ k ∈ range N, (1 / (v ⬝ᵥ v)) ^ k / k.factorial * ‖P0 v ((cV v ^ k) f)‖ ^ 2 := by
  obtain ⟨n₀, h⟩ := norm_form hv f
  rw [h (max n₀ N) (le_max_left _ _)]
  symm
  refine sum_subset (fun x hx => mem_range.2 (lt_of_lt_of_le (mem_range.1 hx) (le_max_right _ _))) fun k _ hk => ?_
  rw [hf.eq_zero (not_lt.1 fun h => hk (mem_range.2 h)), map_zero, norm_zero]; simp

theorem Sc_adj (v : ι → ℝ) (q : ℝ) (f g : Fock ι) : ⟪Sc v q f, g⟫_ℂ = ⟪f, Sc v q g⟫_ℂ := by rw [Sc, Sb_adj, scM_symm]

/-- Integer combination of vectors. -/
noncomputable def vdot {E : Type*} [AddCommGroup E] [Module ℂ E] : List ℤ → (ℕ → E) → E
  | [], _ => 0
  | a :: L, y => (a : ℂ) • y 0 + vdot L (fun j => y (j + 1))

/-! ### Products of two commuting operators as lists of coefficients -/
/-- `∑_j L_j Z^j A^(n-j)`. -/
noncomputable def Hh (A Z : Module.End ℂ (Fock ι)) : ℕ → List ℤ → Module.End ℂ (Fock ι)
  | _, [] => 0
  | n, a :: L => (a : ℂ) • A ^ n + Z * Hh A Z (n - 1) L

omit [Fintype ι] [DecidableEq ι] in
theorem Hh_stp {A Z : Module.End ℂ (Fock ι)} (hc : Z * A = A * Z) (u : ℤ) (L : List ℤ) : ∀ (c : ℤ) (n : ℕ), L.length ≤ n + 1 →
    Hh A Z (n + 1) (stp u 1 c L) = ((u * c : ℤ) : ℂ) • A ^ (n + 1) + (A + (u : ℂ) • Z) * Hh A Z n L := by
  induction L with
  | nil => intro c n _; simp [stp, Hh]
  | cons a L ih =>
    intro c n hn
    cases n with
    | zero =>
      have : L = [] := List.length_eq_zero_iff.1 (by simp only [List.length_cons] at hn; omega)
      subst this
      simp only [stp, Hh, mul_zero, add_zero, Nat.sub_self, pow_zero, zero_add, pow_one, mul_smul_comm, mul_one, smul_add]
      push_cast; module
    | succ m =>
      have e1 : Z * (A * Hh A Z m L) = A * (Z * Hh A Z m L) := by rw [← mul_assoc, hc, mul_assoc]
      have e2 : A * A ^ (m + 1) = A ^ (m + 1 + 1) := (pow_succ' _ _).symm
      rw [stp, Hh, Hh, Nat.add_sub_cancel, Nat.add_sub_cancel, ih a m (by simp only [List.length_cons] at hn; omega)]
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, e1, e2]
      push_cast; module

theorem length_stp (u w : ℤ) (L : List ℤ) : ∀ c, (stp u w c L).length = L.length + 1 := by
  induction L with
  | nil => intro c; rfl
  | cons a L ih => intro c; rw [stp, List.length_cons, ih, List.length_cons]
theorem length_rowQ (e : ℕ) : (rowQ e).length = e + 1 := by
  induction e with
  | zero => rfl
  | succ e ih => rw [rowQ, length_stp, ih]
theorem length_rowV (e d : ℕ) : (rowV e d).length = d + e + 1 := by
  induction d with
  | zero => rw [rowV, length_rowQ]; omega
  | succ d ih => rw [rowV, length_stp, ih]; omega

omit [Fintype ι] [DecidableEq ι] in
theorem Hh_row {A Z : Module.End ℂ (Fock ι)} (hc : Z * A = A * Z) (e d : ℕ) :
    Hh A Z (d + e) (rowV e d) = (A + ((-1 : ℤ) : ℂ) • Z) ^ d * (A + ((2 : ℤ) : ℂ) • Z) ^ e := by
  induction d with
  | zero =>
    rw [pow_zero, one_mul, rowV, zero_add]
    induction e with
    | zero => simp [rowQ, Hh]
    | succ e ih => rw [rowQ, Hh_stp hc 2 _ 0 e (by rw [length_rowQ]), ih, pow_succ' (A + _)]; simp
  | succ d ih =>
    rw [rowV, show d + 1 + e = d + e + 1 by omega, Hh_stp hc (-1) _ 0 (d + e) (by rw [length_rowV]), ih, pow_succ' (A + _), mul_assoc]; simp

omit [Fintype ι] [DecidableEq ι] in
/-- If the odd powers of `Z` do not contribute, only the even places of the list matter. -/
theorem Hh_even {A Z T : Module.End ℂ (Fock ι)} {g : Fock ι} (hodd : ∀ m n, T ((Z ^ (2 * m + 1) * A ^ n) g) = 0) :
    ∀ (L : List ℤ) (n m : ℕ), T ((Z ^ (2 * m) * Hh A Z n L) g) = vdot (evn L) (fun j => T ((Z ^ (2 * (m + j)) * A ^ (n - 2 * j)) g))
  | [], n, m => by simp [Hh, evn, vdot]
  | [a], n, m => by
    simp only [Hh, evn, vdot, mul_zero, add_zero, Nat.sub_zero, mul_smul_comm, LinearMap.smul_apply, map_smul]
  | a :: b :: L, n, m => by
    have ih := Hh_even hodd L (n - 1 - 1) (m + 1)
    have e1 : Z ^ (2 * m) * Hh A Z n (a :: b :: L) = (a : ℂ) • (Z ^ (2 * m) * A ^ n) + (b : ℂ) • (Z ^ (2 * m + 1) * A ^ (n - 1))
        + Z ^ (2 * (m + 1)) * Hh A Z (n - 1 - 1) L := by
      rw [Hh, Hh, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, pow_succ Z (2 * m + 1), pow_succ Z (2 * m)]
      simp only [mul_add, mul_smul_comm, mul_assoc, add_assoc]
    rw [e1, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, ih, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul,
      hodd, smul_zero, add_zero, evn, vdot]
    have e2 : (fun j => T ((Z ^ (2 * (m + 1 + j)) * A ^ (n - 1 - 1 - 2 * j)) g))
        = fun j => T ((Z ^ (2 * (m + (j + 1))) * A ^ (n - 2 * (j + 1))) g) := by
      funext j
      rw [show 2 * (m + 1 + j) = 2 * (m + (j + 1)) by omega, show n - 1 - 1 - 2 * j = n - 2 * (j + 1) by omega]
    rw [e2]; simp only [Nat.add_zero, Nat.mul_zero, Nat.sub_zero]

/-! ### The adapted basis -/
/-- The symmetric direction `2R + Q`. -/
def Uv (i j k l : ι) : ι → ℝ := (2 : ℝ) • Rv i j k + Qv i j k l
/-- The antisymmetric direction `Q - R = 3 (e_k - e_l)`. -/
def Zv (i j k l : ι) : ι → ℝ := (-1 : ℝ) • Rv i j k + Qv i j k l
/-- All relative coordinates of `i, j, k, l` set to zero. -/
noncomputable def PP (i j k l : ι) : Module.End ℂ (Fock ι) := P0 (Qv i j k l) * P0 (Rv i j k)
/-- `y_m` at total degree `n`. -/
noncomputable def yy (i j : ι) (Φ : Fock ι) (k l : ι) (n m : ℕ) : Fock ι :=
  PP i j k l ((cV (Zv i j k l) ^ (2 * m) * cV (Uv i j k l) ^ (n - 2 * m)) Φ)

namespace Dist4
variable {i j k l : ι} (h : Dist4 i j k l)
include h

theorem QR : Qv i j k l ⬝ᵥ Rv i j k = 0 := by rw [dotProduct_comm]; exact h.dots.2.2.1

theorem PP_refl (f : Fock ι) : PP i j k l (Sc (Ev k l) (-1) f) = PP i j k l f := by
  refine ext_inner_right ℂ fun g => ?_
  have hw : cV (Ev k l) (P0 (Rv i j k) (P0 (Qv i j k l) g)) = 0 := by
    rw [Ev_l i j k l, cV_add, cV_smul, cV_smul, cV_P0 h.R0, cV_P0_orth h.R0 h.dots.2.2.1, cV_P0 h.Q0, map_zero, smul_zero, smul_zero, add_zero]
  rw [PP, Module.End.mul_apply, Module.End.mul_apply, P0_adj, P0_adj, Sc_adj, Sc_ker h.E0 hw, ← P0_adj, ← P0_adj]

theorem refl_U : scM (Ev k l) (-1) *ᵥ Uv i j k l = Uv i j k l := by
  rw [Uv, mulVec_add, mulVec_smul, h.refl_R, h.refl_Q, Rv_l i j k l, Qv_l i j k l]
  ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem refl_Z : scM (Ev k l) (-1) *ᵥ Zv i j k l = (-1 : ℝ) • Zv i j k l := by
  rw [Zv, mulVec_add, mulVec_smul, h.refl_R, h.refl_Q, Rv_l i j k l, Qv_l i j k l]
  ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem PP_odd {Φ : Fock ι} (hs : Sc (Ev k l) (-1) Φ = Φ) (m n : ℕ) :
    PP i j k l ((cV (Zv i j k l) ^ (2 * m + 1) * cV (Uv i j k l) ^ n) Φ) = 0 := by
  have e : cV ((-1 : ℝ) • Zv i j k l) = -(cV (Zv i j k l)) := LinearMap.ext fun f => by rw [cV_smul]; push_cast; simp
  have a : Sc (Ev k l) (-1) ((cV (Zv i j k l) ^ (2 * m + 1) * cV (Uv i j k l) ^ n) Φ)
      = -((cV (Zv i j k l) ^ (2 * m + 1) * cV (Uv i j k l) ^ n) Φ) := by
    rw [Module.End.mul_apply, refl_cV_pow h.E0, refl_cV_pow h.E0, h.refl_U, h.refl_Z, hs, e, Odd.neg_pow ⟨m, rfl⟩, LinearMap.neg_apply]
  have b := h.PP_refl ((cV (Zv i j k l) ^ (2 * m + 1) * cV (Uv i j k l) ^ n) Φ)
  rw [a, map_neg] at b
  have c : (2 : ℂ) • PP i j k l ((cV (Zv i j k l) ^ (2 * m + 1) * cV (Uv i j k l) ^ n) Φ) = 0 := by
    rw [two_smul]; nth_rewrite 1 [← b]; exact neg_add_cancel _
  exact (smul_eq_zero.1 c).resolve_left two_ne_zero

/-- **The four-body vectors in the adapted basis.** -/
theorem vv_y {Φ : Fock ι} (hs : Sc (Ev k l) (-1) Φ = Φ) {n d : ℕ} (hd : d ≤ n) :
    (3 : ℂ) ^ n • vv i j Φ k l d (n - d) = vdot (Vr n d) (yy i j Φ k l n) := by
  have c1 : cV (Zv i j k l) * cV (Uv i j k l) = cV (Uv i j k l) * cV (Zv i j k l) := LinearMap.ext fun f => cV_comm _ _ f
  have r1 : cV (Uv i j k l) + ((-1 : ℤ) : ℂ) • cV (Zv i j k l) = (3 : ℂ) • cV (Rv i j k) := LinearMap.ext fun f => by
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, Uv, Zv, cV_add, cV_add, cV_smul, cV_smul]; push_cast; module
  have r2 : cV (Uv i j k l) + ((2 : ℤ) : ℂ) • cV (Zv i j k l) = (3 : ℂ) • cV (Qv i j k l) := LinearMap.ext fun f => by
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, Uv, Zv, cV_add, cV_add, cV_smul, cV_smul]; push_cast; module
  have a := Hh_row c1 (n - d) d
  rw [r1, r2, smul_pow, smul_pow, smul_mul_smul_comm, ← pow_add, show d + (n - d) = n by omega] at a
  have b := Hh_even (T := PP i j k l) (g := Φ) (fun m n => h.PP_odd hs m n) (rowV (n - d) d) n 0
  rw [a, Nat.mul_zero, pow_zero, one_mul, LinearMap.smul_apply, map_smul, Module.End.mul_apply, cV_pow_comm] at b
  simp only [zero_add] at b
  have e : vv i j Φ k l d (n - d) = PP i j k l ((cV (Qv i j k l) ^ (n - d)) ((cV (Rv i j k) ^ d) Φ)) := by
    rw [vv, mm, ← ev_zero (Rv i j k), cV_pow_ev h.R0 h.dots.2.2.1, ev_zero]; rfl
  rw [e, b]; rfl

/-- **The contact of `k` and `l`.** -/
theorem contact {Φ : Fock ι} {N : ℕ} (hN : Deg N Φ) :
    ‖Pr k l Φ‖ ^ 2 = ∑ n ∈ range N, 1 / (n.factorial * 36 ^ n) * ‖yy i j Φ k l n 0‖ ^ 2 := by
  obtain ⟨d1, d2, d3, -⟩ := h.dots
  have u2 : Uv i j k l ⬝ᵥ Uv i j k l = 36 := by
    simp only [Uv, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, d1, d2, d3, h.QR]; norm_num
  have ue : Uv i j k l ⬝ᵥ Ev k l = 0 := by
    rw [Ev_l i j k l]
    simp only [Uv, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, d1, d2, d3, h.QR]; norm_num
  have eu : Ev k l ⬝ᵥ Uv i j k l = 0 := by rw [dotProduct_comm]; exact ue
  have u0 : Uv i j k l ⬝ᵥ Uv i j k l ≠ 0 := by rw [u2]; norm_num
  have p : ∀ f : Fock ι, P0 (Uv i j k l) (P0 (Ev k l) f) = PP i j k l f := fun f => by
    rw [PP, Module.End.mul_apply, ← ev_zero, ← ev_zero, ← ev_zero, ← ev_zero, ev_ev ue, ev_ev h.QR]
    have e : Kk (Uv i j k l) + Kk (Ev k l) = Kk (Qv i j k l) + Kk (Rv i j k) := by
      ext x z
      simp only [Matrix.add_apply, Kk_apply, u2, Ev_sq h.kl, d1, d2]
      rw [Ev_l i j k l]; simp only [Uv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]; congr 2; funext x; simp
  have hd : Deg N (P0 (Ev k l) Φ) := hN.P0 _
  rw [Pr_P0 h.kl, norm_deg u0 hd, u2]
  refine sum_congr rfl fun n _ => ?_
  have e2 : P0 (Uv i j k l) ((cV (Uv i j k l) ^ n) (P0 (Ev k l) Φ)) = yy i j Φ k l n 0 := by
    rw [← ev_zero (Ev k l), cV_pow_ev h.E0 eu, ev_zero, p, yy]; simp
  rw [e2, one_div_pow, div_div, mul_comm ((36 : ℝ) ^ n)]

omit h in
theorem yy_zero {Φ : Fock ι} {N : ℕ} (hN : Deg N Φ) {n m : ℕ} (hm : N ≤ 2 * m) : yy i j Φ k l n m = 0 := by
  have hd : Deg N ((cV (Uv i j k l) ^ (n - 2 * m)) Φ) := Deg.pow _ _ (hN.mono (Nat.le_add_right _ _))
  rw [yy, Module.End.mul_apply, hd.eq_zero hm, map_zero]
end Dist4
end
end VZero
