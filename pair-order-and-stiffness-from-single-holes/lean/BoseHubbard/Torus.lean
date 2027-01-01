/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.SecondOrder
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Momentum modes on the torus

Double commutators of the Hamiltonian with one-particle operators; symmetries of the lattice leave the ground state unchanged; the torus `(ℤ/L)^d`
with the unit vectors `e_j` (`ev j`), the characters `e^{ip·x}` (`chr p x`), the modes `a_p = L^{-d/2} ∑_x e^{-ip·x} a_x` (`ak p`) and
`ε_p = 2 ∑_j (1 - cos p_j)` (`eps p`). A momentum is given by its index in `(ℤ/L)^d`.
-/

namespace BoseHubbard
open Finset Sum
open scoped ComplexConjugate InnerProductSpace

section Comm
variable {A : Type*} [Ring A] [Algebra ℂ A]
/-- The commutator `XY - YX`, as a bilinear map. -/
noncomputable def cmt : A →ₗ[ℂ] A →ₗ[ℂ] A := LinearMap.mul ℂ A - (LinearMap.mul ℂ A).flip
theorem cmt_eq (X Y : A) : cmt X Y = X * Y - Y * X := rfl
theorem cmt_mul_left (X Y Z : A) : cmt (X * Y) Z = X * cmt Y Z + cmt X Z * Y := by simp only [cmt_eq]; noncomm_ring
theorem cmt_mul_right (X Y Z : A) : cmt X (Y * Z) = cmt X Y * Z + Y * cmt X Z := by simp only [cmt_eq]; noncomm_ring
end Comm

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

theorem cmt_cd (x y : Λ) : cmt (cF x : Module.End ℂ (Fock Λ)) (dF y) = if x = y then 1 else 0 := by
  rw [cmt_eq, fock_ccr.cd]; abel
theorem cmt_cc (x y : Λ) : cmt (cF x : Module.End ℂ (Fock Λ)) (cF y) = 0 := by rw [cmt_eq, fock_ccr.cc, sub_self]
theorem cmt_dd (x y : Λ) : cmt (dF x : Module.End ℂ (Fock Λ)) (dF y) = 0 := by rw [cmt_eq, fock_ccr.dd, sub_self]

/-- `a(w) = ∑ conj(w_x) a_x` and `a(w)^* = ∑ w_x a_x^*`. -/
noncomputable def am (w : Λ → ℂ) : Module.End ℂ (Fock Λ) := ∑ x, conj (w x) • cF x
noncomputable def ap (w : Λ → ℂ) : Module.End ℂ (Fock Λ) := ∑ x, w x • dF x

theorem ap_adj (w : Λ → ℂ) (f g : Fock Λ) : ⟪ap w f, g⟫_ℂ = ⟪f, am w g⟫_ℂ := by
  simp only [ap, am, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right, adj_d]
theorem am_adj (w : Λ → ℂ) (f g : Fock Λ) : ⟪am w f, g⟫_ℂ = ⟪f, ap w g⟫_ℂ := by
  rw [← inner_conj_symm, ← ap_adj, inner_conj_symm]

theorem cmt_am_d (w : Λ → ℂ) (y : Λ) : cmt (am w) (dF y) = conj (w y) • (1 : Module.End ℂ (Fock Λ)) := by
  simp only [am, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, cmt_cd, smul_ite, smul_zero, sum_ite_eq', mem_univ, if_true]
theorem cmt_am_c (w : Λ → ℂ) (y : Λ) : cmt (am w) (cF y : Module.End ℂ (Fock Λ)) = 0 := by
  simp only [am, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, cmt_cc, smul_zero, sum_const_zero]
theorem cmt_am_ap (w v : Λ → ℂ) : cmt (am w) (ap v) = (∑ x, v x * conj (w x)) • (1 : Module.End ℂ (Fock Λ)) := by
  simp only [ap, map_sum, map_smul, cmt_am_d, smul_smul, sum_smul]

variable (M : BH Λ)

theorem BH.cmt_H_d (y : Λ) : cmt M.H (dF y) = -(∑ x, (M.t x y : ℂ) • dF x) + (M.u y : ℂ) • (dF y * dF y * cF y) + (M.w y : ℂ) • dF y := by
  have h1 : ∀ x z, cmt (dF x * cF z : Module.End ℂ (Fock Λ)) (dF y) = if z = y then dF x else 0 := fun x z => by
    rw [cmt_mul_left, cmt_cd, cmt_dd]; split_ifs <;> simp
  have h2 : ∀ x, cmt (dF x * dF x * cF x * cF x : Module.End ℂ (Fock Λ)) (dF y) = if x = y then (2 : ℂ) • (dF y * dF y * cF y) else 0 := fun x => by
    rw [cmt_mul_left, cmt_mul_left, cmt_mul_left, cmt_cd, cmt_dd]
    split_ifs with h
    · subst h; simp [two_smul]
    · simp
  simp only [BH.H, Ham, map_add, map_neg, map_sum, map_smul, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, h1, h2, smul_ite, smul_zero, sum_ite_eq', mem_univ, if_true, smul_smul]
  congr 3
  push_cast; ring

/-- The double commutator `[a(w), [H, a(w)^*]]`. -/
theorem BH.double_comm (w : Λ → ℂ) : cmt (am w) (cmt M.H (ap w))
    = (-(∑ x, ∑ y, (M.t x y : ℂ) * (conj (w x) * w y)) + ∑ y, (M.w y : ℂ) * (conj (w y) * w y)) • (1 : Module.End ℂ (Fock Λ))
      + ∑ y, (2 * (M.u y : ℂ) * (conj (w y) * w y)) • (dF y * cF y) := by
  have h1 : ∀ y, cmt (am w) (dF y * dF y * cF y : Module.End ℂ (Fock Λ)) = (2 * conj (w y)) • (dF y * cF y) := fun y => by
    rw [cmt_mul_right, cmt_mul_right, cmt_am_d, cmt_am_c]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_zero, add_zero, add_mul]
    module
  have h2 : ∀ y, w y • cmt (am w) (cmt M.H (dF y)) = (-(∑ x, (M.t x y : ℂ) * (conj (w x) * w y)) + (M.w y : ℂ) * (conj (w y) * w y))
      • (1 : Module.End ℂ (Fock Λ)) + (2 * (M.u y : ℂ) * (conj (w y) * w y)) • (dF y * cF y) := fun y => by
    rw [M.cmt_H_d]
    simp only [map_add, map_neg, map_sum, map_smul, h1, cmt_am_d]
    have : ∑ x, (M.t x y : ℂ) • conj (w x) • (1 : Module.End ℂ (Fock Λ)) = (∑ x, (M.t x y : ℂ) * conj (w x)) • 1 := by
      rw [sum_smul]; exact sum_congr rfl fun x _ => smul_smul _ _ _
    rw [this, show ∑ x, (M.t x y : ℂ) * (conj (w x) * w y) = (∑ x, (M.t x y : ℂ) * conj (w x)) * w y by
      rw [sum_mul]; exact sum_congr rfl fun x _ => by ring]
    module
  rw [show cmt (am w) (cmt M.H (ap w)) = ∑ y, w y • cmt (am w) (cmt M.H (dF y)) by simp only [ap, map_sum, map_smul]]
  simp only [h2, sum_add_distrib, ← sum_smul]
  congr 2
  rw [sum_neg_distrib, sum_comm]

/-- The sum of the two excitation energies is the expectation of the double commutator. -/
theorem BH.sum_rule {e : ℝ} {f : Fock Λ} (hE : M.H f = (e : ℂ) • f) (w : Λ → ℂ) :
    (en M.H (ap w f) - e * ‖ap w f‖ ^ 2) + (en M.H (am w f) - e * ‖am w f‖ ^ 2) = (⟪f, cmt (am w) (cmt M.H (ap w)) f⟫_ℂ).re := by
  have hs : ∀ f g, ⟪M.H f, g⟫_ℂ = ⟪f, M.H g⟫_ℂ := Ham_sym M.t_symm adj_d adj_c
  have h1 : ⟪f, cmt (am w) (cmt M.H (ap w)) f⟫_ℂ = (⟪ap w f, M.H (ap w f)⟫_ℂ - e * ⟪ap w f, ap w f⟫_ℂ)
      + (⟪am w f, M.H (am w f)⟫_ℂ - e * ⟪am w f, am w f⟫_ℂ) := by
    simp only [cmt_eq, LinearMap.sub_apply, Module.End.mul_apply, map_sub, hE, map_smul, inner_sub_right, inner_smul_right,
      ap_adj, am_adj]
    rw [← hs f (ap w (am w f)), hE, inner_smul_left, Complex.conj_ofReal]; ring
  have h2 : ∀ g : Fock Λ, (⟪g, g⟫_ℂ).re = ‖g‖ ^ 2 := fun g => by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h1, Complex.add_re, Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, h2, h2, en, en]

/-! ### Symmetries -/

/-- A permutation of the sites that preserves the model. -/
structure BH.Sym (π : Equiv.Perm Λ) : Prop where
  t : ∀ x y, M.t (π x) (π y) = M.t x y
  u : ∀ x, M.u (π x) = M.u x
  w : ∀ x, M.w (π x) = M.w x

/-- Relabelling of the sites. -/
noncomputable def rel (π : Equiv.Perm Λ) : Fock Λ →ₗ[ℂ] Fock Λ :=
  (MvPolynomial.rename π : MvPolynomial Λ ℂ →ₐ[ℂ] MvPolynomial Λ ℂ).toLinearMap

omit [Fintype Λ] [DecidableEq Λ] in
theorem rel_d (π : Equiv.Perm Λ) (x : Λ) (f : Fock Λ) : rel π (dF x f) = dF (π x) (rel π f) := by
  show MvPolynomial.rename π (MvPolynomial.X x * (show MvPolynomial Λ ℂ from f)) = _
  rw [map_mul, MvPolynomial.rename_X]; rfl
omit [Fintype Λ] [DecidableEq Λ] in
theorem rel_vac (π : Equiv.Perm Λ) : rel π vac = vac := MvPolynomial.rename_C _ _
omit [Fintype Λ] in
theorem rel_c (π : Equiv.Perm Λ) (x : Λ) (f : Fock Λ) : rel π (cF x f) = cF (π x) (rel π f) :=
  int_c (c' := cF ∘ π) (d' := dF ∘ π) (rel_d π) (fun i => by rw [rel_vac]; exact cF_vac _)
    (fun i j => by simp only [Function.comp, fock_ccr.cd, π.injective.eq_iff]) x f
theorem rel_inner (π : Equiv.Perm Λ) (f g : Fock Λ) : ⟪rel π f, rel π g⟫_ℂ = ⟪f, g⟫_ℂ := by
  rw [iso2 (c' := cF ∘ π) (d' := dF ∘ π) (rel_d π) (rel_d π) (rel_c π) (fun i => adj_d _)
    (fun i => by rw [rel_vac]; exact cF_vac _), rel_vac, inner_vac, one_mul]

theorem BH.rel_H {π : Equiv.Perm Λ} (h : M.Sym π) (f : Fock Λ) : rel π (M.H f) = M.H (rel π f) := by
  have h1 : ∑ x, ∑ y, (M.t x y : ℂ) • (dF (π x) * cF (π y) : Module.End ℂ (Fock Λ)) = ∑ x, ∑ y, (M.t x y : ℂ) • (dF x * cF y) := by
    rw [← Equiv.sum_comp π (fun x => ∑ y, (M.t x y : ℂ) • (dF x * cF y : Module.End ℂ (Fock Λ)))]
    refine sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp π (fun y => (M.t (π x) y : ℂ) • (dF (π x) * cF y : Module.End ℂ (Fock Λ)))]
    exact sum_congr rfl fun y _ => by rw [h.t]
  have h2 : ∑ x, ((M.u x / 2 : ℝ) : ℂ) • (dF (π x) * dF (π x) * cF (π x) * cF (π x) : Module.End ℂ (Fock Λ))
      = ∑ x, ((M.u x / 2 : ℝ) : ℂ) • (dF x * dF x * cF x * cF x) := by
    rw [← Equiv.sum_comp π (fun x => ((M.u x / 2 : ℝ) : ℂ) • (dF x * dF x * cF x * cF x : Module.End ℂ (Fock Λ)))]
    exact sum_congr rfl fun y _ => by rw [h.u]
  have h3 : ∑ x, (M.w x : ℂ) • (dF (π x) * cF (π x) : Module.End ℂ (Fock Λ)) = ∑ x, (M.w x : ℂ) • (dF x * cF x) := by
    rw [← Equiv.sum_comp π (fun x => (M.w x : ℂ) • (dF x * cF x : Module.End ℂ (Fock Λ)))]
    exact sum_congr rfl fun y _ => by rw [h.w]
  have e : Ham M.t M.u M.w (cF ∘ π) (dF ∘ π) = (Ham M.t M.u M.w cF dF : Module.End ℂ (Fock Λ)) := by
    rw [Ham, Ham]; exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg Neg.neg h1) h2) h3
  have e2 := Ham_int (t := M.t) (u := M.u) (w := M.w) (rel π) (c' := cF ∘ π) (d' := dF ∘ π) (rel_c π) (rel_d π) f
  rw [e] at e2; exact e2

theorem rel_particles (π : Equiv.Perm Λ) {N : ℕ} {f : Fock Λ} (hf : f ∈ particles Λ N) : rel π f ∈ particles Λ N := by
  rw [particles_eq, mem_iff_Num] at hf ⊢
  have h : Num (fun _ => 1) (rel π f) = rel π (Num (fun _ => 1) f) := by
    simp only [Num, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, map_sum, map_smul, rel_d, rel_c]
    exact (Equiv.sum_comp π (fun x => ((1 : ℤ) : ℂ) • dF x (cF x (rel π f)))).symm
  rw [h, hf, map_smul]

/-- Expectation values in the ground state are invariant under the symmetries. -/
theorem BH.sym_inv [Nonempty Λ] {N : ℕ} {ψ : Fock Λ} (hψ : M.GS N ψ) {π : Equiv.Perm Λ} (h : M.Sym π) {X Y X' Y' : Module.End ℂ (Fock Λ)}
    (hX : ∀ f, rel π (X f) = X' (rel π f)) (hY : ∀ f, rel π (Y f) = Y' (rel π f)) : ⟪X' ψ, Y' ψ⟫_ℂ = ⟪X ψ, Y ψ⟫_ℂ := by
  have hn : ‖rel π ψ‖ = 1 := by
    rw [@norm_eq_sqrt_re_inner ℂ, rel_inner, ← @norm_eq_sqrt_re_inner ℂ, hψ.norm]
  obtain ⟨r, hr, hrψ⟩ := M.gs_phase hψ (rel_particles π hψ.mem) hn (by rw [← M.rel_H h, hψ.eig, map_smul])
  have h1 : conj r * r = 1 := by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hr]; norm_num
  rw [← rel_inner π (X ψ) (Y ψ), hX, hY, hrψ, map_smul, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, h1, one_mul]

/-! ### The torus -/
section Torus
variable {d L : ℕ} [NeZero L]

/-- The sites of the torus `(ℤ/L)^d`; also its momenta (in units of `2π/L`). -/
abbrev Tor (d L : ℕ) := Fin d → ZMod L

/-- The unit vectors. -/
def ev (j : Fin d) : Tor d L := Pi.single j 1

/-- The number of bonds from `x` to `y` (0 or 1 for `L ≥ 3`). -/
def tn (x y : Tor d L) : ℕ := ∑ j, ((if y = x + ev j then 1 else 0) + if x = y + ev j then 1 else 0)

theorem bond_sum {R : Type*} [CommRing R] (F : Tor d L → Tor d L → R) :
    ∑ x, ∑ y, (tn x y : R) * F x y = ∑ x, ∑ j, (F x (x + ev j) + F (x + ev j) x) := by
  have h1 : ∀ x y, (tn x y : R) * F x y = ∑ j, (if y = x + ev j then F x y else 0) + ∑ j, if x = y + ev j then F x y else 0 := fun x y => by
    rw [tn, Nat.cast_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> push_cast <;> ring
  simp only [h1, sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [sum_ite_eq', if_pos (mem_univ _)]
  · rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [sum_ite_eq', if_pos (mem_univ _)]

theorem tn_pos (x : Tor d L) (j : Fin d) : 0 < tn x (x + ev j) :=
  sum_pos' (fun _ _ => Nat.zero_le _) ⟨j, mem_univ j, by rw [if_pos rfl]; omega⟩

theorem tn_conn (x y : Tor d L) : Relation.ReflTransGen (fun a b => 0 < (tn a b : ℝ)) x y := by
  have h1 : ∀ (n : ℕ) (x : Tor d L) (j : Fin d), Relation.ReflTransGen (fun a b => 0 < (tn a b : ℝ)) x (x + n • ev j) := by
    intro n
    induction n with
    | zero => intro x j; rw [zero_smul, add_zero]
    | succ n ih =>
      intro x j
      rw [succ_nsmul, ← add_assoc]
      exact (ih x j).tail (by exact_mod_cast tn_pos _ _)
  have h2 : ∀ (z : Tor d L) (s : Finset (Fin d)) (x : Tor d L),
      Relation.ReflTransGen (fun a b => 0 < (tn a b : ℝ)) x (x + ∑ j ∈ s, (z j).val • ev j) := by
    intro z s
    induction s using Finset.induction_on with
    | empty => intro x; rw [sum_empty, add_zero]
    | insert j s hj ih =>
      intro x
      rw [sum_insert hj, ← add_assoc]
      exact (h1 _ x j).trans (ih _)
  have h3 : ∑ j, ((y - x) j).val • (ev j : Tor d L) = y - x := by
    funext i
    rw [Finset.sum_apply, sum_eq_single i]
    · rw [Pi.smul_apply, ev, Pi.single_eq_same, nsmul_one, ZMod.natCast_zmod_val]
    · intro j _ hj; rw [Pi.smul_apply, ev, Pi.single_eq_of_ne (Ne.symm hj), smul_zero]
    · simp
  have h4 := h2 (y - x) univ x
  rwa [h3, add_sub_cancel] at h4

/-- The Bose-Hubbard model on the torus,
`H = -∑_x ∑_j (a_x^* a_{x+e_j} + a_{x+e_j}^* a_x) + (U/2) ∑_x n_x (n_x - 1)` (`torus_hop`). -/
noncomputable def torus (d L : ℕ) [NeZero L] (U : ℝ) (hU : 0 ≤ U) : BH (Tor d L) where
  t x y := (tn x y : ℝ)
  u _ := U
  w _ := 0
  t_symm x y := by rw [tn, tn]; congr 1; exact sum_congr rfl fun j _ => add_comm _ _
  t_nonneg x y := Nat.cast_nonneg _
  u_nonneg _ := hU
  conn := tn_conn

theorem sym_trans {U : ℝ} {hU : 0 ≤ U} (z : Tor d L) : (torus d L U hU).Sym (Equiv.addRight z) where
  t x y := by
    show ((tn (x + z) (y + z) : ℕ) : ℝ) = tn x y
    simp only [tn, add_right_comm x z, add_right_comm y z, add_left_inj]
  u _ := rfl
  w _ := rfl
theorem sym_neg {U : ℝ} {hU : 0 ≤ U} : (torus d L U hU).Sym (Equiv.neg _) where
  t x y := by
    show ((tn (-x) (-y) : ℕ) : ℝ) = tn x y
    have h : ∀ a b c : Tor d L, (-a = -b + c) ↔ (b = a + c) := fun a b c =>
      ⟨fun h => by rw [← neg_neg b, ← sub_eq_zero]; have := sub_eq_zero.mpr h; rw [← this]; abel,
       fun h => by rw [h]; abel⟩
    simp only [tn, h]
    congr 1; exact sum_congr rfl fun j _ => add_comm _ _
  u _ := rfl
  w _ := rfl
/-- A permutation of the axes. -/
def axes (σ : Equiv.Perm (Fin d)) : Equiv.Perm (Tor d L) := ⟨fun x => x ∘ σ, fun x => x ∘ σ.symm, fun x => by
  funext i; simp, fun x => by funext i; simp⟩
omit [NeZero L] in
theorem axes_ev (σ : Equiv.Perm (Fin d)) (j : Fin d) : axes σ (ev j : Tor d L) = ev (σ.symm j) := by
  funext i
  show (Pi.single j 1 : Tor d L) (σ i) = (Pi.single (σ.symm j) 1 : Tor d L) i
  by_cases h : σ i = j
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' => h (by rw [h']; simp)]
theorem sym_axes {U : ℝ} {hU : 0 ≤ U} (σ : Equiv.Perm (Fin d)) : (torus d L U hU).Sym (axes σ) where
  t x y := by
    show ((tn (axes σ x) (axes σ y) : ℕ) : ℝ) = tn x y
    have h : ∀ (a b : Tor d L) j, (axes σ a = axes σ b + ev (σ.symm j)) ↔ (a = b + ev j) := fun a b j => by
      rw [← axes_ev, ← (axes σ).injective.eq_iff (a := a)]; rfl
    rw [tn, tn, ← Equiv.sum_comp σ.symm]
    simp only [h]
  u _ := rfl
  w _ := rfl

/-! ### Momentum modes -/

/-- `e^{ip·x}`, `p` in units of `2π/L`. -/
noncomputable def chr (p x : Tor d L) : ℂ := ZMod.stdAddChar (∑ j, p j * x j)
theorem chr_add (p x y : Tor d L) : chr p (x + y) = chr p x * chr p y := by
  rw [chr, chr, chr, ← AddChar.map_add_eq_mul, ← sum_add_distrib]; simp only [Pi.add_apply, mul_add]
theorem chr_norm (p x : Tor d L) : ‖chr p x‖ = 1 := by rw [chr, ZMod.stdAddChar_apply]; exact Circle.norm_coe _
theorem chr_conj (p x : Tor d L) : conj (chr p x) * chr p x = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, chr_norm]; norm_num
theorem chr_neg (p x : Tor d L) : chr (-p) x = conj (chr p x) := by
  have h : chr (-p) x * chr p x = 1 := by
    rw [chr, chr, ← AddChar.map_add_eq_mul, ← sum_add_distrib, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := L))]
    congr 1; exact sum_eq_zero fun j _ => by rw [Pi.neg_apply]; ring
  exact mul_right_cancel₀ (norm_ne_zero_iff.mp (by rw [chr_norm]; exact one_ne_zero)) (h.trans (chr_conj p x).symm)
theorem chr_neg_right (p x : Tor d L) : chr p (-x) = chr (-p) x := by
  rw [chr, chr]; congr 1; exact sum_congr rfl fun j _ => by rw [Pi.neg_apply, Pi.neg_apply]; ring
theorem chr_zero (x : Tor d L) : chr 0 x = 1 := by
  rw [chr, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := L))]; congr 1; exact sum_eq_zero fun j _ => zero_mul _
theorem chr_ev (p : Tor d L) (j : Fin d) : chr p (ev j) = ZMod.stdAddChar (p j) := by
  rw [chr]; congr 1
  rw [sum_eq_single j]
  · rw [ev, Pi.single_eq_same, mul_one]
  · intro i _ hi; rw [ev, Pi.single_eq_of_ne hi, mul_zero]
  · simp

/-- `ε_p = 2 ∑_j (1 - cos p_j)`. -/
noncomputable def eps (p : Tor d L) : ℝ := 2 * ∑ j, (1 - Real.cos (2 * Real.pi * (p j).val / L))
theorem chr_re (p : Tor d L) (j : Fin d) : (chr p (ev j)).re = Real.cos (2 * Real.pi * (p j).val / L) := by
  have h : (p j) = (((p j).val : ℤ) : ZMod L) := by push_cast; exact (ZMod.natCast_zmod_val _).symm
  rw [chr_ev]
  conv_lhs => rw [h, ZMod.stdAddChar_coe]
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (((p j).val : ℤ) : ℂ) / (L : ℂ)) = ((2 * Real.pi * (p j).val / L : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I_re]
theorem eps_eq (p : Tor d L) : eps p = ∑ j, (2 - 2 * (chr p (ev j)).re) := by
  rw [eps, mul_sum]; exact sum_congr rfl fun j _ => by rw [chr_re]; ring
theorem re_le (p x : Tor d L) : (chr p x).re ≤ 1 := (Complex.re_le_norm _).trans (chr_norm p x).le
theorem eps_pos {q : Tor d L} (hq : q ≠ 0) : 0 < eps q := by
  obtain ⟨j, hj⟩ : ∃ j, q j ≠ 0 := by by_contra h; push_neg at h; exact hq (funext h)
  rw [eps_eq]
  refine sum_pos' (fun i _ => by linarith [re_le q (ev i)]) ⟨j, mem_univ j, ?_⟩
  have h1 : (chr q (ev j)).re ≠ 1 := fun h => by
    have h2 := Complex.normSq_eq_norm_sq (chr q (ev j))
    rw [chr_norm, Complex.normSq_apply, h] at h2
    have h3 : (chr q (ev j)).im = 0 := by nlinarith
    have h4 : chr q (ev j) = 1 := Complex.ext h (by rw [h3]; rfl)
    rw [chr_ev, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := L))] at h4
    exact hj (ZMod.injective_stdAddChar h4)
  linarith [lt_of_le_of_ne (re_le q (ev j)) h1]

/-- The number of sites. -/
noncomputable def Vol (d L : ℕ) [NeZero L] : ℝ := (Fintype.card (Tor d L) : ℝ)
omit [NeZero L] in
theorem Vol_eq [NeZero L] : Vol d L = (L : ℝ) ^ d := by simp [Vol, Tor, ZMod.card]
theorem Vol_pos : 0 < Vol d L := by rw [Vol]; exact_mod_cast Fintype.card_pos

/-- `V^{-1/2} e^{ip·x}`. -/
noncomputable def wv (p : Tor d L) (x : Tor d L) : ℂ := (((Real.sqrt (Vol d L))⁻¹ : ℝ) : ℂ) * chr p x
/-- `a_p = V^{-1/2} ∑_x e^{-ip·x} a_x` and `a_p^*`. -/
noncomputable def ak (p : Tor d L) : Module.End ℂ (Fock (Tor d L)) := am (wv p)
noncomputable def adk (p : Tor d L) : Module.End ℂ (Fock (Tor d L)) := ap (wv p)

theorem s_sq : (Real.sqrt (Vol d L))⁻¹ * (Real.sqrt (Vol d L))⁻¹ * Vol d L = 1 := by
  rw [← mul_inv, Real.mul_self_sqrt Vol_pos.le, inv_mul_cancel₀ Vol_pos.ne']

end Torus
end BoseHubbard
