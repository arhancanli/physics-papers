/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoHallState.Transfer
import NoHallState.Finite

/-!
# Electrons in one and two dimensions do not choose a sense of circulation

Theorem 1 of the paper *no-spontaneous-hall-states*.  In 1988 Haldane described a crystal that shows the quantum Hall effect without a
magnetic field, because its electrons circulate in the same sense in every cell.  Can electrons choose such a circulation by themselves,
because they interact?  For the models below: not at any positive temperature.

* `no_haldane_mass` (a): repulsion at half filling on a bipartite lattice, `W ≥ 0`: in every periodic equilibrium state
  `∑_s ⟨c*_{xs} c_{ys}⟩ = δ_xy` for `x`, `y` in the same sublattice.  So the mean charge is `1` at every site and the Haldane mass is zero.
* `no_current_attraction` (b): attraction, `-W ≥ 0`, any lattice, any filling: `∑_s ⟨c*_{xs} c_{ys}⟩` is real, so no charge current flows
  between any two sites.
* `no_current_hubbard` (c): the same for the Hubbard model at half filling with an interaction `U` of either sign.
* `uniform_bound_a`, `uniform_bound_b`: the bounds for finite systems, uniform in the size.
-/

open Matrix Finset Filter Topology
open NormedSpace (exp)
open scoped ComplexConjugate ComplexOrder Kronecker

namespace NoHallState

variable {d n : ℕ}

/-! ### The Hamiltonians in the notation of the finite lemmas -/

/-- The interaction matrix of `V`. -/
def LatticeModel.WV (M : LatticeModel d n) (V : Finset (Site d n)) : V → V → ℝ := fun x y => M.W x y

theorem WV_symm (M : LatticeModel d n) (V : Finset (Site d n)) (x y : V) : M.WV V x y = M.WV V y x := M.W_symm x y

theorem kinetic_eq (M : LatticeModel d n) (V : Finset (Site d n)) : M.kinetic V = Q (M.tV V ⊗ₖ 1) := by
  rw [LatticeModel.tV, Q_res]; rfl

/-- Double sums over sites of `V`. -/
theorem quad_sites {V : Finset (Site d n)} {κ : Type} [Fintype κ] (W : Site d n → Site d n → ℝ) (A : Site d n → Matrix κ κ ℂ) :
    (1 / 2 : ℂ) • ∑ x ∈ V, ∑ y ∈ V, (W x y : ℂ) • (A x * A y) = quad (fun x y : V => W x y) fun x : V => A x := by
  rw [quad, ← sum_coe_sort V]
  refine congrArg _ (sum_congr rfl fun x _ => ?_)
  rw [← sum_coe_sort V]

theorem HR_eq (M : LatticeModel d n) (V : Finset (Site d n)) : M.HR V = Q (M.tV V ⊗ₖ 1) + FR (M.WV V) := by
  rw [LatticeModel.HR, kinetic_eq, quad_sites M.W fun x => numV V x - 1]
  simp only [numV_coe]; rfl

theorem HA_eq (M : LatticeModel d n) (μ : Site d n → ℝ) (V : Finset (Site d n)) : M.HA μ V = Q (M.tV V ⊗ₖ 1) + FA (M.WV V) fun x => μ x := by
  rw [LatticeModel.HA, kinetic_eq, quad_sites M.W fun x => numV V x, ← sum_coe_sort V, add_sub_assoc]
  simp only [numV_coe]; rfl

theorem form_psd {W : Site d n → Site d n → ℝ} (hs : ∀ x y, W x y = W y x) (h : FormNonneg W) (V : Finset (Site d n)) :
    (of fun x y : V => W x y : Matrix V V ℝ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext x y; simp [conjTranspose_apply, hs]
  · have h1 := h V fun x => if hx : x ∈ V then v ⟨x, hx⟩ else 0
    rw [← sum_coe_sort V] at h1
    refine h1.trans (le_of_eq ?_)
    rw [dotProduct]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_coe_sort V, mulVec, dotProduct, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [x.2, y.2, dif_pos, of_apply, Pi.star_apply, star_trivial, Subtype.coe_eta]; ring

theorem HR_herm (M : LatticeModel d n) (V : Finset (Site d n)) : (M.HR V).IsHermitian := by
  rw [HR_eq]; exact base_herm (M.tV_herm V) (FR_herm (WV_symm M V))

theorem HA_herm (M : LatticeModel d n) (μ : Site d n → ℝ) (V : Finset (Site d n)) : (M.HA μ V).IsHermitian := by
  rw [HA_eq]; exact base_herm (M.tV_herm V) (FA_herm (WV_symm M V) _)

theorem tV_real (M : LatticeModel d n) (V : Finset (Site d n)) : (M.tV V).map conj = M.tV V := by
  ext x y; rw [map_apply, LatticeModel.tV, res, of_apply]; exact Complex.conj_ofReal _

/-- The signs of the sublattices. -/
def sgn (sub : Site d n → Bool) (V : Finset (Site d n)) (x : V) : ℂ := if sub x then 1 else -1

theorem sgn_sq (sub : Site d n → Bool) (V : Finset (Site d n)) (x : V) : sgn sub V x * sgn sub V x = 1 := by unfold sgn; split_ifs <;> norm_num
theorem sgn_conj (sub : Site d n → Bool) (V : Finset (Site d n)) (x : V) : conj (sgn sub V x) = sgn sub V x := by unfold sgn; split_ifs <;> simp
theorem sgn_eq {sub : Site d n → Bool} {V : Finset (Site d n)} {x y : V} (h : sub x = sub y) : sgn sub V x * sgn sub V y = 1 := by
  unfold sgn; rw [h]; split_ifs <;> norm_num
theorem sgn_ne {sub : Site d n → Bool} {V : Finset (Site d n)} {x y : V} (h : sub x ≠ sub y) : sgn sub V x * sgn sub V y = -1 := by
  unfold sgn; cases h1 : sub x <;> cases h2 : sub y <;> simp_all

theorem tV_odd {M : LatticeModel d n} {sub : Site d n → Bool} (hbip : ∀ x y, sub x = sub y → M.t x y = 0) (V : Finset (Site d n)) (x y : V)
    (h : M.tV V x y ≠ 0) : sgn sub V x * sgn sub V y = -1 :=
  sgn_ne fun h1 => h (by rw [LatticeModel.tV, res, of_apply, hbip _ _ h1, Complex.ofReal_zero])

/-- The source connects translates of `x` and `y` only. -/
theorem src_sub {sub : Site d n → Bool} (hsub : ∀ k x, sub (shift k x) = sub x) {p : ℕ} {ζ : ℂ} {x y u v : Site d n} (h : src p ζ x y u v ≠ 0) :
    (sub u = sub x ∧ sub v = sub y) ∨ (sub u = sub y ∧ sub v = sub x) := by
  classical
  by_cases h1 : Orb p x y u v
  · obtain ⟨k, rfl, rfl⟩ := h1; exact Or.inl ⟨hsub _ _, hsub _ _⟩
  · by_cases h2 : Orb p y x u v
    · obtain ⟨k, rfl, rfl⟩ := h2; exact Or.inr ⟨hsub _ _, hsub _ _⟩
    · exact absurd (by rw [src, if_neg h1, if_neg h2, add_zero]) h

/-! ### The bounds for finite systems, uniform in the size -/

/-- **Finite systems, repulsion**: a source of strength `l` for `ζ (∑_s c*_{xs} c_{ys} - δ_xy)` + adjoint and its translates, with `x`, `y` in the same
sublattice, raises `log Tr e^{-βH}` by at most `η |l| |V|` if `|l| ≤ l₁(η)`, for every finite set `V` of sites. -/
theorem uniform_bound_a (hd : d ≤ 2) (M : LatticeModel d n) {β : ℝ} (hβ : 0 < β) (sub : Site d n → Bool)
    (hsub : ∀ k x, sub (shift k x) = sub x) (hbip : ∀ x y, sub x = sub y → M.t x y = 0) (hW : FormNonneg M.W)
    (p : ℕ) (ζ : ℂ) (x y : Site d n) (hxy : sub x = sub y) {η : ℝ} (hη : 0 < η) :
    ∃ l₁ : ℝ, 0 < l₁ ∧ ∀ l : ℝ, |l| ≤ l₁ → ∀ V : Finset (Site d n),
      Real.log (Zp (-((β : ℂ) • (M.HR V + (l : ℂ) • JV p ζ x y V)))) ≤ Real.log (Zp (-((β : ℂ) • M.HR V))) + η * |l| * V.card := by
  obtain ⟨l₁, h0, h⟩ := mw hd M hβ p ζ x y hη
  refine ⟨l₁, h0, fun l hl V => ?_⟩
  have b1 := h l hl V _ (FR_herm (WV_symm M V)) FR_rot
  have b2 := h (-l) (by rwa [abs_neg]) V _ (FR_herm (WV_symm M V)) FR_rot
  rw [abs_neg] at b2
  rw [HR_eq, JV]
  refine finite_a (WV_symm M V) (sgn_sq sub V) (sgn_conj sub V) (M.tV_herm V) (tV_real M V) (tV_odd hbip V) (src_herm p ζ x y V) hβ.le (fun u v huv => ?_)
    (form_psd M.W_symm hW V) l _ b1 b2
  refine sgn_eq ?_
  rcases src_sub hsub huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, hxy]

/-- A purely imaginary source. -/
theorem src_I (p : ℕ) (x y u v : Site d n) : conj (src p Complex.I x y u v) = -src p Complex.I x y u v := by
  classical
  rw [src, map_add, apply_ite conj, apply_ite conj, map_zero, Complex.conj_conj, Complex.conj_I]
  split_ifs <;> simp

theorem JV_I (p : ℕ) (x y : Site d n) (V : Finset (Site d n)) : JV p Complex.I x y V = Q (res V (src p Complex.I x y) ⊗ₖ 1) := by
  have : trace (res V (src p Complex.I x y)) = 0 := by
    rw [trace]
    refine sum_eq_zero fun u _ => ?_
    have h1 := src_I p x y (u : Site d n) u
    rw [src_conj] at h1
    have h2 : (2 : ℂ) * src p Complex.I x y (u : Site d n) u = 0 := by linear_combination h1
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [JV, this, zero_smul, sub_zero]

/-- **Finite systems, attraction**: a source for a current and its translates raises `log Tr e^{-βH}` by at most `η |l| |V|` if `|l| ≤ l₁(η)`. -/
theorem uniform_bound_b (hd : d ≤ 2) (M : LatticeModel d n) (μ : Site d n → ℝ) {β : ℝ} (hβ : 0 < β) (hW : FormNonneg fun x y => -M.W x y)
    (p : ℕ) (x y : Site d n) {η : ℝ} (hη : 0 < η) :
    ∃ l₁ : ℝ, 0 < l₁ ∧ ∀ l : ℝ, |l| ≤ l₁ → ∀ V : Finset (Site d n),
      Real.log (Zp (-((β : ℂ) • (M.HA μ V + (l : ℂ) • JV p Complex.I x y V)))) ≤ Real.log (Zp (-((β : ℂ) • M.HA μ V))) + η * |l| * V.card := by
  obtain ⟨l₁, h0, h⟩ := mw hd M hβ p Complex.I x y hη
  refine ⟨l₁, h0, fun l hl V => ?_⟩
  have b1 := h l hl V _ (FA_herm (WV_symm M V) fun x => μ x) (FA_rot _)
  have b2 := h (-l) (by rwa [abs_neg]) V _ (FA_herm (WV_symm M V) fun x => μ x) (FA_rot _)
  rw [abs_neg] at b2
  rw [HA_eq, JV_I]
  have hm : (res V (src p Complex.I x y)).map conj = -res V (src p Complex.I x y) := by
    ext a b; rw [map_apply, Matrix.neg_apply, res, of_apply]; exact src_I p x y a b
  exact finite_b (WV_symm M V) (M.tV_herm V) (tV_real M V) (src_herm p _ x y V) hβ.le _ hm (form_psd (fun a b => by rw [M.W_symm]) hW V) l _ b1 b2

/-- **Finite systems, the Hubbard interaction, currents between the sublattices.** -/
theorem uniform_bound_c (hd : d ≤ 2) (M : LatticeModel d n) {β : ℝ} (hβ : 0 < β) (sub : Site d n → Bool)
    (hsub : ∀ k x, sub (shift k x) = sub x) (hbip : ∀ x y, sub x = sub y → M.t x y = 0) (hW : ∀ x y, x ≠ y → M.W x y = 0)
    (p : ℕ) (x y : Site d n) (hxy : sub x ≠ sub y) {η : ℝ} (hη : 0 < η) :
    ∃ l₁ : ℝ, 0 < l₁ ∧ ∀ l : ℝ, |l| ≤ l₁ → ∀ V : Finset (Site d n),
      Real.log (Zp (-((β : ℂ) • (M.HR V + (l : ℂ) • JV p Complex.I x y V)))) ≤ Real.log (Zp (-((β : ℂ) • M.HR V))) + η * |l| * V.card := by
  obtain ⟨l₁, h0, h⟩ := mw hd M hβ p Complex.I x y hη
  refine ⟨l₁, h0, fun l hl V => ?_⟩
  have hD : ∀ a b : V, a ≠ b → M.WV V a b = 0 := fun a b hab => hW a b fun h => hab (Subtype.ext h)
  have b1 := h l hl V _ (FD_herm (WV_symm M V)) fun ψ => diff_rot hD ψ
  have hmo : ∀ a b, res V (src p Complex.I x y) a b ≠ 0 → sgn sub V a * sgn sub V b = -1 := by
    intro a b hab
    refine sgn_ne ?_
    rcases src_sub hsub hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact hxy
    · exact hxy.symm
  have hmt : (res V (src p Complex.I x y))ᵀ = -res V (src p Complex.I x y) := by
    ext a b; rw [transpose_apply, Matrix.neg_apply, res, of_apply, of_apply, ← src_conj]; exact src_I p x y a b
  have t := finite_c (W := M.WV V) (β := β) (sgn_sq sub V) (sgn_conj sub V) (M.tV_herm V) (tV_real M V) (tV_odd hbip V) hmo hmt
  have t0 := t 0
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at t0
  rw [HR_eq, JV_I, t l, t0]
  exact b1

/-! ### The theorem -/

/-- **Theorem 1 (a).  No Haldane mass: electrons with a repulsion at half filling in one and two dimensions.**
Let the lattice be bipartite (`sub` is the sublattice; the hopping connects only different sublattices) and let the interaction `W` be nonnegative as a
quadratic form.  Then in every periodic equilibrium state of the infinite lattice, at every temperature, `∑_s ⟨c*_{xs} c_{ys}⟩ = δ_xy` for all `x`, `y` in
the same sublattice.  So the mean number of electrons is `1` at every site, and the amplitude `⟨c*_x c_y⟩` between second neighbours, whose imaginary
part is the mass term of Haldane's model, vanishes. -/
theorem no_haldane_mass (hd : d ≤ 2) (M : LatticeModel d n) (sub : Site d n → Bool)
    (hsub : ∀ k x, sub (shift k x) = sub x) (hbip : ∀ x y, sub x = sub y → M.t x y = 0) (hW : FormNonneg M.W)
    {β : ℝ} (hβ : 0 < β) {ω : LState d n} (hω : ω.Periodic) (he : IsEquilibrium M.HR β ω) (x y : Site d n) (hxy : sub x = sub y) :
    ω.bond x y = if x = y then 1 else 0 := by
  obtain ⟨p, hp, hper⟩ := hω
  have h : ∀ ζ : ℂ, (ζ * ω.dev x y).re = 0 := fun ζ =>
    transfer (HR_herm M) hβ hp hper he ζ x y fun η hη => uniform_bound_a hd M hβ sub hsub hbip hW p ζ x y hxy hη
  have h1 := h 1
  have h2 := h Complex.I
  rw [one_mul] at h1
  rw [Complex.I_mul_re, neg_eq_zero] at h2
  exact sub_eq_zero.1 (Complex.ext h1 h2)

/-- **Theorem 1 (b).  No charge currents: electrons with an attraction in one and two dimensions, at any filling, on any lattice.**
If `-W` is nonnegative as a quadratic form, then in every periodic equilibrium state `∑_s ⟨c*_{xs} c_{ys}⟩` is real for all sites `x`, `y`; so the mean of
every charge current `i t_xy ∑_s (c*_{xs} c_{ys} - c*_{ys} c_{xs})` is zero. -/
theorem no_current_attraction (hd : d ≤ 2) (M : LatticeModel d n) (μ : Site d n → ℝ) (hW : FormNonneg fun x y => -M.W x y)
    {β : ℝ} (hβ : 0 < β) {ω : LState d n} (hω : ω.Periodic) (he : IsEquilibrium (M.HA μ) β ω) (x y : Site d n) :
    (ω.bond x y).im = 0 := by
  obtain ⟨p, hp, hper⟩ := hω
  have h := transfer (HA_herm M μ) hβ hp hper he Complex.I x y fun η hη => uniform_bound_b hd M μ hβ hW p x y hη
  rw [Complex.I_mul_re, neg_eq_zero, LState.dev, Complex.sub_im] at h
  have : (if x = y then (1 : ℂ) else 0).im = 0 := by split_ifs <;> simp
  linarith

/-- A constant energy per site does not change the equilibrium states. -/
theorem IsEquilibrium.congr_const {H H' : ∀ V : Finset (Site d n), Matrix (Conf V) (Conf V) ℂ} (hH : ∀ V, (H V).IsHermitian) (c : Finset (Site d n) → ℝ)
    (h : ∀ V, H' V = H V + (c V : ℂ) • 1) {β : ℝ} {ω : LState d n} (he : IsEquilibrium H β ω) : IsEquilibrium H' β ω := by
  refine Tendsto.congr (fun L => ?_) he
  congr 1
  have e : -((β : ℂ) • H' (box d n L)) = -((β : ℂ) • H (box d n L)) + ((-(β * c (box d n L)) : ℝ) : ℂ) • 1 := by
    rw [h, smul_add, smul_smul, neg_add]; push_cast; rw [neg_smul]
  have hh : (-((β : ℂ) • H (box d n L))).IsHermitian := IsHermitian.neg (IsHermitian.smul (hH _) (Complex.conj_ofReal β))
  rw [e, Zp_add_const hh, Real.log_mul (Real.exp_pos _).ne' (Zp_pos hh).ne', Real.log_exp, h, Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul,
    Matrix.mul_one, ω.tr, Complex.add_re, smul_eq_mul, mul_one, Complex.ofReal_re]
  ring

/-- **Theorem 1 (c).  No charge currents in the Hubbard model at half filling in one and two dimensions, for either sign of `U`.** -/
theorem no_current_hubbard (hd : d ≤ 2) (M : LatticeModel d n) (sub : Site d n → Bool)
    (hsub : ∀ k x, sub (shift k x) = sub x) (hbip : ∀ x y, sub x = sub y → M.t x y = 0) (U : ℝ) (hU : ∀ x y, M.W x y = if x = y then U else 0)
    {β : ℝ} (hβ : 0 < β) {ω : LState d n} (hω : ω.Periodic) (he : IsEquilibrium M.HR β ω) (x y : Site d n) :
    (ω.bond x y).im = 0 := by
  have hform : ∀ u : ℝ, 0 ≤ u → FormNonneg fun x y : Site d n => if x = y then u else 0 := by
    intro u hu V v
    refine sum_nonneg fun x hx => ?_
    simp only [ite_mul, zero_mul, sum_ite_eq, hx, if_true]
    rw [mul_assoc]; exact mul_nonneg hu (mul_self_nonneg _)
  rcases le_total 0 U with h0 | h0
  · by_cases hxy : sub x = sub y
    · have hW : FormNonneg M.W := by rw [show M.W = _ from funext fun x => funext fun y => hU x y]; exact hform U h0
      rw [no_haldane_mass hd M sub hsub hbip hW hβ hω he x y hxy]; split_ifs <;> simp
    · obtain ⟨p, hp, hper⟩ := hω
      have h := transfer (HR_herm M) hβ hp hper he Complex.I x y fun η hη =>
        uniform_bound_c hd M hβ sub hsub hbip (fun x y hne => by rw [hU, if_neg hne]) p x y hxy hη
      rw [Complex.I_mul_re, neg_eq_zero, LState.dev, Complex.sub_im] at h
      have : (if x = y then (1 : ℂ) else 0).im = 0 := by split_ifs <;> simp
      linarith
  · refine no_current_attraction hd M (fun _ => U) ?_ hβ hω (IsEquilibrium.congr_const (HR_herm M) (fun V => -(U / 2 * V.card)) (fun V => ?_) he) x y
    · have h1 : (fun x y => -M.W x y) = fun x y : Site d n => if x = y then -U else 0 := by
        funext a b; rw [hU]; split_ifs <;> simp
      rw [h1]; exact hform (-U) (by linarith)
    · -- `½ U (n - 1)² = ½ U n² - U n + ½ U`
      rw [LatticeModel.HR, LatticeModel.HA, add_sub_assoc, add_assoc]
      refine congrArg (M.kinetic V + ·) ?_
      have e : ∀ f : Site d n → Site d n → Matrix (Conf V) (Conf V) ℂ, ∑ x ∈ V, ∑ y ∈ V, (M.W x y : ℂ) • f x y = ∑ x ∈ V, (U : ℂ) • f x x := by
        intro f
        refine sum_congr rfl fun x hx => ?_
        rw [sum_eq_single x]
        · rw [hU, if_pos rfl]
        · intro y _ hy; rw [hU, if_neg hy.symm]; simp
        · exact fun h => absurd hx h
      rw [e, e]
      have e1 : ∀ x, (U : ℂ) • ((numV V x - 1) * (numV V x - 1)) = (U : ℂ) • (numV V x * numV V x) - (2 : ℂ) • ((U : ℂ) • numV V x) + (U : ℂ) • 1 := by
        intro x
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, two_smul, smul_sub, smul_sub, smul_sub]; abel
      simp only [e1, sum_add_distrib, sum_sub_distrib, sum_const, ← smul_sum]
      rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul]
      have e2 : (1 / 2 : ℂ) • (V.card • ((U : ℂ) • (1 : Matrix (Conf V) (Conf V) ℂ))) = -((-(U / 2 * V.card) : ℝ) : ℂ) • 1 := by
        rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]; congr 1; push_cast; ring
      rw [e2]
      have e3 : (1 / 2 : ℂ) * 2 * U = U := by ring
      rw [e3, neg_smul]; abel

end NoHallState
