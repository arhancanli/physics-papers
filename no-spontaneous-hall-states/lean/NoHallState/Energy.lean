/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoHallState.Embed
import NoHallState.Split

/-!
# The energy of a part of the lattice and its coupling to the rest

`HG M a μ V = ∑_{x,y ∈ V} op(x,y) - ∑_x μ_x n_x`, `op(x,y) = t_xy ∑_s c*_{xs} c_{ys} + ½ W_xy (n_x - a)(n_y - a)`: with `a = 1`, `μ = 0` this is `H^R`, with
`a = 0` it is `H^A`.  `local_state`: the inequality of `Split.lean` for the cube `V + k` inside a larger set.  `boundary`: the coupling of a cube to the
outside is small compared with its number of sites.
-/

open Matrix Finset
open NormedSpace (exp)
open scoped ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace NoHallState

variable {d n : ℕ}

theorem norm_cV_le (V : Finset (Site d n)) (x : Site d n) (s : Spin) : ‖cV V x s‖ ≤ 1 := by
  rw [cV]; split_ifs with h
  · exact (car (Λ := V)).norm_le (⟨x, h⟩, s)
  · rw [norm_zero]; exact zero_le_one

theorem norm_letV_le (V : Finset (Site d n)) (l : Letter d n) : ‖letV V l‖ ≤ 1 := by
  rw [letV]; split_ifs
  · rw [l2_opNorm_conjTranspose]; exact norm_cV_le _ _ _
  · exact norm_cV_le _ _ _

theorem norm_wordV_le (V : Finset (Site d n)) (w : List (Letter d n)) : ‖wordV V w‖ ≤ 1 := by
  induction w with
  | nil => rw [show wordV V [] = 1 from rfl]; exact norm_one_le
  | cons l w ih => rw [wordV_cons]; exact (norm_mul_le _ _).trans (mul_le_one₀ (norm_letV_le V l) (norm_nonneg _) ih)

/-- `∑_s c*_{xs} c_{ys}`. -/
noncomputable def bdV (V : Finset (Site d n)) (x y : Site d n) : Matrix (Conf V) (Conf V) ℂ := ∑ s, (cV V x s)ᴴ * cV V y s

theorem norm_bdV_le (V : Finset (Site d n)) (x y : Site d n) : ‖bdV V x y‖ ≤ 2 := by
  have h : ∀ s, ‖(cV V x s)ᴴ * cV V y s‖ ≤ 1 := fun s =>
    (norm_mul_le _ _).trans (mul_le_one₀ (by rw [l2_opNorm_conjTranspose]; exact norm_cV_le _ _ _) (norm_nonneg _) (norm_cV_le _ _ _))
  rw [bdV, sum_spin]
  exact (norm_add_le _ _).trans (by linarith [h .up, h .dn])

/-- The operator of an ordered pair of sites. -/
noncomputable def opV (M : LatticeModel d n) (a : ℝ) (V : Finset (Site d n)) (x y : Site d n) : Matrix (Conf V) (Conf V) ℂ :=
  (M.t x y : ℂ) • bdV V x y + ((1 / 2 : ℂ) * (M.W x y : ℂ)) • ((bdV V x x - (a : ℂ) • 1) * (bdV V y y - (a : ℂ) • 1))

/-- The energy of the pairs and sites of `A`, on the Fock space of `V`. -/
noncomputable def part (M : LatticeModel d n) (a : ℝ) (μ : Site d n → ℝ) (V A : Finset (Site d n)) : Matrix (Conf V) (Conf V) ℂ :=
  ∑ x ∈ A, ∑ y ∈ A, opV M a V x y - ∑ x ∈ A, (μ x : ℂ) • bdV V x x

/-- `H^R` and `H^A` in one form. -/
noncomputable def HG (M : LatticeModel d n) (a : ℝ) (μ : Site d n → ℝ) (V : Finset (Site d n)) : Matrix (Conf V) (Conf V) ℂ := part M a μ V V

theorem HR_HG (M : LatticeModel d n) (V : Finset (Site d n)) : M.HR V = HG M 1 (fun _ => 0) V := by
  rw [LatticeModel.HR, LatticeModel.kinetic, HG, part]
  simp only [opV, sum_add_distrib, Complex.ofReal_zero, zero_smul, sum_const_zero, sub_zero, Complex.ofReal_one, one_smul, mul_smul, ← smul_sum]
  rfl

theorem HA_HG (M : LatticeModel d n) (μ : Site d n → ℝ) (V : Finset (Site d n)) : M.HA μ V = HG M 0 μ V := by
  rw [LatticeModel.HA, LatticeModel.kinetic, HG, part]
  simp only [opV, sum_add_distrib, Complex.ofReal_zero, zero_smul, sub_zero, mul_smul, ← smul_sum]
  rfl

theorem bdV_star (V : Finset (Site d n)) (x y : Site d n) : (bdV V x y)ᴴ = bdV V y x := by
  simp only [bdV, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose]

theorem opV_star (M : LatticeModel d n) (a : ℝ) (V : Finset (Site d n)) (x y : Site d n) : (opV M a V x y)ᴴ = opV M a V y x := by
  have h : ∀ x, (bdV V x x - (a : ℂ) • (1 : Matrix (Conf V) (Conf V) ℂ))ᴴ = bdV V x x - (a : ℂ) • 1 := by
    intro x; rw [conjTranspose_sub, bdV_star, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  rw [opV, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_mul, h, h, bdV_star, opV, M.t_symm x y, M.W_symm x y]
  congr 2
  · exact Complex.conj_ofReal _
  · simp

theorem part_herm (M : LatticeModel d n) (a : ℝ) (μ : Site d n → ℝ) (V A : Finset (Site d n)) : (part M a μ V A).IsHermitian := by
  rw [IsHermitian, part, conjTranspose_sub, conjTranspose_sum, conjTranspose_sum]
  congr 1
  · simp only [conjTranspose_sum, opV_star]; exact sum_comm
  · exact sum_congr rfl fun x _ => by rw [conjTranspose_smul, bdV_star, Complex.star_def, Complex.conj_ofReal]

/-- The coupling between `A` and the rest of `V`. -/
noncomputable def cross (M : LatticeModel d n) (a : ℝ) (V A : Finset (Site d n)) : Matrix (Conf V) (Conf V) ℂ :=
  ∑ x ∈ A, ∑ y ∈ V \ A, (opV M a V x y + opV M a V y x)

theorem HG_split (M : LatticeModel d n) (a : ℝ) (μ : Site d n → ℝ) {V A : Finset (Site d n)} (h : A ⊆ V) :
    HG M a μ V = part M a μ V A + part M a μ V (V \ A) + cross M a V A := by
  have e1 : ∀ f : Site d n → Matrix (Conf V) (Conf V) ℂ, ∑ x ∈ V, f x = ∑ x ∈ V \ A, f x + ∑ x ∈ A, f x := fun f => (sum_sdiff h).symm
  have e2 : ∑ x ∈ V \ A, ∑ y ∈ A, opV M a V x y = ∑ x ∈ A, ∑ y ∈ V \ A, opV M a V y x := sum_comm
  rw [HG, part, part, part, cross, e1 fun x => (μ x : ℂ) • bdV V x x, e1 fun x => ∑ y ∈ V, opV M a V x y]
  simp only [e1, sum_add_distrib, e2]
  abel

theorem cross_herm (M : LatticeModel d n) (a : ℝ) (V A : Finset (Site d n)) : (cross M a V A).IsHermitian := by
  rw [IsHermitian, cross]
  simp only [conjTranspose_sum, conjTranspose_add, opV_star]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => add_comm _ _

/-- The strength of the coupling of two sites. -/
def g (M : LatticeModel d n) (x y : Site d n) : ℝ := |M.t x y| + |M.W x y|

theorem g_nonneg (M : LatticeModel d n) (x y : Site d n) : 0 ≤ g M x y := add_nonneg (abs_nonneg _) (abs_nonneg _)
theorem g_symm (M : LatticeModel d n) (x y : Site d n) : g M x y = g M y x := by rw [g, g, M.t_symm, M.W_symm]
theorem g_shift (M : LatticeModel d n) (k : Fin d → ℤ) (x y : Site d n) : g M (shift k x) (shift k y) = g M x y := by rw [g, g, M.t_periodic, M.W_periodic]

theorem norm_opV_le (M : LatticeModel d n) {a : ℝ} (V : Finset (Site d n)) (x y : Site d n) : ‖opV M a V x y‖ ≤ (2 + (2 + |a|) ^ 2) * g M x y := by
  have h : ∀ x, ‖bdV V x x - (a : ℂ) • (1 : Matrix (Conf V) (Conf V) ℂ)‖ ≤ 2 + |a| := by
    intro x
    refine (norm_sub_le _ _).trans (add_le_add (norm_bdV_le _ _ _) ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) norm_one_le
  rw [opV]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp]
  have h1 := mul_le_mul_of_nonneg_left (norm_bdV_le V x y) (abs_nonneg (M.t x y))
  have h2 : ‖(bdV V x x - (a : ℂ) • (1 : Matrix (Conf V) (Conf V) ℂ)) * (bdV V y y - (a : ℂ) • 1)‖ ≤ (2 + |a|) ^ 2 := by
    rw [sq]; exact (norm_mul_le _ _).trans (mul_le_mul (h x) (h y) (norm_nonneg _) (by positivity))
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / 2 * |M.W x y|)
  rw [g]
  nlinarith [abs_nonneg (M.t x y), abs_nonneg (M.W x y), sq_nonneg (2 + |a|), mul_nonneg (abs_nonneg (M.t x y)) (sq_nonneg (2 + |a|)),
    mul_nonneg (abs_nonneg (M.W x y)) (sq_nonneg (2 + |a|))]

theorem norm_cross_le (M : LatticeModel d n) (a : ℝ) (V A : Finset (Site d n)) :
    ‖cross M a V A‖ ≤ 2 * (2 + (2 + |a|) ^ 2) * ∑ x ∈ A, ∑ y ∈ V \ A, g M x y := by
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => (norm_add_le _ _).trans ?_)
  have h1 := norm_opV_le M (a := a) V x y
  have h2 := norm_opV_le M (a := a) V y x
  rw [g_symm M y x] at h2
  linarith

/-! ### The embedding of the energy -/

section Emb
variable {k : Fin d → ℤ} {V V' : Finset (Site d n)} (hV : ∀ x ∈ V, shift k x ∈ V')
  {ι : Matrix (Conf V) (Conf V) ℂ →ₐ[ℂ] Matrix (Conf V') (Conf V') ℂ} (hι : ∀ A, (A, ι A) ∈ graph (shift k) V V')

include hV hι in
theorem embed_bdV {x y : Site d n} (hx : x ∈ V) (hy : y ∈ V) : ι (bdV V x y) = bdV V' (shift k x) (shift k y) := by
  rw [bdV, map_sum, bdV]
  refine sum_congr rfl fun s _ => ?_
  have h1 := embed_letter (shift_inj k) hV hι (x, s, true) hx
  have h2 := embed_letter (shift_inj k) hV hι (y, s, false) hy
  simp only [letV, if_true, if_false, Bool.false_eq_true] at h1 h2
  rw [map_mul, h1, h2]

include hV hι in
theorem embed_HG (M : LatticeModel d n) (a : ℝ) {μ : Site d n → ℝ} (hμ : ∀ k x, μ (shift k x) = μ x) :
    ι (HG M a μ V) = part M a μ V' (V.map ⟨shift k, shift_inj k⟩) := by
  have h : ∀ x ∈ V, ∀ y ∈ V, ι (opV M a V x y) = opV M a V' (shift k x) (shift k y) := by
    intro x hx y hy
    rw [opV, map_add, map_smul, map_smul, map_mul, map_sub, map_sub, map_smul, map_one, embed_bdV hV hι hx hy, embed_bdV hV hι hx hx, embed_bdV hV hι hy hy,
      opV, M.t_periodic, M.W_periodic]
  rw [HG, part, part, map_sub, map_sum, map_sum, sum_map, sum_map]
  congr 1
  · refine sum_congr rfl fun x hx => ?_
    rw [map_sum, sum_map]
    exact sum_congr rfl fun y hy => h x hx y hy
  · exact sum_congr rfl fun x hx => by rw [map_smul, embed_bdV hV hι hx hx]; simp only [Function.Embedding.coeFn_mk, hμ]

theorem letV_comm_bdV {V : Finset (Site d n)} {l : Letter d n} (hl : l.1 ∈ V) {u v : Site d n} (hu : u ∈ V) (hv : v ∈ V) (h1 : l.1 ≠ u) (h2 : l.1 ≠ v) :
    Commute (letV V l) (bdV V u v) := by
  refine Commute.sum_right _ _ _ fun s _ => ?_
  have a1 := letV_anti (l := l) (l' := (u, s, true)) hl hu
  have a2 := letV_anti (l := l) (l' := (v, s, false)) hl hv
  rw [kap, if_neg fun h => h1 h.1, zero_smul] at a1
  rw [kap, if_neg fun h => h2 h.1, zero_smul] at a2
  have b1 := eq_neg_of_add_eq_zero_left a1
  have b2 := eq_neg_of_add_eq_zero_left a2
  have c1 : letV V (u, s, true) = (cV V u s)ᴴ := by simp [letV]
  have c2 : letV V (v, s, false) = cV V v s := by simp [letV]
  rw [c1] at b1; rw [c2] at b2
  change letV V l * ((cV V u s)ᴴ * cV V v s) = (cV V u s)ᴴ * cV V v s * letV V l
  rw [← Matrix.mul_assoc, b1, Matrix.neg_mul, Matrix.mul_assoc, b2, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

include hV hι in
theorem embed_comm_rest (M : LatticeModel d n) (a : ℝ) (μ : Site d n → ℝ) (A : Matrix (Conf V) (Conf V) ℂ) :
    Commute (ι A) (part M a μ V' (V' \ V.map ⟨shift k, shift_inj k⟩)) := by
  refine embed_commute hι (fun x hx s b => ?_) A
  have hxm : shift k x ∈ V.map ⟨shift k, shift_inj k⟩ := mem_map_of_mem _ hx
  have c : ∀ u ∈ V' \ V.map ⟨shift k, shift_inj k⟩, ∀ v ∈ V' \ V.map ⟨shift k, shift_inj k⟩, Commute (letV V' (shift k x, s, b)) (bdV V' u v) := by
    intro u hu v hv
    rw [mem_sdiff] at hu hv
    exact letV_comm_bdV (hV x hx) hu.1 hv.1 (fun h => hu.2 (h ▸ hxm)) fun h => hv.2 (h ▸ hxm)
  refine Commute.sub_right (Commute.sum_right _ _ _ fun u hu => Commute.sum_right _ _ _ fun v hv => ?_) (Commute.sum_right _ _ _ fun u hu => (c u hu u hu).smul_right _)
  exact ((c u hu v hv).smul_right _).add_right (Commute.smul_right (((c u hu u hu).sub_right ((Commute.one_right _).smul_right _)).mul_right
    ((c v hv v hv).sub_right ((Commute.one_right _).smul_right _))) _)

include hV hι in
/-- **The restriction of a Gibbs state to `V + k`.** -/
theorem local_state (M : LatticeModel d n) (a : ℝ) {μ : Site d n → ℝ} (hμ : ∀ k x, μ (shift k x) = μ x) {β : ℝ} (hβ : 0 ≤ β)
    {K : Matrix (Conf V) (Conf V) ℂ} (hK : K.IsHermitian) :
    (trace (exp (-((β : ℂ) • HG M a μ V')) * ι K)).re / Zp (-((β : ℂ) • HG M a μ V')) - Real.log (Zp K)
      ≤ (trace (exp (-((β : ℂ) • HG M a μ V')) * ι (-((β : ℂ) • HG M a μ V)))).re / Zp (-((β : ℂ) • HG M a μ V')) - Real.log (Zp (-((β : ℂ) • HG M a μ V)))
        + 4 * β * (2 + (2 + |a|) ^ 2) * ∑ x ∈ V.map ⟨shift k, shift_inj k⟩, ∑ y ∈ V' \ V.map ⟨shift k, shift_inj k⟩, g M x y := by
  set A := V.map ⟨shift k, shift_inj k⟩ with hA
  have hAV : A ⊆ V' := by
    intro x hx; obtain ⟨y, hy, rfl⟩ := mem_map.1 hx; exact hV y hy
  have sm : ∀ {κ : Type} [Fintype κ] {X : Matrix κ κ ℂ}, X.IsHermitian → (-((β : ℂ) • X)).IsHermitian := fun h =>
    IsHermitian.neg (IsHermitian.smul h (Complex.conj_ofReal β))
  have e : -((β : ℂ) • HG M a μ V') = ι (-((β : ℂ) • HG M a μ V)) + -((β : ℂ) • part M a μ V' (V' \ A)) + -((β : ℂ) • cross M a V' A) := by
    rw [map_neg, map_smul, embed_HG hV hι M a hμ, HG_split M a μ hAV, smul_add, smul_add]; abel
  have l := local_ineq ι (embed_star (shift_inj k) hV hι) (fun B => ((embed_comm_rest hV hι M a μ B).smul_right (β : ℂ)).neg_right)
    (sm (part_herm M a μ V' (V' \ A))) (sm (cross_herm M a V' A)) (sm (part_herm M a μ V V)) hK e
  refine l.trans (add_le_add_right ?_ _)
  rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hβ]
  have := mul_le_mul_of_nonneg_left (norm_cross_le M a V' A) hβ
  linarith

end Emb

/-! ### The boundary of a cube -/

theorem g_summable (M : LatticeModel d n) (x : Site d n) : Summable (g M x) := by
  refine Summable.add ?_ (M.W_summable x)
  refine summable_of_ne_finset_zero (s := (box d n M.range).map ⟨shift x.cell, shift_inj x.cell⟩) fun y hy => ?_
  rw [M.t_range x y, abs_zero]
  by_contra hc
  refine hy (mem_map.2 ⟨⟨y.cell - x.cell, y.orb⟩, mem_box.2 (not_lt.1 hc), ?_⟩)
  simp [shift]

theorem sum_shift (M : LatticeModel d n) (x : Site d n) (S : Finset (Site d n)) :
    ∑ v ∈ S, g M x v = ∑ v ∈ S.map ⟨shift (-x.cell), shift_inj _⟩, g M ⟨0, x.orb⟩ v := by
  rw [sum_map]
  refine sum_congr rfl fun v _ => ?_
  rw [← g_shift M (-x.cell) x v]; congr 1
  ext i <;> simp [shift]

theorem ratio_tendsto (d R : ℕ) : Filter.Tendsto (fun m : ℕ => ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + R) + 1)) ^ d) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun m : ℕ => 2 * ((m : ℝ) + R) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _ ((Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop two_pos)
  have h2 : Filter.Tendsto (fun m : ℕ => 1 - 2 * (R : ℝ) / (2 * ((m : ℝ) + R) + 1)) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop h1)
  rw [sub_zero] at h2
  have h3 := h2.pow d
  rw [one_pow] at h3
  refine h3.congr fun m => ?_
  congr 1
  have : (2 * ((m : ℝ) + R) + 1) ≠ 0 := by positivity
  field_simp; ring

/-- The number of sites near the boundary of a cube is small compared with the volume. -/
theorem shell_small (d n R : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ L₀ : ℕ, ∀ L ≥ L₀, R ≤ L ∧ ((box d n L).card : ℝ) - (box d n (L - R)).card ≤ ε * (box d n L).card := by
  obtain ⟨m₀, h⟩ := Filter.eventually_atTop.1 ((ratio_tendsto d R).eventually (lt_mem_nhds (by linarith : 1 - ε < 1)))
  refine ⟨m₀ + R, fun L hL => ⟨by omega, ?_⟩⟩
  obtain ⟨m, rfl⟩ : ∃ m, L = m + R := ⟨L - R, by omega⟩
  have h1 := h m (by omega)
  rw [Nat.add_sub_cancel, card_box, card_box]
  have hp : (0 : ℝ) < (2 * ((m : ℝ) + R) + 1) ^ d := by positivity
  rw [div_pow, lt_div_iff₀ hp] at h1
  push_cast
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_le_mul_of_nonneg_right h1.le hn]

/-- **The coupling of a cube to the outside is small compared with its volume.** -/
theorem boundary (M : LatticeModel d n) {ε : ℝ} (hε : 0 < ε) : ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ (k : Fin d → ℤ) (S : Finset (Site d n)),
    Disjoint S ((box d n L).map ⟨shift k, shift_inj k⟩) → ∑ x ∈ (box d n L).map ⟨shift k, shift_inj k⟩, ∑ y ∈ S, g M x y ≤ ε * (box d n L).card := by
  have van : ∀ i : Fin n, ∃ s : Finset (Site d n), ∀ t, Disjoint t s → ‖∑ y ∈ t, g M ⟨0, i⟩ y‖ < ε / 2 := fun i =>
    summable_iff_vanishing_norm.1 (g_summable M ⟨0, i⟩) (ε / 2) (by positivity)
  choose F hF using van
  set R : ℕ := univ.sup fun i => (F i).sup fun y => nm y.cell with hR
  have hRF : ∀ i, ∀ y ∈ F i, nm y.cell ≤ R := fun i y hy =>
    (le_sup (f := fun y : Site d n => nm y.cell) hy).trans (le_sup (f := fun i => (F i).sup fun y => nm y.cell) (mem_univ i))
  set T : ℝ := ∑ i, ∑' y, g M ⟨0, i⟩ y with hT
  have hts : ∀ i, 0 ≤ ∑' y, g M ⟨0, i⟩ y := fun i => tsum_nonneg fun y => g_nonneg M _ _
  have hT0 : 0 ≤ T := sum_nonneg fun i _ => hts i
  have tot : ∀ (x : Site d n) (S : Finset (Site d n)), ∑ y ∈ S, g M x y ≤ T := by
    intro x S
    rw [sum_shift]
    exact ((g_summable M _).sum_le_tsum _ fun y _ => g_nonneg M _ _).trans (single_le_sum (f := fun i => ∑' y, g M ⟨0, i⟩ y) (fun i _ => hts i) (mem_univ x.orb))
  obtain ⟨L₀, hL₀⟩ := shell_small d n R (ε := ε / (2 * (T + 1))) (by positivity)
  refine ⟨L₀, fun L hL k S hS => ?_⟩
  obtain ⟨hRL, hsh⟩ := hL₀ L hL
  -- bring the cube to the origin
  set S' := S.map ⟨shift (-k), shift_inj _⟩ with hS'
  have e : ∑ x ∈ (box d n L).map ⟨shift k, shift_inj k⟩, ∑ y ∈ S, g M x y = ∑ x ∈ box d n L, ∑ y ∈ S', g M x y := by
    rw [sum_map]
    refine sum_congr rfl fun x _ => ?_
    rw [hS', sum_map]
    refine sum_congr rfl fun y _ => ?_
    simp only [Function.Embedding.coeFn_mk]
    rw [← g_shift M (-k) (shift k x) y]; congr 1
    ext i <;> simp [shift]
  have hd : ∀ y ∈ S', y ∉ box d n L := by
    intro y hy hy'
    obtain ⟨z, hz, rfl⟩ := mem_map.1 hy
    refine disjoint_left.1 hS hz (mem_map.2 ⟨_, hy', ?_⟩)
    ext i <;> simp [shift]
  rw [e]
  have hsub : box d n (L - R) ⊆ box d n L := fun x hx => by rw [mem_box] at hx ⊢; omega
  rw [← sum_sdiff hsub]
  have b1 : ∑ x ∈ box d n L \ box d n (L - R), ∑ y ∈ S', g M x y ≤ (((box d n L).card : ℝ) - (box d n (L - R)).card) * T := by
    refine (sum_le_sum fun x _ => tot x S').trans (le_of_eq ?_)
    rw [sum_const, card_sdiff_of_subset hsub, nsmul_eq_mul, Nat.cast_sub (card_le_card hsub)]
  have b2 : ∑ x ∈ box d n (L - R), ∑ y ∈ S', g M x y ≤ (box d n L).card * (ε / 2) := by
    refine (sum_le_sum (g := fun _ => ε / 2) fun x hx => ?_).trans ?_
    · rw [sum_shift]
      refine (le_abs_self _).trans (hF x.orb _ (disjoint_left.2 fun y hy hy' => ?_)).le
      obtain ⟨z, hz, rfl⟩ := mem_map.1 hy
      have h1 := hRF _ _ hy'
      refine hd z hz (mem_box.2 ?_)
      have h2 := nm_add (z.cell + -x.cell) x.cell
      rw [neg_add_cancel_right] at h2
      rw [mem_box] at hx
      simp only [Function.Embedding.coeFn_mk, shift] at h1
      omega
    · rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub) (by positivity)
  have b3 : (((box d n L).card : ℝ) - (box d n (L - R)).card) * T ≤ ε / (2 * (T + 1)) * (box d n L).card * T := mul_le_mul_of_nonneg_right hsh hT0
  have b4 : ε / (2 * (T + 1)) * T ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  have hc : (0 : ℝ) ≤ (box d n L).card := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right b4 hc]

end NoHallState
