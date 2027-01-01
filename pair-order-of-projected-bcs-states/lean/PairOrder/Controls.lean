import PairOrder.Final

/-!
# The statement without any premise, and controls that must fail

* In the Fock space on the torus the operators exist, so the theorem is not empty; the d-wave state as an example.
* Without doping (`δ = 0`) the order is gone: the same quantity is at most `8 d ^ 2 V`, not of the size `V ^ 2`.
* Without pairs it is zero, and it is never larger than `2 d ^ 2 V ^ 2` (`no_order_without_pairs`, `order_le`).
-/

open Finset Filter Topology

namespace PairOrder

/-- The annihilation operators of the Fock space on a finite set of sites. -/
noncomputable def fock (Λ : Type*) [Fintype Λ] [DecidableEq Λ] (i : Λ × Bool) :
    EuclideanSpace ℂ (Finset (Λ × Bool)) →L[ℂ] EuclideanSpace ℂ (Finset (Λ × Bool)) :=
  ann (fun j => (Fintype.equivFin (Λ × Bool) j : ℕ)) i

/-- The vacuum of the Fock space. -/
noncomputable def fockVac (Λ : Type*) [Fintype Λ] [DecidableEq Λ] : EuclideanSpace ℂ (Finset (Λ × Bool)) :=
  EuclideanSpace.single ∅ 1

/-- **The d-wave state on the square lattice**: pair function `1` on horizontal and `-1` on vertical edges, every doping
`0 < δ < 1`, in the Fock space, without any premise. -/
theorem d_wave_order {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : 0 < order 2 δ ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
    let V : ℝ := Fintype.card (Torus 2 m)
    let T := creator (fock (Torus 2 m)) (torusPair ![1, -1] m)
    let ψ := pairState T (fockVac (Torus 2 m)) ⌊(1 - δ) * V / 2⌋₊
    ψ ≠ 0 ∧ order 2 δ * V ^ 2 ≤ mean (T * star T) ψ := by
  obtain ⟨a, m₀, hm⟩ := order_at_every_doping 2 ![1, -1] (by intro i; fin_cases i <;> simp) δ h0 h1
  exact ⟨a, m₀, fun m h => hm m h _ _ _ electrons_ref⟩

section Full

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]
variable {c : Λ × Bool → H →L[ℂ] H} {vac : H} (he : Electrons c vac)
include he

omit [FiniteDimensional ℂ H] in
/-- The states of degree `n` have `n` electrons. -/
theorem sum_occ {n : ℕ} {v : H} (hv : v ∈ deg c vac n) :
    ∑ i, star (c i) (c i v) = (n : ℂ) • v := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨l, rfl, rfl⟩ := hv
    induction l with
    | nil => simp [word, he.vac_zero]
    | cons j l ih =>
      change ∑ i, star (c i) (c i (star (c j) (word c vac l))) = ((l.length + 1 : ℕ) : ℂ) • star (c j) (word c vac l)
      have e : ∀ i, star (c i) (c i (star (c j) (word c vac l)))
          = (if i = j then star (c j) (word c vac l) else 0)
            + star (c j) (star (c i) (c i (word c vac l))) := by
        intro i
        have s := congrArg (fun T : H →L[ℂ] H => T (c i (word c vac l))) (he.ss i j)
        simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.neg_apply] at s
        rw [he.c_star_apply, map_sub, s, sub_neg_eq_add]
        congr 1
        split_ifs with h
        · rw [h, one_smul]
        · rw [zero_smul, map_zero]
      rw [sum_congr rfl fun i _ => e i, sum_add_distrib, ← map_sum, ih, map_smul]
      simp only [sum_ite_eq', mem_univ, if_true]
      push_cast
      rw [add_smul, one_smul, add_comm]
  | zero => simp
  | add v w _ _ hv hw => simp only [map_add, sum_add_distrib, hv, hw, smul_add]
  | smul r v _ hv => simp only [map_smul, ← smul_sum, hv, smul_comm r]

omit [FiniteDimensional ℂ H] in
/-- At most one electron on a site. -/
theorem site_le {v : H} (hv : v ∈ noDouble c) (x : Λ) :
    ‖c (x, true) v‖ ^ 2 + ‖c (x, false) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have hne : (x, true) ≠ (x, false) := by simp
  have h0 : c (x, true) (c (x, false) v) = 0 := by
    have e : star (c (x, true) * c (x, false)) * (c (x, true) * c (x, false))
        = occ c (x, true) * occ c (x, false) := by
      rw [star_mul, mul_assoc, ← mul_assoc (star (c (x, true)))]
      change star (c (x, false)) * (occ c (x, true) * c (x, false)) = _
      rw [(he.occ_comm_c hne).eq, ← mul_assoc]
      exact (he.occ_comm hne.symm).eq
    have h1 := re_inner_star_mul (c (x, true) * c (x, false)) v
    rw [e, mem_noDouble.mp hv x, inner_zero_right, Complex.zero_re] at h1
    have h2 : ‖(c (x, true) * c (x, false)) v‖ = 0 := by
      have := h1.symm; exact pow_eq_zero_iff two_ne_zero |>.mp this
    exact norm_eq_zero.mp h2
  have h1 := he.normSq_add (x, true) v
  have h2 := he.normSq_add (x, true) (c (x, false) v)
  have h3 : star (c (x, true)) (c (x, false) v) = -(c (x, false) (star (c (x, true)) v)) :=
    congrArg (fun T : H →L[ℂ] H => T v) (he.sc hne)
  have h4 : ‖c (x, false) (star (c (x, true)) v)‖ ≤ ‖star (c (x, true)) v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (he.norm_c_le _))
  rw [h0, norm_zero, h3, norm_neg] at h2
  have h5 : ‖c (x, false) (star (c (x, true)) v)‖ ^ 2 ≤ ‖star (c (x, true)) v‖ ^ 2 := by gcongr
  linarith

omit [FiniteDimensional ℂ H] in
/-- More electrons than sites: impossible without a doubly occupied site. -/
theorem eq_zero_of_full {n : ℕ} {v : H} (hv : v ∈ deg c vac n) (hP : v ∈ noDouble c)
    (hn : Fintype.card Λ < n) : v = 0 := by
  have h1 := congrArg (fun u => (inner ℂ v u).re) (sum_occ he hv)
  have h2 : ∀ i, (inner ℂ v (star (c i) (c i v))).re = ‖c i v‖ ^ 2 := fun i => re_inner_star_mul (c i) v
  simp only [inner_sum, Complex.re_sum, h2, inner_smul_right] at h1
  have h3 : ((n : ℂ) * inner ℂ v v).re = n * ‖v‖ ^ 2 := by
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    congr 1; exact inner_self_eq_norm_sq (𝕜 := ℂ) v
  rw [h3, Fintype.sum_prod_type] at h1
  have h4 : ∑ x : Λ, ∑ b : Bool, ‖c (x, b) v‖ ^ 2 ≤ Fintype.card Λ * ‖v‖ ^ 2 := by
    calc _ ≤ ∑ _x : Λ, ‖v‖ ^ 2 := sum_le_sum fun x _ => by rw [Fintype.sum_bool]; exact site_le he hP x
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  rw [h1] at h4
  have h5 : (Fintype.card Λ : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have h6 : ‖v‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖v‖]) (sq_nonneg _)
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h6)

/-- When no further pair fits, the pair order is at most of the size of the volume. -/
theorem order_le_of_full {g : Λ → Λ → ℂ} {G : ℝ} (hr : ∀ x, ∑ y, ‖g x y‖ ≤ G) (hc : ∀ y, ∑ x, ‖g x y‖ ≤ G)
    {k : ℕ} (hk : Fintype.card Λ < 2 * (k + 1)) :
    mean (creator c g * star (creator c g)) (pairState (creator c g) vac k) ≤ 2 * Fintype.card Λ * G ^ 2 := by
  have hC := he.norm_comm_creator_le hr hc
  by_cases h0 : pairState (creator c g) vac k = 0
  · rw [h0, mean]; simp only [map_zero, inner_zero_left, Complex.zero_re, zero_div]
    exact (norm_nonneg _).trans hC
  have h1 : pairState (creator c g) vac (k + 1) = 0 := by
    refine eq_zero_of_full he (n := 2 * (k + 1)) ?_ ?_ hk
    · rw [pairState, he.creator_pow_vac, ← Complex.coe_smul]
      exact Submodule.smul_mem _ _ (deg_pow he g (k + 1))
    · rw [he.pairState_creator]; exact gutz_mem _
  have h2 := gain_succ (creator c g) vac k
  have h3 : gain (creator c g) vac (k + 1) = 0 := by
    simp [gain, weight, h1]
  have h4 := neg_le_mean hC h0
  linarith

end Full

/-- **Control: doping is needed.** At `δ = 0` (one electron on every site) the order falls below every multiple of
`V ^ 2`. So the statement is false for `δ = 0`. -/
theorem no_order_without_doping {d : ℕ} [NeZero d] {γ : Fin d → ℂ} (hγ : ∀ i, ‖γ i‖ = 1) {a : ℝ} (ha : 0 < a) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      let V : ℝ := Fintype.card (Torus d m)
      let T := creator (fock (Torus d m)) (torusPair γ m)
      mean (T * star T) (pairState T (fockVac (Torus d m)) ⌊(1 - 0) * V / 2⌋₊) < a * V ^ 2 := by
  have t1 : Tendsto (fun m : ℕ => (2 : ℝ) ^ m) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (t1.eventually_gt_atTop (2 * (2 * d : ℝ) ^ 2 / a))
  refine ⟨m₀, fun m hm => ?_⟩
  have hd : 1 ≤ d := NeZero.pos d
  have hcard : Fintype.card (Torus d m) = 2 ^ (d * m) :=
    (Fintype.card_congr (rollEquiv m)).symm.trans (card_box d (d * m))
  have hrow : ∀ x, ∑ y, ‖torusPair γ m x y‖ ≤ 2 * d :=
    sum_edges_le _ Function.injective_id fun i => (hγ i).le
  have hcol : ∀ y, ∑ x, ‖torusPair γ m x y‖ ≤ 2 * d := fun y => by
    refine le_trans (le_of_eq ?_) (hrow y)
    exact sum_congr rfl fun x _ => by rw [torusPair, edges_symm]
  intro V T
  have hV : (2 : ℝ) ^ m ≤ V := by
    change (2 : ℝ) ^ m ≤ ((Fintype.card (Torus d m) : ℕ) : ℝ)
    rw [hcard]; push_cast
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left m hd)
  have hVp : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hk : Fintype.card (Torus d m) < 2 * (⌊(1 - 0) * V / 2⌋₊ + 1) := by
    have f2 := Nat.lt_floor_add_one ((1 - 0) * V / 2)
    generalize ⌊(1 - 0) * V / 2⌋₊ = n at f2 ⊢
    have h : ((Fintype.card (Torus d m) : ℕ) : ℝ) < ((2 * (n + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      change V < _
      linarith
    exact Nat.cast_lt.mp h
  refine lt_of_le_of_lt (order_le_of_full (electrons_ref (Λ := Torus d m)) hrow hcol hk) ?_
  change 2 * V * (2 * d : ℝ) ^ 2 < a * V ^ 2
  have h1 := (div_lt_iff₀ ha).mp (lt_of_lt_of_le (hm₀ m hm) hV)
  nlinarith

end PairOrder

#print axioms PairOrder.order_at_every_doping
#print axioms PairOrder.d_wave_order
#print axioms PairOrder.Electrons.pair_order_of_weights
#print axioms PairOrder.no_order_without_doping
