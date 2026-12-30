import GMR.Poly

/-!
# Theorem 1: equal spacers with one uniformly distributed phase
-/

open MeasureTheory ComplexConjugate Filter Topology

noncomputable section

namespace GMR

theorem seen_parallel_true (A B : Scatterer) : seen A B parallel true = alt A A := by
  funext j; simp [seen, parallel, alt]

theorem seen_parallel_false (A B : Scatterer) : seen A B parallel false = alt B B := by
  funext j; simp [seen, parallel, alt]

theorem seen_alternating_true (A B : Scatterer) : seen A B alternating true = alt A B := by
  funext j; by_cases h : Even j <;> simp [seen, alternating, alt, h]

theorem seen_alternating_false (A B : Scatterer) : seen A B alternating false = alt B A := by
  funext j; by_cases h : Even j <;> simp [seen, alternating, alt, h]

theorem continuous_vec (ρ : ℕ → ℝ) (n : ℕ) : Continuous fun ω : ℂ => vec ρ ω n := by
  induction n with
  | zero => simp only [vec]; exact continuous_const
  | succ n ih =>
    simp only [vec]
    have h1 := ih.fst
    have h2 := ih.snd
    fun_prop

/-- The mean over the spacer phase as a mean over the unit circle. -/
theorem meanTEqual_eq_circleAverage {S : ℕ → Scatterer} (hU : ∀ j, (S j).Unitary)
    (hm : ∀ j, (S j).Mirror) {c : ℕ → ℂ} {κ : ℂ} (hc : ∀ j, (S j).r = c j * (‖(S j).r‖ : ℝ))
    (hc2 : ∀ j, (S j).r ^ 2 - (S j).t ^ 2 = c j ^ 2) (hκ : ∀ j, c j * c (j + 1) = κ)
    (hκ1 : ‖κ‖ = 1) (ht : ∀ j, (S j).t ≠ 0) (n : ℕ) :
    meanTEqual S (n + 1) = Real.circleAverage (fun ω =>
      (∏ j ∈ Finset.range (n + 1), (1 - ‖(S j).r‖ ^ 2)) /
        ‖(vec (fun j => ‖(S j).r‖) ω n).2‖ ^ 2) 0 1 := by
  obtain ⟨x₀, hx₀⟩ := exists_factor (z := -κ) (by rw [norm_neg, hκ1])
  have hρ : ∀ j, |‖(S j).r‖| < 1 := fun j => by
    rw [abs_of_nonneg (norm_nonneg _)]; exact (hU j).norm_r_lt (ht j)
  rw [← integral_phase_eq_circleAverage]
  have hcont : Continuous fun x : UnitAddCircle =>
      (∏ j ∈ Finset.range (n + 1), (1 - ‖(S j).r‖ ^ 2)) /
        ‖(vec (fun j => ‖(S j).r‖) (factor x) n).2‖ ^ 2 := by
    refine continuous_const.div
      ((((continuous_vec _ n).comp continuous_factor).snd.norm).pow 2) fun x => ?_
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (vec_ne_zero hρ (norm_factor x).le n))
  rw [← integral_phase_affine hcont.aestronglyMeasurable (n := 2) (by norm_num) x₀]
  unfold meanTEqual
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [stackT_mirror hU hm hc hc2 hκ hκ1 ht (norm_factor x), factor_add, hx₀, two_zsmul, factor_add]
  congr 5; ring

theorem prod_alt_odd (a b : ℝ) (n : ℕ) :
    ∏ j ∈ Finset.range (2 * n + 1), (1 - alt a b j ^ 2) =
      (1 - a ^ 2) * ((1 - a ^ 2) * (1 - b ^ 2)) ^ n := by
  induction n with
  | zero => simp [alt]
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.prod_range_succ,
      Finset.prod_range_succ, ih, alt_odd, show 2 * n + 1 + 1 = 2 * (n + 1) by ring, alt_even]
    ring

theorem prod_alt_even (a b : ℝ) (n : ℕ) :
    ∏ j ∈ Finset.range (2 * n + 1 + 1), (1 - alt a b j ^ 2) =
      ((1 - a ^ 2) * (1 - b ^ 2)) ^ (n + 1) := by
  rw [Finset.prod_range_succ, prod_alt_odd, alt_odd]; ring

/-- **Closed form (like and alternating layers).**  Mean transmission of the `N` layers
`A, B, A, …` with mirror symmetry and one uniformly distributed spacer phase; `a`, `b` are the
moduli of the reflection amplitudes, `α = artanh a`, `β = artanh b`. -/
theorem meanTEqual_alt {A B : Scatterer} (hA : A.Unitary) (hB : B.Unitary) (mA : A.Mirror)
    (mB : B.Mirror) (tA : A.t ≠ 0) (tB : B.t ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    meanTEqual (alt A B) N = 1 - ((‖A.r‖ + ‖B.r‖) *
        Real.tanh ((N - N / 2 : ℕ) * Real.artanh ‖A.r‖ + (N / 2 : ℕ) * Real.artanh ‖B.r‖) +
      (‖A.r‖ - ‖B.r‖) *
        Real.tanh ((N - N / 2 : ℕ) * Real.artanh ‖A.r‖ - (N / 2 : ℕ) * Real.artanh ‖B.r‖)) / 2 := by
  obtain ⟨cA, nA, rA, dA⟩ := Scatterer.mirror_gauge hA mA
  obtain ⟨cB, nB, rB, dB⟩ := Scatterer.mirror_gauge hB mB
  have ta : Real.tanh (Real.artanh ‖A.r‖) = ‖A.r‖ :=
    Real.tanh_artanh ⟨by linarith [norm_nonneg A.r], hA.norm_r_lt tA⟩
  have tb : Real.tanh (Real.artanh ‖B.r‖) = ‖B.r‖ :=
    Real.tanh_artanh ⟨by linarith [norm_nonneg B.r], hB.norm_r_lt tB⟩
  have all : ∀ (P : Scatterer → Prop), P A → P B → ∀ j, P (alt A B j) := by
    intro P h1 h2 j; unfold alt; split_ifs <;> assumption
  have hρ : (fun j => ‖(alt A B j).r‖) = alt ‖A.r‖ ‖B.r‖ := by
    funext j; unfold alt; split_ifs <;> rfl
  have hρ' : ∀ j, ‖(alt A B j).r‖ = alt ‖A.r‖ ‖B.r‖ j := fun j => congrFun hρ j
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have key := meanTEqual_eq_circleAverage (S := alt A B) (c := alt cA cB) (κ := cA * cB)
    (all _ hA hB) (all _ mA mB)
    (fun j => by unfold alt; split_ifs <;> assumption)
    (fun j => by unfold alt; split_ifs <;> assumption)
    (fun j => by
      by_cases h : Even j
      · simp [alt, h, Nat.even_add_one]
      · simp [alt, h, Nat.even_add_one, mul_comm])
    (by rw [norm_mul, nA, nB, one_mul]) (all (fun S => S.t ≠ 0) tA tB) M
  rw [key]
  simp only [hρ']
  set α := Real.artanh ‖A.r‖ with hα
  set β := Real.artanh ‖B.r‖ with hβ
  rw [← ta, ← tb]
  rcases Nat.even_or_odd' M with ⟨n, rfl | rfl⟩
  · -- `2n + 1` layers
    simp only [prod_alt_odd]
    rw [mean_odd α β n]
    have h1 : (2 * n + 1) / 2 = n := by omega
    have h2 : 2 * n + 1 - (2 * n + 1) / 2 = n + 1 := by omega
    rw [h2, h1]; push_cast; ring
  · -- `2n + 2` layers
    simp only [prod_alt_even]
    rw [mean_even α β n]
    have h1 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
    have h2 : 2 * n + 1 + 1 - (2 * n + 1 + 1) / 2 = n + 1 := by omega
    rw [h2, h1]; push_cast; ring

/-- Mean transmission of `N` equal layers. -/
theorem meanTEqual_like {A : Scatterer} (hA : A.Unitary) (mA : A.Mirror) (tA : A.t ≠ 0)
    {N : ℕ} (hN : 1 ≤ N) :
    meanTEqual (alt A A) N = 1 - ‖A.r‖ * Real.tanh (N * Real.artanh ‖A.r‖) := by
  rw [meanTEqual_alt hA hA mA mA tA tA hN]
  have h : ((N - N / 2 : ℕ) : ℝ) + ((N / 2 : ℕ) : ℝ) = N := by
    rw [← Nat.cast_add]; congr 1; omega
  rw [← add_mul, h]; ring

theorem tanh_add_tanh (x y : ℝ) :
    Real.tanh x + Real.tanh y = 2 * Real.sinh (x + y) / (Real.cosh (x + y) + Real.cosh (x - y)) := by
  have h1 := (Real.cosh_pos x).ne'
  have h2 := (Real.cosh_pos y).ne'
  have h3 : Real.cosh (x + y) + Real.cosh (x - y) = 2 * (Real.cosh x * Real.cosh y) := by
    rw [Real.cosh_add, Real.cosh_sub]; ring
  rw [h3, Real.sinh_add, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  field_simp

theorem conductanceEqual_parallel {A B : Scatterer} (hA : A.Unitary) (hB : B.Unitary)
    (mA : A.Mirror) (mB : B.Mirror) (tA : A.t ≠ 0) (tB : B.t ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    conductanceEqual A B parallel N =
      2 - ‖A.r‖ * Real.tanh (N * Real.artanh ‖A.r‖) - ‖B.r‖ * Real.tanh (N * Real.artanh ‖B.r‖) := by
  rw [conductanceEqual, Fintype.sum_bool, seen_parallel_true, seen_parallel_false,
    meanTEqual_like hA mA tA hN, meanTEqual_like hB mB tB hN]
  ring

/-- `(c₁, c₂)` of the paper: `(1, 1)` for even `N`, `(cosh d, cosh s)` for odd `N`. -/
def cc (N : ℕ) (x : ℝ) : ℝ := if Even N then 1 else Real.cosh x

theorem cc_eq (N : ℕ) (x : ℝ) : cc N x = Real.cosh ((((N - N / 2 : ℕ) : ℝ) - ((N / 2 : ℕ) : ℝ)) * x) := by
  unfold cc
  split_ifs with h
  · have : N - N / 2 = N / 2 := by obtain ⟨k, rfl⟩ := h; omega
    rw [this]; simp
  · have : N - N / 2 = N / 2 + 1 := by
      obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.1 h; omega
    rw [this]; push_cast; ring_nf

theorem conductanceEqual_alternating {A B : Scatterer} (hA : A.Unitary) (hB : B.Unitary)
    (mA : A.Mirror) (mB : B.Mirror) (tA : A.t ≠ 0) (tB : B.t ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    conductanceEqual A B alternating N = 2 -
      ((‖A.r‖ + ‖B.r‖) * Real.sinh (N * (Real.artanh ‖A.r‖ + Real.artanh ‖B.r‖)) /
          (Real.cosh (N * (Real.artanh ‖A.r‖ + Real.artanh ‖B.r‖)) +
            cc N (Real.artanh ‖A.r‖ - Real.artanh ‖B.r‖)) +
        (‖A.r‖ - ‖B.r‖) * Real.sinh (N * (Real.artanh ‖A.r‖ - Real.artanh ‖B.r‖)) /
          (Real.cosh (N * (Real.artanh ‖A.r‖ - Real.artanh ‖B.r‖)) +
            cc N (Real.artanh ‖A.r‖ + Real.artanh ‖B.r‖))) := by
  rw [conductanceEqual, Fintype.sum_bool, seen_alternating_true, seen_alternating_false,
    meanTEqual_alt hA hB mA mB tA tB hN, meanTEqual_alt hB hA mB mA tB tA hN, cc_eq, cc_eq]
  set a := ‖A.r‖
  set b := ‖B.r‖
  set α := Real.artanh a
  set β := Real.artanh b
  have h : ((N - N / 2 : ℕ) : ℝ) + ((N / 2 : ℕ) : ℝ) = N := by
    rw [← Nat.cast_add]; congr 1; omega
  set m : ℝ := ((N - N / 2 : ℕ) : ℝ)
  set n : ℝ := ((N / 2 : ℕ) : ℝ)
  have e1 := tanh_add_tanh (m * α + n * β) (m * β + n * α)
  have e2 := tanh_add_tanh (m * α - n * β) (-(m * β - n * α))
  rw [Real.tanh_neg] at e2
  rw [show m * α + n * β + (m * β + n * α) = N * (α + β) by rw [← h]; ring,
    show m * α + n * β - (m * β + n * α) = (m - n) * (α - β) by ring] at e1
  rw [show m * α - n * β + -(m * β - n * α) = N * (α - β) by rw [← h]; ring,
    show m * α - n * β - -(m * β - n * α) = (m - n) * (α + β) by ring] at e2
  linear_combination (-(a + b) / 2) * e1 - ((a - b) / 2) * e2

/-- The parallel state in the form in which it is compared with the alternating state. -/
theorem parallel_form (a b α β : ℝ) (N : ℕ) :
    a * Real.tanh (N * α) + b * Real.tanh (N * β) =
      ((a + b) * Real.sinh (N * (α + β)) + (a - b) * Real.sinh (N * (α - β))) /
        (Real.cosh (N * (α + β)) + Real.cosh (N * (α - β))) := by
  have e1 := tanh_add_tanh (N * α) (N * β)
  have e2 := tanh_add_tanh (N * α) (-(N * β))
  rw [Real.tanh_neg] at e2
  rw [← mul_add, ← mul_sub] at e1
  rw [show (N : ℝ) * α + -(N * β) = N * (α - β) by ring,
    show (N : ℝ) * α - -(N * β) = N * (α + β) by ring] at e2
  rw [add_comm (Real.cosh (N * (α - β)))] at e2
  rw [add_div]
  linear_combination ((a + b) / 2) * e1 + ((a - b) / 2) * e2

/-- **Theorem 1, formula for the gap.** -/
theorem gap_formula {A B : Scatterer} (hA : A.Unitary) (hB : B.Unitary)
    (mA : A.Mirror) (mB : B.Mirror) (tA : A.t ≠ 0) (tB : B.t ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    let a := ‖A.r‖; let b := ‖B.r‖
    let s := Real.artanh a + Real.artanh b; let d := Real.artanh a - Real.artanh b
    conductanceEqual A B parallel N - conductanceEqual A B alternating N =
      (a + b) * Real.sinh (N * s) *
          (1 / (Real.cosh (N * s) + cc N d) - 1 / (Real.cosh (N * s) + Real.cosh (N * d))) +
        (a - b) * Real.sinh (N * d) *
          (1 / (Real.cosh (N * d) + cc N s) - 1 / (Real.cosh (N * s) + Real.cosh (N * d))) := by
  intro a b s d
  rw [conductanceEqual_parallel hA hB mA mB tA tB hN,
    conductanceEqual_alternating hA hB mA mB tA tB hN]
  have := parallel_form a b (Real.artanh a) (Real.artanh b) N
  linear_combination -this

/-- **Theorem 1, the parallel state conducts strictly better.** -/
theorem gap_pos {A B : Scatterer} (hA : A.Unitary) (hB : B.Unitary)
    (mA : A.Mirror) (mB : B.Mirror) (tA : A.t ≠ 0) (tB : B.t ≠ 0) (hab : ‖A.r‖ ≠ ‖B.r‖)
    {N : ℕ} (hN : 2 ≤ N) :
    conductanceEqual A B alternating N < conductanceEqual A B parallel N := by
  have hg := gap_formula hA hB mA mB tA tB (N := N) (by omega)
  simp only at hg
  have la := hA.norm_r_lt tA
  have lb := hB.norm_r_lt tB
  have a0 := norm_nonneg A.r
  have b0 := norm_nonneg B.r
  set a := ‖A.r‖
  set b := ‖B.r‖
  have ia : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, la⟩
  have ib : b ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, lb⟩
  have ha0 : 0 ≤ Real.artanh a := Real.artanh_nonneg a0
  have hb0 : 0 ≤ Real.artanh b := Real.artanh_nonneg b0
  set s := Real.artanh a + Real.artanh b with hs
  set d := Real.artanh a - Real.artanh b with hd
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hsd : |d| ≤ s := by rw [abs_le]; constructor <;> linarith
  have hd0 : d ≠ 0 := by
    intro e
    exact hab (Real.artanh_injOn ia ib (by linarith))
  have hs0 : 0 < s := lt_of_lt_of_le (abs_pos.2 hd0) hsd
  have habpos : 0 < a + b := by
    rcases a0.lt_or_eq with h | h
    · linarith
    · rcases b0.lt_or_eq with h' | h'
      · linarith
      · exact absurd (h.symm.trans h') hab
  -- `(a - b) sinh (N d) > 0`
  have h2 : 0 < (a - b) * Real.sinh (N * d) := by
    rcases lt_or_gt_of_ne hab with h | h
    · have hd' : d < 0 := by
        have := Real.artanh_lt_artanh ia.1 ib.2 h; linarith
      exact mul_pos_of_neg_of_neg (by linarith) (Real.sinh_neg_iff.2 (by nlinarith))
    · have hd' : 0 < d := by
        have := Real.artanh_lt_artanh ib.1 ia.2 h; linarith
      exact mul_pos (by linarith) (Real.sinh_pos_iff.2 (by nlinarith))
  have h1 : 0 < (a + b) * Real.sinh (N * s) :=
    mul_pos habpos (Real.sinh_pos_iff.2 (by nlinarith))
  have grow : ∀ x : ℝ, x ≠ 0 → cc N x < Real.cosh (N * x) := by
    intro x hx
    unfold cc
    split_ifs
    · exact Real.one_lt_cosh.2 (mul_ne_zero (by linarith) hx)
    · rw [Real.cosh_lt_cosh, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ N)]
      nlinarith [abs_pos.2 hx]
  have cpos : ∀ x : ℝ, 0 < cc N x := by
    intro x; unfold cc; split_ifs
    · exact one_pos
    · exact Real.cosh_pos x
  have k1 : 0 < 1 / (Real.cosh (N * s) + cc N d) - 1 / (Real.cosh (N * s) + Real.cosh (N * d)) := by
    rw [sub_pos]
    exact one_div_lt_one_div_of_lt (add_pos (Real.cosh_pos _) (cpos d)) (by linarith [grow d hd0])
  have k2 : 0 < 1 / (Real.cosh (N * d) + cc N s) - 1 / (Real.cosh (N * s) + Real.cosh (N * d)) := by
    rw [sub_pos]
    exact one_div_lt_one_div_of_lt (add_pos (Real.cosh_pos _) (cpos s))
      (by linarith [grow s hs0.ne'])
  have := add_pos (mul_pos h1 k1) (mul_pos h2 k2)
  linarith

/-! ### Many layers -/

theorem tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have h1 : ∀ x : ℝ, 1 - 2 * Real.exp (-(2 * x)) ≤ Real.tanh x := by
    intro x
    rw [Real.tanh_eq, le_div_iff₀ (by positivity)]
    have e1 : Real.exp (-(2 * x)) * Real.exp x = Real.exp (-x) := by rw [← Real.exp_add]; congr 1; ring
    have := mul_pos (Real.exp_pos (-(2 * x))) (Real.exp_pos (-x))
    nlinarith
  have h2 : Tendsto (fun x : ℝ => 1 - 2 * Real.exp (-(2 * x))) atTop (𝓝 1) := by
    have h3 : Tendsto (fun x : ℝ => Real.exp (-(2 * x))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
    simpa using (h3.const_mul 2).const_sub 1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds h1
    fun x => (Real.tanh_lt_one x).le

theorem tendsto_mul_tanh {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) :
    Tendsto (fun N : ℕ => a * Real.tanh (N * Real.artanh a)) atTop (𝓝 a) := by
  rcases h0.lt_or_eq with h | h
  · have h2 : Tendsto (fun N : ℕ => (N : ℝ) * Real.artanh a) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (Real.artanh_pos ⟨h, h1⟩)
    simpa using (tendsto_tanh_atTop.comp h2).const_mul a
  · rw [← h]; simp

/-- **Theorem 1, many layers, parallel state.** -/
theorem tendsto_parallel {A B : Scatterer} (hA : A.Unitary) (hB : B.Unitary)
    (mA : A.Mirror) (mB : B.Mirror) (tA : A.t ≠ 0) (tB : B.t ≠ 0) :
    Tendsto (conductanceEqual A B parallel) atTop (𝓝 (2 - ‖A.r‖ - ‖B.r‖)) := by
  have h := ((tendsto_mul_tanh (norm_nonneg A.r) (hA.norm_r_lt tA)).const_sub 2).sub
    (tendsto_mul_tanh (norm_nonneg B.r) (hB.norm_r_lt tB))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (conductanceEqual_parallel hA hB mA mB tA tB hN).symm

theorem tendsto_half : Tendsto (fun N : ℕ => ((N / 2 : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (Nat.tendsto_div_const_atTop two_ne_zero)

theorem half_le (N : ℕ) : ((N / 2 : ℕ) : ℝ) ≤ ((N - N / 2 : ℕ) : ℝ) ∧
    ((N - N / 2 : ℕ) : ℝ) ≤ ((N / 2 : ℕ) : ℝ) + 1 := by
  constructor
  · exact_mod_cast (by omega : N / 2 ≤ N - N / 2)
  · exact_mod_cast (by omega : N - N / 2 ≤ N / 2 + 1)

theorem tendsto_alternating_aux {A B : Scatterer} (hA : A.Unitary) (hB : B.Unitary)
    (mA : A.Mirror) (mB : B.Mirror) (tA : A.t ≠ 0) (tB : B.t ≠ 0) (hab : ‖B.r‖ ≤ ‖A.r‖) :
    Tendsto (conductanceEqual A B alternating) atTop (𝓝 (2 - 2 * ‖A.r‖)) := by
  have la := hA.norm_r_lt tA
  have lb := hB.norm_r_lt tB
  have a0 := norm_nonneg A.r
  have b0 := norm_nonneg B.r
  have ha0 : 0 ≤ Real.artanh ‖A.r‖ := Real.artanh_nonneg a0
  have hb0 : 0 ≤ Real.artanh ‖B.r‖ := Real.artanh_nonneg b0
  have main : Tendsto (fun N : ℕ => 2 -
      ((‖A.r‖ + ‖B.r‖) * (Real.tanh ((N - N / 2 : ℕ) * Real.artanh ‖A.r‖ + (N / 2 : ℕ) * Real.artanh ‖B.r‖)
        + Real.tanh ((N - N / 2 : ℕ) * Real.artanh ‖B.r‖ + (N / 2 : ℕ) * Real.artanh ‖A.r‖)) +
      (‖A.r‖ - ‖B.r‖) * (Real.tanh ((N - N / 2 : ℕ) * Real.artanh ‖A.r‖ - (N / 2 : ℕ) * Real.artanh ‖B.r‖)
        + Real.tanh (-((N - N / 2 : ℕ) * Real.artanh ‖B.r‖ - (N / 2 : ℕ) * Real.artanh ‖A.r‖)))) / 2)
      atTop (𝓝 (2 - ((‖A.r‖ + ‖B.r‖) * (1 + 1) + (‖A.r‖ - ‖B.r‖) * (1 + 1)) / 2)) := by
    have first : Tendsto (fun N : ℕ => (‖A.r‖ + ‖B.r‖) *
        (Real.tanh ((N - N / 2 : ℕ) * Real.artanh ‖A.r‖ + (N / 2 : ℕ) * Real.artanh ‖B.r‖)
        + Real.tanh ((N - N / 2 : ℕ) * Real.artanh ‖B.r‖ + (N / 2 : ℕ) * Real.artanh ‖A.r‖))) atTop
        (𝓝 ((‖A.r‖ + ‖B.r‖) * (1 + 1))) := by
      rcases a0.lt_or_eq with h | h
      · have hpos := Real.artanh_pos ⟨h, la⟩
        have ht := tendsto_half.atTop_mul_const hpos
        refine ((tendsto_tanh_atTop.comp (tendsto_atTop_mono (fun N => ?_) ht)).add
          (tendsto_tanh_atTop.comp (tendsto_atTop_mono (fun N => ?_) ht))).const_mul _
        · have := (half_le N).1
          have h3 : (0 : ℝ) ≤ ((N / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith [mul_le_mul_of_nonneg_right this ha0, mul_nonneg h3 hb0]
        · have h3 : (0 : ℝ) ≤ ((N - N / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith [mul_nonneg h3 hb0]
      · have hb : ‖B.r‖ = 0 := le_antisymm (by rw [h]; exact hab) b0
        rw [← h, hb]; simp
    have second : Tendsto (fun N : ℕ => (‖A.r‖ - ‖B.r‖) *
        (Real.tanh ((N - N / 2 : ℕ) * Real.artanh ‖A.r‖ - (N / 2 : ℕ) * Real.artanh ‖B.r‖)
        + Real.tanh (-((N - N / 2 : ℕ) * Real.artanh ‖B.r‖ - (N / 2 : ℕ) * Real.artanh ‖A.r‖)))) atTop
        (𝓝 ((‖A.r‖ - ‖B.r‖) * (1 + 1))) := by
      rcases hab.lt_or_eq with h | h
      · have hd : 0 < Real.artanh ‖A.r‖ - Real.artanh ‖B.r‖ :=
          sub_pos.2 (Real.artanh_lt_artanh (by linarith) la h)
        have ht := tendsto_half.atTop_mul_const hd
        have ht' := tendsto_atTop_add_const_right atTop (-Real.artanh ‖B.r‖) ht
        refine ((tendsto_tanh_atTop.comp (tendsto_atTop_mono (fun N => ?_) ht)).add
          (tendsto_tanh_atTop.comp (tendsto_atTop_mono (fun N => ?_) ht'))).const_mul _
        · nlinarith [mul_le_mul_of_nonneg_right (half_le N).1 ha0]
        · nlinarith [mul_le_mul_of_nonneg_right (half_le N).2 hb0]
      · rw [h]; simp
    exact ((first.add second).div_const 2).const_sub 2
  have e : 2 - ((‖A.r‖ + ‖B.r‖) * (1 + 1) + (‖A.r‖ - ‖B.r‖) * (1 + 1)) / 2 = 2 - 2 * ‖A.r‖ := by ring
  rw [e] at main
  refine main.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [conductanceEqual, Fintype.sum_bool, seen_alternating_true, seen_alternating_false,
    meanTEqual_alt hA hB mA mB tA tB hN, meanTEqual_alt hB hA mB mA tB tA hN, Real.tanh_neg]
  ring

theorem alternating_swap (A B : Scatterer) (N : ℕ) :
    conductanceEqual A B alternating N = conductanceEqual B A alternating N := by
  simp only [conductanceEqual, Fintype.sum_bool, seen_alternating_true, seen_alternating_false]
  exact add_comm _ _

/-- **Theorem 1, many layers, alternating state.** -/
theorem tendsto_alternating {A B : Scatterer} (hA : A.Unitary) (hB : B.Unitary)
    (mA : A.Mirror) (mB : B.Mirror) (tA : A.t ≠ 0) (tB : B.t ≠ 0) :
    Tendsto (conductanceEqual A B alternating) atTop (𝓝 (2 - 2 * max ‖A.r‖ ‖B.r‖)) := by
  rcases le_total ‖B.r‖ ‖A.r‖ with h | h
  · rw [max_eq_left h]; exact tendsto_alternating_aux hA hB mA mB tA tB h
  · rw [max_eq_right h]
    exact (tendsto_alternating_aux hB hA mB mA tB tA h).congr fun N => alternating_swap B A N

end GMR
