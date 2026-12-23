import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-! # Large inverse temperature in finite dimension

`H` real symmetric, `Q`, `Q0` symmetric projections.  Traces `Tr Q e^{-βH}` for `β → ∞` give the lowest eigenvalue on the range of `Q`. -/

open Matrix Finset Filter Topology

namespace PG

variable {m : Type} [Fintype m] [DecidableEq m]

/-- Diagonal form of a real symmetric matrix. -/
theorem exists_diag {H : Matrix m m ℝ} (hH : H.IsSymm) :
    ∃ (V : Matrix m m ℝ) (l : m → ℝ), V * Vᵀ = 1 ∧ Vᵀ * V = 1 ∧ H = V * diagonal l * Vᵀ := by
  have hh : H.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hH
  have hst : star (hh.eigenvectorUnitary : Matrix m m ℝ) = (hh.eigenvectorUnitary : Matrix m m ℝ)ᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  refine ⟨hh.eigenvectorUnitary, hh.eigenvalues, ?_, ?_, ?_⟩
  · rw [← hst]; exact Unitary.coe_mul_star_self hh.eigenvectorUnitary
  · rw [← hst]; exact Unitary.coe_star_mul_self hh.eigenvectorUnitary
  · rw [← hst]
    have h := hh.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply] using h

theorem exp_diag {V : Matrix m m ℝ} {l : m → ℝ} (h1 : V * Vᵀ = 1) (s : ℝ) :
    NormedSpace.exp (s • (V * diagonal l * Vᵀ)) = V * diagonal (fun i => Real.exp (s * l i)) * Vᵀ := by
  have hinv : V⁻¹ = Vᵀ := Matrix.inv_eq_right_inv h1
  have hu : IsUnit V := (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse h1)
  have e : s • (V * diagonal l * Vᵀ) = V * diagonal (fun i => s * l i) * V⁻¹ := by
    rw [hinv, ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]; rfl
  rw [e, Matrix.exp_conj _ _ hu, Matrix.exp_diagonal, hinv]
  congr 3
  funext i
  rw [Pi.exp_def, Real.exp_eq_exp_ℝ]

/-- `Tr Q V D Vᵀ = ∑_i D_i |Q v_i|²`. -/
theorem trace_diag {Q V : Matrix m m ℝ} (hQ : Q.IsSymm) (hQ2 : Q * Q = Q) (D : m → ℝ) :
    trace (Q * (V * diagonal D * Vᵀ)) = ∑ i, D i * ∑ j, (Q * V) j i ^ 2 := by
  have e : trace (Q * (V * diagonal D * Vᵀ)) = trace (diagonal D * ((Q * V)ᵀ * (Q * V))) := by
    rw [transpose_mul, hQ.eq]
    calc trace (Q * (V * diagonal D * Vᵀ)) = trace (Q * V * (diagonal D * Vᵀ)) := by simp only [mul_assoc]
      _ = trace (diagonal D * Vᵀ * (Q * V)) := trace_mul_comm _ _
      _ = trace (diagonal D * Vᵀ * (Q * Q * V)) := by rw [hQ2]
      _ = _ := by simp only [mul_assoc]
  rw [e]
  simp only [trace, diag_apply, diagonal_mul, mul_apply (M := (Q * V)ᵀ), transpose_apply, sq]

/-- **Lowest eigenvalue from traces.**  If `Tr Q e^{-βH} ≤ K Tr Q0 e^{-βH}` for all `β > 0` and `Q ≠ 0`, then the range of `Q0` contains
an eigenvector of `H` whose eigenvalue is a lower bound of `H` on the range of `Q`. -/
theorem lowest_of_traces {H Q Q0 : Matrix m m ℝ} (hH : H.IsSymm) (hQ : Q.IsSymm) (hQ2 : Q * Q = Q) (hne : Q ≠ 0)
    (hQ0 : Q0.IsSymm) (hQ02 : Q0 * Q0 = Q0) (hcomm : Q0 * H = H * Q0) (K : ℝ)
    (htr : ∀ β : ℝ, 0 < β → trace (Q * NormedSpace.exp (-β • H)) ≤ K * trace (Q0 * NormedSpace.exp (-β • H))) :
    ∃ (E0 : ℝ) (u : m → ℝ), u ≠ 0 ∧ Q0 *ᵥ u = u ∧ H *ᵥ u = E0 • u ∧ ∀ v, Q *ᵥ v = v → E0 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v) := by
  obtain ⟨V, l, h1, h2, hd⟩ := exists_diag hH
  let a : m → ℝ := fun i => ∑ j, (Q * V) j i ^ 2
  let a0 : m → ℝ := fun i => ∑ j, (Q0 * V) j i ^ 2
  have ha : ∀ i, 0 ≤ a i := fun i => sum_nonneg fun j _ => sq_nonneg _
  have ha0 : ∀ i, 0 ≤ a0 i := fun i => sum_nonneg fun j _ => sq_nonneg _
  have key : ∀ β : ℝ, 0 < β → ∑ i, Real.exp (-β * l i) * a i ≤ K * ∑ i, Real.exp (-β * l i) * a0 i := by
    intro β hβ
    have := htr β hβ
    rw [hd, exp_diag h1, trace_diag hQ hQ2, trace_diag hQ0 hQ02] at this
    exact this
  have hz : ∀ i, a i = 0 → ∀ j, (Q * V) j i = 0 := fun i h j => by
    have := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ((Q * V) j i))).1 h j (mem_univ _)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have hz0 : ∀ i, a0 i ≠ 0 → ∃ j, (Q0 * V) j i ≠ 0 := fun i h => by
    by_contra hc; push Not at hc
    exact h (sum_eq_zero fun j _ => by rw [hc j]; ring)
  -- some eigenvector meets `Q`
  obtain ⟨i1, hi1⟩ : ∃ i, a i ≠ 0 := by
    by_contra hc; push Not at hc
    apply hne
    have : Q * V = 0 := by ext j i; exact hz i (hc i) j
    calc Q = Q * (V * Vᵀ) := by rw [h1, mul_one]
      _ = 0 := by rw [← mul_assoc, this, zero_mul]
  have pos1 : ∀ β : ℝ, 0 < ∑ i, Real.exp (-β * l i) * a i := fun β =>
    sum_pos' (fun i _ => mul_nonneg (Real.exp_pos _).le (ha i))
      ⟨i1, mem_univ _, mul_pos (Real.exp_pos _) (lt_of_le_of_ne (ha i1) (Ne.symm hi1))⟩
  have hS : (univ.filter fun i => a0 i ≠ 0).Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hc
    have h3 := key 1 one_pos
    have h4 : ∑ i, Real.exp (-1 * l i) * a0 i = 0 := sum_eq_zero fun i _ => by
      have := hc (mem_univ i); push Not at this; rw [this, mul_zero]
    rw [h4, mul_zero] at h3
    exact absurd (pos1 1) h3.not_gt
  obtain ⟨i0, hi0, hmin⟩ := exists_min_image _ l hS
  have hi0' : a0 i0 ≠ 0 := (mem_filter.1 hi0).2
  -- every eigenvector that meets `Q` has eigenvalue at least `l i0`
  have hle : ∀ i, a i ≠ 0 → l i0 ≤ l i := by
    intro i hi
    by_contra hlt; push Not at hlt
    have hai : 0 < a i := lt_of_le_of_ne (ha i) (Ne.symm hi)
    set K' : ℝ := |K| * ∑ j, a0 j
    have hK' : 0 ≤ K' := mul_nonneg (abs_nonneg _) (sum_nonneg fun j _ => ha0 j)
    have hg : 0 < l i0 - l i := by linarith
    have hall : ∀ β : ℝ, 0 < β → a i * Real.exp (β * (l i0 - l i)) ≤ K' := by
      intro β hβ
      have b1 : Real.exp (-β * l i) * a i ≤ ∑ j, Real.exp (-β * l j) * a j :=
        single_le_sum (f := fun j => Real.exp (-β * l j) * a j) (fun j _ => mul_nonneg (Real.exp_pos _).le (ha j)) (mem_univ i)
      have b2 : ∑ j, Real.exp (-β * l j) * a0 j ≤ Real.exp (-β * l i0) * ∑ j, a0 j := by
        rw [mul_sum]
        refine sum_le_sum fun j _ => ?_
        by_cases hj : a0 j = 0
        · rw [hj, mul_zero, mul_zero]
        · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (ha0 j)
          have := hmin j (mem_filter.2 ⟨mem_univ _, hj⟩)
          nlinarith
      have b3 : 0 ≤ ∑ j, Real.exp (-β * l j) * a0 j := sum_nonneg fun j _ => mul_nonneg (Real.exp_pos _).le (ha0 j)
      have b4 : Real.exp (-β * l i) * a i ≤ Real.exp (-β * l i0) * K' :=
        calc _ ≤ K * ∑ j, Real.exp (-β * l j) * a0 j := b1.trans (key β hβ)
          _ ≤ |K| * ∑ j, Real.exp (-β * l j) * a0 j := mul_le_mul_of_nonneg_right (le_abs_self K) b3
          _ ≤ |K| * (Real.exp (-β * l i0) * ∑ j, a0 j) := mul_le_mul_of_nonneg_left b2 (abs_nonneg _)
          _ = _ := by simp only [K']; ring
      have b5 := mul_le_mul_of_nonneg_left b4 (Real.exp_pos (β * l i0)).le
      have e1 : Real.exp (β * l i0) * (Real.exp (-β * l i) * a i) = a i * Real.exp (β * (l i0 - l i)) := by
        rw [← mul_assoc, ← Real.exp_add, mul_comm]; congr 2; ring
      have e2 : Real.exp (β * l i0) * (Real.exp (-β * l i0) * K') = K' := by
        rw [← mul_assoc, ← Real.exp_add]; simp
      rw [e1, e2] at b5; exact b5
    have h5 := hall ((K' + 1) / (a i * (l i0 - l i))) (by positivity)
    have h6 := Real.add_one_le_exp ((K' + 1) / (a i * (l i0 - l i)) * (l i0 - l i))
    have h7 : a i * ((K' + 1) / (a i * (l i0 - l i)) * (l i0 - l i)) = K' + 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h6 hai.le]
  refine ⟨l i0, fun j => (Q0 * V) j i0, ?_, ?_, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hz0 i0 hi0'
    exact fun h => hj (congrFun h j)
  · have : Q0 * (Q0 * V) = Q0 * V := by rw [← mul_assoc, hQ02]
    funext j; exact congrFun (congrFun this j) i0
  · have : H * (Q0 * V) = Q0 * V * diagonal l := by
      rw [← mul_assoc, ← hcomm, mul_assoc, mul_assoc]
      congr 1
      nth_rewrite 1 [hd]
      rw [mul_assoc, h2, mul_one]
    funext j
    have h3 := congrFun (congrFun this j) i0
    rw [mul_diagonal] at h3
    show (H * (Q0 * V)) j i0 = l i0 * (Q0 * V) j i0
    rw [h3, mul_comm]
  · intro v hv
    have hVv : ∀ i, a i = 0 → (Vᵀ *ᵥ v) i = 0 := by
      intro i hi
      have : Vᵀ *ᵥ v = (Q * V)ᵀ *ᵥ v := by
        rw [transpose_mul, hQ.eq, ← mulVec_mulVec, hv]
      rw [this]
      show ∑ j, (Q * V) j i * v j = 0
      exact sum_eq_zero fun j _ => by rw [hz i hi j, zero_mul]
    have e1 : v ⬝ᵥ v = ∑ i, (Vᵀ *ᵥ v) i * (Vᵀ *ᵥ v) i := by
      show _ = (Vᵀ *ᵥ v) ⬝ᵥ (Vᵀ *ᵥ v)
      rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, h1, one_mulVec]
    have e2 : v ⬝ᵥ (H *ᵥ v) = ∑ i, l i * ((Vᵀ *ᵥ v) i * (Vᵀ *ᵥ v) i) := by
      have : v ⬝ᵥ (H *ᵥ v) = (Vᵀ *ᵥ v) ⬝ᵥ (diagonal l *ᵥ (Vᵀ *ᵥ v)) := by
        nth_rewrite 1 [hd]
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
      rw [this]
      show ∑ i, (Vᵀ *ᵥ v) i * (diagonal l *ᵥ (Vᵀ *ᵥ v)) i = _
      exact sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring
    rw [e1, e2, mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : a i = 0
    · rw [hVv i hi]; simp
    · exact mul_le_mul_of_nonneg_right (hle i hi) (mul_self_nonneg _)

/-- **The limit `β → ∞`.**  If `E0` is a lower bound of `H` on the range of `Q`, then `Q e^{-s(H - E0)}` converges to the orthogonal
projection onto the vectors `v = Q v` with `H v = E0 v`. -/
theorem ground_limit {H Q : Matrix m m ℝ} (hH : H.IsSymm) (hQ : Q.IsSymm) (hQ2 : Q * Q = Q) (hcomm : Q * H = H * Q) (E0 : ℝ)
    (hlow : ∀ v, Q *ᵥ v = v → E0 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v)) :
    ∃ P0 : Matrix m m ℝ, P0.IsSymm ∧ P0 * P0 = P0 ∧ (∀ v, P0 *ᵥ v = v ↔ Q *ᵥ v = v ∧ H *ᵥ v = E0 • v) ∧
      Tendsto (fun s : ℝ => Q * NormedSpace.exp (-s • (H - E0 • 1))) atTop (𝓝 P0) := by
  obtain ⟨V, l, h1, h2, hd⟩ := exists_diag hH
  have hd' : H - E0 • 1 = V * diagonal (fun i => l i - E0) * Vᵀ := by
    have : diagonal (fun i => l i - E0) = diagonal l - E0 • (1 : Matrix m m ℝ) := by
      rw [← diagonal_one, ← diagonal_smul, diagonal_sub]; congr 1; funext i; simp
    rw [this, mul_sub, sub_mul, ← hd, mul_smul_comm, mul_one, smul_mul_assoc, h1]
  have hHV : H * V = V * diagonal l := by
    nth_rewrite 1 [hd]; rw [mul_assoc, h2, mul_one]
  -- columns of `Q V` vanish or have eigenvalue at least `E0`
  have hcol : ∀ i, l i < E0 → ∀ j, (Q * V) j i = 0 := by
    intro i hi
    let u : m → ℝ := fun j => (Q * V) j i
    have hu1 : Q *ᵥ u = u := by
      have : Q * (Q * V) = Q * V := by rw [← mul_assoc, hQ2]
      funext j; exact congrFun (congrFun this j) i
    have hu2 : H *ᵥ u = l i • u := by
      have : H * (Q * V) = Q * V * diagonal l := by rw [← mul_assoc, ← hcomm, mul_assoc, hHV, mul_assoc]
      funext j
      have h3 := congrFun (congrFun this j) i
      rw [mul_diagonal] at h3
      show (H * (Q * V)) j i = l i * (Q * V) j i
      rw [h3, mul_comm]
    have h4 := hlow u hu1
    rw [hu2, dotProduct_smul, smul_eq_mul] at h4
    have h5 : 0 ≤ u ⬝ᵥ u := sum_nonneg fun j _ => mul_self_nonneg _
    have h6 : u ⬝ᵥ u = 0 := le_antisymm (by nlinarith) h5
    have h7 : u = 0 := dotProduct_self_eq_zero.1 h6
    exact fun j => congrFun h7 j
  let D : m → ℝ := fun i => if l i = E0 then 1 else 0
  have hlim : Tendsto (fun s : ℝ => Q * NormedSpace.exp (-s • (H - E0 • 1))) atTop (𝓝 (Q * V * diagonal D * Vᵀ)) := by
    have e : ∀ s : ℝ, Q * NormedSpace.exp (-s • (H - E0 • 1))
        = Q * V * diagonal (fun i => Real.exp (-s * (l i - E0))) * Vᵀ := fun s => by
      rw [hd', exp_diag h1]; simp only [mul_assoc]
    simp only [e]
    have hm : Tendsto (fun s : ℝ => Q * V * diagonal (fun i => Real.exp (-s * (l i - E0)))) atTop (𝓝 (Q * V * diagonal D)) := by
      refine tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun i => ?_
      simp only [mul_diagonal]
      rcases lt_trichotomy (l i) E0 with h | h | h
      · simp only [hcol i h j, zero_mul]; exact tendsto_const_nhds
      · have : D i = 1 := by simp [D, h]
        rw [this]; simp only [h, sub_self, mul_zero, Real.exp_zero]; exact tendsto_const_nhds
      · have : D i = 0 := by simp [D, h.ne']
        rw [this]
        refine Tendsto.const_mul _ ?_
        refine Real.tendsto_exp_atBot.comp ?_
        have h3 : 0 < l i - E0 := by linarith
        simp only [neg_mul]
        exact tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const h3)
    exact ((continuous_id.matrix_mul continuous_const).tendsto (Q * V * diagonal D)).comp hm
  set P0 := Q * V * diagonal D * Vᵀ with hP0
  have hcQ : ∀ s : ℝ, Commute Q (NormedSpace.exp (-s • (H - E0 • 1))) := fun s => by
    have c0 : Commute Q (H - E0 • 1) := (show Commute Q H from hcomm).sub_right ((Commute.one_right Q).smul_right E0)
    exact (c0.smul_right (-s)).exp_right
  have hsH : (H - E0 • (1 : Matrix m m ℝ)).IsSymm := by
    rw [Matrix.IsSymm, transpose_sub, hH.eq, transpose_smul, transpose_one]
  have hs0 : P0.IsSymm := by
    have ht : Tendsto (fun s : ℝ => (Q * NormedSpace.exp (-s • (H - E0 • 1)))ᵀ) atTop (𝓝 P0ᵀ) :=
      ((continuous_id.matrix_transpose).tendsto P0).comp hlim
    refine tendsto_nhds_unique (ht.congr fun s => ?_) hlim
    rw [transpose_mul, hQ.eq, ← Matrix.exp_transpose, transpose_smul, hsH.eq, (hcQ s).eq]
  have hQP : Q * P0 = P0 := by rw [hP0]; simp only [← mul_assoc, hQ2]
  have hHP : H * P0 = E0 • P0 := by
    have h3 : H * (Q * V) = Q * V * diagonal l := by rw [← mul_assoc, ← hcomm, mul_assoc, hHV, mul_assoc]
    have h4 : diagonal l * diagonal D = E0 • diagonal D := by
      rw [diagonal_mul_diagonal, ← diagonal_smul]; congr 1; funext i
      by_cases h : l i = E0 <;> simp [D, h]
    rw [hP0, ← mul_assoc, ← mul_assoc, h3, mul_assoc (Q * V), h4, mul_smul_comm, smul_mul_assoc]
  have fix : ∀ v, Q *ᵥ v = v → H *ᵥ v = E0 • v → P0 *ᵥ v = v := by
    intro v hv1 hv2
    have h3 : V *ᵥ (diagonal D *ᵥ (Vᵀ *ᵥ v)) = v := by
      have h4 : diagonal l *ᵥ (Vᵀ *ᵥ v) = E0 • (Vᵀ *ᵥ v) := by
        have h5 : Vᵀ * H = diagonal l * Vᵀ := by nth_rewrite 1 [hd]; rw [← mul_assoc, ← mul_assoc, h2, one_mul]
        rw [mulVec_mulVec, ← h5, ← mulVec_mulVec, hv2, mulVec_smul]
      have h6 : diagonal D *ᵥ (Vᵀ *ᵥ v) = Vᵀ *ᵥ v := by
        funext i
        have h7 := congrFun h4 i
        rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h7
        rw [mulVec_diagonal]
        by_cases h : l i = E0
        · simp [D, h]
        · have : (Vᵀ *ᵥ v) i = 0 := by
            have : (l i - E0) * (Vᵀ *ᵥ v) i = 0 := by linarith
            exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h)
          rw [this, mul_zero]
      rw [h6, mulVec_mulVec, h1, one_mulVec]
    rw [hP0, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h3, hv1]
  refine ⟨P0, hs0, ?_, fun v => ⟨fun h => ⟨?_, ?_⟩, fun h => fix v h.1 h.2⟩, hlim⟩
  · ext i j
    have h3 := fix (fun i => P0 i j) (by funext i; exact congrFun (congrFun hQP i) j) (by funext i; exact congrFun (congrFun hHP i) j)
    exact congrFun h3 i
  · rw [← h, mulVec_mulVec, hQP]
  · nth_rewrite 1 [← h]; rw [mulVec_mulVec, hHP, smul_mulVec, h]

/-- An orthogonal projection is determined by its range. -/
theorem proj_unique {P P' : Matrix m m ℝ} (h : P.IsSymm) (h2 : P * P = P) (h' : P'.IsSymm) (h2' : P' * P' = P')
    (hf : ∀ v, P *ᵥ v = v ↔ P' *ᵥ v = v) : P = P' := by
  have e1 : P' * P = P := by
    ext i j
    exact congrFun ((hf fun i => P i j).1 (by funext i; exact congrFun (congrFun h2 i) j)) i
  have e2 : P * P' = P' := by
    ext i j
    exact congrFun ((hf fun i => P' i j).2 (by funext i; exact congrFun (congrFun h2' i) j)) i
  have e3 := congrArg transpose e1
  rw [transpose_mul, h.eq, h'.eq] at e3
  exact e3.symm.trans e2

end PG
