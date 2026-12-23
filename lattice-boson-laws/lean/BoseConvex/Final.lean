import Mathlib
import BoseConvex.Bridge
import BoseConvex.Newton

/-! The convexity of the ground-state energy in the number of particles. -/

open MvPolynomial Filter Topology BoseHubbard

namespace BoseConvex

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Sums of coefficients over one sector -/

/-- The sum of the coefficients of total degree `N`. -/
noncomputable def S (N : ℕ) (f : MvPolynomial V ℝ) : ℝ := ∑ c : Conf V N, cf (toF c.1) f

lemma S_smul (N : ℕ) (a : ℝ) (f : MvPolynomial V ℝ) : S N (a • f) = a * S N f := by
  simp [S, cf_smul, Finset.mul_sum]

lemma S_le {N : ℕ} {f g : MvPolynomial V ℝ} (h : Pos N (g - f)) : S N f ≤ S N g := by
  refine Finset.sum_le_sum fun c _ => ?_
  have := h (toF c.1) c.2
  rw [cf_sub] at this
  linarith

lemma coeff_diag (N : ℕ) (f : MvPolynomial V ℝ) : (aeval (fun _ : V => (Polynomial.X : Polynomial ℝ)) f).coeff N = S N f := by
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finset.prod_pow_eq_pow_sum, Polynomial.algebraMap_eq,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, S]
    by_cases h : ∑ x, d x = N
    · obtain ⟨c, rfl⟩ := exists_conf d h
      rw [if_pos h.symm, mul_one, Finset.sum_eq_single c]
      · rw [cf_monomial, if_pos rfl]
      · intro m _ hm
        rw [cf_monomial, if_neg]
        intro h'
        exact hm (Subtype.ext (toF_inj h')).symm
      · simp
    · rw [if_neg (Ne.symm h), mul_zero, Finset.sum_eq_zero]
      intro c _
      rw [cf_monomial, if_neg]
      rintro rfl
      exact h c.2
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, hp, hq]
    simp [S, cf_add, Finset.sum_add_distrib]

omit [Fintype V] [DecidableEq V] in
lemma aeval_diag (z : ℂ) (f : MvPolynomial V ℝ) :
    Polynomial.aeval z (aeval (fun _ : V => (Polynomial.X : Polynomial ℝ)) f) = aeval (fun _ : V => z) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, aeval_X, Polynomial.aeval_X]

/-- Log-concavity in the number of particles. -/
lemma S_newton (f : MvPolynomial V ℝ) (hf : Stable f) (h0 : ∀ N, Pos N f) (N : ℕ) : S N f * S (N + 2) f ≤ S (N + 1) f ^ 2 := by
  rw [← coeff_diag, ← coeff_diag, ← coeff_diag]
  refine newton _ (fun n => ?_) (fun z hz => ?_) N
  · rw [coeff_diag]
    exact Finset.sum_nonneg fun c _ => h0 n _ c.2
  · rw [aeval_diag]
    exact hf _ fun _ => hz

/-! ### Growth under iteration -/

lemma dominate {N : ℕ} (P Q : MvPolynomial V ℝ) (hP : ∀ n : V →₀ ℕ, ∑ x, n x = N → 0 < cf n P) :
    ∃ C : ℝ, 0 < C ∧ Pos N (C • P - Q) := by
  have h0 : ∀ c ∈ (Finset.univ : Finset (Conf V N)), 0 ≤ |cf (toF c.1) Q| / cf (toF c.1) P :=
    fun c _ => div_nonneg (abs_nonneg _) (hP (toF c.1) c.2).le
  refine ⟨1 + ∑ c : Conf V N, |cf (toF c.1) Q| / cf (toF c.1) P, by linarith [Finset.sum_nonneg h0], fun n hn => ?_⟩
  obtain ⟨c, rfl⟩ := exists_conf n hn
  have h1 := Finset.single_le_sum h0 (Finset.mem_univ c)
  have h2 := hP (toF c.1) c.2
  rw [cf_sub, cf_smul, smul_eq_mul, sub_nonneg]
  calc cf (toF c.1) Q ≤ |cf (toF c.1) Q| := le_abs_self _
    _ = |cf (toF c.1) Q| / cf (toF c.1) P * cf (toF c.1) P := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h2.le

lemma Pos.add {N : ℕ} {f g : MvPolynomial V ℝ} (hf : Pos N f) (hg : Pos N g) : Pos N (f + g) := fun n hn => by
  rw [cf_add]; exact add_nonneg (hf n hn) (hg n hn)

lemma Pos.smul {N : ℕ} {f : MvPolynomial V ℝ} (hf : Pos N f) (a : ℝ) (ha : 0 ≤ a) : Pos N (a • f) := fun n hn => by
  rw [cf_smul]; exact mul_nonneg ha (hf n hn)

variable {N : ℕ} (A : Module.End ℝ (MvPolynomial V ℝ)) (hA : ∀ f, Pos N f → Pos N (A f))

include hA

lemma iterate_pos (k : ℕ) (f : MvPolynomial V ℝ) (hf : Pos N f) : Pos N ((A ^ k) f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact hA _ ih

lemma iterate_upper (Φ : MvPolynomial V ℝ) (a : ℝ) (ha : 0 ≤ a) (h : Pos N (a • Φ - A Φ)) (k : ℕ) :
    Pos N (a ^ k • Φ - (A ^ k) Φ) := by
  induction k with
  | zero => intro n _; simp [cf]
  | succ k ih =>
    have := (hA _ ih).add (h.smul (a ^ k) (pow_nonneg ha k))
    convert this using 1
    rw [pow_succ' A, Module.End.mul_apply, map_sub, map_smul, smul_sub, smul_smul, pow_succ]
    abel

lemma iterate_lower (Ψ : MvPolynomial V ℝ) (b : ℝ) (hb : 0 ≤ b) (h : Pos N (A Ψ - b • Ψ)) (k : ℕ) :
    Pos N ((A ^ k) Ψ - b ^ k • Ψ) := by
  induction k with
  | zero => intro n _; simp [cf]
  | succ k ih =>
    have := (hA _ ih).add (h.smul (b ^ k) (pow_nonneg hb k))
    convert this using 1
    rw [pow_succ' A, Module.End.mul_apply, map_sub, map_smul, smul_sub, smul_smul, pow_succ]
    abel

lemma growth_upper (F Φ : MvPolynomial V ℝ) (hΦ : ∀ n : V →₀ ℕ, ∑ x, n x = N → 0 < cf n Φ) (a : ℝ) (ha : 0 ≤ a)
    (h : Pos N (a • Φ - A Φ)) : ∃ C : ℝ, ∀ k : ℕ, S N ((A ^ k) F) ≤ C * a ^ k := by
  obtain ⟨C, hC, hd⟩ := dominate Φ F hΦ
  refine ⟨C * S N Φ, fun k => ?_⟩
  have h1 := iterate_pos A hA k _ hd
  rw [map_sub, map_smul] at h1
  have h2 := (iterate_upper A hA Φ a ha h k).smul C hC.le
  have h3 := S_le (f := (A ^ k) F) (g := C • a ^ k • Φ) (by
    have := h1.add h2
    rw [smul_sub] at this
    convert this using 1
    abel)
  rw [S_smul, S_smul] at h3
  linarith

lemma growth_lower (F Ψ : MvPolynomial V ℝ) (hF : ∀ n : V →₀ ℕ, ∑ x, n x = N → 0 < cf n F) (hΨ : Pos N Ψ)
    (hΨ0 : ∃ c : Conf V N, 0 < cf (toF c.1) Ψ) (b : ℝ) (hb : 0 ≤ b)
    (h : Pos N (A Ψ - b • Ψ)) : ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c * b ^ k ≤ S N ((A ^ k) F) := by
  obtain ⟨C, hC, hd⟩ := dominate F Ψ hF
  obtain ⟨c0, hc0⟩ := hΨ0
  have hS : 0 < S N Ψ := Finset.sum_pos' (fun c _ => hΨ _ c.2) ⟨c0, Finset.mem_univ _, hc0⟩
  refine ⟨S N Ψ / C, div_pos hS hC, fun k => ?_⟩
  have h1 := iterate_pos A hA k _ hd
  rw [map_sub, map_smul] at h1
  have h3 := S_le (f := b ^ k • Ψ) (g := C • (A ^ k) F) (by
    have := h1.add (iterate_lower A hA Ψ b hb h k)
    convert this using 1
    abel)
  rw [S_smul, S_smul] at h3
  rw [div_mul_eq_mul_div, div_le_iff₀ hC]
  linarith

omit hA [DecidableEq V] [Fintype V] in
lemma le_of_growth (r s c C : ℝ) (hc : 0 < c) (hs : 0 ≤ s) (h : ∀ k : ℕ, c * r ^ k ≤ C * s ^ k) : r ≤ s := by
  by_contra hrs
  have hrs : s < r := not_le.mp hrs
  have hr : 0 < r := lt_of_le_of_lt hs hrs
  have h1 : Tendsto (fun k : ℕ => C * (s / r) ^ k) atTop (𝓝 (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hs hr.le) ((div_lt_one hr).mpr hrs)).const_mul C
  rw [mul_zero] at h1
  obtain ⟨k, hk⟩ := (h1.eventually_lt_const hc).exists
  have h2 := h k
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos hr k)] at hk
  linarith

end BoseConvex

namespace BoseHubbard

open BoseConvex

/-- **Convexity of the ground-state energy of the Bose-Hubbard model in the number of particles.** On every finite nonempty set of sites, for
symmetric nonnegative hopping amplitudes, real site energies and nonnegative on-site repulsions:
`E (N + 1) + E (N - 1) ≥ 2 E N` for all `N ≥ 1`. -/
theorem energy_convex {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (t : V → V → ℝ) (μ U : V → ℝ)
    (hs : ∀ x y, t x y = t y x) (h0 : ∀ x y, 0 ≤ t x y) (hU : ∀ x, 0 ≤ U x) (N : ℕ) (hN : 1 ≤ N) :
    2 * energy t μ U N ≤ energy t μ U (N + 1) + energy t μ U (N - 1) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  by_contra hc
  have hc : energy t μ U (M + 2) + energy t μ U M < 2 * energy t μ U (M + 1) := not_le.mp hc
  set δ := (2 * energy t μ U (M + 1) - energy t μ U (M + 2) - energy t μ U M) / 4 with hδ
  have hδ0 : 0 < δ := by linarith
  obtain ⟨l0, hl0⟩ : ∃ l0, l0 = energy t μ U M + δ := ⟨_, rfl⟩
  obtain ⟨l1, hl1⟩ : ∃ l1, l1 = energy t μ U (M + 1) - δ / 2 := ⟨_, rfl⟩
  obtain ⟨l2, hl2⟩ : ∃ l2, l2 = energy t μ U (M + 2) + δ := ⟨_, rfl⟩
  have hl : l0 + l2 < 2 * l1 := by linarith
  obtain ⟨Ψ0, hΨ0, hΨ0', e0⟩ := lower_exists hs h0 hU M l0 (by linarith)
  obtain ⟨Φ, hΦ, e1⟩ := upper_exists hs h0 hU (M + 1) l1 (by linarith)
  obtain ⟨Ψ2, hΨ2, hΨ2', e2⟩ := lower_exists hs h0 hU (M + 2) l2 (by linarith)
  have pos : ∀ l : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ 1 - ε * l := by
    intro l
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    have h : ContinuousAt (fun ε : ℝ => 1 - ε * l) 0 := by fun_prop
    filter_upwards [(continuousAt_const (y := (0 : ℝ))).eventually_lt h (by simp)] with ε hε using hε.le
  have strict : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1 - ε * l1) ^ 2 < (1 - ε * l0) * (1 - ε * l2) := by
    have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * (l1 ^ 2 - l0 * l2) < 2 * l1 - l0 - l2 := by
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      have h : ContinuousAt (fun ε : ℝ => ε * (l1 ^ 2 - l0 * l2)) 0 := by fun_prop
      exact h.eventually_lt continuousAt_const (by simp; linarith)
    filter_upwards [h, eventually_mem_nhdsWithin] with ε h1 h2
    have h2 : 0 < ε := h2
    nlinarith [mul_lt_mul_of_pos_left h1 h2]
  obtain ⟨ε, hsm, e0, e1, e2, p0, p1, p2, hst⟩ :=
    ((small_eventually μ U (M + 2)).and (e0.and (e1.and (e2.and ((pos l0).and ((pos l1).and ((pos l2).and strict))))))).exists
  -- the iterates of the step on the starting polynomial
  have hstart := start_coeff (V := V) (M + 2)
  have good : ∀ k : ℕ, Stable ((T t μ U ε ^ k) (start V (M + 2))) ∧ DegLe (M + 2) ((T t μ U ε ^ k) (start V (M + 2))) := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using start_stable (M + 2), fun n hn => by simpa using (hstart n).2.2 hn⟩
    | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact T_stable h0 hsm _ ih
  have hpos : ∀ k K : ℕ, Pos K ((T t μ U ε ^ k) (start V (M + 2))) := by
    intro k K
    rcases Nat.lt_or_ge (M + 2) K with h | h
    · intro n hn
      exact le_of_eq ((good k).2 n (by omega)).symm
    · exact iterate_pos _ (fun f hf => T_pos h0 h hsm f hf) k _ fun n _ => (hstart n).1
  obtain ⟨c0, hc0, g0⟩ := growth_lower _ (fun f hf => T_pos h0 (by omega) hsm f hf) (start V (M + 2)) Ψ0
    (fun n hn => (hstart n).2.1 (by omega)) hΨ0 hΨ0' _ p0 e0
  obtain ⟨C, g1⟩ := growth_upper _ (fun f hf => T_pos h0 (by omega) hsm f hf) (start V (M + 2)) Φ hΦ _ p1 e1
  obtain ⟨c2, hc2, g2⟩ := growth_lower _ (fun f hf => T_pos h0 le_rfl hsm f hf) (start V (M + 2)) Ψ2
    (fun n hn => (hstart n).2.1 (by omega)) hΨ2 hΨ2' _ p2 e2
  refine absurd (le_of_growth ((1 - ε * l0) * (1 - ε * l2)) ((1 - ε * l1) ^ 2) (c0 * c2) (C ^ 2) (mul_pos hc0 hc2)
    (sq_nonneg _) fun k => ?_) (not_le.mpr hst)
  have hn := S_newton _ (good k).1 (hpos k) M
  have hS1 : 0 ≤ S (M + 1) ((T t μ U ε ^ k) (start V (M + 2))) := Finset.sum_nonneg fun c _ => hpos k _ _ c.2
  calc c0 * c2 * ((1 - ε * l0) * (1 - ε * l2)) ^ k = (c0 * (1 - ε * l0) ^ k) * (c2 * (1 - ε * l2) ^ k) := by rw [mul_pow]; ring
    _ ≤ S M ((T t μ U ε ^ k) (start V (M + 2))) * S (M + 2) ((T t μ U ε ^ k) (start V (M + 2))) :=
      mul_le_mul (g0 k) (g2 k) (mul_nonneg hc2.le (pow_nonneg p2 k)) ((mul_nonneg hc0.le (pow_nonneg p0 k)).trans (g0 k))
    _ ≤ S (M + 1) ((T t μ U ε ^ k) (start V (M + 2))) ^ 2 := hn
    _ ≤ (C * (1 - ε * l1) ^ k) ^ 2 := pow_le_pow_left₀ hS1 (g1 k) 2
    _ = C ^ 2 * ((1 - ε * l1) ^ 2) ^ k := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]

/-- The statement of `Model.lean`. -/
theorem energyConvex : EnergyConvex := fun _ _ _ _ t μ U hs h0 hU N hN => energy_convex t μ U hs h0 hU N hN

end BoseHubbard
