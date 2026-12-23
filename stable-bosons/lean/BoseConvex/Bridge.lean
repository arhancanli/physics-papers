import Mathlib
import BoseConvex.Model
import BoseConvex.Ground
import BoseConvex.Step

/-! From the Hamiltonian matrix in the basis of configurations to polynomials: `φ` corresponds to `∑ n, φ n / √(∏ x, n x !) z ^ n`. -/

open MvPolynomial Filter Topology BoseHubbard

namespace BoseConvex

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A configuration as an exponent. -/
noncomputable def toF (n : V → ℕ) : V →₀ ℕ := Finsupp.equivFunOnFinite.symm n

@[simp] lemma toF_apply (n : V → ℕ) (x : V) : toF n x = n x := rfl

lemma toF_inj : Function.Injective (toF (V := V)) := Finsupp.equivFunOnFinite.symm.injective

/-- `√(∏ x, n x !)`. -/
noncomputable def wt (n : V → ℕ) : ℝ := √(∏ x, ((n x).factorial : ℝ))

lemma wt_pos (n : V → ℕ) : 0 < wt n :=
  Real.sqrt_pos.mpr (Finset.prod_pos fun x _ => by exact_mod_cast (n x).factorial_pos)

lemma wt_add_single (k : V → ℕ) (x : V) : wt (k + Pi.single x 1) = √((k x : ℝ) + 1) * √(∏ v, ((k v).factorial : ℝ)) := by
  rw [wt, ← Real.sqrt_mul (by positivity)]
  congr 1
  have h1 := Finset.mul_prod_erase (Finset.univ : Finset V) (fun v => (((k + Pi.single x 1 : V → ℕ) v).factorial : ℝ)) (Finset.mem_univ x)
  have h2 := Finset.mul_prod_erase (Finset.univ : Finset V) (fun v => ((k v).factorial : ℝ)) (Finset.mem_univ x)
  have h3 : ∏ v ∈ Finset.univ.erase x, (((k + Pi.single x 1 : V → ℕ) v).factorial : ℝ)
      = ∏ v ∈ Finset.univ.erase x, ((k v).factorial : ℝ) := by
    refine Finset.prod_congr rfl fun v hv => ?_
    rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hv), add_zero]
  have h4 : (((k + Pi.single x 1 : V → ℕ) x).factorial : ℝ) = ((k x : ℝ) + 1) * ((k x).factorial : ℝ) := by
    simp [Nat.factorial_succ]
  rw [← h1, ← h2]
  simp only [h3, h4]
  ring

/-- The polynomial of a vector. -/
noncomputable def poly {N : ℕ} (φ : Conf V N → ℝ) : MvPolynomial V ℝ :=
  ∑ n : Conf V N, monomial (toF n.1) (φ n / wt n.1)

lemma coeff_poly {N : ℕ} (φ : Conf V N → ℝ) (n : Conf V N) : cf (toF n.1) (poly φ) = φ n / wt n.1 := by
  rw [poly, cf_sum, Finset.sum_eq_single n]
  · rw [cf_monomial, if_pos rfl]
  · intro m _ hm
    rw [cf_monomial, if_neg]
    intro h
    exact hm (Subtype.ext (toF_inj h))
  · simp

lemma sum_add_single (k : V → ℕ) (x : V) : ∑ v, (k + Pi.single x 1 : V → ℕ) v = ∑ v, k v + 1 := by
  simp [Finset.sum_add_distrib]

lemma hop_poly {N : ℕ} (φ : Conf V N → ℝ) (n : Conf V N) (x y : V) (hxy : x ≠ y) :
    hopCoeff x y (poly φ) (toF n.1)
      = (∑ m : Conf V N, (if x ≠ y ∧ n.1 + Pi.single y 1 = m.1 + Pi.single x 1 then √(m.1 y * (m.1 x + 1)) else 0) * φ m)
        / wt n.1 := by
  by_cases h : n.1 x = 0
  · rw [hopCoeff, if_pos (by simpa using h), Finset.sum_eq_zero, zero_div]
    intro m _
    rw [if_neg, zero_mul]
    rintro ⟨-, h2⟩
    have := congrFun h2 x
    simp [h, hxy] at this
  · obtain ⟨k, hk⟩ : ∃ k : V → ℕ, n.1 = k + Pi.single x 1 := by
      refine ⟨n.1 - Pi.single x 1, ?_⟩
      funext v
      by_cases hv : v = x
      · subst hv; simp; omega
      · simp [hv]
    have hsum : ∑ v, k v + 1 = N := by rw [← sum_add_single k x, ← hk]; exact n.2
    let m0 : Conf V N := ⟨k + Pi.single y 1, by rw [sum_add_single]; exact hsum⟩
    have hb : back x y (toF n.1) = toF m0.1 := by
      ext v
      by_cases hv : v = x
      · subst hv; simp [back, m0, hk, Finsupp.single_apply, Pi.single_apply, eq_comm]
      · simp [back, m0, hk, Finsupp.single_apply, Pi.single_apply, eq_comm, hv, Ne.symm hv]
    have hy : (((toF n.1 - Finsupp.single x 1 : V →₀ ℕ) y : ℕ) : ℝ) = k y := by
      simp [hk, hxy, hxy.symm]
    rw [hopCoeff, if_neg (by simpa using h), hb, coeff_poly, hy, Finset.sum_eq_single m0]
    · rw [if_pos ⟨hxy, by simp only [m0, hk]; exact add_right_comm _ _ _⟩]
      have h1 : wt m0.1 = √((k y : ℝ) + 1) * √(∏ v, ((k v).factorial : ℝ)) := wt_add_single k y
      have h2 : wt n.1 = √((k x : ℝ) + 1) * √(∏ v, ((k v).factorial : ℝ)) := by rw [hk]; exact wt_add_single k x
      have h3 : √((m0.1 y : ℝ) * (m0.1 x + 1)) = √((k y : ℝ) + 1) * √((k x : ℝ) + 1) := by
        rw [← Real.sqrt_mul (by positivity)]
        simp [m0, hxy]
      have h4 : (k y : ℝ) + 1 = √((k y : ℝ) + 1) * √((k y : ℝ) + 1) := (Real.mul_self_sqrt (by positivity)).symm
      have p1 : 0 < √((k y : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have p2 : 0 < √((k x : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have p3 : 0 < √(∏ v, ((k v).factorial : ℝ)) :=
        Real.sqrt_pos.mpr (Finset.prod_pos fun x _ => by exact_mod_cast (k x).factorial_pos)
      rw [h1, h2, h3]
      generalize √((k y : ℝ) + 1) = a at *
      rw [h4]
      field_simp
    · intro m _ hm
      rw [if_neg, zero_mul]
      rintro ⟨-, h2⟩
      apply hm
      apply Subtype.ext
      have : m.1 + Pi.single x 1 = (k + Pi.single y 1) + Pi.single x 1 := by
        rw [← h2, hk]; exact add_right_comm _ _ _
      exact add_right_cancel this
    · simp

lemma gen_poly (t : V → V → ℝ) (μ U : V → ℝ) {N : ℕ} (φ : Conf V N → ℝ) (n : Conf V N) :
    gen t μ U (poly φ) (toF n.1) = -(∑ m, ham t μ U N n m * φ m) / wt n.1 := by
  have h1 : ∑ m, ham t μ U N n m * φ m = (∑ x, (μ x * n.1 x + U x * n.1 x * (n.1 x - 1) / 2)) * φ n
      - ∑ x, ∑ y, ∑ m : Conf V N, (if x ≠ y ∧ n.1 + Pi.single y 1 = m.1 + Pi.single x 1
          then t x y * √(m.1 y * (m.1 x + 1)) else 0) * φ m := by
    simp only [ham, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · simp
    · simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [gen, coeff_poly, h1, Fintype.sum_prod_type]
  have h2 : ∀ x y, tt t (x, y) * hopCoeff x y (poly φ) (toF n.1) = (∑ m : Conf V N, (if x ≠ y ∧ n.1 + Pi.single y 1 = m.1 + Pi.single x 1
          then t x y * √(m.1 y * (m.1 x + 1)) else 0) * φ m) / wt n.1 := by
    intro x y
    by_cases hxy : x = y
    · simp [tt, hxy]
    · rw [hop_poly φ n x y hxy, tt, if_neg hxy, ← mul_div_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> ring
  simp only [h2, toF_apply]
  simp only [← Finset.sum_div]
  ring

lemma ham_symm (t : V → V → ℝ) (μ U : V → ℝ) (ht : ∀ x y, t x y = t y x) (N : ℕ) (n m : Conf V N) :
    ham t μ U N n m = ham t μ U N m n := by
  unfold ham
  congr 1
  · by_cases h : n = m
    · subst h; rfl
    · simp [h, Ne.symm h]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x ≠ y ∧ n.1 + Pi.single y 1 = m.1 + Pi.single x 1
    · rw [if_pos h, if_pos ⟨h.1.symm, h.2.symm⟩, ht x y]
      have h1 := congrFun h.2 x
      have h2 := congrFun h.2 y
      simp [h.1, h.1.symm] at h1 h2
      rw [h1, ← h2]
      push_cast
      rw [mul_comm ((n.1 y : ℝ) + 1)]
    · rw [if_neg h, if_neg fun h' => h ⟨h'.1.symm, h'.2.symm⟩]

lemma ham_offdiag (t : V → V → ℝ) (μ U : V → ℝ) (h0 : ∀ x y, 0 ≤ t x y) (N : ℕ) (n m : Conf V N) (h : n ≠ m) :
    ham t μ U N n m ≤ 0 := by
  unfold ham
  rw [if_neg h, zero_sub, neg_nonpos]
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact mul_nonneg (h0 x y) (Real.sqrt_nonneg _)
  · exact le_rfl

instance [Nonempty V] (N : ℕ) : Nonempty (Conf V N) := by
  obtain ⟨x⟩ := ‹Nonempty V›
  exact ⟨⟨Pi.single x N, by simp⟩⟩

lemma energy_eq_low (t : V → V → ℝ) (μ U : V → ℝ) (N : ℕ) : energy t μ U N = low (ham t μ U N) := rfl

lemma exists_conf {N : ℕ} (n : V →₀ ℕ) (hn : ∑ x, n x = N) : ∃ c : Conf V N, n = toF c.1 :=
  ⟨⟨n, hn⟩, by ext x; rfl⟩

variable [Nonempty V] {t : V → V → ℝ} {μ U : V → ℝ}

/-- Below the ground-state energy: a polynomial with positive coefficients that the step multiplies by at most `1 - ε l`. -/
lemma upper_exists (hs : ∀ x y, t x y = t y x) (h0 : ∀ x y, 0 ≤ t x y) (hU : ∀ x, 0 ≤ U x) (N : ℕ) (l : ℝ)
    (hl : l < energy t μ U N) :
    ∃ Φ : MvPolynomial V ℝ, (∀ n : V →₀ ℕ, ∑ x, n x = N → 0 < cf n Φ) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), Pos N ((1 - ε * l) • Φ - T t μ U ε Φ) := by
  obtain ⟨l', h1, h2⟩ := exists_between hl
  obtain ⟨φ, hφ, hA⟩ := super_exists (ham t μ U N) (ham_symm t μ U hs N) (ham_offdiag t μ U h0 N) l' h2
  refine ⟨poly φ, ?_, ?_⟩
  · intro n hn
    obtain ⟨c, rfl⟩ := exists_conf n hn
    rw [coeff_poly]
    exact div_pos (hφ c) (wt_pos _)
  · have : ∀ c : Conf V N, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        cf (toF c.1) (T t μ U ε (poly φ)) ≤ (1 - ε * l) * cf (toF c.1) (poly φ) := by
      intro c
      apply T_lt hU
      rw [gen_poly, coeff_poly, neg_div, neg_lt_neg_iff, ← mul_div_assoc]
      refine div_lt_div_of_pos_right ?_ (wt_pos _)
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h1 (hφ c)) (hA c)
    filter_upwards [eventually_all.mpr this] with ε hε n hn
    obtain ⟨c, rfl⟩ := exists_conf n hn
    rw [cf_sub, cf_smul, smul_eq_mul]
    linarith [hε c]

/-- Above the ground-state energy: a polynomial with nonnegative coefficients that the step multiplies by at least `1 - ε l`. -/
lemma lower_exists (hs : ∀ x y, t x y = t y x) (h0 : ∀ x y, 0 ≤ t x y) (hU : ∀ x, 0 ≤ U x) (N : ℕ) (l : ℝ)
    (hl : energy t μ U N < l) :
    ∃ Ψ : MvPolynomial V ℝ, Pos N Ψ ∧ (∃ c : Conf V N, 0 < cf (toF c.1) Ψ) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), Pos N (T t μ U ε Ψ - (1 - ε * l) • Ψ) := by
  obtain ⟨ψ, hψ, ⟨c0, hc0⟩, hA⟩ := ground_exists (ham t μ U N) (ham_symm t μ U hs N) (ham_offdiag t μ U h0 N)
  have hpos : Pos N (poly ψ) := by
    intro n hn
    obtain ⟨c, rfl⟩ := exists_conf n hn
    rw [coeff_poly]
    exact div_nonneg (hψ c) (wt_pos _).le
  refine ⟨poly ψ, hpos, ⟨c0, ?_⟩, ?_⟩
  · rw [coeff_poly]
    exact div_pos hc0 (wt_pos _)
  · have : ∀ c : Conf V N, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (1 - ε * l) * cf (toF c.1) (poly ψ) ≤ cf (toF c.1) (T t μ U ε (poly ψ)) := by
      intro c
      rcases (hψ c).eq_or_lt with h | h
      · filter_upwards [small_eventually μ U N] with ε hε
        rw [coeff_poly, ← h, zero_div, mul_zero]
        exact T_pos h0 le_rfl hε _ hpos _ c.2
      · apply T_gt hU
        rw [gen_poly, coeff_poly, neg_div, neg_lt_neg_iff, ← mul_div_assoc]
        refine div_lt_div_of_pos_right ?_ (wt_pos _)
        rw [hA c]
        exact mul_lt_mul_of_pos_right hl h
    filter_upwards [eventually_all.mpr this] with ε hε n hn
    obtain ⟨c, rfl⟩ := exists_conf n hn
    rw [cf_sub, cf_smul, smul_eq_mul]
    linarith [hε c]

end BoseConvex
