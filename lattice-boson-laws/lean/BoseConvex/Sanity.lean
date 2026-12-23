import Mathlib
import BoseConvex.Bridge

/-!
# What the definitions mean: tests

* `energy_isLeast`: `energy` is the smallest eigenvalue of the matrix `ham`.
* `one_site`: on one site `E N = μ N + U N (N - 1) / 2`.
* `one_site_gap`: on one site `E (N + 1) + E (N - 1) - 2 E N = U`.
* `fails_for_attraction`: the convexity is false for `U = -1` on one site.
* `free`: for `U = 0`, `E N = N e` if `u > 0` is an eigenvector of the one-particle problem with eigenvalue `e`.
* `free_equality`: hence equality holds in the theorem for `U = 0`; `two_sites_free`: two sites, `t = 1`: `E N = -N`.
* `ham_two_sites`: the matrix element between `|1, 1⟩` and `|2, 0⟩` is `-√2 t`.
-/

open Finset BoseConvex

namespace BoseHubbard

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `energy` is the smallest eigenvalue of `ham`. -/
theorem energy_isLeast [Nonempty V] (t : V → V → ℝ) (μ U : V → ℝ) (hs : ∀ x y, t x y = t y x) (h0 : ∀ x y, 0 ≤ t x y) (N : ℕ) :
    IsLeast {E : ℝ | ∃ ψ : Conf V N → ℝ, ψ ≠ 0 ∧ (ham t μ U N).mulVec ψ = E • ψ} (energy t μ U N) := by
  constructor
  · obtain ⟨ψ, -, ⟨i, hi⟩, h⟩ := ground_exists (ham t μ U N) (ham_symm t μ U hs N) (ham_offdiag t μ U h0 N)
    refine ⟨ψ, fun h' => ?_, funext h⟩
    rw [h'] at hi
    exact lt_irrefl _ hi
  · rintro E ⟨ψ, hψ, h⟩
    have h1 := (low_min (ham t μ U N)).2 ψ
    have h2 : ∑ i, ∑ j, ψ i * ham t μ U N i j * ψ j = E * ∑ i, ψ i ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have := congrFun h i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      simp only [mul_assoc]
      rw [← mul_sum, this]
      ring
    rw [h2] at h1
    refine le_of_mul_le_mul_right h1 ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hψ
    exact sum_pos' (fun i _ => sq_nonneg _) ⟨i, mem_univ _, by have : ψ i ≠ 0 := hi; positivity⟩

/-- One site. -/
theorem one_site (t : Unit → Unit → ℝ) (μ U : Unit → ℝ) (N : ℕ) :
    energy t μ U N = μ () * N + U () * N * (N - 1) / 2 := by
  have hv : ∀ n : Conf Unit N, n.1 () = N := fun n => by simpa using n.2
  have hsub : Subsingleton (Conf Unit N) :=
    ⟨fun a b => Subtype.ext (funext fun x => by cases x; rw [hv a, hv b])⟩
  refine low_eq_of_pos (ham t μ U N) (fun i j => by rw [Subsingleton.elim i j]) (fun i j h => absurd (Subsingleton.elim i j) h)
    (fun _ => 1) (fun _ => one_pos) _ fun i => ?_
  rw [Fintype.sum_subsingleton _ i]
  simp [ham, hv i]

theorem one_site_gap (t : Unit → Unit → ℝ) (μ U : Unit → ℝ) (N : ℕ) :
    energy t μ U (N + 2) + energy t μ U N - 2 * energy t μ U (N + 1) = U () := by
  rw [one_site, one_site, one_site]
  push_cast
  ring

/-- The convexity is false for attraction, already on one site and for `N = 1`. -/
theorem fails_for_attraction :
    ¬ (2 * energy (fun _ _ : Unit => 0) (fun _ => 0) (fun _ => -1) 1
      ≤ energy (fun _ _ : Unit => 0) (fun _ => 0) (fun _ => -1) (1 + 1) + energy (fun _ _ : Unit => 0) (fun _ => 0) (fun _ => -1) (1 - 1)) := by
  rw [one_site, one_site, one_site]
  norm_num

/-- `∏ x, u x ^ n x / n x !`. -/
noncomputable def coh (u : V → ℝ) (n : V → ℕ) : ℝ := ∏ x, (u x ^ n x / ((n x).factorial : ℝ))

lemma coh_add_single (u : V → ℝ) (k : V → ℕ) (x : V) : coh u (k + Pi.single x 1 : V → ℕ) * (k x + 1) = u x * coh u k := by
  have e1 : coh u (k + Pi.single x 1 : V → ℕ)
      = u x ^ (k x + 1) / ((k x + 1).factorial : ℝ) * ∏ v ∈ univ.erase x, (u v ^ k v / ((k v).factorial : ℝ)) := by
    unfold coh
    rw [← mul_prod_erase univ _ (mem_univ x)]
    congr 1
    · rw [Pi.add_apply, Pi.single_eq_same]
    · refine prod_congr rfl fun v hv => ?_
      rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_erase hv), add_zero]
  have e2 : coh u k = u x ^ k x / ((k x).factorial : ℝ) * ∏ v ∈ univ.erase x, (u v ^ k v / ((k v).factorial : ℝ)) := by
    unfold coh
    rw [mul_prod_erase univ (fun v => u v ^ k v / ((k v).factorial : ℝ)) (mem_univ x)]
  have h1 : ((k x).factorial : ℝ) ≠ 0 := by exact_mod_cast (k x).factorial_ne_zero
  have h2 : (k x : ℝ) + 1 ≠ 0 := by positivity
  rw [e1, e2, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- Free bosons (`U = 0`): `N` times the lowest one-particle energy. -/
theorem free [Nonempty V] (t : V → V → ℝ) (μ : V → ℝ) (hs : ∀ x y, t x y = t y x) (h0 : ∀ x y, 0 ≤ t x y)
    (u : V → ℝ) (hu : ∀ x, 0 < u x) (e : ℝ) (he : ∀ x, μ x * u x - ∑ y, (if x ≠ y then t x y * u y else 0) = e * u x) (N : ℕ) :
    energy t μ (fun _ => 0) N = N * e := by
  have hw : ∀ n : V → ℕ, wt n * wt n = ∏ x, ((n x).factorial : ℝ) := fun n =>
    Real.mul_self_sqrt (prod_nonneg fun x _ => Nat.cast_nonneg _)
  have hcoh : ∀ n : V → ℕ, 0 < coh u n := fun n =>
    prod_pos fun x _ => div_pos (pow_pos (hu x) _) (by exact_mod_cast (n x).factorial_pos)
  refine low_eq_of_pos (ham t μ (fun _ => 0) N) (ham_symm t μ _ hs N) (ham_offdiag t μ _ h0 N)
    (fun n => coh u n.1 * wt n.1) (fun n => mul_pos (hcoh _) (wt_pos _)) _ fun n => ?_
  have hc : ∀ m : Conf V N, cf (toF m.1) (poly fun n : Conf V N => coh u n.1 * wt n.1) = coh u m.1 := by
    intro m
    rw [coeff_poly, mul_div_assoc, div_self (wt_pos _).ne', mul_one]
  have hhop : ∀ x y, x ≠ y → u x * hopCoeff x y (poly fun n : Conf V N => coh u n.1 * wt n.1) (toF n.1) = n.1 x * u y * coh u n.1 := by
    intro x y hxy
    rw [hopCoeff]
    by_cases h : n.1 x = 0
    · simp [h]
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
      rw [if_neg (by simpa using h), hb, hc, hy]
      have h1 := coh_add_single u k y
      have h2 := coh_add_single u k x
      have h3 : (n.1 x : ℝ) = k x + 1 := by rw [hk]; simp
      rw [h3]
      rw [← hk] at h2
      change u x * (coh u (k + Pi.single y 1) * (k y + 1)) = _
      linear_combination u x * h1 - u y * h2
  have hg := gen_poly t μ (fun _ => 0) (fun n : Conf V N => coh u n.1 * wt n.1) n
  have hg2 : gen t μ (fun _ => 0) (poly fun n : Conf V N => coh u n.1 * wt n.1) (toF n.1) = -(N * e) * coh u n.1 := by
    rw [gen, hc, Fintype.sum_prod_type]
    have h1 : ∀ x, ∑ y, tt t (x, y) * hopCoeff x y (poly fun n : Conf V N => coh u n.1 * wt n.1) (toF n.1)
        = (μ x - e) * n.1 x * coh u n.1 := by
      intro x
      have hux := (hu x).ne'
      apply mul_left_cancel₀ hux
      have h2 := he x
      rw [mul_sum]
      have h3 : ∀ y, u x * (tt t (x, y) * hopCoeff x y (poly fun n : Conf V N => coh u n.1 * wt n.1) (toF n.1))
          = (if x ≠ y then t x y * u y else 0) * (n.1 x * coh u n.1) := by
        intro y
        by_cases hxy : x = y
        · simp [tt, hxy]
        · rw [if_pos hxy, tt, if_neg hxy]
          have := hhop x y hxy
          linear_combination t x y * this
      rw [sum_congr rfl fun y _ => h3 y, ← sum_mul]
      linear_combination -(n.1 x * coh u n.1) * h2
    have h4 : (N : ℝ) = ∑ x, (n.1 x : ℝ) := by rw [← Nat.cast_sum, n.2]
    have h5 : ∑ x, (μ x - e) * n.1 x * coh u n.1 = (∑ x, μ x * n.1 x) * coh u n.1 - e * (∑ x, (n.1 x : ℝ)) * coh u n.1 := by
      rw [sum_mul, mul_sum, sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [sum_congr rfl fun x _ => h1 x, h5, ← h4]
    simp only [toF_apply, zero_mul, zero_div, add_zero]
    ring
  rw [hg2, eq_div_iff (wt_pos n.1).ne'] at hg
  linarith

/-- Equality in the theorem for free bosons. -/
theorem free_equality [Nonempty V] (t : V → V → ℝ) (μ : V → ℝ) (hs : ∀ x y, t x y = t y x) (h0 : ∀ x y, 0 ≤ t x y)
    (u : V → ℝ) (hu : ∀ x, 0 < u x) (e : ℝ) (he : ∀ x, μ x * u x - ∑ y, (if x ≠ y then t x y * u y else 0) = e * u x)
    (N : ℕ) (hN : 1 ≤ N) :
    2 * energy t μ (fun _ => 0) N = energy t μ (fun _ => 0) (N + 1) + energy t μ (fun _ => 0) (N - 1) := by
  rw [free t μ hs h0 u hu e he, free t μ hs h0 u hu e he, free t μ hs h0 u hu e he, Nat.cast_sub hN]
  push_cast
  ring

/-- Two sites, hopping amplitude one, no other terms: `E N = -N`. -/
theorem two_sites_free (N : ℕ) : energy (fun _ _ : Bool => 1) (fun _ => 0) (fun _ => 0) N = -N := by
  rw [free (V := Bool) (fun _ _ => 1) (fun _ => 0) (fun _ _ => rfl) (fun _ _ => zero_le_one) (fun _ => 1) (fun _ => one_pos) (-1)
    (by intro x; cases x <;> simp) N]
  ring

/-- The matrix element between `|1, 1⟩` and `|2, 0⟩`. -/
theorem ham_two_sites (t : Bool → Bool → ℝ) (μ U : Bool → ℝ) (n m : Conf Bool 2) (hn : n.1 = fun b => if b then 2 else 0)
    (hm : m.1 = fun _ => 1) : ham t μ U 2 n m = -(√2 * t true false) := by
  have hne : n ≠ m := by
    intro h
    have := congrFun (congrArg Subtype.val h) false
    rw [hn, hm] at this
    simp at this
  have h1 : ((fun b : Bool => if b then 2 else 0) + Pi.single false 1 = (fun _ => 1) + Pi.single true 1) := by decide
  have h2 : ¬ ((fun b : Bool => if b then 2 else 0) + Pi.single true 1 = (fun _ => 1) + Pi.single false 1) := by decide
  unfold ham
  rw [if_neg hne, hn, hm]
  simp only [Fintype.sum_bool, h1, h2]
  norm_num
  ring

end BoseHubbard
