import PairOrder.Nodal.Singlet
import PairOrder.Nodal.Statement
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Plane waves

* `wave_orth`, `wave_orth'`, `parseval`, `parseval'`, `inversion`: the plane waves of the allowed momenta are a basis.
* `wave_wrap`: a place outside the lattice is a site of the torus, up to one sign at the antiperiodic edge.
* `pow_sub_mean_le`, `norm_ph_mul`: the factors of the grid in Fourier space, `|a - 1| |b - 1| = 2 |cos p₁ - cos p₂|`.
-/

open Finset Complex

namespace PairOrder.Nodal

section Sums

/-- A nontrivial root of unity sums to zero. -/
theorem sum_root {L : ℕ} (hL : 0 < L) {k : ℤ} (hk : |k| < L) (h0 : k ≠ 0) :
    ∑ j : Fin L, exp ((2 * Real.pi * k / L : ℝ) * (j : ℕ) * I) = 0 := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  set w := exp ((2 * Real.pi * k / L : ℝ) * I) with hw
  have h1 : ∀ j : ℕ, exp ((2 * Real.pi * k / L : ℝ) * j * I) = w ^ j := by
    intro j; rw [hw, ← exp_nat_mul]; congr 1; ring
  have h2 : w ^ L = 1 := by
    rw [hw, ← exp_nat_mul, exp_eq_one_iff]; refine ⟨k, ?_⟩
    push_cast; field_simp
  have h3 : w ≠ 1 := by
    rw [hw, Ne, exp_eq_one_iff]
    rintro ⟨m, hm⟩
    have h4 : (k : ℂ) = m * L := by
      have h7 : (2 * Real.pi * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
      refine mul_left_cancel₀ h7 ?_
      calc (2 * Real.pi * I : ℂ) * k = ((2 * Real.pi * k / L : ℝ) * I) * L := by push_cast; field_simp
        _ = m * (2 * Real.pi * I) * L := by rw [hm]
        _ = _ := by ring
    have h5 : k = m * L := by exact_mod_cast h4
    have h6 : (L : ℤ) ∣ k := ⟨m, by rw [h5]; ring⟩
    exact h0 (Int.eq_zero_of_abs_lt_dvd h6 hk)
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range (fun j => w ^ j)]
  have h7 := mul_geom_sum w L
  rw [h2, sub_self] at h7
  exact (mul_eq_zero.mp h7).resolve_left (sub_ne_zero.mpr h3)

theorem sum_fin_exp {L : ℕ} (hL : 0 < L) (a b : Fin L) :
    ∑ j : Fin L, exp ((2 * Real.pi * (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ) : ℤ) / L : ℝ) * (j : ℕ) * I) = if a = b then (L : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp
  · refine sum_root hL ?_ ?_
    · rw [abs_lt]; have := a.2; have := b.2; omega
    · intro h'; apply h; ext; omega

end Sums

section Parseval

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- A matrix with orthonormal columns keeps the norm of every family of vectors. -/
theorem isometry_sum (A : α → β → ℂ) (hA : ∀ b b', ∑ a, starRingEnd ℂ (A a b) * A a b' = if b = b' then 1 else 0)
    (f : β → K) : ∑ a, ‖∑ b, A a b • f b‖ ^ 2 = ∑ b, ‖f b‖ ^ 2 := by
  have h1 : ((∑ a, ‖∑ b, A a b • f b‖ ^ 2 : ℝ) : ℂ) = ((∑ b, ‖f b‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have e : ∀ a, ((‖∑ b, A a b • f b‖ : ℂ)) ^ 2 = ∑ b, ∑ b', (starRingEnd ℂ (A a b) * A a b') * inner ℂ (f b) (f b') := by
      intro a
      have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ b, A a b • f b)
      rw [sum_inner] at this
      refine Eq.trans this.symm (sum_congr rfl fun b _ => ?_)
      rw [inner_sum]; refine sum_congr rfl fun b' _ => ?_
      rw [inner_smul_left, inner_smul_right, mul_assoc]
    simp only [e]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    simp only [← sum_mul, hA]
    rw [sum_eq_single b]
    · rw [if_pos rfl, one_mul]; exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f b)
    · intro b' _ hb; rw [if_neg hb.symm, zero_mul]
    · simp
  exact_mod_cast h1

end Parseval

section Waves

variable {L : ℕ}

theorem wave_orth (hL : 0 < L) (q q' : Site L) :
    ∑ x, starRingEnd ℂ (wave q' x) * wave q x = if q' = q then 1 else 0 := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have e : ∀ x : Site L, starRingEnd ℂ (wave q' x) * wave q x = ((L : ℂ)⁻¹ * (L : ℂ)⁻¹)
      * (exp ((2 * Real.pi * (((q.1 : ℕ) : ℤ) - ((q'.1 : ℕ) : ℤ) : ℤ) / L : ℝ) * (x.1 : ℕ) * I)
        * exp ((2 * Real.pi * (((q.2 : ℕ) : ℤ) - ((q'.2 : ℕ) : ℤ) : ℤ) / L : ℝ) * (x.2 : ℕ) * I)) := by
    intro x
    rw [wave, wave, map_mul, ← exp_conj, map_mul, conj_I, conj_ofReal, map_inv₀, map_natCast, ← exp_add,
      mul_mul_mul_comm, ← exp_add]
    congr 2
    simp only [mom₁, mom₂]; push_cast; ring
  simp only [e]
  rw [← mul_sum, Fintype.sum_prod_type]
  simp only [← mul_sum, ← sum_mul, sum_fin_exp hL]
  by_cases h1 : q.1 = q'.1
  · by_cases h2 : q.2 = q'.2
    · rw [if_pos h1, if_pos h2, if_pos (Prod.ext h1.symm h2.symm)]; field_simp
    · rw [if_neg h2, if_neg (fun h => h2 (congrArg Prod.snd h).symm)]; ring
  · rw [if_neg h1, if_neg (fun h => h1 (congrArg Prod.fst h).symm)]; ring

theorem wave_orth' (hL : 0 < L) (x y : Site L) :
    ∑ q, starRingEnd ℂ (wave q x) * wave q y = if x = y then 1 else 0 := by
  let U : Matrix (Site L) (Site L) ℂ := Matrix.of fun q x => wave q x
  have h1 : U * U.conjTranspose = 1 := by
    ext q q'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have := wave_orth hL q q'
    simp only [U, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [show (if q = q' then (1 : ℂ) else 0) = if q' = q then 1 else 0 by simp only [eq_comm], ← this]
    exact sum_congr rfl fun x _ => mul_comm _ _
  have h3 : U.conjTranspose * U = 1 := mul_eq_one_comm.mp h1
  have h2 := congrFun (congrFun h3 x) y
  rwa [Matrix.mul_apply, Matrix.one_apply] at h2

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The Fourier components of a field. -/
noncomputable def hat (f : Site L → K) (q : Site L) : K := ∑ y, starRingEnd ℂ (wave q y) • f y

theorem parseval (hL : 0 < L) (f : Site L → K) : ∑ q, ‖hat f q‖ ^ 2 = ∑ y, ‖f y‖ ^ 2 := by
  refine isometry_sum (fun q y => starRingEnd ℂ (wave q y)) (fun y y' => ?_) f
  simp only [conj_conj]
  rw [show (if y = y' then (1 : ℂ) else 0) = if y' = y then 1 else 0 by simp only [eq_comm], ← wave_orth' hL y' y]
  exact sum_congr rfl fun q _ => mul_comm _ _

theorem parseval' (hL : 0 < L) (g : Site L → K) : ∑ y, ‖∑ q, wave q y • g q‖ ^ 2 = ∑ q, ‖g q‖ ^ 2 :=
  isometry_sum (fun y q => wave q y) (fun q q' => wave_orth hL q' q) g

theorem inversion (hL : 0 < L) (f : Site L → K) (x : Site L) : ∑ q, wave q x • hat f q = f x := by
  simp only [hat, smul_sum, smul_smul]
  rw [sum_comm]
  simp only [← sum_smul]
  rw [sum_eq_single x]
  · have := wave_orth' hL x x
    rw [if_pos rfl] at this
    rw [show ∑ q, wave q x * starRingEnd ℂ (wave q x) = 1 by rw [← this]; exact sum_congr rfl fun q _ => mul_comm _ _,
      one_smul]
  · intro y _ hy
    have := wave_orth' hL y x
    rw [if_neg hy] at this
    rw [show ∑ q, wave q x * starRingEnd ℂ (wave q y) = 0 by rw [← this]; exact sum_congr rfl fun q _ => mul_comm _ _,
      zero_smul]
  · simp

/-- A plane wave outside the lattice is, up to one sign for all momenta, the wave at a site. -/
theorem wave_wrap (hL : 0 < L) (n₁ n₂ : ℤ) : ∃ (x : Site L) (a : ℂ), (L : ℤ) ∣ n₁ - (x.1 : ℕ) ∧ (L : ℤ) ∣ n₂ - (x.2 : ℕ) ∧
    ∀ q : Site L, (L : ℂ)⁻¹ * exp (((mom₁ q * n₁ + mom₂ q * n₂ : ℝ) : ℂ) * I) = a * wave q x := by
  have hL0 : (0 : ℤ) < L := by exact_mod_cast hL
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have a1 := Int.emod_nonneg n₁ hL0.ne'
  have a2 := Int.emod_nonneg n₂ hL0.ne'
  have b1 := Int.emod_lt_of_pos n₁ hL0
  have b2 := Int.emod_lt_of_pos n₂ hL0
  have c1 : (((n₁ % L).toNat : ℕ) : ℤ) = n₁ % L := Int.toNat_of_nonneg a1
  have c2 : (((n₂ % L).toNat : ℕ) : ℤ) = n₂ % L := Int.toNat_of_nonneg a2
  have d1 := Int.emod_add_mul_ediv n₁ L
  have d2 := Int.emod_add_mul_ediv n₂ L
  refine ⟨(⟨(n₁ % L).toNat, by omega⟩, ⟨(n₂ % L).toNat, by omega⟩), exp ((n₂ / L : ℤ) * (Real.pi * I)), ?_, ?_, ?_⟩
  · refine ⟨n₁ / L, ?_⟩; simp only [c1]; linarith
  · refine ⟨n₂ / L, ?_⟩; simp only [c2]; linarith
  · intro q
    have f1 : (n₁ : ℂ) = ((n₁ % L).toNat : ℕ) + L * (n₁ / L : ℤ) := by
      have : n₁ = ((n₁ % L).toNat : ℕ) + L * (n₁ / L) := by rw [c1]; exact d1.symm
      exact_mod_cast congrArg (fun t : ℤ => (t : ℂ)) this
    have f2 : (n₂ : ℂ) = ((n₂ % L).toNat : ℕ) + L * (n₂ / L : ℤ) := by
      have : n₂ = ((n₂ % L).toNat : ℕ) + L * (n₂ / L) := by rw [c2]; exact d2.symm
      exact_mod_cast congrArg (fun t : ℤ => (t : ℂ)) this
    rw [wave, mul_left_comm, ← exp_add]
    congr 1
    refine exp_eq_exp_iff_exists_int.mpr ⟨(q.1 : ℕ) * (n₁ / L) + (q.2 : ℕ) * (n₂ / L), ?_⟩
    simp only [mom₁, mom₂]; push_cast
    rw [f1, f2]; field_simp; ring

/-- Two nearby powers of a complex number of absolute value one. -/
theorem pow_sub_mean_le {n : ℕ} (hn : 0 < n) {a : ℂ} (ha : ‖a‖ = 1) (i : Fin n) :
    ‖a ^ (i : ℕ) - (n : ℂ)⁻¹ * ∑ i' : Fin n, a ^ (i' : ℕ)‖ ≤ n * ‖a - 1‖ := by
  have h1 : ∀ k : ℕ, ‖a ^ k - 1‖ ≤ k * ‖a - 1‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have : a ^ (k + 1) - 1 = a ^ k * (a - 1) + (a ^ k - 1) := by ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_pow, ha, one_pow, one_mul]; push_cast; linarith
  have h2 : ∀ j k : ℕ, j ≤ k → ‖a ^ k - a ^ j‖ ≤ (k - j : ℕ) * ‖a - 1‖ := by
    intro j k h
    have : a ^ k - a ^ j = a ^ j * (a ^ (k - j) - 1) := by rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' h]
    rw [this, norm_mul, norm_pow, ha, one_pow, one_mul]; exact h1 _
  have h3 : ∀ j k : Fin n, ‖a ^ (k : ℕ) - a ^ (j : ℕ)‖ ≤ n * ‖a - 1‖ := by
    intro j k
    rcases le_total (j : ℕ) k with h | h
    · refine (h2 _ _ h).trans ?_; gcongr; have := k.2; omega
    · rw [norm_sub_rev]; refine (h2 _ _ h).trans ?_; gcongr; have := j.2; omega
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : a ^ (i : ℕ) - (n : ℂ)⁻¹ * ∑ i' : Fin n, a ^ (i' : ℕ) = (n : ℂ)⁻¹ * ∑ i' : Fin n, (a ^ (i : ℕ) - a ^ (i' : ℕ)) := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  rw [e, norm_mul, norm_inv, norm_natCast]
  have h4 : ‖∑ i' : Fin n, (a ^ (i : ℕ) - a ^ (i' : ℕ))‖ ≤ n * (n * ‖a - 1‖) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i' _ => h3 i' i).trans (le_of_eq ?_))
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn'' : (0 : ℝ) < n := by exact_mod_cast hn
  calc (n : ℝ)⁻¹ * _ ≤ (n : ℝ)⁻¹ * (n * (n * ‖a - 1‖)) := by gcongr
    _ = _ := by field_simp

/-- The two diagonal phases of a momentum. -/
noncomputable def phA (q : Site L) : ℂ := exp (((mom₁ q + mom₂ q : ℝ) : ℂ) * I)
noncomputable def phB (q : Site L) : ℂ := exp (((mom₁ q - mom₂ q : ℝ) : ℂ) * I)

theorem norm_phA (q : Site L) : ‖phA q‖ = 1 := norm_exp_ofReal_mul_I _
theorem norm_phB (q : Site L) : ‖phB q‖ = 1 := norm_exp_ofReal_mul_I _

theorem norm_ph_mul (q : Site L) :
    ‖phA q - 1‖ * ‖phB q - 1‖ = 2 * |Real.cos (mom₁ q) - Real.cos (mom₂ q)| := by
  have e : (phA q - 1) * (phB q - 1) = exp ((mom₁ q : ℝ) * I) * ((2 * (Real.cos (mom₁ q) - Real.cos (mom₂ q)) : ℝ) : ℂ) := by
    have a1 : phA q = exp ((mom₁ q : ℝ) * I) * exp ((mom₂ q : ℝ) * I) := by rw [phA, ← exp_add]; congr 1; push_cast; ring
    have a2 : phB q = exp ((mom₁ q : ℝ) * I) * exp (-(mom₂ q : ℝ) * I) := by rw [phB, ← exp_add]; congr 1; push_cast; ring
    have c1 : ((2 * (Real.cos (mom₁ q) - Real.cos (mom₂ q)) : ℝ) : ℂ)
        = (exp ((mom₁ q : ℝ) * I) + exp (-(mom₁ q : ℝ) * I)) - (exp ((mom₂ q : ℝ) * I) + exp (-(mom₂ q : ℝ) * I)) := by
      push_cast; rw [Complex.cos, Complex.cos]; ring
    have b1 : exp ((mom₁ q : ℝ) * I) * exp (-(mom₁ q : ℝ) * I) = 1 := by rw [← exp_add]; simp
    have b2 : exp ((mom₂ q : ℝ) * I) * exp (-(mom₂ q : ℝ) * I) = 1 := by rw [← exp_add]; simp
    rw [a1, a2, c1]
    linear_combination (exp ((mom₁ q : ℝ) * I)) ^ 2 * b2 - b1
  rw [← norm_mul, e, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_real, Real.norm_eq_abs, abs_mul, abs_two]

end Waves

end PairOrder.Nodal
