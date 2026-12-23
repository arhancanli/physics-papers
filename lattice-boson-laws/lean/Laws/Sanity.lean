import Mathlib
import Laws.Statement

/-!
# Tests of the definitions, and an example that shows that law 1 needs the on-site form of the repulsion

Two sites, two bosons, hopping amplitude 1, `μ = 0`, `U = u` at both sites, and in addition a repulsion `w n_0 n_1` between the sites. In terms of
`q a b c = a X_0² + b X_0 X_1 + c X_1²`:

* `two_sites`: for `u = 3`, `w = 0` the eigenvalues are `-1`, `3`, `4` (the matrix `(3, -√2, 0; -√2, 0, -√2; 0, -√2, 3)`).
* `fails_with_neighbour_repulsion`: for `u = 1`, `w = 4` the lowest eigenvalue is `0`, with the ground state `(X_0² + X_0 X_1 + X_1²) / √5`, and
  `|⟨n_0 n_1⟩ - ⟨n_0⟩ ⟨n_1⟩| = 4/5 > 16/25 = |⟨a*_0 a_1⟩|²`: law 1 is false for this model.
-/

open Finset MvPolynomial
open scoped ComplexConjugate

namespace Laws

/-- Hopping amplitude one between two sites. -/
def t2 : Fin 2 → Fin 2 → ℝ := fun x y => if x = y then 0 else 1

/-- The Hamiltonian of two sites with an additional repulsion `w n_0 n_1`. -/
noncomputable def HamW (u w : ℝ) (f : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  Ham t2 (fun _ => 0) (fun _ => u) f + C (w : ℂ) * (X 0 * pderiv 0 (X 1 * pderiv 1 f))

noncomputable def q (a b c : ℂ) : MvPolynomial (Fin 2) ℂ := C a * X 0 ^ 2 + C b * (X 0 * X 1) + C c * X 1 ^ 2

/-- The exponent `(i, j)`. -/
noncomputable def ex (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

theorem ex0 (i j : ℕ) : ex i j 0 = i := by simp [ex]
theorem ex1 (i j : ℕ) : ex i j 1 = j := by simp [ex]
theorem ex_eq (m : Fin 2 →₀ ℕ) (i j : ℕ) : ex i j = m ↔ m 0 = i ∧ m 1 = j := by
  constructor
  · rintro rfl; exact ⟨ex0 i j, ex1 i j⟩
  · rintro ⟨h0, h1⟩
    ext x
    fin_cases x
    · exact (ex0 i j).trans h0.symm
    · exact (ex1 i j).trans h1.symm

theorem q_mon (a b c : ℂ) : q a b c = monomial (ex 2 0) a + monomial (ex 1 1) b + monomial (ex 0 2) c := by
  have h0 : (X 0 ^ 2 : MvPolynomial (Fin 2) ℂ) = monomial (ex 2 0) 1 := by rw [X_pow_eq_monomial]; simp [ex]
  have h1 : (X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) = monomial (ex 0 2) 1 := by rw [X_pow_eq_monomial]; simp [ex]
  have h2 : (X 0 * X 1 : MvPolynomial (Fin 2) ℂ) = monomial (ex 1 1) 1 := by
    rw [X, X, monomial_mul]; simp [ex]
  rw [q, h0, h1, h2, C_mul_monomial, C_mul_monomial, C_mul_monomial, mul_one, mul_one, mul_one]

theorem q_coeff (a b c : ℂ) (m : Fin 2 →₀ ℕ) : (q a b c).coeff m
    = (if ex 2 0 = m then a else 0) + (if ex 1 1 = m then b else 0) + (if ex 0 2 = m then c else 0) := by
  rw [q_mon]
  simp only [← coeff_monomial]
  rfl

theorem q20 (a b c : ℂ) : (q a b c).coeff (ex 2 0) = a := by rw [q_coeff]; simp [ex_eq, ex0, ex1]
theorem q11 (a b c : ℂ) : (q a b c).coeff (ex 1 1) = b := by rw [q_coeff]; simp [ex_eq, ex0, ex1]
theorem q02 (a b c : ℂ) : (q a b c).coeff (ex 0 2) = c := by rw [q_coeff]; simp [ex_eq, ex0, ex1]

theorem q_inj {a b c a' b' c' : ℂ} (h : q a b c = q a' b' c') : a = a' ∧ b = b' ∧ c = c' :=
  ⟨by rw [← q20 a b c, h, q20], by rw [← q11 a b c, h, q11], by rw [← q02 a b c, h, q02]⟩

theorem q_has (a b c : ℂ) : Has 2 (q a b c) := by
  intro m hm
  rw [q_coeff] at hm
  by_contra h
  rw [Fin.sum_univ_two] at h
  refine hm ?_
  rw [if_neg, if_neg, if_neg] <;> simp [ex_eq] <;> omega

/-- Every state of two bosons on two sites is some `q a b c`. -/
theorem has_two {f : MvPolynomial (Fin 2) ℂ} (h : Has 2 f) : ∃ a b c, f = q a b c := by
  refine ⟨f.coeff (ex 2 0), f.coeff (ex 1 1), f.coeff (ex 0 2), MvPolynomial.ext _ _ fun m => ?_⟩
  by_cases hm : m 0 + m 1 = 2
  · obtain h1 | h1 | h1 : (m 0 = 2 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 1) ∨ (m 0 = 0 ∧ m 1 = 2) := by omega
    · rw [← (ex_eq m 2 0).mpr h1, q20]
    · rw [← (ex_eq m 1 1).mpr h1, q11]
    · rw [← (ex_eq m 0 2).mpr h1, q02]
  · have h1 : f.coeff m = 0 := by
      by_contra h2
      have := h m h2
      rw [Fin.sum_univ_two] at this
      exact hm this
    rw [h1, q_coeff, if_neg, if_neg, if_neg] <;> simp [ex_eq] <;> omega

theorem q_smul (e a b c : ℂ) : C e * q a b c = q (e * a) (e * b) (e * c) := by
  simp only [q, map_mul]; ring

theorem d0 (a b c : ℂ) : pderiv 0 (q a b c) = C (2 * a) * X 0 + C b * X 1 := by
  simp [q, pderiv_pow, pderiv_X]; simp only [show (C 2 : MvPolynomial (Fin 2) ℂ) = 2 from map_ofNat (C : ℂ →+* MvPolynomial (Fin 2) ℂ) 2]; ring
theorem d1 (a b c : ℂ) : pderiv 1 (q a b c) = C b * X 0 + C (2 * c) * X 1 := by
  simp [q, pderiv_pow, pderiv_X]; simp only [show (C 2 : MvPolynomial (Fin 2) ℂ) = 2 from map_ofNat (C : ℂ →+* MvPolynomial (Fin 2) ℂ) 2]; ring

theorem n0 (a b c : ℂ) : X 0 * pderiv 0 (q a b c) = q (2 * a) b 0 := by rw [d0]; simp [q]; ring
theorem n1 (a b c : ℂ) : X 1 * pderiv 1 (q a b c) = q 0 b (2 * c) := by rw [d1]; simp [q]; ring
theorem h01 (a b c : ℂ) : X 0 * pderiv 1 (q a b c) = q b (2 * c) 0 := by rw [d1]; simp [q]; ring
theorem h10 (a b c : ℂ) : X 1 * pderiv 0 (q a b c) = q 0 (2 * a) b := by rw [d0]; simp [q]; ring
theorem p0 (a b c : ℂ) : X 0 * (X 0 * pderiv 0 (pderiv 0 (q a b c))) = q (2 * a) 0 0 := by rw [d0]; simp [q, pderiv_X]; ring
theorem p1 (a b c : ℂ) : X 1 * (X 1 * pderiv 1 (pderiv 1 (q a b c))) = q 0 0 (2 * c) := by rw [d1]; simp [q, pderiv_X]; ring

theorem HamW_q (u w : ℝ) (a b c : ℂ) : HamW u w (q a b c) = q (u * a - b) (w * b - 2 * a - 2 * c) (u * c - b) := by
  simp only [HamW, Ham, Fin.sum_univ_two, n0, n1, h01, h10, p0, p1, t2]
  simp only [if_true, if_false, zero_ne_one, one_ne_zero, Complex.ofReal_zero, Complex.ofReal_one, map_zero, zero_mul, map_one, one_mul, zero_add,
    add_zero]
  simp only [q, map_mul, map_sub, map_ofNat, map_zero]
  have h : (C ((u / 2 : ℝ) : ℂ) : MvPolynomial (Fin 2) ℂ) * 2 = C (u : ℂ) := by
    rw [← map_ofNat (C : ℂ →+* MvPolynomial (Fin 2) ℂ) 2, ← C_mul]; congr 1; push_cast; ring
  linear_combination (C a * X 0 ^ 2 + C c * X 1 ^ 2) * h

/-- The eigenvalue equation for `q a b c`. -/
theorem eig_q (u w e : ℝ) (a b c : ℂ) : HamW u w (q a b c) = C (e : ℂ) * q a b c
    ↔ u * a - b = e * a ∧ w * b - 2 * a - 2 * c = e * b ∧ u * c - b = e * c := by
  rw [HamW_q, q_smul]
  exact ⟨q_inj, fun h => by rw [h.1, h.2.1, h.2.2]⟩

theorem HamW_zero (u : ℝ) (f : MvPolynomial (Fin 2) ℂ) : HamW u 0 f = Ham t2 (fun _ => 0) (fun _ => u) f := by simp [HamW]

theorem q_ne {a b c : ℂ} (h : a ≠ 0) : q a b c ≠ 0 := fun h0 => h (by rw [← q20 a b c, h0]; rfl)

/-- Two sites, `t = 1`, `U = 3`, two bosons: the eigenvalues are `-1`, `3`, `4`. -/
theorem two_sites : Eigen t2 (fun _ => 0) (fun _ => 3) 2 = {-1, 3, 4} := by
  ext e
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨f, h0, h1, h2⟩
    obtain ⟨a, b, c, rfl⟩ := has_two h1
    rw [← HamW_zero, eig_q] at h2
    obtain ⟨e1, e2, e3⟩ := h2
    push_cast at e1 e2 e3
    by_cases h3 : e = 3
    · exact Or.inr (Or.inl h3)
    have h3' : (e : ℂ) - 3 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h3)
    have hac : a = c := by
      refine mul_left_cancel₀ h3' ?_
      linear_combination e3 - e1
    subst hac
    have ha : a ≠ 0 := by
      rintro rfl
      have hb : b = 0 := by linear_combination -e1
      subst hb
      exact h0 (by simp [q])
    have h4 : ((e : ℂ) + 1) * (e - 4) = 0 := by
      refine mul_left_cancel₀ ha ?_
      linear_combination -(e : ℂ) * e1 + e2
    rcases mul_eq_zero.mp h4 with h5 | h5
    · left
      have : (e : ℂ) = ((-1 : ℝ) : ℂ) := by push_cast; linear_combination h5
      exact_mod_cast this
    · right; right
      have : (e : ℂ) = ((4 : ℝ) : ℂ) := by push_cast; linear_combination h5
      exact_mod_cast this
  · rintro (rfl | rfl | rfl)
    · refine ⟨q 1 4 1, q_ne one_ne_zero, q_has _ _ _, ?_⟩
      rw [← HamW_zero, eig_q]; push_cast; norm_num
    · refine ⟨q 1 0 (-1), q_ne one_ne_zero, q_has _ _ _, ?_⟩
      rw [← HamW_zero, eig_q]; push_cast; norm_num
    · refine ⟨q 1 (-1) 1, q_ne one_ne_zero, q_has _ _ _, ?_⟩
      rw [← HamW_zero, eig_q]; push_cast; norm_num

theorem IP_q (a b c a' b' c' : ℂ) : IP (q a b c) (q a' b' c') = 2 * (conj a * a') + conj b * b' + 2 * (conj c * c') := by
  have hs : (q a b c).support ⊆ {ex 2 0, ex 1 1, ex 0 2} := by
    intro m hm
    rw [mem_support_iff, q_coeff] at hm
    simp only [mem_insert, mem_singleton]
    by_contra h
    push Not at h
    refine hm ?_
    rw [if_neg h.1.symm, if_neg h.2.1.symm, if_neg h.2.2.symm]; simp
  rw [IP, sum_subset hs fun m _ hm => by rw [notMem_support_iff.mp hm]; simp]
  have n1 : ex 2 0 ∉ ({ex 1 1, ex 0 2} : Finset (Fin 2 →₀ ℕ)) := by simp [ex_eq, ex0, ex1]
  have n2 : ex 1 1 ∉ ({ex 0 2} : Finset (Fin 2 →₀ ℕ)) := by simp [ex_eq, ex0, ex1]
  rw [sum_insert n1, sum_insert n2, sum_singleton]
  simp only [q20, q11, q02, Fin.prod_univ_two, ex0, ex1]
  simp only [Nat.factorial]
  push_cast
  ring

/-- **Law 1 is false with a repulsion between the two sites** (`u = 1`, `w = 4`, two bosons): `0` is the lowest eigenvalue, `ψ` is a normalised
ground state, and the correlation of the particle numbers is larger than `|⟨a*_0 a_1⟩|²`. -/
theorem fails_with_neighbour_repulsion :
    IsLeast {e : ℝ | ∃ f : MvPolynomial (Fin 2) ℂ, f ≠ 0 ∧ Has 2 f ∧ HamW 1 4 f = C (e : ℂ) * f} 0 ∧
    ∃ ψ : MvPolynomial (Fin 2) ℂ, Has 2 ψ ∧ IP ψ ψ = 1 ∧ HamW 1 4 ψ = C ((0 : ℝ) : ℂ) * ψ ∧
      ‖gam 0 1 ψ‖ ^ 2 < |num2 0 1 ψ - num 0 ψ * num 1 ψ| := by
  have hg : ∀ s : ℂ, HamW 1 4 (q s s s) = C ((0 : ℝ) : ℂ) * q s s s := fun s => by
    rw [eig_q]; push_cast; exact ⟨by ring, by ring, by ring⟩
  refine ⟨⟨⟨q 1 1 1, q_ne one_ne_zero, q_has _ _ _, hg 1⟩, ?_⟩, ?_⟩
  · rintro e ⟨f, h0, h1, h2⟩
    obtain ⟨a, b, c, rfl⟩ := has_two h1
    rw [eig_q] at h2
    obtain ⟨e1, e2, e3⟩ := h2
    push_cast at e1 e2 e3
    by_contra hc
    have hc : e < 0 := not_le.mp hc
    have hne : ∀ r : ℝ, 0 ≤ r → (e : ℂ) - r ≠ 0 := fun r hr h => by
      have : e - r = 0 := by exact_mod_cast h
      linarith
    have hb : b = 0 := by
      have h3 : (e : ℂ) * ((e - 5) * b) = 0 := by linear_combination (1 - (e : ℂ)) * e2 + 2 * e1 + 2 * e3
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (by simpa using hne 0 le_rfl))).resolve_left (by simpa using hne 5 (by norm_num))
    subst hb
    have ha : a = 0 := (mul_eq_zero.mp (show ((e : ℂ) - 1) * a = 0 by linear_combination -e1)).resolve_left (by simpa using hne 1 (by norm_num))
    have hc' : c = 0 := (mul_eq_zero.mp (show ((e : ℂ) - 1) * c = 0 by linear_combination -e3)).resolve_left (by simpa using hne 1 (by norm_num))
    exact h0 (by rw [ha, hc']; simp [q])
  · obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 < s ∧ s * s = 1 / 5 := ⟨√(1 / 5), by positivity, Real.mul_self_sqrt (by norm_num)⟩
    have hs' : (s : ℂ) * s = 1 / 5 := by rw [← Complex.ofReal_mul, hs]; push_cast; rfl
    refine ⟨q s s s, q_has _ _ _, ?_, hg s, ?_⟩
    · rw [IP_q, Complex.conj_ofReal]; linear_combination 5 * hs'
    · have g : gam 0 1 (q s s s) = ((4 / 5 : ℝ) : ℂ) := by
        rw [gam, h01, IP_q, Complex.conj_ofReal]; push_cast; linear_combination 4 * hs'
      have m0 : num 0 (q s s s) = 1 := by
        have : IP (q s s s) (X 0 * pderiv 0 (q s s s)) = ((1 : ℝ) : ℂ) := by
          rw [n0, IP_q, Complex.conj_ofReal]; push_cast; linear_combination 5 * hs'
        rw [num, this, Complex.ofReal_re]
      have m1 : num 1 (q s s s) = 1 := by
        have : IP (q s s s) (X 1 * pderiv 1 (q s s s)) = ((1 : ℝ) : ℂ) := by
          rw [n1, IP_q, Complex.conj_ofReal]; push_cast; linear_combination 5 * hs'
        rw [num, this, Complex.ofReal_re]
      have m2 : num2 0 1 (q s s s) = 1 / 5 := by
        have : IP (q s s s) (X 0 * pderiv 0 (X 1 * pderiv 1 (q s s s))) = ((1 / 5 : ℝ) : ℂ) := by
          rw [n1, n0, IP_q, Complex.conj_ofReal]; push_cast; linear_combination hs'
        rw [num2, this, Complex.ofReal_re]
      rw [g, m0, m1, m2, Complex.norm_real]
      norm_num [abs_of_neg, abs_of_pos]

end Laws
