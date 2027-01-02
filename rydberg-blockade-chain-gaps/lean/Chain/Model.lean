import Chain.Tools
import Mathlib.InformationTheory.Hamming
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The ring of `n + 1` atoms with blockade, its Trotter matrices, and the trace read along the ring. -/

namespace Chain

open Matrix Finset Filter Topology

/-- No two neighbours on the ring are both excited. -/
def Allowed {n : ℕ} (s : Fin (n + 1) → Bool) : Prop := ∀ x, ¬ (s x = true ∧ s (x + 1) = true)

instance {n : ℕ} : DecidablePred (Allowed (n := n)) := fun _ => inferInstanceAs (Decidable (∀ _, _))

/-- The allowed words of the ring of `n + 1` atoms. -/
abbrev Word (n : ℕ) := {s : Fin (n + 1) → Bool // Allowed s}

/-- The number of excited atoms. -/
def ups {n : ℕ} (s : Fin (n + 1) → Bool) : ℕ := (univ.filter fun x => s x = true).card

/-- `σ ½ ∑ P σˣ P - Δ ∑ n_x` on the allowed words, `σ = 1` or `-1`. -/
noncomputable def ham (n : ℕ) (Δ σ : ℝ) : Matrix (Word n) (Word n) ℝ := fun s s' =>
  if s.1 = s'.1 then -Δ * ups s.1 else if hammingDist s.1 s'.1 = 1 then σ / 2 else 0

theorem ham_symm (n : ℕ) (Δ σ : ℝ) : (ham n Δ σ).IsHermitian := by
  ext s s'
  simp only [ham, conjTranspose_apply, star_trivial]
  by_cases h : s.1 = s'.1
  · rw [if_pos h, if_pos h.symm, h]
  · rw [if_neg h, if_neg (Ne.symm h), hammingDist_comm]

/-! ### One step in time -/

/-- One atom in one time step `t`: weight `e^(tc)` if excited, `t h` for a flip. -/
noncomputable def tau (c h t : ℝ) (p q : Bool) : ℝ := (if p = true then Real.exp (t * c) else 1) * if p = q then 1 else t * h

noncomputable def trot (n : ℕ) (c h t : ℝ) : Matrix (Word n) (Word n) ℝ := fun s s' => ∏ x, tau c h t (s.1 x) (s'.1 x)

theorem trot_eq (n : ℕ) (c h t : ℝ) (s s' : Word n) :
    trot n c h t s s' = Real.exp (t * (c * ups s.1)) * (t * h) ^ hammingDist s.1 s'.1 := by
  unfold trot tau
  rw [prod_mul_distrib, prod_ite, prod_const, prod_const_one, mul_one, prod_ite, prod_const_one, one_mul, prod_const,
    ← Real.exp_nat_mul]
  congr 2
  · unfold ups; ring

theorem trot_zero (n : ℕ) (c h : ℝ) : trot n c h 0 = 1 := by
  ext s s'
  rw [trot_eq, zero_mul, zero_mul, Real.exp_zero, one_mul, Matrix.one_apply]
  by_cases e : s = s'
  · rw [if_pos e, e, hammingDist_self, pow_zero]
  · rw [if_neg e, zero_pow]
    rw [hammingDist_ne_zero]; exact fun h => e (Subtype.ext h)

/-- The generator: `c n_x` on the diagonal, `h` for one flip. -/
noncomputable def gen (n : ℕ) (c h : ℝ) : Matrix (Word n) (Word n) ℝ := fun s s' =>
  if s.1 = s'.1 then c * ups s.1 else if hammingDist s.1 s'.1 = 1 then h else 0

theorem gen_eq (n : ℕ) (Δ b : ℝ) : gen n (b * Δ) (b / 2) = (-b) • ham n Δ (-1) := by
  ext s s'
  simp only [gen, ham, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

section limit
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem trot_deriv (n : ℕ) (c h : ℝ) : HasDerivAt (trot n c h) (gen n c h) 0 := by
  have entry : ∀ s s' : Word n, HasDerivAt (fun t => trot n c h t s s') (gen n c h s s') 0 := fun s s' => by
    simp only [trot_eq]
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (t * (c * ups s.1))) (c * ups s.1) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (c * (ups s.1 : ℝ))).exp
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ => (t * h) ^ hammingDist s.1 s'.1)
        (hammingDist s.1 s'.1 * (0 * h) ^ (hammingDist s.1 s'.1 - 1) * (1 * h)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const h).pow _
    have h3 : HasDerivAt ((fun t : ℝ => Real.exp (t * (c * ups s.1))) * fun t : ℝ => (t * h) ^ hammingDist s.1 s'.1)
        (c * ups s.1 * (0 * h) ^ hammingDist s.1 s'.1 + Real.exp (0 * (c * ups s.1)) *
          (hammingDist s.1 s'.1 * (0 * h) ^ (hammingDist s.1 s'.1 - 1) * (1 * h))) 0 := HasDerivAt.mul h1 h2
    refine HasDerivAt.congr_deriv (f := fun t : ℝ => Real.exp (t * (c * ups s.1)) * (t * h) ^ hammingDist s.1 s'.1) h3 ?_
    unfold gen
    by_cases e : s.1 = s'.1
    · rw [if_pos e, e, hammingDist_self]; simp
    · have e0 : hammingDist s.1 s'.1 ≠ 0 := hammingDist_ne_zero.2 e
      rw [if_neg e]
      by_cases e1 : hammingDist s.1 s'.1 = 1
      · rw [if_pos e1, e1]; simp
      · rw [if_neg e1, zero_mul, zero_pow e0, zero_pow (by omega)]; simp
  have e : trot n c h = fun t => ∑ s, ∑ s', trot n c h t s s' • Matrix.single s s' (1 : ℝ) := by
    funext t
    conv_lhs => rw [Matrix.matrix_eq_sum_single (trot n c h t)]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  have e' : gen n c h = ∑ s, ∑ s', gen n c h s s' • Matrix.single s s' (1 : ℝ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (gen n c h)]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [e, e']
  exact HasDerivAt.fun_sum fun s _ => HasDerivAt.fun_sum fun s' _ => (entry s s').smul_const _

instance (n : ℕ) : Nonempty (Word n) := ⟨⟨fun _ => false, fun _ h => by simp at h⟩⟩

theorem trace_trot_tendsto (n : ℕ) (c h : ℝ) :
    Tendsto (fun m : ℕ => trace (trot n c h (1 / ((m : ℝ) + 1)) ^ (m + 1))) atTop
      (𝓝 (trace (NormedSpace.exp (gen n c h)))) := by
  have h1 := tendsto_pow_exp (trot_deriv n c h) (trot_zero n c h)
  have h2 : Continuous (Matrix.traceLinearMap (Word n) ℝ ℝ) := LinearMap.continuous_of_finiteDimensional _
  exact (h2.tendsto _).comp h1

end limit

/-- The sign of the flip term does not matter: conjugation with `(-1)^(number of excited atoms)`. -/
theorem trace_exp_sign (n : ℕ) (Δ b : ℝ) :
    trace (NormedSpace.exp ((-b) • ham n Δ 1)) = trace (NormedSpace.exp (gen n (b * Δ) (b / 2))) := by
  set D : Matrix (Word n) (Word n) ℝ := diagonal fun s => (-1 : ℝ) ^ ups s.1 with hD
  have hDD : D * D = 1 := by
    rw [hD, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext s
    rw [← mul_pow]; norm_num
  have hinv : D⁻¹ = D := Matrix.inv_eq_right_inv hDD
  have hU : IsUnit D := ⟨⟨D, D, hDD, hDD⟩, rfl⟩
  have par : ∀ s s' : Word n, hammingDist s.1 s'.1 = 1 → (-1 : ℝ) ^ ups s.1 * (-1 : ℝ) ^ ups s'.1 = -1 := fun s s' hd => by
    have hp : ∀ s : Fin (n + 1) → Bool, (-1 : ℝ) ^ ups s = ∏ x, if s x = true then (-1 : ℝ) else 1 := fun s => by
      rw [prod_ite, prod_const, prod_const_one, mul_one]; rfl
    rw [hp, hp, ← prod_mul_distrib]
    have : ∀ x, ((if s.1 x = true then (-1 : ℝ) else 1) * if s'.1 x = true then (-1 : ℝ) else 1) =
        if s.1 x ≠ s'.1 x then -1 else 1 := fun x => by
      cases s.1 x <;> cases s'.1 x <;> norm_num
    rw [prod_congr rfl fun x _ => this x, prod_ite, prod_const, prod_const_one, mul_one]
    unfold hammingDist at hd
    rw [hd, pow_one]
  have e : gen n (b * Δ) (b / 2) = D * ((-b) • ham n Δ 1) * D⁻¹ := by
    rw [hinv]; ext s s'
    rw [hD, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [gen, ham, Matrix.smul_apply, smul_eq_mul]
    by_cases e0 : s.1 = s'.1
    · rw [if_pos e0, if_pos e0, ← e0]
      have : ((-1 : ℝ) ^ ups s.1) * (-1) ^ ups s.1 = 1 := by rw [← mul_pow]; norm_num
      linear_combination (-b * Δ * ups s.1 : ℝ) * this
    · rw [if_neg e0, if_neg e0]
      by_cases e1 : hammingDist s.1 s'.1 = 1
      · rw [if_pos e1, if_pos e1]; linear_combination (b / 2) * par s s' e1
      · rw [if_neg e1, if_neg e1]; ring
  rw [e, Matrix.exp_conj _ _ hU, hinv, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hDD, Matrix.one_mul]

/-! ### The same sum read along the ring -/

/-- Weight of the history of one atom on `m + 1` time steps. -/
noncomputable def wt (m : ℕ) (c h t : ℝ) (p : Fin (m + 1) → Bool) : ℝ := ∏ i, tau c h t (p i) (p (i + 1))

/-- Two histories fit next to each other. -/
def Fits {m : ℕ} (p q : Fin (m + 1) → Bool) : Prop := ∀ i, ¬ (p i = true ∧ q i = true)

instance {m : ℕ} (p q : Fin (m + 1) → Bool) : Decidable (Fits p q) := inferInstanceAs (Decidable (∀ _, _))

/-- The operator along the ring for `m + 1` time steps. -/
noncomputable def ker (m : ℕ) (c h t : ℝ) : Matrix (Fin (m + 1) → Bool) (Fin (m + 1) → Bool) ℝ := fun p q =>
  √(wt m c h t p) * (if Fits p q then 1 else 0) * √(wt m c h t q)

theorem tau_nonneg {c h t : ℝ} (h0 : 0 ≤ h) (t0 : 0 ≤ t) (p q : Bool) : 0 ≤ tau c h t p q := by
  unfold tau; split_ifs <;> positivity

theorem wt_nonneg {m : ℕ} {c h t : ℝ} (h0 : 0 ≤ h) (t0 : 0 ≤ t) (p : Fin (m + 1) → Bool) : 0 ≤ wt m c h t p :=
  prod_nonneg fun _ _ => tau_nonneg h0 t0 _ _

theorem ker_symm (m : ℕ) (c h t : ℝ) : (ker m c h t).IsHermitian := by
  ext p q
  simp only [ker, conjTranspose_apply, star_trivial]
  have : Fits q p ↔ Fits p q := forall_congr' fun i => by rw [and_comm]
  rw [if_congr this rfl rfl]; ring

theorem ker_nonneg {m : ℕ} {c h t : ℝ} (p q : Fin (m + 1) → Bool) : 0 ≤ ker m c h t p q := by
  unfold ker; split_ifs <;> positivity

/-- Lemma 1 for finitely many time steps: `Tr T^(m+1) = Tr K^(n+1)`. -/
theorem trace_swap (n m : ℕ) {c h t : ℝ} (h0 : 0 ≤ h) (t0 : 0 ≤ t) :
    trace (trot n c h t ^ (m + 1)) = trace (ker m c h t ^ (n + 1)) := by
  rw [trace_pow_cycle, trace_pow_cycle]
  have L : ∑ s : Fin (m + 1) → Word n, ∏ i, trot n c h t (s i) (s (i + 1)) =
      ∑ a : Fin (m + 1) → Fin (n + 1) → Bool,
        if ∀ i, Allowed (a i) then ∏ i, ∏ x, tau c h t (a i x) (a (i + 1) x) else 0 := by
    rw [← sum_filter, ← sum_subtype_eq_sum_filter, subtype_univ,
      ← (Equiv.subtypePiEquivPi (p := fun (_ : Fin (m + 1)) (s : Fin (n + 1) → Bool) => Allowed s)).sum_comp]
    exact sum_congr rfl fun a _ => rfl
  rw [L, ← (Equiv.piComm fun (_ : Fin (n + 1)) (_ : Fin (m + 1)) => Bool).sum_comp]
  refine sum_congr rfl fun p _ => ?_
  have R : ∏ x, ker m c h t (p x) (p (x + 1)) =
      (∏ x, wt m c h t (p x)) * ∏ x, if Fits (p x) (p (x + 1)) then (1 : ℝ) else 0 := by
    unfold ker
    rw [prod_mul_distrib, prod_mul_distrib]
    have e1 : ∏ x, √(wt m c h t (p (x + 1))) = ∏ x, √(wt m c h t (p x)) :=
      Equiv.prod_comp (Equiv.addRight (1 : Fin (n + 1))) fun x => √(wt m c h t (p x))
    rw [e1, mul_right_comm, ← prod_mul_distrib]
    congr 1
    exact prod_congr rfl fun x _ => Real.mul_self_sqrt (wt_nonneg h0 t0 _)
  rw [R]
  have hc : (∀ i, Allowed fun x => p x i) ↔ ∀ x, Fits (p x) (p (x + 1)) := forall_comm
  show (if ∀ i, Allowed fun x => p x i then ∏ i, ∏ x, tau c h t (p x i) (p x (i + 1)) else 0) = _
  by_cases H : ∀ x, Fits (p x) (p (x + 1))
  · rw [if_pos (hc.2 H), prod_congr rfl fun x _ => if_pos (H x), prod_const_one, mul_one, Finset.prod_comm]; rfl
  · rw [if_neg fun h => H (hc.1 h)]
    push Not at H
    obtain ⟨x, hx⟩ := H
    have hz : ∏ x, (if Fits (p x) (p (x + 1)) then (1 : ℝ) else 0) = 0 := prod_eq_zero (mem_univ x) (if_neg hx)
    rw [hz, mul_zero]

/-- `Tr exp(-b H_N) = lim Tr K^N`, `N = n + 1`, for the Hamiltonian `½ ∑ P σˣ P - Δ ∑ n_x`. -/
theorem trace_ker_tendsto (n : ℕ) (Δ : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun m : ℕ => trace (ker m (b * Δ) (b / 2) (1 / ((m : ℝ) + 1)) ^ (n + 1))) atTop
      (𝓝 (∑ i, Real.exp (-b * (ham_symm n Δ 1).eigenvalues i))) := by
  rw [← trace_exp_eq, trace_exp_sign]
  refine (trace_trot_tendsto n (b * Δ) (b / 2)).congr fun m => ?_
  exact trace_swap n m (by positivity) (by positivity)

end Chain
