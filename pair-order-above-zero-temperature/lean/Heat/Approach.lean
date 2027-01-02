import Heat.Discrete
import Heat.Trotter
import Heat.Riemann
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The limit of many time steps, for one group at fixed `(g, c)`

`a b` is the coupling of the bond `b`, `HH` the sum of the couplings times the products of spins, `Gt A B u v` the time-ordered trace with the matrices `A`, `B` at the
times `u`, `v`, `Yt` its double integral. `lim_PK`, `lim_ON0`, `lim_ON1`, `lim_two`: the limits of the one-group functional with the kernels that
occur in `disc`. Here the commutator `[a, a*] = 1 - 2 n` of the letters, which occur at most once, becomes `1`: the letters at equal times
(`ON`) give `Zt` with the factor `diag(1, 0)` and nothing with the factor `diag(0, 1)`.
-/

open Finset Matrix Filter Topology

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra Matrix.linfty_opNormOneClass

namespace Heat

variable {d L : ℕ} [NeZero L] {s : Type} [Fintype s] [DecidableEq s] [Nonempty s]

section Steps
variable (T₁ T₂ : Site d L → Matrix s s ℂ) (a : Bond d L → ℝ)

/-- The spins of all sites. -/
abbrev Big (d L : ℕ) (s : Type) := Matrix (Site d L → s) (Site d L → s) ℂ

/-- `∏_{b ∈ S} (1 + δ a_b X_x X_y)`. -/
noncomputable def Qp (S : Finset (Bond d L)) (δ : ℝ) : MvPolynomial (Site d L) ℂ :=
  ∏ b ∈ S, (1 + MvPolynomial.C ((δ * a b : ℝ) : ℂ) * (MvPolynomial.X b.1 * MvPolynomial.X (head b)))

theorem Qp0 (S : Finset (Bond d L)) : Qp a S 0 = 1 := by unfold Qp; simp

/-- Its derivative. -/
noncomputable def hp (T : Site d L → Matrix s s ℂ) (S : Finset (Bond d L)) : Big d L s :=
  ∑ b ∈ S, ((a b : ℝ) : ℂ) • (site b.1 (T b.1) * site (head b) (T (head b)))

omit [Nonempty s] in
theorem real_smul_eq (δ : ℝ) (M : Big d L s) : δ • M = ((δ : ℝ) : ℂ) • M := by
  ext i j; rw [Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

theorem Qp_deriv (T : Site d L → Matrix s s ℂ) (S : Finset (Bond d L)) : HasDerivAt (fun δ : ℝ => Ψ T (Qp a S δ)) (hp a T S) 0 := by
  induction S using Finset.induction_on with
  | empty =>
    have : (fun δ : ℝ => Ψ T (Qp a ∅ δ)) = fun _ => 1 := by funext δ; unfold Qp; simp
    rw [this]; unfold hp; rw [sum_empty]; exact hasDerivAt_const _ _
  | insert b S hb ih =>
    set m := site b.1 (T b.1) * site (head b) (T (head b)) with hm
    have e : (fun δ : ℝ => Ψ T (Qp a (insert b S) δ)) = fun δ : ℝ => (1 + δ • (((a b : ℝ) : ℂ) • m)) * Ψ T (Qp a S δ) := by
      funext δ; unfold Qp
      rw [prod_insert hb, map_mul, map_add, map_one, ← MvPolynomial.smul_eq_C_mul, map_smul, map_mul, Ψ_X, Ψ_X, real_smul_eq, smul_smul]
      push_cast; rfl
    have h1 : HasDerivAt (fun δ : ℝ => 1 + δ • (((a b : ℝ) : ℂ) • m)) (((a b : ℝ) : ℂ) • m) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const (((a b : ℝ) : ℂ) • m)).const_add 1
      rw [one_smul] at this; exact this
    rw [e]
    have := h1.mul ih
    rw [Qp0, map_one] at this
    refine this.congr_deriv ?_
    unfold hp; rw [sum_insert hb]; simp [hm]

/-- The sum of couplings times products of spins. -/
noncomputable def HH : Big d L s := hp a T₁ univ + hp a T₂ univ

/-- One time step with the polynomial `m` inserted and only the bonds in `S` in the first factor. -/
noncomputable def VV (m : MvPolynomial (Site d L) ℂ) (S : Finset (Bond d L)) (δ : ℝ) : Big d L s := Ψ T₁ (m * Qp a S δ) * Ψ T₂ (Qp a univ δ)

theorem VV0 (m : MvPolynomial (Site d L) ℂ) (S : Finset (Bond d L)) : VV T₁ T₂ a m S 0 = Ψ T₁ m := by
  unfold VV; rw [Qp0, Qp0, mul_one, map_one, mul_one]

theorem VV_cont (m : MvPolynomial (Site d L) ℂ) (S : Finset (Bond d L)) : ContinuousAt (VV T₁ T₂ a m S) 0 := by
  have : VV T₁ T₂ a m S = fun δ : ℝ => Ψ T₁ m * Ψ T₁ (Qp a S δ) * Ψ T₂ (Qp a univ δ) := by funext δ; unfold VV; rw [map_mul]
  rw [this]
  exact (continuousAt_const.mul (Qp_deriv a T₁ S).continuousAt).mul (Qp_deriv a T₂ univ).continuousAt

theorem U_deriv : HasDerivAt (VV T₁ T₂ a 1 univ) (HH T₁ T₂ a) 0 := by
  have : VV T₁ T₂ a 1 univ = fun δ : ℝ => Ψ T₁ (Qp a univ δ) * Ψ T₂ (Qp a univ δ) := by funext δ; unfold VV; rw [one_mul]
  rw [this]
  have h := (Qp_deriv a T₁ univ).mul (Qp_deriv a T₂ univ)
  rw [Qp0, map_one, map_one] at h
  refine h.congr_deriv ?_
  unfold HH; rw [mul_one, one_mul]

/-- The exponential. -/
noncomputable def Ex (u : ℝ) : Big d L s := NormedSpace.exp (u • HH T₁ T₂ a)

theorem Ex_deriv : HasDerivAt (Ex T₁ T₂ a) (HH T₁ T₂ a) 0 := by
  have := hasDerivAt_exp_smul_const (𝕂 := ℝ) (HH T₁ T₂ a) (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at this; exact this

theorem Ex0 : Ex T₁ T₂ a 0 = 1 := by unfold Ex; rw [zero_smul, NormedSpace.exp_zero]
theorem Ex_pow (δ : ℝ) (k : ℕ) : Ex T₁ T₂ a δ ^ k = Ex T₁ T₂ a (k * δ) := by
  unfold Ex; refine (Matrix.exp_nsmul k (δ • HH T₁ T₂ a)).symm.trans ?_; rw [← Nat.cast_smul_eq_nsmul ℝ k, smul_smul]
theorem Ex_cont : Continuous (Ex T₁ T₂ a) := by
  unfold Ex; exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

/-- The real part of the trace. -/
noncomputable def tr (M : Big d L s) : ℝ := M.trace.re

theorem tr_cont : Continuous (tr : Big d L s → ℝ) := Complex.continuous_re.comp (Matrix.traceLinearMap (Site d L → s) ℂ ℂ).continuous_of_finiteDimensional
theorem fd_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (f : E →ₗ[ℂ] ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * ‖x‖ :=
  ⟨‖LinearMap.toContinuousLinearMap f‖, norm_nonneg _, fun x => (LinearMap.toContinuousLinearMap f).le_opNorm x⟩

theorem tr_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ M M' : Big d L s, |tr M - tr M'| ≤ C * ‖M - M'‖ ∧ |tr M| ≤ C * ‖M‖ := by
  obtain ⟨C, hC, hb⟩ := fd_bound (E := Big d L s) (Matrix.traceLinearMap (Site d L → s) ℂ ℂ)
  have h : ∀ M : Big d L s, |tr M| ≤ C * ‖M‖ := fun M => (Complex.abs_re_le_norm _).trans (hb M)
  refine ⟨C, hC, fun M M' => ⟨?_, h M⟩⟩
  have e : tr M - tr M' = tr (M - M') := by unfold tr; rw [Matrix.trace_sub, Complex.sub_re]
  rw [e]; exact h _

/-- The time-ordered trace with `A` at the time `u` and `B` at the time `v`. -/
noncomputable def Gt (β : ℝ) (A B : Big d L s) (u v : ℝ) : ℝ :=
  if u ≤ v then tr (Ex T₁ T₂ a u * A * Ex T₁ T₂ a (v - u) * B * Ex T₁ T₂ a (β - v)) else tr (Ex T₁ T₂ a v * B * Ex T₁ T₂ a (u - v) * A * Ex T₁ T₂ a (β - u))

theorem Gt_cont (β : ℝ) {A B : Big d L s} (hAB : A * B = B * A) : Continuous fun z : ℝ × ℝ => Gt T₁ T₂ a β A B z.1 z.2 := by
  have hE := Ex_cont T₁ T₂ a
  unfold Gt
  refine Continuous.if_le (tr_cont.comp ?_) (tr_cont.comp ?_) continuous_fst continuous_snd fun z hz => ?_
  · exact ((((hE.comp continuous_fst).mul continuous_const).mul (hE.comp (continuous_snd.sub continuous_fst))).mul continuous_const).mul
      (hE.comp (continuous_const.sub continuous_snd))
  · exact ((((hE.comp continuous_snd).mul continuous_const).mul (hE.comp (continuous_fst.sub continuous_snd))).mul continuous_const).mul
      (hE.comp (continuous_const.sub continuous_fst))
  · rw [hz, sub_self, Ex0, mul_one, mul_one, mul_assoc _ A B, mul_assoc _ B A, hAB]

/-- The double time integral. -/
noncomputable def Yt (β : ℝ) (f : ℝ → ℝ) (A B : Big d L s) : ℝ := ∫ u in (0 : ℝ)..β, ∫ v in (0 : ℝ)..β, f u * f v * Gt T₁ T₂ a β A B u v
/-- The partition function. -/
noncomputable def Zt (β : ℝ) : ℝ := tr (Ex T₁ T₂ a β)

variable {β : ℝ}

/-- The exact ordered product. -/
theorem exact_pair (hβ : 0 < β) (A B : Big d L s) {n : ℕ} {k p : Fin n} (hkp : k ≠ p) :
    tr (ord (insF k p (A * Ex T₁ T₂ a (β / n)) (B * Ex T₁ T₂ a (β / n)) (Ex T₁ T₂ a (β / n)))) = Gt T₁ T₂ a β A B ((k : ℕ) * (β / n)) ((p : ℕ) * (β / n)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt k.2)
  have hδ : 0 < β / n := by positivity
  have h3 : ∀ q : Fin n, ((n - (q : ℕ) : ℕ) : ℝ) * (β / n) = β - (q : ℕ) * (β / n) := fun q => by
    rw [Nat.cast_sub q.2.le, sub_mul]; congr 1; field_simp
  have h2 : ∀ q q' : Fin n, q < q' → (((q' : ℕ) - (q : ℕ) : ℕ) : ℝ) * (β / n) = (q' : ℕ) * (β / n) - (q : ℕ) * (β / n) := fun q q' h => by
    rw [Nat.cast_sub (show (q : ℕ) ≤ q' from h.le), sub_mul]
  unfold Gt
  rcases lt_or_gt_of_ne hkp with h | h
  · have hc : ((k : ℕ) : ℝ) * (β / n) ≤ (p : ℕ) * (β / n) := by
      have : ((k : ℕ) : ℝ) ≤ (p : ℕ) := by exact_mod_cast (show (k : ℕ) ≤ p from h.le)
      gcongr
    rw [if_pos hc, ord_ins2 _ _ _ h, Ex_pow, Ex_pow, Ex_pow, h3, h2 k p h]
  · have hc : ¬ ((k : ℕ) : ℝ) * (β / n) ≤ (p : ℕ) * (β / n) := by
      have : ((p : ℕ) : ℝ) < (k : ℕ) := by exact_mod_cast (show (p : ℕ) < k from h)
      rw [not_le]; gcongr
    rw [if_neg hc, insF_swap hkp, ord_ins2 _ _ _ h, Ex_pow, Ex_pow, Ex_pow, h3, h2 p k h]

/-- **Two insertions.** -/
theorem pair_limit (hβ : 0 < β) {f : ℝ → ℝ} (hf : Continuous f) (m₁ m₂ : MvPolynomial (Site d L) ℂ) (S₁ S₂ : Finset (Bond d L))
    {X : ∀ n : ℕ, Fin n → Fin n → ℝ}
    (hX : ∀ (n : ℕ) (k p : Fin n), k ≠ p → X n k p = tr (ord (insF k p (VV T₁ T₂ a m₁ S₁ (β / n)) (VV T₁ T₂ a m₂ S₂ (β / n)) (VV T₁ T₂ a 1 univ (β / n)))))
    (hC : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ k : Fin n, |X n k k| ≤ C) :
    Tendsto (fun n : ℕ => ∑ k : Fin n, ∑ p : Fin n, ((β / n) * f ((k : ℕ) * (β / n))) * ((β / n) * f ((p : ℕ) * (β / n))) * X n k p) atTop
      (𝓝 (Yt T₁ T₂ a β f (Ψ T₁ m₁) (Ψ T₁ m₂))) := by
  have hc : Ψ T₁ m₁ * Ψ T₁ m₂ = Ψ T₁ m₂ * Ψ T₁ m₁ := by rw [← map_mul, ← map_mul, mul_comm]
  refine limPair hf (Gt_cont T₁ T₂ a β hc) hβ (fun ε hε => ?_) hC
  obtain ⟨C, hC0, hCb⟩ := tr_bound (d := d) (L := L) (s := s)
  have hu := (unif (U_deriv T₁ T₂ a) (by rw [VV0, map_one]) (Ex_deriv T₁ T₂ a) (Ex0 T₁ T₂ a) (VV_cont T₁ T₂ a m₁ S₁) (VV0 T₁ T₂ a m₁ S₁)
    (VV_cont T₁ T₂ a m₂ S₂) (VV0 T₁ T₂ a m₂ S₂) hβ).2 (ε / (C + 1)) (by positivity)
  filter_upwards [hu] with n hn k p hkp
  rw [hX n k p hkp, ← exact_pair T₁ T₂ a hβ _ _ hkp]
  refine ((hCb _ _).1).trans ?_
  calc _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left (hn k p) hC0
    _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

theorem one_bound (hβ : 0 < β) (m : MvPolynomial (Site d L) ℂ) (S : Finset (Bond d L)) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ k : Fin n, |tr (ord (insF k k (VV T₁ T₂ a m S (β / n)) (VV T₁ T₂ a m S (β / n)) (VV T₁ T₂ a 1 univ (β / n))))| ≤ C := by
  obtain ⟨C, hC0, hCb⟩ := tr_bound (d := d) (L := L) (s := s)
  have hu := unif (U_deriv T₁ T₂ a) (by rw [VV0, map_one]) (Ex_deriv T₁ T₂ a) (Ex0 T₁ T₂ a) (VV_cont T₁ T₂ a m S) (VV0 T₁ T₂ a m S)
    (VV_cont T₁ T₂ a m S) (VV0 T₁ T₂ a m S) hβ
  obtain ⟨D, hD⟩ := hu.1
  refine ⟨C * (1 + D), ?_⟩
  filter_upwards [hD, hu.2 1 one_pos] with n h1 h2 k
  refine ((hCb _ 0).2).trans (mul_le_mul_of_nonneg_left ?_ hC0)
  have h3 := norm_le_norm_add_norm_sub' (ord (insF k k (VV T₁ T₂ a m S (β / n)) (VV T₁ T₂ a m S (β / n)) (VV T₁ T₂ a 1 univ (β / n))))
    (ord (insF k k (Ψ T₁ m * Ex T₁ T₂ a (β / n)) (Ψ T₁ m * Ex T₁ T₂ a (β / n)) (Ex T₁ T₂ a (β / n))))
  have := h1 k k; have := h2 k k; linarith

/-- **Equal letters.** -/
theorem one_limit (hβ : 0 < β) (S : Finset (Bond d L)) : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : Fin n,
    |tr (ord (insF k k (VV T₁ T₂ a 1 S (β / n)) (VV T₁ T₂ a 1 S (β / n)) (VV T₁ T₂ a 1 univ (β / n)))) - Zt T₁ T₂ a β| ≤ ε := by
  intro ε hε
  obtain ⟨C, hC0, hCb⟩ := tr_bound (d := d) (L := L) (s := s)
  have h1 : Ψ T₁ (1 : MvPolynomial (Site d L) ℂ) = 1 := map_one _
  have hu := (unif (U_deriv T₁ T₂ a) (by rw [VV0, map_one]) (Ex_deriv T₁ T₂ a) (Ex0 T₁ T₂ a) (VV_cont T₁ T₂ a 1 S) ((VV0 T₁ T₂ a 1 S).trans h1)
    (VV_cont T₁ T₂ a 1 S) ((VV0 T₁ T₂ a 1 S).trans h1) hβ).2 (ε / (C + 1)) (by positivity)
  filter_upwards [hu] with n hn k
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt k.2)
  have e : Zt T₁ T₂ a β = tr (ord (insF k k (1 * Ex T₁ T₂ a (β / n)) (1 * Ex T₁ T₂ a (β / n)) (Ex T₁ T₂ a (β / n)))) := by
    rw [ord_one, Ex_pow]; unfold Zt; congr 2; field_simp
  rw [e]
  refine ((hCb _ _).1).trans ?_
  calc _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left (hn k k) hC0
    _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

/-! ### The steps of the special kernels -/

/-- The polynomial inserted at the bond `b` by the matrix `A`. -/
noncomputable def bm (A : M2) (b : Bond d L) : MvPolynomial (Site d L) ℂ := bf A b.1 (head b)

variable {n : ℕ} {δ : ℝ}

theorem bf_base (b : Bond d L) : bf (dg (δ * a b)) b.1 (head b) = 1 + MvPolynomial.C ((δ * a b : ℝ) : ℂ) * (MvPolynomial.X b.1 * MvPolynomial.X (head b)) := bf_dg _ _ _

omit [Nonempty s] in
theorem step_base (β' : Bond d L → Let n → M2) (k : Fin n) (h1 : ∀ b, β' b (k, true) = dg (δ * a b)) (h2 : ∀ b, β' b (k, false) = dg (δ * a b)) :
    stepOp T₁ T₂ β' k = VV T₁ T₂ a 1 univ δ := by
  unfold stepOp VV Qp; simp only [h1, h2, bf_base, one_mul]
omit [Nonempty s] in
theorem step_one (β' : Bond d L → Let n → M2) (k : Fin n) (b : Bond d L) (A : M2) (hA : β' b (k, true) = A) (h1 : ∀ b', b' ≠ b → β' b' (k, true) = dg (δ * a b'))
    (h2 : ∀ b, β' b (k, false) = dg (δ * a b)) : stepOp T₁ T₂ β' k = VV T₁ T₂ a (bm A b) (univ.erase b) δ := by
  have e1 : ∏ b', bf (β' b' (k, true)) b'.1 (head b') = bm A b * Qp a (univ.erase b) δ := by
    unfold bm Qp; rw [← mul_prod_erase univ _ (mem_univ b), hA]
    exact congrArg _ (prod_congr rfl fun b' hb' => by rw [h1 b' (ne_of_mem_erase hb'), bf_base])
  have e2 : ∏ b', bf (β' b' (k, false)) b'.1 (head b') = Qp a univ δ := prod_congr rfl fun b' _ => by rw [h2, bf_base]
  unfold stepOp VV; rw [e1, e2]
omit [Nonempty s] in
theorem step_two (β' : Bond d L → Let n → M2) (k : Fin n) {b b₂ : Bond d L} (hb : b₂ ≠ b) (A A₂ : M2) (hA : β' b (k, true) = A) (hA₂ : β' b₂ (k, true) = A₂)
    (h1 : ∀ b', b' ≠ b → b' ≠ b₂ → β' b' (k, true) = dg (δ * a b'))
    (h2 : ∀ b, β' b (k, false) = dg (δ * a b)) : stepOp T₁ T₂ β' k = VV T₁ T₂ a (bm A b * bm A₂ b₂) ((univ.erase b).erase b₂) δ := by
  have e1 : ∏ b', bf (β' b' (k, true)) b'.1 (head b') = bm A b * bm A₂ b₂ * Qp a ((univ.erase b).erase b₂) δ := by
    unfold bm Qp; rw [← mul_prod_erase univ _ (mem_univ b), ← mul_prod_erase (univ.erase b) _ (mem_erase.2 ⟨hb, mem_univ b₂⟩), hA, hA₂, ← mul_assoc]
    exact congrArg _ (prod_congr rfl fun b' hb' => by rw [h1 b' (ne_of_mem_erase (mem_of_mem_erase hb')) (ne_of_mem_erase hb'), bf_base])
  have e2 : ∏ b', bf (β' b' (k, false)) b'.1 (head b') = Qp a univ δ := prod_congr rfl fun b' _ => by rw [h2, bf_base]
  unfold stepOp VV; rw [e1, e2]

end Steps

/-! ### The functional `TT` -/
section Functional
variable (T₁ T₂ : Bool → Matrix s s ℂ) (hre : ∀ (e : Bool) (n : ℕ) (M : Let n → ℕ), (vert (T₁ e) (T₂ e) M).im = 0)
  (g : Site d L → Bool) (lam : ℝ) (c : Bond d L → SignType)

include hre in
omit [Nonempty s] in
theorem TT_tens {n : ℕ} (β' : Bond d L → Let n → M2) :
    TT T₁ T₂ g (fun b => tens (β' b)) = tr (ord (stepOp (fun x => T₁ (g x)) (fun x => T₂ (g x)) β')) := by
  have h := words (fun x => T₁ (g x)) (fun x => T₂ (g x)) β'
  have h1 : ∀ (e : Bool) (M : Let n → ℕ), (((vert (T₁ e) (T₂ e) M).re : ℝ) : ℂ) = vert (T₁ e) (T₂ e) M := fun e M => Complex.ext (by simp) (by simp [hre])
  unfold tr; rw [← h]; unfold TT rv
  rw [Complex.re_sum]; refine sum_congr rfl fun σ _ => ?_
  rw [← Complex.ofReal_re ((∏ x, _) * _)]; congr 1; push_cast
  congr 1; exact prod_congr rfl fun x _ => h1 _ _

omit [Nonempty s] in
theorem TT_zero {n : ℕ} (κ : Bond d L → Matrix (Wd (Let n)) (Wd (Let n)) ℝ) (b : Bond d L) : TT T₁ T₂ g (put κ b 0) = 0 := by
  have := TT_put_smul T₁ T₂ g κ b 0 0; rwa [zero_smul, zero_mul] at this

/-- The amplitudes of the letters: only the letters `(k, true)` are used. -/
noncomputable def amp (β : ℝ) (f : ℝ → ℝ) (n : ℕ) (i : Let n) : ℝ := if i.2 = true then (β / n) * f ((i.1 : ℕ) * (β / n)) else 0

theorem amp_sum {E : Type} [AddCommGroup E] [Module ℝ E] (β : ℝ) (f : ℝ → ℝ) (n : ℕ) (X : Let n → E) :
    ∑ i, amp β f n i • X i = ∑ k : Fin n, ((β / n) * f ((k : ℕ) * (β / n))) • X (k, true) := by
  rw [Fintype.sum_prod_type]; refine sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_bool]; simp [amp]

/-- The couplings at fixed signs. -/
noncomputable def cp (b : Bond d L) : ℝ := lam * (c b : ℝ)

omit [NeZero L] in
theorem base_eq {n : ℕ} (δ : ℝ) : (base (δ * lam) c : Bond d L → Matrix (Wd (Let n)) (Wd (Let n)) ℝ) = fun b => tens fun _ => dg (δ * cp lam c b) := by
  funext b; unfold base DD cp; rw [mul_assoc]

local notation "S1" => fun x => T₁ (g x)
local notation "S2" => fun x => T₂ (g x)

variable {β : ℝ} (hβ : 0 < β) {f : ℝ → ℝ} (hf : Continuous f)
include hre hβ hf

theorem lim_PK (b : Bond d L) (A A' : M2) :
    Tendsto (fun n : ℕ => TT T₁ T₂ g (put (base (n := n) (β / n * lam) c) b (PK (amp β f n) (β / n * lam * (c b : ℝ)) A A'))) atTop
      (𝓝 (Yt S1 S2 (cp lam c) β f (Ψ S1 (bm A b)) (Ψ S1 (bm A' b)))) := by
  have hX := pair_limit S1 S2 (cp lam c) hβ hf (bm A b) (bm A' b) (univ.erase b) (univ.erase b)
    (X := fun n k p => TT T₁ T₂ g (put (base (n := n) (β / n * lam) c) b (tens (sh (β / n * lam * (c b : ℝ)) A A' (k, true) (p, true))))) ?_ ?_
  · refine hX.congr fun n => ?_
    unfold PK; simp only [mul_smul]
    rw [show (∑ k, ∑ p, amp β f n k • amp β f n p • tens (sh (β / n * lam * (c b : ℝ)) A A' k p))
        = ∑ k : Fin n, ((β / n) * f ((k : ℕ) * (β / n))) • ∑ p : Fin n, ((β / n) * f ((p : ℕ) * (β / n))) • tens (sh (β / n * lam * (c b : ℝ)) A A' (k, true) (p, true)) from by
      simp only [← smul_sum]; rw [amp_sum]; exact sum_congr rfl fun k _ => by rw [amp_sum]]
    rw [TT_put_sum]; refine sum_congr rfl fun k _ => ?_
    rw [TT_put_smul, TT_put_sum, mul_sum]; refine sum_congr rfl fun p _ => ?_
    rw [TT_put_smul]; ring
  · intro n k p hkp
    have e : put (base (n := n) (β / n * lam) c) b (tens (sh (β / n * lam * (c b : ℝ)) A A' (k, true) (p, true)))
        = fun b' => tens (if b' = b then sh (β / n * lam * (c b : ℝ)) A A' (k, true) (p, true) else fun _ => dg (β / n * cp lam c b')) := by
      funext b'; unfold put; rw [base_eq]; split_ifs <;> rfl
    have hx : β / n * lam * (c b : ℝ) = β / n * cp lam c b := by unfold cp; ring
    rw [e, TT_tens T₁ T₂ hre]; congr 2; funext k0; unfold insF
    by_cases h1 : k0 = k
    · subst h1; rw [if_pos rfl]
      exact step_one _ _ _ _ _ b A (by simp [sh, hkp]) (fun b' hb' => by simp [hb']) fun b' => by split_ifs with hb <;> simp [sh, hx, hb]
    · rw [if_neg h1]
      by_cases h2 : k0 = p
      · subst h2; rw [if_pos rfl]
        exact step_one _ _ _ _ _ b A' (by simp [sh, h1]) (fun b' hb' => by simp [hb']) fun b' => by split_ifs with hb <;> simp [sh, hx, hb]
      · rw [if_neg h2]
        exact step_base _ _ _ _ _ (fun b' => by split_ifs with hb <;> simp [sh, h1, h2, hx, hb]) fun b' => by split_ifs with hb <;> simp [sh, hx, hb]
  · refine ⟨0, Eventually.of_forall fun n k => ?_⟩
    have : tens (sh (β / n * lam * (c b : ℝ)) A A' ((k, true) : Let n) (k, true)) = 0 := tens_zero (k, true) (by simp [sh])
    rw [this, TT_zero, abs_zero]

omit [Nonempty s] hf hβ in
theorem on_val (b : Bond d L) (C : M2) (n : ℕ) (k : Fin n) : TT T₁ T₂ g (put (base (n := n) (β / n * lam) c) b (tens (sh1 (β / n * lam * (c b : ℝ)) C (k, true))))
    = tr (ord (insF k k (VV S1 S2 (cp lam c) (bm C b) (univ.erase b) (β / n)) (VV S1 S2 (cp lam c) (bm C b) (univ.erase b) (β / n)) (VV S1 S2 (cp lam c) 1 univ (β / n)))) := by
  have e : put (base (n := n) (β / n * lam) c) b (tens (sh1 (β / n * lam * (c b : ℝ)) C (k, true)))
      = fun b' => tens (if b' = b then sh1 (β / n * lam * (c b : ℝ)) C (k, true) else fun _ => dg (β / n * cp lam c b')) := by
    funext b'; unfold put; rw [base_eq]; split_ifs <;> rfl
  have hx : β / n * lam * (c b : ℝ) = β / n * cp lam c b := by unfold cp; ring
  rw [e, TT_tens T₁ T₂ hre]; congr 2; funext k0; unfold insF
  by_cases h1 : k0 = k
  · subst h1; rw [if_pos rfl]
    exact step_one _ _ _ _ _ b C (by simp [sh1]) (fun b' hb' => by simp [hb']) fun b' => by split_ifs with hb <;> simp [sh1, hx, hb]
  · rw [if_neg h1, if_neg h1]
    exact step_base _ _ _ _ _ (fun b' => by split_ifs with hb <;> simp [sh1, h1, hx, hb]) fun b' => by split_ifs with hb <;> simp [sh1, hx, hb]

omit [Nonempty s] hre hf hβ in
theorem on_sum (b : Bond d L) (C : M2) (n : ℕ) : TT T₁ T₂ g (put (base (n := n) (β / n * lam) c) b (ON (amp β f n) (β / n * lam * (c b : ℝ)) C))
    = ∑ k : Fin n, ((β / n) * f ((k : ℕ) * (β / n))) ^ 2 * TT T₁ T₂ g (put (base (n := n) (β / n * lam) c) b (tens (sh1 (β / n * lam * (c b : ℝ)) C (k, true)))) := by
  unfold ON
  rw [show (∑ k, amp β f n k ^ 2 • tens (sh1 (β / n * lam * (c b : ℝ)) C k)) = ∑ k : Fin n, ((β / n) * f ((k : ℕ) * (β / n))) ^ 2 • tens (sh1 (β / n * lam * (c b : ℝ)) C (k, true)) from by
    rw [Fintype.sum_prod_type]; refine sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_bool]; simp [amp]]
  rw [TT_put_sum]; exact sum_congr rfl fun k _ => TT_put_smul _ _ _ _ _ _ _

theorem lim_ON1 (b : Bond d L) (C : M2) :
    Tendsto (fun n : ℕ => TT T₁ T₂ g (put (base (n := n) (β / n * lam) c) b (ON (amp β f n) (β / n * lam * (c b : ℝ)) C))) atTop (𝓝 0) := by
  simp only [on_sum]
  refine limZero hf hβ ?_
  simp only [on_val T₁ T₂ hre]
  exact one_bound S1 S2 (cp lam c) hβ (bm C b) (univ.erase b)

/-- With the factor `1/δ` the letters at equal times give the partition function. -/
theorem lim_ON0 (b : Bond d L) :
    Tendsto (fun n : ℕ => (β / n)⁻¹ * TT T₁ T₂ g (put (base (n := n) (β / n * lam) c) b (ON (amp β f n) (β / n * lam * (c b : ℝ)) e0))) atTop
      (𝓝 (Zt S1 S2 (cp lam c) β * ∫ u in (0 : ℝ)..β, f u ^ 2)) := by
  have h := limOne (g := fun u => f u ^ 2) (by fun_prop) hβ (Y := fun n k => TT T₁ T₂ g (put (base (n := n) (β / n * lam) c) b (tens (sh1 (β / n * lam * (c b : ℝ)) e0 (k, true)))))
    (Z := Zt S1 S2 (cp lam c) β) (by
      have h1 : bm e0 b = (1 : MvPolynomial (Site d L) ℂ) := bf_e0 _ _
      simp only [on_val T₁ T₂ hre, h1]; exact one_limit S1 S2 (cp lam c) hβ (univ.erase b))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [on_sum, mul_sum]; refine sum_congr rfl fun k _ => ?_
  have := hβ.ne'; field_simp

/-- **Letters on two bonds.** -/
theorem lim_two {b b₂ : Bond d L} (hb : b₂ ≠ b) (e e' : Bool) :
    Tendsto (fun n : ℕ => TT T₁ T₂ g (put (put (base (n := n) (β / n * lam) c) b (ins (amp β f n) (β / n * lam * (c b : ℝ)) e)) b₂ (ins (amp β f n) (β / n * lam * (c b₂ : ℝ)) e'))) atTop
      (𝓝 (Yt S1 S2 (cp lam c) β f (Ψ S1 (bm (if e = true then uu else uuᵀ) b)) (Ψ S1 (bm (if e' = true then uu else uuᵀ) b₂)))) := by
  set A : Bool → M2 := fun e => if e = true then uu else uuᵀ with hA
  have hins : ∀ (n : ℕ) (x : ℝ) (e : Bool), ins (amp β f n) x e = ∑ k : Fin n, ((β / n) * f ((k : ℕ) * (β / n))) • tens (sh1 x (A e) ((k, true) : Let n)) := by
    intro n x e
    have h0 : ins (amp β f n) x e = ∑ i, amp β f n i • tens (sh1 x (A e) i) := by
      cases e
      · simp only [ins, hA, Bool.false_eq_true, if_false]; rw [ra_T, mul_sum]; refine sum_congr rfl fun i _ => ?_
        rw [mul_smul_comm]; unfold DD; rw [tens_mul]; congr 2; funext j; unfold at1 sh1; split_ifs
        · exact dg_uuT x
        · exact mul_one _
      · simp only [ins, hA, if_true]; unfold ra; rw [sum_mul]; refine sum_congr rfl fun i _ => ?_
        rw [smul_mul_assoc]; unfold DD; rw [tens_mul]; congr 2; funext j; unfold at1 sh1; split_ifs
        · exact uu_dg x
        · exact one_mul _
    rw [h0, amp_sum]
  have hval : ∀ (n : ℕ) (k p : Fin n), put (put (base (n := n) (β / n * lam) c) b (tens (sh1 (β / n * lam * (c b : ℝ)) (A e) (k, true)))) b₂
        (tens (sh1 (β / n * lam * (c b₂ : ℝ)) (A e') (p, true)))
      = fun b' => tens (if b' = b₂ then sh1 (β / n * lam * (c b₂ : ℝ)) (A e') (p, true) else if b' = b then sh1 (β / n * lam * (c b : ℝ)) (A e) (k, true)
          else fun _ => dg (β / n * cp lam c b')) := by
    intro n k p; funext b'; unfold put; rw [base_eq]; split_ifs <;> rfl
  have hx : ∀ (n : ℕ) (b : Bond d L), β / n * lam * (c b : ℝ) = β / n * cp lam c b := fun n b => by unfold cp; ring
  have hX := pair_limit S1 S2 (cp lam c) hβ hf (bm (A e) b) (bm (A e') b₂) (univ.erase b) (univ.erase b₂)
    (X := fun n k p => TT T₁ T₂ g (put (put (base (n := n) (β / n * lam) c) b (tens (sh1 (β / n * lam * (c b : ℝ)) (A e) (k, true)))) b₂
        (tens (sh1 (β / n * lam * (c b₂ : ℝ)) (A e') (p, true))))) ?_ ?_
  · refine hX.congr fun n => ?_
    rw [hins, hins, TT_put_sum, sum_comm]; refine sum_congr rfl fun p _ => ?_
    rw [TT_put_smul, put_comm _ hb, TT_put_sum, mul_sum]; refine sum_congr rfl fun k _ => ?_
    rw [TT_put_smul, ← put_comm _ hb]; ring
  · intro n k p hkp
    rw [hval, TT_tens T₁ T₂ hre]; congr 2; funext k0; unfold insF
    have hfalse : ∀ b', (if b' = b₂ then sh1 (β / n * lam * (c b₂ : ℝ)) (A e') ((p, true) : Let n) else if b' = b then sh1 (β / n * lam * (c b : ℝ)) (A e) (k, true)
        else fun _ => dg (β / n * cp lam c b')) (k0, false) = dg (β / n * cp lam c b') := by
      intro b'; split_ifs with h1 h2
      · subst h1; simp [sh1, hx]
      · subst h2; simp [sh1, hx]
      · rfl
    by_cases h1 : k0 = k
    · subst h1; rw [if_pos rfl]
      refine step_one _ _ _ _ _ b (A e) (by simp [sh1, hb.symm]) (fun b' hb' => ?_) hfalse
      split_ifs with h3
      · subst h3; simp [sh1, hkp, hx]
      · rfl
    · rw [if_neg h1]
      by_cases h2 : k0 = p
      · subst h2; rw [if_pos rfl]
        refine step_one _ _ _ _ _ b₂ (A e') (by simp [sh1]) (fun b' hb' => ?_) hfalse
        rw [if_neg hb']; split_ifs with h3
        · subst h3; simp [sh1, h1, hx]
        · rfl
      · rw [if_neg h2]
        refine step_base _ _ _ _ _ (fun b' => ?_) hfalse
        split_ifs with h3 h4
        · subst h3; simp [sh1, h2, hx]
        · subst h4; simp [sh1, h1, hx]
        · rfl
  · obtain ⟨C, hC⟩ := one_bound S1 S2 (cp lam c) hβ (bm (A e) b * bm (A e') b₂) ((univ.erase b).erase b₂)
    refine ⟨C, ?_⟩
    filter_upwards [hC] with n hn k
    refine le_of_eq_of_le ?_ (hn k)
    congr 1
    rw [hval, TT_tens T₁ T₂ hre]; congr 2; funext k0; unfold insF
    have hfalse : ∀ b', (if b' = b₂ then sh1 (β / n * lam * (c b₂ : ℝ)) (A e') ((k, true) : Let n) else if b' = b then sh1 (β / n * lam * (c b : ℝ)) (A e) (k, true)
        else fun _ => dg (β / n * cp lam c b')) (k0, false) = dg (β / n * cp lam c b') := by
      intro b'; split_ifs with h1 h2
      · subst h1; simp [sh1, hx]
      · subst h2; simp [sh1, hx]
      · rfl
    by_cases h1 : k0 = k
    · subst h1; rw [if_pos rfl]
      exact step_two _ _ _ _ _ hb (A e) (A e') (by simp [sh1, hb.symm]) (by simp [sh1]) (fun b' h3 h4 => by simp [h3, h4]) hfalse
    · rw [if_neg h1, if_neg h1]
      refine step_base _ _ _ _ _ (fun b' => ?_) hfalse
      split_ifs with h3 h4
      · subst h3; simp [sh1, h1, hx]
      · subst h4; simp [sh1, h1, hx]
      · rfl

end Functional
end Heat
