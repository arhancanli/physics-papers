/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoChargedOrder.Stable
import NoChargedOrder.Flow

/-!
# Polynomials in several variables without zeros in the right half plane

`Cmp K F`: `|F(v)| ≤ ∏ (1 + |v_i - u_i| / Re u_i)^K |F(u)|` for all `u, v` with positive real parts.  This holds if `F` has no zeros there (`cmp_of_ne`), and it is kept
in limits.  `extract`: derivatives in one variable have no zeros either, as long as the function is not constant in this variable.
`prodE`: products of operators `M_i exp (u_i N_i)` with nilpotent `N_i`.
-/

open Matrix Finset Filter Topology
open scoped Nat Matrix.Norms.Operator

namespace NoChargedOrder

/-- All variables have a positive real part. -/
def Pos {m : ℕ} (u : Fin m → ℂ) : Prop := ∀ i, 0 < (u i).re

/-- The constant of one variable. -/
noncomputable def cq (u v : ℂ) : ℝ := 1 + ‖v - u‖ / u.re

theorem cq_nonneg {u : ℂ} (hu : 0 < u.re) (v : ℂ) : 0 ≤ cq u v := by unfold cq; positivity

theorem cq_self (u : ℂ) : cq u u = 1 := by simp [cq]

/-- Polynomial of degree at most `K` in every variable. -/
def PolyEach {m : ℕ} (K : ℕ) (F : (Fin m → ℂ) → ℂ) : Prop :=
  ∀ u i, ∃ p : Polynomial ℂ, p.natDegree ≤ K ∧ ∀ z, F (Function.update u i z) = p.eval z

/-- The comparison of values. -/
def Cmp {m : ℕ} (K : ℕ) (F : (Fin m → ℂ) → ℂ) : Prop := ∀ u v, Pos u → Pos v → ‖F v‖ ≤ (∏ i, cq (u i) (v i) ^ K) * ‖F u‖

theorem Pos.update {m : ℕ} {u : Fin m → ℂ} (hu : Pos u) (i : Fin m) {z : ℂ} (hz : 0 < z.re) : Pos (Function.update u i z) := by
  intro j
  by_cases h : j = i
  · subst h; simpa using hz
  · simpa [h] using hu j

theorem cmp_of_ne {m : ℕ} {K : ℕ} {F : (Fin m → ℂ) → ℂ} (hP : PolyEach K F) (hN : ∀ u, Pos u → F u ≠ 0) : Cmp K F := by
  intro u v hu hv
  have key : ∀ s : Finset (Fin m), ‖F (fun i => if i ∈ s then v i else u i)‖ ≤ (∏ i ∈ s, cq (u i) (v i) ^ K) * ‖F u‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have hw : Pos (fun j => if j ∈ s then v j else u j) := fun j => by
        by_cases hj : j ∈ s
        · simpa [hj] using hv j
        · simpa [hj] using hu j
      have e1 : (fun j => if j ∈ insert i s then v j else u j) = Function.update (fun j => if j ∈ s then v j else u j) i (v i) := by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      have e2 : (fun j => if j ∈ s then v j else u j) = Function.update (fun j => if j ∈ s then v j else u j) i (u i) := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [hi]
        · simp [hj]
      obtain ⟨p, hp, h⟩ := hP (fun j => if j ∈ s then v j else u j) i
      have h1 := eval_le p K hp (fun z hz => by rw [← h]; exact hN _ (hw.update i hz)) (u i) (v i) (hu i)
      rw [← h, ← h, ← e1, ← e2] at h1
      rw [prod_insert hi]
      calc _ ≤ cq (u i) (v i) ^ K * ‖F (fun j => if j ∈ s then v j else u j)‖ := h1
        _ ≤ cq (u i) (v i) ^ K * ((∏ i ∈ s, cq (u i) (v i) ^ K) * ‖F u‖) := by
            gcongr; exact pow_nonneg (cq_nonneg (hu i) _) _
        _ = _ := by ring
  simpa using key univ

theorem Cmp.lim {m : ℕ} {K : ℕ} {ι : Type} {l : Filter ι} [l.NeBot] {F : ι → (Fin m → ℂ) → ℂ} {F' : (Fin m → ℂ) → ℂ} (h : ∀ᶠ n in l, Cmp K (F n))
    (hl : ∀ u, Tendsto (fun n => F n u) l (𝓝 (F' u))) : Cmp K F' := fun u v hu hv =>
  le_of_tendsto_of_tendsto (hl v).norm ((hl u).norm.const_mul _) (h.mono fun _ hn => hn u v hu hv)

/-- The comparison with a point of the boundary. -/
theorem Cmp.bdry {m : ℕ} {K : ℕ} {F : (Fin m → ℂ) → ℂ} (h : Cmp K F) (hc : Continuous F) (u v : Fin m → ℂ) (hu : Pos u) (hv : ∀ i, 0 ≤ (v i).re) :
    ‖F v‖ ≤ (∏ i, cq (u i) (v i) ^ K) * ‖F u‖ := by
  have c1 : Continuous fun δ : ℝ => fun i => v i + (δ : ℂ) := continuous_pi fun i => continuous_const.add Complex.continuous_ofReal
  have c2 : Continuous fun δ : ℝ => (∏ i, cq (u i) (v i + (δ : ℂ)) ^ K) * ‖F u‖ := by
    unfold cq
    refine (continuous_finsetProd _ fun i _ => ?_).mul continuous_const
    exact (continuous_const.add ((((continuous_const.add Complex.continuous_ofReal).sub continuous_const).norm).div_const _)).pow _
  have l1 := ((hc.comp c1).norm.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have l2 := (c2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have := le_of_tendsto_of_tendsto l1 l2 (eventually_nhdsWithin_of_forall fun δ hδ => h u (fun i => v i + (δ : ℂ)) hu fun i => by
    have : (0 : ℝ) < δ := hδ
    have := hv i
    simp only [Complex.add_re, Complex.ofReal_re]; linarith)
  simpa using this

theorem Cmp.ne {m : ℕ} {K : ℕ} {F : (Fin m → ℂ) → ℂ} (h : Cmp K F) (hc : Continuous F) (v : Fin m → ℂ) (hv : ∀ i, 0 ≤ (v i).re) (h0 : F v ≠ 0)
    (u : Fin m → ℂ) (hu : Pos u) : F u ≠ 0 := fun h1 => by
  have := h.bdry hc u v hu hv
  rw [h1, norm_zero, mul_zero] at this
  exact h0 (norm_le_zero_iff.1 this)

/-- The first variable is set to zero. -/
theorem Cmp.drop {m : ℕ} {K : ℕ} {F : (Fin (m + 1) → ℂ) → ℂ} (h : Cmp K F) (hc : Continuous F) : Cmp K fun θ : Fin m → ℂ => F (Fin.cons 0 θ) := by
  intro u v hu hv
  have c1 : ∀ w : Fin m → ℂ, Continuous fun δ : ℝ => (Fin.cons (δ : ℂ) w : Fin (m + 1) → ℂ) := fun w => by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using Complex.continuous_ofReal
    · simpa using continuous_const
  have l1 := ((hc.comp (c1 v)).norm.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have l2 := (((hc.comp (c1 u)).norm.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul (∏ i, cq (u i) (v i) ^ K)
  have := le_of_tendsto_of_tendsto l1 l2 (eventually_nhdsWithin_of_forall fun δ hδ => by
    have hδ : (0 : ℝ) < δ := hδ
    have p : ∀ w : Fin m → ℂ, Pos w → Pos (Fin.cons (δ : ℂ) w : Fin (m + 1) → ℂ) := fun w hw i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hδ
      · simpa using hw j
    have := h _ _ (p u hu) (p v hv)
    rw [Fin.prod_univ_succ] at this
    simpa [cq_self] using this)
  simpa using this

theorem derivative_ne (p : Polynomial ℂ) (hp : ∀ z : ℂ, 0 < z.re → p.eval z ≠ 0) (hd : p.natDegree ≠ 0) (z : ℂ) (hz : 0 < z.re) :
    p.derivative.eval z ≠ 0 := by
  have hsp : p.Splits := IsAlgClosed.splits p
  have hp0 : p ≠ 0 := by rintro rfl; exact hd rfl
  intro h0
  have h1 := hsp.eval_derivative_div_eval_of_ne_zero (hp z hz)
  rw [h0, zero_div] at h1
  have key : ∀ S : Multiset ℂ, (∀ r ∈ S, r.re ≤ 0) → S ≠ 0 → 0 < ((S.map fun r => 1 / (z - r)).sum).re := by
    intro S
    induction S using Multiset.induction_on with
    | empty => intro _ h; exact absurd rfl h
    | cons a S ih =>
      intro hS _
      have ha := hS a (Multiset.mem_cons_self a S)
      have hzr : 0 < (z - a).re := by rw [Complex.sub_re]; linarith
      have h2 : 0 < (1 / (z - a)).re := by
        rw [one_div, Complex.inv_re]
        exact div_pos hzr (Complex.normSq_pos.2 fun h => by rw [h] at hzr; simp at hzr)
      rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_re]
      by_cases hS0 : S = 0
      · subst hS0; simpa using h2
      · have := ih (fun r hr => hS r (Multiset.mem_cons_of_mem hr)) hS0; linarith
  have h2 := key p.roots (fun r hr => by
    by_contra hc
    exact hp r (not_le.1 hc) ((Polynomial.mem_roots hp0).1 hr)) (fun h => hd (by rw [hsp.natDegree_eq_card_roots, h, Multiset.card_zero]))
  rw [← h1] at h2
  simp at h2

/-- **Derivatives in the first variable.** -/
theorem extract {m : ℕ} (K M : ℕ) (Φ : ℕ → (Fin (m + 1) → ℂ) → ℂ) (hP : ∀ j, PolyEach K (Φ j)) (hc : ∀ j, Continuous (Φ j))
    (hd : ∀ j u z, HasDerivAt (fun z => Φ j (Function.update u 0 z)) (Φ (j + 1) (Function.update u 0 z)) z) (h0 : ∀ u, Pos u → Φ 0 u ≠ 0)
    (v : Fin (m + 1) → ℂ) (hv : ∀ i, 0 ≤ (v i).re) (href : ∀ j < M, ∀ B : ℝ, ∃ t : ℝ, 0 < t ∧ B < ‖Φ j (Function.update v 0 (t : ℂ))‖) :
    ∀ j ≤ M, ∀ u, Pos u → Φ j u ≠ 0 := by
  intro j
  induction j with
  | zero => exact fun _ => h0
  | succ j ih =>
    intro hj u hu
    have ih := ih (by omega)
    obtain ⟨p, _, hp⟩ := hP j u 0
    have e : ∀ z, Φ (j + 1) (Function.update u 0 z) = p.derivative.eval z := fun z => by
      have h1 := hd j u z
      have h2 := p.hasDerivAt z
      have h3 : (fun z => Φ j (Function.update u 0 z)) = fun z => p.eval z := funext hp
      rw [h3] at h1
      exact h1.unique h2
    have h1 := derivative_ne p (fun z hz => by rw [← hp]; exact ih _ (hu.update 0 hz)) (fun hdeg => by
      rw [Polynomial.natDegree_eq_zero] at hdeg
      obtain ⟨a, rfl⟩ := hdeg
      set B : ℝ := (∏ i : Fin m, cq (u i.succ) (v i.succ) ^ K) * ‖a‖
      obtain ⟨t, ht, hB⟩ := href j (by omega) B
      have ht' : 0 < ((t : ℝ) : ℂ).re := by simpa using ht
      have h2 := (cmp_of_ne (hP j) ih).bdry (hc j) (Function.update u 0 (t : ℂ)) (Function.update v 0 (t : ℂ)) (hu.update 0 ht') (fun i => by
        refine Fin.cases ?_ (fun k => ?_) i
        · simpa using ht.le
        · simpa using hv k.succ)
      rw [Fin.prod_univ_succ, hp] at h2
      simp only [Function.update_self, cq_self, one_pow, one_mul, Polynomial.eval_C, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
        Function.update_of_ne] at h2
      exact absurd h2 (not_le.2 hB)) (u 0) (hu 0)
    rw [← e, Function.update_eq_self] at h1
    exact h1

/-! ### Products of operators -/

section Prod
variable {n : Type} [Fintype n] [DecidableEq n]

/-- `∏_i M_i exp (u_i N_i)`. -/
noncomputable def prodE : (m : ℕ) → (Fin m → Matrix n n ℂ) → (Fin m → Matrix n n ℂ) → (Fin m → ℂ) → Matrix n n ℂ
  | 0, _, _, _ => 1
  | m + 1, M, N, u => M 0 * NormedSpace.exp (u 0 • N 0) * prodE m (fun i => M i.succ) (fun i => N i.succ) (fun i => u i.succ)

theorem prodE_cont : ∀ (m : ℕ) (M N : Fin m → Matrix n n ℂ), Continuous (prodE m M N)
  | 0, _, _ => continuous_const
  | m + 1, M, N => by
    refine (continuous_const.mul (NormedSpace.exp_continuous.comp ((continuous_apply 0).smul continuous_const))).mul ?_
    exact (prodE_cont m _ _).comp (continuous_pi fun i => continuous_apply i.succ)

theorem prodE_lim {ι : Type} {l : Filter ι} : ∀ (m : ℕ) (M : ι → Fin m → Matrix n n ℂ) (M' N : Fin m → Matrix n n ℂ) (u : Fin m → ℂ),
    (∀ i, Tendsto (fun k => M k i) l (𝓝 (M' i))) → Tendsto (fun k => prodE m (M k) N u) l (𝓝 (prodE m M' N u))
  | 0, _, _, _, _, _ => tendsto_const_nhds
  | m + 1, M, M', N, u, h =>
    ((h 0).mul tendsto_const_nhds).mul (prodE_lim m (fun k i => M k i.succ) (fun i => M' i.succ) (fun i => N i.succ) (fun i => u i.succ) fun i => h i.succ)

/-- A polynomial with operators as coefficients, of degree less than `K`. -/
def PolyM (K : ℕ) (ph : ℂ → Matrix n n ℂ) : Prop := ∃ C : ℕ → Matrix n n ℂ, ∀ z, ph z = ∑ k ∈ range K, z ^ k • C k

theorem PolyM.mul_left {K : ℕ} {ph : ℂ → Matrix n n ℂ} (h : PolyM K ph) (Y : Matrix n n ℂ) : PolyM K fun z => Y * ph z := by
  obtain ⟨C, hC⟩ := h
  exact ⟨fun k => Y * C k, fun z => by simp only [hC, mul_sum, mul_smul_comm]⟩

theorem PolyM.mul_right {K : ℕ} {ph : ℂ → Matrix n n ℂ} (h : PolyM K ph) (Y : Matrix n n ℂ) : PolyM K fun z => ph z * Y := by
  obtain ⟨C, hC⟩ := h
  exact ⟨fun k => C k * Y, fun z => by simp only [hC, sum_mul, smul_mul_assoc]⟩

theorem nil_exp (X : Matrix n n ℂ) (K : ℕ) (h : X ^ K = 0) : NormedSpace.exp X = ∑ k ∈ range K, ((k ! : ℂ)⁻¹) • X ^ k := by
  refine (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X).unique (hasSum_sum_of_ne_finset_zero fun k hk => ?_)
  rw [mem_range, not_lt] at hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, h, zero_mul, smul_zero]

theorem PolyM.exp {K : ℕ} (N : Matrix n n ℂ) (h : N ^ K = 0) : PolyM K fun z => NormedSpace.exp (z • N) :=
  ⟨fun k => ((k ! : ℂ)⁻¹) • N ^ k, fun z => by
    change NormedSpace.exp (z • N) = _
    rw [nil_exp (z • N) K (by rw [smul_pow, h, smul_zero])]
    exact sum_congr rfl fun k _ => by rw [smul_pow, smul_comm]⟩

theorem PolyM.trace {K : ℕ} {ph : ℂ → Matrix n n ℂ} (h : PolyM (K + 1) ph) : ∃ p : Polynomial ℂ, p.natDegree ≤ K ∧ ∀ z, Matrix.trace (ph z) = p.eval z := by
  obtain ⟨C, hC⟩ := h
  refine ⟨∑ k ∈ range (K + 1), Polynomial.C (Matrix.trace (C k)) * Polynomial.X ^ k, ?_, fun z => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    rw [mem_range] at hk; omega
  · rw [hC, trace_sum, Polynomial.eval_finsetSum]
    exact sum_congr rfl fun k _ => by
      rw [trace_smul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul, mul_comm]

theorem prodE_poly (K : ℕ) : ∀ (m : ℕ) (M N : Fin m → Matrix n n ℂ), (∀ i, N i ^ K = 0) → ∀ (u : Fin m → ℂ) (i : Fin m),
    PolyM K fun z => prodE m M N (Function.update u i z)
  | 0, _, _, _, _, i => i.elim0
  | m + 1, M, N, h, u, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · have := (((PolyM.exp (N 0) (h 0)).mul_left (M 0)).mul_right (prodE m (fun i => M i.succ) (fun i => N i.succ) (fun i => u i.succ)))
      convert this using 2 with z
      simp [prodE]
    · have := (prodE_poly K m (fun i => M i.succ) (fun i => N i.succ) (fun i => h i.succ) (fun i => u i.succ) j).mul_left (M 0 * NormedSpace.exp (u 0 • N 0))
      convert this using 2 with z
      simp only [prodE]
      congr 2
      ext k
      by_cases hk : k = j
      · subst hk; simp
      · rw [Function.update_of_ne hk, Function.update_of_ne fun h => hk (Fin.succ_injective _ h)]

/-- `Tr (Y N₀^j exp (u₀ N₀) ∏_{i ≥ 1} M_i exp (u_i N_i))`. -/
noncomputable def Psi {m : ℕ} (Y N₀ : Matrix n n ℂ) (M N : Fin m → Matrix n n ℂ) (j : ℕ) (u : Fin (m + 1) → ℂ) : ℂ :=
  trace (Y * N₀ ^ j * NormedSpace.exp (u 0 • N₀) * prodE m M N (fun i => u i.succ))

theorem Psi_eq {m : ℕ} (Y N₀ : Matrix n n ℂ) (M N : Fin m → Matrix n n ℂ) (j : ℕ) (u : Fin (m + 1) → ℂ) :
    Psi Y N₀ M N j u = trace (prodE (m + 1) (Fin.cons (Y * N₀ ^ j) M) (Fin.cons N₀ N) u) := by simp [Psi, prodE]

theorem Psi_cont {m : ℕ} (Y N₀ : Matrix n n ℂ) (M N : Fin m → Matrix n n ℂ) (j : ℕ) : Continuous (Psi Y N₀ M N j) := by
  rw [show Psi Y N₀ M N j = fun u => trace (prodE (m + 1) (Fin.cons (Y * N₀ ^ j) M) (Fin.cons N₀ N) u) from funext (Psi_eq Y N₀ M N j)]
  exact (prodE_cont _ _ _).matrix_trace

theorem Psi_poly {m : ℕ} (K : ℕ) (Y N₀ : Matrix n n ℂ) (M N : Fin m → Matrix n n ℂ) (h₀ : N₀ ^ (K + 1) = 0) (h : ∀ i, N i ^ (K + 1) = 0) (j : ℕ) :
    PolyEach K (Psi Y N₀ M N j) := fun u i => by
  have := (prodE_poly (K + 1) (m + 1) (Fin.cons (Y * N₀ ^ j) M) (Fin.cons N₀ N) (fun i => by
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa using h₀
    · simpa using h k) u i).trace
  obtain ⟨p, hp, e⟩ := this
  exact ⟨p, hp, fun z => by rw [Psi_eq, e]⟩

theorem Psi_deriv {m : ℕ} (Y N₀ : Matrix n n ℂ) (M N : Fin m → Matrix n n ℂ) (j : ℕ) (u : Fin (m + 1) → ℂ) (z : ℂ) :
    HasDerivAt (fun z => Psi Y N₀ M N j (Function.update u 0 z)) (Psi Y N₀ M N (j + 1) (Function.update u 0 z)) z := by
  set Q := prodE m M N (fun i => u i.succ) with hQ
  let L : Matrix n n ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun E => trace (Y * N₀ ^ j * E * Q)
      map_add' := fun E F => by rw [mul_add, add_mul, trace_add]
      map_smul' := fun r E => by rw [mul_smul_comm, smul_mul_assoc, trace_smul, RingHom.id_apply] }
  have h1 := (L.toContinuousLinearMap.hasFDerivAt (x := NormedSpace.exp (z • N₀))).comp_hasDerivAt z (hasDerivAt_exp_smul_const' (𝕂 := ℂ) N₀ z)
  have h2 : HasDerivAt (fun z : ℂ => trace (Y * N₀ ^ j * NormedSpace.exp (z • N₀) * Q)) (trace (Y * N₀ ^ j * (N₀ * NormedSpace.exp (z • N₀)) * Q)) z := h1
  have e : ∀ (k : ℕ) (z : ℂ), Psi Y N₀ M N k (Function.update u 0 z) = trace (Y * N₀ ^ k * NormedSpace.exp (z • N₀) * Q) := fun k z => by
    simp [Psi, hQ]
  simp only [e]
  refine h2.congr_deriv ?_
  rw [pow_succ]
  simp only [mul_assoc]

theorem Psi_lim {m : ℕ} {ι : Type} {l : Filter ι} (Y : ι → Matrix n n ℂ) (Y' N₀ : Matrix n n ℂ) (M : ι → Fin m → Matrix n n ℂ) (M' N : Fin m → Matrix n n ℂ)
    (j : ℕ) (u : Fin (m + 1) → ℂ) (hY : Tendsto Y l (𝓝 Y')) (hM : ∀ i, Tendsto (fun k => M k i) l (𝓝 (M' i))) :
    Tendsto (fun k => Psi (Y k) N₀ (M k) N j u) l (𝓝 (Psi Y' N₀ M' N j u)) := by
  have h1 := ((hY.mul_const (N₀ ^ j)).mul_const (NormedSpace.exp (u 0 • N₀))).mul (prodE_lim m M M' N (fun i => u i.succ) hM)
  exact ((continuous_id.matrix_trace).tendsto _).comp h1

theorem Psi_drop {m : ℕ} (Y N₀ : Matrix n n ℂ) (M N : Fin m → Matrix n n ℂ) (j : ℕ) (θ : Fin m → ℂ) :
    Psi Y N₀ M N j (Fin.cons 0 θ) = trace (Y * N₀ ^ j * prodE m M N θ) := by
  simp [Psi, NormedSpace.exp_zero]

end Prod

end NoChargedOrder
