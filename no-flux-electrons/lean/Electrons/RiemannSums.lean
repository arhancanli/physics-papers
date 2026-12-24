/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import GDTrotterExp

/-!
# Double sums over time steps converge to double time integrals

A slot of length `ℓ`, time `τ ∈ (-ℓ/2, ℓ/2)` measured from its centre, `N + 1` steps of length `δ = ℓ/(N+1)`; the step `n` is the time interval
`(ℓ/2 - (n+1)δ, ℓ/2 - nδ]`: LATER times have SMALLER `n` (they stand on the left).
`riem`: bounded functions of two steps that converge pointwise off the diagonal; `sum_lim`: products of powers of one step with two insertions.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace EF

/-- The step that contains the time `τ`. -/
def idx (ℓ : ℝ) (N : ℕ) (τ : ℝ) : ℕ := ⌊(ℓ / 2 - τ) / (ℓ / ((N : ℝ) + 1))⌋₊
/-- The time interval of the step `n`. -/
def cell (ℓ : ℝ) (N n : ℕ) : Set ℝ := Set.Ioc (ℓ / 2 - (n + 1) * (ℓ / ((N : ℝ) + 1))) (ℓ / 2 - n * (ℓ / ((N : ℝ) + 1)))
/-- Two times in the slot. -/
def Sq (ℓ : ℝ) : Set (ℝ × ℝ) := Set.Ioo (-(ℓ / 2)) (ℓ / 2) ×ˢ Set.Ioo (-(ℓ / 2)) (ℓ / 2)
/-- Two times `p.2 < p.1` in the slot. -/
def Tri (ℓ : ℝ) : Set (ℝ × ℝ) := {p | -(ℓ / 2) < p.2 ∧ p.2 < p.1 ∧ p.1 < ℓ / 2}

section cells
variable {ℓ : ℝ} (hℓ : 0 < ℓ)
include hℓ

theorem dl_pos (N : ℕ) : 0 < ℓ / ((N : ℝ) + 1) := by positivity
theorem dl_mul (N : ℕ) : ((N : ℝ) + 1) * (ℓ / ((N : ℝ) + 1)) = ℓ := by field_simp
omit hℓ in
theorem dl_lim : Tendsto (fun N : ℕ => ℓ / ((N : ℝ) + 1)) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ℓ
  rw [mul_zero] at h
  exact h.congr fun N => by rw [mul_one_div]

theorem mem_cell {N n : ℕ} {τ : ℝ} (hτ : τ ≤ ℓ / 2) : τ ∈ cell ℓ N n ↔ idx ℓ N τ = n := by
  have h := dl_pos hℓ N
  unfold cell idx
  rw [Nat.floor_eq_iff (div_nonneg (by linarith) h.le), le_div_iff₀ h, div_lt_iff₀ h]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith
theorem idx_lt {N : ℕ} {τ : ℝ} (h1 : -(ℓ / 2) < τ) (h2 : τ ≤ ℓ / 2) : idx ℓ N τ < N + 1 := by
  have h := dl_pos hℓ N
  unfold idx
  rw [Nat.floor_lt (div_nonneg (by linarith) h.le), div_lt_iff₀ h]
  push_cast; rw [dl_mul hℓ]; linarith
theorem cell_sub {N n : ℕ} (hn : n < N + 1) {τ : ℝ} (h : τ ∈ cell ℓ N n) : -(ℓ / 2) < τ ∧ τ ≤ ℓ / 2 := by
  have h0 := dl_pos hℓ N
  have h1 := dl_mul hℓ N
  obtain ⟨h2, h3⟩ := h
  have h4 : ((n : ℝ) + 1) ≤ N + 1 := by exact_mod_cast hn
  have h5 := mul_le_mul_of_nonneg_right h4 h0.le
  have h6 : 0 ≤ (n : ℝ) * (ℓ / ((N : ℝ) + 1)) := by positivity
  constructor <;> linarith

theorem idx_lim {τ : ℝ} (hτ : τ ≤ ℓ / 2) : Tendsto (fun N => (idx ℓ N τ : ℝ) * (ℓ / ((N : ℝ) + 1))) atTop (𝓝 (ℓ / 2 - τ)) := by
  have h1 : Tendsto (fun N : ℕ => (ℓ / 2 - τ) - ℓ / ((N : ℝ) + 1)) atTop (𝓝 (ℓ / 2 - τ)) := by simpa using dl_lim.const_sub (ℓ / 2 - τ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun N => ?_) fun N => ?_
  · have h := dl_pos hℓ N
    have h2 := Nat.lt_floor_add_one ((ℓ / 2 - τ) / (ℓ / ((N : ℝ) + 1)))
    rw [div_lt_iff₀ h] at h2
    show _ ≤ (⌊(ℓ / 2 - τ) / (ℓ / ((N : ℝ) + 1))⌋₊ : ℝ) * _
    linarith
  · have h := dl_pos hℓ N
    have h2 := Nat.floor_le (div_nonneg (by linarith : 0 ≤ ℓ / 2 - τ) h.le)
    rw [le_div_iff₀ h] at h2
    exact h2
end cells

section riemann
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {ℓ : ℝ}

/-- The step function of a double sum. -/
def stp (ℓ : ℝ) (N : ℕ) (G : ℕ → ℕ → E) (p : ℝ × ℝ) : E :=
  ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1), (cell ℓ N n ×ˢ cell ℓ N m).indicator (fun _ => G n m) p

theorem cell_meas (N n m : ℕ) : MeasurableSet (cell ℓ N n ×ˢ cell ℓ N m) := measurableSet_Ioc.prod measurableSet_Ioc

variable (hℓ : 0 < ℓ)
include hℓ
omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem stp_at (N : ℕ) (G : ℕ → ℕ → E) {p : ℝ × ℝ} (h1 : -(ℓ / 2) < p.1 ∧ p.1 ≤ ℓ / 2) (h2 : -(ℓ / 2) < p.2 ∧ p.2 ≤ ℓ / 2) :
    stp ℓ N G p = G (idx ℓ N p.1) (idx ℓ N p.2) := by
  unfold stp
  rw [Finset.sum_eq_single (idx ℓ N p.1), Finset.sum_eq_single (idx ℓ N p.2)]
  · exact Set.indicator_of_mem (Set.mk_mem_prod ((mem_cell hℓ h1.2).2 rfl) ((mem_cell hℓ h2.2).2 rfl)) _
  · intro m _ hm
    exact Set.indicator_of_notMem (fun h => hm ((mem_cell hℓ h2.2).1 h.2).symm) _
  · intro h; exact absurd (Finset.mem_range.2 (idx_lt hℓ h2.1 h2.2)) h
  · intro n _ hn
    exact Finset.sum_eq_zero fun m _ => Set.indicator_of_notMem (fun h => hn ((mem_cell hℓ h1.2).1 h.1).symm) _
  · intro h; exact absurd (Finset.mem_range.2 (idx_lt hℓ h1.1 h1.2)) h
omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem stp_out (N : ℕ) (G : ℕ → ℕ → E) {p : ℝ × ℝ} (h : ¬ ((-(ℓ / 2) < p.1 ∧ p.1 ≤ ℓ / 2) ∧ (-(ℓ / 2) < p.2 ∧ p.2 ≤ ℓ / 2))) : stp ℓ N G p = 0 :=
  Finset.sum_eq_zero fun n hn => Finset.sum_eq_zero fun m hm => Set.indicator_of_notMem
    (fun hp => h ⟨cell_sub hℓ (Finset.mem_range.1 hn) hp.1, cell_sub hℓ (Finset.mem_range.1 hm) hp.2⟩) _

theorem cell_vol (N n m : ℕ) : (volume : Measure (ℝ × ℝ)).real (cell ℓ N n ×ˢ cell ℓ N m) = (ℓ / ((N : ℝ) + 1)) ^ 2 := by
  have h := dl_pos hℓ N
  have h1 : ∀ n : ℕ, (volume (cell ℓ N n)).toReal = ℓ / ((N : ℝ) + 1) := fun n => by
    unfold cell; rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; ring
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, h1, h1, sq]

theorem cell_int (N n m : ℕ) (e : E) : Integrable ((cell ℓ N n ×ˢ cell ℓ N m).indicator fun _ : ℝ × ℝ => e) := by
  refine (integrable_indicator_iff (cell_meas N n m)).2 (integrableOn_const ?_)
  intro h
  have h1 := cell_vol hℓ N n m
  rw [measureReal_def, h, ENNReal.toReal_top] at h1
  exact absurd h1.symm (pow_pos (dl_pos hℓ N) 2).ne'

theorem stp_int (N : ℕ) (G : ℕ → ℕ → E) : ∫ p, stp ℓ N G p = ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1), (ℓ / ((N : ℝ) + 1)) ^ 2 • G n m := by
  unfold stp
  rw [integral_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ => cell_int hℓ N n m _]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_finsetSum _ fun m _ => cell_int hℓ N n m _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_indicator_const _ (cell_meas N n m), cell_vol hℓ]

omit hℓ in
theorem ae_off (c : ℝ) : ∀ᵐ p : ℝ × ℝ, p.1 ≠ p.2 ∧ p.1 ≠ c ∧ p.2 ≠ c := by
  have h1 : volume {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.volume_eq_prod, Measure.measure_prod_null (measurableSet_eq_fun measurable_fst measurable_snd)]
    refine ae_of_all _ fun x => ?_
    show volume {y | x = y} = 0
    rw [Set.setOf_eq_eq_singleton']; exact measure_singleton _
  have h2 : volume {p : ℝ × ℝ | p.1 = c} = 0 := by
    have e : {p : ℝ × ℝ | p.1 = c} = {c} ×ˢ Set.univ := by ext p; simp
    rw [e, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  have h3 : volume {p : ℝ × ℝ | p.2 = c} = 0 := by
    have e : {p : ℝ × ℝ | p.2 = c} = Set.univ ×ˢ {c} := by ext p; simp
    rw [e, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, measure_eq_zero_iff_ae_notMem.1 h2, measure_eq_zero_iff_ae_notMem.1 h3] with p a1 a2 a3
  exact ⟨a1, a2, a3⟩

/-- **Double sums converge to double integrals.** -/
theorem riem {G : ℕ → ℕ → ℕ → E} {C : ℝ} (hC : 0 ≤ C) (hG : ∀ᶠ N in atTop, ∀ n < N + 1, ∀ m < N + 1, ‖G N n m‖ ≤ C) {f : ℝ × ℝ → E}
    (hlim : ∀ p ∈ Sq ℓ, p.1 ≠ p.2 → Tendsto (fun N => G N (idx ℓ N p.1) (idx ℓ N p.2)) atTop (𝓝 (f p))) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1), (ℓ / ((N : ℝ) + 1)) ^ 2 • G N n m) atTop (𝓝 (∫ p in Sq ℓ, f p)) := by
  have hSq : MeasurableSet (Sq ℓ) := measurableSet_Ioo.prod measurableSet_Ioo
  rw [← integral_indicator hSq]
  simp only [← stp_int hℓ]
  set K : Set (ℝ × ℝ) := Set.Icc (-(ℓ / 2)) (ℓ / 2) ×ˢ Set.Icc (-(ℓ / 2)) (ℓ / 2) with hK
  have hKm : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  have hKi : Integrable (K.indicator fun _ : ℝ × ℝ => C) :=
    (integrable_indicator_iff hKm).2 (integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)
  refine tendsto_integral_filter_of_dominated_convergence (K.indicator fun _ => C) (Eventually.of_forall fun N => ?_) ?_ hKi ?_
  · exact (integrable_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ => cell_int hℓ N n m _).aestronglyMeasurable
  · filter_upwards [hG] with N hN
    refine ae_of_all _ fun p => ?_
    by_cases h : (-(ℓ / 2) < p.1 ∧ p.1 ≤ ℓ / 2) ∧ (-(ℓ / 2) < p.2 ∧ p.2 ≤ ℓ / 2)
    · rw [stp_at hℓ N _ h.1 h.2, Set.indicator_of_mem (show p ∈ K from ⟨⟨h.1.1.le, h.1.2⟩, ⟨h.2.1.le, h.2.2⟩⟩)]
      exact hN _ (idx_lt hℓ h.1.1 h.1.2) _ (idx_lt hℓ h.2.1 h.2.2)
    · rw [stp_out hℓ N _ h, norm_zero]; exact Set.indicator_nonneg (fun _ _ => hC) _
  · filter_upwards [ae_off (ℓ / 2)] with p hp
    by_cases h : p ∈ Sq ℓ
    · rw [Set.indicator_of_mem h]
      exact (hlim p h hp.1).congr fun N => (stp_at hℓ N _ ⟨h.1.1, h.1.2.le⟩ ⟨h.2.1, h.2.2.le⟩).symm
    · rw [Set.indicator_of_notMem h]
      refine tendsto_const_nhds.congr fun N => (stp_out hℓ N _ fun h' => h ?_).symm
      exact ⟨⟨h'.1.1, lt_of_le_of_ne h'.1.2 hp.2.1⟩, ⟨h'.2.1, lt_of_le_of_ne h'.2.2 hp.2.2⟩⟩
end riemann

/-! ### Powers of one step with two insertions -/
section powers
variable {𝔸 : Type} [NormedRing 𝔸] [NormOneClass 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] {S Q Q' : ℝ → 𝔸} {X : 𝔸} {ℓ : ℝ}

/-- `S^n Q S^(m-n-1) Q' S^(N-m)` at the step length `δ`. -/
def tm (S Q Q' : ℝ → 𝔸) (δ : ℝ) (N n m : ℕ) : 𝔸 := S δ ^ n * Q δ * S δ ^ (m - n - 1) * Q' δ * S δ ^ (N + 1 - m - 1)

variable (hℓ : 0 < ℓ) (h0 : S 0 = 1) (hS : HasDerivAt S X 0)
include hℓ h0 hS

theorem pow_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ k ≤ N + 1, ‖S (ℓ / ((N : ℝ) + 1)) ^ k‖ ≤ C := by
  obtain ⟨C, hC, h1⟩ := GD.exists_exp_bound h0 hS
  refine ⟨Real.exp (C * ℓ), (Real.exp_pos _).le, ?_⟩
  filter_upwards [(dl_lim (ℓ := ℓ)).eventually h1] with N hN k hk
  have h2 := dl_pos hℓ N
  rw [abs_of_pos h2] at hN
  calc _ ≤ ‖S (ℓ / ((N : ℝ) + 1))‖ ^ k := norm_pow_le _ _
    _ ≤ Real.exp (C * (ℓ / ((N : ℝ) + 1))) ^ k := pow_le_pow_left₀ (norm_nonneg _) hN k
    _ = Real.exp (C * (k * (ℓ / ((N : ℝ) + 1)))) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := by
        refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hC)
        calc (k : ℝ) * (ℓ / ((N : ℝ) + 1)) ≤ ((N : ℝ) + 1) * (ℓ / ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) h2.le
          _ = ℓ := dl_mul hℓ N

variable (hQ : ContinuousAt Q 0) (hQ' : ContinuousAt Q' 0)
include hQ
omit hℓ h0 hS in
theorem Q_bd : ∀ᶠ N : ℕ in atTop, ‖Q (ℓ / ((N : ℝ) + 1))‖ ≤ ‖Q 0‖ + 1 :=
  (dl_lim (ℓ := ℓ)).eventually ((hQ.norm.eventually_lt_const (lt_add_one ‖Q 0‖)).mono fun _ h => h.le)

theorem one_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ n < N + 1, ‖S (ℓ / ((N : ℝ) + 1)) ^ n * Q (ℓ / ((N : ℝ) + 1)) * S (ℓ / ((N : ℝ) + 1)) ^ (N + 1 - n - 1)‖ ≤ C := by
  obtain ⟨C, hC, h1⟩ := pow_bd hℓ h0 hS
  refine ⟨C * (‖Q 0‖ + 1) * C, by positivity, ?_⟩
  filter_upwards [h1, Q_bd hQ] with N a1 a2 n hn
  exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul (a1 n hn.le) a2 (norm_nonneg _) hC)) (a1 _ (by omega)) (norm_nonneg _) (by positivity))

include hQ'
theorem tm_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ n m, n < m → m < N + 1 → ‖tm S Q Q' (ℓ / ((N : ℝ) + 1)) N n m‖ ≤ C := by
  obtain ⟨C, hC, h1⟩ := pow_bd hℓ h0 hS
  refine ⟨C * (‖Q 0‖ + 1) * C * (‖Q' 0‖ + 1) * C, by positivity, ?_⟩
  filter_upwards [h1, Q_bd hQ, Q_bd hQ'] with N a1 a2 a3 n m hn hm
  have b1 : ∀ {x y : 𝔸} {a b : ℝ}, 0 ≤ a → ‖x‖ ≤ a → ‖y‖ ≤ b → ‖x * y‖ ≤ a * b := fun ha hx hy => (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ha)
  exact b1 (by positivity) (b1 (by positivity) (b1 (by positivity) (b1 hC (a1 n (by omega)) a2) (a1 _ (by omega))) a3) (a1 _ (by omega))

theorem tm_lim {t t' : ℝ} (h1 : -(ℓ / 2) < t') (h2 : t' < t) (h3 : t < ℓ / 2) :
    (∀ᶠ N : ℕ in atTop, idx ℓ N t < idx ℓ N t') ∧
    Tendsto (fun N : ℕ => ((idx ℓ N t' : ℝ) - idx ℓ N t) * (ℓ / ((N : ℝ) + 1))) atTop (𝓝 (t - t')) ∧
    Tendsto (fun N : ℕ => tm S Q Q' (ℓ / ((N : ℝ) + 1)) N (idx ℓ N t) (idx ℓ N t')) atTop
      (𝓝 (NormedSpace.exp ((ℓ / 2 - t) • X) * Q 0 * NormedSpace.exp ((t - t') • X) * Q' 0 * NormedSpace.exp ((t' + ℓ / 2) • X))) := by
  have a1 := idx_lim hℓ h3.le
  have a2 := idx_lim hℓ (h2.trans h3).le
  have a0 := dl_lim (ℓ := ℓ)
  have a3 : Tendsto (fun N : ℕ => ((idx ℓ N t' : ℝ) - idx ℓ N t) * (ℓ / ((N : ℝ) + 1))) atTop (𝓝 (t - t')) := by
    have h := a2.sub a1
    rw [show ℓ / 2 - t' - (ℓ / 2 - t) = t - t' by ring] at h
    exact h.congr fun N => by ring
  have a4 : ∀ᶠ N : ℕ in atTop, idx ℓ N t < idx ℓ N t' := by
    filter_upwards [a3.eventually_const_lt (sub_pos.2 h2)] with N hN
    have h : 0 < (idx ℓ N t' : ℝ) - idx ℓ N t := by
      by_contra hc
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (dl_pos hℓ N).le
      linarith
    exact_mod_cast sub_pos.1 h
  refine ⟨a4, a3, ?_⟩
  have b1 := GD.chernoff h0 hS (dl_pos hℓ) a0 (a := fun N => idx ℓ N t) a1
  have b2 := GD.chernoff h0 hS (dl_pos hℓ) a0 (a := fun N => idx ℓ N t' - idx ℓ N t - 1) (s := t - t') (by
    have h := a3.sub a0
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [a4] with N hN
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring)
  have b3 := GD.chernoff h0 hS (dl_pos hℓ) a0 (a := fun N => N + 1 - idx ℓ N t' - 1) (s := t' + ℓ / 2) (by
    have h := (a2.const_sub ℓ).sub a0
    rw [sub_zero, show ℓ - (ℓ / 2 - t') = t' + ℓ / 2 by ring] at h
    refine h.congr fun N => ?_
    have h4 := idx_lt hℓ (N := N) h1 (h2.trans h3).le
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast
    linear_combination -dl_mul hℓ N)
  have c1 : Tendsto (fun N : ℕ => Q (ℓ / ((N : ℝ) + 1))) atTop (𝓝 (Q 0)) := hQ.tendsto.comp a0
  have c2 : Tendsto (fun N : ℕ => Q' (ℓ / ((N : ℝ) + 1))) atTop (𝓝 (Q' 0)) := hQ'.tendsto.comp a0
  exact (((b1.mul c1).mul b2).mul c2).mul b3

/-- **The limit of the double sum with a weight that depends on the difference of the times.** -/
theorem sum_lim {r : ℝ → ℝ} (hr : Continuous r) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1), (ℓ / ((N : ℝ) + 1)) ^ 2 •
      (if n < m then r (((m : ℝ) - n) * (ℓ / ((N : ℝ) + 1))) • tm S Q Q' (ℓ / ((N : ℝ) + 1)) N n m else 0)) atTop
      (𝓝 (∫ p in Tri ℓ, r (p.1 - p.2) • (NormedSpace.exp ((ℓ / 2 - p.1) • X) * Q 0 * NormedSpace.exp ((p.1 - p.2) • X) * Q' 0 * NormedSpace.exp ((p.2 + ℓ / 2) • X)))) := by
  set f : ℝ × ℝ → 𝔸 := fun p => r (p.1 - p.2) • (NormedSpace.exp ((ℓ / 2 - p.1) • X) * Q 0 * NormedSpace.exp ((p.1 - p.2) • X) * Q' 0 * NormedSpace.exp ((p.2 + ℓ / 2) • X)) with hf
  have hT : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} := measurableSet_lt measurable_snd measurable_fst
  have e : ∫ p in Tri ℓ, f p = ∫ p in Sq ℓ, {p : ℝ × ℝ | p.2 < p.1}.indicator f p := by
    rw [setIntegral_indicator hT]
    congr 2
    ext p
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨⟨h1.trans h2, h3⟩, ⟨h1, h2.trans h3⟩⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2.1, h3, h1.2⟩
  rw [e]
  obtain ⟨C, hC, h1⟩ := tm_bd hℓ h0 hS hQ hQ'
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -ℓ) (b := ℓ)).exists_bound_of_continuousOn hr.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by linarith, by linarith⟩)
  refine riem hℓ (C := M * C) (mul_nonneg hM0 hC) ?_ fun p hp hne => ?_
  · filter_upwards [h1] with N hN n hn m hm
    split_ifs with hnm
    · rw [norm_smul]
      refine mul_le_mul (hM _ ?_) (hN n m hnm hm) (norm_nonneg _) hM0
      have h2 := dl_pos hℓ N
      have h3 : (n : ℝ) < m := by exact_mod_cast hnm
      have h4 : (m : ℝ) - n ≤ N + 1 := by
        have : (m : ℝ) ≤ N + 1 := by exact_mod_cast hm.le
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have h5 : 0 ≤ ((m : ℝ) - n) * (ℓ / ((N : ℝ) + 1)) := mul_nonneg (by linarith) h2.le
      have h6 := mul_le_mul_of_nonneg_right h4 h2.le
      rw [dl_mul hℓ] at h6
      exact ⟨by linarith, h6⟩
    · rw [norm_zero]; exact mul_nonneg hM0 hC
  · rcases lt_or_gt_of_ne hne with h2 | h2
    · -- the time `p.1` is earlier
      rw [Set.indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.2 < p.1} from fun h => lt_asymm h h2)]
      have h3 := (tm_lim hℓ h0 hS hQ hQ' hp.1.1 h2 hp.2.2).1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h3] with N hN
      exact (if_neg hN.not_gt).symm
    · rw [Set.indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.2 < p.1} from h2)]
      obtain ⟨a1, a2, a3⟩ := tm_lim hℓ h0 hS hQ hQ' hp.2.1 h2 hp.1.2
      refine (((hr.tendsto _).comp a2).smul a3).congr' ?_
      filter_upwards [a1] with N hN
      exact (if_pos hN).symm
end powers
end EF
