import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

/-! Finite spectra ordered by absolute value, and limits of such sequences with all their power sums. -/

namespace Chain

open Finset Filter Topology

/-- If all odd power sums are `≥ 0`, the largest absolute value is attained by a number `≥ 0`. -/
theorem exists_top {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (h : ∀ k : ℕ, 0 ≤ ∑ i, f i ^ (2 * k + 1)) :
    ∃ i₀, ∀ i, |f i| ≤ f i₀ := by
  classical
  obtain ⟨i₁, h1⟩ := Finite.exists_max fun i => |f i|
  by_contra hc
  push Not at hc
  have hneg : f i₁ < 0 := by
    by_contra hp; push Not at hp
    obtain ⟨i, hi⟩ := hc i₁
    have := h1 i; rw [abs_of_nonneg hp] at this; linarith
  set μ := |f i₁| with hμ
  have hμf : f i₁ = -μ := by rw [hμ, abs_of_neg hneg, neg_neg]
  have hμ0 : 0 < μ := by rw [hμ]; exact abs_pos.2 hneg.ne
  obtain ⟨i₂, h2⟩ := Finite.exists_max f
  have h3 : f i₂ < μ := by
    obtain ⟨i, hi⟩ := hc i₂
    exact hi.trans_le (h1 i)
  set x := max (f i₂) 0 / μ with hx
  have x0 : 0 ≤ x := by positivity
  have x1 : x < 1 := (div_lt_one hμ0).2 (max_lt h3 hμ0)
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / Fintype.card ι by positivity) x1
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  have b1 : ∀ i, f i ^ (2 * k + 1) ≤ (x * μ) ^ (2 * k + 1) - if i = i₁ then μ ^ (2 * k + 1) else 0 := fun i => by
    have hxμ : x * μ = max (f i₂) 0 := div_mul_cancel₀ _ hμ0.ne'
    by_cases e : i = i₁
    · rw [if_pos e, e, hμf, hodd.neg_pow]
      have : 0 ≤ (x * μ) ^ (2 * k + 1) := by positivity
      linarith
    · rw [if_neg e, sub_zero, hxμ]
      exact hodd.strictMono_pow.monotone ((h2 i).trans (le_max_left _ _))
  have b2 := (h k).trans (Finset.sum_le_sum fun i _ => b1 i)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_ite_eq' univ i₁, if_pos (mem_univ _), nsmul_eq_mul, card_univ,
    mul_pow] at b2
  have b3 : x ^ (2 * k + 1) ≤ x ^ k := pow_le_pow_of_le_one x0 x1.le (by omega)
  have b4 : (Fintype.card ι : ℝ) * x ^ (2 * k + 1) < 1 := by
    rw [lt_div_iff₀ hcard] at hk
    have := mul_le_mul_of_nonneg_left b3 hcard.le; linarith
  have b5 : 0 < μ ^ (2 * k + 1) := by positivity
  have := mul_lt_mul_of_pos_right b4 b5
  linarith

/-- A finite family as a sequence ordered by absolute value, its first member `≥ 0`. -/
theorem exists_sorted {ι : Type*} [Fintype ι] (f : ι → ℝ) (i₀ : ι) (h : ∀ i, |f i| ≤ f i₀) :
    ∃ l : ℕ → ℝ, 0 ≤ l 0 ∧ (∀ a, |l (a + 1)| ≤ |l a|) ∧
      ∀ φ : ℝ → ℝ, φ 0 = 0 → HasSum (fun a => φ (l a)) (∑ i, φ (f i)) := by
  classical
  set n := Fintype.card ι with hn
  have n0 : 0 < n := Fintype.card_pos_iff.2 ⟨i₀⟩
  set e : Fin n ≃ ι := (Fintype.equivFin ι).symm with he
  set σ := Tuple.sort fun i => -|f (e i)| with hσ
  have mono := Tuple.monotone_sort fun i => -|f (e i)|
  set z : Fin n := ⟨0, n0⟩ with hz
  set j₀ : Fin n := σ.symm (e.symm i₀) with hj
  set ρ : Fin n ≃ ι := ((Equiv.swap z j₀).trans σ).trans e with hρ
  have anti : ∀ i j : Fin n, i ≤ j → |f (e (σ j))| ≤ |f (e (σ i))| := fun i j hij => by
    have := mono hij; simp only [Function.comp] at this; linarith
  have hj0 : f (e (σ j₀)) = f i₀ := by rw [hj]; simp
  have f0 : 0 ≤ f i₀ := (abs_nonneg _).trans (h i₀)
  have hzj : |f (e (σ z))| = |f (e (σ j₀))| := by
    refine le_antisymm ?_ (anti z j₀ (Nat.zero_le _))
    rw [hj0, abs_of_nonneg f0]; exact h _
  have habs : ∀ i, |f (ρ i)| = |f (e (σ i))| := fun i => by
    simp only [hρ, Equiv.trans_apply]
    by_cases c1 : i = z
    · rw [c1, Equiv.swap_apply_left, hzj]
    · by_cases c2 : i = j₀
      · rw [c2, Equiv.swap_apply_right, hzj]
      · rw [Equiv.swap_apply_of_ne_of_ne c1 c2]
  refine ⟨fun a => if ha : a < n then f (ρ ⟨a, ha⟩) else 0, ?_, fun a => ?_, fun φ hφ => ?_⟩
  · simp only [dif_pos n0]
    have : ρ ⟨0, n0⟩ = i₀ := by
      simp only [hρ, Equiv.trans_apply]
      rw [show (⟨0, n0⟩ : Fin n) = z from rfl, Equiv.swap_apply_left, hj]; simp
    rw [this]; exact f0
  · beta_reduce
    by_cases h1 : a + 1 < n
    · rw [dif_pos h1, dif_pos (by omega : a < n), habs, habs]
      exact anti _ _ (Fin.mk_le_mk.2 (by omega))
    · rw [dif_neg h1, abs_zero]; exact abs_nonneg _
  · have h1 : ∑ i, φ (f i) = ∑ a ∈ range n, φ (if ha : a < n then f (ρ ⟨a, ha⟩) else 0) := by
      rw [Finset.sum_range, ← ρ.sum_comp]
      exact Finset.sum_congr rfl fun i _ => by rw [dif_pos i.2]
    rw [h1]
    refine hasSum_sum_of_ne_finset_zero fun a ha => ?_
    have hn' : ¬ a < n := by simpa using ha
    simp only [dif_neg hn', hφ]

/-- Limits of ordered sequences whose power sums converge.  `tight`: uniformly little of `∑ x²` lies near `0`. -/
theorem exists_limit {l : ℕ → ℕ → ℝ} {Z : ℕ → ℝ} (h0 : ∀ m, 0 ≤ l m 0) (hs : ∀ m a, |l m (a + 1)| ≤ |l m a|)
    (hsq : ∀ m, Summable fun a => l m a ^ 2)
    (hZ : ∀ N, 2 ≤ N → Tendsto (fun m => ∑' a, l m a ^ N) atTop (𝓝 (Z N)))
    (tight : ∀ η, 0 < η → ∃ ε, 0 < ε ∧ ∀ᶠ m in atTop, ∑' a, (if |l m a| ≤ ε then l m a ^ 2 else 0) ≤ η)
    (hpos : 0 < Z 4) :
    ∃ κ : ℕ → ℝ, 0 < κ 0 ∧ (∀ a, |κ (a + 1)| ≤ |κ a|) ∧ (Summable fun a => κ a ^ 2) ∧
      ∀ N, 2 ≤ N → HasSum (fun a => κ a ^ N) (Z N) := by
  obtain ⟨C₀, hC₀⟩ := (hZ 2 le_rfl).bddAbove_range
  set C := max C₀ 1 with hC
  have C1 : 1 ≤ C := le_max_right _ _
  have hCm : ∀ m, ∑' a, l m a ^ 2 ≤ C := fun m => (hC₀ ⟨m, rfl⟩).trans (le_max_left _ _)
  have anti : ∀ m, Antitone fun a => |l m a| := fun m => antitone_nat_of_succ_le (hs m)
  have B1 : ∀ m a : ℕ, ((a : ℝ) + 1) * l m a ^ 2 ≤ C := fun m a => by
    have h1 : ∑ j ∈ range (a + 1), l m a ^ 2 ≤ ∑ j ∈ range (a + 1), l m j ^ 2 :=
      Finset.sum_le_sum fun j hj => by
        rw [← sq_abs (l m a), ← sq_abs (l m j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (anti m (by have := Finset.mem_range.1 hj; omega)) 2
    have h2 := (hsq m).sum_le_tsum (range (a + 1)) fun j _ => sq_nonneg _
    rw [Finset.sum_const, card_range, nsmul_eq_mul] at h1
    push_cast at h1; exact h1.trans (h2.trans (hCm m))
  have B2 : ∀ m a : ℕ, |l m a| ≤ C := fun m a => by
    refine abs_le_of_sq_le_sq ?_ (by linarith)
    have := B1 m a
    have h3 : 0 ≤ (a : ℝ) * l m a ^ 2 := by positivity
    nlinarith
  obtain ⟨κ, -, φ, hφ, hlim⟩ := (isCompact_univ_pi fun _ : ℕ => isCompact_Icc (a := -C) (b := C)).tendsto_subseq
    (x := l) fun m a _ => abs_le.1 (B2 m a)
  have hp : ∀ a, Tendsto (fun j => l (φ j) a) atTop (𝓝 (κ a)) := fun a => (tendsto_pi_nhds.1 hlim) a
  have hκC : ∀ a, |κ a| ≤ C := fun a => le_of_tendsto' (hp a).abs fun j => B2 _ a
  have hκ0 : 0 ≤ κ 0 := ge_of_tendsto' (hp 0) fun j => h0 _
  have hκs : ∀ a, |κ (a + 1)| ≤ |κ a| := fun a =>
    le_of_tendsto_of_tendsto' (hp (a + 1)).abs (hp a).abs fun j => hs _ a
  have sumκ : Summable fun a => κ a ^ 2 := by
    refine summable_of_sum_range_le (c := C) (fun a => sq_nonneg _) fun A => ?_
    refine le_of_tendsto' (tendsto_finset_sum (range A) fun a _ => (hp a).pow 2) fun j => ?_
    exact ((hsq _).sum_le_tsum _ fun j _ => sq_nonneg _).trans (hCm _)
  have hpowle : ∀ N, 2 ≤ N → ∀ x : ℝ, |x| ≤ C → |x ^ N| ≤ C ^ (N - 2) * x ^ 2 := fun N hN x hx => by
    rw [abs_pow, ← sq_abs x]
    calc |x| ^ N = |x| ^ (N - 2) * |x| ^ 2 := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx _) (by positivity)
  have hsum : ∀ N, 2 ≤ N → HasSum (fun a => κ a ^ N) (Z N) := fun N hN => by
    have sN : Summable fun a => κ a ^ N :=
      Summable.of_norm_bounded (sumκ.mul_left (C ^ (N - 2))) fun a => by
        rw [Real.norm_eq_abs]; exact hpowle N hN _ (hκC a)
    have slN : ∀ m, Summable fun a => l m a ^ N := fun m =>
      Summable.of_norm_bounded ((hsq m).mul_left (C ^ (N - 2))) fun a => by
        rw [Real.norm_eq_abs]; exact hpowle N hN _ (B2 m a)
    rw [sN.hasSum_iff_tendsto_nat, Metric.tendsto_atTop]
    intro δ hδ
    have hCN : 0 < C ^ (N - 2) := by positivity
    obtain ⟨ε, ε0, hε⟩ := tight (δ / (2 * C ^ (N - 2))) (by positivity)
    obtain ⟨A₀, hA₀⟩ := exists_nat_gt (C / ε ^ 2)
    refine ⟨A₀, fun A hA => ?_⟩
    have small : ∀ m a, |l m (a + A)| ≤ ε := fun m a => by
      refine abs_le_of_sq_le_sq ?_ ε0.le
      have h1 := B1 m (a + A)
      have h2 : C / ε ^ 2 < ((a + A : ℕ) : ℝ) + 1 := by
        have : (A₀ : ℝ) ≤ ((a + A : ℕ) : ℝ) := by exact_mod_cast (by omega : A₀ ≤ a + A)
        linarith
      rw [div_lt_iff₀ (by positivity)] at h2
      have h3 : (0 : ℝ) < ((a + A : ℕ) : ℝ) + 1 := by positivity
      refine le_of_mul_le_mul_left ?_ h3
      linarith
    have near : ∀ᶠ m in atTop, |∑ a ∈ range A, l m a ^ N - ∑' a, l m a ^ N| ≤ δ / 2 := by
      filter_upwards [hε] with m hm
      have e1 := (slN m).sum_add_tsum_nat_add A
      have e2 : ∑ a ∈ range A, l m a ^ N - ∑' a, l m a ^ N = -∑' a, l m (a + A) ^ N := by linarith
      rw [e2, abs_neg]
      have sT : Summable fun a => l m (a + A) ^ 2 := (summable_nat_add_iff A).2 (hsq m)
      have t1 : |∑' a, l m (a + A) ^ N| ≤ C ^ (N - 2) * ∑' a, l m (a + A) ^ 2 := by
        rw [← tsum_mul_left]
        have := tsum_of_norm_bounded (sT.mul_left (C ^ (N - 2))).hasSum
          (f := fun a => l m (a + A) ^ N) fun a => by
            rw [Real.norm_eq_abs]; exact hpowle N hN _ (B2 m _)
        rwa [Real.norm_eq_abs] at this
      have sE : Summable fun a => if |l m a| ≤ ε then l m a ^ 2 else 0 :=
        Summable.of_nonneg_of_le (fun a => by split_ifs <;> positivity)
          (fun a => by split_ifs <;> [exact le_rfl; positivity]) (hsq m)
      have t2 : ∑' a, l m (a + A) ^ 2 ≤ ∑' a, if |l m a| ≤ ε then l m a ^ 2 else 0 := by
        have h1 := sE.sum_add_tsum_nat_add A
        have h2 : ∑' a, (if |l m (a + A)| ≤ ε then l m (a + A) ^ 2 else 0) = ∑' a, l m (a + A) ^ 2 := by
          congr 1; funext a; rw [if_pos (small m a)]
        have h3 : 0 ≤ ∑ a ∈ range A, if |l m a| ≤ ε then l m a ^ 2 else 0 :=
          Finset.sum_nonneg fun a _ => by split_ifs <;> positivity
        rw [h2] at h1; linarith
      calc _ ≤ _ := t1
        _ ≤ C ^ (N - 2) * (δ / (2 * C ^ (N - 2))) := mul_le_mul_of_nonneg_left (t2.trans hm) hCN.le
        _ = δ / 2 := by field_simp
    have lim1 : Tendsto (fun j => |∑ a ∈ range A, l (φ j) a ^ N - ∑' a, l (φ j) a ^ N|) atTop
        (𝓝 |∑ a ∈ range A, κ a ^ N - Z N|) :=
      ((tendsto_finset_sum (range A) fun a _ => (hp a).pow N).sub ((hZ N hN).comp hφ.tendsto_atTop)).abs
    have := le_of_tendsto lim1 (hφ.tendsto_atTop.eventually near)
    rw [Real.dist_eq]; linarith
  refine ⟨κ, hκ0.lt_of_ne fun h => ?_, hκs, sumκ, hsum⟩
  have hz : ∀ a, κ a = 0 := fun a => by
    have := (antitone_nat_of_succ_le (f := fun a => |κ a|) hκs) (Nat.zero_le a)
    simp only [← h, abs_zero] at this
    exact abs_nonpos_iff.1 this
  have := (hsum 4 (by norm_num)).tsum_eq
  simp [hz] at this
  linarith

end Chain
