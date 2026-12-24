/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# A cluster bound without clusters: induction over the number of interactions

`Γ P E` is thought of as "the evolution in which the letters `P` are inserted and the interactions `i ∈ E` are switched on".  `ks`: if every interaction is
small (`m`), `Γ P E = T · Γ 1 E` with `T` bounded by `c · K^|V| · 4^(number of interactions of E that touch V)`, `V` the place of `P`: NOT depending on the
volume.  `Bd F c e` is an abstract size: `c` bounds `F`, the numbers `e ζ` bound "derivatives" of `F` (product rule), here: the difference between the
evolutions with and without sources, and the part of `F` that reaches a given point.  Only this induction replaces the sums over trees of the paper
(Section 5, proof of Lemma 5.2, (b) to (d)).
-/

open Finset

namespace EF

variable {Λ 𝓘 𝓩 𝒳 𝔖 : Type} [DecidableEq Λ] [Fintype 𝓘] [DecidableEq 𝓘] [Ring 𝒳] [Ring 𝔖]

/-- What is used of the size `Bd`. -/
structure BdAx (Bd : 𝒳 → ℝ → (𝓩 → ℝ) → Prop) : Prop where
  add : ∀ {F G : 𝒳} {c c' : ℝ} {e e' : 𝓩 → ℝ}, Bd F c e → Bd G c' e' → Bd (F + G) (c + c') fun ζ => e ζ + e' ζ
  mul : ∀ {F G : 𝒳} {c c' : ℝ} {e e' : 𝓩 → ℝ}, Bd F c e → Bd G c' e' → Bd (F * G) (c * c') fun ζ => c * e' ζ + e ζ * c'
  mono : ∀ {F : 𝒳} {c c' : ℝ} {e e' : 𝓩 → ℝ}, Bd F c e → c ≤ c' → (∀ ζ, e ζ ≤ e' ζ) → Bd F c' e'
  inv : ∀ {F : 𝒳} {c : ℝ} {e : 𝓩 → ℝ}, Bd F c e → 0 < c → c ≤ 1 / 4 → (∀ ζ, 0 < e ζ) → ∃ R, R * (1 + F) = 1 ∧ Bd R 2 fun ζ => 8 * e ζ

/-- The interactions, their places, the letters. -/
structure KS (Bd : 𝒳 → ℝ → (𝓩 → ℝ) → Prop) (supp : 𝓘 → Finset Λ) (Wd : Finset Λ → 𝔖 → ℝ → Prop) (Γ : 𝔖 → Finset 𝓘 → 𝒳) (f : 𝓘 → 𝔖) (u : 𝓩 → Λ → ℝ)
    (K m M : ℝ) (D : ℕ) : Prop where
  bd : BdAx Bd
  s1 : ∀ i, (supp i).Nonempty
  s2 : ∀ i, (supp i).card ≤ 2
  deg : ∀ x, (univ.filter fun i => x ∈ supp i).card ≤ D
  upos : ∀ ζ x, 0 < u ζ x
  uM : ∀ ζ i, ∀ x ∈ supp i, ∀ y ∈ supp i, u ζ y ≤ M * u ζ x
  K1 : 1 ≤ K
  mpos : 0 < m
  M1 : 1 ≤ M
  small : 12 * (1 + M) * (m * K ^ 2 * 4 ^ (2 * D)) ≤ 1
  w0 : ∀ {V P c}, Wd V P c → 0 ≤ c
  w1 : Wd ∅ 1 1
  wm : ∀ {V P c} (i), Wd V P c → Wd (V ∪ supp i) (P * f i) (c * m)
  g1 : ∀ P E i, i ∉ E → Γ P (insert i E) = Γ P E + Γ (P * f i) E
  g2 : ∀ {V P c E}, Wd V P c → (∀ i ∈ E, Disjoint (supp i) V) → ∃ T, Γ P E = T * Γ 1 E ∧ Bd T (c * K ^ V.card) fun ζ => c * K ^ V.card * ∑ x ∈ V, u ζ x

/-- The number of interactions of `E` that touch `V`. -/
def tch (supp : 𝓘 → Finset Λ) (V : Finset Λ) (E : Finset 𝓘) : ℕ := (E.filter fun i => ¬ Disjoint (supp i) V).card

theorem tch_union (supp : 𝓘 → Finset Λ) {D : ℕ} (deg : ∀ x, (univ.filter fun i => x ∈ supp i).card ≤ D) (V W : Finset Λ) (E : Finset 𝓘) :
    tch supp (V ∪ W) E ≤ tch supp V E + W.card * D := by
  unfold tch
  have h : (E.filter fun i => ¬ Disjoint (supp i) (V ∪ W)) ⊆ (E.filter fun i => ¬ Disjoint (supp i) V) ∪ W.biUnion fun x => univ.filter fun i => x ∈ supp i := by
    intro i hi
    obtain ⟨h1, h2⟩ := mem_filter.1 hi
    rw [disjoint_union_right, not_and_or] at h2
    rcases h2 with h2 | h2
    · exact mem_union_left _ (mem_filter.2 ⟨h1, h2⟩)
    · obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 h2
      exact mem_union_right _ (mem_biUnion.2 ⟨x, hx', mem_filter.2 ⟨mem_univ _, hx⟩⟩)
  refine (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  exact card_biUnion_le_card_mul _ _ _ fun x _ => deg x

variable {Bd : 𝒳 → ℝ → (𝓩 → ℝ) → Prop} {supp : 𝓘 → Finset Λ} {Wd : Finset Λ → 𝔖 → ℝ → Prop} {Γ : 𝔖 → Finset 𝓘 → 𝒳} {f : 𝓘 → 𝔖} {u : 𝓩 → Λ → ℝ}
  {K m M : ℝ} {D : ℕ}

/-- **The bound, uniform in the volume.** -/
theorem ks (h : KS Bd supp Wd Γ f u K m M D) (E : Finset 𝓘) : ∀ (V : Finset Λ) (P : 𝔖) (c : ℝ), Wd V P c →
    ∃ T, Γ P E = T * Γ 1 E ∧ Bd T (c * K ^ V.card * 4 ^ tch supp V E) fun ζ => c * K ^ V.card * 4 ^ tch supp V E * ∑ x ∈ V, u ζ x := by
  induction E using Finset.strongInduction with
  | H E ih =>
    intro V P c hP
    by_cases hE : ∀ i ∈ E, Disjoint (supp i) V
    · have h0 : tch supp V E = 0 := by
        unfold tch; rw [card_eq_zero, filter_eq_empty_iff]; exact fun i hi => not_not.2 (hE i hi)
      rw [h0, pow_zero, mul_one]; exact h.g2 hP hE
    · push_neg at hE
      obtain ⟨i, hi, hiV⟩ := hE
      set E' := E.erase i with hE'
      have hss : E' ⊂ E := erase_ssubset hi
      have hins : insert i E' = E := insert_erase hi
      have hK0 : 0 < K := lt_of_lt_of_le one_pos h.K1
      set ε := m * K ^ 2 * 4 ^ (2 * D) with hε
      have hε0 : 0 < ε := by have := h.mpos; positivity
      have hM := h.M1
      have hε1 : (1 + M) * ε ≤ 1 / 12 := by have := h.small; linarith
      have hε2 : ε ≤ 1 / 24 := by nlinarith
      set V' := V ∪ supp i with hV'
      obtain ⟨T1, g1, b1⟩ := ih E' hss V P c hP
      obtain ⟨T2, g2, b2⟩ := ih E' hss V' (P * f i) (c * m) (h.wm i hP)
      obtain ⟨T3, g3, b3⟩ := ih E' hss (∅ ∪ supp i) (1 * f i) (1 * m) (h.wm i h.w1)
      rw [empty_union, one_mul] at b3
      rw [one_mul] at g3
      have hc := h.w0 hP
      set p := c * K ^ V.card * 4 ^ tch supp V E' with hp
      have hp0 : 0 ≤ p := by positivity
      -- counting
      have t1 : tch supp V E = tch supp V E' + 1 := by
        unfold tch
        rw [hE', filter_erase, card_erase_of_mem (mem_filter.2 ⟨hi, hiV⟩)]
        exact (Nat.sub_add_cancel (card_pos.2 ⟨i, mem_filter.2 ⟨hi, hiV⟩⟩)).symm
      obtain ⟨x0, hx0, hx0V⟩ := not_disjoint_iff.1 hiV
      have hnew : (supp i \ V).card ≤ 1 := by
        have h1 : (supp i \ V) ⊆ (supp i).erase x0 := fun y hy => mem_erase.2 ⟨fun e => (mem_sdiff.1 hy).2 (e ▸ hx0V), (mem_sdiff.1 hy).1⟩
        have h2 := card_le_card h1
        rw [card_erase_of_mem hx0] at h2
        have := h.s2 i; omega
      have hVV : V' = V ∪ (supp i \ V) := (union_sdiff_self_eq_union).symm
      have t2 : tch supp V' E' ≤ tch supp V E' + D := by
        rw [hVV]; refine (tch_union supp h.deg _ _ _).trans (Nat.add_le_add_left ?_ _)
        calc _ ≤ 1 * D := Nat.mul_le_mul_right _ hnew
          _ = D := one_mul D
      have t3 : tch supp (supp i) E' ≤ 2 * D := by
        have h1 := tch_union supp h.deg ∅ (supp i) E'
        rw [empty_union] at h1
        have h2 : tch supp ∅ E' = 0 := by unfold tch; simp
        rw [h2, zero_add] at h1
        exact h1.trans (Nat.mul_le_mul_right _ (h.s2 i))
      have v2 : V'.card ≤ V.card + 1 := by rw [hVV]; exact (card_union_le _ _).trans (Nat.add_le_add_left hnew _)
      have four : (1 : ℝ) ≤ 4 := by norm_num
      have mK : m * K * 4 ^ D ≤ ε := by
        rw [hε]
        have h1 : K ≤ K ^ 2 := by nlinarith [h.K1]
        have h2 : (4 : ℝ) ^ D ≤ 4 ^ (2 * D) := pow_le_pow_right₀ four (by omega)
        have := h.mpos
        calc m * K * 4 ^ D ≤ m * K ^ 2 * 4 ^ D := by gcongr
          _ ≤ _ := by gcongr
      have c2 : c * m * K ^ V'.card * 4 ^ tch supp V' E' ≤ p * ε := by
        have h1 : K ^ V'.card ≤ K ^ V.card * K := by rw [← pow_succ]; exact pow_le_pow_right₀ h.K1 v2
        have h2 : (4 : ℝ) ^ tch supp V' E' ≤ 4 ^ tch supp V E' * 4 ^ D := by rw [← pow_add]; exact pow_le_pow_right₀ four t2
        have := h.mpos
        calc c * m * K ^ V'.card * 4 ^ tch supp V' E' ≤ c * m * (K ^ V.card * K) * (4 ^ tch supp V E' * 4 ^ D) := by gcongr
          _ = p * (m * K * 4 ^ D) := by rw [hp]; ring
          _ ≤ p * ε := mul_le_mul_of_nonneg_left mK hp0
      have c3 : m * K ^ (supp i).card * 4 ^ tch supp (supp i) E' ≤ ε := by
        have h1 : K ^ (supp i).card ≤ K ^ 2 := pow_le_pow_right₀ h.K1 (h.s2 i)
        have h2 : (4 : ℝ) ^ tch supp (supp i) E' ≤ 4 ^ (2 * D) := pow_le_pow_right₀ four t3
        have := h.mpos
        calc _ ≤ m * K ^ 2 * 4 ^ (2 * D) := by gcongr
          _ = ε := hε.symm
      -- the weights
      have f0 : ∀ ζ (W : Finset Λ), 0 ≤ ∑ x ∈ W, u ζ x := fun ζ W => sum_nonneg fun x _ => (h.upos ζ x).le
      have fV : ∀ ζ, 0 < ∑ x ∈ V, u ζ x := fun ζ => sum_pos (fun x _ => h.upos ζ x) ⟨x0, hx0V⟩
      have f2 : ∀ ζ, ∑ x ∈ V', u ζ x ≤ (1 + M) * ∑ x ∈ V, u ζ x := fun ζ => by
        rw [hVV, sum_union disjoint_sdiff]
        have h1 : u ζ x0 ≤ ∑ x ∈ V, u ζ x := single_le_sum (fun x _ => (h.upos ζ x).le) hx0V
        have h2 : ∑ x ∈ supp i \ V, u ζ x ≤ M * u ζ x0 := by
          calc ∑ x ∈ supp i \ V, u ζ x ≤ ∑ _x ∈ supp i \ V, M * u ζ x0 := sum_le_sum fun y hy => h.uM ζ i x0 hx0 y (mem_sdiff.1 hy).1
            _ = (supp i \ V).card * (M * u ζ x0) := by rw [sum_const, nsmul_eq_mul]
            _ ≤ 1 * (M * u ζ x0) := mul_le_mul_of_nonneg_right (by exact_mod_cast hnew) (mul_nonneg (by linarith) (h.upos ζ x0).le)
            _ = _ := one_mul _
        nlinarith
      have f3 : ∀ ζ, ∑ x ∈ supp i, u ζ x ≤ (1 + M) * ∑ x ∈ V, u ζ x := fun ζ =>
        (sum_le_sum_of_subset_of_nonneg subset_union_right fun x _ _ => (h.upos ζ x).le).trans (f2 ζ)
      have f4 : ∀ ζ, ∀ s : ℝ, s ≤ (1 + M) * ∑ x ∈ V, u ζ x → ε * s ≤ (∑ x ∈ V, u ζ x) / 12 := fun ζ s hs => by
        have h1 := mul_le_mul_of_nonneg_left hs hε0.le
        have h2 := mul_le_mul_of_nonneg_right hε1 (fV ζ).le
        nlinarith
      -- the three pieces
      have b2' : Bd T2 (p * ε) fun ζ => p * ((∑ x ∈ V, u ζ x) / 12) := h.bd.mono b2 c2 fun ζ => by
        calc _ ≤ p * ε * ∑ x ∈ V', u ζ x := mul_le_mul_of_nonneg_right c2 (f0 ζ _)
          _ = p * (ε * ∑ x ∈ V', u ζ x) := mul_assoc _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (f4 ζ _ (f2 ζ)) hp0
      have b3' : Bd T3 ε fun ζ => (∑ x ∈ V, u ζ x) / 12 := h.bd.mono b3 c3 fun ζ =>
        (mul_le_mul_of_nonneg_right c3 (f0 ζ _)).trans (f4 ζ _ (f3 ζ))
      obtain ⟨R, hR, bR⟩ := h.bd.inv b3' hε0 (by linarith) fun ζ => div_pos (fV ζ) (by norm_num)
      have hi' : i ∉ E' := notMem_erase i E
      have e1 : Γ 1 E = (1 + T3) * Γ 1 E' := by rw [← hins, h.g1 1 E' i hi', one_mul, g3, add_mul, one_mul]
      have e2 : Γ 1 E' = R * Γ 1 E := by rw [e1, ← mul_assoc, hR, one_mul]
      refine ⟨(T1 + T2) * R, ?_, h.bd.mono (h.bd.mul (h.bd.add b1 b2') bR) ?_ fun ζ => ?_⟩
      · calc Γ P E = Γ P E' + Γ (P * f i) E' := by rw [← hins, h.g1 P E' i hi']
          _ = (T1 + T2) * Γ 1 E' := by rw [g1, g2, add_mul]
          _ = _ := by rw [e2, mul_assoc]
      · rw [t1, pow_succ]
        show (p + p * ε) * 2 ≤ c * K ^ V.card * (4 ^ tch supp V E' * 4)
        have : c * K ^ V.card * (4 ^ tch supp V E' * 4) = p * 4 := by rw [hp]; ring
        rw [this]; nlinarith
      · rw [t1, pow_succ]
        have : c * K ^ V.card * (4 ^ tch supp V E' * 4) = p * 4 := by rw [hp]; ring
        rw [this]
        show (p + p * ε) * (8 * ((∑ x ∈ V, u ζ x) / 12)) + (p * ∑ x ∈ V, u ζ x + p * ((∑ x ∈ V, u ζ x) / 12)) * 2 ≤ p * 4 * ∑ x ∈ V, u ζ x
        have h1 := mul_nonneg hp0 (fV ζ).le
        have h2 := mul_le_mul_of_nonneg_left hε2 h1
        nlinarith

/-! ### Weights that change slowly -/
/-- For every nonnegative `v` on a graph of degree at most `D` there is `U ≥ v` that changes by at most a factor from a point to its neighbour, with `∑ U ≤ 2 ∑ v`. -/
theorem exists_weight [Fintype Λ] (supp : 𝓘 → Finset Λ) {D : ℕ} (hD : 1 ≤ D) (deg : ∀ x, (univ.filter fun i => x ∈ supp i).card ≤ D) (s2 : ∀ i, (supp i).card ≤ 2)
    {v : Λ → ℝ} (hv : ∀ x, 0 ≤ v x) : ∃ U : Λ → ℝ, (∀ x, v x ≤ U x) ∧ (∀ i, ∀ x ∈ supp i, ∀ y ∈ supp i, U y ≤ 4 * D * U x) ∧ ∑ x, U x ≤ 2 * ∑ x, v x := by
  have hD0 : (0 : ℝ) < 4 * D := by have : (1 : ℝ) ≤ D := by exact_mod_cast hD
                                   linarith
  let S : (Λ → ℝ) → Λ → ℝ := fun g x => (4 * D : ℝ)⁻¹ * ∑ i ∈ univ.filter (fun i => x ∈ supp i), ∑ y ∈ supp i, g y
  let A : ℕ → Λ → ℝ := fun n => S^[n] v
  have A1 : ∀ n, A (n + 1) = S (A n) := fun n => Function.iterate_succ_apply' S n v
  have A0 : ∀ n x, 0 ≤ A n x := fun n => by
    induction n with
    | zero => exact hv
    | succ n ih => intro x; rw [A1]; exact mul_nonneg (inv_nonneg.2 hD0.le) (sum_nonneg fun i _ => sum_nonneg fun y _ => ih y)
  have Ss : ∀ g : Λ → ℝ, (∀ x, 0 ≤ g x) → ∑ x, S g x ≤ (1 / 2) * ∑ x, g x := fun g hg => by
    show ∑ x, (4 * D : ℝ)⁻¹ * _ ≤ _
    rw [← mul_sum]
    have h1 : ∑ x, ∑ i ∈ univ.filter (fun i => x ∈ supp i), ∑ y ∈ supp i, g y = ∑ i, (supp i).card * ∑ y ∈ supp i, g y := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
    have h2 : ∑ i, ((supp i).card : ℝ) * ∑ y ∈ supp i, g y ≤ ∑ i, 2 * ∑ y ∈ supp i, g y :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by exact_mod_cast s2 i) (sum_nonneg fun y _ => hg y)
    have h3 : ∑ i, ∑ y ∈ supp i, g y ≤ D * ∑ y, g y := by
      have : ∀ i, ∑ y ∈ supp i, g y = ∑ y, if y ∈ supp i then g y else 0 := fun i => by rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      simp only [this]
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast deg y) (hg y)
    rw [h1]
    rw [← mul_sum] at h2
    calc (4 * D : ℝ)⁻¹ * _ ≤ (4 * D : ℝ)⁻¹ * (2 * (D * ∑ y, g y)) := mul_le_mul_of_nonneg_left (h2.trans (by linarith)) (inv_nonneg.2 hD0.le)
      _ = _ := by field_simp; ring
  have As : ∀ n, ∑ x, A n x ≤ (1 / 2) ^ n * ∑ x, v x := fun n => by
    induction n with
    | zero => rw [pow_zero, one_mul]; exact le_refl _
    | succ n ih =>
      rw [A1, pow_succ]
      calc _ ≤ _ := Ss _ (A0 n)
        _ ≤ (1 / 2) * ((1 / 2) ^ n * ∑ x, v x) := by linarith
        _ = _ := by ring
  have hsum : ∀ x, Summable fun n => A n x := fun x =>
    Summable.of_nonneg_of_le (fun n => A0 n x) (fun n => (single_le_sum (fun y _ => A0 n y) (mem_univ x)).trans (As n))
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)
  refine ⟨fun x => ∑' n, A n x, fun x => ?_, fun i x hx y hy => ?_, ?_⟩
  · exact (hsum x).le_tsum 0 fun n _ => A0 n x
  · have h1 : ∀ n, A n y ≤ 4 * D * A (n + 1) x := fun n => by
      rw [A1]
      show A n y ≤ 4 * D * ((4 * D : ℝ)⁻¹ * _)
      rw [← mul_assoc, mul_inv_cancel₀ hD0.ne', one_mul]
      calc A n y ≤ ∑ y ∈ supp i, A n y := single_le_sum (fun z _ => A0 n z) hy
        _ ≤ _ := single_le_sum (f := fun i => ∑ y ∈ supp i, A n y) (fun j _ => sum_nonneg fun z _ => A0 n z) (mem_filter.2 ⟨mem_univ i, hx⟩)
    calc ∑' n, A n y ≤ ∑' n, 4 * D * A (n + 1) x := (hsum y).tsum_le_tsum h1 (((summable_nat_add_iff 1).2 (hsum x)).mul_left _)
      _ = 4 * D * ∑' n, A (n + 1) x := tsum_mul_left
      _ ≤ 4 * D * ∑' n, A n x := by
          refine mul_le_mul_of_nonneg_left ?_ hD0.le
          rw [(hsum x).tsum_eq_zero_add]; linarith [A0 0 x]
  · rw [← Summable.tsum_finsetSum fun x _ => hsum x]
    have hg : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n * ∑ x, v x := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
    calc ∑' n, ∑ x, A n x ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n * ∑ x, v x := (summable_sum fun x _ => hsum x).tsum_le_tsum As hg
      _ = _ := by rw [tsum_mul_right, tsum_geometric_two]
end EF
