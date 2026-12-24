/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.AllSources

/-!
# The size of a sum of local operators, measured point by point

`QE θ F c`: `F = ∑_Z t_Z` over nonempty finite sets of blocks, `t_Z` even and local at `Z`, and for EVERY block `z`: `∑_{Z ∋ z} ‖t_Z‖ e^{θ |Z|} ≤ c`.
`QE_euler`: the step `F ↦ F + ε [V, F]` maps `QE (θ + 2νε) F c` to `QE θ · (c (1 + 2νmε))`.  `QE_closed`, `QE_convex`: the set of these `F` is closed and convex.
`QE_At`: `e^{tV} F e^{-tV}`; `QE_ad`: `[V, F]`.  All constants are uniform in the volume.
-/

open Matrix Finset Filter Topology
open scoped ComplexConjugate Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section size
variable {Λ A : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A] [LinearOrder A]

theorem Loc.zero (Z : Finset Λ) : Loc Z (0 : Mat (Λ ×ₗ A)) := ⟨fun G _ => Commute.zero_left G, Commute.zero_left _⟩

/-- See the header. -/
def QE (θ : ℝ) (F : Mat (Λ ×ₗ A)) (c : ℝ) : Prop := ∃ t : Finset Λ → Mat (Λ ×ₗ A), (∀ Z, Loc Z (t Z)) ∧ t ∅ = 0 ∧ F = ∑ Z, t Z ∧
  ∀ z, ∑ Z, (if z ∈ Z then ‖t Z‖ * Real.exp (θ * (Z.card : ℝ)) else 0) ≤ c

theorem ite_nn {p : Prop} [Decidable p] {x : ℝ} (h : 0 ≤ x) : 0 ≤ if p then x else 0 := by split_ifs; exacts [h, le_refl _]

/-- A family with any index set. -/
theorem QE_fam {κ : Type} [Fintype κ] {Z : κ → Finset Λ} {t : κ → Mat (Λ ×ₗ A)} (h1 : ∀ j, Loc (Z j) (t j)) (h2 : ∀ j, (Z j).Nonempty ∨ t j = 0) {θ c : ℝ}
    (h3 : ∀ z, ∑ j, (if z ∈ Z j then ‖t j‖ * Real.exp (θ * ((Z j).card : ℝ)) else 0) ≤ c) : QE θ (∑ j, t j) c := by
  refine ⟨fun W => ∑ j, if Z j = W then t j else 0, fun W => Loc.sum _ fun j => ?_, ?_, ?_, fun z => ?_⟩
  · split_ifs with h
    · exact h ▸ h1 j
    · exact Loc.zero _
  · refine sum_eq_zero fun j _ => ?_
    split_ifs with h
    · rcases h2 j with h' | h'
      · exact absurd h (nonempty_iff_ne_empty.1 h')
      · exact h'
    · rfl
  · rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [sum_ite_eq, ite_eq_left (mem_univ _)]
  · refine le_trans ?_ (h3 z)
    calc _ ≤ ∑ W, ∑ j, (if Z j = W then (if z ∈ Z j then ‖t j‖ * Real.exp (θ * ((Z j).card : ℝ)) else 0) else 0) := sum_le_sum fun W _ => by
          by_cases hz : z ∈ W
          · rw [ite_eq_left hz]
            refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
            rw [sum_mul]
            refine sum_le_sum fun j _ => ?_
            by_cases h : Z j = W
            · rw [ite_eq_left h, ite_eq_left h, h, ite_eq_left hz]
            · rw [ite_eq_right h, ite_eq_right h, norm_zero, zero_mul]
          · rw [ite_eq_right hz]
            exact sum_nonneg fun j _ => ite_nn (ite_nn (by positivity))
      _ = _ := by rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [sum_ite_eq, ite_eq_left (mem_univ _)]

theorem QE_mono {θ θ' c c' : ℝ} {F : Mat (Λ ×ₗ A)} (h : QE θ F c) (hθ : θ' ≤ θ) (hc : c ≤ c') : QE θ' F c' := by
  obtain ⟨t, h1, h2, h3, h4⟩ := h
  refine ⟨t, h1, h2, h3, fun z => ((sum_le_sum fun Z _ => ?_).trans (h4 z)).trans hc⟩
  split_ifs
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg _))) (norm_nonneg _)
  · exact le_refl _
theorem QE_add {θ c c' : ℝ} {F F' : Mat (Λ ×ₗ A)} (h : QE θ F c) (h' : QE θ F' c') : QE θ (F + F') (c + c') := by
  obtain ⟨t, h1, h2, h3, h4⟩ := h
  obtain ⟨t', k1, k2, k3, k4⟩ := h'
  refine ⟨fun Z => t Z + t' Z, fun Z => (h1 Z).add (k1 Z), by show t ∅ + t' ∅ = 0; rw [h2, k2, add_zero], by rw [h3, k3, sum_add_distrib], fun z => ?_⟩
  refine le_trans ?_ (add_le_add (h4 z) (k4 z))
  rw [← sum_add_distrib]
  refine sum_le_sum fun Z _ => ?_
  split_ifs
  · rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.exp_pos _).le
  · rw [add_zero]
theorem QE_smul {θ c : ℝ} {F : Mat (Λ ×ₗ A)} (h : QE θ F c) (a : ℂ) : QE θ (a • F) (‖a‖ * c) := by
  obtain ⟨t, h1, h2, h3, h4⟩ := h
  refine ⟨fun Z => a • t Z, fun Z => (h1 Z).smul a, by show a • t ∅ = 0; rw [h2, smul_zero], by rw [h3, smul_sum], fun z => ?_⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h4 z) (norm_nonneg a))
  rw [mul_sum]
  refine sum_congr rfl fun Z _ => ?_
  split_ifs
  · rw [norm_smul, mul_assoc]
  · rw [mul_zero]
theorem QE_neg {θ c : ℝ} {F : Mat (Λ ×ₗ A)} (h : QE θ F c) : QE θ (-F) c := by
  have := QE_smul h (-1); rwa [neg_one_smul, norm_neg, norm_one, one_mul] at this
theorem QE_sub {θ c c' : ℝ} {F F' : Mat (Λ ×ₗ A)} (h : QE θ F c) (h' : QE θ F' c') : QE θ (F - F') (c + c') := by rw [sub_eq_add_neg]; exact QE_add h (QE_neg h')
theorem QE_zero {θ c : ℝ} (hc : 0 ≤ c) : QE θ (0 : Mat (Λ ×ₗ A)) c :=
  ⟨fun _ => 0, fun Z => Loc.zero Z, rfl, by rw [sum_const_zero], fun z => by simpa using hc⟩

/-! ### Closed and convex -/
theorem Loc_closed (Z : Finset Λ) : IsClosed {F : Mat (Λ ×ₗ A) | Loc Z F} := by
  have hc : ∀ G : Mat (Λ ×ₗ A), IsClosed {F : Mat (Λ ×ₗ A) | F * G = G * F} := fun G => isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  have e : {F : Mat (Λ ×ₗ A) | Loc Z F} = (⋂ G : Mat (Λ ×ₗ A), ⋂ _ : ∀ x ∈ Z, ∀ α : A, Commute (a (toLex (x, α))) G ∧ Commute (a (toLex (x, α)))ᴴ G, {F | F * G = G * F}) ∩ {F | F * P = P * F} := by
    ext F; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]; exact Iff.rfl
  rw [e]
  exact (isClosed_iInter fun G => isClosed_iInter fun _ => hc G).inter (hc P)

theorem QE_closed {θ : ℝ} (hθ : 0 ≤ θ) (c : ℝ) : IsClosed {F : Mat (Λ ×ₗ A) | QE θ F c} := by
  haveI : ProperSpace (Mat (Λ ×ₗ A)) := FiniteDimensional.proper ℂ _
  let K : Set (Finset Λ → Mat (Λ ×ₗ A)) := {t | (∀ Z, Loc Z (t Z)) ∧ t ∅ = 0 ∧ ∀ z, ∑ Z, (if z ∈ Z then ‖t Z‖ * Real.exp (θ * (Z.card : ℝ)) else 0) ≤ c}
  have h1 : IsClosed K := by
    have e : K = (⋂ Z, {t | Loc Z (t Z)}) ∩ ({t | t ∅ = 0} ∩ ⋂ z, {t | ∑ Z, (if z ∈ Z then ‖t Z‖ * Real.exp (θ * (Z.card : ℝ)) else 0) ≤ c}) := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]; exact Iff.rfl
    rw [e]
    refine (isClosed_iInter fun Z : Finset Λ => (Loc_closed (A := A) Z).preimage (continuous_apply Z)).inter ((isClosed_eq (continuous_apply _) continuous_const).inter
      (isClosed_iInter fun z : Λ => isClosed_le (f := fun t : Finset Λ → Mat (Λ ×ₗ A) => ∑ Z, (if z ∈ Z then ‖t Z‖ * Real.exp (θ * (Z.card : ℝ)) else 0)) (g := fun _ => c)
        (continuous_finsetSum _ fun Z _ => ?_) continuous_const))
    split_ifs
    · exact (continuous_apply Z).norm.mul continuous_const
    · exact continuous_const
  have h2 : Bornology.IsBounded K := by
    refine isBounded_iff_forall_norm_le.2 ⟨max c 0, fun t ht => (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun Z => ?_⟩
    rcases Z.eq_empty_or_nonempty with h | ⟨z, hz⟩
    · rw [h, ht.2.1, norm_zero]; exact le_max_right _ _
    · refine le_trans ?_ ((ht.2.2 z).trans (le_max_left _ _))
      have h3 := single_le_sum (f := fun Z : Finset Λ => if z ∈ Z then ‖t Z‖ * Real.exp (θ * (Z.card : ℝ)) else 0) (fun W _ => ite_nn (by positivity)) (mem_univ Z)
      refine le_trans ?_ h3
      show _ ≤ if z ∈ Z then _ else _
      rw [ite_eq_left hz]
      exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))
  have e : {F : Mat (Λ ×ₗ A) | QE θ F c} = (fun t : Finset Λ → Mat (Λ ×ₗ A) => ∑ Z, t Z) '' K := by
    ext F
    constructor
    · rintro ⟨t, k1, k2, k3, k4⟩; exact ⟨t, ⟨k1, k2, k4⟩, k3.symm⟩
    · rintro ⟨t, ⟨k1, k2, k4⟩, k3⟩; exact ⟨t, k1, k2, k3.symm, k4⟩
  rw [e]
  exact ((Metric.isCompact_of_isClosed_isBounded h1 h2).image (continuous_finsetSum _ fun Z _ => continuous_apply Z)).isClosed

theorem QE_convex (θ c : ℝ) : Convex ℝ {F : Mat (Λ ×ₗ A) | QE θ F c} := by
  intro F hF G hG u v hu hv huv
  have h := QE_add (QE_smul hF (u : ℂ)) (QE_smul hG (v : ℂ))
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu, abs_of_nonneg hv, ← add_mul, huv, one_mul] at h
  show QE θ (u • F + v • G) c
  rwa [rsm, rsm]

/-! ### One Euler step, commutators, conjugation -/
variable {ι : Type} [Fintype ι] {Y : ι → Finset Λ} {y : ι → Mat (Λ ×ₗ A)} (hy : ∀ i, Loc (Y i) (y i)) {ν Θ m : ℝ} (hν0 : 0 ≤ ν) (hm0 : 0 ≤ m) (hm : ∀ i, ((Y i).card : ℝ) ≤ m)
  (hν : ∀ z, ∑ i, (if z ∈ Y i then ‖y i‖ * Real.exp (Θ * (((Y i).card : ℝ) - 1)) else 0) ≤ ν)
include hy hν0 hm0 hm hν

/-- **One Euler step**, point by point. -/
theorem QE_euler {θ ε : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Θ) (hε : 0 ≤ ε) {F : Mat (Λ ×ₗ A)} {c : ℝ} (h : QE (θ + 2 * ν * ε) F c) :
    QE θ (F + (ε : ℂ) • ad (∑ i, y i) F) (c * (1 + 2 * ν * m * ε)) := by
  obtain ⟨t, k1, k0, k2, k3⟩ := h
  let T : Finset Λ × ι → Mat (Λ ×ₗ A) := fun p => if Disjoint p.1 (Y p.2) then 0 else (ε : ℂ) • (y p.2 * t p.1 - t p.1 * y p.2)
  have hF : F + (ε : ℂ) • ad (∑ i, y i) F = ∑ j, Sum.elim t T j := by
    rw [Fintype.sum_sum_type]
    show F + _ = ∑ j, t j + ∑ p, T p
    rw [← k2, Fintype.sum_prod_type]; congr 1
    unfold ad
    rw [k2, sum_mul_sum, sum_mul_sum, sum_comm, ← sum_sub_distrib, smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_sub_distrib, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    show _ = if _ then _ else _
    split_ifs with hd
    · rw [(Loc_comm hd (k1 j) (hy i)).eq, sub_self, smul_zero]
    · rfl
  rw [hF]
  refine QE_fam (Z := Sum.elim (fun Z => Z) fun p => p.1 ∪ Y p.2) ?_ ?_ fun z => ?_
  · rintro (j | p)
    · exact k1 j
    · show Loc (p.1 ∪ Y p.2) (if _ then _ else _)
      split_ifs
      · exact Loc.zero _
      · exact ((((hy p.2).mono subset_union_right).mul ((k1 p.1).mono subset_union_left)).sub (((k1 p.1).mono subset_union_left).mul ((hy p.2).mono subset_union_right))).smul _
  · rintro (j | p)
    · rcases j.eq_empty_or_nonempty with h | h
      · right; show t j = 0; rw [h, k0]
      · exact Or.inl h
    · by_cases hd : Disjoint p.1 (Y p.2)
      · exact Or.inr (ite_eq_left hd)
      · obtain ⟨w, hw, -⟩ := not_disjoint_iff.1 hd
        exact Or.inl ⟨w, mem_union_left _ hw⟩
  -- the bound at the point `z`
  set u : Finset Λ → ℝ := fun Z => ‖t Z‖ * Real.exp (θ * (Z.card : ℝ)) with hu
  set b : ι → ℝ := fun i => ‖y i‖ * Real.exp (Θ * (((Y i).card : ℝ) - 1)) with hb
  have u0 : ∀ Z, 0 ≤ u Z := fun Z => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have b0 : ∀ i, 0 ≤ b i := fun i => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have k3' : ∀ w, ∑ Z, (if w ∈ Z then u Z else 0) ≤ c := fun w => by
    refine (sum_le_sum fun Z _ => ?_).trans (k3 w)
    split_ifs
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))) (norm_nonneg _)
      have : 0 ≤ 2 * ν * ε := by positivity
      linarith
    · exact le_refl _
  have c0 : 0 ≤ c := (sum_nonneg fun Z _ => ite_nn (u0 Z)).trans (k3' z)
  have s1 : ∀ Z i, ¬ Disjoint Z (Y i) → ‖T (Z, i)‖ * Real.exp (θ * ((Z ∪ Y i).card : ℝ)) ≤ 2 * ε * (u Z * b i) := fun Z i hd => by
    have e1 : T (Z, i) = (ε : ℂ) • (y i * t Z - t Z * y i) := ite_eq_right hd
    obtain ⟨w, hw, hw'⟩ := not_disjoint_iff.1 hd
    have e3 : ‖T (Z, i)‖ ≤ 2 * ε * (‖t Z‖ * ‖y i‖) := by
      rw [e1, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε]
      have : ‖y i * t Z - t Z * y i‖ ≤ 2 * (‖t Z‖ * ‖y i‖) := by
        calc _ ≤ ‖y i * t Z‖ + ‖t Z * y i‖ := norm_sub_le _ _
          _ ≤ ‖y i‖ * ‖t Z‖ + ‖t Z‖ * ‖y i‖ := add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
          _ = _ := by ring
      calc _ ≤ ε * (2 * (‖t Z‖ * ‖y i‖)) := mul_le_mul_of_nonneg_left this hε
        _ = _ := by ring
    have c1 : ((Z ∪ Y i).card : ℝ) ≤ Z.card + ((Y i).card - 1) := by
      have a1 := card_union_add_card_inter Z (Y i)
      have a2 : 1 ≤ (Z ∩ Y i).card := card_pos.2 ⟨w, mem_inter.2 ⟨hw, hw'⟩⟩
      have a3 : ((Z ∪ Y i).card : ℝ) + (Z ∩ Y i).card = Z.card + (Y i).card := by exact_mod_cast a1
      have a4 : (1 : ℝ) ≤ (Z ∩ Y i).card := by exact_mod_cast a2
      linarith
    have c2 : (0 : ℝ) ≤ (Y i).card - 1 := by
      have : 1 ≤ (Y i).card := card_pos.2 ⟨w, hw'⟩
      have : (1 : ℝ) ≤ (Y i).card := by exact_mod_cast this
      linarith
    have e4 : Real.exp (θ * ((Z ∪ Y i).card : ℝ)) ≤ Real.exp (θ * Z.card) * Real.exp (Θ * (((Y i).card : ℝ) - 1)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      have h4 := mul_le_mul_of_nonneg_left c1 h0
      have h5 := mul_le_mul_of_nonneg_right h1 c2
      linarith
    calc _ ≤ (2 * ε * (‖t Z‖ * ‖y i‖)) * (Real.exp (θ * Z.card) * Real.exp (Θ * (((Y i).card : ℝ) - 1))) := mul_le_mul e3 e4 (Real.exp_pos _).le (by positivity)
      _ = _ := by rw [hu, hb]; ring
  have sum0 : ∀ (Z : Finset Λ) (g : Λ → ℝ) {w : Λ}, (∀ w, 0 ≤ g w) → w ∈ Z → g w ≤ ∑ w ∈ Z, g w := fun Z g w hg hw => single_le_sum (fun w _ => hg w) hw
  have s2 : ∀ Z i, (if z ∈ Z ∪ Y i then ‖T (Z, i)‖ * Real.exp (θ * ((Z ∪ Y i).card : ℝ)) else 0)
      ≤ (if z ∈ Z then u Z else 0) * (2 * ε * ∑ w ∈ Z, if w ∈ Y i then b i else 0) + (if z ∈ Y i then b i else 0) * (2 * ε * ∑ w ∈ Y i, if w ∈ Z then u Z else 0) := fun Z i => by
    have r1 : 0 ≤ (if z ∈ Z then u Z else 0) * (2 * ε * ∑ w ∈ Z, if w ∈ Y i then b i else 0) := mul_nonneg (ite_nn (u0 Z)) (mul_nonneg (by positivity) (sum_nonneg fun w _ => ite_nn (b0 i)))
    have r2 : 0 ≤ (if z ∈ Y i then b i else 0) * (2 * ε * ∑ w ∈ Y i, if w ∈ Z then u Z else 0) := mul_nonneg (ite_nn (b0 i)) (mul_nonneg (by positivity) (sum_nonneg fun w _ => ite_nn (u0 Z)))
    by_cases hz : z ∈ Z ∪ Y i
    · rw [ite_eq_left hz]
      by_cases hd : Disjoint Z (Y i)
      · have : T (Z, i) = 0 := ite_eq_left hd
        rw [this, norm_zero, zero_mul]; exact add_nonneg r1 r2
      · obtain ⟨w, hw, hw'⟩ := not_disjoint_iff.1 hd
        refine (s1 Z i hd).trans ?_
        rcases mem_union.1 hz with hz | hz
        · refine le_trans ?_ (le_add_of_nonneg_right r2)
          rw [ite_eq_left hz]
          have := sum0 Z (fun w => if w ∈ Y i then b i else 0) (fun w => ite_nn (b0 i)) hw
          simp only [ite_eq_left hw'] at this
          calc 2 * ε * (u Z * b i) = u Z * (2 * ε * b i) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by positivity)) (u0 Z)
        · refine le_trans ?_ (le_add_of_nonneg_left r1)
          rw [ite_eq_left hz]
          have := sum0 (Y i) (fun w => if w ∈ Z then u Z else 0) (fun w => ite_nn (u0 Z)) hw'
          simp only [ite_eq_left hw] at this
          calc 2 * ε * (u Z * b i) = b i * (2 * ε * u Z) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by positivity)) (b0 i)
    · rw [ite_eq_right hz]; exact add_nonneg r1 r2
  -- first part: `z` in the old set
  have p1 : ∀ Z : Finset Λ, ∑ i, ∑ w ∈ Z, (if w ∈ Y i then b i else 0) ≤ Z.card * ν := fun Z => by
    rw [sum_comm]
    calc _ ≤ ∑ _w ∈ Z, ν := sum_le_sum fun w _ => hν w
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have p2 : ∑ i, (if z ∈ Y i then b i else 0) * (2 * ε * ∑ w ∈ Y i, ∑ Z, if w ∈ Z then u Z else 0) ≤ c * (2 * ν * m * ε) := by
    calc _ ≤ ∑ i, (if z ∈ Y i then b i else 0) * (2 * ε * (m * c)) := sum_le_sum fun i _ => by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (ite_nn (b0 i))
          calc _ ≤ ∑ _w ∈ Y i, c := sum_le_sum fun w _ => k3' w
            _ = (Y i).card * c := by rw [sum_const, nsmul_eq_mul]
            _ ≤ m * c := mul_le_mul_of_nonneg_right (hm i) c0
      _ ≤ ν * (2 * ε * (m * c)) := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hν z) (by positivity)
      _ = _ := by ring
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  show ∑ Z, (if z ∈ Z then u Z else 0) + ∑ Z, ∑ i, (if z ∈ Z ∪ Y i then ‖T (Z, i)‖ * Real.exp (θ * ((Z ∪ Y i).card : ℝ)) else 0) ≤ _
  calc _ ≤ ∑ Z, (if z ∈ Z then u Z else 0) + (∑ Z, (if z ∈ Z then u Z else 0) * (2 * ε * (Z.card * ν)) + ∑ i, (if z ∈ Y i then b i else 0) * (2 * ε * ∑ w ∈ Y i, ∑ Z, if w ∈ Z then u Z else 0)) := by
        refine add_le_add (le_refl _) ((sum_le_sum fun Z _ => sum_le_sum fun i _ => s2 Z i).trans ?_)
        simp only [sum_add_distrib]
        refine add_le_add (sum_le_sum fun Z _ => ?_) (le_of_eq ?_)
        · rw [← mul_sum, ← mul_sum]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (p1 Z) (by positivity)) (ite_nn (u0 Z))
        · rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [← mul_sum, ← mul_sum, sum_comm]
    _ = ∑ Z, (if z ∈ Z then u Z else 0) * (1 + 2 * ν * ε * Z.card) + ∑ i, (if z ∈ Y i then b i else 0) * (2 * ε * ∑ w ∈ Y i, ∑ Z, if w ∈ Z then u Z else 0) := by
        rw [← add_assoc, ← sum_add_distrib]; congr 1; exact sum_congr rfl fun Z _ => by ring
    _ ≤ c + c * (2 * ν * m * ε) := by
        refine add_le_add ((sum_le_sum fun Z _ => ?_).trans (k3 z)) p2
        split_ifs
        · rw [hu]
          show ‖t Z‖ * Real.exp (θ * (Z.card : ℝ)) * (1 + 2 * ν * ε * Z.card) ≤ _
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          calc _ ≤ Real.exp (θ * Z.card) * Real.exp (2 * ν * ε * Z.card) := mul_le_mul_of_nonneg_left (by rw [add_comm]; exact Real.add_one_le_exp _) (Real.exp_pos _).le
            _ = _ := by rw [← Real.exp_add]; congr 1; ring
        · rw [zero_mul]
    _ = _ := by ring

/-- **The commutator with `V = ∑ y_i`.** -/
theorem QE_ad (hν1 : 0 < ν) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Θ) {F : Mat (Λ ×ₗ A)} {c : ℝ} (hc : 0 ≤ c) (h : QE (θ + 1) F c) : QE θ (ad (∑ i, y i) F) (2 * ν * (2 + m) * c) := by
  have hε : 0 < 1 / (2 * ν) := by positivity
  have e : 2 * ν * (1 / (2 * ν)) = 1 := by field_simp
  have h2 := QE_euler hy hν0 hm0 hm hν h0 h1 hε.le (F := F) (c := c) (by rw [e]; exact h)
  have h3 := QE_smul (QE_sub h2 (QE_mono h (by linarith) (le_refl _))) ((2 * ν : ℝ) : ℂ)
  rw [add_sub_cancel_left, smul_smul, ← Complex.ofReal_mul, e, Complex.ofReal_one, one_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h3
  refine QE_mono h3 (le_refl _) (le_of_eq ?_)
  rw [show 2 * ν * m * (1 / (2 * ν)) = m * (2 * ν * (1 / (2 * ν))) by ring, e]; ring

/-- **Conjugation with `e^{tV}`.** -/
theorem QE_At {θ t : ℝ} (hθ : 0 ≤ θ) (ht : 0 ≤ t) (h2 : θ + 2 * ν * t ≤ Θ) {F : Mat (Λ ×ₗ A)} {c : ℝ} (hc : 0 ≤ c) (h : QE (θ + 2 * ν * t) F c) :
    QE θ (At (∑ i, y i) t F) (c * Real.exp (2 * ν * m * t)) := by
  rcases ht.eq_or_lt with h' | ht
  · have e : At (∑ i, y i) 0 F = F := by unfold At; rw [neg_zero, ee_zero, one_mul, mul_one]
    rw [← h', e]; rw [← h'] at h
    exact QE_mono h (by linarith) (by rw [mul_zero, Real.exp_zero, mul_one])
  refine (QE_closed hθ _).mem_of_tendsto (euler_conj (∑ i, y i) F t ht) (Eventually.of_forall fun N => ?_)
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set ε := t / ((N : ℝ) + 1) with hε
  have hε0 : 0 < ε := div_pos ht hN
  have hεN : ((N : ℝ) + 1) * ε = t := dl_mul ht N
  have key : ∀ k : ℕ, k ≤ N + 1 → QE (θ + 2 * ν * (((N : ℝ) + 1 - k) * ε)) ((fun G : Mat (Λ ×ₗ A) => G + (ε : ℂ) • ad (∑ i, y i) G)^[k] F) (c * (1 + 2 * ν * m * ε) ^ k) := fun k => by
    induction k with
    | zero => intro _; rw [Nat.cast_zero, sub_zero, hεN, pow_zero, mul_one]; exact h
    | succ k ih =>
      intro hk
      have hk' : (k : ℝ) + 1 ≤ N + 1 := by exact_mod_cast hk
      rw [Function.iterate_succ_apply', pow_succ, ← mul_assoc c]
      have h3 : 0 ≤ ((N : ℝ) + 1 - ((k + 1 : ℕ) : ℝ)) * ε := mul_nonneg (by push_cast; linarith) hε0.le
      have h3' : 0 ≤ 2 * ν * (((N : ℝ) + 1 - ((k + 1 : ℕ) : ℝ)) * ε) := mul_nonneg (by linarith) h3
      refine QE_euler hy hν0 hm0 hm hν (add_nonneg hθ h3') ?_ hε0.le ?_
      · refine le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ?_ (by linarith))) h2
        calc ((N : ℝ) + 1 - ((k + 1 : ℕ) : ℝ)) * ε ≤ ((N : ℝ) + 1) * ε := mul_le_mul_of_nonneg_right (by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hε0.le
          _ = t := hεN
      · have h4 := ih (by omega)
        have e : θ + 2 * ν * (((N : ℝ) + 1 - ((k + 1 : ℕ) : ℝ)) * ε) + 2 * ν * ε = θ + 2 * ν * (((N : ℝ) + 1 - k) * ε) := by push_cast; ring
        rw [e]; exact h4
  have h5 := key (N + 1) (le_refl _)
  refine QE_mono h5 (by push_cast; linarith [show 2 * ν * (((N : ℝ) + 1 - ((N : ℝ) + 1)) * ε) = 0 by ring]) (mul_le_mul_of_nonneg_left ?_ hc)
  calc (1 + 2 * ν * m * ε) ^ (N + 1) ≤ Real.exp (2 * ν * m * ε) ^ (N + 1) := pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; rw [← hεN]; ring
end size
end EF
