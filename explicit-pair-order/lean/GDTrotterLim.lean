import GDTrotterOrd
import GDTrotterCube

/-!
# Continuous time, part 4: the limit of the sums with four letters
-/

open Filter Topology MeasureTheory Finset

noncomputable section

namespace GD

/-! ## The limit -/

section Lim
variable {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
variable {I : Type} [Fintype I] [LinearOrder I]
variable {f : I → ℝ → 𝔸} {X : I → 𝔸} (hf : ∀ i, Curve (f i) (X i)) {β : ℝ} (hβ : 0 < β)

omit [NormOneClass 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
theorem letters_sum (X : I → 𝔸) : ((letters I).map X).sum = ∑ i, X i := by
  rw [← List.sum_toFinset X letters_nodup, letters_toFinset]

include hβ in
theorem dt_pos (N : ℕ) : 0 < β / ((N : ℝ) + 1) := by positivity

theorem dt_tendsto (β : ℝ) : Tendsto (fun N : ℕ => β / ((N : ℝ) + 1)) atTop (𝓝 0) := by
  have := tendsto_inv_succ.const_mul β
  rw [mul_zero] at this
  exact this.congr fun N => by rw [mul_one_div]

include hf hβ in
theorem slice_pow {a : ℕ → ℕ} {s : ℝ} (ha : Tendsto (fun N : ℕ => (a N : ℝ) * (β / ((N : ℝ) + 1))) atTop (𝓝 s)) :
    Tendsto (fun N : ℕ => slice f (β / ((N : ℝ) + 1)) (fun _ => 1) ^ a N) atTop (𝓝 (NormedSpace.exp (s • ∑ i, X i))) := by
  have h := Curve.list (letters I) f X hf
  rw [letters_sum] at h
  have h2 := chernoff (f := fun t => ((letters I).map fun i => f i t).prod) h.1 h.2
    (δ := fun N : ℕ => β / ((N : ℝ) + 1)) (dt_pos hβ) (dt_tendsto β) ha
  refine h2.congr fun N => ?_
  simp [slice]

theorem gap_tendsto {a b : ℕ → ℕ} {x y : ℝ} (ha : Tendsto (fun N : ℕ => (a N : ℝ) * (β / ((N : ℝ) + 1))) atTop (𝓝 x))
    (hb : Tendsto (fun N : ℕ => (b N : ℝ) * (β / ((N : ℝ) + 1))) atTop (𝓝 y)) (hlt : ∀ᶠ N in atTop, a N < b N) :
    Tendsto (fun N : ℕ => ((b N - (a N + 1) : ℕ) : ℝ) * (β / ((N : ℝ) + 1))) atTop (𝓝 (y - x)) := by
  have h := (hb.sub ha).sub (dt_tendsto β)
  rw [sub_zero] at h
  refine h.congr' (hlt.mono fun N hN => ?_)
  show _ = ((b N - (a N + 1) : ℕ) : ℝ) * _
  rw [Nat.cast_sub (show a N + 1 ≤ b N from hN)]; push_cast; ring

include hf hβ in
/-- **Pointwise limit** of the summand of Theorem 4.1 at four different times. -/
theorem disc_limit {tr : 𝔸 → ℝ} (htr : Continuous tr) (i : Fin 4 → I) (O : Fin 4 → 𝔸) {t : Fin 4 → ℝ}
    (ht : ∀ j, t j ∈ Set.Ioc 0 β) (hinj : Function.Injective t) :
    Tendsto (fun N : ℕ => disc tr f N (β / ((N : ℝ) + 1)) (fun j => toLex (cell β N (t j), i j)) O) atTop
      (𝓝 (if t 1 < t 0 ∧ t 3 < t 2 then TO tr (-∑ i, X i) β t O else 0)) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 4), StrictAnti (t ∘ σ) := by
    refine ⟨Tuple.sort (fun j => - t j), ?_⟩
    have h1 : Monotone ((fun j => - t j) ∘ Tuple.sort (fun j => - t j)) := Tuple.monotone_sort _
    have h2 := h1.strictMono_of_injective ((neg_injective.comp hinj).comp (Equiv.injective _))
    intro a b h
    have := h2 h
    simp only [Function.comp, neg_lt_neg_iff] at this ⊢
    exact this
  have hev : ∀ᶠ N in atTop, StrictMono (fun j => cell β N (t (σ j))) := by
    have : ∀ a b, ∀ᶠ N in atTop, a < b → cell β N (t (σ a)) < cell β N (t (σ b)) := by
      intro a b
      by_cases hab : a < b
      · have h0 : β - t (σ a) < β - t (σ b) := by have h3 : t (σ b) < t (σ a) := hσ hab
                                                  linarith
        have h1 := (tendsto_cell hβ (ht (σ a))).eventually_lt (tendsto_cell hβ (ht (σ b))) h0
        filter_upwards [h1] with N h2 _
        have := lt_of_mul_lt_mul_right h2 (dt_pos hβ N).le
        exact Fin.lt_def.2 (by exact_mod_cast this)
      · exact Eventually.of_forall fun N h => absurd h hab
    have h3 := eventually_all.2 fun a => eventually_all.2 (this a)
    exact h3.mono fun N h a b hab => h a b hab
  have hκ : ∀ N, StrictMono (fun j => cell β N (t (σ j))) →
      StrictMono ((fun j => toLex (cell β N (t j), i j)) ∘ σ) := fun N hN x y h =>
    Prod.Lex.toLex_lt_toLex.2 (Or.inl (hN h))
  have hcmp : ∀ N, StrictMono (fun j => cell β N (t (σ j))) →
      ∀ a b, (toLex (cell β N (t a), i a) < toLex (cell β N (t b), i b) ↔ t b < t a) := by
    intro N hN a b
    have h2 := (hκ N hN).lt_iff_lt (a := σ.symm a) (b := σ.symm b)
    have h3 := hσ.lt_iff_gt (a := σ.symm b) (b := σ.symm a)
    simp only [Function.comp, Equiv.apply_symm_apply] at h2 h3
    exact h2.trans h3.symm
  by_cases hc : t 1 < t 0 ∧ t 3 < t 2
  · rw [if_pos hc, TO_eq tr _ β O hσ]
    have q : ∀ j, Tendsto (fun N : ℕ => ((cell β N (t (σ j)) : ℕ) : ℝ) * (β / ((N : ℝ) + 1))) atTop (𝓝 (β - t (σ j))) :=
      fun j => tendsto_cell hβ (ht _)
    have lt : ∀ a b : Fin 4, a < b → ∀ᶠ N in atTop, (cell β N (t (σ a)) : ℕ) < (cell β N (t (σ b)) : ℕ) :=
      fun a b hab => hev.mono fun N h => h hab
    have s : ∀ j, Tendsto (fun N : ℕ => slice f (β / ((N : ℝ) + 1)) fun i' => if i' = i (σ j) then O (σ j) else 1) atTop
        (𝓝 (O (σ j))) := fun j => slice_tendsto hf (dt_tendsto β) _ _
    have qN : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) * (β / ((N : ℝ) + 1))) atTop (𝓝 β) := by
      refine tendsto_const_nhds.congr fun N => ?_
      push_cast; field_simp
    have L := ((((slice_pow hf hβ (q 0)).mul (s 0)).mul
      ((slice_pow hf hβ (gap_tendsto (q 0) (q 1) (lt 0 1 (by decide)))).mul (s 1))).mul
      ((slice_pow hf hβ (gap_tendsto (q 1) (q 2) (lt 1 2 (by decide)))).mul (s 2))).mul
      ((slice_pow hf hβ (gap_tendsto (q 2) (q 3) (lt 2 3 (by decide)))).mul (s 3))
    have L' := L.mul (slice_pow hf hβ (gap_tendsto (q 3) qN (Eventually.of_forall fun N => (cell β N (t (σ 3))).2)))
    have e : ∀ x y : ℝ, (β - x) - (β - y) = y - x := fun x y => by ring
    rw [e, e, e, show β - (β - t (σ 3)) = t (σ 3) by ring] at L'
    have hT : tprod4 (-∑ i, X i) β (t ∘ σ) (O ∘ σ) = NormedSpace.exp ((β - t (σ 0)) • ∑ i, X i) * O (σ 0)
        * (NormedSpace.exp ((t (σ 0) - t (σ 1)) • ∑ i, X i) * O (σ 1))
        * (NormedSpace.exp ((t (σ 1) - t (σ 2)) • ∑ i, X i) * O (σ 2))
        * (NormedSpace.exp ((t (σ 2) - t (σ 3)) • ∑ i, X i) * O (σ 3)) * NormedSpace.exp (t (σ 3) • ∑ i, X i) := by
      unfold tprod4
      simp only [neg_smul_neg, Function.comp]
    rw [hT]
    refine Tendsto.congr' ?_ (((htr.tendsto _).comp L').const_mul _)
    filter_upwards [hev] with N hN
    have h := es_sign (hκ N hN) ((hcmp N hN 0 1).2 hc.1) ((hcmp N hN 2 3).2 hc.2)
    unfold disc
    rw [if_pos ⟨(hcmp N hN 0 1).2 hc.1, (hcmp N hN 2 3).2 hc.2⟩, h,
      dpath_four f N _ (p := fun j => cell β N (t j)) i O (σ := σ) hN]
    rfl
  · rw [if_neg hc]
    refine tendsto_const_nhds.congr' (hev.mono fun N hN => ?_)
    unfold disc
    refine (if_neg ?_).symm
    rintro ⟨h1, h2⟩
    exact hc ⟨(hcmp N hN 0 1).1 h1, (hcmp N hN 2 3).1 h2⟩

include hf hβ in
/-- **Uniform bound** of the summands of Theorem 4.1. -/
theorem disc_bound (tr : 𝔸 →L[ℝ] ℝ) (O : Fin 4 → 𝔸) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ κ : Fin 4 → Fin (N + 1) ×ₗ I, |disc tr f N (β / ((N : ℝ) + 1)) κ O| ≤ C := by
  choose D hD hb using fun i => exists_exp_bound (hf i).1 (hf i).2
  set D' := ∑ i, D i
  have hD' : ∀ i, D i ≤ D' := fun i => single_le_sum (fun j _ => hD j) (mem_univ i)
  have hev : ∀ᶠ N : ℕ in atTop, ∀ i, ‖f i (β / ((N : ℝ) + 1))‖ ≤ Real.exp (D' * (β / ((N : ℝ) + 1))) := by
    refine eventually_all.2 fun i => ((dt_tendsto β).eventually (hb i)).mono fun N h => h.trans (Real.exp_le_exp.2 ?_)
    rw [abs_of_pos (dt_pos hβ N)]
    exact mul_le_mul_of_nonneg_right (hD' i) (dt_pos hβ N).le
  set b : ℝ := 1 + ∑ j, ‖O j‖
  have hs : 0 ≤ ∑ j, ‖O j‖ := sum_nonneg fun j _ => norm_nonneg _
  have hb1 : 1 ≤ b := by simp only [b]; linarith
  have hbj : ∀ j, ‖O j‖ ≤ b := fun j => by
    have := single_le_sum (f := fun j => ‖O j‖) (fun j _ => norm_nonneg _) (mem_univ j)
    simp only [b]; linarith
  have hb0 : 0 ≤ b := by linarith
  refine ⟨‖tr‖ * (b * b * (b * b) * Real.exp (D' * β * Fintype.card I)), by positivity, hev.mono fun N h κ => ?_⟩
  have h1 : ∀ x y : Fin (N + 1) ×ₗ I, (0 : ℝ) ≤ if x = y then b else 1 := fun x y => by split_ifs <;> linarith
  have hw : ∀ (x y z : Fin (N + 1) ×ₗ I) (j k : Fin 4), ‖if x = y then O j else if x = z then O k else 1‖
      ≤ (if x = y then b else 1) * (if x = z then b else 1) := by
    intro x y z j k
    have := hbj j; have := hbj k
    split_ifs
    · nlinarith
    · simpa using hbj j
    · simpa using hbj k
    · simp
  have hins : ∀ x, ‖ins κ O x‖ ≤ ((if x = κ 0 then b else 1) * (if x = κ 1 then b else 1))
      * ((if x = κ 2 then b else 1) * (if x = κ 3 then b else 1)) := fun x =>
    (norm_mul_le _ _).trans (mul_le_mul (hw x _ _ 0 1) (hw x _ _ 2 3) (norm_nonneg _) (mul_nonneg (h1 _ _) (h1 _ _)))
  have hcard : Fintype.card (Fin (N + 1) ×ₗ I) = (N + 1) * Fintype.card I :=
    (Fintype.card_congr (ofLex : _ ≃ Fin (N + 1) × I)).trans (by simp)
  have hpath : ‖dpath f N (β / ((N : ℝ) + 1)) (ins κ O)‖ ≤ b * b * (b * b) * Real.exp (D' * β * Fintype.card I) := by
    unfold dpath
    refine (List.norm_prod_le _).trans ?_
    rw [List.map_map, letters_prod]
    refine (prod_le_prod₀ (g := fun x => ((if x = κ 0 then b else 1) * (if x = κ 1 then b else 1))
      * ((if x = κ 2 then b else 1) * (if x = κ 3 then b else 1)) * Real.exp (D' * (β / ((N : ℝ) + 1))))
      (fun _ _ => norm_nonneg _) fun x _ => (norm_mul_le _ _).trans
        (mul_le_mul (hins x) (h _) (norm_nonneg _)
          (mul_nonneg (mul_nonneg (h1 _ _) (h1 _ _)) (mul_nonneg (h1 _ _) (h1 _ _))))).trans (le_of_eq ?_)
    simp only [prod_mul_distrib, prod_ite_eq', mem_univ, if_true, prod_const, card_univ]
    rw [← Real.exp_nat_mul, hcard]
    congr 2
    push_cast; field_simp
  unfold disc
  split_ifs
  · rw [abs_mul]
    refine (mul_le_mul (abs_es_le _ _ _ _) ((tr.le_opNorm _).trans (mul_le_mul_of_nonneg_left hpath (norm_nonneg _)))
      (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  · rw [abs_zero]; positivity

include hf hβ in
/-- **The sum of Theorem 4.1 over four letters of given types converges** to the integral over the four times. -/
theorem four_letters (tr : 𝔸 →L[ℝ] ℝ) (i : Fin 4 → I) (O : Fin 4 → 𝔸) {W : (Fin 4 → ℝ) → ℝ} {c : ℝ} (hW : ∀ t, |W t| ≤ c)
    (hWc : ∀ᵐ t ∂(volume.restrict (cube β 4)), ContinuousAt W t) :
    Tendsto (fun N : ℕ => ∑ m : Fin 4 → Fin (N + 1), (β / ((N : ℝ) + 1)) ^ 4 *
        (W (fun j => β - ((m j : ℕ) : ℝ) * (β / ((N : ℝ) + 1)))
          * disc tr f N (β / ((N : ℝ) + 1)) (fun j => toLex (m j, i j)) O)) atTop
      (𝓝 (∫ t in cube β 4, if t 1 < t 0 ∧ t 3 < t 2 then W t * TO tr (-∑ i, X i) β t O else 0)) ∧
    Integrable (fun t => if t 1 < t 0 ∧ t 3 < t 2 then W t * TO tr (-∑ i, X i) β t O else 0) (volume.restrict (cube β 4)) := by
  obtain ⟨C, hC0, hC⟩ := disc_bound hf hβ tr O
  let F : ∀ N : ℕ, (Fin 4 → Fin (N + 1)) → ℝ := fun N m => W (fun j => β - ((m j : ℕ) : ℝ) * (β / ((N : ℝ) + 1)))
          * disc tr f N (β / ((N : ℝ) + 1)) (fun j => toLex (m j, i j)) O
  have b1 : ∀ᶠ N in atTop, ∀ m, |F N m| ≤ c * C := hC.mono fun N h m => by
    simp only [F]
    rw [abs_mul]
    exact mul_le_mul (hW _) (h _) (abs_nonneg _) ((abs_nonneg _).trans (hW 0))
  have b2 : ∀ᵐ t ∂(volume.restrict (cube β 4)), Tendsto (fun N => F N fun j => cell β N (t j)) atTop
      (𝓝 (if t 1 < t 0 ∧ t 3 < t 2 then W t * TO tr (-∑ i, X i) β t O else 0)) := by
    filter_upwards [ae_restrict_of_ae (ae_injective 4), hWc, ae_restrict_mem (measurableSet_cube 4)] with t h1 h2 h3
    have h4 : ∀ j, t j ∈ Set.Ioc 0 β := fun j => h3 j (Set.mem_univ j)
    have h5 : Tendsto (fun N : ℕ => fun j => β - ((cell β N (t j) : ℕ) : ℝ) * (β / ((N : ℝ) + 1))) atTop (𝓝 t) := by
      refine tendsto_pi_nhds.2 fun j => ?_
      have := (tendsto_cell hβ (h4 j)).const_sub β
      rwa [show β - (β - t j) = t j by ring] at this
    have h6 := (h2.tendsto.comp h5).mul (disc_limit hf hβ tr.continuous i O h4 h1)
    rw [mul_ite, mul_zero] at h6
    exact h6
  exact ⟨riemann hβ F _ _ b1 b2, riemann_integrable F _ _ b1 b2⟩

end Lim

end GD
