import KagomeGap.Local

/-! A gap does not feel the other spins: a small system `K`, put into a large one `I` by an injective map `φ`.
`slice ρ ψ` = the part of `ψ` with the other spins in the configuration `ρ`; `glue` = its adjoint. -/

namespace KagomeGap
open scoped InnerProductSpace

theorem intertwine {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {T : E →L[ℂ] F} {T' : F →L[ℂ] E} (adj : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T' y⟫_ℂ) (K₁ : Submodule ℂ E) (K₂ : Submodule ℂ F)
    [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection] (h : ∀ x ∈ K₁, T x ∈ K₂) (h' : ∀ y ∈ K₂, T' y ∈ K₁) (x : E) :
    K₂.starProjection (T x) = T (K₁.starProjection x) := by
  have p1 := proj_star K₁
  have p2 := proj_star K₂
  have h1 : ∀ x, K₂.starProjection (T (K₁.starProjection x)) = T (K₁.starProjection x) := fun x =>
    Submodule.starProjection_eq_self_iff.2 (h _ (K₁.starProjection_apply_mem x))
  have h2 : ∀ y, K₁.starProjection (T' (K₂.starProjection y)) = T' (K₂.starProjection y) := fun y =>
    Submodule.starProjection_eq_self_iff.2 (h' _ (K₂.starProjection_apply_mem y))
  rw [← h1 x]
  refine ext_inner_right ℂ fun y => ?_
  rw [p2.symm, adj, ← h2 y, ← p1.symm x, ← adj, ← p2.symm]

/-- **every finite system has a gap** -/
theorem Sys.exists_gap {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (y : Sys E T)
    (s : Finset T) : ∃ g, 0 < g ∧ y.Gap g s := by
  have cont : Continuous (y.en s) := by unfold Sys.en; fun_prop
  have shape : ∀ x, ‖x‖ ^ 2 - ‖y.Pr s x‖ ^ 2 = ‖x - y.Pr s x‖ ^ 2 := fun x => by
    have : ‖x‖ ^ 2 = ‖x - y.Pr s x‖ ^ 2 + ‖y.Pr s x‖ ^ 2 := split_norm proj_one (y.pr_proj s) (fun _ => rfl) x
    linarith
  have enz : ∀ x, y.en s (x - y.Pr s x) = y.en s x := fun x => by
    refine Finset.sum_congr rfl fun t ht => ?_
    have : y.P t (y.Pr s x) = 0 := (Submodule.starProjection_apply_mem (y.ker s) x) t ht
    rw [map_sub, this, sub_zero]
  have perp : ∀ x, x - y.Pr s x ∈ (y.ker s)ᗮ := fun x => Submodule.sub_starProjection_mem_orthogonal x
  have cpt : IsCompact (((y.ker s)ᗮ : Set E) ∩ Metric.sphere 0 1) := by
    haveI := FiniteDimensional.proper ℂ E
    exact (isCompact_sphere (0 : E) 1).inter_left (Submodule.isClosed_orthogonal _)
  have scale : ∀ (r : ℝ) x, y.en s ((r : ℂ) • x) = r ^ 2 * y.en s x := fun r x => by
    unfold Sys.en
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rcases Set.eq_empty_or_nonempty (((y.ker s)ᗮ : Set E) ∩ Metric.sphere 0 1) with e | ne
  · refine ⟨1, one_pos, fun x => ?_⟩
    have z : x - y.Pr s x = 0 := by
      by_contra hz
      have hn : ‖x - y.Pr s x‖ ≠ 0 := norm_ne_zero_iff.2 hz
      refine (Set.eq_empty_iff_forall_notMem.1 e) (((‖x - y.Pr s x‖⁻¹ : ℝ) : ℂ) • (x - y.Pr s x))
        ⟨Submodule.smul_mem _ _ (perp x), ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn]
    rw [shape, z]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact Finset.sum_nonneg fun _ _ => by positivity
  · obtain ⟨o, ⟨ho, hs⟩, hmin⟩ := cpt.exists_isMinOn ne cont.continuousOn
    have o1 : ‖o‖ = 1 := mem_sphere_zero_iff_norm.1 hs
    have nn : ∀ x, 0 ≤ y.en s x := fun x => Finset.sum_nonneg fun _ _ => by positivity
    have pos : 0 < y.en s o := by
      refine lt_of_le_of_ne (nn o) fun h0 => ?_
      have ok : o ∈ y.ker s := fun t ht => by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h0.symm t ht
        simpa using this
      have : ⟪o, o⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).1 ho o ok
      rw [inner_self_eq_zero] at this
      rw [this, norm_zero] at o1; exact zero_ne_one o1
    refine ⟨_, pos, fun x => ?_⟩
    rw [shape, ← enz x]
    by_cases hz : x - y.Pr s x = 0
    · rw [hz]; simpa using nn 0
    have hn : ‖x - y.Pr s x‖ ≠ 0 := norm_ne_zero_iff.2 hz
    have m := hmin (a := ((‖x - y.Pr s x‖⁻¹ : ℝ) : ℂ) • (x - y.Pr s x)) ⟨Submodule.smul_mem _ _ (perp x), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn]⟩
    have m : y.en s o ≤ _ := m
    rw [scale] at m
    calc y.en s o * ‖x - y.Pr s x‖ ^ 2 ≤ (‖x - y.Pr s x‖⁻¹ ^ 2 * y.en s (x - y.Pr s x)) * ‖x - y.Pr s x‖ ^ 2 := by gcongr
      _ = _ := by field_simp

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] (φ : K → I)

noncomputable def slice (ρ : I → Fin 2) : Spins I →L[ℂ] Spins K := LinearMap.toContinuousLinearMap
  { toFun := fun ψ => WithLp.toLp 2 fun σ => ψ (Function.extend φ σ ρ), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

open Classical in
noncomputable def glue (ρ : I → Fin 2) : Spins K →L[ℂ] Spins I := LinearMap.toContinuousLinearMap
  { toFun := fun χ => WithLp.toLp 2 fun σ => if ∀ i, i ∉ Set.range φ → σ i = ρ i then χ (σ ∘ φ) else 0
    map_add' := fun x y => by
      ext σ
      change (if _ then (x + y) _ else 0) = (if _ then x _ else 0) + (if _ then y _ else 0)
      split_ifs
      · rfl
      · rw [add_zero]
    map_smul' := fun c x => by
      ext σ
      change (if _ then (c • x) _ else 0) = c • (if _ then x _ else 0)
      split_ifs
      · rfl
      · rw [smul_zero] }

theorem slice_apply (ρ : I → Fin 2) (ψ : Spins I) (σ : K → Fin 2) : slice φ ρ ψ σ = ψ (Function.extend φ σ ρ) := rfl

open Classical in
theorem glue_apply (ρ : I → Fin 2) (χ : Spins K) (σ : I → Fin 2) :
    glue φ ρ χ σ = if ∀ i, i ∉ Set.range φ → σ i = ρ i then χ (σ ∘ φ) else 0 := rfl

variable {φ} (hφ : Function.Injective φ)
include hφ

theorem ext_comp (σ : K → Fin 2) (ρ : I → Fin 2) : Function.extend φ σ ρ ∘ φ = σ := funext fun k => hφ.extend_apply σ ρ k

omit [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] in
theorem comp_ext (σ ρ : I → Fin 2) (h : ∀ i, i ∉ Set.range φ → σ i = ρ i) : Function.extend φ (σ ∘ φ) ρ = σ := by
  funext i
  by_cases hi : i ∈ Set.range φ
  · obtain ⟨k, rfl⟩ := hi; exact hφ.extend_apply _ _ k
  · rw [Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => hi ⟨k, hk⟩, h i hi]

theorem slice_adj (ρ : I → Fin 2) (x : Spins I) (y : Spins K) : ⟪slice φ ρ x, y⟫_ℂ = ⟪x, glue φ ρ y⟫_ℂ := by
  classical
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have r : ∀ σ : I → Fin 2, ⟪x σ, glue φ ρ y σ⟫_ℂ = if ∀ i, i ∉ Set.range φ → σ i = ρ i then ⟪x σ, y (σ ∘ φ)⟫_ℂ else 0 := by
    intro σ; rw [glue_apply]; split_ifs
    · rfl
    · exact inner_zero_right _
  rw [Finset.sum_congr rfl fun σ _ => r σ, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun σ => Function.extend φ σ ρ) (fun σ => σ ∘ φ) ?_ ?_ ?_ ?_ ?_
  · intro σ _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi => Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => hi ⟨k, hk⟩⟩
  · intro σ _; exact Finset.mem_univ _
  · intro σ _; exact ext_comp hφ σ ρ
  · intro σ h; exact comp_ext hφ σ ρ (Finset.mem_filter.1 h).2
  · intro σ _; simp only [ext_comp hφ]; rfl

theorem glue_adj (ρ : I → Fin 2) (y : Spins K) (x : Spins I) : ⟪glue φ ρ y, x⟫_ℂ = ⟪y, slice φ ρ x⟫_ℂ := by
  rw [← inner_conj_symm, ← slice_adj hφ, inner_conj_symm]

/-- all slices together have the norm of the vector, up to a fixed factor -/
theorem slice_norm (ψ : Spins I) : ∑ ρ : I → Fin 2, ‖slice φ ρ ψ‖ ^ 2 = Fintype.card (K → Fin 2) * ‖ψ‖ ^ 2 := by
  have e : ∀ ρ : I → Fin 2, ‖slice φ ρ ψ‖ ^ 2 = ∑ σ : K → Fin 2, ‖ψ (Function.extend φ σ ρ)‖ ^ 2 := fun ρ => by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  simp_rw [e]
  rw [EuclideanSpace.norm_sq_eq, ← Fintype.sum_prod_type', ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
    ← Fintype.sum_prod_type' (f := fun (_ : K → Fin 2) (σ : I → Fin 2) => ‖ψ σ‖ ^ 2)]
  have back : ∀ (σ : K → Fin 2) (ρ : I → Fin 2), Function.extend φ (ρ ∘ φ) (Function.extend φ σ ρ) = ρ := fun σ ρ => by
    funext i
    by_cases hi : i ∈ Set.range φ
    · obtain ⟨k, rfl⟩ := hi; exact hφ.extend_apply _ _ k
    · have n : ¬∃ k, φ k = i := fun ⟨k, hk⟩ => hi ⟨k, hk⟩
      rw [Function.extend_apply' _ _ _ n, Function.extend_apply' _ _ _ n]
  refine Finset.sum_nbij' (fun p => (p.1 ∘ φ, Function.extend φ p.2 p.1)) (fun p => (Function.extend φ p.1 p.2, p.2 ∘ φ))
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) ?_ ?_ fun _ _ => rfl
  · rintro ⟨ρ, σ⟩ _; exact Prod.ext (back σ ρ) (ext_comp hφ σ ρ)
  · rintro ⟨σ, ρ⟩ _; exact Prod.ext (ext_comp hφ σ ρ) (back σ ρ)

/-- the vectors on `S` in the small system and on its image in the large one -/
theorem slice_loc {S : Finset K} {𝒱 : Set ((K → Fin 2) → ℂ)} {𝒲 : Set ((I → Fin 2) → ℂ)}
    (h : ∀ w ∈ 𝒲, ∃ v ∈ 𝒱, ∀ σ, w σ = v (σ ∘ φ)) (ρ : I → Fin 2) :
    ∀ x ∈ loc (S.image φ) 𝒲, slice φ ρ x ∈ loc S 𝒱 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨w, hw, τ, rfl⟩ := hx
    obtain ⟨v, hv, e⟩ := h w hw
    have inS : ∀ {k}, φ k ∈ S.image φ → k ∈ S := fun {k} hk => by
      obtain ⟨k', hk', q⟩ := Finset.mem_image.1 hk; exact hφ q ▸ hk'
    by_cases hr : ∀ i, i ∉ Set.range φ → ρ i = τ i
    · have q : slice φ ρ (gen (S.image φ) w τ) = gen S v (τ ∘ φ) := by
        ext σ
        rw [slice_apply, gen_apply, gen_apply, e, ext_comp hφ]
        refine if_congr ⟨fun H k hk => ?_, fun H i hi => ?_⟩ rfl rfl
        · have := H (φ k) fun hk' => hk (inS hk')
          rwa [hφ.extend_apply] at this
        · by_cases hi' : i ∈ Set.range φ
          · obtain ⟨k, rfl⟩ := hi'
            rw [hφ.extend_apply]; exact H k fun hk => hi (Finset.mem_image_of_mem _ hk)
          · rw [Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => hi' ⟨k, hk⟩, hr i hi']
      rw [q]; exact Submodule.subset_span ⟨v, hv, _, rfl⟩
    · have q : slice φ ρ (gen (S.image φ) w τ) = 0 := by
        ext σ
        rw [slice_apply, gen_apply, if_neg]
        · rfl
        · intro H
          refine hr fun i hi => ?_
          have := H i fun hi' => hi (by obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hi'; exact ⟨k, hk⟩)
          rwa [Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => hi ⟨k, hk⟩] at this
      rw [q]; exact Submodule.zero_mem _

theorem glue_loc {S : Finset K} {𝒱 : Set ((K → Fin 2) → ℂ)} {𝒲 : Set ((I → Fin 2) → ℂ)}
    (h : ∀ v ∈ 𝒱, ∃ w ∈ 𝒲, ∀ σ, w σ = v (σ ∘ φ)) (ρ : I → Fin 2) :
    ∀ x ∈ loc S 𝒱, glue φ ρ x ∈ loc (S.image φ) 𝒲 := by
  classical
  intro x hx
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨v, hv, τ, rfl⟩ := hx
    obtain ⟨w, hw, e⟩ := h v hv
    have q : glue φ ρ (gen S v τ) = gen (S.image φ) w (Function.extend φ τ ρ) := by
      ext σ
      rw [glue_apply, gen_apply, gen_apply, e, ← ite_and]
      refine if_congr ⟨fun H i hi => ?_, fun H => ⟨fun i hi => ?_, fun k hk => ?_⟩⟩ rfl rfl
      · by_cases hi' : i ∈ Set.range φ
        · obtain ⟨k, rfl⟩ := hi'
          rw [hφ.extend_apply]; exact H.2 k fun hk => hi (Finset.mem_image_of_mem _ hk)
        · rw [Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => hi' ⟨k, hk⟩, H.1 i hi']
      · have := H i fun hi' => hi (by obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hi'; exact ⟨k, hk⟩)
        rwa [Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => hi ⟨k, hk⟩] at this
      · have := H (φ k) fun hk' => hk (by obtain ⟨k', hk', q⟩ := Finset.mem_image.1 hk'; exact hφ q ▸ hk')
        rwa [hφ.extend_apply] at this
    rw [q]; exact Submodule.subset_span ⟨w, hw, _, rfl⟩

/-- **A gap does not feel the other spins.** The terms `s` of the large system are the images (`j`) of the terms of the small one. -/
theorem gap_slice {T T' : Type*} (y : Sys (Spins I) T) (y' : Sys (Spins K) T') {s : Finset T} {s' : Finset T'} (j : T' → T)
    (js : ∀ t, t ∈ s ↔ ∃ t' ∈ s', j t' = t) (ji : Set.InjOn j s')
    (tw : ∀ t' ∈ s', ∀ ρ ψ, y'.P t' (slice φ ρ ψ) = slice φ ρ (y.P (j t') ψ))
    (tw' : ∀ t' ∈ s', ∀ ρ χ, y.P (j t') (glue φ ρ χ) = glue φ ρ (y'.P t' χ)) {g : ℝ} (h : y'.Gap g s') : y.Gap g s := by
  classical
  intro ψ
  have im : s = s'.image j := by ext t; rw [js, Finset.mem_image]
  have pr : ∀ ρ, y'.Pr s' (slice φ ρ ψ) = slice φ ρ (y.Pr s ψ) := fun ρ => by
    refine intertwine (slice_adj hφ ρ) (y.ker s) (y'.ker s') (fun x hx t' ht' => ?_) (fun x hx t ht => ?_) ψ
    · rw [tw t' ht', hx (j t') ((js _).2 ⟨t', ht', rfl⟩), map_zero]
    · obtain ⟨t', ht', rfl⟩ := (js t).1 ht
      rw [tw' t' ht', hx t' ht', map_zero]
  have en : ∑ ρ : I → Fin 2, y'.en s' (slice φ ρ ψ) = Fintype.card (K → Fin 2) * y.en s ψ := by
    unfold Sys.en
    rw [Finset.sum_comm, im, Finset.sum_image ji, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' ht' => ?_
    rw [← slice_norm hφ]
    exact Finset.sum_congr rfl fun ρ _ => by rw [tw t' ht']
  have sum := Finset.sum_le_sum fun ρ (_ : ρ ∈ (Finset.univ : Finset (I → Fin 2))) => h (slice φ ρ ψ)
  rw [en, ← Finset.mul_sum, Finset.sum_sub_distrib, slice_norm hφ] at sum
  simp_rw [pr] at sum
  rw [slice_norm hφ] at sum
  have M : (0 : ℝ) < Fintype.card (K → Fin 2) := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ M
  linarith
end KagomeGap
