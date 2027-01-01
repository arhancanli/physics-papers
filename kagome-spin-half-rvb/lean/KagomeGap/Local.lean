import KagomeGap.Step
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Projections that act on different spins commute. `loc S 𝒱` = (span of the vectors `𝒱` on the spins of `S`) ⊗ (all other spins). -/

namespace KagomeGap
open scoped InnerProductSpace

theorem commutes' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {A A' : E →L[ℂ] E}
    (adj : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A' y⟫_ℂ) (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (h : ∀ x ∈ K, A x ∈ K) (h' : ∀ x ∈ K, A' x ∈ K) (x : E) :
    K.starProjection (A x) = A (K.starProjection x) := by
  have hK := proj_star K
  have h1 : ∀ x, K.starProjection (A (K.starProjection x)) = A (K.starProjection x) := fun x =>
    Submodule.starProjection_eq_self_iff.2 (h _ (K.starProjection_apply_mem x))
  have h2 : ∀ x, K.starProjection (A' (K.starProjection x)) = A' (K.starProjection x) := fun x =>
    Submodule.starProjection_eq_self_iff.2 (h' _ (K.starProjection_apply_mem x))
  rw [← h1 x]
  refine ext_inner_right ℂ fun y => ?_
  rw [hK.symm, adj, ← h2 y, ← hK.symm x, ← adj, ← hK.symm]

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- spins 1/2 on the finite set `I` -/
abbrev Spins (I : Type*) [Fintype I] := EuclideanSpace ℂ (I → Fin 2)

/-- `v` on the spins of `S`, the configuration `τ` on the others -/
noncomputable def gen (S : Finset I) (v : (I → Fin 2) → ℂ) (τ : I → Fin 2) : Spins I :=
  WithLp.toLp 2 fun σ => if ∀ i, i ∉ S → σ i = τ i then v σ else 0

theorem gen_apply (S : Finset I) (v : (I → Fin 2) → ℂ) (τ σ : I → Fin 2) :
    gen S v τ σ = if ∀ i, i ∉ S → σ i = τ i then v σ else 0 := rfl

/-- `v` depends only on the spins of `S` -/
def On (S : Finset I) (v : (I → Fin 2) → ℂ) : Prop := ∀ σ σ', (∀ i ∈ S, σ i = σ' i) → v σ = v σ'

noncomputable def loc (S : Finset I) (𝒱 : Set ((I → Fin 2) → ℂ)) : Submodule ℂ (Spins I) :=
  Submodule.span ℂ {x | ∃ v ∈ 𝒱, ∃ τ, x = gen S v τ}

/-- the matrix unit `|α><β|` on the spins of `S` -/
noncomputable def unit (S : Finset I) (α β : I → Fin 2) : Spins I →L[ℂ] Spins I :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ => WithLp.toLp 2 fun σ => if ∀ i ∈ S, σ i = α i then ψ (S.piecewise β σ) else 0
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

theorem unit_apply (S : Finset I) (α β : I → Fin 2) (ψ : Spins I) (σ : I → Fin 2) :
    unit S α β ψ σ = if ∀ i ∈ S, σ i = α i then ψ (S.piecewise β σ) else 0 := rfl

theorem unit_adj (S : Finset I) (α β : I → Fin 2) (x y : Spins I) :
    ⟪unit S α β x, y⟫_ℂ = ⟪x, unit S β α y⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have l : ∀ σ : I → Fin 2, ⟪unit S α β x σ, y σ⟫_ℂ = if ∀ i ∈ S, σ i = α i then ⟪x (S.piecewise β σ), y σ⟫_ℂ else 0 := by
    intro σ; rw [unit_apply]; split_ifs
    · rfl
    · exact inner_zero_left _
  have r : ∀ σ : I → Fin 2, ⟪x σ, unit S β α y σ⟫_ℂ = if ∀ i ∈ S, σ i = β i then ⟪x σ, y (S.piecewise α σ)⟫_ℂ else 0 := by
    intro σ; rw [unit_apply]; split_ifs
    · rfl
    · exact inner_zero_right _
  rw [Finset.sum_congr rfl fun σ _ => l σ, Finset.sum_congr rfl fun σ _ => r σ, ← Finset.sum_filter, ← Finset.sum_filter]
  have back : ∀ (a b σ : I → Fin 2), (∀ i ∈ S, σ i = a i) → S.piecewise a (S.piecewise b σ) = σ := by
    intro a b σ h; funext i
    by_cases hi : i ∈ S
    · rw [Finset.piecewise_eq_of_mem _ _ _ hi, h i hi]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hi, Finset.piecewise_eq_of_notMem _ _ _ hi]
  refine Finset.sum_nbij' (fun σ => S.piecewise β σ) (fun σ => S.piecewise α σ) ?_ ?_ ?_ ?_ ?_
  · intro σ _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi => Finset.piecewise_eq_of_mem _ _ _ hi⟩
  · intro σ _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi => Finset.piecewise_eq_of_mem _ _ _ hi⟩
  · intro σ h; exact back _ _ _ (Finset.mem_filter.1 h).2
  · intro σ h; exact back _ _ _ (Finset.mem_filter.1 h).2
  · intro σ h; simp only [back _ _ _ (Finset.mem_filter.1 h).2]

/-- operators on other spins leave `loc S 𝒱` invariant -/
theorem loc_unit {S S' : Finset I} (d : Disjoint S S') {𝒱 : Set ((I → Fin 2) → ℂ)} (h𝒱 : ∀ v ∈ 𝒱, On S v)
    (α β : I → Fin 2) : ∀ x ∈ loc S 𝒱, unit S' α β x ∈ loc S 𝒱 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨v, hv, τ, rfl⟩ := hx
    have off : ∀ i ∈ S', i ∉ S := fun i hi hS => Finset.disjoint_left.1 d hS hi
    have ev : ∀ σ : I → Fin 2, v (S'.piecewise β σ) = v σ := fun σ =>
      h𝒱 v hv _ _ fun i hi => Finset.piecewise_eq_of_notMem _ _ _ (Finset.disjoint_left.1 d hi)
    by_cases hb : ∀ i ∈ S', β i = τ i
    · have e : unit S' α β (gen S v τ) = gen S v (S'.piecewise α τ) := by
        ext σ
        rw [unit_apply, gen_apply, gen_apply, ev, ← ite_and]
        refine if_congr ⟨fun h i hi => ?_, fun h => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩ rfl rfl
        · by_cases h' : i ∈ S'
          · rw [Finset.piecewise_eq_of_mem _ _ _ h', h.1 i h']
          · have := h.2 i hi
            rwa [Finset.piecewise_eq_of_notMem _ _ _ h'] at this ⊢
        · have := h i (off i hi)
          rwa [Finset.piecewise_eq_of_mem _ _ _ hi] at this
        · by_cases h' : i ∈ S'
          · rw [Finset.piecewise_eq_of_mem _ _ _ h', hb i h']
          · have := h i hi
            rwa [Finset.piecewise_eq_of_notMem _ _ _ h'] at this ⊢
      rw [e]; exact Submodule.subset_span ⟨v, hv, _, rfl⟩
    · have e : unit S' α β (gen S v τ) = 0 := by
        ext σ
        rw [unit_apply, gen_apply, ← ite_and, if_neg]
        · rfl
        · rintro ⟨-, h⟩
          refine hb fun i hi => ?_
          have := h i (off i hi)
          rwa [Finset.piecewise_eq_of_mem _ _ _ hi] at this
      rw [e]; exact Submodule.zero_mem _

theorem sum_at {κ : Type*} (s : Finset κ) (f : κ → Spins I) (σ : I → Fin 2) : (∑ k ∈ s, f k) σ = ∑ k ∈ s, f k σ :=
  map_sum (EuclideanSpace.proj σ : Spins I →L[ℂ] ℂ) f s

theorem smul_at (c : ℂ) (x : Spins I) (σ : I → Fin 2) : (c • x) σ = c * x σ := rfl

/-- what commutes with all operators on the spins of `S` leaves `loc S 𝒱` invariant -/
theorem loc_of_commutes {S : Finset I} {𝒱 : Set ((I → Fin 2) → ℂ)} (h𝒱 : ∀ v ∈ 𝒱, On S v) (A : Spins I →L[ℂ] Spins I)
    (hA : ∀ α β x, A (unit S α β x) = unit S α β (A x)) : ∀ x ∈ loc S 𝒱, A x ∈ loc S 𝒱 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨v, hv, τ, rfl⟩ := hx
    set δ : Spins I := EuclideanSpace.single τ 1 with hδ
    have dl : ∀ σ : I → Fin 2, δ σ = if σ = τ then 1 else 0 := fun σ => by rw [hδ]; simp [Pi.single_apply]
    have e1 : gen S v τ = ∑ α : I → Fin 2, (if ∀ i, i ∉ S → α i = τ i then v α else 0) • unit S α τ δ := by
      ext σ
      rw [sum_at, Finset.sum_eq_single σ]
      · rw [gen_apply, smul_at, unit_apply, if_pos fun _ _ => rfl, dl]
        by_cases h : ∀ i, i ∉ S → σ i = τ i
        · have : S.piecewise τ σ = τ := by
            funext i; by_cases hi : i ∈ S
            · exact Finset.piecewise_eq_of_mem _ _ _ hi
            · rw [Finset.piecewise_eq_of_notMem _ _ _ hi, h i hi]
          rw [if_pos h, if_pos this]; simp
        · rw [if_neg h, zero_mul]
      · intro α _ hα
        rw [smul_at, unit_apply, dl]
        by_cases h1 : ∀ i, i ∉ S → α i = τ i
        · by_cases h2 : ∀ i ∈ S, σ i = α i
          · rw [if_pos h2, if_neg (c := S.piecewise τ σ = τ), mul_zero]
            intro h3
            refine hα (funext fun i => ?_)
            by_cases hi : i ∈ S
            · exact (h2 i hi).symm
            · have := congrFun h3 i
              rw [Finset.piecewise_eq_of_notMem _ _ _ hi] at this
              rw [h1 i hi, this]
          · rw [if_neg h2, mul_zero]
        · rw [if_neg h1, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have e2 : A (gen S v τ) = ∑ ρ : I → Fin 2, (if ∀ i ∈ S, ρ i = τ i then A δ ρ else 0) • gen S v ρ := by
      rw [e1, map_sum]
      ext σ
      rw [sum_at, sum_at, Finset.sum_eq_single (S.piecewise σ τ), Finset.sum_eq_single (S.piecewise τ σ)]
      · rw [map_smul, hA]
        rw [smul_at, smul_at, unit_apply, gen_apply, if_pos fun i hi => Finset.piecewise_eq_of_notMem _ _ _ hi,
          if_pos fun i hi => (Finset.piecewise_eq_of_mem _ _ _ hi).symm,
          if_pos fun i hi => Finset.piecewise_eq_of_mem _ _ _ hi,
          if_pos fun i hi => (Finset.piecewise_eq_of_notMem _ _ _ hi).symm,
          h𝒱 v hv _ σ fun i hi => Finset.piecewise_eq_of_mem _ _ _ hi, mul_comm]
      · intro ρ _ hρ
        rw [smul_at, gen_apply]
        by_cases h1 : ∀ i ∈ S, ρ i = τ i
        · rw [if_neg (c := ∀ i, i ∉ S → σ i = ρ i), mul_zero]
          intro h2
          refine hρ (funext fun i => ?_)
          by_cases hi : i ∈ S
          · rw [Finset.piecewise_eq_of_mem _ _ _ hi, h1 i hi]
          · rw [Finset.piecewise_eq_of_notMem _ _ _ hi, h2 i hi]
        · rw [if_neg h1, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro α _ hα
        rw [map_smul, hA, smul_at, unit_apply]
        by_cases h1 : ∀ i, i ∉ S → α i = τ i
        · rw [if_neg (c := ∀ i ∈ S, σ i = α i), mul_zero]
          intro h2
          refine hα (funext fun i => ?_)
          by_cases hi : i ∈ S
          · rw [Finset.piecewise_eq_of_mem _ _ _ hi, h2 i hi]
          · rw [Finset.piecewise_eq_of_notMem _ _ _ hi, h1 i hi]
        · rw [if_neg h1, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [e2]
    exact Submodule.sum_mem _ fun ρ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, hv, ρ, rfl⟩)

/-- **Locality**: projections onto spaces that belong to disjoint sets of spins commute. -/
theorem loc_comm {S S' : Finset I} (d : Disjoint S S') {𝒱 𝒱' : Set ((I → Fin 2) → ℂ)} (h : ∀ v ∈ 𝒱, On S v)
    (h' : ∀ v ∈ 𝒱', On S' v) (x : Spins I) :
    (loc S 𝒱).starProjection ((loc S' 𝒱').starProjection x) = (loc S' 𝒱').starProjection ((loc S 𝒱).starProjection x) := by
  refine (commutes (proj_star (loc S 𝒱)) (loc S' 𝒱') (loc_of_commutes h' _ fun α β x => ?_) x).symm
  exact commutes' (unit_adj S' α β) (loc S 𝒱) (loc_unit d h α β) (loc_unit d h β α) x
end KagomeGap
