import Handover.Statement

/-! Ladder operators on `ℓ²(X)`: `L x` counts the photons, `u` adds one, `d` takes one away. -/

open scoped InnerProductSpace

noncomputable section

namespace Handover

/-- Square summable functions on `X`. -/
abbrev L2 (X : Type) : Type := lp (fun _ : X => ℂ) 2

variable {X : Type}

lemma sq_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := by
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), Complex.ofReal_pow]; rfl

/-- A function with finite support as an element of `ℓ²(X)`. -/
def ofFin (f : X → ℂ) (h : (Function.support f).Finite) : L2 X :=
  ⟨f, memℓp_gen (summable_of_hasFiniteSupport (h.subset fun x hx => by
    rw [Function.mem_support] at hx ⊢
    intro e; exact hx (by rw [e]; simp)))⟩

@[simp] lemma ofFin_apply (f : X → ℂ) (h : (Function.support f).Finite) (x : X) : ofFin f h x = f x := rfl

/-- The functions with finite support. -/
def finS (X : Type) : Submodule ℂ (L2 X) where
  carrier := {φ | (Function.support (φ : X → ℂ)).Finite}
  zero_mem' := by
    show (Function.support ((0 : L2 X) : X → ℂ)).Finite
    rw [lp.coeFn_zero]; simp
  add_mem' := by
    intro a b ha hb
    refine (Set.Finite.union ha hb).subset ?_
    rw [lp.coeFn_add]; exact Function.support_add _ _
  smul_mem' := by
    intro r a ha
    refine Set.Finite.subset ha ?_
    rw [lp.coeFn_smul]; exact Function.support_const_smul_subset _ _

lemma finS_dense : Dense (finS X : Set (L2 X)) := by
  classical
  intro φ
  refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num) φ) (Filter.Eventually.of_forall fun t => ?_)
  refine Submodule.sum_mem _ fun i _ => ?_
  refine (Set.finite_singleton i).subset fun x hx => ?_
  by_contra hne
  exact hx (lp.single_apply_ne 2 i _ hne)

/-- Counting function with its steps up and down. -/
structure Ladder (X : Type) where
  L : X → ℕ
  u : X → X
  d : X → X
  Lu : ∀ x, L (u x) = L x + 1
  du : ∀ x, d (u x) = x
  ud : ∀ x, 0 < L x → u (d x) = x

namespace Ladder

variable (S T : Ladder X)

lemma inj : Function.Injective S.u := Function.LeftInverse.injective S.du

lemma fin_a {φ : X → ℂ} (h : (Function.support φ).Finite) :
    (Function.support fun x => ((√(S.L x + 1) : ℝ) : ℂ) * φ (S.u x)).Finite :=
  (h.preimage S.inj.injOn).subset fun x hx => by
    intro e; exact hx (by simp only [e, mul_zero])

lemma fin_ad {φ : X → ℂ} (h : (Function.support φ).Finite) :
    (Function.support fun x => ((√(S.L x) : ℝ) : ℂ) * φ (S.d x)).Finite :=
  (h.image S.u).subset fun x hx => by
    have hL : 0 < S.L x := by
      rcases Nat.eq_zero_or_pos (S.L x) with e | e
      · exact absurd (by simp [e]) hx
      · exact e
    exact ⟨S.d x, fun e => hx (by simp only [e, mul_zero]), S.ud x hL⟩

/-- Sums over `x` with `L x > 0` are sums over all `u x`. -/
lemma tsum_u (F : X → ℂ) (h : ∀ x, S.L x = 0 → F x = 0) : ∑' x, F (S.u x) = ∑' x, F x :=
  S.inj.tsum_eq fun x hx => ⟨S.d x, S.ud x (Nat.pos_of_ne_zero fun e => hx (h x e))⟩

lemma sqrt_sq' (r : ℕ) : ((√(r : ℝ) : ℝ) : ℂ) * ((√(r : ℝ) : ℝ) : ℂ) = r := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg r)]; simp

lemma inner_a (φ ψ : finS X) (a b : L2 X) (ha : ∀ x, a x = ((√(S.L x + 1) : ℝ) : ℂ) * (φ : L2 X) (S.u x))
    (hb : ∀ x, b x = ((√(S.L x + 1) : ℝ) : ℂ) * (ψ : L2 X) (S.u x)) :
    ⟪a, b⟫_ℂ = ∑' x, (S.L x : ℂ) * ⟪(φ : L2 X) x, (ψ : L2 X) x⟫_ℂ := by
  rw [lp.inner_eq_tsum]
  refine Eq.trans ?_ (S.tsum_u (fun x => (S.L x : ℂ) * ⟪(φ : L2 X) x, (ψ : L2 X) x⟫_ℂ) fun x h => by simp [h])
  refine tsum_congr fun x => ?_
  have := sqrt_sq' (S.L x + 1)
  push_cast at this
  rw [ha, hb, S.Lu]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  push_cast
  linear_combination ((ψ : L2 X) (S.u x) * starRingEnd ℂ ((φ : L2 X) (S.u x))) * this

/-- The mode that belongs to a ladder. -/
def mode : Mode (L2 X) where
  dom := finS X
  dense := finS_dense
  a :=
    { toFun := fun φ => ofFin _ (S.fin_a φ.2)
      map_add' := fun φ ψ => by
        ext x
        simp only [ofFin_apply, lp.coeFn_add, Pi.add_apply, Submodule.coe_add, mul_add]
      map_smul' := fun r φ => by
        ext x
        simp only [ofFin_apply, lp.coeFn_smul, Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, RingHom.id_apply]
        ring }
  ad :=
    { toFun := fun φ => ofFin _ (S.fin_ad φ.2)
      map_add' := fun φ ψ => by
        ext x
        simp only [ofFin_apply, lp.coeFn_add, Pi.add_apply, Submodule.coe_add, mul_add]
      map_smul' := fun r φ => by
        ext x
        simp only [ofFin_apply, lp.coeFn_smul, Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, RingHom.id_apply]
        ring }
  adjoint := fun φ ψ => by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine Eq.trans ?_ (S.tsum_u (fun x => ⟪(φ : L2 X) x, ((√(S.L x) : ℝ) : ℂ) * (ψ : L2 X) (S.d x)⟫_ℂ)
      fun x h => by simp [h])
    refine tsum_congr fun x => ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ofFin_apply, S.Lu, S.du, RCLike.inner_apply, map_mul,
      Complex.conj_ofReal]
    push_cast; ring
  ccr := fun φ ψ => by
    have e1 := S.inner_a φ ψ (ofFin _ (S.fin_a φ.2)) (ofFin _ (S.fin_a ψ.2)) (fun _ => rfl) fun _ => rfl
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [e1, lp.inner_eq_tsum, lp.inner_eq_tsum, ← Summable.tsum_add]
    · refine (S.tsum_u (fun x => ⟪((√(S.L x) : ℝ) : ℂ) * (φ : L2 X) (S.d x),
        ((√(S.L x) : ℝ) : ℂ) * (ψ : L2 X) (S.d x)⟫_ℂ) fun x h => by simp [h]).symm.trans ?_
      refine tsum_congr fun x => ?_
      have := sqrt_sq' (S.L x + 1)
      push_cast at this
      simp only [ofFin_apply, S.Lu, S.du, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      push_cast
      linear_combination ((ψ : L2 X) x * starRingEnd ℂ ((φ : L2 X) x)) * this
    · exact summable_of_hasFiniteSupport (Set.Finite.subset φ.2 fun x hx e => hx (by simp [e]))
    · exact summable_of_hasFiniteSupport (Set.Finite.subset φ.2 fun x hx e => hx (by simp [e]))

lemma a_apply (φ : finS X) (x : X) :
    (S.mode.a φ : L2 X) x = ((√(S.L x + 1) : ℝ) : ℂ) * (φ : L2 X) (S.u x) := rfl

lemma ad_apply (φ : finS X) (x : X) :
    (S.mode.ad φ : L2 X) x = ((√(S.L x) : ℝ) : ℂ) * (φ : L2 X) (S.d x) := rfl

/-- The mean photon number. -/
lemma norm_a (φ : finS X) : ‖S.mode.a φ‖ ^ 2 = ∑' x, (S.L x : ℝ) * ‖(φ : L2 X) x‖ ^ 2 := by
  have h := S.inner_a φ φ (S.mode.a φ) (S.mode.a φ) (S.a_apply φ) (S.a_apply φ)
  have h' : ((‖S.mode.a φ‖ ^ 2 : ℝ) : ℂ) = ((∑' x, (S.L x : ℝ) * ‖(φ : L2 X) x‖ ^ 2 : ℝ) : ℂ) := by
    refine (sq_inner _).trans (h.trans ?_)
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun x => ?_
    rw [← sq_inner, Complex.ofReal_mul, Complex.ofReal_natCast]
  exact Complex.ofReal_injective h'

/-- Two ladders that do not see each other. -/
lemma commute (h1 : ∀ x, T.L (S.u x) = T.L x) (h2 : ∀ x, S.L (T.u x) = S.L x)
    (h3 : ∀ x, S.u (T.u x) = T.u (S.u x)) (φ ψ : finS X) :
    ⟪S.mode.a φ, T.mode.a ψ⟫_ℂ = ⟪T.mode.ad φ, S.mode.ad ψ⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have inj : Function.Injective fun x => S.u (T.u x) := S.inj.comp T.inj
  refine Eq.trans ?_ (inj.tsum_eq (f := fun z => ⟪((√(T.L z) : ℝ) : ℂ) * (φ : L2 X) (T.d z),
    ((√(S.L z) : ℝ) : ℂ) * (ψ : L2 X) (S.d z)⟫_ℂ) ?_)
  · refine tsum_congr fun x => ?_
    show ⟪((√(S.L x + 1) : ℝ) : ℂ) * (φ : L2 X) (S.u x), ((√(T.L x + 1) : ℝ) : ℂ) * (ψ : L2 X) (T.u x)⟫_ℂ
      = ⟪((√(T.L (S.u (T.u x))) : ℝ) : ℂ) * (φ : L2 X) (T.d (S.u (T.u x))),
        ((√(S.L (S.u (T.u x))) : ℝ) : ℂ) * (ψ : L2 X) (S.d (S.u (T.u x)))⟫_ℂ
    rw [S.Lu, h2, S.du, h1, T.Lu, h3, T.du]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    push_cast; ring
  · intro z hz
    have a1 : 0 < T.L z := Nat.pos_of_ne_zero fun e => hz (by simp [e])
    have a2 : 0 < S.L z := Nat.pos_of_ne_zero fun e => hz (by simp [e])
    have a3 : 0 < T.L (S.d z) := by rw [← h1, S.ud z a2]; exact a1
    exact ⟨T.d (S.d z), by simp only [T.ud _ a3, S.ud z a2]⟩

end Ladder

/-! Coordinate projections -/

section Coord

variable (p : X → Prop) [DecidablePred p]

/-- Multiplication with the indicator function of `p`, as a linear map. -/
def coordL : L2 X →ₗ[ℂ] L2 X where
  toFun φ := ⟨fun x => if p x then φ x else 0, by
    refine memℓp_gen (((lp.memℓp φ).summable (by norm_num)).of_nonneg_of_le (fun _ => by positivity) fun x => ?_)
    split_ifs
    · exact le_rfl
    · simp only [norm_zero]; norm_num⟩
  map_add' φ ψ := by
    ext x
    show (if p x then (φ + ψ : L2 X) x else 0) = (if p x then φ x else 0) + (if p x then ψ x else 0)
    rw [lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp
  map_smul' r φ := by
    ext x
    show (if p x then (r • φ : L2 X) x else 0) = r * (if p x then φ x else 0)
    rw [lp.coeFn_smul, Pi.smul_apply]; split_ifs <;> simp

lemma coordL_symm : (coordL p).IsSymmetric := by
  intro φ ψ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun x => ?_
  show ⟪(if p x then φ x else 0), ψ x⟫_ℂ = ⟪φ x, (if p x then ψ x else 0)⟫_ℂ
  split_ifs <;> simp

/-- The coordinate projection: keeps the values where `p` holds. -/
def coord : L2 X →L[ℂ] L2 X := (coordL_symm p).toSelfAdjoint

lemma coord_apply (φ : L2 X) (x : X) : coord p φ x = if p x then φ x else 0 := rfl

lemma coord_proj : IsStarProjection (coord p) where
  isIdempotentElem := by
    ext φ x
    rw [ContinuousLinearMap.mul_apply, coord_apply, coord_apply]; split_ifs <;> rfl
  isSelfAdjoint := ((coordL_symm p).toSelfAdjoint).2

lemma coord_mul (r : X → Prop) [DecidablePred r] (φ : L2 X) (x : X) :
    (coord p * coord r) φ x = if p x ∧ r x then φ x else 0 := by
  rw [ContinuousLinearMap.mul_apply, coord_apply, coord_apply, ite_and]

lemma coord_fin {φ : L2 X} (h : φ ∈ finS X) : coord p φ ∈ finS X :=
  Set.Finite.subset h fun x hx e => hx (by show (if p x then φ x else 0) = 0; simp [e])

lemma sum_apply {κ : Type*} (t : Finset κ) (F : κ → L2 X →L[ℂ] L2 X) (φ : L2 X) (x : X) :
    (∑ k ∈ t, F k) φ x = ∑ k ∈ t, F k φ x := by
  rw [ContinuousLinearMap.sum_apply, lp.coeFn_sum, Finset.sum_apply]

/-- A ladder commutes with projections that do not see its photons. -/
lemma Ladder.commutes (S : Ladder X) (h : ∀ x, p (S.u x) ↔ p x) : S.mode.CommutesWith (coord p) := by
  intro φ
  refine ⟨coord_fin p φ.2, ?_, ?_⟩
  · ext x
    show ((√(S.L x + 1) : ℝ) : ℂ) * (if p (S.u x) then (φ : L2 X) (S.u x) else 0)
      = if p x then ((√(S.L x + 1) : ℝ) : ℂ) * (φ : L2 X) (S.u x) else 0
    simp only [h]; split_ifs <;> simp
  · ext x
    show ((√(S.L x) : ℝ) : ℂ) * (if p (S.d x) then (φ : L2 X) (S.d x) else 0)
      = if p x then ((√(S.L x) : ℝ) : ℂ) * (φ : L2 X) (S.d x) else 0
    rcases Nat.eq_zero_or_pos (S.L x) with e | e
    · simp [e]
    · have : p (S.d x) ↔ p x := by rw [← h (S.d x), S.ud x e]
      simp only [this]; split_ifs <;> simp

end Coord

end Handover
