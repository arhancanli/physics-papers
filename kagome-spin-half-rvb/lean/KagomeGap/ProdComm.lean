import KagomeGap.LT

/-! **Commuting projections in a product metric** (the linear algebra of Lemma 4.1). `I` = index set (labels of the right parity times outer spins),
`a i`, `b i` = its left and right part, `π` = the parity of the left part; the form is `∑ ‖∑ v_i F_k(a i) G_k'(b i)‖²`. NO positivity of the form is
needed (the 32 matrices of Lemma 9.2 are not used): a best approximation in `U` exists anyway, and it keeps `U'`. -/

namespace KagomeGap
open Finset
open scoped InnerProductSpace

structure Split {I ΛL ΛR KL : Type*} (π : I → Bool) (a : I → ΛL) (b : I → ΛR) (F : KL → ΛL → ℂ) : Prop where
  ha : ∀ i j, a i = a j → π i = π j
  hb : ∀ i j, b i = b j → π i = π j
  inj : ∀ i j, a i = a j → b i = b j → i = j
  mix : ∀ i j, π i = π j → ∃ k, a k = a i ∧ b k = b j
  block : ∀ k i j, F k (a i) ≠ 0 → F k (a j) ≠ 0 → π i = π j

section Main
variable {I ΛL ΛR KL KR : Type*} [Fintype I] [DecidableEq ΛL] [DecidableEq ΛR] [Fintype KL] [Fintype KR]
variable (π : I → Bool) (a : I → ΛL) (b : I → ΛR) (F : KL → ΛL → ℂ) (G : KR → ΛR → ℂ) (SL : Set (ΛL → ℂ)) (SR : Set (ΛR → ℂ))

/-- (subspace) ⊗ (all), and (all) ⊗ (subspace) -/
def UL : Submodule ℂ (I → ℂ) := Submodule.span ℂ {v | ∃ j, ∃ f ∈ SL, v = fun i => if b i = b j then f (a i) else 0}
def UR : Submodule ℂ (I → ℂ) := Submodule.span ℂ {v | ∃ j, ∃ g ∈ SR, v = fun i => if a i = a j then g (b i) else 0}
noncomputable def Fv (x : ΛL) : EuclideanSpace ℂ KL := WithLp.toLp 2 fun k => F k x
noncomputable def Ph (k : KR) (v : I → ℂ) : EuclideanSpace ℂ KL := ∑ i, (v i * G k (b i)) • Fv F (a i)
def XX (ε : Bool) : Finset ΛL := (univ.filter fun i => π i = ε).image a
noncomputable def Te (ε : Bool) : (ΛL → ℂ) →ₗ[ℂ] EuclideanSpace ℂ KL :=
  ∑ x ∈ XX π a ε, (LinearMap.proj x : (ΛL → ℂ) →ₗ[ℂ] ℂ).smulRight (Fv F x)
def sl (v : I → ℂ) (y : ΛR) : ΛL → ℂ := fun x => ∑ k, if a k = x ∧ b k = y then v k else 0

omit [DecidableEq ΛR] [Fintype KR] in
theorem Te_apply (ε : Bool) (f : ΛL → ℂ) : Te π a F ε f = ∑ x ∈ XX π a ε, f x • Fv F x := by
  rw [Te, LinearMap.sum_apply]; rfl

variable {π a b F}

omit [DecidableEq ΛR] [Fintype KL] [DecidableEq ΛL] in
theorem mem_XX [DecidableEq ΛL] (S : Split π a b F) {ε : Bool} {i : I} : a i ∈ XX π a ε ↔ π i = ε := by
  rw [XX, mem_image]
  constructor
  · rintro ⟨j, hj, e⟩; rw [S.ha i j e.symm]; exact (mem_filter.1 hj).2
  · exact fun h => ⟨i, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩

theorem sl_on (S : Split π a b F) (v : I → ℂ) {i j : I} (h : π i = π j) : ∃ k, a k = a i ∧ b k = b j ∧ sl a b v (b j) (a i) = v k := by
  obtain ⟨k, h1, h2⟩ := S.mix i j h
  refine ⟨k, h1, h2, ?_⟩
  rw [sl, Finset.sum_eq_single k, if_pos ⟨h1, h2⟩]
  · exact fun m _ hm => if_neg fun q => hm (S.inj m k (q.1.trans h1.symm) (q.2.trans h2.symm))
  · exact fun q => absurd (mem_univ _) q

theorem tt (S : Split π a b F) (v : I → ℂ) (j : I) :
    ∑ i, (if b i = b j then v i • Fv F (a i) else 0) = Te π a F (π j) (sl a b v (b j)) := by
  have e : ∀ x ∈ XX π a (π j), sl a b v (b j) x • Fv F x = ∑ k, if a k = x ∧ b k = b j then v k • Fv F x else 0 := fun x _ => by
    rw [sl, sum_smul]; exact sum_congr rfl fun k _ => by split_ifs <;> simp
  rw [Te_apply, sum_congr rfl e, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : b k = b j
  · rw [if_pos h, Finset.sum_eq_single (a k), if_pos ⟨rfl, h⟩]
    · exact fun x _ hx => if_neg fun q => hx q.1.symm
    · exact fun q => absurd ((mem_XX S).2 (S.hb k j h)) q
  · rw [if_neg h]; exact (sum_eq_zero fun x _ => if_neg fun q => h q.2).symm

theorem Te_congr {ε : Bool} {f g : ΛL → ℂ} (h : ∀ i, π i = ε → f (a i) = g (a i)) : Te π a F ε f = Te π a F ε g := by
  rw [Te_apply, Te_apply]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
  rw [h i (mem_filter.1 hi).2]

theorem Ph_fib (v : I → ℂ) (k : KR) : Ph a b F G k v = ∑ y ∈ univ.image b, G k y • ∑ i, if b i = y then v i • Fv F (a i) else 0 := by
  simp only [smul_sum]
  rw [sum_comm, Ph]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (b i), if_pos rfl, smul_smul, mul_comm]
  · exact fun y _ hy => by rw [if_neg (Ne.symm hy), smul_zero]
  · exact fun q => absurd (mem_image_of_mem _ (mem_univ _)) q

theorem Te_orth (S : Split π a b F) {ε ε' : Bool} (h : ε ≠ ε') (f g : ΛL → ℂ) : ⟪Te π a F ε f, Te π a F ε' g⟫_ℂ = 0 := by
  rw [Te_apply, Te_apply, sum_inner]
  refine sum_eq_zero fun x hx => ?_
  rw [inner_sum]
  refine sum_eq_zero fun x' hx' => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
  obtain ⟨j, hj, rfl⟩ := mem_image.1 hx'
  have z : ⟪Fv F (a i), Fv F (a j)⟫_ℂ = 0 := by
    rw [PiLp.inner_apply]
    refine sum_eq_zero fun k _ => ?_
    change ⟪F k (a i), F k (a j)⟫_ℂ = 0
    by_cases p : F k (a i) = 0
    · rw [p, inner_zero_left]
    · by_cases q : F k (a j) = 0
      · rw [q, inner_zero_right]
      · exact absurd (((mem_filter.1 hi).2.symm.trans (S.block k i j p q)).trans (mem_filter.1 hj).2) h
  rw [inner_smul_left, inner_smul_right, z, mul_zero, mul_zero]

omit [DecidableEq ΛR] [Fintype KR] in
variable (π a F) in
theorem exists_P (ε : Bool) : ∃ P : (ΛL → ℂ) →ₗ[ℂ] (ΛL → ℂ), (∀ f, P f ∈ Submodule.span ℂ SL) ∧
    ∀ f, ∀ e ∈ Submodule.span ℂ SL, ⟪Te π a F ε (f - P f), Te π a F ε e⟫_ℂ = 0 := by
  set E := (Submodule.span ℂ SL).map (Te π a F ε) with hE
  obtain ⟨s, hs⟩ := ((Te π a F ε).submoduleMap (Submodule.span ℂ SL)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (LinearMap.submoduleMap_surjective _ _))
  refine ⟨(Submodule.span ℂ SL).subtype ∘ₗ s ∘ₗ (E.orthogonalProjection : _ →L[ℂ] _).toLinearMap ∘ₗ Te π a F ε, fun f => Subtype.coe_prop _,
    fun f e he => ?_⟩
  have k : Te π a F ε (((Submodule.span ℂ SL).subtype ∘ₗ s ∘ₗ (E.orthogonalProjection : _ →L[ℂ] _).toLinearMap ∘ₗ Te π a F ε) f) =
      E.starProjection (Te π a F ε f) := congrArg Subtype.val (LinearMap.congr_fun hs (E.orthogonalProjection (Te π a F ε f)))
  rw [map_sub, k]
  exact Submodule.inner_left_of_mem_orthogonal (Submodule.mem_map_of_mem he) (Submodule.sub_starProjection_mem_orthogonal _)

omit [DecidableEq ΛL] [Fintype I] in
theorem mapL (j : I) {f : ΛL → ℂ} (hf : f ∈ Submodule.span ℂ SL) : (fun i => if b i = b j then f (a i) else 0) ∈ UL a b SL := by
  let L : (ΛL → ℂ) →ₗ[ℂ] (I → ℂ) :=
    { toFun := fun f i => if b i = b j then f (a i) else 0
      map_add' := fun f g => by funext i; by_cases h : b i = b j <;> simp [h]
      map_smul' := fun c f => by funext i; by_cases h : b i = b j <;> simp [h] }
  have : (Submodule.span ℂ SL).map L ≤ UL a b SL := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    exact Submodule.subset_span ⟨j, f, hf, rfl⟩
  exact this (Submodule.mem_map_of_mem (f := L) hf)

theorem prod_comm (S : Split π a b F) {v u : I → ℂ} (hv : v ∈ UR a b SR) (hu : u ∈ UL a b SL) :
    ∃ w ∈ UL a b SL ⊓ UR a b SR, ∑ k, ‖Ph a b F G k (v - w)‖ ^ 2 ≤ ∑ k, ‖Ph a b F G k (v - u)‖ ^ 2 := by
  choose P hP hQ using exists_P π a F SL
  have sla : ∀ (v v' : I → ℂ) y, sl a b (v + v') y = sl a b v y + sl a b v' y := fun v v' y => by
    funext x; simp only [sl, Pi.add_apply, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by split_ifs <;> simp
  have slm : ∀ (c : ℂ) (v : I → ℂ) y, sl a b (c • v) y = c • sl a b v y := fun c v y => by
    funext x; simp only [sl, Pi.smul_apply, smul_eq_mul, mul_sum]; exact sum_congr rfl fun k _ => by split_ifs <;> simp
  let W : (I → ℂ) →ₗ[ℂ] (I → ℂ) :=
    { toFun := fun v i => P (π i) (sl a b v (b i)) (a i)
      map_add' := fun v v' => by funext i; simp only [sla, map_add, Pi.add_apply]
      map_smul' := fun c v => by funext i; simp only [slm, map_smul, Pi.smul_apply, RingHom.id_apply] }
  have Wa : ∀ v i, W v i = P (π i) (sl a b v (b i)) (a i) := fun _ _ => rfl
  have wL : ∀ v, W v ∈ UL a b SL := fun v => by
    have e : W v = ∑ y ∈ univ.image b, fun i => if b i = y then W v i else 0 := by
      funext i; rw [Finset.sum_apply, Finset.sum_ite_eq, if_pos (mem_image_of_mem _ (mem_univ _))]
    rw [e]
    refine Submodule.sum_mem _ fun y hy => ?_
    obtain ⟨j, -, rfl⟩ := mem_image.1 hy
    have e' : (fun i => if b i = b j then W v i else 0) = fun i => if b i = b j then P (π j) (sl a b v (b j)) (a i) else 0 := by
      funext i
      by_cases h : b i = b j
      · rw [if_pos h, if_pos h, Wa, S.hb i j h, h]
      · rw [if_neg h, if_neg h]
    rw [e']; exact mapL SL j (hP _ _)
  have wR : UR a b SR ≤ (UR a b SR).comap W := by
    rw [UR, Submodule.span_le]
    rintro _ ⟨j, g, hg, rfl⟩
    change W _ ∈ UR a b SR
    have s1 : ∀ i, sl a b (fun i => if a i = a j then g (b i) else 0) (b i) =
        if π i = π j then g (b i) • Pi.single (a j) (1 : ℂ) else 0 := fun i => by
      by_cases h : π i = π j
      · rw [if_pos h]
        obtain ⟨k, k1, k2⟩ := S.mix j i h.symm
        funext x
        rw [Pi.smul_apply, smul_eq_mul, sl]
        by_cases hx : x = a j
        · subst hx
          rw [Pi.single_eq_same, mul_one, Finset.sum_eq_single k, if_pos ⟨k1, k2⟩, if_pos k1, k2]
          · exact fun m _ hm => if_neg fun q => hm (S.inj m k (q.1.trans k1.symm) (q.2.trans k2.symm))
          · exact fun q => absurd (mem_univ _) q
        · rw [Pi.single_eq_of_ne hx, mul_zero]
          refine sum_eq_zero fun m _ => ?_
          by_cases q : a m = x ∧ b m = b i
          · rw [if_pos q, if_neg fun e => hx (q.1.symm.trans e)]
          · rw [if_neg q]
      · rw [if_neg h]
        funext x
        refine sum_eq_zero fun m _ => ?_
        by_cases q : a m = x ∧ b m = b i
        · rw [if_pos q]; exact if_neg fun e => h ((S.hb m i q.2).symm.trans (S.ha m j e))
        · rw [if_neg q]
    have e : W (fun i => if a i = a j then g (b i) else 0) = ∑ x ∈ XX π a (π j), P (π j) (Pi.single (a j) (1 : ℂ)) x •
        fun i => if a i = x then g (b i) else 0 := by
      funext i
      rw [Wa, s1, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq]
      by_cases h : π i = π j
      · rw [if_pos h, if_pos ((mem_XX S).2 h), map_smul, Pi.smul_apply, smul_eq_mul, h, mul_comm]
      · rw [if_neg h, if_neg fun q => h ((mem_XX S).1 q), map_zero]; rfl
    rw [e]
    refine Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ ?_
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact Submodule.subset_span ⟨i, g, hg, rfl⟩
  have key : ∀ z ∈ UL a b SL, ∀ k, ⟪Ph a b F G k (v - W v), Ph a b F G k z⟫_ℂ = 0 := by
    intro z hz k
    have lin : ∃ L : (I → ℂ) →ₗ[ℂ] EuclideanSpace ℂ KL, ∀ z, L z = Ph a b F G k z :=
      ⟨∑ i, ((LinearMap.proj i : (I → ℂ) →ₗ[ℂ] ℂ).smulRight (G k (b i) • Fv F (a i))), fun z => by
        rw [LinearMap.sum_apply, Ph]; exact sum_congr rfl fun i _ => by
          rw [LinearMap.smulRight_apply, LinearMap.proj_apply, smul_smul]⟩
    obtain ⟨L, hL⟩ := lin
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, f, hf, rfl⟩ := hz
      have e1 : Ph a b F G k (fun i => if b i = b j then f (a i) else 0) = G k (b j) • Te π a F (π j) f := by
        have t := tt S (fun i => f (a i)) j
        rw [Te_congr (g := f) fun i hi => by obtain ⟨m, m1, -, m3⟩ := sl_on S (fun i => f (a i)) hi; rw [m3, m1]] at t
        rw [← t, smul_sum, Ph]
        refine sum_congr rfl fun i _ => ?_
        by_cases h : b i = b j
        · rw [if_pos h, if_pos h, smul_smul, h, mul_comm]
        · rw [if_neg h, if_neg h, zero_mul, zero_smul, smul_zero]
      rw [e1, Ph_fib, sum_inner]
      refine sum_eq_zero fun y hy => ?_
      obtain ⟨j', -, rfl⟩ := mem_image.1 hy
      have e2 : ∑ i, (if b i = b j' then (v - W v) i • Fv F (a i) else 0) =
          Te π a F (π j') (sl a b v (b j') - P (π j') (sl a b v (b j'))) := by
        rw [tt S]
        refine Te_congr fun i hi => ?_
        obtain ⟨m, m1, m2, m3⟩ := sl_on S (v - W v) hi
        obtain ⟨n, n1, n2, n3⟩ := sl_on S v hi
        have : m = n := S.inj _ _ (m1.trans n1.symm) (m2.trans n2.symm)
        subst this
        rw [m3, Pi.sub_apply, Pi.sub_apply, n3, Wa, m1, m2, S.hb m j' m2]
      rw [e2, inner_smul_left, inner_smul_right]
      by_cases h : π j' = π j
      · rw [h, hQ _ _ f (Submodule.subset_span hf), mul_zero, mul_zero]
      · rw [Te_orth S h, mul_zero, mul_zero]
    | zero => rw [← hL 0, map_zero, inner_zero_right]
    | add z z' _ _ h1 h2 => rw [← hL (z + z'), map_add, hL, hL, inner_add_right, h1, h2, add_zero]
    | smul c z _ h1 => rw [← hL (c • z), map_smul, hL, inner_smul_right, h1, mul_zero]
  refine ⟨W v, ⟨wL v, wR hv⟩, sum_le_sum fun k _ => ?_⟩
  have e : Ph a b F G k (v - u) = Ph a b F G k (v - W v) + Ph a b F G k (W v - u) := by
    simp only [Ph, ← sum_add_distrib, ← add_smul, ← add_mul]
    refine sum_congr rfl fun i _ => ?_
    congr 2; simp only [Pi.sub_apply]; ring
  rw [e, norm_add_sq (𝕜 := ℂ), key _ (Submodule.sub_mem _ (wL v) hu) k]
  have := sq_nonneg ‖Ph a b F G k (W v - u)‖
  simp only [map_zero, mul_zero, add_zero]; linarith

theorem Ph_norm (v : I → ℂ) (k : KR) : ‖Ph a b F G k v‖ ^ 2 = ∑ m, ‖∑ i, v i * (F m (a i) * G k (b i))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun m _ => ?_
  congr 2
  have : ∀ s : Finset I, (∑ i ∈ s, (v i * G k (b i)) • Fv F (a i) : EuclideanSpace ℂ KL).ofLp m = ∑ i ∈ s, v i * (F m (a i) * G k (b i)) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi, ← ih]
      rw [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
      congr 2
      exact mul_comm _ _
  exact this univ
end Main
#print axioms prod_comm
#print axioms Ph_norm
end KagomeGap
