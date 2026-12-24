/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.Storage
import Electrons.Reflection

/-!
# The trace over the lattice as a sum over the sets `ζ` of places at the cut

`SS κ g w p q s d = Tr [ exp (∑_b Sk_b (d b)) ∏_x κ_x ]`: `κ` is ANY operator of one block (electrons and storage modes) that is symmetric under
the particle-hole map `R`; it contains the whole evolution of the block in time.  `master`: for a pair of planes
`SS = ∑_ζ (∏ g φ) (e^{A} z_l)(ζ) conj ((e^{A'} z_r)(ζ))`.
-/

open Matrix Finset
open scoped ComplexConjugate

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

/-! ### Vectors of traces -/
section tvs
variable {𝒰 n : Type} [Fintype 𝒰] [LinearOrder 𝒰] [Fintype n] [DecidableEq n]

/-- `Z ↦ (ζ ↦ Tr (Bz ζ * Z))` as a linear map. -/
def tvL (B : 𝒰 → Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] (Finset 𝒰 → ℂ) where
  toFun := tv B
  map_add' Z Z' := by funext ζ; show trace (Bz B ζ * (Z + Z')) = trace (Bz B ζ * Z) + trace (Bz B ζ * Z'); rw [mul_add, trace_add]
  map_smul' c Z := by funext ζ; show trace (Bz B ζ * (c • Z)) = c * trace (Bz B ζ * Z); rw [mul_smul_comm, trace_smul, smul_eq_mul]

theorem pa_tv {B : 𝒰 → Matrix n n ℂ} (hB : ∀ u v, B u * B v = -(B v * B u)) (V : Matrix 𝒰 𝒰 ℂ) (Z : Matrix n n ℂ) :
    tv B (pa B V * Z) = pa a V *ᵥ tv B Z := by
  have h1 : pa B V * Z = (1 / 2 : ℂ) • ∑ i, ∑ j, V i j • (B j * (B i * Z)) := by
    unfold pa; rw [smul_mul_assoc, sum_mul]; congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]; exact sum_congr rfl fun j _ => by rw [smul_mul_assoc, mul_assoc]
  show tvL B _ = _
  rw [h1, map_smul, map_sum]
  unfold pa
  rw [smul_mulVec, sum_mulVec]; congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum, sum_mulVec]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_mulVec, ← mulVec_mulVec, a_tv hB, a_tv hB]; rfl

theorem exp_tv {B : 𝒰 → Matrix n n ℂ} (hB : ∀ u v, B u * B v = -(B v * B u)) (V : Matrix 𝒰 𝒰 ℂ) (Z : Matrix n n ℂ) :
    tv B (NormedSpace.exp (pa B V) * Z) = NormedSpace.exp (pa a V) *ᵥ tv B Z := by
  funext ζ
  refine exp_rel (pa B V) (pa a V) ⟨⟨fun Y => tvL B (Y * Z) ζ, fun Y Y' => by rw [add_mul, map_add]; rfl⟩, fun c Y => by
      show tvL B ((c • Y) * Z) ζ = c * tvL B (Y * Z) ζ
      rw [smul_mul_assoc, map_smul]; rfl⟩
    ⟨⟨fun Y => (Y *ᵥ tv B Z) ζ, fun Y Y' => by rw [add_mulVec]; rfl⟩, fun c Y => by
      show ((c • Y) *ᵥ tv B Z) ζ = c * (Y *ᵥ tv B Z) ζ
      rw [smul_mulVec]; rfl⟩ fun k => ?_
  show tv B (pa B V ^ k * Z) ζ = (pa a V ^ k *ᵥ tv B Z) ζ
  have h1 : tv B (pa B V ^ k * Z) = pa a V ^ k *ᵥ tv B Z := by
    induction k with
    | zero => rw [pow_zero, pow_zero, one_mul, one_mulVec]
    | succ k ih => rw [pow_succ', pow_succ', mul_assoc, pa_tv hB, ih, mulVec_mulVec]
  rw [h1]
end tvs

/-! ### The product over the blocks -/
section rho
variable {Λ Λ' A : Type} [Fintype Λ] [LinearOrder Λ] [Fintype Λ'] [LinearOrder Λ'] [Fintype A] [LinearOrder A]

/-- `∏_x κ_x`. -/
def Rho (Λ : Type) [Fintype Λ] [LinearOrder Λ] (κ : FreeAlgebra ℝ (A × A)) : Mat (Λ ×ₗ A) :=
  ((univ : Finset Λ).toList.map fun x => blk (cB x) κ).prod

theorem cB_ne {x y : Λ} (h : x ≠ y) (α β : A) : cB x α * (cB y β)ᴴ = -((cB y β)ᴴ * cB x α) := by
  unfold cB; rw [a_aH, ite_eq_right fun e => h (congrArg Prod.fst (toLex.injective e)), zero_sub]

theorem blk_comm {x y : Λ} (h : x ≠ y) (κ κ' : FreeAlgebra ℝ (A × A)) : Commute (blk (cB x) κ) (blk (cB y) κ') := by
  have hcc : ∀ (α β : A), cB x α * cB y β = -(cB y β * cB x α) := fun α β => a_a _ _
  have hHH : ∀ (α β : A), (cB x α)ᴴ * (cB y β)ᴴ = -((cB y β)ᴴ * (cB x α)ᴴ) := fun α β => by
    rw [← conjTranspose_mul, ← conjTranspose_mul, ← conjTranspose_neg]; exact congrArg conjTranspose (a_a _ _)
  have hHc : ∀ (α β : A), (cB x α)ᴴ * cB y β = -(cB y β * (cB x α)ᴴ) := fun α β => by rw [cB_ne h.symm, neg_neg]
  induction κ using FreeAlgebra.induction with
  | grade0 t => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left _ _
  | grade1 p =>
    induction κ' using FreeAlgebra.induction with
    | grade0 t => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right _ _
    | grade1 p' =>
      unfold blk; rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      exact (comm_of_anti (hHH _ _) (cB_ne h _ _)).mul_right (comm_of_anti (hHc _ _) (hcc _ _))
    | mul κ κ' h h' => rw [map_mul]; exact h.mul_right h'
    | add κ κ' h h' => rw [map_add]; exact h.add_right h'
  | mul κ κ' h h' => rw [map_mul]; exact h.mul_left h'
  | add κ κ' h h' => rw [map_add]; exact h.add_left h'

variable {r : Λ → Λ} {e : Λ → ℝ} {R : Matrix A A ℝ} (W : Fb Λ Λ' A r e R)

theorem iota_inj [Nonempty A] : Function.Injective W.ι := by
  intro x y h
  by_contra hne
  obtain ⟨α⟩ := ‹Nonempty A›
  have h1 : cB x α = cB y α := by
    have h2 := W.fl x α (W.G 1)
    rw [h, W.fl y α, W.FG, mul_one, mul_one] at h2
    exact h2.symm
  have h2 := (car_cB (A := A) y).cd α α
  rw [ite_eq_left rfl] at h2
  have h3 := cB_ne hne α α
  rw [h1] at h3
  rw [h3, neg_add_cancel] at h2
  exact zero_ne_one h2

theorem rho_fold [Nonempty A] (he : ∀ x, e x * e x = 1) {κ : FreeAlgebra ℝ (A × A)} (hph : PHsym R κ) {left : Λ → Bool} (hl : ∀ x, left (r x) = !left x)
    (hrr : ∀ x, r (r x) = x) (hW : ∀ x, left x = true ↔ ∃ x', W.ι x' = x) : ∃ ρ : Mat (Λ' ×ₗ A), ∀ ψ, W.F (Rho Λ κ *ᵥ ψ) = ρ * W.F ψ * ρᴴ := by
  have hr : ∀ x : Λ', ActR W (blk (cB (r (W.ι x))) κ) (blk (cB x) κ) := fun x ψ => by
    have h := blk_r_aux (W := W) he κ x ψ
    rwa [hph _ _ (car_cB x), one_mul] at h
  have hll : ∀ x : Λ', ActL W (blk (cB (W.ι x)) κ) (blk (cB x) κ) := fun x ψ => by
    have h := blk_l (W := W) κ x ψ
    rwa [mul_one] at h
  have hlist : ∀ l : List Λ', ActL W (l.map fun x => blk (cB (W.ι x)) κ).prod (l.map fun x => blk (cB x) κ).prod
      ∧ ActR W (l.map fun x => blk (cB (r (W.ι x))) κ).prod (l.map fun x => blk (cB x) κ).prod := by
    intro l
    induction l with
    | nil => exact ⟨fun ψ => by simp, fun ψ => by simp⟩
    | cons x l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact ⟨(hll x).mul ih.1, (hr x).mul ih.2⟩
  set l := (univ : Finset Λ').toList with hldef
  have hperm : (univ : Finset Λ).toList.Perm (l.map W.ι ++ l.map fun x => r (W.ι x)) := by
    have hinj := iota_inj W
    refine (List.perm_ext_iff_of_nodup (nodup_toList _) ?_).2 fun x => ?_
    · refine List.nodup_append.2 ⟨(nodup_toList _).map hinj, (nodup_toList _).map fun a b h => hinj (by have := congrArg r h; rwa [hrr, hrr] at this), ?_⟩
      intro x hx y hy hxy
      obtain ⟨x', _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨y', _, rfl⟩ := List.mem_map.1 hy
      have h1 := (hW (W.ι x')).2 ⟨x', rfl⟩
      rw [hxy, hl, (hW (W.ι y')).2 ⟨y', rfl⟩] at h1
      exact absurd h1 (by decide)
    · simp only [mem_toList, mem_univ, true_iff, List.mem_append, List.mem_map, hldef, true_and]
      by_cases hx : left x = true
      · exact Or.inl ((hW x).1 hx)
      · obtain ⟨x', hx'⟩ := (hW (r x)).1 (by rw [hl]; simpa using hx)
        exact Or.inr ⟨x', by rw [hx', hrr]⟩
  have hprod : Rho Λ κ = (l.map fun x => blk (cB (W.ι x)) κ).prod * (l.map fun x => blk (cB (r (W.ι x))) κ).prod := by
    have h1 : ((univ : Finset Λ).toList.map fun x => blk (cB x) κ).prod = ((l.map W.ι ++ l.map fun x => r (W.ι x)).map fun x => blk (cB x) κ).prod := by
      refine (hperm.map _).prod_eq' ?_
      rw [List.pairwise_map]
      exact (nodup_toList _).imp fun h => blk_comm h _ _
    unfold Rho
    rw [h1, List.map_append, List.prod_append, List.map_map, List.map_map]; rfl
  refine ⟨(l.map fun x => blk (cB x) κ).prod, fun ψ => ?_⟩
  rw [hprod, ← mulVec_mulVec, (hlist l).1, (hlist l).2, mul_assoc]
end rho

/-! ### The bonds at a cut -/
section cut
variable {Λ Λ' A U B : Type} [Fintype Λ] [LinearOrder Λ] [Fintype Λ'] [LinearOrder Λ'] [Fintype A] [LinearOrder A] [Fintype U] [Fintype B]
  {m : U → Bool → A} (g : U → ℝ) (w : U → U → ℝ) {p q' : B → Λ} {s : B → ℝ} (K : Cut p q' s) (xl yl : B → Λ')

/-- The data of a bond that crosses, read from the left end. -/
def vv (i : B) (v : ℂ × ℂ) : ℂ × ℂ := if K.R.left (p i) = true then v else fl v
/-- The bonds of the left half. -/
def lh (m : U → Bool → A) (i : B) (v : ℂ × ℂ) : Mat (Λ' ×ₗ A) := if K.C.side i = -1 then Sk m g w (xl i) (yl i) (s i) v else 0
/-- The source of a bond that crosses, on the left and on the right side. -/
def c1 (m : U → Bool → A) (i : B) (v : ℂ × ℂ) : Mat (Λ' ×ₗ A) := if K.C.side i = 0 then conj v.2 • Dm m w (xl i) + v.2 • Dp m w (xl i) else 0
def c2 (m : U → Bool → A) (i : B) (v : ℂ × ℂ) : Mat (Λ' ×ₗ A) :=
  if K.C.side i = 0 then -((conj v.2 * v.1 ^ 2) • Dm m w (xl i) + (v.2 * conj v.1 ^ 2) • Dp m w (xl i)) else 0
/-- The letters at the cut. -/
def Bq (m : U → Bool → A) (j : B × U × Bool) : Mat (Λ' ×ₗ A) := if K.C.side j.1 = 0 then lt m (xl j.1, j.2.1, j.2.2) * P else 0
/-- The phases at the cut. -/
def ph (i : B) (v : ℂ × ℂ) (τ : Bool) : ℂ := if K.C.side i = 0 then (if τ then v.1 else conj v.1) else 1

variable {R : Matrix A A ℝ} (W : Fb Λ Λ' A K.R.r K.e R)
/-- The hopping across the plane. -/
def tt (m : U → Bool → A) (j : B × U × Bool) : Mat (Λ ×ₗ A) := if K.C.side j.1 = 0 then
  (-(s j.1) : ℂ) • (if j.2.2 then bp m (W.ι (xl j.1)) j.2.1 * bm m (K.R.r (W.ι (xl j.1))) j.2.1
    else bp m (K.R.r (W.ι (xl j.1))) j.2.1 * bm m (W.ι (xl j.1)) j.2.1) else 0

variable (hm : ∀ k l, m k false ≠ m l true)
include hm
omit [Fintype U] [Fintype B] in
theorem Bq_anti [Fintype U] (i j : B × U × Bool) : Bq K xl m i * Bq K xl m j = -(Bq K xl m j * Bq K xl m i) := by
  have odd : ∀ i : Λ' × U × Bool, P * lt m i = -(lt m i * P) := by
    rintro ⟨x, k, τ⟩; cases τ
    · exact P_bm x k
    · exact P_bp x k
  have h1 : ∀ i j : Λ' × U × Bool, lt m i * P * (lt m j * P) = -(lt m i * lt m j) := fun i j => by
    calc _ = lt m i * (P * lt m j) * P := by simp only [mul_assoc]
      _ = -(lt m i * lt m j * (P * P)) := by rw [odd]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = _ := by rw [P_sq, mul_one]
  unfold Bq
  split_ifs
  · rw [h1, h1, lt_anti hm]
  · simp
  · simp
  · simp

omit hm [Fintype U] [Fintype B] in
theorem tt_mem [Fintype U] (j : B × U × Bool) : tt K xl W m j ∈ Q2 m := by
  unfold tt; split_ifs
  · exact Submodule.smul_mem _ _ (q2 (W.ι (xl j.1), j.2.1, true) (K.R.r (W.ι (xl j.1)), j.2.1, false))
  · exact Submodule.smul_mem _ _ (q2 (K.R.r (W.ι (xl j.1)), j.2.1, true) (W.ι (xl j.1), j.2.1, false))
  · exact Submodule.zero_mem _
omit [Fintype B] in
theorem tt_sq (j : B × U × Bool) : tt K xl W m j * tt K xl W m j = 0 := by
  have h1 : ∀ i i' : Λ × U × Bool, lt m i * lt m i' * (lt m i * lt m i') = 0 := fun i i' => by
    calc _ = lt m i * (lt m i' * lt m i) * lt m i' := by simp only [mul_assoc]
      _ = -((lt m i * lt m i) * (lt m i' * lt m i')) := by rw [lt_anti hm i' i]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = 0 := by rw [neg_self1 (lt_anti hm i i), zero_mul, neg_zero]
  unfold tt; split_ifs
  · rw [smul_mul_smul_comm]; exact (congrArg _ (h1 (W.ι (xl j.1), j.2.1, true) (K.R.r (W.ι (xl j.1)), j.2.1, false))).trans (smul_zero _)
  · rw [smul_mul_smul_comm]; exact (congrArg _ (h1 (K.R.r (W.ι (xl j.1)), j.2.1, true) (W.ι (xl j.1), j.2.1, false))).trans (smul_zero _)
  · rw [zero_mul]

variable (hR : ∀ k τ β, R (m k τ) β = if β = m k (!τ) then -1 else 0)
  (hx0 : ∀ i, K.C.side i = 0 → W.ι (xl i) = if K.R.left (p i) = true then p i else q' i)
  (hxl : ∀ i, K.C.side i = -1 → W.ι (xl i) = p i ∧ W.ι (yl i) = q' i)
include hR hx0
omit hm [Fintype U] [Fintype B] in
theorem tt_fold [Fintype U] (j : B × U × Bool) (ψ : Finset (Λ ×ₗ A) → ℂ) : W.F (tt K xl W m j *ᵥ ψ) = Bq K xl m j * W.F ψ * (Bq K xl m j)ᴴ := by
  obtain ⟨i, k, τ⟩ := j
  by_cases h : K.C.side i = 0
  · have h2 : (s i : ℂ) * K.e (W.ι (xl i)) = 1 := by
      have h3 : s i * K.e (W.ι (xl i)) = 1 := by
        have h4 := hx0 i h
        split_ifs at h4 with hl
        · exact K.gz i h _ (Or.inl h4) (by rw [h4]; exact hl)
        · exact K.gz i h _ (Or.inr h4) (by rw [h4, (K.sz i h).1]; exact K.R.r_left hl)
      exact_mod_cast h3
    have e1 : Bq K xl m (i, k, τ) = lt m (xl i, k, τ) * P := by unfold Bq; rw [ite_eq_left h]
    rw [e1]
    cases τ
    · have e2 : tt K xl W m (i, k, false) = (-(s i) : ℂ) • (bp m (K.R.r (W.ι (xl i))) k * bm m (W.ι (xl i)) k) := by unfold tt; rw [ite_eq_left h]; rfl
      rw [e2, smul_mulVec, map_smul, cross_m hR, smul_smul, neg_mul_neg, h2, one_smul]; rfl
    · have e2 : tt K xl W m (i, k, true) = (-(s i) : ℂ) • (bp m (W.ι (xl i)) k * bm m (K.R.r (W.ι (xl i))) k) := by unfold tt; rw [ite_eq_left h]; rfl
      rw [e2, smul_mulVec, map_smul, cross_p hR, smul_smul, neg_mul_neg, h2, one_smul]; rfl
  · have e1 : Bq K xl m (i, k, τ) = 0 := by unfold Bq; rw [ite_eq_right h]
    have e2 : tt K xl W m (i, k, τ) = 0 := by unfold tt; rw [ite_eq_right h]
    rw [e1, e2, zero_mulVec, map_zero, zero_mul, zero_mul]

include hm hxl
omit [Fintype B] in
/-- **Every bond splits** into a part that acts from the left, a part that acts from the right, and the hopping across the plane. -/
theorem bond_split (i : B) {v : ℂ × ℂ} (hv : Complex.normSq v.1 = 1) : ∃ X Y : Mat (Λ ×ₗ A),
    Sk m g w (p i) (q' i) (s i) v = (∑ k, ∑ τ, ((g k : ℂ) * ph K i (vv K i v) τ) • tt K xl W m (i, k, τ)) + (X + Y) ∧ X ∈ Q2 m ∧ Y ∈ Q2 m ∧
    ActL W X (lh g w K xl yl m i v + c1 w K xl m i (vv K i v)) ∧
    ActR W Y ((if K.C.side i = 1 then Sk m g w (xl (K.C.θ i)) (yl (K.C.θ i)) (s (K.C.θ i)) (K.C.tw fl (K.C.θ i) v) else 0) + c2 w K xl m i (vv K i v)) := by
  rcases K.C.tri i with hs | hs | hs
  · have n0 : ¬ K.C.side i = 0 := by rw [hs]; decide
    have n1 : ¬ K.C.side i = 1 := by rw [hs]; decide
    refine ⟨Sk m g w (p i) (q' i) (s i) v, 0, ?_, Sk_mem g w _ _ _ _, Submodule.zero_mem _, ?_, ?_⟩
    · have : ∀ k τ, tt K xl W m (i, k, τ) = 0 := fun k τ => by unfold tt; rw [ite_eq_right n0]
      simp only [this, smul_zero, sum_const_zero, zero_add, add_zero]
    · unfold lh c1; rw [ite_eq_left hs, ite_eq_right n0, add_zero, ← (hxl i hs).1, ← (hxl i hs).2]
      exact Sk_l g w _ _ _ _
    · unfold c2; rw [ite_eq_right n1, ite_eq_right n0, add_zero]; exact ActR.zero
  · have n1 : ¬ K.C.side i = 1 := by rw [hs]; decide
    have n2 : ¬ K.C.side i = -1 := by rw [hs]; decide
    set v' := vv K i v with hv'
    have e0 : Sk m g w (p i) (q' i) (s i) v = Sk m g w (W.ι (xl i)) (K.R.r (W.ι (xl i))) (s i) v' := by
      have h1 := hx0 i hs
      have h2 := (K.sz i hs).1
      rw [hv']; unfold vv
      split_ifs at h1 ⊢ with hl
      · rw [h1, ← h2]
      · rw [h1, h2, K.R.rr, Sk_flip m g w _ _ _ hv]
    refine ⟨conj v'.2 • Dm m w (W.ι (xl i)) + v'.2 • Dp m w (W.ι (xl i)),
      -((conj v'.2 * v'.1 ^ 2) • Dm m w (K.R.r (W.ι (xl i))) + (v'.2 * conj v'.1 ^ 2) • Dp m w (K.R.r (W.ι (xl i)))), ?_,
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Dm_mem w _)) (Submodule.smul_mem _ _ (Dp_mem w _)),
      Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Dm_mem w _)) (Submodule.smul_mem _ _ (Dp_mem w _))), ?_, ?_⟩
    · rw [e0]
      have e1 : ∀ k, ∑ τ, ((g k : ℂ) * ph K i v' τ) • tt K xl W m (i, k, τ)
          = (-(s i) : ℂ) • ((g k : ℂ) • (v'.1 • (bp m (W.ι (xl i)) k * bm m (K.R.r (W.ι (xl i))) k)
            + conj v'.1 • (bp m (K.R.r (W.ι (xl i))) k * bm m (W.ι (xl i)) k))) := fun k => by
        rw [Fintype.sum_bool]
        unfold ph tt
        simp only [hs, ite_true, Bool.false_eq_true, ite_false]
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
        congr 2 <;> ring
      rw [sum_congr rfl fun k _ => e1 k, ← smul_sum]
      unfold Sk src hh
      rw [neg_smul]
      simp only [smul_sub, smul_smul]
      abel
    · unfold lh c1; rw [ite_eq_right n2, ite_eq_left hs, zero_add]
      exact ((Dm_l w _).smul _).add ((Dp_l w _).smul _)
    · unfold c2; rw [ite_eq_right n1, ite_eq_left hs, zero_add]
      have h := (((Dm_r (W := W) hR w K.he (xl i)).smul (conj v'.2 * v'.1 ^ 2)).add ((Dp_r (W := W) hR w K.he (xl i)).smul (v'.2 * conj v'.1 ^ 2))).neg
      have e1 : -(conj (conj v'.2 * v'.1 ^ 2) • Dp m w (xl i) + conj (v'.2 * conj v'.1 ^ 2) • Dm m w (xl i))
          = -((conj v'.2 * v'.1 ^ 2) • Dm m w (xl i) + (v'.2 * conj v'.1 ^ 2) • Dp m w (xl i)) := by
        simp only [map_mul, map_pow, Complex.conj_conj]; rw [add_comm]
      rw [e1] at h; exact h
  · have n0 : ¬ K.C.side i = 0 := by rw [hs]; decide
    have n2 : ¬ K.C.side i = -1 := by rw [hs]; decide
    refine ⟨0, Sk m g w (p i) (q' i) (s i) v, ?_, Submodule.zero_mem _, Sk_mem g w _ _ _ _, ?_, ?_⟩
    · have : ∀ k τ, tt K xl W m (i, k, τ) = 0 := fun k τ => by unfold tt; rw [ite_eq_right n0]
      simp only [this, smul_zero, sum_const_zero, zero_add]
    · unfold lh c1; rw [ite_eq_right n2, ite_eq_right n0, add_zero]; exact ActL.zero
    · unfold c2; rw [ite_eq_left hs, ite_eq_right n0, add_zero]
      have hs' : K.C.side (K.C.θ i) = -1 := by rw [K.C.side_θ, hs]
      have h1 := K.ends (K.C.θ i)
      have h2 := K.gl _ hs'
      obtain ⟨hx, hy⟩ := hxl _ hs'
      rw [K.C.θθ] at h1 h2
      rw [← hx, ← hy] at h1 h2
      unfold BRefl.tw
      split_ifs at h1 ⊢
      · have h := Sk_r (W := W) hR g w K.he hm (yl (K.C.θ i)) (xl (K.C.θ i)) (s i) v
        have e := Sk_flip m g w (xl (K.C.θ i)) (yl (K.C.θ i)) (s (K.C.θ i)) (fl_unit hv)
        rw [fl_fl hv] at e
        rw [mul_comm (K.e _) (K.e _), ← h2, e] at h
        rw [h1.1, h1.2]; exact h
      · have h := Sk_r (W := W) hR g w K.he hm (xl (K.C.θ i)) (yl (K.C.θ i)) (s i) v
        rw [← h2] at h
        rw [h1.1, h1.2]; exact h
end cut
end EF
