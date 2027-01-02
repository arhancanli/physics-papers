import Heat.Local
import Heat.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# From electrons to matrices

`Cf M`: the even sets of orbitals of one vertex. `ee v a b = |s_a⟩⟨s_b|` at the vertex `v`. For a choice `g` of the good vertices, `Φ g m` is the operator on the
electrons that belongs to the matrix `m` on the configurations `Vertex L → Cf M`; at a broken vertex it is the projection onto the broken states, divided by
the number of configurations. `act`: an operator at one vertex acts on `Φ g m` by multiplication of `m`. `trace_Φ`: the trace of `Φ g m` is the trace of `m` times a
product of weights of the vertices. No sign of fermions is left, because all operators are even.
-/

open Finset
open scoped ComplexConjugate InnerProductSpace symmDiff
open PairOrder (Electrons occ hole)

namespace Heat
open Slot

/-! ### Products over the vertices -/
section VProd
variable {A : Type} [Ring A]

theorem ord_pull : ∀ {n : ℕ} (f : Fin n → A) (k₀ : Fin n) (Y : A) (_ : ∀ k, k ≠ k₀ → Commute Y (f k)), Y * ord f = ord (Function.update f k₀ (Y * f k₀))
  | 0, _, k₀, _, _ => k₀.elim0
  | n + 1, f, k₀, Y, h => by
    rw [ord_succ, ord_succ]
    cases k₀ using Fin.cases with
    | zero =>
      rw [Function.update_self, ← mul_assoc]; congr 2
    | succ j =>
      rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, ← mul_assoc, (h 0 (Fin.succ_ne_zero j).symm).eq, mul_assoc,
        ord_pull (fun k => f k.succ) j Y fun k hk => h k.succ fun e => hk (Fin.succ_injective _ e)]
      congr 2; funext k
      by_cases hk : k = j
      · subst hk; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hk, Function.update_of_ne fun e => hk (Fin.succ_injective _ e)]

theorem ord_pullr : ∀ {n : ℕ} (f : Fin n → A) (k₀ : Fin n) (Y : A) (_ : ∀ k, k ≠ k₀ → Commute Y (f k)), ord f * Y = ord (Function.update f k₀ (f k₀ * Y))
  | 0, _, k₀, _, _ => k₀.elim0
  | n + 1, f, k₀, Y, h => by
    rw [ord_succ, ord_succ]
    cases k₀ using Fin.cases with
    | zero =>
      rw [Function.update_self]
      have hc : Commute (ord fun k : Fin n => f k.succ) Y := by
        unfold ord; refine Commute.list_prod_left _ _ fun y hy => ?_
        obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hy; exact (h k.succ (Fin.succ_ne_zero k)).symm
      rw [mul_assoc, hc.eq, ← mul_assoc]; congr 2
    | succ j =>
      rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, mul_assoc, ord_pullr (fun k => f k.succ) j Y fun k hk => h k.succ fun e => hk (Fin.succ_injective _ e)]
      congr 2; funext k
      by_cases hk : k = j
      · subst hk; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hk, Function.update_of_ne fun e => hk (Fin.succ_injective _ e)]

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The product over all vertices, in a fixed order. -/
noncomputable def vprod (f : V → A) : A := ord fun k => f ((Fintype.equivFin V).symm k)

theorem update_enum (f : V → A) (v : V) (y : A) : (fun k => Function.update f v y ((Fintype.equivFin V).symm k))
    = Function.update (fun k => f ((Fintype.equivFin V).symm k)) (Fintype.equivFin V v) y := by
  funext k; by_cases hk : k = Fintype.equivFin V v
  · subst hk; rw [Function.update_self, Equiv.symm_apply_apply, Function.update_self]
  · rw [Function.update_of_ne hk, Function.update_of_ne fun e => hk (by rw [← e, Equiv.apply_symm_apply])]

theorem vprod_pull (f : V → A) (v : V) (Y : A) (h : ∀ u, u ≠ v → Commute Y (f u)) : Y * vprod f = vprod (Function.update f v (Y * f v)) := by
  unfold vprod; rw [update_enum, ord_pull _ (Fintype.equivFin V v) Y fun k hk => h _ fun e => hk (by rw [← e, Equiv.apply_symm_apply])]
  simp only [Equiv.symm_apply_apply]
theorem vprod_pullr (f : V → A) (v : V) (Y : A) (h : ∀ u, u ≠ v → Commute Y (f u)) : vprod f * Y = vprod (Function.update f v (f v * Y)) := by
  unfold vprod; rw [update_enum, ord_pullr _ (Fintype.equivFin V v) Y fun k hk => h _ fun e => hk (by rw [← e, Equiv.apply_symm_apply])]
  simp only [Equiv.symm_apply_apply]

theorem vprod_sum {E : Type} [Fintype E] (G : V → E → A) : ∑ a : V → E, vprod (fun v => G v (a v)) = vprod fun v => ∑ e, G v e := by
  unfold vprod; rw [← ord_sum, ← (Equiv.arrowCongr (Fintype.equivFin V).symm (Equiv.refl E)).sum_comp]
  refine sum_congr rfl fun a _ => ?_
  congr 1; funext k; simp [Equiv.arrowCongr]

/-- One factor of an ordered product is a linear slot. -/
theorem ord_slot [Algebra ℂ A] {E : Type} : ∀ {n : ℕ} (f : Fin n → A) (k₀ : Fin n) (S : Finset E) (r : E → ℂ) (F : E → A),
    ord (Function.update f k₀ (∑ e ∈ S, r e • F e)) = ∑ e ∈ S, r e • ord (Function.update f k₀ (F e))
  | 0, _, k₀, _, _, _ => k₀.elim0
  | n + 1, f, k₀, S, r, F => by
    have hs : ∀ (j : Fin n) (y : A), (fun k : Fin n => Function.update f j.succ y k.succ) = Function.update (fun k => f k.succ) j y := fun j y => by
      funext k; by_cases hk : k = j
      · subst hk; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hk, Function.update_of_ne fun e => hk (Fin.succ_injective _ e)]
    have h0 : ∀ y : A, (fun k : Fin n => Function.update f 0 y k.succ) = fun k => f k.succ := fun y => by
      funext k; rw [Function.update_of_ne (Fin.succ_ne_zero k)]
    refine Fin.cases ?_ (fun j => ?_) k₀
    · simp only [ord_succ, h0, Function.update_self, sum_mul, smul_mul_assoc]
    · simp only [ord_succ, hs, Function.update_of_ne (Fin.succ_ne_zero j).symm, ord_slot, mul_sum, mul_smul_comm]

theorem vprod_slot [Algebra ℂ A] {E : Type} (f : V → A) (v : V) (S : Finset E) (r : E → ℂ) (F : E → A) :
    vprod (Function.update f v (∑ e ∈ S, r e • F e)) = ∑ e ∈ S, r e • vprod (Function.update f v (F e)) := by
  unfold vprod; simp only [update_enum, ord_slot]

end VProd

/-- The sum over the configurations that differ from `a` at one vertex only. -/
theorem site_sum {V s : Type} [Fintype V] [DecidableEq V] [Fintype s] [DecidableEq s] {E : Type} [AddCommGroup E] [Module ℂ E] (v : V) (n : Matrix s s ℂ) (a : V → s)
    (F : (V → s) → E) : ∑ a', site v n a' a • F a' = ∑ e, n e (a v) • F (Function.update a v e) := by
  have h1 : ∑ e, n e (a v) • F (Function.update a v e) = ∑ e, site v n (Function.update a v e) a • F (Function.update a v e) := by
    refine sum_congr rfl fun e _ => ?_
    unfold site; rw [if_pos fun y hy => Function.update_of_ne hy _ _, Function.update_self]
  rw [h1, ← sum_image (f := fun a' => site v n a' a • F a') (g := fun e => Function.update a v e) (s := univ) fun e _ e' _ h => by
    have := congrFun h v; simpa using this]
  refine (sum_subset (subset_univ _) fun a' _ ha' => ?_).symm
  have : site v n a' a = 0 := by
    unfold site; rw [if_neg]; intro h; refine ha' (mem_image.2 ⟨a' v, mem_univ _, ?_⟩)
    funext y; by_cases hy : y = v
    · subst hy; rw [Function.update_self]
    · rw [Function.update_of_ne hy, h y hy]
  rw [this, zero_smul]

/-- The configurations of a good vertex. -/
abbrev Cf (M : ℕ) := {A : Finset (Slot M) // A ∈ evens M}

section Main
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M L : ℕ} [NeZero L] (c : Orb M L × Bool → H →L[ℂ] H)

/-- `|s_a⟩⟨s_b|`. -/
noncomputable def ee (v : Vertex L) (a b : Cf M) : H →L[ℂ] H := X c v a.1 * star (X c v b.1)
/-- The operator at the vertex `v` with the matrix `n`. -/
noncomputable def op (v : Vertex L) (n : Matrix (Cf M) (Cf M) ℂ) : H →L[ℂ] H := ∑ a, ∑ b, n a b • ee c v a b
/-- The number of configurations of a good vertex. -/
noncomputable def N0 (M : ℕ) : ℂ := (Fintype.card (Cf M) : ℂ)
/-- The factor of one vertex. -/
noncomputable def yy (g : Vertex L → Bool) (v : Vertex L) (a b : Cf M) : H →L[ℂ] H :=
  if g v = true then ee c v a b else if a = b then (N0 M)⁻¹ • (1 - good c v) else 0
/-- The operator of a matrix. -/
noncomputable def Φ (g : Vertex L → Bool) : Matrix (Vertex L → Cf M) (Vertex L → Cf M) ℂ →ₗ[ℂ] (H →L[ℂ] H) where
  toFun m := ∑ a, ∑ b, m a b • vprod fun v => yy c g v (a v) (b v)
  map_add' m m' := by simp only [Matrix.add_apply, add_smul, sum_add_distrib]
  map_smul' r m := by simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, smul_sum, RingHom.id_apply]

instance : Nonempty (Cf M) := ⟨⟨∅, empty_even⟩⟩
theorem N0_ne : N0 M ≠ 0 := by unfold N0; exact_mod_cast Fintype.card_ne_zero

variable {c} {vac : H} (he : Electrons c vac)
include he

theorem ee_swap (v : Vertex L) (a b : Cf M) : ee c v a b = swap c v a.1 b.1 := (swap_eq he v _ _).symm
theorem ee_mul (v : Vertex L) (a b a' b' : Cf M) : ee c v a b * ee c v a' b' = if b = a' then ee c v a b' else 0 := by
  unfold ee
  rw [mul_assoc, ← mul_assoc (star (X c v b.1)), X_orth he v b.2 a'.2]
  by_cases h : b = a'
  · rw [if_pos h, if_pos (congrArg Subtype.val h), ← star_vacant he v, ← star_mul, X_vacant he]
  · rw [if_neg h, if_neg fun e => h (Subtype.ext e), zero_mul, mul_zero]
omit he in
theorem ee_star (v : Vertex L) (a b : Cf M) : star (ee c v a b) = ee c v b a := by unfold ee; rw [star_mul, star_star]
theorem good_eq (v : Vertex L) : good c v = ∑ a : Cf M, ee c v a a := by
  unfold good; rw [← sum_coe_sort]; exact sum_congr rfl fun a _ => (ee_swap he v a a).symm
theorem good_ee (v : Vertex L) (a b : Cf M) : good c v * ee c v a b = ee c v a b := by
  rw [good_eq he, sum_mul]; simp only [ee_mul he]; simp
theorem ee_good (v : Vertex L) (a b : Cf M) : ee c v a b * good c v = ee c v a b := by
  rw [good_eq he, mul_sum]; simp only [ee_mul he]; simp
theorem good_idem (v : Vertex L) : good c v * good c v = good c v := by
  conv_lhs => rw [good_eq he v]
  conv_rhs => rw [good_eq he v]
  rw [sum_mul]; exact sum_congr rfl fun a _ => by rw [← good_eq he, ee_good he]
theorem good_star (v : Vertex L) : star (good c v) = good c v := by rw [good_eq he, star_sum]; exact sum_congr rfl fun a _ => ee_star v a a
theorem on_ee (v : Vertex L) (a b : Cf M) : On c (at' v) (ee c v a b) := by rw [ee_swap he]; exact on_swap he v _ _
theorem on_good (v : Vertex L) : On c (at' v) (good c v) := by rw [good_eq he]; exact On.sum _ fun a _ => on_ee he v a a
theorem on_op (v : Vertex L) (n : Matrix (Cf M) (Cf M) ℂ) : On c (at' v) (op c v n) := On.sum _ fun a _ => On.sum _ fun b _ => (on_ee he v a b).smul _
theorem on_yy (g : Vertex L → Bool) (v : Vertex L) (a b : Cf M) : On c (at' v) (yy c g v a b) := by
  unfold yy; split_ifs
  · exact on_ee he v a b
  · exact (On.one.sub (on_good he v)).smul _
  · exact On.zero
theorem good_comm (v w : Vertex L) : Commute (good c v) (good c w) := by
  by_cases h : v = w
  · rw [h]
  · exact (on_good he v).comm (on_good he w) (at_disj h)
theorem op_star (v : Vertex L) (n : Matrix (Cf M) (Cf M) ℂ) : star (op c v n) = op c v n.conjTranspose := by
  unfold op; rw [star_sum, sum_comm]; refine sum_congr rfl fun b _ => ?_
  rw [star_sum]; refine sum_congr rfl fun a _ => ?_
  rw [star_smul, ee_star]; rfl
theorem op_good (v : Vertex L) (n : Matrix (Cf M) (Cf M) ℂ) : op c v n * good c v = op c v n := by
  unfold op; rw [sum_mul]; refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]; exact sum_congr rfl fun b _ => by rw [smul_mul_assoc, ee_good he]

/-- An operator at `v` acts on `Φ g m` through its action on the factor of `v`. -/
theorem act_gen (g : Vertex L → Bool) (v : Vertex L) {Z : H →L[ℂ] H} (hZ : On c (at' v) Z) (n : Matrix (Cf M) (Cf M) ℂ)
    (h : ∀ a b, Z * yy c g v a b = ∑ e, n e a • yy c g v e b) (m : Matrix (Vertex L → Cf M) (Vertex L → Cf M) ℂ) : Z * Φ c g m = Φ c g (site v n * m) := by
  have up : ∀ (a b : Vertex L → Cf M) (e : Cf M), Function.update (fun u => yy c g u (a u) (b u)) v (yy c g v e (b v)) = fun u => yy c g u (Function.update a v e u) (b u) := by
    intro a b e; funext u; by_cases hu : u = v
    · subst hu; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hu, Function.update_of_ne hu]
  have e1 : ∀ a b : Vertex L → Cf M, Z * vprod (fun u => yy c g u (a u) (b u)) = ∑ a', site v n a' a • vprod fun u => yy c g u (a' u) (b u) := by
    intro a b
    rw [vprod_pull _ v Z fun u hu => hZ.comm (on_yy he g u _ _) (at_disj hu.symm), h, vprod_slot, site_sum v n a fun a' => vprod fun u => yy c g u (a' u) (b u)]
    exact sum_congr rfl fun e _ => by rw [up]
  change Z * ∑ a, ∑ b, m a b • _ = ∑ a, ∑ b, (site v n * m) a b • _
  simp only [mul_sum, mul_smul_comm, e1, smul_sum, Matrix.mul_apply, sum_smul]
  rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
  refine sum_congr rfl fun a' _ => ?_
  rw [sum_comm]; exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by rw [smul_smul, mul_comm]

/-- The matrix at a vertex that may be broken. -/
def gm {s : Type} (n : Matrix s s ℂ) (e : Bool) : Matrix s s ℂ := if e = true then n else 0

theorem act (g : Vertex L → Bool) (v : Vertex L) (n : Matrix (Cf M) (Cf M) ℂ) (m : Matrix (Vertex L → Cf M) (Vertex L → Cf M) ℂ) :
    op c v n * Φ c g m = Φ c g (site v (gm n (g v)) * m) := by
  refine act_gen he g v (on_op he v n) _ (fun a b => ?_) m
  unfold yy gm
  by_cases hg : g v = true
  · simp only [hg, if_true]; unfold op
    rw [sum_mul]; refine sum_congr rfl fun a' _ => ?_
    rw [sum_mul]; simp only [smul_mul_assoc, ee_mul he]; simp
  · have : op c v n * (1 - good c v) = 0 := by rw [mul_sub, mul_one, op_good he, sub_self]
    simp only [hg, Bool.false_eq_true, if_false]
    split_ifs with hab <;> simp [this, mul_smul_comm]

theorem act_broken (g : Vertex L → Bool) (v : Vertex L) (m : Matrix (Vertex L → Cf M) (Vertex L → Cf M) ℂ) :
    (1 - good c v) * Φ c g m = (if g v = true then (0 : ℂ) else 1) • Φ c g m := by
  rw [act_gen he g v (On.one.sub (on_good he v)) ((if g v = true then (0 : ℂ) else 1) • 1) (fun a b => ?_) m]
  · have : site v ((if g v = true then (0 : ℂ) else 1) • (1 : Matrix (Cf M) (Cf M) ℂ)) = (if g v = true then (0 : ℂ) else 1) • (1 : Matrix (Vertex L → Cf M) (Vertex L → Cf M) ℂ) := by
      ext a b; unfold site
      rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
      by_cases h : ∀ y, y ≠ v → a y = b y
      · rw [if_pos h]; congr 1
        have : (a v = b v) ↔ a = b := ⟨fun e => funext fun y => by by_cases hy : y = v; exacts [hy ▸ e, h y hy], fun e => by rw [e]⟩
        simp only [this]
      · rw [if_neg h, if_neg (show ¬ a = b from fun e => h fun y _ => by rw [e]), smul_zero]
    rw [this, Matrix.smul_mul, Matrix.one_mul, map_smul]
  · have e1 : ∀ e, ((if g v = true then (0 : ℂ) else 1) • (1 : Matrix (Cf M) (Cf M) ℂ)) e a • yy c g v e b = if e = a then (if g v = true then (0 : ℂ) else 1) • yy c g v a b else 0 := by
      intro e; rw [Matrix.smul_apply, Matrix.one_apply]; split_ifs with h1 <;> simp_all
    simp only [e1, sum_ite_eq', mem_univ, if_true]
    unfold yy; by_cases hg : g v = true
    · simp only [hg, if_true, zero_smul]; rw [sub_mul, one_mul, good_ee he, sub_self]
    · simp only [hg, Bool.false_eq_true, if_false, one_smul]; split_ifs
      · rw [mul_smul_comm]; congr 1; rw [mul_sub, mul_one, sub_mul, one_mul, good_idem he, sub_self, sub_zero]
      · rw [mul_zero]

/-- From the right: the projection of a good vertex. -/
theorem Φ_good (g : Vertex L → Bool) {v : Vertex L} (hg : g v = true) (m : Matrix (Vertex L → Cf M) (Vertex L → Cf M) ℂ) : Φ c g m * good c v = Φ c g m := by
  change (∑ a, ∑ b, m a b • _) * _ = ∑ a, ∑ b, m a b • _
  rw [sum_mul]; refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]; refine sum_congr rfl fun b _ => ?_
  rw [smul_mul_assoc, vprod_pullr _ v _ fun u hu => (on_good he v).comm (on_yy he g u _ _) (at_disj hu.symm)]
  congr 2
  have : yy c g v (a v) (b v) * good c v = yy c g v (a v) (b v) := by unfold yy; rw [if_pos hg, ee_good he]
  simp only [this]; exact Function.update_eq_self v _

theorem Φ_one_sum : ∑ g : Vertex L → Bool, Φ c g 1 = 1 := by
  have e : ∀ g : Vertex L → Bool, Φ c g 1 = vprod fun v => if g v = true then good c v else 1 - good c v := by
    intro g
    change ∑ a, ∑ b, (1 : Matrix _ _ ℂ) a b • _ = _
    have : ∀ a : Vertex L → Cf M, ∑ b, (1 : Matrix (Vertex L → Cf M) (Vertex L → Cf M) ℂ) a b • vprod (fun v => yy c g v (a v) (b v)) = vprod fun v => yy c g v (a v) (a v) := by
      intro a; simp [Matrix.one_apply]
    simp only [this]; rw [vprod_sum fun v e => yy c g v e e]; congr 1; funext v
    unfold yy; by_cases hg : g v = true
    · simp only [hg, if_true]; rw [good_eq he]
    · simp only [hg, Bool.false_eq_true, if_false, if_true]
      rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      have : ((Fintype.card (Cf M) : ℕ) : ℂ) * (N0 M)⁻¹ = 1 := mul_inv_cancel₀ N0_ne
      rw [this, one_smul]
  simp only [e]; rw [vprod_sum fun v (b : Bool) => if b = true then good c v else 1 - good c v]
  have : (fun v => ∑ b : Bool, if b = true then good c v else 1 - good c v) = fun _ => (1 : H →L[ℂ] H) := by funext v; simp
  rw [this]; unfold vprod ord; rw [List.ofFn_const, List.prod_replicate, one_pow]

/-! ### Traces -/
omit he in
/-- The trace over the electrons. -/
noncomputable def Th : (H →L[ℂ] H) →ₗ[ℂ] ℂ := LinearMap.trace ℂ H ∘ₗ ContinuousLinearMap.coeLM ℂ
omit he [CompleteSpace H] in
theorem Th_comm (Z W : H →L[ℂ] H) : Th (Z * W) = Th (W * Z) := LinearMap.trace_mul_comm ℂ (Z : H →ₗ[ℂ] H) (W : H →ₗ[ℂ] H)

theorem Th_empt (i : Orb M L × Bool) {Y : H →L[ℂ] H} (h1 : Commute Y (c i)) : Th ((1 - occ c i) * Y) = 1 / 2 * Th Y := by
  have e1 : Th ((1 - occ c i) * Y) = Th (occ c i * Y) := by
    rw [← he.cs_self, mul_assoc, Th_comm, mul_assoc, h1.eq, ← mul_assoc]; rfl
  have e2 : Th Y = Th ((1 - occ c i) * Y) + Th (occ c i * Y) := by rw [← map_add, ← add_mul, sub_add_cancel, one_mul]
  rw [e2, ← e1]; ring

theorem Th_vacant (v : Vertex L) {Y : H →L[ℂ] H} (hY : ∀ s σ, Commute Y (c ((v, s), σ))) : Th (vacant c v * Y) = (1 / 4) ^ (slots M).length * Th Y := by
  have key : ∀ l : List (Slot M), l.Nodup → Th ((l.map fun s => hole c (v, s)).prod * Y) = (1 / 4) ^ l.length * Th Y := by
    intro l; induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hn
      obtain ⟨ha, hl⟩ := List.nodup_cons.1 hn
      have hP : ∀ σ, Commute (l.map fun s => hole c (v, s)).prod (c ((v, a), σ)) := fun σ => Commute.list_prod_left _ _ fun y hy => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
        exact ((on_hole he (T := {((v, s) : Orb M L)}) rfl).free ((v, a), σ) (by simp; rintro rfl; exact ha hs)).1
      rw [List.map_cons, List.prod_cons, hole, mul_assoc, mul_assoc, Th_empt he (i := ((v, a), true)) (((Commute.one_left _).sub_left (he.occ_comm_c (by simp))).mul_left
        ((hP true).mul_left (hY a true))), Th_empt he (i := ((v, a), false)) ((hP false).mul_left (hY a false)), ih hl, List.length_cons, pow_succ]
      ring
  exact key _ nodup_slots

omit he in
/-- The weight of a configuration of a vertex: good, or broken and divided by the number of configurations. -/
noncomputable def vwt (M : ℕ) (e : Bool) : ℂ := if e = true then (1 / 4) ^ (slots M).length else (N0 M)⁻¹ * (1 - N0 M * (1 / 4) ^ (slots M).length)

theorem Th_ee (v : Vertex L) (a b : Cf M) {Y : H →L[ℂ] H} (hY : ∀ s σ, Commute Y (c ((v, s), σ)) ∧ Commute Y (star (c ((v, s), σ)))) :
    Th (ee c v a b * Y) = if a = b then (1 / 4) ^ (slots M).length * Th Y else 0 := by
  have hc : Commute Y (X c v a.1) := (on_X he v a.1).ins Y fun i hi => by
    obtain ⟨⟨u, s⟩, σ⟩ := i; cases (show u = v from hi); exact hY s σ
  unfold ee
  rw [mul_assoc, Th_comm, mul_assoc, hc.eq, ← mul_assoc, X_orth he v b.2 a.2]
  by_cases h : a = b
  · rw [if_pos h, if_pos (by rw [h]), Th_vacant he v fun s σ => (hY s σ).1]
  · rw [if_neg h, if_neg fun e => h (Subtype.ext e.symm), zero_mul, map_zero]

theorem Th_yy (g : Vertex L → Bool) (v : Vertex L) (a b : Cf M) {Y : H →L[ℂ] H} (hY : ∀ s σ, Commute Y (c ((v, s), σ)) ∧ Commute Y (star (c ((v, s), σ)))) :
    Th (yy c g v a b * Y) = if a = b then vwt M (g v) * Th Y else 0 := by
  unfold yy vwt
  by_cases hg : g v = true
  · rw [if_pos hg, if_pos hg, Th_ee he v a b hY]
  · rw [if_neg hg, if_neg hg]; split_ifs with hab
    · rw [smul_mul_assoc, map_smul, smul_eq_mul, sub_mul, one_mul, map_sub, good_eq he, sum_mul, map_sum]
      simp only [Th_ee he v _ _ hY, if_true]
      rw [sum_const, card_univ, nsmul_eq_mul]; unfold N0; ring
    · rw [zero_mul, map_zero]

/-- **The trace of `Φ g m`.** -/
theorem trace_Φ (g : Vertex L → Bool) (m : Matrix (Vertex L → Cf M) (Vertex L → Cf M) ℂ) :
    Th (Φ c g m) = (∏ v, vwt M (g v)) * Th (1 : H →L[ℂ] H) * m.trace := by
  have key : ∀ (n : ℕ) (e : Fin n → Vertex L) (_ : Function.Injective e) (a b : Vertex L → Cf M),
      Th (ord fun k => yy c g (e k) (a (e k)) (b (e k))) = if ∀ k, a (e k) = b (e k) then (∏ k, vwt M (g (e k))) * Th (1 : H →L[ℂ] H) else 0 := by
    intro n; induction n with
    | zero => intro e _ a b; simp [ord]
    | succ n ih =>
      intro e hi a b
      rw [ord_succ, Th_yy he g (e 0) _ _ (fun s σ => ?_), ih (fun k => e k.succ) (fun k k' h => Fin.succ_injective _ (hi h)) a b, Fin.prod_univ_succ]
      · by_cases h0 : a (e 0) = b (e 0)
        · rw [if_pos h0]
          by_cases h1 : ∀ k : Fin n, a (e k.succ) = b (e k.succ)
          · rw [if_pos h1, if_pos fun k => Fin.cases h0 h1 k]; ring
          · rw [if_neg h1, if_neg fun h => h1 fun k => h k.succ, mul_zero]
        · rw [if_neg h0, if_neg fun h => h0 (h 0)]
      · have hc : ∀ k : Fin n, Commute (yy c g (e k.succ) (a (e k.succ)) (b (e k.succ))) (c ((e 0, s), σ)) ∧ Commute (yy c g (e k.succ) (a (e k.succ)) (b (e k.succ))) (star (c ((e 0, s), σ))) :=
          fun k => (on_yy he g _ _ _).free ((e 0, s), σ) fun h => Fin.succ_ne_zero k (hi h).symm
        unfold ord
        constructor <;> refine Commute.list_prod_left _ _ fun y hy => ?_ <;> obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hy
        exacts [(hc k).1, (hc k).2]
  change Th (∑ a, ∑ b, m a b • _) = _
  have h1 : ∀ a b : Vertex L → Cf M, Th (vprod fun v => yy c g v (a v) (b v)) = if a = b then (∏ v, vwt M (g v)) * Th (1 : H →L[ℂ] H) else 0 := by
    intro a b
    have := key _ (fun k => (Fintype.equivFin (Vertex L)).symm k) (Equiv.injective _) a b
    unfold vprod; rw [this, (Fintype.equivFin (Vertex L)).symm.prod_comp fun v => vwt M (g v)]
    refine if_congr ⟨fun h => funext fun v => ?_, fun h k => by rw [h]⟩ rfl rfl
    have := h (Fintype.equivFin (Vertex L) v); rwa [Equiv.symm_apply_apply] at this
  simp only [map_sum, map_smul, h1, smul_eq_mul, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
  unfold Matrix.trace; rw [mul_sum]; exact sum_congr rfl fun a _ => by rw [Matrix.diag_apply]; ring

end Main
end Heat
