/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.SourceDomination
import Electrons.OneOrbitalTorus

/-!
# Electrons on the torus, sliced time, any gauge field, sources at any two times: Gaussian domination for every number of time steps

One block has the electron modes `A₀` and, for every place `k = (n, j)` (time step `n`, contact orbital `j`), the storage modes `st k false` (empty at the
start) and `st k true` (full at the start): `Ext A₀ U`.
`path γ ω`: the evolution of ONE block through all time steps.  At the step `n` the block operator `γ n` acts (`e^{-δ k}` or a polynomial that
approximates it), and after it the block may give one electron of the contact orbital `a_j = ∑ ω_j(α) c_α` to `st (n,j) false` or take one from `st (n,j) true`;
at the end the storage is in its starting state (`fil`).
`SS` connects the blocks: an electron stored by `y` at the place `k` is handed to `x` at the same place with the amplitude `g_k s_b e^{± iA_b/2}`
(hopping of an electron in the field `A` at the time of `k`), and pairs that left `x` at the places `k, l` are taken by the source with the amplitude
`w_kl` (the word `D_x` of the paper, `D'_x` for pairs that enter).
`path_domination`: `|SS(A,h)| ≤ exp (1/2 ∑_{kl} w_kl²/(g_k g_l) ∑_b |h_b|²) |SS(0,0)|`, for every gauge field and every complex `h`.
With `g_k = δ λ`, `w_kl = δ² λ w(t_k, t_l)` the exponent is `1/2 ∑∑ δ² w(t_k,t_l)² |h|²`, the Riemann sum of `ω |h|² / 2` in Proposition 4.1 of the paper.
-/

open Matrix Finset GD
open scoped ComplexConjugate

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

/-- The modes of a block: electrons and storage. -/
def Ext (A₀ U : Type) : Type := A₀ ⊕ (U × Bool)
def el {A₀ U : Type} (α : A₀) : Ext A₀ U := Sum.inl α
def st {A₀ U : Type} (k : U) (τ : Bool) : Ext A₀ U := Sum.inr (k, τ)
instance {A₀ U : Type} [Fintype A₀] [Fintype U] : Fintype (Ext A₀ U) := inferInstanceAs (Fintype (A₀ ⊕ (U × Bool)))
/-- Any order of the modes. -/
instance {A₀ U : Type} [Fintype A₀] [Fintype U] : LinearOrder (Ext A₀ U) := LinearOrder.lift' (Fintype.equivFin (Ext A₀ U)) (Equiv.injective _)

section ext
variable {A₀ U : Type} [Fintype A₀] [LinearOrder A₀] [Fintype U]

theorem sum_ext {E : Type} [AddCommMonoid E] (f : Ext A₀ U → E) : ∑ a, f a = ∑ α, f (el α) + ∑ k : U × Bool, f (st k.1 k.2) :=
  Fintype.sum_sum_type (f : A₀ ⊕ (U × Bool) → E)

theorem st_ne {k l : U} {τ τ' : Bool} (h : (k, τ) ≠ (l, τ')) : (st k τ : Ext A₀ U) ≠ st l τ' := fun e => h (Sum.inr_injective e)
theorem st_eq {k l : U} {τ τ' : Bool} (h : (k, τ) = (l, τ')) : (st k τ : Ext A₀ U) = st l τ' := congrArg (Sum.inr : U × Bool → A₀ ⊕ (U × Bool)) h
theorem el_inj {α β : A₀} (h : (el α : Ext A₀ U) = el β) : α = β := Sum.inl_injective h
theorem el_st (α : A₀) (k : U) (τ : Bool) : (el α : Ext A₀ U) ≠ st k τ := fun e => Sum.inl_ne_inr e

open Classical in
/-- The particle-hole map of a block with storage: `R` on the electrons, `st k τ ↦ - (st k (not τ))*` on the storage. -/
def RE (R : Matrix A₀ A₀ ℝ) : Matrix (Ext A₀ U) (Ext A₀ U) ℝ := Matrix.of fun a b =>
  Sum.elim (fun α => Sum.elim (fun β => R α β) (fun _ => 0) b)
    (fun k => Sum.elim (fun _ => 0) (fun l => if l = (k.1, !k.2) then -1 else 0) b) a

theorem RE_el (R : Matrix A₀ A₀ ℝ) (α β : A₀) : RE (U := U) R (el α) (el β) = R α β := rfl
theorem RE_el_st (R : Matrix A₀ A₀ ℝ) (α : A₀) (k : U) (τ : Bool) : RE (U := U) R (el α) (st k τ) = 0 := rfl
theorem RE_st_el (R : Matrix A₀ A₀ ℝ) (α : A₀) (k : U) (τ : Bool) : RE (U := U) R (st k τ) (el α) = 0 := rfl
theorem RE_st (R : Matrix A₀ A₀ ℝ) (k l : U) (τ τ' : Bool) : RE (U := U) R (st k τ) (st l τ') = if (st l τ' : Ext A₀ U) = st k (!τ) then -1 else 0 := by
  classical
  show (if (l, τ') = (k, !τ) then (-1 : ℝ) else 0) = _
  by_cases h : (l, τ') = (k, !τ)
  · rw [ite_eq_left h, ite_eq_left (st_eq h)]
  · rw [ite_eq_right h, ite_eq_right (st_ne h)]

theorem hRE (R : Matrix A₀ A₀ ℝ) (k : U) (τ : Bool) (β : Ext A₀ U) : RE R (st k τ) β = if β = st k (!τ) then -1 else 0 := by
  rcases β with β | ⟨l, τ'⟩
  · exact (ite_eq_right (el_st β k (!τ))).symm
  · exact RE_st R k l τ τ'

theorem RE_orth {R : Matrix A₀ A₀ ℝ} (hR : R * Rᵀ = 1) : RE (U := U) R * (RE R)ᵀ = 1 := by
  ext a b
  rw [mul_apply, one_apply, sum_ext]
  simp only [transpose_apply]
  rcases a with α | ⟨k, τ⟩ <;> rcases b with β | ⟨l, τ'⟩
  · show ∑ γ, RE R (el α) (el γ) * RE R (el β) (el γ) + ∑ k : U × Bool, RE R (el α) (st k.1 k.2) * RE R (el β) (st k.1 k.2) = _
    simp only [RE_el, RE_el_st, mul_zero, sum_const_zero, add_zero]
    have h := congrFun (congrFun hR α) β
    rw [mul_apply, one_apply] at h
    simp only [transpose_apply] at h
    rw [h]
    by_cases e : α = β
    · subst e; rw [ite_eq_left rfl]; exact (ite_eq_left rfl).symm
    · rw [ite_eq_right e]; refine (ite_eq_right ?_).symm; exact fun e' => e (el_inj e')
  · show ∑ γ, RE R (el α) (el γ) * RE R (st l τ') (el γ) + ∑ k : U × Bool, RE R (el α) (st k.1 k.2) * RE R (st l τ') (st k.1 k.2) = _
    simp only [RE_st_el, RE_el_st, mul_zero, zero_mul, sum_const_zero, add_zero]
    exact (ite_eq_right (el_st α l τ')).symm
  · show ∑ γ, RE R (st k τ) (el γ) * RE R (el β) (el γ) + ∑ j : U × Bool, RE R (st k τ) (st j.1 j.2) * RE R (el β) (st j.1 j.2) = _
    simp only [RE_st_el, RE_el_st, mul_zero, zero_mul, sum_const_zero, add_zero]
    exact (ite_eq_right (el_st β k τ).symm).symm
  · show ∑ γ, RE R (st k τ) (el γ) * RE R (st l τ') (el γ) + ∑ j : U × Bool, RE R (st k τ) (st j.1 j.2) * RE R (st l τ') (st j.1 j.2) = _
    simp only [RE_st_el, mul_zero, sum_const_zero, zero_add]
    simp only [hRE]
    rw [sum_eq_single (k, !τ)]
    · rw [ite_eq_left rfl]
      by_cases e : (k, τ) = (l, τ')
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        rw [ite_eq_left rfl]; refine Eq.trans ?_ (ite_eq_left rfl).symm; norm_num
      · have e' : (k, !τ) ≠ (l, !τ') := fun h => e (by
          obtain ⟨h1, h2⟩ := Prod.mk.inj h
          rw [h1, Bool.not_inj h2])
        rw [ite_eq_right (st_ne e'), mul_zero]; refine (ite_eq_right ?_).symm; exact st_ne e
    · intro j _ hj
      rw [ite_eq_right (st_ne (k := j.1) (τ := j.2) hj), zero_mul]
    · intro h; exact absurd (mem_univ _) h
end ext

/-! ### The symmetry of products and sums -/
section ph
variable {A : Type} [Fintype A] [DecidableEq A] {R : Matrix A A ℝ} {κ κ' : FreeAlgebra ℝ (A × A)}
theorem PHsym.mul (h : PHsym R κ) (h' : PHsym R κ') : PHsym R (κ * κ') := fun m _ _ c hc => by rw [map_mul, map_mul, h m c hc, h' m c hc]
theorem PHsym.add (h : PHsym R κ) (h' : PHsym R κ') : PHsym R (κ + κ') := fun m _ _ c hc => by rw [map_add, map_add, h m c hc, h' m c hc]
theorem PHsym.one : PHsym R 1 := fun m _ _ c hc => by rw [map_one, map_one]
theorem PHsym.sum {ι : Type} (s : Finset ι) {f : ι → FreeAlgebra ℝ (A × A)} (h : ∀ i, PHsym R (f i)) : PHsym R (∑ i ∈ s, f i) := fun m _ _ c hc => by
  rw [map_sum, map_sum]; exact sum_congr rfl fun i _ => h i m c hc
theorem PHsym.list {ι : Type} (l : List ι) {f : ι → FreeAlgebra ℝ (A × A)} (h : ∀ i, PHsym R (f i)) : PHsym R (l.map f).prod := by
  induction l with
  | nil => exact PHsym.one
  | cons i l ih => rw [List.map_cons, List.prod_cons]; exact (h i).mul ih
end ph

section path
variable {A₀ K J : Type} [Fintype A₀] [LinearOrder A₀] [Fintype K] [LinearOrder K] [Fintype J]

/-- An operator of the electrons as an operator of the block with storage. -/
def emb {U : Type} : FreeAlgebra ℝ (A₀ × A₀) →ₐ[ℝ] FreeAlgebra ℝ (Ext A₀ U × Ext A₀ U) :=
  FreeAlgebra.lift ℝ fun p => FreeAlgebra.ι ℝ ((el p.1, el p.2) : Ext A₀ U × Ext A₀ U)
/-- One electron of the contact orbital `j` is stored, or taken from the storage, at the place `k`. -/
def load {U : Type} (v : A₀ → ℝ) (k : U) : FreeAlgebra ℝ (Ext A₀ U × Ext A₀ U) :=
  ∑ α, v α • (FreeAlgebra.ι ℝ ((st k false, el α) : Ext A₀ U × Ext A₀ U) + FreeAlgebra.ι ℝ ((el α, st k true) : Ext A₀ U × Ext A₀ U))
/-- The storage at the place `k` is in its starting state. -/
def fil {U : Type} (k : U) : FreeAlgebra ℝ (Ext A₀ U × Ext A₀ U) :=
  (1 - FreeAlgebra.ι ℝ ((st k false, st k false) : Ext A₀ U × Ext A₀ U)) * FreeAlgebra.ι ℝ ((st k true, st k true) : Ext A₀ U × Ext A₀ U)
/-- **The evolution of one block** through the time steps `n ∈ K` (the product is written in the order of `K`). -/
def path (γ : K → FreeAlgebra ℝ (A₀ × A₀)) (ω : J → A₀ → ℝ) : FreeAlgebra ℝ (Ext A₀ (K × J) × Ext A₀ (K × J)) :=
  (((univ : Finset K).sort (· ≤ ·)).map fun n => (1 + ∑ j, load (ω j) ((n, j) : K × J)) * emb (γ n)).prod
    * ((univ : Finset (K × J)).toList.map fil).prod

variable {R : Matrix A₀ A₀ ℝ} {U : Type} [Fintype U]

section image
variable {m : Type} [Fintype m] [DecidableEq m] (c : Ext A₀ U → Matrix m m ℂ)
theorem im_el (α : A₀) : (∑ b, (RE (U := U) R (el α) b : ℂ) • (c b)ᴴ) = ∑ β, (R α β : ℂ) • (c (el β))ᴴ := by
  rw [sum_ext]; simp only [RE_el, RE_el_st, Complex.ofReal_zero, zero_smul, sum_const_zero, add_zero]
theorem im_st (k : U) (τ : Bool) : (∑ b, (RE (U := U) R (st k τ) b : ℂ) • (c b)ᴴ) = -(c (st k (!τ)))ᴴ := by
  rw [sum_eq_single (st k (!τ))]
  · rw [hRE, ite_eq_left rfl]; simp
  · intro b _ hb; rw [hRE, ite_eq_right hb]; simp
  · intro h; exact absurd (mem_univ _) h
end image

theorem ph_emb {γ : FreeAlgebra ℝ (A₀ × A₀)} (h : PHsym R γ) : PHsym (RE (U := U) R) (emb γ) := fun m _ _ c hc => by
  have h1 : ∀ c' : Ext A₀ U → Matrix m m ℂ, blk c' (emb γ) = blk (fun α => c' (el α)) γ := fun c' => by
    have h2 : (blk c').comp (emb (U := U)) = blk fun α : A₀ => c' (el α) := by
      ext p; simp [blk, emb]
    exact congrArg (fun f => f γ) h2
  rw [h1, h1]
  have h3 : CARf fun α : A₀ => c (el α) := ⟨fun α β => hc.cc _ _, fun α β => by
    rw [hc.cd]
    by_cases e : α = β
    · subst e; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right e]; refine ite_eq_right ?_; exact fun e' => e (el_inj e')⟩
  rw [← h m _ h3]
  exact congrArg (fun f => blk f γ) (funext fun α => im_el c α)

theorem ph_load {v : A₀ → ℝ} (hv : ∀ β, ∑ α, v α * R α β = v β) (k : U) : PHsym (RE (U := U) R) (load v k) := fun m _ _ c hc => by
  have an : ∀ a b : Ext A₀ U, a ≠ b → c a * (c b)ᴴ = -((c b)ᴴ * c a) := fun a b h => eq_neg_of_add_eq_zero_left (by rw [hc.cd, ite_eq_right h])
  have h1 : ∀ c' : Ext A₀ U → Matrix m m ℂ, blk c' (load v k) = ∑ α, (v α : ℂ) • ((c' (st k false))ᴴ * c' (el α) + (c' (el α))ᴴ * c' (st k true)) := fun c' => by
    unfold load
    rw [map_sum]
    refine sum_congr rfl fun α _ => ?_
    rw [map_smul, map_add, coe_smul']
    unfold blk; rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
  rw [h1, h1]
  simp only [im_el, im_st, Bool.not_false, Bool.not_true, conjTranspose_neg, conjTranspose_conjTranspose]
  have h2 : ∀ α, (v α : ℂ) • (-c (st k true) * ∑ β, (R α β : ℂ) • (c (el β))ᴴ + (∑ β, (R α β : ℂ) • (c (el β))ᴴ)ᴴ * -(c (st k false))ᴴ)
      = ∑ β, ((v α * R α β : ℝ) : ℂ) • ((c (st k false))ᴴ * c (el β) + (c (el β))ᴴ * c (st k true)) := fun α => by
    rw [conjTranspose_sum, mul_sum, sum_mul, ← sum_add_distrib, smul_sum]
    refine sum_congr rfl fun β _ => ?_
    rw [conjTranspose_smul, conjTranspose_conjTranspose, RCLike.star_def, Complex.conj_ofReal, mul_smul_comm, smul_mul_assoc, ← smul_add, smul_smul,
      ← Complex.ofReal_mul, neg_mul, mul_neg, an _ _ (el_st β k true).symm, an _ _ (el_st β k false), neg_neg, neg_neg, add_comm]
  rw [sum_congr rfl fun α _ => h2 α, sum_comm]
  refine sum_congr rfl fun β _ => ?_
  rw [← sum_smul, ← hv β]; congr 1; push_cast; rfl

theorem ph_fil (k : U) : PHsym (RE (U := U) R) (fil (A₀ := A₀) k) := fun m _ _ c hc => by
  have h1 : ∀ c' : Ext A₀ U → Matrix m m ℂ, blk c' (fil (A₀ := A₀) k) = (1 - (c' (st k false))ᴴ * c' (st k false)) * ((c' (st k true))ᴴ * c' (st k true)) := fun c' => by
    unfold fil; rw [map_mul, map_sub, map_one]; unfold blk; rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
  have h2 : ∀ a, c a * (c a)ᴴ = 1 - (c a)ᴴ * c a := fun a => by rw [eq_sub_iff_add_eq, hc.cd, ite_eq_left rfl]
  have an : ∀ a b : Ext A₀ U, a ≠ b → c a * (c b)ᴴ = -((c b)ᴴ * c a) := fun a b h => eq_neg_of_add_eq_zero_left (by rw [hc.cd, ite_eq_right h])
  have hne : (st k true : Ext A₀ U) ≠ st k false := st_ne (by simp)
  have hH : (c (st k true))ᴴ * (c (st k false))ᴴ = -((c (st k false))ᴴ * (c (st k true))ᴴ) := by
    rw [← conjTranspose_mul, hc.cc, conjTranspose_neg, conjTranspose_mul]
  have h3 : Commute ((c (st k true))ᴴ * c (st k true)) ((c (st k false))ᴴ * c (st k false)) :=
    (comm_of_anti hH (an _ _ hne)).mul_right (comm_of_anti (by rw [an _ _ hne.symm, neg_neg]) (hc.cc _ _))
  rw [h1, h1]
  simp only [im_st, Bool.not_false, Bool.not_true, conjTranspose_neg, conjTranspose_conjTranspose, neg_mul_neg, h2]
  rw [sub_sub_cancel]
  exact ((Commute.one_right _).sub_right h3).eq

theorem ph_path {γ : K → FreeAlgebra ℝ (A₀ × A₀)} (hγ : ∀ n, PHsym R (γ n)) {ω : J → A₀ → ℝ} (hω : ∀ j β, ∑ α, ω j α * R α β = ω j β) :
    PHsym (RE (U := K × J) R) (path γ ω) :=
  (PHsym.list _ fun n => (PHsym.one.add (PHsym.sum _ fun j => ph_load (hω j) _)).mul (ph_emb (hγ n))).mul (PHsym.list _ fun k => ph_fil k)

/-- **Gaussian domination for electrons in sliced time**, every gauge field `𝒜`, every complex source `h`, every number of steps. -/
theorem path_domination {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)] [Nonempty A₀] (hR : R * Rᵀ = 1) {γ : K → FreeAlgebra ℝ (A₀ × A₀)}
    (hγ : ∀ n, PHsym R (γ n)) {ω : J → A₀ → ℝ} (hω : ∀ j β, ∑ α, ω j α * R α β = ω j β) {g : K × J → ℝ} (hg : ∀ k, 0 < g k)
    {w : K × J → K × J → ℝ} (hw : ∀ k l, w l k = -w k l) (𝒜 : Bnd L → ℝ) (h : Bnd L → ℂ) :
    ‖SS st g w (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) sT (path γ ω) (dat 𝒜 h)‖
      ≤ Real.exp (Om g w / 2 * ∑ β, Complex.normSq (h β)) * ‖SS st g w (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) sT (path γ ω) (dat 0 0)‖ := by
  haveI : Nonempty (Ext A₀ (K × J)) := ‹Nonempty A₀›.map el
  have h1 := source_domination (Λ := Blk L) (m := st) hg hw (fun k l => st_ne (by simp)) (hRE R) (RE_orth hR) (ph_path hγ hω)
    (p := fun β : Bnd L => β.1) (q' := fun β => shift β.1 β.2) (s := sT) (fun k : Σ μ : Fin d, ZMod (2 * L μ) => cutT k.1 k.2) cutT_cov
    (d := dat 𝒜 h) (fun β => exp_unit _)
  have h2 : (dat (L := L) 0 0) = fun _ => (1, 0) := by funext β; simp [dat]
  rw [h2]; exact h1
end path
end EF
