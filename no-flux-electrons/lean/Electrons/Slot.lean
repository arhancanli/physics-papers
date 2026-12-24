/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.SubFock
import Electrons.TimeOrder

/-!
# The slot operator on the electrons, and the trace over many equal slots

`jE`: the electrons as the states of electrons + storage in which the storage is in its starting state (`Electrons/SubFock.lean`).
`Wop κ d = J* ( exp (∑_b Sk_b (d b)) ∏_x κ_x ) J`: an operator on the ELECTRONS, for one slot with any one-block operator `κ`.
* `two_seg`: for two consecutive groups of storage modes the operator is the product;
* `slots`: `m` equal slots give `Wop ^ m`; `trace_slots`: the trace over electrons and storage of the paper is `Tr (Wop ^ m)`, a trace over the electrons.
* `pow_domination`: `|Tr W(d)^m| ≤ exp (m Ω/2 ∑ |h|²) |Tr W(1,0)^m|`.
-/

open Matrix Finset
open scoped ComplexConjugate

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

/-! ### Intertwining -/
section int
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
/-- `X I = I Y` and `I* X = Y I*`: `X` maps the image of `I` to itself and acts there as `Y`. -/
def Int (I : Matrix m n ℂ) (X : Matrix m m ℂ) (Y : Matrix n n ℂ) : Prop := X * I = I * Y ∧ Iᴴ * X = Y * Iᴴ
variable {I : Matrix m n ℂ} {X X' : Matrix m m ℂ} {Y Y' : Matrix n n ℂ}
theorem Int.one : Int I 1 1 := ⟨by rw [Matrix.one_mul, Matrix.mul_one], by rw [Matrix.one_mul, Matrix.mul_one]⟩
theorem Int.mul (h : Int I X Y) (h' : Int I X' Y') : Int I (X * X') (Y * Y') :=
  ⟨by rw [Matrix.mul_assoc, h'.1, ← Matrix.mul_assoc, h.1, Matrix.mul_assoc], by rw [← Matrix.mul_assoc, h.2, Matrix.mul_assoc, h'.2, Matrix.mul_assoc]⟩
theorem Int.add (h : Int I X Y) (h' : Int I X' Y') : Int I (X + X') (Y + Y') :=
  ⟨by rw [Matrix.add_mul, h.1, h'.1, Matrix.mul_add], by rw [Matrix.mul_add, h.2, h'.2, Matrix.add_mul]⟩
theorem Int.sub (h : Int I X Y) (h' : Int I X' Y') : Int I (X - X') (Y - Y') :=
  ⟨by rw [Matrix.sub_mul, h.1, h'.1, Matrix.mul_sub], by rw [Matrix.mul_sub, h.2, h'.2, Matrix.sub_mul]⟩
theorem Int.neg (h : Int I X Y) : Int I (-X) (-Y) := ⟨by rw [Matrix.neg_mul, h.1, Matrix.mul_neg], by rw [Matrix.mul_neg, h.2, Matrix.neg_mul]⟩
theorem Int.smul (c : ℂ) (h : Int I X Y) : Int I (c • X) (c • Y) :=
  ⟨by rw [Matrix.smul_mul, h.1, Matrix.mul_smul], by rw [Matrix.mul_smul, h.2, Matrix.smul_mul]⟩
theorem Int.sum {α : Type} (s : Finset α) {X : α → Matrix m m ℂ} {Y : α → Matrix n n ℂ} (h : ∀ i, Int I (X i) (Y i)) : Int I (∑ i ∈ s, X i) (∑ i ∈ s, Y i) :=
  ⟨by rw [Matrix.sum_mul, Matrix.mul_sum]; exact sum_congr rfl fun i _ => (h i).1, by rw [Matrix.sum_mul, Matrix.mul_sum]; exact sum_congr rfl fun i _ => (h i).2⟩
theorem Int.list {α : Type} (l : List α) {X : α → Matrix m m ℂ} {Y : α → Matrix n n ℂ} (h : ∀ i, Int I (X i) (Y i)) : Int I (l.map X).prod (l.map Y).prod := by
  induction l with
  | nil => exact Int.one
  | cons i l ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]; exact (h i).mul ih
theorem exp_rect {X : Matrix m m ℂ} {Y : Matrix n n ℂ} (h : X * I = I * Y) : NormedSpace.exp X * I = I * NormedSpace.exp Y := by
  ext i j
  refine exp_rel X Y ⟨⟨fun Z => (Z * I) i j, fun Z Z' => by rw [Matrix.add_mul, Matrix.add_apply]⟩, fun c Z => by
      show ((c • Z) * I) i j = c * (Z * I) i j
      rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]⟩
    ⟨⟨fun Z => (I * Z) i j, fun Z Z' => by rw [Matrix.mul_add, Matrix.add_apply]⟩, fun c Z => by
      show (I * (c • Z)) i j = c * (I * Z) i j
      rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]⟩ fun k => ?_
  show (X ^ k * I) i j = (I * Y ^ k) i j
  have h1 : X ^ k * I = I * Y ^ k := by
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
    | succ k ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  rw [h1]
theorem Int.exp (h : Int I X Y) : Int I (NormedSpace.exp X) (NormedSpace.exp Y) := by
  refine ⟨exp_rect h.1, ?_⟩
  have h1 := congrArg conjTranspose h.2
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at h1
  have h2 := congrArg conjTranspose (exp_rect h1)
  rwa [conjTranspose_mul, conjTranspose_mul, Matrix.exp_conjTranspose, Matrix.exp_conjTranspose, conjTranspose_conjTranspose, conjTranspose_conjTranspose] at h2
end int

section adj
variable {M1 M2 : Type} [Fintype M1] [LinearOrder M1] [Fintype M2] [LinearOrder M2] {ι : M1 → M2} {R : M2 → Prop} {I : Matrix (Finset M2) (Finset M1) ℂ}
theorem Iso.int_a (h : Iso ι R I) (i : M1) : Int I (a (ι i)) (a i) := ⟨h.an i, by
  have h1 := congrArg conjTranspose (h.cr i)
  rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose] at h1⟩
theorem Iso.int_aH (h : Iso ι R I) (i : M1) : Int I (a (ι i))ᴴ (a i)ᴴ := ⟨h.cr i, by
  have h1 := congrArg conjTranspose (h.an i)
  rwa [conjTranspose_mul, conjTranspose_mul] at h1⟩
end adj

/-- Composition of two embeddings. -/
theorem Iso.comp {M1 M2 M3 : Type} [Fintype M1] [LinearOrder M1] [Fintype M2] [LinearOrder M2] [Fintype M3] [LinearOrder M3] {ι : M1 → M2} {κ : M2 → M3}
    {R : M2 → Prop} {S : M3 → Prop} {I : Matrix (Finset M2) (Finset M1) ℂ} {I' : Matrix (Finset M3) (Finset M2) ℂ} (h : Iso ι R I) (h' : Iso κ S I')
    (hκ : Function.Injective κ) (hRS : ∀ k, S (κ k) ↔ R k) : Iso (κ ∘ ι) S (I' * I) := by
  have adj : ∀ i, I'ᴴ * a (κ i) = a i * I'ᴴ ∧ I'ᴴ * (a (κ i))ᴴ = (a i)ᴴ * I'ᴴ := fun i => by
    have h1 := congrArg conjTranspose (h'.cr i); have h2 := congrArg conjTranspose (h'.an i)
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose] at h1
    rw [conjTranspose_mul, conjTranspose_mul] at h2
    exact ⟨h1, h2⟩
  refine ⟨?_, fun i => ?_, fun i => ?_, fun k hk hS => ?_, fun k hk hS => ?_, fun v h1 h2 => ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc I'ᴴ, h'.iso, Matrix.one_mul, h.iso]
  · show a (κ (ι i)) * (I' * I) = I' * I * a i
    rw [← Matrix.mul_assoc, h'.an, Matrix.mul_assoc, h.an, Matrix.mul_assoc]
  · show (a (κ (ι i)))ᴴ * (I' * I) = I' * I * (a i)ᴴ
    rw [← Matrix.mul_assoc, h'.cr, Matrix.mul_assoc, h.cr, Matrix.mul_assoc]
  · by_cases hk' : k ∈ Set.range κ
    · obtain ⟨j, rfl⟩ := hk'
      rw [← Matrix.mul_assoc, h'.an, Matrix.mul_assoc, h.emp j (fun ⟨i, hi⟩ => hk ⟨i, by rw [← hi]; rfl⟩) fun hR => hS ((hRS j).2 hR), Matrix.mul_zero]
    · rw [← Matrix.mul_assoc, h'.emp k hk' hS, Matrix.zero_mul]
  · by_cases hk' : k ∈ Set.range κ
    · obtain ⟨j, rfl⟩ := hk'
      rw [← Matrix.mul_assoc, h'.cr, Matrix.mul_assoc, h.ful j (fun ⟨i, hi⟩ => hk ⟨i, by rw [← hi]; rfl⟩) ((hRS j).1 hS), Matrix.mul_zero]
    · rw [← Matrix.mul_assoc, h'.ful k hk' hS, Matrix.zero_mul]
  · have e1 : I' *ᵥ (I'ᴴ *ᵥ v) = v := h'.all v (fun k hk hS => h1 k (fun ⟨i, hi⟩ => hk ⟨ι i, hi⟩) hS) fun k hk hS => h2 k (fun ⟨i, hi⟩ => hk ⟨ι i, hi⟩) hS
    have e2 : I *ᵥ (Iᴴ *ᵥ (I'ᴴ *ᵥ v)) = I'ᴴ *ᵥ v := by
      refine h.all _ (fun k hk hR => ?_) fun k hk hR => ?_
      · rw [mulVec_mulVec, ← (adj k).1, ← mulVec_mulVec, h1 _ (fun ⟨i, hi⟩ => hk ⟨i, hκ hi⟩) fun hS => hR ((hRS k).1 hS), mulVec_zero]
      · rw [mulVec_mulVec, ← (adj k).2, ← mulVec_mulVec, h2 _ (fun ⟨i, hi⟩ => hk ⟨i, hκ hi⟩) ((hRS k).2 hR), mulVec_zero]
    rw [conjTranspose_mul, ← mulVec_mulVec, ← mulVec_mulVec, e2, e1]

/-! ### Blocks with storage: change of the storage -/
section maps
variable {Λ A₀ U V : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A₀] [LinearOrder A₀] [Fintype U] [Fintype V]

/-- The electrons stay, the storage modes are renamed. -/
def fb (f : U → V) : Ext A₀ U → Ext A₀ V := Sum.map id fun k => (f k.1, k.2)
theorem fb_el (f : U → V) (α : A₀) : fb f (el α) = el α := rfl
theorem fb_st (f : U → V) (k : U) (τ : Bool) : fb (A₀ := A₀) f (st k τ) = st (f k) τ := rfl
theorem fb_inj {f : U → V} (hf : Function.Injective f) : Function.Injective (fb (A₀ := A₀) f) :=
  Sum.map_injective.2 ⟨Function.injective_id, fun a b h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext (hf h1) h2⟩
/-- The same for the lattice. -/
def fm (f : U → V) (i : Λ ×ₗ Ext A₀ U) : Λ ×ₗ Ext A₀ V := toLex ((ofLex i).1, fb f (ofLex i).2)
theorem fm_inj {f : U → V} (hf : Function.Injective f) : Function.Injective (fm (Λ := Λ) (A₀ := A₀) f) := fun a b h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj (toLex.injective h)
  exact ofLex.injective (Prod.ext h1 (fb_inj hf h2))
/-- The electron modes. -/
def em (i : Λ ×ₗ A₀) : Λ ×ₗ Ext A₀ U := toLex ((ofLex i).1, el (ofLex i).2)
theorem em_inj : Function.Injective (em (Λ := Λ) (A₀ := A₀) (U := U)) := fun a b h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj (toLex.injective h)
  exact ofLex.injective (Prod.ext h1 (el_inj h2))
/-- The storage modes that are full at the start. -/
def Full (i : Λ ×ₗ Ext A₀ U) : Prop := ∃ k, (ofLex i).2 = st k true
theorem Full_fm (f : U → V) (i : Λ ×ₗ Ext A₀ U) : Full (fm f i) ↔ Full i := by
  obtain ⟨x, b⟩ := i
  constructor
  · rintro ⟨k, hk⟩
    rcases b with α | ⟨k', τ⟩
    · exact absurd hk (el_st α k true)
    · have h1 := Sum.inr_injective hk
      exact ⟨k', congrArg (Sum.inr : U × Bool → A₀ ⊕ (U × Bool)) (Prod.ext rfl (Prod.mk.inj h1).2)⟩
  · rintro ⟨k, hk⟩; exact ⟨f k, by show fb f b = _; rw [show b = st k true from hk]; rfl⟩

/-- Renaming in a block operator. -/
def Fr {A B : Type} (f : A → B) : FreeAlgebra ℝ (A × A) →ₐ[ℝ] FreeAlgebra ℝ (B × B) := FreeAlgebra.lift ℝ fun p => FreeAlgebra.ι ℝ (f p.1, f p.2)
theorem blk_Fr {A B m : Type} [Fintype m] [DecidableEq m] (f : A → B) (c : B → Matrix m m ℂ) (κ : FreeAlgebra ℝ (A × A)) : blk c (Fr f κ) = blk (fun α => c (f α)) κ := by
  have h2 : (blk c).comp (Fr f) = blk fun α => c (f α) := by ext p; simp [blk, Fr]
  exact congrArg (fun g => g κ) h2

theorem PHsym_Fr {R : Matrix A₀ A₀ ℝ} {f : U → V} (hf : Function.Injective f) {κ : FreeAlgebra ℝ (Ext A₀ U × Ext A₀ U)} (h : PHsym (RE R) κ) :
    PHsym (RE R) (Fr (fb f) κ) := fun m _ _ c hc => by
  rw [blk_Fr, blk_Fr]
  have h3 : CARf fun α : Ext A₀ U => c (fb f α) := ⟨fun α β => hc.cc _ _, fun α β => by
    rw [hc.cd]
    by_cases e : α = β
    · subst e; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right e, ite_eq_right fun e' => e (fb_inj hf e')]⟩
  rw [← h m _ h3]
  refine congrArg (fun g => blk g κ) (funext fun b => ?_)
  rcases b with α | ⟨k, τ⟩
  · exact (im_el (R := R) c α).trans (im_el (R := R) (fun b => c (fb f b)) α).symm
  · exact (im_st (R := R) c (f k) τ).trans (im_st (R := R) (fun b => c (fb f b)) k τ).symm

variable {I : Matrix (Finset (Λ ×ₗ Ext A₀ V)) (Finset (Λ ×ₗ Ext A₀ U)) ℂ} {f : U → V} {S : Λ ×ₗ Ext A₀ V → Prop} (h : Iso (fm f) S I)
include h
theorem int_blk (x : Λ) (κ : FreeAlgebra ℝ (Ext A₀ U × Ext A₀ U)) : Int I (blk (cB x) (Fr (fb f) κ)) (blk (cB x) κ) := by
  rw [blk_Fr]
  induction κ using FreeAlgebra.induction with
  | grade0 t => rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, coe_smul', coe_smul']; exact Int.one.smul _
  | grade1 p =>
    unfold blk; rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    exact (h.int_aH (toLex (x, p.1))).mul (h.int_a (toLex (x, p.2)))
  | mul κ κ' h1 h2 => rw [map_mul, map_mul]; exact h1.mul h2
  | add κ κ' h1 h2 => rw [map_add, map_add]; exact h1.add h2
theorem int_Rho (κ : FreeAlgebra ℝ (Ext A₀ U × Ext A₀ U)) : Int I (Rho Λ (Fr (fb f) κ)) (Rho Λ κ) := Int.list _ fun x => int_blk h x κ
theorem int_bm (x : Λ) (k : U) : Int I (bm st x (f k)) (bm st x k) := h.int_a (toLex (x, st k false))
theorem int_bp (x : Λ) (k : U) : Int I (bp st x (f k)) (bp st x k) := h.int_aH (toLex (x, st k true))
theorem int_Sk {T : Type} [Fintype T] (r : T → U) (g : T → ℝ) (w : T → T → ℝ) (x y : Λ) (s : ℝ) (v : ℂ × ℂ) :
    Int I (Sk (fun k τ => st (f (r k)) τ) g w x y s v) (Sk (fun k τ => st (r k) τ) g w x y s v) := by
  have bm' : ∀ x k, Int I (bm (fun k τ => st (A₀ := A₀) (f (r k)) τ) x k) (bm (fun k τ => st (A₀ := A₀) (r k) τ) x k) := fun x k => int_bm h x (r k)
  have bp' : ∀ x k, Int I (bp (fun k τ => st (A₀ := A₀) (f (r k)) τ) x k) (bp (fun k τ => st (A₀ := A₀) (r k) τ) x k) := fun x k => int_bp h x (r k)
  have dm : ∀ x, Int I (Dm (fun k τ => st (A₀ := A₀) (f (r k)) τ) w x) (Dm (fun k τ => st (r k) τ) w x) := fun x =>
    (Int.sum _ fun k => Int.sum _ fun l => ((bm' x k).mul (bm' x l)).smul _).smul _
  have dp : ∀ x, Int I (Dp (fun k τ => st (A₀ := A₀) (f (r k)) τ) w x) (Dp (fun k τ => st (r k) τ) w x) := fun x =>
    ((Int.sum _ fun k => Int.sum _ fun l => ((bp' x k).mul (bp' x l)).smul _).smul _).neg
  have hop : ∀ u : ℂ, Int I (hh (fun k τ => st (A₀ := A₀) (f (r k)) τ) g u x y) (hh (fun k τ => st (r k) τ) g u x y) := fun u =>
    Int.sum _ fun k => ((((bp' x k).mul (bm' y k)).smul _).add (((bp' y k).mul (bm' x k)).smul _)).smul _
  exact (((hop _).smul _).neg).add ((((dm x).sub ((dm y).smul _)).smul _).add (((dp x).sub ((dp y).smul _)).smul _))
end maps

/-! ### The slot operator -/
section slot
variable {Λ A₀ U : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A₀] [LinearOrder A₀] [Fintype U]

theorem exists_jE (Λ A₀ U : Type) [Fintype Λ] [LinearOrder Λ] [Fintype A₀] [LinearOrder A₀] [Fintype U] :
    ∃ J, Iso (em (Λ := Λ) (A₀ := A₀) (U := U)) Full J := exists_iso em_inj Full
/-- The electrons with the storage in its starting state. -/
def jE (Λ A₀ U : Type) [Fintype Λ] [LinearOrder Λ] [Fintype A₀] [LinearOrder A₀] [Fintype U] : Matrix (Finset (Λ ×ₗ Ext A₀ U)) (Finset (Λ ×ₗ A₀)) ℂ :=
  Classical.choose (exists_jE Λ A₀ U)
theorem jE_iso : Iso (em (Λ := Λ) (A₀ := A₀) (U := U)) Full (jE Λ A₀ U) := Classical.choose_spec (exists_jE Λ A₀ U)

/-- `J* X J`. -/
def TT (X : Mat (Λ ×ₗ Ext A₀ U)) : Mat (Λ ×ₗ A₀) := (jE Λ A₀ U)ᴴ * X * jE Λ A₀ U

variable {V V' : Type} [Fintype V] [Fintype V']
theorem jE_comp {f : U → V} (hf : Function.Injective f) {I : Matrix (Finset (Λ ×ₗ Ext A₀ V)) (Finset (Λ ×ₗ Ext A₀ U)) ℂ} (h : Iso (fm f) Full I) :
    Iso (em (Λ := Λ) (A₀ := A₀) (U := V)) Full (I * jE Λ A₀ U) := by
  have h1 := (jE_iso (Λ := Λ) (A₀ := A₀) (U := U)).comp h (fm_inj hf) (Full_fm f)
  have e : fm f ∘ em (Λ := Λ) (A₀ := A₀) (U := U) = em := funext fun i => rfl
  rwa [e] at h1

/-- An operator on some of the storage gives the same electron operator, whatever other storage there is. -/
theorem TT_int {f : U → V} (hf : Function.Injective f) {I : Matrix (Finset (Λ ×ₗ Ext A₀ V)) (Finset (Λ ×ₗ Ext A₀ U)) ℂ} (h : Iso (fm f) Full I)
    {X : Mat (Λ ×ₗ Ext A₀ V)} {Y : Mat (Λ ×ₗ Ext A₀ U)} (hXY : Int I X Y) : TT X = TT Y := by
  have h1 := jE_comp hf h
  obtain ⟨z, hz, h2⟩ := iso_unique h1 jE_iso
  unfold TT
  rw [h2, conjTranspose_smul, conjTranspose_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, RCLike.star_def, hz, one_smul]
  have h3 : X * I = I * Y := hXY.1
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc X, h3, Matrix.mul_assoc I, Matrix.mul_assoc, ← Matrix.mul_assoc Iᴴ, h.iso, Matrix.one_mul, Matrix.mul_assoc]

/-- **Two groups of storage modes**: the electron operator is the product. -/
theorem two_seg {f : U → V'} {f' : V → V'} (hf : Function.Injective f) (hf' : Function.Injective f') (hd : ∀ k l, f k ≠ f' l)
    {I : Matrix (Finset (Λ ×ₗ Ext A₀ V')) (Finset (Λ ×ₗ Ext A₀ U)) ℂ} (h : Iso (fm f) Full I)
    {I' : Matrix (Finset (Λ ×ₗ Ext A₀ V')) (Finset (Λ ×ₗ Ext A₀ V)) ℂ} (h' : Iso (fm f') Full I')
    {X X' : Mat (Λ ×ₗ Ext A₀ V')} {Y : Mat (Λ ×ₗ Ext A₀ U)} {Y' : Mat (Λ ×ₗ Ext A₀ V)} (hX : Int I X Y) (hX' : Int I' X' Y') : TT (X * X') = TT Y * TT Y' := by
  have h1 := jE_comp hf h
  have h1' := jE_comp hf' h'
  obtain ⟨z, hz, h2⟩ := iso_unique h1 h1'
  obtain ⟨y, hy, h3⟩ := iso_unique h1 jE_iso
  set J := jE Λ A₀ U with hJ
  set J' := jE Λ A₀ V with hJ'
  -- the two subspaces meet in the electrons
  have adj : ∀ i, Iᴴ * a (fm f i) = a i * Iᴴ ∧ Iᴴ * (a (fm f i))ᴴ = (a i)ᴴ * Iᴴ := fun i => ⟨(h.int_a i).2, (h.int_aH i).2⟩
  have out : ∀ k : Λ ×ₗ Ext A₀ U, k ∉ Set.range (em (Λ := Λ) (A₀ := A₀) (U := U)) → fm f k ∉ Set.range (fm (Λ := Λ) (A₀ := A₀) f') := by
    rintro ⟨x, b⟩ hk ⟨⟨y, b'⟩, e⟩
    obtain ⟨-, e2⟩ := Prod.mk.inj (toLex.injective e)
    rcases b with α | ⟨k, τ⟩
    · exact hk ⟨toLex (x, α), rfl⟩
    · rcases b' with α' | ⟨k', τ'⟩
      · exact Sum.inl_ne_inr e2
      · exact hd k k' (Prod.mk.inj (Sum.inr_injective e2)).1.symm
  have meet : Iᴴ * I' = z • (J * J'ᴴ) := by
    have e1 : J * (Jᴴ * (Iᴴ * I')) = Iᴴ * I' := ext_single fun ξ => by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      refine jE_iso.all _ (fun k hk hR => ?_) fun k hk hR => ?_
      · have z1 : a k * (Iᴴ * I') = 0 := calc
          a k * (Iᴴ * I') = a k * Iᴴ * I' := (Matrix.mul_assoc _ _ _).symm
          _ = Iᴴ * a (fm f k) * I' := congrArg (· * I') (adj k).1.symm
          _ = Iᴴ * (a (fm f k) * I') := Matrix.mul_assoc _ _ _
          _ = 0 := by rw [h'.emp _ (out k hk) fun hS => hR ((Full_fm f k).1 hS), Matrix.mul_zero]
        rw [mulVec_mulVec, z1, zero_mulVec]
      · have z1 : (a k)ᴴ * (Iᴴ * I') = 0 := calc
          (a k)ᴴ * (Iᴴ * I') = (a k)ᴴ * Iᴴ * I' := (Matrix.mul_assoc _ _ _).symm
          _ = Iᴴ * (a (fm f k))ᴴ * I' := congrArg (· * I') (adj k).2.symm
          _ = Iᴴ * ((a (fm f k))ᴴ * I') := Matrix.mul_assoc _ _ _
          _ = 0 := by rw [h'.ful _ (out k hk) ((Full_fm f k).2 hR), Matrix.mul_zero]
        rw [mulVec_mulVec, z1, zero_mulVec]
    have e2 : (I * J)ᴴ * I' = z • J'ᴴ := by
      have e3 : I * J = conj z • (I' * J') := by rw [h2, smul_smul, hz, one_smul]
      rw [e3, conjTranspose_smul, RCLike.star_def, Complex.conj_conj, Matrix.smul_mul, conjTranspose_mul, Matrix.mul_assoc, h'.iso, Matrix.mul_one]
    rw [← e1, ← Matrix.mul_assoc Jᴴ, ← conjTranspose_mul, e2, Matrix.mul_smul]
  have h4 : Y * Iᴴ = Iᴴ * X := hX.2.symm
  have h5 : X' * I' = I' * Y' := hX'.1
  have h6 : jE Λ A₀ V' = (y * conj z) • (I' * J') := by rw [h3, h2, smul_smul, mul_assoc, hz, mul_one]
  unfold TT
  calc (jE Λ A₀ V')ᴴ * (X * X') * jE Λ A₀ V' = (y • (I * J))ᴴ * (X * X') * ((y * conj z) • (I' * J')) := by rw [← h3, ← h6]
    _ = (conj y * (y * conj z)) • (Jᴴ * (Iᴴ * X) * (X' * I') * J') := by
        rw [conjTranspose_smul, conjTranspose_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, RCLike.star_def]
        simp only [Matrix.mul_assoc]
    _ = conj z • (Jᴴ * Y * (Iᴴ * I') * Y' * J') := by
        rw [← h4, h5, ← mul_assoc (conj y), hy, one_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [meet, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul, hz, one_smul]; simp only [Matrix.mul_assoc]; rfl
end slot
end EF
