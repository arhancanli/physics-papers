/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.Slot

/-!
# The projection on the starting state of the storage, many equal slots, and the trace
-/

open Matrix Finset
open scoped ComplexConjugate

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section proj
variable {M : Type} [Fintype M] [LinearOrder M]
/-- `(1 - n_i) n_j`. -/
def Pfe (i j : M) : Mat M := (1 - (a i)ᴴ * a i) * ((a j)ᴴ * a j)
theorem aa0 (i : M) : a i * a i = 0 := neg_self1 (a_a i i)
theorem aHaH0 (i : M) : (a i)ᴴ * (a i)ᴴ = 0 := by rw [← conjTranspose_mul, aa0, conjTranspose_zero]
theorem aaH1 (i : M) : a i * (a i)ᴴ = 1 - (a i)ᴴ * a i := by rw [a_aH, ite_eq_left rfl]
theorem Pfe_comm {i j : M} {X : Mat M} (h1 : a i * X = -(X * a i)) (h2 : (a i)ᴴ * X = -(X * (a i)ᴴ)) (h3 : a j * X = -(X * a j)) (h4 : (a j)ᴴ * X = -(X * (a j)ᴴ)) :
    Commute (Pfe i j) X := ((Commute.one_left _).sub_left (comm_of_anti h2 h1)).mul_left (comm_of_anti h4 h3)
theorem wa {i j : M} (h : i ≠ j) : a i * a j = -(a j * a i) ∧ a i * (a j)ᴴ = -((a j)ᴴ * a i) ∧ (a i)ᴴ * a j = -(a j * (a i)ᴴ) ∧ (a i)ᴴ * (a j)ᴴ = -((a j)ᴴ * (a i)ᴴ) :=
  ⟨wl_anti h false false, wl_anti h false true, wl_anti h true false, wl_anti h true true⟩
theorem Pfe_kill {i j : M} (h : i ≠ j) : a i * Pfe i j = 0 ∧ (a j)ᴴ * Pfe i j = 0 ∧ Pfe i j * (a i)ᴴ = 0 ∧ Pfe i j * a j = 0 := by
  obtain ⟨k1, k2⟩ := kill_alg (aa0 i) (aHaH0 i) (aaH1 i)
  obtain ⟨w1, w2, w3, w4⟩ := wa h
  obtain ⟨v1, v2, v3, v4⟩ := wa h.symm
  have c1 : Commute (1 - (a i)ᴴ * a i) (a j)ᴴ := (Commute.one_left _).sub_left (comm_of_anti w4 w2)
  have c2 : Commute ((a j)ᴴ * a j) (a i)ᴴ := comm_of_anti v4 v2
  unfold Pfe
  refine ⟨by rw [← mul_assoc, k1, zero_mul], by rw [← mul_assoc, ← c1.eq, mul_assoc, ← mul_assoc (a j)ᴴ (a j)ᴴ, aHaH0, zero_mul, mul_zero],
    by rw [mul_assoc, c2.eq, ← mul_assoc, k2, zero_mul], by rw [mul_assoc, mul_assoc, aa0, mul_zero, mul_zero]⟩
theorem Pfe_other {i j k : M} (h1 : i ≠ k) (h2 : j ≠ k) : Commute (Pfe i j) (a k) ∧ Commute (Pfe i j) (a k)ᴴ := by
  obtain ⟨w1, w2, w3, w4⟩ := wa h1
  obtain ⟨v1, v2, v3, v4⟩ := wa h2
  exact ⟨Pfe_comm w1 w3 v1 v3, Pfe_comm w2 w4 v2 v4⟩
end proj

section kill
variable {α m : Type} [Fintype m] [DecidableEq m]
theorem kill_left (l : List α) (g : α → Matrix m m ℂ) {X : Matrix m m ℂ} {a₀ : α} (h0 : X * g a₀ = 0) (hc : ∀ a, a ≠ a₀ → Commute (g a) X) (h : a₀ ∈ l) :
    X * (l.map g).prod = 0 := by
  classical
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    by_cases hb : b = a₀
    · rw [hb, h0, zero_mul]
    · rw [← (hc b hb).eq, mul_assoc, ih ((List.mem_cons.1 h).resolve_left (Ne.symm hb)), mul_zero]
theorem kill_right (l : List α) (g : α → Matrix m m ℂ) {X : Matrix m m ℂ} {a₀ : α} (h0 : g a₀ * X = 0) (hc : ∀ a, a ≠ a₀ → Commute (g a) X) (h : a₀ ∈ l) :
    (l.map g).prod * X = 0 := by
  classical
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc]
    by_cases hb : b = a₀
    · by_cases hl : a₀ ∈ l
      · rw [ih hl, mul_zero]
      · have : Commute (l.map g).prod X := (comm_list' g l fun c hc' => (hc c fun e => hl (e ▸ hc')).symm).symm
        rw [this.eq, hb, ← mul_assoc, h0, zero_mul]
    · rw [ih ((List.mem_cons.1 h).resolve_left (Ne.symm hb)), mul_zero]
end kill

section slots
variable {Λ A₀ U : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A₀] [LinearOrder A₀] [Fintype U]

/-- All storage in its starting state, as a block operator. -/
def filA (A₀ U : Type) [Fintype U] : FreeAlgebra ℝ (Ext A₀ U × Ext A₀ U) := ((univ : Finset U).toList.map (fil (A₀ := A₀))).prod
theorem blk_filP (x : Λ) (k : U) : blk (cB x) (fil (A₀ := A₀) k) = Pfe (toLex (x, st k false)) (toLex (x, st k true)) := by
  unfold fil; rw [map_mul, map_sub, map_one]; unfold blk; rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]; rfl

/-- **The projection on the starting state of the storage is `J J*`.** -/
theorem rho_fil : Rho Λ (filA A₀ U) = jE Λ A₀ U * (jE Λ A₀ U)ᴴ := by
  have hJ := jE_iso (Λ := Λ) (A₀ := A₀) (U := U)
  set J := jE Λ A₀ U
  let L := (univ : Finset Λ).toList.flatMap fun a => (univ : Finset U).toList.map fun b => (a, b)
  let G : Λ × U → Mat (Λ ×ₗ Ext A₀ U) := fun y => Pfe (toLex (y.1, st y.2 false)) (toLex (y.1, st y.2 true))
  have mL : ∀ y, y ∈ L := fun y => List.mem_flatMap.2 ⟨y.1, mem_toList.2 (mem_univ _), List.mem_map.2 ⟨y.2, mem_toList.2 (mem_univ _), rfl⟩⟩
  have e0 : Rho Λ (filA A₀ U) = (L.map G).prod := by
    rw [flat]; unfold Rho; congr 1
    refine List.map_congr_left fun x _ => ?_
    unfold filA; rw [map_list_prod, List.map_map]; congr 1
    exact List.map_congr_left fun k _ => blk_filP x k
  have ne2 : ∀ (x : Λ) (k : U), (toLex (x, st k false) : Λ ×ₗ Ext A₀ U) ≠ toLex (x, st k true) := fun x k e =>
    st_ne (by simp) (Prod.mk.inj (toLex.injective e)).2
  have neo : ∀ (y y0 : Λ × U) (τ τ' : Bool), y ≠ y0 → (toLex (y.1, st y.2 τ) : Λ ×ₗ Ext A₀ U) ≠ toLex (y0.1, st y0.2 τ') := fun y y0 τ τ' h e => h (by
    obtain ⟨e1, e2⟩ := Prod.mk.inj (toLex.injective e)
    exact Prod.ext e1 (Prod.mk.inj (Sum.inr_injective e2)).1)
  have nr : ∀ (x : Λ) (k : U) (τ : Bool), (toLex (x, st k τ) : Λ ×ₗ Ext A₀ U) ∉ Set.range (em (Λ := Λ) (A₀ := A₀) (U := U)) := fun x k τ ⟨i, hi⟩ =>
    el_st _ k τ (Prod.mk.inj (toLex.injective hi)).2
  have f1 : ∀ y, G y * J = J := fun y => by
    have a1 := hJ.emp _ (nr y.1 y.2 false) fun ⟨k, hk⟩ => st_ne (by simp) hk
    have a2 := hJ.ful _ (nr y.1 y.2 true) ⟨y.2, rfl⟩
    have a3 : (a (toLex (y.1, st y.2 true) : Λ ×ₗ Ext A₀ U))ᴴ * a (toLex (y.1, st y.2 true)) = 1 - a (toLex (y.1, st y.2 true)) * (a (toLex (y.1, st y.2 true)))ᴴ := by
      rw [aaH1, sub_sub_cancel]
    have a4 : (a (toLex (y.1, st y.2 true) : Λ ×ₗ Ext A₀ U))ᴴ * a (toLex (y.1, st y.2 true)) * J = J := by
      rw [a3, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, a2, Matrix.mul_zero, sub_zero]
    have a5 : (1 - (a (toLex (y.1, st y.2 false) : Λ ×ₗ Ext A₀ U))ᴴ * a (toLex (y.1, st y.2 false))) * J = J := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, a1, Matrix.mul_zero, sub_zero]
    show Pfe _ _ * J = J
    unfold Pfe
    rw [Matrix.mul_assoc, a4, a5]
  have FJ : (L.map G).prod * J = J := by
    induction L with
    | nil => simp
    | cons b l ih => rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, ih, f1 b]
  have k1 : ∀ (x : Λ) (k : U), a (toLex (x, st k false) : Λ ×ₗ Ext A₀ U) * (L.map G).prod = 0 := fun x k =>
    kill_left L G (a₀ := (x, k)) (Pfe_kill (ne2 x k)).1 (fun y hy => (Pfe_other (neo y (x, k) _ _ hy) (neo y (x, k) _ _ hy)).1) (mL _)
  have k2 : ∀ (x : Λ) (k : U), (a (toLex (x, st k true) : Λ ×ₗ Ext A₀ U))ᴴ * (L.map G).prod = 0 := fun x k =>
    kill_left L G (a₀ := (x, k)) (Pfe_kill (ne2 x k)).2.1 (fun y hy => (Pfe_other (neo y (x, k) _ _ hy) (neo y (x, k) _ _ hy)).2) (mL _)
  have k3 : ∀ (x : Λ) (k : U), (L.map G).prod * (a (toLex (x, st k false) : Λ ×ₗ Ext A₀ U))ᴴ = 0 := fun x k =>
    kill_right L G (a₀ := (x, k)) (Pfe_kill (ne2 x k)).2.2.1 (fun y hy => (Pfe_other (neo y (x, k) _ _ hy) (neo y (x, k) _ _ hy)).2) (mL _)
  have k4 : ∀ (x : Λ) (k : U), (L.map G).prod * a (toLex (x, st k true) : Λ ×ₗ Ext A₀ U) = 0 := fun x k =>
    kill_right L G (a₀ := (x, k)) (Pfe_kill (ne2 x k)).2.2.2 (fun y hy => (Pfe_other (neo y (x, k) _ _ hy) (neo y (x, k) _ _ hy)).1) (mL _)
  have cases : ∀ k : Λ ×ₗ Ext A₀ U, k ∉ Set.range (em (Λ := Λ) (A₀ := A₀) (U := U)) → ∃ x l τ, k = toLex (x, st l τ) := by
    rintro ⟨x, b⟩ hk
    rcases b with α | ⟨l, τ⟩
    · exact absurd ⟨toLex (x, α), rfl⟩ hk
    · exact ⟨x, l, τ, rfl⟩
  have gen : ∀ Z : Mat (Λ ×ₗ Ext A₀ U), (∀ x k, a (toLex (x, st k false) : Λ ×ₗ Ext A₀ U) * Z = 0) → (∀ x k, (a (toLex (x, st k true) : Λ ×ₗ Ext A₀ U))ᴴ * Z = 0) →
      J * Jᴴ * Z = Z := fun Z h1 h2 => ext_single fun ξ => by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    refine hJ.all _ (fun k hk hR => ?_) fun k hk hR => ?_
    · obtain ⟨x, l, τ, rfl⟩ := cases k hk
      cases τ
      · rw [mulVec_mulVec, h1, zero_mulVec]
      · exact absurd ⟨l, rfl⟩ hR
    · obtain ⟨x, l, τ, rfl⟩ := cases k hk
      cases τ
      · obtain ⟨k', hk'⟩ := hR; exact absurd hk' (st_ne (by simp))
      · rw [mulVec_mulVec, h2, zero_mulVec]
  have g2 : (L.map G).prod * (J * Jᴴ) = (L.map G).prod := by
    have h1 := gen ((L.map G).prod)ᴴ (fun x k => by rw [← conjTranspose_conjTranspose (a _), ← conjTranspose_mul, k3, conjTranspose_zero])
      fun x k => by rw [← conjTranspose_mul, k4, conjTranspose_zero]
    have h2 := congrArg conjTranspose h1
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose] at h2
  rw [e0, ← g2, ← Matrix.mul_assoc, FJ]

theorem Rho_mul {B : Type} [Fintype B] [LinearOrder B] (κ κ' : FreeAlgebra ℝ (B × B)) : Rho Λ (κ * κ') = Rho Λ κ * Rho Λ κ' := by
  unfold Rho
  rw [← mul_split _ (nodup_toList _) _ _ fun x x' h => blk_comm h _ _]
  congr 1; exact List.map_congr_left fun x _ => map_mul _ _ _
theorem Rho_one {B : Type} [Fintype B] [LinearOrder B] : Rho Λ (1 : FreeAlgebra ℝ (B × B)) = 1 := by
  unfold Rho; simp

variable {B : Type} [Fintype B] (g : U → ℝ) (w : U → U → ℝ) (p q' : B → Λ) (s : B → ℝ) (κ : FreeAlgebra ℝ (Ext A₀ U × Ext A₀ U)) (d : B → ℂ × ℂ)

/-- **The slot operator on the electrons.** -/
def Wop : Mat (Λ ×ₗ A₀) := TT (NormedSpace.exp (∑ i, Sk st g w (p i) (q' i) (s i) (d i)) * Rho Λ κ)

/-- The slot number `j`. -/
def fj {m : ℕ} (j : Fin m) : U → Fin m × U := fun k => (j, k)
/-- `m` equal slots, one after the other. -/
def κs (m : ℕ) : FreeAlgebra ℝ (Ext A₀ (Fin m × U) × Ext A₀ (Fin m × U)) := ((List.finRange m).map fun j => Fr (fb (fj j)) κ).prod
/-- The bonds of `m` slots. -/
def Ss (m : ℕ) : Mat (Λ ×ₗ Ext A₀ (Fin m × U)) := ∑ j : Fin m, ∑ i, Sk (fun k τ => st (fj j k) τ) g w (p i) (q' i) (s i) (d i)

theorem Fr_Fr {X Y Z : Type} (f : X → Y) (f' : Y → Z) (κ : FreeAlgebra ℝ (X × X)) : Fr f' (Fr f κ) = Fr (fun a => f' (f a)) κ := by
  have h : (Fr f').comp (Fr f) = Fr fun a => f' (f a) := by ext p; simp [Fr]
  exact congrArg (fun g => g κ) h

theorem Q2_sub {V : Type} [Fintype V] (f : U → V) : Q2 (Λ := Λ) (fun k τ => st (A₀ := A₀) (f k) τ) ≤ Q2 (st (A₀ := A₀)) := by
  unfold Q2
  refine Submodule.span_mono ?_
  rintro _ ⟨⟨⟨x, k, τ⟩, ⟨y, l, τ'⟩⟩, rfl⟩
  refine ⟨((x, f k, τ), (y, f l, τ')), ?_⟩
  cases τ <;> cases τ' <;> rfl

/-- Letters of other storage commute with a slot. -/
theorem rho_other {V V' : Type} [Fintype V] [Fintype V'] {f : U → V'} {f' : V → V'} (hd : ∀ k l, f k ≠ f' l) (κ : FreeAlgebra ℝ (Ext A₀ U × Ext A₀ U))
    {Y : Mat (Λ ×ₗ Ext A₀ V')} (hY : Y ∈ Q2 (fun k τ => st (A₀ := A₀) (f' k) τ)) : Commute (Rho Λ (Fr (fb f) κ)) Y := by
  have h1 : ∀ i : Λ × V × Bool, Commute (Rho Λ (Fr (fb f) κ)) (lt (fun k τ => st (A₀ := A₀) (f' k) τ) i) := by
    rintro ⟨y, l, τ⟩
    have hl : lt (fun k τ => st (A₀ := A₀) (f' k) τ) (y, l, τ) = wl (toLex (y, st (f' l) τ)) τ := by cases τ <;> rfl
    rw [hl]
    refine (comm_list' _ _ fun x _ => ?_).symm
    rw [blk_Fr]
    have ne : ∀ b : Ext A₀ U, (toLex (x, fb f b) : Λ ×ₗ Ext A₀ V') ≠ toLex (y, st (f' l) τ) := fun b e => by
      have e2 := (Prod.mk.inj (toLex.injective e)).2
      rcases b with α | ⟨k, σ⟩
      · exact el_st α (f' l) τ e2
      · exact hd k l (Prod.mk.inj (Sum.inr_injective e2)).1
    refine Commute.symm ?_
    induction κ using FreeAlgebra.induction with
    | grade0 t => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left _ _
    | grade1 p =>
      unfold blk; rw [FreeAlgebra.lift_ι_apply]
      exact comm_of_anti (wl_anti (ne p.1) true τ) (wl_anti (ne p.2) false τ)
    | mul κ κ' h1 h2 => rw [map_mul]; exact h1.mul_left h2
    | add κ κ' h1 h2 => rw [map_add]; exact h1.add_left h2
  unfold Q2 at hY
  induction hY using Submodule.span_induction with
  | mem Y hy => obtain ⟨i, rfl⟩ := hy; exact (h1 _).mul_right (h1 _)
  | zero => exact Commute.zero_right _
  | add Y Z _ _ h h' => exact h.add_right h'
  | smul c Y _ h => exact h.smul_right c

/-- **`m` equal slots give the `m`-th power.** -/
theorem slots (m : ℕ) : TT (NormedSpace.exp (Ss (A₀ := A₀) g w p q' s d m) * Rho Λ (κs κ m)) = Wop g w p q' s κ d ^ m := by
  induction m with
  | zero =>
    have h1 : Ss (Λ := Λ) (A₀ := A₀) g w p q' s d 0 = 0 := by unfold Ss; simp
    have h2 : κs κ 0 = 1 := by unfold κs; simp
    rw [h1, h2, NormedSpace.exp_zero, Rho_one, one_mul, pow_zero]
    unfold TT; rw [Matrix.mul_one]; exact jE_iso.iso
  | succ m ih =>
    let f : U → Fin (m + 1) × U := fj 0
    let f' : Fin m × U → Fin (m + 1) × U := fun k => (k.1.succ, k.2)
    have hf : Function.Injective f := fun a b h => (Prod.mk.inj h).2
    have hf' : Function.Injective f' := fun a b h => Prod.ext (Fin.succ_injective _ (Prod.mk.inj h).1) (Prod.mk.inj h).2
    have hd : ∀ k l, f k ≠ f' l := fun k l h => (Fin.succ_ne_zero l.1) (Prod.mk.inj h).1.symm
    have hκ : κs κ (m + 1) = Fr (fb f) κ * Fr (fb f') (κs κ m) := by
      unfold κs
      rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map, map_list_prod, List.map_map]
      congr 2
      refine List.map_congr_left fun j _ => ?_
      show Fr (fb (fj j.succ)) κ = Fr (fb f') (Fr (fb (fj j)) κ)
      rw [Fr_Fr]
      refine congrArg (fun h => Fr h κ) (funext fun b => ?_)
      rcases b with α | ⟨k, τ⟩ <;> rfl
    set S0 := ∑ i, Sk (fun k τ => st (A₀ := A₀) (f k) τ) g w (p i) (q' i) (s i) (d i) with hS0
    set S1 := ∑ j : Fin m, ∑ i, Sk (fun k τ => st (A₀ := A₀) (f' (fj j k)) τ) g w (p i) (q' i) (s i) (d i) with hS1
    have hS : Ss g w p q' s d (m + 1) = S0 + S1 := by unfold Ss; rw [Fin.sum_univ_succ]; rfl
    have hm : ∀ k l : Fin (m + 1) × U, (st k false : Ext A₀ (Fin (m + 1) × U)) ≠ st l true := fun k l => st_ne (by simp)
    have m0 : S0 ∈ Q2 (Λ := Λ) (st (A₀ := A₀)) := Submodule.sum_mem _ fun i _ => Q2_sub f (Sk_mem g w _ _ _ _)
    have m1' : S1 ∈ Q2 (Λ := Λ) (fun k τ => st (A₀ := A₀) (f' k) τ) := Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun i _ => by
      have h1 : Q2 (Λ := Λ) (fun k τ => st (A₀ := A₀) (f' (fj j k)) τ) ≤ Q2 (fun k τ => st (A₀ := A₀) (f' k) τ) := by
        unfold Q2; refine Submodule.span_mono ?_
        rintro _ ⟨⟨⟨x, k, τ⟩, ⟨y, l, τ'⟩⟩, rfl⟩
        refine ⟨((x, fj j k, τ), (y, fj j l, τ')), ?_⟩
        cases τ <;> cases τ' <;> rfl
      exact h1 (Sk_mem g w _ _ _ _)
    have m1 : S1 ∈ Q2 (Λ := Λ) (st (A₀ := A₀)) := Q2_sub f' m1'
    have c1 : Commute (Rho Λ (Fr (fb f) κ)) (NormedSpace.exp S1) := exp_inter (rho_other hd κ m1').eq
    obtain ⟨I, hI⟩ := exists_iso (fm_inj (Λ := Λ) (A₀ := A₀) hf) Full
    obtain ⟨I', hI'⟩ := exists_iso (fm_inj (Λ := Λ) (A₀ := A₀) hf') Full
    have e1 : NormedSpace.exp (Ss g w p q' s d (m + 1)) * Rho Λ (κs κ (m + 1))
        = (NormedSpace.exp S0 * Rho Λ (Fr (fb f) κ)) * (NormedSpace.exp S1 * Rho Λ (Fr (fb f') (κs κ m))) := by
      rw [hS, hκ, Rho_mul, Matrix.exp_add_of_commute _ _ (Q2_comm hm m0 m1)]
      calc _ = NormedSpace.exp S0 * (NormedSpace.exp S1 * Rho Λ (Fr (fb f) κ)) * Rho Λ (Fr (fb f') (κs κ m)) := by simp only [mul_assoc]
        _ = _ := by rw [← c1.eq]; simp only [mul_assoc]
    have e2 := two_seg hf hf' hd hI hI' ((Int.exp (Int.sum univ fun i => int_Sk hI id g w (p i) (q' i) (s i) (d i))).mul (int_Rho hI κ))
      ((Int.exp (Int.sum univ fun j => Int.sum univ fun i => int_Sk hI' (fj j) g w (p i) (q' i) (s i) (d i))).mul (int_Rho hI' (κs κ m)))
    rw [e1]
    refine Eq.trans e2 ?_
    rw [pow_succ', ← ih]; rfl
end slots
end EF
