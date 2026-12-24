/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.LocalOperators
import Electrons.SlotBound

/-!
# Insertions in one slot: they are local, bounded, and factorise

`𝒯 X = J* X R J` (`R` = evolution of all blocks) for polynomials `X` in the storage letters, `w₀ = 𝒯 1`.
* `T_mul`: if `X` belongs to the blocks `V`, `X'` to the others and `T w₀ = 𝒯 X`, then `𝒯 (X X') = T 𝒯 X'`;
* `sym_loc`: for a product of an even number of letters of `V`: `𝒯 X = T w₀`, `T` local at `V`, `‖T‖ ≤ (b⁴)^(N |V|) a^(number of letters)`;
* `W V p X c`: `X` is a combination of products of letters of `V`, `p` holds for the numbers of letters, `c` bounds `∑ |coefficient| a^(number of letters)`;
  `W_exp`: the exponential of a quadratic `X` minus 1.
-/

open Matrix Finset
open scoped ComplexConjugate Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section general
variable {Λ A : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A] [LinearOrder A]

/-- An even operator of `Z` commutes with every letter at another point. -/
theorem Loc_letter {Z : Finset Λ} {F : Mat (Λ ×ₗ A)} (hF : Loc Z F) {y : Λ} (hy : y ∉ Z) (β : A) :
    Commute F (a (toLex (y, β))) ∧ Commute F (a (toLex (y, β)))ᴴ := by
  have key : ∀ c : Mat (Λ ×ₗ A), P * c = -(c * P) → (∀ x ∈ Z, ∀ α : A, a (toLex (x, α)) * c = -(c * a (toLex (x, α))) ∧ (a (toLex (x, α)))ᴴ * c = -(c * (a (toLex (x, α)))ᴴ)) →
      Commute F c := fun c hc hx => by
    have h1 : Commute F (P * c) := hF.1 _ fun x hxZ α => by
      obtain ⟨h1, h2⟩ := hx x hxZ α
      have p1 := P_a (toLex (x, α) : Λ ×ₗ A)
      have p2 := P_aH (toLex (x, α) : Λ ×ₗ A)
      constructor
      · show a _ * (P * c) = P * c * a _
        calc a (toLex (x, α)) * (P * c) = -(P * a (toLex (x, α))) * c := by rw [p1, neg_neg, mul_assoc]
          _ = -(P * (a (toLex (x, α)) * c)) := by rw [neg_mul, mul_assoc]
          _ = _ := by rw [h1, mul_neg, neg_neg, mul_assoc]
      · show (a _)ᴴ * (P * c) = P * c * (a _)ᴴ
        calc (a (toLex (x, α)))ᴴ * (P * c) = -(P * (a (toLex (x, α)))ᴴ) * c := by rw [p2, neg_neg, mul_assoc]
          _ = -(P * ((a (toLex (x, α)))ᴴ * c)) := by rw [neg_mul, mul_assoc]
          _ = _ := by rw [h2, mul_neg, neg_neg, mul_assoc]
    have h2 := hF.2.mul_right h1
    rwa [← mul_assoc, P_sq, one_mul] at h2
  have hne : ∀ x ∈ Z, ∀ α : A, (toLex (x, α) : Λ ×ₗ A) ≠ toLex (y, β) := fun x hx α e => hy ((Prod.mk.inj (toLex.injective e)).1 ▸ hx)
  refine ⟨key _ (P_a _) fun x hx α => ⟨a_a _ _, ?_⟩, key _ (P_aH _) fun x hx α => ⟨?_, ?_⟩⟩
  · have h := a_aH (toLex (y, β) : Λ ×ₗ A) (toLex (x, α)); rw [ite_eq_right (Ne.symm (hne x hx α)), zero_sub] at h; rw [h, neg_neg]
  · have h := a_aH (toLex (x, α) : Λ ×ₗ A) (toLex (y, β)); rwa [ite_eq_right (hne x hx α), zero_sub] at h
  · rw [← conjTranspose_mul, a_a, conjTranspose_neg, conjTranspose_mul]

theorem blk_loc (x : Λ) (κ : FreeAlgebra ℝ (A × A)) : Loc {x} (blk (cB x) κ : Mat (Λ ×ₗ A)) := by
  induction κ using FreeAlgebra.induction with
  | grade0 t => rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, coe_smul']; exact (Loc.one _).smul _
  | grade1 p =>
    unfold blk; rw [FreeAlgebra.lift_ι_apply]
    refine ⟨fun G hG => (hG x (mem_singleton_self x) p.1).2.mul_left (hG x (mem_singleton_self x) p.2).1, ?_⟩
    show (a _)ᴴ * a _ * P = P * ((a _)ᴴ * a _)
    rw [← mul_assoc, P_aH, mul_assoc, ← neg_eq_iff_eq_neg.2 (P_a (toLex (x, p.2) : Λ ×ₗ A)), mul_neg, neg_mul, mul_assoc]
  | mul κ κ' h h' => rw [map_mul]; exact h.mul h'
  | add κ κ' h h' => rw [map_add, ← sub_neg_eq_add]; exact h.sub h'.neg

theorem Loc.list {ι : Type} {Z : Finset Λ} (l : List ι) {F : ι → Mat (Λ ×ₗ A)} (h : ∀ i ∈ l, Loc Z (F i)) : Loc Z (l.map F).prod := by
  induction l with
  | nil => exact Loc.one _
  | cons i l ih => rw [List.map_cons, List.prod_cons]; exact (h i List.mem_cons_self).mul (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem prod_filter' {ι m : Type} [Fintype m] [DecidableEq m] (p : ι → Prop) [DecidablePred p] (g : ι → Matrix m m ℂ) (h : ∀ i j, p i → ¬ p j → Commute (g j) (g i))
    (l : List ι) : (l.map g).prod = ((l.filter fun i => p i).map g).prod * ((l.filter fun i => ¬ p i).map g).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    by_cases hi : p i
    · have f1 : ((i :: l).filter fun i => p i) = i :: l.filter fun i => p i := List.filter_cons_of_pos (by simpa using hi)
      have f2 : ((i :: l).filter fun i => ¬ p i) = l.filter fun i => ¬ p i := List.filter_cons_of_neg (by simpa using hi)
      rw [f1, f2, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih, mul_assoc]
    · have hc : Commute (g i) ((l.filter fun i => p i).map g).prod := by
        have : ∀ l' : List ι, (∀ j ∈ l', p j) → Commute (g i) (l'.map g).prod := fun l' hl' => comm_list' g l' fun j hj => h j i (hl' j hj) hi
        exact this _ fun j hj => by simpa using (List.mem_filter.1 hj).2
      have f1 : ((i :: l).filter fun i => p i) = l.filter fun i => p i := List.filter_cons_of_neg (by simpa using hi)
      have f2 : ((i :: l).filter fun i => ¬ p i) = i :: l.filter fun i => ¬ p i := List.filter_cons_of_pos (by simpa using hi)
      rw [f1, f2, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih, ← mul_assoc, hc.eq, mul_assoc]

theorem idem_list {ι m : Type} [Fintype m] [DecidableEq m] (g : ι → Matrix m m ℂ) (h : ∀ i j, Commute (g i) (g j)) (h2 : ∀ i, g i * g i = g i) (l : List ι) :
    (l.map g).prod * (l.map g).prod = (l.map g).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons]
    have hc : Commute (g i) (l.map g).prod := comm_list' g l fun j _ => h i j
    calc g i * (l.map g).prod * (g i * (l.map g).prod) = g i * ((l.map g).prod * g i) * (l.map g).prod := by simp only [mul_assoc]
      _ = g i * g i * ((l.map g).prod * (l.map g).prod) := by rw [← hc.eq]; simp only [mul_assoc]
      _ = _ := by rw [h2, ih]

/-- The product of one factor per block of `V`. -/
def RV (κ : FreeAlgebra ℝ (A × A)) (V : Finset Λ) : Mat (Λ ×ₗ A) := (((univ : Finset Λ).toList.filter fun x => x ∈ V).map fun x => blk (cB x) κ).prod
theorem Rho_split (κ : FreeAlgebra ℝ (A × A)) (V : Finset Λ) : Rho Λ κ = RV κ V * RV κ Vᶜ := by
  unfold Rho RV
  have h := prod_filter' (fun x => x ∈ V) (fun x : Λ => blk (cB x) κ) (fun i j hi hj => blk_comm (fun e => hj (show j ∈ V by rw [e]; exact hi)) _ _) (univ : Finset Λ).toList
  have e : ((univ : Finset Λ).toList.filter fun x => x ∈ Vᶜ) = (univ : Finset Λ).toList.filter fun x => ¬ x ∈ V := List.filter_congr fun x _ => by simp
  rw [h, e]
theorem RV_loc (κ : FreeAlgebra ℝ (A × A)) (V : Finset Λ) : Loc V (RV κ V : Mat (Λ ×ₗ A)) :=
  Loc.list _ fun x hx => (blk_loc x κ).mono (singleton_subset_iff.2 (by simpa using (List.mem_filter.1 hx).2))

theorem a_norm (i : Λ ×ₗ A) : ‖(a i : Mat (Λ ×ₗ A))‖ ≤ 1 := by
  have h1 : ((a i : Mat (Λ ×ₗ A))ᴴ * a i)ᴴ = (a i)ᴴ * a i := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have h0 : (a i : Mat (Λ ×ₗ A)) * a i = 0 := neg_self1 (a_a i i)
  have h2 : ((a i : Mat (Λ ×ₗ A))ᴴ * a i) * ((a i)ᴴ * a i) = (a i)ᴴ * a i := by
    have h := a_aH i i
    rw [ite_eq_left rfl] at h
    calc (a i : Mat (Λ ×ₗ A))ᴴ * a i * ((a i)ᴴ * a i) = (a i)ᴴ * (a i * (a i)ᴴ) * a i := by simp only [mul_assoc]
      _ = (a i)ᴴ * a i - (a i)ᴴ * (a i)ᴴ * (a i * a i) := by rw [h]; noncomm_ring
      _ = _ := by rw [h0, mul_zero, sub_zero]
  have h3 := Matrix.l2_opNorm_conjTranspose_mul_self ((a i : Mat (Λ ×ₗ A))ᴴ * a i)
  rw [h1, h2] at h3
  have h4 := Matrix.l2_opNorm_conjTranspose_mul_self (a i : Mat (Λ ×ₗ A))
  have h5 : ‖(a i : Mat (Λ ×ₗ A))ᴴ * a i‖ ≤ 1 := by nlinarith [norm_nonneg ((a i : Mat (Λ ×ₗ A))ᴴ * a i)]
  nlinarith [norm_nonneg (a i : Mat (Λ ×ₗ A))]
end general

section slot
variable {Λ A₀ J : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A₀] [LinearOrder A₀] [Fintype J] [LinearOrder J] {N : ℕ}
  (ω : J → A₀ → ℝ) (c0 : FreeAlgebra ℝ (A₀ × A₀))

/-- The insertion of storage letters in one slot. -/
def TR (X : Mat (Λ ×ₗ Ext A₀ (Fin N × J))) : Mat (Λ ×ₗ A₀) := TT (X * Rho Λ (κsl ω c0 N))

/-- **What belongs to different blocks factorises.** -/
theorem TT_fac {V : Finset Λ} {F F' : Mat (Λ ×ₗ Ext A₀ (Fin N × J))} (hF : Loc V F) (hF' : Loc Vᶜ F') : TT (F * F') = TT F * TT F' := by
  have hJ := (jE_iso (Λ := Λ) (A₀ := A₀) (U := Fin N × J)).iso
  have hr := rho_fil (Λ := Λ) (A₀ := A₀) (U := Fin N × J)
  rw [Rho_split _ V] at hr
  unfold TT
  set I := jE Λ A₀ (Fin N × J)
  set E := RV (Λ := Λ) (filA A₀ (Fin N × J)) V
  set E' := RV (Λ := Λ) (filA A₀ (Fin N × J)) Vᶜ
  have he : ∀ W, RV (Λ := Λ) (filA A₀ (Fin N × J)) W * RV (filA A₀ (Fin N × J)) W = RV (filA A₀ (Fin N × J)) W := fun W => by
    have e1 : ∀ x : Λ, blk (cB x) (filA A₀ (Fin N × J)) = ((univ : Finset (Fin N × J)).toList.map fun k => f1 (A₀ := A₀) x k).prod := fun x => by
      unfold filA; rw [map_list_prod, List.map_map]; congr 1
      exact List.map_congr_left fun k _ => blk_fil x k
    unfold RV; simp only [e1]
    refine idem_list _ (fun x y => ?_) (fun x => idem_list _ (fun k k' => f1_f1 _ _ _ _) (fun k => f1_sq _ _) _) _
    exact comm_list' _ _ fun k _ => (comm_list' _ _ fun k' _ => f1_f1 _ _ _ _).symm
  have heV : E * E = E := he V
  have heV' : E' * E' = E' := he Vᶜ
  have c1 : Commute E E' := Loc_comm disjoint_compl_right (RV_loc _ _) (RV_loc _ _)
  have h1 : E * I = I := by
    have h2 : E * E' * I = I := by rw [hr, Matrix.mul_assoc, hJ, Matrix.mul_one]
    calc E * I = E * (E * E' * I) := by rw [h2]
      _ = E * E * E' * I := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [heV, h2]
  have h1' : Iᴴ * E' = Iᴴ := by
    have h2 : Iᴴ * (E * E') = Iᴴ := by rw [hr, ← Matrix.mul_assoc, hJ, Matrix.one_mul]
    calc Iᴴ * E' = Iᴴ * (E * E') * E' := by rw [h2]
      _ = Iᴴ * (E * (E' * E')) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [heV', h2]
  have c2 : Commute F E' := Loc_comm disjoint_compl_right hF (RV_loc _ _)
  have c3 : Commute E F' := Loc_comm disjoint_compl_right (RV_loc _ _) hF'
  symm
  calc Iᴴ * F * I * (Iᴴ * F' * I) = Iᴴ * (F * (I * Iᴴ) * F') * I := by simp only [Matrix.mul_assoc]
    _ = Iᴴ * (F * E' * (E * F')) * I := by rw [← hr, c1.eq]; simp only [Matrix.mul_assoc]
    _ = Iᴴ * E' * (F * F') * (E * I) := by rw [c2.eq, c3.eq]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, h1']

theorem TR_split {V : Finset Λ} {Y Y' : Mat (Λ ×ₗ Ext A₀ (Fin N × J))} (hY : Loc V Y) (hY' : Loc Vᶜ Y') :
    TR ω c0 (Y * Y') = TT (Y * RV (κsl ω c0 N) V) * TT (Y' * RV (κsl ω c0 N) Vᶜ) := by
  have h : Commute (RV (κsl ω c0 N) V) Y' := Loc_comm disjoint_compl_right (RV_loc _ _) hY'
  have e : Y * Y' * Rho Λ (κsl ω c0 N) = Y * RV (κsl ω c0 N) V * (Y' * RV (κsl ω c0 N) Vᶜ) := by
    rw [Rho_split _ V]
    calc Y * Y' * (RV (κsl ω c0 N) V * RV (κsl ω c0 N) Vᶜ) = Y * (Y' * RV (κsl ω c0 N) V) * RV (κsl ω c0 N) Vᶜ := by simp only [mul_assoc]
      _ = _ := by rw [← h.eq]; simp only [mul_assoc]
  unfold TR
  rw [e, TT_fac (hY.mul (RV_loc _ _)) (hY'.mul (RV_loc _ _))]

theorem T_alg {n : Type} [Fintype n] [DecidableEq n] (A B C D T w1 : Matrix n n ℂ) (hw : C * B * w1 = 1) (hT : A * B = T * (C * B)) : A * D = T * (C * D) := by
  have h1 : w1 * C * B = 1 := by rw [mul_assoc]; exact mul_eq_one_comm.1 hw
  have h2 : B * (w1 * C) = 1 := mul_eq_one_comm.1 h1
  have h3 : A = T * C := by
    calc A = A * B * (w1 * C) := by rw [mul_assoc, h2, mul_one]
      _ = T * C * (B * (w1 * C)) := by rw [hT]; simp only [mul_assoc]
      _ = _ := by rw [h2, mul_one]
  rw [h3, mul_assoc]

theorem T_mul {V : Finset Λ} {X X' : Mat (Λ ×ₗ Ext A₀ (Fin N × J))} (hX : Loc V X) (hX' : Loc Vᶜ X') {T w1 : Mat (Λ ×ₗ A₀)}
    (hw : TR ω c0 (1 : Mat (Λ ×ₗ Ext A₀ (Fin N × J))) * w1 = 1) (hT : TR ω c0 X = T * TR ω c0 (1 : Mat (Λ ×ₗ Ext A₀ (Fin N × J)))) :
    TR ω c0 (X * X') = T * TR ω c0 X' := by
  have k1 : TR ω c0 (1 : Mat (Λ ×ₗ Ext A₀ (Fin N × J))) = TT (RV (κsl ω c0 N) V) * TT (RV (κsl ω c0 N) Vᶜ) := by
    have := TR_split ω c0 (Loc.one (A := Ext A₀ (Fin N × J)) V) (Loc.one Vᶜ); simpa only [one_mul] using this
  have k2 : TR ω c0 X = TT (X * RV (κsl ω c0 N) V) * TT (RV (κsl ω c0 N) Vᶜ) := by
    have := TR_split ω c0 hX (Loc.one Vᶜ); simpa only [one_mul, mul_one] using this
  have k3 : TR ω c0 X' = TT (RV (κsl ω c0 N) V) * TT (X' * RV (κsl ω c0 N) Vᶜ) := by
    have := TR_split ω c0 (Loc.one V) hX'; simpa only [one_mul] using this
  rw [TR_split ω c0 hX hX', k3]
  rw [k1] at hw hT
  rw [k2] at hT
  exact T_alg _ _ _ _ _ _ hw hT

/-! ### The sorted products as operators of the electrons -/
variable {c0}
theorem int_blk' {A m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {I : Matrix m n ℂ} {c : A → Matrix m m ℂ} {c' : A → Matrix n n ℂ}
    (h : ∀ α, Int I (c α) (c' α)) (h' : ∀ α, Int I (c α)ᴴ (c' α)ᴴ) (κ : FreeAlgebra ℝ (A × A)) : Int I (blk c κ) (blk c' κ) := by
  induction κ using FreeAlgebra.induction with
  | grade0 t => rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, coe_smul', coe_smul']; exact Int.one.smul _
  | grade1 p => unfold blk; rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]; exact (h' _).mul (h _)
  | mul κ κ' h h' => rw [map_mul, map_mul]; exact h.mul h'
  | add κ κ' h h' => rw [map_add, map_add]; exact h.add h'

def gE (c0 : FreeAlgebra ℝ (A₀ × A₀)) (x : Λ) : Mat (Λ ×ₗ A₀) := blk (cB x) c0
def oE (x : Λ) (j : J) (τ : Bool) : Mat (Λ ×ₗ A₀) := ∑ α, (ω j α : ℂ) • wl (toLex (x, α)) τ
def qE (i : Fin N × Λ) (s : J ×ₗ Bool) : Mat (Λ ×ₗ A₀) := if (ofLex s).2 then -oE ω i.2 (ofLex s).1 true else oE ω i.2 (ofLex s).1 false
def Qe (c0 : FreeAlgebra ℝ (A₀ × A₀)) (l : List (Fin N × Λ)) (z : Fin N × Λ → Finset (J ×ₗ Bool)) : Mat (Λ ×ₗ A₀) :=
  (l.map fun i => gE c0 i.2 * Qo (qE ω) i (z i) * gE c0 i.2).prod

theorem TT_Qp (l : List (Fin N × Λ)) (z : Fin N × Λ → Finset (J ×ₗ Bool)) : TT (Qp ω c0 l z) = Qe ω c0 l z := by
  have hJ := jE_iso (Λ := Λ) (A₀ := A₀) (U := Fin N × J)
  have h1 : ∀ (i : Λ ×ₗ A₀) (τ : Bool), Int (jE Λ A₀ (Fin N × J)) (wl (em i) τ) (wl i τ) := fun i τ => by
    cases τ
    · exact hJ.int_a i
    · exact hJ.int_aH i
  have h2 : ∀ i : Fin N × Λ, Int (jE Λ A₀ (Fin N × J)) (gS (fun _ => c0) i) (gE c0 i.2) := fun i => by
    have e : gS (J := J) (fun _ : Fin N => c0) i = blk (fun α : A₀ => cB i.2 (el α)) c0 := by
      have h : (blk (cB i.2)).comp (emb (U := Fin N × J)) = blk fun α : A₀ => cB i.2 (el α) := by ext p; simp [blk, emb]
      exact congrArg (fun f => f c0) h
    rw [e]; exact int_blk' (fun α => h1 (toLex (i.2, α)) false) (fun α => h1 (toLex (i.2, α)) true) c0
  have h3 : ∀ (x : Λ) (j : J) (τ : Bool), Int (jE Λ A₀ (Fin N × J)) (ob ω x j τ) (oE ω x j τ) := fun x j τ =>
    Int.sum _ fun α => (h1 (toLex (x, α)) τ).smul _
  have h4 : ∀ (i : Fin N × Λ) (s : J ×ₗ Bool), Int (jE Λ A₀ (Fin N × J)) (qS ω i s) (qE ω i s) := fun i s => by
    unfold qS qE; split_ifs
    · exact (h3 _ _ _).neg
    · exact h3 _ _ _
  have h5 : Int (jE Λ A₀ (Fin N × J)) (Qp ω c0 l z) (Qe ω c0 l z) := by
    unfold Qp Qe
    refine Int.list l fun i => ((h2 i).mul ?_).mul (h2 i)
    unfold Qo; split_ifs
    · exact Int.one
    · exact Int.sum _ fun s => h4 i s
    · have := (Int.one (I := jE Λ A₀ (Fin N × J))).sub Int.one; rwa [sub_self, sub_self] at this
  unfold TT; rw [Matrix.mul_assoc, h5.1, ← Matrix.mul_assoc, hJ.iso, Matrix.one_mul]

/-- What is assumed of the step operator `c` of one block and of the contact orbitals. -/
structure Sl (ω : J → A₀ → ℝ) (c0 : FreeAlgebra ℝ (A₀ × A₀)) (ri : Λ → Mat (Λ ×ₗ A₀)) (b q : ℝ) : Prop where
  i1 : ∀ x, gE c0 x * ri x = 1
  i2 : ∀ x, ri x * gE c0 x = 1
  b1 : 1 ≤ b
  g : ∀ x, ‖(gE c0 x : Mat (Λ ×ₗ A₀))‖ ≤ b
  r : ∀ x, ‖ri x‖ ≤ b
  q0 : 0 < q
  hq : ∀ j, ∑ α, |ω j α| ≤ q

variable {ω} {ri : Λ → Mat (Λ ×ₗ A₀)} {b q : ℝ} (hs : Sl ω c0 ri b q)
include hs

theorem Qe_inv (l : List (Fin N × Λ)) : ∃ w1, Qe ω c0 l (fun _ => ∅) * w1 = 1 ∧ w1 * Qe ω c0 l (fun _ => ∅) = 1 := by
  induction l with
  | nil => exact ⟨1, by unfold Qe; simp, by unfold Qe; simp⟩
  | cons i l ih =>
    obtain ⟨w1, h1, h2⟩ := ih
    have e : Qe ω c0 (i :: l) (fun _ => ∅) = gE c0 i.2 * gE c0 i.2 * Qe ω c0 l (fun _ => ∅) := by
      show gE c0 i.2 * Qo (qE ω) i ∅ * gE c0 i.2 * _ = _
      have : Qo (qE (A₀ := A₀) ω) i ∅ = 1 := by unfold Qo; rw [card_empty, ite_eq_left rfl]
      rw [this, mul_one]; rfl
    refine ⟨w1 * (ri i.2 * ri i.2), ?_, ?_⟩
    · rw [e]
      calc _ = gE c0 i.2 * (gE c0 i.2 * (Qe ω c0 l (fun _ => ∅) * w1) * ri i.2) * ri i.2 := by simp only [mul_assoc]
        _ = 1 := by rw [h1, mul_one, hs.i1, mul_one, hs.i1]
    · rw [e]
      calc _ = w1 * (ri i.2 * (ri i.2 * gE c0 i.2) * gE c0 i.2) * Qe ω c0 l (fun _ => ∅) := by simp only [mul_assoc]
        _ = 1 := by rw [hs.i2, mul_one, hs.i2, mul_one, h2]

theorem oE_norm (x : Λ) (j : J) (τ : Bool) : ‖(oE ω x j τ : Mat (Λ ×ₗ A₀))‖ ≤ q := by
  unfold oE
  refine ((norm_sum_le _ _).trans (sum_le_sum fun α _ => ?_)).trans (hs.hq j)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  cases τ
  · exact a_norm _
  · show ‖(a _)ᴴ‖ ≤ 1; rw [Matrix.l2_opNorm_conjTranspose]; exact a_norm _

theorem Qe_fac {V : Finset Λ} (z : Fin N × Λ → Finset (J ×ₗ Bool)) (hz : ∀ i, (z i).Nonempty → i.2 ∈ V) (l : List (Fin N × Λ)) :
    ∃ T : Mat (Λ ×ₗ A₀), Qe ω c0 l z = T * Qe ω c0 l (fun _ => ∅) ∧
      (∀ G : Mat (Λ ×ₗ A₀), (∀ x ∈ V, ∀ α : A₀, Commute (a (toLex (x, α))) G ∧ Commute (a (toLex (x, α)))ᴴ G) → Commute T G) ∧
      P * T = (-1 : ℂ) ^ (l.map fun i => (z i).card).sum • (T * P) ∧
      ‖T‖ ≤ (b ^ 4) ^ (l.filter fun i => i.2 ∈ V).length * q ^ (l.map fun i => (z i).card).sum := by
  have gl : ∀ x, Loc {x} (gE c0 x : Mat (Λ ×ₗ A₀)) := fun x => blk_loc x c0
  have rl : ∀ x, Loc {x} (ri x) := fun x => (gl x).inv (hs.i2 x) (hs.i1 x)
  have b0 : 0 ≤ b := zero_le_one.trans hs.b1
  induction l with
  | nil =>
    refine ⟨1, by unfold Qe; simp, fun G _ => Commute.one_left _, by simp, ?_⟩
    have := (Bd_norm (Bd_one (Λ := Λ) (A := A₀))).1
    simpa using this
  | cons i l ih =>
    obtain ⟨T, t1, t2, t3, t4⟩ := ih
    have e : ∀ z, Qe ω c0 (i :: l) z = gE c0 i.2 * Qo (qE ω) i (z i) * gE c0 i.2 * Qe ω c0 l z := fun _ => rfl
    have q0 : Qo (qE (A₀ := A₀) ω) i ∅ = 1 := by unfold Qo; rw [card_empty, ite_eq_left rfl]
    by_cases hi : i.2 ∈ V
    · -- a step of a block of `V`
      have qc : ∀ G : Mat (Λ ×ₗ A₀), (∀ x ∈ V, ∀ α : A₀, Commute (a (toLex (x, α))) G ∧ Commute (a (toLex (x, α)))ᴴ G) → Commute (Qo (qE ω) i (z i)) G := fun G hG => by
        have ho : ∀ j τ, Commute (oE ω i.2 j τ) G := fun j τ => by
         unfold oE
         exact Commute.sum_left _ _ _ fun α _ => Commute.smul_left (by
          cases τ
          · exact (hG _ hi α).1
          · exact (hG _ hi α).2) _
        unfold Qo; split_ifs
        · exact Commute.one_left _
        · refine Commute.sum_left _ _ _ fun s _ => ?_
          unfold qE; split_ifs
          · exact (ho _ _).neg_left
          · exact ho _ _
        · exact Commute.zero_left _
      have qp : P * Qo (qE ω) i (z i) = (-1 : ℂ) ^ (z i).card • (Qo (qE (A₀ := A₀) ω) i (z i) * P) := by
        have ho : ∀ j τ, P * oE ω i.2 j τ = -(oE (A₀ := A₀) ω i.2 j τ * P) := fun j τ => by
          unfold oE; rw [mul_sum, sum_mul, ← sum_neg_distrib]
          refine sum_congr rfl fun α _ => ?_
          rw [mul_smul_comm, smul_mul_assoc, ← smul_neg]; congr 1
          cases τ
          · exact P_a _
          · exact P_aH _
        have hq' : ∀ s, P * qE ω i s = -(qE (A₀ := A₀) ω i s * P) := fun s => by
          unfold qE; split_ifs
          · rw [mul_neg, ho, neg_mul]
          · exact ho _ _
        unfold Qo; split_ifs with h h
        · rw [h, pow_zero, one_smul, one_mul, mul_one]
        · rw [h, pow_one, neg_one_smul, mul_sum, sum_mul, ← sum_neg_distrib]; exact sum_congr rfl fun s _ => hq' s
        · rw [mul_zero, zero_mul, smul_zero]
      have qn : ‖Qo (qE (A₀ := A₀) ω) i (z i)‖ ≤ q ^ (z i).card := by
        unfold Qo; split_ifs with h h
        · rw [h, pow_zero]; exact (Bd_norm (Bd_one (Λ := Λ) (A := A₀))).1
        · obtain ⟨s, hs'⟩ := card_eq_one.1 h
          rw [h, pow_one, hs', sum_singleton]
          unfold qE; split_ifs
          · rw [norm_neg]; exact oE_norm hs _ _ _
          · exact oE_norm hs _ _ _
        · rw [norm_zero]; exact pow_nonneg hs.q0.le _
      have hV : {i.2} ⊆ V := singleton_subset_iff.2 hi
      refine ⟨gE c0 i.2 * Qo (qE ω) i (z i) * gE c0 i.2 * T * ri i.2 * ri i.2, ?_, fun G hG => ?_, ?_, ?_⟩
      · rw [e, e, t1, q0, mul_one]
        calc _ = gE c0 i.2 * Qo (qE ω) i (z i) * gE c0 i.2 * T * Qe ω c0 l (fun _ => ∅) := by simp only [mul_assoc]
          _ = gE c0 i.2 * Qo (qE ω) i (z i) * gE c0 i.2 * T * (ri i.2 * (ri i.2 * gE c0 i.2) * gE c0 i.2) * Qe ω c0 l (fun _ => ∅) := by rw [hs.i2, mul_one, hs.i2, mul_one]
          _ = _ := by simp only [mul_assoc]
      · have g1 := ((gl i.2).mono hV).1 G hG
        have r1 := ((rl i.2).mono hV).1 G hG
        exact ((((g1.mul_left (qc G hG)).mul_left g1).mul_left (t2 G hG)).mul_left r1).mul_left r1
      · have g1 : P * gE c0 i.2 = gE c0 i.2 * P := ((gl i.2).2).eq.symm
        have r1 : P * ri i.2 = ri i.2 * P := ((rl i.2).2).eq.symm
        have e1 : ∀ X Y Z : Mat (Λ ×ₗ A₀), ∀ c d : ℂ, P * X = c • (X * P) → P * Y = d • (Y * P) → P * (X * Y) = (c * d) • (X * Y * P) := fun X Y Z c d hX hY => by
          rw [← mul_assoc, hX, smul_mul_assoc, mul_assoc, hY, mul_smul_comm, smul_smul, mul_assoc]
        have g2 : P * gE c0 i.2 = (1 : ℂ) • (gE c0 i.2 * P) := by rw [one_smul, g1]
        have r2 : P * ri i.2 = (1 : ℂ) • (ri i.2 * P) := by rw [one_smul, r1]
        have h := e1 _ _ 1 _ _ (e1 _ _ 1 _ _ (e1 _ _ 1 _ _ (e1 _ _ 1 _ _ (e1 _ _ 1 _ _ g2 qp) g2) t3) r2) r2
        rw [h, List.map_cons, List.sum_cons, pow_add]; congr 1; ring
      · have f1 : ((i :: l).filter fun i => i.2 ∈ V) = i :: l.filter fun i => i.2 ∈ V := List.filter_cons_of_pos (by simpa using hi)
        have hq0 := hs.q0
        rw [f1, List.length_cons, List.map_cons, List.sum_cons]
        have m2 : ∀ {X Y : Mat (Λ ×ₗ A₀)} {x y : ℝ}, 0 ≤ x → ‖X‖ ≤ x → ‖Y‖ ≤ y → ‖X * Y‖ ≤ x * y := fun hx h h' =>
          (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul h h' (norm_nonneg _) hx)
        have qq : 0 ≤ q ^ (z i).card := pow_nonneg hs.q0.le _
        have tt : 0 ≤ (b ^ 4) ^ (l.filter fun i => i.2 ∈ V).length * q ^ (l.map fun i => (z i).card).sum := (norm_nonneg _).trans t4
        refine (m2 (by positivity) (m2 (by positivity) (m2 (by positivity) (m2 (by positivity) (m2 b0 (hs.g _) qn) (hs.g _)) t4) (hs.r _)) (hs.r _)).trans (le_of_eq ?_)
        ring
    · -- a step of another block
      have hz0 : z i = ∅ := not_nonempty_iff_eq_empty.1 fun h => hi (hz i h)
      have g1 : Commute T (gE c0 i.2) := t2 _ fun x hx α => by
        have := Loc_letter (gl i.2) (y := x) (fun h => hi (mem_singleton.1 h ▸ hx)) α
        exact ⟨this.1.symm, this.2.symm⟩
      refine ⟨T, ?_, t2, ?_, ?_⟩
      · rw [e, e, t1, hz0, q0, mul_one]
        have : Commute T (gE c0 i.2 * gE c0 i.2) := g1.mul_right g1
        rw [← mul_assoc, ← this.eq, mul_assoc]
      · rw [List.map_cons, List.sum_cons, hz0, card_empty, zero_add]; exact t3
      · have f1 : ((i :: l).filter fun i => i.2 ∈ V) = l.filter fun i => i.2 ∈ V := List.filter_cons_of_neg (by simpa using hi)
        rw [f1, List.map_cons, List.sum_cons, hz0, card_empty, zero_add]; exact t4
end slot
end EF
