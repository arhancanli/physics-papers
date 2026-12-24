/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.StorageAlgebra
import Electrons.SlicedTime

/-!
# What `SS` is: the trace of electron operators sorted by time

For the sliced evolution `path γ ω` of the blocks: `ss_read`: the trace with any set of storage letters `z`, `Tr [ (letters) ∏_x path ]`, is up to the sign of
the reversal of the letters the trace of `∏_n ∏_x Q γ_n` (time order), where at the step `n` in the block `x` the letter `(j,-)` puts the contact
orbital `a_j`, the letter `(j,+)` puts `- a_j*`; more than one letter in one block at one step give `0`.  `fS`: projection on the starting state of the storage.
As `SS` is linear in products of letters, it contains the electrons only through sorted products: the sorted exponential of the paper with `N` steps.
-/

open Matrix Finset

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

/-! ### Products over lists -/
section lists
variable {α β m : Type} [Fintype m] [DecidableEq m]

theorem comm_list' {X : Matrix m m ℂ} (g : α → Matrix m m ℂ) (l : List α) (h : ∀ j ∈ l, Commute X (g j)) : Commute X (l.map g).prod := by
  induction l with
  | nil => exact Commute.one_right _
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons]
    exact (h i List.mem_cons_self).mul_right (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem mul_split (l : List β) (hl : l.Nodup) (u v : β → Matrix m m ℂ) (h : ∀ b b', b ≠ b' → Commute (v b) (u b')) :
    (l.map fun b => u b * v b).prod = (l.map u).prod * (l.map v).prod := by
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨hb, hl'⟩ := List.nodup_cons.1 hl
    have h1 : Commute (v b) (l.map u).prod := comm_list' u l fun b' hb' => h b b' fun e => hb (e ▸ hb')
    simp only [List.map_cons, List.prod_cons]
    rw [ih hl']
    calc u b * v b * ((l.map u).prod * (l.map v).prod) = u b * (v b * (l.map u).prod) * (l.map v).prod := by simp only [mul_assoc]
      _ = _ := by rw [h1.eq]; simp only [mul_assoc]

theorem mul_split' (l : List β) (u v : β → Matrix m m ℂ) (h : ∀ b b', Commute (v b) (u b')) :
    (l.map fun b => u b * v b).prod = (l.map u).prod * (l.map v).prod := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have h1 : Commute (v b) (l.map u).prod := comm_list' u l fun b' _ => h b b'
    simp only [List.map_cons, List.prod_cons]
    rw [ih]
    calc u b * v b * ((l.map u).prod * (l.map v).prod) = u b * (v b * (l.map u).prod) * (l.map v).prod := by simp only [mul_assoc]
      _ = _ := by rw [h1.eq]; simp only [mul_assoc]

theorem prod_swap (la : List α) (hla : la.Nodup) (lb : List β) (g : α → β → Matrix m m ℂ) (h : ∀ a a' b b', a ≠ a' → Commute (g a b) (g a' b')) :
    (la.map fun a => (lb.map fun b => g a b).prod).prod = (lb.map fun b => (la.map fun a => g a b).prod).prod := by
  induction la with
  | nil => simp
  | cons a la ih =>
    obtain ⟨ha, hla'⟩ := List.nodup_cons.1 hla
    simp only [List.map_cons, List.prod_cons]
    rw [ih hla', mul_split' lb (g a) (fun b => (la.map fun a => g a b).prod) fun b b' =>
      (comm_list' (fun a => g a b) la fun a' ha' => h a a' b' b fun e => ha (e ▸ ha')).symm]

theorem absorb (l : List α) (g : α → Matrix m m ℂ) (hc : ∀ a a', Commute (g a) (g a')) (hi : ∀ a, g a * g a = g a) {a : α} (ha : a ∈ l) :
    g a * (l.map g).prod = (l.map g).prod := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.1 ha with rfl | h
    · rw [← mul_assoc, hi]
    · rw [← mul_assoc, (hc a b).eq, mul_assoc, ih h]

theorem flat (la : List α) (lb : List β) (g : α × β → Matrix m m ℂ) :
    ((la.flatMap fun a => lb.map fun b => (a, b)).map g).prod = (la.map fun a => (lb.map fun b => g (a, b)).prod).prod := by
  induction la with
  | nil => simp
  | cons a la ih => rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_map, List.map_cons, List.prod_cons]; rfl
end lists

/-! ### Letters of different modes -/
section letters
variable {I : Type} [Fintype I] [LinearOrder I]
/-- `a_i` or `a_i*`. -/
def wl (i : I) (τ : Bool) : Mat I := if τ then (a i)ᴴ else a i
theorem wl_anti {i j : I} (h : i ≠ j) (τ τ' : Bool) : wl i τ * wl j τ' = -(wl j τ' * wl i τ) := by
  have h1 : ∀ {i j : I}, i ≠ j → a i * (a j)ᴴ = -((a j)ᴴ * a i) := fun h => by rw [a_aH, ite_eq_right h, zero_sub]
  unfold wl
  cases τ <;> cases τ' <;> simp only [ite_true, ite_false, Bool.false_eq_true]
  · exact a_a _ _
  · exact h1 h
  · rw [h1 h.symm, neg_neg]
  · rw [← conjTranspose_mul, a_a, conjTranspose_neg, conjTranspose_mul]
end letters

section conc
variable {Λ A₀ K J : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A₀] [LinearOrder A₀] [Fintype K] [LinearOrder K] [Fintype J] [LinearOrder J]
  (ω : J → A₀ → ℝ) (γ : K → FreeAlgebra ℝ (A₀ × A₀))

/-- The contact orbital `a_{x,j}` (`τ = false`) or its adjoint. -/
def ob (x : Λ) (j : J) (τ : Bool) : Mat (Λ ×ₗ Ext A₀ (K × J)) := ∑ α, (ω j α : ℂ) • wl (toLex (x, el α)) τ
/-- The storage modes. -/
def sm (x : Λ) (k : K × J) (τ : Bool) : Λ ×ₗ Ext A₀ (K × J) := toLex (x, st k τ)
/-- The letter that empties (`-`) or fills again (`+`) a storage mode: `bm`, `bp` of `Electrons/Storage.lean`. -/
def bS (i : K × Λ) (s : J ×ₗ Bool) : Mat (Λ ×ₗ Ext A₀ (K × J)) := wl (sm i.2 (i.1, (ofLex s).1) (ofLex s).2) (ofLex s).2
def qS (i : K × Λ) (s : J ×ₗ Bool) : Mat (Λ ×ₗ Ext A₀ (K × J)) := if (ofLex s).2 then -ob ω i.2 (ofLex s).1 true else ob ω i.2 (ofLex s).1 false
def lS (i : K × Λ) (s : J ×ₗ Bool) : Mat (Λ ×ₗ Ext A₀ (K × J)) := if (ofLex s).2 then ob ω i.2 (ofLex s).1 true * wl (sm i.2 (i.1, (ofLex s).1) true) false
  else wl (sm i.2 (i.1, (ofLex s).1) false) true * ob ω i.2 (ofLex s).1 false
def f1 (x : Λ) (k : K × J) : Mat (Λ ×ₗ Ext A₀ (K × J)) := (1 - wl (sm x k false) true * wl (sm x k false) false) * (wl (sm x k true) true * wl (sm x k true) false)
def fS (i : K × Λ) : Mat (Λ ×ₗ Ext A₀ (K × J)) := ((univ : Finset J).toList.map fun j => f1 i.2 (i.1, j)).prod
def gS (i : K × Λ) : Mat (Λ ×ₗ Ext A₀ (K × J)) := blk (cB i.2) (emb (γ i.1))

variable {ω γ}
theorem sm_ne {x y : Λ} {k l : K × J} {τ τ' : Bool} (h : (x, k, τ) ≠ (y, l, τ')) : (sm x k τ : Λ ×ₗ Ext A₀ (K × J)) ≠ sm y l τ' := fun e => by
  have h1 := toLex.injective e
  obtain ⟨h2, h3⟩ := Prod.mk.inj h1
  obtain ⟨h4, h5⟩ := Prod.mk.inj (Sum.inr_injective h3)
  exact h (by rw [h2, h4, h5])
theorem ob_wl (x y : Λ) (j : J) (τ τ' σ : Bool) (k : K × J) : ob ω x j τ * wl (sm (A₀ := A₀) y k σ) τ' = -(wl (sm y k σ) τ' * ob ω x j τ) := by
  unfold ob
  rw [sum_mul, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun α _ => ?_
  have h1 := wl_anti (i := (toLex (x, el α) : Λ ×ₗ Ext A₀ (K × J))) (j := sm y k σ) (fun e => el_st α k σ (Prod.mk.inj (toLex.injective e)).2) τ τ'
  rw [smul_mul_assoc, mul_smul_comm, h1, smul_neg]

theorem f1_comm {X : Mat (Λ ×ₗ Ext A₀ (K × J))} {x : Λ} {k : K × J} (h : ∀ σ τ, wl (sm x k σ) τ * X = -(X * wl (sm x k σ) τ)) : Commute (f1 x k) X :=
  ((Commute.one_left _).sub_left (comm_of_anti (h _ _) (h _ _))).mul_left (comm_of_anti (h _ _) (h _ _))
theorem fS_comm {X : Mat (Λ ×ₗ Ext A₀ (K × J))} {i : K × Λ} (h : ∀ j σ τ, wl (sm i.2 (i.1, j) σ) τ * X = -(X * wl (sm i.2 (i.1, j) σ) τ)) : Commute (fS i) X :=
  (comm_list' _ _ fun j _ => (f1_comm (h j)).symm).symm

theorem one_mode (i : Λ ×ₗ Ext A₀ (K × J)) : wl i false * wl i false = 0 ∧ wl i true * wl i true = 0 ∧ wl i false * wl i true = 1 - wl i true * wl i false := by
  have h0 : a i * a i = 0 := neg_self1 (a_a i i)
  refine ⟨h0, ?_, ?_⟩
  · show (a i)ᴴ * (a i)ᴴ = 0
    rw [← conjTranspose_mul, h0, conjTranspose_zero]
  · show a i * (a i)ᴴ = 1 - (a i)ᴴ * a i
    rw [a_aH, ite_eq_left rfl]

theorem kill_alg {m : Type} [Fintype m] [DecidableEq m] {c d : Matrix m m ℂ} (h1 : c * c = 0) (h2 : d * d = 0) (h3 : c * d = 1 - d * c) :
    c * (1 - d * c) = 0 ∧ (1 - d * c) * d = 0 := by
  constructor
  · rw [mul_sub, mul_one, ← mul_assoc, h3, sub_mul, one_mul, mul_assoc, h1, mul_zero, sub_zero, sub_self]
  · rw [sub_mul, one_mul, mul_assoc, h3, mul_sub, mul_one, ← mul_assoc, h2, zero_mul, sub_zero, sub_self]

/-- What one projection does to its own letters. -/
theorem f1_kill (x : Λ) (k : K × J) (τ : Bool) : wl (sm (A₀ := A₀) x k τ) τ * f1 x k = 0 ∧ f1 x k * wl (sm (A₀ := A₀) x k τ) (!τ) = 0 := by
  obtain ⟨m1, m2, m3⟩ := one_mode (sm (A₀ := A₀) x k false)
  obtain ⟨p1, p2, p3⟩ := one_mode (sm (A₀ := A₀) x k true)
  obtain ⟨F0, F1⟩ := kill_alg m1 m2 m3
  have hne : ∀ τ τ', wl (sm (A₀ := A₀) x k true) τ * wl (sm x k false) τ' = -(wl (sm x k false) τ' * wl (sm x k true) τ) := fun τ τ' =>
    wl_anti (sm_ne (by simp)) τ τ'
  have hne' : ∀ τ τ', wl (sm (A₀ := A₀) x k false) τ' * wl (sm x k true) τ = -(wl (sm x k true) τ * wl (sm x k false) τ') := fun τ τ' => by rw [hne, neg_neg]
  have c1 : Commute (1 - wl (sm (A₀ := A₀) x k false) true * wl (sm x k false) false) (wl (sm x k true) true) :=
    (Commute.one_left _).sub_left (comm_of_anti (hne' _ _) (hne' _ _))
  have c2 : Commute (wl (sm (A₀ := A₀) x k true) true * wl (sm x k true) false) (wl (sm x k false) true) := comm_of_anti (hne _ _) (hne _ _)
  cases τ
  · constructor
    · show wl (sm x k false) false * ((1 - wl (sm x k false) true * wl (sm x k false) false) * _) = 0
      rw [← mul_assoc, F0, zero_mul]
    · show (1 - wl (sm x k false) true * wl (sm x k false) false) * (wl (sm x k true) true * wl (sm x k true) false) * wl (sm x k false) true = 0
      rw [mul_assoc, c2.eq, ← mul_assoc, F1, zero_mul]
  · constructor
    · show wl (sm x k true) true * ((1 - wl (sm x k false) true * wl (sm x k false) false) * (wl (sm x k true) true * wl (sm x k true) false)) = 0
      rw [← mul_assoc, ← c1.eq, mul_assoc, ← mul_assoc (wl (sm x k true) true), p2, zero_mul, mul_zero]
    · show (1 - wl (sm x k false) true * wl (sm x k false) false) * (wl (sm x k true) true * wl (sm x k true) false) * wl (sm x k true) false = 0
      rw [mul_assoc, mul_assoc, p1, mul_zero, mul_zero]

theorem f1_sq (x : Λ) (k : K × J) : f1 (A₀ := A₀) x k * f1 x k = f1 x k := by
  obtain ⟨-, -, m3⟩ := one_mode (sm (A₀ := A₀) x k false)
  obtain ⟨-, -, p3⟩ := one_mode (sm (A₀ := A₀) x k true)
  have k1 := (f1_kill (A₀ := A₀) x k false).1
  have k2 := (f1_kill (A₀ := A₀) x k true).1
  have e1 : (1 - wl (sm (A₀ := A₀) x k false) true * wl (sm x k false) false) * f1 x k = f1 x k := by rw [sub_mul, one_mul, mul_assoc, k1, mul_zero, sub_zero]
  have e2 : wl (sm (A₀ := A₀) x k true) true * wl (sm x k true) false * f1 x k = f1 x k := by
    have : wl (sm (A₀ := A₀) x k true) true * wl (sm x k true) false = 1 - wl (sm x k true) false * wl (sm x k true) true := by rw [p3, sub_sub_cancel]
    rw [this, sub_mul, one_mul, mul_assoc, k2, mul_zero, sub_zero]
  conv_lhs => rw [show f1 (A₀ := A₀) x k = (1 - wl (sm x k false) true * wl (sm x k false) false) * (wl (sm x k true) true * wl (sm x k true) false) from rfl]
  rw [mul_assoc]
  exact (congrArg _ e2).trans e1

theorem f1_f1 (x y : Λ) (k l : K × J) : Commute (f1 (A₀ := A₀) x k) (f1 y l) := by
  by_cases h : (x, k) = (y, l)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact Commute.refl _
  · have h1 : ∀ σ τ, Commute (f1 (A₀ := A₀) x k) (wl (sm y l σ) τ) := fun σ τ => f1_comm fun σ' τ' =>
      wl_anti (sm_ne fun e => h (by obtain ⟨e1, e2⟩ := Prod.mk.inj e; rw [e1, (Prod.mk.inj e2).1])) _ _
    exact ((Commute.one_right _).sub_right ((h1 _ _).mul_right (h1 _ _))).mul_right ((h1 _ _).mul_right (h1 _ _))

theorem fS_absorb (i : K × Λ) (j : J) : f1 (A₀ := A₀) i.2 (i.1, j) * fS (A₀ := A₀) (J := J) i = fS (A₀ := A₀) (J := J) i
    ∧ fS (A₀ := A₀) (J := J) i * f1 (A₀ := A₀) i.2 (i.1, j) = fS (A₀ := A₀) (J := J) i := by
  have h1 : f1 (A₀ := A₀) i.2 (i.1, j) * fS (A₀ := A₀) (J := J) i = fS (A₀ := A₀) (J := J) i :=
    absorb (univ : Finset J).toList (fun j => f1 (A₀ := A₀) i.2 (i.1, j)) (fun a a' => f1_f1 (A₀ := A₀) i.2 i.2 (i.1, a) (i.1, a')) (fun a => f1_sq (A₀ := A₀) i.2 (i.1, a))
      (mem_toList.2 (mem_univ j))
  have h2 : Commute (f1 (A₀ := A₀) i.2 (i.1, j)) (fS (A₀ := A₀) (J := J) i) := comm_list' _ _ fun j' _ => f1_f1 _ _ _ _
  exact ⟨h1, by rw [← h2.eq, h1]⟩

theorem fS_f1 (i : K × Λ) (y : Λ) (l : K × J) : Commute (f1 (A₀ := A₀) y l) (fS i) := comm_list' _ _ fun j' _ => f1_f1 _ _ _ _

theorem blk_emb_comm {X : Mat (Λ ×ₗ Ext A₀ (K × J))} {y : Λ} (h : ∀ α τ, wl (toLex (y, el α)) τ * X = -(X * wl (toLex (y, el α)) τ)) (κ : FreeAlgebra ℝ (A₀ × A₀)) :
    Commute (blk (cB y) (emb κ)) X := by
  induction κ using FreeAlgebra.induction with
  | grade0 t => rw [AlgHom.commutes, AlgHom.commutes]; exact Algebra.commute_algebraMap_left _ _
  | grade1 p =>
    unfold emb blk; rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    exact comm_of_anti (h p.1 true) (h p.2 false)
  | mul κ κ' h1 h2 => rw [map_mul, map_mul]; exact h1.mul_left h2
  | add κ κ' h1 h2 => rw [map_add, map_add]; exact h1.add_left h2

theorem gS_f1 (i : K × Λ) (y : Λ) (l : K × J) : Commute (f1 (A₀ := A₀) y l) (gS γ i) := by
  have h1 : ∀ σ τ, Commute (gS γ i) (wl (sm y l σ) τ * wl (sm y l σ) (!τ)) := fun σ τ => by
    have h2 : ∀ τ', Commute (wl (sm (A₀ := A₀) y l σ) τ * wl (sm y l σ) (!τ)) (wl (sm y l σ) τ') ∨ True := fun _ => Or.inr trivial
    unfold gS
    induction γ i.1 using FreeAlgebra.induction with
    | grade0 t => rw [AlgHom.commutes, AlgHom.commutes]; exact Algebra.commute_algebraMap_left _ _
    | grade1 p =>
      unfold emb blk; rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      have an : ∀ α τ τ', wl (toLex (i.2, el α) : Λ ×ₗ Ext A₀ (K × J)) τ * wl (sm y l σ) τ' = -(wl (sm y l σ) τ' * wl (toLex (i.2, el α)) τ) := fun α τ τ' =>
        wl_anti (fun e => el_st α l σ (Prod.mk.inj (toLex.injective e)).2) _ _
      exact (comm_of_anti (an p.1 true τ) (an p.2 false τ)).mul_right (comm_of_anti (an p.1 true _) (an p.2 false _))
    | mul κ κ' h1 h2 => rw [map_mul, map_mul]; exact h1.mul_left h2
    | add κ κ' h1 h2 => rw [map_add, map_add]; exact h1.add_left h2
  exact (((Commute.one_right _).sub_right (h1 false true)).mul_right (h1 true true)).symm

theorem alg_m {m : Type} [Fintype m] [DecidableEq m] {c d o f : Matrix m m ℂ} (h : o * c = -(c * o)) (h3 : c * d = 1 - d * c) (hk : c * f = 0) :
    c * (d * o) * f = o * f := by
  have h1 : c * o * f = 0 := by rw [← neg_neg (c * o), ← h, neg_mul, mul_assoc, hk, mul_zero, neg_zero]
  rw [← mul_assoc, h3, sub_mul, one_mul, sub_mul, mul_assoc d c o, mul_assoc d, h1, mul_zero, sub_zero]
theorem alg_p {m : Type} [Fintype m] [DecidableEq m] {c d o f : Matrix m m ℂ} (h : o * d = -(d * o)) (h3 : c * d = 1 - d * c) (hk : d * f = 0) :
    d * (o * c) * f = -o * f := by
  have h1 : d * o = -(o * d) := by rw [h, neg_neg]
  have h2 : d * c = 1 - c * d := by rw [h3, sub_sub_cancel]
  rw [← mul_assoc, h1, neg_mul, mul_assoc o d c, h2, neg_mul, mul_assoc, sub_mul, one_mul, mul_assoc c d f, hk, mul_zero, sub_zero, neg_mul]

set_option maxHeartbeats 2000000 in
/-- **The storage of the sliced electrons satisfies the relations of `Electrons/StorageAlgebra.lean`.** -/
theorem storage : Storage (bS (Λ := Λ) (A₀ := A₀) (K := K) (J := J)) (qS ω) (lS ω) fS (gS γ) := by
  have sne : ∀ {i j : K × Λ} {s t : J ×ₗ Bool}, i ≠ j → ∀ σ σ', (sm (A₀ := A₀) i.2 (i.1, (ofLex s).1) σ) ≠ sm j.2 (j.1, (ofLex t).1) σ' := fun h σ σ' =>
    sm_ne fun e => h (by obtain ⟨e1, e2⟩ := Prod.mk.inj e; exact Prod.ext (Prod.mk.inj (Prod.mk.inj e2).1).1 e1)
  have kl : ∀ (i : K × Λ) (s : J ×ₗ Bool), bS (A₀ := A₀) i s * fS i = 0 := fun i s => by
    have h1 := (fS_absorb (A₀ := A₀) i (ofLex s).1).1
    have h2 := (f1_kill (A₀ := A₀) i.2 (i.1, (ofLex s).1) (ofLex s).2).1
    rw [← h1, ← mul_assoc]; unfold bS
    rw [h2, zero_mul]
  have kr : ∀ (i : K × Λ) (j : J) (τ : Bool), fS (A₀ := A₀) i * wl (sm i.2 (i.1, j) τ) (!τ) = 0 := fun i j τ => by
    have h1 := (fS_absorb (A₀ := A₀) i j).2
    have h2 := (f1_kill (A₀ := A₀) i.2 (i.1, j) τ).2
    rw [← h1, mul_assoc, h2, mul_zero]
  have fob : ∀ (i : K × Λ) (y : Λ) (j : J) (τ : Bool), Commute (fS (A₀ := A₀) i) (ob ω y j τ) := fun i y j τ => fS_comm fun j' σ τ' => by
    rw [ob_wl, neg_neg]
  have fwl : ∀ (i : K × Λ) (y : Λ) (k : K × J) (σ τ : Bool), i ≠ (k.1, y) → Commute (fS (A₀ := A₀) i) (wl (sm y k σ) τ) := fun i y k σ τ h => fS_comm fun j' σ' τ' =>
    wl_anti (sm_ne fun e => h (by obtain ⟨e1, e2⟩ := Prod.mk.inj e; exact Prod.ext (by rw [← (Prod.mk.inj e2).1]) e1)) _ _
  have two : ∀ (i : K × Λ) (s t : J ×ₗ Bool), s ≠ t → ∀ τ, wl (sm (A₀ := A₀) i.2 (i.1, (ofLex s).1) (ofLex s).2) (ofLex s).2 * wl (sm i.2 (i.1, (ofLex t).1) (ofLex t).2) τ
      = -(wl (sm i.2 (i.1, (ofLex t).1) (ofLex t).2) τ * wl (sm i.2 (i.1, (ofLex s).1) (ofLex s).2) (ofLex s).2) := fun i s t h τ =>
    wl_anti (sm_ne fun e => h (by
      obtain ⟨-, e2⟩ := Prod.mk.inj e
      obtain ⟨e3, e4⟩ := Prod.mk.inj e2
      exact ofLex.injective (Prod.ext (Prod.mk.inj e3).2 e4))) _ _
  refine ⟨fun i s j t => ?_, kl, fun i => ?_, fun i j s h => fwl _ _ _ _ _ h, fun i j s h => ?_, fun i j => ?_, fun i j s => ?_, fun i j => ?_, fun i s => ?_,
    fun i s => ?_, fun i s t h => ?_, fun i s j t => ?_, fun i j t => ?_⟩
  · by_cases h : i = j
    · subst h
      by_cases h' : s = t
      · subst h'
        obtain ⟨h1, h2, -⟩ := one_mode (sm (A₀ := A₀) i.2 (i.1, (ofLex s).1) (ofLex s).2)
        have : bS (A₀ := A₀) i s * bS i s = 0 := by unfold bS; cases hs : (ofLex s).2 <;> rw [hs] at h1 h2 <;> assumption
        rw [this, neg_zero]
      · exact two i s t h' _
    · exact wl_anti (sne h _ _) _ _
  · have h1 : ∀ l : List J, (l.map fun j => f1 (A₀ := A₀) i.2 (i.1, j)).prod * fS (A₀ := A₀) (J := J) i = fS (A₀ := A₀) (J := J) i := fun l => by
      induction l with
      | nil => simp
      | cons j l ih => rw [List.map_cons, List.prod_cons, mul_assoc, ih, (fS_absorb i j).1]
    exact h1 (univ : Finset J).toList
  · unfold lS; split_ifs
    · exact (fob _ _ _ _).mul_right (fwl _ _ _ _ _ h)
    · exact (fwl _ _ _ _ _ h).mul_right (fob _ _ _ _)
  · exact (comm_list' _ _ fun j' _ => (gS_f1 j _ _).symm).symm
  · unfold qS; split_ifs
    · exact (fob _ _ _ _).neg_right
    · exact fob _ _ _ _
  · exact comm_list' _ _ fun j' _ => (fS_f1 i _ _).symm
  · unfold lS; split_ifs
    · have e : fS (A₀ := A₀) (J := J) i * wl (sm i.2 (i.1, (ofLex s).1) true) false = 0 := kr i (ofLex s).1 true
      rw [← mul_assoc, (fob i i.2 _ true).eq, mul_assoc (ob ω _ _ _), e, mul_zero, zero_mul]
    · have e : fS (A₀ := A₀) (J := J) i * wl (sm i.2 (i.1, (ofLex s).1) false) true = 0 := kr i (ofLex s).1 false
      rw [← mul_assoc, e, zero_mul, zero_mul]
  · have k := kl i s
    have o1 := ob_wl (ω := ω) (A₀ := A₀) i.2 i.2 (ofLex s).1 false false false (i.1, (ofLex s).1)
    have o2 := ob_wl (ω := ω) (A₀ := A₀) i.2 i.2 (ofLex s).1 true true true (i.1, (ofLex s).1)
    have m3 := (one_mode (sm (A₀ := A₀) i.2 (i.1, (ofLex s).1) false)).2.2
    have p3 := (one_mode (sm (A₀ := A₀) i.2 (i.1, (ofLex s).1) true)).2.2
    unfold bS at k ⊢
    unfold lS qS
    cases hs : (ofLex s).2
    · rw [hs] at k
      simp only [Bool.false_eq_true, ite_false]
      exact alg_m o1 m3 k
    · rw [hs] at k
      simp only [ite_true]
      exact alg_p o2 p3 k
  · unfold lS
    have h2 := two i s t h
    split_ifs with ht
    · rw [ht] at h2
      exact ((comm_of_anti (by rw [bS, ob_wl]) (by rw [bS, h2 false, neg_neg])) : Commute _ _).symm
    · have ht' : (ofLex t).2 = false := by simpa using ht
      rw [ht'] at h2
      exact ((comm_of_anti (by rw [bS, h2 true, neg_neg]) (by rw [bS, ob_wl])) : Commute _ _).symm
  · unfold qS bS; split_ifs
    · rw [neg_mul, ob_wl, mul_neg]
    · exact ob_wl _ _ _ _ _ _ _
  · exact blk_emb_comm (fun α τ => wl_anti (fun e => el_st α _ _ (Prod.mk.inj (toLex.injective e)).2) _ _) _

/-- The micro-steps in the order of time: by the step `n`, within a step by the block `x`. -/
def steps (K Λ : Type) [Fintype K] [LinearOrder K] [Fintype Λ] [LinearOrder Λ] : List (K × Λ) :=
  ((univ : Finset K).sort (· ≤ ·)).flatMap fun n => (univ : Finset Λ).toList.map fun x => (n, x)

/-- **Reading a trace with storage letters**: for every choice `z` of letters the trace is, up to the sign of the reversal of the letters, the trace of the electron
operators `Qo` sorted by time (`fS`: projection on the starting state of the storage; `gS`: block operator of the step). -/
theorem sorted_trace (z : K × Λ → Finset (J ×ₗ Bool)) (hl : (steps K Λ).Nodup) :
    trace (((steps K Λ).map fS).prod * BL bS z (steps K Λ) * ((steps K Λ).map (MM (lS ω) (gS γ))).prod * ((steps K Λ).map fS).prod)
      = (-1 : ℂ) ^ Nat.choose ((steps K Λ).map fun i => (z i).card).sum 2
        * trace (((steps K Λ).map fun i => Qo (qS (A₀ := A₀) ω) i (z i) * gS γ i).prod * ((steps K Λ).map fS).prod) := by
  rw [read (storage (ω := ω) (γ := γ)) z (steps K Λ) hl, trace_smul, smul_eq_mul]
end conc
end EF
