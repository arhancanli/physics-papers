/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.SlicedTorus

/-!
# A slot of `N` steps is a product of `N` single steps, also with letters inserted

`NatOp`: an operator written in letters, so that it can be placed at any time step.  `fac`: the electron operator of a product over the steps is the
product of the electron operators of the steps.  `TR_none`, `TR_pair`, `TR_same`: with `S` the operator of one step and `Q` the operator of one step with
one letter: `𝒯 e^K = S^N`, `𝒯 (b_n b_m e^K) = S^n Q S^(m-n-1) Q' S^(N-m-1)` for `n < m`.
-/

open Matrix Finset
open scoped ComplexConjugate Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

/-- An operator of electrons and storage that is written in letters `U`: it can be placed at any step `f : U → V`. -/
structure NatOp (Λ A₀ U : Type) [Fintype Λ] [LinearOrder Λ] [Fintype A₀] [LinearOrder A₀] [Fintype U] where
  X : ∀ (V : Type) [Fintype V], (U → V) → Mat (Λ ×ₗ Ext A₀ V)
  nat : ∀ (V V' : Type) [Fintype V] [Fintype V'] (f : U → V) (g : V → V') (I : Matrix (Finset (Λ ×ₗ Ext A₀ V')) (Finset (Λ ×ₗ Ext A₀ V)) ℂ),
    Iso (fm g) Full I → Int I (X V' fun k => g (f k)) (X V f)

section nat
variable {Λ A₀ J : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A₀] [LinearOrder A₀] [Fintype J]

def NatOp.mul {U : Type} [Fintype U] (X Y : NatOp Λ A₀ U) : NatOp Λ A₀ U :=
  ⟨fun V _ f => X.X V f * Y.X V f, fun V V' _ _ f g I h => (X.nat V V' f g I h).mul (Y.nat V V' f g I h)⟩

/-- The storage of the step `n`. -/
def ix {N : ℕ} (n : Fin N) : Fin 1 × J → Fin N × J := fun k => (n, k.2)

/-- **Different steps multiply.** -/
theorem fac : ∀ (N : ℕ) (X : Fin N → NatOp Λ A₀ (Fin 1 × J)), TT (((List.finRange N).map fun n => (X n).X (Fin N × J) (ix n)).prod)
    = ((List.finRange N).map fun n => TT ((X n).X (Fin 1 × J) id)).prod := by
  intro N
  induction N with
  | zero =>
    intro X
    show TT (1 : Mat (Λ ×ₗ Ext A₀ (Fin 0 × J))) = 1
    unfold TT; rw [Matrix.mul_one]; exact jE_iso.iso
  | succ N ih =>
    intro X
    let f : Fin 1 × J → Fin (N + 1) × J := ix 0
    let f' : Fin N × J → Fin (N + 1) × J := fun k => (k.1.succ, k.2)
    have hf : Function.Injective f := fun a b h => Prod.ext (Subsingleton.elim _ _) (Prod.mk.inj h).2
    have hf' : Function.Injective f' := fun a b h => Prod.ext (Fin.succ_injective _ (Prod.mk.inj h).1) (Prod.mk.inj h).2
    have hd : ∀ k l, f k ≠ f' l := fun k l h => (Fin.succ_ne_zero l.1) (Prod.mk.inj h).1.symm
    obtain ⟨I, hI⟩ := exists_iso (fm_inj (Λ := Λ) (A₀ := A₀) hf) Full
    obtain ⟨I', hI'⟩ := exists_iso (fm_inj (Λ := Λ) (A₀ := A₀) hf') Full
    have h1 := two_seg hf hf' hd hI hI' ((X 0).nat _ _ id f I hI) (Int.list (List.finRange N) fun j => (X j.succ).nat _ _ (ix j) f' I' hI')
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map, List.map_cons, List.prod_cons, List.map_map]
    refine (Eq.trans ?_ h1).trans ?_
    · rfl
    · exact congrArg (TT ((X 0).X (Fin 1 × J) id) * ·) (ih fun j => X j.succ)

/-! ### The operators of one step -/
section one
variable {V V' T : Type} [Fintype V] [Fintype V'] [Fintype T] {g : V → V'} {I : Matrix (Finset (Λ ×ₗ Ext A₀ V')) (Finset (Λ ×ₗ Ext A₀ V)) ℂ}
theorem int_hh (h : Iso (fm g) Full I) (f : T → V) (c : T → ℝ) (u : ℂ) (x y : Λ) :
    Int I (hh (fun k τ => st (g (f k)) τ) c u x y) (hh (fun k τ => st (f k) τ) c u x y) :=
  Int.sum _ fun k => Int.smul _ (Int.add (Int.smul _ ((int_bp h x (f k)).mul (int_bm h y (f k)))) (Int.smul _ ((int_bp h y (f k)).mul (int_bm h x (f k)))))

theorem letter_ne {x y : Λ} {k l : V} {τ σ : Bool} (h : l ≠ k) : (toLex (y, st l σ) : Λ ×ₗ Ext A₀ V) ≠ toLex (x, st k τ) := fun e =>
  h (Prod.mk.inj (Sum.inr_injective (Prod.mk.inj (toLex.injective e)).2)).1

/-- A letter commutes with pairs of letters at other places. -/
theorem letter_Q2 {f : T → V} {k : V} (hk : ∀ l, f l ≠ k) (x : Λ) (τ : Bool) {Y : Mat (Λ ×ₗ Ext A₀ V)} (hY : Y ∈ Q2 (fun l σ => st (A₀ := A₀) (f l) σ)) :
    Commute (wl (toLex (x, st k τ)) τ) Y := by
  have h1 : ∀ i : Λ × T × Bool, lt (fun l σ => st (A₀ := A₀) (f l) σ) i * wl (toLex (x, st k τ)) τ = -(wl (toLex (x, st k τ)) τ * lt (fun l σ => st (A₀ := A₀) (f l) σ) i) := by
    rintro ⟨y, l, σ⟩
    have hl : lt (fun l σ => st (A₀ := A₀) (f l) σ) (y, l, σ) = wl (toLex (y, st (f l) σ)) σ := by cases σ <;> rfl
    rw [hl]; exact wl_anti (letter_ne (hk l)) _ _
  unfold Q2 at hY
  induction hY using Submodule.span_induction with
  | mem Y hy => obtain ⟨i, rfl⟩ := hy; exact (comm_of_anti (h1 _) (h1 _)).symm
  | zero => exact Commute.zero_right _
  | add Y Z _ _ h h' => exact h.add_right h'
  | smul c Y _ h => exact h.smul_right c

/-- A letter commutes with the block operators of the other places. -/
theorem letter_Rho {f : T → V} {k : V} (hk : ∀ l, f l ≠ k) (x : Λ) (τ : Bool) (κ : FreeAlgebra ℝ (Ext A₀ T × Ext A₀ T)) :
    Commute (wl (toLex (x, st k τ) : Λ ×ₗ Ext A₀ V) τ) (Rho Λ (Fr (fb f) κ)) := by
  refine comm_list' _ _ fun y _ => ?_
  rw [blk_Fr]
  have ne : ∀ b : Ext A₀ T, (toLex (y, fb f b) : Λ ×ₗ Ext A₀ V) ≠ toLex (x, st k τ) := fun b e => by
    have e2 := (Prod.mk.inj (toLex.injective e)).2
    rcases b with α | ⟨l, σ⟩
    · exact el_st α k τ e2
    · exact hk l (Prod.mk.inj (Sum.inr_injective e2)).1
  refine Commute.symm ?_
  induction κ using FreeAlgebra.induction with
  | grade0 t => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left _ _
  | grade1 p =>
    unfold blk; rw [FreeAlgebra.lift_ι_apply]
    exact comm_of_anti (wl_anti (ne p.1) true τ) (wl_anti (ne p.2) false τ)
  | mul κ κ' h1 h2 => rw [map_mul]; exact h1.mul_left h2
  | add κ κ' h1 h2 => rw [map_add]; exact h1.add_left h2

theorem Fr_fb (f : T → V) (g : V → V') (κ : FreeAlgebra ℝ (Ext A₀ T × Ext A₀ T)) : Fr (fb g) (Fr (fb f) κ) = Fr (fb fun k => g (f k)) κ := by
  rw [Fr_Fr]
  refine congrArg (fun h => Fr h κ) (funext fun b => ?_)
  rcases b with α | ⟨k, τ⟩ <;> rfl
theorem Fr_id (κ : FreeAlgebra ℝ (Ext A₀ T × Ext A₀ T)) : Fr (fb id) κ = κ := by
  have h : Fr (fb (A₀ := A₀) (id : T → T)) = AlgHom.id ℝ _ := by
    ext ⟨a, b⟩
    simp only [Fr, Function.comp, FreeAlgebra.lift_ι_apply, AlgHom.id_apply]
    rcases a with α | ⟨k, τ⟩ <;> rcases b with α' | ⟨k', τ'⟩ <;> rfl
  exact congrArg (fun g => g κ) h
end one

variable {B : Type} [Fintype B] (p q' : B → Λ) (s : B → ℝ) (d : B → ℂ × ℂ)

/-- The hopping of one step, at the place `f`. -/
def Kn {V : Type} [Fintype V] (f : Fin 1 × J → V) (c : ℝ) : Mat (Λ ×ₗ Ext A₀ V) :=
  ∑ β, -((s β : ℂ) • hh (fun k τ => st (f k) τ) (fun _ : Fin 1 × J => c) (d β).1 (p β) (q' β))

/-- **One step.** -/
def zop (c : ℝ) (κ1 : FreeAlgebra ℝ (Ext A₀ (Fin 1 × J) × Ext A₀ (Fin 1 × J))) : NatOp Λ A₀ (Fin 1 × J) where
  X V _ f := NormedSpace.exp (Kn p q' s d f c) * Rho Λ (Fr (fb f) κ1)
  nat V V' _ _ f g I h := by
    rw [← Fr_fb f g κ1]
    exact (Int.exp (Int.sum _ fun β => Int.neg (Int.smul _ (int_hh h f _ _ _ _)))).mul (int_Rho h _)

/-- One letter. -/
def lop (x : Λ) (k : Fin 1 × J) (τ : Bool) : NatOp Λ A₀ (Fin 1 × J) where
  X V _ f := wl (toLex (x, st (f k) τ)) τ
  nat V V' _ _ f g I h := by
    cases τ
    · exact int_bm h x (f k)
    · exact int_bp h x (f k)

theorem Kn_mem {V : Type} [Fintype V] (f : Fin 1 × J → V) (c : ℝ) : Kn (A₀ := A₀) p q' s d f c ∈ Q2 (Λ := Λ) (fun k τ => st (A₀ := A₀) (f k) τ) :=
  Submodule.sum_mem _ fun β _ => Submodule.neg_mem _ (Submodule.smul_mem _ _ (hh_mem _ _ _ _))

theorem Kin_sum (N : ℕ) (c : ℝ) : Kin (A₀ := A₀) p q' s d (fun _ : Fin N × J => c) = ((List.finRange N).map fun n => Kn p q' s d (ix n) c).sum := by
  rw [← Fin.sum_univ_def]
  unfold Kin Kn
  rw [sum_comm]
  refine sum_congr rfl fun β _ => ?_
  rw [sum_neg_distrib, ← smul_sum]
  congr 2
  unfold hh
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun n _ => ?_
  rw [Fintype.sum_prod_type, Fin.sum_univ_one]; rfl

theorem exp_list {m ι : Type} [Fintype m] [DecidableEq m] (K : ι → Matrix m m ℂ) (h : ∀ i j, Commute (K i) (K j)) (l : List ι) :
    NormedSpace.exp (l.map K).sum = (l.map fun i => NormedSpace.exp (K i)).prod := by
  induction l with
  | nil => exact NormedSpace.exp_zero
  | cons i l ih =>
    have hc : Commute (K i) (l.map K).sum := by
      clear ih
      induction l with
      | nil => exact Commute.zero_right _
      | cons j l ih => rw [List.map_cons, List.sum_cons]; exact (h i j).add_right ih
    rw [List.map_cons, List.sum_cons, Matrix.exp_add_of_commute _ _ hc, ih, List.map_cons, List.prod_cons]

theorem Rho_list {C ι : Type} [Fintype C] [LinearOrder C] (κ : ι → FreeAlgebra ℝ (C × C)) (l : List ι) : Rho Λ (l.map κ).prod = (l.map fun i => Rho Λ (κ i)).prod := by
  induction l with
  | nil => exact Rho_one
  | cons i l ih => rw [List.map_cons, List.prod_cons, Rho_mul, ih, List.map_cons, List.prod_cons]

variable [LinearOrder J] (ω : J → A₀ → ℝ) (c0 : FreeAlgebra ℝ (A₀ × A₀))

theorem elem_Fr {N : ℕ} (n : Fin N) : elem ω c0 n = Fr (fb (ix n)) (κsl ω c0 1) := by
  have e1 : κsl ω c0 1 = elem ω c0 0 := by
    unfold κsl; rw [List.finRange_succ, List.finRange_zero, List.map_nil, List.map_singleton, List.prod_singleton]
  have e2 : ∀ c : FreeAlgebra ℝ (A₀ × A₀), Fr (fb (ix n)) (emb (U := Fin 1 × J) c) = emb c := fun c => by
    have h : (Fr (fb (A₀ := A₀) (ix (J := J) n))).comp (emb (U := Fin 1 × J)) = emb := by
      ext ⟨a, b⟩; simp only [Fr, emb, Function.comp, AlgHom.comp_apply, AlgHom.coe_comp, FreeAlgebra.lift_ι_apply]; rfl
    exact congrArg (fun g => g c) h
  have e3 : ∀ j, Fr (fb (ix n)) (load (ω j) ((0, j) : Fin 1 × J)) = load (ω j) ((n, j) : Fin N × J) := fun j => by
    unfold load
    rw [map_sum]
    refine sum_congr rfl fun α _ => ?_
    rw [map_smul, map_add]
    unfold Fr; rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]; rfl
  rw [e1]; unfold elem
  rw [map_mul, map_mul, e2, map_add, map_one, map_sum]
  simp only [e3]

/-- **All steps in order.** -/
theorem steps_prod (N : ℕ) (c : ℝ) : NormedSpace.exp (Kin p q' s d fun _ : Fin N × J => c) * Rho Λ (κsl ω c0 N)
    = ((List.finRange N).map fun n => (zop p q' s d c (κsl ω c0 1)).X (Fin N × J) (ix n)).prod := by
  have hm : ∀ k l : Fin N × J, (st k false : Ext A₀ (Fin N × J)) ≠ st l true := fun k l => st_ne (by simp)
  have e1 : κsl ω c0 N = ((List.finRange N).map fun n => Fr (fb (ix n)) (κsl ω c0 1)).prod := by
    unfold κsl; exact congrArg List.prod (List.map_congr_left fun n _ => elem_Fr ω c0 n)
  rw [Kin_sum, e1, exp_list _ fun i j => Q2_comm hm (Q2_sub _ (Kn_mem p q' s d (ix i) c)) (Q2_sub _ (Kn_mem p q' s d (ix j) c)), Rho_list]
  refine (mul_split _ (List.nodup_finRange N) _ _ fun n n' h => ?_).symm
  exact exp_inter (rho_other (fun k l e => h (Prod.mk.inj e).1) _ (Kn_mem p q' s d (ix n') c)).eq
end nat

/-! ### Products with one or two special factors -/
section prods
variable {R : Type} [Monoid R]
theorem map_fin (N : ℕ) : ∀ F : ℕ → R, ((List.finRange N).map fun j => F j.val) = (List.range N).map F := by
  induction N with
  | zero => intro F; rfl
  | succ N ih =>
    intro F
    rw [List.finRange_succ, List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, List.map_map]
    exact congrArg (F 0 :: ·) (ih fun j => F (j + 1))
theorem prod0 {S : R} {F : ℕ → R} : ∀ N : ℕ, (∀ j < N, F j = S) → ((List.range N).map F).prod = S ^ N := by
  intro N
  induction N with
  | zero => intro _; rw [pow_zero]; rfl
  | succ N ih => intro h; rw [List.range_succ, List.map_append, List.prod_append, ih fun j hj => h j (by omega), List.map_singleton, List.prod_singleton, h N (by omega), pow_succ]
theorem prod1 {S Q : R} {F : ℕ → R} {n : ℕ} (hn : F n = Q) : ∀ N : ℕ, n < N → (∀ j < N, j ≠ n → F j = S) → ((List.range N).map F).prod = S ^ n * Q * S ^ (N - n - 1) := by
  intro N
  induction N with
  | zero => intro h; omega
  | succ N ih =>
    intro h1 h
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    by_cases e : n = N
    · subst e; rw [prod0 n fun j hj => h j (by omega) (by omega), hn, show n + 1 - n - 1 = 0 by omega, pow_zero, mul_one]
    · rw [ih (by omega) fun j hj hj' => h j (by omega) hj', h N (by omega) (Ne.symm e), show N + 1 - n - 1 = (N - n - 1) + 1 by omega, pow_succ, ← mul_assoc]
theorem prod2 {S Q Q' : R} {F : ℕ → R} {n m : ℕ} (hnm : n < m) (hn : F n = Q) (hm : F m = Q') : ∀ N : ℕ, m < N → (∀ j < N, j ≠ n → j ≠ m → F j = S) →
    ((List.range N).map F).prod = S ^ n * Q * S ^ (m - n - 1) * Q' * S ^ (N - m - 1) := by
  intro N
  induction N with
  | zero => intro h; omega
  | succ N ih =>
    intro h1 h
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    by_cases e : m = N
    · subst e; rw [prod1 hn m hnm fun j hj hj' => h j (by omega) hj' (by omega), hm, show m + 1 - m - 1 = 0 by omega, pow_zero, mul_one]
    · rw [ih (by omega) fun j hj hj' => h j (by omega) hj', h N (by omega) (by omega) (Ne.symm e), show N + 1 - m - 1 = (N - m - 1) + 1 by omega, pow_succ, ← mul_assoc]
end prods

theorem ins {m : Type} [Fintype m] [DecidableEq m] {N : ℕ} (c : Matrix m m ℂ) (Z : Fin N → Matrix m m ℂ) (n : Fin N) (l : List (Fin N)) (hl : l.Pairwise (· < ·))
    (hn : n ∈ l) (h : ∀ j, j < n → Commute c (Z j)) : c * (l.map Z).prod = (l.map fun j => if j = n then c * Z j else Z j).prod := by
  induction l with
  | nil => exact absurd hn List.not_mem_nil
  | cons i l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hl
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    by_cases e : i = n
    · have h3 : (l.map fun j => if j = n then c * Z j else Z j) = l.map Z := List.map_congr_left fun j hj => if_neg (e ▸ (h1 j hj).ne')
      rw [h3, if_pos e, mul_assoc]
    · have hn' := (List.mem_cons.1 hn).resolve_left (Ne.symm e)
      rw [if_neg e, ← ih h2 hn', ← mul_assoc, (h i (h1 n hn')).eq, mul_assoc]

/-! ### Letters in the slot -/
section letters
variable {Λ A₀ J B : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A₀] [LinearOrder A₀] [Fintype J] [LinearOrder J] [Fintype B] {N : ℕ}
  (p q' : B → Λ) (s : B → ℝ) (d : B → ℂ × ℂ) (ω : J → A₀ → ℝ) (c0 : FreeAlgebra ℝ (A₀ × A₀)) (c : ℝ)

/-- The electron operator of one step. -/
def Sone : Mat (Λ ×ₗ A₀) := TT ((zop p q' s d c (κsl ω c0 1)).X (Fin 1 × J) id)
/-- One step with one letter. -/
def Qone (x : Λ) (j : J) (τ : Bool) : Mat (Λ ×ₗ A₀) := TT ((lop x ((0, j) : Fin 1 × J) τ).X (Fin 1 × J) id * (zop p q' s d c (κsl ω c0 1)).X (Fin 1 × J) id)
/-- One step with two letters. -/
def Qtwo (x : Λ) (i j : J) (τ : Bool) : Mat (Λ ×ₗ A₀) :=
  TT ((lop x ((0, i) : Fin 1 × J) τ).X (Fin 1 × J) id * ((lop x ((0, j) : Fin 1 × J) τ).X (Fin 1 × J) id * (zop p q' s d c (κsl ω c0 1)).X (Fin 1 × J) id))
/-- The letter `j` of the step `n` at the point `x`. -/
def lb (x : Λ) (n : Fin N) (j : J) (τ : Bool) : Mat (Λ ×ₗ Ext A₀ (Fin N × J)) := wl (toLex (x, st (n, j) τ)) τ

theorem lb_comm (x : Λ) {n m : Fin N} (h : m ≠ n) (j : J) (τ : Bool) : Commute (lb x n j τ) ((zop p q' s d c (κsl ω c0 1)).X (Fin N × J) (ix m)) := by
  have hk : ∀ l : Fin 1 × J, ix m l ≠ (n, j) := fun l e => h (Prod.mk.inj e).1
  have h1 : Commute (lb (A₀ := A₀) x n j τ) (NormedSpace.exp (Kn p q' s d (ix m) c)) := exp_inter (letter_Q2 hk x τ (Kn_mem p q' s d (ix m) c)).eq
  exact h1.mul_right (letter_Rho hk x τ _)

theorem TR_none : TR ω c0 (NormedSpace.exp (Kin p q' s d fun _ : Fin N × J => c)) = Sone p q' s d ω c0 c ^ N := by
  unfold TR; rw [steps_prod, fac N fun _ => zop p q' s d c (κsl ω c0 1)]
  exact (congrArg List.prod (map_fin N fun _ => Sone p q' s d ω c0 c)).trans (prod0 N fun _ _ => rfl)

theorem TR_pair (x : Λ) {n m : Fin N} (h : n < m) (i j : J) (τ : Bool) : TR ω c0 (lb x n i τ * lb x m j τ * NormedSpace.exp (Kin p q' s d fun _ : Fin N × J => c))
    = Sone p q' s d ω c0 c ^ n.1 * Qone p q' s d ω c0 c x i τ * Sone p q' s d ω c0 c ^ (m.1 - n.1 - 1) * Qone p q' s d ω c0 c x j τ * Sone p q' s d ω c0 c ^ (N - m.1 - 1) := by
  set Z := zop p q' s d c (κsl ω c0 1) with hZ
  have hs := List.pairwise_lt_finRange N
  unfold TR
  rw [mul_assoc, steps_prod, mul_assoc, ins (lb x m j τ) _ m _ hs (List.mem_finRange m) fun k hk => lb_comm p q' s d ω c0 c x hk.ne j τ,
    ins (lb x n i τ) _ n _ hs (List.mem_finRange n) fun k hk => by
      rw [if_neg (hk.trans h).ne]; exact lb_comm p q' s d ω c0 c x hk.ne i τ]
  have e1 := fac N fun k => if k = n then (lop x ((0, i) : Fin 1 × J) τ).mul Z else if k = m then (lop x ((0, j) : Fin 1 × J) τ).mul Z else Z
  have e2 : ∀ k : Fin N, ((if k = n then (lop x ((0, i) : Fin 1 × J) τ).mul Z else if k = m then (lop x ((0, j) : Fin 1 × J) τ).mul Z else Z) : NatOp Λ A₀ (Fin 1 × J)).X (Fin N × J) (ix k)
      = if k = n then lb x n i τ * (if k = m then lb x m j τ * Z.X (Fin N × J) (ix k) else Z.X (Fin N × J) (ix k))
        else if k = m then lb x m j τ * Z.X (Fin N × J) (ix k) else Z.X (Fin N × J) (ix k) := fun k => by
    by_cases h1 : k = n
    · subst h1; rw [if_pos rfl, if_pos rfl, if_neg h.ne]; rfl
    · by_cases h2 : k = m
      · subst h2; rw [if_neg h1, if_pos rfl, if_neg h1, if_pos rfl]; rfl
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
  simp only [e2] at e1
  refine e1.trans ?_
  let F : ℕ → Mat (Λ ×ₗ A₀) := fun k => if k = n.1 then Qone p q' s d ω c0 c x i τ else if k = m.1 then Qone p q' s d ω c0 c x j τ else Sone p q' s d ω c0 c
  have e3 : ((List.finRange N).map fun k => TT (((if k = n then (lop x ((0, i) : Fin 1 × J) τ).mul Z else if k = m then (lop x ((0, j) : Fin 1 × J) τ).mul Z else Z) :
      NatOp Λ A₀ (Fin 1 × J)).X (Fin 1 × J) id)) = (List.finRange N).map fun k => F k.1 := List.map_congr_left fun k _ => by
    show _ = (if k.1 = n.1 then _ else if k.1 = m.1 then _ else _)
    by_cases h1 : k = n
    · rw [if_pos h1, if_pos (congrArg Fin.val h1)]; rfl
    · by_cases h2 : k = m
      · rw [if_neg h1, if_pos h2, if_neg fun e => h1 (Fin.ext e), if_pos (congrArg Fin.val h2)]; rfl
      · rw [if_neg h1, if_neg h2, if_neg fun e => h1 (Fin.ext e), if_neg fun e => h2 (Fin.ext e)]; rfl
  rw [e3, map_fin N F]
  have h' : n.1 < m.1 := h
  have f1 : F n.1 = Qone p q' s d ω c0 c x i τ := if_pos rfl
  have f2 : F m.1 = Qone p q' s d ω c0 c x j τ := (if_neg h'.ne').trans (if_pos rfl)
  have f3 : ∀ k < N, k ≠ n.1 → k ≠ m.1 → F k = Sone p q' s d ω c0 c := fun k _ k1 k2 => (if_neg k1).trans (if_neg k2)
  exact prod2 h' f1 f2 N m.2 f3

theorem TR_same (x : Λ) (n : Fin N) (i j : J) (τ : Bool) : TR ω c0 (lb x n i τ * lb x n j τ * NormedSpace.exp (Kin p q' s d fun _ : Fin N × J => c))
    = Sone p q' s d ω c0 c ^ n.1 * Qtwo p q' s d ω c0 c x i j τ * Sone p q' s d ω c0 c ^ (N - n.1 - 1) := by
  set Z := zop p q' s d c (κsl ω c0 1) with hZ
  have hs := List.pairwise_lt_finRange N
  unfold TR
  rw [mul_assoc, steps_prod, ins (lb x n i τ * lb x n j τ) _ n _ hs (List.mem_finRange n) fun k hk =>
    (lb_comm p q' s d ω c0 c x hk.ne i τ).mul_left (lb_comm p q' s d ω c0 c x hk.ne j τ)]
  have e1 := fac N fun k => if k = n then (lop x ((0, i) : Fin 1 × J) τ).mul ((lop x ((0, j) : Fin 1 × J) τ).mul Z) else Z
  have e2 : ∀ k : Fin N, ((if k = n then (lop x ((0, i) : Fin 1 × J) τ).mul ((lop x ((0, j) : Fin 1 × J) τ).mul Z) else Z) : NatOp Λ A₀ (Fin 1 × J)).X (Fin N × J) (ix k)
      = if k = n then lb x n i τ * lb x n j τ * Z.X (Fin N × J) (ix k) else Z.X (Fin N × J) (ix k) := fun k => by
    by_cases h1 : k = n
    · subst h1; rw [if_pos rfl, if_pos rfl, mul_assoc]; rfl
    · rw [if_neg h1, if_neg h1]
  simp only [e2] at e1
  refine e1.trans ?_
  let F : ℕ → Mat (Λ ×ₗ A₀) := fun k => if k = n.1 then Qtwo p q' s d ω c0 c x i j τ else Sone p q' s d ω c0 c
  have e3 : ((List.finRange N).map fun k => TT (((if k = n then (lop x ((0, i) : Fin 1 × J) τ).mul ((lop x ((0, j) : Fin 1 × J) τ).mul Z) else Z) :
      NatOp Λ A₀ (Fin 1 × J)).X (Fin 1 × J) id)) = (List.finRange N).map fun k => F k.1 := List.map_congr_left fun k _ => by
    show _ = (if k.1 = n.1 then _ else _)
    by_cases h1 : k = n
    · rw [if_pos h1, if_pos (congrArg Fin.val h1)]; rfl
    · rw [if_neg h1, if_neg fun e => h1 (Fin.ext e)]; rfl
  rw [e3, map_fin N F]
  have f1 : F n.1 = Qtwo p q' s d ω c0 c x i j τ := if_pos rfl
  have f3 : ∀ k < N, k ≠ n.1 → F k = Sone p q' s d ω c0 c := fun k _ k1 => if_neg k1
  exact prod1 f1 N n.2 f3
end letters
end EF
