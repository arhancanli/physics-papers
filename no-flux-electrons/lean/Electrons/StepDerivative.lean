/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.SingleSteps

/-!
# The derivative of one time step with respect to its length

`S(δ)`: the electron operator of one step of length `δ`, hopping `δ lam`, block operator `1 - (δ/2) κ` on both sides.
`Sone_zero`: `S(0) = 1`; `Sone_deriv`: `S'(0) = -H`, `H = Hb κ ω lam` the Hamiltonian of the electrons (blocks and hopping in the field);
`Qone_zero`: one step with one letter is `a_j` or `-a_j*` at `δ = 0`; `Qone_cont`, `Qtwo_cont`: continuity.
-/

open Matrix Finset
open scoped ComplexConjugate Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section deriv
variable {m : Type} [Fintype m] [DecidableEq m]
theorem listprod_deriv {ι : Type} (F : ι → ℝ → Matrix m m ℂ) (l : List ι) (h : ∀ i, ∃ D, HasDerivAt (F i) D 0) : ∃ D, HasDerivAt (fun δ => (l.map fun i => F i δ).prod) D 0 := by
  induction l with
  | nil => exact ⟨0, hasDerivAt_const _ _⟩
  | cons i l ih =>
    obtain ⟨D, hD⟩ := h i
    obtain ⟨D', hD'⟩ := ih
    exact ⟨_, hD.mul hD'⟩
theorem listprod_deriv1 {ι : Type} (F : ι → ℝ → Matrix m m ℂ) (D : ι → Matrix m m ℂ) (h1 : ∀ i, F i 0 = 1) (h : ∀ i, HasDerivAt (F i) (D i) 0) (l : List ι) :
    HasDerivAt (fun δ => (l.map fun i => F i δ).prod) (l.map D).sum 0 := by
  induction l with
  | nil => exact hasDerivAt_const _ _
  | cons i l ih =>
    have e : (l.map fun i => F i 0).prod = 1 := List.prod_eq_one fun x hx => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; exact h1 j
    have h2 := (h i).mul ih
    rw [e, h1 i, mul_one, one_mul] at h2
    exact h2
/-- `1 - (δ/2) A`. -/
theorem lin_deriv (A : Matrix m m ℂ) : HasDerivAt (fun δ : ℝ => 1 - ((δ / 2 : ℝ) : ℂ) • A) (-((1 / 2 : ℂ) • A)) 0 := by
  have h1 : HasDerivAt (fun δ : ℝ => ((δ / 2 : ℝ) : ℂ)) (1 / 2 : ℂ) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).div_const 2).ofReal_comp
    simpa using h
  simpa using (h1.smul_const A).const_sub 1
end deriv

section step
variable {Λ A₀ J B : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A₀] [LinearOrder A₀] [Fintype J] [LinearOrder J] [Fintype B]
  (p q' : B → Λ) (s : B → ℝ) (d : B → ℂ × ℂ) (κ : FreeAlgebra ℝ (A₀ × A₀)) (ω : J → A₀ → ℝ) (lam : ℝ)

/-- The block operators of one step of length `δ`. -/
def Rd (δ : ℝ) : Mat (Λ ×ₗ Ext A₀ (Fin 1 × J)) := Rho Λ (κsl ω (cst κ (δ / 2)) 1)
/-- One step of length `δ`. -/
def Sd (δ : ℝ) : Mat (Λ ×ₗ A₀) := Sone p q' s d ω (cst κ (δ / 2)) (δ * lam)
def Qd (x : Λ) (j : J) (τ : Bool) (δ : ℝ) : Mat (Λ ×ₗ A₀) := Qone p q' s d ω (cst κ (δ / 2)) (δ * lam) x j τ
def Q2d (x : Λ) (i j : J) (τ : Bool) (δ : ℝ) : Mat (Λ ×ₗ A₀) := Qtwo p q' s d ω (cst κ (δ / 2)) (δ * lam) x i j τ

theorem cst_zero : cst κ (0 / 2) = 1 := by unfold cst; rw [zero_div, zero_smul, sub_zero]

theorem Kn_lin (c : ℝ) : Kn (A₀ := A₀) (J := J) p q' s d id c = (c : ℂ) • Kn p q' s d id 1 := by
  unfold Kn; rw [smul_sum]
  refine sum_congr rfl fun β _ => ?_
  have h : hh (fun k τ => st (id k) τ) (fun _ : Fin 1 × J => c) (d β).1 (p β) (q' β) = (c : ℂ) • hh (fun k τ => st (A₀ := A₀) (id k) τ) (fun _ : Fin 1 × J => 1) (d β).1 (p β) (q' β) := by
    unfold hh; rw [smul_sum]; refine sum_congr rfl fun k _ => ?_; rw [Complex.ofReal_one, one_smul]
  rw [h, smul_neg, smul_comm]

/-- The step operator before the storage is read. -/
theorem zop_eq (δ : ℝ) : (zop p q' s d (δ * lam) (κsl ω (cst κ (δ / 2)) 1)).X (Fin 1 × J) id
    = NormedSpace.exp ((δ : ℂ) • ((lam : ℂ) • Kn (A₀ := A₀) (J := J) p q' s d id 1)) * Rd (Λ := Λ) κ ω δ := by
  show NormedSpace.exp (Kn p q' s d id (δ * lam)) * Rho Λ (Fr (fb id) _) = _
  rw [Fr_id, Kn_lin, Complex.ofReal_mul, mul_smul]; rfl

theorem Rd_deriv : ∃ D, HasDerivAt (Rd (Λ := Λ) κ ω) D 0 := by
  unfold Rd Rho
  refine listprod_deriv (fun x δ => blk (cB x) (κsl ω (cst κ (δ / 2)) 1)) _ fun x => ?_
  have e : ∀ δ : ℝ, blk (cB (A := Ext A₀ (Fin 1 × J)) x) (κsl ω (cst κ (δ / 2)) 1) = (1 - ((δ / 2 : ℝ) : ℂ) • blk (cB x) (emb κ))
      * blk (cB x) (1 + ∑ j, load (ω j) ((0, j) : Fin 1 × J)) * (1 - ((δ / 2 : ℝ) : ℂ) • blk (cB x) (emb κ)) := fun δ => by
    have e1 : κsl ω (cst κ (δ / 2)) 1 = elem ω (cst κ (δ / 2)) 0 := by
      unfold κsl; rw [List.finRange_succ, List.finRange_zero, List.map_nil, List.map_singleton, List.prod_singleton]
    rw [e1]; unfold elem cst
    rw [map_mul, map_mul, map_sub, map_one, map_smul, map_sub, map_one, map_smul, coe_smul']
  have h1 := lin_deriv (blk (cB (A := Ext A₀ (Fin 1 × J)) x) (emb κ))
  exact ⟨_, ((h1.mul_const _).mul h1).congr_of_eventuallyEq (Filter.Eventually.of_forall e)⟩

/-- `X ↦ J* X J` is continuous and linear. -/
def TTl : Mat (Λ ×ₗ Ext A₀ (Fin 1 × J)) →L[ℝ] Mat (Λ ×ₗ A₀) :=
  LinearMap.toContinuousLinearMap ⟨⟨TT, TT_add⟩, fun c X => by
    show TT (c • X) = c • TT X
    rw [coe_smul', coe_smul', TT_smul]⟩

theorem step_deriv (Y : Mat (Λ ×ₗ Ext A₀ (Fin 1 × J))) {D : Mat (Λ ×ₗ Ext A₀ (Fin 1 × J))} (hD : HasDerivAt (Rd (Λ := Λ) κ ω) D 0) :
    HasDerivAt (fun δ : ℝ => TT (Y * (zop p q' s d (δ * lam) (κsl ω (cst κ (δ / 2)) 1)).X (Fin 1 × J) id))
      (TT (Y * ((lam : ℂ) • Kn p q' s d id 1 * Rd κ ω 0 + D))) 0 := by
  have h1 := hasDerivAt_exp_smul_const ((lam : ℂ) • Kn (A₀ := A₀) (J := J) p q' s d id 1) ((0 : ℝ) : ℂ)
  have h2 := HasDerivAt.scomp (h := fun u : ℝ => (u : ℂ)) (x := (0 : ℝ)) h1 (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ)))
  have h3 := ((h2.mul hD).const_mul Y)
  have h4 := (TTl (Λ := Λ) (A₀ := A₀) (J := J)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
  refine (h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun δ => ?_)).congr_deriv ?_
  · show TT _ = TT _; rw [zop_eq]; rfl
  · show TT (Y * ((1 : ℂ) • (NormedSpace.exp (((0 : ℝ) : ℂ) • _) * _) * Rd κ ω 0 + NormedSpace.exp (((0 : ℝ) : ℂ) • _) * D)) = _
    rw [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, one_mul, one_mul, one_smul]

theorem Qd_cont (x : Λ) (j : J) (τ : Bool) : ContinuousAt (Qd p q' s d κ ω lam x j τ) 0 := by
  obtain ⟨D, hD⟩ := Rd_deriv (Λ := Λ) κ ω
  exact (step_deriv p q' s d κ ω lam ((lop x ((0, j) : Fin 1 × J) τ).X (Fin 1 × J) id) hD).continuousAt
theorem Q2d_cont (x : Λ) (i j : J) (τ : Bool) : ContinuousAt (Q2d p q' s d κ ω lam x i j τ) 0 := by
  obtain ⟨D, hD⟩ := Rd_deriv (Λ := Λ) κ ω
  have h := (step_deriv p q' s d κ ω lam ((lop x ((0, i) : Fin 1 × J) τ).X (Fin 1 × J) id * (lop x ((0, j) : Fin 1 × J) τ).X (Fin 1 × J) id) hD).continuousAt
  refine h.congr (Filter.Eventually.of_forall fun δ => ?_)
  show TT _ = TT _; rw [mul_assoc]

/-! ### The values at `δ = 0` -/
theorem gE_one (x : Λ) : (gE (1 : FreeAlgebra ℝ (A₀ × A₀)) x : Mat (Λ ×ₗ A₀)) = 1 := map_one _

/-- Reading letters at one time, the blocks in the order `Ls`. -/
theorem read_one {Ls : List Λ} (hLs : Ls.Perm (univ : Finset Λ).toList) (z : Fin 1 × Λ → Finset (J ×ₗ Bool)) :
    TT (BL (bS (A₀ := A₀)) z (Ls.map fun x => (0, x)) * Rd (Λ := Λ) κ ω 0)
      = (-1 : ℂ) ^ Nat.choose ((Ls.map fun x => (z (0, x)).card).sum) 2 • (Ls.map fun x => Qo (qE ω) ((0, x) : Fin 1 × Λ) (z (0, x))).prod := by
  have e1 : mic 1 Ls = Ls.map fun x => ((0, x) : Fin 1 × Λ) := by
    unfold mic; rw [List.finRange_succ, List.finRange_zero, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have h := TT_BL ω (1 : FreeAlgebra ℝ (A₀ × A₀)) hLs z
  rw [TT_Qp, e1, List.map_map] at h
  unfold Rd; rw [cst_zero, h]
  congr 1
  unfold Qe; rw [List.map_map]; congr 1
  refine List.map_congr_left fun x _ => ?_
  show gE 1 x * Qo (qE ω) (0, x) (z (0, x)) * gE 1 x = _
  rw [gE_one, one_mul, mul_one]

theorem Qo_none (i : Fin 1 × Λ) : Qo (qE (A₀ := A₀) ω) i ∅ = 1 := by unfold Qo; rw [card_empty, ite_eq_left rfl]
theorem Qo_single (i : Fin 1 × Λ) (u : J ×ₗ Bool) : Qo (qE (A₀ := A₀) ω) i {u} = qE ω i u := by unfold Qo; simp

theorem TT_R0 : TT (Rd (Λ := Λ) κ ω 0) = 1 := by
  have h := read_one (Λ := Λ) κ ω (List.Perm.refl _) fun _ => ∅
  rw [BL_empty, one_mul] at h
  rw [h]
  have e : ((univ : Finset Λ).toList.map fun x => Qo (qE (A₀ := A₀) ω) ((0, x) : Fin 1 × Λ) ∅).prod = 1 :=
    List.prod_eq_one fun y hy => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy; exact Qo_none ω _
  rw [e]; simp

theorem exists_front (x : Λ) : ∃ l : List Λ, (x :: l).Perm (univ : Finset Λ).toList :=
  ⟨(univ : Finset Λ).toList.erase x, (List.perm_cons_erase (mem_toList.2 (mem_univ x))).symm⟩

/-- **One letter.** -/
theorem TT_one (x : Λ) (j : J) (τ : Bool) : TT ((lop x ((0, j) : Fin 1 × J) τ).X (Fin 1 × J) id * Rd (Λ := Λ) κ ω 0) = qE ω ((0, x) : Fin 1 × Λ) (toLex (j, τ)) := by
  obtain ⟨l, hl⟩ := exists_front x
  have hnd : (x :: l).Nodup := hl.nodup_iff.2 (nodup_toList _)
  have hx := (List.nodup_cons.1 hnd).1
  let z : Fin 1 × Λ → Finset (J ×ₗ Bool) := fun i => if i.2 = x then {toLex (j, τ)} else ∅
  have zx : z (0, x) = {toLex (j, τ)} := if_pos rfl
  have zo : ∀ y ∈ l, z (0, y) = ∅ := fun y hy => by
    have h1 : y ≠ x := fun e => hx (by rw [← e]; exact hy)
    exact if_neg h1
  have h := read_one κ ω hl z
  have b1 : BL (bS (A₀ := A₀)) z ((x :: l).map fun x => (0, x)) = (lop x ((0, j) : Fin 1 × J) τ).X (Fin 1 × J) id := by
    show BL bS z (l.map fun x => (0, x)) * Bz (bS (0, x)) (z (0, x)) = _
    have e : BL (bS (A₀ := A₀)) z (l.map fun x => (0, x)) = BL bS (fun _ => ∅) (l.map fun x => (0, x)) := BL_congr fun i hi => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hi; exact zo y hy
    rw [e, BL_empty, one_mul, zx, Bz_single fun u v => bS_anti (0, x) u (0, x) v]; rfl
  have c1 : ((x :: l).map fun x => (z (0, x)).card).sum = 1 := by
    have e : (l.map fun x => (z (0, x)).card).sum = 0 := List.sum_eq_zero fun a ha => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha; rw [zo y hy, card_empty]
    rw [List.map_cons, List.sum_cons, e, zx, card_singleton]
  have p1 : ((x :: l).map fun x => Qo (qE (A₀ := A₀) ω) ((0, x) : Fin 1 × Λ) (z (0, x))).prod = qE ω ((0, x) : Fin 1 × Λ) (toLex (j, τ)) := by
    have e : (l.map fun x => Qo (qE (A₀ := A₀) ω) ((0, x) : Fin 1 × Λ) (z (0, x))).prod = 1 := List.prod_eq_one fun a ha => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha; rw [zo y hy]; exact Qo_none ω _
    rw [List.map_cons, List.prod_cons, e, mul_one, zx, Qo_single]
  rw [b1, c1, p1] at h
  rw [h]; simp

theorem TT_neg' {N : ℕ} (X : Mat (Λ ×ₗ Ext A₀ (Fin N × J))) : TT (-X) = -TT X := by
  have h := TT_smul (-1) X
  rwa [neg_one_smul, neg_one_smul] at h

/-- **The hopping of one letter pair.** -/
theorem TT_hop {x y : Λ} (hxy : x ≠ y) (j : J) : TT (bp (st (A₀ := A₀)) x ((0, j) : Fin 1 × J) * bm st y (0, j) * Rd (Λ := Λ) κ ω 0) = -((orb ω x j)ᴴ * orb ω y j) := by
  obtain ⟨l1, hl1⟩ := exists_front x
  have hy1 : y ∈ l1 := (List.mem_cons.1 (hl1.mem_iff.2 (mem_toList.2 (mem_univ y)))).resolve_left (Ne.symm hxy)
  obtain ⟨l, hl2⟩ : ∃ l, (y :: l).Perm l1 := ⟨l1.erase y, (List.perm_cons_erase hy1).symm⟩
  have hl : (x :: y :: l).Perm (univ : Finset Λ).toList := (hl2.cons x).trans hl1
  have hnd : (x :: y :: l).Nodup := hl.nodup_iff.2 (nodup_toList _)
  obtain ⟨n1, n2⟩ := List.nodup_cons.1 hnd
  have n3 := (List.nodup_cons.1 n2).1
  let z : Fin 1 × Λ → Finset (J ×ₗ Bool) := fun i => if i.2 = x then {toLex (j, true)} else if i.2 = y then {toLex (j, false)} else ∅
  have zx : z (0, x) = {toLex (j, true)} := if_pos rfl
  have zy : z (0, y) = {toLex (j, false)} := (if_neg hxy.symm).trans (if_pos rfl)
  have zo : ∀ u ∈ l, z (0, u) = ∅ := fun u hu => by
    have h1 : u ≠ x := fun e => n1 (by rw [← e]; exact List.mem_cons_of_mem _ hu)
    have h2 : u ≠ y := fun e => n3 (by rw [← e]; exact hu)
    exact (if_neg h1).trans (if_neg h2)
  have h := read_one κ ω hl z
  have b1 : BL (bS (A₀ := A₀)) z ((x :: y :: l).map fun x => (0, x)) = -(bp st x ((0, j) : Fin 1 × J) * bm st y (0, j)) := by
    show BL bS z (l.map fun x => (0, x)) * Bz (bS (0, y)) (z (0, y)) * Bz (bS (0, x)) (z (0, x)) = _
    have e : BL (bS (A₀ := A₀)) z (l.map fun x => (0, x)) = BL bS (fun _ => ∅) (l.map fun x => (0, x)) := BL_congr fun i hi => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hi; exact zo u hu
    rw [e, BL_empty, one_mul, zx, zy, Bz_single fun u v => bS_anti (0, x) u (0, x) v, Bz_single fun u v => bS_anti (0, y) u (0, y) v, bS_anti]; rfl
  have c1 : ((x :: y :: l).map fun x => (z (0, x)).card).sum = 2 := by
    have e : (l.map fun x => (z (0, x)).card).sum = 0 := List.sum_eq_zero fun a ha => by obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha; rw [zo u hu, card_empty]
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, e, zx, zy, card_singleton, card_singleton]
  have p1 : ((x :: y :: l).map fun x => Qo (qE (A₀ := A₀) ω) ((0, x) : Fin 1 × Λ) (z (0, x))).prod = -oE ω x j true * oE ω y j false := by
    have e : (l.map fun x => Qo (qE (A₀ := A₀) ω) ((0, x) : Fin 1 × Λ) (z (0, x))).prod = 1 := List.prod_eq_one fun a ha => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha; rw [zo u hu]; exact Qo_none ω _
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, e, mul_one, zx, zy, Qo_single, Qo_single]; rfl
  rw [b1, c1, p1] at h
  have e2 : TT (bp (st (A₀ := A₀)) x ((0, j) : Fin 1 × J) * bm st y (0, j) * Rd (Λ := Λ) κ ω 0) = -TT (-(bp st x ((0, j) : Fin 1 × J) * bm st y (0, j)) * Rd κ ω 0) := by
    rw [neg_mul, TT_neg', neg_neg]
  have o1 : (orb ω x j : Mat (Λ ×ₗ A₀))ᴴ = oE ω x j true := by
    unfold orb oE; rw [conjTranspose_sum]
    exact sum_congr rfl fun α _ => by rw [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal]; rfl
  rw [e2, h, o1]
  have c2 : Nat.choose 2 2 = 1 := by decide
  rw [c2, pow_one, neg_one_smul, neg_neg, neg_mul]; rfl

theorem Sd_zero : Sd (Λ := Λ) p q' s d κ ω lam 0 = 1 := by
  show TT ((zop p q' s d (0 * lam) (κsl ω (cst κ (0 / 2)) 1)).X (Fin 1 × J) id) = 1
  rw [zop_eq, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, one_mul, TT_R0]

theorem Qd_zero (x : Λ) (j : J) (τ : Bool) : Qd (Λ := Λ) p q' s d κ ω lam x j τ 0 = qE ω ((0, x) : Fin 1 × Λ) (toLex (j, τ)) := by
  show TT (_ * (zop p q' s d (0 * lam) (κsl ω (cst κ (0 / 2)) 1)).X (Fin 1 × J) id) = _
  rw [zop_eq, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, one_mul, TT_one]

/-- The blocks alone. -/
theorem TT_R_deriv : HasDerivAt (fun δ : ℝ => TT (Rd (Λ := Λ) κ ω δ)) (-∑ x, blk (cB x) κ) 0 := by
  have e : ∀ δ : ℝ, TT (Rd (Λ := Λ) κ ω δ) = ((univ : Finset Λ).toList.map fun x => (1 - ((δ / 2 : ℝ) : ℂ) • blk (cB x) κ) * (1 - ((δ / 2 : ℝ) : ℂ) • blk (cB x) κ)).prod := fun δ => by
    have h := w0_eq (Λ := Λ) (N := 1) (ω := ω) (c0 := cst κ (δ / 2))
    unfold w0 TR at h
    rw [one_mul] at h
    refine h.trans ?_
    unfold Qe mic
    rw [List.finRange_succ, List.finRange_zero, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    show gE (cst κ (δ / 2)) x * Qo (qE ω) (0, x) ∅ * gE (cst κ (δ / 2)) x = _
    have g1 : (gE (cst κ (δ / 2)) x : Mat (Λ ×ₗ A₀)) = 1 - ((δ / 2 : ℝ) : ℂ) • blk (cB x) κ := by
      unfold gE cst; rw [map_sub, map_one, map_smul, coe_smul']
    rw [Qo_none, mul_one, g1]
  have h1 := listprod_deriv1 (fun (x : Λ) (δ : ℝ) => (1 - ((δ / 2 : ℝ) : ℂ) • (blk (cB x) κ : Mat (Λ ×ₗ A₀))) * (1 - ((δ / 2 : ℝ) : ℂ) • blk (cB x) κ))
    (fun x => -blk (cB x) κ) (fun x => by simp) (fun x => by
      have h := (lin_deriv (blk (cB x) κ : Mat (Λ ×ₗ A₀))).mul (lin_deriv (blk (cB x) κ))
      refine h.congr_deriv ?_
      rw [zero_div, Complex.ofReal_zero, zero_smul, sub_zero, mul_one, one_mul, ← neg_add, ← add_smul]; norm_num) (univ : Finset Λ).toList
  refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall e)).congr_deriv ?_
  rw [Finset.sum_map_toList, sum_neg_distrib]

/-- **The derivative of one step is `-H`.** -/
theorem Sd_deriv (hpq : ∀ β, p β ≠ q' β) : HasDerivAt (Sd (Λ := Λ) p q' s d κ ω lam) (-Hb κ ω (fun _ => lam) p q' s fun β => (d β).1) 0 := by
  obtain ⟨D, hD⟩ := Rd_deriv (Λ := Λ) κ ω
  have h1 := step_deriv p q' s d κ ω lam 1 hD
  have h2 : TT D = -∑ x, blk (cB x) κ :=
    ((TTl (Λ := Λ) (A₀ := A₀) (J := J)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hD).unique (TT_R_deriv κ ω)
  refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun δ => ?_)).congr_deriv ?_
  · show TT _ = TT _; rw [one_mul]
  · rw [one_mul, TT_add, h2, smul_mul_assoc, TT_smul]
    have h3 : TT (Kn (A₀ := A₀) (J := J) p q' s d id 1 * Rd (Λ := Λ) κ ω 0)
        = ∑ β, (s β : ℂ) • ∑ j, ((d β).1 • ((orb ω (p β) j)ᴴ * orb ω (q' β) j) + conj (d β).1 • ((orb ω (q' β) j)ᴴ * orb ω (p β) j)) := by
      have l : ∀ X, TT X = (TTl (Λ := Λ) (A₀ := A₀) (J := J)) X := fun X => rfl
      unfold Kn
      rw [sum_mul, l, map_sum]
      refine sum_congr rfl fun β _ => ?_
      rw [← l, neg_mul, ← neg_one_smul ℂ, TT_smul, smul_mul_assoc, TT_smul, smul_comm]; congr 1
      unfold hh
      rw [sum_mul, l, map_sum, smul_sum, Fintype.sum_prod_type, Fin.sum_univ_one]
      refine sum_congr rfl fun j _ => ?_
      rw [← l, Complex.ofReal_one, one_smul, add_mul, TT_add, smul_mul_assoc, smul_mul_assoc, TT_smul, TT_smul]
      have a1 := TT_hop (A₀ := A₀) κ ω (hpq β) j
      have a2 := TT_hop (A₀ := A₀) κ ω (hpq β).symm j
      have b1 : TT (bp (fun k τ => st (A₀ := A₀) (id k) τ) (p β) ((0, j) : Fin 1 × J) * bm (fun k τ => st (id k) τ) (q' β) (0, j) * Rd (Λ := Λ) κ ω 0) = _ := a1
      have b2 : TT (bp (fun k τ => st (A₀ := A₀) (id k) τ) (q' β) ((0, j) : Fin 1 × J) * bm (fun k τ => st (id k) τ) (p β) (0, j) * Rd (Λ := Λ) κ ω 0) = _ := a2
      rw [b1, b2, neg_one_smul, smul_neg, smul_neg, neg_add, neg_neg, neg_neg]
    rw [h3]
    unfold Hb Kb hB
    rw [neg_add, sum_neg_distrib, neg_neg, smul_sum]
    congr 1
    refine sum_congr rfl fun β _ => ?_
    rw [smul_comm]; congr 1
    show (lam : ℂ) • ∑ j, ((d β).1 • ((orb ω (p β) j)ᴴ * orb ω (q' β) j) + conj (d β).1 • ((orb ω (q' β) j)ᴴ * orb ω (p β) j))
      = (d β).1 • ∑ j, (lam : ℂ) • ((orb ω (p β) j)ᴴ * orb ω (q' β) j) + ((d β).1 • ∑ j, (lam : ℂ) • ((orb ω (p β) j)ᴴ * orb ω (q' β) j))ᴴ
    rw [← smul_sum, conjTranspose_smul, conjTranspose_smul, conjTranspose_sum, sum_add_distrib, ← smul_sum, ← smul_sum, smul_add, smul_comm (lam : ℂ) (d β).1, smul_comm (lam : ℂ) (conj (d β).1)]
    congr 1
    rw [RCLike.star_def, Complex.conj_ofReal]; congr 2
    exact sum_congr rfl fun j _ => by rw [conjTranspose_mul, conjTranspose_conjTranspose]
end step
end EF
