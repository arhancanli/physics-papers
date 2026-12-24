/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.SymmetricSlot

/-!
# The slot operator is self-adjoint

`κsl`: the slot with `N` symmetric steps.  Reversal of time: `st (n,j) τ ↦ st (N+1-n,j) (not τ)`, electrons fixed, together with the adjoint (`sh`).
It leaves the quadratic terms of a bond unchanged if the weights are symmetric under the reversal of time (`sh_Sk`), and it turns the sorted product of
letters into the adjoint (`adj_BL`).  `Wop_herm`: `Wop` is self-adjoint for every gauge field and every source.
-/

open Matrix Finset
open scoped ComplexConjugate

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section adj
variable {Λ A₀ J : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A₀] [LinearOrder A₀] [Fintype J] [LinearOrder J] {N : ℕ}
  (ω : J → A₀ → ℝ) (c0 : FreeAlgebra ℝ (A₀ × A₀))

/-- One symmetric time step of one block. -/
def elem (n : Fin N) : FreeAlgebra ℝ (Ext A₀ (Fin N × J) × Ext A₀ (Fin N × J)) := emb c0 * (1 + ∑ j, load (ω j) ((n, j) : Fin N × J)) * emb c0
/-- The slot with `N` steps. -/
def κsl (N : ℕ) : FreeAlgebra ℝ (Ext A₀ (Fin N × J) × Ext A₀ (Fin N × J)) := ((List.finRange N).map (elem ω c0)).prod
/-- The micro-steps, for any order of the blocks. -/
def mic (N : ℕ) (Ls : List Λ) : List (Fin N × Λ) := (List.finRange N).flatMap fun n => Ls.map fun x => (n, x)

theorem mic_mem {Ls : List Λ} (h : ∀ x, x ∈ Ls) (i : Fin N × Λ) : i ∈ mic N Ls :=
  List.mem_flatMap.2 ⟨i.1, List.mem_finRange _, List.mem_map.2 ⟨i.2, h _, rfl⟩⟩
theorem mic_nodup {Ls : List Λ} (h : Ls.Nodup) : (mic N Ls).Nodup := (List.nodup_finRange N).product h

theorem blk_elem (x : Λ) (n : Fin N) : blk (cB x) (elem ω c0 n) = SS1 (lS (A₀ := A₀) ω) (gS fun _ => c0) (n, x) := by
  have h := blk_step ω (fun _ : Fin N => (1 : FreeAlgebra ℝ (A₀ × A₀))) x n
  rw [map_one, mul_one] at h
  have h2 : MM (lS (A₀ := A₀) ω) (gS (Λ := Λ) fun _ : Fin N => (1 : FreeAlgebra ℝ (A₀ × A₀))) (n, x) = 1 + ∑ s, lS (A₀ := A₀) ω (n, x) s := by
    unfold MM gS; rw [map_one, map_one, mul_one]
  unfold elem; rw [map_mul, map_mul, h, h2]; rfl

theorem Rho_sl {Ls : List Λ} (hLs : Ls.Perm (univ : Finset Λ).toList) : Rho Λ (κsl ω c0 N) = ((mic N Ls).map (SS1 (lS (A₀ := A₀) ω) (gS fun _ => c0))).prod := by
  have hnd : Ls.Nodup := hLs.nodup_iff.2 (nodup_toList _)
  have h1 : Rho Λ (κsl ω c0 N) = (Ls.map fun x => blk (cB x) (κsl ω c0 N)).prod := by
    unfold Rho
    refine ((hLs.map _).prod_eq' ?_).symm
    rw [List.pairwise_map]; exact hnd.imp fun h => blk_comm h _ _
  have e1 : ∀ x : Λ, blk (cB x) (κsl ω c0 N) = ((List.finRange N).map fun n => SS1 (lS (A₀ := A₀) ω) (gS fun _ => c0) (n, x)).prod := fun x => by
    unfold κsl; rw [map_list_prod, List.map_map]; congr 1
    exact List.map_congr_left fun n _ => blk_elem ω c0 x n
  rw [h1]; simp only [e1]
  rw [prod_swap _ hnd _ (fun x n => SS1 (lS (A₀ := A₀) ω) (gS fun _ => c0) (n, x)) fun x x' n n' h => by
    rw [← blk_elem ω c0 x n, ← blk_elem ω c0 x' n']; exact blk_comm h _ _]
  exact (flat _ _ fun i : Fin N × Λ => SS1 (lS (A₀ := A₀) ω) (gS fun _ => c0) i).symm

/-- The sorted electron product of the letters `z`. -/
def Qp (l : List (Fin N × Λ)) (z : Fin N × Λ → Finset (J ×ₗ Bool)) : Mat (Λ ×ₗ Ext A₀ (Fin N × J)) :=
  (l.map fun i => gS (J := J) (fun _ => c0) i * Qo (qS (A₀ := A₀) ω) i (z i) * gS (fun _ => c0) i).prod

theorem TT_BL {Ls : List Λ} (hLs : Ls.Perm (univ : Finset Λ).toList) (z : Fin N × Λ → Finset (J ×ₗ Bool)) :
    TT (BL bS z (mic N Ls) * Rho Λ (κsl ω c0 N)) = (-1 : ℂ) ^ Nat.choose ((mic N Ls).map fun i => (z i).card).sum 2 • TT (Qp ω c0 (mic N Ls) z) := by
  have hmem : ∀ x, x ∈ Ls := fun x => hLs.mem_iff.2 (mem_toList.2 (mem_univ x))
  have hnd : Ls.Nodup := hLs.nodup_iff.2 (nodup_toList _)
  have r := read_sym (storage (Λ := Λ) (ω := ω) (γ := fun _ : Fin N => c0)) z (mic N Ls) (mic_nodup hnd)
  have c := cover (A₀ := A₀) (J := J) (mic N Ls) (mic_mem hmem)
  have hJ := (jE_iso (Λ := Λ) (A₀ := A₀) (U := Fin N × J)).iso
  set J' := jE Λ A₀ (Fin N × J)
  rw [c, ← Rho_sl ω c0 hLs] at r
  have h1 : J'ᴴ * (J' * J'ᴴ) = J'ᴴ := by rw [← Matrix.mul_assoc, hJ, Matrix.one_mul]
  have h2 : (J' * J'ᴴ) * J' = J' := by rw [Matrix.mul_assoc, hJ, Matrix.mul_one]
  unfold TT
  calc J'ᴴ * (BL bS z (mic N Ls) * Rho Λ (κsl ω c0 N)) * J' = (J'ᴴ * (J' * J'ᴴ)) * (BL bS z (mic N Ls) * Rho Λ (κsl ω c0 N)) * ((J' * J'ᴴ) * J') := by rw [h1, h2]
    _ = J'ᴴ * ((J' * J'ᴴ) * BL bS z (mic N Ls) * Rho Λ (κsl ω c0 N) * (J' * J'ᴴ)) * J' := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [r, Matrix.mul_smul, Matrix.smul_mul]; congr 1
        show J'ᴴ * (Qp ω c0 (mic N Ls) z * (J' * J'ᴴ)) * J' = _
        calc _ = J'ᴴ * Qp ω c0 (mic N Ls) z * ((J' * J'ᴴ) * J') := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [h2]

/-! ### The reversal of time -/
def rk (k : Fin N × J) : Fin N × J := (Fin.rev k.1, k.2)
theorem rk_rk (k : Fin N × J) : rk (rk k) = k := by unfold rk; rw [Fin.rev_rev]
def re : Ext A₀ (Fin N × J) → Ext A₀ (Fin N × J) := Sum.map id fun k => (rk k.1, !k.2)
def rm (i : Λ ×ₗ Ext A₀ (Fin N × J)) : Λ ×ₗ Ext A₀ (Fin N × J) := toLex ((ofLex i).1, re (ofLex i).2)
def et (i : Λ ×ₗ Ext A₀ (Fin N × J)) : ℝ := Sum.elim (fun _ => 1) (fun _ => -1) (ofLex i).2
theorem re_re (b : Ext A₀ (Fin N × J)) : re (re b) = b := by
  rcases b with α | ⟨k, τ⟩
  · rfl
  · show (Sum.inr (rk (rk k), !(!τ)) : A₀ ⊕ ((Fin N × J) × Bool)) = Sum.inr (k, τ); rw [rk_rk, Bool.not_not]
theorem rm_inj : Function.Injective (rm (Λ := Λ) (A₀ := A₀) (J := J) (N := N)) := fun a b h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj (toLex.injective h)
  have h3 := congrArg re h2; rw [re_re, re_re] at h3
  exact ofLex.injective (Prod.ext h1 h3)
theorem et_sq (i : Λ ×ₗ Ext A₀ (Fin N × J)) : et i * et i = 1 := by
  obtain ⟨x, b⟩ := i
  rcases b with α | k
  · show (1 : ℝ) * 1 = 1; norm_num
  · show (-1 : ℝ) * -1 = 1; norm_num

theorem exists_rev (Λ A₀ J : Type) [Fintype Λ] [LinearOrder Λ] [Fintype A₀] [LinearOrder A₀] [Fintype J] [LinearOrder J] (N : ℕ) :
    ∃ U : Mat (Λ ×ₗ Ext A₀ (Fin N × J)), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ∀ i, U * a i * Uᴴ = (et i : ℂ) • a (rm i) := by
  let O : Matrix (Λ ×ₗ Ext A₀ (Fin N × J)) (Λ ×ₗ Ext A₀ (Fin N × J)) ℝ := Matrix.of fun i j => if j = rm i then et i else 0
  have hO : O * Oᵀ = 1 := by
    ext i j
    rw [mul_apply, sum_eq_single (rm i)]
    · show (if rm i = rm i then et i else 0) * (if rm i = rm j then et j else 0) = _
      rw [ite_eq_left rfl, one_apply]
      by_cases h : i = j
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, et_sq]
      · rw [ite_eq_right fun h' => h (rm_inj h'), ite_eq_right h, mul_zero]
    · intro k _ hk
      show (if k = rm i then et i else 0) * _ = 0
      rw [ite_eq_right hk, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  obtain ⟨U, h1, h2, h3⟩ := car_unitary hO
  have u1 : Uᴴ * U = 1 := ext_single fun ξ => by rw [← mulVec_mulVec, h1, one_mulVec]
  have u2 : U * Uᴴ = 1 := ext_single fun ξ => by rw [← mulVec_mulVec, h2, one_mulVec]
  refine ⟨U, u1, u2, fun i => ?_⟩
  have h4 : ∑ j, (O i j : ℂ) • a j = (et i : ℂ) • a (rm i) := by
    rw [sum_eq_single (rm i)]
    · show ((if rm i = rm i then et i else 0 : ℝ) : ℂ) • _ = _; rw [ite_eq_left rfl]
    · intro k _ hk; show ((if k = rm i then et i else 0 : ℝ) : ℂ) • _ = _; rw [ite_eq_right hk, Complex.ofReal_zero, zero_smul]
    · intro h; exact absurd (mem_univ _) h
  rw [h3, h4, mul_assoc, u2, mul_one]

section sharp
variable {U : Mat (Λ ×ₗ Ext A₀ (Fin N × J))} (u1 : Uᴴ * U = 1) (u2 : U * Uᴴ = 1) (u3 : ∀ i, U * a i * Uᴴ = (et i : ℂ) • a (rm i))

/-- The adjoint followed by the reversal of time. -/
def sh (U X : Mat (Λ ×ₗ Ext A₀ (Fin N × J))) : Mat (Λ ×ₗ Ext A₀ (Fin N × J)) := U * Xᴴ * Uᴴ
omit [LinearOrder J] in
theorem sh_add (X Y : Mat (Λ ×ₗ Ext A₀ (Fin N × J))) : sh U (X + Y) = sh U X + sh U Y := by unfold sh; rw [conjTranspose_add, mul_add, add_mul]
omit [LinearOrder J] in
theorem sh_smul (c : ℂ) (X : Mat (Λ ×ₗ Ext A₀ (Fin N × J))) : sh U (c • X) = conj c • sh U X := by
  unfold sh; rw [conjTranspose_smul, mul_smul_comm, smul_mul_assoc]; rfl
omit [LinearOrder J] in
theorem sh_neg (X : Mat (Λ ×ₗ Ext A₀ (Fin N × J))) : sh U (-X) = -sh U X := by unfold sh; rw [conjTranspose_neg, mul_neg, neg_mul]
omit [LinearOrder J] in
theorem sh_sub (X Y : Mat (Λ ×ₗ Ext A₀ (Fin N × J))) : sh U (X - Y) = sh U X - sh U Y := by rw [sub_eq_add_neg, sh_add, sh_neg, ← sub_eq_add_neg]
omit [LinearOrder J] in
theorem sh_zero : sh U (0 : Mat (Λ ×ₗ Ext A₀ (Fin N × J))) = 0 := by unfold sh; rw [conjTranspose_zero, mul_zero, zero_mul]
omit [LinearOrder J] in
theorem sh_sum {ι : Type} (s : Finset ι) (X : ι → Mat (Λ ×ₗ Ext A₀ (Fin N × J))) : sh U (∑ i ∈ s, X i) = ∑ i ∈ s, sh U (X i) := by
  unfold sh; rw [conjTranspose_sum, mul_sum, sum_mul]
include u2 in
omit [LinearOrder J] in
theorem sh_one : sh U (1 : Mat (Λ ×ₗ Ext A₀ (Fin N × J))) = 1 := by unfold sh; rw [conjTranspose_one, mul_one, u2]
include u1 in
omit [LinearOrder J] in
theorem sh_mul (X Y : Mat (Λ ×ₗ Ext A₀ (Fin N × J))) : sh U (X * Y) = sh U Y * sh U X := by
  unfold sh; rw [conjTranspose_mul]
  calc U * (Yᴴ * Xᴴ) * Uᴴ = U * Yᴴ * 1 * Xᴴ * Uᴴ := by rw [mul_one]; simp only [mul_assoc]
    _ = _ := by rw [← u1]; simp only [mul_assoc]
include u1 u2 in
omit [LinearOrder J] in
theorem sh_exp (X : Mat (Λ ×ₗ Ext A₀ (Fin N × J))) : sh U (NormedSpace.exp X) = NormedSpace.exp (sh U X) := by
  have h1 : U * Xᴴ = sh U X * U := by unfold sh; rw [mul_assoc, u1, mul_one]
  have h2 := exp_inter h1
  show U * (NormedSpace.exp X)ᴴ * Uᴴ = _
  rw [← Matrix.exp_conjTranspose, h2, mul_assoc, u2, mul_one]

include u3 in
theorem sh_wl (i : Λ ×ₗ Ext A₀ (Fin N × J)) (τ : Bool) : sh U (wl i τ) = (et i : ℂ) • wl (rm i) (!τ) := by
  cases τ
  · show U * (a i)ᴴ * Uᴴ = (et i : ℂ) • (a (rm i))ᴴ
    have h := congrArg conjTranspose (u3 i)
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, ← mul_assoc] at h
    exact h
  · show U * (a i)ᴴᴴ * Uᴴ = _
    rw [conjTranspose_conjTranspose]; exact u3 i
include u3 in
theorem sh_bm (x : Λ) (k : Fin N × J) : sh U (bm st x k) = -bp st x (rk k) := by
  have h := sh_wl u3 (toLex (x, st k false)) false
  refine h.trans ?_
  show ((-1 : ℝ) : ℂ) • _ = _; rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul ℂ]; rfl
include u3 in
theorem sh_bp (x : Λ) (k : Fin N × J) : sh U (bp st x k) = -bm st x (rk k) := by
  have h := sh_wl u3 (toLex (x, st k true)) true
  refine h.trans ?_
  show ((-1 : ℝ) : ℂ) • _ = _; rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul ℂ]; rfl

def rkE : Fin N × J ≃ Fin N × J := Function.Involutive.toPerm rk rk_rk

variable {g : Fin N × J → ℝ} {w : Fin N × J → Fin N × J → ℝ} (hg : ∀ k, g (rk k) = g k) (hw : ∀ k l, w l k = -w k l) (hwr : ∀ k l, w (rk k) (rk l) = w k l)
include u1 u3
include hg in
theorem sh_hh (u : ℂ) (x y : Λ) : sh U (hh st g u x y) = hh st g u x y := by
  unfold hh
  rw [sh_sum, ← Equiv.sum_comp rkE]
  refine sum_congr rfl fun k _ => ?_
  show sh U ((g (rk k) : ℂ) • (u • (bp st x (rk k) * bm st y (rk k)) + conj u • (bp st y (rk k) * bm st x (rk k)))) = _
  rw [sh_smul, sh_add, sh_smul, sh_smul, sh_mul u1, sh_mul u1, sh_bm u3, sh_bm u3, sh_bp u3, sh_bp u3, rk_rk, neg_mul_neg, neg_mul_neg, Complex.conj_ofReal, hg,
    Complex.conj_conj, add_comm]
include hw hwr in
theorem flipw {F : Fin N × J → Mat (Λ ×ₗ Ext A₀ (Fin N × J))} : ∑ k, ∑ l, (w k l : ℂ) • (F (rk l) * F (rk k)) = -∑ k, ∑ l, (w k l : ℂ) • (F k * F l) := by
  rw [sum_comm, ← Equiv.sum_comp rkE, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← Equiv.sum_comp rkE, ← sum_neg_distrib]
  refine sum_congr rfl fun l _ => ?_
  show (w (rk l) (rk k) : ℂ) • (F (rk (rk k)) * F (rk (rk l))) = _
  rw [rk_rk, rk_rk, hwr, hw, Complex.ofReal_neg, neg_smul]
include hw hwr in
theorem sh_Dm (x : Λ) : sh U (Dm st w x) = Dp st w x := by
  unfold Dm Dp
  rw [sh_smul, half_conj, ← smul_neg, ← flipw u1 u3 hw hwr, sh_sum]; congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [sh_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [sh_smul, sh_mul u1, sh_bm u3, sh_bm u3, neg_mul_neg, Complex.conj_ofReal]
include hw hwr in
theorem sh_Dp (x : Λ) : sh U (Dp st w x) = Dm st w x := by
  unfold Dm Dp
  have h := flipw u1 u3 hw hwr (F := fun k => bm (Λ := Λ) (st (A₀ := A₀)) x k)
  rw [sh_neg, sh_smul, half_conj, ← smul_neg]; congr 1
  rw [← neg_neg (∑ k, ∑ l, (w k l : ℂ) • (bm st x k * bm st x l)), ← h, sh_sum]; congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [sh_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [sh_smul, sh_mul u1, sh_bp u3, sh_bp u3, neg_mul_neg, Complex.conj_ofReal]
include hg hw hwr in
theorem sh_Sk (x y : Λ) (s : ℝ) (v : ℂ × ℂ) : sh U (Sk st g w x y s v) = Sk st g w x y s v := by
  unfold Sk src
  simp only [sh_add, sh_neg, sh_smul, sh_sub, sh_hh u1 u3 hg, sh_Dm u1 u3 hw hwr, sh_Dp u1 u3 hw hwr, map_pow, Complex.conj_conj, Complex.conj_ofReal]
  rw [add_comm (v.2 • _)]
end sharp
end adj
end EF
