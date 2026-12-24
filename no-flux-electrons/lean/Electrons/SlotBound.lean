/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.SlotAdjoint
import Electrons.SlotNorm

/-!
# `Wop` with symmetric time steps is self-adjoint, and the bound for its norm

* `adj_BL`: for every ordered product `Y` of letters, `(J* Y R J)* = J* Y♯ R J`, `♯` = adjoint and reversal of time, `R` = evolution of all blocks.
* `Wop_herm`; `slot_bound`: paper, equation (5.3), for `N` symmetric time steps, no hypothesis on `Wop` left.
-/

open Matrix Finset
open scoped ComplexConjugate

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section herm
variable {Λ A₀ J : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A₀] [LinearOrder A₀] [Fintype J] [LinearOrder J] {N : ℕ}
  (ω : J → A₀ → ℝ) (c0 : FreeAlgebra ℝ (A₀ × A₀))

def flp (s : J ×ₗ Bool) : J ×ₗ Bool := toLex ((ofLex s).1, !(ofLex s).2)
theorem flp_flp (s : J ×ₗ Bool) : flp (flp s) = s := ofLex.injective (Prod.ext rfl (Bool.not_not _))
theorem flp_inj : Function.Injective (flp (J := J)) := fun a b h => by rw [← flp_flp a, h, flp_flp]
def rh (i : Fin N × Λ) : Fin N × Λ := (Fin.rev i.1, i.2)
theorem rh_rh (i : Fin N × Λ) : rh (rh i) = i := Prod.ext (Fin.rev_rev _) rfl
def zr (z : Fin N × Λ → Finset (J ×ₗ Bool)) : Fin N × Λ → Finset (J ×ₗ Bool) := fun i => (z (rh i)).image flp
theorem zr_rh (z : Fin N × Λ → Finset (J ×ₗ Bool)) (i : Fin N × Λ) : zr z (rh i) = (z i).image flp := by unfold zr; rw [rh_rh]
theorem card_zr (z : Fin N × Λ → Finset (J ×ₗ Bool)) (i : Fin N × Λ) : (zr z (rh i)).card = (z i).card := by
  rw [zr_rh, card_image_of_injective _ flp_inj]

theorem bS_anti (i : Fin N × Λ) (s : J ×ₗ Bool) (j : Fin N × Λ) (t : J ×ₗ Bool) : bS (A₀ := A₀) i s * bS j t = -(bS j t * bS i s) :=
  (storage (Λ := Λ) (A₀ := A₀) (ω := fun _ _ => 0) (γ := fun _ : Fin N => 1)).bb i s j t

theorem BL_append {I S m : Type} [Fintype S] [LinearOrder S] [Fintype m] [DecidableEq m] (b : I → S → Matrix m m ℂ) (z : I → Finset S) (l1 l2 : List I) :
    BL b z (l1 ++ l2) = BL b z l2 * BL b z l1 := by
  induction l1 with
  | nil => show BL b z l2 = BL b z l2 * 1; rw [mul_one]
  | cons i l ih => show BL b z (l ++ l2) * Bz (b i) (z i) = BL b z l2 * (BL b z l * Bz (b i) (z i)); rw [ih, mul_assoc]

section sharp
variable {U : Mat (Λ ×ₗ Ext A₀ (Fin N × J))} (u1 : Uᴴ * U = 1) (u2 : U * Uᴴ = 1) (u3 : ∀ i, U * a i * Uᴴ = (et i : ℂ) • a (rm i))
include u3 in
theorem sh_bS (i : Fin N × Λ) (s : J ×ₗ Bool) : sh U (bS i s) = -bS (rh i) (flp s) := by
  have h := sh_wl u3 (sm i.2 (i.1, (ofLex s).1) (ofLex s).2) (ofLex s).2
  refine h.trans ?_
  show ((-1 : ℝ) : ℂ) • _ = _; rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul ℂ]; rfl

include u1 u2 u3
theorem sh_Bz (i : Fin N × Λ) (z : Finset (J ×ₗ Bool)) :
    ∃ c : ℂ, sh U (Bz (bS i) z) = c • Bz (bS (A₀ := A₀) (rh i)) (z.image flp) ∧ (z.card ≤ 1 → c = (-1) ^ z.card) := by
  have an : ∀ i : Fin N × Λ, ∀ u v : J ×ₗ Bool, bS (A₀ := A₀) i u * bS i v = -(bS i v * bS i u) := fun i u v => bS_anti i u i v
  by_cases hz : z.card ≤ 1
  · refine ⟨(-1) ^ z.card, ?_, fun _ => rfl⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hz with h | h
    · rw [card_eq_zero] at h; subst h; rw [Bz_empty, image_empty, Bz_empty, sh_one u2, card_empty, pow_zero, one_smul]
    · obtain ⟨s, rfl⟩ := card_eq_one.1 h
      rw [Bz_single (an i), image_singleton, Bz_single (an _), sh_bS u3, card_singleton, pow_one, neg_one_smul]
  · suffices h : ∃ c : ℂ, sh U (Bz (bS i) z) = c • Bz (bS (A₀ := A₀) (rh i)) (z.image flp) by
      obtain ⟨c, hc⟩ := h; exact ⟨c, hc, fun h => absurd h hz⟩
    clear hz
    induction z using Finset.induction_on with
    | empty => exact ⟨1, by rw [Bz_empty, image_empty, Bz_empty, sh_one u2, one_smul]⟩
    | insert u z hu ih =>
      obtain ⟨c, hc⟩ := ih
      have h1 := Bz_mul (an i) z u
      rw [ite_eq_right hu] at h1
      have hsg : (GD.sg u z : ℂ) * (GD.sg u z : ℂ) = 1 := by rw [← Complex.ofReal_mul]; exact_mod_cast GD.sg_sq u z
      have h2 : Bz (bS (A₀ := A₀) i) (insert u z) = (GD.sg u z : ℂ) • (Bz (bS i) z * bS i u) := by rw [h1, smul_smul, hsg, one_smul]
      have h3 : flp u ∉ z.image flp := fun h => by
        obtain ⟨v, hv, e⟩ := mem_image.1 h; exact hu (flp_inj e ▸ hv)
      have h4 := Bz_mul (an (rh i)) (z.image flp) (flp u)
      rw [ite_eq_right h3] at h4
      have h5 := odd_Bz (an (rh i)) (fun v => an (rh i) (flp u) v) (z.image flp)
      refine ⟨conj (GD.sg u z : ℂ) * (c * -((-1) ^ (z.image flp).card * (GD.sg (flp u) (z.image flp) : ℂ))), ?_⟩
      rw [h2, sh_smul, sh_mul u1, hc, sh_bS u3, mul_smul_comm, neg_mul, h5, h4, image_insert]
      simp only [mul_smul, neg_smul]

theorem sh_BL (z : Fin N × Λ → Finset (J ×ₗ Bool)) (l : List (Fin N × Λ)) : ∃ c : ℂ, sh U (BL bS z l) = c • BL (bS (A₀ := A₀)) (zr z) (l.map rh).reverse ∧
    ((∀ i, (z i).card ≤ 1) → c = (-1) ^ (l.map fun i => (z i).card).sum) := by
  induction l with
  | nil => exact ⟨1, by show sh U 1 = (1 : ℂ) • 1; rw [sh_one u2, one_smul], fun _ => by simp⟩
  | cons i l ih =>
    obtain ⟨c, h1, h2⟩ := ih
    obtain ⟨c', h3, h4⟩ := sh_Bz u1 u2 u3 i (z i)
    refine ⟨c' * c, ?_, fun hz => ?_⟩
    · have e1 : BL (bS (A₀ := A₀)) (zr z) [rh i] = Bz (bS (rh i)) ((z i).image flp) := by
        show 1 * Bz _ (zr z (rh i)) = _; rw [one_mul, zr_rh]
      show sh U (BL bS z l * Bz (bS i) (z i)) = _
      rw [sh_mul u1, h1, h3, List.map_cons, List.reverse_cons, BL_append, e1, smul_mul_assoc, mul_smul_comm, smul_smul]
    · rw [h2 hz, h4 (hz i), List.map_cons, List.sum_cons, pow_add]
end sharp

variable {c0} (hc : Herm c0)
include hc in
theorem gS_H (i : Fin N × Λ) : (gS (J := J) (fun _ : Fin N => c0) i)ᴴ = gS (A₀ := A₀) (fun _ => c0) i := by
  have h2 : (blk (cB i.2)).comp (emb (U := Fin N × J)) = blk fun α : A₀ => cB i.2 (el α) := by
    ext p; simp [blk, emb]
  have h1 : gS (J := J) (fun _ : Fin N => c0) i = blk (fun α : A₀ => cB i.2 (el α)) c0 := congrArg (fun f => f c0) h2
  have hc' := car_cB (A := Ext A₀ (Fin N × J)) i.2
  have h3 : CARf fun α : A₀ => cB i.2 (el α : Ext A₀ (Fin N × J)) := ⟨fun α β => hc'.cc _ _, fun α β => by
    rw [hc'.cd]
    by_cases e : α = β
    · subst e; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right e]; refine ite_eq_right ?_; exact fun e' => e (el_inj e')⟩
  rw [h1]; exact hc _ _ h3

theorem ob_H (x : Λ) (j : J) (τ : Bool) : (ob (A₀ := A₀) (K := Fin N) ω x j τ)ᴴ = ob ω x j (!τ) := by
  unfold ob; rw [conjTranspose_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal]
  cases τ
  · rfl
  · show _ • (a _)ᴴᴴ = _; rw [conjTranspose_conjTranspose]; rfl
theorem qS_H (i : Fin N × Λ) (s : J ×ₗ Bool) : (qS (A₀ := A₀) ω i s)ᴴ = -qS ω (rh i) (flp s) := by
  obtain ⟨j, τ⟩ := s
  cases τ
  · show (ob ω i.2 j false)ᴴ = -(-ob ω i.2 j true); rw [ob_H, neg_neg]; rfl
  · show (-ob ω i.2 j true)ᴴ = -(ob ω i.2 j false); rw [conjTranspose_neg, ob_H]; rfl

theorem Qo_H (i : Fin N × Λ) (z : Finset (J ×ₗ Bool)) (hz : z.card ≤ 1) : (Qo (qS (A₀ := A₀) ω) i z)ᴴ = (-1 : ℂ) ^ z.card • Qo (qS ω) (rh i) (z.image flp) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hz with h | h
  · rw [card_eq_zero] at h; subst h; unfold Qo; simp
  · obtain ⟨s, rfl⟩ := card_eq_one.1 h
    unfold Qo; rw [image_singleton]; simp [qS_H]

include hc in
theorem Qp_H (z : Fin N × Λ → Finset (J ×ₗ Bool)) (hz : ∀ i, (z i).card ≤ 1) (l : List (Fin N × Λ)) :
    (Qp ω c0 l z)ᴴ = (-1 : ℂ) ^ (l.map fun i => (z i).card).sum • Qp ω c0 (l.map rh).reverse (zr z) := by
  induction l with
  | nil => unfold Qp; simp
  | cons i l ih =>
    have e1 : Qp ω c0 (i :: l) z = gS (J := J) (fun _ => c0) i * Qo (qS (A₀ := A₀) ω) i (z i) * gS (fun _ => c0) i * Qp ω c0 l z := rfl
    have e2 : Qp ω c0 ((l.map rh).reverse ++ [rh i]) (zr z)
        = Qp ω c0 (l.map rh).reverse (zr z) * (gS (J := J) (fun _ => c0) i * Qo (qS (A₀ := A₀) ω) (rh i) ((z i).image flp) * gS (fun _ => c0) i) := by
      unfold Qp; rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, zr_rh]; rfl
    rw [e1, conjTranspose_mul, ih, conjTranspose_mul, conjTranspose_mul, gS_H hc, Qo_H ω i _ (hz i), List.map_cons, List.sum_cons, List.map_cons,
      List.reverse_cons, e2]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    · rw [pow_add]
    · simp only [mul_assoc]

theorem Qp_zero (z : Fin N × Λ → Finset (J ×ₗ Bool)) {l : List (Fin N × Λ)} {i : Fin N × Λ} (hi : i ∈ l) (hz : 1 < (z i).card) : Qp ω c0 l z = 0 := by
  unfold Qp
  refine List.prod_eq_zero (List.mem_map.2 ⟨i, hi, ?_⟩)
  have : Qo (qS (A₀ := A₀) ω) i (z i) = 0 := by unfold Qo; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [this, mul_zero, zero_mul]

theorem mic_rev (Ls : List Λ) : ((mic N Ls).map rh).reverse = mic N Ls.reverse := by
  unfold mic
  rw [List.map_flatMap, List.reverse_flatMap, List.finRange_reverse, List.flatMap_map]
  refine List.flatMap_congr fun n _ => ?_
  show ((Ls.map _).map _).reverse = _
  rw [List.map_map, ← List.map_reverse]
  exact List.map_congr_left fun x _ => Prod.ext (Fin.rev_rev _) rfl

theorem TT_smul (c : ℂ) (X : Mat (Λ ×ₗ Ext A₀ (Fin N × J))) : TT (c • X) = c • TT X := by unfold TT; rw [Matrix.mul_smul, Matrix.smul_mul]
theorem TT_add (X Y : Mat (Λ ×ₗ Ext A₀ (Fin N × J))) : TT (X + Y) = TT X + TT Y := by unfold TT; rw [Matrix.mul_add, Matrix.add_mul]
theorem TT_zero : TT (0 : Mat (Λ ×ₗ Ext A₀ (Fin N × J))) = 0 := by unfold TT; rw [Matrix.mul_zero, Matrix.zero_mul]
theorem TT_H (X : Mat (Λ ×ₗ Ext A₀ (Fin N × J))) : (TT X)ᴴ = TT Xᴴ := by
  unfold TT; rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

variable {U : Mat (Λ ×ₗ Ext A₀ (Fin N × J))} (u1 : Uᴴ * U = 1) (u2 : U * Uᴴ = 1) (u3 : ∀ i, U * a i * Uᴴ = (et i : ℂ) • a (rm i))
include hc u1 u2 u3 in
theorem adj_BL {Ls : List Λ} (hLs : Ls.Perm (univ : Finset Λ).toList) (z : Fin N × Λ → Finset (J ×ₗ Bool)) :
    (TT (BL bS z (mic N Ls) * Rho Λ (κsl ω c0 N)))ᴴ = TT (sh U (BL bS z (mic N Ls)) * Rho Λ (κsl ω c0 N)) := by
  have hmem : ∀ x, x ∈ Ls := fun x => hLs.mem_iff.2 (mem_toList.2 (mem_univ x))
  obtain ⟨c, h1, h2⟩ := sh_BL u1 u2 u3 z (mic N Ls)
  have t1 := TT_BL ω c0 hLs z
  have t2 := TT_BL ω c0 ((List.reverse_perm Ls).trans hLs) (zr z)
  have hcard : ((mic N Ls.reverse).map fun i => (zr z i).card).sum = ((mic N Ls).map fun i => (z i).card).sum := by
    rw [← mic_rev, List.map_reverse, List.sum_reverse, List.map_map]
    congr 1; exact List.map_congr_left fun i _ => card_zr z i
  rw [mic_rev] at h1
  rw [h1, t1, smul_mul_assoc, TT_smul, t2, hcard, conjTranspose_smul, TT_H]
  have hs : star ((-1 : ℂ) ^ Nat.choose ((mic N Ls).map fun i => (z i).card).sum 2) = (-1) ^ Nat.choose ((mic N Ls).map fun i => (z i).card).sum 2 := by
    rw [star_pow, star_neg, star_one]
  rw [hs]
  by_cases hz : ∀ i, (z i).card ≤ 1
  · rw [h2 hz, Qp_H ω hc z hz, mic_rev, TT_smul, smul_smul, smul_smul, mul_comm]
  · obtain ⟨i, hi⟩ := not_forall.1 hz
    rw [Qp_zero ω z (mic_mem hmem i) (not_le.1 hi), Qp_zero ω (zr z) (mic_mem (fun x => List.mem_reverse.2 (hmem x)) (rh i)) (by rw [card_zr]; exact not_le.1 hi)]
    simp only [conjTranspose_zero, TT_zero, smul_zero]

include hc u1 u2 u3 in
theorem adj_span {Ls : List Λ} (hLs : Ls.Perm (univ : Finset Λ).toList) {Y : Mat (Λ ×ₗ Ext A₀ (Fin N × J))}
    (hY : Y ∈ Submodule.span ℂ (Set.range fun z => BL bS z (mic N Ls))) : (TT (Y * Rho Λ (κsl ω c0 N)))ᴴ = TT (sh U Y * Rho Λ (κsl ω c0 N)) := by
  induction hY using Submodule.span_induction with
  | mem Y hy => obtain ⟨z, rfl⟩ := hy; exact adj_BL ω hc u1 u2 u3 hLs z
  | zero => rw [sh_zero, zero_mul, TT_zero, conjTranspose_zero]
  | add Y Z _ _ h h' => rw [sh_add, add_mul, add_mul, TT_add, TT_add, conjTranspose_add, h, h']
  | smul c Y _ h => rw [sh_smul, smul_mul_assoc, smul_mul_assoc, TT_smul, TT_smul, conjTranspose_smul, h]; rfl

theorem Sk_span (g : Fin N × J → ℝ) (w : Fin N × J → Fin N × J → ℝ) (x y : Λ) (s : ℝ) (v : ℂ × ℂ) : Sk (st (A₀ := A₀)) g w x y s v ∈
    Submodule.span ℂ (Set.range fun p : ((Fin N × Λ) × (J ×ₗ Bool)) × ((Fin N × Λ) × (J ×ₗ Bool)) => bS (A₀ := A₀) p.1.1 p.1.2 * bS p.2.1 p.2.2) := by
  have h : Q2 (Λ := Λ) (st (A₀ := A₀) (U := Fin N × J)) ≤ Submodule.span ℂ (Set.range fun p : ((Fin N × Λ) × (J ×ₗ Bool)) × ((Fin N × Λ) × (J ×ₗ Bool)) =>
      bS (A₀ := A₀) p.1.1 p.1.2 * bS p.2.1 p.2.2) := by
    unfold Q2
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨⟨x, k, τ⟩, ⟨y, l, σ⟩⟩, rfl⟩
    refine Submodule.subset_span ⟨(((k.1, x), toLex (k.2, τ)), ((l.1, y), toLex (l.2, σ))), ?_⟩
    cases τ <;> cases σ <;> rfl
  exact h (Sk_mem (g := g) (w := w) x y s v)

variable {B : Type} [Fintype B] (p q' : B → Λ) (s : B → ℝ) (d : B → ℂ × ℂ) {g : Fin N × J → ℝ} {w : Fin N × J → Fin N × J → ℝ}
include hc in
/-- **The slot operator is self-adjoint**, for every gauge field and every source. -/
theorem Wop_herm (hg : ∀ k, g (rk k) = g k) (hw : ∀ k l, w l k = -w k l) (hwr : ∀ k l, w (rk k) (rk l) = w k l) :
    (Wop g w p q' s (κsl ω c0 N) d).IsHermitian := by
  obtain ⟨U, u1, u2, u3⟩ := exists_rev Λ A₀ J N
  have hp := List.Perm.refl (univ : Finset Λ).toList
  have hS : ∑ i, Sk (st (A₀ := A₀)) g w (p i) (q' i) (s i) (d i) ∈ _ := Submodule.sum_mem _ fun i _ => Sk_span g w (p i) (q' i) (s i) (d i)
  have h1 := span_exp bS_anti (mic N (univ : Finset Λ).toList) (mic_nodup (nodup_toList _)) (mic_mem fun x => mem_toList.2 (mem_univ x)) hS
  unfold IsHermitian Wop
  rw [adj_span ω hc u1 u2 u3 hp h1, sh_exp u1 u2, sh_sum]
  simp only [sh_Sk u1 u3 hg hw hwr]

section bound
open scoped Matrix.Norms.L2Operator
include hc in
/-- **The bound for one slot, no hypothesis on the operator left** (paper, equation (5.3), with `N` symmetric time steps). -/
theorem slot_bound [Nonempty A₀] {R : Matrix A₀ A₀ ℝ} (hR : R * Rᵀ = 1) (hph : PHsym R c0) (hv : ∀ j β, ∑ α, ω j α * R α β = ω j β)
    (hg0 : ∀ k, 0 < g k) (hg : ∀ k, g (rk k) = g k) (hw : ∀ k l, w l k = -w k l) (hwr : ∀ k l, w (rk k) (rk l) = w k l)
    {ι : Type} (K : ι → Cut p q' s) (cov : ∀ i, ∃ k, (K k).C.side i = 0) (hd : ∀ i, Complex.normSq (d i).1 = 1) :
    ‖Wop g w p q' s (κsl ω c0 N) d‖ ≤ Real.exp (Om g w / 2 * ∑ i, Complex.normSq (d i).2) * ‖Wop g w p q' s (κsl ω c0 N) fun _ => (1, 0)‖ :=
  slot_norm hg0 hw hR (PHsym.list _ fun n => ((ph_emb hph).mul (PHsym.one.add (PHsym.sum _ fun j => ph_load (hv j) _))).mul (ph_emb hph)) K cov hd
    (Wop_herm ω hc p q' s d hg hw hwr)
end bound
end herm
end EF
