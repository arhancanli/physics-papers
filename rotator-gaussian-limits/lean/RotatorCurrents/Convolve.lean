/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Split
import RotatorCurrents.LocalTime

/-! # Lemma 3.1 (i): the weight of a walk

The sum over all currents whose strand from `x` has a given property is the sum over all walks of the weight of the walk times the sum over the rest of the
current with the local time of the walk (Lemma 3.1 (i) of the paper, with the factor `k! / (k + K)!` in place of its integral representation). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open scoped Classical Nat

namespace RotatorCurrents

noncomputable section

variable {V E₀ : Type*} [Fintype V] [Fintype E₀] {src tgt : E₀ → V} {b : E₀ → ℝ}

/-! ## Splitting the edges of a multigraph in all ways -/

/-- A quantity that depends on two multigraphs with any sets of labels. -/
abbrev Joint (E₀ : Type*) := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], (ι → E₀) → (κ → E₀) → ℝ

/-- The names of the edges do not matter. -/
def Nameless (h : Joint E₀) : Prop := ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (e₁ : ι ≃ ι') (e₂ : κ ≃ κ') (g₁ : ι' → E₀) (g₂ : κ' → E₀),
  h ι κ (g₁ ∘ e₁) (g₂ ∘ e₂) = h ι' κ' g₁ g₂

lemma conv_layer {h : Joint E₀} (inv : Nameless h) (n : ℕ) :
    ∑ f : Fin n → E₀, ∑ D : Finset (Fin n), h {e // e ∈ D} {e // ¬e ∈ D} (f ∘ Subtype.val) (f ∘ Subtype.val)
      = ∑ km ∈ antidiagonal n, (n.choose km.1 : ℝ) * ∑ g₁ : Fin km.1 → E₀, ∑ g₂ : Fin km.2 → E₀, h (Fin km.1) (Fin km.2) g₁ g₂ := by
  let T : ℕ → ℝ := fun k => ∑ g₁ : Fin k → E₀, ∑ g₂ : Fin (n - k) → E₀, h (Fin k) (Fin (n - k)) g₁ g₂
  have key : ∀ D : Finset (Fin n), ∑ f : Fin n → E₀, h {e // e ∈ D} {e // ¬e ∈ D} (f ∘ Subtype.val) (f ∘ Subtype.val) = T D.card := by
    intro D
    have c1 : Fintype.card {e // e ∈ D} = D.card := by simp
    have c2 : Fintype.card {e // ¬e ∈ D} = n - D.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp
    let e1 : Fin D.card ≃ {e // e ∈ D} := (Fintype.equivFinOfCardEq c1).symm
    let e2 : Fin (n - D.card) ≃ {e // ¬e ∈ D} := (Fintype.equivFinOfCardEq c2).symm
    have h1 : ∑ f : Fin n → E₀, h {e // e ∈ D} {e // ¬e ∈ D} (f ∘ Subtype.val) (f ∘ Subtype.val)
        = ∑ q : ({e // e ∈ D} → E₀) × ({e // ¬e ∈ D} → E₀), h {e // e ∈ D} {e // ¬e ∈ D} q.1 q.2 :=
      Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (fun e => e ∈ D) (fun _ => E₀)) _ _ fun f => rfl
    rw [h1, Fintype.sum_prod_type]
    refine Fintype.sum_equiv (e1.arrowCongr (Equiv.refl E₀)).symm _ _ fun g₁ => Fintype.sum_equiv (e2.arrowCongr (Equiv.refl E₀)).symm _ _ fun g₂ => ?_
    exact (inv e1 e2 g₁ g₂).symm
  rw [sum_comm, sum_congr rfl fun D _ => key D, ← powerset_univ, sum_powerset_apply_card T, Finset.card_univ, Fintype.card_fin,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k m => (n.choose k : ℝ) * ∑ g₁ : Fin k → E₀, ∑ g₂ : Fin m → E₀, h (Fin k) (Fin m) g₁ g₂)]
  exact sum_congr rfl fun k _ => by rw [nsmul_eq_mul]

lemma tsum_antidiagonal' {F : ℕ × ℕ → ℝ} (sF : Summable F) : ∑' n, ∑ km ∈ antidiagonal n, F km = ∑' k, ∑' m, F (k, m) := by
  have s2 : Summable fun x : (Σ n : ℕ, antidiagonal n) => F x.2 := (HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).summable_iff.2 sF
  rw [← sF.tsum_prod, ← (HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq F]
  refine Eq.trans (tsum_congr fun n => ?_) (s2.tsum_sigma' fun n => (hasSum_fintype _).summable).symm
  rw [tsum_fintype, ← sum_coe_sort]

/-- A joint weight with the weights of the edges. -/
def weighted (b : E₀ → ℝ) (h : Joint E₀) : Joint E₀ := fun ι κ _ _ g₁ g₂ => (∏ i, b (g₁ i) / 2) * (∏ i, b (g₂ i) / 2) * h ι κ g₁ g₂

lemma weighted_nameless {h : Joint E₀} (inv : Nameless h) : Nameless (weighted b h) := fun e₁ e₂ g₁ g₂ => by
  unfold weighted
  rw [inv e₁ e₂ g₁ g₂]
  congr 2
  · exact Fintype.prod_equiv e₁ _ _ fun _ => rfl
  · exact Fintype.prod_equiv e₂ _ _ fun _ => rfl

/-- The sum over the multigraphs with `k` and with `m` edges. -/
def block (b : E₀ → ℝ) (h : Joint E₀) (p : ℕ × ℕ) : ℝ := ∑ g₁ : Fin p.1 → E₀, wt b g₁ * ∑ g₂ : Fin p.2 → E₀, wt b g₂ * h (Fin p.1) (Fin p.2) g₁ g₂

lemma weighted_split {h : Joint E₀} {n : ℕ} (f : Fin n → E₀) (D : Finset (Fin n)) :
    wt b f * h {e // e ∈ D} {e // ¬e ∈ D} (f ∘ Subtype.val) (f ∘ Subtype.val) = weighted b h {e // e ∈ D} {e // ¬e ∈ D} (f ∘ Subtype.val) (f ∘ Subtype.val) / n ! := by
  have : (∏ i : {e // e ∈ D}, b ((f ∘ Subtype.val) i) / 2) * ∏ i : {e // ¬e ∈ D}, b ((f ∘ Subtype.val) i) / 2 = ∏ i, b (f i) / 2 := by
    convert Fintype.prod_subtype_mul_prod_subtype (fun e => e ∈ D) fun i => b (f i) / 2 <;> rfl
  unfold weighted
  rw [this, wt]; ring

lemma block_layer {h : Joint E₀} (inv : Nameless h) (n : ℕ) :
    ∑ f : Fin n → E₀, wt b f * ∑ D : Finset (Fin n), h {e // e ∈ D} {e // ¬e ∈ D} (f ∘ Subtype.val) (f ∘ Subtype.val) = ∑ km ∈ antidiagonal n, block b h km := by
  have e1 : ∀ f : Fin n → E₀, wt b f * ∑ D : Finset (Fin n), h {e // e ∈ D} {e // ¬e ∈ D} (f ∘ Subtype.val) (f ∘ Subtype.val)
      = (∑ D : Finset (Fin n), weighted b h {e // e ∈ D} {e // ¬e ∈ D} (f ∘ Subtype.val) (f ∘ Subtype.val)) / n ! := fun f => by
    rw [mul_sum, sum_div]
    exact sum_congr rfl fun D _ => weighted_split f D
  rw [sum_congr rfl fun f _ => e1 f, ← sum_div, conv_layer (weighted_nameless inv), sum_div]
  refine sum_congr rfl fun km hkm => ?_
  have hk : km.1 + km.2 = n := mem_antidiagonal.1 hkm
  subst hk
  have e2 : (((km.1 + km.2).choose km.1 : ℕ) : ℝ) * km.1 ! * km.2 ! = (km.1 + km.2)! := by
    have := Nat.add_choose_mul_factorial_mul_factorial km.1 km.2
    rw [← Nat.choose_symm_add] at this
    exact_mod_cast this
  have e3 : (((km.1 + km.2).choose km.1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (Nat.le_add_right _ _)).ne'
  have e4 : ∑ g₁ : Fin km.1 → E₀, ∑ g₂ : Fin km.2 → E₀, weighted b h (Fin km.1) (Fin km.2) g₁ g₂ = (km.1 ! : ℝ) * km.2 ! * block b h km := by
    simp only [block, mul_sum]
    refine sum_congr rfl fun g₁ _ => sum_congr rfl fun g₂ _ => ?_
    simp only [weighted, wt]; field_simp
  rw [e4, ← e2]; field_simp

lemma block_summable {h : Joint E₀} {C : ℝ} (bd : ∀ k m (g₁ : Fin k → E₀) (g₂ : Fin m → E₀), |h (Fin k) (Fin m) g₁ g₂| ≤ C * 2 ^ k * 2 ^ m) :
    Summable (block b h) := by
  have hF : ∀ p : ℕ × ℕ, ‖block b h p‖ ≤ C * (((∑ e, |b e|) ^ p.1 / p.1 !) * ((∑ e, |b e|) ^ p.2 / p.2 !)) := fun p => by
    have := layer_bound (b := b) (n := p.1) (F := fun g₁ => ∑ g₂ : Fin p.2 → E₀, wt b g₂ * h (Fin p.1) (Fin p.2) g₁ g₂)
      (C := C * ((∑ e, |b e|) ^ p.2 / p.2 !)) fun g₁ => (layer_bound (b := b) (C := C * 2 ^ p.1) fun g₂ => bd p.1 p.2 g₁ g₂).trans (le_of_eq (by ring))
    rw [Real.norm_eq_abs]
    exact this.trans (le_of_eq (by ring))
  exact Summable.of_norm_bounded (((Real.summable_pow_div_factorial _).mul_of_nonneg (Real.summable_pow_div_factorial _)
    (fun _ => by positivity) fun _ => by positivity).mul_left C) hF

lemma block_row {h : Joint E₀} {C : ℝ} (bd : ∀ k m (g₁ : Fin k → E₀) (g₂ : Fin m → E₀), |h (Fin k) (Fin m) g₁ g₂| ≤ C * 2 ^ k * 2 ^ m) (k : ℕ) :
    ∑' m, block b h (k, m) = ∑ g₁ : Fin k → E₀, wt b g₁ * total b (fun m g₂ => h (Fin k) (Fin m) g₁ g₂) := by
  have s1 : ∀ g₁ : Fin k → E₀, Summable fun m => wt b g₁ * ∑ g₂ : Fin m → E₀, wt b g₂ * h (Fin k) (Fin m) g₁ g₂ := fun g₁ =>
    (fine_bd (b := b) (C := C * 2 ^ k) fun m g₂ => bd k m g₁ g₂).mul_left _
  refine (Summable.tsum_finsetSum (s := (univ : Finset (Fin k → E₀))) fun g₁ _ => s1 g₁).trans ?_
  exact sum_congr rfl fun g₁ _ => tsum_mul_left

/-- **Two independent parts.** Summed over all multigraphs and all ways to split the edges into two parts, a joint weight gives the double sum. -/
theorem convolution {h : Joint E₀} (inv : Nameless h) {C : ℝ} (bd : ∀ k m (g₁ : Fin k → E₀) (g₂ : Fin m → E₀), |h (Fin k) (Fin m) g₁ g₂| ≤ C * 2 ^ k * 2 ^ m) :
    total b (fun n f => ∑ D : Finset (Fin n), h {e // e ∈ D} {e // ¬e ∈ D} (f ∘ Subtype.val) (f ∘ Subtype.val))
      = total b fun k g₁ => total b fun m g₂ => h (Fin k) (Fin m) g₁ g₂ :=
  (tsum_congr fun n => block_layer inv n).trans ((tsum_antidiagonal' (block_summable bd)).trans (tsum_congr fun k => block_row bd k))

lemma summable_antidiagonal {F : ℕ × ℕ → ℝ} (sF : Summable F) : Summable fun n => ∑ km ∈ antidiagonal n, F km := by
  have s2 : Summable fun x : (Σ n : ℕ, antidiagonal n) => F x.2 := (HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).summable_iff.2 sF
  refine (s2.sigma' fun n => (hasSum_fintype _).summable).congr fun n => ?_
  rw [tsum_fintype]; exact sum_coe_sort (antidiagonal n) F

lemma convolution_fine {h : Joint E₀} (inv : Nameless h) {C : ℝ} (bd : ∀ k m (g₁ : Fin k → E₀) (g₂ : Fin m → E₀), |h (Fin k) (Fin m) g₁ g₂| ≤ C * 2 ^ k * 2 ^ m) :
    Fine b fun n f => ∑ D : Finset (Fin n), h {e // e ∈ D} {e // ¬e ∈ D} (f ∘ Subtype.val) (f ∘ Subtype.val) :=
  (summable_antidiagonal (block_summable (b := b) bd)).congr fun n => (block_layer inv n).symm

/-! ## The names of the edges do not matter -/

section names
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma sum_rename {M : Type*} [AddCommMonoid M] (e : ι ≃ κ) (F : Half κ → M) : ∑ h : Half ι, F (lift e h) = ∑ h, F h :=
  Fintype.sum_equiv (e.prodCongr (Equiv.refl Bool)) _ _ fun _ => rfl

variable {pos : Half κ → V} {U : Set V} {s : V → ℤ} {x y : V}

lemma deg_rename (e : ι ≃ κ) : deg (pos ∘ lift e) = deg pos := funext fun v => by
  simp only [deg, card_filter]; exact sum_rename e fun h => if pos h = v then 1 else 0

lemma half_rename (e : ι ≃ κ) : half (pos ∘ lift e) = half pos := funext fun v => by unfold half; rw [deg_rename]

lemma div_rename (e : ι ≃ κ) (a : κ → Bool) : div (pos ∘ lift e) (a ∘ e) = div pos a := funext fun v => by
  simp only [div, sum_filter]; exact sum_rename e fun h => if pos h = v then sg a h else 0

lemma orient_rename (e : ι ≃ κ) : (orient (pos ∘ lift e) s).card = (orient pos s).card := by
  symm
  refine card_nbij' (fun a => a ∘ e) (fun a => a ∘ e.symm) (fun a ha => ?_) (fun a ha => ?_) (fun a _ => by funext i; simp) fun a _ => by funext i; simp
  · rw [mem_coe, mem_orient] at ha ⊢; rw [div_rename, ha]
  · rw [mem_coe, mem_orient] at ha ⊢
    rw [← ha, ← div_rename (pos := pos) e (a ∘ e.symm)]
    congr 1; funext i; simp

lemma walks_rename_le (e : ι ≃ κ) : (walks pos U x y).card ≤ (walks (pos ∘ lift e) U x y).card := by
  have le1 : ∀ h : Half κ, lift e (lift e.symm h) = h := fun h => Prod.ext (e.apply_symm_apply _) rfl
  refine card_le_card_of_injOn (fun c => (c.1 ∘ e, fun h => lift e.symm (c.2 (lift e h)))) (fun c hc => ?_) (fun c _ c' _ H => ?_)
  · obtain ⟨h1, h, p1, p2, p3⟩ := mem_filter.1 (mem_coe.1 hc)
    obtain ⟨hπ, hs⟩ := mem_cfg.1 h1
    have S : Under e (fun h => lift e.symm (c.2 (lift e h))) c.2 := fun h => le1 _
    refine mem_coe.2 (mem_filter.2 ⟨mem_cfg.2 ⟨hπ.pull e.injective S, by rw [← hs]; exact div_rename e c.1⟩, lift e.symm h, ?_, ?_, fun g => ?_⟩)
    · rw [Function.comp_apply, le1, p1]
    · exact (S.fix e.injective).1 (by rw [le1, p2])
    · have := p3 (lift e g)
      rw [← le1 h] at this
      obtain ⟨g', e1, e2⟩ := Conn.down S this
      rwa [lift_inj e.injective e1] at e2
  · have h1 : c.1 ∘ e = c'.1 ∘ e := congrArg Prod.fst H
    have h2 : (fun h => lift e.symm (c.2 (lift e h))) = fun h => lift e.symm (c'.2 (lift e h)) := congrArg Prod.snd H
    refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
    · simpa using congrFun h1 (e.symm i)
    · have := congrFun h2 (lift e.symm k)
      simp only [le1] at this
      exact lift_inj e.symm.injective this

lemma walks_rename (e : ι ≃ κ) : (walks (pos ∘ lift e) U x y).card = (walks pos U x y).card := by
  refine le_antisymm ?_ (walks_rename_le e)
  have := walks_rename_le (pos := pos ∘ lift e) (U := U) (x := x) (y := y) e.symm
  have h1 : (pos ∘ lift e) ∘ lift e.symm = pos := funext fun h => congrArg pos (Prod.ext (e.apply_symm_apply _) rfl)
  rwa [h1] at this

/-- The set of vertices of the edges. -/
def verts (pos : Half κ → V) : Finset V := univ.image pos

lemma verts_rename (e : ι ≃ κ) : verts (pos ∘ lift e) = verts pos := by
  ext v; simp only [verts, mem_image, mem_univ, true_and]
  exact ⟨fun ⟨h, hh⟩ => ⟨lift e h, hh⟩, fun ⟨h, hh⟩ => ⟨lift e.symm h, by rw [← hh]; exact congrArg pos (Prod.ext (e.apply_symm_apply _) rfl)⟩⟩

end names

end

end RotatorCurrents
