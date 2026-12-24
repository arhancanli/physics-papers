/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.ManySlots

/-!
# Symmetric slots: sorted products, and products of letters

A slot with `N` steps: `step (n,x) = c_x (1 + ∑ ℓ_{n,x}) c_x`, `c` an operator of one block (`e^{-δk/2}` or a polynomial close to it).
* `read_sym`: the reading theorem `read` for these steps;
* `cover`: the product of the projections `fS` over all micro-steps is `J J*`;
* `BL_mul`, `span_exp`: products of letters are, up to a number of absolute value `≤ 1`, the ordered products `BL`; exponentials of quadratic terms are
  linear combinations of them.
-/

open Matrix Finset
open scoped ComplexConjugate

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section alg
variable {I S m : Type} [Fintype S] [LinearOrder S] [Fintype m] [DecidableEq m]

/-- The doubled micro-steps: a step without letters before every step. -/
def dbl : List I → List (I × Bool)
  | [] => []
  | i :: l => (i, false) :: (i, true) :: dbl l
theorem dbl_mem {l : List I} {p : I × Bool} (h : p ∈ dbl l) : p.1 ∈ l := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons i l ih =>
    rcases List.mem_cons.1 h with e | h
    · rw [e]; exact List.mem_cons_self
    · rcases List.mem_cons.1 h with e | h
      · rw [e]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
theorem dbl_nodup {l : List I} (h : l.Nodup) : (dbl l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons i l ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    have h3 : ∀ τ, (i, τ) ∉ dbl l := fun τ hm => h1 (dbl_mem hm)
    show ((i, false) :: (i, true) :: dbl l).Nodup
    refine List.nodup_cons.2 ⟨fun hm => ?_, List.nodup_cons.2 ⟨h3 true, ih h2⟩⟩
    rcases List.mem_cons.1 hm with e | e
    · exact absurd (Prod.mk.inj e).2 (by decide)
    · exact h3 false e

variable {b q ℓ : I → S → Matrix m m ℂ} {f γ : I → Matrix m m ℂ}
theorem Storage.dbl (h : Storage b q ℓ f γ) : Storage (fun (i : I × Bool) s => if i.2 then b i.1 s else 0) (fun i s => if i.2 then q i.1 s else 0)
    (fun i s => if i.2 then ℓ i.1 s else 0) (fun i => if i.2 then f i.1 else 1) (fun i => γ i.1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, σ⟩ s ⟨j, τ⟩ t; cases σ <;> cases τ <;> simp [h.bb i s j t]
  · rintro ⟨i, σ⟩ s; cases σ <;> simp [h.bf]
  · rintro ⟨i, σ⟩; cases σ <;> simp [h.ff]
  · rintro ⟨i, σ⟩ ⟨j, τ⟩ s hij
    cases σ <;> cases τ <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact Commute.zero_right _
    · exact Commute.one_left _
    · exact Commute.zero_right _
    · exact h.fb i j s fun e => hij (by rw [e])
  · rintro ⟨i, σ⟩ ⟨j, τ⟩ s hij
    cases σ <;> cases τ <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact Commute.zero_right _
    · exact Commute.one_left _
    · exact Commute.zero_right _
    · exact h.fl i j s fun e => hij (by rw [e])
  · rintro ⟨i, σ⟩ ⟨j, τ⟩; cases σ <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact Commute.one_left _
    · exact h.fg i j
  · rintro ⟨i, σ⟩ ⟨j, τ⟩ s
    cases σ <;> cases τ <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact Commute.zero_right _
    · exact Commute.one_left _
    · exact Commute.zero_right _
    · exact h.fq i j s
  · rintro ⟨i, σ⟩ ⟨j, τ⟩
    cases σ <;> cases τ <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact Commute.one_left _
    · exact Commute.one_left _
    · exact Commute.one_right _
    · exact h.fc i j
  · rintro ⟨i, σ⟩ s; cases σ <;> simp [h.lf]
  · rintro ⟨i, σ⟩ s; cases σ <;> simp [h.bl]
  · rintro ⟨i, σ⟩ s t hst
    cases σ <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact Commute.zero_right _
    · exact h.bc i s t hst
  · rintro ⟨i, σ⟩ s ⟨j, τ⟩ t; cases σ <;> cases τ <;> simp [h.qb i s j t]
  · rintro ⟨i, σ⟩ ⟨j, τ⟩ t; cases τ <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact Commute.zero_right _
    · exact h.gb i j t

theorem Bz_zero_empty : Bz (fun _ : S => (0 : Matrix m m ℂ)) ∅ = 1 := Bz_empty _

/-- One symmetric micro-step. -/
def SS1 (ℓ : I → S → Matrix m m ℂ) (γ : I → Matrix m m ℂ) (i : I) : Matrix m m ℂ := γ i * (1 + ∑ s, ℓ i s) * γ i

/-- **The reading theorem for symmetric steps.** -/
theorem read_sym (h : Storage b q ℓ f γ) (z : I → Finset S) (l : List I) (hl : l.Nodup) : (l.map f).prod * BL b z l * (l.map (SS1 ℓ γ)).prod * (l.map f).prod
    = (-1 : ℂ) ^ Nat.choose (l.map fun i => (z i).card).sum 2 • ((l.map fun i => γ i * Qo q i (z i) * γ i).prod * (l.map f).prod) := by
  have r := read h.dbl (fun i => if i.2 then z i.1 else ∅) (dbl l) (dbl_nodup hl)
  have e1 : ((dbl l).map fun i : I × Bool => if i.2 then f i.1 else 1).prod = (l.map f).prod := by
    clear r hl; induction l with
    | nil => rfl
    | cons i l ih => rw [show dbl (i :: l) = (i, false) :: (i, true) :: dbl l from rfl, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]; simp
  have e2 : BL (fun (i : I × Bool) s => if i.2 then b i.1 s else 0) (fun i => if i.2 then z i.1 else ∅) (dbl l) = BL b z l := by
    clear r hl e1; induction l with
    | nil => rfl
    | cons i l ih =>
      show BL _ _ (dbl l) * Bz (fun s => if (true : Bool) = true then b i s else 0) (if (true : Bool) = true then z i else ∅)
        * Bz (fun s => if (false : Bool) = true then b i s else 0) (if (false : Bool) = true then z i else ∅) = BL b z l * Bz (b i) (z i)
      rw [ih]; simp only [ite_true, Bool.false_eq_true, ite_false]; rw [Bz_empty, mul_one]
  have e3 : ((dbl l).map (MM (fun (i : I × Bool) s => if i.2 then ℓ i.1 s else 0) (fun i => γ i.1))).prod = (l.map (SS1 ℓ γ)).prod := by
    clear r hl e1 e2; induction l with
    | nil => rfl
    | cons i l ih =>
      rw [show dbl (i :: l) = (i, false) :: (i, true) :: dbl l from rfl, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]
      show (1 + ∑ s, if (false : Bool) = true then ℓ i s else 0) * γ i * ((1 + ∑ s, if (true : Bool) = true then ℓ i s else 0) * γ i * _) = SS1 ℓ γ i * _
      simp only [ite_true, Bool.false_eq_true, ite_false, sum_const_zero, add_zero, one_mul]
      unfold SS1; simp only [mul_assoc]
  have e4 : ((dbl l).map fun i : I × Bool => ((if i.2 then z i.1 else ∅ : Finset S)).card).sum = (l.map fun i => (z i).card).sum := by
    clear r hl e1 e2 e3; induction l with
    | nil => rfl
    | cons i l ih => rw [show dbl (i :: l) = (i, false) :: (i, true) :: dbl l from rfl, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]; simp
  have e5 : ((dbl l).map fun i : I × Bool => Qo (fun (i : I × Bool) s => if i.2 then q i.1 s else 0) i (if i.2 then z i.1 else ∅) * γ i.1).prod
      = (l.map fun i => γ i * Qo q i (z i) * γ i).prod := by
    clear r hl e1 e2 e3 e4; induction l with
    | nil => rfl
    | cons i l ih =>
      rw [show dbl (i :: l) = (i, false) :: (i, true) :: dbl l from rfl, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]
      show Qo (fun (i : I × Bool) s => if i.2 then q i.1 s else 0) (i, false) (if (false : Bool) = true then z i else ∅) * γ i
        * (Qo (fun (i : I × Bool) s => if i.2 then q i.1 s else 0) (i, true) (if (true : Bool) = true then z i else ∅) * γ i * _) = γ i * Qo q i (z i) * γ i * _
      have h1 : Qo (fun (i : I × Bool) s => if i.2 then q i.1 s else 0) (i, false) (if (false : Bool) = true then z i else ∅) = 1 := by unfold Qo; simp
      have h2 : Qo (fun (i : I × Bool) s => if i.2 then q i.1 s else 0) (i, true) (if (true : Bool) = true then z i else ∅) = Qo q i (z i) := by unfold Qo; simp
      rw [h1, h2, one_mul]; simp only [mul_assoc]
  rw [e1, e2, e3, e4, e5] at r
  exact r

/-! ### Products of letters -/
variable [DecidableEq I]
theorem BL_congr {z z' : I → Finset S} {l : List I} (h : ∀ i ∈ l, z i = z' i) : BL b z l = BL b z' l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    show BL b z l * Bz (b i) (z i) = BL b z' l * Bz (b i) (z' i)
    rw [ih fun j hj => h j (List.mem_cons_of_mem _ hj), h i List.mem_cons_self]
theorem card_congr' {z z' : I → Finset S} {l : List I} (h : ∀ i ∈ l, z i = z' i) : (l.map fun i => (z i).card).sum = (l.map fun i => (z' i).card).sum := by
  congr 1; exact List.map_congr_left fun i hi => by rw [h i hi]

/-- One more letter. -/
theorem BL_mul (hb : ∀ i s j t, b i s * b j t = -(b j t * b i s)) (s₀ : S) : ∀ (l : List I) (_ : l.Nodup) (i₀ : I) (_ : i₀ ∈ l) (z : I → Finset S),
    BL b z l * b i₀ s₀ = 0 ∨ ∃ (c : ℂ) (z' : I → Finset S), ‖c‖ = 1 ∧ (l.map fun i => (z' i).card).sum = (l.map fun i => (z i).card).sum + 1 ∧
      (∀ i, (z' i).Nonempty → (z i).Nonempty ∨ i = i₀) ∧ BL b z l * b i₀ s₀ = c • BL b z' l := by
  intro l
  induction l with
  | nil => intro _ i₀ h; exact absurd h List.not_mem_nil
  | cons i l ih =>
    intro hl i₀ hi₀ z
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hl
    have hne : ∀ j ∈ l, j ≠ i := fun j hj e => h1 (e ▸ hj)
    have n1 : ∀ (u : S) (ζ : Finset S), ‖(GD.sg u ζ : ℂ)‖ = 1 := fun u ζ => by
      have := GD.sg_sq u ζ
      rw [Complex.norm_real, Real.norm_eq_abs]
      nlinarith [abs_nonneg (GD.sg u ζ), abs_mul_abs_self (GD.sg u ζ), sq_nonneg (|GD.sg u ζ| - 1)]
    by_cases hi : i₀ = i
    · subst hi
      have h3 := Bz_mul (fun u v => hb i₀ u i₀ v) (z i₀) s₀
      have h6 : BL b z (i₀ :: l) * b i₀ s₀ = BL b z l * (if s₀ ∈ z i₀ then 0 else (GD.sg s₀ (z i₀) : ℂ) • Bz (b i₀) (insert s₀ (z i₀))) := by
        show BL b z l * Bz (b i₀) (z i₀) * b i₀ s₀ = _
        rw [mul_assoc, h3]
      rw [h6]
      by_cases hs : s₀ ∈ z i₀
      · left; rw [ite_eq_left hs, mul_zero]
      · right
        rw [ite_eq_right hs]
        refine ⟨_, Function.update z i₀ (insert s₀ (z i₀)), n1 s₀ (z i₀), ?_, fun j hj => ?_, ?_⟩
        rotate_left
        · by_cases e : j = i₀
          · exact Or.inr e
          · rw [Function.update_of_ne e] at hj; exact Or.inl hj
        rotate_left
        · rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Function.update_self, card_insert_of_notMem hs,
            card_congr' (z := Function.update z i₀ (insert s₀ (z i₀))) (z' := z) fun j hj => Function.update_of_ne (hne j hj) _ _]; ring
        · show _ = _ • (BL b _ l * Bz (b i₀) (Function.update z i₀ (insert s₀ (z i₀)) i₀))
          rw [Function.update_self, BL_congr (z := Function.update z i₀ (insert s₀ (z i₀))) (z' := z) fun j hj => Function.update_of_ne (hne j hj) _ _, mul_smul_comm]
    · have hi₀' : i₀ ∈ l := (List.mem_cons.1 hi₀).resolve_left hi
      have h3 := odd_Bz (fun u v => hb i u i v) (fun u => hb i₀ s₀ i u) (z i)
      have h4 : Bz (b i) (z i) * b i₀ s₀ = (-1 : ℂ) ^ (z i).card • (b i₀ s₀ * Bz (b i) (z i)) := by
        rw [h3, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
      have h6 : BL b z (i :: l) * b i₀ s₀ = (-1 : ℂ) ^ (z i).card • (BL b z l * b i₀ s₀ * Bz (b i) (z i)) := by
        show BL b z l * Bz (b i) (z i) * b i₀ s₀ = _
        rw [mul_assoc, h4, mul_smul_comm, ← mul_assoc]
      rw [h6]
      rcases ih h2 i₀ hi₀' z with h5 | ⟨c, z', hc, hz, hs, h5⟩
      · left; rw [h5, zero_mul, smul_zero]
      · right
        refine ⟨(-1) ^ (z i).card * c, Function.update z' i (z i), by rw [norm_mul, hc, norm_pow, norm_neg, norm_one, one_pow, one_mul], ?_, fun j hj => ?_, ?_⟩
        rotate_left
        · by_cases e : j = i
          · rw [e, Function.update_self] at hj; rw [e]; exact Or.inl hj
          · rw [Function.update_of_ne e] at hj; exact hs j hj
        rotate_left
        · rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Function.update_self,
            card_congr' (z := Function.update z' i (z i)) (z' := z') fun j hj => Function.update_of_ne (hne j hj) _ _, hz]; ring
        · show _ = _ • (BL b _ l * Bz (b i) (Function.update z' i (z i) i))
          rw [h5, Function.update_self, BL_congr (z := Function.update z' i (z i)) (z' := z') fun j hj => Function.update_of_ne (hne j hj) _ _, smul_mul_assoc, smul_smul]

theorem BL_empty (l : List I) : BL b (fun _ => ∅) l = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih => show BL b _ l * Bz (b i) ∅ = 1; rw [ih, Bz_empty, mul_one]

/-- Exponentials of quadratic terms are combinations of ordered products of letters. -/
theorem span_exp (hb : ∀ i s j t, b i s * b j t = -(b j t * b i s)) (l : List I) (hl : l.Nodup) (ha : ∀ i, i ∈ l) {X : Matrix m m ℂ}
    (hX : X ∈ Submodule.span ℂ (Set.range fun p : (I × S) × (I × S) => b p.1.1 p.1.2 * b p.2.1 p.2.2)) :
    NormedSpace.exp X ∈ Submodule.span ℂ (Set.range fun z => BL b z l) := by
  set 𝓛 := Submodule.span ℂ (Set.range fun z => BL b z l) with h𝓛
  have s1 : ∀ Y ∈ 𝓛, ∀ i s, Y * b i s ∈ 𝓛 := fun Y hY i s => by
    induction hY using Submodule.span_induction with
    | mem Y hy =>
      obtain ⟨z, rfl⟩ := hy
      rcases BL_mul hb s l hl i (ha i) z with h1 | ⟨c, z', -, -, -, h1⟩
      · show BL b z l * b i s ∈ 𝓛; rw [h1]; exact Submodule.zero_mem _
      · show BL b z l * b i s ∈ 𝓛; rw [h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z', rfl⟩)
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add Y Z _ _ h h' => rw [add_mul]; exact Submodule.add_mem _ h h'
    | smul c Y _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h
  have s2 : ∀ Y ∈ 𝓛, Y * X ∈ 𝓛 := fun Y hY => by
    induction hX using Submodule.span_induction with
    | mem X hx => obtain ⟨p, rfl⟩ := hx; show Y * (b _ _ * b _ _) ∈ 𝓛; rw [← mul_assoc]; exact s1 _ (s1 _ hY _ _) _ _
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add X Z _ _ h h' => rw [mul_add]; exact Submodule.add_mem _ h h'
    | smul c X _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
  have s3 : ∀ k : ℕ, X ^ k ∈ 𝓛 := fun k => by
    induction k with
    | zero => rw [pow_zero, ← BL_empty (b := b) l]; exact Submodule.subset_span ⟨_, rfl⟩
    | succ k ih => rw [pow_succ]; exact s2 _ ih
  have hclosed : IsClosed (𝓛 : Set (Matrix m m ℂ)) := Submodule.closed_of_finiteDimensional 𝓛
  exact hclosed.mem_of_tendsto (hasSum_exp X) (Filter.Eventually.of_forall fun t => Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (s3 k))
end alg

section cover
variable {Λ A₀ K J : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A₀] [LinearOrder A₀] [Fintype K] [LinearOrder K] [Fintype J] [LinearOrder J]

/-- **All projections together are `J J*`.** -/
theorem cover (l : List (K × Λ)) (ha : ∀ i, i ∈ l) : (l.map (fS (A₀ := A₀) (J := J))).prod = jE Λ A₀ (K × J) * (jE Λ A₀ (K × J))ᴴ := by
  rw [← rho_fil]
  have e0 : Rho Λ (filA A₀ (K × J)) = ((univ : Finset Λ).toList.map fun x => ((univ : Finset (K × J)).toList.map fun k => f1 (A₀ := A₀) x k).prod).prod := by
    unfold Rho; congr 1
    refine List.map_congr_left fun x _ => ?_
    unfold filA; rw [map_list_prod, List.map_map]; congr 1
    exact List.map_congr_left fun k _ => blk_fil x k
  have e1 := flat (univ : Finset Λ).toList (univ : Finset (K × J)).toList fun y : Λ × (K × J) => f1 (A₀ := A₀) y.1 y.2
  rw [e0, ← e1]
  have e2 := flat l (univ : Finset J).toList fun y : (K × Λ) × J => f1 (A₀ := A₀) y.1.2 (y.1.1, y.2)
  have e2' : (l.map (fS (A₀ := A₀) (J := J))).prod = (l.map fun a => ((univ : Finset J).toList.map fun b => f1 (A₀ := A₀) a.2 (a.1, b)).prod).prod := rfl
  rw [e2', ← e2]
  set l1 := (univ : Finset Λ).toList.flatMap fun a => (univ : Finset (K × J)).toList.map fun b => (a, b)
  set l2 := l.flatMap fun a => (univ : Finset J).toList.map fun b => (a, b)
  have m1 : ∀ y, y ∈ l1 := fun y => List.mem_flatMap.2 ⟨y.1, mem_toList.2 (mem_univ _), List.mem_map.2 ⟨y.2, mem_toList.2 (mem_univ _), rfl⟩⟩
  have m2 : ∀ y, y ∈ l2 := fun y => List.mem_flatMap.2 ⟨y.1, ha _, List.mem_map.2 ⟨y.2, mem_toList.2 (mem_univ _), rfl⟩⟩
  have a1 : ∀ y : Λ × (K × J), f1 (A₀ := A₀) y.1 y.2 * (l1.map fun y => f1 (A₀ := A₀) y.1 y.2).prod = (l1.map fun y => f1 (A₀ := A₀) y.1 y.2).prod := fun y =>
    absorb l1 (fun y : Λ × (K × J) => f1 (A₀ := A₀) y.1 y.2) (fun a b => f1_f1 a.1 b.1 a.2 b.2) (fun a => f1_sq a.1 a.2) (m1 y)
  have a2 : ∀ y : (K × Λ) × J, f1 (A₀ := A₀) y.1.2 (y.1.1, y.2) * (l2.map fun y => f1 (A₀ := A₀) y.1.2 (y.1.1, y.2)).prod
      = (l2.map fun y => f1 (A₀ := A₀) y.1.2 (y.1.1, y.2)).prod := fun y =>
    absorb l2 (fun y : (K × Λ) × J => f1 (A₀ := A₀) y.1.2 (y.1.1, y.2)) (fun a b => f1_f1 _ _ _ _) (fun a => f1_sq _ _) (m2 y)
  have c := absorb_list l1 (fun y : Λ × (K × J) => f1 (A₀ := A₀) y.1 y.2) fun y => a2 ((y.2.1, y.1), y.2.2)
  have c' := absorb_list l2 (fun y : (K × Λ) × J => f1 (A₀ := A₀) y.1.2 (y.1.1, y.2)) fun y => a1 (y.1.2, (y.1.1, y.2))
  have hc : Commute (l1.map fun y : Λ × (K × J) => f1 (A₀ := A₀) y.1 y.2).prod (l2.map fun y : (K × Λ) × J => f1 (A₀ := A₀) y.1.2 (y.1.1, y.2)).prod :=
    comm_list' _ _ fun y _ => (comm_list' _ _ fun y' _ => f1_f1 _ _ _ _).symm
  rw [← c, hc.eq, c']
end cover
end EF
