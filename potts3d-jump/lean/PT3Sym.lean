/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PT3Cube

/-!
# Symmetries of the cube

`CSym σ`: the mean of a function of the eight colours of a cube does not change under the permutation `σ` of the corners. Reflections (`flp`) and permutations of
the axes (`axp`) have this property, and so do their compositions.
-/

open Finset Function

namespace Potts

section
variable {T : Type*} [Fintype T] [DecidableEq T] {d n : ℕ} [NeZero n]

/-- A symmetry of the torus that may exchange the ends of bonds. -/
theorem av_sym' (w ζ : ℝ) (π : Equiv.Perm (Tor d n)) (β : Equiv.Perm (Tor d n × Fin d))
    (h : ∀ e, (bs (β e) = π (bs e) ∧ bt (β e) = π (bt e)) ∨ (bs (β e) = π (bt e) ∧ bt (β e) = π (bs e))) (F : (Tor d n → Option T) → ℝ) :
    av w ζ (fun s => F (s ∘ π)) = av w ζ F := by
  have hg : ∀ s : Tor d n → Option T, gw w ζ (s ∘ π) = gw w ζ s := fun s => by
    unfold gw
    congr 1
    · exact Equiv.prod_comp π fun x => Real.exp (ζ * fav (s x))
    · rw [← Equiv.prod_comp β fun e => Wq w (s (bs e)) (s (bt e))]
      refine prod_congr rfl fun e _ => ?_
      rcases h e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; rfl
      · rw [h1, h2]; simp only [Wq, comp_apply, eq_comm]
  unfold av
  congr 1
  refine Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl _)) _ _ fun s => ?_
  have : (Equiv.arrowCongr π.symm (Equiv.refl (Option T))) s = s ∘ π := by funext x; simp [Equiv.arrowCongr]
  rw [this, hg]

/-- Reflection of the bonds. -/
def rb (μ : Fin d) (j : ZMod (2 * n)) (e : Tor d n × Fin d) : Tor d n × Fin d :=
  if e.2 = μ then (refl μ j (e.1 + Pi.single μ 1), μ) else (refl μ j e.1, e.2)

theorem rb_rb (μ : Fin d) (j : ZMod (2 * n)) : Involutive (rb (n := n) μ j) := fun e => by
  obtain ⟨x, ν⟩ := e
  by_cases h : ν = μ
  · subst h; simp only [rb, if_true, refl_shift_self, refl_refl]
  · simp only [rb, if_neg h, refl_refl]

theorem av_refl (w ζ : ℝ) (μ : Fin d) (j : ZMod (2 * n)) (F : (Tor d n → Option T) → ℝ) :
    av w ζ (fun s => F fun x => s (refl μ j x)) = av w ζ F := by
  refine av_sym' w ζ (Involutive.toPerm (refl μ j) (refl_refl μ j)) (Involutive.toPerm (rb μ j) (rb_rb μ j)) (fun e => ?_) F
  obtain ⟨x, ν⟩ := e
  simp only [Involutive.coe_toPerm]
  by_cases h : ν = μ
  · subst h; right; simp only [rb, if_true, bs, bt, refl_shift_self]; exact ⟨rfl, rfl⟩
  · left; simp only [rb, if_neg h, bs, bt, ← refl_shift_ne μ j x h]; exact ⟨rfl, rfl⟩
end

/-- Reflection of the cube in direction `μ`. -/
def flp (μ : Fin 3) (i : Fin 8) : Fin 8 := ⟨(i.val ^^^ 2 ^ μ.val) % 8, Nat.mod_lt _ (by norm_num)⟩

theorem flp_bit : ∀ (μ : Fin 3) (i : Fin 8) (j : Fin 3), (flp μ i).val.testBit j.val = if j = μ then !(i.val.testBit j.val) else i.val.testBit j.val := by
  decide +kernel

/-- Permutation of the axes. -/
def axp (f : Fin 3 → Fin 3) (i : Fin 8) : Fin 8 :=
  ⟨((if i.val.testBit (f 0).val then 1 else 0) + (if i.val.testBit (f 1).val then 2 else 0) + if i.val.testBit (f 2).val then 4 else 0) % 8,
    Nat.mod_lt _ (by norm_num)⟩

theorem axp_bit (f : Fin 3 → Fin 3) (i : Fin 8) (j : Fin 3) : (axp f i).val.testBit j.val = i.val.testBit (f j).val := by
  have h : ∀ (a b c : Bool) (j : Fin 3), (((if a then 1 else 0) + (if b then 2 else 0) + if c then 4 else 0) % 8).testBit j.val
      = if j = 0 then a else if j = 1 then b else c := by decide +kernel
  rw [axp, h]
  fin_cases j <;> simp

/-- `σ` is a symmetry of the means. -/
def CSym (σ : Fin 8 → Fin 8) : Prop :=
  ∀ (m n : ℕ) [NeZero n] (w ζ : ℝ) (G : (Fin 8 → Option (Fin m)) → ℝ), cv w ζ n (fun u => G (u ∘ σ)) = cv w ζ n G

theorem CSym.comp {σ τ : Fin 8 → Fin 8} (hσ : CSym σ) (hτ : CSym τ) : CSym (σ ∘ τ) := fun m n _ w ζ G =>
  (hσ m n w ζ fun u => G (u ∘ τ)).trans (hτ m n w ζ G)

theorem csym_flp (μ : Fin 3) : CSym (flp μ) := fun m n _ w ζ G => by
  rw [cv, cv, ← av_refl w ζ μ (-1) fun s : Tor 3 n → Option (Fin m) => G (cub s 0)]
  refine congrArg _ (funext fun s => congrArg G (funext fun i => ?_))
  simp only [cub, comp_apply, zero_add]
  congr 1
  funext j
  simp only [off, refl, flp_bit]
  by_cases h : j = μ
  · simp only [if_pos h]; cases i.val.testBit j.val <;> simp <;> ring
  · simp only [if_neg h]

theorem csym_axp (π : Equiv.Perm (Fin 3)) : CSym (axp π) := fun m n _ w ζ G => by
  rw [cv, cv, ← av_axes w ζ π fun s : Tor 3 n → Option (Fin m) => G (cub s 0)]
  refine congrArg _ (funext fun s => congrArg G (funext fun i => ?_))
  simp only [cub, comp_apply, zero_add]
  congr 1
  funext j
  simp only [off, axp_bit, axes, Equiv.coe_fn_mk, comp_apply]

end Potts
