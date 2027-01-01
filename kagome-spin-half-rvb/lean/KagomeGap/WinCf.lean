import KagomeGap.WinSite

/-! **The factor of a step, by evaluation**: the four kinds of a step; `cg` is `cf` with the sums written out. -/

namespace KagomeGap.Kagome
open Finset

def fn {α : Type*} (x y : α) : Bool → α := fun b => if b = true then x else y
def fnE (α : Type*) : α × α ≃ (Bool → α) where
  toFun p := fn p.1 p.2
  invFun f := (f true, f false)
  left_inv _ := rfl
  right_inv f := funext fun b => by cases b <;> rfl
theorem fn_eta {α : Type*} (f : Bool → α) : f = fn (f true) (f false) := funext fun b => by cases b <;> rfl

def cg (m n₁ n₀ : Bool) (l l' : Option (Fin 2)) (A B : Bool → Fin 3) (i : Fin 3) : ℕ := ∑ p : Bool, ∑ p' : Bool, ∑ s : Fin 2, ∑ s' : Fin 2,
  if cb m n₁ n₀ l l' A B (fn p p', fn s s') = true ∧ un m n₁ n₀ (fn p p') = i.val then 1 else 0
theorem cf_cg (m n₁ n₀ : Bool) (l l' : Option (Fin 2)) (A B : Bool → Fin 3) (i : Fin 3) : cf m n₁ n₀ l l' A B i = cg m n₁ n₀ l l' A B i := by
  unfold cf cg
  rw [card_filter, Fintype.sum_prod_type, ← (fnE Bool).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => sum_congr rfl fun p' _ => ?_
  rw [← (fnE (Fin 2)).sum_comp, Fintype.sum_prod_type]; rfl

theorem tb_none (m : Bool) (l : Option (Fin 2)) (A : Bool → Fin 3) (p : Bool → Bool) (σ : Bool → Fin 2) : tb m true true l A p σ = tb m true true none A p σ := by unfold tb; simp
theorem cg_none (m : Bool) (l l' : Option (Fin 2)) (A B : Bool → Fin 3) (i : Fin 3) : cg m true true l l' A B i = cg m true true none none A B i := by
  unfold cg cb; simp only [tb_none m l, tb_none m l']

theorem d_o2 : ∀ a a' b b' : Fin 3, ∀ i, cg false true true none none (fn a a') (fn b b') i = if i = 0 then geN a a' b b' else 0 := by decide +kernel
theorem d_c2 : ∀ a a' b b' : Fin 3, ∀ i, cg true true true none none (fn a a') (fn b b') i = if (a = b ∧ a' = b') ∧ (if a = 0 then 1 else 0) + (if a' = 0 then 1 else 0) = i.val then 2 ^ i.val else 0 := by decide +kernel
theorem d_o1 : ∀ l l' (a b : Fin 3) i, cg false true false l l' (fn a 0) (fn b 0) i = if i = 0 then geN a (cd l) b (cd l') else 0 := by decide +kernel
theorem d_o1' : ∀ l l' (a b : Fin 3) i, cg false false true l l' (fn 0 a) (fn 0 b) i = if i = 0 then geN a (cd l) b (cd l') else 0 := by decide +kernel
theorem d_c1 : ∀ (a b : Fin 3) i, cg true true false none none (fn a 0) (fn b 0) i = if a = b ∧ (if a = 0 then 1 else 0) = i.val then 4 * 2 ^ i.val else 0 := by decide +kernel
theorem d_c1' : ∀ (a b : Fin 3) i, cg true false true none none (fn 0 a) (fn 0 b) i = if a = b ∧ (if a = 0 then 1 else 0) = i.val then 4 * 2 ^ i.val else 0 := by decide +kernel

theorem cf_o2 (l l' : Option (Fin 2)) (A B : Bool → Fin 3) (i : Fin 3) : cf false true true l l' A B i = if i = 0 then geN (A true) (A false) (B true) (B false) else 0 := by
  rw [cf_cg, cg_none]; have := d_o2 (A true) (A false) (B true) (B false) i; rwa [← fn_eta, ← fn_eta] at this
theorem cf_c2 (l l' : Option (Fin 2)) (A B : Bool → Fin 3) (i : Fin 3) : cf true true true l l' A B i = if A = B ∧ (if A true = 0 then 1 else 0) + (if A false = 0 then 1 else 0) = i.val then 2 ^ i.val else 0 := by
  have ab : A = B ↔ A true = B true ∧ A false = B false := ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => funext fun b => by cases b; exacts [h.2, h.1]⟩
  rw [cf_cg, cg_none]; have := d_c2 (A true) (A false) (B true) (B false) i; rw [← fn_eta, ← fn_eta] at this; rw [this]
  exact if_congr (by rw [ab]) rfl rfl
theorem cf_o1 (b : Bool) (l l' : Option (Fin 2)) (A B : Bool → Fin 3) (i : Fin 3) (a0 : A (!b) = 0) (b0 : B (!b) = 0) : cf false b (!b) l l' A B i = if i = 0 then geN (A b) (cd l) (B b) (cd l') else 0 := by
  rw [cf_cg, fn_eta A, fn_eta B]
  cases b
  · rw [show A true = 0 from a0, show B true = 0 from b0]; exact d_o1' l l' _ _ i
  · rw [show A false = 0 from a0, show B false = 0 from b0]; exact d_o1 l l' _ _ i
theorem cf_c1 (b : Bool) (A B : Bool → Fin 3) (i : Fin 3) (a0 : A (!b) = 0) (b0 : B (!b) = 0) : cf true b (!b) none none A B i = if A b = B b ∧ (if A b = 0 then 1 else 0) = i.val then 4 * 2 ^ i.val else 0 := by
  rw [cf_cg, fn_eta A, fn_eta B]
  cases b
  · rw [show A true = 0 from a0, show B true = 0 from b0]; exact d_c1' _ _ i
  · rw [show A false = 0 from a0, show B false = 0 from b0]; exact d_c1 _ _ i
#print axioms cf_c2
#print axioms cf_o1
end KagomeGap.Kagome
