import KagomeGap.WinAmp

/-! **The kernel of `ZT`**. -/

namespace KagomeGap.Kagome
open Finset

theorem swap4 {A B Q S R : Type*} [Fintype A] [Fintype B] [Fintype Q] [Fintype S] [AddCommMonoid R] (f : A → B → Q → S → R) : ∑ a, ∑ b, ∑ q, ∑ s, f a b q s = ∑ q, ∑ s, ∑ a, ∑ b, f a b q s :=
  calc ∑ a, ∑ b, ∑ q, ∑ s, f a b q s = ∑ a, ∑ q, ∑ b, ∑ s, f a b q s := sum_congr rfl fun a _ => sum_comm
    _ = ∑ q, ∑ a, ∑ b, ∑ s, f a b q s := sum_comm
    _ = ∑ q, ∑ a, ∑ s, ∑ b, f a b q s := sum_congr rfl fun q _ => sum_congr rfl fun a _ => sum_comm
    _ = ∑ q, ∑ s, ∑ a, ∑ b, f a b q s := sum_congr rfl fun q _ => sum_comm

section
variable {T : Finset Tri}

open Classical in
/-- **the kernel of `ZT` is a sum over the values of the ends of a product over the steps** -/
theorem KZ_eq (r : ℝ) (M : Finset Site) (μ ν : All T) :
    (∑ q : Ends T → Bool, ∑ σ : Ends T → Fin 2, if Tied M q σ then wT r T M q * (VM T M (ex μ) (qT T (eL true q)) (eL 0 σ) : ℝ) * (VM T M (ex ν) (qT T (eL true q)) (eL 0 σ) : ℝ) else 0) =
      ∑ a : ↥T → Fin 3 → Fin 3, ∑ b : ↥T → Fin 3 → Fin 3, ((∏ t, tZ (a t) : ℤ) : ℝ) * ((∏ t, tZ (b t) : ℤ) : ℝ) * ∏ s : ↥(sites T), Ps r T M s (ex μ s) (ex ν s) (en a s) (en b s) := by
  obtain ⟨F, hF⟩ : ∃ F : (↥T → Fin 3 → Fin 3) → (↥T → Fin 3 → Fin 3) → ↥(sites T) → (Bool → Bool) → (Bool → Fin 2) → ℝ, ∀ a b s p σ, F a b s p σ =
      if (s.1 ∉ M → (∀ b, p b = true) ∧ σ true = σ false) ∧ Th T M (ex μ s) s (en a s) (fun b => p b && decide (nb s.1 b ∈ T)) σ ∧ Th T M (ex ν s) s (en b s) (fun b => p b && decide (nb s.1 b ∈ T)) σ then
        ∏ b, (if ow M T s b then (if p b then 1 else r) else 1) else 0 := ⟨_, fun _ _ _ _ _ => rfl⟩
  have e : ∀ a b, ∏ s : ↥(sites T), Ps r T M s (ex μ s) (ex ν s) (en a s) (en b s) = ∑ q : Ends T → Bool, ∑ σ : Ends T → Fin 2, ∏ s, F a b s (fun b => q (s, b)) (fun b => σ (s, b)) := fun a b => by
    rw [sum_sites (F a b)]; exact prod_congr rfl fun s _ => sum_congr rfl fun p _ => sum_congr rfl fun σ _ => (hF a b s p σ).symm
  simp_rw [e, mul_sum]
  rw [swap4]
  refine sum_congr rfl fun q _ => sum_congr rfl fun σ _ => ?_
  have pt : ∀ (a : ↥T → Fin 3 → Fin 3) (l : Label), (∀ s : ↥(sites T), Th T M (l s) s (en a s) (qT T (eL true q) s) (eL 0 σ s)) ↔ ∀ s : ↥(sites T), Th T M (l s) s (en a s) (fun b => q (s, b) && decide (nb s.1 b ∈ T)) (fun b => σ (s, b)) := fun a l =>
    forall_congr' fun s => by
      have e1 : qT T (eL true q) s = fun b => q (s, b) && decide (nb s.1 b ∈ T) := funext fun b => by unfold qT; rw [eL_in true q s.2 b]
      have e2 : eL 0 σ s = fun b => σ (s, b) := funext fun b => eL_in 0 σ s.2 b
      rw [e1, e2]
  have wt : wT r T M q = ∏ s : ↥(sites T), ∏ b, (if ow M T s b then (if q (s, b) then 1 else r) else 1) := by unfold wT; rw [Fintype.prod_prod_type]
  obtain ⟨P, hP⟩ : ∃ P : (↥T → Fin 3 → Fin 3) → Label → Prop, ∀ a l, P a l ↔ ∀ s : ↥(sites T), Th T M (l s) s (en a s) (fun b => q (s, b) && decide (nb s.1 b ∈ T)) (fun b => σ (s, b)) := ⟨_, fun _ _ => Iff.rfl⟩
  have V : ∀ l, VM T M l (qT T (eL true q)) (eL 0 σ) = ∑ a : ↥T → Fin 3 → Fin 3, (∏ t, tZ (a t)) * if P a l then 1 else 0 := fun l => by
    rw [VM_eq]; exact sum_congr rfl fun a _ => congrArg _ (if_congr ((pt a l).trans (hP a l).symm) rfl rfl)
  have pr : ∀ a b, ∏ s, F a b s (fun b => q (s, b)) (fun b => σ (s, b)) = if Tied M q σ then wT r T M q * ((if P a (ex μ) then 1 else 0) * (if P b (ex ν) then 1 else 0)) else 0 := fun a b => by
    by_cases hh : Tied M q σ ∧ P a (ex μ) ∧ P b (ex ν)
    · obtain ⟨t, p1, p2⟩ := hh
      rw [if_pos t, if_pos p1, if_pos p2, mul_one, mul_one, wt]
      exact prod_congr rfl fun s _ => (hF a b s _ _).trans (if_pos ⟨t s, (hP _ _).1 p1 s, (hP _ _).1 p2 s⟩)
    · have z : ∏ s, F a b s (fun b => q (s, b)) (fun b => σ (s, b)) = 0 := by
        by_contra n
        have all : ∀ s : ↥(sites T), (s.1 ∉ M → (∀ b, q (s, b) = true) ∧ σ (s, true) = σ (s, false)) ∧ Th T M (ex μ s) s (en a s) (fun b => q (s, b) && decide (nb s.1 b ∈ T)) (fun b => σ (s, b)) ∧
            Th T M (ex ν s) s (en b s) (fun b => q (s, b) && decide (nb s.1 b ∈ T)) (fun b => σ (s, b)) := fun s => by
          by_contra k
          exact n (prod_eq_zero (mem_univ s) ((hF a b s _ _).trans (if_neg k)))
        exact hh ⟨fun s => (all s).1, (hP _ _).2 fun s => (all s).2.1, (hP _ _).2 fun s => (all s).2.2⟩
      rw [z]
      by_cases t : Tied M q σ
      · by_cases p1 : P a (ex μ)
        · have p2 : ¬P b (ex ν) := fun p2 => hh ⟨t, p1, p2⟩
          rw [if_neg p2]; simp
        · rw [if_neg p1]; simp
      · rw [if_neg t]
  simp_rw [pr]
  by_cases t : Tied M q σ
  · simp only [if_pos t]
    rw [V, V, Int.cast_sum, Int.cast_sum, mul_assoc, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    push_cast; ring
  · simp [if_neg t]
end
#print axioms KZ_eq
end KagomeGap.Kagome
