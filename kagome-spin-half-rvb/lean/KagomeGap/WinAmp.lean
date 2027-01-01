import KagomeGap.LocalFun
import KagomeFront.Certificate

/-! **The form `ZT` of a window as a sum over the values of the ends**.
A choice of pairs in the triangles is an assignment `a` of 0, 1, 2 to the sides of the triangles; `tZ` is the tensor without `1/√2`. The sum over the cut ends is a product over the steps. -/

namespace KagomeGap.Kagome
open Finset

/-- the tensor of a triangle without the factor `1/√2` of the singlet -/
def tZ (α : Fin 3 → Fin 3) : ℤ := (if ∀ k, α k = 0 then 1 else 0) +
  ∑ k : Fin 3, if α k = 0 then (if α (k + 1) = 1 ∧ α (k + 2) = 2 then 1 else if α (k + 1) = 2 ∧ α (k + 2) = 1 then -1 else 0) else 0
/-- the values of the three sides for the pair opposite to `f`, with the spins `s` -/
def labO (o : Option (Fin 3)) (s : Fin 3 → Fin 2) : Fin 3 → Fin 3 := fun k => if ∃ f, o = some f ∧ f ≠ k then (s k).succ else 0
def amO (o : Option (Fin 3)) (s : Fin 3 → Fin 2) : ℤ := match o with
  | none => 1
  | some f => sing (s (f + 1)) (s (f + 2))

theorem tZ_split : ∀ (α : Fin 3 → Fin 3) (s : Fin 3 → Fin 2), (if ∀ k, α k = 0 ∨ α k = (s k).succ then tZ α else 0) = ∑ o, if α = labO o s then amO o s else 0 := by
  decide +kernel

theorem prod_sum' {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [CommSemiring R] (f : ι → κ → R) : ∏ i, ∑ j, f i j = ∑ x : ι → κ, ∏ i, f i (x i) := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- a sum over assignments with given spins is a sum over choices of pairs -/
theorem sum_lab {τ : Type*} [Fintype τ] [DecidableEq τ] (σ : τ → Fin 3 → Fin 2) (K : (τ → Fin 3 → Fin 3) → ℤ) :
    ∑ a : τ → Fin 3 → Fin 3, (∏ t, if ∀ k, a t k = 0 ∨ a t k = (σ t k).succ then tZ (a t) else 0) * K a =
      ∑ c : τ → Option (Fin 3), (∏ t, amO (c t) (σ t)) * K (fun t => labO (c t) (σ t)) := by
  have e : ∀ a : τ → Fin 3 → Fin 3, (∏ t, if ∀ k, a t k = 0 ∨ a t k = (σ t k).succ then tZ (a t) else 0) =
      ∑ c : τ → Option (Fin 3), if a = (fun t => labO (c t) (σ t)) then ∏ t, amO (c t) (σ t) else 0 := fun a => by
    rw [prod_congr rfl fun t _ => tZ_split (a t) (σ t), prod_sum']
    refine sum_congr rfl fun c _ => ?_
    by_cases h : a = fun t => labO (c t) (σ t)
    · rw [if_pos h]; exact prod_congr rfl fun t _ => if_pos (congrFun h t)
    · rw [if_neg h]
      obtain ⟨t, ht⟩ : ∃ t, a t ≠ labO (c t) (σ t) := by by_contra k; push_neg at k; exact h (funext k)
      exact prod_eq_zero (mem_univ t) (if_neg ht)
  rw [sum_congr rfl fun a _ => by rw [e a, sum_mul], sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_congr rfl fun a _ => ite_mul _ _ _ _]
  simp only [zero_mul, sum_ite_eq', mem_univ, if_true]

section
variable {T : Finset Tri}

/-- the value at the end `b` of the step `s`; `0` if the triangle there is not in `T` -/
def en (a : ↥T → Fin 3 → Fin 3) (s : Site) (b : Bool) : Fin 3 := if h : nb s b ∈ T then a ⟨nb s b, h⟩ (ix s b) else 0

theorem en_side (a : ↥T → Fin 3 → Fin 3) (t : ↥T) (k : Fin 3) : en a (t.1.side k) t.1.up = a t k := by
  obtain ⟨e1, e2⟩ := (side_iff t.1 k (t.1.side k)).1 rfl
  have h : nb (t.1.side k) t.1.up ∈ T := by rw [← e1]; exact t.2
  unfold en; rw [dif_pos h, ← e2]
  exact congrArg (fun u => a u k) (Subtype.ext e1.symm)

theorem labO_ne (o : Option (Fin 3)) (s : Fin 3 → Fin 2) (k : Fin 3) : labO o s k = 0 ↔ ¬∃ f, o = some f ∧ f ≠ k := by
  unfold labO; split_ifs with h
  · exact ⟨fun q => absurd q (Fin.succ_ne_zero _), fun q => absurd h q⟩
  · exact ⟨fun _ => h, fun _ => rfl⟩

theorem usedEnd_en (c : Choice T) (σ : ↥T → Fin 3 → Fin 2) (s : Site) (b : Bool) : usedEnd c s b = if en (fun t => labO (c t) (σ t)) s b = 0 then 0 else 1 := by
  have one : ∀ p : ↥T × Fin 3, p.1.1.up = b → p.1.1.side p.2 = s → p.1.1 = nb s b ∧ p.2 = ix s b := fun p h1 h2 => by
    have := (side_iff p.1.1 p.2 s).1 h2; rwa [h1] at this
  unfold usedEnd en
  by_cases h : nb s b ∈ T
  · rw [dif_pos h]
    by_cases k : ∃ f, c ⟨nb s b, h⟩ = some f ∧ f ≠ ix s b
    · rw [if_neg fun q => (labO_ne _ _ _).1 q k, card_eq_one]
      refine ⟨(⟨nb s b, h⟩, ix s b), ?_⟩
      ext p
      rw [mem_filter, mem_singleton]
      constructor
      · rintro ⟨-, h1, h2, -⟩
        obtain ⟨e1, e2⟩ := one p h1 h2
        exact Prod.ext (Subtype.ext e1) e2
      · rintro rfl; exact ⟨mem_univ _, nb_up s b, nb_side s b, k⟩
    · rw [if_pos ((labO_ne _ _ _).2 k), card_eq_zero, filter_eq_empty_iff]
      rintro ⟨⟨t, ht⟩, j⟩ - ⟨h1, h2, h3⟩
      obtain ⟨e1, e2⟩ := one ⟨⟨t, ht⟩, j⟩ h1 h2
      dsimp only at e1 e2 h3; subst e1; subst e2; exact k h3
  · rw [dif_neg h, if_pos rfl, card_eq_zero, filter_eq_empty_iff]
    rintro p - ⟨h1, h2, -⟩
    exact h ((one p h1 h2).1 ▸ p.1.2)

/-- what a covering asks at one step: `A` the values at its two ends, `p` the use of the ends if the step is cut, `σ` the spins -/
def Th (T : Finset Tri) (M : Finset Site) (l : Option (Fin 2)) (s : Site) (A : Bool → Fin 3) (p : Bool → Bool) (σ : Bool → Fin 2) : Prop :=
  (s ∈ legs T → l = none ∨ l = some (σ true)) ∧ (∀ b, A b = 0 ∨ A b = (σ b).succ) ∧
    if s ∈ M then ∀ b, (if A b = 0 then 0 else 1) = (if p b = true then 1 else 0) else (if A true = 0 then 0 else 1) + (if A false = 0 then 0 else 1) = if deg T s = 1 ∧ l ≠ none then 0 else 1

open Classical in
/-- **the amplitude as a sum over the values of the ends** -/
theorem VM_eq (M : Finset Site) (l : Label) (q : Site → Bool → Bool) (σ : Site → Bool → Fin 2) :
    VM T M l q σ = ∑ a : ↥T → Fin 3 → Fin 3, (∏ t, tZ (a t)) * if ∀ s : ↥(sites T), Th T M (l s) s (en a s) (q s) (σ s) then 1 else 0 := by
  obtain ⟨K, hK⟩ : ∃ K : (↥T → Fin 3 → Fin 3) → ℤ, ∀ a, K a = if (∀ s ∈ legs T, l s = none ∨ l s = some (σ s true)) ∧ ∀ s ∈ sites T, if s ∈ M then ∀ b, (if en a s b = 0 then 0 else 1) = (if q s b = true then 1 else 0)
      else (if en a s true = 0 then 0 else 1) + (if en a s false = 0 then 0 else 1) = if deg T s = 1 ∧ l s ≠ none then 0 else 1 then 1 else 0 := ⟨_, fun _ => rfl⟩
  have R : ∀ a : ↥T → Fin 3 → Fin 3, ((∏ t, tZ (a t)) * if ∀ s : ↥(sites T), Th T M (l s) s (en a s) (q s) (σ s) then 1 else 0) =
      (∏ t, if ∀ k, a t k = 0 ∨ a t k = (σ (t.1.side k) t.1.up).succ then tZ (a t) else 0) * K a := fun a => by
    rw [hK, prod_ite_zero, ite_mul, zero_mul]
    have iff : (∀ s : ↥(sites T), Th T M (l s) s (en a s) (q s) (σ s)) ↔ (∀ t ∈ (univ : Finset ↥T), ∀ k, a t k = 0 ∨ a t k = (σ (t.1.side k) t.1.up).succ) ∧
        (∀ s ∈ legs T, l s = none ∨ l s = some (σ s true)) ∧ ∀ s ∈ sites T, if s ∈ M then ∀ b, (if en a s b = 0 then 0 else 1) = (if q s b = true then 1 else 0)
          else (if en a s true = 0 then 0 else 1) + (if en a s false = 0 then 0 else 1) = if deg T s = 1 ∧ l s ≠ none then 0 else 1 := by
      constructor
      · intro H
        refine ⟨fun t _ k => ?_, fun s hs => (H ⟨s, (mem_filter.1 hs).1⟩).1 hs, fun s hs => (H ⟨s, hs⟩).2.2⟩
        have := (H ⟨t.1.side k, mem_biUnion.2 ⟨t.1, t.2, mem_image.2 ⟨k, mem_univ _, rfl⟩⟩⟩).2.1 t.1.up
        rwa [en_side] at this
      · rintro ⟨H1, H2, H3⟩ ⟨s, hs⟩
        refine ⟨H2 s, fun b => ?_, H3 s hs⟩
        by_cases h : nb s b ∈ T
        · have := H1 ⟨nb s b, h⟩ (mem_univ _) (ix s b)
          dsimp only at this
          rw [nb_side, nb_up] at this
          unfold en; rw [dif_pos h]; exact this
        · left; unfold en; exact dif_neg h
    by_cases h : ∀ s : ↥(sites T), Th T M (l s) s (en a s) (q s) (σ s)
    · rw [if_pos h, if_pos (iff.1 h).1, if_pos (iff.1 h).2]
    · rw [if_neg h, mul_zero]
      by_cases h1 : ∀ t ∈ (univ : Finset ↥T), ∀ k, a t k = 0 ∨ a t k = (σ (t.1.side k) t.1.up).succ
      · rw [if_pos h1, if_neg fun h2 => h (iff.2 ⟨h1, h2⟩), mul_zero]
      · rw [if_neg h1]
  rw [sum_congr rfl fun a _ => R a, sum_lab (fun t k => σ (t.1.side k) t.1.up) K]
  have am : ∀ c : Choice T, ampM c σ = ∏ t, amO (c t) (fun k => σ (t.1.side k) t.1.up) := fun c => prod_congr rfl fun t _ => by cases h : c t <;> rfl
  have co : ∀ c : Choice T, CoversM M c l q ↔ ∀ s ∈ sites T, if s ∈ M then ∀ b, (if en (fun t => labO (c t) (fun k => σ (t.1.side k) t.1.up)) s b = 0 then 0 else 1) = (if q s b = true then 1 else 0)
      else (if en (fun t => labO (c t) (fun k => σ (t.1.side k) t.1.up)) s true = 0 then 0 else 1) + (if en (fun t => labO (c t) (fun k => σ (t.1.side k) t.1.up)) s false = 0 then 0 else 1) = if deg T s = 1 ∧ l s ≠ none then 0 else 1 := fun c => by
    unfold CoversM
    refine forall₂_congr fun s _ => ?_
    rw [used_ends, usedEnd_en c (fun t k => σ (t.1.side k) t.1.up) s true, usedEnd_en c (fun t k => σ (t.1.side k) t.1.up) s false]
    split_ifs with h1 <;> first | exact Iff.rfl | exact forall_congr' fun b => by rw [usedEnd_en c (fun t k => σ (t.1.side k) t.1.up) s b]
  unfold VM
  by_cases L : ∀ s ∈ legs T, l s = none ∨ l s = some (σ s true)
  · rw [if_pos L]
    refine sum_congr rfl fun c _ => ?_
    rw [hK, am]
    by_cases h : CoversM M c l q
    · rw [if_pos h, if_pos ⟨L, (co c).1 h⟩, mul_one]
    · rw [if_neg h, if_neg fun k => h ((co c).2 k.2), mul_zero]
  · rw [if_neg L]
    refine (sum_eq_zero fun c _ => ?_).symm
    rw [hK, if_neg fun k => L k.1, mul_zero]

/-- a sum over the values at all ends is a product over the steps -/
theorem sum_sites {S R : Type*} [Fintype S] [DecidableEq S] [CommSemiring R] (F : S → (Bool → Bool) → (Bool → Fin 2) → R) :
    ∑ q : S × Bool → Bool, ∑ σ : S × Bool → Fin 2, ∏ s, F s (fun b => q (s, b)) (fun b => σ (s, b)) = ∏ s, ∑ p, ∑ σ, F s p σ := by
  rw [prod_sum', ← (Equiv.curry S Bool Bool).sum_comp]
  refine sum_congr rfl fun q _ => ?_
  rw [prod_sum', ← (Equiv.curry S Bool (Fin 2)).sum_comp]
  rfl

open Classical in
/-- the factor of one step in the kernel of `ZT` -/
noncomputable def Ps (r : ℝ) (T : Finset Tri) (M : Finset Site) (s : Site) (l l' : Option (Fin 2)) (A B : Bool → Fin 3) : ℝ := ∑ p : Bool → Bool, ∑ σ : Bool → Fin 2,
  if (s ∉ M → (∀ b, p b = true) ∧ σ true = σ false) ∧ Th T M l s A (fun b => p b && decide (nb s b ∈ T)) σ ∧ Th T M l' s B (fun b => p b && decide (nb s b ∈ T)) σ then
    ∏ b, (if ow M T s b then (if p b then 1 else r) else 1) else 0

end
#print axioms VM_eq
end KagomeGap.Kagome
