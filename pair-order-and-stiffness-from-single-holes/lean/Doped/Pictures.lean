import Doped.Frame

/-!
# Pictures: a set of occupied slots at every site

`PX c b` creates the singlets on `b v` at every site `v`, on an empty lattice. The terms of the Hamiltonian send pictures to pictures with
coefficient `+1` (`two_PX`, `four_PX`).
-/

open Finset
open scoped ComplexConjugate InnerProductSpace symmDiff
open PairOrder (Electrons occ hole)

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 4000

namespace Doped
open Slot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {L : ℕ} [NeZero L] {c : Orb L × Bool → H →L[ℂ] H} {vac : H}

noncomputable def sites (L : ℕ) [NeZero L] : List (Site L) := (univ : Finset (Site L)).toList
theorem nodup_sites : (sites L).Nodup := nodup_toList _
theorem mem_sites (v : Site L) : v ∈ sites L := mem_toList.mpr (mem_univ v)

abbrev Pic (L : ℕ) := Site L → Finset Slot

noncomputable def PX (c : Orb L × Bool → H →L[ℂ] H) (b : Pic L) : H →L[ℂ] H := ((sites L).map fun v => X c v (b v)).prod
/-- The projection onto the states without any electron. -/
noncomputable def VV (c : Orb L × Bool → H →L[ℂ] H) : H →L[ℂ] H := ((sites L).map fun v => vacant c v).prod

section
variable (he : Electrons c vac)
include he

theorem swap_X (v : Site L) (A' : Finset Slot) {A B : Finset Slot} (hA : A ∈ evens) (hB : B ∈ evens) :
    swap c v A' A * X c v B = if B = A then X c v A' else 0 := by
  rw [swap_eq he, mul_assoc, X_orth he v hA hB]
  by_cases h : A = B
  · rw [if_pos h, if_pos h.symm, X_vacant he]
  · rw [if_neg h, if_neg (Ne.symm h), mul_zero]

theorem swap_PX {b : Pic L} (hb : ∀ v, b v ∈ evens) (v : Site L) (A' : Finset Slot) {A : Finset Slot} (hA : A ∈ evens) :
    swap c v A' A * PX c b = if b v = A then PX c (Function.update b v A') else 0 := by
  have cm : ∀ u ∈ sites L, u ≠ v → Commute (swap c v A' A) (X c u (b u)) := fun u _ hu => (on_swap he v A' A).comm (on_X he u (b u)) (at_disj hu.symm)
  by_cases h : b v = A
  · rw [if_pos h]
    refine pull (sites L) nodup_sites (mem_sites v) cm ?_ fun u _ hu => by rw [Function.update_of_ne hu]
    rw [swap_X he v A' hA (hb v), if_pos h, Function.update_self]
  · rw [if_neg h]
    exact pull_zero (sites L) nodup_sites (mem_sites v) cm (by rw [swap_X he v A' hA (hb v), if_neg h])

theorem num_PX {b : Pic L} (hb : ∀ v, b v ∈ evens) (v : Site L) (s : Slot) : num c (v, s) * PX c b = if s ∈ b v then PX c b else 0 := by
  have cm : ∀ u ∈ sites L, u ≠ v → Commute (num c (v, s)) (X c u (b u)) := fun u _ hu => (on_num he (T := at' v) rfl).comm (on_X he u (b u)) (at_disj hu.symm)
  by_cases h : s ∈ b v
  · rw [if_pos h]
    exact pull (sites L) nodup_sites (mem_sites v) cm (by rw [num_X he v (hb v), if_pos h]) fun _ _ _ => rfl
  · rw [if_neg h]
    exact pull_zero (sites L) nodup_sites (mem_sites v) cm (by rw [num_X he v (hb v), if_neg h])

omit he in
theorem update_even {b : Pic L} (hb : ∀ v, b v ∈ evens) (v : Site L) {A : Finset Slot} (hA : A ∈ evens) : ∀ u, Function.update b v A u ∈ evens := fun u => by
  by_cases h : u = v
  · rw [h, Function.update_self]; exact hA
  · rw [Function.update_of_ne h]; exact hb u

theorem good_PX {b : Pic L} (hb : ∀ v, b v ∈ evens) (v : Site L) : good c v * PX c b = PX c b := by
  rw [good, sum_mul, sum_eq_single_of_mem (b v) (hb v)]
  · rw [swap_PX he hb v _ (hb v), if_pos rfl, Function.update_eq_self]
  · intro A hA h; rw [swap_PX he hb v _ hA, if_neg h.symm]

/-- A term on two sites. -/
theorem two_PX {b : Pic L} (hb : ∀ v, b v ∈ evens) {v w : Site L} (h : v ≠ w) (C : Finset Slot → Finset Slot → Prop) [∀ A B, Decidable (C A B)]
    (m n : Finset Slot → Finset Slot) (hn : ∀ B ∈ evens, n B ∈ evens) :
    (∑ A ∈ evens, ∑ B ∈ evens, if C A B then swap c v (m A) A * swap c w (n B) B else 0) * PX c b
      = if C (b v) (b w) then PX c (Function.update (Function.update b w (n (b w))) v (m (b v))) else 0 := by
  have key : ∀ A ∈ evens, ∀ B ∈ evens, (if C A B then swap c v (m A) A * swap c w (n B) B else 0) * PX c b
      = if b v = A then (if b w = B then (if C (b v) (b w) then PX c (Function.update (Function.update b w (n (b w))) v (m (b v))) else 0) else 0) else 0 :=
    fun A hA B hB => by
    by_cases e1 : C A B
    · rw [if_pos e1, mul_assoc, swap_PX he hb w _ hB]
      by_cases e2 : b w = B
      · rw [if_pos e2, swap_PX he (update_even hb w (hn B hB)) v _ hA, Function.update_of_ne h, if_pos e2]
        by_cases e3 : b v = A
        · rw [if_pos e3, if_pos e3, e2, e3, if_pos e1]
        · rw [if_neg e3, if_neg e3]
      · rw [if_neg e2, mul_zero, if_neg e2, ite_self]
    · rw [if_neg e1, zero_mul]
      by_cases e3 : b v = A
      · by_cases e2 : b w = B
        · rw [if_pos e3, if_pos e2, e3, e2, if_neg e1]
        · rw [if_neg e2, ite_self]
      · rw [if_neg e3]
  rw [sum_mul, sum_eq_single_of_mem (b v) (hb v)]
  · rw [sum_mul, sum_eq_single_of_mem (b w) (hb w)]
    · rw [key _ (hb v) _ (hb w), if_pos rfl, if_pos rfl]
    · intro B hB e; rw [key _ (hb v) _ hB, if_pos rfl, if_neg e.symm]
  · intro A hA e
    rw [sum_mul]; exact sum_eq_zero fun B hB => by rw [key _ hA _ hB, if_neg e.symm]

/-- A term on four sites. -/
theorem four_PX {b : Pic L} (hb : ∀ v, b v ∈ evens) {v w x y : Site L} (h1 : v ≠ w) (h2 : v ≠ x) (h3 : w ≠ x) (h4 : v ≠ y) (h5 : w ≠ y) (h6 : x ≠ y)
    (C : Finset Slot → Finset Slot → Finset Slot → Finset Slot → Prop) [∀ A B D E, Decidable (C A B D E)]
    (m₁ m₂ m₃ m₄ : Finset Slot → Finset Slot) (e₂ : ∀ B ∈ evens, m₂ B ∈ evens) (e₃ : ∀ B ∈ evens, m₃ B ∈ evens) (e₄ : ∀ B ∈ evens, m₄ B ∈ evens) :
    (∑ A ∈ evens, ∑ B ∈ evens, ∑ D ∈ evens, ∑ E ∈ evens, if C A B D E then swap c v (m₁ A) A * swap c w (m₂ B) B * swap c x (m₃ D) D * swap c y (m₄ E) E else 0) * PX c b
      = if C (b v) (b w) (b x) (b y) then
          PX c (Function.update (Function.update (Function.update (Function.update b y (m₄ (b y))) x (m₃ (b x))) w (m₂ (b w))) v (m₁ (b v))) else 0 := by
  have key : ∀ A ∈ evens, ∀ B ∈ evens, ∀ D ∈ evens, ∀ E ∈ evens, ¬ (b v = A ∧ b w = B ∧ b x = D ∧ b y = E) →
      (if C A B D E then swap c v (m₁ A) A * swap c w (m₂ B) B * swap c x (m₃ D) D * swap c y (m₄ E) E else 0) * PX c b = 0 := fun A hA B hB D hD E hE hne => by
    split_ifs
    · rw [mul_assoc, swap_PX he hb y _ hE]
      by_cases a4 : b y = E
      · rw [if_pos a4, mul_assoc, swap_PX he (update_even hb y (e₄ E hE)) x _ hD, Function.update_of_ne h6]
        by_cases a3 : b x = D
        · rw [if_pos a3, mul_assoc, swap_PX he (update_even (update_even hb y (e₄ E hE)) x (e₃ D hD)) w _ hB, Function.update_of_ne h3, Function.update_of_ne h5]
          by_cases a2 : b w = B
          · rw [if_pos a2, swap_PX he (update_even (update_even (update_even hb y (e₄ E hE)) x (e₃ D hD)) w (e₂ B hB)) v _ hA,
              Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h4, if_neg fun a1 => hne ⟨a1, a2, a3, a4⟩]
          · rw [if_neg a2, mul_zero]
        · rw [if_neg a3, mul_zero]
      · rw [if_neg a4, mul_zero]
    · exact zero_mul _
  rw [sum_mul, sum_eq_single_of_mem (b v) (hb v)]
  · rw [sum_mul, sum_eq_single_of_mem (b w) (hb w)]
    · rw [sum_mul, sum_eq_single_of_mem (b x) (hb x)]
      · rw [sum_mul, sum_eq_single_of_mem (b y) (hb y)]
        · split_ifs
          · rw [mul_assoc, swap_PX he hb y _ (hb y), if_pos rfl, mul_assoc, swap_PX he (update_even hb y (e₄ _ (hb y))) x _ (hb x), Function.update_of_ne h6, if_pos rfl,
              mul_assoc, swap_PX he (update_even (update_even hb y (e₄ _ (hb y))) x (e₃ _ (hb x))) w _ (hb w), Function.update_of_ne h3, Function.update_of_ne h5, if_pos rfl,
              swap_PX he (update_even (update_even (update_even hb y (e₄ _ (hb y))) x (e₃ _ (hb x))) w (e₂ _ (hb w))) v _ (hb v),
              Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h4, if_pos rfl]
          · exact zero_mul _
        · intro E hE e; exact key _ (hb v) _ (hb w) _ (hb x) _ hE fun h => e h.2.2.2.symm
      · intro D hD e
        rw [sum_mul]; exact sum_eq_zero fun E hE => key _ (hb v) _ (hb w) _ hD _ hE fun h => e h.2.2.1.symm
    · intro B hB e
      rw [sum_mul]; refine sum_eq_zero fun D hD => ?_
      rw [sum_mul]; exact sum_eq_zero fun E hE => key _ (hb v) _ hB _ hD _ hE fun h => e h.2.1.symm
  · intro A hA e
    rw [sum_mul]; refine sum_eq_zero fun B hB => ?_
    rw [sum_mul]; refine sum_eq_zero fun D hD => ?_
    rw [sum_mul]; exact sum_eq_zero fun E hE => key _ hA _ hB _ hD _ hE fun h => e h.1.symm

/-- The sites of a list. -/
def atl (l : List (Site L)) : Set (Orb L) := {a | a.1 ∈ l}

theorem PX_list {b : Pic L} (hb : ∀ v, b v ∈ evens) : ∀ l : List (Site L), l.Nodup →
    star (l.map fun v => X c v (b v)).prod * (l.map fun v => X c v (b v)).prod = (l.map fun v => vacant c v).prod ∧
    (l.map fun v => X c v (b v)).prod * (l.map fun v => vacant c v).prod = (l.map fun v => X c v (b v)).prod
  | [], _ => by simp
  | v :: l, hn => by
    rw [List.nodup_cons] at hn
    obtain ⟨h1, h2⟩ := PX_list hb l hn.2
    have o : On c (atl l) (l.map fun v => X c v (b v)).prod := On.prod _ fun u hu => (on_X he u (b u)).mono fun a (ha : a.1 = u) => by
      change a.1 ∈ l; rw [ha]; exact hu
    have d : Disjoint (at' v) (atl l) := Set.disjoint_left.mpr fun a (h1 : a.1 = v) (h2 : a.1 ∈ l) => hn.1 (h1 ▸ h2)
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    set P := (l.map fun v => X c v (b v)).prod
    set W := (l.map fun v => vacant c v).prod
    constructor
    · rw [star_mul, mul_assoc, ← mul_assoc (star (X c v (b v))), X_orth he v (hb v) (hb v), if_pos rfl, ← mul_assoc,
        ← ((on_vacant he v).comm o.star d).eq, mul_assoc, h1]
    · rw [mul_assoc, ← mul_assoc P, ← ((on_vacant he v).comm o d).eq, mul_assoc, h2, ← mul_assoc, X_vacant he]

theorem PX_self {b : Pic L} (hb : ∀ v, b v ∈ evens) : star (PX c b) * PX c b = VV c := (PX_list he hb _ nodup_sites).1
theorem PX_VV {b : Pic L} (hb : ∀ v, b v ∈ evens) : PX c b * VV c = PX c b := (PX_list he hb _ nodup_sites).2

theorem PX_ne {a b : Pic L} (ha : ∀ v, a v ∈ evens) (hb : ∀ v, b v ∈ evens) (h : a ≠ b) : star (PX c a) * PX c b = 0 := by
  obtain ⟨v, hv⟩ := Function.ne_iff.mp h
  have h1 := swap_PX he ha v (a v) (ha v)
  rw [if_pos rfl, Function.update_eq_self] at h1
  have h2 := swap_PX he hb v (a v) (ha v)
  rw [if_neg (Ne.symm hv)] at h2
  have h3 : star (swap c v (a v) (a v)) = swap c v (a v) (a v) := by rw [swap_eq he, star_mul, star_star]
  rw [← h1, star_mul, h3, mul_assoc, h2, mul_zero]

theorem vacant_vac (v : Site L) : vacant c v vac = vac := vacant_fix he (v := v) (x := vac) fun s σ => he.vac_zero ((v, s), σ)
theorem VV_vac : VV c vac = vac := by
  have key : ∀ l : List (Site L), (l.map fun v => vacant c v).prod vac = vac := by
    intro l
    induction l with
    | nil => simp
    | cons v l ih => rw [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_apply, ih, vacant_vac he]
  exact key _

/-- All good states are sums of pictures. -/
theorem good_sum {x : H} (hx : ∀ v, good c v x = x) : ∑ b ∈ Fintype.piFinset (fun _ : Site L => evens), PX c b (star (PX c b) x) = x := by
  have h1 := prod_of_sums (fun v A => swap c v A A) (fun _ => evens) (fun _ : Site L => (∅ : Finset Slot)) (sites L) nodup_sites
  simp only [mem_sites, if_true] at h1
  have h2 : ∀ l : List (Site L), (l.map fun v => ∑ A ∈ evens, swap c v A A).prod x = x := by
    intro l
    induction l with
    | nil => simp
    | cons v l ih => rw [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_apply, ih]; exact hx v
  have h3 : ∀ b : Pic L, ∀ l : List (Site L), l.Nodup → (l.map fun v => swap c v (b v) (b v)).prod
      = (l.map fun v => X c v (b v)).prod * star (l.map fun v => X c v (b v)).prod := by
    intro b l
    induction l with
    | nil => intro _; simp
    | cons v l ih =>
      intro hn
      rw [List.nodup_cons] at hn
      have o : On c (atl l) (l.map fun v => X c v (b v)).prod := On.prod _ fun u hu => (on_X he u (b u)).mono fun a (ha : a.1 = u) => by
        change a.1 ∈ l; rw [ha]; exact hu
      have d : Disjoint (at' v) (atl l) := Set.disjoint_left.mpr fun a (h1 : a.1 = v) (h2 : a.1 ∈ l) => hn.1 (h1 ▸ h2)
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih hn.2, swap_eq he, star_mul]
      set P := (l.map fun v => X c v (b v)).prod
      have := ((on_X he v (b v)).star.comm (o.mul o.star) d).eq
      rw [mul_assoc, this]; simp only [mul_assoc]
  have h4 := congrArg (fun Z : H →L[ℂ] H => Z x) h1
  rw [h2, ContinuousLinearMap.sum_apply] at h4
  conv_rhs => rw [h4]
  refine sum_congr rfl fun b _ => ?_
  rw [h3 b _ nodup_sites]; rfl
end

end Doped
