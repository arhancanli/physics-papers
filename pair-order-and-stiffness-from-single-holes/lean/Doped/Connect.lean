import Doped.Sigma

/-!
# Every picture is reached

`χ` is a function on the pictures `σ` that does not change when a hole hops. Then it is the same for all `σ` with the same number of holes, if there
is at least one hole and at least one site without a hole (`connected`). Also: a picture with given holes exists if their number is even (`exists_bdr`).
-/

open Finset

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 4000

namespace Doped
variable {L : ℕ} [NeZero L]

/-- `D` is a bond that joins `x` and `z`. -/
def J (x z : Site L) (D : Bd L) : Prop := ∃ v j, D = bd v j ∧ ((x = v ∧ z = v + step j) ∨ (x = v + step j ∧ z = v))

theorem J.symm {x z : Site L} {D : Bd L} (h : J x z D) : J z x D := by
  obtain ⟨v, j, h1, h2⟩ := h; exact ⟨v, j, h1, by tauto⟩
theorem J.ne (hL : 3 ≤ L) {x z : Site L} {D : Bd L} (h : J x z D) : x ≠ z := by
  obtain ⟨v, j, -, h2 | h2⟩ := h
  · rw [h2.1, h2.2]; exact ne_step hL v j
  · rw [h2.1, h2.2]; exact (ne_step hL v j).symm
theorem J.bdr {x z : Site L} {D : Bd L} (h : J x z D) (u : Site L) : bdr D u = (if u = x then 1 else 0) + if u = z then 1 else 0 := by
  obtain ⟨v, j, rfl, h2 | h2⟩ := h
  · rw [bdr_bd, h2.1, h2.2]
  · rw [bdr_bd, h2.1, h2.2, add_comm]

theorem joined (x y : Site L) : Relation.ReflTransGen (fun a b => ∃ D, J a b D) x y := by
  have one : ∀ (n : ℕ) (x : Site L) (j : Fin 3), Relation.ReflTransGen (fun a b => ∃ D, J a b D) x (x + Pi.single j (n : ZMod L)) := by
    intro n x j
    induction n with
    | zero => rw [Nat.cast_zero, Pi.single_zero, add_zero]
    | succ n ih =>
      refine ih.tail ⟨bd (x + Pi.single j (n : ZMod L)) j, _, j, rfl, Or.inl ⟨rfl, ?_⟩⟩
      rw [Nat.cast_succ, Pi.single_add, ← add_assoc]; rfl
  have all : ∀ (x : Site L) (j : Fin 3) (a : ZMod L), Relation.ReflTransGen (fun a b => ∃ D, J a b D) x (x + Pi.single j a) := fun x j a => by
    have := one a.val x j
    rwa [ZMod.natCast_zmod_val] at this
  have e : y = x + Pi.single 0 (y 0 - x 0) + Pi.single 1 (y 1 - x 1) + Pi.single 2 (y 2 - x 2) := by
    funext i; fin_cases i <;> simp
  rw [e]
  exact ((all _ _ _).trans (all _ _ _)).trans (all _ _ _)

inductive Wk : Site L → Site L → Bd L → Prop
  | nil (x : Site L) : Wk x x 0
  | cons {x z y : Site L} {D C : Bd L} : J x z D → Wk z y C → Wk x y (D + C)

theorem Wk.bdr {x y : Site L} {C : Bd L} (h : Wk x y C) (u : Site L) : bdr C u = (if u = x then 1 else 0) + if u = y then 1 else 0 := by
  induction h with
  | nil x => rw [bdr_zero, zm_self]
  | cons h1 _ ih =>
    have key : ∀ p q r : ZMod 2, (p + q) + (q + r) = p + r := by decide
    rw [bdr_add, h1.bdr, ih]; exact key _ _ _

theorem Wk.append {x y z : Site L} {C D : Bd L} (h : Wk x y C) (k : Wk y z D) : Wk x z (C + D) := by
  induction h with
  | nil x => rw [zero_add]; exact k
  | cons h1 _ ih => rw [add_assoc]; exact Wk.cons h1 (ih k)

theorem Wk.symm {x y : Site L} {C : Bd L} (h : Wk x y C) : Wk y x C := by
  induction h with
  | nil x => exact Wk.nil x
  | cons h1 _ ih =>
    have := ih.append (Wk.cons h1.symm (Wk.nil _))
    rwa [add_zero, add_comm] at this

theorem exists_walk (x y : Site L) : ∃ C, Wk x y C := by
  have h := joined x y
  induction h with
  | refl => exact ⟨0, Wk.nil x⟩
  | tail _ h2 ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨D, hD⟩ := h2
    have := hC.append (Wk.cons hD (Wk.nil _))
    exact ⟨_, this⟩

/-- A picture with given holes exists if their number is even. -/
theorem exists_bdr (d : Site L → ZMod 2) (hd : ∑ v, d v = 0) : ∃ σ : Bd L, ∀ v, bdr σ v = d v := by
  choose P hP using fun x : Site L => exists_walk x 0
  refine ⟨∑ x, d x • P x, fun u => ?_⟩
  rw [bdr_sum]
  simp only [bdr_smul, (hP _).bdr, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib]
  rw [sum_ite_eq univ u d, if_pos (mem_univ _)]
  split_ifs
  · rw [hd, add_zero]
  · rw [sum_const_zero, add_zero]

variable {E : Type*} {χ : Bd L → E}

section
variable (hL : 3 ≤ L) (hχ : ∀ σ v j, bdr σ v ≠ bdr σ (v + step j) → χ (σ + bd v j) = χ σ)
include hL hχ

omit hL in
theorem move1 {σ : Bd L} {x z : Site L} {D : Bd L} (h : J x z D) (hs : bdr σ x ≠ bdr σ z) : χ (σ + D) = χ σ := by
  obtain ⟨v, j, rfl, h2 | h2⟩ := h
  · rw [h2.1, h2.2] at hs; exact hχ σ v j hs
  · rw [h2.1, h2.2] at hs; exact hχ σ v j hs.symm

/-- A hole at `x` can be brought to any site `y` without a hole. -/
theorem carry {x y : Site L} : ∀ s : Site L → ZMod 2, s x ≠ s y → ∃ D : Bd L, (∀ u, bdr D u = (if u = x then 1 else 0) + if u = y then 1 else 0) ∧
    ∀ σ, (∀ u, bdr σ u = s u) → χ (σ + D) = χ σ := by
  have h := joined x y
  induction h with
  | refl => exact fun s h => absurd rfl h
  | @tail z y _ h2 ih =>
    intro s hs
    obtain ⟨D, hD⟩ := h2
    have zy := hD.ne hL
    by_cases xz : x = z
    · subst xz
      exact ⟨D, hD.bdr, fun σ hσ => move1 hχ hD (by rw [hσ, hσ]; exact hs)⟩
    by_cases xy : x = y
    · exact absurd (by rw [xy]) hs
    by_cases h1 : s x ≠ s z
    · -- first to `z`, then to `y`
      obtain ⟨D', b', h'⟩ := ih s h1
      refine ⟨D' + D, fun u => ?_, fun σ hσ => ?_⟩
      · rw [bdr_add, b', hD.bdr, add_assoc, ← add_assoc (if u = z then (1 : ZMod 2) else 0), zm_self, zero_add]
      · rw [← add_assoc, move1 hχ hD, h' σ hσ]
        rw [bdr_add, bdr_add, hσ, hσ, b', b', if_neg (Ne.symm xz), if_pos rfl, if_neg (Ne.symm xy), if_neg (Ne.symm zy), zero_add, add_zero, add_zero]
        rcases zm (s x) with a | a <;> rcases zm (s y) with b | b <;> rcases zm (s z) with e | e <;> simp_all
    · -- first from `z` to `y`, then to `z`
      push_neg at h1
      have b1 : ∀ σ : Bd L, (∀ u, bdr σ u = s u) → ∀ u, bdr (σ + D) u = s u + ((if u = z then 1 else 0) + if u = y then 1 else 0) := fun σ hσ u => by
        rw [bdr_add, hσ, hD.bdr]
      obtain ⟨D', b', h'⟩ := ih (fun u => s u + ((if u = z then 1 else 0) + if u = y then 1 else 0)) (by
        simp only [if_neg xz, if_neg xy, if_neg zy, if_true, add_zero, ← h1]
        rcases zm (s x) with a | a <;> simp [a])
      refine ⟨D + D', fun u => ?_, fun σ hσ => ?_⟩
      · rw [bdr_add, b', hD.bdr]
        generalize (if u = x then (1 : ZMod 2) else 0) = p
        generalize (if u = y then (1 : ZMod 2) else 0) = q
        generalize (if u = z then (1 : ZMod 2) else 0) = r
        revert p q r; decide
      · rw [← add_assoc, h' _ (b1 σ hσ), move1 hχ hD (by rw [hσ, hσ, ← h1]; exact hs)]

/-- A hole carried round a closed walk. -/
theorem walk {x y : Site L} {C : Bd L} (h : Wk x y C) : ∀ σ : Bd L, (x ≠ y → bdr σ x ≠ bdr σ y) → (∃ a b, bdr σ a ≠ bdr σ b) → χ (σ + C) = χ σ := by
  induction h with
  | nil x => exact fun σ _ _ => by rw [add_zero]
  | @cons x z y D C h1 h2 ih =>
    have xz := h1.ne hL
    have bC := h2.bdr
    -- the case of two different ends
    have main : ∀ σ : Bd L, bdr σ x ≠ bdr σ z → (x ≠ y → bdr σ x ≠ bdr σ y) → χ (σ + (D + C)) = χ σ := fun σ d1 d2 => by
      have b1 : ∀ u, bdr (σ + D) u = bdr σ u + ((if u = x then 1 else 0) + if u = z then 1 else 0) := fun u => by rw [bdr_add, h1.bdr]
      rw [← add_assoc, ih (σ + D), move1 hχ h1 d1]
      · intro zy
        rw [b1, b1, if_neg xz.symm, if_pos rfl, if_neg zy.symm]
        by_cases xy : x = y
        · rw [← xy, if_pos rfl]
          rcases zm (bdr σ x) with a | a <;> rcases zm (bdr σ z) with b | b <;> simp_all
        · have := d2 xy
          rw [if_neg (Ne.symm xy)]
          rcases zm (bdr σ x) with a | a <;> rcases zm (bdr σ z) with b | b <;> rcases zm (bdr σ y) with e | e <;> simp_all
      · refine ⟨x, z, ?_⟩
        rw [b1, b1, if_neg xz.symm, if_pos rfl, if_neg xz, if_pos rfl]
        rcases zm (bdr σ x) with a | a <;> rcases zm (bdr σ z) with b | b <;> simp_all
    intro σ d2 ⟨a, b, hab⟩
    by_cases d1 : bdr σ x ≠ bdr σ z
    · exact main σ d1 d2
    push_neg at d1
    by_cases xy : x = y
    · -- a closed walk: bring a hole, or take one away, at `x`
      subst xy
      obtain ⟨w, hw⟩ : ∃ w, bdr σ x ≠ bdr σ w := by
        by_contra hno
        push_neg at hno
        exact hab ((hno a).symm.trans (hno b))
      have hxw : x ≠ w := fun e => hw (by rw [← e])
      have hzw : z ≠ w := fun e => hw (by rw [d1, e])
      obtain ⟨M, bM, hM⟩ := carry hL hχ (fun u => bdr σ u) hw
      have bcl : ∀ u, bdr (D + C) u = 0 := fun u => by
        rw [bdr_add, h1.bdr, bC]
        generalize (if u = x then (1 : ZMod 2) else 0) = p
        generalize (if u = z then (1 : ZMod 2) else 0) = q
        revert p q; decide
      have e1 := main (σ + M) (by
        rw [bdr_add, bdr_add, bM, bM, if_pos rfl, if_neg hxw, if_neg xz.symm, if_neg hzw, d1]
        rcases zm (bdr σ z) with a | a <;> simp [a]) (fun h => absurd rfl h)
      have e2 := hM (σ + (D + C)) fun u => by rw [bdr_add, bcl, add_zero]
      rw [← e2, add_right_comm, e1, hM σ fun _ => rfl]
    · -- first along the rest of the walk, then the first bond
      have zy : z ≠ y := fun e => d2 xy (by rw [d1, e])
      have e1 := ih σ (fun _ => by rw [← d1]; exact d2 xy) ⟨a, b, hab⟩
      rw [add_comm D C, ← add_assoc, move1 hχ h1, e1]
      rw [bdr_add, bdr_add, bC, bC, if_neg xz, if_neg xy, if_pos rfl, if_neg zy, d1]
      rcases zm (bdr σ z) with a | a <;> simp [a]

/-- Turning any closed set of bonds changes nothing. -/
theorem closed_inv {C : Bd L} (hC : ∀ u, bdr C u = 0) {σ : Bd L} (hσ : ∃ a b, bdr σ a ≠ bdr σ b) : χ (σ + C) = χ σ := by
  choose P hP using fun x : Site L => exists_walk x 0
  have e : C = ∑ l : Site L × Fin 3, C l • (bd l.1 l.2 + (P (l.1 + step l.2) + P l.1)) := by
    simp only [smul_add, sum_add_distrib]
    have e1 : ∑ l : Site L × Fin 3, C l • bd l.1 l.2 = C := by
      funext m
      rw [Finset.sum_apply, sum_eq_single_of_mem m (mem_univ m)]
      · rw [Pi.smul_apply, show bd m.1 m.2 m = 1 from Pi.single_eq_same _ _, smul_eq_mul, mul_one]
      · intro l _ h
        rw [Pi.smul_apply, show m = (m.1, m.2) from rfl, bd_ap, if_neg fun h2 => h (Prod.ext h2.1.symm h2.2.symm), smul_zero]
    have e2 : ∑ l : Site L × Fin 3, C l • P (l.1 + step l.2) + ∑ l : Site L × Fin 3, C l • P l.1 = ∑ v, bdr C v • P v := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [bdr, add_smul, sum_smul, sum_add_distrib]
      rw [add_comm]
      congr 1
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (step j : Site L))]
      exact sum_congr rfl fun v _ => by simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [e1, e2]; simp [hC]
  have key : ∀ T : Finset (Site L × Fin 3), (∀ u, bdr (∑ l ∈ T, C l • (bd l.1 l.2 + (P (l.1 + step l.2) + P l.1))) u = 0) ∧
      χ (σ + ∑ l ∈ T, C l • (bd l.1 l.2 + (P (l.1 + step l.2) + P l.1))) = χ σ := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨fun u => by rw [sum_empty, bdr_zero], by rw [sum_empty, add_zero]⟩
    | insert l T hl ih =>
      rw [sum_insert hl]
      have w : Wk l.1 l.1 (bd l.1 l.2 + (P (l.1 + step l.2) + P l.1)) := Wk.cons ⟨l.1, l.2, rfl, Or.inl ⟨rfl, rfl⟩⟩ ((hP _).append (hP _).symm)
      set Q := ∑ l ∈ T, C l • (bd l.1 l.2 + (P (l.1 + step l.2) + P l.1))
      refine ⟨fun u => by rw [bdr_add, ih.1, bdr_smul, w.bdr, zm_self, mul_zero, add_zero], ?_⟩
      rcases zm (C l) with h | h
      · rw [h, zero_smul, zero_add]; exact ih.2
      · rw [h, one_smul, add_comm _ Q, ← add_assoc, walk hL hχ w _ (fun h => absurd rfl h), ih.2]
        obtain ⟨a, b, hab⟩ := hσ
        exact ⟨a, b, by rw [bdr_add, bdr_add, ih.1, ih.1, add_zero, add_zero]; exact hab⟩
  rw [e]; exact (key univ).2

/-- The holes of a picture. -/
def holes (σ : Bd L) : Finset (Site L) := univ.filter fun v => bdr σ v = 1
omit hL hχ in
theorem mem_holes {σ : Bd L} {v : Site L} : v ∈ holes σ ↔ bdr σ v = 1 := by simp [holes]
omit hL hχ in
theorem holes_eq {σ τ : Bd L} (h : holes σ = holes τ) (u : Site L) : bdr σ u = bdr τ u := by
  have h1 : bdr σ u = 1 ↔ bdr τ u = 1 := by rw [← mem_holes, ← mem_holes, h]
  rcases zm (bdr σ u) with a | a <;> rcases zm (bdr τ u) with b | b <;> simp_all

/-- **All pictures with the same number of holes are joined by hops.** -/
theorem connected {σ τ : Bd L} (h : #(holes σ) = #(holes τ)) (h1 : 1 ≤ #(holes σ)) (h2 : #(holes σ) < Fintype.card (Site L)) : χ σ = χ τ := by
  have key : ∀ n : ℕ, ∀ σ : Bd L, #(holes σ \ holes τ) = n → #(holes σ) = #(holes τ) → χ σ = χ τ := by
    intro n
    induction n with
    | zero =>
      intro σ hn hc
      have hs : holes σ = holes τ := eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hn)) hc.ge
      have hb := holes_eq hs
      have h3 : ∃ a b, bdr τ a ≠ bdr τ b := by
        obtain ⟨a, ha⟩ := card_pos.mp (show 0 < #(holes τ) by omega)
        have : holes τ ≠ univ := fun e => by rw [e, card_univ] at h; omega
        obtain ⟨b, hb⟩ : ∃ b, b ∉ holes τ := by by_contra hno; push_neg at hno; exact this (eq_univ_iff_forall.mpr hno)
        rw [mem_holes] at ha hb
        exact ⟨a, b, by rw [ha]; exact Ne.symm hb⟩
      have h4 := closed_inv hL hχ (C := τ + σ) (fun u => by rw [bdr_add, hb, zm_self]) h3
      rw [← add_assoc, show τ + τ = 0 from funext fun _ => zm_self _, zero_add] at h4
      exact h4
    | succ n ih =>
      intro σ hn hc
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < #(holes σ \ holes τ) by omega)
      obtain ⟨y, hy⟩ := card_pos.mp (show 0 < #(holes τ \ holes σ) by rw [← card_sdiff_comm hc]; omega)
      rw [mem_sdiff] at hx hy
      have hxy : x ≠ y := fun e => hx.2 (e ▸ hy.1)
      have bx : bdr σ x = 1 := mem_holes.mp hx.1
      have by' : bdr σ y = 0 := (zm_ne1 _).mp fun e => hy.2 (mem_holes.mpr e)
      obtain ⟨D, bD, hD⟩ := carry hL hχ (fun u => bdr σ u) (x := x) (y := y) (by rw [bx, by']; decide)
      rw [← hD σ fun _ => rfl]
      have e : holes (σ + D) = insert y ((holes σ).erase x) := by
        ext u
        rw [mem_holes, bdr_add, bD, mem_insert, mem_erase, mem_holes]
        by_cases u1 : u = x
        · subst u1; rw [if_pos rfl, if_neg hxy, add_zero, zm_add1', bx]; simp [hxy]
        by_cases u2 : u = y
        · subst u2; rw [if_neg u1, if_pos rfl, zero_add, zm_add1', by']; simp
        · rw [if_neg u1, if_neg u2, add_zero, add_zero]; simp [u1, u2]
      refine ih _ ?_ ?_
      · rw [e, insert_sdiff_of_mem _ hy.1, erase_sdiff_comm, card_erase_of_mem (mem_sdiff.mpr hx), hn]; rfl
      · rw [e, card_insert_of_notMem (by simp [hy.2]), card_erase_of_mem hx.1, ← hc]
        have := card_pos.mpr ⟨x, hx.1⟩; omega
  exact key _ σ rfl h
end

end Doped
