import Doped.Pictures

/-!
# Good pictures are functions `σ : bonds → ℤ/2`

`σ (v, j) = 1` if the electron on the bond `(v, j)` sits at the end `v`. The sites with an odd sum `bdr σ v` are the holes. `hop` and `pairOut`
both send `σ` to `σ` with one bond turned (`hop_pic`, `pairOut_pic`): this is the exact map, with the coefficient `+1`.
-/

open Finset
open scoped ComplexConjugate InnerProductSpace symmDiff
open PairOrder (Electrons occ hole)

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 4000

namespace Doped
open Slot

variable {L : ℕ} [NeZero L]

abbrev Bd (L : ℕ) := Site L × Fin 3 → ZMod 2

theorem zm (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
theorem zm_ne (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by revert x; decide
theorem zm_ne1 (x : ZMod 2) : x ≠ 1 ↔ x = 0 := by revert x; decide
theorem zm_not (x : ZMod 2) : ¬ x = 0 ↔ x = 1 := by revert x; decide
theorem zm_add1 (x : ZMod 2) : x + 1 = 0 ↔ x = 1 := by revert x; decide
theorem zm_add1' (x : ZMod 2) : x + 1 = 1 ↔ x = 0 := by revert x; decide
theorem zm_self (x : ZMod 2) : x + x = 0 := by revert x; decide

def bdr (σ : Bd L) (v : Site L) : ZMod 2 := ∑ j, σ (v, j) + ∑ j, σ (v - step j, j)
def val (σ : Bd L) (v : Site L) : Slot → Bool
  | site => decide (bdr σ v = 0)
  | fwd j => decide (σ (v, j) = 1)
  | bwd j => decide (σ (v - step j, j) = 0)
def pic (σ : Bd L) : Pic L := fun v => univ.filter fun s => val σ v s = true

theorem mem_pic (σ : Bd L) (v : Site L) (s : Slot) : s ∈ pic σ v ↔ val σ v s = true := by rw [pic, mem_filter]; exact and_iff_right (mem_univ _)
theorem mem_site (σ : Bd L) (v : Site L) : site ∈ pic σ v ↔ bdr σ v = 0 := (mem_pic _ _ _).trans decide_eq_true_iff
theorem mem_fwd (σ : Bd L) (v : Site L) (j : Fin 3) : fwd j ∈ pic σ v ↔ σ (v, j) = 1 := (mem_pic _ _ _).trans decide_eq_true_iff
theorem mem_bwd (σ : Bd L) (v : Site L) (j : Fin 3) : bwd j ∈ pic σ v ↔ σ (v - step j, j) = 0 := (mem_pic _ _ _).trans decide_eq_true_iff

theorem card_slots {R : Type*} [CommSemiring R] (A : Finset Slot) : ((#A : ℕ) : R) = (slots.map fun s => if s ∈ A then (1 : R) else 0).sum := by
  have h : (univ : Finset Slot) = slots.toFinset := by decide
  rw [← List.sum_toFinset _ nodup_slots, ← h, sum_ite_mem, univ_inter, card_eq_sum_ones]; push_cast; rfl

theorem even_iff (A : Finset Slot) : A ∈ evens ↔ ((#A : ℕ) : ZMod 2) = 0 := by
  rw [ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd]; simp [evens]

theorem pic_even (σ : Bd L) (v : Site L) : pic σ v ∈ evens := by
  rw [even_iff, card_slots]
  have key : ∀ a b c d e f : ZMod 2, (if a + b + c + (d + e + f) = 0 then (1 : ZMod 2) else 0) + ((if a = 1 then 1 else 0) + ((if b = 1 then 1 else 0)
    + ((if c = 1 then 1 else 0) + ((if d = 0 then 1 else 0) + ((if e = 0 then 1 else 0) + ((if f = 0 then 1 else 0) + 0)))))) = 0 := by decide
  simp only [slots, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mem_site, mem_fwd, mem_bwd, bdr, Fin.sum_univ_three]
  exact key _ _ _ _ _ _

/-- The bond `(v, j)`. -/
def bd (v : Site L) (j : Fin 3) : Bd L := Pi.single (v, j) 1
theorem bd_ap (v : Site L) (j : Fin 3) (u : Site L) (i : Fin 3) : bd v j (u, i) = if u = v ∧ i = j then 1 else 0 := by
  rw [bd, Pi.single_apply]; simp only [Prod.mk.injEq]

theorem bdr_add (σ τ : Bd L) (v : Site L) : bdr (σ + τ) v = bdr σ v + bdr τ v := by
  simp only [bdr, Pi.add_apply, sum_add_distrib]; ring
theorem bdr_zero (v : Site L) : bdr (0 : Bd L) v = 0 := by simp [bdr]
theorem bdr_bd (v : Site L) (j : Fin 3) (u : Site L) : bdr (bd v j) u = (if u = v then 1 else 0) + if u = v + step j then 1 else 0 := by
  rw [bdr]
  congr 1
  · rw [sum_eq_single_of_mem j (mem_univ j) fun i _ h => by rw [bd_ap, if_neg fun e => h e.2], bd_ap]; simp
  · rw [sum_eq_single_of_mem j (mem_univ j) fun i _ h => by rw [bd_ap, if_neg fun e => h e.2], bd_ap]; simp [sub_eq_iff_eq_add]

theorem bdr_sum {ι : Type*} (s : Finset ι) (F : ι → Bd L) (v : Site L) : bdr (∑ i ∈ s, F i) v = ∑ i ∈ s, bdr (F i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bdr_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, bdr_add, ih]
theorem bdr_smul (r : ZMod 2) (σ : Bd L) (v : Site L) : bdr (r • σ) v = r * bdr σ v := by
  simp only [bdr, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum]

/-- The slot `s` at `u` changes when the bond `(v, j)` is turned. -/
def Tg (v : Site L) (j : Fin 3) (u : Site L) (s : Slot) : Prop := (u = v ∧ (s = site ∨ s = fwd j)) ∨ (u = v + step j ∧ (s = site ∨ s = bwd j))
theorem Tg_fst (hL : 3 ≤ L) (v : Site L) (j : Fin 3) (s : Slot) : Tg v j v s ↔ (s = site ∨ s = fwd j) := by
  rw [Tg]; constructor
  · rintro (h | h)
    exacts [h.2, absurd h.1 (ne_step hL v j)]
  · exact fun h => Or.inl ⟨rfl, h⟩
theorem Tg_snd (hL : 3 ≤ L) (v : Site L) (j : Fin 3) (s : Slot) : Tg v j (v + step j) s ↔ (s = site ∨ s = bwd j) := by
  rw [Tg]; constructor
  · rintro (h | h)
    exacts [absurd h.1.symm (ne_step hL v j), h.2]
  · exact fun h => Or.inr ⟨rfl, h⟩
theorem Tg_no {v : Site L} {j : Fin 3} {u : Site L} (h1 : u ≠ v) (h2 : u ≠ v + step j) (s : Slot) : Tg v j u s ↔ False := by
  rw [Tg]; constructor
  · rintro (h | h)
    exacts [h1 h.1, h2 h.1]
  · exact False.elim
theorem two_toggles {m e a b : Prop} (h1 : ¬ (a ∧ b)) (h2 : e → ¬ a ∧ ¬ b) : ((m ↔ ¬ (e ∨ a)) ↔ ¬ (e ∨ b)) ↔ (m ↔ ¬ (a ∨ b)) := by
  by_cases m <;> by_cases e <;> by_cases a <;> by_cases b <;> simp_all

/-- Turning one bond, slot by slot. -/
theorem mem_turn (hL : 3 ≤ L) (σ : Bd L) (v : Site L) (j : Fin 3) (u : Site L) (s : Slot) :
    s ∈ pic (σ + bd v j) u ↔ (s ∈ pic σ u ↔ ¬ ((u = v ∧ (s = site ∨ s = fwd j)) ∨ (u = v + step j ∧ (s = site ∨ s = bwd j)))) := by
  have hv := ne_step hL v j
  cases s with
  | site =>
    rw [mem_site, mem_site, bdr_add, bdr_bd]
    by_cases h1 : u = v
    · subst h1; simp [hv, zm_add1, ← zm_ne]
    by_cases h2 : u = v + step j
    · simp [h1, h2, zm_add1, ← zm_ne, hv.symm]
    · simp [h1, h2]
  | fwd i =>
    rw [mem_fwd, mem_fwd, Pi.add_apply, bd_ap]
    by_cases h1 : u = v ∧ i = j
    · rw [if_pos h1]; simp [h1.1, h1.2, zm_add1', ← zm_ne1]
    · rw [if_neg h1, add_zero]
      have : ¬ (u = v ∧ (fwd i = site ∨ fwd i = fwd j) ∨ u = v + step j ∧ (fwd i = site ∨ fwd i = bwd j)) := by simpa using h1
      exact ⟨fun h => iff_of_true h this, fun h => h.mpr this⟩
  | bwd i =>
    rw [mem_bwd, mem_bwd, Pi.add_apply, bd_ap]
    by_cases h1 : u - step i = v ∧ i = j
    · rw [if_pos h1]
      obtain ⟨h2, rfl⟩ := h1
      have h3 : u = v + step i := sub_eq_iff_eq_add.mp h2
      simp [h3, zm_add1, ← zm_ne]
    · rw [if_neg h1, add_zero]
      have : ¬ (u = v ∧ (bwd i = site ∨ bwd i = fwd j) ∨ u = v + step j ∧ (bwd i = site ∨ bwd i = bwd j)) := by
        simp only [reduceCtorEq, or_self, and_false, bwd.injEq, false_or, not_and]
        rintro h3 rfl; exact h1 ⟨by rw [h3, add_sub_cancel_right], rfl⟩
      exact ⟨fun h => iff_of_true h this, fun h => h.mpr this⟩

theorem pic_turn (hL : 3 ≤ L) (σ : Bd L) (v : Site L) (j : Fin 3) : pic (σ + bd v j)
    = Function.update (Function.update (pic σ) (v + step j) (pic σ (v + step j) ∆ {site, bwd j})) v (pic σ v ∆ {site, fwd j}) := by
  have hv := ne_step hL v j
  funext u
  ext s
  rw [mem_turn hL]
  by_cases h1 : u = v
  · subst h1; rw [Function.update_self, toggle_mem]; simp [hv]
  rw [Function.update_of_ne h1]
  by_cases h2 : u = v + step j
  · subst h2; rw [Function.update_self, toggle_mem]; simp [h1]
  rw [Function.update_of_ne h2]; simp [h1, h2]

/-- The four bonds of a face. -/
def fc (v : Site L) (i j : Fin 3) : Bd L := bd v i + bd (v + step i) j + bd (v + step j) i + bd v j

theorem bdr_fc (v : Site L) (i j : Fin 3) (u : Site L) : bdr (fc v i j) u = 0 := by
  simp only [fc, bdr_add, bdr_bd, add_right_comm v (step j) (step i)]
  generalize (if u = v then (1 : ZMod 2) else 0) = a
  generalize (if u = v + step i then (1 : ZMod 2) else 0) = b
  generalize (if u = v + step j then (1 : ZMod 2) else 0) = d
  generalize (if u = v + step i + step j then (1 : ZMod 2) else 0) = e
  revert a b d e; decide

theorem pic_face (hL : 3 ≤ L) (σ : Bd L) (v : Site L) {i j : Fin 3} (h : i ≠ j) : pic (σ + fc v i j)
    = Function.update (Function.update (Function.update (Function.update (pic σ) (v + step j) (pic σ (v + step j) ∆ {fwd i, bwd j}))
      (v + step i + step j) (pic σ (v + step i + step j) ∆ {bwd i, bwd j})) (v + step i) (pic σ (v + step i) ∆ {bwd i, fwd j})) v (pic σ v ∆ {fwd i, fwd j}) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := corners hL h v
  funext u
  ext s
  have mt : ∀ (τ : Bd L) (v : Site L) (j : Fin 3), s ∈ pic (τ + bd v j) u ↔ (s ∈ pic τ u ↔ ¬ Tg v j u s) := fun τ v j => mem_turn hL τ v j u s
  rw [fc, ← add_assoc, ← add_assoc, ← add_assoc, mt, mt, mt, mt]
  have e5 : v + step i + step j = v + step j + step i := add_right_comm _ _ _
  have f1 : fwd i ≠ fwd j := fun e => h (fwd.inj e)
  have f3 : bwd i ≠ bwd j := fun e => h (bwd.inj e)
  by_cases a1 : u = v
  · subst a1
    rw [Function.update_self, toggle_mem, Tg_fst hL, Tg_no h1 h2, Tg_no h4 (by rw [← e5]; exact h2), Tg_fst hL, not_false_iff, iff_true, iff_true]
    exact two_toggles (fun x => f1 (x.1.symm.trans x.2)) fun x => by subst x; exact ⟨nofun, nofun⟩
  rw [Function.update_of_ne a1]
  by_cases a2 : u = v + step i
  · subst a2
    rw [Function.update_self, toggle_mem, Tg_snd hL, Tg_fst hL, Tg_no h5 (by rw [← e5]; exact h3), Tg_no h1.symm h5, not_false_iff, iff_true, iff_true]
    exact two_toggles (fun x => by have := x.1.symm.trans x.2; simp at this) fun x => by subst x; exact ⟨nofun, nofun⟩
  rw [Function.update_of_ne a2]
  by_cases a3 : u = v + step i + step j
  · subst a3
    have t3 : Tg (v + step j) i (v + step i + step j) s ↔ (s = site ∨ s = bwd i) := by rw [e5]; exact Tg_snd hL _ _ _
    rw [Function.update_self, toggle_mem, Tg_no h2.symm h3.symm, Tg_snd hL, t3, Tg_no h2.symm h6, not_false_iff, iff_true, iff_true, or_comm (a := s = bwd i)]
    exact two_toggles (fun x => f3 (x.2.symm.trans x.1)) fun x => by subst x; exact ⟨nofun, nofun⟩
  rw [Function.update_of_ne a3]
  by_cases a4 : u = v + step j
  · subst a4
    rw [Function.update_self, toggle_mem, Tg_no h4.symm h5.symm, Tg_no h5.symm h6.symm, Tg_fst hL, Tg_snd hL, not_false_iff, iff_true, iff_true]
    exact two_toggles (fun x => by have := x.1.symm.trans x.2; simp at this) fun x => by subst x; exact ⟨nofun, nofun⟩
  rw [Function.update_of_ne a4, Tg_no a1 a2, Tg_no a2 a3, Tg_no a4 (by rw [← e5]; exact a3), Tg_no a1 a4, not_false_iff, iff_true, iff_true, iff_true, iff_true]

theorem pic_inj : Function.Injective (pic : Bd L → Pic L) := fun σ τ h => by
  funext ⟨v, j⟩
  have h1 : σ (v, j) = 1 ↔ τ (v, j) = 1 := by rw [← mem_fwd, ← mem_fwd, h]
  rcases zm (σ (v, j)) with a | a <;> rcases zm (τ (v, j)) with b | b <;> simp_all

/-- An even picture with exactly one electron on every bond is one of these. -/
theorem pic_surj {b : Pic L} (hb : ∀ v, b v ∈ evens) (h : ∀ v j, fwd j ∈ b v ↔ bwd j ∉ b (v + step j)) : ∃ σ, pic σ = b := by
  set σ : Bd L := fun l => if fwd l.2 ∈ b l.1 then 1 else 0 with hσ
  have e1 : ∀ v j, (fwd j ∈ pic σ v ↔ fwd j ∈ b v) := fun v j => by rw [mem_fwd]; simp only [hσ]; split_ifs with h <;> simp [h]
  have e2 : ∀ v j, (bwd j ∈ pic σ v ↔ bwd j ∈ b v) := fun v j => by
    have := h (v - step j) j
    rw [sub_add_cancel] at this
    rw [mem_bwd]; simp only [hσ]; split_ifs with h3
    · simp [this.mp h3]
    · simp [not_not.mp (fun h4 => h3 (this.mpr h4))]
  refine ⟨σ, funext fun v => ?_⟩
  have p1 := (even_iff _).mp (pic_even σ v)
  have p2 := (even_iff _).mp (hb v)
  rw [card_slots] at p1 p2
  simp only [slots, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e1, e2] at p1 p2
  have e3 : site ∈ pic σ v ↔ site ∈ b v := by
    have h3 := p1.trans p2.symm
    rw [add_left_inj] at h3
    by_cases a1 : site ∈ pic σ v <;> by_cases a2 : site ∈ b v <;> simp_all
  ext s
  cases s with
  | site => exact e3
  | fwd j => exact e1 v j
  | bwd j => exact e2 v j

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {c : Orb L × Bool → H →L[ℂ] H} {vac : H}

section
variable (he : Electrons c vac) (hL : 3 ≤ L)
include he hL

/-- **The exact map**: a hop moves a hole and turns a bond, with the coefficient `+1`. -/
theorem hop_pic (σ : Bd L) (v : Site L) (j : Fin 3) :
    hop c v j * PX c (pic σ) = if bdr σ v = 1 ∧ bdr σ (v + step j) = 0 then PX c (pic (σ + bd v j)) else 0 := by
  rw [hop, two_PX he (pic_even σ) (ne_step hL v j) (fun A B => site ∉ A ∧ site ∈ B ∧ (fwd j ∈ A ↔ bwd j ∉ B)) (fun A => A ∆ {site, fwd j})
    (fun B => B ∆ {site, bwd j}) fun B hB => toggle_even B hB _ _ (by simp), pic_turn hL]
  refine if_congr ?_ rfl rfl
  rw [mem_site, mem_site, mem_fwd, mem_bwd, add_sub_cancel_right, zm_not, zm_not]; simp

theorem pairOut_pic (σ : Bd L) (v : Site L) (j : Fin 3) :
    pairOut c v j * PX c (pic σ) = if bdr σ v = 0 ∧ bdr σ (v + step j) = 0 then PX c (pic (σ + bd v j)) else 0 := by
  rw [pairOut, two_PX he (pic_even σ) (ne_step hL v j) (fun A B => site ∈ A ∧ site ∈ B ∧ (fwd j ∈ A ↔ bwd j ∉ B)) (fun A => A ∆ {site, fwd j})
    (fun B => B ∆ {site, bwd j}) fun B hB => toggle_even B hB _ _ (by simp), pic_turn hL]
  refine if_congr ?_ rfl rfl
  rw [mem_site, mem_site, mem_fwd, mem_bwd, add_sub_cancel_right, zm_not]; simp

omit he in
theorem closed_pic (σ : Bd L) (v : Site L) (i j : Fin 3) :
    Closed i j (pic σ v) (pic σ (v + step i)) (pic σ (v + step i + step j)) (pic σ (v + step j)) := by
  have h : ∀ (u : Site L) (k : Fin 3), fwd k ∈ pic σ u ↔ bwd k ∉ pic σ (u + step k) := fun u k => by
    rw [mem_fwd, mem_bwd, add_sub_cancel_right, zm_not]
  refine ⟨h _ _, h _ _, ?_, h _ _⟩
  rw [add_right_comm]; exact h _ _

theorem faceTurn_pic (σ : Bd L) (v : Site L) {i j : Fin 3} (h : i ≠ j) : faceTurn c v i j * PX c (pic σ) = PX c (pic (σ + fc v i j)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := corners hL h v
  rw [faceTurn, four_PX he (pic_even σ) h1 h2 h3 h4 h5 h6 (Closed i j) (fun A => A ∆ {fwd i, fwd j}) (fun A => A ∆ {bwd i, fwd j})
    (fun A => A ∆ {bwd i, bwd j}) (fun A => A ∆ {fwd i, bwd j}) (fun B hB => toggle_even B hB _ _ (by simp))
    (fun B hB => toggle_even B hB _ _ (by simpa using h)) (fun B hB => toggle_even B hB _ _ (by simp)), if_pos (closed_pic hL σ v i j), pic_face hL σ v h]

theorem faceOne_pic (σ : Bd L) (v : Site L) {i j : Fin 3} (h : i ≠ j) : faceOne c v i j * PX c (pic σ) = PX c (pic σ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := corners hL h v
  rw [faceOne, four_PX he (pic_even σ) h1 h2 h3 h4 h5 h6 (Closed i j) (fun A => A) (fun A => A) (fun A => A) (fun A => A) (fun _ h => h) (fun _ h => h)
    (fun _ h => h), if_pos (closed_pic hL σ v i j)]
  simp only [Function.update_eq_self]

theorem bond_pic (σ : Bd L) (v : Site L) (j : Fin 3) : bond c v j * PX c (pic σ) = PX c (pic σ) := by
  rw [bond, add_mul, num_PX he (pic_even σ), num_PX he (pic_even σ)]
  simp only [mem_fwd, mem_bwd, add_sub_cancel_right]
  rcases zm (σ (v, j)) with h | h <;> simp [h]
end

end Doped
