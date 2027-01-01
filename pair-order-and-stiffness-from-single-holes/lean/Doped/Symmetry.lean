import Doped.Collapse

/-!
# Symmetries of the Hamiltonian

Every term commutes with the three components of the total spin (`ham_spin`); `hop`, `good`, `faceOne`, `faceTurn` conserve the number of electrons and
`pairOut` lowers it by two. `ham` is self-adjoint. `G_p` is a projection, `G_p = B_p²`, and its range is given by `faceOne_range`.
The terms on `v` and `v + step j` commute with every `c`, `c⁺` at other sites (`hop_local`).
-/

open Finset
open scoped ComplexConjugate InnerProductSpace symmDiff
open PairOrder (Electrons occ hole)

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 4000

namespace Doped
open Slot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {L : ℕ} [NeZero L] (c : Orb L × Bool → H →L[ℂ] H) {vac : H}

/-- `S⁺` for `s = true`, `S⁻` for `s = false`. -/
noncomputable def flip (s : Bool) : H →L[ℂ] H := ∑ a : Orb L, star (c (a, s)) * c (a, !s)
/-- The three components of the total spin. -/
noncomputable def spinX : H →L[ℂ] H := (1 / 2 : ℂ) • (flip c true + flip c false)
noncomputable def spinY : H →L[ℂ] H := (1 / (2 * Complex.I) : ℂ) • (flip c true - flip c false)
noncomputable def spinZ : H →L[ℂ] H := (1 / 2 : ℂ) • ∑ a : Orb L, (occ c (a, true) - occ c (a, false))

variable {c}

/-- `Z` commutes with the total spin. -/
structure Sp (c : Orb L × Bool → H →L[ℂ] H) (Z : H →L[ℂ] H) : Prop where
  f : ∀ s, Commute (flip c s) Z
  z : Commute (spinZ c) Z

theorem star_flip (s : Bool) : star (flip c s) = flip c (!s) := by
  rw [flip, flip, star_sum]; exact sum_congr rfl fun a _ => by rw [star_mul, star_star, Bool.not_not]
theorem star_spinZ : star (spinZ c) = spinZ c := by
  rw [spinZ, star_smul, star_sum]
  congr 1
  · norm_num
  · exact sum_congr rfl fun a _ => by rw [star_sub, Electrons.star_occ, Electrons.star_occ]

namespace Sp
variable {Z Z' : H →L[ℂ] H}
theorem x (h : Sp c Z) : Commute (spinX c) Z := ((h.f true).add_left (h.f false)).smul_left _
theorem y (h : Sp c Z) : Commute (spinY c) Z := ((h.f true).sub_left (h.f false)).smul_left _
theorem one : Sp c 1 := ⟨fun _ => Commute.one_right _, Commute.one_right _⟩
theorem zero : Sp c 0 := ⟨fun _ => Commute.zero_right _, Commute.zero_right _⟩
theorem mul (h : Sp c Z) (k : Sp c Z') : Sp c (Z * Z') := ⟨fun s => (h.f s).mul_right (k.f s), h.z.mul_right k.z⟩
theorem add (h : Sp c Z) (k : Sp c Z') : Sp c (Z + Z') := ⟨fun s => (h.f s).add_right (k.f s), h.z.add_right k.z⟩
theorem sub (h : Sp c Z) (k : Sp c Z') : Sp c (Z - Z') := ⟨fun s => (h.f s).sub_right (k.f s), h.z.sub_right k.z⟩
theorem smul (r : ℂ) (h : Sp c Z) : Sp c (r • Z) := ⟨fun s => (h.f s).smul_right r, h.z.smul_right r⟩
theorem pow (h : Sp c Z) (n : ℕ) : Sp c (Z ^ n) := ⟨fun s => (h.f s).pow_right n, h.z.pow_right n⟩
theorem star (h : Sp c Z) : Sp c (star Z) :=
  ⟨fun s => commute_star (by rw [star_flip]; exact h.f _), commute_star (by rw [star_spinZ]; exact h.z)⟩
theorem sum {ι : Type*} (s : Finset ι) {F : ι → H →L[ℂ] H} (h : ∀ i ∈ s, Sp c (F i)) : Sp c (∑ i ∈ s, F i) :=
  ⟨fun s' => Commute.sum_right _ _ _ fun i hi => (h i hi).f s', Commute.sum_right _ _ _ fun i hi => (h i hi).z⟩
theorem ite {p : Prop} [Decidable p] (h : Sp c Z) : Sp c (if p then Z else 0) := by split_ifs; exacts [h, zero]
theorem prod {ι : Type*} (l : List ι) {F : ι → H →L[ℂ] H} (h : ∀ i ∈ l, Sp c (F i)) : Sp c (l.map F).prod := by
  induction l with
  | nil => exact one
  | cons a l ih => rw [List.map_cons, List.prod_cons]; exact (h a List.mem_cons_self).mul (ih fun i hi => h i (List.mem_cons_of_mem _ hi))
end Sp

section
variable (he : Electrons c vac)
include he

theorem on_flip (a : Orb L) (s : Bool) : On c {a} (star (c (a, s)) * c (a, !s)) := by
  refine ⟨fun k hk => ?_, fun W hW => ((hW (a, s) rfl).2).mul_right (hW (a, !s) rfl).1⟩
  have h1 : ∀ σ, (a, σ) ≠ k := fun σ h => hk (by rw [← h]; rfl)
  constructor
  · change star (c (a, s)) * c (a, !s) * c k = c k * (star (c (a, s)) * c (a, !s))
    rw [mul_assoc, he.cc (a, !s) k, mul_neg, ← mul_assoc, he.sc (h1 s), neg_mul, neg_neg, mul_assoc]
  · change star (c (a, s)) * c (a, !s) * star (c k) = star (c k) * (star (c (a, s)) * c (a, !s))
    rw [mul_assoc, he.cs (h1 _), mul_neg, ← mul_assoc, he.ss (a, s) k, neg_mul, neg_neg, mul_assoc]

/-- A sum over orbitals of which only one does not commute with `Z`. -/
theorem sum_commute {F : Orb L → H →L[ℂ] H} (hF : ∀ a, On c {a} (F a)) {a : Orb L} {Z : H →L[ℂ] H} (hZ : On c {a} Z) (h : Commute (F a) Z) :
    Commute (∑ b, F b) Z := Commute.sum_left _ _ _ fun b _ => by
  by_cases e : b = a
  · rw [e]; exact h
  · exact (hF b).comm hZ (by simpa using e)

theorem sp_hole (a : Orb L) : Sp c (hole c a) := by
  have h1 : ∀ s, hole c a * star (c (a, s)) = 0 := fun s => by
    have := congrArg star (c_hole he a s); rwa [star_mul, he.star_hole, star_zero] at this
  constructor
  · intro s
    refine sum_commute he (fun b => on_flip he b s) (on_hole he rfl) ?_
    change _ = _
    rw [mul_assoc, c_hole he, mul_zero, ← mul_assoc, h1, zero_mul]
  · refine (sum_commute he (F := fun b => occ c (b, true) - occ c (b, false)) (fun b => (on_occ he (T := {b}) (i := (b, true)) rfl).sub (on_occ he (T := {b}) (i := (b, false)) rfl)) (on_hole he rfl) ?_).smul_left _
    have h2 : ∀ s, Commute (occ c (a, s)) (hole c a) := fun s => by
      change _ = _
      rw [occ, mul_assoc, c_hole he, mul_zero, ← mul_assoc, h1, zero_mul]
    exact (h2 true).sub_left (h2 false)

theorem sp_num (a : Orb L) : Sp c (num c a) := by
  constructor
  · intro s
    refine sum_commute he (fun b => on_flip he b s) (on_num he rfl) ?_
    have e : num c a = occ c (a, s) + occ c (a, !s) := by cases s <;> simp [num, add_comm]
    have c1 : Commute (occ c (a, s)) (c (a, !s)) := he.occ_comm_c (by simp)
    have c2 : Commute (occ c (a, !s)) (star (c (a, s))) := he.occ_comm_s (by simp)
    have c3 : c (a, !s) * occ c (a, !s) = c (a, !s) := by
      rw [occ, ← mul_assoc, he.cs_self, sub_mul, one_mul, he.occ_mul_self_c, sub_zero]
    change _ = _
    rw [e, mul_add, add_mul, mul_assoc, ← c1.eq, ← mul_assoc, he.star_mul_occ, zero_mul, zero_add, mul_assoc, c3, ← mul_assoc, he.occ_mul_star,
      ← mul_assoc, c2.eq, mul_assoc (star _), he.occ_mul_self_c, mul_zero, add_zero]
  · refine (sum_commute he (F := fun b => occ c (b, true) - occ c (b, false)) (fun b => (on_occ he (T := {b}) (i := (b, true)) rfl).sub (on_occ he (T := {b}) (i := (b, false)) rfl)) (on_num he rfl) ?_).smul_left _
    exact ((occ_comm' he _ _).add_right (occ_comm' he _ _)).sub_left ((occ_comm' he _ _).add_right (occ_comm' he _ _))

theorem flip_same (x : Orb L) (s : Bool) : flip c s * star (c (x, s)) = star (c (x, s)) * flip c s := by
  rw [flip, sum_mul, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have h2 : (a, !s) ≠ (x, s) := fun h => by simpa using congrArg Prod.snd h
  rw [mul_assoc, he.cs h2, mul_neg, ← mul_assoc, he.ss (a, s) (x, s), neg_mul, neg_neg, mul_assoc]

theorem flip_other (x : Orb L) (s : Bool) : flip c s * star (c (x, !s)) = star (c (x, !s)) * flip c s + star (c (x, s)) := by
  have e : ∀ a : Orb L, star (c (a, s)) * c (a, !s) * star (c (x, !s)) = star (c (x, !s)) * (star (c (a, s)) * c (a, !s)) + if a = x then star (c (x, s)) else 0 := fun a => by
    have h := he.mixed (a, !s) (x, !s)
    have h1 : c (a, !s) * star (c (x, !s)) = (if a = x then 1 else 0) - star (c (x, !s)) * c (a, !s) := by
      rw [eq_sub_iff_add_eq, h]; simp
    rw [mul_assoc, h1, mul_sub, ← mul_assoc, he.ss (a, s) (x, !s), neg_mul, sub_neg_eq_add, mul_assoc, add_comm]
    congr 1
    split_ifs with h2
    · rw [h2, mul_one]
    · rw [mul_zero]
  rw [flip, sum_mul, sum_congr rfl fun a _ => e a, sum_add_distrib, ← mul_sum, sum_ite_eq' univ x, if_pos (mem_univ _)]

theorem spinZ_star (x : Orb L) (s : Bool) : spinZ c * star (c (x, s)) = star (c (x, s)) * spinZ c + (if s then (1 / 2 : ℂ) else -(1 / 2)) • star (c (x, s)) := by
  have e : ∀ a : Orb L, (occ c (a, true) - occ c (a, false)) * star (c (x, s)) = star (c (x, s)) * (occ c (a, true) - occ c (a, false))
      + if a = x then (if s then star (c (x, s)) else -star (c (x, s))) else 0 := fun a => by
    by_cases h : a = x
    · subst h
      have h1 : Commute (occ c (a, !s)) (star (c (a, s))) := he.occ_comm_s (by simp)
      have h2 := he.occ_mul_star (a, s)
      have h3 := he.star_mul_occ (a, s)
      cases s
      · simp only [Bool.not_false] at h1
        rw [sub_mul, mul_sub, h1.eq, h2, h3]; simp [sub_eq_add_neg]
      · simp only [Bool.not_true] at h1
        rw [sub_mul, mul_sub, h1.eq, h2, h3]; simp [sub_eq_add_neg, add_comm]
    · have h1 : ∀ σ, Commute (occ c (a, σ)) (star (c (x, s))) := fun σ => he.occ_comm_s fun e => h (congrArg Prod.fst e)
      rw [if_neg h, add_zero, sub_mul, mul_sub, (h1 _).eq, (h1 _).eq]
  rw [spinZ, smul_mul_assoc, sum_mul, sum_congr rfl fun a _ => e a, sum_add_distrib, ← mul_sum, sum_ite_eq' univ x, if_pos (mem_univ _), smul_add, mul_smul_comm]
  congr 1
  cases s <;> simp

theorem sp_singlet (a b : Orb L) : Sp c (singlet c a b) := by
  constructor
  · intro s
    refine Commute.smul_right ?_ _
    change _ = _
    have f1 := flip_same he (c := c) a s
    have f2 := flip_same he (c := c) b s
    have g1 := flip_other he (c := c) a s
    have g2 := flip_other he (c := c) b s
    cases s <;> simp only [Bool.not_true, Bool.not_false] at f1 f2 g1 g2
    · rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, g1, f1, add_mul, mul_assoc, f2, mul_assoc, g2, mul_add, mul_assoc, mul_assoc]; abel
    · rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, g1, f1, add_mul, mul_assoc, g2, mul_assoc, f2, mul_add, mul_assoc, mul_assoc]; abel
  · refine Commute.smul_right ?_ _
    change _ = _
    have z1 := spinZ_star he (c := c)
    have e : ∀ s, spinZ c * (star (c (a, s)) * star (c (b, !s))) = star (c (a, s)) * star (c (b, !s)) * spinZ c := fun s => by
      rw [← mul_assoc, z1 a s, add_mul, mul_assoc, z1 b (!s), mul_add, mul_assoc]
      cases s <;> simp only [Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false, neg_smul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc] <;> abel
    have e1 := e true
    have e2 := e false
    simp only [Bool.not_true, Bool.not_false] at e1 e2
    rw [mul_sub, sub_mul, e1, e2]

theorem sp_fill (v : Site L) : ∀ l : List Slot, Sp c (fill c v l)
  | [] => by rw [fill]; exact Sp.one
             simp
  | [s] => by rw [fill]; exact Sp.one
              simp
  | s :: s' :: l => by rw [fill]; exact (sp_singlet he _ _).mul (sp_fill v l)

theorem sp_swap (v : Site L) (A' A : Finset Slot) : Sp c (swap c v A' A) := ((sp_fill he v _).mul (Sp.prod _ fun _ _ => sp_hole he _)).mul (sp_fill he v _).star
theorem sp_good (v : Site L) : Sp c (good c v) := Sp.sum _ fun _ _ => sp_swap he v _ _
theorem sp_hop (v : Site L) (j : Fin 3) : Sp c (hop c v j) := Sp.sum _ fun _ _ => Sp.sum _ fun _ _ => ((sp_swap he _ _ _).mul (sp_swap he _ _ _)).ite
theorem sp_pairOut (v : Site L) (j : Fin 3) : Sp c (pairOut c v j) := Sp.sum _ fun _ _ => Sp.sum _ fun _ _ => ((sp_swap he _ _ _).mul (sp_swap he _ _ _)).ite
theorem sp_faceOne (v : Site L) (i j : Fin 3) : Sp c (faceOne c v i j) := Sp.sum _ fun _ _ => Sp.sum _ fun _ _ => Sp.sum _ fun _ _ => Sp.sum _ fun _ _ =>
  ((((sp_swap he _ _ _).mul (sp_swap he _ _ _)).mul (sp_swap he _ _ _)).mul (sp_swap he _ _ _)).ite
theorem sp_faceTurn (v : Site L) (i j : Fin 3) : Sp c (faceTurn c v i j) := Sp.sum _ fun _ _ => Sp.sum _ fun _ _ => Sp.sum _ fun _ _ => Sp.sum _ fun _ _ =>
  ((((sp_swap he _ _ _).mul (sp_swap he _ _ _)).mul (sp_swap he _ _ _)).mul (sp_swap he _ _ _)).ite

/-- **The Hamiltonian commutes with the three components of the total spin.** -/
theorem ham_spin (J U K t : ℝ) : Commute (spinX c) (ham c J U K t) ∧ Commute (spinY c) (ham c J U K t) ∧ Commute (spinZ c) (ham c J U K t) := by
  have h : Sp c (ham c J U K t) := by
    refine (((Sp.smul _ (Sp.sum _ fun v _ => Sp.one.sub (sp_good he v))).add (Sp.smul _ (Sp.sum _ fun v _ => Sp.sum _ fun j _ =>
      (((sp_num he _).add (sp_num he _)).sub Sp.one).pow 2))).add (Sp.smul _ (Sp.sum _ fun v _ => Sp.sum _ fun i _ => Sp.sum _ fun j _ =>
      ((sp_faceOne he v i j).sub (sp_faceTurn he v i j)).ite))).sub (Sp.smul _ (Sp.sum _ fun v _ => Sp.sum _ fun j _ => (sp_hop he v j).add (sp_hop he v j).star))
  exact ⟨h.x, h.y, h.z⟩

/-! ### The number of electrons -/

/-- `Z` raises the number of electrons by `k`. -/
def Shift (c : Orb L × Bool → H →L[ℂ] H) (k : ℤ) (Z : H →L[ℂ] H) : Prop := total c * Z = Z * total c + (k : ℂ) • Z

omit he in
theorem Shift.mul {k l : ℤ} {Z W : H →L[ℂ] H} (h : Shift c k Z) (g : Shift c l W) : Shift c (k + l) (Z * W) := by
  rw [Shift] at *
  rw [← mul_assoc, h, add_mul, mul_assoc, g, mul_add, mul_assoc, mul_smul_comm, smul_mul_assoc]; push_cast; rw [add_smul]; abel
omit he in
theorem star_total : star (total c) = total c := by rw [total, star_sum]; exact sum_congr rfl fun a _ => star_num a
omit he in
theorem Shift.star {k : ℤ} {Z : H →L[ℂ] H} (h : Shift c k Z) : Shift c (-k) (star Z) := by
  rw [Shift] at *
  have := congrArg Star.star h
  rw [star_add, star_mul, star_mul, star_smul, star_total] at this
  rw [this]; push_cast; rw [neg_smul, add_assoc]
  have e : (Star.star (k : ℂ)) = (k : ℂ) := by simp
  rw [e, add_neg_cancel, add_zero]
omit he in
theorem Shift.sum {ι : Type*} (s : Finset ι) {k : ℤ} {F : ι → H →L[ℂ] H} (h : ∀ i ∈ s, Shift c k (F i)) : Shift c k (∑ i ∈ s, F i) := by
  rw [Shift, mul_sum, sum_mul, smul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i hi => h i hi
omit he in
theorem Shift.zero (k : ℤ) : Shift c k 0 := by rw [Shift]; simp

theorem shift_X (v : Site L) {A : Finset Slot} (hA : A ∈ evens) : Shift c #A (X c v A) := by
  have e : ∀ a : Orb L, num c a * X c v A = X c v A * num c a + (if a.1 = v ∧ a.2 ∈ A then X c v A else 0) := fun a => by
    by_cases h : a.1 = v
    · have h1 : a = (v, a.2) := Prod.ext h rfl
      have h2 : X c v A * num c (v, a.2) = 0 := by
        have h3 : vacant c v * num c (v, a.2) = 0 := by
          have h4 : num c (v, a.2) * vacant c v = 0 := by
            rw [num, occ, occ, add_mul, mul_assoc, mul_assoc, c_vacant he, c_vacant he]; simp
          have := congrArg Star.star h4; rwa [star_mul, star_num, star_vacant he, star_zero] at this
        rw [X, mul_assoc, h3, mul_zero]
      rw [h1, num_X he v hA, h2, zero_add]; simp
    · rw [if_neg fun h2 => h h2.1, add_zero]
      exact ((on_num he (T := at' a.1) rfl).comm (on_X he v A) (at_disj h)).eq
  rw [Shift, total, sum_mul, mul_sum, sum_congr rfl fun a _ => e a, sum_add_distrib]
  congr 1
  rw [Fintype.sum_prod_type, sum_eq_single_of_mem v (mem_univ v)]
  · simp only [true_and]; rw [sum_ite_mem, univ_inter, sum_const, ← Nat.cast_smul_eq_nsmul ℂ]; push_cast; rfl
  · intro w _ hw; exact sum_eq_zero fun s _ => if_neg fun h => hw h.1

theorem shift_swap (v : Site L) {A' A : Finset Slot} (hA' : A' ∈ evens) (hA : A ∈ evens) : Shift c ((#A' : ℤ) - #A) (swap c v A' A) := by
  rw [swap_eq he, sub_eq_add_neg]; exact (shift_X he v hA').mul (shift_X he v hA).star

theorem hop_number (v : Site L) (j : Fin 3) : Commute (total c) (hop c v j) := by
  have h : Shift c 0 (hop c v j) := Shift.sum _ fun A hA => Shift.sum _ fun B hB => by
    split_ifs with h
    · have := (shift_swap he v (toggle_even A hA site (fwd j) (by simp)) hA).mul (shift_swap he (v + step j) (toggle_even B hB site (bwd j) (by simp)) hB)
      convert this using 1
      rw [card_toggle _ _ _ (by simp), card_toggle _ _ _ (by simp), if_neg h.1, if_pos h.2.1]
      by_cases h1 : fwd j ∈ A
      · rw [if_pos h1, if_neg (h.2.2.mp h1)]; ring
      · rw [if_neg h1, if_pos (not_not.mp fun h2 => h1 (h.2.2.mpr h2))]; ring
    · exact Shift.zero _
  rw [Shift, Int.cast_zero, zero_smul, add_zero] at h; exact h

/-- `pairOut` removes two electrons. -/
theorem pairOut_number (v : Site L) (j : Fin 3) : total c * pairOut c v j = pairOut c v j * total c - (2 : ℂ) • pairOut c v j := by
  have h : Shift c (-2) (pairOut c v j) := Shift.sum _ fun A hA => Shift.sum _ fun B hB => by
    split_ifs with h
    · have := (shift_swap he v (toggle_even A hA site (fwd j) (by simp)) hA).mul (shift_swap he (v + step j) (toggle_even B hB site (bwd j) (by simp)) hB)
      convert this using 1
      rw [card_toggle _ _ _ (by simp), card_toggle _ _ _ (by simp), if_pos h.1, if_pos h.2.1]
      by_cases h1 : fwd j ∈ A
      · rw [if_pos h1, if_neg (h.2.2.mp h1)]; ring
      · rw [if_neg h1, if_pos (not_not.mp fun h2 => h1 (h.2.2.mpr h2))]; ring
    · exact Shift.zero _
  rw [Shift] at h; rw [h]; push_cast; rw [neg_smul, sub_eq_add_neg]

theorem good_number (v : Site L) : Commute (total c) (good c v) := by
  rw [good_col he]; exact (total_comm_col he v 1).add_right (total_comm_col he v 2)

theorem faceTurn_number (v : Site L) {i j : Fin 3} (hij : i ≠ j) : Commute (total c) (faceTurn c v i j) := by
  have h : Shift c 0 (faceTurn c v i j) := Shift.sum _ fun A hA => Shift.sum _ fun B hB => Shift.sum _ fun C hC => Shift.sum _ fun D hD => by
    split_ifs with h
    · have f1 : fwd i ≠ fwd j := by simpa using hij
      have f2 : bwd i ≠ fwd j := by simp
      have f3 : bwd i ≠ bwd j := by simpa using hij
      have f4 : fwd i ≠ bwd j := by simp
      have := (((shift_swap he v (toggle_even A hA _ _ f1) hA).mul (shift_swap he (v + step i) (toggle_even B hB _ _ f2) hB)).mul
        (shift_swap he (v + step i + step j) (toggle_even C hC _ _ f3) hC)).mul (shift_swap he (v + step j) (toggle_even D hD _ _ f4) hD)
      convert this using 1
      rw [card_toggle _ _ _ f1, card_toggle _ _ _ f2, card_toggle _ _ _ f3, card_toggle _ _ _ f4]
      obtain ⟨h1, h2, h3, h4⟩ := h
      by_cases a1 : bwd i ∈ B <;> by_cases a2 : bwd j ∈ C <;> by_cases a3 : bwd i ∈ C <;> by_cases a4 : bwd j ∈ D <;> simp_all
    · exact Shift.zero _
  rw [Shift, Int.cast_zero, zero_smul, add_zero] at h; exact h

/-! ### The faces -/

variable (hL : 3 ≤ L)
include hL

omit he hL in
theorem mv_inv {ι : Type*} [DecidableEq ι] {T : Set (Orb L)} {I S : Finset ι} {Y : ι → H →L[ℂ] H} {P : H →L[ℂ] H} (F : Frame c T I Y P) (hS : S ⊆ I) (m : ι → ι)
    (hm : ∀ q ∈ S, m q ∈ S) (inv : ∀ q ∈ S, m (m q) = q) : mv S Y m * mv S Y m = mv S Y id ∧ star (mv S Y m) = mv S Y m ∧ star (mv S Y id) = mv S Y id
      ∧ mv S Y id * mv S Y id = mv S Y id := by
  refine ⟨?_, ?_, Frame.star_mv_id _ _, ?_⟩
  · rw [F.mv_mv hS hS _ _ fun q hq => hS (hm q hq), filter_true_of_mem hm, mv, mv]
    exact sum_congr rfl fun q hq => by rw [inv q hq]; rfl
  · rw [Frame.star_mv, mv]
    exact sum_nbij' m m hm hm inv inv fun q hq => by rw [inv q hq]
  · rw [F.mv_mv hS hS id id fun q hq => hS hq, filter_true_of_mem (p := fun i => id i ∈ S) fun q hq => hq]; rfl

/-- `G_p = B_p²`, and both are self-adjoint; `G_p` is a projection. -/
theorem faceTurn_sq (v : Site L) {i j : Fin 3} (h : i ≠ j) : faceTurn c v i j * faceTurn c v i j = faceOne c v i j ∧ star (faceTurn c v i j) = faceTurn c v i j
    ∧ star (faceOne c v i j) = faceOne c v i j ∧ faceOne c v i j * faceOne c v i j = faceOne c v i j := by
  obtain ⟨Y, ⟨P, F⟩, h1, h2⟩ := face_eq hL he v h
  have sub : Face i j ⊆ ((evens ×ˢ evens) ×ˢ evens) ×ˢ evens := filter_subset _ _
  have m1 : ∀ q ∈ Face i j, turnFace i j q ∈ Face i j := @turnFace_mem i j h
  have m2 : ∀ q ∈ Face i j, turnFace i j (turnFace i j q) = q := inv_on (turnFace_turnFace i j)
  rw [h1, h2]
  generalize turnFace i j = m at m1 m2 ⊢
  generalize Face i j = S at m1 m2 sub ⊢
  exact mv_inv F sub m m1 m2

/-- **The Hamiltonian is self-adjoint.** -/
theorem ham_star (J U K t : ℝ) : star (ham c J U K t) = ham c J U K t := by
  have g : ∀ v, star (good c v) = good c v := fun v => by rw [good_eq he, Frame.star_mv_id]
  have f : ∀ v i j, star (if i < j then faceOne c v i j - faceTurn c v i j else 0) = if i < j then faceOne c v i j - faceTurn c v i j else 0 := fun v i j => by
    split_ifs with h
    · obtain ⟨-, h1, h2, -⟩ := faceTurn_sq he hL v h.ne; rw [star_sub, h1, h2]
    · exact star_zero _
  simp only [ham, star_sub, star_add, star_smul, star_sum, star_pow, star_one, g, star_bond, f, star_star, Complex.star_def, Complex.conj_ofReal, add_comm (star (hop c _ _))]
end

/-- The terms are even and local: `hop c v j` commutes with every `c`, `c⁺` at other sites. -/
theorem hop_local (he : Electrons c vac) (v : Site L) (j : Fin 3) (a : Orb L) (s : Bool) (h1 : a.1 ≠ v) (h2 : a.1 ≠ v + step j) :
    Commute (hop c v j) (c (a, s)) ∧ Commute (hop c v j) (star (c (a, s))) :=
  (on_hop he v j).free (a, s) fun h => h.elim h1 h2

end Doped
