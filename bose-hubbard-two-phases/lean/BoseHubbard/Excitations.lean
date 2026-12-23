/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# The insulator, part 1: the algebra of local excitations

The reference state has one particle at every site. A configuration is a function `m : Λ → ℕ` (the occupation numbers); its excited sites are those with
`m z ≠ 1` (`sp m`). A state is described by its amplitudes, a function of the configurations. Two such functions are multiplied by the rule
`(f * g)(m) = ∑_B f(m off B) g(m on B)`,
where `B` runs over the subsets of the excited sites of `m`, "`m` off `B`" (`er B m`) is `m` with the sites of `B` reset to one particle, and "`m` on `B`"
(`rs B m`) is `m` with all other sites reset. The product puts excitations on disjoint sets side by side.

Proved here: this is a commutative ring whose unit is the reference state (`cv_assoc`, `cv_comm`, `cv_dl`); the diagonal energy is a derivation (`dg_mul`); a hop
between `x` and `y` commutes with every factor that does not touch `x` and `y` (`T_mul`); a function that vanishes at the reference state is nilpotent (`nil`), so
its exponential is a finite sum; and `e^{-v} T e^v` is a polynomial in the part of `v` that touches `x` or `y` (`T_conj`, `cj`).
-/

namespace BoseHubbard.Mott
open Finset

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {R : Type*}

/-- The excited sites. -/
def sp (m : Λ → ℕ) : Finset Λ := univ.filter fun z => m z ≠ 1
/-- `m` on `B`, `1` elsewhere. -/
def rs (B : Finset Λ) (m : Λ → ℕ) : Λ → ℕ := fun z => if z ∈ B then m z else 1
/-- `1` on `B`, `m` elsewhere. -/
def er (B : Finset Λ) (m : Λ → ℕ) : Λ → ℕ := fun z => if z ∈ B then 1 else m z

theorem mem_sp {m : Λ → ℕ} {z : Λ} : z ∈ sp m ↔ m z ≠ 1 := by simp [sp]
theorem sp_er (B : Finset Λ) (m : Λ → ℕ) : sp (er B m) = sp m \ B := by
  ext z; simp only [mem_sdiff, mem_sp, er]; split_ifs with h <;> simp [h]
theorem sp_rs (B : Finset Λ) (m : Λ → ℕ) : sp (rs B m) = sp m ∩ B := by
  ext z; simp only [mem_inter, mem_sp, rs]; split_ifs with h <;> simp [h]
theorem er_compl (B : Finset Λ) (m : Λ → ℕ) : er (sp m \ B) m = rs B m := by
  funext z; by_cases h : z ∈ B <;> by_cases h' : m z = 1 <;> simp [er, rs, mem_sp, h, h']
theorem rs_compl (B : Finset Λ) (m : Λ → ℕ) : rs (sp m \ B) m = er B m := by
  funext z; by_cases h : z ∈ B <;> by_cases h' : m z = 1 <;> simp [er, rs, mem_sp, h, h']
theorem sp_eq_empty {m : Λ → ℕ} : sp m = ∅ ↔ m = 1 := by
  rw [Finset.ext_iff, funext_iff]; simp [mem_sp]

/-- The product. -/
def cv [CommSemiring R] (f g : (Λ → ℕ) → R) : (Λ → ℕ) → R := fun m => ∑ B ∈ (sp m).powerset, f (er B m) * g (rs B m)
/-- The unit: the function that is `1` at the state with one particle at every site. -/
def dl [CommSemiring R] : (Λ → ℕ) → R := fun m => if m = 1 then 1 else 0

section Semiring
variable [CommSemiring R]

theorem cv_comm (f g : (Λ → ℕ) → R) : cv f g = cv g f := by
  funext m
  refine sum_nbij' (fun B => sp m \ B) (fun B => sp m \ B) (fun B _ => mem_powerset.mpr sdiff_subset)
    (fun B _ => mem_powerset.mpr sdiff_subset) (fun B hB => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hB))
    (fun B hB => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hB)) fun B _ => ?_
  rw [er_compl, rs_compl, mul_comm]

theorem cv_dl (f : (Λ → ℕ) → R) : cv f dl = f := by
  funext m
  rw [cv, sum_eq_single ∅]
  · have h1 : er ∅ m = m := by funext z; simp [er]
    have h2 : rs ∅ m = 1 := by funext z; simp [rs]
    rw [h1, h2, dl, if_pos rfl, mul_one]
  · intro B hB h0
    rw [dl, if_neg, mul_zero]
    intro h
    have h1 := sp_rs B m
    rw [h, sp_eq_empty.mpr rfl, inter_eq_right.mpr (mem_powerset.mp hB)] at h1
    exact h0 h1.symm
  · intro h; exact absurd (empty_mem_powerset _) h

theorem cv_assoc (f g h : (Λ → ℕ) → R) : cv (cv f g) h = cv f (cv g h) := by
  funext m
  simp only [cv, sum_mul, mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun p => ⟨p.2 ∪ p.1, p.1⟩) (fun p => ⟨p.2, p.1 \ p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨C, B⟩ hp
    simp only [mem_sigma, mem_powerset, sp_er, sp_rs] at hp ⊢
    exact ⟨union_subset (hp.2.trans sdiff_subset) hp.1, subset_inter hp.1 subset_union_right⟩
  · rintro ⟨A, C⟩ hp
    simp only [mem_sigma, mem_powerset, sp_er, sp_rs] at hp ⊢
    exact ⟨hp.2.trans inter_subset_left, sdiff_subset_sdiff hp.1 le_rfl⟩
  · rintro ⟨C, B⟩ hp
    simp only [mem_sigma, mem_powerset, sp_er] at hp
    have h1 : Disjoint B C := disjoint_of_subset_left hp.2 sdiff_disjoint
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
    rw [union_sdiff_right, sdiff_eq_self_of_disjoint h1]
  · rintro ⟨A, C⟩ hp
    simp only [mem_sigma, mem_powerset, sp_rs] at hp
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    exact sdiff_union_of_subset (hp.2.trans inter_subset_right)
  · rintro ⟨C, B⟩ hp
    simp only [mem_sigma, mem_powerset, sp_er] at hp
    have h1 : Disjoint B C := disjoint_of_subset_left hp.2 sdiff_disjoint
    have e1 : er B (er C m) = er (B ∪ C) m := by
      funext z; by_cases hB : z ∈ B <;> by_cases hC : z ∈ C <;> simp [er, hB, hC]
    have e2 : rs B (er C m) = er C (rs (B ∪ C) m) := by
      funext z
      by_cases hB : z ∈ B
      · have hC : z ∉ C := disjoint_left.mp h1 hB
        simp [er, rs, hB, hC]
      · by_cases hC : z ∈ C <;> simp [er, rs, hB, hC]
    have e3 : rs C m = rs C (rs (B ∪ C) m) := by
      funext z; by_cases hC : z ∈ C <;> simp [rs, hC]
    show f (er B (er C m)) * g (rs B (er C m)) * h (rs C m) = f (er (B ∪ C) m) * (g (er C (rs (B ∪ C) m)) * h (rs C (rs (B ∪ C) m)))
    rw [e1, e2, ← e3, mul_assoc]

/-- The configuration after moving one particle from `x` to `y`. -/
def mv (x y : Λ) (m : Λ → ℕ) : Λ → ℕ := fun z => if z = x then m x - 1 else if z = y then m y + 1 else m z

/-- The hop `y → x` in the monomial basis: `(a_x^* a_y f)(m) = (m_y + 1) f(m - δ_x + δ_y)` if `m_x ≥ 1`. -/
def hp (x y : Λ) (f : (Λ → ℕ) → R) : (Λ → ℕ) → R := fun m => if m x = 0 then 0 else ((m y : R) + 1) * f (mv x y m)

/-- A factor that does not touch `x`, `y` restricts the sum in the product. -/
theorem cv_off {x y : Λ} (f : (Λ → ℕ) → R) {g : (Λ → ℕ) → R} (hg : ∀ m, g m ≠ 0 → m x = 1 ∧ m y = 1) (m : Λ → ℕ) :
    cv f g m = ∑ B ∈ (((sp m).erase x).erase y).powerset, f (er B m) * g (rs B m) := by
  refine (sum_subset (powerset_mono.mpr ((erase_subset _ _).trans (erase_subset _ _))) fun B hB hB' => ?_).symm
  have h1 : x ∈ B ∨ y ∈ B := by
    by_contra h; push Not at h
    refine hB' (mem_powerset.mpr fun z hz => mem_erase.mpr ⟨fun e => h.2 (e ▸ hz), mem_erase.mpr ⟨fun e => h.1 (e ▸ hz), mem_powerset.mp hB hz⟩⟩)
  by_contra h2
  have h3 := hg _ (right_ne_zero_of_mul h2)
  rcases h1 with h | h
  · exact mem_sp.mp (mem_powerset.mp hB h) (by have := h3.1; rwa [rs, if_pos h] at this)
  · exact mem_sp.mp (mem_powerset.mp hB h) (by have := h3.2; rwa [rs, if_pos h] at this)

/-- **Locality**: a hop commutes with factors that do not touch its bond. -/
theorem hp_cv {x y : Λ} (hxy : x ≠ y) (f : (Λ → ℕ) → R) {g : (Λ → ℕ) → R} (hg : ∀ m, g m ≠ 0 → m x = 1 ∧ m y = 1) :
    hp x y (cv f g) = cv (hp x y f) g := by
  funext m
  have hS : ((sp (mv x y m)).erase x).erase y = ((sp m).erase x).erase y := by
    ext z; simp only [mem_erase, mem_sp, mv]
    by_cases h1 : z = x <;> by_cases h2 : z = y <;> simp [h1, h2]
  rw [cv_off (hp x y f) hg, hp, cv_off f hg, hS]
  have key : ∀ B ∈ (((sp m).erase x).erase y).powerset, x ∉ B ∧ y ∉ B := fun B hB =>
    ⟨fun h => by have := mem_powerset.mp hB h; simp at this, fun h => by have := mem_powerset.mp hB h; simp at this⟩
  split_ifs with h0
  · refine (sum_eq_zero fun B hB => ?_).symm
    rw [hp, er, if_neg (key B hB).1, if_pos h0, zero_mul]
  · rw [mul_sum]
    refine sum_congr rfl fun B hB => ?_
    obtain ⟨hx, hy⟩ := key B hB
    have e1 : er B (mv x y m) = mv x y (er B m) := by
      funext z; simp only [er, mv, if_neg hx, if_neg hy]
      by_cases h1 : z = x
      · subst h1; simp [hx]
      · by_cases h2 : z = y
        · subst h2; simp [hy, h1]
        · simp [h1, h2]
    have e2 : rs B (mv x y m) = rs B m := by
      funext z; simp only [rs, mv]
      by_cases h1 : z = x
      · subst h1; simp [hx]
      · by_cases h2 : z = y
        · subst h2; simp [hy]
        · simp [h1, h2]
    have e3 : er B m x = m x := by rw [er, if_neg hx]
    have e4 : er B m y = m y := by rw [er, if_neg hy]
    rw [hp, e3, if_neg h0, e4, e1, e2, mul_assoc]
end Semiring

/-! ### The commutative ring of complex functions -/

/-- Complex functions of the configurations, with the product `cv`. -/
def Alg (Λ : Type*) := (Λ → ℕ) → ℂ

namespace Alg
instance : AddCommGroup (Alg Λ) := inferInstanceAs (AddCommGroup ((Λ → ℕ) → ℂ))
instance : Module ℂ (Alg Λ) := inferInstanceAs (Module ℂ ((Λ → ℕ) → ℂ))
noncomputable instance : Module ℚ (Alg Λ) := inferInstanceAs (Module ℚ ((Λ → ℕ) → ℂ))

theorem cv_add (f g h : (Λ → ℕ) → ℂ) : cv f (g + h) = cv f g + cv f h := by
  funext m; simp only [cv, Pi.add_apply, mul_add, sum_add_distrib]
theorem cv_zero (f : (Λ → ℕ) → ℂ) : cv f 0 = 0 := by funext m; simp [cv]

theorem add_cv (f g h : (Λ → ℕ) → ℂ) : cv (f + g) h = cv f h + cv g h := by rw [cv_comm, cv_add, cv_comm h f, cv_comm h g]
theorem zero_cv (f : (Λ → ℕ) → ℂ) : cv 0 f = 0 := by rw [cv_comm, cv_zero]
theorem dl_cv (f : (Λ → ℕ) → ℂ) : cv dl f = f := by rw [cv_comm, cv_dl]

noncomputable instance : CommRing (Alg Λ) :=
  { (inferInstance : AddCommGroup (Alg Λ)) with
    mul := cv
    one := dl
    left_distrib := cv_add
    right_distrib := add_cv
    zero_mul := zero_cv
    mul_zero := cv_zero
    mul_assoc := cv_assoc
    one_mul := dl_cv
    mul_one := cv_dl
    mul_comm := cv_comm }

theorem mul_def (f g : Alg Λ) : f * g = cv f g := rfl
theorem one_def : (1 : Alg Λ) = dl := rfl
theorem mul_ap (f g : Alg Λ) (m : Λ → ℕ) : (f * g) m = ∑ B ∈ (sp m).powerset, f (er B m) * g (rs B m) := rfl
theorem add_ap (f g : Alg Λ) (m : Λ → ℕ) : (f + g) m = f m + g m := rfl
theorem sub_ap (f g : Alg Λ) (m : Λ → ℕ) : (f - g) m = f m - g m := rfl
theorem smul_ap (c : ℂ) (f : Alg Λ) (m : Λ → ℕ) : (c • f) m = c * f m := rfl
theorem zero_ap (m : Λ → ℕ) : (0 : Alg Λ) m = 0 := rfl

theorem smul_mul (c : ℂ) (f g : Alg Λ) : (c • f) * g = c • (f * g) := by
  funext m; rw [mul_ap, smul_ap, mul_ap, mul_sum]; exact sum_congr rfl fun B _ => by rw [smul_ap, mul_assoc]
theorem mul_smul' (c : ℂ) (f g : Alg Λ) : f * (c • g) = c • (f * g) := by rw [mul_comm, smul_mul, mul_comm]
theorem qsmul_ap (c : ℚ) (f : Alg Λ) : c • f = (c : ℂ) • f := by
  funext m; show c • (f m) = (c : ℂ) * f m; rw [Rat.smul_def]

/-- The hop as a linear map. -/
def T (x y : Λ) : Alg Λ →ₗ[ℂ] Alg Λ where
  toFun := hp x y
  map_add' f g := by funext m; show hp x y _ m = hp x y f m + hp x y g m; simp only [hp]; split_ifs <;> [simp; (rw [add_ap]; ring)]
  map_smul' c f := by funext m; show hp x y _ m = c * hp x y f m; simp only [hp]; split_ifs <;> [simp; (rw [smul_ap]; ring)]

/-- Multiplication by a function of the configuration. -/
def dg (e : (Λ → ℕ) → ℂ) : Alg Λ →ₗ[ℂ] Alg Λ where
  toFun f := fun m => e m * f m
  map_add' f g := by funext m; show e m * (f m + g m) = e m * f m + e m * g m; ring
  map_smul' c f := by funext m; show e m * (c * f m) = c * (e m * f m); ring

theorem dg_ap (e : (Λ → ℕ) → ℂ) (f : Alg Λ) (m : Λ → ℕ) : dg e f m = e m * f m := rfl

/-- The energy is additive over disjoint excitations, so it acts as a derivation. -/
theorem dg_mul {e : (Λ → ℕ) → ℂ} (he : ∀ B m, e (er B m) + e (rs B m) = e m) (f g : Alg Λ) :
    dg e (f * g) = dg e f * g + f * dg e g := by
  funext m
  rw [add_ap, dg_ap, mul_ap, mul_ap, mul_ap, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun B _ => ?_
  rw [dg_ap, dg_ap, ← he B m]; ring

/-- `g` does not touch `x`, `y`. -/
def Off (x y : Λ) (g : Alg Λ) : Prop := ∀ m, g m ≠ 0 → m x = 1 ∧ m y = 1

theorem T_mul {x y : Λ} (hxy : x ≠ y) (f : Alg Λ) {g : Alg Λ} (hg : Off x y g) : T x y (f * g) = T x y f * g := hp_cv hxy f hg

theorem T_pow {x y : Λ} (hxy : x ≠ y) {g : Alg Λ} (hg : Off x y g) (k : ℕ) : ∀ f, T x y (f * g ^ k) = T x y f * g ^ k := by
  induction k with
  | zero => intro f; rw [pow_zero, mul_one, mul_one]
  | succ k ih => intro f; rw [pow_succ', ← mul_assoc, ih, T_mul hxy f hg, mul_assoc]

/-- `v` without a constant term is nilpotent. -/
theorem pow_card {v : Alg Λ} (hv : v 1 = 0) (k : ℕ) : ∀ m, (v ^ k) m ≠ 0 → k ≤ (sp m).card := by
  induction k with
  | zero => intro m _; exact Nat.zero_le _
  | succ k ih =>
    intro m hm
    rw [pow_succ, mul_ap] at hm
    obtain ⟨B, hB, h⟩ := exists_ne_zero_of_sum_ne_zero hm
    have h1 := ih _ (left_ne_zero_of_mul h)
    have hBs := mem_powerset.mp hB
    rw [sp_er, card_sdiff_of_subset hBs] at h1
    have h2 : B.Nonempty := by
      rw [nonempty_iff_ne_empty]; rintro rfl
      refine right_ne_zero_of_mul h ?_
      have : rs ∅ m = 1 := by funext z; simp [rs]
      rw [this, hv]
    have := card_pos.mpr h2; have := card_le_card hBs; omega

theorem nil {v : Alg Λ} (hv : v 1 = 0) : v ^ (Fintype.card Λ + 1) = 0 := by
  funext m
  by_contra h
  have := pow_card hv _ m h
  have h2 := card_le_univ (sp m)
  omega

open IsNilpotent in
theorem T_exp {x y : Λ} (hxy : x ≠ y) {g : Alg Λ} (hg : Off x y g) (h1 : g 1 = 0) (f : Alg Λ) :
    T x y (f * exp g) = T x y f * exp g := by
  rw [exp_eq_sum (nil h1), mul_sum, map_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [qsmul_ap, mul_smul', map_smul, T_pow hxy hg, mul_smul']

open IsNilpotent in
/-- `D e^v = e^v D v`. -/
theorem dg_exp {e : (Λ → ℕ) → ℂ} (he : ∀ B m, e (er B m) + e (rs B m) = e m) {v : Alg Λ} (hv : v 1 = 0) :
    dg e (exp v) = exp v * dg e v := by
  have h0 : dg e (1 : Alg Λ) = 0 := by
    have := dg_mul he (1 : Alg Λ) 1
    simp only [mul_one, one_mul] at this
    exact left_eq_add.mp this
  have hp : ∀ k : ℕ, dg e (v ^ (k + 1)) = ((k : ℂ) + 1) • (v ^ k * dg e v) := by
    intro k
    induction k with
    | zero => rw [zero_add, pow_one, pow_zero, one_mul]; simp
    | succ k ih =>
      rw [_root_.pow_succ, dg_mul he, ih, smul_mul]
      have : v ^ k * dg e v * v = v ^ (k + 1) * dg e v := by ring
      rw [this]; push_cast; module
  have h2 : v ^ (Fintype.card Λ + 1 + 1) = 0 := by rw [_root_.pow_succ, nil hv, zero_mul]
  conv_lhs => rw [exp_eq_sum h2, sum_range_succ', map_add, map_sum]
  rw [exp_eq_sum (nil hv), sum_mul, pow_zero, qsmul_ap, map_smul, h0, smul_zero, add_zero]
  refine sum_congr rfl fun k _ => ?_
  rw [qsmul_ap, map_smul, hp, smul_smul, qsmul_ap, smul_mul]
  congr 1
  rw [Nat.factorial_succ]; push_cast
  have h3 : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
  have h4 : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp

/-- The part of `v` that touches `x`, and the part that touches `y` but not `x`. -/
def tx (x : Λ) (v : Alg Λ) : Alg Λ := fun m => if m x = 1 then 0 else v m
def ty (x y : Λ) (v : Alg Λ) : Alg Λ := fun m => if m x = 1 then (if m y = 1 then 0 else v m) else 0

theorem sq_zero {x : Λ} {p : Alg Λ} (hp : ∀ m, p m ≠ 0 → m x ≠ 1) : p * p = 0 := by
  funext m
  refine sum_eq_zero fun B _ => ?_
  by_contra h
  have h1 := hp _ (left_ne_zero_of_mul h); have h2 := hp _ (right_ne_zero_of_mul h)
  rw [er] at h1; rw [rs] at h2
  by_cases hB : x ∈ B
  · rw [if_pos hB] at h1; exact h1 rfl
  · rw [if_neg hB] at h2; exact h2 rfl

theorem tx_sq (x : Λ) (v : Alg Λ) : tx x v * tx x v = 0 := sq_zero (x := x) fun m h h' => h (by rw [tx, if_pos h'])
theorem ty_sq (x y : Λ) (v : Alg Λ) : ty x y v * ty x y v = 0 := sq_zero (x := y) fun m h h' => h (by rw [ty]; simp [h'])

/-- The hop conjugated by `e^v`: only the part of `v` that touches the bond enters. -/
noncomputable def cj (x y : Λ) (v φ : Alg Λ) : Alg Λ :=
  (1 - tx x v) * (1 - ty x y v) * T x y ((1 + tx x v) * (1 + ty x y v) * φ)

open IsNilpotent in
theorem exp_sq {p : Alg Λ} (h : p * p = 0) : exp p = 1 + p := by
  rw [exp_eq_sum (k := 2) (by rw [pow_two, h])]
  simp [sum_range_succ]

open IsNilpotent in
/-- **Conjugation**: `T_b e^v φ = e^v (e^{-v} T_b e^v) φ` with the polynomial `cj`. -/
theorem T_conj {x y : Λ} (hxy : x ≠ y) {v : Alg Λ} (hv : v 1 = 0) (φ : Alg Λ) : T x y (exp v * φ) = exp v * cj x y v φ := by
  set p := tx x v with hp
  set q := ty x y v with hq
  let v0 : Alg Λ := fun m => if m x = 1 then (if m y = 1 then v m else 0) else 0
  have e : v = v0 + (p + q) := by
    funext m; show v m = v0 m + (tx x v m + ty x y v m)
    simp only [v0, tx, ty]; split_ifs <;> simp
  have h0 : v0 1 = 0 := by simp [v0, hv]
  have hoff : Off x y v0 := fun m hm => by
    by_contra h
    refine hm ?_
    simp only [v0]; split_ifs with h1 h2
    · exact absurd ⟨h1, h2⟩ h
    · rfl
    · rfl
  have hp2 : p * p = 0 := tx_sq x v
  have hq2 : q * q = 0 := ty_sq x y v
  have np : IsNilpotent p := ⟨2, by rw [pow_two, hp2]⟩
  have nq : IsNilpotent q := ⟨2, by rw [pow_two, hq2]⟩
  have npq : IsNilpotent (p + q) := (Commute.all p q).isNilpotent_add np nq
  have hW : exp v = exp v0 * ((1 + p) * (1 + q)) := by
    conv_lhs => rw [e]
    rw [exp_add_of_commute (Commute.all _ _) ⟨_, nil h0⟩ npq, exp_add_of_commute (Commute.all _ _) np nq, exp_sq hp2, exp_sq hq2]
  have hinv : (1 + p) * (1 + q) * ((1 - p) * (1 - q)) = 1 := by
    linear_combination (-(1 - q * q)) * hp2 - hq2
  have hT : T x y (exp v0 * ((1 + p) * (1 + q)) * φ) = T x y ((1 + p) * (1 + q) * φ) * exp v0 := by
    rw [← T_exp hxy hoff h0]; congr 1; ring
  rw [cj, ← hp, ← hq, hW, hT]
  linear_combination (-(exp v0 * T x y ((1 + p) * (1 + q) * φ))) * hinv

/-- Factors that do not touch the bond pass through the conjugated hop. -/
theorem cj_off {x y : Λ} (hxy : x ≠ y) (v φ : Alg Λ) {g : Alg Λ} (hg : Off x y g) : cj x y v (φ * g) = cj x y v φ * g := by
  have h : (1 + tx x v) * (1 + ty x y v) * (φ * g) = (1 + tx x v) * (1 + ty x y v) * φ * g := by ring
  rw [cj, cj, h, T_mul hxy _ hg]; ring

theorem cj_add (x y : Λ) (v φ χ : Alg Λ) : cj x y v (φ + χ) = cj x y v φ + cj x y v χ := by
  rw [cj, cj, cj, mul_add, map_add, mul_add]

end Alg
end BoseHubbard.Mott
