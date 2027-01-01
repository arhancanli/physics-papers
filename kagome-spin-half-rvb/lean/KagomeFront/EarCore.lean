/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Certificate
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
/-! # Lemma 9.2 (ears), the linear algebra
A network of triangles is evaluated one triangle after the other (`Nest`).  A side of a triangle is cut, or glued to an EARLIER triangle (`att`), or open (`out`: a leg, or glued later).
`Ear`: a row of triangles with both ends closed.  `ear_inj`: if all rows of the network of an ear vanish on `F`, for ONE fixed value at the first closed end, then `F = 0` (any length, any shape; no rank computation).  `good_inj`: the same for ears one after the other. -/
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
set_option linter.deprecated false
namespace KagomeFront.Ear
open Finset Function
inductive Kd (ι : Type) | cut | out | att (i : ι) (k : Fin 3)
abbrev V := Fin 3 → Fin 3

/-! ## One triangle -/
def tri3 (r c b x z : Fin 3) : V := fun k => if k = r then b else if k = c then x else z
def gd (b x z : Fin 3) : Bool := (b == 0 && x == 0 && z == 0) || (b == 0 && x != 0 && z != 0 && x != z) || (x == 0 && b != 0 && z != 0 && b != z) || (z == 0 && b != 0 && x != 0 && b != x)
theorem tens_vec (x y z : Fin 3) : (gd x y z = true → tens ![x, y, z] ≠ 0) ∧ (gd x y z = false → tens ![x, y, z] = 0) := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [gd, tens, Fin.sum_univ_three, Fin.forall_fin_succ]
theorem tens_tri {r c : Fin 3} (h : r ≠ c) (b x z : Fin 3) : (gd b x z = true → tens (tri3 r c b x z) ≠ 0) ∧ (gd b x z = false → tens (tri3 r c b x z) = 0) := by
  have e : tri3 r c b x z = ![tri3 r c b x z 0, tri3 r c b x z 1, tri3 r c b x z 2] := by funext k; fin_cases k <;> rfl
  have g : gd (tri3 r c b x z 0) (tri3 r c b x z 1) (tri3 r c b x z 2) = gd b x z := by revert r c b x z; decide
  have := tens_vec (tri3 r c b x z 0) (tri3 r c b x z 1) (tri3 r c b x z 2)
  rw [← e, g] at this; exact this
def cl (v a b : Fin 3) : ℝ := if a = v ∧ b = 0 then 1 else 0
theorem clS (v : Fin 3) (g : Fin 3 → Fin 3 → ℝ) : ∑ a, ∑ b, cl v a b * g a b = g v 0 := by
  rw [Finset.sum_eq_single v, Finset.sum_eq_single 0] <;> simp +contextual [cl]
theorem gsS {s : Fin 3} (h : s ≠ 0) (g : Fin 3 → Fin 3 → ℝ) : ∑ a, ∑ b, gs s a b * g a b = g 0 s + g s 0 := by
  fin_cases s
  · exact absurd rfl h
  · simp [Fin.sum_univ_three, gs]
  · simp [Fin.sum_univ_three, gs]
theorem prod3 {r c o : Fin 3} (h1 : r ≠ c) (h2 : o ≠ r) (h3 : o ≠ c) (g : Fin 3 → ℝ) : ∏ k, g k = g r * g c * g o := by
  have : (Finset.univ : Finset (Fin 3)) = {r, c, o} := by revert r c o; decide
  rw [this, Finset.prod_insert (by simp [h1, h2.symm]), Finset.prod_insert (by simp [h3.symm]), Finset.prod_singleton, mul_assoc]
theorem tri3_at {r c o : Fin 3} (h1 : r ≠ c) (h2 : o ≠ r) (h3 : o ≠ c) (b x z : Fin 3) : tri3 r c b x z r = b ∧ tri3 r c b x z c = x ∧ tri3 r c b x z o = z := by
  simp [tri3, h1.symm, h2, h3]
theorem eq_tri3 {r c o : Fin 3} (h1 : r ≠ c) (h2 : o ≠ r) (h3 : o ≠ c) (a : V) : a = tri3 r c (a r) (a c) (a o) := by
  funext k
  have : k = r ∨ k = c ∨ k = o := by revert r c o k; decide
  rcases this with rfl | rfl | rfl
  · exact (tri3_at h1 h2 h3 _ _ _).1.symm
  · exact (tri3_at h1 h2 h3 _ _ _).2.1.symm
  · exact (tri3_at h1 h2 h3 _ _ _).2.2.symm
/-- the value of one triangle, side by side -/
theorem row {r c o : Fin 3} (h1 : r ≠ c) (h2 : o ≠ r) (h3 : o ≠ c) (p : Fin 3 → Fin 3 → Fin 3 → ℝ) (f : V → ℝ) :
    ∑ β : V, (∑ α : V, tens α * ∏ k, p k (α k) (β k)) * f β =
      ∑ b, ∑ b', p r b b' * ∑ x, ∑ x', p c x x' * ∑ z, ∑ z', p o z z' * (tens (tri3 r c b x z) * f (tri3 r c b' x' z')) := by
  have e : Function.Bijective (fun P : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) => ((tri3 r c P.1.2 P.2.1.2 P.2.2.2, tri3 r c P.1.1 P.2.1.1 P.2.2.1) : V × V)) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp⟩
    rintro ⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨d, d'⟩⟩ ⟨⟨u, u'⟩, ⟨v, v'⟩, ⟨w, w'⟩⟩ q
    obtain ⟨q1, q2⟩ := Prod.mk.inj q
    have A := tri3_at h1 h2 h3
    have a1 := congrFun q1 r; have a2 := congrFun q1 c; have a3 := congrFun q1 o; have b1 := congrFun q2 r; have b2 := congrFun q2 c; have b3 := congrFun q2 o
    simp only [(A _ _ _).1, (A _ _ _).2.1, (A _ _ _).2.2] at a1 a2 a3 b1 b2 b3
    subst a1 a2 a3 b1 b2 b3; rfl
  calc _ = ∑ q : V × V, tens q.2 * (∏ k, p k (q.2 k) (q.1 k)) * f q.1 := by
        rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun β _ => by rw [Finset.sum_mul]
    _ = _ := (e.sum_comp (fun q : V × V => tens q.2 * (∏ k, p k (q.2 k) (q.1 k)) * f q.1)).symm
    _ = _ := by
        simp only [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
        have A := tri3_at h1 h2 h3
        rw [prod3 h1 h2 h3]; simp only [(A _ _ _).1, (A _ _ _).2.1, (A _ _ _).2.2]; ring

/-- the last triangle of an ear, third side open -/
theorem last_out {r c : Fin 3} (h1 : r ≠ c) (b : Fin 3) (g : Fin 3 → ℝ) (h : ∀ x s, s ≠ 0 → tens (tri3 r c b x 0) * g s + tens (tri3 r c b x s) * g 0 = 0) : ∀ z, g z = 0 := by
  have N := fun b x z => (tens_tri h1 b x z).1
  have Z := fun b x z => (tens_tri h1 b x z).2
  have key : g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 0 := by
    fin_cases b
    · have e1 := h 0 1 (by decide); have e2 := h 0 2 (by decide); have e3 := h 1 2 (by decide)
      simp only [Fin.zero_eta, Fin.isValue] at e1 e2 e3
      rw [Z 0 0 1 rfl, zero_mul, add_zero] at e1; rw [Z 0 0 2 rfl, zero_mul, add_zero] at e2
      have g1 := (mul_eq_zero.1 e1).resolve_left (N 0 0 0 rfl); have g2 := (mul_eq_zero.1 e2).resolve_left (N 0 0 0 rfl)
      rw [g2, mul_zero, zero_add] at e3
      exact ⟨(mul_eq_zero.1 e3).resolve_left (N 0 1 2 rfl), g1, g2⟩
    · have e1 := h 0 2 (by decide); have e2 := h 2 1 (by decide); have e3 := h 2 2 (by decide)
      simp only [Fin.mk_one, Fin.isValue] at e1 e2 e3
      rw [Z 1 0 0 rfl, zero_mul, zero_add] at e1
      have g0 := (mul_eq_zero.1 e1).resolve_left (N 1 0 2 rfl)
      rw [g0, mul_zero, add_zero] at e2 e3
      exact ⟨g0, (mul_eq_zero.1 e2).resolve_left (N 1 2 0 rfl), (mul_eq_zero.1 e3).resolve_left (N 1 2 0 rfl)⟩
    · have e1 := h 0 1 (by decide); have e2 := h 1 1 (by decide); have e3 := h 1 2 (by decide)
      simp only [Fin.reduceFinMk, Fin.isValue] at e1 e2 e3
      rw [Z 2 0 0 rfl, zero_mul, zero_add] at e1
      have g0 := (mul_eq_zero.1 e1).resolve_left (N 2 0 1 rfl)
      rw [g0, mul_zero, add_zero] at e2 e3
      exact ⟨g0, (mul_eq_zero.1 e2).resolve_left (N 2 1 0 rfl), (mul_eq_zero.1 e3).resolve_left (N 2 1 0 rfl)⟩
  intro z; fin_cases z
  exacts [key.1, key.2.1, key.2.2]
theorem last_closed {r c : Fin 3} (h1 : r ≠ c) (b : Fin 3) (g : ℝ) (h : ∀ x z, tens (tri3 r c b x z) * g = 0) : g = 0 := by
  have N := fun b x z => (tens_tri h1 b x z).1
  fin_cases b
  · exact (mul_eq_zero.1 (h 0 0)).resolve_left (N 0 0 0 rfl)
  · exact (mul_eq_zero.1 (h 2 0)).resolve_left (N 1 2 0 rfl)
  · exact (mul_eq_zero.1 (h 1 0)).resolve_left (N 2 1 0 rfl)
/-- a middle triangle: `z` the label towards the next triangle, `w` the label of the third side; `col`: the rest of the ear is injective for each fixed value `z` -/
theorem middle {Θ : Type*} {r c : Fin 3} (h1 : r ≠ c) (b : Fin 3) (g : Fin 3 → Fin 3 → Θ → ℝ) (col : ∀ w, (∃ z, ∀ θ, g z w θ = 0) → ∀ z θ, g z w θ = 0)
    (h : ∀ θ x s, x ≠ 0 → s ≠ 0 → tens (tri3 r c b 0 0) * g x s θ + tens (tri3 r c b 0 s) * g x 0 θ + (tens (tri3 r c b x 0) * g 0 s θ + tens (tri3 r c b x s) * g 0 0 θ) = 0) : ∀ z w θ, g z w θ = 0 := by
  have N := fun b x z => (tens_tri h1 b x z).1
  have Z := fun b x z => (tens_tri h1 b x z).2
  have key : (∃ z, ∀ θ, g z 0 θ = 0) ∧ (∃ z, ∀ θ, g z 1 θ = 0) ∧ (∃ z, ∀ θ, g z 2 θ = 0) := by
    fin_cases b
    · have c1 := col 1 ⟨1, fun θ => by
        have e := h θ 1 1 (by decide) (by decide)
        simp only [Fin.zero_eta, Fin.isValue] at e
        rw [Z 0 0 1 rfl, Z 0 1 0 rfl, Z 0 1 1 rfl] at e; simp only [zero_mul, add_zero] at e
        exact (mul_eq_zero.1 e).resolve_left (N 0 0 0 rfl)⟩
      have c2 := col 2 ⟨2, fun θ => by
        have e := h θ 2 2 (by decide) (by decide)
        simp only [Fin.zero_eta, Fin.isValue] at e
        rw [Z 0 0 2 rfl, Z 0 2 0 rfl, Z 0 2 2 rfl] at e; simp only [zero_mul, add_zero] at e
        exact (mul_eq_zero.1 e).resolve_left (N 0 0 0 rfl)⟩
      refine ⟨⟨0, fun θ => ?_⟩, ⟨0, c1 0⟩, ⟨0, c2 0⟩⟩
      have e := h θ 1 2 (by decide) (by decide)
      simp only [Fin.zero_eta, Fin.isValue] at e
      rw [Z 0 0 2 rfl, Z 0 1 0 rfl, c2 1 θ] at e; simp only [zero_mul, mul_zero, zero_add] at e
      exact (mul_eq_zero.1 e).resolve_left (N 0 1 2 rfl)
    · have c1 : ∀ θ, g 0 1 θ = 0 := fun θ => by
        have e := h θ 2 1 (by decide) (by decide)
        simp only [Fin.mk_one, Fin.isValue] at e
        rw [Z 1 0 0 rfl, Z 1 0 1 rfl, Z 1 2 1 rfl] at e; simp only [zero_mul, add_zero, zero_add] at e
        exact (mul_eq_zero.1 e).resolve_left (N 1 2 0 rfl)
      have c0 := col 0 ⟨1, fun θ => by
        have e := h θ 1 2 (by decide) (by decide)
        simp only [Fin.mk_one, Fin.isValue] at e
        rw [Z 1 0 0 rfl, Z 1 1 0 rfl, Z 1 1 2 rfl] at e; simp only [zero_mul, add_zero, zero_add] at e
        exact (mul_eq_zero.1 e).resolve_left (N 1 0 2 rfl)⟩
      refine ⟨⟨0, c0 0⟩, ⟨0, c1⟩, ⟨0, fun θ => ?_⟩⟩
      have e := h θ 2 2 (by decide) (by decide)
      simp only [Fin.mk_one, Fin.isValue] at e
      rw [Z 1 0 0 rfl, Z 1 2 2 rfl, c0 2 θ] at e; simp only [zero_mul, mul_zero, add_zero, zero_add] at e
      exact (mul_eq_zero.1 e).resolve_left (N 1 2 0 rfl)
    · have c1 : ∀ θ, g 0 2 θ = 0 := fun θ => by
        have e := h θ 1 2 (by decide) (by decide)
        simp only [Fin.reduceFinMk, Fin.isValue] at e
        rw [Z 2 0 0 rfl, Z 2 0 2 rfl, Z 2 1 2 rfl] at e; simp only [zero_mul, add_zero, zero_add] at e
        exact (mul_eq_zero.1 e).resolve_left (N 2 1 0 rfl)
      have c0 := col 0 ⟨2, fun θ => by
        have e := h θ 2 1 (by decide) (by decide)
        simp only [Fin.reduceFinMk, Fin.isValue] at e
        rw [Z 2 0 0 rfl, Z 2 2 0 rfl, Z 2 2 1 rfl] at e; simp only [zero_mul, add_zero, zero_add] at e
        exact (mul_eq_zero.1 e).resolve_left (N 2 0 1 rfl)⟩
      refine ⟨⟨0, c0 0⟩, ⟨0, fun θ => ?_⟩, ⟨0, c1⟩⟩
      have e := h θ 1 1 (by decide) (by decide)
      simp only [Fin.reduceFinMk, Fin.isValue] at e
      rw [Z 2 0 0 rfl, Z 2 1 1 rfl, c0 1 θ] at e; simp only [zero_mul, mul_zero, add_zero, zero_add] at e
      exact (mul_eq_zero.1 e).resolve_left (N 2 1 0 rfl)
  intro z w; fin_cases w
  exacts [col 0 key.1 z, col 1 key.2.1 z, col 2 key.2.2 z]

/-! ## The network -/
variable {ι : Type} [DecidableEq ι] {κ : ι → Fin 3 → Kd ι}
def phi (s : Fin 3) (kd : Kd ι) (y : ι → V) (a b : Fin 3) : ℝ := match kd with
  | .cut => cl s a b
  | .out => gs s a b
  | .att i k => cl (y i k) a b
/-- the weight of the labels `β` of the triangle `i`, all spins and closed values `σ` fixed -/
noncomputable def uu (κ : ι → Fin 3 → Kd ι) (σ : ι → V) (i : ι) (y : ι → V) (β : V) : ℝ := ∑ α : V, tens α * ∏ k, phi (σ i k) (κ i k) y (α k) (β k)
noncomputable def Nest (κ : ι → Fin 3 → Kd ι) (σ : ι → V) : List ι → ((ι → V) → ℝ) → (ι → V) → ℝ
  | [], F => F
  | i :: L, F => fun y => ∑ β : V, uu κ σ i y β * Nest κ σ L F (update y i β)
/-- the spin of an open side is 1 or 2 -/
def Adm (κ : ι → Fin 3 → Kd ι) (σ : ι → V) : Prop := ∀ i k, κ i k = .out → σ i k ≠ 0
def Ind (F : (ι → V) → ℝ) (I : Set (ι × Fin 3)) : Prop := ∀ y y', (∀ i k, (i, k) ∉ I → y i k = y' i k) → F y = F y'
/-- the labels that are no labels any more after `L` -/
def IL (κ : ι → Fin 3 → Kd ι) (L : List ι) : Set (ι × Fin 3) := {h | (h.1 ∈ L ∧ κ h.1 h.2 ≠ .out) ∨ ∃ j ∈ L, ∃ k, κ j k = .att h.1 h.2}
def rv (κ : ι → Fin 3 → Kd ι) (σ : ι → V) (y : ι → V) (i : ι) (k : Fin 3) : Fin 3 := match κ i k with
  | .cut => σ i k
  | .out => 0
  | .att j l => y j l
theorem phi_rv {σ : ι → V} {y : ι → V} {i : ι} {k : Fin 3} (h : κ i k ≠ .out) : phi (σ i k) (κ i k) y = cl (rv κ σ y i k) := by
  unfold phi rv; rcases e : κ i k with _ | _ | ⟨j, l⟩
  · rfl
  · exact absurd e h
  · rfl
theorem nest_app (σ : ι → V) (F : (ι → V) → ℝ) : ∀ L L' : List ι, Nest κ σ (L ++ L') F = Nest κ σ L (Nest κ σ L' F)
  | [], _ => rfl
  | i :: L, L' => by simp only [List.cons_append, Nest, nest_app σ F L L']
theorem nest_congr {σ σ' : ι → V} {F : (ι → V) → ℝ} : ∀ L : List ι, (∀ j ∈ L, σ j = σ' j) → Nest κ σ L F = Nest κ σ' L F
  | [], _ => rfl
  | i :: L, h => by
    funext y
    simp only [Nest, uu, h i List.mem_cons_self, nest_congr L fun j hj => h j (List.mem_cons_of_mem _ hj)]
theorem nest_ite {σ : ι → V} {F : (ι → V) → ℝ} {Q : (ι → V) → Prop} [∀ y, Decidable (Q y)] : ∀ L : List ι, (∀ y, ∀ j ∈ L, ∀ β, Q (update y j β) ↔ Q y) → ∀ y, Nest κ σ L (fun y => if Q y then F y else 0) y = if Q y then Nest κ σ L F y else 0
  | [], _, _ => rfl
  | i :: L, h, y => by
    have ih := nest_ite (F := F) (σ := σ) (Q := Q) L fun y j hj β => h y j (List.mem_cons_of_mem _ hj) β
    simp only [Nest, ih, h y i List.mem_cons_self]
    by_cases q : Q y <;> simp [q]
theorem nest_zero {σ : ι → V} : ∀ (L : List ι) (y : ι → V), Nest κ σ L (fun _ => 0) y = 0
  | [], _ => rfl
  | i :: L, y => by simp only [Nest, nest_zero L, mul_zero, Finset.sum_const_zero]
theorem ind_nest {σ : ι → V} {F : (ι → V) → ℝ} {I : Set (ι × Fin 3)} (hF : Ind F I) : ∀ L : List ι, (∀ j ∈ L, ∀ k i l, κ j k = .att i l → (i, l) ∉ I) → Ind (Nest κ σ L F) I
  | [], _ => hF
  | i :: L, h => fun y y' e => by
    have ih := ind_nest (σ := σ) hF L fun j hj => h j (List.mem_cons_of_mem _ hj)
    have a : ∀ β, uu κ σ i y β = uu κ σ i y' β := fun β => by
      unfold uu
      refine Finset.sum_congr rfl fun α _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      unfold phi; rcases q : κ i k with _ | _ | ⟨j, l⟩
      · rfl
      · rfl
      · simp only [e j l (h i List.mem_cons_self k j l q)]
    simp only [Nest]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [a, ih (update y i β) (update y' i β) fun j k hj => ?_]
    by_cases q : j = i
    · subst q; simp
    · rw [update_of_ne q, update_of_ne q]; exact e j k hj

/-- a row of triangles with both ends closed: `i` the first triangle, `r` its closed side -/
inductive Ear (κ : ι → Fin 3 → Kd ι) : ι → Fin 3 → List ι → Prop
  | last (i : ι) (r c : Fin 3) : r ≠ c → κ i r ≠ .out → κ i c ≠ .out → Ear κ i r [i]
  | step (i : ι) (r c o : Fin 3) (i' : ι) (r' : Fin 3) (L : List ι) : r ≠ c → o ≠ r → o ≠ c → κ i r ≠ .out → κ i c = .out → κ i o = .out → κ i' r' = .att i c →
      (∀ j ∈ L, ∀ k, κ j k ≠ .att i o) → i ∉ L → (∀ j k, κ i r = .att j k → j ∉ L) → Ear κ i' r' L → Ear κ i r (i :: L)

/-- **Lemma 9.2, one ear**: injective already when the first closed end has one fixed value `b` -/
theorem ear_inj (K1 : ∀ j k i l, κ j k = .att i l → κ i l = .out) (K2 : ∀ j k j' k' i l, κ j k = .att i l → κ j' k' = .att i l → j = j' ∧ k = k') (K3 : ∀ j k i l, κ j k = .att i l → i ≠ j) {i : ι} {r : Fin 3} {L : List ι} (E : Ear κ i r L) :
    ∀ F : (ι → V) → ℝ, Ind F (IL κ L) → ∀ b, (∀ σ, Adm κ σ → ∀ y, rv κ σ y i r = b → Nest κ σ L F y = 0) → ∀ y, F y = 0 := by
  classical
  induction E with
  | last i r c h1 hr hc =>
    intro F hF b H y
    obtain ⟨o, h2, h3⟩ : ∃ o : Fin 3, o ≠ r ∧ o ≠ c := by clear hr hc H; revert r c; decide
    have A := tri3_at h1 h2 h3
    -- every choice `τ` of the closed values is reached without changing `F`
    have set : ∀ τ : V, τ r = b → (∀ k, κ i k = .out → τ k ≠ 0) → ∑ β : V, (∑ α : V, tens α * ∏ k, (if κ i k = .out then gs (τ k) else cl (τ k)) (α k) (β k)) * F (update y i β) = 0 := by
      intro τ hb ht
      obtain ⟨y', hy'⟩ : ∃ y' : ι → V, y' = fun j l => if q : ∃ k, κ i k = .att j l then τ q.choose else y j l := ⟨_, rfl⟩
      have y1 : ∀ k j l, κ i k = .att j l → y' j l = τ k := fun k j l e => by
        have q : ∃ k, κ i k = .att j l := ⟨k, e⟩
        rw [hy']; simp only [dif_pos q]; rw [(K2 i _ i k j l q.choose_spec e).2]
      have v : ∀ k, κ i k ≠ .out → rv κ (update (fun _ _ => 1) i τ) y' i k = τ k := fun k hk => by
        unfold rv; rcases e : κ i k with _ | _ | ⟨j, l⟩
        · simp
        · exact absurd e hk
        · exact y1 k j l e
      have h := H (update (fun _ _ => 1) i τ) (fun j k hj => by
        by_cases q : j = i
        · subst q; rw [update_self]; exact ht k hj
        · rw [update_of_ne q]; exact one_ne_zero) y' ((v r hr).trans hb)
      simp only [Nest, uu] at h
      rw [← h]
      refine Finset.sum_congr rfl fun β _ => ?_
      congr 1
      · refine Finset.sum_congr rfl fun α _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun k _ => ?_
        by_cases q : κ i k = .out
        · rw [if_pos q, q, update_self]; rfl
        · rw [if_neg q, phi_rv q, v k q]
      · refine hF _ _ fun j k hj => ?_
        by_cases q : j = i
        · subst q; simp
        · rw [update_of_ne q, update_of_ne q, hy']
          have : ¬ ∃ k', κ i k' = .att j k := fun ⟨k', e⟩ => hj (Or.inr ⟨i, by simp, k', e⟩)
          simp only [dif_neg this]
    by_cases ho : κ i o = .out
    · have g := last_out h1 b (fun z => F (update y i (tri3 r c 0 0 z))) fun x s hs => by
        have h := set (tri3 r c b x s) (A _ _ _).1 (fun k hk => by
          rcases (by clear * - h1 h2 h3; revert r c o k; decide : k = r ∨ k = c ∨ k = o) with rfl | rfl | rfl
          · exact absurd hk hr
          · exact absurd hk hc
          · rw [(A _ _ _).2.2]; exact hs)
        rw [row h1 h2 h3 (fun k => if κ i k = .out then gs (tri3 r c b x s k) else cl (tri3 r c b x s k)) (fun β => F (update y i β))] at h
        simp only [if_neg hr, if_neg hc, if_pos ho, (A _ _ _).1, (A _ _ _).2.1, (A _ _ _).2.2] at h
        rw [clS, clS, gsS hs] at h; exact h
      rw [hF y (update y i (tri3 r c 0 0 (y i o))) fun j k hj => ?_]
      · exact g _
      · by_cases q : j = i
        · subst q; rw [update_self]
          rcases (by clear * - h1 h2 h3; revert r c o k; decide : k = r ∨ k = c ∨ k = o) with rfl | rfl | rfl
          · exact absurd (Or.inl ⟨by simp, hr⟩) hj
          · exact absurd (Or.inl ⟨by simp, hc⟩) hj
          · rw [(A _ _ _).2.2]
        · rw [update_of_ne q]
    · have g := last_closed h1 b (F (update y i (tri3 r c 0 0 0))) fun x s => by
        have h := set (tri3 r c b x s) (A _ _ _).1 (fun k hk => by
          rcases (by clear * - h1 h2 h3; revert r c o k; decide : k = r ∨ k = c ∨ k = o) with rfl | rfl | rfl
          · exact absurd hk hr
          · exact absurd hk hc
          · exact absurd hk ho)
        rw [row h1 h2 h3 (fun k => if κ i k = .out then gs (tri3 r c b x s k) else cl (tri3 r c b x s k)) (fun β => F (update y i β))] at h
        simp only [if_neg hr, if_neg hc, if_neg ho, (A _ _ _).1, (A _ _ _).2.1, (A _ _ _).2.2] at h
        rw [clS, clS, clS] at h; exact h
      rw [hF y (update y i (tri3 r c 0 0 0)) fun j k hj => ?_]
      · exact g
      · by_cases q : j = i
        · subst q
          rcases (by clear * - h1 h2 h3; revert r c o k; decide : k = r ∨ k = c ∨ k = o) with rfl | rfl | rfl
          · exact absurd (Or.inl ⟨by simp, hr⟩) hj
          · exact absurd (Or.inl ⟨by simp, hc⟩) hj
          · exact absurd (Or.inl ⟨by simp, ho⟩) hj
        · rw [update_of_ne q]
  | step i r c o i' r' L h1 h2 h3 hr hc ho hi' hno hiL hroot _ ih =>
    intro F hF b H
    have A := tri3_at h1 h2 h3
    obtain ⟨R, hR⟩ : ∃ R : (ι → V) → Prop, R = fun y => ∀ j k, κ i r = .att j k → y j k = b := ⟨_, rfl⟩
    have Rup : ∀ y j β, (j ∈ L ∨ j = i) → (R (update y j β) ↔ R y) := fun y j β hj => by
      rw [hR]
      refine forall_congr' fun j' => forall_congr' fun k => forall_congr' fun e => ?_
      have : j' ≠ j := by
        rintro rfl
        rcases hj with hj | rfl
        · exact hroot _ _ e hj
        · exact K3 _ _ _ _ e rfl
      rw [update_of_ne this]
    have rvL : ∀ (σ : ι → V) y, rv κ σ y i' r' = y i c := fun σ y => by unfold rv; rw [hi']
    have sub : ∀ h, h ∈ IL κ L → h ∈ IL κ (i :: L) := fun h hh => by
      rcases hh with ⟨a, a'⟩ | ⟨j, a, a'⟩
      · exact Or.inl ⟨List.mem_cons_of_mem _ a, a'⟩
      · exact Or.inr ⟨j, List.mem_cons_of_mem _ a, a'⟩
    -- the function on which the rest of the ear is used
    have use : ∀ w, (∃ z, ∀ σ, Adm κ σ → ∀ y, R y → Nest κ σ L F (update y i (tri3 r c 0 z w)) = 0) → ∀ y, R y → y i r = 0 → y i o = w → F y = 0 := by
      intro w ⟨z, hz⟩
      have Qup : ∀ y, ∀ j ∈ L, ∀ β, (R (update y j β) ∧ update y j β i r = 0 ∧ update y j β i o = w) ↔ (R y ∧ y i r = 0 ∧ y i o = w) := fun y j hj β => by
        have : i ≠ j := by rintro rfl; exact hiL hj
        rw [Rup y j β (Or.inl hj), update_of_ne this]
      have q := ih (fun y => if R y ∧ y i r = 0 ∧ y i o = w then F y else 0) (fun y y' e => by
        have e1 : y i r = y' i r := e i r (by
          rintro (⟨a, -⟩ | ⟨j, a, k, a'⟩)
          · exact hiL a
          · exact hr (K1 _ _ _ _ a'))
        have e2 : y i o = y' i o := e i o (by
          rintro (⟨a, -⟩ | ⟨j, a, k, a'⟩)
          · exact hiL a
          · exact hno j a k a')
        have e3 : R y ↔ R y' := by
          rw [hR]
          refine forall_congr' fun j' => forall_congr' fun k => forall_congr' fun a => ?_
          rw [e j' k ?_]
          rintro (⟨a', -⟩ | ⟨j, a', k', a''⟩)
          · exact hroot _ _ a a'
          · have := (K2 _ _ _ _ _ _ a a'').1; subst this; exact hiL a'
        have e4 : F y = F y' := hF y y' fun j k hj => e j k fun h => hj (sub _ h)
        simp only [e1, e2, e3, e4]) z (fun σ hσ y hy => by
          rw [nest_ite (Q := fun y => R y ∧ y i r = 0 ∧ y i o = w) L Qup]
          split_ifs with q
          · rw [rvL] at hy
            have : y = update y i (tri3 r c 0 z w) := by
              rw [← hy, ← q.2.1, ← q.2.2, ← eq_tri3 h1 h2 h3]; simp
            rw [this]; exact hz σ hσ y q.1
          · rfl)
      intro y a1 a2 a3
      have := q y
      rwa [if_pos ⟨a1, a2, a3⟩] at this
    have col : ∀ w, (∃ z, ∀ σ, Adm κ σ → ∀ y, R y → Nest κ σ L F (update y i (tri3 r c 0 z w)) = 0) → ∀ z σ, Adm κ σ → ∀ y, R y → Nest κ σ L F (update y i (tri3 r c 0 z w)) = 0 := by
      intro w hw z σ _ y hy
      have u := use w hw
      have Qup : ∀ y, ∀ j ∈ L, ∀ β, (R (update y j β) ∧ update y j β i r = 0 ∧ update y j β i o = w) ↔ (R y ∧ y i r = 0 ∧ y i o = w) := fun y j hj β => by
        have : i ≠ j := by rintro rfl; exact hiL hj
        rw [Rup y j β (Or.inl hj), update_of_ne this]
      have n := nest_ite (κ := κ) (σ := σ) (F := F) (Q := fun y => R y ∧ y i r = 0 ∧ y i o = w) L Qup (update y i (tri3 r c 0 z w))
      rw [if_pos ⟨(Rup y i _ (Or.inr rfl)).2 hy, by rw [update_self, (A _ _ _).1], by rw [update_self, (A _ _ _).2.2]⟩] at n
      rw [← n, show (fun y => if R y ∧ y i r = 0 ∧ y i o = w then F y else 0) = fun _ => 0 from funext fun y => by
        split_ifs with q
        · exact u y q.1 q.2.1 q.2.2
        · rfl]
      exact nest_zero L _
    have all := middle (Θ := {θ : (ι → V) × (ι → V) // Adm κ θ.1 ∧ R θ.2}) h1 b (fun z w θ => Nest κ θ.1.1 L F (update θ.1.2 i (tri3 r c 0 z w)))
      (fun w ⟨z, hz⟩ z' θ => col w ⟨z, fun σ hσ y hy => hz ⟨(σ, y), hσ, hy⟩⟩ z' _ θ.2.1 _ θ.2.2) (fun θ x s hx hs => by
        obtain ⟨⟨σ, y⟩, hσ, hy⟩ := θ
        have v : rv κ (update σ i (tri3 r c b x s)) y i r = b := by
          unfold rv; rcases e : κ i r with _ | _ | ⟨j, l⟩
          · simp [(A _ _ _).1]
          · exact absurd e hr
          · rw [hR] at hy; exact hy j l e
        have h := H (update σ i (tri3 r c b x s)) (fun j k hj => by
          by_cases q : j = i
          · subst q; rw [update_self]
            rcases (by clear * - h1 h2 h3; revert r c o k; decide : k = r ∨ k = c ∨ k = o) with rfl | rfl | rfl
            · exact absurd hj hr
            · rw [(A _ _ _).2.1]; exact hx
            · rw [(A _ _ _).2.2]; exact hs
          · rw [update_of_ne q]; exact hσ j k hj) y v
        simp only [Nest, uu] at h
        rw [nest_congr (σ' := σ) L fun j hj => by rw [update_of_ne]; rintro rfl; exact hiL hj] at h
        rw [row h1 h2 h3 (fun k => phi (update σ i (tri3 r c b x s) i k) (κ i k) y) (fun β => Nest κ σ L F (update y i β))] at h
        rw [phi_rv hr, v, hc, ho, update_self, (A _ _ _).2.1, (A _ _ _).2.2] at h
        simp only [phi] at h
        rw [clS, gsS hx, gsS hs, gsS hs] at h; exact h)
    intro y
    obtain ⟨y', hy'⟩ : ∃ y' : ι → V, y' = fun j l => if κ i r = .att j l then b else if j = i ∧ l = r then 0 else y j l := ⟨_, rfl⟩
    have a0 : κ i r ≠ .att i r := fun e => K3 _ _ _ _ e rfl
    have a1 : κ i r ≠ .att i o := fun e => K3 _ _ _ _ e rfl
    rw [hF y y' fun j k hj => ?_]
    · refine use (y' i o) ⟨0, fun σ hσ y hy => all 0 (y' i o) ⟨(σ, y), hσ, hy⟩⟩ y' ?_ ?_ rfl
      · rw [hR, hy']; intro j k e; simp only [if_pos e]
      · rw [hy']; simp [a0]
    · rw [hy']
      have n1 : κ i r ≠ .att j k := fun e => hj (Or.inr ⟨i, by simp, r, e⟩)
      have n2 : ¬ (j = i ∧ k = r) := by rintro ⟨rfl, rfl⟩; exact hj (Or.inl ⟨by simp, hr⟩)
      simp only [if_neg n1, if_neg n2]

/-- ears one after the other -/
inductive Good (κ : ι → Fin 3 → Kd ι) : List ι → Prop
  | nil : Good κ []
  | cons (i : ι) (r : Fin 3) (E L : List ι) : Ear κ i r E → (∀ j ∈ E, j ∉ L) → Good κ L → Good κ (E ++ L)
/-- **Lemma 9.2**: a network that is built up by ears is injective on its labels -/
theorem good_inj (K1 : ∀ j k i l, κ j k = .att i l → κ i l = .out) (K2 : ∀ j k j' k' i l, κ j k = .att i l → κ j' k' = .att i l → j = j' ∧ k = k') (K3 : ∀ j k i l, κ j k = .att i l → i ≠ j)
    {L : List ι} (G : Good κ L) : ∀ F : (ι → V) → ℝ, Ind F (IL κ L) → (∀ σ, Adm κ σ → ∀ y, Nest κ σ L F y = 0) → ∀ y, F y = 0 := by
  classical
  induction G with
  | nil => exact fun F _ H y => H (fun _ _ => 1) (fun _ _ _ => one_ne_zero) y
  | cons i r E L hE dis _ ih =>
    intro F hF H
    have s1 : ∀ h, h ∈ IL κ E → h ∈ IL κ (E ++ L) := fun h hh => by
      rcases hh with ⟨a, a'⟩ | ⟨j, a, a'⟩
      · exact Or.inl ⟨List.mem_append_left _ a, a'⟩
      · exact Or.inr ⟨j, List.mem_append_left _ a, a'⟩
    have s2 : ∀ h, h ∈ IL κ L → h ∈ IL κ (E ++ L) := fun h hh => by
      rcases hh with ⟨a, a'⟩ | ⟨j, a, a'⟩
      · exact Or.inl ⟨List.mem_append_right _ a, a'⟩
      · exact Or.inr ⟨j, List.mem_append_right _ a, a'⟩
    refine ih F (fun y y' e => hF y y' fun j k hj => e j k fun h => hj (s2 _ h)) fun σ' hσ' => ?_
    refine ear_inj K1 K2 K3 hE _ (ind_nest (fun y y' e => hF y y' fun j k hj => e j k fun h => hj (s1 _ h)) L fun j hj k i l e => ?_) 0 fun σ hσ y _ => ?_
    · rintro (⟨-, a⟩ | ⟨j', a, k', a'⟩)
      · exact a (K1 _ _ _ _ e)
      · have := (K2 _ _ _ _ _ _ e a').1; subst this; exact dis _ a hj
    · have h := H (fun j => if j ∈ E then σ j else σ' j) (fun j k e => by
        by_cases q : j ∈ E
        · simp only [if_pos q]; exact hσ j k e
        · simp only [if_neg q]; exact hσ' j k e) y
      rw [nest_app, nest_congr (σ' := σ') L fun j hj => if_neg fun q => dis j q hj, nest_congr (σ' := σ) E fun j hj => if_pos hj] at h
      exact h
end KagomeFront.Ear
#print axioms KagomeFront.Ear.good_inj
