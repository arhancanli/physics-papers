/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Reflection positivity and the chessboard estimate for classical spin systems

A finite set `V` of sites and a finite set `E` of bonds `src e — tgt e`. At a site `x` sit an external variable `h x : X` and a spin `s x : S`.
The weight of a bond is the inner product of a vector of its first end and a vector of its second end, so it is a Gram matrix.
`Zf h` is the sum over all spins.

* `rp_cauchy_schwarz`: the Cauchy-Schwarz inequality behind reflection positivity;
* `Mirror`: a reflection that cuts the system into two halves; bonds between the halves join a site to its mirror image;
* `Mirror.reflection`: `Zf (h glued to k)² ≤ Zf (h glued to h) * Zf (k glued to k)`: one reflection plane;
* `chessboard`: if every bond is cut by some mirror, then `|Zf h| ≤ ∏ x, z (h x)`, where `z u ^ |V| = Zf (constant u)`;
* `gaussian_domination`: if the weight of a bond does not change when both ends carry the same external variable, then `|Zf h| ≤ Zf (constant u)`.
-/

open Finset

namespace Potts

/-- Cauchy-Schwarz for two halves `s`, `t` that are coupled by a product of inner products. -/
theorem rp_cauchy_schwarz {A K I : Type*} [Fintype A] [Fintype K] [DecidableEq K] [Fintype I]
    (a b : A → ℝ) (u v : K → A → I → ℝ) :
    (∑ s, ∑ t, a s * b t * ∏ k, ∑ i, u k s i * v k t i) ^ 2
      ≤ (∑ s, ∑ t, a s * a t * ∏ k, ∑ i, u k s i * u k t i)
        * (∑ s, ∑ t, b s * b t * ∏ k, ∑ i, v k s i * v k t i) := by
  have key : ∀ (a b : A → ℝ) (u v : K → A → I → ℝ),
      ∑ s, ∑ t, a s * b t * ∏ k, ∑ i, u k s i * v k t i
        = ∑ ι : K → I, (∑ s, a s * ∏ k, u k s (ι k)) * (∑ t, b t * ∏ k, v k t (ι k)) := by
    intro a b u v
    have h1 : ∀ s t, a s * b t * ∏ k, ∑ i, u k s i * v k t i
        = ∑ ι : K → I, (a s * ∏ k, u k s (ι k)) * (b t * ∏ k, v k t (ι k)) := by
      intro s t
      rw [Fintype.prod_sum, mul_sum]
      refine sum_congr rfl fun ι _ => ?_
      rw [prod_mul_distrib]; ring
    simp_rw [h1, sum_mul_sum]
    rw [sum_congr rfl fun s _ => sum_comm, sum_comm]
  rw [key a b u v, key a a u u, key b b v v]
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq univ (fun ι : K → I => ∑ s, a s * ∏ k, u k s (ι k))
    (fun ι => ∑ t, b t * ∏ k, v k t (ι k))

/-- A mirror of the system with bonds `src e — tgt e`. `r` is the reflection of the sites, `ρ` the reflection of the bonds.
A bond whose ends lie in different halves joins a site to its mirror image. -/
structure Mirror {V E : Type*} (src tgt : E → V) where
  r : V → V
  left : V → Prop
  dec : DecidablePred left
  ρ : E → E
  rr : ∀ x, r (r x) = x
  left_r : ∀ x, left (r x) ↔ ¬ left x
  ρρ : ∀ e, ρ (ρ e) = e
  cross_eq : ∀ e, ¬ (left (src e) ↔ left (tgt e)) → tgt e = r (src e)
  ends : ∀ e, (left (src e) ↔ left (tgt e)) →
    (src (ρ e) = r (src e) ∧ tgt (ρ e) = r (tgt e)) ∨ (src (ρ e) = r (tgt e) ∧ tgt (ρ e) = r (src e))

namespace Mirror
variable {V E : Type*} [Fintype V] [Fintype E] {src tgt : E → V} (M : Mirror src tgt)

instance : DecidablePred M.left := M.dec

/-- `a` on the left half, the mirror image of (the left half of) `b` on the right half. -/
def glue {A : Type*} (a b : V → A) (x : V) : A := if M.left x then a x else b (M.r x)

/-- The bonds inside the left half. -/
def inL : Finset E := univ.filter fun e => M.left (src e) ∧ M.left (tgt e)
/-- The bonds inside the right half. -/
def inR : Finset E := univ.filter fun e => ¬ M.left (src e) ∧ ¬ M.left (tgt e)
/-- The bonds that are cut. -/
def cut : Finset E := univ.filter fun e => ¬ (M.left (src e) ↔ M.left (tgt e))
/-- The left end of a bond that is cut. -/
def lend (e : E) : V := if M.left (src e) then src e else tgt e

omit [Fintype V] [Fintype E] in
theorem glue_self {A : Type*} (h : V → A) : M.glue h (h ∘ M.r) = h := by
  funext x; unfold glue; split_ifs with hx <;> simp [M.rr]

omit [Fintype V] [Fintype E] in
theorem glue_pair {A B : Type*} (h k : V → A) (s t : V → B) :
    (fun x => (M.glue h k x, M.glue s t x)) = M.glue (fun x => (h x, s x)) (fun x => (k x, t x)) := by
  funext x; unfold glue; split_ifs <;> rfl

omit [Fintype E] in
theorem site_split {A N : Type*} [CommMonoid N] (φ : A → N) (a b : V → A) :
    ∏ x, φ (M.glue a b x) = (∏ x ∈ univ.filter M.left, φ (a x)) * ∏ x ∈ univ.filter M.left, φ (b x) := by
  rw [← prod_filter_mul_prod_filter_not univ M.left]
  congr 1
  · refine prod_congr rfl fun x hx => ?_
    rw [mem_filter] at hx; simp [glue, hx.2]
  · refine prod_nbij' M.r M.r ?_ ?_ ?_ ?_ ?_
    · intro x hx; rw [mem_filter] at hx ⊢; exact ⟨mem_univ _, (M.left_r x).2 hx.2⟩
    · intro x hx; rw [mem_filter] at hx ⊢; exact ⟨mem_univ _, fun h => (M.left_r x).1 h hx.2⟩
    · intro x _; exact M.rr x
    · intro x _; exact M.rr x
    · intro x hx; rw [mem_filter] at hx; simp [glue, hx.2]

omit [Fintype V] in
theorem bond_split {A N : Type*} [CommMonoid N] (φ : E → A → A → N) (hφ : ∀ e a b, φ e a b = φ e b a) (hρ : ∀ e, φ (M.ρ e) = φ e)
    (a b : V → A) : ∏ e, φ e (M.glue a b (src e)) (M.glue a b (tgt e))
      = (∏ e ∈ M.inL, φ e (a (src e)) (a (tgt e))) * (∏ e ∈ M.inL, φ e (b (src e)) (b (tgt e)))
        * ∏ e ∈ M.cut, φ e (a (M.lend e)) (b (M.lend e)) := by
  have hL : ∏ e ∈ M.inL, φ e (M.glue a b (src e)) (M.glue a b (tgt e)) = ∏ e ∈ M.inL, φ e (a (src e)) (a (tgt e)) := by
    refine prod_congr rfl fun e he => ?_
    rw [inL, mem_filter] at he; simp [glue, he.2.1, he.2.2]
  have hR : ∏ e ∈ M.inR, φ e (M.glue a b (src e)) (M.glue a b (tgt e)) = ∏ e ∈ M.inL, φ e (b (src e)) (b (tgt e)) := by
    refine prod_nbij' M.ρ M.ρ ?_ ?_ ?_ ?_ ?_
    · intro e he; rw [inR, mem_filter] at he; rw [inL, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rcases M.ends e (by tauto) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, M.left_r, M.left_r] <;> tauto
    · intro e he; rw [inL, mem_filter] at he; rw [inR, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rcases M.ends e (by tauto) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, M.left_r, M.left_r] <;> tauto
    · intro e _; exact M.ρρ e
    · intro e _; exact M.ρρ e
    · intro e he; rw [inR, mem_filter] at he
      rcases M.ends e (by tauto) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, hρ]; simp [glue, he.2.1, he.2.2]
      · rw [h1, h2, hρ, hφ]; simp [glue, he.2.1, he.2.2]
  have hC : ∏ e ∈ M.cut, φ e (M.glue a b (src e)) (M.glue a b (tgt e)) = ∏ e ∈ M.cut, φ e (a (M.lend e)) (b (M.lend e)) := by
    refine prod_congr rfl fun e he => ?_
    rw [cut, mem_filter] at he
    have h1 := M.cross_eq e he.2
    have h2 := M.left_r (src e)
    rw [h1, lend]
    by_cases hs : M.left (src e)
    · have h3 : ¬ M.left (M.r (src e)) := fun h => h2.1 h hs
      simp [glue, hs, h3, M.rr]
    · have h3 : M.left (M.r (src e)) := h2.2 hs
      rw [hφ]; simp [glue, hs, h3, h1]
  rw [← hL, ← hR, ← hC]
  rw [← prod_filter_mul_prod_filter_not univ (fun e => (M.left (src e) ↔ M.left (tgt e))),
    ← prod_filter_mul_prod_filter_not (univ.filter fun e => (M.left (src e) ↔ M.left (tgt e))) (fun e => M.left (src e)),
    filter_filter, filter_filter]
  congr 1
  congr 1
  · refine prod_congr ?_ fun _ _ => rfl
    ext e; simp only [inL, mem_filter, mem_univ, true_and]; tauto
  · refine prod_congr ?_ fun _ _ => rfl
    ext e; simp only [inR, mem_filter, mem_univ, true_and]; tauto

omit [Fintype E] in
/-- Every configuration is glued from two halves, and each one equally often. -/
theorem sum_glue {S : Type*} [Fintype S] [DecidableEq V] (F : (V → S) → ℝ) :
    ∑ s : V → S, ∑ t : V → S, F (M.glue s t) = (Fintype.card (V → S) : ℝ) * ∑ s, F s := by
  have h : ∑ p : (V → S) × (V → S), F (M.glue p.1 p.2) = ∑ p : (V → S) × (V → S), F p.1 := by
    refine Fintype.sum_equiv
      { toFun := fun p => (M.glue p.1 p.2, fun x => if M.left x then p.2 (M.r x) else p.1 x)
        invFun := fun p => (fun x => if M.left x then p.1 x else p.2 x,
          fun x => if M.left x then p.1 (M.r x) else p.2 (M.r x))
        left_inv := ?_, right_inv := ?_ } _ _ (fun p => rfl)
    · rintro ⟨s, t⟩
      refine Prod.ext (funext fun x => ?_) (funext fun x => ?_) <;>
        by_cases hx : M.left x <;> simp [glue, hx, M.rr, M.left_r]
    · rintro ⟨s, t⟩
      refine Prod.ext (funext fun x => ?_) (funext fun x => ?_) <;>
        by_cases hx : M.left x <;> simp [glue, hx, M.rr, M.left_r]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  rw [h]; simp only [sum_const, card_univ, nsmul_eq_mul]; rw [mul_sum]

end Mirror

section partition
variable {V E X S I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype S] [Fintype I]

/-- The weight of a bond: an inner product. -/
def bw (ξ : X × S → I → ℝ) (a b : X × S) : ℝ := ∑ i, ξ a i * ξ b i

omit [Fintype S] in
theorem bw_comm (ξ : X × S → I → ℝ) (a b : X × S) : bw ξ a b = bw ξ b a := sum_congr rfl fun _ _ => mul_comm _ _

/-- The sum over all spins with the external variables `h`; the vectors `ξ e` may depend on the bond. -/
def Zfe (src tgt : E → V) (w : X × S → ℝ) (ξ : E → X × S → I → ℝ) (h : V → X) : ℝ :=
  ∑ s : V → S, (∏ x, w (h x, s x)) * ∏ e, bw (ξ e) (h (src e), s (src e)) (h (tgt e), s (tgt e))

/-- The same with one kind of vectors for all bonds. -/
def Zf (src tgt : E → V) (w : X × S → ℝ) (ξ : X × S → I → ℝ) (h : V → X) : ℝ := Zfe src tgt w (fun _ => ξ) h

variable {src tgt : E → V} (w : X × S → ℝ) (ξ : X × S → I → ℝ)

/-- **One reflection plane**, for vectors that may depend on the bond. -/
theorem Mirror.reflection_e (M : Mirror src tgt) [Nonempty S] (ξ : E → X × S → I → ℝ) (hρ : ∀ e, ξ (M.ρ e) = ξ e) (h k : V → X) :
    Zfe src tgt w ξ (M.glue h k) ^ 2 ≤ Zfe src tgt w ξ (M.glue h h) * Zfe src tgt w ξ (M.glue k k) := by
  let a : (V → X) → (V → S) → ℝ := fun h s =>
    (∏ x ∈ univ.filter M.left, w (h x, s x)) * ∏ e ∈ M.inL, bw (ξ e) (h (src e), s (src e)) (h (tgt e), s (tgt e))
  let u : (V → X) → M.cut → (V → S) → I → ℝ := fun h e s i => ξ e (h (M.lend e), s (M.lend e)) i
  have key : ∀ h k : V → X, (Fintype.card (V → S) : ℝ) * Zfe src tgt w ξ (M.glue h k)
      = ∑ s, ∑ t, a h s * a k t * ∏ e : M.cut, ∑ i, u h e s i * u k e t i := by
    intro h k
    rw [Zfe, ← M.sum_glue]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    have h1 := M.site_split w (fun x => (h x, s x)) (fun x => (k x, t x))
    have h2 := M.bond_split (fun e => bw (ξ e)) (fun e => bw_comm (ξ e)) (fun e => by rw [hρ]) (fun x => (h x, s x)) (fun x => (k x, t x))
    rw [← M.glue_pair] at h1 h2
    have h3 : ∏ e : M.cut, ∑ i, u h e s i * u k e t i
        = ∏ e ∈ M.cut, bw (ξ e) (h (M.lend e), s (M.lend e)) (k (M.lend e), t (M.lend e)) :=
      prod_coe_sort M.cut (fun e => bw (ξ e) (h (M.lend e), s (M.lend e)) (k (M.lend e), t (M.lend e)))
    rw [h1, h2, h3]
    simp only [a]; ring
  have hN : (0 : ℝ) < Fintype.card (V → S) := by exact_mod_cast Fintype.card_pos
  have hcs := rp_cauchy_schwarz (a h) (a k) (u h) (u k)
  rw [← key h k, ← key h h, ← key k k] at hcs
  have h4 : (Fintype.card (V → S) : ℝ) ^ 2 * Zfe src tgt w ξ (M.glue h k) ^ 2
      ≤ (Fintype.card (V → S) : ℝ) ^ 2 * (Zfe src tgt w ξ (M.glue h h) * Zfe src tgt w ξ (M.glue k k)) := by
    calc _ = ((Fintype.card (V → S) : ℝ) * Zfe src tgt w ξ (M.glue h k)) ^ 2 := by ring
      _ ≤ _ := hcs
      _ = _ := by ring
  exact le_of_mul_le_mul_left h4 (by positivity)

/-- **One reflection plane.** -/
theorem Mirror.reflection (M : Mirror src tgt) [Nonempty S] (h k : V → X) :
    Zf src tgt w ξ (M.glue h k) ^ 2 ≤ Zf src tgt w ξ (M.glue h h) * Zf src tgt w ξ (M.glue k k) :=
  M.reflection_e w (fun _ => ξ) (fun _ => rfl) h k

/-- The chessboard estimate when the external variables take finitely many values. -/
theorem chessboard_finite [Finite X] [Nonempty S] {P : Type*} (M : P → Mirror src tgt) (hcov : ∀ e, ∃ p, e ∈ (M p).cut)
    (hconn : ∀ h : V → X, (∀ e, h (src e) = h (tgt e)) → ∀ x y, h x = h y)
    (z : X → ℝ) (hz : ∀ u, 0 < z u) (hconst : ∀ u, |Zf src tgt w ξ (fun _ => u)| = ∏ _x : V, z u) (h : V → X) :
    |Zf src tgt w ξ h| ≤ ∏ x, z (h x) := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨x0⟩⟩
  · rcases isEmpty_or_nonempty X with hX | ⟨⟨u0⟩⟩
    · have h2 : ∀ u : V → X, |Zf src tgt w ξ h| ≤ 1 := by
        intro _
        have hE : IsEmpty E := ⟨fun e => hV.elim (src e)⟩
        simp [Zf, Zfe]
      simpa using h2 h
    · have h1 : h = fun _ => u0 := funext fun x => hV.elim x
      rw [h1, hconst]
  let D : (V → X) → ℝ := fun h => ∏ x, z (h x)
  have hD : ∀ h, 0 < D h := fun h => prod_pos fun x _ => hz _
  let F : (V → X) → ℝ := fun h => |Zf src tgt w ξ h| / D h
  have hF0 : ∀ h, 0 ≤ F h := fun h => div_nonneg (abs_nonneg _) (hD h).le
  have hFc : ∀ u : X, F (fun _ => u) = 1 := fun u => by
    show |Zf src tgt w ξ (fun _ => u)| / ∏ _x : V, z u = 1
    rw [hconst]; exact div_self (hD fun _ => u).ne'
  have hFr : ∀ p h k, F ((M p).glue h k) ^ 2 ≤ F ((M p).glue h h) * F ((M p).glue k k) := by
    intro p h k
    have h1 := (M p).reflection w ξ h k
    have d : ∀ h k, D ((M p).glue h k) = (∏ x ∈ univ.filter (M p).left, z (h x)) * ∏ x ∈ univ.filter (M p).left, z (k x) :=
      fun h k => (M p).site_split z h k
    have h2 : D ((M p).glue h h) * D ((M p).glue k k) = D ((M p).glue h k) ^ 2 := by rw [d, d, d]; ring
    simp only [F]
    rw [div_pow, div_mul_div_comm, h2, sq_abs, ← abs_mul]
    exact div_le_div_of_nonneg_right (h1.trans (le_abs_self _)) (by positivity)
  let B : (V → X) → ℕ := fun h => ∏ e, if h (src e) = h (tgt e) then 1 else 2
  have hB0 : ∀ h, 0 < B h := fun h => prod_pos fun e _ => by split_ifs <;> norm_num
  have hBr : ∀ p h k, (∃ e ∈ (M p).cut, h ((M p).lend e) ≠ k ((M p).lend e)) →
      B ((M p).glue h h) * B ((M p).glue k k) < B ((M p).glue h k) ^ 2 := by
    intro p h k ⟨e, he, hne⟩
    let φ : X → X → ℕ := fun u v => if u = v then 1 else 2
    have hφ : ∀ u v, φ u v = φ v u := fun u v => by simp only [φ, eq_comm]
    have b : ∀ h k, B ((M p).glue h k) = _ := fun h k => (M p).bond_split (fun _ => φ) (fun _ => hφ) (fun _ => rfl) h k
    have h1 : ∀ h : V → X, ∏ e ∈ (M p).cut, φ (h ((M p).lend e)) (h ((M p).lend e)) = 1 :=
      fun h => prod_eq_one fun e _ => by simp [φ]
    have h2 : 1 < ∏ e ∈ (M p).cut, φ (h ((M p).lend e)) (k ((M p).lend e)) := by
      refine lt_of_lt_of_le (b := φ (h ((M p).lend e)) (k ((M p).lend e))) (by simp [φ, hne]) ?_
      exact single_le_prod' (f := fun e => φ (h ((M p).lend e)) (k ((M p).lend e)))
        (fun e _ => by simp only [φ]; split_ifs <;> norm_num) he
    have h3 : ∀ h : V → X, 0 < ∏ e ∈ (M p).inL, φ (h (src e)) (h (tgt e)) :=
      fun h => prod_pos fun e _ => by simp only [φ]; split_ifs <;> norm_num
    rw [b, b, b, h1, h1]
    have h4 := h3 h; have h5 := h3 k
    generalize (∏ e ∈ (M p).inL, φ (h (src e)) (h (tgt e))) = m at *
    generalize (∏ e ∈ (M p).inL, φ (k (src e)) (k (tgt e))) = n at *
    generalize (∏ e ∈ (M p).cut, φ (h ((M p).lend e)) (k ((M p).lend e))) = c at *
    have h6 : 1 < c ^ 2 := Nat.one_lt_pow (by norm_num) h2
    calc m * m * 1 * (n * n * 1) = (m * n) ^ 2 * 1 := by ring
      _ < (m * n) ^ 2 * c ^ 2 := Nat.mul_lt_mul_of_pos_left h6 (by positivity)
      _ = _ := by ring
  -- a maximiser of `F` with the smallest `B`
  have hne : Nonempty (V → X) := ⟨h⟩
  obtain ⟨hm, hmax⟩ := Finite.exists_max F
  obtain ⟨g, hg, hgmin⟩ := Set.exists_min_image {g | F g = F hm} B (Set.toFinite _) ⟨hm, rfl⟩
  have hgF : F g = F hm := hg
  have h1 : 1 ≤ F g := by rw [hgF, ← hFc (h x0)]; exact hmax _
  have hgc : ∀ e, g (src e) = g (tgt e) := by
    intro e
    by_contra hbad
    obtain ⟨p, hp⟩ := hcov e
    have hs := (M p).glue_self g
    have hr := hFr p g (g ∘ (M p).r)
    rw [hs] at hr
    have hl1 : F ((M p).glue g g) ≤ F g := hgF ▸ hmax _
    have hl2 : F ((M p).glue (g ∘ (M p).r) (g ∘ (M p).r)) ≤ F g := hgF ▸ hmax _
    have e1 : F ((M p).glue g g) = F g := by
      refine le_antisymm hl1 ?_
      by_contra hlt; push Not at hlt
      nlinarith [hF0 ((M p).glue g g)]
    have e2 : F ((M p).glue (g ∘ (M p).r) (g ∘ (M p).r)) = F g := by
      refine le_antisymm hl2 ?_
      by_contra hlt; push Not at hlt
      nlinarith [hF0 ((M p).glue (g ∘ (M p).r) (g ∘ (M p).r))]
    have b1 := hgmin _ (show F ((M p).glue g g) = F hm from e1.trans hgF)
    have b2 := hgmin _ (show F ((M p).glue (g ∘ (M p).r) (g ∘ (M p).r)) = F hm from e2.trans hgF)
    have hb := hBr p g (g ∘ (M p).r) ⟨e, hp, by
      have h2 := hp
      rw [Mirror.cut, mem_filter] at h2
      have h3 := (M p).cross_eq e h2.2
      unfold Mirror.lend
      split_ifs with h4
      · show g (src e) ≠ g ((M p).r (src e)); rwa [← h3]
      · show g (tgt e) ≠ g ((M p).r (tgt e)); rw [h3, (M p).rr, ← h3]; exact fun h => hbad h.symm⟩
    rw [hs] at hb
    nlinarith [Nat.mul_le_mul b1 b2]
  have hgg : g = fun _ => g x0 := funext fun x => hconn g hgc x x0
  have h2 : F h ≤ 1 := by
    calc F h ≤ F hm := hmax h
      _ = F g := hgF.symm
      _ = 1 := by rw [hgg]; exact hFc _
  exact (div_le_one (hD h)).1 h2

/-- **The chessboard estimate.** -/
theorem chessboard [Nonempty S] {P : Type*} (M : P → Mirror src tgt) (hcov : ∀ e, ∃ p, e ∈ (M p).cut)
    (hconn : ∀ h : V → V, (∀ e, h (src e) = h (tgt e)) → ∀ x y, h x = h y)
    (z : X → ℝ) (hz : ∀ u, 0 < z u) (hconst : ∀ u, |Zf src tgt w ξ (fun _ => u)| = z u ^ Fintype.card V) (h : V → X) :
    |Zf src tgt w ξ h| ≤ ∏ x, z (h x) := by
  classical
  have hc : ∀ {Y : Type _} (g : V → Y), (∀ e, g (src e) = g (tgt e)) → ∀ x y, g x = g y := by
    intro Y g hg x y
    let f : V → V := fun a => if g a = g x then x else if h' : ∃ b, g b = g a then h'.choose else a
    let c : Y → V := fun u => if h' : ∃ b, g b = u then h'.choose else x
    have hcs : ∀ a, g (c (g a)) = g a := fun a => by
      have h' : ∃ b, g b = g a := ⟨a, rfl⟩
      simp only [c, dif_pos h']; exact h'.choose_spec
    have h1 := hconn (fun a => c (g a)) (fun e => by simp only [hg e]) x y
    rw [← hcs x, ← hcs y]; exact congrArg g h1
  exact chessboard_finite (X := Set.range h) (fun p => w (p.1.1, p.2)) (fun p => ξ (p.1.1, p.2)) M hcov
    (fun g hg => hc g hg) (fun u => z u.1) (fun u => hz _)
    (fun u => by rw [prod_const, card_univ]; exact hconst u.1) (fun x => ⟨h x, x, rfl⟩)

/-- **Gaussian domination**: if a bond with equal external variables at both ends does not see them, then constant external variables
maximise `|Zf|`. -/
theorem gaussian_domination [Nonempty S] {P : Type*} (M : P → Mirror src tgt) (hcov : ∀ e, ∃ p, e ∈ (M p).cut)
    (hconn : ∀ h : V → V, (∀ e, h (src e) = h (tgt e)) → ∀ x y, h x = h y) (u0 : X)
    (hw : ∀ u a, w (u, a) = w (u0, a)) (hξ : ∀ u a b, bw ξ (u, a) (u, b) = bw ξ (u0, a) (u0, b))
    (hpos : 0 < Zf src tgt w ξ (fun _ => u0)) (h : V → X) :
    |Zf src tgt w ξ h| ≤ Zf src tgt w ξ (fun _ => u0) := by
  have hc : ∀ u, Zf src tgt w ξ (fun _ => u) = Zf src tgt w ξ (fun _ => u0) := fun u => by
    simp only [Zf, Zfe]
    exact sum_congr rfl fun s _ => by
      congr 1
      · exact prod_congr rfl fun x _ => hw _ _
      · exact prod_congr rfl fun e _ => hξ _ _ _
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [show h = fun _ => u0 from funext fun x => hV.elim x, abs_of_pos hpos]
  set Z0 := Zf src tgt w ξ (fun _ => u0) with hZ0
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hroot : (Z0 ^ ((Fintype.card V : ℝ)⁻¹)) ^ Fintype.card V = Z0 := Real.rpow_inv_natCast_pow hpos.le Fintype.card_ne_zero
  have := chessboard w ξ M hcov hconn (fun _ => Z0 ^ ((Fintype.card V : ℝ)⁻¹)) (fun _ => Real.rpow_pos_of_pos hpos _)
    (fun u => by rw [hc u, hroot, abs_of_pos hpos]) h
  rwa [prod_const, card_univ, hroot] at this

end partition
end Potts
