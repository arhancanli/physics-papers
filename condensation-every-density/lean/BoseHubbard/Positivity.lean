/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.Fock
import BoseHubbard.Variational

/-!
# Operators with non-negative amplitudes

Let `K = (real diagonal) - B`, and let `B₀` have non-negative matrix elements that are at least as large as the moduli of those of `B`. Then
`⟨f, K f⟩ ≥ ⟨|f|, K₀ |f|⟩` with `K₀ = (the same diagonal) - B₀`, where `|f|` has the amplitudes `|f_m|`: phases never lower the lowest eigenvalue.
The second part describes the zeros of the amplitudes of a ground state of `K₀`: they spread along the non-zero matrix elements of `B₀`. This is the
Perron-Frobenius argument.
-/

namespace BoseHubbard
open Finset
open scoped ComplexConjugate InnerProductSpace

variable {ι : Type*}

/-- `g` has real amplitudes, at least the moduli of those of `f`. -/
def Dom (f g : Fock ι) : Prop := ∀ m, (co m g).im = 0 ∧ ‖co m f‖ ≤ (co m g).re

/-- The amplitudes of `B` are at most those of `B0`, in modulus. -/
def Maj (B B0 : Module.End ℂ (Fock ι)) : Prop := ∀ f g, Dom f g → Dom (B f) (B0 g)

theorem Dom.add {f g f' g' : Fock ι} (h : Dom f g) (h' : Dom f' g') : Dom (f + f') (g + g') := fun m => by
  rw [map_add, map_add, Complex.add_im, Complex.add_re, (h m).1, (h' m).1, add_zero]
  exact ⟨rfl, (norm_add_le _ _).trans (add_le_add (h m).2 (h' m).2)⟩

theorem Dom.zero : Dom (0 : Fock ι) 0 := fun m => by simp

theorem Dom.smul {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) {f g : Fock ι} (h : Dom f g) : Dom (z • f) ((r : ℂ) • g) := fun m => by
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, Complex.im_ofReal_mul, Complex.re_ofReal_mul, (h m).1, mul_zero, norm_mul]
  exact ⟨rfl, mul_le_mul hz (h m).2 (norm_nonneg _) ((norm_nonneg _).trans hz)⟩

theorem Maj.mul {A A0 B B0 : Module.End ℂ (Fock ι)} (h : Maj A A0) (h' : Maj B B0) : Maj (A * B) (A0 * B0) :=
  fun f g H => h _ _ (h' f g H)
theorem Maj.add {A A0 B B0 : Module.End ℂ (Fock ι)} (h : Maj A A0) (h' : Maj B B0) : Maj (A + B) (A0 + B0) :=
  fun f g H => (h f g H).add (h' f g H)
theorem Maj.smul {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) {A A0 : Module.End ℂ (Fock ι)} (h : Maj A A0) :
    Maj (z • A) ((r : ℂ) • A0) := fun f g H => (h f g H).smul hz
theorem Maj.sum {κ : Type*} {s : Finset κ} {A A0 : κ → Module.End ℂ (Fock ι)} (h : ∀ k ∈ s, Maj (A k) (A0 k)) :
    Maj (∑ k ∈ s, A k) (∑ k ∈ s, A0 k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro f g _; simpa using Dom.zero
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun k hk => h k (mem_insert_of_mem hk))

variable [Fintype ι] [DecidableEq ι]

theorem maj_d (i : ι) : Maj (dF i) (dF i) := fun f g h m => by
  rw [co_d, co_d]
  split_ifs
  · simp
  · exact h _

theorem maj_c (i : ι) : Maj (cF i) (cF i) := fun f g h m => by
  have e : ((m i : ℂ) + 1) = (((m i : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  have h0 : (0 : ℝ) ≤ (m i : ℝ) + 1 := by positivity
  rw [co_c, co_c, e, Complex.im_ofReal_mul, Complex.re_ofReal_mul, (h _).1, mul_zero, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg h0]
  exact ⟨rfl, mul_le_mul_of_nonneg_left (h _).2 h0⟩

/-- The state with the amplitudes `|f_m|`. -/
noncomputable def ab (f : Fock ι) : Fock ι := ∑ m ∈ sup f, (‖co m f‖ : ℂ) • mon m

omit [Fintype ι] in
theorem co_ab (f : Fock ι) (m) : co m (ab f) = (‖co m f‖ : ℂ) := by
  rw [ab, map_sum]
  simp only [map_smul, co_mon, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_sup.mp h]; simp

omit [Fintype ι] in
theorem dom_ab (f : Fock ι) : Dom f (ab f) := fun m => by rw [co_ab]; simp

omit [Fintype ι] in
theorem ab_mem {S : Set (ι →₀ ℕ)} {f : Fock ι} (h : f ∈ sec S) : ab f ∈ sec S := fun m hm => by rw [co_ab, h m hm]; simp

theorem norm_ab (f : Fock ι) : ‖ab f‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [normsq_eq (ab f) (s := sup f) fun m hm => by rw [co_ab, notMem_sup.mp hm]; simp,
    normsq_eq f (s := sup f) fun m hm => notMem_sup.mp hm]
  exact sum_congr rfl fun m _ => by rw [co_ab]; simp

theorem inner_le_of_dom {f g f' g' : Fock ι} (h : Dom f g) (h' : Dom f' g') : (⟪f, f'⟫_ℂ).re ≤ (⟪g, g'⟫_ℂ).re := by
  have hs : ∀ m ∉ sup g, co m f = 0 := fun m hm => by
    have := (h m).2; rw [notMem_sup.mp hm] at this; simpa using this
  rw [inner_eq f f' hs, inner_eq g g' (s := sup g) fun m hm => notMem_sup.mp hm, Complex.re_sum, Complex.re_sum]
  refine sum_le_sum fun m _ => ?_
  rw [Complex.re_mul_ofReal, Complex.re_mul_ofReal]
  refine mul_le_mul_of_nonneg_right ?_ (wt_pos m).le
  have e : (conj (co m g) * co m g').re = (co m g).re * (co m g').re := by simp [Complex.mul_re, (h m).1, (h' m).1]
  rw [e]
  calc (conj (co m f) * co m f').re ≤ ‖conj (co m f) * co m f'‖ := Complex.re_le_norm _
    _ = ‖co m f‖ * ‖co m f'‖ := by rw [norm_mul, Complex.norm_conj]
    _ ≤ _ := mul_le_mul (h m).2 (h' m).2 (norm_nonneg _) ((norm_nonneg _).trans (h m).2)

/-- `K` is a real diagonal operator minus `B`. -/
def Split (K B : Module.End ℂ (Fock ι)) (dd : (ι →₀ ℕ) → ℝ) : Prop :=
  ∀ f m, co m (K f) = (dd m : ℂ) * co m f - co m (B f)

theorem en_split {K B : Module.End ℂ (Fock ι)} {dd} (h : Split K B dd) (f : Fock ι) :
    en K f = ∑ m ∈ sup f, dd m * ‖co m f‖ ^ 2 * wt m - (⟪f, B f⟫_ℂ).re := by
  have hs : ∀ m ∉ sup f, co m f = 0 := fun m hm => notMem_sup.mp hm
  rw [en, inner_eq f _ hs, inner_eq f _ hs, Complex.re_sum, Complex.re_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  have e : conj (co m f) * co m (K f) * (wt m : ℂ)
      = ((dd m * ‖co m f‖ ^ 2 * wt m : ℝ) : ℂ) - conj (co m f) * co m (B f) * (wt m : ℂ) := by
    have := Complex.normSq_eq_conj_mul_self (z := co m f)
    rw [Complex.normSq_eq_norm_sq] at this
    rw [h f m]; push_cast at this ⊢; rw [this]; ring
  rw [e, Complex.sub_re, Complex.ofReal_re]

/-- **Phases never lower the energy**: if the off-diagonal amplitudes of `K` are at most those of `K0` in modulus, those of
`-K0` are non-negative and the diagonals agree, then `⟨|f|, K0 |f|⟩ ≤ ⟨f, K f⟩`. -/
theorem en_ab_le {K B K0 B0 : Module.End ℂ (Fock ι)} {dd} (h : Split K B dd) (h0 : Split K0 B0 dd) (hB : Maj B B0)
    (f : Fock ι) : en K0 (ab f) ≤ en K f := by
  have hs : sup (ab f) = sup f := by
    ext m; rw [← not_iff_not, notMem_sup, notMem_sup, co_ab]; simp
  rw [en_split h, en_split h0, hs]
  refine sub_le_sub (sum_le_sum fun m _ => ?_) (inner_le_of_dom (dom_ab f) (hB _ _ (dom_ab f)))
  rw [co_ab]; simp

/-- At a zero of a ground state every non-negative part of `B0` vanishes on `|f|`. -/
theorem zero_of_min {S : Set (ι →₀ ℕ)} {K0 B0 : Module.End ℂ (Fock ι)} {dd} (hI : Inv K0 (sec S)) (h0 : Split K0 B0 dd)
    (hB : Maj B0 B0) {e : ℝ} (hpos : ∀ g ∈ sec S, e * ‖g‖ ^ 2 ≤ en K0 g) {f : Fock ι} (hf : f ∈ sec S)
    (hm : en K0 f ≤ e * ‖f‖ ^ 2) :
    K0 (ab f) = (e : ℂ) • ab f ∧ ∀ P R, B0 = P + R → Maj P P → Maj R R → ∀ m, co m f = 0 → co m (P (ab f)) = 0 := by
  have h1 : K0 (ab f) = (e : ℂ) • ab f :=
    hI.eig_of_min hpos (ab_mem hf) (by rw [norm_ab]; exact (en_ab_le h0 h0 hB f).trans hm)
  refine ⟨h1, fun P R hPR hP hR m hz => ?_⟩
  have h2 : co m (B0 (ab f)) = 0 := by
    have := h0 (ab f) m
    rw [h1, map_smul, co_ab, hz] at this; simpa using this
  have nn : ∀ A : Module.End ℂ (Fock ι), Maj A A → (co m (A (ab f))).im = 0 ∧ 0 ≤ (co m (A (ab f))).re := fun A hA => by
    have h3 : Dom 0 (ab f) := fun k => by rw [co_ab]; simp
    have h4 := hA _ _ h3 m
    exact ⟨h4.1, (norm_nonneg _).trans h4.2⟩
  rw [hPR, LinearMap.add_apply, map_add] at h2
  have h5 := congrArg Complex.re h2
  rw [Complex.add_re, Complex.zero_re] at h5
  exact Complex.ext (by have := (nn P hP).2; have := (nn R hR).2; simp only [Complex.zero_re]; linarith) (nn P hP).1

omit [Fintype ι] [DecidableEq ι] in
/-- Moving particles one at a time. -/
theorem spread {Z : (ι →₀ ℕ) → Prop} {r : ι → ι}
    (h : ∀ a i, Z (a + Finsupp.single i 1) ↔ Z (a + Finsupp.single (r i) 1)) (m : ι →₀ ℕ) :
    ∀ a, Z (a + m) ↔ Z (a + m.mapDomain r) := by
  induction m using Finsupp.induction_linear with
  | zero => intro a; rw [Finsupp.mapDomain_zero]
  | add p q hp hq =>
    intro a
    rw [Finsupp.mapDomain_add, add_comm p q, ← add_assoc, hp, add_right_comm, hq, add_assoc]
  | single i n =>
    induction n with
    | zero => intro a; simp
    | succ n ih =>
      intro a
      rw [Finsupp.mapDomain_single, Finsupp.single_add, Finsupp.single_add, ← add_assoc, h, add_right_comm, ih,
        Finsupp.mapDomain_single, add_right_comm, add_assoc]

omit [Fintype ι] [DecidableEq ι] in
theorem spread_path {Λ : Type*} {t : Λ → Λ → ℝ} (conn : ∀ x y, Relation.ReflTransGen (fun a b => 0 < t a b) x y)
    {Z : (ι →₀ ℕ) → Prop} (j : Λ → ι)
    (h : ∀ a x y, 0 < t x y → Z (a + Finsupp.single (j x) 1) → Z (a + Finsupp.single (j y) 1)) (a : ι →₀ ℕ) (x y : Λ) :
    Z (a + Finsupp.single (j x) 1) ↔ Z (a + Finsupp.single (j y) 1) := by
  have key : ∀ x y, Z (a + Finsupp.single (j x) 1) → Z (a + Finsupp.single (j y) 1) := fun x y hx => by
    induction conn x y with
    | refl => exact hx
    | tail _ hbc ih => exact h a _ _ hbc ih
  exact ⟨key x y, key y x⟩

end BoseHubbard
